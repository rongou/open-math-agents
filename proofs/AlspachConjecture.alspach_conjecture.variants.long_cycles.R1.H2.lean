import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Odd complete graphs and unit transfers between long cycles

The residual construction at each cycle count has at most one prescribed length strictly
between the two endpoints. A second residual asks for a transfer of one unit between two
prescribed lengths, under the assumption that no realization admits a triangular detour.
The cycle surgery below handles any realization with such a detour.

Bryant and Horsley, “Decompositions of complete graphs into long cycles”, Bull. Lond. Math.
Soc. 41 (2009), 927–934, studied methods for changing cycle lengths. Here multiset induction
uses the potential ∑ x (n − x), and the displayed triangular exchange preserves edge counts.
The all-Hamilton proof adapts the Walecki construction in the accepted long-cycles R1.H1.
The finite bitmap interpretation adapts @Deldor14’s accepted construction (OMA PR #4844).
The finite tables contain explicit decompositions. The larger tables were constructed by
replacing pairs of Walecki cycles by three cycles and exchanging triangular detours.
-/

open Multiset
namespace LongCycleRedistribution

/-- Two endpoint multiplicities suffice if every entry is an endpoint. -/
theorem endpoint_counts (L : Multiset ℕ) (a b : ℕ) (ends : ∀x ∈ L, x=a ∨ x=b) :
    ∃ i j, L=replicate i a+replicate j b := by
  let S := L.filter (· = a)
  let T := L.filter (fun x => ¬x=a)
  have hs : S=replicate S.card a := eq_replicate_card.mpr (fun x hx => (mem_filter.mp hx).2)
  have ht : T=replicate T.card b := eq_replicate_card.mpr (fun x hx =>
    (ends x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2)
  exact ⟨S.card,T.card,by rw [←hs,←ht]; exact (filter_add_not _ _).symm⟩

/-- Either all entries are maximal, a boundary profile has one distinguished
smaller entry, or two internal entries are available for redistribution. -/
theorem profile (L : Multiset ℕ) (a b : ℕ) (bound : ∀x ∈ L, a ≤ x ∧ x ≤ b) :
    (∀x ∈ L, x=b) ∨
    (∃ i j c, a ≤ c ∧ c < b ∧ L=c ::ₘ (replicate i a+replicate j b)) ∨
    (∃ x y R, a < x ∧ x ≤ y ∧ y < b ∧ L=x ::ₘ y ::ₘ R) := by
  classical
  by_cases allMax : ∀x ∈ L,x=b
  · exact Or.inl allMax
  right
  obtain ⟨z,hz,hzb⟩ : ∃z ∈ L,z≠b := by simpa only [not_forall,exists_prop] using allMax
  have choose : ∃c ∈ L, c < b ∧ ((∃x ∈ L,a < x ∧ x < b) → a < c) := by
    by_cases mid : ∃x ∈ L,a < x ∧ x < b
    · obtain ⟨x,hx,hl,hh⟩ := mid
      exact ⟨x,hx,hh,fun _ => hl⟩
    · exact ⟨z,hz,lt_of_le_of_ne (bound z hz).2 hzb,fun h => (mid h).elim⟩
  obtain ⟨c,hc,cb,first⟩ := choose
  have ac := (bound c hc).1
  obtain ⟨S,rfl⟩ := exists_cons_of_mem hc
  by_cases other : ∃y ∈ S,a < y ∧ y < b
  · right
    obtain ⟨y,hy,ay,yb⟩ := other
    have ca := first ⟨y,mem_cons_of_mem hy,ay,yb⟩
    obtain ⟨R,rfl⟩ := exists_cons_of_mem hy
    rcases le_total c y with h | h
    · exact ⟨c,y,R,ca,h,yb,rfl⟩
    · exact ⟨y,c,R,ay,h,cb,cons_swap ..⟩
  · left
    obtain ⟨i,j,eq⟩ := endpoint_counts S a b (fun y hy => by
      have := bound y (mem_cons_of_mem hy)
      by_contra! H
      exact other ⟨y,hy,by omega,by omega⟩)
    exact ⟨i,j,c,ac,cb,by rw [eq]⟩

/-- A numerical inequality proving termination for inverse unit transfers. -/
theorem potential_step (b x y : ℕ) (hx : 0 < x) (xy : x ≤ y) (yb : y < b) :
    (x-1)*(b-(x-1)) + (y+1)*(b-(y+1)) < x*(b-x) + y*(b-y) := by
  have h0 : 1 ≤ x := by omega
  have h1 : x-1 ≤ b := by omega
  have h2 : y+1 ≤ b := by omega
  have h3 : x ≤ b := by omega
  have h4 : y ≤ b := by omega
  zify [h0,h1,h2,h3,h4]
  nlinarith

/-- All profiles follow from the boundary profiles and repacking two specified
cycle lengths by one. The repacking is allowed to use all the edges. -/
theorem of_boundary_and_transfers (a b budget : ℕ) (P : Multiset ℕ → Prop)
    (allMax : ∀ L : Multiset ℕ, (∀x ∈ L,x=b) → L.sum=budget → P L)
    (boundary : ∀ i j c : ℕ, a ≤ c → c < b → c+i*a+j*b=budget →
      P (c ::ₘ (replicate i a+replicate j b)))
    (move : ∀ (R : Multiset ℕ) (s t : ℕ), a ≤ s → s+2 ≤ t → t ≤ b →
      (∀x ∈ R,a ≤ x ∧ x ≤ b) → s+t+R.sum=budget →
      P (s ::ₘ t ::ₘ R) → P ((s+1) ::ₘ (t-1) ::ₘ R)) :
    ∀ L : Multiset ℕ, (∀x ∈ L,a ≤ x ∧ x ≤ b) → L.sum=budget → P L := by
  classical
  let cost (L : Multiset ℕ) := (L.map fun x => x*(b-x)).sum
  suffices go : ∀ v (L : Multiset ℕ), cost L=v → (∀x ∈ L,a ≤ x ∧ x ≤ b) →
      L.sum=budget → P L from fun L h hsum => go (cost L) L rfl h hsum
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro L hv hb hs
    rcases profile L a b hb with same | ⟨i,j,c,hc,hcb,rfl⟩ | ⟨x,y,R,ax,xy,yb,rfl⟩
    · exact allMax L same hs
    · apply boundary i j c hc hcb
      simpa [Multiset.sum_add,add_assoc,add_left_comm,add_comm] using hs
    · have inside : ∀ u ∈ R, a ≤ u ∧ u ≤ b := fun u hu =>
        hb u (mem_cons_of_mem (mem_cons_of_mem hu))
      have shifted : cost ((x-1) ::ₘ (y+1) ::ₘ R) < v := by
        rw [←hv]
        dsimp [cost]
        simp only [Multiset.map_cons,Multiset.sum_cons]
        have less := potential_step b x y (by omega) xy yb
        omega
      have hsum : x + y + R.sum=budget := by simpa [add_assoc] using hs
      have lower := ih _ shifted ((x-1) ::ₘ (y+1) ::ₘ R) rfl (by
        intro u hu
        rcases Multiset.mem_cons.mp hu with rfl | hu
        · omega
        rcases Multiset.mem_cons.mp hu with rfl | hu
        · omega
        exact inside u hu) (by simp only [Multiset.sum_cons]; omega)
      have result := move R (x-1) (y+1) (by omega) (by omega) (by omega) inside (by omega) lower
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ x)] using result

end LongCycleRedistribution

namespace LongCycleRedistribution

/-- Budget and cycle count determine the two endpoint multiplicities and the
distinguished smaller cycle, including when its length equals the lower end. -/
theorem boundary_unique {a b c c' i j i' j' : ℕ}
    (ac : a ≤ c) (cb : c < b) (ac' : a ≤ c') (cb' : c'<b)
    (card : i+j=i'+j') (total : c+i*a+j*b=c'+i'*a+j'*b) :
    i=i' ∧ j=j' ∧ c=c' := by
  have ab : a ≤ b := by omega
  have gap : 0 < b-a := by omega
  have rem₁ : c-a < b-a := by omega
  have rem₂ : c'-a < b-a := by omega
  have digit : (c-a)+(b-a)*j = (c'-a)+(b-a)*j' := by
    have mult := congrArg (fun t : ℕ => t*a) card
    zify [ac,ac',ab] at *
    nlinarith
  have residue := congrArg (fun t => t%(b-a)) digit
  have cEq : c-a=c'-a := by simpa [Nat.mod_eq_of_lt rem₁,Nat.mod_eq_of_lt rem₂] using residue
  rw [cEq] at digit
  have jEq : j=j' := Nat.mul_left_cancel gap (Nat.add_left_cancel digit)
  exact ⟨by omega,jEq,by omega⟩
end LongCycleRedistribution

open SimpleGraph Multiset
namespace LongCycleRedistribution

/-- Replace an edge of one cycle by a two-edge detour cut from a second cycle.
The vertex on the detour must lie outside the first cycle. Edges of the other
cycles are untouched, and all individual edge multiplicities are preserved. -/
theorem triangle_switch {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {x v y : V} (xy : G.Adj x y) (xv : G.Adj x v) (vy : G.Adj v y)
    (P Q : G.Walk y x) (hp : P.IsPath) (hq : Q.IsPath)
    (outside : v ∉ P.support) (pLong : 1 ≤ P.length) (qLong : 2 ≤ Q.length)
    (A B : Cycle G) (oldA : A.edges = s(x,y) :: P.edges)
    (oldB : B.edges = s(x,v) :: s(v,y) :: Q.edges) :
    ∃ C D : Cycle G, C.length=A.length+1 ∧ D.length+1=B.length ∧
      ∀ (R : Multiset (Cycle G)) (e : Sym2 V),
        ((C ::ₘ D ::ₘ R).filter fun z => e∈z.edges).card =
        ((A ::ₘ B ::ₘ R).filter fun z => e∈z.edges).card := by
  classical
  let U := Walk.cons xv (Walk.cons vy P)
  let W := Walk.cons xy Q
  have uc : U.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by simp [U]; omega⟩
    simpa [U] using (Walk.cons_isPath_iff vy P).mpr ⟨hp,outside⟩
  have wc : W.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    exact ⟨by simpa [W] using hq, by simp [W]; omega⟩
  let C : Cycle G := ⟨x,U,uc⟩
  let D : Cycle G := ⟨x,W,wc⟩
  have len (z : Cycle G) : z.edges.length=z.length := z.walk.length_edges
  have la := congrArg List.length oldA
  have lb := congrArg List.length oldB
  simp only [List.length_cons, Walk.length_edges, len] at la lb
  refine ⟨C,D,?_,?_,?_⟩
  · change P.length+1+1=A.length+1
    omega
  · change Q.length+1+1=B.length
    omega
  have equal : (C.edges:Multiset (Sym2 V)) + (D.edges:Multiset (Sym2 V)) =
      (A.edges:Multiset (Sym2 V)) + (B.edges:Multiset (Sym2 V)) := by
    rw [oldA,oldB]
    change (s(x,v) ::ₘ s(v,y) ::ₘ (P.edges:Multiset (Sym2 V))) +
        (s(x,y) ::ₘ (Q.edges:Multiset (Sym2 V))) =
      (s(x,y) ::ₘ (P.edges:Multiset (Sym2 V))) + (s(x,v) ::ₘ s(v,y) ::ₘ (Q.edges:Multiset (Sym2 V)))
    simp only [←Multiset.singleton_add]
    ac_rfl
  intro R e
  have countEdge (c : Cycle G) : (c.edges : Multiset (Sym2 V)).count e = if e∈c.edges then 1 else 0 := by
    by_cases h : e∈c.edges
    · rw [if_pos h]
      exact Multiset.count_eq_one_of_mem c.isCycle.isTrail.edges_nodup h
    · exact (Multiset.count_eq_zero.mpr h).trans (if_neg h).symm
  have addOne (c : Cycle G) (S : Multiset (Cycle G)) :
      ((c ::ₘ S).filter fun z => e∈z.edges).card =
        (if e∈c.edges then 1 else 0) + (S.filter fun z => e∈z.edges).card := by
    by_cases h : e∈c.edges <;> simp [h,Nat.add_comm]
  have val := congrArg (Multiset.count e) equal
  simp only [Multiset.count_add, countEdge] at val
  simp only [addOne,← Nat.add_assoc,val]
end LongCycleRedistribution

/- Walecki's decomposition of an odd complete graph, adapted from the accepted
proof of AlspachConjecture.alspach_conjecture.variants.long_cycles.R1.H1. -/
namespace LongCycleRedistribution
open SimpleGraph AlspachConjecture
set_option maxHeartbeats 2500000 in
theorem all_hamilton :
  ∀ (n : ℕ), Odd n → 5 ≤ n → ∀ m : Multiset ℕ,
    (∀ x ∈ m, x = n) → m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m := by
  let walkTo {V : Type} {G : SimpleGraph V} (f : ℕ → V) (N : ℕ)
      (h : ∀ t, t < N → G.Adj (f t) (f (t + 1))) (m : ℕ) : m ≤ N → G.Walk (f 0) (f m) :=
    Nat.rec (motive := fun j => j ≤ N → G.Walk (f 0) (f j)) (fun _ => Walk.nil)
      (fun j prev hj => (prev (by omega)).concat (h j (by omega))) m
  have walkTo_zero {V : Type} {G : SimpleGraph V} (f : ℕ → V) (N : ℕ)
      (h : ∀ t, t < N → G.Adj (f t) (f (t + 1))) (hm : 0 ≤ N) :
      walkTo f N h 0 hm = Walk.nil := rfl
  have walkTo_succ {V : Type} {G : SimpleGraph V} (f : ℕ → V) (N : ℕ)
      (h : ∀ t, t < N → G.Adj (f t) (f (t + 1))) (m : ℕ) (hm : m+1 ≤ N) :
      walkTo f N h (m+1) hm = (walkTo f N h m (by omega)).concat (h m (by omega)) := rfl

  have walkTo_support {V : Type} {G : SimpleGraph V} (f : ℕ → V) (N : ℕ)
      (h : ∀ t, t < N → G.Adj (f t) (f (t + 1))) (m : ℕ) (hm : m ≤ N) :
      (walkTo f N h m hm).support = (List.range (m + 1)).map f := by
    induction m with
    | zero => simp [walkTo_zero]
    | succ m ih =>
      rw [walkTo_succ f N h m hm, Walk.support_concat, ih (by omega), List.range_succ (n := m + 1), List.map_append]
      simp

  have walkTo_edges {V : Type} {G : SimpleGraph V} (f : ℕ → V) (N : ℕ)
      (h : ∀ t, t < N → G.Adj (f t) (f (t + 1))) (m : ℕ) (hm : m ≤ N) :
      (walkTo f N h m hm).edges = (List.range m).map (fun t => s(f t, f (t + 1))) := by
    induction m with
    | zero => simp [walkTo_zero]
    | succ m ih =>
      rw [walkTo_succ f N h m hm, Walk.edges_concat, ih (by omega), List.range_succ, List.map_append]
      simp

  have walkTo_length {V : Type} {G : SimpleGraph V} (f : ℕ → V) (N : ℕ)
      (h : ∀ t, t < N → G.Adj (f t) (f (t + 1))) (m : ℕ) (hm : m ≤ N) :
      (walkTo f N h m hm).length = m := by
    induction m with
    | zero => simp [walkTo_zero]
    | succ m ih => rw [walkTo_succ f N h m hm, Walk.length_concat, ih (by omega)]


  let wal (k i t : ℕ) : ℕ :=
    if 2 * k ≤ t then 2 * k
    else if t % 2 = 1 then i + (t + 1) / 2
    else if t / 2 ≤ i then i - t / 2
    else i + 2 * k - t / 2

  have wal_lt (k i t : ℕ) (hi : i < k) : wal k i t < 2 * k + 1 := by
    unfold wal
    split_ifs <;> omega

  have wal_inj (k i t u : ℕ) (hi : i < k) (ht : t ≤ 2 * k) (hu : u ≤ 2 * k)
      (h : wal k i t = wal k i u) : t = u := by
    unfold wal at h
    split_ifs at h <;> omega


  let col (k a b : ℕ) : ℕ :=
    if a = 2 * k then (if b < k then b else b - k)
    else if b = 2 * k then (if a < k then a else a - k)
    else if a + b < 2 * k then (a + b) / 2
    else (a + b - 2 * k) / 2

  have col_comm (k a b : ℕ) : col k a b = col k b a := by
    unfold col
    split_ifs <;> omega

  have col_step (k i t : ℕ) (hi : i < k) (ht : t < 2 * k) :
      col k (wal k i t) (wal k i (t + 1)) = i := by
    unfold col wal
    split_ifs <;> omega

  have col_close (k i : ℕ) (hi : i < k) :
      col k (wal k i (2 * k)) (wal k i 0) = i := by
    unfold col wal
    split_ifs <;> omega


  let wv (k : ℕ) (i : Fin k) (t : ℕ) : Fin (2 * k + 1) := ⟨wal k i t, wal_lt k i t i.2⟩

  have wv_inj (k : ℕ) (i : Fin k) (t u : ℕ) (ht : t ≤ 2 * k) (hu : u ≤ 2 * k)
      (h : wv k i t = wv k i u) : t = u :=
    wal_inj k i t u i.2 ht hu (congrArg Fin.val h)

  have wv_adj (k : ℕ) (i : Fin k) :
      ∀ t, t < 2 * k → (completeGraph (Fin (2 * k + 1))).Adj (wv k i t) (wv k i (t + 1)) := by
    intro t ht
    rw [completeGraph_eq_top, top_adj]
    intro h
    have := wv_inj k i t (t + 1) (by omega) (by omega) h
    omega

  have wv_close (k : ℕ) (hk : 1 ≤ k) (i : Fin k) :
      (completeGraph (Fin (2 * k + 1))).Adj (wv k i (2 * k)) (wv k i 0) := by
    rw [completeGraph_eq_top, top_adj]
    intro h
    have := wv_inj k i (2 * k) 0 le_rfl (by omega) h
    omega


  let hpath (k : ℕ) (i : Fin k) :
      (completeGraph (Fin (2 * k + 1))).Walk (wv k i 0) (wv k i (2 * k)) :=
    walkTo (wv k i) (2 * k) (wv_adj k i) (2 * k) le_rfl


  let cyc (k : ℕ) (hk : 1 ≤ k) (i : Fin k) : SimpleGraph.Cycle (completeGraph (Fin (2 * k + 1))) := {
    base := wv k i (2 * k)
    walk := Walk.cons (wv_close k hk i) (hpath k i)
    isCycle := by
      rw [Walk.cons_isCycle_iff]
      constructor
      · rw [Walk.isPath_def]
        dsimp only [hpath]
        rw [walkTo_support]
        apply List.Nodup.map_on
        · intro x hx y hy hxy
          rw [List.mem_range] at hx hy
          exact wv_inj k i x y (by omega) (by omega) hxy
        · exact List.nodup_range
      · dsimp only [hpath]
        rw [walkTo_edges, List.mem_map]
        rintro ⟨t, ht, he⟩
        rw [List.mem_range] at ht
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := wv_inj k i t (2 * k) (by omega) le_rfl h1
          omega
        · have h3 := wv_inj k i t 0 (by omega) (by omega) h1
          have h4 := wv_inj k i (t + 1) (2 * k) (by omega) le_rfl h2
          omega

  }

  have cyc_edges (k : ℕ) (hk : 1 ≤ k) (i : Fin k) :
      (cyc k hk i).edges = s(wv k i (2 * k), wv k i 0) ::
        (List.range (2 * k)).map (fun t => s(wv k i t, wv k i (t + 1))) := by
    simp only [SimpleGraph.Cycle.edges, cyc, Walk.edges_cons, hpath, walkTo_edges]

  have cyc_length (k : ℕ) (hk : 1 ≤ k) (i : Fin k) : (cyc k hk i).length = 2 * k + 1 := by
    simp only [SimpleGraph.Cycle.length, cyc, Walk.length_cons, hpath, walkTo_length]


  let colS (k : ℕ) : Sym2 (Fin (2 * k + 1)) → ℕ :=
    Sym2.lift ⟨fun a b => col k a b, fun a b => col_comm k a b⟩

  have colS_of_mem (k : ℕ) (hk : 1 ≤ k) (i : Fin k) (e : Sym2 (Fin (2 * k + 1)))
      (he : e ∈ (cyc k hk i).edges) : colS k e = i := by
    rw [cyc_edges k hk i, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨t, ht, rfl⟩
    · simp only [colS, Sym2.lift_mk]
      exact col_close k i i.2
    · rw [List.mem_range] at ht
      simp only [colS, Sym2.lift_mk]
      exact col_step k i t i.2 ht

  have cyc_nodup (k : ℕ) (hk : 1 ≤ k) (i : Fin k) : (cyc k hk i).edges.Nodup :=
    (cyc k hk i).isCycle.edges_nodup

  have choose_two_odd (k : ℕ) : (2 * k + 1).choose 2 = k * (2 * k + 1) := by
    rw [Nat.choose_two_right, show (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring, Nat.mul_div_cancel_left _ (by norm_num)]
  intro n hn hn5 m hm hsum
  obtain ⟨k, rfl⟩ := hn
  have hk : 1 ≤ k := by omega
  have hm' : m = Multiset.replicate k (2 * k + 1) := by
    have h1 : m = Multiset.replicate (Multiset.card m) (2 * k + 1) :=
      Multiset.eq_replicate.mpr ⟨rfl, hm⟩
    have h2 : Multiset.card m = k := by
      rw [h1, Multiset.sum_replicate, smul_eq_mul, choose_two_odd] at hsum
      exact Nat.eq_of_mul_eq_mul_right (by omega) hsum
    rw [h1, h2]
  refine ⟨(Finset.univ : Finset (Fin k)).val.map (cyc k hk), ?_, ?_⟩
  · intro e he
    classical
    -- every edge lies on some cycle, by counting
    have hex : ∃ i, e ∈ (cyc k hk i).edges := by
      let S : Fin k → Finset (Sym2 (Fin (2 * k + 1))) := fun i => (cyc k hk i).edges.toFinset
      have hsub : Finset.univ.biUnion S ⊆ (completeGraph (Fin (2 * k + 1))).edgeFinset := by
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨i, -, hx⟩ := hx
        rw [List.mem_toFinset] at hx
        rw [mem_edgeFinset]
        exact Walk.edges_subset_edgeSet _ hx
      have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro x hxi hxj
        rw [List.mem_toFinset] at hxi hxj
        apply hij
        apply Fin.ext
        rw [← colS_of_mem k hk i x hxi, ← colS_of_mem k hk j x hxj]
      have hcard : (Finset.univ.biUnion S).card = k * (2 * k + 1) := by
        rw [Finset.card_biUnion hdisj]
        have : ∀ i, (S i).card = 2 * k + 1 := by
          intro i
          simp only [S]
          rw [List.toFinset_card_of_nodup (cyc_nodup k hk i), SimpleGraph.Cycle.edges,
            Walk.length_edges]
          exact cyc_length k hk i
        simp [this]
      have hcardE : (completeGraph (Fin (2 * k + 1))).edgeFinset.card = k * (2 * k + 1) := by
        rw [← choose_two_odd]
        convert card_edgeFinset_top_eq_card_choose_two (V := Fin (2 * k + 1)) using 1
        simp
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcardE])
      have he' : e ∈ Finset.univ.biUnion S := by
        rw [heq]
        convert he
      rw [Finset.mem_biUnion] at he'
      obtain ⟨i, -, hi⟩ := he'
      exact ⟨i, List.mem_toFinset.mp hi⟩
    obtain ⟨i0, hi0⟩ := hex
    rw [Multiset.filter_map, Multiset.card_map, Multiset.card_eq_one]
    refine ⟨i0, ?_⟩
    rw [Multiset.Nodup.ext (Multiset.Nodup.filter _ Finset.univ.nodup) (Multiset.nodup_singleton _)]
    intro i
    simp only [Multiset.mem_filter, Finset.mem_val, Finset.mem_univ, true_and,
      Multiset.mem_singleton, Function.comp]
    constructor
    · intro hi
      apply Fin.ext
      rw [← colS_of_mem k hk i e hi, ← colS_of_mem k hk i0 e hi0]
    · rintro rfl
      exact hi0
  · rw [hm', lengths, Multiset.map_map]
    have : (SimpleGraph.Cycle.length ∘ cyc k hk) = fun _ => 2 * k + 1 := by
      funext i
      exact cyc_length k hk i
    rw [this, Multiset.map_const']
    simp

end LongCycleRedistribution

open SimpleGraph AlspachConjecture
namespace AlspachLongFinite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem checked_rows (n : ℕ) (hn : 0 < n) (tab : List (List ℕ × List (List ℕ))) (keys : List (List ℕ)) :
    let vertex (a : ℕ) : Fin n := ⟨a % n, Nat.mod_lt _ hn⟩
    let code (xs : List ℕ) : Fin n × List (Fin n) :=
      (vertex (xs.headD 0), xs.tail.map vertex)
    let arcs (a b : Fin n) (l : List (Fin n)) := (a :: l).zip (l ++ [b])
    let chain (a b : Fin n) (l : List (Fin n)) := (arcs a b l).all fun p => p.1 != p.2
    let good (c : Fin n × List (Fin n)) :=
      chain c.1 c.1 c.2 && decide ((c.2 ++ [c.1]).Nodup) && decide (3 ≤ c.2.length + 1)
    let key (p : Fin n × Fin n) := Nat.pair (min p.1.val p.2.val) (max p.1.val p.2.val)
    let bitmap (ps : List (Fin n × Fin n)) :=
      ps.foldr (fun p rest => (1 <<< key p) ||| rest) 0
    let pack (cs : List (Fin n × List (Fin n))) : Option ℕ :=
      cs.foldr (fun c r => r.bind fun rest =>
        let bits := bitmap (arcs c.1 c.1 c.2)
        if good c && (bits &&& rest == 0) then some (bits ||| rest) else none) (some 0)
    let full := bitmap ((List.finRange n).flatMap fun a =>
      ((List.finRange n).filter (a < ·)).map (fun b => (a,b)))
    let rowOK (row : List ℕ × List (List ℕ)) :=
      let cs := row.2.map code
      (pack cs == some full) && (cs.map (fun c => c.2.length + 1) == row.1)
    tab.map Prod.fst=keys → tab.all rowOK=true → ∀ xs ∈ keys,
      ∃ C : Multiset (Cycle (completeGraph (Fin n))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro vertex code arcs chain good key bitmap pack full rowOK cover valid xs membership
  have arcStep (a b x : Fin n) (xs : List (Fin n)) :
      arcs a b (x :: xs) = (a,x) :: arcs x b xs := rfl
  have chainStep (a b x : Fin n) (xs : List (Fin n)) :
      chain a b (x :: xs) = ((a != x) && chain x b xs) := rfl
  have walk (a b : Fin n) (l : List (Fin n)) (ok : chain a b l = true) :
      ∃ w : (completeGraph (Fin n)).Walk a b, w.length = l.length+1 ∧
        w.support = a :: (l ++ [b]) ∧ w.edges = (arcs a b l).map (fun p => s(p.1,p.2)) := by
    induction l generalizing a with
    | nil =>
      have adj : a ≠ b := by simpa [chain,arcs] using ok
      exact ⟨.cons adj .nil,rfl,rfl,rfl⟩
    | cons x xs ih =>
      rw [chainStep,Bool.and_eq_true] at ok
      obtain ⟨w,wl,ws,we⟩ := ih x ok.2
      have adj : a ≠ x := by simpa using ok.1
      refine ⟨.cons adj w, ?_, ?_, ?_⟩
      · simp [wl]
      · simp [ws]
      · simp [we,arcStep]
  have cycleOf (c : Fin n × List (Fin n)) (h : good c = true) :
      ∃ z : Cycle (completeGraph (Fin n)), z.length = c.2.length+1 ∧
        z.edges = (arcs c.1 c.1 c.2).map (fun p => s(p.1,p.2)) := by
    have facts := Bool.and_eq_true_iff.mp h
    have hface := Bool.and_eq_true_iff.mp facts.1
    obtain ⟨w,wl,ws,we⟩ := walk c.1 c.1 c.2 hface.1
    refine ⟨⟨c.1,w,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩⟩,wl,we⟩
    · apply (Walk.isPath_def _).mpr
      rw [Walk.support_tail_of_not_nil _ (by simp [← Walk.length_eq_zero_iff,wl]),ws]
      simpa using of_decide_eq_true hface.2
    · rw [wl]
      exact of_decide_eq_true facts.2
  have key_iff (p q : Fin n × Fin n) : key p = key q ↔ s(p.1,p.2) = s(q.1,q.2) := by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [key,Nat.pair_eq_pair,Sym2.eq_iff,Fin.ext_iff]
    omega
  have readBitmap (ps : List (Fin n × Fin n)) (q : Fin n × Fin n) :
      (bitmap ps).testBit (key q) = true ↔ s(q.1,q.2) ∈ ps.map (fun p => s(p.1,p.2)) := by
    induction ps with
    | nil => simp [bitmap]
    | cons p ps ih =>
      change ((1 <<< key p) ||| bitmap ps).testBit (key q) = true ↔ _
      rw [Nat.testBit_or,Bool.or_eq_true_iff]
      have bit : (1 <<< key p).testBit (key q) = decide (key p = key q) := by
        rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
      rw [bit,decide_eq_true_eq,key_iff,ih,List.map_cons,List.mem_cons]
      exact or_congr_left eq_comm
  have packed (cs : List (Fin n × List (Fin n))) (k : ℕ) (hc : pack cs = some k) :
      ∃ C : Multiset (Cycle (completeGraph (Fin n))), lengths C = ((cs.map fun c => c.2.length+1) : List ℕ) ∧
        ∀ q : Fin n × Fin n, (C.filter fun c => s(q.1,q.2) ∈ c.edges).card =
          (k.testBit (key q)).toNat := by
    classical
    induction cs generalizing k with
    | nil =>
      have z : k = 0 := (Option.some.inj (show (some 0 : Option ℕ) = some k from hc)).symm
      exact ⟨0,rfl,fun q => by simp [z]⟩
    | cons c cs ih =>
      change (pack cs).bind (fun rest =>
        let bits := bitmap (arcs c.1 c.1 c.2)
        if good c && (bits &&& rest == 0) then some (bits ||| rest) else none) = some k at hc
      cases h : pack cs with
      | none => simp [h] at hc
      | some r =>
        let bits := bitmap (arcs c.1 c.1 c.2)
        have facts : (good c = true ∧ bits &&& r = 0) ∧ bits ||| r = k := by
          simpa [h,bits] using hc
        obtain ⟨⟨cgood,dis⟩,get'⟩ := facts
        obtain ⟨z,zl,ze⟩ := cycleOf c cgood
        obtain ⟨C,lens,count⟩ := ih r h
        refine ⟨z ::ₘ C,?_,?_⟩
        · simpa [lengths,zl] using congrArg (Multiset.cons (c.2.length+1)) lens
        · intro q
          have mem : s(q.1,q.2) ∈ z.edges ↔ bits.testBit (key q) = true := by
            rw [ze]
            exact (readBitmap _ _).symm
          have distinct := congrArg (fun a : ℕ => a.testBit (key q)) dis
          rw [← get',Nat.testBit_or]
          by_cases own : bits.testBit (key q) = true
          · have zero : r.testBit (key q) = false := by simpa [own] using distinct
            rw [Multiset.filter_cons_of_pos (p:=fun v : Cycle (completeGraph (Fin n)) => s(q.1,q.2) ∈ v.edges) C (mem.mpr own),Multiset.card_cons,count]
            simp [own,zero]
          · rw [Multiset.filter_cons_of_neg (p:=fun v : Cycle (completeGraph (Fin n)) => s(q.1,q.2) ∈ v.edges) C (fun e => own (mem.mp e)),count]
            simp [own]
  have fullHasLt (a b : Fin n) (hab : a < b) : full.testBit (key (a,b)) = true := by
    apply (readBitmap _ _).mpr
    apply List.mem_map.mpr
    refine ⟨(a,b),List.mem_flatMap.mpr ⟨a,by simp,?_⟩,rfl⟩
    exact List.mem_map.mpr ⟨b,by simp [hab],rfl⟩
  have fullHas (a b : Fin n) (hab : a ≠ b) : full.testBit (key (a,b)) = true := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact fullHasLt _ _ h
    · simpa [key,min_comm,max_comm] using fullHasLt b a h
  rw [← cover,List.mem_map] at membership
  obtain ⟨⟨ds,paths⟩,hin,hds⟩ := membership
  change ds = xs at hds
  have ok := List.all_eq_true.mp valid _ hin
  have facts : pack (paths.map code) = some full ∧
      (paths.map code).map (fun c => c.2.length+1) = xs := by
    rw [← hds]
    simpa [rowOK] using ok
  obtain ⟨C,hl,count⟩ := packed _ _ facts.1
  refine ⟨C,?_,hl.trans (congrArg (fun l : List ℕ => (l : Multiset ℕ)) facts.2)⟩
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    intro he
    have hab : a ≠ b := SimpleGraph.mem_edgeFinset.mp he
    simpa [fullHas a b hab] using count (a,b)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem fast_keys (n lo total : ℕ) (hlo : 0 < lo) (keys : List (List ℕ))
    (good : ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin n))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ)) :
    let parts : ℕ → ℕ → ℕ → List (List ℕ) := fun depth =>
      Nat.rec (fun _ t => if t=0 then [[]] else []) (fun _ prev low t =>
        if t=0 then [[]] else
          ((List.range (min n (t/2)+1-low)).flatMap fun j =>
            let d := low+j
            (prev d (t-d)).map (d :: ·)) ++ (if low ≤ t ∧ t ≤ n then [[t]] else [])) depth
    keys=parts (total/lo) lo total → ∀ m : Multiset ℕ, (∀ k∈m,lo ≤ k ∧ k ≤ n) → m.sum=total →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))), IsCycleDecomposition _ C ∧ lengths C=m := by
  intro parts cover m bounds budget
  have sound (fuel low t : ℕ) (ys : List ℕ) (hl : 0 < low) (sorted : ys.Pairwise (·≤·))
      (hb : ∀k∈ys, low ≤ k ∧ k ≤ n) (hs : ys.sum=t) (len : ys.length ≤ fuel) : ys∈parts fuel low t := by
    induction fuel generalizing low t ys with
    | zero =>
      cases ys with
      | nil =>
        have z : t=0 := by simpa using hs.symm
        simp [parts,z]
      | cons d ds => simp at len
    | succ fuel ih =>
      cases ys with
      | nil => simp_all [parts]
      | cons d ds =>
        have bd := hb d (List.mem_cons_self ..)
        have rest : ds.length ≤ fuel := by simpa using len
        have weight : d+ds.sum=t := by simpa using hs
        have pos : t≠0 := by omega
        change d::ds ∈ (if t=0 then [[]] else _ ++ _)
        rw [if_neg pos, List.mem_append]
        cases ds with
        | nil =>
          right
          have eq : d=t := by simpa using weight
          subst t
          simp [bd.1,bd.2]
        | cons e es =>
          left
          obtain ⟨before,later⟩ := List.pairwise_cons.mp sorted
          have de : d ≤ e := before e (List.mem_cons_self ..)
          have sum : d+(e+es.sum)=t := by simpa only [List.sum_cons] using weight
          let j := d-low
          have dj : low+j=d := by dsimp [j]; omega
          apply List.mem_flatMap.mpr
          refine ⟨j,List.mem_range.mpr (by dsimp [j]; omega),?_⟩
          dsimp only
          rw [dj]
          exact List.mem_map.mpr ⟨e::es, ih d (t-d) _ (by omega) later
            (fun k h => ⟨before k h,(hb k (List.mem_cons_of_mem _ h)).2⟩) (by omega) rest,rfl⟩
  let xs := m.sort (·≤·)
  have eqm : (xs : Multiset ℕ)=m := Multiset.sort_eq ..
  have sum : xs.sum=total := by
    convert budget using 1
    exact congrArg Multiset.sum eqm
  have bound (k : ℕ) (hk : k∈xs) := bounds k (by simpa [xs] using hk)
  have weight (ys : List ℕ) (yes : ∀k∈ys,lo ≤ k) : ys.length*lo ≤ ys.sum := by
    induction ys with
    | nil => simp
    | cons d ds ih =>
      have head := yes d (List.mem_cons_self ..)
      have tail := ih (fun k h => yes k (List.mem_cons_of_mem _ h))
      simp only [List.length_cons,Nat.add_mul,one_mul,List.sum_cons]
      omega
  have len : xs.length ≤ total/lo := (Nat.le_div_iff_mul_le hlo).mpr (sum ▸ weight xs (fun k h => (bound k h).1))
  have hit := sound _ lo total xs hlo (Multiset.pairwise_sort ..) bound sum len
  rw [← cover] at hit
  obtain ⟨C,hC,he⟩ := good xs hit
  exact ⟨C,hC,he.trans eqm⟩

theorem together {α : Type} {P : α→Prop} {S T : List α} (hS : ∀ x∈S, P x) (hT : ∀x∈T, P x) :
    ∀x∈S++T,P x :=
  fun x hx => (List.mem_append.mp hx).elim (hS x) (hT x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem table_sound (n lo total : ℕ) (hn : 0 < n) (hlo : 0 < lo)
    (tab : List (List ℕ × List (List ℕ))) :
    let vertex (a : ℕ) : Fin n := ⟨a % n, Nat.mod_lt _ hn⟩
    let code (xs : List ℕ) : Fin n × List (Fin n) :=
      (vertex (xs.headD 0), xs.tail.map vertex)
    let arcs (a b : Fin n) (l : List (Fin n)) := (a :: l).zip (l ++ [b])
    let chain (a b : Fin n) (l : List (Fin n)) := (arcs a b l).all fun p => p.1 != p.2
    let good (c : Fin n × List (Fin n)) :=
      chain c.1 c.1 c.2 && decide ((c.2 ++ [c.1]).Nodup) && decide (3 ≤ c.2.length + 1)
    let key (p : Fin n × Fin n) := Nat.pair (min p.1.val p.2.val) (max p.1.val p.2.val)
    let bitmap (ps : List (Fin n × Fin n)) :=
      ps.foldr (fun p rest => (1 <<< key p) ||| rest) 0
    let pack (cs : List (Fin n × List (Fin n))) : Option ℕ :=
      cs.foldr (fun c r => r.bind fun rest =>
        let bits := bitmap (arcs c.1 c.1 c.2)
        if good c && (bits &&& rest == 0) then some (bits ||| rest) else none) (some 0)
    let full := bitmap ((List.finRange n).flatMap fun a =>
      ((List.finRange n).filter (a < ·)).map (fun b => (a,b)))
    let rowOK (row : List ℕ × List (List ℕ)) :=
      let cs := row.2.map code
      (pack cs == some full) && (cs.map (fun c => c.2.length + 1) == row.1)
    let parts : ℕ → ℕ → ℕ → List (List ℕ) := fun depth =>
      Nat.rec (fun _ t => if t=0 then [[]] else []) (fun _ prev low t =>
        if t=0 then [[]] else
          ((List.range (min n (t/2)+1-low)).flatMap fun j =>
            let d := low+j
            (prev d (t-d)).map (d :: ·)) ++ (if low ≤ t ∧ t ≤ n then [[t]] else [])) depth
    tab.map Prod.fst = parts (total/lo) lo total → tab.all rowOK = true →
    ∀ m : Multiset ℕ, (∀ k ∈ m, lo ≤ k ∧ k ≤ n) → m.sum = total →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m := by
  intro vertex code arcs chain good key bitmap pack full rowOK parts cover valid m bounds hsum
  exact fast_keys n lo total hlo (tab.map Prod.fst)
    (checked_rows n hn tab _ rfl valid) cover m bounds hsum

end AlspachLongFinite

open SimpleGraph AlspachConjecture

namespace AlspachLongFinite

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem complete_5 (m : Multiset ℕ) (hb : ∀ k ∈ m, 5 ≤ k ∧ k ≤ 5)
    (hs : m.sum = 10) : ∃ C : Multiset (Cycle (completeGraph (Fin 5))),
      IsCycleDecomposition (completeGraph (Fin 5)) C ∧ lengths C = m := by
  let tab : List (List ℕ × List (List ℕ)) := [
    ([5,5],[[4,0,3,1,2],[4,1,0,2,3]]) ]
  exact table_sound 5 5 10 (by decide) (by decide) tab
    (by decide +kernel) (by decide +kernel) m hb hs

end AlspachLongFinite

open SimpleGraph AlspachConjecture

namespace AlspachLongFinite

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem complete_7 (m : Multiset ℕ) (hb : ∀ k ∈ m, 6 ≤ k ∧ k ≤ 7)
    (hs : m.sum = 21) : ∃ C : Multiset (Cycle (completeGraph (Fin 7))),
      IsCycleDecomposition (completeGraph (Fin 7)) C ∧ lengths C = m := by
  let tab : List (List ℕ × List (List ℕ)) := [
    ([7,7,7],[[6,0,5,1,4,2,3],[6,1,0,2,5,3,4],[6,2,1,3,0,4,5]]) ]
  exact table_sound 7 6 21 (by decide) (by decide) tab
    (by decide +kernel) (by decide +kernel) m hb hs

end AlspachLongFinite

open SimpleGraph AlspachConjecture

namespace AlspachLongFinite

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem complete_9 (m : Multiset ℕ) (hb : ∀ k ∈ m, 7 ≤ k ∧ k ≤ 9)
    (hs : m.sum = 36) : ∃ C : Multiset (Cycle (completeGraph (Fin 9))),
      IsCycleDecomposition (completeGraph (Fin 9)) C ∧ lengths C = m := by
  let tab : List (List ℕ × List (List ℕ)) := [
    ([7,7,7,7,8],[[4,6,3,0,7,1,5],[8,2,4,7,3,5,0],[6,2,7,5,8,3,1],[1,4,8,7,6,0,2],[8,6,5,2,3,4,0,1]]),
    ([9,9,9,9],[[4,0,7,1,5,8,6,3,2],[6,2,0,1,3,7,8,4,5],[6,1,2,8,3,0,5,7,4],[2,7,6,0,8,1,4,3,5]]) ]
  exact table_sound 9 7 36 (by decide) (by decide) tab
    (by decide +kernel) (by decide +kernel) m hb hs

end AlspachLongFinite

open SimpleGraph AlspachConjecture

namespace AlspachLongFinite

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem complete_11 (m : Multiset ℕ) (hb : ∀ k ∈ m, 8 ≤ k ∧ k ≤ 11)
    (hs : m.sum = 55) : ∃ C : Multiset (Cycle (completeGraph (Fin 11))),
      IsCycleDecomposition (completeGraph (Fin 11)) C ∧ lengths C = m := by
  let tab : List (List ℕ × List (List ℕ)) := [
    ([8,8,8,9,11,11],[[3,7,2,8,4,9,5,10],[1,4,10,0,8,3,6,9],[1,2,9,7,10,6,5,0],[7,6,0,3,2,4,5,8,1],[6,8,9,3,5,1,10,2,0,7,4],[2,5,7,8,10,9,0,4,3,1,6]]),
    ([8,8,8,10,10,11],[[1,4,5,7,3,6,0,10],[2,4,9,5,0,8,1,6],[9,2,7,10,5,3,4,8],[2,10,8,6,5,1,9,7,0,3],[8,2,1,0,4,10,3,9,6,7],[9,10,6,4,7,1,3,8,5,2,0]]),
    ([8,8,9,9,10,11],[[7,0,4,2,8,10,5,1],[10,9,7,4,1,3,8,6],[6,3,2,9,0,10,7,5,4],[3,7,2,5,8,0,1,6,9],[1,8,9,5,6,2,0,3,4,10],[1,9,4,8,7,6,0,5,3,10,2]]),
    ([8,8,9,10,10,10],[[6,0,4,5,10,9,3,7],[8,6,1,10,7,9,2,0],[2,1,8,10,6,4,9,5,3],[7,4,8,9,0,5,2,10,3,1],[7,2,6,5,1,0,10,4,3,8],[9,6,3,0,7,5,8,2,4,1]]),
    ([8,9,9,9,9,11],[[4,9,0,8,7,1,10,3],[6,4,1,0,10,7,3,2,5],[8,5,1,2,9,10,6,7,4],[8,9,7,0,6,3,5,10,2],[3,8,6,1,9,5,4,2,0],[1,8,10,4,0,5,7,2,6,9,3]]),
    ([8,9,9,9,10,10],[[2,0,6,10,3,9,1,7],[0,7,4,9,2,6,5,8,10],[0,9,6,8,2,5,1,3,4],[0,1,10,4,5,7,9,8,3],[5,3,6,4,2,1,8,7,10,9],[0,8,4,1,6,7,3,2,10,5]]),
    ([9,9,9,9,9,10],[[6,4,5,1,3,10,7,8,9],[2,10,9,3,4,0,5,6,7],[1,2,4,7,0,10,8,3,6],[1,8,6,10,5,2,3,0,9],[0,1,4,9,7,3,5,8,2],[6,0,8,4,10,1,7,5,9,2]]),
    ([11,11,11,11,11],[[0,1,9,2,8,3,7,4,6,5,10],[1,2,0,3,9,4,8,5,7,6,10],[2,3,1,4,0,5,9,6,8,7,10],[3,4,2,5,1,6,0,7,9,8,10],[4,5,3,6,2,7,1,8,0,9,10]]) ]
  exact table_sound 11 8 55 (by decide) (by decide) tab
    (by decide +kernel) (by decide +kernel) m hb hs

end AlspachLongFinite

open SimpleGraph AlspachConjecture

namespace AlspachLongFinite

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem complete_13 (m : Multiset ℕ) (hb : ∀ k ∈ m, 9 ≤ k ∧ k ≤ 13)
    (hs : m.sum = 78) : ∃ C : Multiset (Cycle (completeGraph (Fin 13))),
      IsCycleDecomposition (completeGraph (Fin 13)) C ∧ lengths C = m := by
  let rows : List (List ℕ × List ℕ) := [
    ([9,9,9,9,9,9,11,13],[9046678929514,9999966646341,12163390575876,6676535416196,2516957794631,2244288584804,3774766462015820,7325421698118945036]),
    ([9,9,9,9,9,9,12,12],[5715871894604,3586635530377,2483770594401,5646848337216,3722670318628,8830865216836,363885582069636481,399696816488285352]),
    ([9,9,9,9,9,10,10,13],[11100751922472,415683028171,322492893413,3337564227847,12174256774344,320142904131652,358591350612075,7099973470480803843]),
    ([9,9,9,9,9,10,11,12],[1278100966407,2582758165736,13200827518217,7870564630665,13581827713060,143289879671051,8279465634309314,228602933203573896]),
    ([9,9,9,9,9,11,11,11],[3505947476328,13203977641028,6600538719530,10318734656612,5888502956170,2571937348065419,4756561668181313,256405298028677]),
    ([9,9,9,9,10,10,10,12],[3510402162695,8874576877803,12267842575497,1242733480169,13230823024998,179263479548297,74090576910475,299806213929013318]),
    ([9,9,9,9,10,10,11,11],[10076232713290,2509745820995,4510052259206,12267634760812,389402444472327,143146270044170,4820645597845836,3420936292577344]),
    ([9,9,9,10,10,10,10,11],[1519650934027,207513521316,12311828239588,224438952043623,79405398560106,40963325404170,216981861343556,8238721560481889]),
    ([9,9,9,12,13,13,13],[4651723468096,8865121183779,5643628218475,370598301582503138,2499533226882737508,3647150751654948870,1491087306554186946]),
    ([9,9,10,10,10,10,10,10],[5877897766156,4777188926536,394868868284483,81573484470277,216954942104940,40960041093260,212287588958536,252900665338216]),
    ([9,9,10,11,13,13,13],[11239136821318,13582977892386,429987704507745,9265727631628576,2606670635352555909,8077639220106240161,6023707554387077131]),
    ([9,9,10,12,12,13,13],[3309578853580,12176401113290,147513941270816,299607030892630178,48598664207536230,12975227870091779116,11785994073945420033]),
    ([9,9,11,11,12,13,13],[219220872232,12403905731714,13587941161966858,10563387579763848,228570986974413991,80054389725993098,183742928322404740]),
    ([9,9,11,12,12,12,13],[11380765962272,11202423164196,10146439366913186,366031037316403564,146722139105636645,181414335858583846,10423876178605705323]),
    ([9,9,12,12,12,12,12],[6977343462732,2474079785251,397513180048535779,299636025847950342,361662510425997414,292782361981035843,442871296655655234]),
    ([9,10,10,10,13,13,13],[4675115069635,152840950582604,11042599251141,292539051715622,146588277861951713,9406026557039191169,434993292555522377]),
    ([9,10,10,11,12,13,13],[9013125546211,365084341771424,215816750670049,1130720011660483,182441078904204419,9627886981873992868,8506572134215065636]),
    ([9,10,10,12,12,12,13],[2416323103752,398095191021860,392843687496064,229977264652191780,48662195691757706,299678879079071937,5800998140114115972]),
    ([9,10,11,11,11,13,13],[10072102345832,144386439807010,4715054938269064,4506975512768683,430194975347906,3505074856295208198,8156134581266128901]),
    ([9,10,11,11,12,12,13],[353408226408,365348547366983,391473595156583,6831269375780903,362936947110581283,152183691199709222,9488317063137243201]),
    ([9,10,11,12,12,12,12],[8046701192193,188094136594662,433354785893605,189153528435322145,80266934435905637,261316875610394976,292745155691186470]),
    ([9,11,11,11,11,12,13],[5748949001323,4763362683846818,9077818395001957,5991384933806086,1456139946532034,193697946589537636,10557779346292181320]),
    ([9,11,11,11,12,12,12],[5845719983211,4763362683846818,9077818395001957,1456139946532034,329930604571630666,193697946589537636,188386237834407942]),
    ([10,10,10,10,12,13,13],[322307275066440,144214641115170,141089716777131,13472584008898,254879205771550725,4653702759363948776,3505074856295208198]),
    ([10,10,10,11,11,13,13],[144214641115170,141093166619013,13472584008898,10321266018061384,7964975180357637,4653702759363948776,3505074856295208198]),
    ([10,10,10,11,12,12,13],[148855089070242,189158150972772,45504373300418,5886923777313995,290490188374017125,191518578958217222,10557787834221300040]),
    ([10,10,10,12,12,12,12],[148855089070242,187230554501126,45504373300418,290490188374017125,188381802171272395,329930869830814024,193697946589768708]),
    ([10,10,11,11,11,12,13],[183966603682923,187230554501126,4763362683846818,9077818395001957,1456139946532034,193697946589537636,10557779346292181320]),
    ([10,10,11,11,12,12,12],[148855083870213,187063039461483,9077818395001957,1456139946532034,329930604571630666,78110654868858212,188386237834407942]),
    ([10,11,11,11,11,11,13],[148855089070242,9077818395001957,5886923777313995,6053060830930276,5991384933806086,1456139946532034,10557779346292181320]),
    ([10,11,11,11,11,12,12],[187063039461483,4763362683846818,9077818395001957,6053060830930276,1456139946532034,329930604571630666,188386237834407942]),
    ([11,11,11,11,11,11,12],[4763362683846818,5886931317852267,10175296287508808,6053060831128580,5984955367763974,1312141768498370,290490188374017125]),
    ([13,13,13,13,13,13],[7175646292128138252,8365758813012232236,9555871333494066252,10745983442061693036,11935673750481114252,12693440707138033836]) ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map (fun i => (k >>> (5*i)) % 32)
  let tab : List (List ℕ × List (List ℕ)) :=
    rows.map (fun z => (z.1, List.zipWith decode z.1 z.2))
  exact table_sound 13 9 78 (by decide) (by decide) tab
    (by decide +kernel) (by decide +kernel) m hb hs

end AlspachLongFinite

open SimpleGraph AlspachConjecture
namespace AlspachLongFinite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_15_0 :
    let keys : List (List ℕ) := [
    [10,10,10,10,10,10,10,10,10,15],
    [10,10,10,10,10,10,10,10,11,14],
    [10,10,10,10,10,10,10,10,12,13],
    [10,10,10,10,10,10,10,11,11,13],
    [10,10,10,10,10,10,10,11,12,12],
    [10,10,10,10,10,10,11,11,11,12],
    [10,10,10,10,10,10,15,15,15],
    [10,10,10,10,10,11,11,11,11,11],
    [10,10,10,10,10,11,14,15,15],
    [10,10,10,10,10,12,13,15,15],
    [10,10,10,10,10,12,14,14,15],
    [10,10,10,10,10,13,13,14,15],
    [10,10,10,10,10,13,14,14,14],
    [10,10,10,10,11,11,13,15,15],
    [10,10,10,10,11,11,14,14,15],
    [10,10,10,10,11,12,12,15,15],
    [10,10,10,10,11,12,13,14,15],
    [10,10,10,10,11,12,14,14,14],
    [10,10,10,10,11,13,13,13,15],
    [10,10,10,10,11,13,13,14,14],
    [10,10,10,10,12,12,12,14,15],
    [10,10,10,10,12,12,13,13,15],
    [10,10,10,10,12,12,13,14,14],
    [10,10,10,10,12,13,13,13,14] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 15))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [500559451129888,117829489701952,462179592902019,224586459350144,259806075225248,190468186377346,365523362842880,401666687076640,331377603186913,15361574622554369465550],
    [117829489701952,462179592902019,224586459350144,259806075225248,190468186377346,365523362842880,401666687076640,331377603186913,16014668519049248,480049206954824047822],
    [115595100457312,469707328394627,224756995523712,259766511244302,190468186377346,365524637911296,151940108624908,329900135452898,258126996950027296,14990342731701883329],
    [117829489701952,469707328394627,224586459350144,259806075225248,190468186377346,365523362842880,331366774511751,16014668519049248,12540275057723680,15001879933012417742],
    [117829349606464,224586459677824,259806075225248,190468186377346,365523362842880,401666687076640,331366774511751,14789746768549251,512469392609578016,468808747906768078],
    [117829349606464,224586459677824,259806075225248,190468186377346,365523362842880,331366774511751,14789746768549251,12853333986452492,14648872984124622,512469392609578016],
    [111475014468672,324431206562048,504852344382721,436885452491072,472969520646496,437817427856705,8566537024524928844814,11003887467295888411726,12222562688200566968430],
    [117829349606464,224586459677824,259806075225248,365523362842880,401666687083532,16014668518722592,14789746768549251,6094981964075394,10603736784376034,14648872984124622],
    [497328328875040,322306562229504,182977688601728,395151132624192,505986040473890,13877252208179555,480049206954824047822,9785212245910643279918,12222562688200566968430],
    [500427149878304,401403823561024,470701847123265,111475008281664,324392642318792,516966328797790465,11936096375195996270,11003887467295888411726,15361574622554369465550],
    [154149778981952,502729422353537,259969138197696,466340144317824,397344779745602,194120230939727968,420038669281408423054,492308786623586375854,8566537024524928844814],
    [117829489701952,462179592902019,472999717471488,423705108974880,433664056007874,16396768763704608800,14231728077384325294,343871483353000610894,12222562688200566968430],
    [497259609398304,322505181049896,433664131578211,224586459350144,259806075225248,6241261250870185090,340479280171352852526,458106515912869943470,480049206954823949518],
    [433664131505611,190602138453120,395151166178624,505986040473890,15908943338450957,10320165491606784,48495172740421806,9785212245910643279918,12222562688200566968430],
    [497328328875040,182977688601728,395151132624192,505986040473890,10313809991350528,13877252208179555,305787882684707602497,480049206954824047822,12222562688200566968430],
    [462179592902019,183838936468512,395151122310240,505986045773090,14649929780958414,512399024123643008,120657253997381642,12222562688200566968430,13434216613283497184430],
    [497154350166029,433664131505611,395151132599616,499323343537442,5855286044755072,330245295854486784,48495172740422030,340479280171352852526,12222562688200566968430],
    [154149778981952,189367700621408,401639676646592,353254899125472,8352211723781316,514794928490022272,267704282016404026414,420033857584285979790,479663841089188699342],
    [497154479326464,433664131505611,224586459253796,259806075225248,10320165501744160,6241250556703607938,10639977505354778670,14316179132247048398,444273703296722736589],
    [120098236040480,256474109524006,189437399244930,400580094893058,15074514134336768,13883969185969899712,9445530941853697038,343871483352996512878,492308779127925843118],
    [322306260239616,433664131505611,190602138453120,505986040473890,509264208768053261,404629528416388416,1515474148138190,381955253096819003502,9785212245910643279918],
    [187066632011816,433664131578211,224586459350144,259806075225248,509198303697798528,469889835394571470,6241257162061319298,10640147062365095982,14659408235232522016942],
    [154149778981952,189367700621408,401639676646592,353254899125472,514794928490022272,267270766446412996,14989503595890777294,267704282016404026414,420033857584285979790],
    [154150044207392,189367538751595,190703293697088,331241237912611,370823634659543296,16473437578210706816,11939507712059052142,14989495043700823270,267808034361331233838] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 15 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_15_1 :
    let keys : List (List ℕ) := [
    [10,10,10,10,13,13,13,13,13],
    [10,10,10,11,11,11,12,15,15],
    [10,10,10,11,11,11,13,14,15],
    [10,10,10,11,11,11,14,14,14],
    [10,10,10,11,11,12,12,14,15],
    [10,10,10,11,11,12,13,13,15],
    [10,10,10,11,11,12,13,14,14],
    [10,10,10,11,11,13,13,13,14],
    [10,10,10,11,12,12,12,13,15],
    [10,10,10,11,12,12,12,14,14],
    [10,10,10,11,12,12,13,13,14],
    [10,10,10,11,12,13,13,13,13],
    [10,10,10,12,12,12,12,12,15],
    [10,10,10,12,12,12,12,13,14],
    [10,10,10,12,12,12,13,13,13],
    [10,10,10,15,15,15,15,15],
    [10,10,11,11,11,11,11,15,15],
    [10,10,11,11,11,11,12,14,15],
    [10,10,11,11,11,11,13,13,15],
    [10,10,11,11,11,11,13,14,14],
    [10,10,11,11,11,12,12,13,15],
    [10,10,11,11,11,12,12,14,14],
    [10,10,11,11,11,12,13,13,14],
    [10,10,11,11,11,13,13,13,13] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 15))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [154143638527040,502729422353537,423705108974880,400580094893250,6205187648141798496,15436302276060291079,8365829180715598862,13020202297837293002,15384650647981922597],
    [433664131505611,190602138453120,395151156913472,15908943338450957,10320165491606784,16191553295156514,1515474148138190,10895336965483291280840,12222562688200566968430],
    [433664131505611,190602138453120,505986040473890,15908943338450957,10320165491606784,12644672772277568,48495172740421806,381955253096819003502,9785212245910643279918],
    [497328328875040,182977688601728,505986040473890,10313809991350528,13877252208179555,12644672738723136,305787882684707602497,381955253096819003502,480049206954824047822],
    [433664131505611,190602138453120,505986040473890,15908943338450957,10320165491606784,404629528416388416,1515474148138190,381955253096819003502,9785212245910643279918],
    [500659239814157,401403823561024,392599079134465,13624198104913217,10380564554201344,335807762997973102,3652878287199607872,444811939948960974,12222562688200700103758],
    [500659239814157,401403823561024,111475008281664,10380564554201344,16155197774931201,481998559351444801,11936096375195996270,343867149309924379726,13883553228022521038],
    [500659239814157,401403823561024,392599079134465,13624198104913217,10380564554201344,3652878287199607872,10745848415935136878,444811939948960974,381955084006271880270],
    [502729422353537,466340144317824,397344779745602,8316090834912448,157849375088876608,194120230939727968,444071864363488398,15384649581987074245,8566537024524928844814],
    [433664131505611,182977688601728,505986040473890,12644672738723136,509264208768053261,330041620866054400,1515474148138190,305787882684707602497,381955253096819003502],
    [500659239814157,401403823561024,392599079134465,10380564554201344,481998559351444801,114139695621151808,11936096375195996270,444811939948960974,343867149309924379726],
    [190569055852640,434791656883392,397344779745602,14922685999356992,480770299441290374,5051180002851226848,16473437711421050912,8365758813012309038,14203694625888307342],
    [401403823561024,324392642328832,392599079134465,511417054684807588,435974339357222957,114139695621151808,335807762997973102,13900373123405038,12222562688200700103758],
    [189367700621408,353020956576992,469838590121166,160306979734325664,397910237792869568,267270766446412996,443921498833630372,16473437711354692992,267704282016404013102],
    [190569055852640,434791656883392,397344779745602,477525951979423753,443865156178577550,480770299441290374,5051180002851226848,16473437711421050912,8365758813012309038],
    [436885452491072,472969520646496,437817427856705,8566537024524928844814,9785212245910643279918,11003887467295888411726,12222562688200566968430,13441237417005072618638],
    [500559459200032,462179592902019,3770539187418176,5882845966992512,12644835913928000,16191553295156514,14649929780958414,12222562688200566968430,13434216613283497184430],
    [433664131505611,190602138453120,15908943338450957,10320165491606784,12644837021197632,16191553295156514,1515474148138190,340479280171352852526,12222562688200566968430],
    [466340144317824,397344779745602,4932792971527232,6066257216477280,16087341515060353,8316090834912448,14210299659798287502,15384649582193515654,8566537024524928844814],
    [182977688601728,505986040473890,15914506524001293,10313809991350528,13877252208179555,12644672738723136,433861038375705806,305787882684707602497,381955253096819003502],
    [401403823561024,392599079134465,15981782958900237,13624198104913217,10380564554201344,335807762997973102,13900373123405038,3652878287199607872,12222562688200700103758],
    [182977688601728,505986040473890,10313809991350528,13877252208179555,12644672738723136,509264208768053261,1515474148138190,305787882684707602497,381955253096819003502],
    [500659239814157,401403823561024,3566862097259584,10380564554201344,16155197774931201,481998559351444801,11936096375195996270,444811939948960974,343867149309924379726],
    [190569055852640,434791656883392,14922685999356992,12715032949504322,15024071857540326,5051180002851226848,16473437711421050912,8365758813012309038,14203694625888307342] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 15 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_15_2 :
    let keys : List (List ℕ) := [
    [10,10,11,11,12,12,12,12,15],
    [10,10,11,11,12,12,12,13,14],
    [10,10,11,11,12,12,13,13,13],
    [10,10,11,12,12,12,12,12,14],
    [10,10,11,12,12,12,12,13,13],
    [10,10,11,14,15,15,15,15],
    [10,10,12,12,12,12,12,12,13],
    [10,10,12,13,15,15,15,15],
    [10,10,12,14,14,15,15,15],
    [10,10,13,13,14,15,15,15],
    [10,10,13,14,14,14,15,15],
    [10,10,14,14,14,14,14,15],
    [10,11,11,11,11,11,11,14,15],
    [10,11,11,11,11,11,12,13,15],
    [10,11,11,11,11,11,12,14,14],
    [10,11,11,11,11,11,13,13,14],
    [10,11,11,11,11,12,12,12,15],
    [10,11,11,11,11,12,12,13,14],
    [10,11,11,11,11,12,13,13,13],
    [10,11,11,11,12,12,12,12,14],
    [10,11,11,11,12,12,12,13,13],
    [10,11,11,12,12,12,12,12,13],
    [10,11,11,13,15,15,15,15],
    [10,11,11,14,14,15,15,15] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 15))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [434791656883392,397344779745602,16087341515060353,14922685999356992,157849375088903392,194120230939727968,444071864364599438,480770299437096070,8566537024524928844814],
    [324392642328832,392599079134465,12844922356930880,13624198104913217,511417054684807588,335807762997973102,13900373123405038,3652878287199607872,381955084006271781966],
    [324392642328832,392599079134465,12844922356930880,13624198104913217,511417054684807588,13900373123405038,3652878287199607872,10745848415935138894,11936096375195993198],
    [324392642328832,392599079134465,12844922356930880,511417054684807588,435974339357222957,114139695621151808,335807762997973102,13900373123405038,381955084006271781966],
    [190569055852640,434791656883392,12715032951859267,477525951979423753,261429962906612782,443865156178577550,480770299441290374,5051180002851226848,16473437711421050912],
    [295024840639680,330246583879904,9476076777703585,458106507351016216750,8566537024524928844814,9785212245910643279918,11003887467295888411726,15361574622554369465550],
    [324395863554304,392599079134465,512675061569696901,411391184503642432,114139695621151808,337004965578047630,370852532108430414,13900372959730894,13951178859431134626],
    [293823211209856,332443702987936,299886751100897505,11867281027469838478,8566537024524928844814,9785212245910643279918,14659408235232522016942,15361574622554369465550],
    [155410475780416,437823769644353,484320997287198977,267704282016404026382,305787876329182824494,11003887263606393310286,12222562688200566968430,13441237409509412085902],
    [155410475780416,437823769644353,15498271913190719745,9555871135286954030,267704282016404026382,11003887263606393310286,12222562688200566968430,13441237409509412085902],
    [155075272058892,437823769644353,15498271913190367275,267704282016404026382,305787876329182824494,343871476987691306062,12222562688200566968430,13441237409509412085902],
    [224586057682957,259806075487392,199720228920473619586,340484705995683071182,420038677843262149774,458106515912869943470,13883557860308423910,8566537024524928844814],
    [462179592902019,16017902694401152,3770539187418176,5882845966992768,8312760100490560,16191553295156514,14637878136280270,379758415670383022190,13434216613283497184430],
    [397344779745602,4932792971527392,6066257216477280,16087341515060353,13913333017248960,14922685999356992,444071864363488398,15384649582193515654,8566537024524928844814],
    [462179592902019,16017902694401152,3770539187418176,5882845966992768,8312760100490560,14637878136280270,517217011840124194,379758415670383022190,447708785391972846766],
    [437718507226304,6094946497009760,10391770216412289,14922927267088393,13876944880964043,15024085816184038,5051180002851226848,13020193740292139075,267704281974786393102],
    [397344779745602,4932792971527392,16087341515060353,13913333017248960,14922685999356992,194120230939727968,444071864363488398,480770299437096070,8566537024524928844814],
    [392599079134465,15981782958900237,12844922356930880,13624198104913217,10380564554201344,335807762997973102,13900373123405038,3652878287199607872,381955084006271781966],
    [392599079134465,15981782958900237,12844922356930880,13624198104913217,10380564554201344,13900373123405038,3652878287199607872,10745848415935138894,11936096375195993198],
    [387377363553510,13913669066982592,14922884608040000,12715032945244482,157851770640664615,195144666539169888,514794928481907841,261430128489694222,454518228028425834702],
    [434791656883392,6094946497009760,12715032951859267,13876944880961678,477525951979423753,261429962906612782,480770299441290374,5051180002851226848,16473437711421050912],
    [387377363553510,13913669066982592,14922884608040000,157851770640664615,195144666539169888,514794928481907841,406881054247565634,261430128489694222,14203694625888307342],
    [295024840639680,10569998373357792,9476076777703585,14231728077380130990,8566537024524928844814,9785212245910643279918,11003887467295888411726,15361574622554369465550],
    [296127395203233,9440556402050240,10569998373357792,267704282248624112654,455415298476167272622,9785212245910643279918,11003887467295888411726,15361574622554369465550] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 15 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_15_3 :
    let keys : List (List ℕ) := [
    [10,11,12,12,12,12,12,12,12],
    [10,11,12,12,15,15,15,15],
    [10,11,12,13,14,15,15,15],
    [10,11,12,14,14,14,15,15],
    [10,11,13,13,13,15,15,15],
    [10,11,13,13,14,14,15,15],
    [10,11,13,14,14,14,14,15],
    [10,11,14,14,14,14,14,14],
    [10,12,12,12,14,15,15,15],
    [10,12,12,13,13,15,15,15],
    [10,12,12,13,14,14,15,15],
    [10,12,12,14,14,14,14,15],
    [10,12,13,13,13,14,15,15],
    [10,12,13,13,14,14,14,15],
    [10,12,13,14,14,14,14,14],
    [10,13,13,13,13,13,15,15],
    [10,13,13,13,13,14,14,15],
    [10,13,13,13,14,14,14,14],
    [11,11,11,11,11,11,11,13,15],
    [11,11,11,11,11,11,11,14,14],
    [11,11,11,11,11,11,12,12,15],
    [11,11,11,11,11,11,12,13,14],
    [11,11,11,11,11,11,13,13,13],
    [11,11,11,11,11,12,12,12,14] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 15))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [324395863554304,12563170532301057,512675061569696901,411391184503642432,435974339453846946,114139695621151808,337004965578047630,370852532108430414,13900372959730894],
    [469535597592970,15135031165255937,448331538036395329,261429956690654222,9785212042235439581230,11003887263606121803854,13332687392846534217838,13444541967349834846666],
    [296127562975393,9440556402050240,338239947951704288,15001537717333040334,455415298476167272622,8566537031955971608590,9785212245910643279918,11003887467295885330884],
    [330005269812295,9440556402050240,303234624486773761,305532438844695218222,455415298476167272622,480049206954660371662,8566537031955971608590,11003887467295920884164],
    [293823211209856,9371460971202785,10893130334974648480,11867281027469838478,15001879933012319438,8566537024524928844814,9785212245910643279918,14659408235232522016942],
    [437823769644353,13666209357891904,15498271913190719745,9555871135286954030,267704282016404026382,343871476987691306062,12222562688200566968430,13441237409509412085902],
    [292793460656353,9402342766118016,10893515259510923424,305783548642090551342,381955084006267717774,458106507351016216750,480049206720581576910,8566537024524928844814],
    [257573620483264,3843113327166528,198639154347362390114,302395679503049720846,334648111316141737070,420038677843262149774,458117458183870093486,480049206954824045806],
    [469535594643850,484320997288184065,448331538036395329,261429956690654222,420141936479682433482,9785212042235439581230,11003887263606121803854,13332687392846534217838],
    [293823211209856,299886751078549729,370852532108432462,10893130334974648480,15001879933012319438,8566537024524928844814,9785212245910643279918,14659408235232522016942],
    [330005269812295,302096466855560384,303234624486773761,15001537717370789070,305532438844695218222,455415298476167272622,8566537031955971608590,11003887467295920884164],
    [155410475780108,484320997280121089,448331538036395329,267704282016404026382,305787876329182824494,343871476987691306062,381955084006267719790,13441237409509412085902],
    [293823211441184,299642530704066785,10893130334974648480,11867281027469838478,15001879698769946830,267704283082597109774,9785073725037729548334,14659408235232522016942],
    [182977688601728,404634748882027840,16580150574244465057,8365764111669199886,340479280171352852936,381955084006267717774,420038669281408519342,15361574622554369465550],
    [292793460590817,300874968649994249,11936096375195866254,311686682571772659872,267704282016393888782,340479280171352852526,458106507351016216750,480060157856397302990],
    [390365357414816,11575456531687388320,8084290540723668164,7247774047777587655,10749221703622176846,15421840598264714446,9785212245910643279918,14551346611871290764430],
    [182977688601728,12948144873527346496,16580150574244465057,8365764111669199886,11936101659275593870,340479280171352852936,420038669281408519342,15361574622554369465550],
    [182977688601728,12948144873527346496,16580150574244465057,11936101659275593870,264314338134389228558,340479280171352852936,420038669281408519342,480049206954824047822],
    [13976242715297795,10427911200872459,5954244576556161,5882882581145632,6058454133585186,11575934773824654,14644441611800901,8365766542944702478,14428135023278453460288],
    [8347907959886880,16126859247917216,16022299440461154,13663675494959424,15135026870029664,14010429479292225,10494124522213411,305787882684999010350,420038669281412617358],
    [13976242715297795,10427916625577152,5882882581145632,6058454133585186,11587761681271950,14644441614754949,190535826449797185,261430204467023886,14428135023278453460288],
    [13976242715297795,10427916625577152,5954246785011777,5856457688157216,6058454133585186,11587761676029070,468633892235093125,8365766516851904526,445503082606650230080],
    [8347907959886880,16126951946390688,16022299440461154,15946498594417673,10494124522213411,13876944885197966,13985191194166298944,14172201758025289025,9555871135286954030],
    [16051016857298317,14789746972866947,8312760100267104,16163031620003881,13662978432899173,402267607003465738,188251070944871808,370886540929435758,4655680024875373774] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 15 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_15_4 :
    let keys : List (List ℕ) := [
    [11,11,11,11,11,12,12,13,13],
    [11,11,11,11,12,12,12,12,13],
    [11,11,11,12,12,12,12,12,12],
    [11,11,11,12,15,15,15,15],
    [11,11,11,13,14,15,15,15],
    [11,11,11,14,14,14,15,15],
    [11,11,12,12,14,15,15,15],
    [11,11,12,13,13,15,15,15],
    [11,11,12,13,14,14,15,15],
    [11,11,12,14,14,14,14,15],
    [11,11,13,13,13,14,15,15],
    [11,11,13,13,14,14,14,15],
    [11,11,13,14,14,14,14,14],
    [11,12,12,12,13,15,15,15],
    [11,12,12,12,14,14,15,15],
    [11,12,12,13,13,14,15,15],
    [11,12,12,13,14,14,14,15],
    [11,12,12,14,14,14,14,14],
    [11,12,13,13,13,13,15,15],
    [11,12,13,13,13,14,14,15],
    [11,12,13,13,14,14,14,14],
    [11,13,13,13,13,13,14,15],
    [11,13,13,13,13,14,14,14],
    [12,12,12,12,12,15,15,15] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 15))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [13976242715297795,10427916625577152,5954246785011777,6058454133585186,14644441614754949,188252242596662304,370808373805911182,13921969231456666944,8365766516851904526],
    [4932792961206311,13913669066982592,14922884608040000,15024076152507622,195144666539169888,514794928481907841,406881054247565634,261430128489694222,14203694625888307342],
    [16017902367965485,14789746972866947,8312760100490251,120657253997381642,188251070944871808,517217011840124194,370857816188160110,437215309857888357,4541406455796942],
    [9374585704383680,10567890551048416,9475732071940481,335949566485630030,8566537031955971608590,9785212245910643279918,14659408235232522016942,15349242914854038384846],
    [9440556402050240,10569998373357792,9476076777703585,14231728077380130990,267704282248624112654,9785212245910643279918,11003887467295888411726,15361574622554369465550],
    [9440556402050240,10569998373357792,9476076844812449,343871483352996416590,455415298476167272622,480049206954660371662,8566537031955971608590,9785212245910643279918],
    [15025139028656522,15135031165255937,448331538036395329,261429956690654222,420141936479682433482,9785212042235439581230,11003887263606121803854,13332687392846534217838],
    [9402342766118016,9369390741063905,468808740586560718,10893130334974648480,11936096375195866190,8566537024524928844814,9785212245910643279918,14659408235232522016942],
    [9440556402050240,9476076844812449,338239947951704288,15001537717333040334,343871483352996416590,455415298476167272622,8566537031955971608590,9785212245910643279918],
    [9440556402050240,10560168633993440,303234624486773761,305787882684999010350,343871483352997530052,455415298476167272622,480049206954660371662,8566537031955971608590],
    [3843151981872192,8209241712559296,6207473564799897698,9449858619620623374,15001537984896177390,334648111316152222830,13441237690984388788366,14659480292757840468142],
    [13666209357891904,14010360759815489,15498271913190719745,9555871135286954030,267704282016404026382,343871476987691306062,420038669047169127566,12222562688200566968430],
    [3843151981872192,8209241712559296,6207473564799897698,302395679503049720846,334648111316141737070,420038677843262149774,458117458183870093486,480049206954824045806],
    [9402342766118016,299886751078549729,370852532108432462,468808740586560718,10893130334974648480,8566537024524928844814,9785212245910643279918,14659408235232522016942],
    [8354204374697164,477532307623817221,406881054257002818,335811988808567886,267808075905767998478,302397932437842692142,13441237417005072618638,14659408235232522016942],
    [10569998369196256,302096466855560384,303234624486773761,10745983854781237700,15001537717370789070,455415298476167272622,8566537031955971608590,9785212245910643279918],
    [10560168633865287,302096466855560384,303234624486773761,15001537717370789070,305532438844695218222,343871483352999528900,455415298476167272622,8566537031955971608590],
    [5855286042657920,404622930227962912,518129705445139521,264314331769550710798,340479280171352852936,381955084006267717774,454729589113548281291,480049206720781884622],
    [14010360558488897,480804447748948362,15498271913190686977,8365758813012309006,11936096375195866222,13129435514990076046,9785212042235439581230,11003887263606121803854],
    [5855286042657920,404634748882027840,16550944378884105281,14210299659798383790,15001537710018272462,340479280171352852936,381955084006267717774,8458058820300455707662],
    [5855286042657920,518129705445139521,12947933767294813504,8259822867798459406,340479280171352852936,381955084006267717774,454729589113548281291,480049206720781884622],
    [8354204576023756,15281033852394450949,13020193735895623810,8369002174454212622,9449935388639496238,10745983642179243086,420141943975342871694,14551418671567618578606],
    [5855286042657920,12947933767294813504,16550944378884105281,14210299659798383790,15001537710018272462,264314338134389589006,340479280171352852936,381955084006267717774],
    [411238278236451008,361733016704496800,252634074099909828,335913117034852430,469889835394667726,8566537024524604802062,9785212245910643279918,13441237417005072618638] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 15 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_15_5 :
    let keys : List (List ℕ) := [
    [12,12,12,12,13,14,15,15],
    [12,12,12,12,14,14,14,15],
    [12,12,12,13,13,13,15,15],
    [12,12,12,13,13,14,14,15],
    [12,12,12,13,14,14,14,14],
    [12,12,13,13,13,13,14,15],
    [12,12,13,13,13,14,14,14],
    [12,13,13,13,13,13,13,15],
    [12,13,13,13,13,13,14,14],
    [13,13,13,13,13,13,13,14],
    [15,15,15,15,15,15,15] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 15))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [267334546496849100,477532307623817221,406881054257002818,335811988808567886,8369002165114930190,302397932437842692142,13441237417005072618638,14659408235232522016942],
    [267334546496849100,477532307623817221,406881054257002818,335811988808567886,267808069283677775886,302397932437842692142,458106199253521143982,13441237417005072618638],
    [480804447748948362,484320997280121089,448331538036395329,8365758813012309006,11936096375195866222,13129435514990076046,9785212042235439581230,11003887263606121803854],
    [300874968649994249,299501793215645921,370852532108432526,9740593754904070304,15421840598264714446,267704282016393888782,340479280171352852526,14182495049092492893358],
    [300874968649994249,299501793215645921,370852532108432526,9740593754904070304,267704282016393888782,340479280171352852526,458117458252586491054,480049206954824045774],
    [267334546496849100,477532307623817221,13020193735895628098,8369002174454212622,9449935388639496238,10745983642179243086,420141943975342871694,14551418671567618578606],
    [361733009099044064,447299198390480014,13126207415485957312,8178969420540064964,15386903582980873422,267704282008105944078,305787882547268552878,343871483344242904142],
    [405433991961982240,11575456531687388320,8084290540723668164,7247774323372852238,10749221703617982542,14209991562303214734,15036474732629367022,9785212245910643279918],
    [195176825228461184,12937054203924481344,8257671354622817326,8437886844580923848,14210299659802482123,433862105708628174,530564818376024196109,379752992879034830958],
    [12973784283302016288,11575456531687388320,8084290540723668164,7247774323372852238,10749221703620364334,14209991562303214734,15036474732629367022,305787882684707602510],
    [8566537024524928844814,9785212245910643279918,11003887467295888411726,12222562688200566968430,13441237417005072618638,14659408235232522016942,15361574622554369465550] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 15 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem complete_15 (m : Multiset ℕ) (hb : ∀ k∈m,10 ≤ k ∧ k ≤ 15) (hs : m.sum=105) :
    ∃ C : Multiset (Cycle (completeGraph (Fin 15))), IsCycleDecomposition _ C ∧ lengths C=m := by
  exact fast_keys 15 10 105 (by decide) _ (together (together bucket_15_0 (together bucket_15_1 bucket_15_2)) (together bucket_15_3 (together bucket_15_4 bucket_15_5))) (by decide +kernel) m hb hs

end AlspachLongFinite

open SimpleGraph AlspachConjecture
namespace AlspachLongFinite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_0 :
    let keys : List (List ℕ) := [
    [11,11,11,11,11,11,11,11,11,11,11,15],
    [11,11,11,11,11,11,11,11,11,11,12,14],
    [11,11,11,11,11,11,11,11,11,11,13,13],
    [11,11,11,11,11,11,11,11,11,12,12,13],
    [11,11,11,11,11,11,11,11,12,12,12,12],
    [11,11,11,11,11,11,11,11,14,17,17],
    [11,11,11,11,11,11,11,11,15,16,17],
    [11,11,11,11,11,11,11,11,16,16,16],
    [11,11,11,11,11,11,11,12,13,17,17],
    [11,11,11,11,11,11,11,12,14,16,17],
    [11,11,11,11,11,11,11,12,15,15,17],
    [11,11,11,11,11,11,11,12,15,16,16],
    [11,11,11,11,11,11,11,13,13,16,17],
    [11,11,11,11,11,11,11,13,14,15,17],
    [11,11,11,11,11,11,11,13,14,16,16],
    [11,11,11,11,11,11,11,13,15,15,16],
    [11,11,11,11,11,11,11,14,14,14,17],
    [11,11,11,11,11,11,11,14,14,15,16],
    [11,11,11,11,11,11,11,14,15,15,15],
    [11,11,11,11,11,11,12,12,12,17,17],
    [11,11,11,11,11,11,12,12,13,16,17],
    [11,11,11,11,11,11,12,12,14,15,17],
    [11,11,11,11,11,11,12,12,14,16,16],
    [11,11,11,11,11,11,12,12,15,15,16] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [18441289374702624,18169822989820931,18409542384650248,8037507660814496,11581684539560128,13868534711002369,16237801565915520,17459426763310496,17213204954778692,6132434139717090,12715241468176420,16767240391040302231649],
    [18306119370213408,3840979907951680,17117686018739328,15812162958501024,11732213736671521,13985001056208128,14078427240315233,17043747990902211,13834338203675746,15026284749033760,374344370616341696,563140705667669957643],
    [18306119537985568,3840979907951680,17115247510914176,15812162958501024,11698261584843968,11732213736671521,13985001056208128,14078427240315233,17043747990902211,13834344388012387,17598147052114680843,15386915920240873760],
    [18306119537985568,3840979907951680,17115247510914176,15812162958501024,11697948083782848,11732213736671521,13985001056208128,14078427240315233,17043747990902211,442699020460271971,413502457689346272,15386915920240873760],
    [18305920599665696,15180413971730816,3952997920048192,8413952947520704,11827975131595904,11662741275674913,17244915593610496,16164002588793120,543179951938311553,196237893650844802,406887927372716192,515848507520823713],
    [18306119537985568,3840979907951680,17115247510914176,15812162958501024,14020252102035776,15205566339385696,17043747990902211,13834344389383491,460500387025627753793,13763827619908865049563248,15011751046044887147451536],
    [14820470013035727,7050320352216192,10560098643969120,15981785117952384,17182284143694850,17031899182929347,16903113842866245,16333696509742465,16983697988519922439695,615462085418661457239072,15011751046282615734768784],
    [18306119537985568,3840979907951680,15812162958501024,13877089906427136,14078427240315233,17352879297203593,10353456232704067,15035209551844480,573970954498984962461984,430225855526421788692592,508114809258847090479312],
    [18306119537985568,8424770687370432,15173758790741376,17244915593610496,16164002588793120,13978237528129889,16120265860025761,545399935709091267,3902832357303958592,12515904193210442754067536,16259673896283106895337648],
    [18306157999425568,3840979907951680,11732213736671521,17244915593610496,16164002588696768,12921951802822880,16120265859772833,545399935709091267,383318370584393455904,388867065201193845296208,17507007027171720241060016],
    [18306119537985568,3840979907951680,17115252755860516,15812162958501024,14021499527733568,13834331504159075,14053069914606913,484670643120671072,17713968451873373656515,15770037833423061619856,13763827619908865049563248],
    [3840979907951680,17152762708133056,16090669251835104,13702641155836224,15147051704944992,17043747990909379,16050985688762785,449709263653408065,19188411855908781497376,391121999520219743161424,469117220188902559683728],
    [18342272166855936,3840979900040672,11827975131595904,16332391878822272,17043748055029187,12703113210370208,16304738602756204,11830365172852139393,17878453005629993986,469117220188668483966096,13763827619908865049563248],
    [18306295438391328,3840979907951680,17152762708133056,16093908295983328,17043747990909379,16050985688739917,15206426342426945,15421537341296223584,448998163754111811904,12214388485801676640291,15089563844089827368735888],
    [18306119279653920,3840979908403264,16093908295531744,11765328639101408,12892202595485984,17043747987920323,9228383774181473,10929679062417908161,310406464768112231616,426645888977759950113293,547093969599116093856976],
    [18310418609015840,6160025010774404,10665754843382848,9060395719758944,17152762877908006,16093908295983328,16054151959523745,17300970916425086081,18079304528236349829315,17096686892187893538000,508098668366344448252080],
    [18310515501960224,6160015315742848,12612747406915746,11837382188219488,16118066443420864,10702000274779394,9546204872507745,333675514005041580256,566278474502979895425,9742485943617789455,17507007017319029795887627],
    [18306119279653920,3840979908403264,16093908295531744,11765328639101408,12892202595485984,17043747987920323,9228383774181473,310406464768112231616,349746738028568748481,13332684030554998441040,547093969599116093856976],
    [3840979907951680,7257200336667776,8384200370830496,17244915593610496,16164266604501280,7291318330036289,16120265464459265,598483713339139720608,18304257332801902613955,15878587789339171887280,17097106861415163141328],
    [18310418609015840,6160025010843776,11697948083782848,11732213736671521,17244915593610496,16164002588793120,547580302606840961,413502457689346272,515848507520823713,11267980766511471239628848,17507007027171720240995536],
    [18310418609015840,6160025010843776,12917306621723712,16332391878822272,17459426763310496,10323525609172226,361991506865044576,547580302606840961,16696052329586429313,469223462047814711874704,13763827619908865049563248],
    [3840979900040672,11827975131595904,16332394971866496,17043748055029187,12703113210370208,16304738602756204,586952709339579648,369698911651629441,572107185748539028482,14659913130895726449808,13763827619908865049563248],
    [18306119537985568,3840979907951680,10569861031888000,9447359632313504,16332391878822272,17459426763310496,545399935709091267,521751635187535233,310548332623141800161,430119613122152032798864,508114809258847090479280],
    [18310418609015840,6160025010843776,15168115267961920,18335942752607617,11765328639101184,12892202595485984,547580302606840961,341549548847729921,14397123583827092350048,17725065960999392290000,430115175061979531382896] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_1 :
    let keys : List (List ℕ) := [
    [11,11,11,11,11,11,12,13,13,15,17],
    [11,11,11,11,11,11,12,13,13,16,16],
    [11,11,11,11,11,11,12,13,14,14,17],
    [11,11,11,11,11,11,12,13,14,15,16],
    [11,11,11,11,11,11,12,13,15,15,15],
    [11,11,11,11,11,11,12,14,14,14,16],
    [11,11,11,11,11,11,12,14,14,15,15],
    [11,11,11,11,11,11,13,13,13,14,17],
    [11,11,11,11,11,11,13,13,13,15,16],
    [11,11,11,11,11,11,13,13,14,14,16],
    [11,11,11,11,11,11,13,13,14,15,15],
    [11,11,11,11,11,11,13,14,14,14,15],
    [11,11,11,11,11,11,14,14,14,14,14],
    [11,11,11,11,11,12,12,12,12,16,17],
    [11,11,11,11,11,12,12,12,13,15,17],
    [11,11,11,11,11,12,12,12,13,16,16],
    [11,11,11,11,11,12,12,12,14,14,17],
    [11,11,11,11,11,12,12,12,14,15,16],
    [11,11,11,11,11,12,12,12,15,15,15],
    [11,11,11,11,11,12,12,13,13,14,17],
    [11,11,11,11,11,12,12,13,13,15,16],
    [11,11,11,11,11,12,12,13,14,14,16],
    [11,11,11,11,11,12,12,13,14,15,15],
    [11,11,11,11,11,12,12,14,14,14,15] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [3840979900040672,11827975131595904,16332391878822272,17043748055029187,12703113210370208,16304738602756204,586952709339579648,11830365172852139393,17878453005629993986,14659913130895726449808,13763827619908865049563248],
    [18310418609015840,9060395719758944,11698261584839872,11764958567336225,17112121693287553,12921784388227296,197120800353169536,10921736323797652544,17664811173667680451,547107419291305904348368,567202110751980553279751],
    [18306157999425568,3840979941506112,11732213736671521,17244915593610496,12921951802822880,16120265859772833,517248075626094784,17452797942753007043,383318370584393455904,452421985165526469712,17507007027171720241060016],
    [18307087794775072,3840979907951680,10569861031888000,9447359632313504,16332391878822272,17459426763310496,521751635187535233,17452797941712819651,310548332623141800161,15878587789331651596464,430119613122152032798864],
    [18269835395925007,3840979638716736,14085124566136992,14020252343044104,15147051713176928,13985999705312577,545405336599900323,10825993185264764032,9931678288561890729249,13441237706375401998480,518132807623127636240],
    [18306157999425568,3840979941506112,11732213736671521,17244915593610496,12921951802822880,16120265859772833,517248075626094784,383318370584393455904,558489534168096227779,452421985165526469712,547093969599116257533125],
    [18306157999425568,3840979941506112,11732213736671521,17244915593610496,12921951802822880,16120265859772833,517248075626094784,383318370584393455904,558489534168096227779,14477503525296847038544,17096686549965063068869],
    [18310418596760608,10665754843382848,9052831611262048,11274816899516709,17382733554036931,12921784388227296,6307555516648534144,11978710900112660493,17344605861139717520,560732120037689036842,17433810346687240740183248],
    [18310418596760608,9060398030861472,11765169659316513,17112186278229121,17250792158703811,12921784388227296,6307865611301425155,10921728732346680384,11978710905545458880,17096686549972382031056,567202110443883058110704],
    [3811366108445760,8418351827190976,15180410857432448,16155573590694176,17043747990909091,16120472696632705,17658805563539103755,15317029560990894433,598843970325112230944,419959767265909443664,508114423892981455132848],
    [18307087794775072,3840979907951680,10569861031888000,9447359632313504,16332391878822272,17459426763310496,17452797941712819651,16446479917569609089,310548332623141800161,13441237917481634531472,15878587789331651596464],
    [18310418596464000,3772843461870656,9504536384472256,10535950020118752,17111884463453313,18545877532813761,17450612051353605568,201851699699048001664,312815931282868865185,494003232132763359408,17096674507289081943280],
    [14894205780475009,6103475290386560,3772843461936192,9505635896104976,17281446484287536,3462577211609537,160546818930077153293,348592699309484548320,312815996563281351712,127270822781224292528,533816214790446781680],
    [3840979907951680,10569861031888000,9447359632313504,11697948083782848,11732213736671521,585788259888990240,545399935709091267,303269856072435937,413502457689346272,547093969599122536307920,18150467544063377704952048],
    [11827975131595904,16332394971866496,17043748055029187,12703113210370208,16304738602756204,586952709339579648,122911356801301568,369698911651629441,17878349554641844640,14659913130895726449808,13763827619908865049563248],
    [3840979907951680,10569861031888000,9447359632313504,11697948083782848,11732213736671521,545399935709091267,303269856072435937,413502457689346272,18745224316447687695,547093969599122536307920,16580249843940084359408],
    [18306157999425568,11732213736671521,17244915593610496,12921951802822880,16120265859772833,122911356868410432,517248075626094784,545399935709091267,383318370584393455904,452421985165526469712,17507007027171720241060016],
    [11836635836988512,16332391878822272,17459426763310496,10701999939235074,16292945860038017,585933395488541728,413353811895161920,547580302606840961,202232453872442816640,13441237910067251021936,469223462047814711874704],
    [18310418596464000,3772843461870656,9504536384472256,10535950020118752,17111884463453313,545331626605971904,593468081050040361,305484307889338529,6459244219860069396608,15808103428248430581936,17096674507289081943280],
    [3840979907951680,15180105033024896,16237831863436608,17457261935894635,17043747990902211,585795825215550496,189583685746525312,12121666180907012387,16590452169267945537,458117941143244215440,13763827619908865049563248],
    [8418351827190976,15180410848126336,16155573590694176,17043747990909091,14958036680655201,121963713103182912,515848507520824705,18708280725754418208,17658805563539103755,12225882755334389402704,508114423892981455132848],
    [8418351827190976,15180410848126336,16155573590694176,17043747990909091,16120472696632705,121963713103182912,478657173780965729,17658805563539103755,598843970325112230944,419959767265909443664,508114423892981455132848],
    [18310418609015840,6160025010843776,9060395719758944,11697959894942912,17111884456113281,341292199850509376,413502457689346272,12014493723748731173,564978266782263849155,17008331896998582197456,18227007118384301285616],
    [9472643185083408,7285924986925184,15168115267961920,16166549065959648,13736388218587424,581492230730227073,305483372660197537,559608672078430057601,496200988483558543568,569594314665183451399,9973206080038521482400] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_2 :
    let keys : List (List ℕ) := [
    [11,11,11,11,11,12,13,13,13,13,17],
    [11,11,11,11,11,12,13,13,13,14,16],
    [11,11,11,11,11,12,13,13,13,15,15],
    [11,11,11,11,11,12,13,13,14,14,15],
    [11,11,11,11,11,12,13,14,14,14,14],
    [11,11,11,11,11,13,13,13,13,13,16],
    [11,11,11,11,11,13,13,13,13,14,15],
    [11,11,11,11,11,13,13,13,14,14,14],
    [11,11,11,11,11,13,17,17,17,17],
    [11,11,11,11,11,14,16,17,17,17],
    [11,11,11,11,11,15,15,17,17,17],
    [11,11,11,11,11,15,16,16,17,17],
    [11,11,11,11,11,16,16,16,16,17],
    [11,11,11,11,12,12,12,12,12,15,17],
    [11,11,11,11,12,12,12,12,12,16,16],
    [11,11,11,11,12,12,12,12,13,14,17],
    [11,11,11,11,12,12,12,12,13,15,16],
    [11,11,11,11,12,12,12,12,14,14,16],
    [11,11,11,11,12,12,12,12,14,15,15],
    [11,11,11,11,12,12,12,13,13,13,17],
    [11,11,11,11,12,12,12,13,13,14,16],
    [11,11,11,11,12,12,12,13,13,15,15],
    [11,11,11,11,12,12,12,13,14,14,15],
    [11,11,11,11,12,12,12,14,14,14,14] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [18310418609046912,3630902442132544,17041613659640845,11697817087280320,15142869379844385,413502457689346049,6307865611104033806,17522569683417544001,18995448069876885633,16681722593989079248,15011751046044887147451536],
    [3811366108445760,8418351827190976,15180410857432448,16155573590694176,16120472696632705,545399935678525603,18713875040916542496,17658805563539103755,15317029560990894433,419959767265909443664,508114423892981455132848],
    [18307087794775072,3840979907951680,10569861031888000,16332391878822272,17459426763310496,302315613268937888,17452797941712819651,9704499815072139489,16446479917569609089,13441237917481634531472,15878587789331651596464],
    [18342272154253327,14825033643296771,11731974137940257,17069271907807683,17185689317809163,339158111055250560,11978699080762295488,9704635393311317027,309570765700078963872,568403860196182725862,51967146400665673968],
    [9472643185083408,7285924986925184,15168115267961920,16166549065959648,13736388218587424,305483372660197537,18607751383372471681,311662690001203796128,559608672078430057601,496200988483558543568,569594314665183451399],
    [11762030104217856,16229216292248864,18233381856805231,16973547586328003,16055598356505708,18702614905894351904,3834258015860601312,17816528521232684100,16539892296234279393,14206014593274679408,391122179664204837981264],
    [18306295430323232,7257200336667776,17352879399900611,17149404447377569,14080534082981185,3933135997261528128,8158600693505499296,15510581016833329504,17309634727800772848,459408163931746994496,14733554337273053614605],
    [18310418596463631,6160025010843776,10665752792175680,9060396122412128,11697127745225920,12014912694587230497,17522569683027473537,13234330445872762080,562996682852370755779,421249902122379680976,531582499812774453488],
    [9583486262385696,18169822989820192,11697948083782848,11732213736684833,10390603032858050,13225117497651564768,11267980766511471239628848,12515904193210442754067536,17507007027171720240995536,18150467544063377704952048],
    [9583486262385696,18169822989820192,3772843461870656,17041613659641280,18545877532873153,564042364786724736450,547107419291305904348368,12515904193210442754067536,13763827619908865049563248,16259673896283106895337648],
    [9583518582643744,18169822989820192,3772843461870656,17041613659641280,18545877300089281,18049353590795047177666,17097106852853309414608,12515904193210442754067536,13763827619908865049563248,16259673896283106895337648],
    [18306119537985568,3840979907951680,10569861031888000,9447359632313504,17043916632495555,9931678288562078877921,430119613122152032798864,547093969599116093856976,16259673896283106895337648,18150467544063377704952048],
    [17176893981885835,18135596124013696,5924490186132527,15174607474885952,11751760037291116,569570937870815212975430,469112787520975762723984,497559956691261987101040,264690075610194822603279,11267980765148076821186608],
    [16332394971866496,17043748055029187,12703113210370208,16304738602756204,586952709339579648,122911356801301568,378495204211393664,369698911651629441,558698423582243232,14659913130895726449808,13763827619908865049563248],
    [3840979907951680,10569861031888000,9447359632313504,11732213736671521,585788259888595983,374334339080684736,545399935709091267,303269856072435937,413502457689346272,547093969599122536307920,16580249843940084359408],
    [3840979907951680,15171550531913088,17457261935894635,17043747990902211,585795825215550496,189583685746525312,519609648222078272,378811627515154723,16590452169267945537,458117941143244215440,13763827619908865049563248],
    [3840979907951680,9447359632313504,11697949493068992,11732213736671521,585788259888595983,338235563891065984,545399935709091267,303269856072435937,13232078646059076832,17096686549972579259622,16580249843940084359408],
    [9472643185083408,15168115267961920,18335986512764289,9546355226904737,187429910081745024,304358095703999680,340425722236635360,546492542009586817,450113969146967696480,496200988483558543568,567202121702882126536944],
    [18306119279645728,3840979907951680,10566761411871872,9477188034347079,302315269863312544,519585458966267200,545399935709091267,449563166014441889,420142437037521275024,18094532507224960666976,15362032046014042739920],
    [3840979907951680,15171550531913088,17043747990902211,16201613217798401,189583638368653664,558632381948436587,378811627515154723,18745505791424410656,16627508743106505184,14316320900656501904,13763827619908865049563248],
    [14824965997561859,11697948096267456,11732213736671521,17185690480742624,338235563891065984,545399935709091267,303269856072435937,9674086430474964128,17762620631326921958,599847178125926498671,16580249843940084359408],
    [18306157999425568,11732213736671521,17244915593610496,12921951802822880,122911356868410432,517248075626094784,515848507520823713,11978698850581911840,17452797942690922947,14477503525296847038544,17096686549965063068869],
    [6160025010843776,9060395719758944,11697959894942912,17111884456113281,585933395488803872,341292199850509376,413502457689346272,12014493723748731173,564978266782263849155,569593962821466661104,17008331896998582197456],
    [18306119279641613,3840949769209312,9447352183228576,13839732180257185,341581334023603328,555292140796821955,303199648354928865,529664394177328481600,565441893588428499970,420147862851485272208,14340976687695795408] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_3 :
    let keys : List (List ℕ) := [
    [11,11,11,11,12,12,13,13,13,13,16],
    [11,11,11,11,12,12,13,13,13,14,15],
    [11,11,11,11,12,12,13,13,14,14,14],
    [11,11,11,11,12,12,17,17,17,17],
    [11,11,11,11,12,13,13,13,13,13,15],
    [11,11,11,11,12,13,13,13,13,14,14],
    [11,11,11,11,12,13,16,17,17,17],
    [11,11,11,11,12,14,15,17,17,17],
    [11,11,11,11,12,14,16,16,17,17],
    [11,11,11,11,12,15,15,16,17,17],
    [11,11,11,11,12,15,16,16,16,17],
    [11,11,11,11,12,16,16,16,16,16],
    [11,11,11,11,13,13,13,13,13,13,14],
    [11,11,11,11,13,13,15,17,17,17],
    [11,11,11,11,13,13,16,16,17,17],
    [11,11,11,11,13,14,14,17,17,17],
    [11,11,11,11,13,14,15,16,17,17],
    [11,11,11,11,13,14,16,16,16,17],
    [11,11,11,11,13,15,15,15,17,17],
    [11,11,11,11,13,15,15,16,16,17],
    [11,11,11,11,13,15,16,16,16,16],
    [11,11,11,11,14,14,14,16,17,17],
    [11,11,11,11,14,14,15,15,17,17],
    [11,11,11,11,14,14,15,16,16,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [5717819466756224,3952997920048192,17459426764359072,16304738766491009,269130150129746112,514582861327735938,18749868655745502240,16627331851853564288,17522569641379433892,16590533462192167088,469101079296400081130640],
    [14824965997561859,11697949493068992,17043747990909379,17185690479598603,375186537815574817,303265619055741153,18745224316435085327,10823786156190172288,9674086430474964128,568403860341137872102,51967153896326111472],
    [18342272154253327,14825033643296771,11731974137940257,17185689317809163,546216704206942659,303269856040978657,10853059553768080512,11978699080762295488,309570765700078963872,568403860196182725862,1623973325020799216],
    [18305920599665696,15180413971730816,3772843461870656,17041613659641280,543179951938311553,593468081050030529,12515904193210442754067536,13763827619908865049563248,15011751046044887147451536,16259673896283106895337648],
    [14824965997561859,11697949493068992,17043747990909379,17185690479598603,375186537815574817,18745224316435085327,10823786156190172288,9674086430474964128,9704635394307918049,17762620631326921958,51967153896326111472],
    [14824965997561859,11835666222613696,11724586794191137,17043747991066051,338243317380942976,9663953331313380512,9704499809783716961,17598173208966634507,17762620635621889254,599847178125926512655,1623973559264289008],
    [9583486262385696,4973583049728288,15812162958501024,13834344389388643,550822558317317570,17526010025908146688,547093969599116257533136,11267980766511471239628848,13763827619908865049563248,16259673896283106895337648],
    [6160025010843776,3952997920048192,8413952947520704,16093908223409250,547580302606840961,599995796983422159904,17096686892187893538000,15011751046044887147451536,16259673896283106895337648,18150467544063377704952048],
    [8418184323470368,18135661890677952,13985001056208128,14078427240315233,543185694274005185,492381309448613933344,391228248442628667903056,567202110751980553279728,11267980766511471239628848,16259673896283106895337648],
    [18092776334208463,12533447307344960,2747826935344513,13519983874312336,552201373908087817,12065615231147927843296,7538141117099640239216,380567148352514399670320,11491195261913439270906114,530567995017976406547728],
    [8418184323470368,18135661890677952,13985001056208128,14078427240315233,543185694274005185,15756201902351418798368,391228248442628667903056,508114809258847094577328,567202110751980553279728,11267980766511471239628848],
    [18135661890677952,16332391878822272,17459431058277792,16304731250298241,543185554929497281,282463801792054429910336,315490280101797449173040,391117567978186410593360,469117220188902723357860,508114808950749595310256],
    [14824965997561859,11835666222613696,11724586794191137,17043747991066051,10823786156190182528,9663953331313380512,9704499809783716961,17598173208966634507,17762620635621889254,50749166410998000,599847178125926512655],
    [9574896327793696,11827975131595904,11662741275674913,12715247730397381,18884063221307939104,17626321860549840322,17725065960999387177200,11267980766511471239628848,13763827619908865049563248,17507007027171720240995536],
    [8418184323470368,18135661890677952,16974552949208385,16201686428361121,16696540481144789312,17876236222752623968,391121999520219743161424,544266620703954633399504,11267980766511471239628848,15011751046044887147451536],
    [18088554689375424,5038383564325984,2753739090208961,18376558111036899,6242353272540150848,277250821712053962176,553453071385013429511,15011751046044887147451536,16259673896283106895337648,17507007027171720240995536],
    [8461023611848864,18135661890546880,10569861031888000,9477050595805409,9674099624606012448,556222150807423199425,17725065960999392290055,547093980550017830788304,11267980766511471239628848,16259673896283106895337648],
    [8418184355022144,18135665279675584,5924490179609728,15180105033024896,12121666175734260834,556222150876142676161,348653096418289954850864,469118320158993529616528,508109044343226561075376,530567995006082699501071],
    [9583518571267392,18169822989820297,10151077230318660,8413952941229248,6279612596827029569,18049353590795047177666,15878587779710761179312,18227006977646808832240,13648127332981548541938186,16943163847814913799200976],
    [18088554689375424,13985001056208128,14078427240315233,16974552946062529,8664092576548197408,15756201902351418798368,17725065960999392289991,391228248275204563928176,508114809258847094577328,11195822656633460021528624],
    [1200056086736064,13985001056208128,14078427367029089,16974552946062529,8620251876146972160,15756202968814212755744,349869458019795625672784,391228248275204563928176,508114809258847094577328,567202110751980553279728],
    [12600647264535566,18203666144527680,17244915593839872,12844924572801312,530896891843759587747,528228871701323068455,534284589151666052304,391122006275619184217168,11267980766511471239628848,13763827619908865049563248],
    [9574896323771424,18451297966693664,11697719489333537,12822959977797669,387579055376275965056,569593972449507189968,18050402759909633854914,13370770993512683999344,11267980766511471239628848,17161648202608219331368176],
    [8418077284832288,18135661890677952,7010900704887280,15812162958501024,556222150876142676161,453401266340844863843,18188934468617566854598,469117220188902559683728,508114820209748663736496,11267973848982443598547184] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_4 :
    let keys : List (List ℕ) := [
    [11,11,11,11,14,14,16,16,16,16],
    [11,11,11,11,14,15,15,15,16,17],
    [11,11,11,11,14,15,15,16,16,16],
    [11,11,11,11,15,15,15,15,15,17],
    [11,11,11,11,15,15,15,15,16,16],
    [11,11,11,12,12,12,12,12,12,14,17],
    [11,11,11,12,12,12,12,12,12,15,16],
    [11,11,11,12,12,12,12,12,13,13,17],
    [11,11,11,12,12,12,12,12,13,14,16],
    [11,11,11,12,12,12,12,12,13,15,15],
    [11,11,11,12,12,12,12,12,14,14,15],
    [11,11,11,12,12,12,12,13,13,13,16],
    [11,11,11,12,12,12,12,13,13,14,15],
    [11,11,11,12,12,12,12,13,14,14,14],
    [11,11,11,12,12,12,13,13,13,13,15],
    [11,11,11,12,12,12,13,13,13,14,14],
    [11,11,11,12,12,12,16,17,17,17],
    [11,11,11,12,12,13,13,13,13,13,14],
    [11,11,11,12,12,13,15,17,17,17],
    [11,11,11,12,12,13,16,16,17,17],
    [11,11,11,12,12,14,14,17,17,17],
    [11,11,11,12,12,14,15,16,17,17],
    [11,11,11,12,12,14,16,16,16,17],
    [11,11,11,12,12,15,15,15,17,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [8418077284832288,18135661890677952,7010900704887280,15812162958501024,556222150876142676161,453401266340844863843,352124572579862498248944,469117220188902559683728,508114820209748663736496,582045552566911795109318],
    [16332391878822272,17459426763310496,17111881175118977,16304731257481313,201851699561645612128,19199865503376099880992,11003887467296358139952,13441237706375401998448,508114809258847090383024,15011751046044887147451536],
    [16332391878822272,17459426763310496,17111881175118977,16304731257481313,201851702923531263072,19199865503376099880992,11003887467296358139952,430119613122152032798832,469112781583372454565008,508114809258847090383024],
    [9476075508793519,17313471966492800,18373225088455712,17393359395298433,8379881683166179099840,16864012579036915470405,14553652694642769106064,15872715095417405184176,16767405933586129622256,530568111859811939991660],
    [8418077284832288,18135661890677952,7010900704887280,15812162958501024,17799108828036622362817,14501749799975275266403,14659913130903204990096,15878588131560924518576,352124572579862498248944,582045552566911795109318],
    [18310418596760608,11697959894942912,11716890212796709,197120800344780928,341292199850509376,289932663293645920,551736588560150723,413502457689346272,556244147038888176,560732120037694977153,17433810346687240740183248],
    [3840979907951680,9447359632313504,11732213736671521,585788259888595983,338235563891065984,374334339080684736,545399935709091267,303269856072435937,413502457689346272,17096686549972579259622,16580249843940084359408],
    [6160025010843776,9060395719758944,11697959894942912,585933395488803872,341292199850509376,374940486809684261,547580302595273857,413502457689346272,17655570834023428291,17799812705244356848,17433810346687240740183248],
    [3840979907951680,11697949493068992,11732213736671521,585788259888595983,338235563891065984,302315200952077472,545399935709091267,303269856072435937,13232078646059076832,534271454695194367206,16580249843940084359408],
    [9472643185083397,12612741900571712,17289037872215169,197120800347000839,370474307792813152,551837298995536384,517248082837479625,342463998127746306,16507152240666345889,13185185568500984385648,17097106852853309505744],
    [18306119279645728,3840979907951680,10566761411871872,302315269863312544,519585458966267200,545399935709091267,303269856072024135,449563166014441889,570125637200886631776,420142437037521275024,15362032046014042739920],
    [14824965997561859,11732213736671521,17185690480742624,338235563891065984,374334339080684736,545399935709091267,303269856072435937,18745224316435071343,9674086430474964128,17762620631326921958,16580249843940084359408],
    [14824965997561859,11697949493068992,17043747990909379,338243317380942976,375186537815574817,303265619055741153,549942095344933899,18745224316435085327,9674086430474964128,568403860341137872102,51967153896326111472],
    [14824965997561859,11835666222613696,11724586794191137,338243317380942976,302095605916961952,545399935709091267,303265619055741153,17762620635621889254,599847178125926512655,563141542686932179979,1623973559264289008],
    [14824965997561859,11697949493068992,17043747990909379,338243317380942976,375186537815574817,303265619055741153,18745224316435085327,9674086430474964128,17598177747267591179,17762620635621889254,51967153896326111472],
    [14824965997561859,11835666222613696,11724586794191137,338243317380942976,302095605916961952,545399935709091267,9704499809783716961,17598173208966634507,17762620635621889254,599847178125926512655,1623973559264289008],
    [8418184323470368,18135661890677952,16237831863436608,558632381961211232,543185694374668481,518453965707544993,391121999520219743161424,11267980766511471239628848,15011751046044887147451536,17507007027171720240995536],
    [11724586794191137,16901739392537830,37799077290224,378741319124026560,545399935714100675,18774739804076048815,10823786156190182528,9663953331313380512,9704499809783716961,17598173208966634507,485784479307071457283],
    [8418184323470368,18135661890677952,11662741275674913,378495204377855104,410321702186260640,17381942217027266753,14659913130903242642576,11267980766511471239628848,17507007027171720240995536,18150897934213446403097840],
    [8418184323470368,18135661890677952,16974552949208385,558632381961211232,518453965707544993,16696540481144789312,391121999520219743161424,544266620703954633399504,11267980766511471239628848,15011751046044887147451536],
    [12600647264536000,9511190496773312,17255031255439521,582517312719396896,340422547254413536,530896855283960947213,553764206787427508464,11267980766511471239628848,12515904193210442754067536,17502750826342577233632464],
    [18135661890546880,10569861031888000,9477050595805409,270752755579163680,302315613268937888,556222150807423199425,17725065960999392290055,547093980550017830788304,11267980766511471239628848,16259673896283106895337648],
    [18088554689375424,13985001056208128,16974552946062529,269382871129592864,450509675744967009,492381309448479715616,391228248275204563928176,508114809258847094577328,567202110751980553279728,11195822656633460021528624],
    [18092776334208463,17256292934627337,12533447307344960,87930461941312897,446991448008722576,12065615231147927843296,11892723386016064344112,7538141117099640239216,11491195261913439270906114,530567995017976406547728] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_5 :
    let keys : List (List ℕ) := [
    [11,11,11,12,12,15,15,16,16,17],
    [11,11,11,12,12,15,16,16,16,16],
    [11,11,11,12,13,13,13,13,13,13,13],
    [11,11,11,12,13,13,14,17,17,17],
    [11,11,11,12,13,13,15,16,17,17],
    [11,11,11,12,13,13,16,16,16,17],
    [11,11,11,12,13,14,14,16,17,17],
    [11,11,11,12,13,14,15,15,17,17],
    [11,11,11,12,13,14,15,16,16,17],
    [11,11,11,12,13,14,16,16,16,16],
    [11,11,11,12,13,15,15,15,16,17],
    [11,11,11,12,13,15,15,16,16,16],
    [11,11,11,12,14,14,14,15,17,17],
    [11,11,11,12,14,14,14,16,16,17],
    [11,11,11,12,14,14,15,15,16,17],
    [11,11,11,12,14,14,15,16,16,16],
    [11,11,11,12,14,15,15,15,15,17],
    [11,11,11,12,14,15,15,15,16,16],
    [11,11,11,12,15,15,15,15,15,16],
    [11,11,11,13,13,13,13,17,17,17],
    [11,11,11,13,13,13,14,16,17,17],
    [11,11,11,13,13,13,15,15,17,17],
    [11,11,11,13,13,13,15,16,16,17],
    [11,11,11,13,13,13,16,16,16,16] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [8418184323470368,13985001056208128,14078427240315233,578833815498304704,543185694274005185,15756201902351418798368,12225882763832145871984,508114809258847094577328,567202110751980553279728,11267980766511471239628848],
    [13985001056208128,14078427367029089,16974552946062529,269382871129592864,577660808390159552,15756202968814212755744,349869458019795625672784,391228248275204563928176,508114809258847094577328,567202110751980553279728],
    [11835666222613696,11724586794191137,17043747991066051,474398903821109251,18774739804075636751,10823786156190182528,9663953331313380512,9704499809783716961,17598173208966634507,17762620635621889254,50749166410998000],
    [18135661890677952,10569861031888000,9477050595805409,302315613268937888,8664088178533238208,17381942219979008193,553453071385013429511,11267980766511471239628848,16259673896283106895337648,17507007027171720240995536],
    [9574896327793696,11827975131595904,11662741275674913,406887927372716069,18884063221307939104,17626321860549840322,17725065960999387177200,430119613122152036896880,11267980766511471239628848,17507007027171720240995536],
    [8418184323470368,18135661890677952,16974552949208385,518453965704339873,16696540481144789312,17876236222752623968,391121999520219743161424,469117220188902723359888,544266620703954633399504,11267980766511471239628848],
    [9574896327793696,11827975131595904,11662741275674913,406887927372716069,18884063221307939104,564075086247176342978,553908311281230849264,430119613122152036896880,11267980766511471239628848,17507007027171720240995536],
    [16976815249961088,15168115267961920,18335980366240129,547580302606840961,18749868655632220335,451026992747923285088,13441099457947132563568,518132807623127638256,15011751046044887147451536,16259673896283106895337648],
    [8461023611848864,18135661890546880,9477050595805409,338235553025721472,9674099624606012448,556222150807423199425,17725065960999392290055,508114809258846926805168,547093980550017830788304,11267980766511471239628848],
    [18135661890677952,7010900704887280,15812162958501024,269378473083081760,17381942214879783105,453401266340844863843,352124572579862498248944,469117220188902559683728,508114820209748663736496,582045552566911795109318],
    [13985001056208128,14078427240315233,16974552946062529,578833815498304704,8664092576548197408,15756201902351418798368,12225882763832145871984,17725065960999392289991,508114809258847094577328,11195822656633460021528624],
    [8418184323471392,18135661890677952,17457157006167392,518453965704339873,16302379984341992768,17799108833262799365281,14659913130903210103952,352124398953483832657968,391121999520219743161424,544266620703954633399504],
    [9583518571267200,18169822989820297,10151082404774980,262867331887662272,561840208918392245698,200947602964025017346,569593962821462563056,13328249348614792808970,16259673896283106895337648,16943163847814913799200976],
    [3840979907951680,17152762708133056,16050983541279137,545399935709091267,599849436633481944096,527364985371795657952,531510371781401910480,391122006037826336064624,469117220188902559683728,16299703330923056622344368],
    [9574896323771424,18451297966693664,12822959977797669,374329848469391649,387579055376275965056,569593972449507189968,18050402759909633854914,13370770993512683999344,352124398953483476142128,17161648202608219331368176],
    [8418077284832288,18135661890677952,15812162958501024,224348822556386800,556222150876142676161,453401266340844863843,14659913121274999706768,352124572579862498248944,508114820209748663736496,582045552566911795109318],
    [17245956049437952,2762351480812865,16190841440803239,269381898354071872,529662036824268506240,18943729180217073380544,11003893130914071347280,11892651328654260994160,15401099797479203936432,17507007027445699355843080],
    [8418077284832288,18135661890677952,15812162958501024,224348822556386800,556222150876142676161,14501749799975275266403,14659913121274999706768,15878588131560924518576,352124572579862498248944,582045552566911795109318],
    [18310418596760608,6159516018517260,15812157427097703,437104425923787105,14551572987331067773072,17943283307177528374401,15757062029685376061728,13444557985200684994672,15878587789606530516144,341569541064496333815888],
    [18270698905744847,12533445063640128,11506951227063392,17670442761423302665,2814085980117905455,10958841401072397570,14320329756526151824,12178148747280460789449840,13539404531508109409094157,530567995017976406547728],
    [18270698614069679,12533445063640128,11506951227063392,17670442761423302665,2814085980117905455,10958841401072397570,458231137827181201552,391122006037826336064624,13539404531508109409094157,530567995017976406547728],
    [8418311226332544,18135661879143616,11827975098041472,11830365172852139052,17381942217027266753,13130294509557651616,14659913130903242642576,17096674507288918269136,12513399801948026611762697,18150897934213446403097840],
    [8418311056557440,18135661890677952,11662741275674913,11871681453427360896,17381942217027266753,13130294509557651616,14659913130903242642576,387648389979808667273264,547093584233250622184656,18150897934213446403097840],
    [18135661890869263,5924490037003392,15172304939517984,8592034982542017920,17381942212731974982,12121651123825414435,349869458126414918259760,469117220188902723359888,497559969042042783374544,16580249843940084359408] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_6 :
    let keys : List (List ℕ) := [
    [11,11,11,13,13,14,14,15,17,17],
    [11,11,11,13,13,14,14,16,16,17],
    [11,11,11,13,13,14,15,15,16,17],
    [11,11,11,13,13,14,15,16,16,16],
    [11,11,11,13,13,15,15,15,15,17],
    [11,11,11,13,13,15,15,15,16,16],
    [11,11,11,13,14,14,14,14,17,17],
    [11,11,11,13,14,14,14,15,16,17],
    [11,11,11,13,14,14,14,16,16,16],
    [11,11,11,13,14,14,15,15,15,17],
    [11,11,11,13,14,14,15,15,16,16],
    [11,11,11,13,14,15,15,15,15,16],
    [11,11,11,13,15,15,15,15,15,15],
    [11,11,11,14,14,14,14,14,16,17],
    [11,11,11,14,14,14,14,15,15,17],
    [11,11,11,14,14,14,14,15,16,16],
    [11,11,11,14,14,14,15,15,15,16],
    [11,11,11,14,14,15,15,15,15,15],
    [11,11,12,12,12,12,12,12,12,13,17],
    [11,11,12,12,12,12,12,12,12,14,16],
    [11,11,12,12,12,12,12,12,12,15,15],
    [11,11,12,12,12,12,12,12,13,13,16],
    [11,11,12,12,12,12,12,12,13,14,15],
    [11,11,12,12,12,12,12,12,14,14,14] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [6159516025790848,13877461420940324,14078155643238753,18749868655633730592,17522569683418910977,492381096484977938720,420142444451904784496,11011854159115316199504,16259673896283106895337648,18150467544063377704952048],
    [9517790442626080,18169820995651872,15173813778364800,17626321865884995010,14210304062152458593,277253354815045665984,496309074874451761328,391122006029328579595344,567202110751980553279751,11267980766511471239628848],
    [12533445063640128,11312234589731936,10323525242330466,18709195377927559183,15544743737304584576,556217367998487860577,12222562485006866973808,518132807634742581520,469223462047814843009168,13539404531508109409422416],
    [12533445063640128,11312234589731936,10701999941492066,18709195377916182959,17670442761423302665,556216408191438859649,14663396410371112863888,391122006037826336064624,423106391609628419034192,16580249844311762704656],
    [18092776334208463,17256292934627337,12533447307344960,2813774782122007937,14303726031435106448,12065615231147927843296,11221870372962343168258,11892723386016064344112,7538141117099640239216,530567995017976406547728],
    [18310418609015852,6160024912310400,9511202173715648,10893507292375007712,9775533036961728673,17943111314971105014913,15881890395987690855600,16580249743851202582791,352230641358286328170544,543640537347254523270352],
    [18135661890677952,15168115338945600,18406355259169153,17596807605397915072,556222148840632920071,451026968418300634208,530896710150338517168,555026295536438482160,12519299547041509918411856,15011751046044887147451536],
    [9574896323771424,11697719489333537,12822959977797669,18884063221315214624,387579055376275965056,564075086247176342978,569593972449507189968,13370770993512683999344,536556999665633356551408,11267980766511471239628848],
    [11765156840409344,16974552974665769,17290375677054209,16335976943831976224,275843556445060666752,592725828064773319872,553814451470897161456,352124398953782332885040,391121789865044222280816,547093584233250622184656],
    [12533445063640128,11312234589731936,10323525242330466,18709195377927559183,497285788677871800704,556217367998487860577,12222562485006866973808,14663406269482499475600,518132807634742581520,13539404531508109409422416],
    [18270698614069263,12533445063640128,11312234589731936,10958847940025888002,497280099936843862400,556216096994315382145,13222217760652250221648,14663406269482499475600,391122006037826336064624,16580249844311762704656],
    [18441467989559552,15167945721291840,18335942752615649,17305131127911191760,313750135667077199881,18049353589600925366337,12222561596899808283728,13441099211656527941744,15878587779677606323376,460707954682270189003872],
    [18161919208753408,15139290637997088,16994474950598896,17626321866149236162,10049023891368987508041,18020743098781591109825,14289319410909837476193,12220333166838715327536,12114186703370955342125,15435865936268832772272],
    [11765328639101184,12883406502463776,17290379972021505,276134069741954434432,591524669885556894912,556221839851801352233,341669189315904670213,553908311281231008968,391122006037826336064624,17506994695464019909914832],
    [17244927308143872,12575544219801888,9446289136992675,421037275332845023246,596319801926564152640,528228871831505209761,381956176101362404432,11003887475862297183748,16693618886922351285456,13763833204372402988978288],
    [12533445063640128,11312234589731936,10323525242330466,598694252093681893551,497431979743900897664,556217367998487860577,381955077656459478128,518132807634742581520,241220515747188487654480,469223462047814843009168],
    [8418283444279616,15206357656773696,15143001346088070,592749648984193472527,337209453471835861040,556222151039653287233,14394817358211756506208,11892688449000767095920,14659912910168931767440,16580249843940419903728],
    [8418283444283408,15206357656773696,15143001346088070,592749648984193472527,371543853464545264752,10790702511108275810352,17799108833268905191617,14394817358211756506208,14659912910168931767440,518132807623138121991],
    [16332391878822272,17459426772747680,197120800146600064,413353811899614272,361991600481909856,547376824236225665,342463998127746306,513952490074738049,406959180974557296,18749868655640710176,15011751046044887147451536],
    [3840881123703872,16893350145037763,262451445719182368,547687985115630628,505989214668792992,304358469558900752,340422547248061696,434893390852827491,305485407400954017,568403850306859998416,508114809258853369256112],
    [12612741900571712,17034843245289984,303124925595616261,370474307792813152,411037586298478793,553006287296771201,342463997727350120,366250707793228846,410194013176498288,6475035004386156843015,17097106852853309505735],
    [14824965997561859,11732213736671521,585788259888595983,338235563891065984,374334339080684736,545399935709091267,303269856072435937,549942095383763979,9674086430474964128,17762620631326921958,16580249843940084359408],
    [12612741900571712,17289037872215169,303124584471823365,197120800347000839,370474307792813152,551837298995536384,517248082837479625,342463998127746306,16507152240666345889,534284589151665922054,13185185568500984385648],
    [9472643185380384,9325520993072291,374344239718696128,376478664396087330,547587894184850561,552025349177127107,413460431345195136,15812184434317584,201851699561645612128,349495562361833034816,533816213726373780688] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_7 :
    let keys : List (List ℕ) := [
    [11,11,12,12,12,12,12,13,13,13,15],
    [11,11,12,12,12,12,12,13,13,14,14],
    [11,11,12,12,12,12,13,13,13,13,14],
    [11,11,12,12,12,12,15,17,17,17],
    [11,11,12,12,12,12,16,16,17,17],
    [11,11,12,12,12,13,13,13,13,13,13],
    [11,11,12,12,12,13,14,17,17,17],
    [11,11,12,12,12,13,15,16,17,17],
    [11,11,12,12,12,13,16,16,16,17],
    [11,11,12,12,12,14,14,16,17,17],
    [11,11,12,12,12,14,15,15,17,17],
    [11,11,12,12,12,14,15,16,16,17],
    [11,11,12,12,12,14,16,16,16,16],
    [11,11,12,12,12,15,15,15,16,17],
    [11,11,12,12,12,15,15,16,16,16],
    [11,11,12,12,13,13,13,17,17,17],
    [11,11,12,12,13,13,14,16,17,17],
    [11,11,12,12,13,13,15,15,17,17],
    [11,11,12,12,13,13,15,16,16,17],
    [11,11,12,12,13,13,16,16,16,16],
    [11,11,12,12,13,14,14,15,17,17],
    [11,11,12,12,13,14,14,16,16,17],
    [11,11,12,12,13,14,15,15,16,17],
    [11,11,12,12,13,14,15,16,16,16] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [14824965997561859,17043747990909379,338243317380942976,302095605916961952,378741319123764416,375186537815574817,303265619055741153,18745224316435085327,17598177747267591179,17762620635621889254,51967153896326111472],
    [12844924571984073,17289037872215169,403607740831798336,370474307792813152,551837298995536384,342463998127746306,366251176170488225,9699986703099462661,6307865616502362119,412037049015655762032,534284589151665922054],
    [9472643185380384,9325520993072291,374344239718696128,547587894184850561,552025349177127107,413460431345195136,6307865611301425376,10921736323797652544,16681756678718397648,505990136137554192,385514162466481217570],
    [18306119537985568,3840979907951680,548887581016884416,515005065002983648,545399935709091267,513631542039677345,13332687408254718968944,15011751046044887147451536,16259673896283106895337648,17507007027171720240995536],
    [9583486262385696,3952997920048192,581434335674249504,269246494112482496,550822558317317570,196237893650844802,391117567978186410593360,547093969599122536307920,16259673896283106895337648,18150467544063377704952048],
    [11835666545935552,16901739392537830,375175851936942369,545399935714100675,1656280193376496,18774739804076048815,15180764978345969667,10823786156190182528,9663953331313380512,9704499809783716961,17598173208966634507],
    [18269636715949088,11312237510016096,413353811899614272,543179951938311553,342463998127746306,15544743737304584576,420034350639144407152,12515904193210442754067536,15011751046044887278586000,18398857950067760880195856],
    [9582661628664864,15812162958501024,159145861498288416,550822723640004034,442699020460439907,17526010025908146688,14551356111484085145712,547093969599116257533136,11267980766511471239628848,16259673896283106895337648],
    [9583486262385696,3952997920048192,581434335674249504,269246494112482496,196237893650844802,17626321866140847554,391117567978186410593360,529473870244216093973712,583264227788297510002928,16259673896283106895337648],
    [3840979907951680,16093908281343200,585790458912245792,545399935709091267,513631707634993569,562896274271578920969,416646481507619308656,469117219880805228188816,16259513990622816887848112,17507007027171720240995536],
    [18124808640759040,17398850380893536,306671560396342281,519610619636516160,332499297038142914,530897276670683908513,13441237910067251024964,18202373209905640414416,11267980766511471239628848,12515904193210442754067536],
    [9583486262385984,3952997920048192,581434335674249504,269246494112482496,196237893650844802,564032302056307330498,18227006810286802018544,508114808950749595310256,529473870244216093973712,12515762175301965138997328],
    [18305951840995360,16050990863583649,122911357054464064,515005065189670112,545399935709091267,562896300704955144201,426645997063802172064066,469117219880805228188816,508109812206957790182576,547093969607678111161552],
    [13985001056208128,14078427240315233,270752862617801760,578833815498304704,543185694274005185,15756201902351418798368,12225882763832145871984,17725065960999392289991,508114809258847094577328,11267980766511471239628848],
    [18305951840995360,16050990863583649,122911357054464064,515005065189670112,545399935709091267,18019280801957225207817,13332680890299291124034,469117219880805228188816,508109812206957790182576,547093969607678111161552],
    [18270698905744847,11506951227063392,401070242036497472,87940186878684545,17670442761423302665,10958841401072397570,14320329756526151824,12178148747280460789449840,13539404531508109409094157,530567995017976406547728],
    [8421448498615680,18135661879143616,378495203140535424,369830021101069356,17381942217027266753,13130294509557651616,458122285340726236304,547093584233250622184656,12513399801948026611762697,18150897934213446403097840],
    [18135661890677952,11553090989113409,269385959242630528,370990045380838528,17381942217027266753,13130294509557651616,14659913130903242642576,17096674507288918269136,12513399801948026611770416,18150897934213446403097840],
    [8418184323471392,18135661890677952,521766890035774784,518453965704339873,17876236222752623968,17381942219989391521,14659913130903210103952,391121999520219743161424,544266620703954633399504,11267980766511471239628848],
    [18135661890677952,16974552949208385,269382871129592864,518453965704339873,16696540481144789312,17876236222752623968,349869458116851505563696,391121999520219743161424,469117220188902723359888,544266620703954633399504],
    [16329263879062848,10390596812705218,518454371716172193,444072345874934946,17670348300025597280,314039531624093418505,598484661160043316480,18202373209900402835664,11267980766511471239628848,12515904193219989528939600],
    [16974552974665769,17290375677054209,376485430200305920,519335052506794272,8620111138895500672,592725828064773319872,553814451470897161456,391121789865044222280816,547093584233250622184656,11267980766511471239628848],
    [9582661628664864,4973308171827488,513459921782940832,442699020460439907,17626324064908250562,560832320829297562112,14551356111484085145712,17096686549965063068880,352230641358286328170544,16259673896283106895337648],
    [8418184323471392,18135661890677952,558629018117868896,518453965704339873,16302379984341992768,556222151039660532897,14659913130903210103952,352124398953483832657968,391121999520219743161424,544266620703954633399504] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_8 :
    let keys : List (List ℕ) := [
    [11,11,12,12,13,15,15,15,15,17],
    [11,11,12,12,13,15,15,15,16,16],
    [11,11,12,12,14,14,14,14,17,17],
    [11,11,12,12,14,14,14,15,16,17],
    [11,11,12,12,14,14,14,16,16,16],
    [11,11,12,12,14,14,15,15,15,17],
    [11,11,12,12,14,14,15,15,16,16],
    [11,11,12,12,14,15,15,15,15,16],
    [11,11,12,12,15,15,15,15,15,15],
    [11,11,12,13,13,13,13,16,17,17],
    [11,11,12,13,13,13,14,15,17,17],
    [11,11,12,13,13,13,14,16,16,17],
    [11,11,12,13,13,13,15,15,16,17],
    [11,11,12,13,13,13,15,16,16,16],
    [11,11,12,13,13,14,14,14,17,17],
    [11,11,12,13,13,14,14,15,16,17],
    [11,11,12,13,13,14,14,16,16,16],
    [11,11,12,13,13,14,15,15,15,17],
    [11,11,12,13,13,14,15,15,16,16],
    [11,11,12,13,13,15,15,15,15,16],
    [11,11,12,13,14,14,14,14,16,17],
    [11,11,12,13,14,14,14,15,15,17],
    [11,11,12,13,14,14,14,15,16,16],
    [11,11,12,13,14,14,15,15,15,16] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [18092776334208463,12533447307344960,552201380253806601,87930461941308801,14303726031435106448,12065615231147927843296,11221870372962343168258,11892723386016064344112,7538141117099640239216,530567995017976406547728],
    [18135661890677952,17457157006167392,269385070152849440,518453965704339873,16302379984341992768,17799108833262799365281,12222417481711732427856,14659913130903210103952,352124398953483832657968,544266620703954633399504],
    [5038383564325984,18376558111032495,81186056673864896,195073539924068864,276826424111813170624,90234526071612942537,496200988489799571632,553453071385013429511,15011751046044887147451536,17507007027171720240995536],
    [9574896323771424,12822959977797669,590126975666036000,374329848469391649,387579055376275965056,564075086247176342978,569593972449507189968,13370770993512683999344,352124398953483476142128,17161648202608219331368176],
    [8456628911281184,18135661890546885,293308414014196965,303265619317557473,457979224827035160585,496205868416842698960,534271607518685991142,569570142425868116863169,352119960893844070860848,567202110751980553279760],
    [12533445063640128,11312234589731936,584662355661592591,330352807754575106,497285788677871800704,556217367998487860577,12222562485006866973808,14663406269482499475600,518132807634742581520,13539404531508109409422416],
    [18135661890677952,17457157006167392,269385070152849440,518453965704339873,521676159498943890752,556222151039462480161,12222417481711732427856,14659913130903210103952,352124398953483832657968,544266620703954633399504],
    [18310418609046543,6160026014331008,547580300687946881,514653219428211842,129503654131864339520,14658794583463940953232,15878587789338966366384,17096686620341323437296,518132816184981331152,268552822023260571436224],
    [11312237516401760,18197070259399938,584662295520673967,401082260332512320,15912963203608696066432,17798915103818100419969,11892723386007771284592,7542717848343228287280,14659918539668466075792,518132807760566589712],
    [12533445063640128,11506951227063392,584662355650229711,17670442761423302665,2814085980117905455,10958841401072397570,14320329756526151824,391122006037826336064624,13539404531508109409094157,530567995017976406547728],
    [6159516025790848,13877461420940324,450510604591249761,18749868655633730592,17522569683418910977,15386909265155560576,420142444451904784496,11011854159115316199504,16259673896283106895337648,18150467544063377704952048],
    [3952997920048192,17111881175118977,197120800344780928,18749868655633533984,8615887813840733376,16480162020771076165,534271465380871675088,469117220188902723261584,567202110751980557440240,16259673896283106895337648],
    [8418311056557440,18135661890677952,369698911651629345,11871681453427360896,17381942217027266753,13130294509557651616,12220254591671872784432,14659913130903242642576,547093584233250622184656,18150897934213446403097840],
    [8418184323471392,18135661890677952,518453965704339873,16302379984341992768,17876236222752623968,17381942219989391521,14659913130903210103952,352124398953483832657968,391121999520219743161424,544266620703954633399504],
    [5038383564325984,18376558111032495,81186056673864896,6242353277570615808,2819828939734034633,276826424111813170624,496200988475878676656,553453071385013429511,15011751046044887147451536,17507007027171720240995536],
    [8461023611848864,18135661890546880,338235553025721472,9674099624606012448,9704142813108702433,556222150807423199425,496205879111081662640,17725065960999392290055,547093980550017830788304,11267980766511471239628848],
    [3952997920048192,17111881175118977,585933395490802720,6307865611031818368,16480162020771076165,275695108315606942912,534271465380871674032,469117220188902723261584,508114809258847090479312,567202110751980557440240],
    [16974552974665769,17290375677054209,376485430200305920,8620111138895500672,16335976943831976224,592725828064773319872,11003887263920025503792,12222568114506401186928,17722062436381560579312,17506994695464019909914832],
    [17183491020101664,16237801470330176,543259216540145953,18570918770567918784,17876128774521728007,530896860879963496865,11003887474727401392176,14401658713871276414096,391116449993147339376912,547093969599116257531120],
    [15168115271836736,18335942752615649,590152330060989696,17626321865075494338,17305541579946239184,10040006491813017860105,12222561596899808283728,13441099211656527941744,15878587779476685461680,460707954682466942755936],
    [18135627530808512,10569861032053792,270752755578177696,17381968779017627841,309571187987392398464,310532570027680402657,496205879111081662640,553908311281231009063,547093980550017830788304,11267980766511471239628848],
    [15168115267961920,18335942752615649,590126975665873184,17626321866149236162,313750202869156808128,450232142598064481376,553453071385008314608,12222561596899808283728,13441099211656527941744,16259673896283106895337648],
    [18135661890677952,17457157006167392,518453965704339873,8620322244894201888,521676159498943890752,556222151039462480161,458122285340725315728,12222417481711732427856,352124398953483832657968,544266620703954633399504],
    [15168115267961920,18335942752615649,590126975665873184,17626321866149236162,313750202869156808128,553453071385008314608,14394817740817878656096,12222561596899808283728,13441099211656527941744,508114809258847090479312] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_9 :
    let keys : List (List ℕ) := [
    [11,11,12,13,14,15,15,15,15,15],
    [11,11,12,14,14,14,14,14,15,17],
    [11,11,12,14,14,14,14,14,16,16],
    [11,11,12,14,14,14,14,15,15,16],
    [11,11,12,14,14,14,15,15,15,15],
    [11,11,12,17,17,17,17,17,17],
    [11,11,13,13,13,13,13,15,17,17],
    [11,11,13,13,13,13,13,16,16,17],
    [11,11,13,13,13,13,14,14,17,17],
    [11,11,13,13,13,13,14,15,16,17],
    [11,11,13,13,13,13,14,16,16,16],
    [11,11,13,13,13,13,15,15,15,17],
    [11,11,13,13,13,13,15,15,16,16],
    [11,11,13,13,13,14,14,14,16,17],
    [11,11,13,13,13,14,14,15,15,17],
    [11,11,13,13,13,14,14,15,16,16],
    [11,11,13,13,13,14,15,15,15,16],
    [11,11,13,13,13,15,15,15,15,15],
    [11,11,13,13,14,14,14,14,15,17],
    [11,11,13,13,14,14,14,14,16,16],
    [11,11,13,13,14,14,14,15,15,16],
    [11,11,13,13,14,14,15,15,15,15],
    [11,11,13,14,14,14,14,14,14,17],
    [11,11,13,14,14,14,14,14,15,16] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [18270696735021071,11312237516401760,232233589017807952,10958847940025888002,491485157987510915456,13142670359936374178880,17798925062126178577793,11892723386007776399395,14659918539668466075792,518132807760566589712],
    [15168115267973184,17152736915240129,580340155018292416,603307240133635546497,450230981513743344736,346179580363030957136,529202274771005479088,559182741884397459728,8577031511994003690528,15011792371075067899122832],
    [15168115271836736,17254717691499824,576782296546557153,313750202869156808128,604315985981964624166,564042299682415818817,420034349030515478640,496205868114925197488,460707954682466942755936,391121964617322631040080],
    [17244927308143872,9446289136992675,402408491359410464,421037275332845023246,596319811651443852608,528228871831505209761,381956176101362404432,11003887475862297183748,16693618886922351285456,430119786747997958770800],
    [15168115271836736,18335942752615649,590126975665873184,313750202869156808128,564042299675028917698,553764196093158139088,14397123583827092350048,12222561596899808283728,13441099211656527941744,15878587779476685461680],
    [16332391878822272,17459426763310496,521751635288198529,10020057339812499188843536,11267980766511471239628848,12515904193210442754067536,13763827619908865049563248,15011751046044887147451536,16259673896283106895337648],
    [1247097855869104,5038383564144736,8365767400596323680,18924489823215454223,2819828596136646703,18784774980533456130,15505904556246798533,17096674507289081943280,15011751046044887147451536,530567995006082701827280],
    [3952997920048192,17111881175118977,18749868655633533984,6307865611031818368,8615887813840733376,16480162020771076165,16695983293152239824,469117220188902723261584,567202110751980557440240,16259673896283106895337648],
    [11765328840427776,10673423401491560,8664088178870785056,18570911074094290272,13192640144398689286,17309634727531320615,556222150944895707329,378562880838615173168,12519303950164117372897801,17507007027171720240995536],
    [17183491020101637,16237801470330176,17876128774521728007,17375462823837374753,16590526902498859265,11935926818474855824,594269400658173401120,11003887474727401392176,547093969599116257531120,14747298523004593054585346],
    [3952997920048192,17111881175118977,18749868655633533984,6307865611031818368,8615887813840733376,16480162020771076165,534271465380871674032,469117220188902723261584,508114809258847090479312,567202110751980557440240],
    [16976815252180999,18335745996692865,18749868655641723055,15532150070938151970,17522566323310179457,556244147038757104,14407416565267181112352,13554116122016055696496,15878431631467594520752,15011751046044887147451536],
    [17183491020101664,16237801470330176,18570918770567918784,17876128774521728007,17375462823837374753,16590526902502105505,12222389062285854355536,14401658713871276414096,352124399191276844484656,547093969599116257531120],
    [5924490179547151,11828551708976236,18570882581173475360,15538798000304328000,15506422693786425520,562852461069674262539,556222709736482813254,561978761512602477840,469112787212871988778128,11267980766511471239628848],
    [12600515000534464,9511190496746528,18640554007020700864,10893623111578683616,14236376576390636045,553777651647754149025,564982708643579502832,11003887537664778403905,12222562688714854665296,17502750826342577330197712],
    [17183491020101637,16237801470330176,17876128774521728007,17375462823837374753,11935926818474855824,594269400658173401120,530896860879963496865,11003887474727401392176,460853078843880845251074,547093969599116257531120],
    [17183491020101664,16237801470330176,18570918770567918784,17876128774521728007,17375462823837374753,530896860879963496865,11003887474727401392176,12222389062285854355536,14401658713871276414096,547093969599116257531120],
    [17184649554991107,16093908281343200,12877132982848357760,18640554141627680064,16590524571582742947,16830678369280659425697,11003892884623463619632,13332680890648126066186,14663233188994348061840,17096674199191586774224],
    [5924490179547151,11828551708976236,18570882581173475360,15538798000304328000,562852460964544381290,556222709736482813254,496205526201168697520,561978761512602477840,14659953134468082013328,11267980766511471239628848],
    [16237801470330176,17071169006054407,17595894804584104112,16590526902498859265,594269260915198506176,556222151039462480161,343871483585231293488,533816214790419518704,391116450002214113578384,460853078844052643942914],
    [17183491020101637,16237801470330176,17876128774521728007,17375462823837374753,594269400658173401120,530896860879963496865,381949658191195385936,11003887474727401392176,14401658713871276414096,547093969599116257531120],
    [18270696735021071,11312237516401760,10958847940025888002,7431474848576179280,491485157987510915456,16191650242512591120,13142670359936374178880,17798925062126178577793,11892723386007776399395,14659918539668466075792],
    [16237801462104367,17071169006054407,16154459221945226384,563068633746691331312,594269260915198506176,556222151039462480161,530896860887543552257,343871483585231293488,450051834512969668098,12515726400070851637611920],
    [9583486262543808,1586050196734444,16693799395501710726,601984172091979872544,565165916002515456013,562958186610732469698,453323796951318604898,420038685738614722672,11003886385078042956848,543085189399566681839024] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_10 :
    let keys : List (List ℕ) := [
    [11,11,13,14,14,14,14,15,15,15],
    [11,11,13,16,17,17,17,17,17],
    [11,11,14,14,14,14,14,14,14,16],
    [11,11,14,14,14,14,14,14,15,15],
    [11,11,14,15,17,17,17,17,17],
    [11,11,14,16,16,17,17,17,17],
    [11,11,15,15,16,17,17,17,17],
    [11,11,15,16,16,16,17,17,17],
    [11,11,16,16,16,16,16,17,17],
    [11,12,12,12,12,12,12,12,12,12,17],
    [11,12,12,12,12,12,12,12,12,13,16],
    [11,12,12,12,12,12,12,12,12,14,15],
    [11,12,12,12,12,12,12,12,13,13,15],
    [11,12,12,12,12,12,12,12,13,14,14],
    [11,12,12,12,12,12,12,13,13,13,14],
    [11,12,12,12,12,12,13,13,13,13,13],
    [11,12,12,12,12,12,14,17,17,17],
    [11,12,12,12,12,12,15,16,17,17],
    [11,12,12,12,12,12,16,16,16,17],
    [11,12,12,12,12,13,13,17,17,17],
    [11,12,12,12,12,13,14,16,17,17],
    [11,12,12,12,12,13,15,15,17,17],
    [11,12,12,12,12,13,15,16,16,17],
    [11,12,12,12,12,13,16,16,16,16] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [15168115271836736,18335942752615649,17626321865075494338,604313374609027597568,381955049903119008880,420034350364266500176,553764196093158139088,10040006491813017860105,14397123583827092350048,15878587779476685461680],
    [12892202595485984,10673514701098241,12047530879182113024,465643604147944127795312,10020057339812499188843536,11267980766511471239628848,12515904193210442754067536,17507007027171720240995536,18150467544063377704952048],
    [18372018271501353,6170770978934790,423343118486134489409,497069301582536224769,530536643354893497455,18957943568104230027,378562677164417826860,384256662874108595723,553907934184147726576,469223462047814711874704],
    [15168115271836736,18335942752615649,604313374609027597568,563966999860645105090,450152250843320460384,371647604481253835888,420034350364266500176,553764196093158267406,10040006491813017860105,15878587779476685461680],
    [11827975131696256,11662741275674913,416653237624391271584,14659913130903210136720,10020057339812499188843536,11267980766511471239628848,13763827619908865180697712,17507007027171720240995536,18150467544063377704952048],
    [12892202595485984,10673514701098241,385518663078042077440,391228248442628667903056,465643604147944127795312,10020057339812499188843536,11267980766511471239628848,17507007027171720240995536,18150467544063377704952048],
    [10598680136615040,9447362914654368,9937152413914416810209,17725065961266950021360,349869458116851505563696,10060086774452448915850256,13691774637556955540951152,16259673896283106991902896,17507007027164224580462800],
    [11827975131696256,11662741275674913,13332891476569228510368,313126791869140600062992,469117220188902723261584,544266620703954633399504,11267980766511471239628848,13763827619908865180697712,18150467544063377704952048],
    [9435018874104096,18169822989820105,577579314896645948607938,387648389979808667338240,508114808950749595310256,547093969599116257434832,567202110751980553281776,12515909749254563405332560,13763827619908865049563248],
    [16151073334238370,190811597702180077,486569361293131072,542910438216867885,124413290619371778,193947811485658592,15904518751924451,109745772410830992,447140049718611233,544282798802934988,13763827619908865049595984],
    [16904351439655240,197120490172887168,413354184413619264,378761351694531680,304417843196429504,340422547250219232,547580301592867969,342464008725831745,296650818754644129,18749870982509431840,547093969599116093859024],
    [17289037872215169,303124584471823365,197120800347000839,403607740831798336,370474307792813152,551837298995536384,517248082837479625,342463998127746306,366251176170488225,534284589151665922054,13185185568500984385648],
    [16119022446022049,122174617389664736,373850690174391488,375468252001837121,83496031509292544,519123565237445643,545149246963586499,504842210265701584,9666248943706816544,9702141403462765648,13549642757107188374541],
    [17289037872215169,197120800347000839,403607740831798336,370474307792813152,551837298995536384,517248082837479625,342463998127746306,366251176170488225,9699986703099462661,412037049015655762032,534284589151665922054],
    [10566761411871872,122911353605719520,302315269863312544,519585458966267200,552201309453921282,545399935709091267,303270017099106529,18783747003730002957,14385980696030164014,433861038375703760,420142437037521275024],
    [16901739392537830,586710618877657519,378741329559454912,375175851936942369,545399935714100675,1656280193376496,15180764978345969667,10823786156190182528,9663953331313380512,9704499809783716961,17598173208966634507],
    [18135661890677952,269381898351052160,519609648222078272,582413653483291663,543185694374668481,518453965707544993,534271420568457975024,11267980766511471239628848,12515904193210442754067536,15011751046044887147451536],
    [16974373498066305,584633573741505568,485773241790763392,413353811899614272,361991600481909856,342463998127746306,13441099220686860357744,567202110751980553279760,12515904193210442754067536,15011751046044887278586000],
    [3840979907951680,585790458912245792,548888406660257801,515005065002983648,545399935709091267,513631707634993569,426645997064151007006218,469117219880805228188816,508109812206963027744944,17507007027171720240995536],
    [17111884396344449,585799156017269792,341304154988254272,289932736987346080,552025349177127107,6307865611301425155,13126207829820082288,16259673896283106895337648,17507007027171720240995536,18150467544063377704952048],
    [18269636715949088,413353811899614272,361991369426091104,543179951938311553,342463998127746306,15544743737304584576,420034350639144407152,391122006275619184217168,15011751046044887278586000,18398857950067760880195856],
    [3952997920048192,197120800344780928,269246494179591360,547580302606840961,515005063149096005,18749868655633533984,17096686892187893538000,17725065960999392420080,15011751046044887147451536,16259673896283106895337648],
    [18135661890677952,269381898351088672,521766890035774784,543185694374668481,518453965704339873,17876236222752623968,14659913130903210103952,391121999520219743161424,544266620703954633399504,11267980766511471239628848],
    [18135661890677952,269382871129592864,521766890035774784,543185694374668481,518453965704339873,17876236222752623968,349869458116851505563696,391121999520219743161424,469117220188902723359888,544266620703954633399504] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_11 :
    let keys : List (List ℕ) := [
    [11,12,12,12,12,14,14,15,17,17],
    [11,12,12,12,12,14,14,16,16,17],
    [11,12,12,12,12,14,15,15,16,17],
    [11,12,12,12,12,14,15,16,16,16],
    [11,12,12,12,12,15,15,15,15,17],
    [11,12,12,12,12,15,15,15,16,16],
    [11,12,12,12,13,13,13,16,17,17],
    [11,12,12,12,13,13,14,15,17,17],
    [11,12,12,12,13,13,14,16,16,17],
    [11,12,12,12,13,13,15,15,16,17],
    [11,12,12,12,13,13,15,16,16,16],
    [11,12,12,12,13,14,14,14,17,17],
    [11,12,12,12,13,14,14,15,16,17],
    [11,12,12,12,13,14,14,16,16,16],
    [11,12,12,12,13,14,15,15,15,17],
    [11,12,12,12,13,14,15,15,16,16],
    [11,12,12,12,13,15,15,15,15,16],
    [11,12,12,12,14,14,14,14,16,17],
    [11,12,12,12,14,14,14,15,15,17],
    [11,12,12,12,14,14,14,15,16,16],
    [11,12,12,12,14,14,15,15,15,16],
    [11,12,12,12,14,15,15,15,15,15],
    [11,12,12,13,13,13,13,15,17,17],
    [11,12,12,13,13,13,13,16,16,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [5038383564325984,578997816574487744,195073539924081728,88119643629594825,588049859553039843,277250812789227853248,553453071385013429511,15878587789331487922352,15011751046044887147451536,17507007027171720240995536],
    [15173745058882944,306671871684844576,581154960783221024,269527995958592704,444072001942012257,564042299716775559618,343975235700409763888,387654191778347442277456,508220492671405285054640,18150467544063377704952048],
    [9582661628664864,158095695502424352,513459921782940832,550822627028405698,442699020460439907,560832320829297562112,14551356111484085145712,17096686549965063068880,352230641358286328170544,16259673896283106895337648],
    [6061691735475328,413421258751947808,582385072723166528,485411575785948544,378801586955363426,530890347550551064995,17725053918316091185392,352124398953483832658433,430119613122152036896880,469223462047814711874704],
    [3676053157971072,585801454028522850,582564562329502729,545399935709091266,406956791804600480,12252499310575362246945,14589429296519573706896,16838432123312402504912,17725125986905245287664,13691667423449363199889520],
    [17213141394296258,306645172117275968,158095695502424352,513459921782940832,442699020460439907,17946634266537521987597,14551356111484085145712,17082118873059181272272,352230641358286328170544,508114808950749595310256],
    [15168115267961920,269385070152848416,580341180501694944,586751568479722881,17381942184521118913,14069742501928019040,13015868504002301008,572603127698450266923248,15011751046044887147451536,16259673896283106895337648],
    [18135661879143616,269486352125465984,378495203140535424,369830021101069356,17381942217027266753,13130294509557651616,458122285340726236304,17096674507288918269136,12513399801948026611762697,18150897934213446403097840],
    [16237831535101248,549871712646273056,580341180501701824,518453965704339873,17876128774521728007,17375462823837374753,450051834808477386896,352124399191276844484656,391117359414775437701200,17507007027171720240995536],
    [18135661890677952,269385959242630528,370990045380838528,369698911651629345,17381942217027266753,13130294509557651616,14659913130903242642576,17096674507288918269136,391043743810875831617584,18150897934213446403097840],
    [18135661890677952,521766890035774784,543185694374668481,518453965704339873,8620251876147008544,17876236222752623968,14659913130903210103952,349869458116851505563696,391121999520219743161424,544266620703954633399504],
    [18161092524024096,269527995958592704,485560281303721344,444072001942012257,17626321866149236162,314031996605280861504,381882955956410721328,496309065012133107888,12404934136907118152878601,18150467544063377704952048],
    [18135661890546880,270752755578177696,338235553025721472,543185694139787457,9674099624606012448,310532570027680402657,496205879111081662640,17725065960999392290055,547093980550017830788304,11267980766511471239628848],
    [18135661890677952,549871712646273056,558629024197356551,518453965704339873,16302379984013657408,556222151039462480161,458122285340725315728,352124398953483832657968,391117359414775437701200,544266620703954633399504],
    [17244915593610496,411172380557225998,402408491374090528,302281386675834309,16620868135325642817,420039767423817158768,19082155130126571373888,12040298430685799025744,16693618886922351285456,11081341048307427435775492],
    [9407596710823232,158095695502424352,513459921782940832,442699020460439907,17626324243174559170,560832320829297562112,14551356111484085145712,17096686549965063068880,352230641358286328170544,508114808950749595310256],
    [6160026014331008,585933395489490959,547580300687946881,514653219428211842,4046989191620760608,14658794583463940953232,15878587789338966366384,17096686620341323437296,518132816184981331152,268552822023260571436224],
    [10569861032053792,270752755578177696,580341211580116160,543185694139787457,309571187987392398464,310532570027680402657,496205879111081662640,553908311281231009063,547093980550017830788304,11267980766511471239628848],
    [17111884490018209,197115262985842784,126360494596720644,269233504214582464,599995771558692228128,535294830675716315205,458122278442975204496,15878587789331651662032,17725056204240426610000,17507007027655739529500841],
    [18135661890677952,549871712646273056,558629024197356551,518453965704339873,521676159498943890752,556222151039462480161,458122285340725315728,12222417481711732427856,352124398953483832657968,544266620703954633399504],
    [8411753920070848,585933395490868256,126360494596720644,547580302606840961,496205868416614114448,553908311288684125552,6461062548063582957664,17129434581282323535941,17096686892187990104233,469117220188908999053520],
    [11312237516401760,584662295520673967,401082260332512320,342456243430075650,16191650242512591120,15912963203608696066432,17798915103818100419969,11892723386007771284592,7542717848343420505168,14659918539668466075792],
    [16237703766246720,584457652154107136,332499297038142914,9813495495868515337,17670441626443713888,16590539890721294753,13126208896550245444,18202373209900402835664,11267980766511471239628848,12515904193210442754067536],
    [8456456945833997,547580302606840961,293056476668627361,18750146961324737920,6307865716358254599,16480188709966448800,16585924041886506192,469081426684938840806544,546615472247382831470093,11271380587913368755505200] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_12 :
    let keys : List (List ℕ) := [
    [11,12,12,13,13,13,14,14,17,17],
    [11,12,12,13,13,13,14,15,16,17],
    [11,12,12,13,13,13,14,16,16,16],
    [11,12,12,13,13,13,15,15,15,17],
    [11,12,12,13,13,13,15,15,16,16],
    [11,12,12,13,13,14,14,14,16,17],
    [11,12,12,13,13,14,14,15,15,17],
    [11,12,12,13,13,14,14,15,16,16],
    [11,12,12,13,13,14,15,15,15,16],
    [11,12,12,13,13,15,15,15,15,15],
    [11,12,12,13,14,14,14,14,15,17],
    [11,12,12,13,14,14,14,14,16,16],
    [11,12,12,13,14,14,14,15,15,16],
    [11,12,12,13,14,14,15,15,15,15],
    [11,12,12,14,14,14,14,14,14,17],
    [11,12,12,14,14,14,14,14,15,16],
    [11,12,12,14,14,14,14,15,15,15],
    [11,12,12,16,17,17,17,17,17],
    [11,12,13,13,13,13,13,14,17,17],
    [11,12,13,13,13,13,13,15,16,17],
    [11,12,13,13,13,13,13,16,16,16],
    [11,12,13,13,13,13,14,14,16,17],
    [11,12,13,13,13,13,14,15,15,17],
    [11,12,13,13,13,13,14,15,16,16] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [16237703766246720,584457652154107136,332499297038142914,9813495495868515337,17670441626443713888,16590539890721294753,420038684689601598532,568824162809387588816,11267980766511471239628848,12515904193210442754067536],
    [16237831535101248,549871712646273056,518453965704339873,18570918770567918784,17876128774521728007,17375462823837374753,450051834808477386896,12222389062285854355536,352124399191276844484656,17507007027171720240995536],
    [18135661890677952,549871712646273056,518453965704339873,16302379984013657408,17876128774521728007,17375462823837374753,458122285340725315728,352124398953483832657968,391117359414775437701200,544266620703954633399504],
    [18335745996692865,543258087998754823,485379693031435298,18749868655641723055,17522566323310179457,556244147038757104,14407416565267181112352,13554116122016055696496,15878431631467594520752,15011751046044887147451536],
    [18135661890677952,549871712646273056,518453965704339873,16302379984013657408,17876128774521728007,17375462823837374753,11003887474727757809712,14403860805065146337424,391117359414775437701200,544266620703954633399504],
    [16237801470330176,549871712643252400,546277408400059399,17375462823837374753,16590526902498859265,594269400658173401120,343871483585231293488,381949658191195344272,547093969599116257531120,14747298523004593054585346],
    [16237801470330176,549871712643252400,546277408400059399,17375462823837374753,16590526902498859265,594269400658173401120,343871483585231293488,12222389062560732220816,17082118873293420500208,14747298523004593054585346],
    [17457157006167392,580341183662959808,518453965704339873,8620322244894201888,17381942219983100193,521676159498943890752,458122285340725315728,12222417481711732427856,352124398953483832657968,544266620703954633399504],
    [17111884490018209,126360494596720644,269233504214582464,18749867685373643808,6307866638630006880,535294830675716315205,14659913130903406220432,15878587789331651662032,17725056204240426610000,547093969599116190423209],
    [16093908281343200,402408305636705664,549904630282229763,18640546651204715840,16590524571582742947,16830678369280659425697,11003892884623463619632,13332680890648126066186,14663233188994348061840,17096674199191586774224],
    [12575265355440320,411172380557225998,551837298995535885,16408101614599123009,309536139639012101573,376259333678971259984,420039767733054804080,521660999396146681040,19082155130126571373888,11081333116280714823808048],
    [8411753920070848,585933395490868256,126360494596720644,17522569719702467713,201908205654585389152,535294830675716315205,496205868416614114448,553908311287573753168,469117220188908999053520,547093969599116190423209],
    [16237801470330176,549871712643253253,558629024197356551,16590526902498859265,556222151039462480161,343871483585231293488,523439921248957895920,19016616349286352198112,12222389376849259072912,460853078844052643942914],
    [18335942752615649,590126975665873184,485379688574788672,17626321866149236162,313750202869156808128,553453071385008314608,14394817740817878656096,12222561596899808283728,13441099211656527941744,15878587789331651596496],
    [16237801462104367,546277408199781383,504826850685752464,563068633746691331312,594269260915198506176,556222151039462480161,530896860887543552257,343871483585231293488,450051834512969668098,12515726400070851637611920],
    [12575265355440320,411172380557225998,551837298995535885,309536139639012101573,525059251666945159233,376259333678971259984,420039767733054804080,521660999396146681040,19082155130126571373888,346291907759607107367984],
    [15168115267642432,590126975665873184,586750168083701089,313750202869156808128,564042299675028917698,450232142598064481376,553764196093156169968,12222561596899808283728,13441099211656527941744,15878587779476685461680],
    [11662741275674913,378495204214277248,406887927372716192,469117220188902723261584,10020057339812499188843536,11267980766511471239628848,13763827619908865049563248,17507007027171720240995536,18150467544063377704952048],
    [14898777763888417,306671734246120480,11976741025206047936,8437885512715450626,13225323246612912256,17727692169332038864,17309631796525311239,595388374876888959264,11267980766511471239628848,12178148747518253640844400],
    [16237703766246720,332499297038142914,9813495495868515337,18702644868922443008,17670441626443713888,16590539890721294753,13126208896550245444,18202373209900402835664,391122006038124672617552,11267980766511471239628848],
    [18135661890546885,270612114727572512,14311850775844848768,9660795638944828576,17381901327601674433,9704499818457663713,16695987734953727206,352119960893844070860848,508114809258847090479312,567202110751980553279760],
    [16093908281328864,545399935709091267,18745294685117842560,3933163323130001472,16436207358611786145,13020196181932805442,563102284541585425600,534271454695194367216,469117220188902559683728,16259513990622816887848112],
    [16237801470330176,546277408400059399,17595894804584104112,18570918770567918784,17375462823837374753,16590526902498859265,343871483585231293488,12222389062560732220816,17082118873293420500208,14747298523004593054585346],
    [16237801470330176,546277408400059399,17595894804584104112,18570918770567918784,17375462823837374753,16590526902498859265,343871483585231293488,17082118873293420500208,391116450002214113578384,460853078844052643942914] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_13 :
    let keys : List (List ℕ) := [
    [11,12,13,13,13,13,15,15,15,16],
    [11,12,13,13,13,14,14,14,15,17],
    [11,12,13,13,13,14,14,14,16,16],
    [11,12,13,13,13,14,14,15,15,16],
    [11,12,13,13,13,14,15,15,15,15],
    [11,12,13,13,14,14,14,14,14,17],
    [11,12,13,13,14,14,14,14,15,16],
    [11,12,13,13,14,14,14,15,15,15],
    [11,12,13,14,14,14,14,14,14,16],
    [11,12,13,14,14,14,14,14,15,15],
    [11,12,13,15,17,17,17,17,17],
    [11,12,13,16,16,17,17,17,17],
    [11,12,14,14,14,14,14,14,14,15],
    [11,12,14,14,17,17,17,17,17],
    [11,12,14,15,16,17,17,17,17],
    [11,12,14,16,16,16,17,17,17],
    [11,12,15,15,15,17,17,17,17],
    [11,12,15,15,16,16,17,17,17],
    [11,12,15,16,16,16,16,17,17],
    [11,12,16,16,16,16,16,16,17],
    [11,13,13,13,13,13,13,13,17,17],
    [11,13,13,13,13,13,13,14,16,17],
    [11,13,13,13,13,13,13,15,15,17],
    [11,13,13,13,13,13,13,15,16,16] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [16332391878822272,558701656425935877,9812644785157119296,18596958745063065888,17626009439260020162,16446479917670272385,11003887467295316903984,14551362866883526201456,15878587779717203630256,391122006037826172390480],
    [12575265355440320,411172380557225998,17658793567857148334,16408101614599123009,11758104200926497872,309536139639012101573,420039767733054804080,521660999396146681040,19082155130126571373888,11081333116280714823808048],
    [17152762842350784,547580302606840961,18749868655633335680,16480188719195201696,16433957541164485025,201851702923460218887,496201330698872821936,534271078352783940816,352124398953473095239728,469081426670846110513296],
    [16237801470330176,549871712643253253,18570918770567918784,17876128774521728007,17375462823837374753,530896860879963496865,381949658191195385936,11003887474727401392176,14401658713871276414096,547093969599116257531120],
    [11312237516401760,584662295520673967,12834639023176975424,10958847940025888002,7431474848576179280,16191650242512591120,15912963203608696066432,17798925062126178577793,11892723386007771284592,14659918539668466075792],
    [5924490179547151,377746021432829036,18570882581173475360,17381959679256835398,599745949111963484522,497241456790922628416,458123535452127562928,496205526201168762000,561978761512864781608,11267980766511471239628848],
    [8383891188647104,485560281110490400,9813499897007095104,17626321866149236162,595127237467805328768,454729729988920295777,381882955956410721328,496205868108646420656,17725065960998351085808,387654191506419235260937],
    [11312237516401760,584662295520673967,10958847940025888002,7431474848576179280,491485157987510915456,410708448741734777920,16191650242512591120,17798925062126178577793,11892723386007771284592,14659918539668466075792],
    [16994474950598896,267340869770744864,17626321866149236162,314031996704226983232,595127237467805131040,563148221836924715201,446551193065615475041,381882955956477830192,482370810498967113904,387654227535048651915565],
    [8383891188647104,306671871781480457,18597726170869368064,497213390266529326464,564032302056315719106,454729729988920617985,378562880838615173168,496205869483035955376,12226056118282440772105,17725065960998351085808],
    [11662741275674913,378495204214277248,13020413675762227360,14659913130903210136720,10020057339812499188843536,11267980766511471239628848,13763827619908865049563248,17507007027171720240995536,18150467544063377704952048],
    [14050703223898432,472262413883050336,14356824912973499713,313126791869140956578832,391122006037826336064610,11267980766511471239628848,13763827619908865049563248,15011751046044887147451536,18150467544063377704952048],
    [18517019644144680,552020264563679616,422202476325414933730,378428931770352536640,333775469893249117442,347297870331960830032,454764497989384940656,447636814692873381989,1623977723067310576,17798919606073372781953],
    [12892202595485984,341546250312846593,385518663078042077440,452421985165526469712,10020057339812499188843536,11267980766511471239628848,14900595332734212089449995,17507007027171720240995536,18150467544063377704952048],
    [12892202595485984,341546250312846593,385518663078042077440,13438929813057050807376,465643604147944127795312,10020057339812499188843536,11267980766511471239628848,17507007027171720240995536,18150467544063377704952048],
    [11662741275674913,378495204214283392,416652858642785305760,313126791869140600062992,469117220188902723261584,544266620703954633399504,11267980766511471239628848,13763827619908865180697712,18150467544063377704952048],
    [10598680136615040,302315613268948128,9937152413914416810209,10933420557654373173296,17725065961266950021360,10060086774452448915850256,13691774637556955540951152,16259673896283106991902896,17507007027164224580462800],
    [14053414620369130,448648067265151296,15475094778119792406880,13332687408254718968930,427864672284986966085744,567202110751980553183472,10019803523455107016918032,11267980766511471239628848,15011751046044887147451536],
    [11662741275674913,378495204214287488,13332891476569228510368,313126791869140600062992,469117220188902723261584,544266620703954633399504,567202110751746313887984,11267980766511471239628848,13763827619908865180697712],
    [18169822989820105,301920603971333408,577579314896645948607938,387648389979808667338240,388872621245314496561232,508114808950749595310256,547093969599116257434832,567202110751980553281776,13763827619908865049563248],
    [16090358807494849,12877065781883962752,18640546651204715840,9598727176583283721,16585853870945864195,16436209345394744736,10854064551526272007,16696007458556124368,13879338822844217077868042,16257308162392053738738832],
    [3840979895846368,18752221806338354208,9739459057168909504,10893550543809153248,17769348232403726510,9588567557241243809,15506280898662471856,16191992214419938786,533011068357059340898512,13652671906052832224192592],
    [18380648874022370,8650825965021301184,2597958211610187904,15288854644167589376,7107036841916837984,15220349258567228592,17295408180101423334,2562098231948692756521,17096853559492455047376,15011751046044887147451536],
    [12962356525474848,17629487081656956268,12864993070030329870,16410563277079253409,10567982652536750160,12076733525730395655,14211393648236467693,16693164054113026315472,610636955842234697614656,460743572742484083084741] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_14 :
    let keys : List (List ℕ) := [
    [11,13,13,13,13,13,14,14,15,17],
    [11,13,13,13,13,13,14,14,16,16],
    [11,13,13,13,13,13,14,15,15,16],
    [11,13,13,13,13,13,15,15,15,15],
    [11,13,13,13,13,14,14,14,14,17],
    [11,13,13,13,13,14,14,14,15,16],
    [11,13,13,13,13,14,14,15,15,15],
    [11,13,13,13,14,14,14,14,14,16],
    [11,13,13,13,14,14,14,14,15,15],
    [11,13,13,14,14,14,14,14,14,15],
    [11,13,13,14,17,17,17,17,17],
    [11,13,13,15,16,17,17,17,17],
    [11,13,13,16,16,16,17,17,17],
    [11,13,14,14,14,14,14,14,14,14],
    [11,13,14,14,16,17,17,17,17],
    [11,13,14,15,15,17,17,17,17],
    [11,13,14,15,16,16,17,17,17],
    [11,13,14,16,16,16,16,17,17],
    [11,13,15,15,15,16,17,17,17],
    [11,13,15,15,16,16,16,17,17],
    [11,13,15,16,16,16,16,16,17],
    [11,13,16,16,16,16,16,16,16],
    [11,14,14,14,15,17,17,17,17],
    [11,14,14,14,16,16,17,17,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [7152843907697922,13258956948993647660,18635161003779983850,10741264555248452014,12877071718341154830,16301906239493937584,442805393479022609576,525058970192195137605,13554121547908402712685,11081332977856895196935216],
    [12847123606542350,13258955987591078956,18635161003779983850,10741264540216066478,13847524568450840613,7324452955456905296,525058970192195137605,521660999663809108400,346291655558027974620208,433731889533068886805925],
    [8383891188647104,9813499897007089673,18597726170869368064,15537928995535693184,17626321866149236162,15506433414024892592,381882955956410721328,14551351359645449464833,17725065960998351085808,387654191506419235260937],
    [12575544219801888,13157414857178394638,17658803739380916237,6278557957904023971,16507152244734537793,10745983864104105008,19082233661645073646912,12222597625696827247696,13441243573135208419440,16693151980676693890256],
    [5924490179547151,18570882581173475360,15538795526403165504,17381959679256835398,12088160583758783596,599745949111963484522,458123535452127562928,496205526201168762000,561978761512864781608,11267980766511471239628848],
    [8383891188647104,9813499897007095104,18597726170868916512,15537928995535693184,17626321866149236162,454729729988920295777,381882955956410721328,496205868108646420656,17725065960998351085808,387654191506419235260937],
    [18274103539828740,8613636013752321216,17522569514617779201,16727963732326586437,17799506740329487728,457758754910751493296,517064292292115044521,19199864689878151300480,6461062548063582957664,15878587789331651662032],
    [17463654925506569,18749868655633335680,17522569684268987521,16433957541294508449,201851702923460218887,527366039014238298272,458082519036125615568,496205834298500192432,534271078352783907332,352124398953473095239728],
    [18274103539828740,17522569514617779201,16727963732326586437,17799506740329487728,275636352440262460608,457758754910751493296,496205868416614109392,517064292292115044521,19199864689878151300480,6461062548063582957664],
    [18310418609016192,17564429013128249801,10857204947796598944,201851702923460218887,560722229896607600682,525886641308672854433,458082519036125615568,496205526201168697520,534271078352783907332,11003887467296034129968],
    [13985931898370401,14354635682174174464,15386915920233632032,460412350360230006960,10020057339812499188843536,11267980766511471239628848,12515904193210442754067536,13763827619908865049563248,18150467544063377704952048],
    [14050703223898432,15112397244257610080,14356824912973499713,13332687408254718968930,313126791869140956578832,11267980766511471239628848,13763827619908865049563248,15011751046044887147451536,18150467544063377704952048],
    [9574722478245184,18884063221307935008,17626321866140847554,352124398953483476238384,508114808977378392545456,547107419291305904348368,12515904193210442754067536,13763827619908865049563248,18150467544063377704952048],
    [8461100741985472,11791778603273127040,595388761934785487904,496954431302809225600,562961435797754383810,454729737614603332833,346107444971162306608,382058836402541533264,496309072976076216492,553908311118834706601],
    [11827975131696160,13020400658823649440,378571685529803819297,343975269819629963312,460923545762084878914704,10020057339822062617792528,13763827619908865049563248,17507007027171720240995536,18150897934213446403097840],
    [12892202595487008,10929480010011053313,385518663078042077440,14477503525296847038544,17096686549971341843664,10020057339812499188843536,11267980766511471239628848,14900595332734212089449995,18150467544063377704952048],
    [12892062103080224,12047530879182113024,349743360320353996033,17725065959933199196400,468969501980249917833577,465643604147944127795312,10019915321904038233310224,11267980766511471239628848,17507007027198309440923856],
    [3772843461981248,18990978188731290048,558419797849126647840,313126791869140599651376,391121999520219743161424,508114809258847090479301,547093969599122536307920,13763827619908865049563248,15011751046044887147451536],
    [15168112117727522,10537313176870198657,14389809355496081499232,12222562688682073002082,15878587789331651596496,466862278806379889267856,10020057339812499188843536,13803857054548814907704432,18664452632953660858734832],
    [15168112117720128,18776035098936745345,14389811954647684260960,15878587789331651596496,431370532954650465865840,466862278806379889267856,583264227788297606568176,10020057339812499188843536,12515904193210442754067536],
    [9447359632323744,10679422684646966400,9854464238017311148257,314377705184032956318736,355743346407059263326256,431369553658991780892784,508114809258847090479280,567202110760542400618736,17507007027164224580462800],
    [18124808511332553,9661459327082769696,577579314896645948607938,387648389979808667338240,388872621245314496561232,430119613122152032798864,508114808950749595310256,547093969599116257434832,567202110751980553281776],
    [12892062103080224,385518663078042077440,349743360320353996033,457978029277587810384,17725065959933199196400,10019915321904038233310224,11267980766511471239628848,14900595332734212089449995,17507007027198309440923856],
    [17459325736954925,527468606819863500128,523967255025213050241,530355188779951797424,313126792106933968405520,469117220188902723261584,12404748470652707304408589,12515904193219989523765328,13879414888755040917459056] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_15 :
    let keys : List (List ℕ) := [
    [11,14,14,15,15,16,17,17,17],
    [11,14,14,15,16,16,16,17,17],
    [11,14,14,16,16,16,16,16,17],
    [11,14,15,15,15,15,17,17,17],
    [11,14,15,15,15,16,16,17,17],
    [11,14,15,15,16,16,16,16,17],
    [11,14,15,16,16,16,16,16,16],
    [11,15,15,15,15,15,16,17,17],
    [11,15,15,15,15,16,16,16,17],
    [11,15,15,15,16,16,16,16,16],
    [12,12,12,12,12,12,12,12,12,12,16],
    [12,12,12,12,12,12,12,12,12,13,15],
    [12,12,12,12,12,12,12,12,12,14,14],
    [12,12,12,12,12,12,12,12,13,13,14],
    [12,12,12,12,12,12,12,13,13,13,13],
    [12,12,12,12,12,12,13,17,17,17],
    [12,12,12,12,12,12,14,16,17,17],
    [12,12,12,12,12,12,15,15,17,17],
    [12,12,12,12,12,12,15,16,16,17],
    [12,12,12,12,12,12,16,16,16,16],
    [12,12,12,12,12,13,13,16,17,17],
    [12,12,12,12,12,13,14,15,17,17],
    [12,12,12,12,12,13,14,16,16,17],
    [12,12,12,12,12,13,15,15,16,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [12892202595487008,385518663078042077440,349743360320353996033,14477503525296847038544,17096686549971341843664,567202110443883058110704,10020057339812499188843536,11267980766511471239628848,14900595332734212089449995],
    [12892202595487008,385518663078042077440,349743360320353996033,14477503525296847038544,313122353809501194781712,547093969599082939001040,567202110443883058110704,11267980766511471239628848,14900595332734212089449995],
    [3772843461981248,558419797849126647840,607711306032578105792,313126791869140599651376,391121999520219743161424,430119613122152032702576,508114809258847090479301,547093969599122536307920,15011751046044887147451536],
    [18169822989819910,314031855867792490798,18049353589696609291714,13441237706381680775280,17097106852853309414416,17725065960999424827632,11267980766511471239628848,12515904193210442754067536,16259673896283106895337648],
    [9447359632323744,341741519487465784448,9854464238017311148257,11116986195172163323952,17725065961266950021360,314377705184032956318736,431369553658991780892784,16259673896283106991902896,17507007027164224580462800],
    [9447359632323744,341741519487465784448,9854464238017311148257,11116986195172163323952,314377705184032956318736,431369553658991780892784,508114809258847090479280,567202110760542400618736,17507007027164224580462800],
    [15168115267962146,598664781974862207361,12222568114495500094544,461850177107611064116320,348650782895133615497232,465501586222424082494576,463288048746017349341707,432556873475104489740813,583264144779801898817808],
    [14079731929791841,14699146938722286608896,13072346664808122295309,9785212042235453979680,11003887263610787858480,14404997948580044182029,391122006038124672617552,13763827619908865049563248,18150467544063377704952048],
    [9440556404126880,9937150327175833454817,12146250280375662642192,11151461419587161109552,15878587789331651596464,355632665896579294659712,546627803937893795473616,582047856160596198367472,13839388762255308098703472],
    [15168115267962146,19151477634108243745153,12222568114495500094544,13517402296097019402765,461850177107611064116320,348650782895133615497232,465501586222424082494576,463288048746017349341707,583264144779801898817808],
    [190811597702180077,486569361293131072,542910438216867885,124413290619371778,516834346695892130,193947811485658592,15904518751924451,109745772410830992,447140049718611233,544282798802934988,430119613113121700417616],
    [590263031437532192,114110941732479040,338245216838452352,306606663742370976,504868775783375914,558632390444035533,545399935709091267,303254462909235265,518452007203441057,16681756712201622736,13441237909785053137040],
    [293199419709721632,197120800353169632,329270000222245952,54578733294660612,374365343040505024,552025349177127107,413632125507911846,521749467434849520,15812184434317584,385521082792668308514,560476540759205557505],
    [298902446644704270,114072523504097760,225613752738874496,256791262065333760,188324839491406176,555396801926203553,435170397776881703,449629096812918928,17452791446341230019,17374888948760947911,459421466150816555328],
    [303124844251224080,341304019600315456,374342481103428640,375352774347464738,547587832611770657,552025244723851459,413460431345195136,6323418139853921376,18889481197944217700,17775083620356234754,505990136137554191],
    [584633573741505568,485773250316833152,120730990783398976,545234932729034176,87935886480814127,593468081050030529,16590522508755705029,12515904193210442754067536,13763827619908865049563248,15011751046044887147451536],
    [585799320469571008,580341180501694479,341304154988254272,289931740546765920,543185390505732289,548314804186686664,565273960549830439107,547093969599116257434832,12515904193210442754067536,16259673896283106895337648],
    [402162027755275584,582517319161840896,126495933441549376,255735695297479872,518454034497290659,195956418609953922,12226056390210647788624,17725486263880322851056,14825111328112389933601936,17507007027171720240995536],
    [402162027916789056,582517319161840896,126495933441549376,255735695297479872,518454034497290659,195956418673753218,17725486263880322851056,391122006037826336064592,469117220188668483966096,17507007027171720240995536],
    [585790458912245792,122911357054464064,549703419654346761,515005065189670112,545399935709091267,513631707362462113,426645997063802172064066,469117219880805228188816,508109812206957790182576,547093969607678111161552],
    [306671871684844576,581154960783221024,269527995958592704,485560281303721344,444072001942012257,17626321866149236162,11933842373637834800,508220492671405285054640,12404934136907118152878601,18150467544063377704952048],
    [402162027916789056,582517319161840896,126495933441549376,255735695297479872,518454034497290659,6270605395518143618,382064262194082743376,17725486263880322851056,14825111328112389933601936,17507007027171720240995536],
    [306671871684844576,581154960783221024,269527995958592704,485560281303721344,444072001942012257,17626321866149236162,343975235700409763888,387654191778347442277456,508220492671405285054640,18150467544063377704952048],
    [584633605176100896,122911357054464064,550014306567100425,545399935709091267,513631473320298913,16480155793055300832,15878431631467430942896,17096686550246219750608,469117219880805228188816,13652671906052832224198978] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_16 :
    let keys : List (List ℕ) := [
    [12,12,12,12,12,13,15,16,16,16],
    [12,12,12,12,12,14,14,14,17,17],
    [12,12,12,12,12,14,14,15,16,17],
    [12,12,12,12,12,14,14,16,16,16],
    [12,12,12,12,12,14,15,15,15,17],
    [12,12,12,12,12,14,15,15,16,16],
    [12,12,12,12,12,15,15,15,15,16],
    [12,12,12,12,13,13,13,15,17,17],
    [12,12,12,12,13,13,13,16,16,17],
    [12,12,12,12,13,13,14,14,17,17],
    [12,12,12,12,13,13,14,15,16,17],
    [12,12,12,12,13,13,14,16,16,16],
    [12,12,12,12,13,13,15,15,15,17],
    [12,12,12,12,13,13,15,15,16,16],
    [12,12,12,12,13,14,14,14,16,17],
    [12,12,12,12,13,14,14,15,15,17],
    [12,12,12,12,13,14,14,15,16,16],
    [12,12,12,12,13,14,15,15,15,16],
    [12,12,12,12,13,15,15,15,15,15],
    [12,12,12,12,14,14,14,14,15,17],
    [12,12,12,12,14,14,14,14,16,16],
    [12,12,12,12,14,14,14,15,15,16],
    [12,12,12,12,14,14,15,15,15,15],
    [12,12,12,13,13,13,13,14,17,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [584633605176100896,122911357054464064,550014306567100425,545399935709091267,513631473320298913,16480155793055300832,15878431631467430942896,426645997064151007006218,469117219880805228188816,547093969599122536307920],
    [584634743005413679,122903801074549824,376452181750095040,152537803093444897,555292134416455107,423493088422173740256,458231137823828912272,16188648872356387088,12367043407606683324693584,17204909696528462981020880],
    [413421258751947808,582385072723166528,193974135535210502,485411575785948544,378801586955363426,530890347550551064995,454730082175725670512,17725053918316091185392,352124398953483832658433,15015150785530070779990539],
    [582527075864317248,437323366029034752,518454034497094051,399078954270598176,373104332401442945,411635909887391114253,461321903452963682657,352124398953483476240432,426648310586968896508016,567202110751980389605616],
    [585826544899949583,122907067236269120,374300666137779392,473141168821242145,555292134416455107,423493088422173740256,12222562696113099506768,16801538644793030350032,518036754287161450736,15011756584620508222498960],
    [306645172117275968,158095695502424352,513459921782940832,550822627028405698,442699020460439907,533816214783099411664,17946634266537521987597,14551356111484085145712,352230641358286328170544,508114808950749595310256],
    [306609027723369504,579993876504289568,486651821539231040,558635785615685677,517930564852064333,18049353590795060478402,11003748777932627478576,14551362625225207482512,17095568486318232214736,430045754017825625843792],
    [581154960783221024,269527995958592704,485560281303721344,444072001942012257,9813499893915026752,17626321866149236162,11933842373637834800,15881890087883919988912,12404934136907118152878601,18150467544063377704952048],
    [117556870525748288,378495204214277248,374202511278999841,545404333421998531,18746457901853873167,13020098287723747360,13161145911304425584,468929432690342187141264,16582555686949298053360,17507007027171720240995536],
    [581154960783221024,269527995958592704,485560281303721344,444072001942012257,9813499893915026752,17626321866149236162,381882955956410721328,496309065012133107888,12404934136907118152878601,18150467544063377704952048],
    [584457652154107136,512759562683843904,552201306131139936,332499297038142914,9813495495868515337,16590539890721294753,568824162809387588816,13441237910067251024964,391122006275619184217168,11267980766511471239628848],
    [549871712646273056,580341180501701824,521766889707439424,518453965704339873,17876128774521728007,17375462823837374753,450051834808477386896,352124399191276844484656,391117359414775437701200,544266620703954633399504],
    [585801454028534816,117556870499056704,374202511278999841,545399935709091267,12111846534856871945,13020400286235238560,13370771246166114898032,14659912602272258103440,17725100898014680319216,17245381853026181733063888],
    [299821982963276832,270755228102591680,485307393629330816,550822558308906094,18605898810462046496,14210303893507883361,12222562688714854665296,17725065960999392289992,349875014153615820458032,507745874377373940651408],
    [270752755578177696,580341211580116160,338235553025721472,543185694139787457,9674099624606012448,310532570027680402657,496205879111081662640,553908311281231009063,547093980550017830788304,11267980766511471239628848],
    [411172380557225998,551837298995535885,402408491374090528,302281386675834309,16620868135325642817,420039767423817158768,521660999396146681040,19082155130126571373888,12040298430685799025744,11081341048307427435775492],
    [549871712646273056,580341183662959808,558629024197356551,518453965704339873,17381942219983100193,521676159498943890752,458122285340725315728,12222417481711732427856,352124398953483832657968,544266620703954633399504],
    [299821982963276832,270755228102591680,485307393629330816,550822558308906094,18605898810462046496,454729724592025452897,10933594192530631559216,12222562688714854665296,17725065960999392289992,507745874377373940651408],
    [585511183026598016,548888750257641481,339013668300103918,484182117336619184,10495932754810077264,6067899185744091226496,18120910062578821074986,16828372521867867665455,14658640613554078726657,16988493152545735416324],
    [267340869762450624,549935279434474881,482425035412312240,540891974376562928,314031996704226983232,595127237467805131040,564042299716775559618,381882955956410721328,14289638178099695201312,12404935281126920135196973],
    [585933395490868256,126360494596720644,269233504214582464,547580302606840961,201851699553010724960,527364914943727081541,496205868416614114448,553908311288684125552,469117220188908999053520,547093980550015683335472],
    [582517321309324608,514723315517463553,518453892861960707,513631706552863136,412068255451147928960,563102524236129933315,534272238673828517072,13332680890648126065744,14663233188994348192912,355736646131609687296225],
    [126360494596720644,269176125430170816,547580303680582657,521761227898362025,201908205654585389152,535294830675716315205,19199864689878151300480,14648280157143952329904,15878587789331651662032,17725056204240426610000],
    [306671734246120480,375186747953528097,263683963758950658,11976741025206047936,13225323246612912256,17727692169332038864,17309634727799596295,595388374876888959264,11267980766511471239628848,12178148747518253640844400] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_17 :
    let keys : List (List ℕ) := [
    [12,12,12,13,13,13,13,15,16,17],
    [12,12,12,13,13,13,13,16,16,16],
    [12,12,12,13,13,13,14,14,16,17],
    [12,12,12,13,13,13,14,15,15,17],
    [12,12,12,13,13,13,14,15,16,16],
    [12,12,12,13,13,13,15,15,15,16],
    [12,12,12,13,13,14,14,14,15,17],
    [12,12,12,13,13,14,14,14,16,16],
    [12,12,12,13,13,14,14,15,15,16],
    [12,12,12,13,13,14,15,15,15,15],
    [12,12,12,13,14,14,14,14,14,17],
    [12,12,12,13,14,14,14,14,15,16],
    [12,12,12,13,14,14,14,15,15,15],
    [12,12,12,14,14,14,14,14,14,16],
    [12,12,12,14,14,14,14,14,15,15],
    [12,12,12,15,17,17,17,17,17],
    [12,12,12,16,16,17,17,17,17],
    [12,12,13,13,13,13,13,13,17,17],
    [12,12,13,13,13,13,13,14,16,17],
    [12,12,13,13,13,13,13,15,15,17],
    [12,12,13,13,13,13,13,15,16,16],
    [12,12,13,13,13,13,14,14,15,17],
    [12,12,13,13,13,13,14,14,16,16],
    [12,12,13,13,13,13,14,15,15,16] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [585933395490802720,126495933441549376,547580302606840961,6307865611031818368,8615472134859785408,16480162020771076165,15506433388019190928,17096686892187990104240,567202110751980557440240,15011751046044887144370384],
    [581434266954766624,263683963758950658,413291351456651392,9813495495868587040,12047674605096211648,12005975934809423137,17309634717902219527,349869458116851505563696,391122006275619187459184,547107419291305904348368],
    [584457652154107136,512759562683843904,332499297038142914,9813495495868515337,17670441626443713888,16590539890721294753,420038684689601598532,568824162809387588816,391122006275619184217168,11267980766511471239628848],
    [543258087998754823,485379692798772288,586751371719679361,18749868655641723055,17522569683418559617,556244147038757104,450231760061704997920,13554116122016055696496,15878431631467594520752,15011751046044887147451536],
    [549871712646273056,580341180501701824,518453965704339873,16302379984013657408,17876128774521728007,17375462823837374753,450051834808477386896,11003887474727757809712,391117359414775437701200,544266620703954633399504],
    [299821982963276832,270755228102591680,550822558308906094,18605898810462046496,15529829338976722304,14210303893507883361,9864627387001365071920,12222562688714854665296,17725065960999392289992,507745874377373940651408],
    [269592669576135872,485560281110490400,444072001942012257,18597805270064440704,17626321866149236162,314031996605280861504,381882955956410721328,496205868108646420656,17725065960998351085808,12404934136907118152878601],
    [585933395490868256,269233504214582464,547580302606840961,4047869870129580036,15506421627364680848,201851699553010724960,527364914943727081541,566100270920630539504,469117220188908999053520,547093980550015683335472],
    [585933395490868256,126495933441549376,547580302606840961,8615472134859785408,16480162020771076165,201851699553010724992,496205868416614114448,17096686892187990104240,17725065960992076469488,469117220188908999053520],
    [269385059751991616,486603516886230080,484576043074690182,10537795418650292272,17381942219989357889,592749648984193472527,14394817358211756506208,11892688449000767095920,14659913130903210103952,518132807623131734256],
    [413421258751947808,582385072723166506,485411575785948544,6207172337126736077,530890347550551064995,369527317210694192514,378562880574474684929,454730082175725670512,553907925319331125488,15015150785530070779990539],
    [414550080283248000,402408491374090254,444812067888172485,11758104200926497872,564143586751502614958,525059463600997271713,423566298381695389805,521660999663809108400,19082404867870703453504,346291655558027974620208],
    [126360494596720644,269176125430170816,547580303680582657,16696017077134432425,201908205654585389152,535294830675716315205,458122278442879749296,19199864689878151300480,15878587789331651662032,17725056204240426610000],
    [519609646912438575,546277408199781383,504826850685752464,563068633746691331312,594269260915198506176,556222151039462480161,530896860887543552257,343871483585231293488,450051834512969668098,391116450002214113578384],
    [585933395488518272,197606921923211271,548888406660257801,560722229896607600682,525886641308672854433,458082519036125615568,496205526201168697520,534271078352783907332,11117777866543288554510,11003887467296034129968],
    [378495204214277248,369698911651629345,406887927372716192,11007207780239816001584,10020057339812499188843536,13763827619908865049563248,14749553464386709849478288,17507007027171720240995536,18150467544063377704952048],
    [378495204214277248,369698911651629345,406887927372716192,352230641358286328170544,469117220188902723261584,10020057339812499188843536,13763827619908865049563248,17507007027171720240995536,18150467544063377704952048],
    [81184891723946112,477776609582089696,8650825964748966336,7113728229165314144,2495569766567225545,18821821897176552930,15220349258567228592,17870333284066698502,15011751046044887147451536,17507178044920273930820816],
    [411178293041203488,547580302606840968,18749868655633335680,6307539023974117504,10929617825847020801,14210304022376974448,16695970897648162000,385521080872973043968,352124399191276387401808,18150467544063377704952048],
    [304358095536227520,475525905368985774,18743214607083613216,3905935043579086304,10893550543809091808,9588567557241276577,505989898676937186,15917679034104614590640,16656595886158104400080,13652671906052832224192592],
    [581434266954766624,263683963758950658,9813495495868587040,12047674605096211648,12005975934809423137,13225323246612844768,17309634717902219527,12222562696113099506800,349869458116851505563696,547107419291305904348368],
    [581181414689513760,444072001942012257,8624895878255248576,15537928995535693184,17626321866149236162,15509658281629159600,314031996605280861504,381882955956410721328,17725065960998351085808,12404934136907118152878601],
    [547580302606840961,484571612010618064,18749868655633335680,17564429191272765453,16480188719195201696,16433957541164485025,201851702923460218887,533804172107087747248,352124398953473095239728,469081426670846110513296],
    [585933395490868256,547580302606840961,4047869870129580036,8615472134859785408,16480162020771076165,15506421627364680848,201851699553010724960,17096686892187990104240,18115208669453769512176,469117220188908999053520] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_18 :
    let keys : List (List ℕ) := [
    [12,12,13,13,13,13,15,15,15,15],
    [12,12,13,13,13,14,14,14,14,17],
    [12,12,13,13,13,14,14,14,15,16],
    [12,12,13,13,13,14,14,15,15,15],
    [12,12,13,13,14,14,14,14,14,16],
    [12,12,13,13,14,14,14,14,15,15],
    [12,12,13,14,14,14,14,14,14,15],
    [12,12,13,14,17,17,17,17,17],
    [12,12,13,15,16,17,17,17,17],
    [12,12,13,16,16,16,17,17,17],
    [12,12,14,14,14,14,14,14,14,14],
    [12,12,14,14,16,17,17,17,17],
    [12,12,14,15,15,17,17,17,17],
    [12,12,14,15,16,16,17,17,17],
    [12,12,14,16,16,16,16,17,17],
    [12,12,15,15,15,16,17,17,17],
    [12,12,15,15,16,16,16,17,17],
    [12,12,15,16,16,16,16,16,17],
    [12,12,16,16,16,16,16,16,16],
    [12,13,13,13,13,13,13,13,16,17],
    [12,13,13,13,13,13,13,14,15,17],
    [12,13,13,13,13,13,13,14,16,16],
    [12,13,13,13,13,13,13,15,15,16],
    [12,13,13,13,13,13,14,14,14,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [269371876013446188,584526979389490304,18570917776054223279,17381942217027266753,16590311431777552801,15400427580057261200,19084528238888069642668,12114005669262948042800,12225882763831979117065,17094450644933030195408],
    [413421014140138528,582385072723166506,6207172337126736077,15533415674458506624,11547728662834187650,530890347550551064995,378562880574474684929,454730082175725670512,553907925319331125488,15015150785530070779990539],
    [269592669576135872,485560281110490400,9813499897007095104,17626321866149236162,14210304062152458593,595127237467805328768,381882955956410721328,496205868108646420656,17725065960998351085808,387654191506419235260937],
    [126360494596720644,269176125430170816,17522569514617779201,16727963732326586437,16696359292743456937,201908205654585389152,457758754910751493296,19199864689878151300480,15878587789331651662032,17725056204240426610000],
    [306671560396342720,50753606295490028,18812005382456883488,16693799395501710726,565165916002515456013,562958186610732469698,453323796951318604898,343871449533685765168,420038685738614722672,543085189399566681839024],
    [126360494596720644,269176125430170816,17522569514617779201,16727963732326586437,201908205654585389152,457758754910751493296,517064292292115044521,569584215690543607120,19199864689878151300480,15878587789331651662032],
    [585933395488518272,197606921923211271,17564429013128249801,347430558329477767328,560722229896607600682,525886641308672854433,458082519036125615568,496205526201168697520,534271078352783907332,11003887467296034129968],
    [448582365097460992,447549822655248737,15386915920233632032,460412350360230006960,10020057339812499188843536,11267980766511471239628848,12515904193210442754067536,13763827619908865049563248,18150467544063377704952048],
    [378495204214277248,369698911651629345,13020413675762227360,14659913130903210136720,352230641358286328170544,10020057339812499188843536,13763827619908865049563248,17507007027171720240995536,18150467544063377704952048],
    [120730990783398976,593468081050030529,17450618682785207744,391121999520219743161424,508114809258847090479301,547093969599122536307920,10020057339812499188843536,13763827619908865049563248,15011751046044887147451536],
    [368493081352275072,270755228102591680,595388761934785487904,496954431302809225600,562961435797754383810,454729737614603332833,346107444966830713904,382058836402541533264,496309072976076216492,553908311118834706601],
    [378495277425953920,373207720817854753,416654363524298114208,492813682294274495632,544266620703954633399504,10020057339812499188843536,11267980766511471239628848,13763827619908865180697712,18150467544063377704952048],
    [412550483055545632,341546250312846593,385518663078042077440,14477503525296847038544,17096686549971341843664,10020057339812499188843536,11267980766511471239628848,14900595332734212089449995,18150467544063377704952048],
    [448648067265151296,449709267851812161,483596711816243523936,13332687408254718968930,427864672284986966085744,567202110751980553183472,10019803523455107016918032,11267980766511471239628848,15011751046044887147451536],
    [120730990783398976,593468081050030528,558419797849126647840,313126791869140599651376,391121999520219743161424,508114809258847090479301,547093969599122536307920,13763827619908865049563248,15011751046044887147451536],
    [448648067265151296,449709267851811946,15475094778119792406880,9714745344766251598864,13332687408254718968930,427864672284986966085744,11267980766511471239628848,15011751046044887147451536,18150467544063377701872880],
    [448648067265151296,449709267851811946,15475094778119792406880,13332687408254718968930,313126791869140956578832,427864672284986966085744,567202110751980553183472,11267980766511471239628848,15011751046044887147451536],
    [545330839188190400,593468072290167232,9455372943476865304624,126626961201269388164128,391122006037826336066640,421925938678291557909616,469116998607622912543920,508114809258847090479301,17507007027171720240995536],
    [301920603971333408,579993876504289481,577579314896645948607938,387648389979808667338240,388872621245314496561232,430119613122152032798864,508114808950749595310256,547093969599116257434832,567202110751980553281776],
    [81184891723946112,8650825964748966336,15288851506630067680,7113728229165314144,2495569766567225545,18821821897176552930,15220349258567228592,17870333284066698502,469117220188902723261584,17507178044920273930820816],
    [228889154858028290,13258955987591078956,18635161003779983850,10741264555248452014,12877071718341154830,13837669709471220904,16301906239493937584,525058970192195137605,13554121547908402712685,11081332977856895196935216],
    [547580302606840961,18749868655633335680,17564429191272765453,16480188719195201696,16433957541164485025,15506291584339775696,16681380378346494128,201851702923460218887,352124398953473095239728,469081426670846110513296],
    [590123459021080000,11976733049653105856,15256348430080386090,8437885512715450626,13225323246612912256,17727683612708674062,17295408489175518448,19052427996060446696456,12222562696113106846832,349869458116851505563696],
    [582385072723166506,13229472452691702816,6207172337126736077,15533415674458506624,11547728662834187650,14210308702620160112,530890347550551064995,378562880574474684929,553907925319331125488,15015150785530070779990539] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_19 :
    let keys : List (List ℕ) := [
    [12,13,13,13,13,13,14,14,15,16],
    [12,13,13,13,13,13,14,15,15,15],
    [12,13,13,13,13,14,14,14,14,16],
    [12,13,13,13,13,14,14,14,15,15],
    [12,13,13,13,14,14,14,14,14,15],
    [12,13,13,13,17,17,17,17,17],
    [12,13,13,14,14,14,14,14,14,14],
    [12,13,13,14,16,17,17,17,17],
    [12,13,13,15,15,17,17,17,17],
    [12,13,13,15,16,16,17,17,17],
    [12,13,13,16,16,16,16,17,17],
    [12,13,14,14,15,17,17,17,17],
    [12,13,14,14,16,16,17,17,17],
    [12,13,14,15,15,16,17,17,17],
    [12,13,14,15,16,16,16,17,17],
    [12,13,14,16,16,16,16,16,17],
    [12,13,15,15,15,15,17,17,17],
    [12,13,15,15,15,16,16,17,17],
    [12,13,15,15,16,16,16,16,17],
    [12,13,15,16,16,16,16,16,16],
    [12,14,14,14,14,17,17,17,17],
    [12,14,14,14,15,16,17,17,17],
    [12,14,14,14,16,16,16,17,17],
    [12,14,14,15,15,15,17,17,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [547580302606840961,18749868655633335680,17564429191272765453,16480188719195201696,16433957541164485025,15506291584339775696,201851702923460218887,533804172107088009392,11003887263610787858480,469081426670846110513296],
    [548888410955225097,18749868655633335680,16480188719195201696,17522569683418910762,16433957541294508449,15506422693622847664,201851702923460218887,11003887263610787858480,14658640609156019697808,17096674507289086111952],
    [189583685745508463,18570882581173475360,15538795526403165504,17381959679256835398,12088160583758783596,599745949111963484522,458123535452127562928,496205526201168762000,561978761512864781608,352124398953483476142128],
    [548888410955225097,18749868655633335680,16480188719195201696,17522569684268987521,16295336272446491041,201851702923460218887,458082519036125615568,496205834298500192432,11003887467296034129968,17096674507289085034632],
    [189583685745508463,3972432238845559824,17381959679256835398,12088160583758783596,599745949111963484522,497207782872932453696,343871483585242335280,496205526201168762000,561978761607328704681,14403861718458432556208],
    [543179951938311553,18742051356933457344,15540180901488111617,17308542945805508848,11267980766511471239628848,12515904193210442754067536,13763827619908865049563248,15011756584620508222498960,16259673896283106895337648],
    [189583685745508463,3972499583932761104,17381959679256835398,599745949111963484522,497205427925184187712,386821138680281075074,343871483585242335280,236762269849496915120,496205526201168762000,561978761607328704681],
    [378495204214277248,11830365172815890721,13020400658823649440,343975269819629963312,460923545762084878914704,10020057339812499188843536,13763827619908865049563248,17507007027171720240995536,18150897934213446403097840],
    [378495204214277248,11830365172815890721,13022208078738757792,12261587231240408335881,14403860805065152500880,10020057339812499188843536,13691667415857027104182384,17507007027171720240995536,18150897934213446403097840],
    [378495204214277248,11830365172815890721,13022208078738757792,12261587231240408335881,460923545762084682830992,567215560444170200097008,10020057339812499188843536,13691667415857027104182384,17507007027171720240995536],
    [448265772422400522,14390696571257982272,13020202547113103394,495238014647157810835808,310871851032520038580720,352124398953483426937904,427864672284986966085744,15011751046044887147451536,530567995006082900829424],
    [341546250312846593,13201471603020467488,385518663078042077440,457978029277587810384,17096686549971341843664,10020057339812499188843536,11267980766511471239628848,14900595332734212089449995,18150467544063377704952048],
    [378495204214277248,13020400658823649440,378571685529803819297,343975269819629963312,313126791869439456805904,460923545762084878914704,13763827619908865049563248,17507007027171720240995536,18150897934213446403097840],
    [378495204214277248,13022208078738757792,378571685529803819297,12261587231240408335881,14403860805065152500880,313126791869439456805904,13691667415857027104182384,17507007027171720240995536,18150897934213446403097840],
    [448648067265151296,14390696571257982273,483596711816243523936,13332687408254718968930,313126791869140956578832,427864672284986966085744,567202110751980553183472,11267980766511471239628848,15011751046044887147451536],
    [370990040922303616,11967593852037499169,416652858642788390944,313126792106933981582352,387648389979808667273264,469117220188902723261584,544266620703954633399504,567202110751746313887984,13691669510030853962597488],
    [485379688574788672,18708274436714436993,14432745977018807821408,14659913121040923989136,15878585537531837911248,18227007118384297187600,11156825052654905318219792,12515904193210442754067536,13763827619908865049563248],
    [449709267851811946,14344504717516816704,15475094778119792406880,9714745344766251598864,13332687408254718968930,352124398953483832657968,427864672284986966085744,15011751046044887147451536,18150467544063377701872880],
    [449709267851811946,14344504717516816704,9714745344766251139568,13332687408254718968930,495238014647157810835808,352124398953483426937904,427864672284986966085744,16580249843940081280240,15011751046044887147451536],
    [545330839188190400,18990978313285341632,15878431631467594617029,126626961201269388164128,302571934194823763265584,391122006037826336066640,421925938678291557909616,469117220193300769868976,547093969599116261629136],
    [161228339616941152,199757556682073413696,602989251408702150114,384263171983985938544,496205879378640605360,10020057339812499188384240,15011751046044887144372368,17507007027171720240995536,530567995006082699508976],
    [378495204214277248,378571685529803819297,416652821082192091296,343975269819629963312,14403860805065152500880,313126791869439456805904,13763827619908865049563248,17507007027171720240995536,18150897934213446403097840],
    [302315613268948128,347297906888886289536,310535947724234688737,553907935214935580912,349869457844939941557296,508114809258847023370416,547093969598882018139462,10060086774452448915850256,13691774637556955540951152],
    [437319147364598240,313754706468771703072,370388677959328349280,18049353590945001934274,15878587780543074767045,16580249843940084359408,12515904193210442754067536,13763827619908865049563248,17507437417321788939147776] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_20 :
    let keys : List (List ℕ) := [
    [12,14,14,15,15,16,16,17,17],
    [12,14,14,15,16,16,16,16,17],
    [12,14,14,16,16,16,16,16,16],
    [12,14,15,15,15,15,16,17,17],
    [12,14,15,15,15,16,16,16,17],
    [12,14,15,15,16,16,16,16,16],
    [12,15,15,15,15,15,15,17,17],
    [12,15,15,15,15,15,16,16,17],
    [12,15,15,15,15,16,16,16,16],
    [13,13,13,13,13,13,13,13,15,17],
    [13,13,13,13,13,13,13,13,16,16],
    [13,13,13,13,13,13,13,14,14,17],
    [13,13,13,13,13,13,13,14,15,16],
    [13,13,13,13,13,13,13,15,15,15],
    [13,13,13,13,13,13,14,14,14,16],
    [13,13,13,13,13,13,14,14,15,15],
    [13,13,13,13,13,14,14,14,14,15],
    [13,13,13,13,14,14,14,14,14,14],
    [13,13,13,13,16,17,17,17,17],
    [13,13,13,14,15,17,17,17,17],
    [13,13,13,14,16,16,17,17,17],
    [13,13,13,15,15,16,17,17,17],
    [13,13,13,15,16,16,16,17,17],
    [13,13,13,16,16,16,16,16,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [378495204214277248,378571685529803819297,416652821082192091296,12261587231240408335881,14403860805065152500880,313126791869439456805904,427864672284986966085744,17507007027171720240995536,18150897934213446403097840],
    [120730990770926656,558419797849126647840,607711306032578105792,9785212245919983025200,391121999520219743161424,430119613122152032702576,508114809258847090479301,547093969599122536307920,14673995600660795526155440],
    [120730990770926656,558419797849126647840,607711306032578105792,313126791869140599651376,391121999520219743161424,430119613122152032702576,469117220188902723357872,508114809258847090479301,547093969599122536307920],
    [437319147364598240,370388677959328349280,10040150607000694500640,18049353590945001934274,15878587780543074767045,16580249843940084359408,388867065201193845296208,13763827619908865049563248,17507437417321788939147776],
    [120730990770926656,607711306032578105792,17869433531172052731072,9785212245919983025200,13441237910067245813872,391121999520219743161424,508114809258847090479301,547093969599122536307920,14673995600660795526155440],
    [120730990770926656,607711306032578105792,17869433531172052731072,13441237910067245813872,313126791869140599651376,391121999520219743161424,469117220188902723357872,508114809258847090479301,547093969599122536307920],
    [372932574195490944,11221889948733657878861,12113978447219092622625,13332893652343798701216,5062855896149856945168,13505873078856184932877,18227007118384133513456,13350509872200160149311600,17306772628253457048113360],
    [306678131810579616,11113520809268098466944,9937150327175833454817,12146250280375662642192,11151461419587161109552,18188995269687539605744,508114809258847090479280,546627803937893795473616,13839388762255308098703472],
    [329291037038353793,15904918331958223119424,14389809499237701160064,12222562688682073001025,15878587789372290112005,348650782895465791194128,431370526436511424054384,466862278806379889267856,583264227788297606568176],
    [18752221804941543777,3936510262924279855,10929579342841714816,15503799377190820933,13123705925599864912,15256376224085445104,16479810167214611664,16191993352387017922,15582027186847698324495,10023668360872503221126336],
    [8650825964748966336,2597958211610187904,15288851506630067680,7113728229165314144,2495569766567225545,18821821897176552930,15220349258567228592,17870332914660843750,469117220188902723261584,547099313903758560338128],
    [18752221804941543777,3936510262924279855,10929579342841714816,15503799377190820933,13123705925608180816,15256376224085445104,16191993352387017922,486938341099074685967,527353925358121557200,10023668360872503221126336],
    [18996648672182251648,17564429324416751625,10857204948224089102,16295336272446491041,10495932754810077264,14315078719878925776,15509316374151436464,560722229896606224426,6067899185744091226496,543631780881463533322376],
    [18851371401889251588,8613636013920093376,17520521392984372225,16480162361369565253,14316321201208757424,15112267633074970832,17799494986038973680,19199864689878151300480,6461443312307536146528,16546046402448192606512],
    [18996648672182251648,17564429324416751625,10857204948224089102,16295336272446491041,14315078719878925776,15509316374151436464,560722229896606224426,335869848153912475728,530898962253184450696,194172773943810920227200],
    [18996648672182251648,17564429324416751625,10857204948224089102,16295336272446491041,14315078719878925776,15509316374151436464,560722229896606224426,335869848153912475728,6067899185744091226496,16988766792101903155336],
    [18996648672182251648,17564429324416751625,16295336272446491041,14315078719878925776,15509316374151436464,347430558329483729934,560722229896606224426,335869848153912475728,530898962253184450696,6067899636678007136640],
    [17520521392984372225,16480162361369565253,15112267633074970832,17799494986038973680,599995765931956602240,201920103538629029984,602229652732953821444,275636352440262460608,458122285340597226672,517063950076506019120],
    [15313934436886972800,17878349554641843648,16374422323632344449,16585642559594008752,433731716187055354613872,10020057339812499188843536,12404748465843078470641165,12515904193219989523765328,15011751046044887144372368],
    [15313934436886972800,17878349554641843648,16374422323632344449,530896720005304651952,13441099211656930594928,10020057339812499188843536,12404748465843078470641165,12515904193219989523765328,15011751046044887144372368],
    [17878349554641843648,16374422323632344449,16585642559594008752,490045901953667762560,391122006038875349293136,433731716187055354613872,10020057339812499188843536,12404748465843078470641165,15011751046044887144372368],
    [11943739047301710976,11830365172815890721,13022208078738757792,12261587231240408335881,17725486263646079361264,460923545762084682830992,10020057339812499188843536,12591468803075397837270128,17507007027171720240995536],
    [11943739047301710976,11830365172815890721,13022208078738757792,12261587231240408335881,393483400096106182414448,460923545762084682830992,567215560444170200097008,10020057339812499188843536,17507007027171720240995536],
    [12047530879182113024,13201471603020499232,10929480010011062369,313122353809501194781712,352124398953483476142128,465643604147944127795312,547093969600182450628816,570241944455681689198832,15007024063368002512437609] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_21 :
    let keys : List (List ℕ) := [
    [13,13,14,14,14,17,17,17,17],
    [13,13,14,14,15,16,17,17,17],
    [13,13,14,14,16,16,16,17,17],
    [13,13,14,15,15,15,17,17,17],
    [13,13,14,15,15,16,16,17,17],
    [13,13,14,15,16,16,16,16,17],
    [13,13,14,16,16,16,16,16,16],
    [13,13,15,15,15,15,16,17,17],
    [13,13,15,15,15,16,16,16,17],
    [13,13,15,15,16,16,16,16,16],
    [13,14,14,14,14,16,17,17,17],
    [13,14,14,14,15,15,17,17,17],
    [13,14,14,14,15,16,16,17,17],
    [13,14,14,14,16,16,16,16,17],
    [13,14,14,15,15,15,16,17,17],
    [13,14,14,15,15,16,16,16,17],
    [13,14,14,15,16,16,16,16,16],
    [13,14,15,15,15,15,15,17,17],
    [13,14,15,15,15,15,16,16,17],
    [13,14,15,15,15,16,16,16,16],
    [13,15,15,15,15,15,15,16,17],
    [13,15,15,15,15,15,16,16,16],
    [14,14,14,14,14,15,17,17,17],
    [14,14,14,14,14,16,16,17,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [18703634186357487040,11939338901556140112,490045901953667762560,523975136324560948609,530680547236953300144,10020057339812499188384240,12404748465843078470641165,13879414917985771347641456,15011751046044887144372368],
    [11871681453263783040,11933876492858034224,378571685529803819297,416652821082192091296,14403860805065152500880,313126791869439456805904,13763827619908865049563248,17507007027171720240995536,18150897934213446403097840],
    [11792118449104597120,11967593852037499169,416652858642788390944,305891633966967985168,387648389979808667273264,469117220188902723261584,567202110751746313887984,13691669510030853962597488,17416531862526548279205072],
    [13994212708344709600,11830090026598939744,313754706468771703072,18049353590945001934274,15878587780543074767045,16580249843940084359408,12515904193210442754067536,13763827619908865049563248,17507437417321788939147776],
    [11871681453263783040,11830365172806369345,416652821082192091296,12261587231240408343600,14403860805065152500880,313126791869439456805904,427864672284986966085744,17507007027171720240995536,18150897934213446403097840],
    [15532146808552962338,10537313176870198657,496205868417884066000,14389809355496081499232,348650782895465791194128,391122006037826336066625,431370526436511424054384,466862278806379889267856,18664452632953660858734832],
    [12047530879182113024,13201471603020499232,349743360320353996033,313122353809501194781712,352124398953483476142128,468969501980249917833577,465643604147944127795312,547093969600182450628816,570241944455681689198832],
    [9804515817737760032,13994212715658527200,18049353590945001934274,11852437694698517314656,15878587780816715257893,16580249843940084359408,388867065201193845296208,13763827619902502223286384,17507437417321788939147776],
    [9813495504357786630,17309634727532339440,19005239345292693742786,18049353589696609291714,13441237910067447236752,352230641358286328170544,387650703502941532228816,536557275853326207065104,16259673896283106895337648],
    [12047387852442634496,10929480010011062369,13518306921492994197792,14551362629623253993584,313122353809501194781712,351936616863420635940912,468969501980250085605737,547093969600182450628816,570241944455681689198832],
    [18703634186357487040,490045901953667762560,523975136324560948609,382058844849794291792,530680547236953300144,433731716187055354613872,10020057339812499188384240,12404748465843078470641165,15011751046044887144372368],
    [18990978313518066112,123628534553324356928,420038684689601466480,534284589151862037712,17869433531172052731072,15878587779710924853445,9682301893882516703624240,12515903984647031781165488,14522879651627687068503216],
    [11871681453263783040,378571685529803819297,416652821082192091296,383174600976262760496,14403860805065152500880,313126791869439456805904,427864672284986966085744,17507007027171720240995536,18150897934213446403097840],
    [11967593852037499169,377347798269884215424,416652858642788390944,305891633966967985168,387648389979808667273264,469117220188902723261584,544266620703954633399504,567202110751746313887984,13691669510030853962597488],
    [13994212715658527200,370388677959328349280,496205868150522351813,10040150607000694500640,18049353590945001934274,16580249843940084359408,388867065201193845296208,13763827619908865049563248,17507437417321788939147776],
    [3863391704669653024,607711306032578105792,420038684689601466480,17869433531172052731072,14659913131170768030896,391121999520219743161424,508114809258847090479301,547093969599122536307920,9682301893882516703624240],
    [10537313176870198657,497028697873694794816,496205868417884066000,14389809355496081499232,348650782895465791194128,391122006037826336066625,431370526436511424054384,466862278806379889267856,583264227788297606568176],
    [14345553035215872074,460502290280255432715,15476187957863107331456,9932647509137617355248,11077537997147419787339,13370771008905842690192,14659913130903210104944,11267980766520988548545584,530567995006082900829424],
    [10537473648659537281,570014275336811092208,15904918331958223119424,14389809499237701160064,11966510362310913035329,13441092702547822642288,348650782895465791194128,492837602559206456695301,15011751046044887147451536],
    [3863391704669653024,607711306032578105792,17869433531172052731072,13185185583696611184752,14659913131170768030896,302571934191259689761840,391121999520219743161424,508114809258847090479301,547093969599122536307920],
    [10537473648659537281,15904918331958223119424,14389809499237701160064,11966510362310913035329,13441092702547822642288,15878587789372290112005,18227007118390672529648,348650782895465791194128,15011751046044887147451536],
    [10537473648659537281,15904918331958223119424,14389809499237701160064,11966510362310913035329,15878587789372290112005,18227007118390672529648,348650782895465791194128,431370526436511424054384,466862278806379889267856],
    [314032736543290404128,594012481165078864329,422344521333445006480,496200238609112111280,534284589151665921232,18049353590520177659330,12404748479353877355070976,11347154264203588789078538,18150467544063377704952048],
    [314031856139449336841,593913729540396679362,564042299678019040366,420038684689602611344,553908311281034797296,352230641358286328170544,536557275853326207065104,12404822512080184215112912,16259673896283106895337648] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem bucket_17_22 :
    let keys : List (List ℕ) := [
    [14,14,14,14,15,15,16,17,17],
    [14,14,14,14,15,16,16,16,17],
    [14,14,14,14,16,16,16,16,16],
    [14,14,14,15,15,15,15,17,17],
    [14,14,14,15,15,15,16,16,17],
    [14,14,14,15,15,16,16,16,16],
    [14,14,15,15,15,15,15,16,17],
    [14,14,15,15,15,15,16,16,16],
    [14,15,15,15,15,15,15,15,17],
    [14,15,15,15,15,15,15,16,16],
    [15,15,15,15,15,15,15,15,16],
    [17,17,17,17,17,17,17,17] ]
    ∀ xs∈keys, ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=(xs : Multiset ℕ) := by
  intro keys
  let codes : List (List ℕ) := [
    [123628534553324356928,607711306032578105792,420038684689601466480,534284589151862037712,17869433531172052731072,15878587779710924853445,453839996038047772904624,9682301893882516703624240,12515903984647031781165488],
    [123628534553324718112,607711306032578105792,420038684689601466480,534284589151862037712,17869433531172052731072,391121999520219743161424,453839996038047772904624,508114809258847090479301,9682301893882516703624240],
    [459129754720945834506,483632740613262476672,416646593657805342178,455919973412576103588,471591238735128982203810,310871851045404940468717,358097823958215280298032,427864672284986966085744,16580600272790629917936],
    [459057697126907906570,460502290280255432715,346173062410856867915,15476187957863107331456,9932647509137617355248,13370771008905842690192,14659913130903210104944,11267980766520988548545584,530567995006082900829424],
    [607711306032578105792,420038684689601466480,534284589151862037712,3956113105706390979904,17869433531172052731072,15878587779710924853445,391121999520219743161424,453839996038047772904624,9682301893882516703624240],
    [335661337947790384513,449681546851178161280,481286721584428718597,15904918331958223119424,11966510362310913035329,348650782895465791194128,431370526436511424054384,466862278806379889267856,583694617933971251728624],
    [335661337947790384513,449681546851178161280,15904918331958223119424,11966510362310913035329,13441092702547822642288,15401175090701718919685,18240456810436601616624,348650782895465791194128,15011751046044887147451536],
    [335661337947790384513,449681546851178161280,15904918331958223119424,11966510362310913035329,13480328951147387815024,15401175090701718788613,348650782895465791194128,466862278806379889267856,583694617933971251728624],
    [416646490071822766115,8865365531379954128909,16875685973920023057632,16830678369285868751265,12114012186869020852304,14659912910168931767440,15878431631467562089648,17082118873293420502224,10020057339812499188843536],
    [497031052900397302094,14432818034612845847648,10895336965472925032464,14546924569450750480816,9936428093098637279587,13517392505083413010541,18227004524636367264016,612849559352908700883329,391122179664237213910498],
    [8832547729740612666570,18020430148910881738761,14551351359629085228481,9785073522428733690896,12152096025330520722512,14659912602071435678864,16971556283924534663600,17760841457161835130096,353375318777484668831792],
    [10020057339812499188843536,11267980766511471239628848,12515904193210442754067536,13763827619908865049563248,15011751046044887147451536,16259673896283106895337648,17507007027171720240995536,18150467544063377704952048] ]
  let decode (l k : ℕ) : List ℕ := (List.range l).map fun i => (k >>> (5*i)) % 32
  let tab := List.zipWith (fun ls xs => (ls, List.zipWith decode ls xs)) keys codes
  exact checked_rows 17 (by decide) tab keys (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem complete_17 (m : Multiset ℕ) (hb : ∀ k∈m,11 ≤ k ∧ k ≤ 17) (hs : m.sum=136) :
    ∃ C : Multiset (Cycle (completeGraph (Fin 17))), IsCycleDecomposition _ C ∧ lengths C=m := by
  exact fast_keys 17 11 136 (by decide) _ (together (together (together (together bucket_17_0 bucket_17_1) (together bucket_17_2 (together bucket_17_3 bucket_17_4))) (together (together bucket_17_5 (together bucket_17_6 bucket_17_7)) (together bucket_17_8 (together bucket_17_9 bucket_17_10)))) (together (together (together bucket_17_11 (together bucket_17_12 bucket_17_13)) (together bucket_17_14 (together bucket_17_15 bucket_17_16))) (together (together bucket_17_17 (together bucket_17_18 bucket_17_19)) (together bucket_17_20 (together bucket_17_21 bucket_17_22))))) (by decide +kernel) m hb hs

end AlspachLongFinite

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R2
open SimpleGraph AlspachConjecture Multiset
/-- For each cycle count, at most one boundary profile containing a shorter
cycle can meet the total length: every remaining length is the minimum or the order. -/
def H1 : Prop := ∀ (n : ℕ), Odd n → 17 < n → ∀ i j c : ℕ,
    let a := (n+5)/2
    a ≤ c → c < n → c+i*a+j*n=n.choose 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))), IsCycleDecomposition _ C ∧
      lengths C=c ::ₘ (Multiset.replicate i a + Multiset.replicate j n)

/-- The unit redistribution step when no source decomposition exhibits a
triangle detour. A triangle in any suitable realization already certifies the step. -/
def H2 : Prop := ∀ (n : ℕ), Odd n → 17 < n → ∀ (R : Multiset ℕ) (s t : ℕ),
    let a := (n+5)/2
    let G := completeGraph (Fin n)
    a ≤ s → s+2 ≤ t → t ≤ n → (∀x∈R,a ≤ x ∧ x ≤ n) → s+t+R.sum=n.choose 2 →
    (∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C=s ::ₘ t ::ₘ R) →
    ¬(∃ (x v y : Fin n) (P Q : G.Walk y x) (A B : Cycle G) (D : Multiset (Cycle G)),
      P.IsPath ∧ Q.IsPath ∧ v ∉ P.support ∧
      A.edges = s(x,y) :: P.edges ∧ B.edges = s(x,v) :: s(v,y) :: Q.edges ∧
      A.length=s ∧ B.length=t ∧ lengths D=R ∧ IsCycleDecomposition G (A ::ₘ B ::ₘ D)) →
    ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C=(s+1) ::ₘ (t-1) ::ₘ R

theorem large_from_hypotheses
    (ham : ∀ (n : ℕ), Odd n → 17 < n → ∀ L : Multiset ℕ, (∀x∈L,x=n) → L.sum=n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))), IsCycleDecomposition _ C ∧ lengths C=L)
    (border : H1) (transfer : H2) (n : ℕ) (odd : Odd n) (large : 17 < n)
    (L : Multiset ℕ) (bounds : ∀x ∈ L,(n+5)/2 ≤ x ∧ x ≤ n) (budget : L.sum=n.choose 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin n))), IsCycleDecomposition _ C ∧ lengths C=L := by
  classical
  let G := completeGraph (Fin n)
  let real (M : Multiset ℕ) := ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C=M
  apply LongCycleRedistribution.of_boundary_and_transfers ((n+5)/2) n (n.choose 2) real
      (ham n odd large) (border n odd large) ?_ L bounds budget
  intro R s t sLow apart tHigh rest cost old
  by_cases pivot : (∃ (x v y : Fin n) (P Q : G.Walk y x) (A B : Cycle G) (D : Multiset (Cycle G)),
      P.IsPath ∧ Q.IsPath ∧ v ∉ P.support ∧
      A.edges = s(x,y) :: P.edges ∧ B.edges = s(x,v) :: s(v,y) :: Q.edges ∧
      A.length=s ∧ B.length=t ∧ lengths D=R ∧ IsCycleDecomposition G (A ::ₘ B ::ₘ D))
  · obtain ⟨x,v,y,P,Q,A,B,D,hp,hq,outside,ae,be,alen,blen,dlen,cover⟩ := pivot
    have xy : G.Adj x y := A.walk.adj_of_mem_edges (show s(x,y)∈A.edges by rw [ae]; simp)
    have xv : G.Adj x v := B.walk.adj_of_mem_edges (show s(x,v)∈B.edges by rw [be]; simp)
    have vy : G.Adj v y := B.walk.adj_of_mem_edges (show s(v,y)∈B.edges by rw [be]; simp)
    have first := congrArg List.length ae
    have second := congrArg List.length be
    have edgeLen (z : Cycle G) : z.edges.length=z.length := z.walk.length_edges
    simp only [List.length_cons,Walk.length_edges,edgeLen,alen,blen] at first second
    obtain ⟨A',B',a'len,b'len,immutable⟩ := LongCycleRedistribution.triangle_switch
      xy xv vy P Q hp hq outside (by omega) (by omega) A B ae be
    refine ⟨A' ::ₘ B' ::ₘ D, fun e he => (immutable D e).trans (cover e he),?_⟩
    have aform : A'.length=s+1 := by omega
    have bform : B'.length=t-1 := by omega
    simp only [lengths, Multiset.map_cons] at dlen ⊢
    rw [aform,bform,dlen]
  · exact transfer n odd large R s t sLow apart tHigh rest cost old pivot

end OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R2

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R2
open SimpleGraph AlspachConjecture

theorem main : H1 → H2 → type_of% @AlspachConjecture.alspach_conjecture.variants.long_cycles := by
  intro h₁ h₂ n hn m hm hsum
  by_cases hn' : 17 < n
  · exact large_from_hypotheses (fun k h hk => LongCycleRedistribution.all_hamilton k h (by omega))
      h₁ h₂ n hn hn' m hm hsum
  · have valid : n=1 ∨ n=3 ∨ n=5 ∨ n=7 ∨ n=9 ∨ n=11 ∨ n=13 ∨ n=15 ∨ n=17 := by
      obtain ⟨j,hj⟩ := hn
      omega
    rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact AlspachConjecture.alspach_conjecture.variants.one m hm hsum
    · exact AlspachConjecture.alspach_conjecture.variants.three m (fun x hx => ⟨le_trans (by decide : 3 ≤ (3+5)/2) (hm x hx).1,(hm x hx).2⟩) hsum
    · exact AlspachLongFinite.complete_5 m hm hsum
    · exact AlspachLongFinite.complete_7 m hm hsum
    · exact AlspachLongFinite.complete_9 m hm hsum
    · exact AlspachLongFinite.complete_11 m hm hsum
    · exact AlspachLongFinite.complete_13 m hm hsum
    · exact AlspachLongFinite.complete_15 m hm hsum
    · exact AlspachLongFinite.complete_17 m hm hsum

end OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R2




/-!
# Boundary profiles for long cycles in odd complete graphs

Write the order as `2*m+1`, so the minimum prescribed length is `m+3`.
The jump pairs {1,2} and {4,8} each support folded blocks and one Hamilton
cycle. The remaining jumps supply Hamilton cycles. Tiling the two blocks
with triangles and one residual cycle each gives the desired cycle count.

A triangle paired with a Hamilton cycle can be lengthened to give lengths
`m+1` and `m+3`. The residual cycles let us reserve a cycle of length at
least `c` and all `j` prescribed Hamilton cycles. On the remaining cycles,
a unit transfer removes one unit of deficit until every target is met.
-/

section
/- # Modifying the two arcs of a polygon independently -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

/-- Edges encountered in going from the first endpoint to the last through
the specified interior vertices. The order of traversal is forgotten. -/
def route (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ route x xs b

theorem route_split (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem route_reverse (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a := by
  induction xs generalizing a b with
  | nil => simp [route, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, route_split, ih, route, route, add_comm, singleton_add]
    congr 1
    exact Sym2.eq_swap

private theorem zip_route (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])) := by
  cases xs <;> rfl

private theorem coe_zip_route (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Multiset (Sym2 V)) =
      route a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [zip_route]; exact congrArg (s(a,x) ::ₘ ·) (ih x)

/-- Turn a cyclic vertex word into a mathlib cycle, with its length and all
edge multiplicities recorded by the word. -/
theorem realize_polygon (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V), C.length = xs.length + 1 ∧
      (C.edges : Multiset (Sym2 V)) = route u xs u := by
  have ht : (xs ++ [u]).Nodup := by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2, fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj := by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)), ht.isChain⟩
  let p := Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u := p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1 := by
    have h := q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup, List.tail_cons]
    exact ht
  refine ⟨⟨u, q, cyc⟩, hlen, ?_⟩
  change (q.edges : Multiset (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support, hsup, List.tail_cons, coe_zip_route]

/-- Read a cycle at any chosen base vertex. -/
theorem read_polygon [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V, (u :: xs).Nodup ∧ 2 ≤ xs.length ∧
      C.length = xs.length + 1 ∧ (C.edges : Multiset (Sym2 V)) = route u xs u ∧
      ∀ x, x ∈ u :: xs ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u hu
  have h := C.isCycle.rotate hu
  change p.IsCycle at h
  let xs := p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have hn := h.nodup_dropLast_support
  rw [eqs, ← List.cons_append, List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1 := by
    have e := p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have h3 := C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs, hn, by omega, hl, ?_, ?_⟩
  · change (C.walk.edges : Multiset (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Multiset (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support, eqs, List.tail_cons, coe_zip_route]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs, or_comm]

/-- The two arcs between the distinguished vertices may be reversed
independently, even when one arc consists of a single edge. -/
theorem switch_two_arcs (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Multiset (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u) := by
  let orient (flag : Bool) (xs : List V) := if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs := by
    cases flag <;> simp [orient]
  have hp := (perm i A).append ((perm j B).cons v)
  obtain ⟨C, hlen, he⟩ := realize_polygon u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C, hlen.trans (congrArg (· + 1) hp.length_eq), ?_⟩
  rw [he, route_split]
  cases i <;> cases j <;> simp [orient, route_reverse]

end OMA.AlspachSwitch
end

section
/- # Endpoint labels of paired incidences -/

namespace OMA.AlspachSwitch

/-- Record the two incidences of every switchable pair, including repeats. -/
def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end OMA.AlspachSwitch
end

section
/- # Which incidences constrain a switch on a single cycle -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (Outside u v x) := inferInstanceAs (Decidable (_ ∧ _))

/-- Number of edges from an external label to the two poles. -/
def incidence (u v x : V) (E : Multiset (Sym2 V)) : ℕ :=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0

theorem incidence_add (u v x : V) (E F : Multiset (Sym2 V)) :
    incidence u v x (E + F) = incidence u v x E + incidence u v x F := by
  by_cases h : Outside u v x <;> simp [incidence, h]
  omega

private theorem incidence_cross {u v a x : V} (hne : u ≠ v)
    (ha : a = u ∨ a = v) (hx : Outside u v x) (t : V) :
    incidence u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [incidence, Outside, count_singleton, hne, Ne.symm hne] <;> grind

private theorem incidence_same {u v a b : V}
    (h : (Outside u v a ∧ Outside u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    incidence u v t {s(a,b)} = 0 := by
  simp [incidence, Outside, count_singleton]
  unfold Outside at h
  grind

/-- All edges whose two endpoints are interior to an arc. -/
private def inner (x : V) : List V → Multiset (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys

omit [DecidableEq V] in
private theorem ends_inner (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys := by
  induction ys generalizing a x with
  | nil => simp [route, inner, Sym2.eq_swap]
  | cons y ys ih =>
    rw [route, ih x y]
    simp [inner, add_comm]

/-- A map of undirected edges implementing the prescribed pole exchange at
each selected external vertex. -/
structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a ∧ Outside u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∉ S → f s(a,x) = s(a,x)

private theorem inner_fixed {u v x : V} {S : Set V} {f : Sym2 V → Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys, Outside u v t) :
    (inner x ys).map f = inner x ys := by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner, map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private theorem inner_incidence {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys, Outside u v k) : incidence u v t (inner x ys) = 0 := by
  induction ys generalizing x with
  | nil => simp [inner, incidence]
  | cons y ys ih =>
    rw [inner, ← singleton_add, incidence_add,
      incidence_same (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), zero_add]

def compatible (S : Set V) (ps : List (V × V)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ S ↔ p.2 ∈ S

/-- An arc supplies one pair, unless it is the direct edge between poles. -/
theorem arc_pairs {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (xs : List V) (outside : ∀ t ∈ xs, Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t, (pins ps).count t = incidence u v t (route a xs b)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ i : Bool, (route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b := by
  cases xs with
  | nil =>
    refine ⟨[], fun t => ?_, fun S f rule _ => ⟨false, ?_⟩⟩
    · simp [route, pins, incidence_same (Or.inr ⟨ha, hb⟩)]
    · simp [route, rule.fixed a b (Or.inr ⟨ha, hb⟩)]
  | cons x ys =>
    let y := (x :: ys).getLast (by simp)
    have hx := outside x (by simp)
    have hy := outside y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [ends_inner, incidence_add, incidence_add, incidence_cross hne ha hx,
        incidence_cross hne hb hy, inner_incidence t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins, y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S := hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.flip a x ha hx sel, rule.flip b y hb hy (hxy.mp sel),
          inner_fixed rule ys outside]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.keep a x ha hx sel, rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          inner_fixed rule ys outside]

/-- A certificate for one cycle records exactly its two-pole incidences
and the edge maps that preserve this cycle's length. -/
def CyclePairs (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop :=
  (∀ t, (pins ps).count t = incidence u v t (C.edges : Multiset (Sym2 V))) ∧
  ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
    ∃ C' : Cycle (completeGraph V), C'.length = C.length ∧
      (C'.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f

private theorem cycle_pairs_rooted {u v a b : V} (hne : u ≠ v)
    (order : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps, CyclePairs u v C ps := by
  have pa : a = u ∨ a = v := by tauto
  have pb : b = u ∨ b = v := by tauto
  have swapA : Equiv.swap u v a = b := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs, nd, sz, len, ed, _⟩ := read_polygon C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp present
    have extA : ∀ t ∈ A, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a b pa pb A extA
    obtain ⟨qs, hq, sq⟩ := arc_pairs hne b a pb pa B extB
    rw [route_split] at ed
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro t
      rw [ed, incidence_add, ← hp, ← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i, hi⟩ := sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, hj⟩ := sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C', hl, he⟩ := switch_two_arcs a b A B nd sz i j
      refine ⟨C', hl.trans len.symm, ?_⟩
      rw [ed, Multiset.map_add, hi, hj, swapA, swapB, he]
  · have ext : ∀ t ∈ xs, Outside u v t := by
      have := (List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a a pa pa xs ext
    refine ⟨ps, fun t => ed ▸ hp t, ?_⟩
    intro S f rule comp
    obtain ⟨i, hi⟩ := sp S f rule comp
    rw [ed, hi, swapA]
    cases i with
    | false => exact ⟨C, rfl, ed⟩
    | true =>
      obtain ⟨C', hl, he⟩ := realize_polygon b xs
        (List.nodup_cons.mpr ⟨present, (List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C', hl.trans len.symm, he⟩

theorem cycle_pairs {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps, CyclePairs u v C ps := by
  by_cases hu : u ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a ∧ Outside u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := fun h => (outside _ _ h).1.2 rfl
    simp [pins, incidence, h₁, h₂]
  · intro S f rule _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Multiset (Sym2 V))]
    apply Multiset.map_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b => exact (rule.fixed _ _ (Or.inl (outside _ _ he))).symm

end OMA.AlspachSwitch
end

section
/- # The two ends of a switching path

In the auxiliary graph used for a two-vertex switch, each vertex has degree
at most two. Each degree-one vertex pairs with the unique other degree-one
vertex of its component. This file proves that combinatorial step. -/

namespace OMA.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem connected_other_end (con : G.Connected) (bound : ∀ v, G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  classical
  let ends := Finset.univ.filter (fun v => G.degree v = 1)
  have hL := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hL
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := bound v <;> omega)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2 := by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y, hy, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1 := by have := bound y; omega
  have hxmem : x ∈ ends := by simp [ends, hx]
  have he := Finset.card_erase_of_mem hxmem
  have small := Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y, ⟨hy, hy1⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact small z (by simp [ends, hz, hz1]) y (by simp [ends, hy, hy1])

theorem unique_other_end (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  classical
  let C := G.connectedComponentMk x
  let : Fintype C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have hs : G.neighborSet v.val ⊆ C.supp := by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨hne, hy⟩, unique⟩ := connected_other_end C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val, ⟨fun e => hne (Subtype.ext e), C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e), (deg z').trans hz1⟩)

end OMA.AlspachSwitch
end

section
/- # Switching paired incidences of a cycle packing -/

namespace OMA.AlspachSwitch

open SimpleGraph

/-- Each switchable pair has two distinct incidences. Their external vertex labels
may coincide, and different pairs may have the same labels. Keeping the
incidences as vertices represents both possibilities in a simple graph. -/
private def incidenceGraph {V D : Type*} (label : D → V) (mate : D → D)
    (inv : Function.Involutive mate) (free : ∀ d, mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => label d = x
    | .inr c, .inr d => mate c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d

/-- A union of entire switchable pairs meets exactly two vertices of
multiplicity one, one of which can be prescribed. -/
theorem select_pairs {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D → V) (mate : D → D) (inv : Function.Involutive mate)
    (free : ∀ d, mate d ≠ d)
    (count : V → ℕ) (hc : ∀ v, count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v, count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, label d ∈ S ↔ label (mate d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  classical
  let G := incidenceGraph label mate inv free
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← hc]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d), Sum.inr (mate d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have hb : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y, ⟨hne, hr, hy⟩, unique⟩ := unique_other_end G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z, fun h => hne (congrArg Sum.inl h), (left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)) := rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q), h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr

private def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V :=
  if d.2 then pairs[d.1].1 else pairs[d.1].2

private theorem pin_fiber {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n := ps.length) (fun x => ∑ y : Bool, if pinAt (p :: ps) (x, y) = v then 1 else 0)]
    simp only [pinAt, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins, h₁, h₂] <;> omega

theorem select_from_list {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x, (pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z, z ≠ w ∧ (pins pairs).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ pairs, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (pins pairs).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let mate (d : Fin pairs.length × Bool) := (d.1, !d.2)
  obtain ⟨z, hne, hz, S, hp, hs⟩ := select_pairs (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (pin_fiber pairs x).symm)
    bound w hw
  refine ⟨z, hne, hz, S, ?_, hs⟩
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact hp (⟨i, hi⟩, true)



open Multiset

variable {V : Type*} [DecidableEq V]

abbrev Family (V : Type*) := Multiset (Cycle (completeGraph V))

def covered (P : Family V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))

private theorem family_pairs {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = incidence u v x (covered P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          covered P' = (covered P).map f := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, incidence, covered], fun _ _ _ _ => ⟨0, by simp, by simp [covered]⟩⟩
  | cons C P ih =>
    obtain ⟨ps, hc, sc⟩ := cycle_pairs hne C
    obtain ⟨qs, hp, sp⟩ := ih
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro x
      simp only [covered, cons_bind, incidence_add, ← hc, show incidence u v x
        (P.bind fun c => (c.edges : Multiset (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C', hC', eC'⟩ := sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P', hP', eP'⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [covered, cons_bind, Multiset.map_add] at *
        rw [eC', eP']⟩

noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V := by
  classical
  exact if ∃ x ∈ e, Outside u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

theorem edgeSwap_rule (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S) := by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [edgeSwap, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap, Outside]
  · intro a x ha hx hs
    rw [edgeSwap, if_pos ⟨x, Sym2.mem_mk_right .., hx, hs⟩, Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap, if_neg]
    rintro ⟨t, ht, ht', st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st

theorem edgeSwap_involutive (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S) := by
  classical
  let g := Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x := by
    by_cases e : x = u
    · simp [g, e, Outside]
    by_cases e' : x = v
    · simp [g, e', Outside]
    simp [g, Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V) := ∃ x ∈ e, Outside u v x ∧ x ∈ S
  have he : sel (e.map g) ↔ sel e := by
    constructor
    · rintro ⟨x, hx, ho, hs⟩
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have h := (outside y).mp ho
      exact ⟨y, hy, h, by simpa [g, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x, hx, ho, hs⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩, ho, hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g := if_pos h
    rw [step, edgeSwap, if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e := if_neg h
    rw [step, step]

theorem switch_count {u v : V} (S : Set V) (E : Multiset (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e) := by
  let f := edgeSwap u v S
  have inv := edgeSwap_involutive u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))

private theorem equal_swap_image {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x, incidence u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T) := by
  classical
  let rS := edgeSwap_rule u v S
  let rT := edgeSwap_rule u v T
  have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)) := by
    by_cases e : incidence u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h, rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h, rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁ := nodup_iff_count_le_one.mp hE s(u,x)
      have h₂ := nodup_iff_count_le_one.mp hE s(v,x)
      simp [incidence, hx] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx, rT.flip _ _ ha hx, rS.keep _ _ ha hx,
          rT.keep _ _ ha hx, hs, ht, not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [switch_count, switch_count]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩), rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a := a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both), rT.fixed _ _ (Or.inr both)]

/-- The packing switch. At an external vertex, incidence one means that exactly
one of its two edges to the poles belongs to the packing. The new packing
exchanges those two edges at the prescribed vertex and at one other such vertex. -/
theorem packing_switch [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  obtain ⟨ps, hc, hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := select_from_list ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he⟩ := hp S _ (edgeSwap_rule u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_⟩
  · rw [he, nodup_map_iff_of_injective (edgeSwap_involutive u v S).injective]
    exact pack
  · apply equal_swap_image _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

end OMA.AlspachSwitch
end

section
/- # Removing cycles, switching the leave, and restoring a decomposition -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev allEdges (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

private theorem full_count (a b : V) :
    (allEdges V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [allEdges, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

private theorem full_swap (u v : V) (S : Set V) : (allEdges V).map (edgeSwap u v S) = allEdges V := by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [switch_count]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk, full_count]
    · rfl

/-- Perform a switch directly on the leave, described by an edge multiset. -/
theorem switch_leave {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered P' + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have pack : (covered P).Nodup :=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h := nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (allEdges V).count e ≤ 1 at h
      rw [← full, count_add] at h
      omega
  have diff (x : V) : incidence u v x E = 1 ↔ incidence u v x (covered P) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence, hx, full_count, Ne.symm hx.1, Ne.symm hx.2]
      omega
    · simp [incidence, hx]
  obtain ⟨z, hz, h1, P', _, hl, hp⟩ := packing_switch hne P pack w ((diff w).mp hw)
  exact ⟨z, hz, (diff z).mpr h1, P', hl, by rw [hp, ← Multiset.map_add, full, full_swap]⟩

end OMA.AlspachSwitch
end

section
/- # A one-switch construction for the four-cycle flower

The two cycles have words 0123 and 04567 followed by an arbitrary return
path from 7 to 0. Poles 2 and 6 are outside that return path. This finite
certificate checks the edges on the named vertices for every possible partner.
-/

namespace OMA.AlspachSwitch

open Multiset

/-- A decidable version of the switch on explicit pairs, used by the kernel
to check a finite configuration. -/
def pairSwitch {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V → Sym2 V :=
  Sym2.lift ⟨fun a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Sym2.eq_swap]
      · rw [if_neg h, if_neg (by tauto), Sym2.eq_swap]⟩

theorem map_route {V W : Type*} (f : V → W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b) := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem pairSwitch_embed {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Multiset (Sym2 V)) :
    (E.map (Sym2.map f)).map (pairSwitch (f u) (f v) (f w) (f z)) =
      (E.map (pairSwitch u v w z)).map (Sym2.map f) := by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def, hx, hy, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, pairSwitch, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]

abbrev flowerCore : Multiset (Sym2 (Fin 8)) :=
  route 0 [1,2,3] 0 + route 0 [4,5,6] 7

end OMA.AlspachSwitch
end

section
/- # Switching on a finite labelled part of a leave -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem incidence_embed (f : V ↪ W) (u v x : V) (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) (f x) (E.map (Sym2.map f)) = incidence u v x E := by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x := by
    simp [Outside]
  unfold incidence
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))

omit [DecidableEq V] in
theorem no_incidence_off_image (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have hm : x ∈ e.map f := he ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [incidence, count_eq_zero_of_notMem (no u), count_eq_zero_of_notMem (no v)]

theorem pairSwitch_eq {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = pairSwitch u v w z := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      pairSwitch, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind

theorem route_avoids_poles {u v a b : V} (xs : List V) (ha : Outside u v a)
    (hb : Outside u v b) (hx : ∀ t ∈ xs, Outside u v t) :
    (∀ x, incidence u v x (route a xs b) = 0) ∧
      ∀ S : Set V, (route a xs b).map (edgeSwap u v S) = route a xs b := by
  have one (i j : V) (hi : Outside u v i) (hj : Outside u v j) (x : V) :
      incidence u v x {s(i,j)} = 0 := by
    simp [incidence, Outside, count_singleton]
    unfold Outside at hi hj
    grind
  induction xs generalizing a with
  | nil =>
    exact ⟨one _ _ ha hb, fun S => by simp [route, (edgeSwap_rule u v S).fixed a b (Or.inl ⟨ha,hb⟩)]⟩
  | cons c cs ih =>
    have hc := hx c (by simp)
    obtain ⟨h₁, h₂⟩ := ih hc (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    refine ⟨fun x => ?_, fun S => ?_⟩
    · rw [route, ← singleton_add, incidence_add, one _ _ ha hc, h₁, zero_add]
    · rw [route, map_cons, (edgeSwap_rule u v S).fixed _ _ (Or.inl ⟨ha,hc⟩), h₂]

/-- Switch a finite core. The untouched remainder has no incidence at either
pole. Hence every possible partner lies in the embedded copy. -/
theorem embedded_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (full : covered P + (E.map (Sym2.map f) + D) = allEdges W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family W,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) = allEdges W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', hl, hf⟩ := switch_leave (fun e => hne (f.injective e)) P _ full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f := by
    by_contra off
    rw [incidence_add, clear, no_incidence_off_image f u v x off E] at hx
    omega
  obtain ⟨z, rfl⟩ := inside
  have hz := (h z).symm.trans hx
  have out (t : V) (ht : incidence u v t E = 1) : Outside (f u) (f v) (f t) := by
    have base : Outside u v t := by
      by_contra bad
      simp [incidence, bad] at ht
    exact ⟨fun e => base.1 (f.injective e), fun e => base.2 (f.injective e)⟩
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

end OMA.AlspachSwitch
end

section
/- # Equalising two cycle lengths or shifting a shared vertex -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

/-- The smaller cycle uses 2,0,3 and the larger uses 4,0,1,5.
The remaining two paths may have arbitrary length and may intersect. -/
private abbrev shiftCore : Multiset (Sym2 (Fin 6)) :=
  route 2 [0] 3 + route 4 [0,1] 5

theorem shift_or_equalise {n : ℕ} (f : Fin 6 ↪ Fin n) (A B : List (Fin n))
    (ndA : (f 2 :: f 0 :: f 3 :: A).Nodup) (fresh : f 1 ∉ A)
    (ndB : (f 4 :: f 0 :: f 1 :: f 5 :: B).Nodup)
    (P : Family (Fin n))
    (full : covered P + (shiftCore.map (Sym2.map f) +
      (route (f 3) A (f 2) + route (f 5) B (f 4))) = allEdges (Fin n)) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = (A.length+4) ::ₘ (B.length+3) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + ((route (2 : Fin 6) [1] 3 + route 4 [0,1] 5).map (Sym2.map f) +
        (route (f 3) A (f 2) + route (f 5) B (f 4))) = allEdges (Fin n)) := by
  have ha : f 0 ∉ A := fun h => (List.nodup_cons.mp (List.nodup_cons.mp ndA).2).1 (by simp [h])
  have hb : f 0 ∉ B := fun h => (List.nodup_cons.mp (List.nodup_cons.mp ndB).2).1 (by simp [h])
  have hb' : f 1 ∉ B := fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp ndB).2).2).1 (by simp [h])
  have ext (i : Fin 6) (h₁ : i ≠ 0) (h₂ : i ≠ 1) : Outside (f 0) (f 1) (f i) :=
    ⟨fun e => h₁ (f.injective e),fun e => h₂ (f.injective e)⟩
  obtain ⟨a₀,a₁⟩ := route_avoids_poles A (ext 3 (by decide) (by decide))
    (ext 2 (by decide) (by decide)) (fun t ht => ⟨fun e => ha (e ▸ ht),fun e => fresh (e ▸ ht)⟩)
  obtain ⟨b₀,b₁⟩ := route_avoids_poles B (ext 5 (by decide) (by decide))
    (ext 4 (by decide) (by decide)) (fun t ht => ⟨fun e => hb (e ▸ ht),fun e => hb' (e ▸ ht)⟩)
  obtain ⟨z,hz,hi,Q,lQ,hQ⟩ := embedded_switch f 0 1 2 (by decide) shiftCore (by decide) _
    (fun t => by rw [incidence_add,a₀,b₀,zero_add])
    (fun S => by rw [Multiset.map_add,a₁,b₁]) P full
  have partners : ∀ i : Fin 6, i ≠ 2 → incidence 0 1 i shiftCore = 1 → i=3 ∨ i=4 ∨ i=5 := by decide
  rcases partners z hz hi with h|h
  · subst z
    right
    exact ⟨Q,lQ,(show shiftCore.map (pairSwitch 0 1 2 3) = route 2 [1] 3 + route 4 [0,1] 5 by decide) ▸ hQ⟩
  · left
    obtain ⟨s,hs,he⟩ : ∃ s : Fin 6, (s=0 ∨ s=1) ∧ shiftCore.map (pairSwitch 0 1 2 z) =
        route 2 [1,0] 3 + route 4 [s] 5 := by
      rcases h with rfl|rfl
      · exact ⟨1,Or.inr rfl,by decide⟩
      · exact ⟨0,Or.inl rfl,by decide⟩
    have n₁ : (f 2 :: f 1 :: f 0 :: f 3 :: A).Nodup := by
      simp_all [List.nodup_cons]
    have n₂ : (f 4 :: f s :: f 5 :: B).Nodup := by
      rcases hs with rfl|rfl <;> simp_all [List.nodup_cons]
    obtain ⟨C,hC,eC⟩ := realize_polygon (f 2) (f 1 :: f 0 :: f 3 :: A) n₁ (by simp)
    obtain ⟨D,hD,eD⟩ := realize_polygon (f 4) (f s :: f 5 :: B) n₂ (by simp)
    refine ⟨C ::ₘ D ::ₘ Q,?_,?_⟩
    · rw [he,Multiset.map_add,map_route,map_route] at hQ
      simp only [covered,cons_bind] at hQ ⊢
      rw [eC,eD,show route (f 2) (f 1 :: f 0 :: f 3 :: A) (f 2) =
        route (f 2) [f 1,f 0] (f 3) + route (f 3) A (f 2) from route_split (f 2) (f 3) (f 2) [f 1,f 0] A,
        show route (f 4) (f s :: f 5 :: B) (f 4) =
        route (f 4) [f s] (f 5) + route (f 5) B (f 4) from route_split (f 4) (f 5) (f 4) [f s] B]
      simp only [List.map_cons,List.map_nil] at hQ
      convert hQ using 1
      ac_rfl
    · simp [hC,hD,lQ]

end OMA.AlspachSwitch
end

section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

/-- Slide a common vertex of the two polygons one position along the second
polygon, or equalise immediately. Only the new vertex must be private.
The neighbors from the two words need not be distinct from each other. -/
theorem adjacent_slide {n : ℕ} (p u q b v w : Fin n) (A B : List (Fin n))
    (ndA : (p :: u :: q :: A).Nodup) (ndB : (b :: u :: v :: w :: B).Nodup)
    (fresh : v ∉ p :: u :: q :: A) (P : Family (Fin n))
    (full : covered P + (route p (u :: q :: A) p + route b (u :: v :: w :: B) b) =
      allEdges (Fin n)) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧ C.map SimpleGraph.Cycle.length =
      (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + (route p (v :: q :: A) p + route b (u :: v :: w :: B) b) = allEdges (Fin n)) := by
  have ndB' : (b :: u :: w :: B).Nodup := by simp_all [List.nodup_cons]
  have direct (xs : List (Fin n)) (nd : (p :: xs).Nodup) (sz : xs.length = A.length + 3)
      (edges : route p xs p + route b (u :: w :: B) b =
        route p (u :: q :: A) p + route b (u :: v :: w :: B) b) :
      ∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧ C.map SimpleGraph.Cycle.length =
        (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map SimpleGraph.Cycle.length := by
    obtain ⟨C,lc,ec⟩ := realize_polygon p xs nd (by omega)
    obtain ⟨D,ld,ed⟩ := realize_polygon b (u :: w :: B) ndB' (by simp)
    refine ⟨C ::ₘ D ::ₘ P,?_,by simp [lc,ld,sz]⟩
    simp only [covered,cons_bind]
    rw [ec,ed]
    convert full using 1
    rw [←edges]
    ac_rfl
  by_cases wp : w = p
  · subst w
    left
    apply direct (v :: u :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [route,← singleton_add]
    rw [show s(p,v) = s(v,p) from Sym2.eq_swap,show s(v,u) = s(u,v) from Sym2.eq_swap,
      show s(p,u) = s(u,p) from Sym2.eq_swap]
    ac_rfl
  by_cases wq : w = q
  · subst w
    left
    apply direct (u :: v :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [route,← singleton_add]
    ac_rfl
  have separate (t) (ht : t = p ∨ t = q) : b ≠ t := by
    intro eq
    have bound := nodup_iff_count_le_one.mp (completeGraph (Fin n)).edgeFinset.nodup s(b,u)
    change (allEdges _).count s(b,u) ≤ 1 at bound
    rw [←full,count_add,count_add] at bound
    have h₁ : s(b,u) ∈ route p (u :: q :: A) p := by
      rcases ht with rfl|rfl <;> simp [eq,route,Sym2.eq_swap]
    have h₂ : s(b,u) ∈ route b (u :: v :: w :: B) b := by simp [route]
    have := count_pos.mpr h₁
    have := count_pos.mpr h₂
    omega
  have labels : [u,v,p,q,b,w].Nodup := by
    have := separate p (Or.inl rfl)
    have := separate q (Or.inr rfl)
    simp [List.nodup_cons] at *; grind
  let f : Fin 6 ↪ Fin n := ⟨[u,v,p,q,b,w].get,labels.injective_get⟩
  have form (t) : route p (t :: q :: A) p = route p [t] q + route q A p :=
    route_split p q p [t] A
  have formB : route b (u :: v :: w :: B) b = route b [u,v] w + route w B b :=
    route_split b w b [u,v] B
  rw [form,formB] at full
  have input : covered P + ((route (2 : Fin 6) [0] 3 + route 4 [0,1] 5).map (Sym2.map f) +
      (route (f 3) A (f 2) + route (f 5) B (f 4))) = allEdges (Fin n) := by
    rw [Multiset.map_add,map_route,map_route]
    change covered P + ((route p [u] q + route b [u,v] w) + (route q A p + route w B b)) = _
    convert full using 1; ac_rfl
  obtain done|⟨Q,lQ,hQ⟩ := shift_or_equalise f A B ndA (by simpa [f] using
    (show v ∉ A from fun h => fresh (by simp [h]))) ndB P input
  · exact Or.inl done
  · refine Or.inr ⟨Q,lQ,?_⟩
    rw [Multiset.map_add,map_route,map_route] at hQ
    change covered Q + ((route p [v] q + route b [u,v] w) + (route q A p + route w B b)) = _ at hQ
    rw [form,formB]
    convert hQ using 1; ac_rfl

end OMA.AlspachSwitch
end

section
/- # Sliding a shared vertex in an actual decomposition -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

private theorem split_ends {V : Type*} (L : List V) (h : 2 ≤ L.length) :
    ∃ q M p, L = q :: (M ++ [p]) := by
  obtain ⟨q,W,rfl⟩ := List.exists_cons_of_ne_nil (show L ≠ [] by rintro rfl; simp at h)
  obtain ⟨p,M,e⟩ := List.exists_cons_of_ne_nil (show W.reverse ≠ [] by simp; rintro rfl; simp at h)
  exact ⟨q,M.reverse,p,by simpa using congrArg (fun w => q :: w.reverse) e⟩

private theorem rotate_word {V} (u p : V) (L : List V) :
    route u (L ++ [p]) u = route p (u :: L) p := by
  rw [route_split u p u L [],route,route,←singleton_add,add_comm]

private theorem touches {V} (x y u v : V) (L : List V) (he : s(u,v) ∈ route x L y) :
    u ∈ x :: (L ++ [y]) := by
  induction L generalizing x with
  | nil => simp [route] at he ⊢; grind
  | cons t L ih =>
    rcases Multiset.mem_cons.mp he with h|h
    · simp at h ⊢; grind
    · exact List.mem_cons_of_mem _ (ih _ h)

private theorem orient_at {n} (C : Cycle (completeGraph (Fin n))) (u v : Fin n)
    (he : s(u,v) ∈ C.edges) :
    ∃ q M, (u :: v :: (M ++ [q])).Nodup ∧
      (C.edges : Multiset (Sym2 (Fin n))) = route u (v :: (M ++ [q])) u ∧
      C.length = M.length + 3 := by
  obtain ⟨L,nd,sz,len,edges,_⟩ := read_polygon C u (C.walk.fst_mem_support_of_mem_edges he)
  obtain ⟨i,M,j,rfl⟩ := split_ends L sz
  have mem : s(u,v) ∈ route u (i :: (M ++ [j])) u := edges ▸ he
  rw [route,route_split i j u M []] at mem
  have ne : u ≠ i ∧ u ≠ j ∧ u ∉ M := by simp [List.nodup_cons] at nd; grind
  have choose : v = i ∨ v = j := by
    rcases Multiset.mem_cons.mp mem with eq|h
    · simp at eq; grind
    · rcases mem_add.mp h with h|h
      · have := touches _ _ _ _ _ h
        simp_all
      · simp [route] at h; grind
  rcases choose with rfl|rfl
  · exact ⟨j,M,nd,edges,by simp at len; omega⟩
  · refine ⟨i,M.reverse,?_,?_,by simp at len ⊢; omega⟩
    · simp [List.nodup_cons,List.nodup_append] at nd ⊢; grind
    · rw [edges]
      simpa [List.reverse_cons,List.append_assoc] using (route_reverse u u (i :: (M ++ [v]))).symm
      
/-- If `uv` is an edge of the larger cycle, `u` is shared, and `v` is
private, either the requested unit transfer succeeds or the smaller cycle's
edges are relabeled by swapping `u` and `v`. The larger cycle stays fixed. -/
theorem cycle_adjacent_slide {n} (P : Family (Fin n)) (A B : Cycle (completeGraph (Fin n)))
    (full : covered (A ::ₘ B ::ₘ P) = allEdges (Fin n)) (u v : Fin n)
    (hu : u ∈ A.walk.support) (hv : v ∉ A.walk.support)
    (edge : s(u,v) ∈ B.edges) (lb : 4 ≤ B.length) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = (A.length+1) ::ₘ (B.length-1) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + ((A.edges : Multiset (Sym2 (Fin n))).map (Sym2.map (Equiv.swap u v)) +
        (B.edges : Multiset (Sym2 (Fin n)))) = allEdges (Fin n)) := by
  obtain ⟨L,nd,sz,len,edges,hits⟩ := read_polygon A u hu
  obtain ⟨q,M,p,rfl⟩ := split_ends L sz
  obtain ⟨b,W,nb,eb,lenB⟩ := orient_at B u v edge
  obtain ⟨w,N,rfl⟩ := List.exists_cons_of_ne_nil (show W ≠ [] by rintro rfl; simp at lenB; omega)
  have ea : (A.edges : Multiset _) = route p (u :: q :: M) p := by
    rw [edges]; exact rotate_word u p (q :: M)
  have eb' : (B.edges : Multiset _) = route b (u :: v :: w :: N) b := by
    rw [eb]; exact rotate_word u b (v :: w :: N)
  have nda : (p :: u :: q :: M).Nodup := (List.perm_append_singleton p (u :: q :: M)).nodup_iff.mp nd
  have ndb : (b :: u :: v :: w :: N).Nodup := (List.perm_append_singleton b (u :: v :: w :: N)).nodup_iff.mp nb
  have fresh : v ∉ p :: u :: q :: M := by
    have h := mt (hits v).1 hv
    simp at h ⊢; grind
  have row : covered P + (route p (u :: q :: M) p + route b (u :: v :: w :: N) b) = allEdges (Fin n) := by
    simp only [covered,cons_bind] at full
    rw [ea,eb'] at full
    unfold covered
    convert full using 1
    ac_rfl
  obtain ⟨C,l,c⟩|⟨Q,lQ,hQ⟩ := adjacent_slide p u q b v w M N nda ndb fresh P row
  · left
    refine ⟨C,l,?_⟩
    have la : A.length+1 = M.length+4 := by simp at len; omega
    have lb' : B.length-1 = N.length+3 := by simp at lenB; omega
    simpa [la,lb'] using c
  · right
    refine ⟨Q,lQ,?_⟩
    have fix (t : Fin n) (h : t ∈ p :: q :: M) : Equiv.swap u v t = t := by
      apply Equiv.swap_apply_of_ne_of_ne <;> simp [List.nodup_cons] at nda fresh h <;> grind
    have mapM : M.map (Equiv.swap u v) = M := by
      conv_rhs => rw [←List.map_id M]
      exact List.map_congr_left (fun t h => fix t (by simp [h]))
    rw [ea,eb',map_route]
    simpa [fix p (by simp),fix q (by simp),mapM] using hQ

end OMA.AlspachSwitch
end

section
namespace OMA.AlspachTransfer

open SimpleGraph AlspachConjecture Multiset

abbrev Realizes (n : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m

abbrev KCycle (n : ℕ) := Cycle (completeGraph (Fin n))

def vertices {n : ℕ} (c : KCycle n) : Finset (Fin n) :=
  c.walk.support.tail.toFinset

@[simp] theorem card_vertices {n : ℕ} (c : KCycle n) : (vertices c).card = c.length := by
  rw [vertices, List.toFinset_card_of_nodup c.isCycle.support_nodup,
    List.length_tail, c.walk.length_support, Nat.add_sub_cancel]
  rfl

abbrev Decomposes {n : ℕ} := IsCycleDecomposition (completeGraph (Fin n))

end OMA.AlspachTransfer
end

section
/- # Removing cycles, switching the leave, and restoring a decomposition -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph AlspachConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem decomposes_iff_covered (P : Family V) :
    IsCycleDecomposition (completeGraph V) P ↔ covered P = allEdges V := by
  classical
  have cnt (e : Sym2 V) (Q : Family V) :
      (covered Q).count e = (Q.filter fun c => e ∈ c.edges).card := by
    induction Q using Multiset.induction_on with
    | empty => simp [covered]
    | cons C Q ih =>
      rw [show covered (C ::ₘ Q) = (C.edges : Multiset (Sym2 V)) + covered Q by simp [covered]]
      rw [count_add, ih]
      by_cases h : e ∈ C.edges
      · have nd : (C.edges : Multiset (Sym2 V)).Nodup := C.isCycle.isTrail.edges_nodup
        rw [nodup_iff_count_eq_one.mp nd e h]
        simp [h, Nat.add_comm]
      · simp [h]
  constructor
  · intro hd
    apply Multiset.ext.mpr
    intro e
    by_cases he : e ∈ (completeGraph V).edgeFinset
    · rw [cnt, hd e he]
      exact (nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup e he).symm
    · have hnone (c : Cycle (completeGraph V)) : e ∉ c.edges :=
        fun h => he (mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet h))
      rw [count_eq_zero_of_notMem (show e ∉ allEdges V from he), cnt]
      simp [hnone]
  · intro eq e he
    rw [← cnt, eq]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup e he

end OMA.AlspachSwitch
end

section
/- # Keeping a labeled smaller cycle after an adjacent slide -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset AlspachConjecture OMA.AlspachTransfer

def relabelCycle {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) : KCycle n :=
  let f := (Iso.completeGraph e).toHom
  ⟨e C.base, C.walk.map f, C.isCycle.map (f := f) e.injective⟩

theorem relabelCycle_edges {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) :
    (relabelCycle e C).edges = C.edges.map (Sym2.map e) := by
  apply Walk.edges_map

theorem relabelCycle_support {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) :
    (relabelCycle e C).walk.support = C.walk.support.map e := by
  apply Walk.support_map

theorem relabelCycle_length {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) :
    (relabelCycle e C).length = C.length := by
  apply Walk.length_map

theorem slide_decomposition {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (u v : Fin n)
    (hu : u ∈ A.walk.support) (hv : v ∉ A.walk.support)
    (edge : s(u,v) ∈ B.edges) (lb : 4 ≤ B.length) :
    Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
    ∃ Q : Family (Fin n), lengths Q = lengths P ∧
      Decomposes (relabelCycle (Equiv.swap u v) A ::ₘ B ::ₘ Q) := by
  obtain ⟨C,full,h⟩ | ⟨Q,h,full⟩ := cycle_adjacent_slide P A B
    ((decomposes_iff_covered _).mp hd) u v hu hv edge lb
  · exact Or.inl ⟨C,(decomposes_iff_covered _).mpr full,h⟩
  · refine Or.inr ⟨Q,h,(decomposes_iff_covered _).mpr ?_⟩
    rw [←full]
    simp only [covered,cons_bind,relabelCycle_edges,← Multiset.map_coe]
    ac_rfl

end OMA.AlspachSwitch
end

section
/- # Cutting a cycle into arcs between marked vertices -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset OMA.AlspachTransfer

variable {V : Type*}

def blockWord (B : List (V × List V)) := B.flatMap (fun p => p.1 :: p.2)

private theorem split_blocks [DecidableEq V] (J : Finset V) (xs : List V) :
    ∃ (L : List V) (B : List (V × List V)), xs = L ++ blockWord B ∧
      (∀ x ∈ L, x ∉ J) ∧ ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨L,B,rfl,priv,rest⟩ := ih
    by_cases hx : x ∈ J
    · exact ⟨[],(x,L)::B,rfl,by simp,by simpa using And.intro (And.intro hx priv) rest⟩
    · exact ⟨x::L,B,rfl,by simpa using And.intro hx priv,rest⟩

private theorem block_heads {B : List (V × List V)} (nd : (blockWord B).Nodup) :
    (B.map Prod.fst).Nodup := by
  induction B with
  | nil => simp
  | cons p B ih =>
    simp only [blockWord,List.flatMap_cons,List.cons_append,List.nodup_cons,
      List.nodup_append,List.mem_append,not_or] at nd
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists]
    refine ⟨?_,ih nd.2.2.1⟩
    rintro t ⟨ht,eq⟩
    exact nd.1.2 (List.mem_flatMap.mpr ⟨t,ht,by simp [eq]⟩)

private theorem block_private_sublist (B : List (V × List V)) :
    (B.flatMap Prod.snd).Sublist (blockWord B) := by
  induction B with
  | nil => exact .slnil
  | cons p B ih =>
    exact List.Sublist.cons _ (ih.append_left p.2)

private theorem block_size (B : List (V × List V)) :
    (blockWord B).length = B.length + (B.map (fun p => p.2.length)).sum := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    simp only [blockWord,List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,
      List.sum_cons] at *
    omega

private theorem block_head_mem [DecidableEq V] (J : Finset V) (B : List (V × List V))
    (valid : ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J) (x : V) :
    x ∈ B.map Prod.fst ↔ x ∈ blockWord B ∧ x ∈ J := by
  simp only [List.mem_map,blockWord,List.mem_flatMap,List.mem_cons]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨⟨p,h,Or.inl rfl⟩,(valid p h).1⟩
  · rintro ⟨⟨p,h,eq|mem⟩,hx⟩
    · exact ⟨p,h,eq.symm⟩
    · exact False.elim ((valid p h).2 _ mem hx)

private theorem vertex_support {n} (C : KCycle n) (x : Fin n) :
    x ∈ vertices C ↔ x ∈ C.walk.support := by
  simp only [vertices,List.mem_toFinset]
  constructor
  · exact List.mem_of_mem_tail
  · intro h
    rw [← C.walk.cons_tail_support,List.mem_cons] at h
    rcases h with rfl|h
    · rw [← C.walk.support_tail_of_not_nil C.isCycle.not_nil]
      exact C.walk.tail.end_mem_support
    · exact h

structure CycleBlocks {n : ℕ} (C : KCycle n) (J : Finset (Fin n)) where
  first : Fin n
  interior : List (Fin n)
  rest : List (Fin n × List (Fin n))
  first_mem : first ∈ J
  valid : ∀ p ∈ (first,interior) :: rest, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J
  simple : (first :: (interior ++ blockWord rest)).Nodup
  support_eq : ∀ x, x ∈ first :: (interior ++ blockWord rest) ↔ x ∈ vertices C
  edges_eq : (C.edges : Multiset _) = route first (interior ++ blockWord rest) first
  length_eq : C.length = (interior ++ blockWord rest).length + 1

theorem extract_cycle_blocks {n} (C : KCycle n) {J : Finset (Fin n)} (sub : J ⊆ vertices C)
    {x} (hx : x ∈ J) : ∃ D : CycleBlocks C J, D.first = x := by
  obtain ⟨xs,nd,_,len,edges,hits⟩ := read_polygon C x ((vertex_support C x).mp (sub hx))
  obtain ⟨L,B,rfl,priv,valid⟩ := split_blocks J xs
  exact ⟨⟨x,L,B,hx,by simpa using And.intro (And.intro hx priv) valid,nd,
    fun v => (hits v).trans (vertex_support C v).symm,edges,len⟩,rfl⟩

private theorem route_block_sum (p : V × List V) (B : List (V × List V)) (z : V) :
    route p.1 (p.2 ++ blockWord B) z = ∑ i : Fin (p::B).length,
      route ((p::B).get i).1 ((p::B).get i).2 (((p::B)[i.val+1]?).elim z Prod.fst) := by
  induction B generalizing p with
  | nil => simp [blockWord]
  | cons q B ih =>
    conv_rhs => change ∑ i : Fin ((q :: B).length+1), _
    rw [Fin.sum_univ_succ]
    change route p.1 (p.2 ++ q.1 :: (q.2 ++ blockWord B)) z = _
    rw [route_split,ih q]
    rfl

namespace CycleBlocks

variable {n} {C : KCycle n} {J : Finset (Fin n)} (D : CycleBlocks C J)

def blocks := (D.first,D.interior) :: D.rest

def privateWord := D.blocks.flatMap Prod.snd

theorem private_nodup : D.privateWord.Nodup :=
  D.simple.sublist (block_private_sublist D.blocks)

theorem private_vertex (x) (hx : x ∈ D.privateWord) : x ∈ vertices C ∧ x ∉ J := by
  obtain ⟨p,hp,hx'⟩ := List.mem_flatMap.mp hx
  exact ⟨(D.support_eq x).mp ((block_private_sublist D.blocks).subset hx),
    (D.valid p hp).2 x hx'⟩

theorem edges_by_block : (C.edges : Multiset _) = ∑ i : Fin D.blocks.length,
    route (D.blocks.get i).1 (D.blocks.get i).2
      ((D.blocks[i.val+1]?).elim D.first Prod.fst) :=
  D.edges_eq.trans (route_block_sum (D.first,D.interior) D.rest D.first)

theorem heads_eq (sub : J ⊆ vertices C) : (D.blocks.map Prod.fst).toFinset = J := by
  ext x
  rw [List.mem_toFinset,block_head_mem J D.blocks D.valid]
  change (x ∈ D.first :: (D.interior ++ blockWord D.rest) ∧ _) ↔ _
  rw [D.support_eq]
  exact ⟨And.right,fun h => ⟨sub h,h⟩⟩

theorem block_count (sub : J ⊆ vertices C) : D.blocks.length = J.card := by
  have sz := congrArg Finset.card (D.heads_eq sub)
  simpa only [List.toFinset_card_of_nodup (block_heads (B := D.blocks) D.simple),List.length_map] using sz

def bins : Multiset (Fin D.blocks.length) :=
  Finset.univ.val.bind (fun i => replicate (D.blocks.get i).2.length i)

theorem length_bins : C.length = D.blocks.length + D.bins.card := by
  have size := block_size D.blocks
  have eval : D.bins.card = (D.blocks.map (fun p => p.2.length)).sum := by
    simp only [bins,card_bind,Function.comp_def,card_replicate]
    change ∑ i : Fin D.blocks.length, (D.blocks.get i).2.length = _
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp)
  rw [eval,←size]
  simpa [blocks,blockWord] using D.length_eq

noncomputable def order (sub : J ⊆ vertices C) : Fin D.blocks.length ≃ J := by
  let f : Fin D.blocks.length → J := fun i =>
    ⟨(D.blocks.get i).1,(D.valid _ (D.blocks.get_mem i)).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have nd := (block_heads (B := D.blocks) D.simple).injective_get
    have eq := congrArg Subtype.val h
    have H := nd (a₁ := i.cast ((List.length_map Prod.fst).symm)) (a₂ := j.cast ((List.length_map Prod.fst).symm))
    have eq' := H (by simpa [List.get_eq_getElem] using (show (D.blocks.get i).1 = (D.blocks.get j).1 from eq))
    exact Fin.ext (congrArg (fun t : Fin (D.blocks.map Prod.fst).length => t.val) eq')
  · intro x
    obtain ⟨x,h⟩ := x
    rw [← D.heads_eq sub,List.mem_toFinset,List.mem_map] at h
    obtain ⟨p,h,e⟩ := h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨i,Subtype.ext e⟩

end CycleBlocks

theorem both_private_nodup {n} {A B : KCycle n}
    (D : CycleBlocks A (vertices A ∩ vertices B))
    (E : CycleBlocks B (vertices A ∩ vertices B)) :
    (D.privateWord ++ E.privateWord).Nodup := by
  rw [List.nodup_append]
  refine ⟨D.private_nodup,E.private_nodup,?_⟩
  rintro x hx y hy rfl
  have h := D.private_vertex x hx
  exact h.2 (Finset.mem_inter.mpr ⟨h.1,(E.private_vertex x hy).1⟩)

/-- The two orders use the same labels for the shared vertices. Each bin occurs
once for each private vertex between its head and the next shared vertex. -/
theorem extract_two_orders {n} (A B : KCycle n)
    (hit : 2 ≤ (vertices A ∩ vertices B).card) (gap : A.length + 2 ≤ B.length) :
    let J := vertices A ∩ vertices B
    ∃ (s : ℕ) (_ : Nonempty (Fin s)) (D : CycleBlocks A J) (E : CycleBlocks B J)
      (d : D.blocks.length = s+1) (e : E.blocks.length = s+1)
      (label : Option (Fin s) ≃ J)
      (ao bo : Fin (s+1) ≃ Option (Fin s)),
      (∀ i, (label (ao (Fin.cast d i))).val = (D.blocks.get i).1) ∧
      (∀ i, (label (bo (Fin.cast e i))).val = (E.blocks.get i).1) ∧
      (D.bins.map (Fin.cast d)).card + 2 ≤ (E.bins.map (Fin.cast e)).card := by
  classical
  let J := vertices A ∩ vertices B
  change 2 ≤ J.card at hit
  let s := J.card - 1
  have size : J.card = s+1 := by dsimp [s]; omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  obtain ⟨D,_⟩ := extract_cycle_blocks A (J := J) Finset.inter_subset_left hx
  obtain ⟨E,_⟩ := extract_cycle_blocks B (J := J) Finset.inter_subset_right hx
  have d := (D.block_count Finset.inter_subset_left).trans size
  have e := (E.block_count Finset.inter_subset_right).trans size
  let tag : J ≃ Option (Fin s) := (Fintype.equivFinOfCardEq (by simpa using size)).trans (finSuccEquiv s)
  let ao := ((finCongr d.symm).trans (D.order Finset.inter_subset_left)).trans tag
  let bo := ((finCongr e.symm).trans (E.order Finset.inter_subset_right)).trans tag
  refine ⟨s,⟨⟨0,by omega⟩⟩,D,E,d,e,tag.symm,ao,bo,?_,?_,?_⟩
  · intro i; simp [ao,CycleBlocks.order]
  · intro i; simp [bo,CycleBlocks.order]
  · simp only [card_map]
    have := D.length_bins
    have := E.length_bins
    omega

end OMA.AlspachSwitch
end

section
/- # Sliding the boundary between consecutive private-vertex lists -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset OMA.AlspachTransfer AlspachConjecture

variable {V : Type*}

private theorem head_in_word {v : V} {S : List (V × List V)} (h : v ∈ S.map Prod.fst) :
    v ∈ blockWord S := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩

private theorem cut_labels {S : List (V × List V)} {X Y : List (V × List V)}
    {p u v : V} {L M : List V} (old : S = X ++ (p,L) :: (u,v::M) :: Y)
    (nd : (blockWord S).Nodup) [DecidableEq V] :
    ((X ++ (p,L++[u]) :: (v,M) :: Y).map Prod.fst) =
      (S.map Prod.fst).map (Equiv.swap u v) := by
  subst S
  simp only [blockWord,List.flatMap_append,List.flatMap_cons,List.cons_append,
    List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_append] at nd
  have fixX (x) (hx : x ∈ X.map Prod.fst) : Equiv.swap u v x = x := by
    have h := head_in_word hx
    change x ∈ X.flatMap _ at h
    apply Equiv.swap_apply_of_ne_of_ne <;> grind
  have fixY (x) (hx : x ∈ Y.map Prod.fst) : Equiv.swap u v x = x := by
    have h := head_in_word hx
    change x ∈ Y.flatMap _ at h
    apply Equiv.swap_apply_of_ne_of_ne <;> grind
  have same {xs : List V} (h : ∀ x ∈ xs, Equiv.swap u v x = x) :
      xs.map (Equiv.swap u v) = xs := by
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left h
  have hp : Equiv.swap u v p = p := by apply Equiv.swap_apply_of_ne_of_ne <;> grind
  simp only [List.map_append,List.map_cons,Equiv.swap_apply_left,
    same fixX,same fixY,hp]

private theorem adjacent_in_blocks {V : Type*} (x y z : V) (X Y : List V) :
    s(x,y) ∈ route z (X ++ x :: y :: Y) z := by
  rw [route_split z x z X (y::Y)]
  simp [route]

/-- Both lists of blocks describe the same large cycle. The changed boundary
is its edge from u to v. In the second outcome the packing contains the
smaller cycle relabeled by precisely the permutation of the shared heads. -/
theorem slide_at_cut {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (lb : 4 ≤ B.length)
    {J : Finset (Fin n)} (D : CycleBlocks B J)
    (X Y : List (Fin n × List (Fin n))) (p u v : Fin n) (L M : List (Fin n))
    (row : D.blocks = X ++ (p,L) :: (u,v::M) :: Y)
    (shared : u ∈ A.walk.support) (privateV : v ∉ A.walk.support) :
    let newBlocks := X ++ (p,L++[u]) :: (v,M) :: Y
    blockWord newBlocks = blockWord D.blocks ∧
    newBlocks.map Prod.fst = (D.blocks.map Prod.fst).map (Equiv.swap u v) ∧
    (Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Family (Fin n), lengths Q = lengths P ∧
        Decomposes (relabelCycle (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro newBlocks
  refine ⟨?_,cut_labels row D.simple,?_⟩
  · simp [newBlocks,row,blockWord,List.append_assoc]
  apply slide_decomposition P A B hd u v shared privateV _ lb
  have eqw := congrArg blockWord row
  let pre := blockWord X ++ p :: L
  let post := M ++ blockWord Y
  have split : D.first :: (D.interior ++ blockWord D.rest) = pre ++ u :: v :: post := by
    simpa [pre,post,CycleBlocks.blocks,blockWord,List.append_assoc] using eqw
  obtain ⟨q,W,eq⟩ := List.exists_cons_of_ne_nil (show pre ≠ [] by simp [pre])
  rw [eq] at split
  have tail := (List.cons.inj split).2
  change s(u,v) ∈ (B.edges : Multiset (Sym2 (Fin n)))
  rw [D.edges_eq,tail]
  exact adjacent_in_blocks u v D.first W post

/-- The inverse boundary move moves the last interior vertex of the left
block into the shared position and places its former head in the right block. -/
theorem slide_before_cut {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (lb : 4 ≤ B.length)
    {J : Finset (Fin n)} (D : CycleBlocks B J)
    (X Y : List (Fin n × List (Fin n))) (p u v : Fin n) (L M : List (Fin n))
    (row : D.blocks = X ++ (p,L++[v]) :: (u,M) :: Y)
    (shared : u ∈ A.walk.support) (privateV : v ∉ A.walk.support) :
    let newBlocks := X ++ (p,L) :: (v,u::M) :: Y
    blockWord newBlocks = blockWord D.blocks ∧
    newBlocks.map Prod.fst = (D.blocks.map Prod.fst).map (Equiv.swap u v) ∧
    (Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Family (Fin n), lengths Q = lengths P ∧
        Decomposes (relabelCycle (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro newBlocks
  have sameWord : blockWord newBlocks = blockWord D.blocks := by
    simp [newBlocks,row,blockWord,List.append_assoc]
  refine ⟨sameWord,?_,?_⟩
  · have eq := cut_labels (S := newBlocks) (X := X) (Y := Y) (p := p) (u := v) (v := u)
      (L := L) (M := M) rfl (sameWord ▸ D.simple)
    rw [←row,Equiv.swap_comm v u] at eq
    rw [eq,List.map_map]
    simp
  apply slide_decomposition P A B hd u v shared privateV _ lb
  let pre := blockWord X ++ p :: L
  let post := M ++ blockWord Y
  have split : D.first :: (D.interior ++ blockWord D.rest) = pre ++ v :: u :: post := by
    simpa [newBlocks,pre,post,CycleBlocks.blocks,blockWord,List.append_assoc] using sameWord.symm
  obtain ⟨q,W,eq⟩ := List.exists_cons_of_ne_nil (show pre ≠ [] by simp [pre])
  rw [eq] at split
  change s(u,v) ∈ (B.edges : Multiset (Sym2 (Fin n)))
  rw [D.edges_eq,(List.cons.inj split).2,Sym2.eq_swap]
  exact adjacent_in_blocks v u D.first W post

end OMA.AlspachSwitch
end

section
/- # Recovering marked cycles from their words after moving a boundary -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph OMA.AlspachTransfer

variable {V : Type*}

private theorem block_perm (S : List (V × List V)) :
    (blockWord S).Perm (S.map Prod.fst ++ S.flatMap Prod.snd) := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    simp only [blockWord,List.flatMap_cons,List.cons_append,List.map_cons] at ih ⊢
    apply List.Perm.cons
    exact (ih.append_left p.2).trans (by
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _)

theorem reblock_cycle {n} {C : KCycle n} {J J' : Finset (Fin n)} (D : CycleBlocks C J)
    (S : List (Fin n × List (Fin n))) (word : blockWord S = blockWord D.blocks)
    (heads : (S.map Prod.fst).toFinset = J') :
    ∃ E : CycleBlocks C J', E.blocks = S := by
  have simple : (blockWord S).Nodup := word ▸ D.simple
  have both := List.nodup_append.mp ((block_perm S).nodup_iff.mp simple)
  have valid (p) (hp : p ∈ S) : p.1 ∈ J' ∧ ∀ x ∈ p.2, x ∉ J' := by
    constructor
    · rw [←heads]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
    · intro x hx h
      rw [←heads,List.mem_toFinset] at h
      exact both.2.2 x h x (List.mem_flatMap.mpr ⟨p,hp,hx⟩) rfl
  cases S with
  | nil => change [] = D.first :: _ at word; cases word
  | cons p S =>
    have eq : p.1 :: (p.2 ++ blockWord S) = D.first :: (D.interior ++ blockWord D.rest) := word
    obtain ⟨first,tail⟩ := List.cons.inj eq
    refine ⟨⟨p.1,p.2,S,(valid _ (List.mem_cons_self ..)).1,valid,simple,?_,?_,?_⟩,?_⟩
    · intro x; rw [eq]; exact D.support_eq x
    · rw [first,tail]; exact D.edges_eq
    · rw [tail]; exact D.length_eq
    · cases p; rfl

def relabelBlock {V W : Type*} (f : V → W) (p : V × List V) := (f p.1,p.2.map f)

private theorem blockWord_relabel {V W : Type*} (f : V → W) (S : List (V × List V)) :
    blockWord (S.map (relabelBlock f)) = (blockWord S).map f := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    simp only [blockWord,List.map_cons,List.flatMap_cons,List.map_append,List.map_cons,
      List.cons_append,relabelBlock] at ih ⊢
    rw [ih]

theorem relabel_cycle_blocks {n} {C : KCycle n} {J : Finset (Fin n)} (D : CycleBlocks C J)
    (e : Equiv.Perm (Fin n)) :
    ∃ E : CycleBlocks (relabelCycle e C) (J.map e.toEmbedding),
      E.blocks = D.blocks.map (relabelBlock e) := by
  let R := D.rest.map (relabelBlock e)
  have tail : D.interior.map e ++ blockWord R = (D.interior ++ blockWord D.rest).map e := by
    rw [List.map_append,←blockWord_relabel]
  have verts (x : Fin n) :
      x ∈ vertices (relabelCycle e C) ↔ e.symm x ∈ vertices C := by
    change x ∈ (relabelCycle e C).walk.support.tail.toFinset ↔ _
    rw [relabelCycle_support,←List.map_tail]
    simp only [vertices,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro h; exact ⟨e.symm x,h,e.apply_symm_apply x⟩
  have valid (p) (hp : p ∈ D.blocks.map (relabelBlock e)) :
      p.1 ∈ J.map e.toEmbedding ∧ ∀ x ∈ p.2, x ∉ J.map e.toEmbedding := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h := D.valid q hq
    refine ⟨Finset.mem_map.mpr ⟨_,h.1,rfl⟩,?_⟩
    intro x hx hJ
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hJ
    exact (h.2 y hy) (e.injective he ▸ hw)
  refine ⟨⟨e D.first,D.interior.map e,R,Finset.mem_map.mpr ⟨_,D.first_mem,rfl⟩,valid,?_,?_,?_,?_⟩,rfl⟩
  · rw [tail]; exact D.simple.map e.injective
  · intro x; rw [tail,verts,←D.support_eq]
    change x ∈ (D.first :: (D.interior ++ blockWord D.rest)).map e ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro h; exact ⟨_,h,e.apply_symm_apply x⟩
  · rw [relabelCycle_edges,←Multiset.map_coe,D.edges_eq,map_route,tail]
  · rw [relabelCycle_length,tail,List.length_map,D.length_eq]

end OMA.AlspachSwitch
end

section
/- # Tracking private vertices by the position of their arc -/

namespace OMA.AlspachSwitch
open Multiset
variable {V : Type*}

def numberedBins : ℕ → List (V × List V) → Multiset ℕ
  | _, [] => 0
  | k, p :: S => replicate p.2.length k + numberedBins (k+1) S

theorem numbered_append (k : ℕ) (X Y : List (V × List V)) :
    numberedBins k (X ++ Y) = numberedBins k X + numberedBins (k+X.length) Y := by
  induction X generalizing k with
  | nil => simp [numberedBins]
  | cons p X ih => simp [numberedBins,ih,add_assoc,add_comm 1]

theorem numbered_move (k : ℕ) (X Y : List (V × List V)) (p u v : V) (L M : List V) :
    let old := X ++ (p,L) :: (u,v::M) :: Y
    let new := X ++ (p,L++[u]) :: (v,M) :: Y
    (k+X.length) ::ₘ numberedBins k old = (k+X.length+1) ::ₘ numberedBins k new := by
  intro old new
  simp [old,new,numbered_append,numberedBins,replicate_succ,←singleton_add,
    add_comm,add_assoc,add_left_comm]

theorem numbered_count (k : ℕ) (S : List (V × List V)) (i : ℕ) (hi : i < S.length) :
    (numberedBins k S).count (k+i) = S[i].2.length := by
  have below (j m : ℕ) (h : j < m) (R : List (V × List V)) :
      (numberedBins m R).count j = 0 := by
    induction R generalizing m with
    | nil => simp [numberedBins]
    | cons p R ih => simp [numberedBins,count_replicate,show m ≠ j by omega,ih (m+1) (by omega)]
  induction S generalizing k i with
  | nil => simp at hi
  | cons p S ih =>
    cases i with
    | zero => simp [numberedBins,below k (k+1) (by omega)]
    | succ i =>
      have lt : i < S.length := by simpa using hi
      have ne : k ≠ k+1+i := by omega
      simpa [numberedBins,count_replicate,ne,show k+(i+1) = k+1+i by omega] using
        (show (numberedBins (k+1) S).count (k+1+i) = S[i].2.length from ih (k+1) i lt)

theorem numbered_relabel {W : Type*} (f : V → W) (k : ℕ) (S : List (V × List V)) :
    numberedBins k (S.map (fun p => (f p.1,p.2.map f))) = numberedBins k S := by
  induction S generalizing k with
  | nil => rfl
  | cons p S ih => simp [numberedBins,ih]

end OMA.AlspachSwitch
end

section
/- # The packing invariant for redistribution on consecutive arcs -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset AlspachConjecture OMA.AlspachTransfer

structure Placement {n : ℕ} (H K : List (Fin n)) (a b : ℕ) (r red blue : Multiset ℕ) where
  small : KCycle n
  large : KCycle n
  packing : Family (Fin n)
  full : Decomposes (small ::ₘ large ::ₘ packing)
  lenSmall : small.length = a
  lenLarge : large.length = b
  lenPacking : lengths packing = r
  D : CycleBlocks small (vertices small ∩ vertices large)
  E : CycleBlocks large (vertices small ∩ vertices large)
  labels : Equiv.Perm (Fin n)
  smallHeads : D.blocks.map Prod.fst = H.map labels
  largeHeads : E.blocks.map Prod.fst = K.map labels
  smallBins : numberedBins 0 D.blocks = red
  largeBins : numberedBins 0 E.blocks = blue

private theorem support_set {n} (A : KCycle n) (v : Fin n) :
    v ∈ vertices A ↔ v ∈ A.walk.support := by
  simp only [vertices,List.mem_toFinset]
  constructor
  · exact List.mem_of_mem_tail
  · intro h
    rw [← A.walk.cons_tail_support,List.mem_cons] at h
    rcases h with rfl|h
    · rw [← A.walk.support_tail_of_not_nil A.isCycle.not_nil]
      exact A.walk.tail.end_mem_support
    · exact h

private theorem transport_blocks {n} {A : KCycle n} {J J' : Finset (Fin n)}
    (h : J = J') (D : CycleBlocks A J) : (h ▸ D : CycleBlocks A J').blocks = D.blocks := by
  subst J'; rfl

private theorem swapped_inter {n} (A B : KCycle n) (u v : Fin n)
    (ub : u ∈ vertices B) (vb : v ∈ vertices B) :
    (vertices A ∩ vertices B).map (Equiv.swap u v).toEmbedding =
      vertices (relabelCycle (Equiv.swap u v) A) ∩ vertices B := by
  let e := Equiv.swap u v
  have stable (x) : e x ∈ vertices B ↔ x ∈ vertices B := by
    by_cases h : x = u
    · subst x; simp [e,ub,vb]
    by_cases h' : x = v
    · subst x; simp [e,ub,vb]
    simp [e,Equiv.swap_apply_of_ne_of_ne h h']
  ext x
  simp only [Finset.mem_map,Finset.mem_inter,Equiv.coe_toEmbedding]
  rw [support_set (relabelCycle _ A),relabelCycle_support,List.mem_map]
  constructor
  · rintro ⟨x,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨x,(support_set A x).mp ha,rfl⟩,(stable x).mpr hb⟩
  · rintro ⟨⟨x,ha,rfl⟩,hb⟩
    exact ⟨x,⟨(support_set A x).mpr ha,(stable x).mp hb⟩,rfl⟩

namespace Placement

variable {n a b} {H K : List (Fin n)} {r red blue : Multiset ℕ}
variable (W : Placement H K a b r red blue)

private theorem refresh (u v : Fin n) (S : List (Fin n × List (Fin n)))
    (ub : u ∈ vertices W.large) (vb : v ∈ vertices W.large)
    (word : blockWord S = blockWord W.E.blocks)
    (heads : S.map Prod.fst = (W.E.blocks.map Prod.fst).map (Equiv.swap u v))
    (Q : Family (Fin n)) (len : lengths Q = lengths W.packing)
    (hd : Decomposes (relabelCycle (Equiv.swap u v) W.small ::ₘ W.large ::ₘ Q)) :
    Nonempty (Placement H K a b r red (numberedBins 0 S)) := by
  let e := Equiv.swap u v
  let J := vertices W.small ∩ vertices W.large
  have eqJ := swapped_inter W.small W.large u v ub vb
  have headSet : (S.map Prod.fst).toFinset = J.map e.toEmbedding := by
    have old : (W.E.blocks.map Prod.fst).toFinset = J := W.E.heads_eq Finset.inter_subset_right
    rw [heads,←old]
    ext x
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_map,Equiv.coe_toEmbedding]
    rfl
  obtain ⟨D,d⟩ := relabel_cycle_blocks W.D e
  obtain ⟨E,hE⟩ := reblock_cycle W.E S word headSet
  change J.map e.toEmbedding = _ at eqJ
  refine ⟨⟨_,_,Q,hd,(relabelCycle_length e _).trans W.lenSmall,W.lenLarge,len.trans W.lenPacking,
    eqJ ▸ D,eqJ ▸ E,W.labels.trans e,?_,?_,?_,by rw [transport_blocks,hE]⟩⟩
  · rw [transport_blocks,d,List.map_map]
    change W.D.blocks.map (e ∘ Prod.fst) = _
    rw [←List.map_map,W.smallHeads,List.map_map]
    rfl
  · rw [transport_blocks,hE,heads,W.largeHeads,List.map_map]; rfl
  · rw [transport_blocks,d]; exact (numbered_relabel e 0 W.D.blocks).trans W.smallBins

private theorem marked (q : Fin n × List (Fin n)) (mem : q ∈ W.E.blocks) :
    (q.1 ∈ W.small.walk.support ∧ q.1 ∈ vertices W.large) ∧
      ∀ v ∈ q.2, v ∉ W.small.walk.support ∧ v ∈ vertices W.large := by
  have h := W.E.valid q mem
  have m := Finset.mem_inter.mp h.1
  refine ⟨⟨(support_set ..).mp m.1,m.2⟩,?_⟩
  intro v hv
  have vb := (W.E.support_eq v).mp (show v ∈ blockWord W.E.blocks from
    List.mem_flatMap.mpr ⟨q,mem,by simp [hv]⟩)
  exact ⟨fun ha => (h.2 v hv) (Finset.mem_inter.mpr ⟨(support_set ..).mpr ha,vb⟩),vb⟩

private theorem two_at {α : Type*} (S : List α) (i : ℕ) (hi : i+1 < S.length) :
    ∃ X p q Y, S = X ++ p :: q :: Y ∧ X.length = i := by
  refine ⟨S.take i,S[i],S[i+1],S.drop (i+2),?_,by simp; omega⟩
  calc S = S.take i ++ S.drop i := (List.take_append_drop i S).symm
       _ = _ := by rw [List.drop_eq_getElem_cons (show i < S.length by omega), List.drop_eq_getElem_cons hi]

theorem slide {i j : ℕ} {Z : Multiset ℕ} (W : Placement H K a b r red (i ::ₘ Z))
    (adj : i+1=j ∨ j+1=i) (hi : i < K.length) (hj : j < K.length) (lb : 4 ≤ b) :
    Realizes n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (Placement H K a b r red (j ::ₘ Z)) := by
  have lenB := W.lenLarge
  have size : W.E.blocks.length = K.length := by simpa using congrArg List.length W.largeHeads
  have cnt := numbered_count 0 W.E.blocks i (by omega)
  simp only [zero_add,W.largeBins,count_cons_self] at cnt
  have pos : 0 < W.E.blocks[i].2.length := by omega
  have finish (u v) (ub : u ∈ vertices W.large) (vb : v ∈ vertices W.large)
      (S : List (Fin n × List (Fin n))) (word : blockWord S = blockWord W.E.blocks)
      (heads : S.map Prod.fst = (W.E.blocks.map Prod.fst).map (Equiv.swap u v))
      (shift : i ::ₘ numberedBins 0 S = j ::ₘ numberedBins 0 W.E.blocks)
      (outcome : Realizes n ((W.small.length+1) ::ₘ (W.large.length-1) ::ₘ lengths W.packing) ∨
        ∃ Q, lengths Q = lengths W.packing ∧
          Decomposes (relabelCycle (Equiv.swap u v) W.small ::ₘ W.large ::ₘ Q)) :
      Realizes n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (Placement H K a b r red (j ::ₘ Z)) := by
    rcases outcome with done|⟨Q,len,hd⟩
    · exact Or.inl (by simpa [W.lenSmall,W.lenLarge,W.lenPacking] using done)
    rw [W.largeBins,cons_swap j i,cons_inj_right] at shift
    rw [←shift]
    exact Or.inr (W.refresh u v S ub vb word heads Q len hd)
  rcases adj with rfl|rfl
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,row,sx⟩ := two_at W.E.blocks i (by omega)
    have lpos : 0 < L.length := by
      simpa [row,←sx,List.getElem_append_right] using pos
    obtain ⟨v,L',eq⟩ := List.exists_cons_of_ne_nil (show L.reverse ≠ [] by simp; rintro rfl; simp at lpos)
    have leq : L = L'.reverse ++ [v] := by simpa using congrArg List.reverse eq
    subst L
    have hu := (W.marked (u,M) (by simp [row])).1
    have hv := (W.marked (p,L'.reverse ++ [v]) (by simp [row])).2 v (by simp)
    obtain ⟨word,heads,out⟩ := slide_before_cut W.packing W.small W.large W.full
      (by omega) W.E X Y p u v L'.reverse M row hu.1 hv.1
    apply finish u v hu.2 hv.2 _ word heads _ out
    simpa [zero_add,sx,row] using numbered_move 0 X Y p v u L'.reverse M
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,row,sx⟩ := two_at W.E.blocks j (by omega)
    have mpos : 0 < M.length := by simpa [row,←sx,List.getElem_append_right] using pos
    obtain ⟨v,M,rfl⟩ := List.exists_cons_of_ne_nil (show M ≠ [] by rintro rfl; simp at mpos)
    have hu := (W.marked (u,v::M) (by simp [row])).1
    have hv := (W.marked (u,v::M) (by simp [row])).2 v (by simp)
    obtain ⟨word,heads,out⟩ := slide_at_cut W.packing W.small W.large W.full
      (by omega) W.E X Y p u v L M row hu.1 hv.1
    apply finish u v hu.2 hv.2 _ word heads _ out
    simpa [zero_add,sx,row] using (numbered_move 0 X Y p u v L M).symm

end Placement
end OMA.AlspachSwitch
end

section
/- # Indexed edges and private vertices of a marked cycle -/

namespace OMA.AlspachSwitch.CycleBlocks

open SimpleGraph Multiset OMA.AlspachTransfer

variable {n s : ℕ} {C : KCycle n} {J : Finset (Fin n)} (D : CycleBlocks C J)

def row (h : D.blocks.length = s+1) (i : Fin (s+1)) : Fin n × List (Fin n) :=
  D.blocks.get (Fin.cast h.symm i)

theorem row_ofFn (h : D.blocks.length = s+1) : List.ofFn (D.row h) = D.blocks := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  rw [List.getElem_ofFn]; rfl

theorem row_edges (h : D.blocks.length = s+1) :
    (C.edges : Multiset _) = ∑ i, route (D.row h i).1 (D.row h i).2
      (D.row h (finRotate (s+1) i)).1 := by
  rw [D.edges_by_block,← (finCongr h.symm).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last]
    have none : D.blocks[s+1]? = none := List.getElem?_eq_none (by omega)
    change (D.blocks[s+1]?).elim D.first Prod.fst = _
    rw [none]
    rfl
  | cast i =>
    rw [show finRotate (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    change (D.blocks[i.val+1]?).elim D.first Prod.fst = _
    rw [List.getElem?_eq_getElem (by have := i.isLt; omega)]
    rfl

theorem row_private (h : D.blocks.length = s+1) :
    ∑ i : Fin (s+1), ((D.row h i).2 : Multiset (Fin n)) = (D.privateWord : Multiset (Fin n)) := by
  let inner := fun p : Fin n × List (Fin n) => (p.2 : Multiset (Fin n))
  have flat (S : List (Fin n × List (Fin n))) :
      (S.map inner).sum = (S.flatMap Prod.snd : Multiset (Fin n)) := by
    induction S with
    | nil => rfl
    | cons p S ih => simp [inner] at ih ⊢; rw [ih]; rfl
  calc _ = ((List.ofFn (D.row h)).map inner).sum := by rw [List.map_ofFn,List.sum_ofFn]; rfl
       _ = _ := by rw [D.row_ofFn h,flat]; rfl

private theorem numbered_sum {V : Type*} (S : List (V × List V)) (k : ℕ) :
    numberedBins k S = ∑ i : Fin S.length, replicate (S.get i).2.length (k+i.val) := by
  induction S generalizing k with
  | nil => simp [numberedBins]
  | cons p S ih =>
    change _ = ∑ i : Fin (S.length+1), _
    rw [Fin.sum_univ_succ]
    simp only [numberedBins,ih,Fin.val_zero,add_zero,List.get_eq_getElem,
      List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1; omega

theorem numbered_from_bins (h : D.blocks.length = s+1) :
    numberedBins 0 D.blocks = (D.bins.map (Fin.cast h)).map Fin.val := by
  rw [numbered_sum,Multiset.map_map]
  simp only [bins,Multiset.map_bind,Multiset.map_replicate,zero_add,Function.comp_apply,Fin.val_cast]
  rfl

theorem row_degrees (h : D.blocks.length = s+1) (sub : J ⊆ vertices C) :
    (∑ i, ({(D.row h i).1,(D.row h (finRotate _ i)).1} : Multiset (Fin n))) = J.val+J.val := by
  let F := (finCongr h.symm).trans (D.order sub)
  have first : (∑ i, ({(D.row h i).1} : Multiset (Fin n))) = J.val := by
    change ∑ i, ({(F i).val} : Multiset (Fin n)) = J.val
    rw [F.sum_comp (fun j : J => ({j.val} : Multiset (Fin n))),Finset.sum_coe_sort]
    induction J using Finset.induction with
    | empty => simp
    | insert v J hv ih => simp [hv]
  have pair (i) : ({(D.row h i).1,(D.row h (finRotate _ i)).1} : Multiset (Fin n)) =
      {(D.row h i).1} + {(D.row h (finRotate _ i)).1} := (singleton_add ..).symm
  simp only [pair,Finset.sum_add_distrib,Equiv.sum_comp (finRotate (s+1)) (fun i => ({(D.row h i).1} : Multiset _)),first]

theorem row_lengths (h : D.blocks.length = s+1)
    (Z : Multiset (Fin (s+1))) (eq : numberedBins 0 D.blocks = Z.map Fin.val) (i : Fin (s+1)) :
    (D.row h i).2.length = Z.count i := by
  have c := numbered_count 0 D.blocks i.val (by have := i.isLt; omega)
  rw [eq,zero_add,count_map_eq_count' Fin.val Z Fin.val_injective] at c
  exact c.symm

end OMA.AlspachSwitch.CycleBlocks
end

section
/- # A determinant identity for the parity of complementary trees

Delete one row from the signed vertex-edge incidence matrix. Stack this
matrix above a copy in which an entry for one end of an edge is weighted
by the variable of its opposite end. The resulting square matrix is singular.
Vertex `none` indexes the deleted row. Edges have separate labels, allowing
parallel edges after suppressing the private paths of a pair of cycles. -/

namespace OMA.AlspachSwitch

open Matrix

variable {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R] [IsDomain R]

private def entry (i : V) (x : Option V) : R := if some i = x then 1 else 0

omit [IsDomain R] in
private theorem sum_entry (f : V → R) (x : Option V) :
    ∑ i, f i * entry i x = x.elim 0 f := by
  cases x with
  | none => simp [entry]
  | some x => simp [entry,mul_ite]

/-- The upper rows are signed incidences; the lower rows carry the opposite
endpoint weight. The columns index labeled edges, including parallel edges. -/
def treePairMatrix (w : Option V → R) (x y : V ⊕ V → Option V) :
    Matrix (V ⊕ V) (V ⊕ V) R :=
  fun row e => match row with
    | .inl i => entry i (x e) - entry i (y e)
    | .inr i => entry i (x e) * w (y e) - entry i (y e) * w (x e)

theorem treePair_det_zero (w : Option V → R) (x y : V ⊕ V → Option V)
    (nonconstant : ∃ i, w (some i) ≠ w none) : (treePairMatrix w x y).det = 0 := by
  classical
  let a (i : V) := w none * (w none - w (some i))
  let b (i : V) := w (some i) - w none
  let coeff : V ⊕ V → R := Sum.elim a b
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨coeff,?_,?_⟩
  · obtain ⟨i,hi⟩ := nonconstant
    intro eq
    exact hi (sub_eq_zero.mp (congrFun eq (Sum.inr i)))
  · funext e
    change ∑ i, coeff i * treePairMatrix w x y i e = 0
    rw [Fintype.sum_sum_type]
    change (∑ i, a i * (entry i (x e) - entry i (y e))) +
      (∑ i, b i * (entry i (x e) * w (y e) - entry i (y e) * w (x e))) = 0
    simp only [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul,sum_entry]
    cases hx : x e <;> cases hy : y e <;> simp [a,b] <;> ring

/-- Transposed incidence blocks. A chosen edge uses the lower block, and
every other edge uses the upper block. -/
def splitIncidence (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    Matrix (V ⊕ V) (V ⊕ V) R := fun e row =>
  match row with
  | .inl i => if e ∈ S then 0 else entry i (x e) - entry i (y e)
  | .inr i => if e ∈ S then entry i (x e) - entry i (y e) else 0

omit [Fintype V] [IsDomain R] in
theorem map_splitIncidence {K : Type*} [CommRing K] (f : R →+* K)
    (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    (splitIncidence x y S : Matrix _ _ R).map f = splitIncidence x y S := by
  ext e row
  cases row with
  | inl i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,splitIncidence,entry,h,l,r]
  | inr i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,splitIncidence,entry,h,l,r]

omit [IsDomain R] in
/-- A potential in the kernel is constant along every edge, separately in
each color. The two potentials are zero at the root. -/
theorem splitIncidence_mulVec (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V))
    (f : V ⊕ V → R) (e : V ⊕ V) :
    (splitIncidence x y S).mulVec f e = if e ∈ S then
      (x e).elim 0 (f ∘ Sum.inr) - (y e).elim 0 (f ∘ Sum.inr) else
      (x e).elim 0 (f ∘ Sum.inl) - (y e).elim 0 (f ∘ Sum.inl) := by
  change (∑ i, splitIncidence x y S e i * f i) = _
  rw [Fintype.sum_sum_type]
  by_cases h : e ∈ S <;>
    simp [splitIncidence,h,mul_comm,Function.comp_def] <;>
    simp only [mul_sub,Finset.sum_sub_distrib,sum_entry]

/-- Signed generating identity for complementary incidence bases, weighted
by the endpoints of every edge in the second class. -/
theorem treePair_generating_sum (w : Option V → R) (x y : V ⊕ V → Option V)
    (nonconstant : ∃ i, w (some i) ≠ w none) :
    ∑ S : Finset (V ⊕ V), (∏ e ∈ S, (w (x e) * w (y e))) *
      (splitIncidence x y S : Matrix _ _ R).det = 0 := by
  classical
  let light : Matrix (V ⊕ V) (V ⊕ V) R := splitIncidence x y ∅
  let heavy : Matrix (V ⊕ V) (V ⊕ V) R := fun e i =>
    (w (x e) * w (y e)) * splitIncidence x y Finset.univ e i
  let scale : V ⊕ V → R := Sum.elim (fun _ => 1) (fun i => w (some i))
  have factor : (heavy + light).transpose = Matrix.diagonal scale * treePairMatrix w x y := by
    ext row e
    rw [Matrix.diagonal_mul]
    cases row with
    | inl i =>
      change heavy e (.inl i) + light e (.inl i) = 1 * (entry i (x e) - entry i (y e))
      simp [heavy,light,splitIncidence]
    | inr i =>
      change heavy e (.inr i) + light e (.inr i) = w (some i) *
        (entry i (x e) * w (y e) - entry i (y e) * w (x e))
      simp only [heavy,light,splitIncidence,Finset.mem_univ,Finset.notMem_empty,
        ite_true,ite_false,add_zero]
      unfold entry
      split_ifs <;> grind
  have z : (heavy + light).det = 0 := by
    rw [←Matrix.det_transpose,factor,Matrix.det_mul,treePair_det_zero _ _ _ nonconstant,mul_zero]
  have expand := (Matrix.detRowAlternating (n := V ⊕ V) (R := R)).toMultilinearMap.map_add_univ heavy light
  change (heavy + light).det = ∑ S : Finset (V ⊕ V), Matrix.det (S.piecewise heavy light) at expand
  rw [←z,expand]
  apply Finset.sum_congr rfl
  intro S _
  let g (e : V ⊕ V) := if e ∈ S then w (x e) * w (y e) else 1
  have eq : S.piecewise heavy light =
      Matrix.diagonal g * (splitIncidence x y S : Matrix _ _ R) := by
    ext e row
    rw [Matrix.diagonal_mul]
    by_cases h : e ∈ S <;> cases row <;>
      simp [Finset.piecewise,heavy,light,g,splitIncidence,h]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal]
  congr 1
  simp [g,Finset.prod_ite_mem]

end OMA.AlspachSwitch
end

section
/- # A second partition with the same vertex degrees

A partition into two rooted incidence bases cannot be unique for its degree
sequence. The coefficients of the weighted determinant enforce this statement
over the integers, so an existence proof needs no sign convention for trees. -/

namespace OMA.AlspachSwitch

open Matrix MvPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def endpointDegrees (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) : Option V →₀ ℕ :=
  ∑ e ∈ S, (Finsupp.single (x e) 1 + Finsupp.single (y e) 1)

theorem endpointDegrees_sum (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    ∑ v, endpointDegrees x y S v = 2 * S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp [endpointDegrees]
  | insert e S he ih =>
    simp only [endpointDegrees,Finset.sum_insert he,Finsupp.add_apply,
      Finset.sum_add_distrib,Finsupp.single_apply,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,Finset.card_insert_of_notMem he] at *
    omega

omit [Fintype V] in
private theorem monomial_form (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) (a : ℤ) :
    (∏ e ∈ S, (X (x e) * X (y e) : MvPolynomial (Option V) ℤ)) * C a =
      monomial (endpointDegrees x y S) a := by
  induction S using Finset.induction with
  | empty => simp [endpointDegrees]
  | insert e S he ih =>
    rw [Finset.prod_insert he,mul_assoc,ih]
    simp [X,monomial_mul,endpointDegrees,Finset.sum_insert he]

/-- Two different partitions with the same degree sequence and nonsingular
incidence matrices. Edges may be parallel; their labels are retained. -/
theorem exists_second_incidence_partition [Nonempty V] (x y : V ⊕ V → Option V)
    (S : Finset (V ⊕ V)) (good : (splitIncidence x y S : Matrix _ _ ℤ).det ≠ 0) :
    ∃ T : Finset (V ⊕ V), T ≠ S ∧ endpointDegrees x y T = endpointDegrees x y S ∧
      (splitIncidence x y T : Matrix _ _ ℤ).det ≠ 0 := by
  classical
  let P := MvPolynomial (Option V) ℤ
  have z := treePair_generating_sum (X : Option V → P) x y
    (show ∃ i : V, (X (some i) : P) ≠ X none from
      ⟨Classical.arbitrary V,by exact X_injective.ne (by simp)⟩)
  have eq (T : Finset (V ⊕ V)) :
      (splitIncidence x y T : Matrix _ _ P).det = C (splitIncidence x y T : Matrix _ _ ℤ).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (map_splitIncidence C x y T).symm
  simp only [eq,monomial_form] at z
  let d := endpointDegrees x y S
  have co := congrArg (coeff d) z
  simp only [coeff_sum,coeff_zero,coeff_monomial] at co
  by_contra! unique
  apply good
  have single : (∑ T : Finset (V ⊕ V), if endpointDegrees x y T = d then
      (splitIncidence x y T : Matrix _ _ ℤ).det else 0) =
      (splitIncidence x y S : Matrix _ _ ℤ).det := by
    rw [Finset.sum_eq_single S]
    · simp [d]
    · intro T _ ne
      split_ifs with h
      · exact unique T ne h
      · rfl
    · simp
  simpa [←single,eq_comm] using co

/-- Undirected reachability using only the specified labeled edges. -/
def edgeConnected (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) : Prop :=
  ∀ v, Relation.EqvGen (fun a b => ∃ e ∈ S, x e = a ∧ y e = b) none v

omit [Fintype V] [DecidableEq V] in
private theorem edgeConnected_iff (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    edgeConnected x y S ↔ ∀ f : V → ℤ,
      (∀ e ∈ S, (x e).elim 0 f = (y e).elim 0 f) → ∀ i, f i = 0 := by
  classical
  constructor
  · intro reach f equal i
    have lift (u v) (h : Relation.EqvGen (fun a b => ∃ e ∈ S, x e = a ∧ y e = b) u v) :
        u.elim 0 f = v.elim 0 f := by
      induction h with
      | rel _ _ h => obtain ⟨e,he,rfl,rfl⟩ := h; exact equal e he
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact (lift _ _ (reach (some i))).symm
  · intro potentials
    let rel := Relation.EqvGen (fun a b => ∃ e ∈ S, x e = a ∧ y e = b)
    let f (v : V) : ℤ := if rel none (some v) then 0 else 1
    have eval (t : Option V) : t.elim 0 f = if rel none t then 0 else 1 := by
      cases t with
      | none => simp [rel,Relation.EqvGen.refl]
      | some => rfl
    have eq (e) (h : e ∈ S) : rel none (x e) ↔ rel none (y e) := by
      have edge : rel (x e) (y e) := .rel _ _ ⟨e,h,rfl,rfl⟩
      exact ⟨fun a => .trans _ _ _ a edge,fun a => .trans _ _ _ a (.symm _ _ edge)⟩
    have zero := potentials f (fun e h => by rw [eval,eval,eq e h])
    intro v
    cases v with
    | none => exact .refl _
    | some v =>
      by_contra h
      have := zero v
      simp [f,show ¬rel none (some v) from h] at this

theorem splitIncidence_regular_iff (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    (splitIncidence x y S : Matrix _ _ ℤ).det ≠ 0 ↔
      edgeConnected x y S ∧ edgeConnected x y Sᶜ := by
  classical
  rw [edgeConnected_iff,edgeConnected_iff,ne_eq,←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro regular
    constructor
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Sum.elim (fun _ => 0) f
      apply regular
      refine ⟨g,fun z => nz (congrFun z (Sum.inr i)),?_⟩
      funext e
      rw [splitIncidence_mulVec]
      by_cases he : e ∈ S
      · exact (if_pos he).trans (sub_eq_zero.mpr (h e he))
      · rw [if_neg he]; cases x e <;> cases y e <;> simp [g]
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Sum.elim f (fun _ => 0)
      apply regular
      refine ⟨g,fun z => nz (congrFun z (Sum.inl i)),?_⟩
      funext e
      rw [splitIncidence_mulVec]
      by_cases he : e ∈ S
      · rw [if_pos he]; cases x e <;> cases y e <;> simp [g]
      · exact (if_neg he).trans (sub_eq_zero.mpr (h e (by simpa using he)))
  · rintro ⟨blue,red⟩ ⟨g,ne,eq⟩
    apply ne
    have per (e) := (splitIncidence_mulVec x y S g e).symm.trans (congrFun eq e)
    funext i
    cases i with
    | inr i => exact blue (g ∘ Sum.inr) (fun e h => sub_eq_zero.mp ((if_pos h).symm.trans (per e))) i
    | inl i => exact red (g ∘ Sum.inl) (fun e h =>
        sub_eq_zero.mp ((if_neg (Finset.mem_compl.mp h)).symm.trans (per e))) i

/-- Berman's exchange for two complementary spanning trees, expressed using
labeled edges so that it applies to the suppressed multigraph. -/
theorem complementary_tree_exchange [Nonempty V] (x y : V ⊕ V → Option V)
    (S : Finset (V ⊕ V)) (blue : edgeConnected x y S) (red : edgeConnected x y Sᶜ) :
    ∃ T : Finset (V ⊕ V), T ≠ S ∧ endpointDegrees x y T = endpointDegrees x y S ∧
      edgeConnected x y T ∧ edgeConnected x y Tᶜ := by
  obtain ⟨T,ne,degrees,ok⟩ := exists_second_incidence_partition x y S
    ((splitIncidence_regular_iff x y S).mpr ⟨blue,red⟩)
  exact ⟨T,ne,degrees,(splitIncidence_regular_iff x y T).mp ok⟩

/-- Cut the closing edge of each of two Hamilton polygons. The two
remaining spanning paths always have a different connected edge partition
with identical endpoint degrees. Restoring the two fixed closing edges
therefore gives two connected 2-regular spanning edge sets again. -/
theorem exchange_two_orders {s : ℕ} [Nonempty (Fin s)]
    (A B : Fin (s+1) ≃ Option (Fin s)) :
    let left : Fin s ⊕ Fin s → Option (Fin s) :=
      Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
    let right : Fin s ⊕ Fin s → Option (Fin s) :=
      Sum.elim (fun i => A i.succ) (fun i => B i.succ)
    let blue := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
    ∃ T : Finset (Fin s ⊕ Fin s), T ≠ blue ∧
      endpointDegrees left right T = endpointDegrees left right blue ∧
      edgeConnected left right T ∧ edgeConnected left right Tᶜ ∧
      (∃ i : Fin s, Sum.inr i ∉ T) ∧ (∃ j : Fin s, Sum.inl j ∈ T) := by
  intro left right blue
  suffices both : edgeConnected left right blue ∧ edgeConnected left right blueᶜ by
    obtain ⟨T,ne,d,connected,complement⟩ := complementary_tree_exchange left right blue both.1 both.2
    have card : T.card = blue.card := by
      have h := endpointDegrees_sum left right T
      rw [d,endpointDegrees_sum] at h
      omega
    refine ⟨T,ne,d,connected,complement,?_,?_⟩
    · by_contra! all
      apply ne
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le _ card.le
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      exact all i
    · by_contra! none
      apply ne
      apply Finset.eq_of_subset_of_card_le _ card.ge
      rintro (i|i) hi
      · exact False.elim (none i hi)
      · simp [blue]
  constructor
  all_goals rw [edgeConnected_iff]; intro f he i
  · have along (j : Fin s) : (B j.castSucc).elim 0 f = (B j.succ).elim 0 f :=
      he (.inr j) (by simp [blue])
    have all (j : Fin (s+1)) : (B 0).elim 0 f = (B j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact ih.trans (along j)
    simpa using (all (B.symm (some i))).symm.trans (all (B.symm none))
  · have along (j : Fin s) : (A j.castSucc).elim 0 f = (A j.succ).elim 0 f :=
      he (.inl j) (by simp [blue])
    have all (j : Fin (s+1)) : (A 0).elim 0 f = (A j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact ih.trans (along j)
    simpa using (all (A.symm (some i))).symm.trans (all (A.symm none))

end OMA.AlspachSwitch
end

section
namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex occurrences counted at both ends of every edge of the leave. -/
def leaveEnds (E : Multiset (Sym2 V)) : Multiset V := E.bind Sym2.toMultiset

termination_by Fintype.card V - (leaveEnds E).toFinset.card
decreasing_by
  have := Finset.card_lt_card incl
  have := Finset.card_le_univ (leaveEnds F).toFinset
  omega

end OMA.AlspachSwitch
end

section
/- # Reading a connected collection of degree-two vertices as a packing cycle -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

theorem read_connected_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : G.IsCycles) (v : V)
    (active : (G.neighborSet v).Nonempty) (reachable : ∀ a b, G.Adj a b → G.Reachable v a) :
    ∃ C : Cycle (completeGraph V), C.length = G.edgeFinset.card ∧
      (C.edges : Multiset (Sym2 V)) = G.edgeFinset.val := by
  classical
  let K := G.connectedComponentMk v
  obtain ⟨p,hp,verts⟩ := deg.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K) (v := v) rfl active
  have mem (e : Sym2 V) : e ∈ p.edges ↔ e ∈ G.edgeFinset := by
    constructor
    · exact fun h => mem_edgeFinset.mpr (p.edges_subset_edgeSet h)
    · intro h
      induction e using Sym2.ind with
      | h a b =>
        have adj := mem_edgeFinset.mp h
        have va : a ∈ p.toSubgraph.verts := by
          rw [verts]
          exact ConnectedComponent.sound (reachable a b adj).symm
        have := (hp.adj_toSubgraph_iff_of_isCycles deg va b).mpr adj
        exact p.mem_edges_toSubgraph.mp this
  have edges : (p.edges : Multiset (Sym2 V)) = G.edgeFinset.val := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ p.edges
    · exact (nodup_iff_count_eq_one.mp (show (p.edges : Multiset (Sym2 V)).Nodup from hp.isTrail.edges_nodup) _ h).trans
        (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ ((mem e).mp h)).symm
    · exact (count_eq_zero.mpr h).trans (count_eq_zero.mpr (fun h' => h ((mem e).mpr h'))).symm
  have sub (e) (he : e ∈ p.edges) : e ∈ (completeGraph V).edgeSet := by
    induction e using Sym2.ind with
    | h a b => exact (show G.Adj a b from p.edges_subset_edgeSet he).ne
  let q := p.transfer (completeGraph V) sub
  have hc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    have orig := Walk.isCycle_iff_isPath_tail_and_le_length.mp hp
    refine ⟨?_,by simpa [q] using orig.2⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by simp [q]; have := hp.three_le_length; omega))]
    simpa [q] using hp.support_nodup
  refine ⟨⟨v,q,hc⟩,?_,?_⟩
  · have sz := congrArg Multiset.card edges
    change q.length = _
    simpa [q] using sz
  · change (q.edges : Multiset (Sym2 V)) = _
    simpa [q] using edges

private theorem count_incident_sum {V : Type*} [DecidableEq V] [Fintype V]
    (E : Multiset (Sym2 V)) (simple : ∀ z, s(z,z) ∉ E) (x : V) :
    (∑ y, E.count s(x,y)) = (leaveEnds E).count x := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h a b =>
      have ne : a ≠ b := by rintro rfl; exact simple a (by simp)
      have tail (z : V) : s(z,z) ∉ E := fun h => simple z (by simp [h])
      have ends : leaveEnds (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ leaveEnds E := by
        rw [leaveEnds,cons_bind]
        change ({a,b} : Multiset V) + E.bind Sym2.toMultiset = _
        simp [leaveEnds]
      simp only [count_cons,Finset.sum_add_distrib,ih tail,ends]
      by_cases xa : x = a
      · subst x
        have eq (y : V) : s(a,y) = s(a,b) ↔ y = b := by simp [ne]
        simp [eq,ne]
      by_cases xb : x = b
      · subst x
        have eq (y : V) : s(b,y) = s(a,b) ↔ y = a := by simp [xa]
        simp [eq,xa]
      · have eq (y : V) : s(x,y) ≠ s(a,b) := by simp [xa,xb]
        simp [eq,xa,xb]

/-- A nonempty simple leave is a single cycle if its active vertices have
degree two and all its edges are in the same connected component. -/
theorem read_cycle_edges {V : Type*} [DecidableEq V] [Fintype V]
    (E : Multiset (Sym2 V)) (nd : E.Nodup) (simple : ∀ z, s(z,z) ∉ E)
    (degrees : ∀ x ∈ leaveEnds E, (leaveEnds E).count x = 2)
    (v w : V) (start : s(v,w) ∈ E)
    (connected : ∀ x y, s(x,y) ∈ E → Relation.ReflTransGen (fun a b => s(a,b) ∈ E) v x) :
    ∃ C : Cycle (completeGraph V), C.length = E.card ∧ (C.edges : Multiset _) = E := by
  classical
  let G : SimpleGraph V := {
    Adj := fun a b => s(a,b) ∈ E
    symm := ⟨fun a b h => Sym2.eq_swap ▸ h⟩
    loopless := ⟨simple⟩ }
  have mem (e : Sym2 V) : e ∈ G.edgeFinset ↔ e ∈ E := by
    induction e using Sym2.ind with
    | h a b => exact mem_edgeFinset
  have edges : G.edgeFinset.val = E := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ E
    · exact (nodup_iff_count_eq_one.mp G.edgeFinset.nodup e ((mem e).mpr h)).trans
        (nodup_iff_count_eq_one.mp nd e h).symm
    · exact (count_eq_zero.mpr (fun he => h ((mem e).mp he))).trans (count_eq_zero.mpr h).symm
  have deg : G.IsCycles := by
    intro x active
    obtain ⟨a,ha⟩ := active
    have hx : x ∈ leaveEnds E := mem_bind.mpr
      ⟨s(x,a),ha,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
    have neighbors : G.neighborFinset x = Finset.univ.filter (fun y => s(x,y) ∈ E) := by
      ext y; simp only [mem_neighborFinset,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    have count (y : V) : E.count s(x,y) = if s(x,y) ∈ E then 1 else 0 := by
      split_ifs with h
      · exact nodup_iff_count_eq_one.mp nd _ h
      · exact count_eq_zero.mpr h
    have eq := count_incident_sum E simple x
    simp_rw [count] at eq
    rw [←Finset.card_filter,←neighbors,degrees x hx] at eq
    rw [Set.ncard_eq_toFinset_card,←eq]
    congr 1
    ext y; simp
  have reach (x y : V) (h : G.Adj x y) : G.Reachable v x := by
    have rt := connected x y h
    clear h
    induction rt with
    | refl => exact .rfl
    | tail _ last ih => exact ih.trans (show G.Adj _ _ from last).reachable
  obtain ⟨C,l,e⟩ := read_connected_cycle G deg v ⟨w,start⟩ reach
  exact ⟨C,l.trans (congrArg Multiset.card edges),e.trans edges⟩

end OMA.AlspachSwitch
end

section
/- # Reading a connected labeled cycle after subdividing its edges -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V D : Type*} [DecidableEq V] [DecidableEq D]

def arcEdges (S : Finset D) (a b : D → V) (L : D → List V) :=
  ∑ e ∈ S, route (a e) (L e) (b e)

def arcEnds (S : Finset D) (a b : D → V) : Multiset V :=
  ∑ e ∈ S, ({a e,b e} : Multiset V)

def arcInterior (S : Finset D) (L : D → List V) : Multiset V :=
  ∑ e ∈ S, (L e : Multiset V)

omit [DecidableEq V] [DecidableEq D] in
private theorem route_vertex_sum (a b : V) (L : List V) :
    leaveEnds (route a L b) = a ::ₘ b ::ₘ ((L : Multiset V) + L) := by
  induction L generalizing a with
  | nil => simp [route,leaveEnds]; rfl
  | cons t L ih =>
    change leaveEnds (s(a,t) ::ₘ route t L b) = _
    rw [leaveEnds,cons_bind]
    change ({a,t} : Multiset V) + leaveEnds (route t L b) = _
    rw [ih,show ({a,t} : Multiset V) = {a} + {t} from (singleton_add ..).symm]
    simp only [←Multiset.cons_coe,←singleton_add]; ac_rfl

omit [DecidableEq V] in
private theorem arc_vertex_sum (S : Finset D) (a b : D → V) (L : D → List V) :
    leaveEnds (arcEdges S a b L) = arcEnds S a b + arcInterior S L + arcInterior S L := by
  induction S using Finset.induction with
  | empty => simp [arcEdges,arcEnds,arcInterior,leaveEnds]
  | insert t S ht ih =>
    simp only [arcEdges,arcEnds,arcInterior,Finset.sum_insert ht] at ih ⊢
    rw [show ∀ E F : Multiset (Sym2 V), leaveEnds (E+F) = leaveEnds E + leaveEnds F
      from fun E F => add_bind E F Sym2.toMultiset,route_vertex_sum,ih]
    rw [show ({a t,b t} : Multiset V) = {a t} + {b t} from (singleton_add ..).symm]
    simp only [←singleton_add]; ac_rfl

omit [DecidableEq V] [DecidableEq D] in
private theorem path_through (E : Multiset (Sym2 V)) (a b : V) (L : List V)
    (sub : ∀ e ∈ route a L b, e ∈ E) :
    ∀ t ∈ a :: (L ++ [b]), Relation.ReflTransGen (fun i j => s(i,j) ∈ E) a t := by
  induction L generalizing a with
  | nil =>
    intro t ht
    simp at ht
    rcases ht with rfl|rfl
    · exact .refl
    · exact .single (sub _ (by simp [route]))
  | cons w L ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact .refl
    · exact (.single (sub _ (by simp [route])) : Relation.ReflTransGen _ a w).trans
        (ih w (fun e he => sub e (by simp [route,he])) t h)

omit [DecidableEq V] [DecidableEq D] in
private theorem vertex_on_route (a b t u : V) (L : List V) (h : s(t,u) ∈ route a L b) :
    t ∈ a :: (L ++ [b]) := by
  induction L generalizing a with
  | nil => simp [route] at h ⊢; grind
  | cons w L ih =>
    rcases Multiset.mem_cons.mp h with eq|tail
    · simp at eq ⊢; grind
    · exact List.mem_cons_of_mem _ (ih w tail)

omit [DecidableEq V] in
private theorem arc_card (S : Finset D) (a b : D → V) (L : D → List V) :
    (arcEdges S a b L).card = ∑ e ∈ S, ((L e).length+1) := by
  have size (x y : V) (K : List V) : (route x K y).card = K.length + 1 := by
    induction K generalizing x with
    | nil => simp [route]
    | cons v K ih => simp [route,ih]
  change (arcEdges S a b L).card = _
  induction S using Finset.induction with
  | empty => simp [arcEdges]
  | insert i S hi ih =>
    unfold arcEdges at ih ⊢
    rw [Finset.sum_insert hi,card_add,size,ih,Finset.sum_insert hi]

/-- A connected 2-regular skeleton with disjoint private interiors yields a
packing cycle whenever its expanded edges are simple and loopless. -/
theorem realize_subdivided_cycle [Fintype V] (S : Finset D) (a b : D → V) (L : D → List V)
    (nd : (arcEdges S a b L).Nodup) (loopless : ∀ z, s(z,z) ∉ arcEdges S a b L)
    (deg : ∀ z ∈ arcEnds S a b, (arcEnds S a b).count z = 2)
    (privateND : (arcInterior S L).Nodup) (disj : Disjoint (arcEnds S a b) (arcInterior S L))
    (e₀ : D) (inS : e₀ ∈ S)
    (conn : ∀ e ∈ S, Relation.EqvGen (fun u v => ∃ i ∈ S, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : Cycle (completeGraph V), (C.edges : Multiset _) = arcEdges S a b L ∧
      C.length = ∑ e ∈ S, ((L e).length+1) := by
  classical
  let E := arcEdges S a b L
  let rt := Relation.ReflTransGen (fun i j => s(i,j) ∈ E)
  have sub (i) (hi : i ∈ S) (k) (hk : k ∈ route (a i) (L i) (b i)) : k ∈ E :=
    Multiset.mem_of_le (Finset.single_le_sum (f := fun i => route (a i) (L i) (b i))
      (fun _ _ => zero_le _) hi) hk
  have symm (u v : V) (h : rt u v) : rt v u := by
    induction h with
    | refl => exact .refl
    | tail prev last ih => exact (.single (Sym2.eq_swap ▸ last) : rt _ _).trans ih
  have lift (u v : V) (h : Relation.EqvGen (fun u v => ∃ i ∈ S, a i = u ∧ b i = v) u v) :
      rt u v := by
    induction h with
    | rel _ _ h =>
      obtain ⟨i,hi,rfl,rfl⟩ := h
      exact path_through E _ _ _ (sub i hi) _ (by simp)
    | refl => exact .refl
    | symm _ _ _ ih => exact symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  have within (x y : V) (h : s(x,y) ∈ E) : rt (a e₀) x := by
    have member (S' : Finset D) (m : s(x,y) ∈ arcEdges S' a b L) :
        ∃ i ∈ S', s(x,y) ∈ route (a i) (L i) (b i) := by
      induction S' using Finset.induction with
      | empty => simp [arcEdges] at m
      | insert i S' hi ih =>
        simp only [arcEdges,Finset.sum_insert hi,mem_add] at m
        rcases m with h|h
        · exact ⟨i,Finset.mem_insert_self ..,h⟩
        · obtain ⟨j,hj,jh⟩ := ih h
          exact ⟨j,Finset.mem_insert_of_mem hj,jh⟩
    obtain ⟨i,hi,h⟩ := member S h
    exact (lift _ _ (conn i hi)).trans
      (path_through _ _ _ _ (sub i hi) _ (vertex_on_route _ _ _ _ _ h))
  have degrees (t : V) (h : t ∈ leaveEnds E) : (leaveEnds E).count t = 2 := by
    change t ∈ leaveEnds (arcEdges S a b L) at h
    rw [arc_vertex_sum] at h
    change (leaveEnds (arcEdges S a b L)).count t = _
    rw [arc_vertex_sum,count_add,count_add]
    by_cases he : t ∈ arcEnds S a b
    · have np : t ∉ arcInterior S L := Multiset.disjoint_left.mp disj he
      simp [deg _ he,count_eq_zero.mpr np]
    · have mem : t ∈ arcInterior S L := by simpa [he] using h
      simp [count_eq_zero.mpr he,nodup_iff_count_eq_one.mp privateND _ mem]
  have first : ∃ w, s(a e₀,w) ∈ E := by
    cases h : L e₀ with
    | nil => exact ⟨b e₀,sub _ inS _ (by simp [h,route])⟩
    | cons t ts => exact ⟨t,sub _ inS _ (by simp [h,route])⟩
  obtain ⟨w,hw⟩ := first
  obtain ⟨C,l,e⟩ := read_cycle_edges E nd loopless degrees _ _ hw within
  refine ⟨C,e,l.trans ?_⟩
  exact arc_card S a b L

/-- Realize both colors simultaneously. Each color traverses every common
vertex twice in its endpoint multiset. The same packing supplies simplicity,
and the private vertices only need to be checked once for the whole diagram. -/
theorem reassemble_two_colors [Fintype V] (S T : Finset D) (sub : T ⊆ S)
    (a b : D → V) (L : D → List V) (J : Multiset V) (ndJ : J.Nodup)
    (total : arcEnds S a b = (J+J)+(J+J)) (blue : arcEnds T a b = J+J)
    (ndL : (arcInterior S L).Nodup) (priv : Disjoint J (arcInterior S L))
    (P : Family V) (full : covered P + arcEdges S a b L = allEdges V)
    (connected : ∀ U ∈ [T,S \ T], ∃ e₀ ∈ U, ∀ e ∈ U,
      Relation.EqvGen (fun u v => ∃ i ∈ U, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : Family V, covered C = allEdges V ∧ C.map SimpleGraph.Cycle.length =
      (∑ e ∈ T, ((L e).length+1)) ::ₘ (∑ e ∈ S \ T, ((L e).length+1)) ::ₘ
        P.map SimpleGraph.Cycle.length := by
  classical
  have opposite : arcEnds (S \ T) a b = J+J := by
    apply add_right_cancel (b := arcEnds T a b)
    change (∑ i ∈ S \ T, ({a i,b i} : Multiset V)) + _ = _
    rw [show arcEnds T a b = ∑ i ∈ T, ({a i,b i} : Multiset V) by rfl,Finset.sum_sdiff sub]
    exact total.trans (congrArg ((J+J)+·) blue.symm)
  have realize (U : Finset D) (mem : U ∈ [T,S \ T]) (le : U ⊆ S)
      (count : arcEnds U a b = J+J) :
      ∃ C : Cycle (completeGraph V), (C.edges : Multiset _) = arcEdges U a b L ∧
        C.length = ∑ i ∈ U, ((L i).length+1) := by
    have es : arcEdges U a b L ≤ allEdges V := by
      rw [←full]
      exact (Finset.sum_le_sum_of_subset_of_nonneg le (fun _ _ _ => zero_le _)).trans
        (Multiset.le_add_left ..)
    have ls : arcInterior U L ≤ arcInterior S L :=
      Finset.sum_le_sum_of_subset_of_nonneg le (fun _ _ _ => zero_le _)
    have nod {α} [DecidableEq α] {A B : Multiset α} (ab : A ≤ B) (h : B.Nodup) : A.Nodup :=
      nodup_iff_count_le_one.mpr (fun e => (le_iff_count.mp ab e).trans (nodup_iff_count_le_one.mp h e))
    obtain ⟨e,he,hconn⟩ := connected U mem
    apply realize_subdivided_cycle U a b L (nod es (completeGraph V).edgeFinset.nodup) _ _
      (nod ls ndL) _ e he hconn
    · intro z h; exact (show z ≠ z from mem_edgeFinset.mp (mem_of_le es h)) rfl
    · intro z hz
      rw [count] at hz ⊢
      have h := nodup_iff_count_eq_one.mp ndJ z ((mem_add.mp hz).elim id id)
      simp [h]
    · apply Multiset.disjoint_left.mpr
      intro z hz other
      rw [count] at hz
      exact Multiset.disjoint_left.mp priv ((mem_add.mp hz).elim id id) (mem_of_le ls other)
  obtain ⟨A,eA,lA⟩ := realize T (by simp) sub blue
  obtain ⟨B,eB,lB⟩ := realize (S \ T) (by simp) Finset.sdiff_subset opposite
  refine ⟨A ::ₘ B ::ₘ P,?_,by simp [lA,lB]⟩
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB]
  rw [show arcEdges S a b L = arcEdges (S \ T) a b L + arcEdges T a b L from
    (Finset.sum_sdiff sub).symm] at full
  convert full using 1
  ac_rfl

end OMA.AlspachSwitch
end

section
/- # Transporting the second partition's vertex degrees to subdivided paths -/

namespace OMA.AlspachSwitch

open Multiset

private theorem arcEnds_count {D V : Type*} [DecidableEq D] [DecidableEq V]
    (S : Finset D) (x y : D → V) (v : V) :
    (arcEnds S x y).count v =
      ∑ e ∈ S, ((if v = x e then 1 else 0) + (if v = y e then 1 else 0)) := by
  induction S using Finset.induction with
  | empty => simp [arcEnds]
  | insert e S he ih =>
    unfold arcEnds at ih ⊢
    rw [Finset.sum_insert he,Finset.sum_insert he,count_add,ih]
    congr 1
    change count v (x e ::ₘ {y e}) = _
    simp [count_cons,count_singleton,add_comm]

theorem arcEnds_exchange {V W : Type*} [DecidableEq V] [DecidableEq W]
    (x y : V ⊕ V → Option V) (label : Option V → W) (S T : Finset (V ⊕ V))
    (equal : endpointDegrees x y S = endpointDegrees x y T) :
    arcEnds S (label ∘ x) (label ∘ y) = arcEnds T (label ∘ x) (label ∘ y) := by
  classical
  have before : arcEnds S x y = arcEnds T x y := by
    ext v
    have eval (U : Finset (V ⊕ V)) : endpointDegrees x y U v = (arcEnds U x y).count v := by
      rw [arcEnds_count]
      induction U using Finset.induction with
      | empty => simp [endpointDegrees]
      | insert e U he ih =>
        unfold endpointDegrees at ih ⊢
        rw [Finset.sum_insert he,Finset.sum_insert he,Finsupp.add_apply,ih,Finsupp.add_apply]
        simp only [Finsupp.single_apply,eq_comm]
    exact (eval S).symm.trans ((congrArg (fun f : Option V →₀ ℕ => f v) equal).trans (eval T))
  have mapped (U : Finset (V ⊕ V)) : (arcEnds U x y).map label =
      arcEnds U (label ∘ x) (label ∘ y) := by
    induction U using Finset.induction with
    | empty => simp [arcEnds]
    | insert e U he ih =>
      unfold arcEnds at ih ⊢
      simp only [Finset.sum_insert he,map_add,ih]
      rfl
  rw [←mapped,←mapped,before]

end OMA.AlspachSwitch
end

section
/- # Restoring each closing arc after exchanging the two spanning paths -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {s : ℕ}

def withClosing {D : Type*} [DecidableEq D] (T : Finset D) (side : Bool) : Finset (D ⊕ Bool) :=
  insert (.inr side) (T.map Function.Embedding.inl)

private theorem oppositeClosing {D : Type*} [Fintype D] [DecidableEq D] (T : Finset D) :
    Finset.univ \ withClosing T true = withClosing Tᶜ false := by
  ext i; cases i with
  | inl e => simp [withClosing]
  | inr b => cases b <;> simp [withClosing]

private theorem closingEnds {D V : Type*} [DecidableEq D] [DecidableEq V]
    (T : Finset D) (b : Bool) (l r : D ⊕ Bool → V) :
    arcEnds (withClosing T b) l r =
      {l (.inr b),r (.inr b)} + arcEnds T (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  simp [arcEnds,withClosing,Finset.sum_map]

private theorem closingConnected {V : Type*} [DecidableEq V]
    (x y : Fin s ⊕ Fin s → Option (Fin s)) (f : Option (Fin s) → V)
    (cl cr : Bool → Option (Fin s)) (T : Finset (Fin s ⊕ Fin s)) (b : Bool)
    (h : edgeConnected x y T) :
    let l := f ∘ Sum.elim x cl
    let r := f ∘ Sum.elim y cr
    ∃ e₀ ∈ withClosing T b, ∀ e ∈ withClosing T b,
      Relation.EqvGen (fun u v => ∃ i ∈ withClosing T b, l i = u ∧ r i = v) (l e₀) (l e) := by
  intro l r
  let rel := fun u v => ∃ i ∈ withClosing T b, l i = u ∧ r i = v
  have lift (a d) (path : Relation.EqvGen (fun u v => ∃ i ∈ T, x i = u ∧ y i = v) a d) :
      Relation.EqvGen rel (f a) (f d) := by
    induction path with
    | rel u v step =>
      obtain ⟨i,mem,rfl,rfl⟩ := step
      exact .rel _ _ ⟨.inl i,by simp [withClosing,mem],rfl,rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  refine ⟨.inr b,Finset.mem_insert_self ..,fun e _ => ?_⟩
  exact .trans _ _ _ (.symm _ _ (lift _ _ (h (cl b)))) (lift _ _ (h (Sum.elim x cl e)))

/-- The two exchanged paths can be read out in the actual packing after adding
their original closing arcs. The original blue endpoints, and the total of
both colors, determine the degree constraints for the exchanged colors. -/
theorem read_exchanged_paths {V : Type*} [Fintype V] [DecidableEq V]
    (x y : Fin s ⊕ Fin s → Option (Fin s)) (f : Option (Fin s) → V)
    (cl cr : Bool → Option (Fin s)) (T initial : Finset (Fin s ⊕ Fin s))
    (degree : endpointDegrees x y T = endpointDegrees x y initial)
    (conn : edgeConnected x y T) (other : edgeConnected x y Tᶜ)
    (L : (Fin s ⊕ Fin s) ⊕ Bool → List V) (J : Multiset V) (ndJ : J.Nodup)
    (P : Family V) :
    let l := f ∘ Sum.elim x cl
    let r := f ∘ Sum.elim y cr
    let U := withClosing T true
    arcEnds Finset.univ l r = (J+J)+(J+J) →
    arcEnds (withClosing initial true) l r = J+J →
    (arcInterior Finset.univ L).Nodup → Disjoint J (arcInterior Finset.univ L) →
    covered P + arcEdges Finset.univ l r L = allEdges V →
    ∃ C : Family V, covered C = allEdges V ∧ C.map SimpleGraph.Cycle.length =
      (∑ e ∈ U, ((L e).length+1)) ::ₘ (∑ e ∈ withClosing Tᶜ false, ((L e).length+1)) ::ₘ
        P.map SimpleGraph.Cycle.length := by
  intro l r U total blue ndL priv full
  have newBlue : arcEnds U l r = J+J := by
    rw [←blue,closingEnds,closingEnds]
    exact congrArg (_ + ·) (arcEnds_exchange x y f T initial degree)
  have opp : Finset.univ \ U = withClosing Tᶜ false := oppositeClosing T
  rw [←opp]
  apply reassemble_two_colors Finset.univ U (Finset.subset_univ _) l r L J ndJ
    total newBlue ndL priv P full
  intro W h
  simp [opp] at h
  rcases h with rfl|rfl
  · exact closingConnected x y f cl cr T true conn
  · exact closingConnected x y f cl cr Tᶜ false other

end OMA.AlspachSwitch
end

section
namespace OMA.AlspachSwitch

open Multiset

/-- A multiset records one bin index for each private vertex of the longer
polygon. An adjacent slide moves a single occurrence to the neighboring bin. -/
theorem redistribute_subdivisions {s : ℕ} (R : Multiset (Fin s) → Prop)
    (step : ∀ (i j : Fin s) X, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ X) → R (j ::ₘ X))
    (X Y : Multiset (Fin s)) (sz : X.card = Y.card) (init : R X) : R Y := by
  have forward (i j : Fin s) (Z) (ij : i.val ≤ j.val) :
      R (i ::ₘ Z) ↔ R (j ::ₘ Z) := by
    obtain ⟨k,hk⟩ := j
    induction k with
    | zero =>
      have eq : i = ⟨0,hk⟩ := Fin.ext (by simpa using ij)
      rw [eq]
    | succ k ih =>
      by_cases e : i = ⟨k+1,hk⟩
      · rw [e]
      · have ne : i.val ≠ k+1 := fun h => e (Fin.ext h)
        have lk : k < s := by omega
        have lt : i.val ≤ k := by change i.val ≤ k+1 at ij; omega
        exact (ih lk lt).trans ⟨step ⟨k,lk⟩ _ _ (.inl rfl),step _ ⟨k,lk⟩ _ (.inr rfl)⟩
  have move (i j : Fin s) (Z) : R (i ::ₘ Z) → R (j ::ₘ Z) := by
    rcases le_total i.val j.val with h|h
    · exact (forward i j Z h).mp
    · exact (forward j i Z h).mpr
  have transport (U W K : Multiset (Fin s)) (len : U.card = W.card) :
      R (U + K) → R (W + K) := by
    induction U using Multiset.induction_on generalizing W K with
    | empty =>
      have eq : W = 0 := card_eq_zero.mp (by simpa using len.symm)
      simp [eq]
    | cons i U ih =>
      obtain ⟨j,hj⟩ := card_pos_iff_exists_mem.mp (show 0 < W.card by simp at len; omega)
      obtain ⟨W,rfl⟩ := exists_cons_of_mem hj
      intro h
      have h' := move i j (U + K) (by simpa using h)
      have next := ih W (j ::ₘ K) (by simpa using len) (by simpa using h')
      simpa using next
  exact add_zero Y ▸ transport X Y 0 sz (by simpa using init)

/-- For a mixed second decomposition, let `base` count the shorter target
cycle's edges before adding the blue subdivisions. Assign just enough
subdivisions to a selected blue arc, and all others to an unselected arc.
A switch which finishes early also proves the goal. -/
theorem equalise_mixed_interpolation {s : ℕ} (G : Prop) (R : Multiset (Fin s) → Prop)
    (sel : Finset (Fin s)) (yes no : Fin s) (hy : yes ∈ sel) (hn : no ∉ sel)
    (X : Multiset (Fin s)) (base target : ℕ)
    (lo : base ≤ target) (hi : target ≤ base + X.card) (start : R X)
    (slide : ∀ (i j : Fin s) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (readout : ∀ Z, R Z → base + (Z.filter (· ∈ sel)).card = target → G) : G := by
  classical
  by_contra h
  let nt := target - base
  let Y := replicate nt yes + replicate (X.card - nt) no
  have le : nt ≤ X.card := by dsimp [nt]; omega
  have sz : X.card = Y.card := by simp [Y]; omega
  apply h
  apply readout Y (redistribute_subdivisions R
    (fun i j Z adj hz => (slide i j Z adj hz).resolve_left h) X Y sz start)
  have inside (k : ℕ) : ((replicate k yes).filter (· ∈ sel)).card = k := by
    induction k with
    | zero => simp
    | succ k ih => simp [replicate_succ,hy,ih]
  have outside (k : ℕ) : ((replicate k no).filter (· ∈ sel)).card = 0 := by
    induction k with
    | zero => simp
    | succ k ih => simp [replicate_succ,hn,ih]
  simp [Y,inside,outside,nt]
  omega

end OMA.AlspachSwitch
end

section
/- # Reaching the equalised lengths on two cyclic orders

Indices below the last index represent the path edges. The last index
represents the closing edge, which stays in its original color. -/

namespace OMA.AlspachSwitch

open Multiset

def selectedBins {s : ℕ} (T : Finset (Fin s ⊕ Fin s)) (side : Fin s → Fin s ⊕ Fin s) :
    Finset (Fin (s+1)) := (Finset.univ.filter (fun i => side i ∈ T)).image Fin.castSucc

/-- For arbitrary cyclic orders and private-vertex counts, take the second
partition and interpolate to the target. The only geometric premises are the
adjacent packing switch and the ability to read the colored, subdivided cycles. -/
theorem equalise_on_skeleton {s : ℕ} [Nonempty (Fin s)]
    (A B : Fin (s+1) ≃ Option (Fin s)) (red blue : Multiset (Fin (s+1)))
    (gap : red.card+2 ≤ blue.card) (G : Prop) (R : Multiset (Fin (s+1)) → Prop)
    (start : R blue)
    (slide : ∀ (i j : Fin (s+1)) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (readout :
      let l : Fin s ⊕ Fin s → Option (Fin s) :=
        Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
      let r : Fin s ⊕ Fin s → Option (Fin s) :=
        Sum.elim (fun i => A i.succ) (fun i => B i.succ)
      let initial := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
      ∀ T : Finset (Fin s ⊕ Fin s), endpointDegrees l r T = endpointDegrees l r initial →
        edgeConnected l r T → edgeConnected l r Tᶜ → ∀ Z, R Z →
        (red.filter (· ∈ selectedBins T Sum.inl)).card +
          (Z.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card = red.card+1 → G) : G := by
  classical
  obtain ⟨T,_,deg,c₁,c₂,⟨j,off⟩,_⟩ := exchange_two_orders A B
  have missing : j.castSucc ∉ insert (Fin.last s) (selectedBins T Sum.inr) := by
    intro h
    rcases Finset.mem_insert.mp h with e|h
    · have eq := congrArg Fin.val e
      have := j.isLt
      simp at eq
      omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have e : i = j := Fin.ext (congrArg (fun z : Fin (s+1) => z.val) eq)
      exact off (e ▸ (Finset.mem_filter.mp hi).2)
  have bound : (red.filter (· ∈ selectedBins T Sum.inl)).card ≤ red.card :=
    Multiset.card_le_card (Multiset.filter_le ..)
  exact equalise_mixed_interpolation G R _ (Fin.last s) j.castSucc (Finset.mem_insert_self ..)
    missing blue _ (red.card+1) (by omega) (by omega) start slide (readout T deg c₁ c₂)

end OMA.AlspachSwitch
end

section
/- # Length and degree formulas for two cyclic orders -/

namespace OMA.AlspachSwitch
open Multiset SimpleGraph

variable {s : ℕ}

abbrev ArcKey (s : ℕ) := (Fin s ⊕ Fin s) ⊕ Bool

def arcField {α : Type*} (A B : Fin (s+1) → α) : ArcKey s → α
  | .inl (.inl i) => A i.castSucc
  | .inl (.inr i) => B i.castSucc
  | .inr false => A (Fin.last s)
  | .inr true => B (Fin.last s)

theorem sum_arcField {α : Type*} [AddCommMonoid α] (A B : Fin (s+1) → α) :
    (∑ e, arcField A B e) = (∑ i, A i) + ∑ i, B i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,
    Fin.sum_univ_castSucc A,Fin.sum_univ_castSucc B]
  simp only [arcField]
  ac_rfl

private theorem sum_chosen (T : Finset (Fin s ⊕ Fin s)) (R B : Fin (s+1) → ℕ) :
    ∑ e ∈ withClosing T true, arcField R B e =
      (∑ i ∈ selectedBins T Sum.inl, R i) +
        ∑ i ∈ insert (Fin.last s) (selectedBins T Sum.inr), B i := by
  classical
  have missing : Fin.last s ∉ selectedBins T Sum.inr := by
    rintro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last i e
  rw [Finset.sum_insert missing]
  have separate : (Sum.inr true : ArcKey s) ∉ T.map Function.Embedding.inl := by simp
  simp only [selectedBins,Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective _ h),
    withClosing,Finset.sum_insert separate,Finset.sum_map,Function.Embedding.inl_apply,
    Finset.sum_filter]
  have split : (∑ e ∈ T, arcField R B (.inl e)) =
      (∑ i : Fin s, if Sum.inl i ∈ T then R i.castSucc else 0) +
       ∑ i : Fin s, if Sum.inr i ∈ T then B i.castSucc else 0 := by
    classical
    rw [←Finset.sum_filter,←Finset.sum_filter]
    have eq : T = (Finset.univ.filter (fun e : Fin s ⊕ Fin s => e ∈ T)) := by ext; simp
    conv_lhs => rw [eq,Finset.sum_filter,Fintype.sum_sum_type]
    simp [Finset.sum_filter,arcField]
  rw [split]
  change B _ + _ = _
  omega

theorem selected_private_count (T : Finset (Fin s ⊕ Fin s))
    (red blue : Multiset (Fin (s+1))) :
    ∑ e ∈ withClosing T true, arcField (fun i => red.count i) (fun i => blue.count i) e =
      (red.filter (· ∈ selectedBins T Sum.inl)).card +
      (blue.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card := by
  rw [sum_chosen]
  have count (U : Finset (Fin (s+1))) (Z : Multiset (Fin (s+1))) :
      ∑ i ∈ U, Z.count i = (Z.filter (· ∈ U)).card := by
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons v Z ih =>
      by_cases h : v ∈ U <;> simp [count_cons,Finset.sum_add_distrib,ih,h]
  rw [count,count]

end OMA.AlspachSwitch
end

section
/- # Realizing the exchanged partition of two indexed cyclic orders -/

namespace OMA.AlspachSwitch
open SimpleGraph Multiset

variable {s : ℕ} {V : Type*} [DecidableEq V] [Fintype V]

private theorem field_map {α β : Type*} (f : α → β) (A B : Fin (s+1) → α) (e : ArcKey s) :
    f (arcField A B e) = arcField (f ∘ A) (f ∘ B) e := by
  rcases e with (i|i)|b
  · rfl
  · rfl
  · cases b <;> rfl

private theorem path_sum {α : Type*} [AddCommMonoid α] (B : Fin (s+1) → α) (A : Fin (s+1) → α) :
    ∑ e ∈ withClosing (Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))) true,
      arcField A B e = ∑ i, B i := by
  let T := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
  have sep : (Sum.inr true : ArcKey s) ∉ T.map Function.Embedding.inl := by simp
  change ∑ e ∈ withClosing T true, _ = _
  rw [withClosing,Finset.sum_insert sep,Finset.sum_map,Fin.sum_univ_castSucc B]
  unfold T
  rw [Finset.sum_map]
  simp [arcField,add_comm]

theorem realize_orders (A B : Fin (s+1) ≃ Option (Fin s)) (f : Option (Fin s) → V)
    (red blue : Multiset (Fin (s+1))) (R S : Fin (s+1) → List V)
    (sizeR : ∀ i, (R i).length = red.count i) (sizeS : ∀ i, (S i).length = blue.count i)
    (J : Multiset V) (ndJ : J.Nodup)
    (dA : (∑ i, ({f (A i),f (A (finRotate _ i))} : Multiset V)) = J+J)
    (dB : (∑ i, ({f (B i),f (B (finRotate _ i))} : Multiset V)) = J+J)
    (intND : ((∑ i, (R i : Multiset V)) + ∑ i, (S i : Multiset V)).Nodup)
    (priv : Disjoint J ((∑ i, (R i : Multiset V)) + ∑ i, (S i : Multiset V)))
    (P : Family V)
    (full : covered P + ((∑ i, route (f (A i)) (R i) (f (A (finRotate _ i)))) +
      ∑ i, route (f (B i)) (S i) (f (B (finRotate _ i)))) = allEdges V) :
    let x : Fin s ⊕ Fin s → Option (Fin s) := Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
    let y : Fin s ⊕ Fin s → Option (Fin s) := Sum.elim (fun i => A i.succ) (fun i => B i.succ)
    let initial := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
    ∀ T, endpointDegrees x y T = endpointDegrees x y initial →
      edgeConnected x y T → edgeConnected x y Tᶜ →
      (red.filter (· ∈ selectedBins T Sum.inl)).card +
        (blue.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card = red.card+1 →
      ∃ C : Family V, covered C = allEdges V ∧ C.map SimpleGraph.Cycle.length =
        ((s+1)+red.card+1) ::ₘ ((s+1)+blue.card-1) ::ₘ P.map SimpleGraph.Cycle.length := by
  intro x y initial T degree conn other counts
  let cl := fun b : Bool => if b then B (Fin.last s) else A (Fin.last s)
  let cr := fun b : Bool => if b then B 0 else A 0
  let l := f ∘ Sum.elim x cl
  let r := f ∘ Sum.elim y cr
  let L := arcField R S
  let endsA := fun i => ({f (A i),f (A (finRotate _ i))} : Multiset V)
  let endsB := fun i => ({f (B i),f (B (finRotate _ i))} : Multiset V)
  have calcFields {α} (g : V → List V → V → α) (i : ArcKey s) :
      g (l i) (L i) (r i) = arcField (fun i => g (f (A i)) (R i) (f (A (finRotate _ i))))
        (fun i => g (f (B i)) (S i) (f (B (finRotate _ i)))) i := by
    rcases i with (i|i)|b
    · change _ = g _ _ (f (A (finRotate _ i.castSucc)))
      rw [show finRotate (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · change _ = g _ _ (f (B (finRotate _ i.castSucc)))
      rw [show finRotate (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · cases b <;> simp [l,r,x,y,cl,cr,L,arcField]
  have ends (i) : ({l i,r i} : Multiset V) = arcField endsA endsB i :=
    calcFields (fun a _ b => ({a,b} : Multiset V)) i
  have allEnds : arcEnds Finset.univ l r = (J+J)+(J+J) := by
    simp only [arcEnds,ends,sum_arcField,dA,dB,endsA,endsB]
  have original : arcEnds (withClosing initial true) l r = J+J := by
    simp only [arcEnds,ends,initial,path_sum]; exact dB
  have ints : arcInterior Finset.univ L = (∑ i, (R i : Multiset V)) + ∑ i, (S i : Multiset V) := by
    simp only [arcInterior,L,field_map (fun q : List V => (q : Multiset V)),sum_arcField,Function.comp_def]
  have packed : covered P + arcEdges Finset.univ l r L = allEdges V := by
    simp only [arcEdges,calcFields route,sum_arcField]; exact full
  obtain ⟨C,hC,hLen⟩ := read_exchanged_paths x y f cl cr T initial degree conn other
    L J ndJ P allEnds original (ints ▸ intND) (ints ▸ priv) packed
  have ucard : (withClosing T true).card = s+1 := by
    have h := endpointDegrees_sum x y T
    rw [degree,endpointDegrees_sum] at h
    simp [initial] at h
    simp [withClosing,h]
  have size (i) : (L i).length = arcField (fun i => red.count i) (fun i => blue.count i) i := by
    rcases i with (i|i)|b
    · exact sizeR _
    · exact sizeS _
    · cases b
      · exact sizeR _
      · exact sizeS _
  have sumCount (Z : Multiset (Fin (s+1))) : (∑ i, Z.count i) = Z.card :=
    Multiset.sum_count_eq_card (fun i _ => Finset.mem_univ i)
  have first : (∑ e ∈ withClosing T true, ((L e).length+1)) = (s+1)+red.card+1 := by
    simp only [Finset.sum_add_distrib,size,selected_private_count,counts,Finset.sum_const,
      nsmul_eq_mul,mul_one,ucard,Nat.cast_id]
    omega
  have all : (∑ e, ((L e).length+1)) = (s+1+red.card)+(s+1+blue.card) := by
    simp only [Finset.sum_add_distrib,size,sum_arcField,Finset.sum_const,Finset.card_univ,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,mul_one,
      sumCount,ArcKey,Nat.cast_id]
    omega
  have opp : Finset.univ \ withClosing T true = withClosing Tᶜ false := by
    ext i; rcases i with i|b
    · simp [withClosing]
    · cases b <;> simp [withClosing]
  have tot := Finset.sum_sdiff (s₁ := withClosing T true) (s₂ := Finset.univ)
    (f := fun e => (L e).length+1) (Finset.subset_univ _)
  rw [opp,first,all] at tot
  refine ⟨C,hC,?_⟩
  rw [hLen,first,show (∑ e ∈ withClosing Tᶜ false, ((L e).length+1)) = (s+1)+blue.card-1 by omega]

end OMA.AlspachSwitch
end

section
/- # A unit length transfer for two cycles with arbitrary overlap -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph AlspachConjecture OMA.AlspachTransfer

private theorem mapped_head {n s : ℕ} {U V : KCycle n} {I J : Finset (Fin n)}
    (D : CycleBlocks U I) (E : CycleBlocks V J) (d : D.blocks.length = s+1)
    (e : E.blocks.length = s+1) (f : Equiv.Perm (Fin n))
    (h : E.blocks.map Prod.fst = (D.blocks.map Prod.fst).map f) (i : Fin (s+1)) :
    (E.row e i).1 = f (D.row d i).1 := by
  have eq := congrArg (fun l : List (Fin n) => l[i.val]?) h
  simpa [CycleBlocks.row,List.get_eq_getElem,
    List.getElem?_eq_getElem (show i.val < D.blocks.length by omega),
    List.getElem?_eq_getElem (show i.val < E.blocks.length by omega)] using eq

theorem equalise_cycles {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (gap : A.length+2 ≤ B.length)
    (hit : 2 ≤ (vertices A ∩ vertices B).card) :
    Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) := by
  classical
  obtain ⟨s,inst,D,E,d,e,label,ao,bo,da,eb,gap'⟩ := extract_two_orders A B hit gap
  let red := D.bins.map (Fin.cast d)
  let blue := E.bins.map (Fin.cast e)
  let H := D.blocks.map Prod.fst
  let K := E.blocks.map Prod.fst
  let R := fun Z : Multiset (Fin (s+1)) => Nonempty
    (Placement H K A.length B.length (lengths P) (red.map Fin.val) (Z.map Fin.val))
  have start : R blue := ⟨⟨A,B,P,hd,rfl,rfl,rfl,D,E,Equiv.refl _,by simp [H],by simp [K],
    D.numbered_from_bins d,E.numbered_from_bins e⟩⟩
  apply equalise_on_skeleton ao bo red blue gap' _ R start
  · intro i j Z adj hW
    obtain ⟨W⟩ : Nonempty (Placement H K A.length B.length (lengths P) (red.map Fin.val)
        (i.val ::ₘ Z.map Fin.val)) := by simpa [R] using hW
    have bound : 4 ≤ B.length := by have := A.isCycle.three_le_length; change 3 ≤ A.length at this; omega
    simpa [R] using W.slide adj (by simpa only [K,List.length_map,e] using i.isLt)
      (by simpa only [K,List.length_map,e] using j.isLt) bound
  · intro x y initial T degree conn other Z ⟨W⟩ target
    let J := vertices W.small ∩ vertices W.large
    have d' : W.D.blocks.length = s+1 := by simpa [H,d] using congrArg List.length W.smallHeads
    have e' : W.E.blocks.length = s+1 := by simpa [K,e] using congrArg List.length W.largeHeads
    let f := fun i => W.labels (label i).val
    have ah (i) : f (ao i) = (W.D.row d' i).1 := by
      rw [mapped_head D W.D d d' W.labels W.smallHeads]
      exact congrArg W.labels (by simpa [CycleBlocks.row] using da (Fin.cast d.symm i))
    have bh (i) : f (bo i) = (W.E.row e' i).1 := by
      rw [mapped_head E W.E e e' W.labels W.largeHeads]
      exact congrArg W.labels (by simpa [CycleBlocks.row] using eb (Fin.cast e.symm i))
    let rs := fun i => (W.D.row d' i).2
    let bs := fun i => (W.E.row e' i).2
    have ints : (∑ i, (rs i : Multiset (Fin n))) + ∑ i, (bs i : Multiset (Fin n)) =
        ((W.D.privateWord ++ W.E.privateWord : List _) : Multiset _) := by
      rw [W.D.row_private d',W.E.row_private e']; rfl
    have priv : Disjoint J.val ((∑ i, (rs i : Multiset (Fin n))) + ∑ i, (bs i : Multiset (Fin n))) := by
      rw [ints]
      apply Multiset.disjoint_left.mpr
      intro z hz mem
      rcases List.mem_append.mp (show z ∈ W.D.privateWord ++ W.E.privateWord from mem) with h|h
      · exact (W.D.private_vertex z h).2 hz
      · exact (W.E.private_vertex z h).2 hz
    have packed := (decomposes_iff_covered _).mp W.full
    obtain ⟨C,full,len⟩ := realize_orders ao bo f red Z rs bs
      (W.D.row_lengths d' red W.smallBins) (W.E.row_lengths e' Z W.largeBins)
      J.val J.nodup (by simpa only [ah] using W.D.row_degrees d' Finset.inter_subset_left)
      (by simpa only [bh] using W.E.row_degrees e' Finset.inter_subset_right)
      (ints ▸ both_private_nodup W.D W.E) priv W.packing (by
        simp only [ah,bh,rs,bs,←W.D.row_edges d',←W.E.row_edges e']
        simp only [covered,cons_bind] at packed ⊢; convert packed using 1; ac_rfl)
      T degree conn other target
    have a : A.length = (s+1)+red.card := by simpa [red,d] using D.length_bins
    have b : B.length = (s+1)+Z.card := by
      have count := congrArg Multiset.card W.largeBins
      have sum := W.E.length_bins
      have bl := W.lenLarge
      rw [W.E.numbered_from_bins e'] at count
      simp only [card_map] at count
      omega
    refine ⟨C,(decomposes_iff_covered _).mpr full,?_⟩
    rw [a,b,←W.lenPacking]; exact len

end OMA.AlspachSwitch
end



section
/- # Recording an ancestor list by multiplicities and its one optional intermediate length -/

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

section
/- # Partitioning the vertex interval into prescribed blocks -/

namespace TwoHams

abbrev Tile := ℕ × ℕ

def Tile.contains (z : Tile) (p : ℕ) : Prop := z.1 ≤ p ∧ p < z.1+z.2

/-- Place the requested lengths consecutively. Each vertex in the interval
belongs to exactly one block, including when lengths have multiplicity. -/
theorem lay_blocks (m : Multiset ℕ) (lo : ∀ k ∈ m, 3 ≤ k) (b : ℕ) :
    ∃ B : Finset Tile, B.val.map Prod.snd = m ∧
      (∀ z ∈ B, b ≤ z.1 ∧ 3 ≤ z.2 ∧ z.1+z.2 ≤ b+m.sum) ∧
      ∀ p, b ≤ p → p < b+m.sum → ∃! z, z ∈ B ∧ z.contains p := by
  induction m using Multiset.induction_on generalizing b with
  | empty => exact ⟨∅,rfl,by simp,by simp⟩
  | cons k m ih =>
    have hk := lo k (Multiset.mem_cons_self ..)
    obtain ⟨B, lengths, bounds, cover⟩ :=
      ih (fun j hj => lo j (Multiset.mem_cons_of_mem hj)) (b+k)
    have fresh : (b,k) ∉ B := fun h => by have := (bounds _ h).1; dsimp at this; omega
    refine ⟨insert (b,k) B,?_,?_,?_⟩
    · rw [Finset.insert_val_of_notMem fresh,Multiset.map_cons,lengths]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · simp [hk]
      · obtain ⟨a,c,d⟩ := bounds z hz
        simp only [Multiset.sum_cons]
        omega
    · intro p hp hp'
      simp only [Multiset.sum_cons] at hp'
      by_cases lt : p < b+k
      · refine ⟨(b,k),⟨Finset.mem_insert_self ..,hp,lt⟩,?_⟩
        rintro z ⟨hz,inside⟩
        rcases Finset.mem_insert.mp hz with h|hz
        · exact h
        · have := (bounds z hz).1
          have := inside.1
          omega
      · obtain ⟨z,⟨hz,he⟩,unique⟩ := cover p (by omega) (by omega)
        refine ⟨z,⟨Finset.mem_insert_of_mem hz,he⟩,?_⟩
        rintro u ⟨hu,inside⟩
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact (lt inside.2).elim
        · exact unique u ⟨hu,inside⟩

end TwoHams
end

section
/- # Local tests for starts of blocks in the cyclic order -/

namespace TwoHams

structure Tiling (n : ℕ) where
  tiles : Finset Tile
  bounds : ∀ z ∈ tiles, 3 ≤ z.2 ∧ z.1+z.2 ≤ n
  cover : ∀ p < n, ∃! z, z ∈ tiles ∧ z.contains p

namespace Tiling

variable {n : ℕ} [NeZero n] (T : Tiling n)

def cut (p : Fin n) := ∃ z ∈ T.tiles, z.1 = p.val

omit [NeZero n] in
theorem cut_iff {z : Tile} (hz : z ∈ T.tiles) {p : Fin n} (hp : z.contains p.val) :
    T.cut p ↔ z.1 = p.val := by
  refine ⟨?_,fun h => ⟨z,hz,h⟩⟩
  rintro ⟨w,hw,eq⟩
  have wb := T.bounds w hw
  have inside : w.contains p.val := by unfold Tile.contains; omega
  have same := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨hw,inside⟩) ⟨hz,hp⟩
  exact same ▸ eq

private theorem next_val (hn : 3 ≤ n) (p : Fin n) :
    (p+1).val = if p.val+1 < n then p.val+1 else 0 := by
  have one : (1 : Fin n).val = 1 := by
    change 1%n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add_eq_ite,one]
  split_ifs <;> have := p.isLt <;> omega

theorem cut_next (hn : 3 ≤ n) {z : Tile} (hz : z ∈ T.tiles) {p : Fin n}
    (hp : z.contains p.val) : T.cut (p+1) ↔ p.val+1 = z.1+z.2 := by
  have zb := T.bounds z hz
  obtain ⟨l,r⟩ := hp
  by_cases inner : p.val+1 < z.1+z.2
  · have v : (p+1).val = p.val+1 := by rw [next_val hn,if_pos (by omega)]
    rw [T.cut_iff hz (show z.contains (p+1).val from ⟨by omega,by omega⟩),v]
    omega
  · have last : p.val+1 = z.1+z.2 := by omega
    refine iff_of_true ?_ last
    obtain ⟨w,⟨hw,wl,wr⟩,_⟩ := T.cover (p+1).val (p+1).isLt
    refine ⟨w,hw,?_⟩
    rw [next_val hn] at wl wr ⊢
    split_ifs at wl wr ⊢ with h
    · by_contra ne
      have both : w.contains p.val := ⟨by omega,by omega⟩
      have same := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨hw,both⟩)
        (show z ∈ T.tiles ∧ z.contains p.val from ⟨hz,l,r⟩)
      subst w
      omega
    · omega

theorem cut_two (hn : 3 ≤ n) {z : Tile} (hz : z ∈ T.tiles) {p : Fin n}
    (hp : z.contains p.val) : T.cut (p+1+1) ↔ p.val+2 = z.1+z.2 := by
  have zb := T.bounds z hz
  have l := hp.1
  have r := hp.2
  by_cases inner : p.val+1 < z.1+z.2
  · have v : (p+1).val = p.val+1 := by rw [next_val hn,if_pos (by omega)]
    rw [T.cut_next hn hz (show z.contains (p+1).val from ⟨by omega,by omega⟩),v]
  · have cut1 := (T.cut_next hn hz hp).mpr (by omega)
    obtain ⟨w,hw,eq⟩ := cut1
    have wb := T.bounds w hw
    have inside : w.contains (p+1).val := ⟨by omega,by omega⟩
    rw [T.cut_next hn hw inside]
    omega

theorem apart (hn : 3 ≤ n) (p : Fin n) (cut : T.cut p) : ¬ T.cut (p+1) ∧ ¬ T.cut (p+1+1) := by
  obtain ⟨z,⟨hz,inside⟩,_⟩ := T.cover p.val p.isLt
  have c := (T.cut_iff hz inside).mp cut
  have b := T.bounds z hz
  rw [T.cut_next hn hz inside,T.cut_two hn hz inside]
  omega

end Tiling
end TwoHams
end

section
/- # Joining decompositions of complementary circulants -/

open SimpleGraph AlspachConjecture

namespace TwoHams

/-- The circulant with the indicated natural-number jump lengths. -/
def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

/-- Lift a cycle along a spanning subgraph inclusion. -/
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

/-- Join decompositions when every edge of the ambient graph belongs to exactly one side. -/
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

section
/- # Cyclic development of a difference cycle

A starter contains one edge of each jump length. Its n translations cover the
circulant exactly once. Bounds on jumps rule out loops and antipodal edges.
-/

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

section
/- # Transport cycle decompositions along graph isomorphisms -/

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

section
/- # Hamilton decompositions for sets of jumps coprime to the order -/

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

/-- Disjoint short jump sets give edge-disjoint circulants. -/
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

section
/- # A cycle on a consecutive block of vertices

Visit the even vertices in increasing order, then the odd vertices in
decreasing order. The edges of length two stay inside the block, and the
two edges of length one occur at its ends.
-/

open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

/-- Each folded block supplies one cycle of its prescribed size. -/
theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

section
/- # Transporting cycle families into larger vertex sets -/

open SimpleGraph AlspachConjecture

namespace TwoHams

/-- An embedding transports a decomposition and leaves all vertices outside
its image isolated. -/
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

section
/- # The disjoint cycles on a tiling by folded blocks -/

open SimpleGraph Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n]

private def tileVertex (z : Tile) (i : Fin z.2) : Fin n := ↑(z.1+i.val)

private theorem tile_val {z : Tile} (room : z.1+z.2 ≤ n) (i : Fin z.2) :
    (tileVertex z i : Fin n).val = z.1+i.val :=
  Nat.mod_eq_of_lt (by have := i.isLt; omega)

private def embedding (z : Tile) (room : z.1+z.2 ≤ n) : Fin z.2 ↪ Fin n where
  toFun := tileVertex z
  inj' i j h := by
    have eq := congrArg Fin.val h
    rw [tile_val room,tile_val room] at eq
    exact Fin.ext (Nat.add_left_cancel eq)

private def tileGraph (n : ℕ) [NeZero n] (z : Tile) := (blockGraph z.2).map (tileVertex (n := n) z)

def Tile.uses (z : Tile) (p d : ℕ) : Prop :=
  z.contains p ∧ ((d = 1 ∧ (p = z.1 ∨ p+2 = z.1+z.2)) ∨ (d = 2 ∧ p+2 < z.1+z.2))

private theorem tile_edges {z : Tile} (sz : 3 ≤ z.2) (room : z.1+z.2 ≤ n) (e : Sym2 (Fin n)) :
    e ∈ (tileGraph n z).edgeSet ↔ ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
  let f := embedding z room
  change e ∈ ((blockGraph z.2).map f).edgeSet ↔ _
  rw [edgeSet_map,Set.mem_image]
  have v (i : Fin z.2) : (f i).val = z.1+i.val := tile_val room i
  have next (i j : Fin z.2) (d : ℕ) (eq : i.val+d = j.val) :
      s(f i,f j) = stepEdge (f i) d := by
    change s(tileVertex z i,tileVertex z j) = s(tileVertex z i,tileVertex z i + (d : Fin n))
    unfold tileVertex
    rw [← eq,← Nat.add_assoc,Nat.cast_add (z.1+i.val) d]
  have forward (i j : Fin z.2) (h : blockStep z.2 i.val j.val) :
      ∃ p d, s(f i,f j) = stepEdge p d ∧ z.uses p.val d := by
    have ii := i.isLt
    have jj := j.isLt
    rcases h with eq|⟨eq,ends⟩
    · refine ⟨f i,2,next i j 2 eq,?_,Or.inr ⟨rfl,?_⟩⟩
      · change z.1 ≤ (f i).val ∧ (f i).val < z.1+z.2
        rw [v]; omega
      · rw [v]; omega
    · refine ⟨f i,1,next i j 1 eq,?_,Or.inl ⟨rfl,?_⟩⟩
      · change z.1 ≤ (f i).val ∧ (f i).val < z.1+z.2
        rw [v]; omega
      · rw [v]; omega
  constructor
  · rintro ⟨u,hu,rfl⟩
    induction u using Sym2.ind with
    | h i j =>
      change blockStep z.2 i.val j.val ∨ blockStep z.2 j.val i.val at hu
      change ∃ p d, s(f i,f j) = stepEdge p d ∧ _
      rcases hu with h|h
      · exact forward i j h
      · rw [Sym2.eq_swap]; exact forward j i h
  · rintro ⟨p,d,rfl,⟨⟨lo,hi⟩,use⟩⟩
    let i : Fin z.2 := ⟨p.val-z.1,by omega⟩
    have bound : i.val+d < z.2 := by dsimp [i]; rcases use with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega
    let j : Fin z.2 := ⟨i.val+d,bound⟩
    have eq : f i = p := Fin.ext (by rw [v]; dsimp [i]; omega)
    refine ⟨s(i,j),?_,(next i j d rfl).trans (by rw [eq])⟩
    change blockStep z.2 i.val j.val ∨ _
    left
    dsimp [blockStep,j,i]
    rcases use with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega

theorem tile_cycles (hn : 5 ≤ n) (T : Tiling n) :
    ∃ G : SimpleGraph (Fin n), Realizes G (T.tiles.val.map Prod.snd) ∧
      ∀ e, e ∈ G.edgeSet ↔ ∃ z ∈ T.tiles, ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
  classical
  have general (B : Finset Tile) (sub : B ⊆ T.tiles) :
      ∃ G : SimpleGraph (Fin n), Realizes G (B.val.map Prod.snd) ∧
        ∀ e, e ∈ G.edgeSet ↔ ∃ z ∈ B, ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
    induction B using Finset.induction_on with
    | empty =>
      refine ⟨⊥,⟨0,?_,rfl⟩,by simp⟩
      intro e he
      simp at he
    | @insert z B fresh ih =>
      have hz := sub (Finset.mem_insert_self ..)
      obtain ⟨sz,room⟩ := T.bounds z hz
      obtain ⟨G,real,edges⟩ := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
      let H := tileGraph n z
      have hreal : Realizes H {z.2} := realizes_map (embedding z room) (folded_block_cycle z.2 sz)
      have hmem (e) : e ∈ H.edgeSet ↔ _ := tile_edges sz room e
      have separate (e) (he : e ∈ H.edgeSet) (ge : e ∈ G.edgeSet) : False := by
        obtain ⟨p,d,eq,inside,use⟩ := (hmem _).mp he
        obtain ⟨w,hw,q,b,eq',inside',use'⟩ := (edges _).mp ge
        have short (d : ℕ) (h : d = 1 ∨ d = 2) : 0 < d ∧ 2*d < n := by omega
        have pe := (step_unique (short d (by tauto)) (short b (by tauto)) (eq.symm.trans eq')).1
        subst q
        have wz := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨sub (Finset.mem_insert_of_mem hw),inside'⟩) ⟨hz,inside⟩
        exact fresh (wz ▸ hw)
      refine ⟨H ⊔ G,?_,?_⟩
      · rw [Finset.insert_val_of_notMem fresh,Multiset.map_cons,← Multiset.singleton_add]
        apply join le_sup_left le_sup_right _ hreal real
        intro e he
        rw [edgeSet_sup] at he
        change e ∈ H.edgeSet ∨ e ∈ G.edgeSet at he
        exact ⟨fun hg hh => separate _ hh hg,he.resolve_left⟩
      · intro e
        rw [edgeSet_sup]
        change (e ∈ H.edgeSet ∨ e ∈ G.edgeSet) ↔ _
        rw [hmem,edges]
        simp only [Finset.mem_insert]
        grind
  exact general _ Finset.Subset.rfl

end TwoHams
end

section
/- # The Hamilton cycle left by folded blocks

Exchange the vertices on either side of every block boundary in the
cyclic order. Distances of at least three between successive boundaries
make these exchanges disjoint.
-/

open SimpleGraph Fin.NatCast

namespace TwoHams

theorem boundary_hamilton {n : ℕ} [NeZero n] (hn : 5 ≤ n) (cut : Fin n → Prop)
    (apart : ∀ p, cut p → ¬ cut (p+1) ∧ ¬ cut (p+1+1)) :
    ∃ G : SimpleGraph (Fin n), Realizes G {n} ∧ ∀ e, e ∈ G.edgeSet ↔
      (∃ p, e = stepEdge p 1 ∧ ¬ cut p ∧ ¬ cut (p+1+1)) ∨
      (∃ p, e = stepEdge p 2 ∧ (cut (p+1) ∨ cut (p+1+1))) := by
  classical
  let f (p : Fin n) := if cut p then p-1 else if cut (p+1) then p+1 else p
  have invol : Function.Involutive f := by
    intro p
    by_cases c : cut p
    · have prev : ¬ cut (p-1) := fun h => (apart _ h).1 (by simpa using c)
      simp [f,c,prev]
    · by_cases s : cut (p+1) <;> simp [f,c,s]
  let F := invol.toPerm f
  let J := Circulant n {1}
  let G := J.map F
  have sh : Short n {1} := by
    intro d hd
    obtain rfl := Finset.mem_singleton.mp hd
    omega
  have edge (p : Fin n) : F.toEmbedding.sym2Map (stepEdge p 1) =
      if cut p then stepEdge (p-1) 2 else if cut (p+1+1) then stepEdge p 2 else stepEdge p 1 := by
    change s(f p,f (p+1)) = _
    have left (p : Fin n) : p-1+2 = p+1 := by rw [← one_add_one_eq_two,← add_assoc,sub_add_cancel]
    have right (p : Fin n) : p+1+1 = p+2 := by rw [add_assoc,one_add_one_eq_two]
    by_cases c : cut p
    · obtain ⟨s,t⟩ := apart _ c
      simp [f,stepEdge,c,s,t,left]
    · by_cases s : cut (p+1)
      · have t := (apart _ s).1
        simp [f,stepEdge,c,s,t]
      · by_cases t : cut (p+1+1)
        · simp [f,stepEdge,c,s,t]
          exact Or.inl (right p)
        · simp [f,stepEdge,c,s,t]
  refine ⟨G,relabel (Iso.map F J) (single_ham (by omega : 0 < 1 ∧ 2*1 < n) (Nat.coprime_one_left n)),?_⟩
  intro e
  change e ∈ (J.map F.toEmbedding).edgeSet ↔ _
  rw [edgeSet_map,Set.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff sh _).mp hu
    obtain rfl := Finset.mem_singleton.mp hd
    rw [edge]
    split_ifs with c t
    · exact Or.inr ⟨p-1,rfl,Or.inl (by simpa using c)⟩
    · exact Or.inr ⟨p,rfl,Or.inr t⟩
    · exact Or.inl ⟨p,rfl,c,t⟩
  · have source (p : Fin n) : stepEdge p 1 ∈ J.edgeSet :=
      (circulant_edge_iff sh _).mpr ⟨1,by simp,p,rfl⟩
    rintro (⟨p,rfl,c,t⟩ | ⟨p,rfl,s|t⟩)
    · exact ⟨_,source p,by simp [edge,c,t]⟩
    · exact ⟨_,source (p+1),by simp [edge,s]⟩
    · have c : ¬ cut p := fun h => (apart _ h).2 t
      exact ⟨_,source p,by simp [edge,c,t]⟩

end TwoHams
end

section
/- # Selection of the blocks moved from the complement into the small circulant -/

namespace TwoHams

/-- A block count is split into the number moved to the small side (upper case in
the proof) and the number left for the complement. The first three block types
have n cycles apiece, while a Hamilton block consists of one cycle. -/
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

section
/- # The partition of an ancestor list in Section 3 of Bryant–Horsley–Pettersson -/

namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

/-- All six conclusions of MsLemma in multiplicity form. For width five the
small list has at least one nontriangle. The middle entries are inherited. -/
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
  split : a = smallList n x y z l (middle n a) + bulk n t q r h
  sum_small : (smallList n x y z l (middle n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (middle n a).sum

end TwoHams
end

section
/- # Small circulants needed in the odd-order reduction -/

namespace TwoHams

/-- At widths 5 and 6, skip one difference so the sum of the jump lengths is even. -/
def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

def SmallConstruction (n : ℕ) [NeZero n] : Prop :=
  ∀ (w x y z : ℕ) (E : Multiset ℕ), 3 ≤ w → w ≤ 8 → 2*w+1 ≤ n →
    E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) → (w = 5 → 0 < y+z+E.sum) →
    (smallList n x y z 0 E).sum = w*n →
    Realizes (Circulant n (jumps w)) (smallList n x y z 0 E)

end TwoHams
end

section
/- # Prescribed cycles and one Hamilton cycle on jumps one and two -/

open SimpleGraph

namespace TwoHams

/-- The construction of Lemma S=12, valid at both odd and even orders. -/
theorem size_two {n : ℕ} [NeZero n] (hn : 5 ≤ n) (m : Multiset ℕ)
    (bounds : ∀ k ∈ m, 3 ≤ k ∧ k ≤ n) (total : m.sum = n) :
    Realizes (Circulant n (jumps 2)) (m+{n}) := by
  classical
  obtain ⟨B,lengths,bb,bc⟩ := lay_blocks m (fun k h => (bounds k h).1) 0
  let T : Tiling n := {
    tiles := B
    bounds z h := by simpa only [Nat.zero_add,total] using (bb z h).2
    cover p hp := bc p (Nat.zero_le _) (by simpa only [Nat.zero_add,total] using hp) }
  obtain ⟨G,gr,ge⟩ := tile_cycles hn T
  obtain ⟨H,hr,he⟩ := boundary_hamilton hn T.cut (T.apart (by omega))
  let F (p : Fin n) (d : ℕ) := (d = 1 ∧ (T.cut p ∨ T.cut (p+1+1))) ∨
    (d = 2 ∧ ¬ T.cut (p+1) ∧ ¬ T.cut (p+1+1))
  have test {z : Tile} (hz : z ∈ T.tiles) (p : Fin n) (hp : z.contains p.val) (d) :
      z.uses p.val d ↔ F p d := by
    dsimp only [F,Tile.uses]
    rw [T.cut_iff hz hp,T.cut_next (by omega) hz hp,T.cut_two (by omega) hz hp]
    have := hp.2
    grind
  have gf (e) : e ∈ G.edgeSet ↔ ∃ p d, e = stepEdge p d ∧ F p d := by
    rw [ge]
    constructor
    · rintro ⟨z,hz,p,d,rfl,h⟩
      exact ⟨p,d,rfl,(test hz p h.1 d).mp h⟩
    · rintro ⟨p,d,rfl,h⟩
      obtain ⟨z,⟨hz,hp⟩,_⟩ := T.cover _ p.isLt
      exact ⟨z,hz,p,d,rfl,(test hz p hp d).mpr h⟩
  let S : Finset ℕ := {1,2}
  have hS : jumps 2 = S := by decide
  rw [hS]
  have short : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fd (p d) (h : F p d) : d ∈ S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    dsimp only [F] at h
    tauto
  have decideH (p : Fin n) (d : ℕ) (hd : d ∈ S) :
      stepEdge p d ∈ H.edgeSet ↔ ¬ F p d := by
    rw [he]
    constructor
    · rintro (⟨q,eq,c,t⟩|⟨q,eq,h⟩)
      · obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short 1 (by decide)) eq
        simp [F,c,t]
      · obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short 2 (by decide)) eq
        dsimp only [F]
        tauto
    · intro h
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact Or.inl ⟨p,rfl,fun c => h (Or.inl ⟨rfl,Or.inl c⟩),fun c => h (Or.inl ⟨rfl,Or.inr c⟩)⟩
      · refine Or.inr ⟨p,rfl,?_⟩
        by_contra! no
        exact h (Or.inr ⟨rfl,no⟩)
  have gl : G ≤ Circulant n S := edgeSet_subset_edgeSet.mp fun e eg => by
    obtain ⟨p,d,rfl,h⟩ := (gf e).mp eg
    exact (circulant_edge_iff short _).mpr ⟨d,fd p d h,p,rfl⟩
  have hl : H ≤ Circulant n S := edgeSet_subset_edgeSet.mp fun e eh => by
    rcases (he e).mp eh with ⟨p,rfl,_⟩|⟨p,rfl,_⟩
    · exact (circulant_edge_iff short _).mpr ⟨1,by decide,p,rfl⟩
    · exact (circulant_edge_iff short _).mpr ⟨2,by decide,p,rfl⟩
  apply join gl hl _ (lengths ▸ gr) hr
  intro e ee
  obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short _).mp ee
  rw [decideH p d hd,gf]
  apply not_congr
  constructor
  · exact fun h => ⟨p,d,rfl,h⟩
  · rintro ⟨q,b,eq,h⟩
    obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short b (fd q b h)) eq
    exact h

end TwoHams
end

section
/- # Two connected edge colors on a pair of cyclic moves -/

open SimpleGraph AlspachConjecture

namespace TwoHams

theorem connected_two_regular {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (G : SimpleGraph X) (conn : ∀ x y, G.Reachable x y)
    (degree : ∀ x, (G.neighborSet x).ncard=2) : Realizes G {Fintype.card X} := by
  classical
  let x : X := Classical.choice inferInstance
  let cc := G.connectedComponentMk x
  have all (y : X) : y ∈ cc.supp := Quot.sound (conn y x)
  have cyc : G.IsCycles := fun {y} _ => degree y
  obtain ⟨p,hp,verts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (all x)
    (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have edge (e : Sym2 X) : e ∈ p.edges ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      exact hp.adj_toSubgraph_iff_of_isCycles cyc (verts ▸ all a) b
  have ef : p.edges.toFinset=G.edgeFinset := by ext e; simpa using edge e
  have card := congrArg Finset.card ef
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at card
  have hand := G.sum_degrees_eq_twice_card_edges
  have deg (v : X) : G.degree v=2 := by
    rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact degree v
  simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hand
  change Fintype.card X * 2 = 2 * G.edgeFinset.card at hand
  let c : Cycle G := ⟨x,p,hp⟩
  refine ⟨{c},?_,?_⟩
  · intro e he
    have h : e ∈ c.edges := (edge e).mpr (mem_edgeFinset.mp he)
    change (Multiset.filter _ {c}).card=1
    rw [Multiset.filter_singleton,if_pos h,Multiset.card_singleton]
  · simp only [lengths,Multiset.map_singleton,Multiset.singleton_inj]
    change p.length=Fintype.card X
    omega

namespace Cayley

variable {X : Type*}

/-- A move has a single orbit when its invariant predicates are constant. -/
def OneOrbit (a : Equiv.Perm X) : Prop :=
  ∀ (P : X → Prop), (∀ x, P x ↔ P (a x)) → ∀ x y, P x ↔ P y

theorem OneOrbit.forward [Finite X] {a : Equiv.Perm X} (o : OneOrbit a)
    {P : X → Prop} (step : ∀ x, P x → P (a x)) {x : X} (start : P x) (y : X) : P y := by
  let f (z : Subtype P) : Subtype P := ⟨a z.val,step _ z.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  have rev (z : X) (h : P (a z)) : P z := by
    obtain ⟨v,eq⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a z,h⟩
    exact a.injective (congrArg Subtype.val eq) ▸ v.property
  exact (o P (fun z => ⟨step z,rev z⟩) x y).mp start

theorem OneOrbit.symm {a : Equiv.Perm X} (o : OneOrbit a) : OneOrbit a.symm :=
  fun P s => o P (fun x => by simpa using (s (a x)).symm)

def bit (b : Bool) := if b then 1 else 0

structure Coloring (a b : Equiv.Perm X) where
  ca : X → Bool
  cb : X → Bool
  degree : ∀ x, bit (ca x)+bit (ca (a.symm x))+bit (cb x)+bit (cb (b.symm x))=2
  spans : ∀ (k : Bool) (P : X → Prop), (∀ x, ca x=k → (P x ↔ P (a x))) →
    (∀ x, cb x=k → (P x ↔ P (b x))) → ∀ x y, P x ↔ P y

end Cayley
end TwoHams
end

section
/- # Lifting a Hamilton coloring across two new columns

This is the insertion in Lemma 1 of Bermond, Favaron and Mahéo. The
boundary matching is read cyclically by the move u. Between successive
edges of one color, that color runs along both new columns and crosses
between them just before the next boundary edge of that color.
-/

namespace TwoHams.Cayley

variable {Y : Type*}

def incoming (r : ℕ) (tw : Equiv.Perm Y) (h : ℕ → Y → Bool) (i : ℕ) (y : Y) :=
  if i=0 then h (r-1) (tw.symm y) else h (i-1) y

structure Sheet (r : ℕ) (u tw : Equiv.Perm Y) where
  h : ℕ → Y → Bool
  v : ℕ → Y → Bool
  degree : ∀ i < r, ∀ y, bit (h i y)+bit (incoming r tw h i y)+bit (v i y)+bit (v i (u.symm y))=2
  seam : ∀ k, ∃ y, h (r-1) y=k
  spans : ∀ k (P : ℕ → Y → Prop),
    (∀ i y, i+1<r → h i y=k → (P i y ↔ P (i+1) y)) →
    (∀ y, h (r-1) y=k → (P (r-1) y ↔ P 0 (tw y))) →
    (∀ i<r, ∀ y, v i y=k → (P i y ↔ P i (u y))) →
    ∀ i<r, ∀ j<r, ∀ x y, P i x ↔ P j y

theorem Sheet.extend [Finite Y] {r : ℕ} {u tw : Equiv.Perm Y} (S : Sheet r u tw)
    (hr : 0<r) (orbit : OneOrbit u) :
    ∃ T : Sheet (r+2) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  let cut := S.h (r-1)
  let H i y := if i<r then S.h i y else if i=r then cut (u y) else cut y
  let V i y := if i<r then S.v i y else !(cut (u y))
  have balance (i) (hi : i<r+2) (y) :
      bit (H i y)+bit (incoming (r+2) tw H i y)+bit (V i y)+bit (V i (u.symm y))=2 := by
    by_cases old : i<r
    · have prev : incoming (r+2) tw H i y = incoming r tw S.h i y := by
        unfold incoming
        split
        · simp [H,cut]
        · simp [H,show i-1<r by omega]
      simpa only [H,V,if_pos old,prev] using S.degree i old y
    · rcases (show i=r ∨ i=r+1 by omega) with e|e
      · subst i
        simp [H,V,incoming,show r≠0 by omega,show r-1<r by omega,show S.h (r-1) = cut from rfl]
        cases cut (u y) <;> cases cut y <;> decide
      · subst i
        simp [H,V,incoming]
        cases cut (u y) <;> cases cut y <;> decide
  refine ⟨⟨H,V,balance,?_,?_⟩,fun i hi y => if_pos hi⟩
  · simpa [H,cut] using S.seam
  · intro k P hor wrap ver
    have anchor (y) (hy : cut y=k) : P (r-1) y ↔ P r y := by
      have := hor (r-1) y (by omega) (by simpa [H,show r-1<r by omega] using hy)
      simpa [show r-1+1=r by omega] using this
    have cross (y) (hy : cut (u y)=k) : P r y ↔ P (r+1) y :=
      hor r y (by omega) (by simpa [H] using hy)
    have rails (i) (hi : i=r ∨ i=r+1) (y) (c : cut (u y) ≠ k) : P i y ↔ P i (u y) :=
      ver i (by omega) y (by
        simp only [V,if_neg (show ¬ i<r by omega)]
        cases k <;> cases h : cut (u y) <;> simp_all)
    obtain ⟨z,hz⟩ := S.seam k
    change cut z=k at hz
    have parallel (y) : P r y ↔ P (r+1) y := by
      let E (v : Y) := P r v ↔ P (r+1) v
      have back (v) (eq : E v) : E (u.symm v) := by
        by_cases c : cut (u (u.symm v))=k
        · exact cross _ c
        · have l := rails r (Or.inl rfl) (u.symm v) c
          have rr := rails (r+1) (Or.inr rfl) (u.symm v) c
          simp only [Equiv.apply_symm_apply] at l rr
          exact l.trans (eq.trans rr.symm)
      exact orbit.symm.forward back (x:=u.symm z) (cross _ (by simpa using hz)) y
    have old (i) (hi : i<r) (y) : P i y ↔ P 0 z := by
      apply S.spans k P _ _ _ i hi 0 hr y z
      · intro j v hj c
        exact hor j v (by omega) (by simpa [H,show j<r by omega] using c)
      · intro v c
        have right := wrap v (by simpa [H,cut] using c)
        exact (anchor v c).trans ((parallel v).trans (by simpa using right))
      · intro j hj v c
        exact ver j (by omega) v (by simpa [V,hj] using c)
    have inner (y) : P r y ↔ P 0 z := by
      let E (v : Y) := P r v ↔ P 0 z
      have advance (v) (eq : E v) : E (u v) := by
        by_cases c : cut (u v)=k
        · exact (anchor _ c).symm.trans (old _ (by omega) _)
        · exact (rails r (Or.inl rfl) v c).symm.trans eq
      exact orbit.forward advance ((anchor z hz).symm.trans (old _ (by omega) z)) y
    have all (i) (hi : i<r+2) (y) : P i y ↔ P 0 z := by
      by_cases low : i<r
      · exact old i low y
      · rcases (show i=r ∨ i=r+1 by omega) with rfl|rfl
        · exact inner y
        · exact (parallel y).symm.trans (inner y)
    intro i hi j hj x y
    exact (all i hi x).trans (all j hj y).symm

end TwoHams.Cayley
end

section
/- # Cyclic layers with a twist on the last matching -/

namespace TwoHams.Cayley

variable {X : Type*}

def layer (r : ℕ) (hr : 0<r) (tw : Equiv.Perm X) : Equiv.Perm (Fin r × X) where
  toFun p := if h : p.1.val+1<r then (⟨p.1.val+1,h⟩,p.2) else (⟨0,hr⟩,tw p.2)
  invFun p := if h : 0<p.1.val then (⟨p.1.val-1,by omega⟩,p.2) else (⟨r-1,by omega⟩,tw.symm p.2)
  left_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : i+1<r
    · simp [h]
    · simp [h,show r-1=i by omega]
  right_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : 0 < i
    · simp [h,show i-1+1=i by omega,hi]
    · simp [show r-1+1=r by omega,show i=0 by omega]

def along (r : ℕ) (u : Equiv.Perm X) : Equiv.Perm (Fin r × X) := Equiv.prodCongr (Equiv.refl _) u

theorem layer_oneOrbit {r : ℕ} (hr : 0<r) {tw : Equiv.Perm X} (orb : OneOrbit tw) :
    OneOrbit (layer r hr tw) := by
  intro P step
  let z : Fin r := ⟨0,hr⟩
  have row (i : ℕ) (hi : i<r) (x : X) : P (⟨i,hi⟩,x) ↔ P (z,x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step (⟨i,by omega⟩,x)
      simpa only [layer,Equiv.coe_fn_mk,dif_pos hi] using e.symm.trans (ih (by omega))
  have s (x : X) : P (z,x) ↔ P (z,tw x) := by
    have e := step (⟨r-1,by omega⟩,x)
    simpa [layer,show r-1+1=r by omega,z] using (row _ (by omega) x).symm.trans e
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (row _ i.isLt x).trans ((orb _ s x y).trans (row _ j.isLt y).symm)

def Sheet.coloring {r : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw) :
    Coloring (layer r hr tw) (along r u) := by
  refine ⟨fun p => S.h p.1.val p.2,fun p => S.v p.1.val p.2,?_,?_⟩
  · rintro ⟨⟨i,hi⟩,x⟩
    have e := S.degree i hi x
    by_cases h : i=0
    · subst i
      simpa [layer,along,incoming] using e
    · simpa [layer,along,incoming,h,show 0 < i by omega] using e
  · intro k P hor ver
    let Q i x := ∀ hi : i<r, P (⟨i,hi⟩,x)
    have iffQ (i) (hi : i<r) (x) : Q i x ↔ P (⟨i,hi⟩,x) := ⟨fun e => e hi,fun e _ => e⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply (iffQ _ i.isLt x).symm.trans
    apply Iff.trans _ (iffQ _ j.isLt y)
    apply S.spans k Q _ _ _ _ i.isLt _ j.isLt x y
    · intro t x ht col
      rw [iffQ _ (by omega),iffQ _ ht]
      simpa [layer,ht] using hor (⟨t,by omega⟩,x) col
    · intro x col
      rw [iffQ _ (by omega),iffQ _ hr]
      simpa [layer,show r-1+1=r by omega] using hor (⟨r-1,by omega⟩,x) col
    · intro t ht x col
      rw [iffQ _ ht,iffQ _ ht]
      exact ver (⟨t,ht⟩,x) col

theorem Sheet.more [Finite X] {r s : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw)
    (orbit : OneOrbit u) (how : s=r+2*((s-r)/2)) :
    ∃ T : Sheet s u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  suffices ∀ k, ∃ T : Sheet (r+2*k) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y by
    exact how.symm ▸ this ((s-r)/2)
  intro k
  induction k with
  | zero => exact ⟨S,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := T.extend (by omega) orbit
    exact ⟨U,fun i hi y => (hU i (by omega) y).trans (hT i hi y)⟩

def Coloring.single {a b : Equiv.Perm X} (C : Coloring a b) (seam : ∀ k, ∃ x, C.ca x=k) :
    Sheet 1 b a where
  h _ := C.ca
  v _ := C.cb
  degree i hi x := by
    have e : i=0 := by omega
    simpa [e,incoming] using C.degree x
  seam := seam
  spans k P _ wrap ver i hi j hj x y := by
    have ei : i=0 := by omega
    have ej : j=0 := by omega
    subst i j
    exact C.spans k (P 0) wrap (ver 0 (by decide)) x y

def Coloring.swap {a b : Equiv.Perm X} (C : Coloring a b) : Coloring b a where
  ca := C.cb
  cb := C.ca
  degree x := by have := C.degree x; omega
  spans k P v h := C.spans k P h v

end TwoHams.Cayley
end

section
/- # A square switch on two spanning cyclic moves -/

namespace TwoHams.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem switch_connected (a b : Equiv.Perm X) (orb : OneOrbit a) (x : X)
    (P : X → Prop) (hor : ∀ y, y ≠ x → y ≠ b x → (P y ↔ P (a y)))
    (link : P x ↔ P (b x)) (y z : X) : P y ↔ P z := by
  let E v := P v ↔ P x
  have back (v : X) (hv : E v) : E (a.symm v) := by
    by_cases e : a.symm v = x
    · exact e ▸ Iff.rfl
    by_cases f : a.symm v = b x
    · exact f ▸ link.symm
    have h := hor _ e f
    simpa using h.trans (by simpa using hv : P (a (a.symm v)) ↔ P x)
  exact (orb.symm.forward back (x:=x) Iff.rfl y).trans (orb.symm.forward back (x:=x) Iff.rfl z).symm

omit [Finite X] in
private theorem two_sites (x y z : X) (h : x ≠ y) :
    bit (decide (z=x ∨ z=y)) = bit (decide (z=x))+bit (decide (z=y)) := by
  by_cases a : z=x <;> by_cases b : z=y <;> simp_all [bit]

private theorem opposite (p : Bool) : bit (!p) + bit p=1 := by cases p <;> rfl

/-- Both colors occur on each of the two types of edges. -/
theorem switched (a b : Equiv.Perm X) (oa : OneOrbit a) (ob : OneOrbit b) (x : X)
    (na : x ≠ a x) (nb : x ≠ b x) (comm : a (b x)=b (a x))
    (awayA : ∃ y, y ≠ x ∧ y ≠ a x) (awayB : ∃ y, y ≠ x ∧ y ≠ b x) :
    ∃ C : Coloring a b, (∀ k, ∃ y, C.ca y=k) ∧ (∀ k, ∃ y, C.cb y=k) := by
  let H y := !(decide (y=x ∨ y=b x))
  let V y := decide (y=x ∨ y=a x)
  refine ⟨⟨H,V,?_,?_⟩,?_,?_⟩
  · intro y
    have pre (f : Equiv.Perm X) (z) : f.symm y=z ↔ y=f z := by
      rw [← f.injective.eq_iff (a:=f.symm y) (b:=z),Equiv.apply_symm_apply]
    have f := opposite (decide (y=x ∨ y=b x))
    have g := opposite (decide (a.symm y=x ∨ a.symm y=b x))
    change bit (!(decide (y=x ∨ y=b x))) + bit (!(decide (a.symm y=x ∨ a.symm y=b x))) +
      bit (decide (y=x ∨ y=a x)) + bit (decide (b.symm y=x ∨ b.symm y=a x))=2
    simp only [pre,comm] at g ⊢
    rw [two_sites x (b x) y nb] at f
    rw [two_sites (a x) (b (a x)) y (by simpa [← comm] using nb)] at g
    rw [two_sites x (a x) y na,two_sites (b x) (b (a x)) y (by simpa using na)]
    omega
  · intro k P h v
    cases k
    · apply switch_connected b a ob x P
      · intro y hx ha
        exact v y (by simp [V,hx,ha])
      · exact h x (by simp [H])
    · apply switch_connected a b oa x P
      · intro y hx hb
        exact h y (by simp [H,hx,hb])
      · exact v x (by simp [V])
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,h,n⟩ := awayB
      exact ⟨y,by simp [H,h,n]⟩
  · intro k
    cases k
    · obtain ⟨y,h,n⟩ := awayA
      exact ⟨y,by simp [V,h,n]⟩
    · exact ⟨x,by simp [V]⟩

omit [DecidableEq X] in
theorem layered_coloring {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (C : Coloring a b) (ha : ∀ k, ∃ x, C.ca x=k) (hb : ∀ k, ∃ x, C.cb x=k)
    {r s : ℕ} (ro : Odd r) (so : Odd s) :
    ∃ _ : Coloring (layer s (by obtain ⟨i,hi⟩ := so; omega) (along r b))
      (along s (layer r (by obtain ⟨i,hi⟩ := ro; omega) a)), True := by
  obtain ⟨i,hi⟩ := ro
  obtain ⟨j,hj⟩ := so
  have hr : 0<r := by omega
  have hs : 0<s := by omega
  obtain ⟨T,keep⟩ := (C.single ha).more (by decide) ob (s:=r) (by omega)
  let D := T.coloring hr
  have bd (k) : ∃ p, D.swap.ca p=k := by
    obtain ⟨x,h⟩ := hb k
    exact ⟨(⟨0,hr⟩,x),(keep 0 (by decide) x).trans h⟩
  obtain ⟨U,_⟩ := (D.swap.single bd).more (by decide) (layer_oneOrbit hr oa) (s:=s) (by omega)
  exact ⟨U.coloring hs,trivial⟩

end TwoHams.Cayley
end

section
/- # Transporting a two-color decomposition between layer coordinates -/

namespace TwoHams.Cayley

variable {X Y : Type*}

def Coloring.pull {a b : Equiv.Perm X} {u v : Equiv.Perm Y} (C : Coloring u v) (f : X ≃ Y)
    (ha : ∀ x, f (a x)=u (f x)) (hb : ∀ x, f (b x)=v (f x)) : Coloring a b where
  ca x := C.ca (f x)
  cb x := C.cb (f x)
  degree x := by
    have back (g : Equiv.Perm X) (w : Equiv.Perm Y) (h : ∀ y, f (g y)=w (f y)) :
        f (g.symm x)=w.symm (f x) := by
      apply w.injective
      simpa using (h (g.symm x)).symm
    simpa [back a u ha,back b v hb] using C.degree (f x)
  spans k P h v' x y := by
    let Q y := P (f.symm y)
    have step (g : Equiv.Perm X) (w : Equiv.Perm Y) (c : Y → Bool)
        (eq : ∀ y, f (g y)=w (f y)) (s : ∀ y, c (f y)=k → (P y ↔ P (g y))) (z : Y)
        (hz : c z=k) : Q z ↔ Q (w z) := by
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Q,← eq] using s t hz
    simpa [Q] using C.spans k Q (step a u C.ca ha h) (step b v C.cb hb v') (f x) (f y)

def Coloring.toSheet {r : ℕ} (hr : 0<r) {tw u : Equiv.Perm X}
    (C : Coloring (layer r hr tw) (along r u))
    (seam : ∀ k, ∃ x, C.ca (⟨r-1,by omega⟩,x)=k) : Sheet r u tw where
  h i x := if h : i<r then C.ca (⟨i,h⟩,x) else false
  v i x := if h : i<r then C.cb (⟨i,h⟩,x) else false
  degree i hi x := by
    have d := C.degree (⟨i,hi⟩,x)
    by_cases e : i=0
    · subst i
      simpa [layer,along,incoming,hr,show r-1<r by omega] using d
    · simpa [layer,along,incoming,hi,e,show 0 < i by omega,show i-1<r by omega] using d
  seam := by simpa [show r-1<r by omega] using seam
  spans k P h wrap v i hi j hj x y := by
    apply C.spans k (fun p => P p.1.val p.2) _ _ (⟨i,hi⟩,x) (⟨j,hj⟩,y)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      by_cases e : i+1<r
      · simpa [layer,e] using h i z e (by simpa [hi] using col)
      · have last : i=r-1 := by omega
        subst i
        simpa [layer,e] using wrap z (by simpa [hi] using col)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      exact v i hi z (by simpa [hi] using col)

end TwoHams.Cayley
end

section
/- # The three-by-three starting torus -/

namespace TwoHams.Cayley

variable {X : Type*}

private def flip {r s : ℕ} : (Fin s × Fin r × X) ≃ (Fin r × Fin s × X) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transpose_first {r s : ℕ} (hs : 0<s) (b : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (layer s hs (along r b) p)=along r (layer s hs b) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i.val+1<s <;> simp [flip,layer,along,h]

private theorem transpose_second {r s : ℕ} (hr : 0<r) (a : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (along s (layer r hr a) p)=layer r hr (along s a) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : j.val+1<r <;> simp [flip,layer,along,h]

private def red (i j : ℕ) : Bool := decide ((i=0 ∧ j=2) ∨ i=1 ∨ (i=2 ∧ j=1))
private def blue (i j : ℕ) : Bool := decide ((i=0 ∧ j≠1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=2))

private def base [Subsingleton X] [Nonempty X] (a b : Equiv.Perm X) :
    Sheet 3 (layer 3 (by decide) b) (along 3 a) where
  h i p := red i p.1.val
  v i p := blue i p.1.val
  degree i hi p := by
    rcases p with ⟨j,x⟩
    interval_cases i <;> fin_cases j <;> rfl
  seam := by
    intro k
    let x : X := Classical.choice inferInstance
    cases k
    · exact ⟨(0,x),rfl⟩
    · exact ⟨(1,x),rfl⟩
  spans k P h wrap v i hi j hj x y := by
    let z : X := Classical.choice inferInstance
    have all (t : ℕ) (ht : t<3) (p : Fin 3 × X) : P t p ↔ P 0 (0,z) := by
      rcases p with ⟨q,w⟩
      obtain rfl : w=z := Subsingleton.elim _ _
      have az : a z=z := Subsingleton.elim _ _
      have bz : b z=z := Subsingleton.elim _ _
      cases k
      · have eh00 : P 0 (0,z) ↔ P 1 (0,z) := by exact h 0 (0,z) (by decide) rfl
        have eh01 : P 0 (1,z) ↔ P 1 (1,z) := by exact h 0 (1,z) (by decide) rfl
        have ev11 : P 1 (1,z) ↔ P 1 (2,z) := by exact v 1 (by decide) (1,z) rfl
        have ev12 : P 1 (2,z) ↔ P 1 (0,z) := by simpa [layer,bz] using v 1 (by decide) (2,z) rfl
        have eh20 : P 2 (0,z) ↔ P 0 (0,z) := by simpa [along,az] using wrap (0,z) rfl
        have ev20 : P 2 (0,z) ↔ P 2 (1,z) := by exact v 2 (by decide) (0,z) rfl
        have ev21 : P 2 (1,z) ↔ P 2 (2,z) := by exact v 2 (by decide) (1,z) rfl
        have eh22 : P 2 (2,z) ↔ P 0 (2,z) := by simpa [along,az] using wrap (2,z) rfl
        interval_cases t <;> fin_cases q
        · exact Iff.rfl
        · exact (eh01).trans ((ev11).trans ((ev12).trans (eh00.symm)))
        · exact (eh22.symm).trans ((ev21.symm).trans ((ev20.symm).trans (eh20)))
        · exact eh00.symm
        · exact (ev11).trans ((ev12).trans (eh00.symm))
        · exact (ev12).trans (eh00.symm)
        · exact eh20
        · exact (ev20.symm).trans (eh20)
        · exact (ev21.symm).trans ((ev20.symm).trans (eh20))
      · have ev00 : P 0 (0,z) ↔ P 0 (1,z) := by exact v 0 (by decide) (0,z) rfl
        have eh02 : P 0 (2,z) ↔ P 1 (2,z) := by exact h 0 (2,z) (by decide) rfl
        have ev02 : P 0 (2,z) ↔ P 0 (0,z) := by simpa [layer,bz] using v 0 (by decide) (2,z) rfl
        have ev10 : P 1 (0,z) ↔ P 1 (1,z) := by exact v 1 (by decide) (0,z) rfl
        have eh11 : P 1 (1,z) ↔ P 2 (1,z) := by exact h 1 (1,z) (by decide) rfl
        have eh12 : P 1 (2,z) ↔ P 2 (2,z) := by exact h 1 (2,z) (by decide) rfl
        have eh21 : P 2 (1,z) ↔ P 0 (1,z) := by simpa [along,az] using wrap (1,z) rfl
        have ev22 : P 2 (2,z) ↔ P 2 (0,z) := by simpa [layer,bz] using v 2 (by decide) (2,z) rfl
        interval_cases t <;> fin_cases q
        · exact Iff.rfl
        · exact ev00.symm
        · exact ev02
        · exact (ev10).trans ((eh11).trans ((eh21).trans (ev00.symm)))
        · exact (eh11).trans ((eh21).trans (ev00.symm))
        · exact (eh02.symm).trans (ev02)
        · exact (ev22.symm).trans ((eh12.symm).trans ((eh02.symm).trans (ev02)))
        · exact (eh21).trans (ev00.symm)
        · exact (eh12.symm).trans ((eh02.symm).trans (ev02))
    exact (all i hi x).trans (all j hj y).symm

theorem torus_coloring [Subsingleton X] [Nonempty X] [Finite X] (a b : Equiv.Perm X)
    (oa : OneOrbit a) (ob : OneOrbit b) {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (ro : Odd r) (so : Odd s) :
    Nonempty (Coloring (layer s (by omega) (along r b)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := ro
  obtain ⟨j,hj⟩ := so
  let S := base a b
  obtain ⟨T,keep⟩ := S.more (by decide) (layer_oneOrbit _ ob) (s:=r) (by omega)
  let D := ((T.coloring (by omega)).swap).pull flip (transpose_first _ b) (transpose_second _ a)
  have seam (k) : ∃ p, D.ca (⟨3-1,by decide⟩,p)=k := by
    let x : X := Classical.choice inferInstance
    cases k
    · exact ⟨(⟨1,by omega⟩,x),keep 1 (by decide) (2,x)⟩
    · exact ⟨(⟨0,by omega⟩,x),keep 0 (by decide) (2,x)⟩
  obtain ⟨U,_⟩ := (D.toSheet _ seam).more (by decide) (layer_oneOrbit _ oa) (s:=s) (by omega)
  exact ⟨U.coloring (by omega)⟩

end TwoHams.Cayley
end

section
/- # Coordinates for a cyclic group with two consecutive generators -/

namespace TwoHams.Cayley

open Fin.NatCast

def move {n : ℕ} [NeZero n] (d : ℕ) : Equiv.Perm (Fin n) where
  toFun x := x+(d : Fin n)
  invFun x := x-(d : Fin n)
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

theorem move_oneOrbit {n d : ℕ} [NeZero n] (hd : d.Coprime n) : OneOrbit (move (n:=n) d) := by
  have inj : Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
    intro x y he
    have mod : d*x.val ≡ d*y.val [MOD n] := by simpa [Nat.ModEq,Fin.val_mul] using congrArg Fin.val he
    exact Fin.ext ((mod.cancel_left_of_coprime hd.symm).eq_of_lt_of_lt x.isLt y.isLt)
  intro P step
  have atNat (i : ℕ) : P ((d : Fin n)*(i : Fin n)) ↔ P 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [move,mul_add] using (step ((d : Fin n)*(i : Fin n))).symm.trans ih
  have atFin (x : Fin n) : P x ↔ P 0 := by
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_surjective.mp inj) x
    simpa using atNat y.val
  intro x y
  exact (atFin x).trans (atFin y).symm

theorem fin_core_coloring {r s m a b : ℕ} [NeZero m] (ro : Odd r) (so : Odd s) (mo : Odd m)
    (ua : a.Coprime m) (ub : b.Coprime m) (base : m=1 → 3 ≤ r ∧ 3 ≤ s) :
    Nonempty (Coloring (layer s (by obtain ⟨i,hi⟩ := so; omega) (along r (move (n:=m) b)))
      (along s (layer r (by obtain ⟨i,hi⟩ := ro; omega) (move (n:=m) a)))) := by
  by_cases one : m=1
  · obtain ⟨hr,hs⟩ := base one
    subst m
    exact torus_coloring _ _ (move_oneOrbit ua) (move_oneOrbit ub) hr hs ro so
  have three : 3 ≤ m := by obtain ⟨i,hi⟩ := mo; omega
  have nonzero (d : ℕ) (u : d.Coprime m) : (0 : Fin m) ≠ move d 0 := by
    simp only [move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin m)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [u.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away (y : Fin m) : ∃ z, z ≠ 0 ∧ z ≠ y := by
    let S : Finset (Fin m) := {0,y}
    have h : S.card < (Finset.univ : Finset (Fin m)).card := by
      have := Finset.card_insert_le (0 : Fin m) {y}
      simpa [S] using (show (insert (0 : Fin m) {y} : Finset (Fin m)).card < m by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨C,ha,hb⟩ := switched (move a) (move b) (move_oneOrbit ua) (move_oneOrbit ub) 0
    (nonzero a ua) (nonzero b ub) (by simp [move,add_comm]) (away _) (away _)
  exact ⟨(layered_coloring (move_oneOrbit ua) (move_oneOrbit ub) C ha hb ro so).choose⟩

/-- A layer coordinate advances by the corresponding generator, including at the wrap. -/
theorem coordinate_equiv {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0<r) (hs : 0<s)
    (order : r*s*m=n) (da : s*a=d) (db : r*b=d+1) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p)=move (d+1) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p)=move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r*s*z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z+(v : Fin m))=scale z+((r*s*v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val+v [MOD m] := by simp [move,Fin.val_add,Nat.ModEq]
    have cong := mod.mul_left' (r*s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add,← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u*v : ℕ) : Fin n)=(u : Fin n)*(v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n)*↑(d+1) +
    (p.2.1.val : Fin n)*↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p)=move (d+1) (F p) := by
    rcases p with ⟨⟨j,hj⟩,i,z⟩
    by_cases h : j+1<s
    · simp [F,layer,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*b=(j+1)*(d+1) := by rw [← db,show j+1=s by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p)=move d (F p) := by
    rcases p with ⟨j,⟨i,hi⟩,z⟩
    by_cases h : i+1<r
    · simp [F,layer,along,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*a=(i+1)*d := by rw [← da,show i+1=r by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p=x
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      obtain ⟨p,rfl⟩ := mem
      let A := along s (layer r hr (move (n:=m) a))
      refine ⟨layer s hs (along r (move b)) (A.symm p),?_⟩
      have eq := u (A.symm p)
      change F (A (A.symm p))=move d (F (A.symm p)) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [v,eq]
      simp [move,add_assoc]
    let p : Fin s × Fin r × Fin m := (⟨0,hs⟩,⟨0,hr⟩,0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij,v,u⟩

end TwoHams.Cayley
end

section
/- # Reading the two Hamilton cycles from a coloring -/

open SimpleGraph

namespace TwoHams.Cayley

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a b : Equiv.Perm X}

private def adjacentList (a b : Equiv.Perm X) (x : X) : List X := [a x,a.symm x,b x,b.symm x]

private def colored (C : Coloring a b) (k : Bool) := SimpleGraph.fromRel
  (fun x y => (a x=y ∧ C.ca x=k) ∨ (b x=y ∧ C.cb x=k))

private def adjacentColors (C : Coloring a b) (x : X) : List (X × Bool) :=
  [(a x,C.ca x),(a.symm x,C.ca (a.symm x)),(b x,C.cb x),(b.symm x,C.cb (b.symm x))]

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem color_iff (C : Coloring a b) (k : Bool) (x y : X)
    (uniq : (adjacentList a b x).Nodup) :
    (colored C k).Adj x y ↔ (y,k) ∈ adjacentColors C x := by
  have pre (f : Equiv.Perm X) : f y=x ↔ y=f.symm x := by rw [← f.injective.eq_iff (a:=y) (b:=f.symm x),Equiv.apply_symm_apply]
  have fixed (f : Equiv.Perm X) (h : f x ≠ f.symm x) : f x ≠ x := by
    intro e
    have inv : x=f.symm x := by simpa using congrArg f.symm e
    exact h (e.trans inv)
  simp [adjacentList] at uniq
  have fa := fixed a uniq.1.1
  have fb := fixed b uniq.2.2
  have ba : a.symm x ≠ x := by intro e; exact fa (by simpa using (congrArg a e).symm)
  have bb : b.symm x ≠ x := by intro e; exact fb (by simpa using (congrArg b e).symm)
  simp only [colored,fromRel_adj,pre,adjacentColors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem color_cycle (C : Coloring a b) (unique : ∀ x, (adjacentList a b x).Nodup) (k : Bool) :
    Realizes (colored C k) {Fintype.card X} := by
  apply connected_two_regular
  · intro x y
    let G := colored C k
    have follow (v w : X) (e : G.Adj v w) : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
    apply (C.spans k (G.Reachable x) _ _ x y).mp Reachable.rfl
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
  · intro x
    let L := ((adjacentColors C x).filter (fun p => p.2==k)).map Prod.fst
    have nodup : L.Nodup := (unique x).sublist (List.filter_sublist.map Prod.fst)
    have eq : (colored C k).neighborSet x = (L.toFinset : Set X) := by
      ext y
      rw [mem_neighborSet,color_iff _ _ _ _ (unique x)]
      simp [L]
    have len : L.length=2 := by
      have d := C.degree x
      generalize ha : C.ca x=p at d ⊢
      dsimp [L,adjacentColors]
      rw [ha]
      cases p <;> cases h1 : C.ca (a.symm x) <;> cases h2 : C.cb x <;> cases h3 : C.cb (b.symm x) <;>
        cases k <;> simp_all [bit]
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,len]

theorem Coloring.realizes (C : Coloring a b) (G : SimpleGraph X)
    (unique : ∀ x, [a x,a.symm x,b x,b.symm x].Nodup)
    (covers : ∀ x y, G.Adj x y ↔ y ∈ [a x,a.symm x,b x,b.symm x]) :
    Realizes G (Multiset.replicate 2 (Fintype.card X)) := by
  have sub (k) : colored C k ≤ G := by
    intro x y h
    apply (covers x y).mpr
    change y ∈ (adjacentColors C x).map Prod.fst
    exact List.mem_map.mpr ⟨(y,k),(color_iff _ _ _ _ (unique x)).mp h,rfl⟩
  have result := join (sub false) (sub true) (a:=color_cycle C unique false) (b:=color_cycle C unique true)
  apply result
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    change (colored C true).Adj x y ↔ ¬ (colored C false).Adj x y
    rw [color_iff _ _ _ _ (unique x),color_iff _ _ _ _ (unique x)]
    have u := unique x
    have h := (covers x y).mp he
    simp [adjacentColors] at u h ⊢
    grind

end TwoHams.Cayley
end

section
/- # Developing signed difference triples into n edge-disjoint triangles -/

open SimpleGraph Fin.NatCast

namespace TwoHams

private def triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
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

end TwoHams
end

section
/- # Hamilton tails and concrete two-Hamilton families at prime orders -/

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

/-- The only nonunit input needed for a Hamilton tail is a two-Hamilton
decomposition for a pair of consecutive jumps. -/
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

section
/- # Two Hamilton cycles on successive short jumps

Write the order as r s m, where r and s are the gcds of the order
with the two generators. The m vertices in the common subgroup form
the core of a twisted grid. Odd orders allow the two sides to grow
from one or three by repeated insertions of two layers.
-/

open SimpleGraph Fin.NatCast

namespace TwoHams.Cayley

private theorem extraction {n d : ℕ} [NeZero n] (pos : 0<d) (room : 2*(d+1)<n)
    (C : Coloring (move (n:=n) (d+1)) (move d)) :
    Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := ((d+1 : ℕ) : Fin n)
  have noOpp (a b : ℕ) (positive : 0<a+b) (bound : a+b<n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have e : ((a+b : ℕ) : Fin n)=0 := by push_cast; rw [eq,neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp e
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p≠q := by
    intro e
    have ev := congrArg Fin.val e
    simp only [p,q,Fin.val_natCast,Nat.mod_eq_of_lt (show d<n by omega),Nat.mod_eq_of_lt (show d+1<n by omega)] at ev
    omega
  have unique (x : Fin n) : [x+q,x-q,x+p,x-p].Nodup := by
    have qq := noOpp (d+1) (d+1) (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d (d+1) (by omega) (by omega)
    have oq := noOpp (d+1) d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg,qq,pp,oq,pq.symm,op.symm]
  have cover (x y : Fin n) : (Circulant n {d,d+1}).Adj x y ↔ y ∈ [x+q,x-q,x+p,x-p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v<n) : (z-w).val=v ↔ z=w+(v : Fin n) := by
      rw [← show ((v : Fin n)).val=v from Nat.mod_eq_of_lt h,← Fin.ext_iff,sub_eq_iff_eq_add,add_comm,Fin.cast_val_eq_self]
    change (x≠y ∧ ((x-y).val ∈ ({d,d+1} : Finset ℕ) ∨ (y-x).val ∈ ({d,d+1} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,jump _ _ d (by omega),jump _ _ (d+1) (by omega),
      List.mem_cons,List.not_mem_nil,or_false,eq_sub_iff_add_eq]
    change (x≠y ∧ ((x=y+p ∨ x=y+q) ∨ (y=x+p ∨ y=x+q))) ↔ _
    have np : p≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd pos this; omega
    have nq : q≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd (by omega : 0<d+1) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d,d+1}) unique cover

theorem consecutive_hamilton {n : ℕ} [NeZero n] (odd : Odd n) : ConsecutivePairs n := by
  intro d pos room
  let r := (d+1).gcd n
  let s := d.gcd n
  have hr : 0<r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0<s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d+1 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa (by simp [Nat.Coprime])
  obtain ⟨m,order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m=0 := by omega
    rw [zero,Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  let a := d/s
  let b := (d+1)/r
  have da : s*a=d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r*b=d+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n/s
    rw [order,show r*s*m=r*m*s by ring,Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n/r
    rw [order,show r*s*m=s*m*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  have ro := odd.of_dvd_nat rn
  have so := odd.of_dvd_nat sn
  have mo := odd.of_dvd_nat (show m ∣ n from ⟨r*s,by rw [order,Nat.mul_comm m]⟩)
  have base (one : m=1) : 3 ≤ r ∧ 3 ≤ s := by
    have eq : n=r*s := by simpa [one] using order
    have st : s<n := lt_of_le_of_lt (Nat.le_of_dvd pos sa) (by omega)
    have rt : r<n := lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0<d+1) rb) (by omega)
    obtain ⟨i,hi⟩ := ro
    obtain ⟨j,hj⟩ := so
    constructor
    · by_contra! h
      have : r=1 := by omega
      simp [this] at eq
      omega
    · by_contra! h
      have : s=1 := by omega
      simp [this] at eq
      omega
  obtain ⟨C⟩ := fin_core_coloring ro so mo ua ub base
  obtain ⟨f,v,u⟩ := coordinate_equiv hr hs order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction pos room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
end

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

/-- Doubling on an odd cycle takes suitable consecutive pairs to pairs
differing by two, possibly reversing the signs of both jumps. -/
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



end TwoHams
end

section
namespace LongCycles
open SimpleGraph Multiset AlspachConjecture OMA.AlspachTransfer OMA.AlspachSwitch

theorem transfer {n s t : ℕ} {R : Multiset ℕ} (sum : n+2 ≤ s+t) (apart : s+2 ≤ t)
    (old : Realizes n (s ::ₘ t ::ₘ R)) : Realizes n ((s+1) ::ₘ (t-1) ::ₘ R) := by
  classical
  obtain ⟨C, full, lens⟩ := old
  obtain ⟨A, ha, la, rest⟩ := (map_eq_cons SimpleGraph.Cycle.length C _ _).mpr lens
  obtain ⟨B, hb, lb, rem⟩ := (map_eq_cons SimpleGraph.Cycle.length (C.erase A) _ _).mpr rest
  let P := (C.erase A).erase B
  have hd : Decomposes (A ::ₘ B ::ₘ P) := by
    simpa only [P, cons_erase hb, cons_erase ha] using full
  have hu := Finset.card_le_univ (vertices A ∪ vertices B)
  have hi := Finset.card_union_add_card_inter (vertices A) (vertices B)
  simp only [Fintype.card_fin, card_vertices, la, lb] at hu hi
  have rr : lengths P = R := rem
  simpa only [la, lb, rr] using equalise_cycles P A B hd (by omega) (by omega)

end LongCycles
end

section
/- Transfers to a prescribed multiset, keeping a common remainder. -/
namespace LongCycles
open Multiset OMA.AlspachTransfer

def Reach (n : ℕ) (X Y : Multiset ℕ) : Prop := ∀ R, Realizes n (X+R) → Realizes n (Y+R)

theorem Reach.combine {n X Y U V} (f : Reach n X Y) (g : Reach n U V) :
    Reach n (X+U) (Y+V) := by
  intro R h
  have first := f (U+R) (by simpa [add_assoc] using h)
  simpa [add_assoc,add_left_comm,add_comm] using g (Y+R) (by simpa [add_assoc,add_left_comm,add_comm] using first)

theorem ident (n) (X : Multiset ℕ) : Reach n X X := fun _ h => h

theorem pair {n s t u v : ℕ} (lo : s ≤ u) (mid : u ≤ v) (total : s+t=u+v)
    (meet : n+2 ≤ s+t) : Reach n ({s}+{t}) ({u}+{v}) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction e generalizing s t with
  | zero =>
    have e : t=v := by omega
    rw [e,Nat.add_zero]
    exact ident n _ 
  | succ e ih =>
    intro R h
    have one := transfer meet (by omega : s+2 ≤ t) (R := R) (by simpa [add_assoc] using h)
    have next := ih (s := s+1) (t := t-1) (by omega) (by omega) (by omega)
    simpa only [show s+1+e = s+(e+1) by omega] using
      next R (by simpa [add_assoc] using one)

theorem copies {n s t u v : ℕ} (cnt : ℕ) (step : Reach n ({s}+{t}) ({u}+{v})) :
    Reach n (replicate cnt s + replicate cnt t) (replicate cnt u + replicate cnt v) := by
  induction cnt with
  | zero => exact ident n _ 
  | succ d ih =>
    simpa [replicate_succ,← singleton_add,add_assoc,add_left_comm,add_comm] using step.combine ih

abbrev Coords := Multiset (ℕ × ℕ)
private def deficit (P : Coords) := (P.map (fun p => p.2-p.1)).sum

private theorem sumLe (P : Coords) (f g : ℕ × ℕ → ℕ) (h : ∀ p ∈ P, f p ≤ g p) :
    (P.map f).sum ≤ (P.map g).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons z W ih =>
    simp only [map_cons,sum_cons]
    exact Nat.add_le_add (h z (mem_cons_self ..)) (ih (fun y hy => h y (mem_cons_of_mem hy)))

private theorem sign (P : Coords) (f g : ℕ × ℕ → ℕ) (eq : (P.map f).sum = (P.map g).sum)
    (diff : ¬ ∀ p ∈ P, f p=g p) : ∃ p ∈ P, f p < g p := by
  by_contra! none
  apply diff
  intro p hp
  obtain ⟨S,rfl⟩ := exists_cons_of_mem hp
  have le := sumLe S g f (fun y hy => none y (mem_cons_of_mem hy))
  have ge := none p (mem_cons_self ..)
  simp only [map_cons,sum_cons] at eq
  omega

private theorem balanceCoords {n a b : ℕ} (bound : n+2 ≤ b+a) (ba : b ≤ a) (P : Coords)
    (valid : ∀ p ∈ P, b ≤ p.1 ∧ a ≤ p.2 ∧ (p.1 < p.2 → p.2 = a))
    (total : (P.map Prod.fst).sum = (P.map Prod.snd).sum) :
    Reach n (P.map Prod.fst) (P.map Prod.snd) := by
  classical
  by_cases fixed : ∀ p ∈ P, p.1 = p.2
  · rw [Multiset.map_congr rfl fixed]; exact ident n _
  obtain ⟨x,hx,lx⟩ := sign P Prod.fst Prod.snd total fixed
  obtain ⟨y,hy,ly⟩ := sign P Prod.snd Prod.fst total.symm (fun h => fixed (fun p hp => (h p hp).symm))
  have ne : y ≠ x := by rintro rfl; omega
  obtain ⟨S,rfl⟩ := exists_cons_of_mem hx
  obtain ⟨U,rfl⟩ := exists_cons_of_mem ((mem_cons.mp hy).resolve_left ne)
  obtain ⟨bx,ax,fx⟩ := valid x (mem_cons_self ..)
  obtain ⟨by',ay,fy⟩ := valid y (mem_cons_of_mem (mem_cons_self ..))
  have xx := fx lx
  let P' : Coords := (x.1+1,x.2) ::ₘ (y.1-1,y.2) ::ₘ U
  have dec : deficit P' < deficit (x ::ₘ y ::ₘ U) := by simp [P',deficit]; omega
  have rest := balanceCoords bound ba P' (by
    intro z hz
    rcases mem_cons.mp hz with rfl|hz
    · exact ⟨by omega,ax,fun _ => xx⟩
    rcases mem_cons.mp hz with rfl|hz
    · exact ⟨by omega,ay,by intro h; omega⟩
    exact valid _ (mem_cons_of_mem (mem_cons_of_mem hz))) (by
      simp only [P',map_cons,sum_cons] at total ⊢; omega)
  intro R h
  have step := transfer (n:=n) (s:=x.1) (t:=y.1) (R:=U.map Prod.fst+R) (by omega) (by omega)
  have next := rest R (by simpa only [P',map_cons,cons_add] using step (by simpa only [map_cons,cons_add] using h))
  simpa only [P',map_cons,cons_add] using next
termination_by deficit P

end LongCycles

namespace LongCycles
open Multiset OMA.AlspachTransfer
theorem finish {n a b i j c z : ℕ} {S : Multiset ℕ}
    (ab : n+2 ≤ b+a) (ac : a ≤ c) (bc : b ≤ a)
    (cz : c ≤ z) (len : S.card=i) (bd : ∀ x ∈ S, b ≤ x)
    (total : z+S.sum=c+i*a)
    (start : Realizes n (z ::ₘ (S+replicate j n))) :
    Realizes n (c ::ₘ (replicate i a + replicate j n)) := by
  let P : Coords := (z,c) ::ₘ S.map (fun x => (x,a))
  have src : P.map Prod.fst = z ::ₘ S := by simp [P, Multiset.map_map]
  have dst : P.map Prod.snd = c ::ₘ replicate i a := by simp [P, Multiset.map_map, len]
  have h := balanceCoords ab bc P (by
    intro p hp
    rcases mem_cons.mp hp with rfl|hp
    · exact ⟨by omega,ac,by intro h; omega⟩
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    exact ⟨bd _ hx,le_rfl,fun _ => rfl⟩) (by
      rw [src,dst]; simpa [sum_cons,sum_replicate] using total)
  rw [src,dst] at h
  simpa only [cons_add] using h (replicate j n) (by simpa only [cons_add] using start)
end LongCycles
end

section
/- Two disjoint copies of the square of a cycle supply prescribed tile lengths. -/
namespace LongCycles
open SimpleGraph Multiset TwoHams Fin.NatCast
private theorem pairAdj {n : ℕ} [NeZero n] (a b : ℕ)
    (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n) (x y : Fin n) :
    (Circulant n {a,b}).Adj x y ↔
      (x-y = ↑a ∨ x-y = ↑b) ∨ (y-x = ↑a ∨ y-x = ↑b) := by
  change (x ≠ y ∧ _) ↔ _
  have av : ((a : Fin n)).val = a := Nat.mod_eq_of_lt ha.2
  have bv : ((b : Fin n)).val = b := Nat.mod_eq_of_lt hb.2
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,av,bv]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp only [sub_self,Fin.val_zero] at h
  omega

theorem seed {n : ℕ} (odd : Odd n) (large : 17 < n) (X Y : Multiset ℕ)
    (hx : X.sum = n) (hy : Y.sum = n)
    (bx : ∀ k ∈ X, 3 ≤ k ∧ k ≤ n) (byy : ∀ k ∈ Y, 3 ≤ k ∧ k ≤ n) :
    Realizes (completeGraph (Fin n)) (X + Y + replicate (n/2-2) n) := by
  classical
  let : NeZero n := ⟨by omega⟩
  have small (M : Multiset ℕ) (hm : M.sum=n) (hb : ∀ k ∈ M, 3 ≤ k ∧ k ≤ n) :
      Realizes (Circulant n {1,2}) (M+{n}) := by
    simpa only [show jumps 2 = {1,2} from by decide] using size_two (by omega : 5 ≤ n) M hb hm
  let f (x : Fin n) := 4*x
  have unit : Nat.Coprime 4 n := by
    simpa using (Nat.coprime_two_left.mpr odd).pow_left 2
  have fi : Function.Injective f := by
    intro x y h
    have e : 4*x.val ≡ 4*y.val [MOD n] := by
      have := congrArg Fin.val h
      simpa [f,Nat.ModEq,Fin.val_mul,show (4 : Fin n).val = 4 from Nat.mod_eq_of_lt (show 4 < n by omega)] using this
    exact Fin.ext ((e.cancel_left_of_coprime unit.symm).eq_of_lt_of_lt x.isLt y.isLt)
  have mult : Circulant n {1,2} ≃g Circulant n {4,8} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
    map_rel_iff' := by
      intro x y
      change (Circulant n {4,8}).Adj (f x) (f y) ↔ _
      rw [pairAdj 4 8 (by omega) (by omega),pairAdj 1 2 (by omega) (by omega)]
      have diff (x y : Fin n) : f x - f y = f (x-y) := (mul_sub ..).symm
      have u : f 1 = 4 := by simp [f]
      have v : f 2 = 8 := by
        apply Fin.ext
        simp [f,Fin.val_mul,Nat.mod_eq_of_lt (show 4 < n by omega),
          Nat.mod_eq_of_lt (show 2 < n by omega),Nat.mod_eq_of_lt (show 8 < n by omega)]
      push_cast
      simp only [diff,←u,←v,fi.eq_iff] }
  have h1 := small X hx bx
  have h2 := relabel mult (small Y hy byy)
  have pairs := Cayley.consecutive_hamilton odd
  have h3 := distance_two_pair odd pairs 3 (by decide) (by omega)
  have h4 := pairs 6 (by decide) (by omega)
  have sh : Short n (Finset.Icc 1 8) := by
    intro k hk
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hk
    omega
  have incl (S : Finset ℕ) (hs : S ⊆ Finset.Icc 1 8) : Short n S := fun d hd => sh d (hs hd)
  have u := join_jumps (incl _ (by decide)) (by decide) h1 h2
  have v := join_jumps (incl _ (by decide)) (by decide) h3 h4
  have z := join_jumps (incl _ (by decide)) (by decide) u v
  rw [show ({1,2} ∪ {4,8} ∪ ({3,3+2} ∪ {6,6+1}) : Finset ℕ) = Finset.Icc 1 8 from by decide] at z
  have tail := hamTail_of_pairs odd pairs (w := 8) (h := n/2-8) (by omega)
  have eq : n/2-2 = 1+1+2+2+(n/2-8) := by omega
  rw [eq]
  simpa only [rep,replicate_add,replicate_one,add_comm,add_left_comm,add_assoc] using join_complement z tail
end LongCycles
end

section
/- Constructing the extremal length profile from tiled circulants. -/
namespace LongCycles
open Multiset OMA.AlspachTransfer
private def tiles (n r : ℕ) : Multiset ℕ := (n-3*r) ::ₘ replicate r 3

private theorem tiled {n : ℕ} (odd : Odd n) (large : 17 < n) {r s : ℕ}
    (hr : 3*r+3 ≤ n) (hs : 3*s+3 ≤ n) :
    Realizes n ({n-3*r}+{n-3*s}+replicate (r+s) 3 + replicate (n/2-2) n) := by
  have ok (u : ℕ) (h : 3*u+3 ≤ n) : (tiles n u).sum=n ∧ ∀ k∈tiles n u, 3 ≤ k ∧ k ≤ n := by
    constructor
    · simp [tiles,sum_replicate]; omega
    · intro k hk
      rcases mem_cons.mp hk with rfl|hk
      · omega
      · have := eq_of_mem_replicate hk; omega
  have X := ok r hr
  have Y := ok s hs
  obtain ⟨C,full,lens⟩ := seed odd large _ _ X.1 Y.1 X.2 Y.2
  have cast {p q : DecidableRel (SimpleGraph.completeGraph (Fin n)).Adj}
      (h : @AlspachConjecture.IsCycleDecomposition _ _ _ _ p C) :
      @AlspachConjecture.IsCycleDecomposition _ _ _ _ q C := (Subsingleton.elim p q) ▸ h
  refine ⟨C,cast full,?_⟩
  simpa [tiles,←singleton_add,replicate_add,add_assoc,add_left_comm,add_comm] using lens

private def halves (m d : ℕ) := replicate d (m+1) + replicate d (m+3)

private theorem liftTris {n m : ℕ} (hn : n=2*m+1) (large : 17 < n) (d : ℕ) :
    Reach n (replicate d 3 + replicate d n) (halves m d) := by
  apply copies
  apply pair <;> omega

private theorem fill {m d n a j i c z : ℕ} (E : Multiset ℕ) (hn : n=2*m+1) (ha : a=m+3)
    (ac : a ≤ c) (cz : c ≤ z) (bd : ∀ x∈E, m ≤ x)
    (len : 2*d+E.card=i) (total : z + d*(m+1)+d*(m+3)+E.sum=c+i*a)
    (start : Realizes n (halves m d + E + {z} + replicate j n)) :
    Realizes n (c ::ₘ (replicate i a + replicate j n)) := by
  apply finish (a:=a) (b:=m) (S:=halves m d + E) (z:=z) (by omega) ac (by omega) cz
  · simp [halves]; omega
  · intro x hx
    simp only [halves,mem_add] at hx
    rcases hx with (h|h)|h
    · have := eq_of_mem_replicate h; omega
    · have := eq_of_mem_replicate h; omega
    · exact bd x h
  · simpa [halves,sum_replicate,add_assoc] using total
  · simpa [←singleton_add,add_assoc,add_comm,add_left_comm] using start

private theorem liftOne {n m x : ℕ} (hn : n=2*m+1) (xl : 3 ≤ x) (_xh : x ≤ n) :
    ∃ u v, m ≤ u ∧ m ≤ v ∧ u+v=x+n ∧ (x < m → u=m) ∧ (m ≤ x → v=n) ∧
      Reach n ({x}+{n}) ({u}+{v}) := by
  by_cases h : m ≤ x
  · exact ⟨x,n,h,by omega,rfl,by omega,fun _ => rfl,ident n _⟩
  · exact ⟨m,x+n-m,by omega,by omega,by omega,fun _ => rfl,by omega,pair (by omega) (by omega) (by omega) (by omega)⟩

set_option maxHeartbeats 1000000 in
theorem construct {n i j c : ℕ} (odd : Odd n) (large : 17 < n)
    (ac : (n+5)/2 ≤ c) (cn : c < n) (budget : c+i*((n+5)/2)+j*n=n.choose 2) :
    Realizes n (c ::ₘ (replicate i ((n+5)/2) + replicate j n)) := by
  obtain ⟨m,hn⟩ := odd
  have half : n/2=m := by omega
  have ha : (n+5)/2=m+3 := by omega
  rw [TwoHams.choose_two_odd ⟨m,hn⟩,half,ha] at budget
  rw [ha] at ac ⊢
  have hcnt : m < i+j+1 := by
    by_contra! h
    have := Nat.mul_le_mul_right n h
    nlinarith [Nat.mul_le_mul_left i (show m+3 ≤ n by omega)]
  let d := i+j+1-m
  have dc : m+d=i+j+1 := by dsimp [d];omega
  have dk : j+d < m := by
    by_contra! h
    have h' : 2*m ≤ i+2*j+1 := by omega
    have := Nat.mul_le_mul_right (m+3) h'
    have jle : j < m := by
      by_contra! bad
      nlinarith [Nat.mul_le_mul_right n (show m ≤ j by omega)]
    nlinarith [Nat.mul_lt_mul_of_pos_right jle (by decide : 0 < 5), congrArg (fun z : ℕ => m*z) hn, congrArg (fun z : ℕ => j*z) hn]
  let k := m-(j+d)
  have kc : j+d+k=m := by dsimp [k];omega
  have eq : c+5*d=(m+3)+k*(m-2) := by
    have hsub : m-2+2=m := by omega
    nlinarith only [budget,congrArg (fun z : ℕ => z*n) kc,congrArg (fun z : ℕ => z*(m+3)) dc,
      congrArg (fun z : ℕ => z*(m+3)) kc,congrArg (fun z : ℕ => d*z) hn,
      congrArg (fun z : ℕ => k*z) hn,congrArg (fun z : ℕ => k*z) hsub]
  have reserve : c+i*(m+3)+3*d=d*(m+1)+d*(m+3)+k*n := by
    nlinarith only [budget,congrArg (fun z : ℕ => z*n) kc,congrArg (fun z : ℕ => d*z) hn]
  have dpos : 0 < d := by omega
  have kpos : 0 < k := by omega
  have dlo : d+3 ≤ m := by
    by_cases h : 3 ≤ k
    · omega
    · have := Nat.mul_le_mul_right (m-2) (show k ≤ 2 by omega)
      omega
  let r := min d ((n-3)/3)
  let s := d-r
  have rlim : 3*r+3 ≤ n := by dsimp [r];omega
  have split : r+s=d := by dsimp [s,r];omega
  have slim : 3*s+m ≤ n := by dsimp [s,r];omega
  let x := n-3*r
  let y := n-3*s
  have xeq : x+3*r=n := by dsimp [x];omega
  have yeq : y+3*s=n := by dsimp [y];omega
  have start := tiled ⟨m,hn⟩ large rlim (by omega : 3*s+3 ≤ n)
  change Realizes n ({x}+{y}+replicate (r+s) 3+replicate (n/2-2) n) at start
  rw [split,half] at start
  have moved := liftTris hn large d
  by_cases zero : s=0
  · have yn : y=n := by omega
    rw [yn] at start
    have cnt : m-2+1=d+(k-1)+j := by omega
    have hstart : Realizes n (replicate d 3+replicate d n+
        ({x}+replicate (k-1) n+replicate j n)) := by
      have repEq := congrArg (fun z => replicate z n) cnt
      simp only [replicate_add,replicate_one] at repEq
      have tmp : Realizes n ((replicate (m-2) n + {n}) + ({x}+replicate d 3)) := by
        simpa only [add_assoc,add_comm,add_left_comm] using start
      rw [repEq] at tmp
      simpa only [add_assoc,add_comm,add_left_comm] using tmp
    have base := moved _ hstart
    by_cases one : k=1
    · have xc : c ≤ x := by simp [one] at eq; omega
      apply fill (d:=d) (z:=x) 0 hn rfl ac xc (by simp) (by simp; omega)
      · simp; rw [one,one_mul] at reserve; omega
      · simpa [one,add_assoc] using base
    · obtain ⟨u,v,mu,mv,uv,hu,hv,step⟩ := liftOne hn (by omega : 3 ≤ x) (by omega : x ≤ n)
      have kc' : k-1=1+(k-2) := by omega
      rw [kc',replicate_add,replicate_one] at base
      have after := step (halves m d+replicate (k-2) n+replicate j n) (by
        simpa only [add_comm,add_left_comm,add_assoc] using base)
      by_cases two : k=2
      · have vc : c ≤ v := by
          by_cases h : m ≤ x
          · rw [hv h];omega
          · have := hu (by omega); simp [two] at eq;omega
        apply fill (d:=d) (z:=v) {u} hn rfl ac vc (by simpa) (by simp;omega)
        · simp; rw [two] at reserve; omega
        · simpa [two,add_assoc,add_left_comm,add_comm] using after
      · have kc'' : k-2=1+(k-3) := by omega
        rw [kc'',replicate_add,replicate_one] at after
        apply fill (d:=d) (z:=n) ({u}+{v}+replicate (k-3) n) hn rfl ac (by omega)
        · intro z hz
          simp only [mem_add,mem_singleton] at hz
          rcases hz with (rfl|rfl)|h <;> try omega
          have := eq_of_mem_replicate h;omega
        · simp;omega
        · simp [sum_replicate]; have hk : k-3+3=k := by omega
          have e : (k-3)*n+3*n=k*n := by rw [←Nat.add_mul,hk]
          omega
        · simpa only [add_assoc,add_left_comm,add_comm] using after
  · have kl : 4 ≤ k := by
      by_contra! h
      have := Nat.mul_le_mul_right (m-2) (show k ≤ 3 by omega)
      dsimp [s,r] at zero
      omega
    have cnt : m-2=d+(1+1+(k-4))+j := by omega
    rw [cnt,replicate_add,replicate_add,replicate_add,replicate_add,replicate_one] at start
    obtain ⟨u,v,mu,mv,uv,_,_,step⟩ := liftOne hn (by omega : 3 ≤ x) (by omega : x ≤ n)
    have after := (moved.combine step) ({y}+{n}+replicate (k-4) n+replicate j n) (by
      simpa only [add_assoc,add_left_comm,add_comm] using start)
    apply fill (d:=d) (z:=n) ({u}+{v}+{y}+replicate (k-4) n) hn rfl ac (by omega)
    · intro z hz
      simp only [mem_add,mem_singleton] at hz
      rcases hz with ((rfl|rfl)|rfl)|h <;> try omega
      have := eq_of_mem_replicate h;omega
    · simp;omega
    · simp [sum_replicate]; have hk : k-4+4=k := by omega
      have e : (k-4)*n+4*n=k*n := by rw [←Nat.add_mul,hk]
      omega
    · simpa only [add_assoc,add_left_comm,add_comm] using after
end LongCycles
end



theorem alspachCase1Proof : OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R2.H1 := by
  intro n odd large i j c
  dsimp only
  exact LongCycles.construct odd large


open SimpleGraph Multiset AlspachConjecture OMA.AlspachTransfer OMA.AlspachSwitch

theorem alspachCase2Proof : OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R2.H2 := by
  classical
  intro n _ _ R s t
  dsimp only
  intro hs apart _ _ _ old _
  obtain ⟨C, full, lens⟩ := old
  obtain ⟨A, ha, la, rest⟩ := (map_eq_cons SimpleGraph.Cycle.length C _ _).mpr lens
  obtain ⟨B, hb, lb, rem⟩ := (map_eq_cons SimpleGraph.Cycle.length (C.erase A) _ _).mpr rest
  let P := (C.erase A).erase B
  have hd : Decomposes (A ::ₘ B ::ₘ P) := by
    simpa only [P, cons_erase hb, cons_erase ha] using full
  have hu := Finset.card_le_univ (vertices A ∪ vertices B)
  have hi := Finset.card_union_add_card_inter (vertices A) (vertices B)
  simp only [Fintype.card_fin, card_vertices, la, lb] at hu hi
  have rr : lengths P = R := rem
  simpa only [la, lb, rr] using equalise_cycles P A B hd (by omega) (by omega)


theorem OMA.alspachLongCyclesRoot : type_of% @AlspachConjecture.alspach_conjecture.variants.long_cycles :=
  OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R2.main alspachCase1Proof alspachCase2Proof

/-- The long-cycle root theorem is stronger than the non-Hamiltonian branch: the extra
lower-bound and strict-shorter-cycle hypotheses of `R1.H2` are simply unused. -/
theorem OMA.solution :
    OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R1.H2 := by
  intro n hn _h5 m hm _hshort hsum
  exact OMA.alspachLongCyclesRoot n hn m hm hsum
