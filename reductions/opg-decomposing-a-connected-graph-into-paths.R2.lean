import OMAStatements.S_opg_decomposing_a_connected_graph_into_paths

/-!
# Recovering Gallai's path bound from bridge-connected copies

Join disjoint copies of a fixed graph to one new common vertex by a single
bridge per copy. A simple path contributes at most two pieces to the
decompositions induced on the copies. Every extra piece uses two of the
bridges, each used by only one path. This yields a uniform loss of at most
half a path per copy in the recovery direction.

It suffices to exhibit one such replicated graph with at least five copies
and a path decomposition with roughly half its order plus one quarter of
the number of copies. The residuals distinguish bases of all even degree
from bases with an odd-degree attachment vertex.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R2

section

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2

variable {V I : Type} (G : SimpleGraph V) (root : V)

/-- Copies of the host, with each chosen root joined to one fresh vertex. -/
private def starAdj : Option (I × V) → Option (I × V) → Prop
  | none, none => False
  | none, some ⟨_, b⟩ => b = root
  | some ⟨_, a⟩, none => a = root
  | some ⟨i, a⟩, some ⟨j, b⟩ => i = j ∧ G.Adj a b

private def star : SimpleGraph (Option (I × V)) where
  Adj := starAdj G root
  symm := by
    constructor
    intro x y h
    rcases x with _ | ⟨i,a⟩ <;> rcases y with _ | ⟨j,b⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless := by
    constructor
    intro x
    rcases x with _ | ⟨i,a⟩
    · exact id
    · exact fun h => G.loopless.irrefl a h.2

private def pin (i : I) (u : V) : Option (I × V) := some (i,u)

private theorem pin_injective (i : I) : Function.Injective (pin (V := V) i) := by
  intro a b h
  exact congrArg Prod.snd (Option.some.inj h)

private def box (i : I) : G ↪g star (I := I) G root where
  toEmbedding := ⟨pin i, pin_injective i⟩
  map_rel_iff' := ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩

private def bond (i : I) : Sym2 (Option (I × V)) := s(none,pin i root)

private theorem bond_injective : Function.Injective (bond (I := I) root) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with h | h
  · exact congrArg Prod.fst (Option.some.inj h.2)
  · cases h.1

private theorem bond_mem (i : I) : bond root i ∈ (star G root).edgeSet :=
  rfl

private theorem star_connected (hG : G.Connected) : (star (I := I) G root).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨none, ?_⟩
  rintro (_ | ⟨i,u⟩)
  · exact .rfl
  · obtain ⟨w⟩ := hG root u
    exact ⟨.cons (show (star G root).Adj none (pin i root) from rfl)
      (w.map (box G root i).toHom)⟩

private theorem no_hub_walk {u v : Option (I × V)} (p : (star G root).Walk u v)
    (h : none ∉ p.support) :
    ∃ (i : I) (a b : V) (q : G.Walk a b), u = pin i a ∧ v = pin i b ∧
      p.edges = q.edges.map (Sym2.map (pin i)) ∧ p.support = q.support.map (pin i) := by
  induction p with
  | nil =>
    rename_i u
    rcases u with _ | ⟨i,a⟩
    · exact False.elim (h (by simp))
    · exact ⟨i,a,a,.nil,rfl,rfl,rfl,rfl⟩
  | @cons u w v huv p ih =>
    obtain ⟨i,a,b,q,rfl,hv,he,hs⟩ := ih (fun hn => h (by simp [Walk.support_cons,hn]))
    rcases u with _ | ⟨j,z⟩
    · exact False.elim (h (by simp))
    · change j = i ∧ G.Adj z a at huv
      obtain ⟨hj,hza⟩ := huv
      subst j
      refine ⟨i,z,b,.cons hza q,rfl,hv,?_,?_⟩
      · change s(pin i z,pin i a) :: p.edges =
          s(pin i z,pin i a) :: q.edges.map (Sym2.map (pin i))
        exact congrArg (List.cons _) he
      · change pin i z :: p.support = pin i z :: q.support.map (pin i)
        exact congrArg (List.cons _) hs

end

section

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2

variable {V I : Type} (G : SimpleGraph V) (root : V)

private structure Chunk (G : SimpleGraph V) (I : Type) where
  part : I
  a : V
  b : V
  path : G.Walk a b
  isPath : path.IsPath

private def encoded (q : Chunk G I) : Multiset (Sym2 (Option (I × V))) :=
  (q.path.edges.map (Sym2.map (pin q.part)) : List _)

private theorem bundle_no_hub {u v : Option (I × V)} (p : (star G root).Walk u v) (hp : p.IsPath)
    (h : none ∉ p.support) :
    ∃ q : Chunk G I, (Multiset.ofList p.edges) = encoded G q ∧ u = pin q.part q.a := by
  obtain ⟨i,a,b,q,hu,_,he,hs⟩ := no_hub_walk G root p h
  have hq : q.IsPath := q.isPath_def.mpr (List.Nodup.of_map (pin i) (hs ▸ hp.support_nodup))
  exact ⟨⟨i,a,b,q,hq⟩, congrArg Multiset.ofList he, hu⟩

private theorem arm_chunk {v : Option (I × V)} (p : (star G root).Walk none v) (hp : p.IsPath) :
    ∃ (bs : Multiset I) (cs : Multiset (Chunk G I)),
      bs.card = cs.card ∧ bs.card ≤ 1 ∧
      (Multiset.ofList p.edges) = bs.map (bond root) + cs.bind (encoded G) := by
  cases p with
  | nil => exact ⟨0,0,rfl,by simp,by simp⟩
  | @cons _ u _ hadj p =>
    obtain ⟨ht,hn⟩ := (Walk.cons_isPath_iff hadj p).mp hp
    obtain ⟨q,hq,rfl⟩ := bundle_no_hub G root p ht hn
    have he : q.a = root := hadj
    refine ⟨{q.part}, {q}, by simp, by simp, ?_⟩
    change ((s(none,pin q.part q.a) :: p.edges : List _) : Multiset _) =
      Multiset.map (bond root) {q.part} + Multiset.bind {q} (encoded G)
    change s(none,pin q.part q.a) ::ₘ (Multiset.ofList p.edges) = _
    have hb : s(none,pin q.part q.a) = bond root q.part :=
      congrArg (fun a : V => s(none,pin q.part a)) he
    simpa only [Multiset.map_singleton, Multiset.singleton_bind, Multiset.singleton_add] using
      congrArg₂ Multiset.cons hb hq

private theorem edges_as_chunks {u v : Option (I × V)} (p : (star G root).Walk u v) (hp : p.IsPath) :
    ∃ (bs : Multiset I) (cs : Multiset (Chunk G I)),
      2 * cs.card ≤ 2 + bs.card ∧
      (Multiset.ofList p.edges) = bs.map (bond root) + cs.bind (encoded G) := by
  classical
  by_cases hn : none ∈ p.support
  · let l := p.takeUntil none hn
    let r := p.dropUntil none hn
    have hl := Walk.isPath_of_isSubwalk (p.isSubwalk_takeUntil hn) hp
    have hr := Walk.isPath_of_isSubwalk (p.isSubwalk_dropUntil hn) hp
    obtain ⟨bl,cl,hbl,h1,he₁⟩ := arm_chunk G root l.reverse hl.reverse
    obtain ⟨br,cr,hbr,h2,he₂⟩ := arm_chunk G root r hr
    have hfold : (Multiset.ofList p.edges) = (Multiset.ofList l.edges) + (Multiset.ofList r.edges) := by
      have heq : l.append r = p := Walk.take_spec p hn
      calc
        _ = (Multiset.ofList (l.append r).edges) :=
          congrArg (fun w : (star G root).Walk u v => (Multiset.ofList w.edges)) heq.symm
        _ = _ := by
          change (Multiset.ofList (l.append r).edges) = (Multiset.ofList (l.edges ++ r.edges))
          rw [Walk.edges_append]
    rw [Walk.edges_reverse, Multiset.coe_reverse] at he₁
    refine ⟨bl + br, cl + cr, ?_, ?_⟩
    · simp only [Multiset.card_add]
      omega
    · rw [hfold, he₁, he₂, Multiset.map_add, Multiset.add_bind]
      abel
  · obtain ⟨q,hq,_⟩ := bundle_no_hub G root p hp hn
    exact ⟨0, {q}, by simp, by simpa using hq⟩


end

section

open Finset SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2 Function

variable {V I : Type} (G : SimpleGraph V) (root : V)

private theorem map_pin_eq {i j : I} {e f : Sym2 V} 
    (h : Sym2.map (pin i) e = Sym2.map (pin j) f) : i = j ∧ e = f := by
  induction e using Sym2.ind with | h a b =>
  induction f using Sym2.ind with | h c d =>
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with h | h
  · exact ⟨congrArg Prod.fst (Option.some.inj h.1), Sym2.eq_iff.mpr
        (Or.inl ⟨congrArg Prod.snd (Option.some.inj h.1),congrArg Prod.snd (Option.some.inj h.2)⟩)⟩
  · exact ⟨congrArg Prod.fst (Option.some.inj h.1), Sym2.eq_iff.mpr
        (Or.inr ⟨congrArg Prod.snd (Option.some.inj h.1),congrArg Prod.snd (Option.some.inj h.2)⟩)⟩

private theorem map_pin_ne_bond (i j : I) (e : Sym2 V) : Sym2.map (pin i) e ≠ bond root j := by
  induction e using Sym2.ind with | h a b =>
  intro h
  rw [Sym2.map_mk, bond, Sym2.eq_iff] at h
  rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

private theorem edge_star_mem (i : I) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Sym2.map (pin i) e ∈ (star G root).edgeSet := by
  induction e using Sym2.ind with | h a b =>
  exact ⟨rfl, he⟩

private theorem count_parts [Fintype I] [DecidableEq I] (L : Multiset (Chunk G I)) :
    ∑ i : I, (L.filter fun q : Chunk G I => q.part = i).card = L.card := by
  classical
  induction L using Multiset.induction_on with
  | empty => simp
  | cons q L ih =>
    simp only [Multiset.filter_cons, Multiset.card_cons]
    calc
      _ = ∑ i : I, ((if q.part = i then 1 else 0) + (L.filter (fun v : Chunk G I => v.part = i)).card) := by
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp [Nat.add_comm]
      _ = _ := by rw [Finset.sum_add_distrib, ih]; simp [eq_comm,Nat.add_comm]

private theorem cover_from_chunks [DecidableEq I] (L : Multiset (Chunk G I)) (hL : (L.bind (encoded G)).Nodup)
    (i : I) (hcover : ∀ e ∈ G.edgeSet, Sym2.map (pin i) e ∈ L.bind (encoded G)) :
    HasPathDecomposition G ((L.filter fun q : Chunk G I => q.part = i).card) := by
  classical
  let C := (L.filter fun q : Chunk G I => q.part = i).toList
  have hC' : C.length = (L.filter fun q : Chunk G I => q.part = i).card := Multiset.length_toList _
  rw [← hC']
  have hC : ∀ j : Fin C.length, (C.get j).part = i := by
    intro j
    have hmem := Multiset.mem_toList.mp (C.get_mem j)
    exact (Multiset.mem_filter.mp hmem).2
  let edges (q : Chunk G I) := q.path.edges.map (Sym2.map (pin q.part))
  have hpair : C.Pairwise (List.Disjoint on edges) := by
    have hs : (L.filter fun q : Chunk G I => q.part = i) ≤ L := Multiset.filter_le _ _
    obtain ⟨rest,hrest⟩ := exists_add_of_le hs
    rw [hrest, Multiset.add_bind] at hL
    have hn := (Multiset.nodup_add.mp hL).1
    have hcoe : Multiset.ofList C = L.filter (fun q : Chunk G I => q.part = i) := Multiset.coe_toList _
    rw [← hcoe] at hn
    change ((Multiset.bind (↑C) fun q => Multiset.ofList (edges q))).Nodup at hn
    rw [Multiset.coe_bind, Multiset.coe_nodup] at hn
    exact (List.nodup_flatMap.mp hn).2
  refine ⟨fun j => ⟨(C.get j).a, (C.get j).b, (C.get j).path⟩,
    fun j => (C.get j).isPath, ?_⟩
  intro e he
  obtain ⟨q,hq,hqE⟩ := Multiset.mem_bind.mp (hcover e he)
  obtain ⟨f,hf,hfe⟩ := List.mem_map.mp (show Sym2.map (pin i) e ∈ edges q from hqE)
  obtain ⟨hi,hfeq⟩ := map_pin_eq hfe
  have heq : e ∈ q.path.edges := hfeq ▸ hf
  have hmem : q ∈ C := Multiset.mem_toList.mpr (Multiset.mem_filter.mpr ⟨hq,hi⟩)
  obtain ⟨j,hj⟩ := List.get_of_mem hmem
  have hJ : e ∈ (C.get j).path.edges := (congrArg (fun z : Chunk G I => e ∈ z.path.edges) hj).mpr heq
  refine ⟨j,hJ,?_⟩
  intro k hk
  by_contra hne
  have heJ : Sym2.map (pin i) e ∈ edges (C.get j) := by
    exact List.mem_map.mpr ⟨e, hJ, by rw [hC j]⟩
  have heK : Sym2.map (pin i) e ∈ edges (C.get k) := by
    exact List.mem_map.mpr ⟨e,hk,by rw [hC k]⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact List.disjoint_left.mp ((List.pairwise_iff_get.mp hpair) k j hlt) heK heJ
  · exact List.disjoint_left.mp ((List.pairwise_iff_get.mp hpair) j k hlt) heJ heK

private theorem replication_bound [Fintype I] (m : ℕ)
    (h : HasPathDecomposition (star (I := I) G root) m) :
    ∃ M : I → ℕ, (∀ i, HasPathDecomposition G (M i)) ∧
      2 * (∑ i : I, M i) ≤ 2 * m + Fintype.card I := by
  classical
  obtain ⟨P,hP,hcover⟩ := h
  choose bonds chunks hcount hsplit using fun j : Fin m =>
    edges_as_chunks G root (P j).2.2 (hP j)
  let A : Multiset (Sym2 (Option (I × V))) := ∑ j : Fin m, ((P j).2.2.edges : Multiset _)
  let B : Multiset I := ∑ j : Fin m, bonds j
  let L : Multiset (Chunk G I) := ∑ j : Fin m, chunks j
  have hAS : A = B.map (bond root) + L.bind (encoded G) := by
    have hmap : B.map (bond root) = ∑ j : Fin m, (bonds j).map (bond root) := by
      dsimp [B]
      exact map_sum (Multiset.mapAddMonoidHom (bond root)) _ _
    have hbind : L.bind (encoded G) = ∑ j : Fin m, (chunks j).bind (encoded G) := by
      dsimp [L]
      let φ : Multiset (Chunk G I) →+ Multiset (Sym2 (Option (I × V))) :=
        { toFun := fun S => S.bind (encoded G)
          map_zero' := by simp
          map_add' := fun s t => Multiset.add_bind s t _ }
      exact map_sum φ _ _
    rw [hmap,hbind,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hsplit j)
  have hAN : A.Nodup := by
    rw [Multiset.nodup_iff_count_eq_one]
    intro e he
    obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp he
    have heG := (P j).2.2.edges_subset_edgeSet hj
    obtain ⟨k,hk,hku⟩ := hcover e heG
    change Multiset.count e (∑ j : Fin m, ((P j).2.2.edges : Multiset _)) = 1
    rw [Multiset.count_sum']
    refine (Finset.sum_eq_single k ?_ (by simp)).trans ?_
    · intro a _ ha
      exact Multiset.count_eq_zero_of_notMem (fun h => ha (hku a h))
    · exact Multiset.count_eq_one_of_mem (hP k).isTrail.edges_nodup hk
  rw [hAS] at hAN
  have hb := (Multiset.nodup_add.mp hAN).1
  have hL := (Multiset.nodup_add.mp hAN).2.1
  have hBN := (Multiset.nodup_map_iff_of_injective (bond_injective root)).mp hb
  have hBc : B.card ≤ Fintype.card I :=
    (Multiset.toFinset_card_of_nodup hBN).symm.trans_le (Finset.card_le_univ B.toFinset)
  let M (i : I) := (L.filter fun q : Chunk G I => q.part = i).card
  refine ⟨M, fun i => cover_from_chunks G L hL i ?_, ?_⟩
  · intro e he
    obtain ⟨j,hj,_⟩ := hcover (Sym2.map (pin i) e) (edge_star_mem G root i he)
    have hA : Sym2.map (pin i) e ∈ A := Multiset.mem_sum.mpr ⟨j,mem_univ _,hj⟩
    rw [hAS,Multiset.mem_add] at hA
    rcases hA with hb' | hL'
    · obtain ⟨b,_,hb'⟩ := Multiset.mem_map.mp hb'
      exact False.elim (map_pin_ne_bond root i b e hb'.symm)
    · exact hL'
  · change 2 * (∑ i : I, (L.filter fun q : Chunk G I => q.part = i).card) ≤ 2 * m + Fintype.card I
    rw [count_parts G L]
    have hh : ∑ j : Fin m, 2 * (chunks j).card ≤ ∑ j : Fin m, (2 + (bonds j).card) :=
      Finset.sum_le_sum fun j _ => hcount j
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Multiset.card_sum,
      ← Multiset.card_sum] at hh
    simpa [L,B, Nat.mul_comm m 2] using hh.trans (Nat.add_le_add_left hBc _)


end

section

open Finset SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths

variable {V : Type} (G : SimpleGraph V) (root : V)

/-- One replicated hub graph suffices. Its tolerance is a quarter of a path per
copy over half the number of original vertices, plus an absolute constant. -/
private def ReplicatedBound [Fintype V] : Prop :=
  ∃ t : ℕ, 5 ≤ t ∧ ∃ m : ℕ, 4 * m ≤ 2 * (t * Fintype.card V) + t + 4 ∧
    HasPathDecomposition (star (I := Fin t) G root) m

private theorem recover [Fintype V] (h : ReplicatedBound G root) :
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m := by
  obtain ⟨t, ht, m, hm, hdec⟩ := h
  obtain ⟨M,hM,hcount⟩ := replication_bound G root m hdec
  by_contra! hbad
  have hlarge (i : Fin t) : Fintype.card V + 2 ≤ 2 * M i := by
    by_contra! hsmall
    exact hbad (M i) (by omega) (hM i)
  have hsum : t * (Fintype.card V + 2) ≤ 2 * ∑ i : Fin t, M i := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin t))) => hlarge i)
  simp only [Fintype.card_fin] at hcount
  rw [Nat.mul_add] at hsum
  omega

end

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths

private def AllEven {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v, Even (G.neighborSet v).ncard

/-- The replicated bound for connected bases in which every degree is even. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    AllEven G → ∀ root : V, ReplicatedBound G root

/-- For the remaining connected bases it suffices to attach the hub
at one odd-degree vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∃ root : V, Odd (G.neighborSet root).ncard) →
      ∃ root : V, Odd (G.neighborSet root).ncard ∧ ReplicatedBound G root

theorem main : H1 → H2 → type_of% @OMA.S_opg_decomposing_a_connected_graph_into_paths.main := by
  intro h₁ h₂ V _ G hc
  by_cases he : AllEven G
  · obtain ⟨root⟩ := hc.nonempty
    exact recover G root (h₁ V G hc he root)
  · have ho : ∃ root : V, Odd (G.neighborSet root).ncard := by
      unfold AllEven at he
      push Not at he
      obtain ⟨root,hroot⟩ := he
      exact ⟨root, Nat.not_even_iff_odd.mp hroot⟩
    obtain ⟨root,_,hr⟩ := h₂ V G hc ho
    exact recover G root hr

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R2
