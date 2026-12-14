import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
import Mathlib

section
namespace H1Prefix.Seals

abbrev Edge (V : Type) := V × V
abbrev Colored (V : Type) := Edge V × Fin 3
variable {V : Type} [DecidableEq V]

def tally (f : V → Nat) : List V → Nat
  | [] => 0
  | v :: r => f v + tally f r

def edgeTally (f : V → Nat) : List (Edge V) → Nat
  | [] => 0
  | (a,b) :: r => f a + f b + edgeTally f r

def hit (v u : V) : Nat := if u = v then 1 else 0

theorem tally_erase_add (f : V → Nat) (w : V) {r : List V} (hw : w ∈ r) :
    tally f (r.erase w) + f w = tally f r := by
  induction r with
  | nil => simp at hw
  | cons v r ih =>
    by_cases hv : v = w
    · subst v
      simp [tally, Nat.add_comm]
    · have hw' : w ∈ r := by simpa [hv, Ne.symm hv] using hw
      have h := ih hw'
      have hbeq : (v == w) = false := by
        cases he : (v == w)
        · rfl
        · exact False.elim (hv (beq_iff_eq.mp he))
      simp [List.erase, hbeq, tally]
      omega

inductive Suffix (allowed : V → V → Bool) : List V → List (Edge V) → Prop
  | nil : Suffix allowed [] []
  | pair {v w : V} {r : List V} {m : List (Edge V)} :
      w ∈ r → allowed v w = true →
      Suffix allowed (r.erase w) m →
      Suffix allowed (v :: r) ((v,w) :: m)

/-- A matching suffix uses each free endpoint with its original multiplicity.
The statement also holds for arbitrary Nat-valued endpoint charges. -/
theorem endpoint_identity {allowed : V → V → Bool} {r : List V}
    {m : List (Edge V)} (hm : Suffix allowed r m) (f : V → Nat) :
    edgeTally f m = tally f r := by
  induction hm with
  | nil => rfl
  | @pair v w r m hw ha hs ih =>
    change f v + f w + edgeTally f m = f v + tally f r
    rw [ih]
    have h := tally_erase_add f w hw
    omega

def colorDeg (v : V) (c : Fin 3) : List (Colored V) → Nat
  | [] => 0
  | ((a,b),d) :: r =>
    (if d = c then hit v a + hit v b else 0) + colorDeg v c r

def tag (d : Fin 3) (m : List (Edge V)) : List (Colored V) := m.map (fun e => (e,d))

@[simp] theorem colorDeg_append (v : V) (c : Fin 3) (a b : List (Colored V)) :
    colorDeg v c (a ++ b) = colorDeg v c a + colorDeg v c b := by
  induction a with
  | nil => simp [colorDeg]
  | cons q a ih =>
    rcases q with ⟨⟨x,y⟩,d⟩
    simp [colorDeg,ih,Nat.add_assoc]

theorem colorDeg_tag (v : V) (c d : Fin 3) (m : List (Edge V)) :
    colorDeg v c (tag d m) = if d = c then edgeTally (hit v) m else 0 := by
  induction m with
  | nil => by_cases h : d = c <;> simp [tag,colorDeg,edgeTally,h]
  | cons q m ih =>
    rcases q with ⟨a,b⟩
    by_cases h : d = c <;> simp [tag,colorDeg,edgeTally,h] at * <;> omega

def colorProperty (verts : List V) (es : List (Edge V)) (cols : List (Colored V)) :
    Prop :=
  cols.map Prod.fst = es ∧ ∀ v ∈ verts, ∀ c : Fin 3, colorDeg v c cols = 1

def colorSeal (verts r : List V) (es : List (Edge V))
    (cols : List (Colored V)) (d : Fin 3) : Bool :=
  decide (cols.map Prod.fst = es) &&
  (verts.all fun v => ([0,1,2] : List (Fin 3)).all fun c =>
    decide (colorDeg v c cols + (if d = c then tally (hit v) r else 0) = 1))

theorem colorSeal_sound {allowed : V → V → Bool} {verts r : List V}
    {es : List (Edge V)} {m : List (Edge V)} {cols : List (Colored V)} {d : Fin 3}
    (hs : Suffix allowed r m) (hc : colorSeal verts r es cols d = true) :
    colorProperty verts (es ++ m) (cols ++ tag d m) := by
  simp only [colorSeal, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨he,hcol⟩ := hc
  constructor
  · simp [tag,List.map_map,he,Function.comp_def]
  · intro v hv c
    have hm : c ∈ ([0,1,2] : List (Fin 3)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
      change c.val = 0 ∨ c.val = 1 ∨ c.val = 2
      omega
    have hv' := List.all_eq_true.mp (List.all_eq_true.mp hcol v hv) c hm
    exact (by
      rw [colorDeg_append,colorDeg_tag,endpoint_identity hs]
      exact of_decide_eq_true hv')

def crossCount (s : V → Bool) : List (Edge V) → Nat
  | [] => 0
  | (a,b) :: r => (if s a = s b then 0 else 1) + crossCount s r

def shore (s : V → Bool) (b : Bool) (v : V) : Nat := if s v = b then 1 else 0

@[simp] theorem crossCount_append (s : V → Bool) (a b : List (Edge V)) :
    crossCount s (a ++ b) = crossCount s a + crossCount s b := by
  induction a with
  | nil => simp [crossCount]
  | cons q a ih =>
    rcases q with ⟨u,v⟩
    simp [crossCount,ih,Nat.add_assoc]

theorem crossCount_le_edgeTally (s : V → Bool) (b : Bool) (m : List (Edge V)) :
    crossCount s m ≤ edgeTally (shore s b) m := by
  induction m with
  | nil => simp [crossCount,edgeTally]
  | cons q m ih =>
    rcases q with ⟨u,v⟩
    cases b <;> cases hs : s u <;> cases ht : s v <;>
      simp [crossCount,edgeTally,shore,hs,ht] at * <;> omega

def cutSeal (verts r : List V) (es : List (Edge V)) (s : V → Bool) : Bool :=
  decide (3 ≤ tally (shore s false) verts) &&
  (decide (3 ≤ tally (shore s true) verts) &&
  decide (crossCount s es + min (tally (shore s false) r) (tally (shore s true) r) ≤ 3))

def cutProperty (verts : List V) (es : List (Edge V)) (s : V → Bool) : Prop :=
  3 ≤ tally (shore s false) verts ∧ 3 ≤ tally (shore s true) verts ∧ crossCount s es ≤ 3

theorem cutSeal_sound {allowed : V → V → Bool} {verts r : List V}
    {es m : List (Edge V)} {s : V → Bool}
    (hs : Suffix allowed r m) (hc : cutSeal verts r es s = true) :
    cutProperty verts (es ++ m) s := by
  simp only [cutSeal, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨h₀,h₁,hu⟩ := hc
  have h0 : crossCount s m ≤ tally (shore s false) r :=
    by rw [← endpoint_identity hs]; exact crossCount_le_edgeTally s false m
  have h1 : crossCount s m ≤ tally (shore s true) r :=
    by rw [← endpoint_identity hs]; exact crossCount_le_edgeTally s true m
  refine ⟨h₀,h₁,?_⟩
  rw [crossCount_append]
  exact Nat.le_trans (Nat.add_le_add_left ((Nat.le_min).2 ⟨h0,h1⟩) _) hu

inductive Evidence (V : Type) where
  | noSeal
  | color (cs : List (Colored V)) (c : Fin 3)
  | cut (shoreVerts : List V)

def passSeal (verts : List V) (base : List (Edge V))
    (seek : List (Edge V) → Evidence V) (p : List (Edge V)) (r : List V) : Bool :=
  match seek p with
  | .noSeal => false
  | .color cs c => colorSeal verts r (base ++ p) cs c
  | .cut s => cutSeal verts r (base ++ p) (fun v => s.contains v)

def Good (verts : List V) (base : List (Edge V))
    (leafGood : List (Edge V) → Prop) (m : List (Edge V)) : Prop :=
  (∃ col, colorProperty verts (base ++ m) col) ∨
  (∃ s, cutProperty verts (base ++ m) s) ∨ leafGood m

theorem passSeal_sound {allowed : V → V → Bool} {verts : List V} {base p r m}
    {seek : List (Edge V) → Evidence V} {leafGood : List (Edge V) → Prop}
    (hs : Suffix allowed r m) (hpass : passSeal verts base seek p r = true) :
    Good verts base leafGood (p ++ m) := by
  unfold passSeal at hpass
  cases h : seek p with
  | noSeal => simp [h] at hpass
  | color cs c =>
    rw [h] at hpass
    exact Or.inl ⟨_,by
      simpa only [List.append_assoc] using colorSeal_sound hs hpass⟩
  | cut s =>
    rw [h] at hpass
    exact Or.inr (Or.inl ⟨_,by
      simpa only [List.append_assoc] using cutSeal_sound hs hpass⟩)

def verify (verts : List V) (base : List (Edge V)) (allowed : V → V → Bool)
    (seek : List (Edge V) → Evidence V) (leaf : List (Edge V) → Bool) :
    Nat → List (Edge V) → List V → Bool
  | fuel,p,r =>
    if passSeal verts base seek p r then true else
      match r with
      | [] => leaf p
      | v::rest =>
        match fuel with
        | 0 => false
        | k+1 => rest.all fun w =>
          if allowed v w then
            verify verts base allowed seek leaf k (p ++ [(v,w)]) (rest.erase w)
          else true
termination_by fuel _ _ => fuel

theorem verify_sound (verts : List V) (base : List (Edge V)) (allowed : V → V → Bool)
    (seek : List (Edge V) → Evidence V) (leaf : List (Edge V) → Bool)
    (leafGood : List (Edge V) → Prop) (hLeaf : ∀ p, leaf p = true → leafGood p)
    {r m} (hs : Suffix allowed r m) :
    ∀ (fuel : Nat) (p : List (Edge V)), verify verts base allowed seek leaf fuel p r = true →
      Good verts base leafGood (p ++ m) := by
  induction hs with
  | nil =>
    intro fuel p h
    by_cases hp : passSeal verts base seek p [] = true
    · exact passSeal_sound (show Suffix allowed [] [] from .nil) hp
    · rw [verify] at h
      simp only [hp, if_false] at h
      exact Or.inr (Or.inr (by simpa using hLeaf p h))
  | @pair v w r m hw ha ht ih =>
    intro fuel p h
    by_cases hp : passSeal verts base seek p (v::r) = true
    · exact passSeal_sound (.pair hw ha ht) hp
    · cases fuel with
      | zero =>
        rw [verify] at h
        simp [hp] at h
      | succ k =>
        rw [verify] at h
        simp only [hp, if_false] at h
        have hw' := List.all_eq_true.mp h w hw
        have h' : verify verts base allowed seek leaf k (p ++ [(v,w)]) (r.erase w) = true := by
          simpa only [ha, if_true] using hw'
        simpa only [List.append_assoc,List.singleton_append] using ih k (p ++ [(v,w)]) h'

end H1Prefix.Seals



namespace H1Prefix.Seals
variable {V : Type} [DecidableEq V]

/-- If A is independent in the eligibility graph, a perfect matching of the free
vertices cannot have more endpoints in A than outside it. -/
theorem independent_capacity {allowed : V → V → Bool} {s : V → Bool} {r m}
    (hs : Suffix allowed r m)
    (hex : ∀ v w, allowed v w = true → s v = true → s w = false) :
    tally (shore s true) r ≤ tally (shore s false) r := by
  rw [← endpoint_identity hs, ← endpoint_identity hs]
  induction hs with
  | nil => simp [edgeTally]
  | @pair v w r m hw ha ht ih =>
    have h := hex v w ha
    cases hv : s v <;> cases hw' : s w <;>
      simp [edgeTally,shore,hv,hw'] at * <;> omega

def impossible (r : List V) (s : V → Bool) : Bool :=
  decide (tally (shore s true) r > tally (shore s false) r)

theorem impossible_sound {allowed : V → V → Bool} {s : V → Bool} {r m}
    (hs : Suffix allowed r m)
    (hex : ∀ v w, allowed v w = true → s v = true → s w = false)
    (hi : impossible r s = true) : False :=
  (Nat.not_lt.mpr (independent_capacity hs hex)) (of_decide_eq_true hi)

def verifyAny (allowed : V → V → Bool) (gate : List (Edge V) → List V → Bool)
    (leaf : List (Edge V) → Bool) :
    Nat → List (Edge V) → List V → Bool
  | 0, p, r => if gate p r then true else if r.isEmpty then leaf p else false
  | k+1, p, r =>
    if gate p r then true else
    match r with
    | [] => leaf p
    | v::rest => rest.all fun w => if allowed v w then
        verifyAny allowed gate leaf k (p ++ [(v,w)]) (rest.erase w) else true

theorem verifyAny_sound (allowed : V → V → Bool) (gate : List (Edge V) → List V → Bool)
    (leaf : List (Edge V) → Bool) (good : List (Edge V) → Prop)
    (hSeal : ∀ p r m, gate p r = true → Suffix allowed r m → good (p ++ m))
    (hLeaf : ∀ p, leaf p = true → good p) {r m} (hs : Suffix allowed r m) :
    ∀ (fuel : Nat) (p : List (Edge V)), verifyAny allowed gate leaf fuel p r = true →
      good (p ++ m) := by
  induction hs with
  | nil =>
    intro fuel p h
    by_cases hp : gate p [] = true
    · exact hSeal p [] [] hp Suffix.nil
    · cases fuel <;> simp [verifyAny,hp] at h <;> simpa using hLeaf p h
  | @pair v w r m hw ha ht ih =>
    intro fuel p h
    by_cases hp : gate p (v::r) = true
    · exact hSeal p (v::r) ((v,w)::m) hp (.pair hw ha ht)
    · cases fuel with
      | zero => simp [verifyAny,hp] at h
      | succ k =>
        simp only [verifyAny,hp,if_false] at h
        have hw' := List.all_eq_true.mp h w hw
        have h' : verifyAny allowed gate leaf k (p ++ [(v,w)]) (r.erase w) = true := by
          simpa only [ha,if_true] using hw'
        simpa only [List.append_assoc,List.singleton_append] using ih k (p ++ [(v,w)]) h'

end H1Prefix.Seals
end

section
namespace H1Prefix.Seals

variable {V : Type} [DecidableEq V]

/-- An involutive matching closed on a duplicate-free free list produces an
actual suffix in the exact first-free-vertex format used by the checker. -/
theorem suffix_of_closed_matching (allowed : V → V → Bool) (mate : V → V)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (r : List V) (hd : r.Nodup)
    (hclosed : ∀ v ∈ r, mate v ∈ r)
    (ha : ∀ v ∈ r, allowed v (mate v) = true) :
    ∃ es : List (Edge V), Suffix allowed r es ∧
      ∀ x y, ((x,y) ∈ es ∨ (y,x) ∈ es) ↔ x ∈ r ∧ mate x = y := by
  have hmInj : Function.Injective mate := by
    intro x y h
    exact (hm x).symm.trans ((congrArg mate h).trans (hm y))
  cases r with
  | nil =>
    exact ⟨[], Suffix.nil, by simp⟩
  | cons v r =>
    have hv : v ∈ v :: r := by simp
    have hw : mate v ∈ r :=
      (List.mem_cons.mp (hclosed v hv)).resolve_left (hn v)
    have hd' : r.Nodup := (List.nodup_cons.mp hd).2
    have sub {x : V} (h : x ∈ r.erase (mate v)) : x ∈ v :: r :=
      List.mem_cons.mpr (Or.inr (List.mem_of_mem_erase h))
    have hclosed' (x : V) (hx : x ∈ r.erase (mate v)) : mate x ∈ r.erase (mate v) := by
      have hx' := hd'.mem_erase_iff.mp hx
      apply hd'.mem_erase_iff.mpr
      refine ⟨fun h => (List.nodup_cons.mp hd).1 (hmInj h ▸ hx'.2), ?_⟩
      apply (List.mem_cons.mp (hclosed x (sub hx))).resolve_left
      intro h
      exact hx'.1 ((hm x).symm.trans (congrArg mate h))
    obtain ⟨es, hs, he⟩ := suffix_of_closed_matching allowed mate hm hn
      (r.erase (mate v)) (hd'.erase _) hclosed' (fun x hx => ha x (sub hx))
    refine ⟨(v,mate v) :: es, Suffix.pair hw (ha v hv) hs, ?_⟩
    intro x y
    constructor
    · rintro (h | h)
      · rcases List.mem_cons.mp h with h | h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact ⟨hv,rfl⟩
        · exact ⟨sub ((he x y).1 (Or.inl h)).1, ((he x y).1 (Or.inl h)).2⟩
      · rcases List.mem_cons.mp h with h | h
        · obtain ⟨hy,hx⟩ := Prod.mk.inj h
          exact ⟨List.mem_cons.mpr (Or.inr (hx.symm ▸ hw)),
            (congrArg mate hx).trans ((hm v).trans hy.symm)⟩
        · exact ⟨sub ((he x y).1 (Or.inr h)).1, ((he x y).1 (Or.inr h)).2⟩
    · rintro ⟨hx, hxy⟩
      subst y
      by_cases hxv : x = v
      · subst x
        exact Or.inl (by simp)
      by_cases hxw : x = mate v
      · subst x
        exact Or.inr (by simp [hm v])
      have hxr : x ∈ r.erase (mate v) :=
        hd'.mem_erase_iff.mpr ⟨hxw, (List.mem_cons.mp hx).resolve_left hxv⟩
      rcases (he x (mate x)).2 ⟨hxr,rfl⟩ with h | h
      · exact Or.inl (List.mem_cons.mpr (Or.inr h))
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))
termination_by r.length
decreasing_by
  subst_vars
  simp_wf
  have he := List.length_erase_of_mem hw
  omega

end H1Prefix.Seals
namespace H1Prefix.CycleIndex

open SimpleGraph

def polygonSucc {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have h := i.isLt; omega)⟩

def cycleVertex {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) : Fin p.length ↪ V where
  toFun i := p.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    apply hc.getVert_injOn'
    · change i.val ≤ p.length - 1
      have hi := i.isLt
      omega
    · change j.val ≤ p.length - 1
      have hj := j.isLt
      omega
    · exact h

theorem cycleVertex_range {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) :
    Set.range (cycleVertex p hc) = p.toSubgraph.verts := by
  ext v
  rw [Walk.mem_verts_toSubgraph]
  constructor
  · rintro ⟨i, rfl⟩
    exact Walk.getVert_mem_support p _
  · intro hv
    obtain ⟨i, hi, hb⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases h : i < p.length
    · exact ⟨⟨i, h⟩, hi⟩
    · have hei : i = p.length := by omega
      have hn := hc.three_le_length
      refine ⟨⟨0, by omega⟩, ?_⟩
      change p.getVert 0 = v
      simpa [hei, Walk.getVert_length, Walk.getVert_zero] using hi

private theorem cycleVertex_succ {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i : Fin p.length) :
    cycleVertex p hc (polygonSucc i) = p.getVert (i.val + 1) := by
  change p.getVert ((i.val + 1) % p.length) = p.getVert (i.val + 1)
  by_cases h : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt h]
  · have hi := i.isLt
    have he : i.val + 1 = p.length := by omega
    simp [he, Walk.getVert_length, Walk.getVert_zero]

theorem cycleVertex_adj {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i j : Fin p.length) :
    p.toSubgraph.Adj (cycleVertex p hc i) (cycleVertex p hc j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := by
  constructor
  · intro h
    obtain ⟨k, he, hk⟩ := p.toSubgraph_adj_iff.mp h
    let a : Fin p.length := ⟨k, hk⟩
    change s(cycleVertex p hc a, p.getVert (a.val + 1)) =
      s(cycleVertex p hc i, cycleVertex p hc j) at he
    rw [← cycleVertex_succ p hc a, Sym2.eq_iff] at he
    rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inl (hb.symm.trans (congrArg polygonSucc ha))
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inr (hb.symm.trans (congrArg polygonSucc ha))
  · rintro (h | h)
    · rw [h, cycleVertex_succ p hc i]
      exact p.toSubgraph_adj_getVert i.isLt
    · rw [h, cycleVertex_succ p hc j]
      exact (p.toSubgraph_adj_getVert j.isLt).symm

theorem orderedPentagon {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (hl : p.length = 5) :
    ∃ f : Fin 5 ↪ V, Set.range f = p.toSubgraph.verts ∧
      ∀ i j, p.toSubgraph.Adj (f i) (f j) ↔ j = i + 1 ∨ i = j + 1 := by
  let e : Fin 5 ≃ Fin p.length := finCongr hl.symm
  let f : Fin 5 ↪ V := e.toEmbedding.trans (cycleVertex p hc)
  refine ⟨f, ?_, ?_⟩
  · rw [← cycleVertex_range p hc]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, rfl⟩
  · intro i j
    have hs (a : Fin 5) : polygonSucc (e a) = e (a+1) := by
      apply Fin.ext
      change (a.val+1) % p.length = (a+1).val
      rw [hl]
      simp [Fin.val_add]
    change p.toSubgraph.Adj (cycleVertex p hc (e i)) (cycleVertex p hc (e j)) ↔ _
    rw [cycleVertex_adj, hs i, hs j, e.injective.eq_iff, e.injective.eq_iff]

end H1Prefix.CycleIndex
namespace H1Prefix.CycleIndex

open SimpleGraph

theorem orderedCycle {V : Type*} {G : SimpleGraph V} {u : V} {n : Nat}
    [NeZero n] (p : G.Walk u u) (hc : p.IsCycle) (hl : p.length = n) (hn : 1 < n) :
    ∃ f : Fin n ↪ V, Set.range f = p.toSubgraph.verts ∧
      ∀ i j, p.toSubgraph.Adj (f i) (f j) ↔ j = i + 1 ∨ i = j + 1 := by
  let e : Fin n ≃ Fin p.length := finCongr hl.symm
  let f : Fin n ↪ V := e.toEmbedding.trans (cycleVertex p hc)
  refine ⟨f, ?_, ?_⟩
  · rw [← cycleVertex_range p hc]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, rfl⟩
  · intro i j
    have ho : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn
    have hs (a : Fin n) : polygonSucc (e a) = e (a+1) := by
      apply Fin.ext
      change (a.val+1) % p.length = (a+1).val
      rw [hl, Fin.val_add, ho]
    change p.toSubgraph.Adj (cycleVertex p hc (e i)) (cycleVertex p hc (e j)) ↔ _
    rw [cycleVertex_adj, hs i, hs j, e.injective.eq_iff, e.injective.eq_iff]

end H1Prefix.CycleIndex
namespace H1Prefix.Seals
open SimpleGraph

def otherEndpoints (v : Nat) (c : Fin 3) (cols : List (Colored Nat)) : List Nat :=
  cols.filterMap fun ((a,b),d) =>
    if d = c then
      if a = v then some b else if b = v then some a else none
    else none

theorem otherEndpoints_length {v : Nat} {c : Fin 3} {cols : List (Colored Nat)}
    (hl : ∀ i ∈ cols, i.1.1 ≠ i.1.2) :
    (otherEndpoints v c cols).length = colorDeg v c cols := by
  induction cols with
  | nil => rfl
  | cons i cols ih =>
    rcases i with ⟨⟨a,b⟩,d⟩
    have hab : a ≠ b := hl ((a,b),d) (by simp)
    have ht := ih (fun j hj => hl j (by simp [hj]))
    by_cases hd : d = c <;> by_cases ha : a = v <;> by_cases hb : b = v <;>
      simp_all [otherEndpoints, colorDeg,hit, Nat.add_comm]

theorem mem_otherEndpoints {v t : Nat} {c : Fin 3} {cols : List (Colored Nat)} :
    t ∈ otherEndpoints v c cols ↔ ((v,t),c) ∈ cols ∨ ((t,v),c) ∈ cols := by
  simp only [otherEndpoints, List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨a,b⟩,d⟩,hm,he⟩
    by_cases hd : d = c <;> simp [hd] at he
    subst d
    by_cases ha : a = v
    · subst a
      simp at he
      subst b
      exact Or.inl hm
    · by_cases hb : b = v <;> simp [ha,hb] at he
      subst b
      subst a
      exact Or.inr hm
  · rintro (h|h)
    · exact ⟨((v,t),c),h,by simp⟩
    · refine ⟨((t,v),c),h,?_⟩
      by_cases ht : t = v <;> simp [ht]

/-- A degree-one certificate on each color gives a symmetric proper edge labeling. -/
theorem tait_of_colorProperty_indexed {V : Type*} (G : SimpleGraph V)
    {HRange : List Nat} {es : List (Edge Nat)} {cols : List (Colored Nat)}
    (num : V → Nat) (hnum : Function.Injective num)
    (hv : ∀ v, num v ∈ HRange)
    (hadj : ∀ a b, G.Adj a b ↔ (num a,num b) ∈ es ∨ (num b,num a) ∈ es)
    (hl : ∀ p ∈ es, p.1 ≠ p.2)
    (hCol : colorProperty HRange es cols) :
    ∃ colour : V → V → Fin 3,
      (∀ a b, colour a b = colour b a) ∧
      ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → colour v a = colour v b → a = b := by
  classical
  let has (a b : V) (c : Fin 3) :=
    ((num a,num b),c) ∈ cols ∨ ((num b,num a),c) ∈ cols
  have hSym (a b : V) : (∃ c, has a b c) ↔ ∃ c, has b a c := by
    simp only [has, or_comm]
  have avail {a b : V} (h : G.Adj a b) : ∃ c, has a b c := by
    rcases (hadj a b).1 h with h|h
    · rw [← hCol.1] at h
      obtain ⟨p,hp,hpval⟩ := List.mem_map.mp h
      exact ⟨p.2, Or.inl (by simpa [← hpval] using hp)⟩
    · rw [← hCol.1] at h
      obtain ⟨p,hp,hpval⟩ := List.mem_map.mp h
      exact ⟨p.2, Or.inr (by simpa [← hpval] using hp)⟩
  let c (a b : V) : Fin 3 := if h : ∃ i, has a b i then Classical.choose h else 0
  refine ⟨c, ?_, ?_⟩
  · intro a b
    have hh : (fun d => has a b d) = (fun d => has b a d) := by
      funext d
      exact propext or_comm
    unfold c
    simp only [hh]
  · intro v a b ha hb hc
    apply hnum
    have ha' : has v a (c v a) := by simpa [c, dif_pos (avail ha)] using Classical.choose_spec (avail ha)
    have hb' : has v b (c v a) := by
      rw [hc]
      simpa [c, dif_pos (avail hb)] using Classical.choose_spec (avail hb)
    have len : (otherEndpoints (num v) (c v a) cols).length = 1 := by
      rw [otherEndpoints_length, hCol.2 _ (hv v)]
      exact fun p hp => hl p.1 (by rw [← hCol.1]; exact List.mem_map.mpr ⟨p,hp,rfl⟩)
    rcases List.length_eq_one_iff.mp len with ⟨x,hx⟩
    have hxa := mem_otherEndpoints.mpr ha'
    have hxb := mem_otherEndpoints.mpr hb'
    rw [hx] at hxa hxb
    simpa using (List.mem_singleton.mp hxa).trans (List.mem_singleton.mp hxb).symm

end H1Prefix.Seals

namespace H1Prefix.Seals
open SimpleGraph

noncomputable def excludeColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a) (k : Fin 3) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (Sym2.lift ⟨fun a b => color a b ≠ k,
    fun a b => propext (by change color a b ≠ k ↔ color b a ≠ k; rw [hsym a b])⟩)

private theorem incident_adjacency_color_filter_card {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a = color v b → a = b)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) (v : V) (k : Fin 3) :
    let S := excludeColor G color hsym k
    (S.filter (v ∈ ·)).card = 2 := by
  classical
  let c := color v
  let R := (G.neighborFinset v).filter (fun a => c a ≠ k)
  let S := excludeColor G color hsym k
  change (S.filter (v ∈ ·)).card = 2
  have gInj : Set.InjOn c (G.neighborFinset v) := by
    intro a ha b hb h
    exact hinj v (G.mem_neighborFinset v a |>.mp ha) (G.mem_neighborFinset v b |>.mp hb) h
  have img : (G.neighborFinset v).image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn gInj, hcub]
    rfl
  have rimg : R.image c = Finset.univ.erase k := by
    ext x
    simp only [Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (Finset.mem_filter.mp ha).2
    · intro h
      have hx : x ∈ (G.neighborFinset v).image c := by rw [img]; exact Finset.mem_univ _
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,rfl⟩
  have nr : R.card = 2 := by
    rw [← Finset.card_image_of_injOn (s := R) (f := c)
      (fun _ ha _ hb h => gInj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h),
      rimg,Finset.card_erase_of_mem (Finset.mem_univ k)]
    rfl
  have eqR : R.image (fun a => s(v,a)) = S.filter (v ∈ ·) := by
    ext z
    induction z using Sym2.inductionOn with
    | hf a b =>
      simp only [Finset.mem_image,Finset.mem_filter,S,R,excludeColor,SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet,Sym2.lift_mk,Sym2.mem_iff,Sym2.eq_iff]
      constructor
      · rintro ⟨x,⟨hx,hkx⟩, h | h⟩
        · rcases h with ⟨rfl,rfl⟩
          exact ⟨⟨(G.mem_neighborFinset _ _).mp hx,hkx⟩,Or.inl rfl⟩
        · rcases h with ⟨rfl,rfl⟩
          exact ⟨⟨((G.mem_neighborFinset _ _).mp hx).symm,by rwa [hsym]⟩,Or.inr rfl⟩
      · rintro ⟨⟨h,hk⟩, rfl | rfl⟩
        · exact ⟨b,⟨(G.mem_neighborFinset _ _).mpr h,hk⟩,Or.inl ⟨rfl,rfl⟩⟩
        · exact ⟨a,⟨(G.mem_neighborFinset _ _).mpr h.symm,by simpa only [c, ← hsym a v] using hk⟩,Or.inr ⟨rfl,rfl⟩⟩
  rw [← eqR, Finset.card_image_of_injective _ (fun a b h => by
    rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h₁,h₂⟩
    · exact h
    · exact h₂.trans h₁),nr]

theorem even_pair_of_symmetric_proper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a = color v b → a = b)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  classical
  let S (k : Fin 3) := excludeColor G color hsym k
  refine ⟨S 1,S 2,(by apply Finset.filter_subset),(by apply Finset.filter_subset),?_,?_,?_⟩
  · intro v
    rw [incident_adjacency_color_filter_card G color hsym hinj hcub v 1]
    exact ⟨1,rfl⟩
  · intro v
    rw [incident_adjacency_color_filter_card G color hsym hinj hcub v 2]
    exact ⟨1,rfl⟩
  · ext z
    induction z using Sym2.inductionOn with
    | hf a b =>
      simp only [Finset.mem_union,S,excludeColor,Finset.mem_filter,Sym2.lift_mk]
      constructor
      · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
      · intro h
        by_cases k : color a b = 1
        · exact Or.inr ⟨h,by rw [k]; decide⟩
        · exact Or.inl ⟨h,k⟩

end H1Prefix.Seals

namespace H1Prefix.FourSevenSeven
open Finset SimpleGraph H1Prefix.Seals
noncomputable def supportCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ a b : V, e = s(a,b) ∧ a ∈ S ∧ b ∉ S

def noSmallCyclicCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Set V, (∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.toSubgraph.verts ⊆ S) →
    (∃ (v : V) (q : G.Walk v v), q.IsCycle ∧ q.toSubgraph.verts ⊆ Sᶜ) →
    4 ≤ (supportCut G S).card

theorem cyclic_factor_cut_lb {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (hle : F ≤ G)
    (hcyc : noSmallCyclicCut G) {u v : V}
    (p : F.Walk u u) (q : F.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts) :
    4 ≤ (supportCut G p.toSubgraph.verts).card := by
  have ep : (p.mapLe hle).toSubgraph.verts = p.toSubgraph.verts := by
    ext x
    simp [SimpleGraph.Walk.mem_verts_toSubgraph,SimpleGraph.Walk.support_mapLe_eq_support]
  have eq : (q.mapLe hle).toSubgraph.verts = q.toSubgraph.verts := by
    ext x
    simp [SimpleGraph.Walk.mem_verts_toSubgraph,SimpleGraph.Walk.support_mapLe_eq_support]
  apply hcyc
  · exact ⟨u,p.mapLe hle,(SimpleGraph.Walk.isCycle_mapLe hle).2 hp, ep.le⟩
  · exact ⟨v,q.mapLe hle,(SimpleGraph.Walk.isCycle_mapLe hle).2 hq,
      fun x hx hx' => Set.disjoint_left.mp hd hx' (eq ▸ hx)⟩

end H1Prefix.FourSevenSeven
end

section

/- The portable graph handlers and cloud graph handlers use the same proof
interfaces.  This module keeps the original import name while reusing the
single checked canonical definitions rather than redeclaring them. -/
end

section

namespace H1Prefix.FourFiveNineLinked
open SimpleGraph H1Prefix.CycleIndex H1Prefix.Seals

abbrev Chart := Fin 4 ⊕ (Fin 5 ⊕ Fin 9)
abbrev S0 (i : Fin 4) : Chart := .inl i
abbrev S1 (i : Fin 5) : Chart := .inr (.inl i)
abbrev S2 (i : Fin 9) : Chart := .inr (.inr i)

def tag : Chart → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def ringAdj : Chart → Chart → Prop
  | .inl i,.inl j => j=i+1 ∨ i=j+1
  | .inr (.inl i),.inr (.inl j) => j=i+1 ∨ i=j+1
  | .inr (.inr i),.inr (.inr j) => j=i+1 ∨ i=j+1
  | _,_ => False

instance : DecidableRel ringAdj := by
  intro x y
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
    unfold ringAdj <;> infer_instance

def number : Chart ≃ Fin 18 :=
  (Equiv.sumCongr (Equiv.refl (Fin 4)) finSumFinEquiv).trans finSumFinEquiv

def label (x : Chart) : Nat := (number x).val
def decode (z : Nat) : Chart := number.symm ⟨z%18,Nat.mod_lt _ (by decide)⟩
theorem label_inj : Function.Injective label := fun _ _ h => number.injective (Fin.ext h)
@[simp] theorem decode_label (x : Chart) : decode (label x) = x := by
  apply number.injective
  simp [decode,label,Nat.mod_eq_of_lt (number x).isLt]
theorem label_decode {x : Nat} (hx : x < 18) : label (decode x) = x := by
  simp [decode,label,Nat.mod_eq_of_lt hx]
private def sumEmbedding {U W V : Type*} (f : U ↪ V) (g : W ↪ V)
    (hfg : Disjoint (Set.range f) (Set.range g)) : Sum U W ↪ V where
  toFun := Sum.elim f g
  inj' := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (f.injective h)
    · exact (Set.disjoint_left.mp hfg ⟨a,rfl⟩ ⟨b,h.symm⟩).elim
    · exact (Set.disjoint_left.mp hfg ⟨b,rfl⟩ ⟨a,h⟩).elim
    · exact congrArg Sum.inr (g.injective h)

private theorem sumEmbedding_range {U W V : Type*} (f : U ↪ V) (g : W ↪ V)
    (hfg : Disjoint (Set.range f) (Set.range g)) :
    Set.range (sumEmbedding f g hfg) = Set.range f ∪ Set.range g := by
  ext v
  constructor
  · rintro ⟨x,h⟩
    rcases x with a | b
    · exact Or.inl ⟨a,h⟩
    · exact Or.inr ⟨b,h⟩
  · rintro (⟨a,h⟩ | ⟨b,h⟩)
    · exact ⟨.inl a,h⟩
    · exact ⟨.inr b,h⟩

theorem ordered459 {V : Type*} [Finite V] {F : SimpleGraph V} {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp4 : p.length=4) (hq5 : q.length=5) (hr9 : r.length=9)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (hspan : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2) :
    ∃ E : Chart ≃ V,
      (∀ x, E x ∈ p.toSubgraph.verts ↔ tag x = 0) ∧
      (∀ x, E x ∈ r.toSubgraph.verts ↔ tag x = 2) ∧
      ∀ x y, F.Adj (E x) (E y) ↔ ringAdj x y := by
  obtain ⟨a,ar,aa⟩ := orderedCycle p hp hp4 (by decide)
  obtain ⟨b,br,ba⟩ := orderedCycle q hq hq5 (by decide)
  obtain ⟨c,cr,ca⟩ := orderedCycle r hr hr9 (by decide)
  have dbc : Disjoint (Set.range b) (Set.range c) := by rwa [br,cr]
  let bc := sumEmbedding b c dbc
  have bcr : Set.range bc = q.toSubgraph.verts ∪ r.toSubgraph.verts := by rw [sumEmbedding_range,br,cr]
  have dabc : Disjoint (Set.range a) (Set.range bc) := by
    rw [ar,bcr]
    exact disjoint_sup_right.mpr ⟨dpq,dpr⟩
  let f := sumEmbedding a bc dabc
  have fr : Set.range f = Set.univ := by rw [sumEmbedding_range,ar,bcr,hspan]
  have surj : Function.Surjective f := by
    intro t
    have h : t ∈ Set.range f := by rw [fr]; trivial
    exact h
  let E : Chart ≃ V := Equiv.ofBijective f ⟨f.injective,surj⟩
  have M0 (i : Fin 4) : E (S0 i) ∈ p.toSubgraph.verts := by rw [← ar]; exact ⟨i,rfl⟩
  have M1 (i : Fin 5) : E (S1 i) ∈ q.toSubgraph.verts := by rw [← br]; exact ⟨i,rfl⟩
  have M2 (i : Fin 9) : E (S2 i) ∈ r.toSubgraph.verts := by rw [← cr]; exact ⟨i,rfl⟩
  have subEq {z : V} (s : F.Walk z z) (hs : s.IsCycle) (t : V)
      (ht : t ∈ s.toSubgraph.verts) : s.toSubgraph.neighborSet t = F.neighborSet t := by
    have hsub : s.toSubgraph.neighborSet t ⊆ F.neighborSet t := fun _ h => h.adj_sub
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [hF,hs.ncard_neighborSet_toSubgraph_eq_two (s.mem_verts_toSubgraph.mp ht)]
  have A0 (i : Fin 4) (j : Chart) :
      F.Adj (E (S0 i)) (E j) ↔ p.toSubgraph.Adj (E (S0 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ p.toSubgraph.neighborSet _
    rw [subEq p hp _ (M0 i)]
  have A1 (i : Fin 5) (j : Chart) :
      F.Adj (E (S1 i)) (E j) ↔ q.toSubgraph.Adj (E (S1 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ q.toSubgraph.neighborSet _
    rw [subEq q hq _ (M1 i)]
  have A2 (i : Fin 9) (j : Chart) :
      F.Adj (E (S2 i)) (E j) ↔ r.toSubgraph.Adj (E (S2 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ r.toSubgraph.neighborSet _
    rw [subEq r hr _ (M2 i)]
  have tagP (z : Chart) : E z ∈ p.toSubgraph.verts ↔ tag z = 0 := by
    rcases z with z | (z | z)
    · exact iff_of_true (M0 z) rfl
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpq h (M1 z)) (by simp [tag])
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpr h (M2 z)) (by simp [tag])
  have tagR (z : Chart) : E z ∈ r.toSubgraph.verts ↔ tag z = 2 := by
    rcases z with z | (z | z)
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpr (M0 z) h) (by simp [tag])
    · exact iff_of_false (fun h => Set.disjoint_left.mp dqr (M1 z) h) (by simp [tag])
    · exact iff_of_true (M2 z) rfl
  refine ⟨E,tagP,tagR,?_⟩
  intro i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · rw [A0]; exact aa i j
  · rw [A0]; exact iff_of_false (fun h => Set.disjoint_left.mp dpq (p.toSubgraph.edge_vert h.symm) (M1 j)) id
  · rw [A0]; exact iff_of_false (fun h => Set.disjoint_left.mp dpr (p.toSubgraph.edge_vert h.symm) (M2 j)) id
  · rw [A1]; exact iff_of_false (fun h => Set.disjoint_left.mp dpq (M0 j) (q.toSubgraph.edge_vert h.symm)) id
  · rw [A1]; exact ba i j
  · rw [A1]; exact iff_of_false (fun h => Set.disjoint_left.mp dqr (q.toSubgraph.edge_vert h.symm) (M2 j)) id
  · rw [A2]; exact iff_of_false (fun h => Set.disjoint_left.mp dpr (M0 j) (r.toSubgraph.edge_vert h.symm)) id
  · rw [A2]; exact iff_of_false (fun h => Set.disjoint_left.mp dqr (M1 j) (r.toSubgraph.edge_vert h.symm)) id
  · rw [A2]; exact ca i j

end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked
open Finset SimpleGraph
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)
theorem ringAdj_tag {x y : Chart} (h : ringAdj x y) : tag x = tag y := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> first | rfl | exact h.elim
theorem tag_cases : ∀ x : Chart, tag x=0 ∨ tag x=1 ∨ tag x=2 := by decide +kernel

def crossPorts (m : Chart → Chart) (side : Nat → Bool) : Finset Chart :=
  univ.filter fun x => side (tag x)=true ∧ side (tag (m x))=false

set_option maxHeartbeats 2000000 in
theorem crossPorts_eq_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (side : Nat → Bool)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y) :
    (crossPorts m side).card =
      (supportCut G {x | side (tag (E.symm x)) = true}).card := by
  classical
  have memP (x : Chart) : x ∈ crossPorts m side ↔
    side (tag x)=true ∧ side (tag (m x))=false := by simp [crossPorts]
  apply Finset.card_bij (fun x _ => s(E x,E (m x)))
  · intro x hx
    obtain ⟨h₀,h₁⟩ := (memP x).1 hx
    simp only [supportCut,Finset.mem_filter]
    refine ⟨SimpleGraph.mem_edgeFinset.mpr ((hG _ _).2 (Or.inr rfl)),E x,E (m x),rfl,?_,?_⟩
    · simpa
    · simpa
  · intro x hx y hy h
    obtain ⟨h₀,h₁⟩ := (memP x).1 hx
    obtain ⟨h₂,h₃⟩ := (memP y).1 hy
    rcases Sym2.eq_iff.mp h with h|h
    · exact E.injective h.1
    · have hh := E.injective h.1
      rw [hh,h₃] at h₀
      cases h₀
  · intro z hz
    simp only [supportCut,Finset.mem_filter] at hz
    obtain ⟨hZ,⟨u,v,hpair,hu,hv⟩⟩ := hz
    obtain ⟨x,rfl⟩ := E.surjective u
    obtain ⟨y,rfl⟩ := E.surjective v
    have hx : side (tag x) = true := by simpa using hu
    have hy : side (tag y) = false := by simpa using hv
    have hadj : G.Adj (E x) (E y) := by rw [hpair] at hZ; exact SimpleGraph.mem_edgeFinset.mp hZ
    have hm : m x=y := ((hG x y).1 hadj).resolve_left (fun h => by
      have ht := ringAdj_tag h
      rw [ht,hy] at hx
      cases hx)
    exact ⟨x,(memP _).2 ⟨hx,by rwa [hm]⟩,by rw [hm,hpair]⟩

def tagPart (i : Nat) : Finset Chart :=
  univ.filter fun x => tag x=i

def pairPart (m : Chart → Chart) (i j : Nat) : Finset Chart :=
  (tagPart i).filter fun x => tag (m x)=j

def pairCount (m : Chart → Chart) (i j : Nat) : Nat := (pairPart m i j).card

theorem tagPart_card : (tagPart 0).card = 4 ∧ (tagPart 1).card = 5 ∧ (tagPart 2).card = 9 := by decide +kernel
theorem pairCount_symm (m : Chart → Chart) (hm : Function.Involutive m) (i j : Nat) :
    pairCount m i j = pairCount m j i := by
  apply Finset.card_bij (fun v _ => m v)
  · intro v h
    simp [pairPart,tagPart] at h ⊢
    exact ⟨h.2, (congrArg tag (hm v)).trans h.1⟩
  · intro v hv u hu h
    exact hm.injective h
  · intro v h
    refine ⟨m v, ?_, hm v⟩
    simp [pairPart,tagPart] at h ⊢
    exact ⟨h.2, (congrArg tag (hm v)).trans h.1⟩

private theorem pairPart_disjoint (m : Chart → Chart)
    (i j k l : Nat) (h : i ≠ k ∨ j ≠ l) :
    Disjoint (pairPart m i j) (pairPart m k l) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
  exact h.elim (fun ne => ne (hx.1.symm.trans hy.1)) (fun ne => ne (hx.2.symm.trans hy.2))


theorem pairCount_row (m : Chart → Chart) (i : Nat) :
    pairCount m i 0 + pairCount m i 1 + pairCount m i 2 = (tagPart i).card := by
  let A := pairPart m i 0
  let B := pairPart m i 1
  let C := pairPart m i 2
  have hAB : Disjoint A B := pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))
  have hABC : Disjoint (A ∪ B) C :=
    disjoint_sup_left.mpr ⟨pairPart_disjoint _ _ _ _ _ (Or.inr (by decide)),
      pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))⟩
  have hd : (A ∪ B) ∪ C = tagPart i := by
    ext v
    have ht := tag_cases (m v)
    simp only [A,B,C,pairPart,tagPart,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  change A.card + B.card + C.card = _
  rw [← Finset.card_union_of_disjoint hAB,← Finset.card_union_of_disjoint hABC,hd]

def nineSide (i : Nat) : Bool := decide (i = 2)
theorem cross_nine (m : Chart → Chart) :
    (crossPorts m nineSide).card = pairCount m 2 0 + pairCount m 2 1 := by
  let A := pairPart m 2 0
  let B := pairPart m 2 1
  have hAB : Disjoint A B := pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))
  have hE : crossPorts m nineSide = A ∪ B := by
    ext v
    have ht := tag_cases (m v)
    simp only [crossPorts,nineSide,Finset.mem_filter,Finset.mem_univ,true_and,
      decide_eq_true_eq,decide_eq_false_iff_not, A,B,pairPart,tagPart,Finset.mem_union]
    omega
  rw [hE,Finset.card_union_of_disjoint hAB]
  rfl

private def commonBit (x y : Chart) : Bool :=
  (List.finRange 18).any fun i => decide (ringAdj x (number.symm i) ∧ ringAdj y (number.symm i))
private def chordBit (x y : Chart) : Bool :=
  (List.finRange 9).any fun i => decide
    ((x=S2 i ∧ (y=S2 (i+3) ∨ y=S2 (i+4))) ∨
      (y=S2 i ∧ (x=S2 (i+3) ∨ x=S2 (i+4))))
private theorem chord_bits :
    ∀ x y : Chart, tag x=tag y → x≠y → ¬ ringAdj x y → (commonBit x y || chordBit x y)=true := by
  decide +kernel
theorem chord_options :
    ∀ x y : Chart, tag x=tag y → x≠y → ¬ ringAdj x y →
      (∃ z : Chart, ringAdj x z ∧ ringAdj y z) ∨
      ∃ i : Fin 9, (x=S2 i ∧ (y=S2 (i+3) ∨ y=S2 (i+4))) ∨
                     (y=S2 i ∧ (x=S2 (i+3) ∨ x=S2 (i+4))) := by
  intro x y ht hn ha
  have h := chord_bits x y ht hn ha
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨i,_,h⟩ := List.any_eq_true.mp h
    exact Or.inl ⟨number.symm i,of_decide_eq_true h⟩
  · obtain ⟨i,_,h⟩ := List.any_eq_true.mp h
    exact Or.inr ⟨i,of_decide_eq_true h⟩
def chordClass (m : Chart → Chart) : Prop :=
  ∀ x, tag x=tag (m x) → ∃ i : Fin 9,
    (x=S2 i ∧ (m x=S2 (i+3) ∨ m x=S2 (i+4))) ∨
    (m x=S2 i ∧ (x=S2 (i+3) ∨ x=S2 (i+4)))
theorem chord_classify {V : Type*} (G : SimpleGraph V) (E : Chart ≃ V)
    (m : Chart → Chart) (hn : ∀ x, m x ≠ x) (htri : G.CliqueFree 3)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hSep : ∀ x, ¬ ringAdj x (m x)) : chordClass m := by
  intro x ht
  rcases chord_options x (m x) ht (Ne.symm (hn x)) (hSep x) with ⟨z,hz,hz'⟩ | hd
  · have a := (hG x (m x)).2 (Or.inr rfl)
    have b := (hG x z).2 (Or.inl hz)
    have c := (hG (m x) z).2 (Or.inl hz')
    exact ((G.isIndepSet_neighborSet_of_triangleFree htri (E z)) b.symm c.symm a.ne a).elim
  · exact hd

theorem diag_pent (m : Chart → Chart)
    (hc : chordClass m)
    (i : Nat) (hi : i ≠ 2) : pairCount m i i = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ht : tag x=i ∧ tag (m x)=i := by simpa [tagPart,pairPart] using hx
  obtain ⟨z,hz | hz⟩ := hc x (ht.1.trans ht.2.symm)
  · rw [hz.1] at ht
    exact hi ht.1.symm
  · rcases hz.2 with hh | hh <;> rw [hh] at ht <;> exact hi ht.1.symm


theorem port_cases (m : Chart → Chart) (hm : Function.Involutive m)
    (h0 : pairCount m 0 0 = 0) (h1 : pairCount m 1 1 = 0)
    (hr : 4 ≤ (crossPorts m nineSide).card) :
    ∃ a : Fin 3, pairCount m 2 2 = 2*a.val ∧ pairCount m 0 1 = a.val ∧
       pairCount m 0 2 = 4-a.val ∧ pairCount m 1 2 = 5-a.val := by
  have a := pairCount_row m 0
  have b := pairCount_row m 1
  have c := pairCount_row m 2
  rw [tagPart_card.1] at a
  rw [tagPart_card.2.1,pairCount_symm m hm 1 0] at b
  rw [tagPart_card.2.2,pairCount_symm m hm 2 0,pairCount_symm m hm 2 1] at c
  rw [cross_nine,pairCount_symm m hm 2 0,pairCount_symm m hm 2 1] at hr
  have hx : pairCount m 0 1 < 3 := by omega
  refine ⟨⟨pairCount m 0 1,hx⟩, ?_⟩
  dsimp
  omega
end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked
open Finset

def D {n : Nat} [NeZero n] (a : Fin n) (rev : Bool) : Fin n ≃ Fin n where
  toFun x := if rev then a-x else a+x
  invFun x := if rev then a-x else x-a
  left_inv x := by cases rev <;> simp
  right_inv x := by cases rev <;> simp
def move (a : Fin 4 × Bool) (b : Fin 5 × Bool) (c : Fin 9 × Bool) : Chart ≃ Chart :=
  Equiv.sumCongr (D a.1 a.2) (Equiv.sumCongr (D b.1 b.2) (D c.1 c.2))
private theorem D4_pres :
    ∀ (a : Fin 4) (r : Bool) (x y : Fin 4),
      (D a r y = D a r x+1 ∨ D a r x = D a r y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
private theorem D5_pres :
    ∀ (a : Fin 5) (r : Bool) (x y : Fin 5),
      (D a r y = D a r x+1 ∨ D a r x = D a r y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
private theorem D9_pres :
    ∀ (a : Fin 9) (r : Bool) (x y : Fin 9),
      (D a r y = D a r x+1 ∨ D a r x = D a r y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
theorem move_pres (a : Fin 4 × Bool) (b : Fin 5 × Bool) (c : Fin 9 × Bool) (x y : Chart) :
    ringAdj (move a b c x) (move a b c y) ↔ ringAdj x y := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y)
  all_goals first | exact D4_pres _ _ _ _ | exact D5_pres _ _ _ _ | exact D9_pres _ _ _ _ | rfl
theorem move_tag (a : Fin 4 × Bool) (b : Fin 5 × Bool) (c : Fin 9 × Bool) (x : Chart) :
    tag (move a b c x) = tag x := by rcases x with x | (x | x) <;> rfl

def conjugate (m : Chart → Chart) (e : Chart ≃ Chart) (x : Chart) : Chart :=
  e.symm (m (e x))
theorem conjugate_invol (m : Chart → Chart) (e : Chart ≃ Chart) (hm : Function.Involutive m) :
  Function.Involutive (conjugate m e) := by intro x; simp [conjugate,hm (e x)]
theorem conjugate_apply (m : Chart → Chart) (e : Chart ≃ Chart) (x : Chart) :
  e (conjugate m e x) = m (e x) := e.apply_symm_apply _
theorem conjugate_ne (m : Chart → Chart) (e : Chart ≃ Chart) (hn : ∀ x, m x≠x) :
  ∀ x, conjugate m e x≠x := by
  intro x h
  exact hn (e x) ((conjugate_apply _ _ _).symm.trans (congrArg e h))
theorem tag0_iff : ∀ x : Chart, tag x = 0 ↔ ∃ i : Fin 4, x=S0 i := by decide +kernel
theorem tag1_iff : ∀ x : Chart, tag x = 1 ↔ ∃ i : Fin 5, x=S1 i := by decide +kernel
theorem tag2_iff : ∀ x : Chart, tag x = 2 ↔ ∃ i : Fin 9, x=S2 i := by decide +kernel

theorem conjugate_compat (m : Chart → Chart) (e e' : Chart ≃ Chart) (x : Chart) :
    conjugate (conjugate m e) e' x = conjugate m (e'.trans e) x := rfl
end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked
open Finset

abbrev WP := Fin 4 × Fin 5
abbrev WC := Fin 9 × Fin 9

def wiresP (m : Chart → Chart) : Finset WP :=
  univ.filter fun (i,j) => m (S0 i)=S1 j
def wiresC (m : Chart → Chart) : Finset WC :=
  univ.filter fun (i,j) => i<j ∧ m (S2 i)=S2 j
@[simp] theorem wireP_mem (m : Chart → Chart) (p : WP) :
    p∈wiresP m ↔ m (S0 p.1)=S1 p.2 := by rcases p with ⟨a,b⟩; simp [wiresP]
@[simp] theorem wireC_mem (m : Chart → Chart) (p : WC) :
    p∈wiresC m ↔ p.1<p.2 ∧ m (S2 p.1)=S2 p.2 := by rcases p with ⟨a,b⟩; simp [wiresC]

private theorem c0_inj : Function.Injective S0 := by intro a b h; exact Sum.inl.inj h
private theorem c1_inj : Function.Injective S1 := by intro a b h; exact Sum.inl.inj (Sum.inr.inj h)
private theorem c2_inj : Function.Injective S2 := by intro a b h; exact Sum.inr.inj (Sum.inr.inj h)

theorem wiresP_card (m : Chart → Chart) : (wiresP m).card=pairCount m 0 1 := by
  apply Finset.card_bij (fun x _ => S0 x.1)
  · rintro ⟨i,j⟩ hx
    have h := (wireP_mem _ _).1 hx
    simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,by rw [h]; rfl⟩
  · rintro ⟨a,b⟩ h1 ⟨c,d⟩ h2 e
    have e' : a=c := c0_inj e
    subst c
    exact Prod.ext rfl (c1_inj (((wireP_mem m _).1 h1).symm.trans ((wireP_mem m _).1 h2)))
  · intro x hx
    have H : tag x=0 ∧ tag (m x)=1 := by simpa [pairPart,tagPart] using hx
    obtain ⟨i,rfl⟩ := (tag0_iff _).1 H.1
    obtain ⟨j,hj⟩ := (tag1_iff _).1 H.2
    exact ⟨(i,j),(wireP_mem _ _).2 hj,rfl⟩

theorem wiresP_disjoint (m : Chart → Chart) (hm : Function.Involutive m)
    {p q : WP} (hp : p∈wiresP m) (hq : q∈wiresP m) (h : p≠q) :
    p.1≠q.1 ∧ p.2≠q.2 := by
  have hP := (wireP_mem _ _).1 hp
  have hQ := (wireP_mem _ _).1 hq
  constructor
  · intro e
    exact h (Prod.ext e (c1_inj (hP.symm.trans ((congrArg (fun v => m (S0 v)) e).trans hQ))))
  · intro e
    exact h (Prod.ext (c0_inj (hm.injective (hP.trans ((congrArg S1 e).trans hQ.symm)))) e)

theorem wiresC_card (m : Chart → Chart) (hm : Function.Involutive m)
    (hn : ∀ x, m x≠x) : (wiresC m).card*2=pairCount m 2 2 := by
  let U : Finset (WC × Bool) := (wiresC m).product univ
  have hU : U.card = (wiresC m).card*2 := by simp [U]
  rw [←hU]
  apply Finset.card_bij (fun x _ => if x.2 then S2 x.1.2 else S2 x.1.1)
  · rintro ⟨⟨i,j⟩,z⟩ hp
    have H := (wireC_mem m (i,j)).1 ((Finset.mem_product.mp hp).1)
    have Hr := hm (S2 i)
    rw [H.2] at Hr
    simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]
    cases z <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact ⟨rfl,by rw [H.2];rfl⟩
    · exact ⟨rfl,by rw [Hr];rfl⟩
  · rintro ⟨⟨i,j⟩,z⟩ hp ⟨⟨k,l⟩,w⟩ hq hh
    have H := (wireC_mem m (i,j)).1 ((Finset.mem_product.mp hp).1)
    have K := (wireC_mem m (k,l)).1 ((Finset.mem_product.mp hq).1)
    have Hr := hm (S2 i)
    have Kr := hm (S2 k)
    rw [H.2] at Hr
    rw [K.2] at Kr
    cases z <;> cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hh
    · have e := c2_inj hh
      subst k
      have h : j=l := c2_inj (H.2.symm.trans K.2)
      subst l; rfl
    · have e := c2_inj hh
      subst l
      have h : j=k := c2_inj (H.2.symm.trans Kr)
      subst j
      exact (lt_asymm H.1 K.1).elim
    · have e := c2_inj hh
      subst k
      have h : i=l := c2_inj (Hr.symm.trans K.2)
      subst l
      exact (lt_asymm H.1 K.1).elim
    · have e := c2_inj hh
      subst l
      have h := c2_inj (Hr.symm.trans Kr)
      subst k; rfl
  · intro v hv
    have H : tag v=2 ∧ tag (m v)=2 := by simpa [pairPart,tagPart] using hv
    obtain ⟨i,rfl⟩ := (tag2_iff v).1 H.1
    obtain ⟨j,hj⟩ := (tag2_iff _).1 H.2
    have Hr := hm (S2 i)
    rw [hj] at Hr
    have hn' : i≠j := fun e => hn (S2 i) (hj.trans (congrArg S2 e.symm))
    rcases lt_or_gt_of_ne hn' with hi | hi
    · exact ⟨((i,j),false),Finset.mem_product.mpr ⟨(wireC_mem _ _).2 ⟨hi,hj⟩,mem_univ _⟩,rfl⟩
    · exact ⟨((j,i),true),Finset.mem_product.mpr ⟨(wireC_mem _ _).2 ⟨hi,Hr⟩,mem_univ _⟩,rfl⟩

theorem wiresC_disjoint (m : Chart → Chart) (hm : Function.Involutive m)
    {p q : WC} (hp : p∈wiresC m) (hq : q∈wiresC m) (h : p≠q) :
    p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2 := by
  rcases p with ⟨i,j⟩; rcases q with ⟨k,l⟩
  have H := (wireC_mem _ _).1 hp
  have K := (wireC_mem _ _).1 hq
  have Hr := hm (S2 i)
  have Kr := hm (S2 k)
  rw [H.2] at Hr
  rw [K.2] at Kr
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    change i=k at e
    subst k
    exact h (Prod.ext rfl (c2_inj (H.2.symm.trans K.2)))
  · intro e
    change i=l at e
    subst l
    have e' := c2_inj (H.2.symm.trans Kr)
    subst k
    exact lt_asymm H.1 K.1
  · intro e
    change j=k at e
    subst k
    have e' : i=l := c2_inj (Hr.symm.trans K.2)
    subst l
    exact lt_asymm H.1 K.1
  · intro e
    change j=l at e
    subst l
    exact h (Prod.ext (c2_inj (Hr.symm.trans Kr)) rfl)
end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked
open Finset

def pShape (a : Fin 3) (k : Fin 4) : List WP :=
  if a = 0 then [] else if a = 1 then [(0,0)] else
    [(0,0),(if k.val<2 then 1 else 2,if k.val%2=0 then 1 else 2)]
def cShape (a : Fin 3) (k : Fin 9) : List WC :=
  if a=0 then [] else if a=1 then [(0,if k=0 then 3 else 4)] else
  match k.val with
  | 0 => [(0,3),(1,4)]
  | 1 => [(0,3),(1,5)]
  | 2 => [(0,3),(1,6)]
  | 3 => [(0,3),(1,7)]
  | 4 => [(0,3),(4,7)]
  | 5 => [(0,3),(4,8)]
  | 6 => [(0,4),(1,5)]
  | 7 => [(0,4),(1,6)]
  | _ => [(0,4),(2,6)]

def pmove (d : Fin 4 × Bool) (e : Fin 5 × Bool) (p : WP) : WP :=
  (D d.1 d.2 p.1,D e.1 e.2 p.2)
def csort (p : WC) : WC := if p.1<p.2 then p else p.swap
def cmove (e : Fin 9 × Bool) (p : WC) : WC :=
  csort (D e.1 e.2 p.1,D e.1 e.2 p.2)
def cLegal (p : WC) : Prop := 3≤p.2.val-p.1.val ∧ p.2.val-p.1.val≤6
instance cLegalDec (p : WC) : Decidable (cLegal p) := by unfold cLegal; infer_instance
private theorem pcover1 :
    ∀ p : WP, ∃ (i : Fin 4) (d : Fin 4×Bool) (e : Fin 5×Bool),
      ((pShape 1 i).map (pmove d e)).Perm [p] := by decide +kernel
private theorem pcover2 :
    ∀ p q : WP, p.1≠q.1 → p.2≠q.2 →
       ∃ (i : Fin 4) (d : Fin 4×Bool) (e : Fin 5×Bool),
         ((pShape 2 i).map (pmove d e)).Perm [p,q] := by decide +kernel
private theorem ccover1 :
    ∀ p : WC, cLegal p →
      ∃ (i : Fin 9) (d : Fin 9×Bool), ((cShape 1 i).map (cmove d)).Perm [p] := by decide +kernel
private theorem ccover2_inner (u : Fin 9) :
    ∀ v x y : Fin 9, cLegal (u,v) → cLegal (x,y) → u≠x → u≠y → v≠x → v≠y →
      ∃ (i : Fin 9) (d : Fin 9×Bool), ((cShape 2 i).map (cmove d)).Perm [(u,v),(x,y)] := by
  fin_cases u <;> decide +kernel

private theorem Legal_of_chord :
    ∀ (p : WC) (i : Fin 9), p.1 < p.2 →
        ((S2 p.1=S2 i ∧ (S2 p.2=S2 (i+3) ∨ S2 p.2=S2 (i+4))) ∨
        (S2 p.2=S2 i ∧ (S2 p.1=S2 (i+3) ∨ S2 p.1=S2 (i+4)))) →
      cLegal p := by decide +kernel

private theorem p_inj (d : Fin 4×Bool) (e : Fin 5×Bool) : Function.Injective (pmove d e) :=
  fun _ _ h => Prod.ext ((D _ _).injective (congrArg Prod.fst h))
    ((D _ _).injective (congrArg Prod.snd h))
private theorem csort_iff (f : Fin 9 ≃ Fin 9) (p q : WC)
    (hp : p.1<p.2) (hq : q.1<q.2)
    (h : csort (f p.1,f p.2) = csort (f q.1,f q.2)) : p=q := by
  unfold csort at h
  split at h <;> split at h
  · exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  · have a := f.injective (congrArg Prod.fst h)
    have b := f.injective (congrArg Prod.snd h)
    change p.1=q.2 at a
    change p.2=q.1 at b
    have qh : q.2 < q.1 := by rwa [a,b] at hp
    exact (lt_asymm qh hq).elim
  · have a := f.injective (congrArg Prod.snd h)
    have b := f.injective (congrArg Prod.fst h)
    change p.1=q.2 at a
    change p.2=q.1 at b
    have qh : q.2 < q.1 := by rwa [a,b] at hp
    exact (lt_asymm qh hq).elim
  · exact Prod.ext (f.injective (congrArg Prod.snd h)) (f.injective (congrArg Prod.fst h))
private theorem c_inj (d : Fin 9×Bool) (p q : WC) (hp : p.1<p.2) (hq : q.1<q.2)
    (h : cmove d p=cmove d q) : p=q := csort_iff _ _ _ hp hq h

theorem pmove_wire (m : Chart → Chart) (d : Fin 4×Bool) (e : Fin 5×Bool) (f : Fin 9×Bool)
    (p : WP) :
    p ∈ wiresP (conjugate m (move d e f)) ↔ pmove d e p∈wiresP m := by
  simp only [wireP_mem]
  rw [← (move d e f).injective.eq_iff,conjugate_apply]
  rfl

theorem cmove_wire (m : Chart → Chart) (hm : Function.Involutive m)
    (d : Fin 4×Bool) (e : Fin 5×Bool) (f : Fin 9×Bool) (p : WC) :
    p ∈ wiresC (conjugate m (move d e f)) ↔ p.1<p.2 ∧ cmove f p∈wiresC m := by
  simp only [wireC_mem]
  rw [← (move d e f).injective.eq_iff,conjugate_apply]
  let t := D f.1 f.2
  constructor
  · rintro ⟨hLt,hM⟩
    change m (S2 (t p.1))=S2 (t p.2) at hM
    refine ⟨hLt,?_⟩
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hLt (t.injective h)) with H|H
    · simpa [cmove,csort,t,H] using And.intro H hM
    · have hr := hm (S2 (t p.1))
      rw [hM] at hr
      have hno := not_lt_of_ge H.le
      simpa [cmove,csort,t,hno] using And.intro H hr
  · rintro ⟨hLt,hM⟩
    refine ⟨hLt,?_⟩
    change m (S2 (t p.1))=S2 (t p.2)
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hLt (t.injective h)) with H|H
    · exact (show t p.1 < t p.2 ∧ m (S2 (t p.1))=S2 (t p.2) by simpa [cmove,csort,t,H] using hM).2
    · have hno := not_lt_of_ge H.le
      have hc := (show t p.2<t p.1 ∧ m (S2 (t p.2))=S2 (t p.1) by simpa [cmove,csort,t,hno] using hM).2
      have h := hm (S2 (t p.2))
      rwa [hc] at h

theorem orbitP (m : Chart → Chart) (hm : Function.Involutive m) (a : Fin 3)
    (h : (wiresP m).card=a.val) :
    ∃ (i : Fin 4) (d : Fin 4×Bool) (e : Fin 5×Bool),
      ∀ p : WP, pmove d e p∈wiresP m ↔ p∈pShape a i := by
  let l := (wiresP m).toList
  have hlen : l.length=a.val := by simpa [l] using h
  have hl (p : WP) : p∈l ↔ p∈wiresP m := Finset.mem_toList
  suffices H : ∃ (i : Fin 4) (d : Fin 4×Bool) (e : Fin 5×Bool), ((pShape a i).map (pmove d e)).Perm l by
    obtain ⟨i,d,e,h⟩ := H
    refine ⟨i,d,e,?_⟩
    intro p
    rw [← hl,←h.mem_iff]
    exact ⟨fun h => by obtain ⟨j,hj,hh⟩ := List.mem_map.mp h; exact p_inj d e hh ▸ hj,
      fun h => List.mem_map.mpr ⟨p,h,rfl⟩⟩
  fin_cases a
  · have el : l=[] := List.length_eq_zero_iff.mp hlen
    exact ⟨0,(0,false),(0,false),by rw [el];exact .nil⟩
  · have hL : l.length = 1 := hlen
    have el : l=[l[0]'(by omega)] := List.eq_getElem_of_length_eq_one _ hL
    rw [el]
    exact pcover1 _
  · have hL : l.length = 2 := hlen
    generalize hp : l[0]'(by omega) = p
    generalize hq : l[1]'(by omega) = q
    have el : l=[p,q] := by
      simpa [hp,hq] using List.eq_getElem_of_length_eq_two l hL
    have hp' : p∈wiresP m := (hl p).1 (by rw [el];simp)
    have hq' : q∈wiresP m := (hl q).1 (by rw [el];simp)
    have nd : l.Nodup := (wiresP m).nodup_toList
    have hn : p≠q := by rw [el] at nd;simpa using nd
    have H := wiresP_disjoint m hm hp' hq' hn
    rw [el]
    exact pcover2 _ _ H.1 H.2


private theorem cShape_order :
    ∀ (a : Fin 3) (k : Fin 9) (p : WC), p∈cShape a k → p.1<p.2 := by decide +kernel

theorem orbitC (m : Chart → Chart) (hm : Function.Involutive m) (a : Fin 3)
    (h : (wiresC m).card=a.val) (hc : chordClass m) :
    ∃ (i : Fin 9) (d : Fin 9×Bool),
      ∀ p : WC, p.1<p.2 ∧ cmove d p∈wiresC m ↔ p∈cShape a i := by
  let l := (wiresC m).toList
  have hlen : l.length=a.val := by simpa [l] using h
  have hl (p : WC) : p∈l ↔ p∈wiresC m := Finset.mem_toList
  have hleg (p : WC) (hP : p∈l) : cLegal p := by
    have hq := (wireC_mem _ _).1 ((hl p).1 hP)
    have ht : tag (S2 p.1)=tag (m (S2 p.1)) := by rw [hq.2];rfl
    obtain ⟨i,hi⟩ := hc (S2 p.1) ht
    rw [hq.2] at hi
    exact Legal_of_chord p i hq.1 hi
  suffices H : ∃ (i : Fin 9) (d : Fin 9×Bool), ((cShape a i).map (cmove d)).Perm l by
    obtain ⟨i,d,h⟩ := H
    refine ⟨i,d,?_⟩
    intro p
    rw [← hl,←h.mem_iff]
    refine ⟨?_,fun h => ⟨cShape_order _ _ _ h, List.mem_map.mpr ⟨p,h,rfl⟩⟩⟩
    rintro ⟨hp,hM⟩
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hM
    exact (c_inj d z p (cShape_order _ _ _ hz) hp he) ▸ hz
  fin_cases a
  · have el : l=[] := List.length_eq_zero_iff.mp hlen
    exact ⟨0,(0,false),by rw [el];exact .nil⟩
  · have hL : l.length = 1 := hlen
    have el : l=[l[0]'(by omega)] := List.eq_getElem_of_length_eq_one _ hL
    have leg := hleg (l[0]'(by omega)) (List.getElem_mem (by omega))
    rw [el]
    exact ccover1 _ leg
  · obtain ⟨⟨u,v⟩,⟨x,y⟩,el⟩ : ∃ p q : WC, l=[p,q] :=
      ⟨_,_,List.eq_getElem_of_length_eq_two _ hlen⟩
    have hp' : (u,v)∈l := by rw [el];simp
    have hq' : (x,y)∈l := by rw [el];simp
    have nd : l.Nodup := (wiresC m).nodup_toList
    have hn : (u,v)≠(x,y) := by rw [el] at nd;simpa using nd
    have H := wiresC_disjoint m hm ((hl _).1 hp') ((hl _).1 hq') hn
    rw [el]
    exact ccover2_inner u v x y (hleg _ hp') (hleg _ hq') H.1 H.2.1 H.2.2.1 H.2.2.2

end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNine
open H1Prefix.Seals
def rings : List (Edge Nat) :=
  [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,8),(8,4),
   (9,10),(10,11),(11,12),(12,13),(13,14),(14,15),(15,16),(16,17),(17,9)]
def verts := List.range 18
def allowed (u v : Nat) : Bool := decide (u < 9) != decide (v < 9)
def code (m : List (Edge Nat)) : Nat := m.foldl (fun x e => 512*x + 32*e.1 + e.2) 0
structure Entry where
  fixed : List (Edge Nat)
  free : List Nat
  certs : List (Nat × Bool × Nat)
def pickColor (bits i : Nat) : Fin 3 :=
  if bits.testBit (2*i+1) then 2 else if bits.testBit (2*i) then 1 else 0
def colours (es : List (Edge Nat)) (bits : Nat) : List (Colored Nat) :=
  es.zipIdx.map (fun ei => (ei.1,pickColor bits ei.2))
def certGate (e : Entry) (p : List (Edge Nat)) (r : List Nat) : Bool :=
  match e.certs.find? (fun z => z.1 == code p) with
  | none => false
  | some (_,true,bits) => cutSeal verts r ((rings ++ e.fixed) ++ p) bits.testBit
  | some (_,false,bits) =>
    colorSeal verts r ((rings ++ e.fixed) ++ p) (colours ((rings ++ e.fixed) ++ p) bits) 2
def Outcome (e : Entry) (m : List (Edge Nat)) : Prop :=
  (∃ col, colorProperty verts ((rings ++ e.fixed) ++ m) col) ∨
  (∃ s, cutProperty verts ((rings ++ e.fixed) ++ m) s)
def check (e : Entry) : Bool :=
  verifyAny allowed (certGate e) (fun _ => false) 5 [] e.free
theorem seal_sound (e : Entry) (p r m)
    (hp : certGate e p r = true) (hs : Suffix allowed r m) : Outcome e (p ++ m) := by
  cases h : e.certs.find? (fun z => z.1 == code p) with
  | none => simp [certGate,h] at hp
  | some pair =>
    rcases pair with ⟨id,b,bits⟩
    cases b
    · have hc : colorSeal verts r ((rings ++ e.fixed) ++ p)
          (colours ((rings ++ e.fixed) ++ p) bits) 2 = true := by
        simpa only [certGate,h] using hp
      refine Or.inl ⟨colours ((rings ++ e.fixed) ++ p) bits ++ tag 2 m, ?_⟩
      simpa only [List.append_assoc] using colorSeal_sound hs hc
    · have hc : cutSeal verts r ((rings ++ e.fixed) ++ p) bits.testBit = true := by
        simpa only [certGate,h] using hp
      refine Or.inr ⟨bits.testBit, ?_⟩
      simpa only [List.append_assoc] using cutSeal_sound hs hc
theorem outcome (e : Entry) (h : check e = true) {m} (hm : Suffix allowed e.free m) :
    Outcome e m := by
  simpa using verifyAny_sound allowed (certGate e) (fun _ => false)
    (Outcome e) (seal_sound e) (by intro p h; cases h) hm 5 [] h
end H1Prefix.FourFiveNine
end

section
namespace H1Prefix.FourFiveNineLinked
open H1Prefix.Seals
abbrev allowed := H1Prefix.FourFiveNine.allowed
abbrev verts := H1Prefix.FourFiveNine.verts
def mate459 (m : Chart → Chart) (v : Nat) : Nat :=
  if v < 18 then label (m (decode v)) else
    if v % 2 = 0 then v+1 else v-1

theorem mate459_code (m : Chart → Chart) (x : Chart) :
    mate459 m (label x) = label (m x) := by
  simp [mate459,show label x < 18 from (number x).isLt]

theorem mate459_props (m : Chart → Chart)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x) :
    Function.Involutive (mate459 m) ∧ (∀ v, mate459 m v ≠ v) ∧
      ∀ v ∈ verts, mate459 m v ∈ verts := by
  have hdr (v : Nat) (hv : v < 18) : ∃ x, label x = v := ⟨decode v,label_decode hv⟩
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases hv : v < 18
    · obtain ⟨x,rfl⟩ := hdr v hv
      rw [mate459_code,mate459_code,hm x]
    · by_cases he : v%2=0
      · have h' : ¬ v+1 < 18 := by omega
        have h'' : (v+1)%2 ≠ 0 := by omega
        have hh : mate459 m v = v+1 := by simp [mate459,hv,he]
        rw [hh, mate459,if_neg h',if_neg h'']
        omega
      · have h' : ¬ v-1 < 18 := by omega
        have h'' : (v-1)%2 = 0 := by omega
        have hh : mate459 m v = v-1 := by simp [mate459,hv,he]
        rw [hh, mate459,if_neg h',if_pos h'']
        omega
  · intro v
    by_cases hv : v < 18
    · obtain ⟨x,rfl⟩ := hdr v hv
      exact fun h => hn x (label_inj ((mate459_code m x).symm.trans h))
    · by_cases he : v%2=0
      · rw [mate459,if_neg hv,if_pos he]; omega
      · rw [mate459,if_neg hv,if_neg he]; omega
  · intro v hv
    obtain ⟨x,rfl⟩ := hdr v (List.mem_range.mp hv)
    rw [mate459_code]
    exact List.mem_range.mpr (number (m x)).isLt


def freeFromFixed (fixed : List (Edge Nat)) : List Nat :=
  verts.filter fun v => !(fixed.any fun p => v == p.1 || v == p.2)

def inFixed459 (v : Nat) (fixed : List (Edge Nat)) : Prop :=
  ∃ a b : Nat, (a,b) ∈ fixed ∧ (v = a ∨ v = b)

private theorem free_iff (fixed : List (Edge Nat)) (v : Nat) :
    v ∈ freeFromFixed fixed ↔ v ∈ verts ∧ ¬ inFixed459 v fixed := by
  simp only [freeFromFixed, List.mem_filter]
  have hA : (fixed.any (fun p => v == p.1 || v == p.2)) = true ↔ inFixed459 v fixed := by
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, inFixed459]
    constructor
    · rintro ⟨⟨a,b⟩,h,e⟩
      exact ⟨a,b,h,e⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨(a,b),h,e⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hA]

theorem suffix_from_fixed459 (fixed : List (Edge Nat)) (mate : Nat → Nat)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (hV : ∀ v ∈ verts, mate v ∈ verts)
    (hF : ∀ a b, (a,b) ∈ fixed → mate a = b)
    (hFV : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hA : ∀ v ∈ verts, ¬ inFixed459 v fixed → allowed v (mate v) = true) :
    ∃ m : List (Edge Nat), Suffix allowed (freeFromFixed fixed) m ∧
      ∀ a b, ((a,b) ∈ fixed ++ m ∨ (b,a) ∈ fixed ++ m) ↔ a ∈ verts ∧ mate a = b := by
  have hFC (v : Nat) (h : inFixed459 v fixed) : inFixed459 (mate v) fixed := by
    obtain ⟨a,b,hab,hv⟩ := h
    rcases hv with hv | hv
    · exact ⟨a,b,hab,Or.inr ((congrArg mate hv).trans (hF a b hab))⟩
    · have h := hm a
      rw [hF a b hab] at h
      exact ⟨a,b,hab,Or.inl ((congrArg mate hv).trans h)⟩
  have hnFree : (freeFromFixed fixed).Nodup := by
    unfold freeFromFixed verts
    exact List.nodup_range.filter _
  have hFree (v : Nat) (hv : v ∈ freeFromFixed fixed) : mate v ∈ freeFromFixed fixed := by
    obtain ⟨hv',hnv⟩ := (free_iff fixed v).mp hv
    apply (free_iff fixed (mate v)).mpr
    exact ⟨hV v hv', fun h => hnv (hm v ▸ hFC (mate v) h)⟩
  obtain ⟨m,hSuffix,he⟩ := suffix_of_closed_matching allowed mate hm hn _ hnFree hFree
    (fun v hv => hA v ((free_iff fixed v).mp hv).1 ((free_iff fixed v).mp hv).2)
  refine ⟨m,hSuffix,?_⟩
  intro a b
  simp only [List.mem_append]
  constructor
  · rintro ((hab | hab) | (hba | hba))
    · exact ⟨(hFV a b hab).1,hF a b hab⟩
    · have h := (he a b).1 (Or.inl hab)
      exact ⟨((free_iff fixed a).1 h.1).1,h.2⟩
    · have h := hm b
      rw [hF b a hba] at h
      exact ⟨(hFV b a hba).2,h⟩
    · have h := (he a b).1 (Or.inr hba)
      exact ⟨((free_iff fixed a).1 h.1).1,h.2⟩
  · rintro ⟨ha,hab⟩
    by_cases hf : inFixed459 a fixed
    · obtain ⟨x,y,hxy,h⟩ := hf
      rcases h with rfl | rfl
      · have hh : b = y := hab.symm.trans (hF a y hxy)
        rw [hh]
        exact Or.inl (Or.inl hxy)
      · have hm' := hm x
        rw [hF x a hxy] at hm'
        have hh : b = x := hab.symm.trans hm'
        rw [hh]
        exact Or.inr (Or.inl hxy)
    · have hf' : a ∈ freeFromFixed fixed := (free_iff fixed a).2 ⟨ha,hf⟩
      rcases (he a b).2 ⟨hf',hab⟩ with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)



theorem different_allowed :
    ∀ x y : Chart, ((tag x=2 ∧ tag y≠2) ∨ (tag x≠2 ∧ tag y=2)) →
      allowed (label x) (label y) = true := by decide +kernel

theorem mate_chart_to_suffix (m : Chart → Chart)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (fixed : List (Edge Nat))
    (hf : ∀ a b, (a,b) ∈ fixed → mate459 m a = b)
    (hv : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hr : ∀ x, ¬ inFixed459 (label x) fixed → allowed (label x) (label (m x)) = true) :
    ∃ s : List (Edge Nat), Suffix allowed (freeFromFixed fixed) s ∧
      ∀ x y : Chart, m x = y ↔ (label x,label y) ∈ fixed ++ s ∨ (label y,label x) ∈ fixed ++ s := by
  obtain ⟨hm',hn',hv'⟩ := mate459_props m hm hn
  have ha (v : Nat) (h : v ∈ verts) (hnv : ¬ inFixed459 v fixed) :
      allowed v (mate459 m v) = true := by
    obtain ⟨x,rfl⟩ : ∃ x, label x = v := ⟨decode v,label_decode (List.mem_range.mp h)⟩
    rw [mate459_code]
    exact hr x hnv
  obtain ⟨s,hs,he⟩ := suffix_from_fixed459 fixed (mate459 m) hm' hn' hv' hf hv ha
  refine ⟨s,hs,?_⟩
  intro x y
  rw [he,mate459_code,label_inj.eq_iff]
  exact ⟨fun h => ⟨List.mem_range.mpr (number x).isLt,h⟩, And.right⟩
end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNine.Part00
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,10),(2,11),(3,12),(4,13)],[5,6,7,8,14,15,16,17],[(174,false,82069460947524),(89806,false,328360468171076),(89808,false,328361273477444),(23543012624,true,7695),(45982448,false,1313530134471748),(46243055,false,1313508981810244),(23676445455,true,7695),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,77619824497284)]⟩,
  ⟨[(0,9),(1,10),(2,11),(3,13),(4,12)],[5,6,7,8,14,15,16,17],[(174,false,70387158815385),(89806,false,328360468171076),(89808,false,328361273477444),(23543012624,true,3599),(45982448,false,1313530134471748),(46243055,false,1313508981810244),(23676445455,true,3599),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,70747882066584)]⟩,
  ⟨[(0,9),(1,10),(2,11),(3,14),(4,12)],[5,6,7,8,13,15,16,17],[(173,false,82055656706628),(175,false,76214757298824),(46242543,false,1137588765533764),(46242545,false,1309072897942660),(90319,false,328348173879620),(90321,false,328351395105092),(90829,false,317042009852312),(90831,false,323914103277956),(90832,false,328367715928388)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part00
end

section
namespace H1Prefix.FourFiveNine.Part01
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,10),(2,12),(3,11),(4,13)],[5,6,7,8,14,15,16,17],[(174,false,82069460947524),(89806,false,328360468171076),(89808,false,328361273477444),(23543012624,true,7695),(45982448,false,1313530134471748),(46243055,false,1313508981810244),(23676445455,true,7695),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,76245436011144)]⟩,
  ⟨[(0,9),(1,10),(2,12),(3,13),(4,11)],[5,6,7,8,14,15,16,17],[(174,false,71074353058404),(89806,false,328360468171076),(89808,false,328361273477444),(23543012624,true,15887),(45982448,false,1313530134471748),(46243055,false,1313508981810244),(23676445455,true,15887),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,70747882066584)]⟩,
  ⟨[(0,9),(1,10),(2,12),(3,14),(4,11)],[5,6,7,8,13,15,16,17],[(173,false,76571894420001),(175,false,74840368812582),(46242543,false,1302170301965464),(46242545,false,1309072897942660),(90319,false,328348173879569),(90321,false,328351395105041),(177,false,81399367668294)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part01
end

section
namespace H1Prefix.FourFiveNine.Part02
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,10),(2,12),(3,15),(4,11)],[5,6,7,8,13,14,16,17],[(173,false,79306879734297),(174,false,71074755711588),(176,false,71075561017956),(177,false,81399367668294)]⟩,
  ⟨[(0,9),(1,10),(2,12),(3,16),(4,11)],[5,6,7,8,13,14,15,17],[(173,false,79306879734297),(89293,false,328346361940241),(89295,false,328346563266833),(45720301,false,1308032593110049),(45720303,false,1304611420185745),(175,false,76572901052961),(177,false,74844395344422)]⟩,
  ⟨[(0,9),(1,10),(2,13),(3,11),(4,12)],[5,6,7,8,14,15,16,17],[(174,false,71074353058404),(89806,false,328360468171025),(89808,false,328361273477393),(23543012624,true,3599),(45982448,false,1313530134471697),(46243055,false,1313508981810193),(23676445455,true,3599),(90319,false,328348173879569),(90321,false,328351395105041),(177,false,70404284944998)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part02
end

section
namespace H1Prefix.FourFiveNine.Part03
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,10),(2,13),(3,12),(4,11)],[5,6,7,8,14,15,16,17],[(174,false,71074353058404),(89806,false,328360468171076),(89808,false,328361273477444),(23543012624,true,15887),(45982448,false,1313530134471748),(46243055,false,1313508981810244),(23676445455,true,15887),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,77619799331460)]⟩,
  ⟨[(0,9),(1,10),(2,13),(3,14),(4,11)],[5,6,7,8,12,15,16,17],[(172,false,82069385450052),(89804,false,317365435779428),(89808,false,328361273477444),(89809,false,323910882052484),(46242031,false,1302513899086948),(46242033,false,1134843209786905),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,76245473759880)]⟩,
  ⟨[(0,9),(1,10),(2,13),(3,15),(4,11)],[5,6,7,8,12,14,16,17],[(172,false,82069385450001),(174,false,80695059878472),(90316,false,321132659493158),(90318,false,322507085728136),(90321,false,328351395105041),(177,false,81742964789778)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part03
end

section
namespace H1Prefix.FourFiveNine.Part04
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,10),(2,14),(3,11),(4,12)],[5,6,7,8,13,15,16,17],[(173,false,82055656706577),(175,false,76558354420257),(46242543,false,1137588765533764),(46242545,false,1307698509456418),(90319,false,328348173879569),(90321,false,328351395105041),(90829,false,316698412730726),(90831,false,322539714791816),(90832,false,328367715928337)]⟩,
  ⟨[(0,9),(1,10),(2,14),(3,12),(4,11)],[5,6,7,8,13,15,16,17],[(173,false,75884700177033),(175,false,79307181724185),(46242543,false,1302513899086948),(46242545,false,1309072847611012),(90319,false,328348173879569),(90321,false,328351395105041),(177,false,81742964789778)]⟩,
  ⟨[(0,9),(1,10),(2,14),(3,13),(4,11)],[5,6,7,8,12,15,16,17],[(172,false,82069385450052),(175,false,79307181724185),(46242031,false,1302513899086948),(46242033,false,1304606085031057),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,76245473759880)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part04
end

section
namespace H1Prefix.FourFiveNine.Part05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,10),(2,15),(3,11),(4,12)],[5,6,7,8,13,14,16,17],[(173,false,82055656706577),(174,false,76214757298824),(176,false,71075561017956),(46504686,false,1313522484061201),(46504688,false,1489434835231300),(90830,false,322539714791714),(90832,false,328367715928337)]⟩,
  ⟨[(0,9),(1,10),(2,15),(3,12),(4,11)],[5,6,7,8,13,14,16,17],[(88782,false,328360065517841),(88784,false,322863530789153),(88785,false,319443666487697),(174,false,70387561468569),(176,false,71075561017956),(177,false,81742964789778)]⟩,
  ⟨[(0,9),(1,10),(2,15),(3,13),(4,11)],[5,6,7,8,12,14,16,17],[(172,false,82069385450001),(89292,false,316678241536409),(89296,false,317366291417444),(45720300,false,1309076270163076),(45720304,false,1313530134471697),(176,false,80696066511432),(177,false,81742964789778)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part05
end

section
namespace H1Prefix.FourFiveNine.Part06
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,10),(2,16),(3,11),(4,12)],[5,6,7,8,13,14,15,17],[(173,false,82055656706577),(89293,false,328346361940241),(89295,false,328346563266833),(23408794383,true,200207),(45720303,false,1301862643213414),(45980398,false,1313522484061201),(23541965582,true,200207),(89806,false,328360468171025),(89809,false,322537298872610),(177,false,76562380952097)]⟩,
  ⟨[(0,9),(1,10),(2,16),(3,12),(4,11)],[5,6,7,8,13,14,15,17],[(88782,false,328360065517841),(88783,false,317009494034840),(88785,false,317012715260312),(89293,false,328346361940241),(89295,false,328346563266833),(45720301,false,1304609507583121),(45720303,false,1133154720097924),(175,false,75885706809993),(177,false,77619799331460)]⟩,
  ⟨[(0,9),(1,10),(2,17),(3,11),(4,12)],[5,6,7,8,13,14,15,16],[(173,false,82055656706628),(89293,false,328346361940292),(89295,false,328346563266884),(23408532239,true,134671),(45719791,false,1313510592422980),(45980398,false,1313522484061252),(23541965070,true,134671),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,76218783830664)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part06
end

section
namespace H1Prefix.FourFiveNine.Part07
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,11),(2,13),(3,15),(4,10)],[5,6,7,8,12,14,16,17],[(172,false,80681265074760),(174,false,77589139493508),(176,false,73137137455761),(177,false,81399367668294)]⟩,
  ⟨[(0,9),(1,11),(2,14),(3,12),(4,10)],[5,6,7,8,13,15,16,17],[(173,false,79306980397593),(175,false,80681516733000),(46242543,false,1302513899086948),(46242545,false,1309072847611012),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,81399367668294)]⟩,
  ⟨[(0,9),(1,11),(2,15),(3,12),(4,10)],[5,6,7,8,13,14,16,17],[(173,false,77588887835268),(174,false,80681516733000),(176,false,75885706809993),(177,false,81399367668294)]⟩,
  ⟨[(0,9),(1,11),(2,15),(3,13),(4,10)],[5,6,7,8,12,14,16,17],[(172,false,77588887835268),(174,false,80681516733000),(90316,false,326973788539208),(90318,false,322850682849569),(90321,false,328351395105092),(177,false,81399367668294)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part07
end

section
namespace H1Prefix.FourFiveNine.Part08
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,11),(2,16),(3,12),(4,10)],[5,6,7,8,13,14,15,17],[(173,false,77588887835268),(89293,false,328346361940292),(89295,false,328346563266884),(45720301,false,1309076270163076),(45720303,false,1306329412084774),(175,false,79308792336921),(177,false,80685543264840)]⟩,
  ⟨[(0,9),(1,11),(2,16),(3,13),(4,10)],[5,6,7,8,12,14,15,17],[(172,false,77588887835268),(174,false,73135929496209),(175,false,79308792336921),(177,false,80685543264840)]⟩,
  ⟨[(0,9),(1,11),(2,17),(3,12),(4,10)],[5,6,7,8,13,14,15,16],[(173,false,70407707497113),(89293,false,321165181602086),(89295,false,321165382928678),(23408532239,true,138767),(45719791,false,1306329412084774),(45980398,false,1313522484061252),(23541965070,true,138767),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,80685543264840)]⟩,
  ⟨[(0,9),(1,12),(2,16),(3,13),(4,10)],[5,6,7,8,11,14,15,17],[(171,false,82055637832260),(174,false,73135929496209),(175,false,70718886318744),(177,false,76218793267848)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part08
end

section
namespace H1Prefix.FourFiveNine.Part09
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,9),(1,12),(2,17),(3,13),(4,10)],[5,6,7,8,11,14,15,16],[(171,false,82055637832260),(174,false,73135929496209),(45979374,false,1307698500019336),(45979376,false,1310781363790873),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,76218793267848)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,11),(3,13)],[5,6,7,8,14,15,16,17],[(174,false,81932021994129),(89806,false,328360468171076),(89808,false,328361273477444),(23543012624,true,15887),(45982448,false,1313530134471748),(46243055,false,1313508981810244),(23676445455,true,15887),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,81674273624721)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,11),(3,14)],[5,6,7,8,13,15,16,17],[(173,false,81918318416529),(175,false,81918519743121),(46242543,false,1148446491092617),(46242545,false,1313264735691844),(90319,false,328348173879620),(90321,false,328351395105092),(90829,false,328105739700548),(90831,false,284125584968036),(90832,false,328367715928388)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part09
end

section
namespace H1Prefix.FourFiveNine.Part10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,10),(2,11),(3,15)],[5,6,7,8,13,14,16,17],[(173,false,114628685795910),(174,false,81932424647313),(176,false,81933229953681),(90829,false,328105739700548),(90830,false,305840888498465),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,11),(3,16)],[5,6,7,8,13,14,15,17],[(173,false,114628685795910),(89293,false,328346361940292),(89295,false,328346563266884),(45720301,false,1313268158243908),(45720303,false,1269289614124132),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,11),(3,17)],[5,6,7,8,13,14,15,16],[(173,false,81677696176785),(89293,false,328346361940292),(89295,false,328346563266884),(23408532239,true,138767),(45719791,false,1313510592422980),(45980398,false,1313522484061252),(23541965070,true,138767),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,81939672404625)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part10
end

section
namespace H1Prefix.FourFiveNine.Part11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,10),(2,13),(3,11)],[5,6,7,8,14,15,16,17],[(174,false,70387158815385),(89806,false,328360468171076),(89808,false,328361273477444),(23543012624,true,15887),(45982448,false,1313530134471748),(46243055,false,1313508981810244),(23676445455,true,15887),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,81674248458897)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,13),(3,14)],[5,6,7,8,11,15,16,17],[(171,false,70923216818841),(175,false,81918519743121),(46241519,false,1148446478509705),(46241521,false,1313264710526020),(90319,false,328348173879620),(90321,false,328351395105092),(90827,false,327830852618564),(90831,false,284125610133860),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,13),(3,15)],[5,6,7,8,11,14,16,17],[(171,false,114903547712070),(174,false,81932424647313),(176,false,81933229953681),(90827,false,327830852618564),(90830,false,306115775580449),(90832,false,328367715928388)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part11
end

section
namespace H1Prefix.FourFiveNine.Part12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,10),(2,13),(3,16)],[5,6,7,8,11,14,15,17],[(171,false,114903547712070),(89291,false,322573930350920),(89295,false,328346563266884),(89297,false,306360424352033),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,13),(3,17)],[5,6,7,8,11,14,15,16],[(171,false,81402809094801),(89291,false,283850521725284),(89295,false,328346563266884),(89296,false,284387385035108),(45979374,false,1308024914388040),(45979376,false,1147926955239049),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,14),(3,11)],[5,6,7,8,13,15,16,17],[(173,false,70923204235929),(175,false,92913583592073),(46242543,false,1302239018296345),(46242545,false,1313264735691844),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,81674248458897)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part12
end

section
namespace H1Prefix.FourFiveNine.Part13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,10),(2,14),(3,13)],[5,6,7,8,11,15,16,17],[(171,false,70923216818841),(175,false,92638721675913),(46241519,false,1302513867629593),(46241521,false,1313264710526020),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,81674273624721)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,14),(3,15)],[5,6,7,8,11,13,16,17],[(171,false,92913583592073),(173,false,92638721675913),(176,false,81933229953681),(90827,false,327830852618564),(90829,false,328105739700548),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,14),(3,16)],[5,6,7,8,11,13,15,17],[(171,false,114903547712070),(173,false,114628685795910),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,14),(3,17)],[5,6,7,8,11,13,15,16],[(171,false,81402809094801),(173,false,81677696176785),(89803,false,322862911080776),(89805,false,322313174665544),(89808,false,328361273477444),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,15),(3,11)],[5,6,7,8,13,14,16,17],[(173,false,114628685795910),(174,false,92913583592073),(176,false,70388366774937),(177,false,81674248458897)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part13
end

section
namespace H1Prefix.FourFiveNine.Part14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,10),(2,15),(3,13)],[5,6,7,8,11,14,16,17],[(171,false,114903547712070),(174,false,81932021994129),(176,false,75885735121506),(177,false,81674273624721)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,15),(3,14)],[5,6,7,8,11,13,16,17],[(171,false,92913583592073),(173,false,81918318416529),(90315,false,322575742290248),(90317,false,284368044312932),(90321,false,328351395105092),(90827,false,327830852618564),(90829,false,328105739700548),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,15),(3,16)],[5,6,7,8,11,13,14,17],[(171,false,70925230084761),(173,false,70650368168601),(89291,false,322574131677512),(89293,false,328346361940292),(89297,false,284371466864996),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,15),(3,17)],[5,6,7,8,11,13,14,16],[(171,false,81402809094801),(173,false,81677696176785),(89291,false,322574131677512),(89293,false,328346361940292),(89296,false,306360625678625),(176,false,81939672404625)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part14
end

section
namespace H1Prefix.FourFiveNine.Part15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,10),(2,16),(3,13)],[5,6,7,8,11,14,15,17],[(171,false,114903547712070),(174,false,81932021994129),(175,false,70650166842009),(177,false,81674273624721)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,16),(3,14)],[5,6,7,8,11,13,15,17],[(171,false,114903547712070),(173,false,81918318416529),(175,false,81918519743121),(90827,false,327830852618564),(90829,false,328105739700548),(90831,false,306377751808289)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,16),(3,15)],[5,6,7,8,11,13,14,17],[(171,false,70925230084761),(173,false,70650368168601),(174,false,81932424647313),(90827,false,327830852618564),(90829,false,328105739700548),(90830,false,284388592994660)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,16),(3,17)],[5,6,7,8,11,13,14,15],[(171,false,81402809094801),(173,false,81677696176785),(45717229,false,1137208967898769),(45717231,false,1269289614124132),(89293,false,328346361940292),(89295,false,328346563266884),(89803,false,283852534991204),(89805,false,284127422073188),(89806,false,328360468171076)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part15
end

section
namespace H1Prefix.FourFiveNine.Part16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,10),(2,17),(3,13)],[5,6,7,8,11,14,15,16],[(171,false,76176716534370),(174,false,81932021994129),(45979374,false,1291274545079329),(45979376,false,1301985271292953),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,92642748207753)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,17),(3,14)],[5,6,7,8,11,13,15,16],[(171,false,114903547712070),(173,false,81918318416529),(175,false,81918519743121),(90315,false,322578963515720),(90317,false,306361229658401),(90319,false,328348173879620)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,17),(3,15)],[5,6,7,8,11,13,14,16],[(171,false,114903547712070),(173,false,114628685795910),(174,false,81932424647313),(176,false,81933229953681)]⟩,
  ⟨[(0,4),(9,12),(1,10),(2,17),(3,16)],[5,6,7,8,11,13,14,15],[(171,false,92917610123913),(173,false,92642748207753),(45717229,false,1301998169564185),(45717231,false,1269289614124132),(89293,false,328346361940292),(89295,false,328346563266884),(175,false,81920130355857)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part16
end

section
namespace H1Prefix.FourFiveNine.Part17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,13),(2,10),(3,14)],[5,6,7,8,11,15,16,17],[(171,false,92927139320457),(175,false,81918519743121),(46241519,false,1269528518796388),(46241521,false,1313264710526020),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,114659622457926)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,10),(3,15)],[5,6,7,8,11,14,16,17],[(87758,false,283830256159076),(87760,false,283831061465444),(87761,false,328102291982660),(174,false,81932424647313),(176,false,81933229953681),(177,false,114659622457926)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,10),(3,16)],[5,6,7,8,11,14,15,17],[(87758,false,322862495844680),(87759,false,284367710865764),(87761,false,328102291982660),(174,false,114917370827334),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,10),(3,17)],[5,6,7,8,11,14,15,16],[(171,false,81402809094801),(174,false,114917370827334),(45979374,false,1308024914388040),(45979376,false,1268999922459748),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,81939672404625)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part17
end

section
namespace H1Prefix.FourFiveNine.Part18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,13),(2,11),(3,14)],[5,6,7,8,10,15,16,17],[(170,false,92927139320457),(175,false,81918519743121),(46241007,false,1269528518796388),(46241009,false,1301994747012121),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,92394569929353)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,11),(3,15)],[5,6,7,8,10,14,16,17],[(170,false,114367568351814),(174,false,81932424647313),(176,false,81933229953681),(177,false,114659622457926)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,11),(3,16)],[5,6,7,8,10,14,15,17],[(170,false,114367568351814),(174,false,114917370827334),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,14),(3,15)],[5,6,7,8,10,11,16,17],[(170,false,70387640111769),(87754,false,328359986874692),(44933354,false,1489308114559633),(44933361,false,1313513813648452),(87761,false,328102291982660),(176,false,81933229953681),(177,false,70679694217881)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part18
end

section
namespace H1Prefix.FourFiveNine.Part19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,13),(2,14),(3,16)],[5,6,7,8,10,11,15,17],[(170,false,114367568351814),(87754,false,328359986874692),(44932842,false,1307475593208904),(44932849,false,1269533885408356),(87761,false,328102291982660),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,14),(3,17)],[5,6,7,8,10,11,15,16],[(170,false,114367568351814),(171,false,81402809094801),(175,false,70682915443353),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,15),(3,14)],[5,6,7,8,10,11,16,17],[(170,false,70387640111769),(87754,false,328359986874692),(44933354,false,1500303096619657),(44933361,false,1313513813648452),(87761,false,328102291982660),(176,false,92928212013705),(177,false,70679694217881)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,15),(3,16)],[5,6,7,8,10,11,14,17],[(170,false,92378409538185),(87754,false,328359986874692),(44932330,false,1301978102178841),(44932337,false,1269533885408356),(87761,false,328102291982660),(174,false,92928212013705),(177,false,81923351581329)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part19
end

section
namespace H1Prefix.FourFiveNine.Part20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,13),(2,15),(3,17)],[5,6,7,8,10,11,14,16],[(170,false,114367568351814),(171,false,81402809094801),(174,false,76180406473314),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,16),(3,14)],[5,6,7,8,10,11,15,17],[(170,false,114367568351814),(87754,false,328359986874692),(44932842,false,1307476398515272),(44932849,false,1269533885408356),(87761,false,328102291982660),(175,false,81918519743121),(177,false,76425055244898)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,16),(3,15)],[5,6,7,8,10,11,14,17],[(170,false,92378409538185),(87754,false,328359986874692),(44932330,false,1489307309253265),(44932337,false,1269533885408356),(87761,false,328102291982660),(174,false,81932424647313),(177,false,92670463644297)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,17),(3,14)],[5,6,7,8,10,11,15,16],[(170,false,114367568351814),(171,false,92394569929353),(175,false,81918519743121),(176,false,70944690344601)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part20
end

section
namespace H1Prefix.FourFiveNine.Part21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,13),(2,17),(3,15)],[5,6,7,8,10,11,14,16],[(170,false,114367568351814),(87754,false,328359986874692),(87758,false,322604800952648),(87760,false,306113133168929),(174,false,81932424647313),(176,false,81933229953681)]⟩,
  ⟨[(0,4),(9,12),(1,13),(2,17),(3,16)],[5,6,7,8,10,11,14,15],[(170,false,70395693175449),(87754,false,328359986874692),(87758,false,322604800952648),(87759,false,284127195580772),(174,false,70945495650969),(175,false,81920130355857)]⟩,
  ⟨[(0,4),(9,12),(1,14),(2,10),(3,15)],[5,6,7,8,11,13,16,17],[(171,false,92638762570377),(173,false,75885131141730),(176,false,81933229953681),(90827,false,327830852618564),(90829,false,328105739700548),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,12),(1,14),(2,10),(3,16)],[5,6,7,8,11,13,15,17],[(87757,false,322862495844680),(87759,false,284367710865764),(87761,false,328102291982660),(173,false,114903667249734),(175,false,81920130355857),(177,false,81923351581329)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part21
end

section
namespace H1Prefix.FourFiveNine.Part22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,14),(2,11),(3,15)],[5,6,7,8,10,13,16,17],[(170,false,92638762570377),(173,false,114903667249734),(176,false,81933229953681),(177,false,70679669052057)]⟩,
  ⟨[(0,4),(9,12),(1,14),(2,13),(3,15)],[5,6,7,8,10,11,16,17],[(170,false,70387640111769),(87754,false,328359986874692),(44933354,false,1489308114559633),(44933361,false,1313513813648452),(87761,false,328102291982660),(176,false,81933229953681),(177,false,70679694217881)]⟩,
  ⟨[(0,4),(9,12),(1,14),(2,13),(3,16)],[5,6,7,8,10,11,15,17],[(87243,false,328346242402628),(87247,false,284092861532516),(87249,false,284096082757988),(87754,false,328359986874692),(44932842,false,1307475593208904),(44932849,false,1307767647315016),(87761,false,328102291982660),(175,false,81920130355857),(177,false,81923351581329)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part22
end

section
namespace H1Prefix.FourFiveNine.Part23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,12),(1,14),(2,15),(3,16)],[5,6,7,8,10,11,13,17],[(87243,false,328346242402628),(87245,false,328071380486468),(44671723,false,1312993271161924),(44671725,false,1313268158243908),(87754,false,328359986874692),(44931818,false,1312972681585732),(44931825,false,1313264735691844),(87761,false,328102291982660),(173,false,70925349622425),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,12),(1,14),(2,16),(3,15)],[5,6,7,8,10,11,13,17],[(87243,false,328346242402628),(87245,false,328071380486468),(44671723,false,1312993271161924),(44671725,false,1313268158243908),(87754,false,328359986874692),(44931818,false,1312972681585732),(44931825,false,1313264735691844),(87761,false,328102291982660),(173,false,70925349622425),(177,false,92917930988169)]⟩,
  ⟨[(0,4),(9,12),(1,14),(2,17),(3,15)],[5,6,7,8,10,11,13,16],[(87243,false,328346242402628),(87245,false,328071380486468),(44671211,false,1269014953534564),(44671213,false,1269289840616548),(171,false,75902298165858),(173,false,76177185247842),(176,false,81933229953681)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part23
end

section
namespace H1Prefix.FourFiveNine.Part24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,10),(2,11),(3,12)],[5,6,7,8,14,15,16,17],[(174,false,70387158815385),(89806,false,328360468171076),(89808,false,328361273477444),(23543012624,true,7183),(45982448,false,1313530134471748),(46243055,false,1313508981810244),(23676445455,true,7183),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,81399399125649)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,11),(3,14)],[5,6,7,8,12,15,16,17],[(172,false,70648329736857),(175,false,81918519743121),(46242031,false,1291518703117345),(46242033,false,1312989861192772),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,92394563637897)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,11),(3,15)],[5,6,7,8,12,14,16,17],[(172,false,114628685795910),(174,false,81932424647313),(176,false,81933229953681),(90828,false,328105739700548),(46505196,false,1269542480323684),(46505200,false,1500292762116745),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,11),(3,16)],[5,6,7,8,12,14,15,17],[(172,false,114628685795910),(174,false,114367615537734),(175,false,81920130355857),(177,false,81923351581329)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part24
end

section
namespace H1Prefix.FourFiveNine.Part25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,10),(2,11),(3,17)],[5,6,7,8,12,14,15,16],[(172,false,81677696176785),(174,false,92394563637897),(45979886,false,1307475177972808),(45979888,false,1269549677749348),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,12),(3,11)],[5,6,7,8,14,15,16,17],[(174,false,70387158815385),(89806,false,328360468171076),(89808,false,328361273477444),(23543012624,true,7183),(45982448,false,1313530134471748),(46243055,false,1313508981810244),(23676445455,true,7183),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,92394513306249)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,12),(3,14)],[5,6,7,8,11,15,16,17],[(171,false,76145886827106),(175,false,81918519743121),(46241519,false,1148171604010633),(46241521,false,1291274545079329),(90319,false,328348173879620),(90321,false,328351395105092),(90827,false,283850521725284),(90831,false,283850735634788),(90832,false,328367715928388)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part25
end

section
namespace H1Prefix.FourFiveNine.Part26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,10),(2,12),(3,15)],[5,6,7,8,11,14,16,17],[(171,false,114903547712070),(174,false,81932424647313),(176,false,81933229953681),(90827,false,322608182610248),(90830,false,306115775580449),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,12),(3,16)],[5,6,7,8,11,14,15,17],[(171,false,114903547712070),(174,false,114367615537734),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,12),(3,17)],[5,6,7,8,11,14,15,16],[(171,false,92394513306249),(174,false,114367615537734),(45979374,false,1291274545079329),(45979376,false,1269549677749348),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,14),(3,11)],[5,6,7,8,12,15,16,17],[(172,false,81931946496657),(175,false,92913583592073),(46242031,false,1307736512472136),(46242033,false,1312989861192772),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,92394563637897)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part26
end

section
namespace H1Prefix.FourFiveNine.Part27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,10),(2,14),(3,12)],[5,6,7,8,11,15,16,17],[(171,false,81918205170321),(175,false,92638721675913),(46241519,false,1302513867629593),(46241521,false,1307767216350280),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,81399399125649)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,14),(3,15)],[5,6,7,8,11,12,16,17],[(171,false,92913583592073),(172,false,92638721675913),(176,false,81933229953681),(90827,false,316835864267033),(90828,false,328105739700548),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,14),(3,16)],[5,6,7,8,11,12,15,17],[(171,false,114903547712070),(172,false,114628685795910),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,14),(3,17)],[5,6,7,8,11,12,15,16],[(171,false,92394563637897),(172,false,81677696176785),(89803,false,322862911080776),(89804,false,306112554354977),(89808,false,328361273477444),(176,false,81939672404625)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part27
end

section
namespace H1Prefix.FourFiveNine.Part28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,10),(2,15),(3,11)],[5,6,7,8,12,14,16,17],[(172,false,81931946496657),(174,false,92913583592073),(176,false,76435458953826),(90828,false,328105739700548),(46505196,false,1269542480323684),(46505200,false,1301978954671129),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,15),(3,12)],[5,6,7,8,11,14,16,17],[(171,false,81918205170321),(174,false,92638721675913),(176,false,92378406392457),(177,false,81399399125649)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,15),(3,14)],[5,6,7,8,11,12,16,17],[(171,false,92913583592073),(172,false,92638721675913),(176,false,92378456724105),(46503660,false,1313522408563780),(46503664,false,1308025921021000),(90828,false,328105739700548),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,15),(3,16)],[5,6,7,8,11,12,14,17],[(171,false,70925230084761),(172,false,92378406392457),(174,false,92378456724105),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,15),(3,17)],[5,6,7,8,11,12,14,16],[(171,false,114903547712070),(172,false,81677696176785),(174,false,114367615537734),(176,false,81939672404625)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part28
end

section
namespace H1Prefix.FourFiveNine.Part29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,10),(2,16),(3,11)],[5,6,7,8,12,14,15,17],[(172,false,81931946496657),(174,false,114367615537734),(175,false,70925016175257),(177,false,92917610123913)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,16),(3,14)],[5,6,7,8,11,12,15,17],[(171,false,114903547712070),(172,false,114628685795910),(175,false,81918519743121),(177,false,76150177600098)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,16),(3,15)],[5,6,7,8,11,12,14,17],[(171,false,70925230084761),(172,false,92378406392457),(174,false,81932424647313),(90827,false,322870158838088),(90828,false,328105739700548),(90830,false,284388592994660)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,16),(3,17)],[5,6,7,8,11,12,14,15],[(171,false,92917610123913),(172,false,81677696176785),(174,false,70395740361369),(89803,false,322863716387144),(89804,false,284127422073188),(89806,false,328360468171076)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,17),(3,11)],[5,6,7,8,12,14,15,16],[(172,false,81931946496657),(174,false,92394563637897),(45979886,false,1290999683163169),(45979888,false,1269549677749348),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,92917610123913)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part29
end

section
namespace H1Prefix.FourFiveNine.Part30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,10),(2,17),(3,14)],[5,6,7,8,11,12,15,16],[(171,false,92394563637897),(172,false,114628685795910),(175,false,81918519743121),(176,false,70394935055001)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,17),(3,15)],[5,6,7,8,11,12,14,16],[(171,false,114903547712070),(172,false,114628685795910),(174,false,81932424647313),(176,false,81933229953681)]⟩,
  ⟨[(0,4),(9,13),(1,10),(2,17),(3,16)],[5,6,7,8,11,12,14,15],[(171,false,92917610123913),(172,false,92642748207753),(174,false,70395740361369),(175,false,81920130355857)]⟩,
  ⟨[(0,4),(9,13),(1,11),(2,10),(3,14)],[5,6,7,8,12,15,16,17],[(172,false,70648329736857),(175,false,81918519743121),(46242031,false,1291243838055457),(46242033,false,1312989861192772),(90319,false,328348173879620),(90321,false,328351395105092),(177,false,92669428699785)]⟩,
  ⟨[(0,4),(9,13),(1,11),(2,10),(3,15)],[5,6,7,8,12,14,16,17],[(172,false,114917295329862),(174,false,81932424647313),(176,false,81933229953681),(90828,false,328105739700548),(46505196,false,1268992750199908),(46505200,false,1268993605837924),(90832,false,328367715928388)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part30
end

section
namespace H1Prefix.FourFiveNine.Part31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,11),(2,10),(3,16)],[5,6,7,8,12,14,15,17],[(172,false,114917295329862),(89292,false,322573930350920),(89295,false,328346563266884),(89297,false,306085546707233),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,13),(1,11),(2,10),(3,17)],[5,6,7,8,12,14,15,16],[(172,false,81677696176785),(174,false,92669428699785),(45979886,false,1307475177972808),(45979888,false,1291247864587297),(89806,false,328360468171076),(89808,false,328361273477444),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,13),(1,11),(2,14),(3,15)],[5,6,7,8,10,12,16,17],[(170,false,70937363944089),(172,false,70937367089817),(176,false,81933229953681),(90826,false,317110729328921),(90828,false,328105739700548),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,13),(1,11),(2,14),(3,16)],[5,6,7,8,10,12,15,17],[(170,false,114917292184134),(172,false,114917295329862),(175,false,81920130355857),(177,false,81923351581329)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part31
end

section
namespace H1Prefix.FourFiveNine.Part32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,11),(2,14),(3,17)],[5,6,7,8,10,12,15,16],[(170,false,92669428699785),(172,false,81677696176785),(89802,false,322862911080776),(89804,false,306112554354977),(89808,false,328361273477444),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,13),(1,11),(2,15),(3,14)],[5,6,7,8,10,12,16,17],[(170,false,81643440771729),(172,false,70937367089817),(90314,false,284093166668132),(90316,false,322850619935048),(90321,false,328351395105092),(46503148,false,1313233799029828),(46503152,false,1268993605837924),(90828,false,328105739700548),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,13),(1,11),(2,15),(3,16)],[5,6,7,8,10,12,14,17],[(170,false,92928133370505),(172,false,92928136516233),(89290,false,328071484295492),(89292,false,322849009322312),(89297,false,284371466864996),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,13),(1,11),(2,15),(3,17)],[5,6,7,8,10,12,14,16],[(170,false,114917292184134),(172,false,81677696176785),(89290,false,328071484295492),(89292,false,322849009322312),(89296,false,306360625678625),(176,false,81939672404625)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part32
end

section
namespace H1Prefix.FourFiveNine.Part33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,14),(2,10),(3,15)],[5,6,7,8,11,12,16,17],[(171,false,76434867556962),(172,false,70387636966041),(176,false,81933229953681),(90827,false,316835864267033),(90828,false,328105739700548),(90832,false,328367715928388)]⟩,
  ⟨[(0,4),(9,13),(1,14),(2,10),(3,16)],[5,6,7,8,11,12,15,17],[(87756,false,328359990020420),(87759,false,284367710865764),(87761,false,284370932091236),(88267,false,328346248694084),(88271,false,322574093928776),(88273,false,327827442649412),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,13),(1,14),(2,10),(3,17)],[5,6,7,8,11,12,15,16],[(171,false,70407820743321),(172,false,81677696176785),(175,false,114903868576326),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,13),(1,14),(2,11),(3,15)],[5,6,7,8,10,12,16,17],[(170,false,70937363944089),(172,false,92913640215177),(176,false,81933229953681),(90826,false,317110729328921),(90828,false,328105739700548),(90832,false,328367715928388)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part33
end

section
namespace H1Prefix.FourFiveNine.Part34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,14),(2,11),(3,16)],[5,6,7,8,10,12,15,17],[(170,false,114628789604934),(88266,false,328071383632196),(88271,false,322848958990664),(88273,false,327827442649412),(175,false,81920130355857),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,13),(1,14),(2,11),(3,17)],[5,6,7,8,10,12,15,16],[(170,false,70682685805209),(172,false,81677696176785),(175,false,114903868576326),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,13),(1,14),(2,12),(3,15)],[5,6,7,8,10,11,16,17],[(170,false,70387640111769),(171,false,92913640215177),(176,false,81933229953681),(177,false,70404819718809)]⟩,
  ⟨[(0,4),(9,13),(1,14),(2,12),(3,16)],[5,6,7,8,10,11,15,17],[(170,false,114628789604934),(87754,false,328359986874692),(87759,false,306370831206689),(87761,false,322604800952648),(175,false,81920130355857),(177,false,81923351581329)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part34
end

section
namespace H1Prefix.FourFiveNine.Part35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,14),(2,15),(3,16)],[5,6,7,8,10,11,12,17],[(170,false,70650471977625),(87754,false,328359986874692),(87756,false,328359990020420),(44933866,false,1137471695955601),(44933868,false,1313268158243908),(88266,false,328071383632196),(88267,false,328346248694084),(88273,false,327827442649412),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,13),(1,14),(2,15),(3,17)],[5,6,7,8,10,11,12,16],[(170,false,114628789604934),(87754,false,328359986874692),(87756,false,328359990020420),(44933354,false,1307738223748168),(44933356,false,1269289840616548),(172,false,81677696176785),(176,false,81939672404625)]⟩,
  ⟨[(0,4),(9,13),(1,14),(2,16),(3,15)],[5,6,7,8,10,11,12,17],[(170,false,70650471977625),(87754,false,328359986874692),(87756,false,328359990020420),(44933866,false,1148466275362441),(44933868,false,1313268158243908),(88266,false,328071383632196),(88267,false,328346248694084),(88273,false,327827442649412),(177,false,92917930988169)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part35
end

section
namespace H1Prefix.FourFiveNine.Part36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,14),(2,17),(3,15)],[5,6,7,8,10,11,12,16],[(170,false,114628789604934),(87754,false,328359986874692),(87756,false,328359990020420),(44933354,false,1307741444973640),(44933356,false,1269289840616548),(172,false,76177185247842),(176,false,81933229953681)]⟩,
  ⟨[(0,4),(9,13),(1,14),(2,17),(3,16)],[5,6,7,8,10,11,12,15],[(170,false,92642852016777),(87754,false,328359986874692),(87756,false,328359990020420),(44932842,false,1148201933547145),(44932844,false,1269289840616548),(88266,false,328071383632196),(88267,false,328346248694084),(88271,false,283852346247524),(175,false,81920130355857)]⟩,
  ⟨[(0,4),(9,13),(1,15),(2,10),(3,16)],[5,6,7,8,11,12,14,17],[(171,false,92928347280009),(172,false,70650368168601),(174,false,76147761680994),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(9,13),(1,15),(2,11),(3,16)],[5,6,7,8,10,12,14,17],[(170,false,92928347280009),(172,false,76422576411234),(174,false,114917773480518),(177,false,81923351581329)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part36
end

section
namespace H1Prefix.FourFiveNine.Part37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(9,13),(1,15),(2,14),(3,16)],[5,6,7,8,10,11,12,17],[(170,false,70650471977625),(87754,false,328359986874692),(87756,false,328359990020420),(44933866,false,1137471695955601),(44933868,false,1313268158243908),(88266,false,328071383632196),(88267,false,328346248694084),(88273,false,327827442649412),(177,false,81923351581329)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,13),(2,11),(3,14)],[6,7,8,15,16,17],[(0,false,20070804034146)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,13),(2,11),(3,15)],[6,7,8,14,16,17],[(206,false,428965367925017),(106734,false,1216753650967585),(106737,false,1313513813648452),(209,false,432281018714393)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,13),(2,14),(3,15)],[6,7,8,11,16,17],[(0,false,28880988607074)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,13),(2,14),(3,16)],[6,7,8,11,15,17],[(203,false,424553644050713),(207,false,433349923719449),(107243,false,1308045479060548),(107247,false,1225569472685089)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,13),(2,14),(3,17)],[6,7,8,11,15,16],[(203,false,424553644050713),(207,false,433349923719449),(106731,false,1216756872193057),(106735,false,1313510592422980)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,13),(2,15),(3,16)],[6,7,8,11,14,17],[(0,false,28868694315618)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part37
end

section
namespace H1Prefix.FourFiveNine.Part38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,11),(3,13)],[6,7,8,15,16,17],[(0,false,22283524051554)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,11),(3,15)],[6,7,8,13,16,17],[(0,false,24482943144546)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,11),(3,16)],[6,7,8,13,15,17],[(205,false,423454123247897),(207,false,424553832794393),(209,false,432281018714393)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,11),(3,17)],[6,7,8,13,15,16],[(0,false,26702105612898)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,13),(3,15)],[6,7,8,11,16,17],[(0,false,22283939287650)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,13),(3,16)],[6,7,8,11,15,17],[(203,false,426766364068121),(207,false,423454349740313),(209,false,432281043880217)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,13),(3,17)],[6,7,8,11,15,16],[(0,false,27801626415714)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,15),(3,16)],[6,7,8,11,13,17],[(0,false,28868694315618)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,15),(3,17)],[6,7,8,11,13,16],[(203,false,428965783161113),(205,false,426766779304217),(208,false,433364633930009)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,14),(2,16),(3,17)],[6,7,8,11,13,15],[(0,false,28888236364386)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,11),(3,13)],[6,7,8,14,16,17],[(206,false,422368721258777),(208,false,428966374557977),(209,false,432281018714393)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,11),(3,14)],[6,7,8,13,16,17],[(0,false,23369530020450)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part38
end

section
namespace H1Prefix.FourFiveNine.Part39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,11),(3,16)],[6,7,8,13,14,17],[(0,false,20072817300066)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,11),(3,17)],[6,7,8,13,14,16],[(0,false,26702105612898)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,13),(3,14)],[6,7,8,11,16,17],[(0,false,28866882376290)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,13),(3,16)],[6,7,8,11,14,17],[(0,false,18973321663074)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,13),(3,17)],[6,7,8,11,14,16],[(0,false,27801626415714)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,14),(3,16)],[6,7,8,11,13,17],[(203,false,427852370037017),(205,false,433349722392857),(107243,false,1311344003720260),(107245,false,1312443524523076)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,14),(3,17)],[6,7,8,11,13,16],[(203,false,427852370037017),(205,false,433349722392857),(106731,false,1304714715407428),(106733,false,1303615219770436)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,15),(2,16),(3,17)],[6,7,8,11,13,14],[(0,false,28888236364386)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,16),(2,11),(3,13)],[6,7,8,14,15,17],[(105711,false,1313508981810244),(105713,false,1220054591546401),(207,false,423455935187225),(209,false,432281018714393)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,16),(2,11),(3,14)],[6,7,8,13,15,17],[(105199,false,1306926441374788),(105201,false,1311340593751108),(207,false,423455935187225),(209,false,432281018714393)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part39
end

section
namespace H1Prefix.FourFiveNine.Part40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,5),(9,12),(10,16),(2,11),(3,15)],[6,7,8,13,14,17],[(0,false,22284732011106)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,16),(2,11),(3,17)],[6,7,8,13,14,15],[(0,false,26702105612898)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,16),(2,13),(3,14)],[6,7,8,11,15,17],[(0,false,28866882376290)]⟩,
  ⟨[(0,4),(1,5),(9,12),(10,16),(2,13),(3,15)],[6,7,8,11,14,17],[(0,false,22284744594018)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,16),(2,10),(3,11)],[6,7,8,14,15,17],[(0,false,28880507310690)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,16),(2,10),(3,14)],[6,7,8,11,15,17],[(203,false,433349602855193),(207,false,423455960353049),(209,false,427856355674393)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,16),(2,10),(3,15)],[6,7,8,11,14,17],[(0,false,22284744594018)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,16),(2,10),(3,17)],[6,7,8,11,14,15],[(0,false,22291187044962)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,16),(2,11),(3,14)],[6,7,8,10,15,17],[(202,false,433363347327257),(106218,false,1306926642701380),(106225,false,1308043330528324),(209,false,432281018714393)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,16),(2,11),(3,17)],[6,7,8,10,14,15],[(0,false,26702105612898)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,17),(2,10),(3,11)],[6,7,8,14,15,16],[(0,false,28880507310690)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,17),(2,10),(3,14)],[6,7,8,11,15,16],[(203,false,433349602855193),(106219,false,1225561957540897),(106224,false,1313523692020804),(208,false,427856355674393)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part40
end

section
namespace H1Prefix.FourFiveNine.Part41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,5),(9,12),(13,17),(2,10),(3,15)],[6,7,8,11,14,16],[(203,false,433349602855193),(105707,false,1302548044915780),(105712,false,1304734175667268),(208,false,427856355674393)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,17),(2,10),(3,16)],[6,7,8,11,14,15],[(0,false,17894012949090)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,17),(2,14),(3,15)],[6,7,8,10,11,16],[(0,false,28880988607074)]⟩,
  ⟨[(0,4),(1,5),(9,12),(13,17),(2,14),(3,16)],[6,7,8,10,11,15],[(0,false,20093082866274)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,14),(2,11),(3,12)],[6,7,8,15,16,17],[(0,false,28866769130082)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,14),(2,11),(3,15)],[6,7,8,12,16,17],[(0,false,24482943144546)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,14),(2,11),(3,16)],[6,7,8,12,15,17],[(204,false,433363350472985),(207,false,424553832794393),(209,false,427883036166425)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,14),(2,11),(3,17)],[6,7,8,12,15,16],[(0,false,17906140516962)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,14),(2,15),(3,16)],[6,7,8,11,12,17],[(0,false,28868694315618)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,14),(2,15),(3,17)],[6,7,8,11,12,16],[(203,false,428965783161113),(204,false,422368796756249),(208,false,433364633930009)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,15),(2,11),(3,12)],[6,7,8,14,16,17],[(0,false,28866769130082)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part41
end

section
namespace H1Prefix.FourFiveNine.Part42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,5),(9,13),(10,15),(2,11),(3,14)],[6,7,8,12,16,17],[(204,false,433363350472985),(208,false,428966374557977),(107244,false,1312443524523076),(107248,false,1313530134471748)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,15),(2,11),(3,16)],[6,7,8,12,14,17],[(0,false,20072817300066)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,15),(2,11),(3,17)],[6,7,8,12,14,16],[(204,false,433363350472985),(105708,false,1302527854847044),(105712,false,1302528710485060),(208,false,428966374557977)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,15),(2,12),(3,14)],[6,7,8,11,16,17],[(0,false,17885956739682)]⟩,
  ⟨[(0,4),(1,5),(9,13),(10,15),(2,12),(3,16)],[6,7,8,11,14,17],[(0,false,18973321663074)]⟩,
  ⟨[(0,4),(1,5),(9,13),(11,15),(2,10),(3,12)],[6,7,8,14,16,17],[(0,false,27767270347362)]⟩,
  ⟨[(0,4),(1,5),(9,13),(11,15),(2,10),(3,14)],[6,7,8,12,16,17],[(0,false,20084951159394)]⟩,
  ⟨[(0,4),(1,5),(9,13),(11,15),(2,10),(3,16)],[6,7,8,12,14,17],[(204,false,432250107218201),(206,false,428951824779545),(107244,false,1312443524523076),(107246,false,1131026103739492)]⟩,
  ⟨[(0,4),(1,5),(9,13),(11,15),(2,10),(3,17)],[6,7,8,12,14,16],[(204,false,432250107218201),(206,false,428951824779545),(106732,false,1309112550106180),(106734,false,1131026103739492)]⟩,
  ⟨[(0,4),(1,5),(9,13),(11,15),(2,12),(3,16)],[6,7,8,10,14,17],[(0,false,24470651998818)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part42
end

section
namespace H1Prefix.FourFiveNine.Part43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,5),(9,13),(11,15),(2,16),(3,17)],[6,7,8,10,12,14],[(0,false,28888236364386)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,13),(2,11),(3,14)],[5,7,8,15,16,17],[(175,false,117185516160644),(90351,false,1216066456200841),(90353,false,1839655902323737),(177,false,164278508210504)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,13),(2,11),(3,15)],[5,7,8,14,16,17],[(174,false,160945731291464),(176,false,117173221869188),(177,false,164278508210504)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,13),(2,14),(3,15)],[5,7,8,11,16,17],[(171,false,165357455165768),(176,false,117173221869188),(90859,false,1831928527660057),(90864,false,1224882277918345)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,13),(2,14),(3,16)],[5,7,8,11,15,17],[(171,false,165357455165768),(175,false,169755915864392),(177,false,117192763917956)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,13),(2,14),(3,17)],[5,7,8,11,15,16],[(171,false,165357455165768),(175,false,169755915864392),(176,false,117176443094660)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,13),(2,15),(3,16)],[5,7,8,11,14,17],[(87790,false,1840738712232985),(87793,false,1223793025558153),(174,false,169742010960200),(177,false,117192763917956)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part43
end

section
namespace H1Prefix.FourFiveNine.Part44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,11),(3,13)],[5,7,8,15,16,17],[(175,false,165357870401864),(90351,false,1831928716403737),(90353,false,1839655902323737),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,11),(3,15)],[5,7,8,13,16,17],[(173,false,163158451308872),(176,false,117173221869188),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,11),(3,16)],[5,7,8,13,15,17],[(173,false,163158451308872),(175,false,165357870401864),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,11),(3,17)],[5,7,8,13,15,16],[(173,false,163158451308872),(175,false,165357870401864),(176,false,117176443094660)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,13),(3,15)],[5,7,8,11,16,17],[(171,false,159846210488648),(176,false,117173221869188),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,13),(3,16)],[5,7,8,11,15,17],[(171,false,159846210488648),(175,false,163158866544968),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,13),(3,17)],[5,7,8,11,15,16],[(171,false,159846210488648),(175,false,163158866544968),(176,false,117176443094660)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part44
end

section
namespace H1Prefix.FourFiveNine.Part45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,15),(3,16)],[5,7,8,11,13,17],[(171,false,160945920035144),(173,false,159846436981064),(177,false,117192763917956)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,15),(3,17)],[5,7,8,11,13,16],[(171,false,160945920035144),(173,false,159846436981064),(176,false,169743621572936)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,14),(2,16),(3,17)],[5,7,8,11,13,15],[(171,false,116102706251396),(173,false,116102731417220),(175,false,169756721170760)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,11),(3,13)],[5,7,8,14,16,17],[(174,false,164244457277768),(176,false,160947744557384),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,11),(3,14)],[5,7,8,13,16,17],[(173,false,117185113507460),(176,false,160947744557384),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,11),(3,16)],[5,7,8,13,14,17],[(173,false,110589070820996),(174,false,164244457277768),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,11),(3,17)],[5,7,8,13,14,16],[(173,false,116102731417220),(174,false,164244457277768),(176,false,160947744557384)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,13),(3,14)],[5,7,8,11,16,17],[(171,false,106190408795780),(176,false,159848248920392),(177,false,168676553673032)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part45
end

section
namespace H1Prefix.FourFiveNine.Part46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,13),(3,16)],[5,7,8,11,14,17],[(171,false,112788062094980),(174,false,169741809633608),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,13),(3,17)],[5,7,8,11,14,16],[(171,false,116102706251396),(174,false,169741809633608),(176,false,159848248920392)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,14),(3,16)],[5,7,8,11,13,17],[(171,false,158760808499528),(173,false,169755513211208),(177,false,117192763917956)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,14),(3,17)],[5,7,8,11,13,16],[(171,false,158760808499528),(173,false,169755513211208),(176,false,117176443094660)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,15),(2,16),(3,17)],[5,7,8,11,13,14],[(171,false,165358461798728),(173,false,163159470524744),(89323,false,1831930540925977),(89325,false,1830831045288985)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,16),(2,11),(3,13)],[5,7,8,14,15,17],[(174,false,117171409929860),(175,false,163159659268424),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,16),(2,11),(3,14)],[5,7,8,13,15,17],[(173,false,117185113507460),(175,false,163159659268424),(177,false,167577032870216)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part46
end

section
namespace H1Prefix.FourFiveNine.Part47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(9,12),(10,16),(2,11),(3,15)],[5,7,8,13,14,17],[(173,false,110589070820996),(174,false,117171611256452),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,16),(2,11),(3,17)],[5,7,8,13,14,15],[(173,false,115003223197316),(89325,false,1219367396779657),(89327,false,1830830818796569),(175,false,163159659268424)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,16),(2,13),(3,14)],[5,7,8,11,15,17],[(87791,false,1834142266893337),(87793,false,1838556419269657),(175,false,163159671851336),(177,false,167577045453128)]⟩,
  ⟨[(0,4),(1,6),(9,12),(10,16),(2,13),(3,15)],[5,7,8,11,14,17],[(171,false,107277622724228),(174,false,169741809633608),(177,false,167577045453128)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,16),(2,10),(3,11)],[5,7,8,14,15,17],[(89327,false,1830830843962393),(89329,false,1835231239283737),(175,false,163159671851336),(177,false,163166114302280)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,16),(2,10),(3,14)],[5,7,8,11,15,17],[(171,false,169755434568008),(175,false,163159671851336),(177,false,163166114302280)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,16),(2,10),(3,15)],[5,7,8,11,14,17],[(171,false,169755434568008),(174,false,117171611256452),(177,false,163166114302280)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part47
end

section
namespace H1Prefix.FourFiveNine.Part48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(9,12),(13,16),(2,10),(3,17)],[5,7,8,11,14,15],[(171,false,169755434568008),(174,false,112777658386052),(175,false,163159671851336)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,16),(2,11),(3,14)],[5,7,8,10,15,17],[(170,false,169741690095944),(175,false,117185516160644),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,16),(2,11),(3,17)],[5,7,8,10,14,15],[(170,false,169741690095944),(174,false,112777658386052),(175,false,111705959974532)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,17),(2,10),(3,11)],[5,7,8,14,15,16],[(174,false,106210674361988),(89838,false,1224874762774153),(89840,false,1835231239283737),(176,false,158768940206408)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,17),(2,10),(3,14)],[5,7,8,11,15,16],[(171,false,169755434568008),(175,false,117185516160644),(176,false,158768940206408)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,17),(2,10),(3,15)],[5,7,8,11,14,16],[(171,false,169755434568008),(174,false,107310396491396),(176,false,158768940206408)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,17),(2,10),(3,16)],[5,7,8,11,14,15],[(171,false,169755434568008),(174,false,108396805113476),(175,false,117186321467012)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part48
end

section
namespace H1Prefix.FourFiveNine.Part49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(9,12),(13,17),(2,14),(3,15)],[5,7,8,10,11,16],[(87275,false,1829763870434329),(87280,false,1831950001185817),(171,false,164275126552904),(176,false,160968010123592)]⟩,
  ⟨[(0,4),(1,6),(9,12),(13,17),(2,14),(3,16)],[5,7,8,10,11,15],[(170,false,111678043211396),(171,false,164275126552904),(175,false,169755915864392)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,14),(2,11),(3,12)],[5,7,8,15,16,17],[(175,false,165357870401864),(90351,false,1831928716403737),(90353,false,1835257919775769),(177,false,158781067774280)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,14),(2,11),(3,15)],[5,7,8,12,16,17],[(172,false,169741696387400),(176,false,117173221869188),(177,false,158781067774280)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,14),(2,11),(3,16)],[5,7,8,12,15,17],[(172,false,169741696387400),(175,false,165357870401864),(177,false,158781067774280)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,14),(2,11),(3,17)],[5,7,8,12,15,16],[(172,false,169741696387400),(175,false,165357870401864),(176,false,117176443094660)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,14),(2,15),(3,16)],[5,7,8,11,12,17],[(171,false,160945920035144),(172,false,164244419529032),(177,false,117192763917956)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part49
end

section
namespace H1Prefix.FourFiveNine.Part50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(9,13),(10,14),(2,15),(3,17)],[5,7,8,11,12,16],[(171,false,160945920035144),(172,false,164244419529032),(176,false,169743621572936)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,15),(2,11),(3,12)],[5,7,8,14,16,17],[(174,false,106190484293252),(176,false,160947744557384),(177,false,116106153969284)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,15),(2,11),(3,14)],[5,7,8,12,16,17],[(172,false,169741696387400),(176,false,160947744557384),(90860,false,1840738234082329),(90864,false,1836341258167321)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,15),(2,11),(3,16)],[5,7,8,12,14,17],[(172,false,169741696387400),(174,false,106191339931268),(177,false,117192763917956)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,15),(2,11),(3,17)],[5,7,8,12,14,16],[(172,false,169741696387400),(89324,false,1840738234082329),(89328,false,1836341258167321),(176,false,160947744557384)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,15),(2,12),(3,14)],[5,7,8,11,16,17],[(171,false,169755437713736),(176,false,159848248920392),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(1,6),(9,13),(10,15),(2,12),(3,16)],[5,7,8,11,14,17],[(171,false,169755437713736),(174,false,158760883997000),(177,false,168676553673032)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part50
end

section
namespace H1Prefix.FourFiveNine.Part51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(9,13),(11,15),(2,10),(3,12)],[5,7,8,14,16,17],[(174,false,160959878416712),(176,false,112775179552388),(177,false,116106153969284)]⟩,
  ⟨[(0,4),(1,6),(9,13),(11,15),(2,10),(3,14)],[5,7,8,12,16,17],[(172,false,168642197604680),(90348,false,1839624990827545),(90353,false,1223766244402825),(90860,false,1839624990827545),(90864,false,1220484232455817)]⟩,
  ⟨[(0,4),(1,6),(9,13),(11,15),(2,10),(3,16)],[5,7,8,12,14,17],[(172,false,168642197604680),(174,false,160959878416712),(177,false,117192763917956)]⟩,
  ⟨[(0,4),(1,6),(9,13),(11,15),(2,10),(3,17)],[5,7,8,12,14,16],[(172,false,168642197604680),(174,false,160959878416712),(176,false,117176443094660)]⟩,
  ⟨[(0,4),(1,6),(9,13),(11,15),(2,12),(3,16)],[5,7,8,10,14,17],[(170,false,168642194458952),(174,false,160959881562440),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(1,6),(9,13),(11,15),(2,16),(3,17)],[5,7,8,10,12,14],[(87276,false,1836328375624729),(87278,false,1220467052848777),(172,false,160960636537160),(89322,false,1214997264934537),(89324,false,1836328375624729)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,13),(1,11),(3,14)],[6,7,8,15,16,17],[(0,false,77259086041737)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part51
end

section
namespace H1Prefix.FourFiveNine.Part52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,5),(9,12),(10,13),(1,11),(3,15)],[6,7,8,14,16,17],[(206,false,327810712357220),(208,false,327811517663588),(209,false,432281018714393)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,13),(1,14),(3,15)],[6,7,8,11,16,17],[(0,false,81643641836169)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,13),(1,14),(3,16)],[6,7,8,11,15,17],[(203,false,424553644050713),(207,false,327798418065764),(209,false,327801639291236)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,13),(1,14),(3,17)],[6,7,8,11,15,16],[(203,false,322333304703332),(207,false,433349923719449),(208,false,327817960114532)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,13),(1,15),(3,16)],[6,7,8,11,14,17],[(0,false,81658352046729)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,11),(3,13)],[6,7,8,15,16,17],[(0,false,71747841364617)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,11),(3,15)],[6,7,8,13,16,17],[(0,false,72847550911113)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,11),(3,16)],[6,7,8,13,15,17],[(205,false,423454123247897),(207,false,327798418065764),(209,false,327801639291236)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,11),(3,17)],[6,7,8,13,15,16],[(0,false,80574736831113)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,13),(3,15)],[6,7,8,11,16,17],[(0,false,71748067857033)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,13),(3,16)],[6,7,8,11,15,17],[(203,false,426766364068121),(207,false,327798418065764),(209,false,327801639291236)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part52
end

section
namespace H1Prefix.FourFiveNine.Part53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,13),(3,17)],[6,7,8,11,15,16],[(0,false,80574761996937)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,15),(3,16)],[6,7,8,11,13,17],[(0,false,81658352046729)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,15),(3,17)],[6,7,8,11,13,16],[(203,false,325631829363044),(205,false,326731350165860),(208,false,327817960114532)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,14),(1,16),(3,17)],[6,7,8,11,13,15],[(0,false,81648473674377)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,11),(3,13)],[6,7,8,14,16,17],[(206,false,327810309704036),(208,false,321214267017572),(209,false,326727927613796)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,11),(3,14)],[6,7,8,13,16,17],[(0,false,70662439375497)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,11),(3,16)],[6,7,8,13,14,17],[(0,false,77260092674697)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,11),(3,17)],[6,7,8,13,14,16],[(0,false,80574736831113)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,13),(3,14)],[6,7,8,11,16,17],[(0,false,81657144087177)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,13),(3,16)],[6,7,8,11,14,17],[(0,false,75061101400713)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,13),(3,17)],[6,7,8,11,14,16],[(0,false,80574761996937)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,14),(3,16)],[6,7,8,11,13,17],[(203,false,319002541050212),(205,false,317903045413220),(209,false,327801639291236)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part53
end

section
namespace H1Prefix.FourFiveNine.Part54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,14),(3,17)],[6,7,8,11,13,16],[(203,false,325631829363044),(205,false,326731350165860),(208,false,327817960114532)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,15),(1,16),(3,17)],[6,7,8,11,13,14],[(0,false,81648473674377)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,16),(1,11),(3,13)],[6,7,8,14,15,17],[(206,false,327810309704036),(207,false,321214267017572),(209,false,325628419393892)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,16),(1,11),(3,14)],[6,7,8,13,15,17],[(205,false,327796606126436),(207,false,327796807453028),(209,false,432281018714393)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,16),(1,11),(3,15)],[6,7,8,13,14,17],[(0,false,71749653303945)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,16),(1,11),(3,17)],[6,7,8,13,14,15],[(0,false,80574736831113)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,16),(1,13),(3,14)],[6,7,8,11,15,17],[(0,false,81657144087177)]⟩,
  ⟨[(0,4),(2,5),(9,12),(10,16),(1,13),(3,15)],[6,7,8,11,14,17],[(0,false,75061101400713)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,16),(1,10),(3,11)],[6,7,8,14,15,17],[(0,false,81643320971913)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,16),(1,10),(3,14)],[6,7,8,11,15,17],[(203,false,433349602855193),(207,false,327796807453028),(209,false,323402854582628)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,16),(1,10),(3,15)],[6,7,8,11,14,17],[(0,false,71749678469769)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,16),(1,10),(3,17)],[6,7,8,11,14,15],[(0,false,76150073791113)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part54
end

section
namespace H1Prefix.FourFiveNine.Part55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,5),(9,12),(13,16),(1,11),(3,14)],[6,7,8,10,15,17],[(202,false,433363347327257),(207,false,327796807453028),(209,false,323402854582628)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,16),(1,11),(3,17)],[6,7,8,10,14,15],[(0,false,80574736831113)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,17),(1,10),(3,11)],[6,7,8,14,15,16],[(0,false,81643320971913)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,17),(1,10),(3,14)],[6,7,8,11,15,16],[(203,false,316835870558564),(207,false,317935592687972),(208,false,319022001310052)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,17),(1,10),(3,15)],[6,7,8,11,14,16],[(203,false,433349602855193),(206,false,327810712357220),(208,false,327811517663588)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,17),(1,10),(3,16)],[6,7,8,11,14,15],[(0,false,76150073791113)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,17),(1,14),(3,15)],[6,7,8,10,11,16],[(0,false,71782427071113)]⟩,
  ⟨[(0,4),(2,5),(9,12),(13,17),(1,14),(3,16)],[6,7,8,10,11,15],[(0,false,72868835693193)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,14),(1,11),(3,12)],[6,7,8,15,16,17],[(0,false,81657068589705)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,14),(1,11),(3,15)],[6,7,8,12,16,17],[(0,false,72847550911113)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,14),(1,11),(3,16)],[6,7,8,12,15,17],[(204,false,433363350472985),(207,false,327798418065764),(209,false,327801639291236)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,14),(1,11),(3,17)],[6,7,8,12,15,16],[(0,false,76176754283145)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part55
end

section
namespace H1Prefix.FourFiveNine.Part56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,5),(9,13),(10,14),(1,15),(3,16)],[6,7,8,11,12,17],[(0,false,81658352046729)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,14),(1,15),(3,17)],[6,7,8,11,12,16],[(203,false,316835864267108),(204,false,326731350165860),(208,false,327817960114532)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,15),(1,11),(3,12)],[6,7,8,14,16,17],[(0,false,81657068589705)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,15),(1,11),(3,14)],[6,7,8,12,16,17],[(204,false,316815680489828),(208,false,316816536127844),(107244,false,1312443524523076),(107248,false,1313530134471748)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,15),(1,11),(3,16)],[6,7,8,12,14,17],[(0,false,77260092674697)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,15),(1,11),(3,17)],[6,7,8,12,14,16],[(204,false,326731350165860),(105708,false,1302527854847044),(105712,false,1302528710485060),(208,false,327817960114532)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,15),(1,12),(3,14)],[6,7,8,11,16,17],[(0,false,76146050405001)]⟩,
  ⟨[(0,4),(2,5),(9,13),(10,15),(1,12),(3,16)],[6,7,8,11,14,17],[(0,false,75061101400713)]⟩,
  ⟨[(0,4),(2,5),(9,13),(11,15),(1,10),(3,12)],[6,7,8,14,16,17],[(0,false,80543825334921)]⟩,
  ⟨[(0,4),(2,5),(9,13),(11,15),(1,10),(3,14)],[6,7,8,12,16,17],[(0,false,77245542896265)]⟩,
  ⟨[(0,4),(2,5),(9,13),(11,15),(1,10),(3,16)],[6,7,8,12,14,17],[(204,false,323400375748964),(206,false,428951824779545),(209,false,327801639291236)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part56
end

section
namespace H1Prefix.FourFiveNine.Part57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,5),(9,13),(11,15),(1,10),(3,17)],[6,7,8,12,14,16],[(204,false,326731350165860),(206,false,428951824779545),(208,false,327817960114532)]⟩,
  ⟨[(0,4),(2,5),(9,13),(11,15),(1,12),(3,16)],[6,7,8,10,14,17],[(0,false,72862267413129)]⟩,
  ⟨[(0,4),(2,5),(9,13),(11,15),(1,16),(3,17)],[6,7,8,10,12,14],[(0,false,81648473674377)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,13),(1,11),(3,14)],[5,7,8,15,16,17],[(175,false,116979357731105),(90351,false,1735171691062372),(90353,false,1839655902323737),(177,false,164278508210504)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,13),(1,11),(3,15)],[5,7,8,14,16,17],[(174,false,160945731291464),(176,false,116967063439649),(177,false,164278508210504)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,13),(1,14),(3,15)],[5,7,8,11,16,17],[(171,false,165357455165768),(176,false,116967063439649),(90859,false,1831928527660057),(90864,false,1735186401272932)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,13),(1,14),(3,16)],[5,7,8,11,15,17],[(171,false,165357455165768),(175,false,169755915864392),(177,false,116986605488417)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,13),(1,14),(3,17)],[5,7,8,11,15,16],[(171,false,165357455165768),(175,false,169755915864392),(176,false,116970284665121)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part57
end

section
namespace H1Prefix.FourFiveNine.Part58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(9,12),(10,13),(1,15),(3,16)],[5,7,8,11,14,17],[(87790,false,1840738712232985),(87793,false,1735176522900580),(174,false,169742010960200),(177,false,116986605488417)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,11),(3,13)],[5,7,8,15,16,17],[(175,false,165357870401864),(90351,false,1725276117083236),(90353,false,1734102811223140),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,11),(3,15)],[5,7,8,13,16,17],[(173,false,163158451308872),(176,false,116967063439649),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,11),(3,16)],[5,7,8,13,15,17],[(173,false,163158451308872),(175,false,165357870401864),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,11),(3,17)],[5,7,8,13,15,16],[(173,false,163158451308872),(175,false,165357870401864),(176,false,116970284665121)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,13),(3,15)],[5,7,8,11,16,17],[(171,false,159846210488648),(176,false,116967063439649),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,13),(3,16)],[5,7,8,11,15,17],[(171,false,159846210488648),(175,false,163158866544968),(177,false,168676553673032)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part58
end

section
namespace H1Prefix.FourFiveNine.Part59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,13),(3,17)],[5,7,8,11,15,16],[(171,false,159846210488648),(175,false,163158866544968),(176,false,116970284665121)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,15),(3,16)],[5,7,8,11,13,17],[(171,false,160945920035144),(173,false,159846436981064),(177,false,116986605488417)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,15),(3,17)],[5,7,8,11,13,16],[(171,false,160945920035144),(173,false,159846436981064),(176,false,169743621572936)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,14),(1,16),(3,17)],[5,7,8,11,13,15],[(171,false,115896547821857),(173,false,115896572987681),(175,false,169756721170760)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,11),(3,13)],[5,7,8,14,16,17],[(174,false,164244457277768),(176,false,160947744557384),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,11),(3,14)],[5,7,8,13,16,17],[(173,false,116978955077921),(176,false,160947744557384),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,11),(3,16)],[5,7,8,13,14,17],[(173,false,110382912391457),(174,false,164244457277768),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,11),(3,17)],[5,7,8,13,14,16],[(173,false,115896572987681),(174,false,164244457277768),(176,false,160947744557384)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part59
end

section
namespace H1Prefix.FourFiveNine.Part60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,13),(3,14)],[5,7,8,11,16,17],[(171,false,105984250366241),(176,false,159848248920392),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,13),(3,16)],[5,7,8,11,14,17],[(171,false,112581903665441),(174,false,169741809633608),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,13),(3,17)],[5,7,8,11,14,16],[(171,false,115896547821857),(174,false,169741809633608),(176,false,159848248920392)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,14),(3,16)],[5,7,8,11,13,17],[(171,false,158760808499528),(173,false,169755513211208),(177,false,116986605488417)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,14),(3,17)],[5,7,8,11,13,16],[(171,false,158760808499528),(173,false,169755513211208),(176,false,116970284665121)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,15),(1,16),(3,17)],[5,7,8,11,13,14],[(171,false,165358461798728),(173,false,163159470524744),(89323,false,1733006712972388),(89325,false,1734106233775204)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,16),(1,11),(3,13)],[5,7,8,14,15,17],[(174,false,116965251500321),(175,false,163159659268424),(177,false,167577032870216)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part60
end

section
namespace H1Prefix.FourFiveNine.Part61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(9,12),(10,16),(1,11),(3,14)],[5,7,8,13,15,17],[(173,false,116978955077921),(175,false,163159659268424),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,16),(1,11),(3,15)],[5,7,8,13,14,17],[(173,false,110382912391457),(174,false,116965452826913),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,16),(1,11),(3,17)],[5,7,8,13,14,15],[(173,false,114797064767777),(89325,false,1733006725555300),(89327,false,1830830818796569),(175,false,163159659268424)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,16),(1,13),(3,14)],[5,7,8,11,15,17],[(87791,false,1735171691062372),(87793,false,1838556419269657),(175,false,163159671851336),(177,false,167577045453128)]⟩,
  ⟨[(0,4),(2,6),(9,12),(10,16),(1,13),(3,15)],[5,7,8,11,14,17],[(171,false,107071464294689),(174,false,169741809633608),(177,false,167577045453128)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,16),(1,10),(3,11)],[5,7,8,14,15,17],[(89327,false,1830830843962393),(89329,false,1734102786057316),(175,false,163159671851336),(177,false,163166114302280)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,16),(1,10),(3,14)],[5,7,8,11,15,17],[(171,false,169755434568008),(175,false,163159671851336),(177,false,163166114302280)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part61
end

section
namespace H1Prefix.FourFiveNine.Part62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(9,12),(13,16),(1,10),(3,15)],[5,7,8,11,14,17],[(171,false,169755434568008),(174,false,116965452826913),(177,false,163166114302280)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,16),(1,10),(3,17)],[5,7,8,11,14,15],[(171,false,169755434568008),(174,false,112571499956513),(175,false,163159671851336)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,16),(1,11),(3,14)],[5,7,8,10,15,17],[(170,false,169741690095944),(175,false,116979357731105),(177,false,167577032870216)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,16),(1,11),(3,17)],[5,7,8,10,14,15],[(170,false,169741690095944),(174,false,112571499956513),(175,false,111499801544993)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,17),(1,10),(3,11)],[5,7,8,14,15,16],[(174,false,106004515932449),(89838,false,1729704806655076),(89840,false,1835231239283737),(176,false,158768940206408)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,17),(1,10),(3,14)],[5,7,8,11,15,16],[(171,false,169755434568008),(175,false,116979357731105),(176,false,158768940206408)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,17),(1,10),(3,15)],[5,7,8,11,14,16],[(171,false,169755434568008),(174,false,107104238061857),(176,false,158768940206408)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part62
end

section
namespace H1Prefix.FourFiveNine.Part63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(9,12),(13,17),(1,10),(3,16)],[5,7,8,11,14,15],[(171,false,169755434568008),(174,false,108190646683937),(175,false,116980163037473)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,17),(1,14),(3,15)],[5,7,8,10,11,16],[(87275,false,1829763870434329),(87280,false,1735186401272932),(171,false,164275126552904),(176,false,160968010123592)]⟩,
  ⟨[(0,4),(2,6),(9,12),(13,17),(1,14),(3,16)],[5,7,8,10,11,15],[(170,false,111471884781857),(171,false,164275126552904),(175,false,169755915864392)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,14),(1,11),(3,12)],[5,7,8,15,16,17],[(175,false,165357870401864),(90351,false,1729674099631204),(90353,false,1733003303003236),(177,false,158781067774280)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,14),(1,11),(3,15)],[5,7,8,12,16,17],[(172,false,169741696387400),(176,false,116967063439649),(177,false,158781067774280)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,14),(1,11),(3,16)],[5,7,8,12,15,17],[(172,false,169741696387400),(175,false,165357870401864),(177,false,158781067774280)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,14),(1,11),(3,17)],[5,7,8,12,15,16],[(172,false,169741696387400),(175,false,165357870401864),(176,false,116970284665121)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part63
end

section
namespace H1Prefix.FourFiveNine.Part64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(9,13),(10,14),(1,15),(3,16)],[5,7,8,11,12,17],[(171,false,160945920035144),(172,false,164244419529032),(177,false,116986605488417)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,14),(1,15),(3,17)],[5,7,8,11,12,16],[(171,false,160945920035144),(172,false,164244419529032),(176,false,169743621572936)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,15),(1,11),(3,12)],[5,7,8,14,16,17],[(174,false,105984325863713),(176,false,160947744557384),(177,false,115899995539745)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,15),(1,11),(3,14)],[5,7,8,12,16,17],[(172,false,169741696387400),(176,false,160947744557384),(90860,false,1724190564099172),(90864,false,1724191419737188)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,15),(1,11),(3,16)],[5,7,8,12,14,17],[(172,false,169741696387400),(174,false,105985181501729),(177,false,116986605488417)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,15),(1,11),(3,17)],[5,7,8,12,14,16],[(172,false,169741696387400),(89324,false,1734106233775204),(89328,false,1735192843723876),(176,false,160947744557384)]⟩,
  ⟨[(0,4),(2,6),(9,13),(10,15),(1,12),(3,14)],[5,7,8,11,16,17],[(171,false,169755437713736),(176,false,159848248920392),(177,false,168676553673032)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part64
end

section
namespace H1Prefix.FourFiveNine.Part65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(9,13),(10,15),(1,12),(3,16)],[5,7,8,11,14,17],[(171,false,169755437713736),(174,false,158760883997000),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(2,6),(9,13),(11,15),(1,10),(3,12)],[5,7,8,14,16,17],[(174,false,160959878416712),(176,false,112569021122849),(177,false,115899995539745)]⟩,
  ⟨[(0,4),(2,6),(9,13),(11,15),(1,10),(3,14)],[5,7,8,12,16,17],[(172,false,168642197604680),(90348,false,1726389561664612),(90353,false,1484624721420937),(90860,false,1726389561664612),(90864,false,1484624721420937)]⟩,
  ⟨[(0,4),(2,6),(9,13),(11,15),(1,10),(3,16)],[5,7,8,12,14,17],[(172,false,168642197604680),(174,false,160959878416712),(177,false,116986605488417)]⟩,
  ⟨[(0,4),(2,6),(9,13),(11,15),(1,10),(3,17)],[5,7,8,12,14,16],[(172,false,168642197604680),(174,false,160959878416712),(176,false,116970284665121)]⟩,
  ⟨[(0,4),(2,6),(9,13),(11,15),(1,12),(3,16)],[5,7,8,10,14,17],[(170,false,168642194458952),(174,false,160959881562440),(177,false,168676553673032)]⟩,
  ⟨[(0,4),(2,6),(9,13),(11,15),(1,16),(3,17)],[5,7,8,10,12,14],[(87276,false,1734106233775204),(87278,false,1487923912974985),(172,false,160960636537160),(89322,false,1487923912974985),(89324,false,1734106233775204)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFiveNine.Part65
end

section
namespace H1Prefix.FourFiveNine
open H1Prefix.Seals
structure Block where
  entries : List Entry
  checked : entries.all check = true
def blocks : List Block := [
  ⟨Part00.entries, Part00.checked⟩,
  ⟨Part01.entries, Part01.checked⟩,
  ⟨Part02.entries, Part02.checked⟩,
  ⟨Part03.entries, Part03.checked⟩,
  ⟨Part04.entries, Part04.checked⟩,
  ⟨Part05.entries, Part05.checked⟩,
  ⟨Part06.entries, Part06.checked⟩,
  ⟨Part07.entries, Part07.checked⟩,
  ⟨Part08.entries, Part08.checked⟩,
  ⟨Part09.entries, Part09.checked⟩,
  ⟨Part10.entries, Part10.checked⟩,
  ⟨Part11.entries, Part11.checked⟩,
  ⟨Part12.entries, Part12.checked⟩,
  ⟨Part13.entries, Part13.checked⟩,
  ⟨Part14.entries, Part14.checked⟩,
  ⟨Part15.entries, Part15.checked⟩,
  ⟨Part16.entries, Part16.checked⟩,
  ⟨Part17.entries, Part17.checked⟩,
  ⟨Part18.entries, Part18.checked⟩,
  ⟨Part19.entries, Part19.checked⟩,
  ⟨Part20.entries, Part20.checked⟩,
  ⟨Part21.entries, Part21.checked⟩,
  ⟨Part22.entries, Part22.checked⟩,
  ⟨Part23.entries, Part23.checked⟩,
  ⟨Part24.entries, Part24.checked⟩,
  ⟨Part25.entries, Part25.checked⟩,
  ⟨Part26.entries, Part26.checked⟩,
  ⟨Part27.entries, Part27.checked⟩,
  ⟨Part28.entries, Part28.checked⟩,
  ⟨Part29.entries, Part29.checked⟩,
  ⟨Part30.entries, Part30.checked⟩,
  ⟨Part31.entries, Part31.checked⟩,
  ⟨Part32.entries, Part32.checked⟩,
  ⟨Part33.entries, Part33.checked⟩,
  ⟨Part34.entries, Part34.checked⟩,
  ⟨Part35.entries, Part35.checked⟩,
  ⟨Part36.entries, Part36.checked⟩,
  ⟨Part37.entries, Part37.checked⟩,
  ⟨Part38.entries, Part38.checked⟩,
  ⟨Part39.entries, Part39.checked⟩,
  ⟨Part40.entries, Part40.checked⟩,
  ⟨Part41.entries, Part41.checked⟩,
  ⟨Part42.entries, Part42.checked⟩,
  ⟨Part43.entries, Part43.checked⟩,
  ⟨Part44.entries, Part44.checked⟩,
  ⟨Part45.entries, Part45.checked⟩,
  ⟨Part46.entries, Part46.checked⟩,
  ⟨Part47.entries, Part47.checked⟩,
  ⟨Part48.entries, Part48.checked⟩,
  ⟨Part49.entries, Part49.checked⟩,
  ⟨Part50.entries, Part50.checked⟩,
  ⟨Part51.entries, Part51.checked⟩,
  ⟨Part52.entries, Part52.checked⟩,
  ⟨Part53.entries, Part53.checked⟩,
  ⟨Part54.entries, Part54.checked⟩,
  ⟨Part55.entries, Part55.checked⟩,
  ⟨Part56.entries, Part56.checked⟩,
  ⟨Part57.entries, Part57.checked⟩,
  ⟨Part58.entries, Part58.checked⟩,
  ⟨Part59.entries, Part59.checked⟩,
  ⟨Part60.entries, Part60.checked⟩,
  ⟨Part61.entries, Part61.checked⟩,
  ⟨Part62.entries, Part62.checked⟩,
  ⟨Part63.entries, Part63.checked⟩,
  ⟨Part64.entries, Part64.checked⟩,
  ⟨Part65.entries, Part65.checked⟩
]
theorem roots_count : (blocks.map fun b => b.entries.length).sum = 386 := rfl
theorem block_outcome (b : Block) (e : Entry) (he : e ∈ b.entries) {m}
    (hm : Suffix allowed e.free m) : Outcome e m :=
  outcome e ((List.all_eq_true.mp b.checked) e he) hm
end H1Prefix.FourFiveNine
end

section
namespace H1Prefix.FourFiveNine
open H1Prefix.Seals
def markedCut (b i : Nat) : Bool := b.testBit i
def knownCut (b : Nat) : Bool := ([3599,7183,7695,15887,134671,138767,200207] : List Nat).contains b
def safe (e : Entry) : Bool := e.certs.all fun (_,q,b) => !q || knownCut b
def KnownOutcome (e : Entry) (m : List (Edge Nat)) : Prop :=
  (∃ col, colorProperty verts ((rings ++ e.fixed) ++ m) col) ∨
  (∃ b : Nat, knownCut b=true ∧ cutProperty verts ((rings ++ e.fixed) ++ m) (markedCut b))
theorem safe_seal_sound (e : Entry) (hSafe : safe e=true) (p r m)
    (hp : certGate e p r = true) (hs : Suffix allowed r m) : KnownOutcome e (p ++ m) := by
  cases h : e.certs.find? (fun z => z.1 == code p) with
  | none => simp [certGate,h] at hp
  | some pair =>
    rcases pair with ⟨id,b,bits⟩
    cases b
    · have hc : colorSeal verts r ((rings ++ e.fixed) ++ p)
          (colours ((rings ++ e.fixed) ++ p) bits) 2 = true := by
        simpa only [certGate,h] using hp
      refine Or.inl ⟨colours ((rings ++ e.fixed) ++ p) bits ++ tag 2 m, ?_⟩
      simpa only [List.append_assoc] using colorSeal_sound hs hc
    · have hc : cutSeal verts r ((rings ++ e.fixed) ++ p) (markedCut bits) = true := by
        unfold markedCut
        simpa only [certGate,h] using hp
      have hmem := List.mem_of_find?_eq_some h
      have hb : knownCut bits = true := by
        have hS := List.all_eq_true.mp hSafe _ hmem
        simpa using hS
      refine Or.inr ⟨bits, hb, ?_⟩
      simpa only [List.append_assoc] using cutSeal_sound hs hc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_safe : blocks.all (fun b => b.entries.all safe) = true := by decide +kernel
theorem safe_outcome (b : Block) (hb : b∈blocks) (e : Entry) (he : e∈b.entries)
    {m : List (Edge Nat)} (hm : Suffix allowed e.free m) :
    KnownOutcome e m := by
  have hc := List.all_eq_true.mp b.checked e he
  have hS := List.all_eq_true.mp (List.all_eq_true.mp all_safe b hb) e he
  simpa using verifyAny_sound allowed (certGate e) (fun _ => false)
    (KnownOutcome e) (safe_seal_sound e hS) (by intro p h; cases h) hm 5 [] hc
end H1Prefix.FourFiveNine
end

section
namespace H1Prefix.FourFiveNineLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)
open H1Prefix.FourFiveNine (knownCut markedCut)

private theorem filter_len (s : Nat→Bool) (e : List (Edge Nat)) :
    (e.filter fun p => s p.1 != s p.2).length = crossCount s e := by
  induction e with
  | nil => rfl
  | cons p es ih =>
    rcases p with ⟨a,b⟩
    by_cases h : s a=s b <;> simp [crossCount,h,ih] <;> omega

theorem encoded_cut_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (es : List (Edge Nat)) (s : Nat → Bool)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ (label x,label y)∈es ∨ (label y,label x)∈es) :
    (supportCut G {v | s (label (E.symm v))=true}).card ≤ crossCount s es := by
  classical
  let cs := es.filter fun p => s p.1 != s p.2
  let cv (p : Edge Nat) : Sym2 V := s(E (decode p.1),E (decode p.2))
  have sub : supportCut G {v | s (label (E.symm v))=true} ⊆ cs.toFinset.image cv := by
    intro w hw
    simp only [supportCut,Finset.mem_filter] at hw
    obtain ⟨hE,u,v,hp,hs,ht⟩ := hw
    obtain ⟨x,rfl⟩ := E.surjective u
    obtain ⟨y,rfl⟩ := E.surjective v
    have hs' : s (label x)=true := by simpa using hs
    have ht' : s (label y)≠true := by simpa using ht
    have hneq : s (label x) ≠ s (label y) := fun g => ht' (g ▸ hs')
    have ha : G.Adj (E x) (E y) := by rw [hp] at hE; exact SimpleGraph.mem_edgeFinset.mp hE
    apply Finset.mem_image.mpr
    rcases (hG x y).1 ha with m | m
    · refine ⟨(label x,label y),?_,?_⟩
      · simp [cs,m,hneq]
      · simpa [cv] using hp.symm
    · refine ⟨(label y,label x),?_,?_⟩
      · simp [cs,m,hneq.symm]
      · exact (show cv (label y,label x) = s(E x,E y) from by
          simp only [cv,decode_label]
          exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)).trans hp.symm
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  simpa [cs,filter_len] using (List.toFinset_card_le (l:=cs))

private theorem mask_3599 : ∀ x : Chart, (tag x=0 → markedCut 3599 (label x)=true) ∧
          (tag x=1 → markedCut 3599 (label x)=false) := by decide +kernel
private theorem mask_7183 : ∀ x : Chart, (tag x=0 → markedCut 7183 (label x)=true) ∧
          (tag x=1 → markedCut 7183 (label x)=false) := by decide +kernel
private theorem mask_7695 : ∀ x : Chart, (tag x=0 → markedCut 7695 (label x)=true) ∧
          (tag x=1 → markedCut 7695 (label x)=false) := by decide +kernel
private theorem mask_15887 : ∀ x : Chart, (tag x=0 → markedCut 15887 (label x)=true) ∧
          (tag x=1 → markedCut 15887 (label x)=false) := by decide +kernel
private theorem mask_134671 : ∀ x : Chart, (tag x=0 → markedCut 134671 (label x)=true) ∧
          (tag x=1 → markedCut 134671 (label x)=false) := by decide +kernel
private theorem mask_138767 : ∀ x : Chart, (tag x=0 → markedCut 138767 (label x)=true) ∧
          (tag x=1 → markedCut 138767 (label x)=false) := by decide +kernel
private theorem mask_200207 : ∀ x : Chart, (tag x=0 → markedCut 200207 (label x)=true) ∧
          (tag x=1 → markedCut 200207 (label x)=false) := by decide +kernel

theorem mask_rules (b : Nat) (h : knownCut b=true) :
    ∀ x : Chart, (tag x=0 → markedCut b (label x)=true) ∧
                    (tag x=1 → markedCut b (label x)=false) := by
  simp [knownCut] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mask_3599
  · exact mask_7183
  · exact mask_7695
  · exact mask_15887
  · exact mask_134671
  · exact mask_138767
  · exact mask_200207

theorem masks_forbid {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (es : List (Edge Nat))
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ (label x,label y)∈es ∨ (label y,label x)∈es)
    (hle : F≤G) (hCyc : noSmallCyclicCut G)
    {u v : V} (p : F.Walk u u) (q : F.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (hP : ∀ x, E x∈p.toSubgraph.verts ↔ tag x=0)
    (hQ : ∀ x, E x∈q.toSubgraph.verts ↔ tag x=1)
    (b : Nat) (hb : knownCut b=true) (hC : crossCount (markedCut b) es ≤ 3) : False := by
  let T : Set V := {v | markedCut b (label (E.symm v))=true}
  have hbound : (supportCut G T).card ≤ 3 :=
    (encoded_cut_bound G E es (markedCut b) hG).trans hC
  have hpT (v : V) (h : v∈(p.mapLe hle).toSubgraph.verts) : tag (E.symm v)=0 :=
    (hP _).1 (by simpa using h)
  have hqT (v : V) (h : v∈(q.mapLe hle).toSubgraph.verts) : tag (E.symm v)=1 :=
    (hQ _).1 (by simpa using h)
  have hlow : 4 ≤ (supportCut G T).card := by
    have h := mask_rules b hb
    apply hCyc T ⟨_,p.mapLe hle,hp.mapLe hle,?_⟩ ⟨_,q.mapLe hle,hq.mapLe hle,?_⟩
    · intro x hx
      exact (h _).1 (hpT x hx)
    · intro x hx ht
      change markedCut b (label (E.symm x))=true at ht
      rw [(h _).2 (hqT x hx)] at ht
      cases ht
  omega

end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)
open H1Prefix.FourFiveNine (markedCut knownCut)
abbrev DataEntry := H1Prefix.FourFiveNine.Entry
abbrev DataBlock := H1Prefix.FourFiveNine.Block
abbrev tableBlocks := H1Prefix.FourFiveNine.blocks
abbrev ringEdges := H1Prefix.FourFiveNine.rings
theorem ringAdj_edges :
    ∀ x y : Chart, ringAdj x y ↔ (label x,label y) ∈ ringEdges ∨ (label y,label x) ∈ ringEdges :=
  by decide +kernel
def rowShape (e : DataEntry) : Bool :=
  (e.free == freeFromFixed e.fixed) &&
    (e.fixed.all fun (a,b) => decide (a<18 ∧ b<18 ∧ a≠b))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allRowsShape : tableBlocks.all (fun b => b.entries.all rowShape)=true := by decide +kernel
theorem row_shape (b : DataBlock) (hb : b∈tableBlocks) (e : DataEntry) (he : e∈b.entries) :
    e.free=freeFromFixed e.fixed ∧ ∀ p∈e.fixed, p.1<18 ∧ p.2<18 ∧ p.1≠p.2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp allRowsShape b hb) e he
  simp only [rowShape,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1,?_⟩
  rintro ⟨u,v⟩ hm
  exact of_decide_eq_true (List.all_eq_true.mp h.2 (u,v) hm)

private theorem no_loops {m : List (Edge Nat)} {r : List Nat}
    (hs : Suffix allowed r m) :
    ∀ p ∈ m, p.1≠p.2 := by
  induction hs with
  | nil => simp
  | @pair v w r m hw ha hs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · intro e
      change v=w at e
      subst w
      simp [allowed,H1Prefix.FourFiveNine.allowed] at ha
    · exact ih p hp

/-- The only remaining normalization obligation is to supply one actual bank row
    whose fixed pairs agree with the conjugate mate and absorb all noncrossing pairs. -/
def BankRow (m : Chart → Chart) : Prop :=
  ∃ b ∈ tableBlocks, ∃ e ∈ b.entries,
    (∀ a d : Nat, (a,d)∈e.fixed → mate459 m a=d) ∧
    (∀ x, ¬ inFixed459 (label x) e.fixed →
      (tag x=2 ∧ tag (m x)≠2) ∨ (tag x≠2 ∧ tag (m x)=2))

theorem rootTransport459 {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (hm : Function.Involutive m) (hn : ∀ x, m x≠x)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hle : F≤G) (hCyc : noSmallCyclicCut G)
    {u v : V} (p : F.Walk u u) (q : F.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (hP : ∀ x, E x∈p.toSubgraph.verts ↔ tag x=0)
    (hQ : ∀ x, E x∈q.toSubgraph.verts ↔ tag x=1)
    (hroot : BankRow m)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  obtain ⟨b,hb,e,he,hf,hrem⟩ := hroot
  obtain ⟨hsE,hshape⟩ := row_shape b hb e he
  let f := e.fixed
  obtain ⟨s,hs,hM⟩ := mate_chart_to_suffix m hm hn f hf
    (fun a d h => ⟨List.mem_range.mpr (hshape _ h).1,List.mem_range.mpr (hshape _ h).2.1⟩)
    (fun x hx => different_allowed x _ (hrem x hx))
  have hge (x y : Chart) : G.Adj (E x) (E y) ↔
      (label x,label y)∈(ringEdges++f)++s ∨ (label y,label x)∈(ringEdges++f)++s := by
    rw [hG,ringAdj_edges,hM]
    simp only [List.mem_append]
    tauto
  rcases H1Prefix.FourFiveNine.safe_outcome b hb e he (hsE.symm ▸ hs) with ⟨cols,hcols⟩ | ⟨m,hKnown,hCut⟩
  · let num (v : V) := label (E.symm v)
    have numInj : Function.Injective num := label_inj.comp E.symm.injective
    have hv (v : V) : num v ∈ verts := List.mem_range.mpr (number (E.symm v)).isLt
    have hA (x y : V) : G.Adj x y ↔
        (num x,num y)∈(ringEdges++f)++s ∨ (num y,num x)∈(ringEdges++f)++s := by
      simpa only [num,Equiv.apply_symm_apply] using hge (E.symm x) (E.symm y)
    have ringN : (ringEdges.all fun e => e.1 != e.2) = true := by decide
    have hL (p : Edge Nat) (hh : p∈(ringEdges++f)++s) : p.1≠p.2 := by
      rcases List.mem_append.mp hh with hh | hh
      · rcases List.mem_append.mp hh with hh | hh
        · exact bne_iff_ne.mp (List.all_eq_true.mp ringN p hh)
        · exact (hshape p hh).2.2
      · exact no_loops hs p hh
    obtain ⟨colour,hSym,hProper⟩ := tait_of_colorProperty_indexed G num numInj hv hA hL hcols
    exact even_pair_of_symmetric_proper G colour hSym hProper hcub
  · exact (masks_forbid G F E _ hge hle hCyc p q hp hq hP hQ m hKnown hCut.2.2).elim
end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked
open H1Prefix.Seals

abbrev WQ := Fin 4 × Fin 9
abbrev D4 := Fin 4 × Bool
abbrev D5 := Fin 5 × Bool
abbrev D9 := Fin 9 × Bool

def freeSquare (p : List WP) : List (Fin 4) :=
  (List.finRange 4).filter fun i => !((p.map Prod.fst).contains i)
def freeNine (c : List WC) : List (Fin 9) :=
  (List.finRange 9).filter fun i => !((c.map Prod.fst).contains i || (c.map Prod.snd).contains i)
def connect : List (Fin 4) → List (Fin 9) → List (List WQ)
  | [], _ => [[]]
  | x::xs, r => r.flatMap fun y => (connect xs (r.erase y)).map ((x,y):: ·)
theorem connect_complete (xs : List (Fin 4)) (ys : List (Fin 9)) (f : Fin 4 → Fin 9)
    (hx : xs.Nodup) (hy : ys.Nodup) (hfin : ∀ x∈xs, f x∈ys)
    (hinj : ∀ x∈xs, ∀ y∈xs, f x=f y → x=y) :
    xs.map (fun x => (x,f x)) ∈ connect xs ys := by
  induction xs generalizing ys with
  | nil => simp [connect]
  | cons x xs ih =>
    have hfx : f x∈ys := hfin _ (by simp)
    have H := List.nodup_cons.mp hx
    have hsub : ∀ y∈xs, f y∈ys.erase (f x) := by
      intro y h
      apply hy.mem_erase_iff.mpr
      exact ⟨fun e => H.1 (hinj y (by simp [h]) x (by simp) e ▸ h),hfin y (by simp [h])⟩
    have ih' := ih (ys.erase (f x)) H.2 (hy.erase _) hsub
      (fun i hi j hj e => hinj i (by simp [hi]) j (by simp [hj]) e)
    simp only [connect,List.map_cons,List.mem_flatMap,List.mem_map]
    exact ⟨f x,hfx,_,ih',rfl⟩

def bucket (p : List WP) (c : List WC) (z : Fin 9) : List (List WQ) :=
  let r := freeNine c
  match freeSquare p with
  | [] => []
  | x::xs => if z∈r then (connect xs (r.erase z)).map ((x,z):: ·) else []

theorem connect_bucket {p : List WP} {c : List WC} {q : List WQ}
    (hn : freeSquare p≠[]) (h : q∈connect (freeSquare p) (freeNine c)) :
    ∃ z : Fin 9, q∈bucket p c z := by
  cases eq : freeSquare p with
  | nil => exact (hn eq).elim
  | cons x xs =>
    rw [eq] at h
    obtain ⟨z,hz,hh⟩ := List.mem_flatMap.mp h
    exact ⟨z,by simpa only [bucket,eq,if_pos hz] using hh⟩

def qmove (d : D4) (f : D9) (q : WQ) : WQ :=
  (D d.1 d.2 q.1,D f.1 f.2 q.2)
def fullFixed (p : List WP) (c : List WC) (q : List WQ) (a : Option (Fin 9)) : List (Edge Nat) :=
  (p.map fun (u,v) => (label (S0 u),label (S1 v))) ++
  (c.map fun (u,v) => (label (S2 u),label (S2 v))) ++
  (q.map fun (u,v) => (label (S0 u),label (S2 v))) ++
  (a.toList.map fun v => (label (S1 0),label (S2 v)))

structure QRoot where
  q : List WQ
  anchor : Option (Fin 9)

structure QCert where
  raw : List WQ
  root : Nat
  d : D4
  e : D5
  f : D9

def rootAnchorGood (p : List WP) (c : List WC) (q : QRoot) : Bool :=
  match q.anchor with
  | none => decide (p≠[])
  | some i => decide (p=[] ∧ c=[] ∧ ∀ z∈q.q, z.2≠i)

def existingFixed : List (List (Edge Nat)) :=
  tableBlocks.flatMap fun b => b.entries.map fun e => e.fixed

def rootsGood (p : List WP) (c : List WC) (rs : List QRoot) : Bool :=
  rs.all fun r => rootAnchorGood p c r &&
    existingFixed.contains (fullFixed p c r.q r.anchor)

def qcheck (p : List WP) (c : List WC) (roots : List QRoot) (cert : QCert) : Bool :=
  match roots[cert.root]? with
  | none => false
  | some r =>
    (p.map (pmove cert.d cert.e)).isPerm p &&
    (c.map (cmove cert.f)).isPerm c &&
    (r.q.map (qmove cert.d cert.f)).isPerm cert.raw

structure Group (p : List WP) (c : List WC) where
  roots : List QRoot
  checked : rootsGood p c roots = true

structure Slice (p : List WP) (c : List WC) (z : Fin 9) (g : Group p c) where
  certs : List QCert
  keys : certs.map QCert.raw = bucket p c z
  checked : certs.all (qcheck p c g.roots) = true

theorem root_from_slice {p : List WP} {c : List WC} {z : Fin 9} {g : Group p c}
    (ss : Slice p c z g) {q : List WQ} (hq : q∈bucket p c z) :
    ∃ (r : QRoot) (d : D4) (e : D5) (f : D9),
      rootAnchorGood p c r=true ∧ fullFixed p c r.q r.anchor ∈ existingFixed ∧
      ((p.map (pmove d e)).Perm p) ∧ ((c.map (cmove f)).Perm c) ∧
      ((r.q.map (qmove d f)).Perm q) := by
  rw [←ss.keys] at hq
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hq
  have hc := List.all_eq_true.mp ss.checked _ hw
  cases eq : g.roots[w.root]? with
  | none => simp [qcheck,eq] at hc
  | some r =>
    have rm : r∈g.roots := List.mem_of_getElem? eq
    have hg := List.all_eq_true.mp g.checked _ rm
    simp only [rootsGood,Bool.and_eq_true,List.contains_iff_mem] at hg
    simp only [qcheck,eq,Bool.and_eq_true,List.isPerm_iff] at hc
    exact ⟨r,w.d,w.e,w.f,hg.1,hg.2,hc.1.1,hc.1.2,he ▸ hc.2⟩

end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked
open H1Prefix.Seals

def idx2 : Chart → Fin 9
  | .inr (.inr i) => i
  | _ => 0
theorem idx2_spec : ∀ x : Chart, tag x=2 → S2 (idx2 x)=x := by decide +kernel
theorem idx2_code : ∀ j : Fin 9, idx2 (S2 j)=j := by decide +kernel
private theorem c0_inj_ambient : Function.Injective S0 := fun _ _ h => Sum.inl.inj h
private theorem c2_inj_ambient : Function.Injective S2 := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

def NoPentChord (m : Chart→Chart) : Prop :=
  ∀ x, tag x=tag (m x) → tag x=2
theorem chord_no_pent (m : Chart→Chart) (h : chordClass m) : NoPentChord m := by
  intro x hx
  obtain ⟨i,h | h⟩ := h x hx
  · rw [h.1];rfl
  · rcases h.2 with hh | hh <;> rw [hh] <;> rfl
theorem noPent_conj (m : Chart→Chart) (h : NoPentChord m) (a : D4) (b : D5) (c : D9) :
    NoPentChord (conjugate m (move a b c)) := by
  intro x eq
  let e := move a b c
  have eq' : tag (e x)=tag (m (e x)) := by
    rw [←conjugate_apply m e x]
    exact (move_tag _ _ _ _).trans (eq.trans (move_tag _ _ _ _).symm)
  exact (move_tag a b c x).symm.trans (h _ eq')

theorem freeSquare_spec (p : List WP) (i : Fin 4) :
    i∈freeSquare p ↔ ∀ j : Fin 5, (i,j)∉p := by
  simp only [freeSquare,List.mem_filter,List.mem_finRange,true_and,Bool.not_eq_true',←Bool.not_eq_true,
    List.contains_iff_mem,List.mem_map]
  constructor
  · intro h j hj
    exact h ⟨(i,j),hj,rfl⟩
  · intro h H
    obtain ⟨⟨u,v⟩,hm,he⟩ := H
    change u=i at he
    subst u
    exact h v hm
theorem freeNine_spec (c : List WC) (j : Fin 9) :
    j∈freeNine c ↔ (∀ k : Fin 9, (j,k)∉c) ∧ (∀ k : Fin 9, (k,j)∉c) := by
  simp only [freeNine,List.mem_filter,List.mem_finRange,true_and,Bool.not_eq_true',←Bool.not_eq_true,
    Bool.or_eq_true,not_or,List.contains_iff_mem,List.mem_map]
  exact and_congr
    ⟨fun h k hk => h ⟨(j,k),hk,rfl⟩,
      fun h ⟨⟨u,v⟩,hm,he⟩ => h v (show (j,v)∈c from congrArg (fun t : Fin 9 => (t,v)) he ▸ hm)⟩
    ⟨fun h k hk => h ⟨(k,j),hk,rfl⟩,
      fun h ⟨⟨u,v⟩,hm,he⟩ => h u (show (u,j)∈c from congrArg (fun t : Fin 9 => (u,t)) he ▸ hm)⟩

def qmath (m : Chart→Chart) (p : List WP) : List WQ :=
  (freeSquare p).map fun i => (i,idx2 (m (S0 i)))

private theorem freeSquare_to9 (m : Chart→Chart) (hno : NoPentChord m) (p : List WP)
    (hp : ∀ w : WP, w∈wiresP m ↔ w∈p) (i : Fin 4) (hi : i∈freeSquare p) :
    tag (m (S0 i))=2 := by
  rcases tag_cases (m (S0 i)) with H|H|H
  · have h := hno (S0 i) H.symm
    contradiction
  · obtain ⟨j,hj⟩ := (tag1_iff _).1 H
    exact ((freeSquare_spec p i).1 hi j ((hp (i,j)).1 ((wireP_mem _ _).2 hj))).elim
  · exact H

theorem qmath_sem (m : Chart→Chart) (hm : Function.Involutive m)
    (hno : NoPentChord m) (p : List WP)
    (hp : ∀ w : WP, w∈wiresP m ↔ w∈p) (i : Fin 4) (j : Fin 9) :
    (i,j)∈qmath m p ↔ m (S0 i)=S2 j := by
  unfold qmath
  simp only [List.mem_map]
  constructor
  · rintro ⟨v,hv,H⟩
    have hv' : v=i := congrArg Prod.fst H
    subst v
    have h' : idx2 (m (S0 i))=j := congrArg Prod.snd H
    exact (idx2_spec _ (freeSquare_to9 m hno p hp i hv)).symm.trans (congrArg S2 h')
  · intro h
    refine ⟨i, (freeSquare_spec p i).2 ?_, by rw [h,idx2_code]⟩
    intro k hk
    have hp' := (wireP_mem m (i,k)).1 ((hp (i,k)).2 hk)
    cases h.symm.trans hp'

theorem qmath_complete (m : Chart→Chart) (hm : Function.Involutive m) (hno : NoPentChord m)
    (p : List WP) (c : List WC)
    (hp : ∀ w : WP, w∈wiresP m ↔ w∈p) (hc : ∀ w : WC, w∈wiresC m ↔ w∈c) :
    qmath m p∈connect (freeSquare p) (freeNine c) := by
  unfold qmath
  apply connect_complete
  · exact List.Nodup.filter _ (List.nodup_finRange 4)
  · exact List.Nodup.filter _ (List.nodup_finRange 9)
  · intro i hi
    have hR : m (S0 i)=S2 (idx2 (m (S0 i))) :=
      (idx2_spec _ (freeSquare_to9 m hno p hp i hi)).symm
    let j := idx2 (m (S0 i))
    have hL : m (S2 j)=S0 i := by rw [←hR,hm]
    apply (freeNine_spec c j).2
    constructor
    · intro k hk
      have H := ((wireC_mem m (j,k)).1 ((hc (j,k)).2 hk)).2
      cases hL.symm.trans H
    · intro k hk
      have H := ((wireC_mem m (k,j)).1 ((hc (k,j)).2 hk)).2
      have Hv := hm (S2 k)
      rw [H] at Hv
      cases hL.symm.trans Hv
  · intro i hi j hj he
    apply c0_inj_ambient
    apply hm.injective
    exact (idx2_spec _ (freeSquare_to9 _ hno _ hp i hi)).symm.trans
      ((congrArg S2 he).trans (idx2_spec _ (freeSquare_to9 _ hno _ hp j hj)))

theorem no_freeSquare_nil : ∀ (a : Fin 3) (i : Fin 4), freeSquare (pShape a i)≠[] :=
  by decide +kernel
end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked
open H1Prefix.Seals

private theorem pmap_inj (d : D4) (e : D5) : Function.Injective (pmove d e) :=
  fun _ _ h => Prod.ext ((D _ _).injective (congrArg Prod.fst h))
    ((D _ _).injective (congrArg Prod.snd h))
private theorem qmap_inj (d : D4) (f : D9) : Function.Injective (qmove d f) :=
  fun _ _ h => Prod.ext ((D _ _).injective (congrArg Prod.fst h))
    ((D _ _).injective (congrArg Prod.snd h))
private theorem csort_inj (f : Fin 9 ≃ Fin 9) (p q : WC)
    (hp : p.1<p.2) (hq : q.1<q.2)
    (h : csort (f p.1,f p.2)=csort (f q.1,f q.2)) : p=q := by
  unfold csort at h
  split at h <;> split at h
  · exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  · have a : p.1=q.2 := f.injective (congrArg Prod.fst h)
    have b : p.2=q.1 := f.injective (congrArg Prod.snd h)
    have qh : q.2<q.1 := by rwa [a,b] at hp
    exact (lt_asymm qh hq).elim
  · have a : p.1=q.2 := f.injective (congrArg Prod.snd h)
    have b : p.2=q.1 := f.injective (congrArg Prod.fst h)
    have qh : q.2<q.1 := by rwa [a,b] at hp
    exact (lt_asymm qh hq).elim
  · exact Prod.ext (f.injective (congrArg Prod.snd h)) (f.injective (congrArg Prod.fst h))
theorem all_c_order :
    ∀ (a : Fin 3) (k : Fin 9) (p : WC), p∈cShape a k → p.1<p.2 := by decide +kernel

theorem stable_p (m : Chart→Chart) (p : List WP)
    (hP : ∀ w : WP, w∈wiresP m ↔ w∈p)
    (d : D4) (e : D5) (f : D9) (h : (p.map (pmove d e)).Perm p) :
    ∀ w : WP, w∈wiresP (conjugate m (move d e f)) ↔ w∈p := by
  intro w
  rw [pmove_wire,hP,←h.mem_iff]
  exact ⟨fun h => by obtain ⟨j,hj,eq⟩ := List.mem_map.mp h; exact pmap_inj d e eq ▸ hj,
    fun h => List.mem_map.mpr ⟨w,h,rfl⟩⟩

theorem stable_c (m : Chart→Chart) (hm : Function.Involutive m) (c : List WC)
    (hC : ∀ w : WC, w∈wiresC m ↔ w∈c)
    (hOrder : ∀ w∈c, w.1<w.2)
    (d : D4) (e : D5) (f : D9) (h : (c.map (cmove f)).Perm c) :
    ∀ w : WC, w∈wiresC (conjugate m (move d e f)) ↔ w∈c := by
  intro w
  rw [cmove_wire m hm,hC,←h.mem_iff]
  refine ⟨?_,fun eq => ⟨hOrder w eq,List.mem_map.mpr ⟨w,eq,rfl⟩⟩⟩
  rintro ⟨hLt,hM⟩
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hM
  exact csort_inj (D f.1 f.2) j w (hOrder j hj) hLt eq ▸ hj

theorem stable_q (m : Chart→Chart) (hm : Function.Involutive m) (hno : NoPentChord m)
    (p : List WP) (hP : ∀ w : WP, w∈wiresP m ↔ w∈p)
    (q : List WQ) (d : D4) (e : D5) (f : D9)
    (h : (q.map (qmove d f)).Perm (qmath m p)) :
    ∀ (i : Fin 4) (j : Fin 9), conjugate m (move d e f) (S0 i)=S2 j ↔ (i,j)∈q := by
  intro i j
  rw [← (move d e f).injective.eq_iff,conjugate_apply]
  change m (S0 (qmove d f (i,j)).1)=S2 (qmove d f (i,j)).2 ↔ _
  rw [←qmath_sem m hm hno p hP,←h.mem_iff]
  exact ⟨fun h => by obtain ⟨j,hj,eq⟩ := List.mem_map.mp h; exact qmap_inj d f eq ▸ hj,
    fun h => List.mem_map.mpr ⟨(i,j),h,rfl⟩⟩

private theorem four_lists {α : Type} {a b c d : List α} {x : α} :
    x∈a++b++c++d ↔ x∈a ∨ x∈b ∨ x∈c ∨ x∈d := by simp [or_assoc]

theorem build_bank_row (m : Chart→Chart) (hm : Function.Involutive m)
    (hn : ∀ x, m x≠x) (hno : NoPentChord m) (p : List WP) (c : List WC) (q : List WQ)
    (an : Option (Fin 9))
    (hP : ∀ w : WP, w∈wiresP m ↔ w∈p) (hC : ∀ w : WC, w∈wiresC m ↔ w∈c)
    (hQ : ∀ i j, m (S0 i)=S2 j ↔ (i,j)∈q)
    (hAn : ∀ j∈an.toList, m (S1 0)=S2 j)
    (hb : fullFixed p c q an∈existingFixed) :
    BankRow m := by
  obtain ⟨block,hblock,he⟩ := List.mem_flatMap.mp hb
  obtain ⟨entry,hentry,hfix⟩ := List.mem_map.mp he
  refine ⟨block,hblock,entry,hentry,?_,?_⟩
  · intro a d h
    rw [hfix,fullFixed,four_lists] at h
    rcases h with h|h|h|h
    · obtain ⟨⟨i,j⟩,hw,eq⟩ := List.mem_map.mp h
      change (label (S0 i), label (S1 j))=(a,d) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [mate459_code, (wireP_mem m (i,j)).1 ((hP _).2 hw)]
    · obtain ⟨⟨i,j⟩,hw,eq⟩ := List.mem_map.mp h
      change (label (S2 i), label (S2 j))=(a,d) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [mate459_code, ((wireC_mem m (i,j)).1 ((hC _).2 hw)).2]
    · obtain ⟨⟨i,j⟩,hw,eq⟩ := List.mem_map.mp h
      change (label (S0 i), label (S2 j))=(a,d) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [mate459_code,(hQ _ _).2 hw]
    · obtain ⟨j,hw,eq⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [mate459_code,hAn _ hw]
  · intro x hnot
    have hPside (i : Fin 4) (j : Fin 5) (h : m (S0 i)=S1 j) :
        (label (S0 i),label (S1 j))∈entry.fixed := by
      rw [hfix,fullFixed,four_lists]
      exact Or.inl (List.mem_map.mpr ⟨(i,j),(hP _).1 ((wireP_mem _ _).2 h),rfl⟩)
    have hCside (i j : Fin 9) (hlt : i<j) (h : m (S2 i)=S2 j) :
        (label (S2 i),label (S2 j))∈entry.fixed := by
      rw [hfix,fullFixed,four_lists]
      exact Or.inr (Or.inl (List.mem_map.mpr ⟨(i,j),(hC _).1 ((wireC_mem _ _).2 ⟨hlt,h⟩),rfl⟩))
    by_cases hx : tag x=2 <;> by_cases hy : tag (m x)=2
    · obtain ⟨i,hi⟩ := (tag2_iff _).1 hx
      obtain ⟨j,hj⟩ := (tag2_iff _).1 hy
      have hneq : i≠j := fun h => hn x (hj.trans ((congrArg S2 h).symm.trans hi.symm))
      rcases lt_or_gt_of_ne hneq with h | h
      · have hj' : m (S2 i)=S2 j := by rw [←hi]; exact hj
        exact (hnot ⟨_,_,hCside i j h hj',Or.inl (congrArg label hi)⟩).elim
      · have hi' : m (S2 j)=S2 i := by rw [←hj,hm]; exact hi
        exact (hnot ⟨_,_,hCside j i h hi',Or.inr (congrArg label hi)⟩).elim
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
    · have hne : tag x≠tag (m x) := fun h => hx (hno _ h)
      rcases tag_cases x with h0|h1|h2
      · obtain ⟨i,hi⟩ := (tag0_iff _).1 h0
        have hy1 : tag (m x)=1 := by
          rcases tag_cases (m x) with h|h|h
          · exact (hne (h0.trans h.symm)).elim
          · exact h
          · exact (hy h).elim
        obtain ⟨j,hj⟩ := (tag1_iff _).1 hy1
        have hm' : m (S0 i)=S1 j := by rw [←hi];exact hj
        exact (hnot ⟨_,_,hPside i j hm',Or.inl (congrArg label hi)⟩).elim
      · obtain ⟨j,hj⟩ := (tag1_iff _).1 h1
        have hy0 : tag (m x)=0 := by
          rcases tag_cases (m x) with h|h|h
          · exact h
          · exact (hne (h1.trans h.symm)).elim
          · exact (hy h).elim
        obtain ⟨i,hi⟩ := (tag0_iff _).1 hy0
        have hm' : m (S0 i)=S1 j := by rw [←hi,hm];exact hj
        exact (hnot ⟨_,_,hPside i j hm',Or.inr (congrArg label hj)⟩).elim
      · exact (hx h2).elim
end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 0 0) (cShape 0 0) :=
  ⟨[⟨[(0,0),(1,1),(2,2),(3,3)],some 4⟩
  ,⟨[(0,0),(1,1),(2,2),(3,4)],some 3⟩
  ,⟨[(0,0),(1,1),(2,2),(3,5)],some 3⟩
  ,⟨[(0,0),(1,1),(2,3),(3,2)],some 4⟩
  ,⟨[(0,0),(1,1),(2,3),(3,4)],some 2⟩
  ,⟨[(0,0),(1,1),(2,3),(3,5)],some 2⟩
  ,⟨[(0,0),(1,1),(2,3),(3,6)],some 2⟩
  ,⟨[(0,0),(1,1),(2,3),(3,7)],some 2⟩
  ,⟨[(0,0),(1,1),(2,4),(3,2)],some 3⟩
  ,⟨[(0,0),(1,1),(2,4),(3,3)],some 2⟩
  ,⟨[(0,0),(1,1),(2,4),(3,5)],some 2⟩
  ,⟨[(0,0),(1,1),(2,4),(3,6)],some 2⟩
  ,⟨[(0,0),(1,1),(2,5),(3,2)],some 3⟩
  ,⟨[(0,0),(1,1),(2,5),(3,3)],some 2⟩
  ,⟨[(0,0),(1,1),(2,5),(3,4)],some 2⟩
  ,⟨[(0,0),(1,1),(2,6),(3,2)],some 3⟩
  ,⟨[(0,0),(1,1),(2,6),(3,3)],some 2⟩
  ,⟨[(0,0),(1,1),(2,6),(3,4)],some 2⟩
  ,⟨[(0,0),(1,1),(2,7),(3,2)],some 3⟩
  ,⟨[(0,0),(1,1),(2,7),(3,3)],some 2⟩
  ,⟨[(0,0),(1,1),(2,8),(3,2)],some 3⟩
  ,⟨[(0,0),(1,2),(2,4),(3,6)],some 1⟩
  ,⟨[(0,0),(1,2),(2,5),(3,3)],some 1⟩
  ,⟨[(0,0),(1,2),(2,6),(3,3)],some 1⟩
  ,⟨[(0,0),(1,2),(2,6),(3,4)],some 1⟩
  ,⟨[(0,0),(1,2),(2,7),(3,3)],some 1⟩
  ,⟨[(0,0),(1,2),(2,7),(3,4)],some 1⟩
  ,⟨[(0,0),(1,2),(2,8),(3,3)],some 1⟩
  ,⟨[(0,0),(1,3),(2,7),(3,4)],some 1⟩
  ,⟨[(0,0),(1,3),(2,8),(3,4)],some 1⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice0 : Slice (pShape 0 0) (cShape 0 0) 0 group := by
  let keys := bucket (pShape 0 0) (cShape 0 0) 0
  let actions : List Nat := [0,1,2,3010,3009,3008,3,4,5,6,7,2145,8,9,10,11,2726,2146,12,13,14,2730,2725,2722,15,16,17,2734,2724,2721,18,19,2736,2733,2729,2720,20,2738,2735,2732,2728,2723,2868,2866,2863,2860,2856,2851,131,3553,551,3270,3269,3268,136,3400,3813,21,3541,2149,140,22,3661,1355,2997,2150,143,23,24,3921,1605,2439,146,25,26,3000,1773,1857,148,27,3001,2999,2998,2024,340,3131,3129,3127,3126,2152,128,722,3123,3120,3117,3113,137,3528,3810,806,811,3530,141,150,3660,4070,2453,2443,144,151,3927,3920,1606,2438,147,153,28,4186,1776,1858,2674,155,29,3260,1783,2028,3058,347,3389,3388,1911,2156,129,594,729,3386,3384,2157,132,3361,975,976,3377,3374,142,3789,3788,1058,1061,2442,145,152,4055,3919,1607,2437,2672,154,156,4185,4179,2434,2671,2937,157,4445,1785,2031,3055,3321,349,2461,1913,2159,130,595,601,2460,2458,2160,133,3143,847,983,2456,2449,138,3621,3618,1228,1229,2446,1326,1329,4048,4047,1313,2436,2669,1336,1338,4313,4178,2433,2668,2935,1340,1341,4443,2034,3052,3319,1724,2333,2459,2162,2882,3312,602,2332,2457,2451,134,3142,848,855,2455,2448,139,149,998,1100,2454,2445,1482,3883,3878,1250,1480,2441,1577,1581,1584,1587,4306,2432,2664,1590,1591,1593,1595,4436,3048,1974,1975,1977,2331,2452,2881,3309,1976,2330,2329,2450,135,3141,849,2328,2327,2447,2662,1973,3403,1101,2326,2444,2661,1493,2325,1253,1352,2440,1732,1733,1734,4135,1505,2435,1827,1832,1836,1839,1842,1844,2211,2216,2220,2223,2226,2324,2208,2217,2221,2224,2323,2322,2209,2212,2222,2321,2320,2319,2210,2213,2218,2318,2317,2316,2658,2214,2315,2314,2313,2312,2657,2311,2310,2309,2308,2307,1984,1985,1986,2306,2305,2304]
  let dat := keys.zipWith (fun q a => (⟨q,a%32,(⟨a/32%4,by omega⟩,decide (a/128%2=1)),(0,false),(⟨a/256%9,by omega⟩,decide (a/2304%2=1))⟩ : QCert)) actions
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 0 0) (cShape 0 0) 1 group := by
  let keys := bucket (pShape 0 0) (cShape 0 0) 1
  let actions : List Nat := [163,168,172,175,178,2580,160,169,173,176,2579,2578,161,164,174,2577,2576,2575,162,165,170,2574,2573,2572,2914,166,2571,2570,2569,2568,2913,2567,2566,2565,2564,2563,2240,2241,2242,2562,2561,2560,276,2994,2991,2988,2984,2979,3264,256,257,258,3266,3265,97,259,260,261,262,263,98,264,265,266,267,2982,2978,268,269,270,2986,2981,2977,271,272,273,2990,2980,2976,274,275,2992,2989,2985,404,283,3257,3255,3254,2280,3107,3124,3122,3119,3116,3112,3524,387,3809,807,3526,3525,101,392,3656,4069,277,3797,102,396,278,3917,1611,3253,2695,399,279,280,4177,1861,2113,402,281,282,3256,2029,2930,411,285,3516,2039,2284,104,596,3387,3385,3383,3382,3369,384,978,3379,3376,3373,3786,393,3784,4066,1062,1067,2699,397,406,3916,4326,2709,2694,400,407,4183,4176,1862,2114,403,409,284,4442,2032,2927,3193,413,2397,2041,2287,108,3314,603,3645,3644,2167,109,385,850,985,3642,3640,3630,388,3617,1231,1232,3633,2698,398,4045,4044,1314,1317,2693,401,408,4311,4175,1863,2690,2928,410,412,4441,4435,2924,3191,1596,1597,2395,2290,111,3311,3577,605,2717,2169,112,386,851,857,2716,2714,2705,389,3399,1103,1239,2712,2702,394,3877,3874,1484,1485,2692,1582,1585,4304,4303,1569,2689,2925,1592,1594,4569,4434,2920,1846,1847,1849,1851,2388,114,3308,3575,1980,2589,2715,2707,3138,3568,858,2588,2713,2704,390,3398,1104,1111,2711,2701,395,405,1254,1356,2710,2697,1738,4139,4134,1506,1736,2688,1833,1837,1840,1843,4562,2083,2088,2092,2095,2098,2100,2708,3304,2230,2231,2233,2587,2706,3137,3565,2232,2586,2585,2703,391,3397,1105,2584,2583,2700,2918,2229,3659,1357,2582,2696,2917,1749,2581,1509,1608,2691,1988,1989,1990,4391,1761]
  let dat := keys.zipWith (fun q a => (⟨q,a%32,(⟨a/32%4,by omega⟩,decide (a/128%2=1)),(0,false),(⟨a/256%9,by omega⟩,decide (a/2304%2=1))⟩ : QCert)) actions
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 0 0) (cShape 0 0) 2 group := by
  let keys := bucket (pShape 0 0) (cShape 0 0) 2
  let actions : List Nat := [35,40,44,47,50,52,2964,3560,182,183,185,2843,2962,3393,3821,184,2842,2841,2959,647,3653,1361,2840,2839,2956,3174,181,3915,1613,2838,2952,3173,2005,2837,1765,1864,2947,2244,2245,2246,2343,2017,192,193,194,2818,2817,2816,2836,419,424,428,431,434,2834,416,425,429,432,2835,2831,417,420,430,2833,2832,2828,418,421,426,2830,2829,2824,3170,422,2827,2826,2825,2819,3169,2823,2822,2821,2820,3232,530,531,3248,3245,3241,3235,532,3250,3247,3244,3240,3521,3520,512,513,514,3522,519,353,515,516,517,518,3238,354,520,521,522,523,3237,3234,524,525,526,3242,3236,3233,527,528,529,3246,65,658,537,538,3512,2285,232,660,539,3513,3511,3510,3368,3363,3380,3378,3375,3372,3781,3780,643,4065,1063,3782,4053,357,648,3912,4325,533,3509,358,652,534,4173,1867,2117,2951,655,535,536,4433,66,659,665,540,2394,2288,236,3186,667,541,3772,2295,3638,360,852,3643,3641,3639,3629,3625,640,1234,3635,3632,1323,4042,649,4040,4322,1318,2965,2955,653,662,4172,4582,2118,2950,656,663,4439,4432,2946,3184,666,668,2393,2387,239,3183,3449,669,2653,2297,119,364,3570,859,3901,3900,3896,365,641,1106,1241,3898,3889,3886,644,3873,1487,1488,1573,2954,654,4301,4300,1570,2119,2949,657,664,4567,4431,2945,3181,1848,1850,2521,2386,242,3180,3447,1852,1853,2651,121,367,3567,3833,861,2973,2970,368,642,1107,1113,2972,2968,2961,645,3655,1359,1495,1741,2958,650,4133,4130,1740,1825,2948,1838,1841,4560,4559,2944,2089,2093,2096,2099,2514,2644,3176,2102,2103,2105,2107,2971,370,3564,3831,2236,2845,2969,2963,3394,3824,1114,2844,2967,2960,646,3654,1360,1367,2966,2957,651,661,1510,1612,1992,2953,1994,4395,4390,1762]
  let dat := keys.zipWith (fun q a => (⟨q,a%32,(⟨a/32%4,by omega⟩,decide (a/128%2=1)),(0,false),(⟨a/256%9,by omega⟩,decide (a/2304%2=1))⟩ : QCert)) actions
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 0 0) (cShape 0 0) 3 group := by
  let keys := bucket (pShape 0 0) (cShape 0 0) 3
  let actions : List Nat := [3200,41,45,48,51,2770,2900,3432,54,55,57,59,3227,626,3820,4087,188,3101,3225,3219,3650,4080,1370,3100,3223,3216,902,3910,1616,1623,3222,3213,907,917,1766,1868,2248,3209,2250,2347,2342,2018,3203,196,197,198,2599,2273,308,291,296,300,303,306,3099,3220,3816,438,439,441,3097,3218,3649,4077,440,3098,3095,3215,903,3909,1617,3096,3094,3212,3430,437,4171,1869,2120,3208,3429,2261,3093,2021,3075,3425,3079,3078,3077,3076,3072,448,449,450,3074,3073,690,3092,675,680,684,687,3091,3090,672,681,685,688,3088,3087,673,676,686,3089,3085,3084,674,677,682,3086,3081,3080,3426,678,3083,3082,3492,3489,783,784,785,3502,3497,3488,786,787,3504,3501,3496,3491,788,3506,3503,3500,3778,3777,3776,768,769,770,774,775,609,771,772,773,779,3494,610,776,777,778,3498,3493,3490,780,781,782,69,3207,911,791,792,2385,237,321,914,793,794,3768,3766,488,916,795,3769,3767,3628,3624,3619,3636,3634,3631,4038,4037,4036,899,4321,1319,789,4309,613,904,4168,4581,2123,3765,614,908,790,4429,70,3206,912,919,2391,2384,240,322,915,921,796,2650,247,492,3442,923,797,4028,3895,3894,616,1108,3899,3897,3888,3885,3881,896,1490,3891,1574,1579,4298,905,4296,4578,2534,3221,3211,909,918,4428,71,3205,913,920,2519,2383,2643,3202,3440,922,924,2649,249,495,3439,3705,925,2909,4156,375,620,3826,1115,4157,4154,4152,621,897,1362,1497,1744,4145,4142,900,4129,1743,1826,1829,3210,910,4557,4556,2081,3204,2094,2097,2512,2511,2642,3201,3437,2104,2106,2777,2907,498,3436,3703,2108,2109,3229,377,623,3823,4089,1117,3228,3226,624,898,1363,1369,1751,3224,3217,901,3911,1615,1996,1997,3214,906,4389,4386]
  let dat := keys.zipWith (fun q a => (⟨q,a%32,(⟨a/32%4,by omega⟩,decide (a/128%2=1)),(0,false),(⟨a/256%9,by omega⟩,decide (a/2304%2=1))⟩ : QCert)) actions
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 0 0) (cShape 0 0) 4 group := by
  let keys := bucket (pShape 0 0) (cShape 0 0) 4
  let actions : List Nat := [33,3460,46,49,2768,2767,2898,3457,3693,56,58,3033,3163,754,3692,3959,60,61,3485,633,879,4079,4345,1373,3484,3482,880,1154,1619,1625,2007,3480,3473,1157,4167,1871,2252,2253,3470,1162,2341,2338,200,3465,202,2603,2598,2274,3026,3456,297,301,304,307,315,3156,3688,310,311,313,3357,3483,882,4076,4343,444,3356,3481,3475,3906,4336,1626,1879,3479,3472,1158,4166,1872,2124,3478,3469,1163,1173,2022,72,3464,3685,213,3349,2277,225,3459,452,453,454,2855,562,564,547,552,556,559,697,3355,3476,4072,694,695,3354,3353,3474,3905,4333,696,3352,3351,3471,1159,4165,1873,2125,3350,3468,3686,693,4427,3337,3336,3682,934,3339,3338,3332,3331,3681,3335,3334,3333,3329,3328,704,705,706,3330,943,946,3348,931,936,940,944,3347,3346,928,937,941,3345,3344,3343,929,932,942,3342,3341,3340,930,933,938,3754,3749,3746,1036,1037,1038,3758,3748,3745,1039,1040,1041,3757,3753,3744,1042,1043,3760,3756,3752,3747,1044,3762,3759,1026,4034,4033,4032,1024,1025,1029,1030,1031,865,1027,1028,1034,1035,3750,866,1032,1033,75,4021,870,1164,1046,2381,2641,325,3463,1167,1047,1048,4024,493,577,1170,1049,1050,4023,4022,744,1172,1051,4025,3887,3884,3880,3875,3892,3890,1575,4294,4293,4292,1155,4577,2533,1045,4565,869,1160,4424,2790,3477,3467,1165,1174,2380,2640,326,3462,1168,1175,2647,2906,496,578,1171,1177,1052,4284,503,748,3698,1179,1053,4153,4151,4150,872,1364,4155,4147,4144,4141,4137,1152,1746,2530,1830,1835,4554,1161,4552,2082,2085,3466,1166,2509,2508,2639,327,3461,1169,1176,2775,2905,2899,3458,3696,1178,1180,3165,505,751,3695,3961,1181,4413,4412,631,876,4082,1371,1753,4410,4408,877,1153,1618,1999,2000,4401,4398,1156,4385]
  let dat := keys.zipWith (fun q a => (⟨q,a%32,(⟨a/32%4,by omega⟩,decide (a/128%2=1)),(0,false),(⟨a/256%9,by omega⟩,decide (a/2304%2=1))⟩ : QCert)) actions
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 0 0) (cShape 0 0) 5 group := by
  let keys := bucket (pShape 0 0) (cShape 0 0) 5
  let actions : List Nat := [34,37,3722,1422,2765,2764,2895,583,3717,1425,1432,3031,3161,3155,3714,3952,1434,1436,3421,761,1007,3951,4217,1437,2365,2364,887,1132,4338,1627,2009,2362,2360,1133,1409,1874,2255,2256,2353,2350,1412,2337,204,205,3726,1418,2597,2594,3023,289,3716,302,305,3024,3289,3154,3713,3949,312,314,317,3419,1010,3948,4215,316,1629,3741,889,1135,4335,4601,1881,3740,3738,1136,1410,1875,2127,2263,3736,3729,1413,4423,76,3734,3725,1419,1429,2278,226,456,3721,458,2859,2854,563,3282,3712,553,557,560,569,571,3412,3944,566,567,700,3613,3739,1138,4332,4599,1882,3612,3737,3731,4162,4592,2128,2135,3735,3728,1414,4422,77,3606,3724,3942,949,2379,229,328,3720,3941,469,3605,3111,481,3715,708,709,710,815,818,820,803,808,812,951,953,3611,3732,4328,950,952,3610,3609,3730,4161,4589,2129,3608,3607,3727,1415,4421,3598,3597,3596,1186,1189,1194,3594,3593,3592,3938,1190,3595,3589,3588,3587,3937,3591,3590,3586,3585,3584,960,961,962,1196,1199,1202,3604,1187,1192,1197,1200,3603,3602,1184,1193,1198,3601,3600,3599,1185,1188,1290,1291,4006,1122,1288,1289,1294,4010,4005,4002,1292,1293,1297,4014,4004,4001,1295,1296,4016,4013,4009,4000,1298,1299,4015,4012,4008,4003,1300,4018,1281,1282,4290,4289,4288,1280,1284,1285,1286,1287,1121,1283,2789,1301,2517,1125,1416,2376,2637,331,4277,1126,1420,1302,1304,2897,581,3719,1423,1303,1306,4280,749,833,1426,1305,4281,4279,4278,1000,1428,1307,4146,4143,4140,4136,4131,4148,2529,1831,4550,4549,4548,1411,2786,2086,2091,2506,1417,2504,2636,3046,3733,3723,1421,1430,2903,2896,582,3718,1424,1431,1308,3162,752,834,1427,1433,1309,4540,759,1004,3954,1435,4411,4409,4407,4406,1128,1620,2002,4403,4400,4397,4393,1408]
  let dat := keys.zipWith (fun q a => (⟨q,a%32,(⟨a/32%4,by omega⟩,decide (a/128%2=1)),(0,false),(⟨a/256%9,by omega⟩,decide (a/2304%2=1))⟩ : QCert)) actions
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 0 0) (cShape 0 0) 6 group := by
  let keys := bucket (pShape 0 0) (cShape 0 0) 6
  let actions : List Nat := [3042,38,43,2762,1673,2760,2892,3302,3989,3979,1677,1686,3159,3152,838,3974,1680,1687,1564,3418,1008,1090,1683,1689,1565,2492,1015,1260,4210,1691,2363,2361,2359,2358,1384,1876,2258,2355,2352,2349,2345,1664,207,208,2609,2606,1668,2593,3020,290,293,3978,1678,3021,3287,3151,839,3973,1681,1688,1692,3417,3411,3970,4208,1690,1693,3677,1017,1263,4207,4473,1883,2621,2620,1143,1388,4594,2130,2265,2618,2616,1389,1665,79,215,3992,3985,1669,2375,2850,460,461,3982,1674,2853,3280,3279,545,3972,558,561,570,3545,3410,3969,4205,568,572,573,3675,1266,4204,4471,2553,1885,3997,1145,1391,4591,2131,2137,3996,3994,1392,1666,80,87,3991,3984,1670,2374,230,332,3990,3981,1675,1685,3110,482,712,3977,714,3115,816,819,3538,3968,809,813,823,825,827,3668,4200,822,2551,956,3869,3995,1394,4588,2544,2138,3868,3993,3987,4418,81,3864,3863,3983,1671,2373,2635,333,3862,3980,4198,1205,3861,485,584,3976,4197,725,966,3367,737,3971,964,965,1068,1071,1074,1076,1059,1064,1206,1207,1209,3867,3988,4584,2541,1208,3866,3865,3986,4417,1454,3857,3856,3855,1441,1444,1450,3854,3853,3852,1442,1445,3851,3850,3849,3848,4194,1446,3846,3845,3844,3843,4193,3847,1218,3842,3841,3840,1216,1217,1448,1452,1455,1458,3860,1443,1449,1453,1456,3859,3858,1440,1540,1541,1542,1543,1377,1539,1545,1546,1547,4262,1378,1544,1549,1550,4266,4261,4258,1548,1552,1553,4270,4260,4257,1551,1555,4272,4269,4265,4256,1554,4274,4271,4268,4264,4259,1556,1536,1537,1538,4546,4545,4544,2785,2087,2502,2501,2500,1667,2632,3045,1557,2773,1381,1672,1558,2893,587,4533,1382,1676,1559,1560,3153,837,3975,1679,1561,1562,4536,1005,1089,1682,1563,4537,4535,4534,1256,1684,4404,4402,4399,4396,4392,4387]
  let dat := keys.zipWith (fun q a => (⟨q,a%32,(⟨a/32%4,by omega⟩,decide (a/128%2=1)),(0,false),(⟨a/256%9,by omega⟩,decide (a/2304%2=1))⟩ : QCert)) actions
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 0 0) (cShape 0 0) 7 group := by
  let keys := bucket (pShape 0 0) (cShape 0 0) 7
  let actions : List Nat := [3041,39,2758,2757,2756,1923,2888,3301,1813,3029,1637,1928,1814,3149,843,2485,1638,1932,1815,1816,3409,1093,4231,1935,1817,1818,2488,1261,1345,1938,1819,2489,2487,2486,1512,1940,2356,2354,2351,2348,2344,2339,210,2611,2608,2605,2601,1920,3016,3298,294,299,3018,1929,1942,3148,3558,4245,4235,1933,1943,3415,3408,1094,4230,1936,1945,1820,3674,1264,1346,1939,1947,1821,2748,1271,1516,4466,2132,2619,2617,2615,2614,1640,82,217,2874,2872,1645,1921,2849,463,464,2865,2862,1924,3277,3276,546,549,4234,1934,1944,3543,3407,1095,4229,1937,1946,1948,3673,3667,4226,4464,2425,1949,3933,1273,1519,4463,2546,2139,2877,2876,1399,1644,83,89,4252,4250,1648,1922,2631,335,471,4248,4241,1925,3109,3106,716,717,4238,1930,817,3536,3535,801,4228,814,824,826,3801,3666,4225,4461,2423,828,829,3931,1522,4460,2543,2809,2141,4253,1401,1647,2800,90,4124,4249,4243,2370,2630,336,343,4247,4240,1926,1941,486,588,4246,4237,1931,3371,3366,738,968,4233,970,1069,1072,1075,3794,4224,1065,1078,1079,1081,1083,3924,4456,2540,2807,1212,4125,4251,1650,2797,1464,4122,4121,4242,2369,2629,337,4120,4119,4239,1927,1461,2891,589,4118,4236,4454,981,4117,741,840,4232,4453,1221,1222,3623,993,4227,1220,1320,1324,1327,1330,1332,1315,2536,1462,1463,1465,4123,4244,1705,1709,1712,4115,4114,1696,1700,1710,4113,4112,4111,1697,1701,1706,4110,4109,4108,1698,1702,4107,4106,4105,4104,4450,4103,4102,4101,4100,4099,4449,1473,1474,4098,4097,4096,1472,1699,1704,1708,1711,1714,4116,1792,1793,1794,2498,2497,2496,1795,1796,1797,1798,1799,1633,1800,1801,1802,1803,4518,1634,1804,1805,1806,4522,4517,4514,1807,1808,1809,4526,4516,4513,1810,1811,4528,4525,4521,4512,1812,4530,4527,4524,4520,4515]
  let dat := keys.zipWith (fun q a => (⟨q,a%32,(⟨a/32%4,by omega⟩,decide (a/128%2=1)),(0,false),(⟨a/256%9,by omega⟩,decide (a/2304%2=1))⟩ : QCert)) actions
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 0 0) (cShape 0 0) 8 group := by
  let keys := bucket (pShape 0 0) (cShape 0 0) 8
  let actions : List Nat := [2048,2049,2050,2754,2753,2752,2051,2052,2053,2054,2055,1889,2056,2057,2058,2059,2470,1890,2060,2061,2062,2474,2469,2466,2063,2064,2065,2478,2468,2465,2066,2067,2480,2477,2473,2464,2068,2482,2479,2476,2472,2467,2612,2610,2607,2604,2600,2595,2179,3297,295,3014,3013,3012,2184,3144,3557,2069,3285,1893,2188,2070,3405,1099,2741,1894,2191,2071,2072,3665,1349,4487,2194,2073,2074,2744,1517,1601,2196,2075,2745,2743,2742,1768,84,2875,2873,2871,2870,1896,2176,466,2867,2864,2861,2857,2185,3272,3554,550,555,3274,2189,2198,3404,3814,4501,4491,2192,2199,3671,3664,1350,4486,2195,2201,2076,3930,1520,1602,2418,2203,2077,3004,1527,1772,2802,91,3133,3132,1655,1900,2177,338,473,3130,3128,1901,2180,3105,719,720,3121,3118,2190,3533,3532,802,805,4490,2193,2200,3799,3663,1351,4485,2416,2202,2204,3929,3923,4482,2415,2681,2205,4189,1529,1775,2799,3065,93,4509,1657,1903,2178,339,345,4508,4506,1904,2181,2887,591,727,4504,4497,2186,3365,3362,972,973,4494,1070,1073,3792,3791,1057,4484,2413,1080,1082,4057,3922,4481,2412,2679,1084,1085,4187,1778,2796,3063,1468,4381,4507,1906,2626,3056,346,4380,4505,4499,2182,2886,592,599,4503,4496,2187,2197,742,844,4502,4493,1226,3627,3622,994,1224,4489,1321,1325,1328,1331,4050,4480,2408,1334,1335,1337,1339,4180,2792,1718,1719,1721,4379,4500,2625,3053,1720,4378,4377,4498,2183,2885,593,4376,4375,4495,2406,1717,3147,845,4374,4492,2405,1237,4373,997,1096,4488,1476,1477,1478,3879,1249,4483,1571,1576,1580,1583,1586,1588,1955,1960,1964,1967,1970,4372,1952,1961,1965,1968,4371,4370,1953,1956,1966,4369,4368,4367,1954,1957,1962,4366,4365,4364,2402,1958,4363,4362,4361,4360,2401,4359,4358,4357,4356,4355,1728,1729,1730,4354,4353,4352]
  let dat := keys.zipWith (fun q a => (⟨q,a%32,(⟨a/32%4,by omega⟩,decide (a/128%2=1)),(0,false),(⟨a/256%9,by omega⟩,decide (a/2304%2=1))⟩ : QCert)) actions
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 0 0) (cShape 0 0) z group) := by
  intro z
  fin_cases z
  · exact ⟨slice0⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ000
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 1 0) (cShape 1 0) :=
  ⟨[⟨[(1,1),(2,2),(3,4)],none⟩
  ,⟨[(1,1),(2,2),(3,5)],none⟩
  ,⟨[(1,1),(2,2),(3,6)],none⟩
  ,⟨[(1,1),(2,2),(3,7)],none⟩
  ,⟨[(1,1),(2,2),(3,8)],none⟩
  ,⟨[(1,1),(2,4),(3,2)],none⟩
  ,⟨[(1,1),(2,4),(3,5)],none⟩
  ,⟨[(1,1),(2,4),(3,6)],none⟩
  ,⟨[(1,1),(2,4),(3,7)],none⟩
  ,⟨[(1,1),(2,4),(3,8)],none⟩
  ,⟨[(1,1),(2,5),(3,2)],none⟩
  ,⟨[(1,1),(2,5),(3,4)],none⟩
  ,⟨[(1,1),(2,5),(3,6)],none⟩
  ,⟨[(1,1),(2,5),(3,7)],none⟩
  ,⟨[(1,1),(2,5),(3,8)],none⟩
  ,⟨[(1,1),(2,6),(3,2)],none⟩
  ,⟨[(1,1),(2,6),(3,4)],none⟩
  ,⟨[(1,1),(2,6),(3,5)],none⟩
  ,⟨[(1,1),(2,6),(3,7)],none⟩
  ,⟨[(1,1),(2,6),(3,8)],none⟩
  ,⟨[(1,1),(2,7),(3,4)],none⟩
  ,⟨[(1,1),(2,7),(3,5)],none⟩
  ,⟨[(1,1),(2,7),(3,6)],none⟩
  ,⟨[(1,1),(2,7),(3,8)],none⟩
  ,⟨[(1,1),(2,8),(3,4)],none⟩
  ,⟨[(1,1),(2,8),(3,5)],none⟩
  ,⟨[(1,1),(2,8),(3,6)],none⟩
  ,⟨[(1,1),(2,8),(3,7)],none⟩
  ,⟨[(1,4),(2,1),(3,5)],none⟩
  ,⟨[(1,4),(2,1),(3,6)],none⟩
  ,⟨[(1,4),(2,1),(3,7)],none⟩
  ,⟨[(1,4),(2,1),(3,8)],none⟩
  ,⟨[(1,4),(2,2),(3,5)],none⟩
  ,⟨[(1,4),(2,2),(3,6)],none⟩
  ,⟨[(1,4),(2,2),(3,7)],none⟩
  ,⟨[(1,4),(2,5),(3,6)],none⟩
  ,⟨[(1,4),(2,5),(3,7)],none⟩
  ,⟨[(1,4),(2,5),(3,8)],none⟩
  ,⟨[(1,4),(2,6),(3,5)],none⟩
  ,⟨[(1,4),(2,6),(3,7)],none⟩
  ,⟨[(1,4),(2,6),(3,8)],none⟩
  ,⟨[(1,4),(2,7),(3,5)],none⟩
  ,⟨[(1,4),(2,7),(3,6)],none⟩
  ,⟨[(1,4),(2,8),(3,5)],none⟩
  ,⟨[(1,4),(2,8),(3,6)],none⟩
  ,⟨[(1,4),(2,8),(3,7)],none⟩
  ,⟨[(1,5),(2,1),(3,6)],none⟩
  ,⟨[(1,5),(2,1),(3,7)],none⟩
  ,⟨[(1,5),(2,2),(3,6)],none⟩
  ,⟨[(1,5),(2,4),(3,6)],none⟩
  ,⟨[(1,5),(2,4),(3,7)],none⟩
  ,⟨[(1,5),(2,6),(3,7)],none⟩
  ,⟨[(1,5),(2,7),(3,6)],none⟩
  ,⟨[(1,5),(2,8),(3,6)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ100
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 1 0) (cShape 1 0) 1 group := by
  let dat : List QCert := [
  ⟨[(1,1),(2,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,2),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,2),(3,7)],3,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,2),(3,8)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,4),(3,2)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,4),(3,5)],6,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,4),(3,6)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,4),(3,7)],8,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,4),(3,8)],9,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,2)],10,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,4)],11,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,6)],12,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,7)],13,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,8)],14,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,2)],15,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,4)],16,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,5)],17,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,7)],18,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,8)],19,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,7),(3,2)],10,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,1),(2,7),(3,4)],20,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,7),(3,5)],21,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,7),(3,6)],22,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,7),(3,8)],23,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,8),(3,2)],5,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,1),(2,8),(3,4)],24,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,8),(3,5)],25,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,8),(3,6)],26,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,8),(3,7)],27,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 1 0) (cShape 1 0) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(2,1),(3,4)],4,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,1),(3,5)],3,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,1),(3,6)],2,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,1),(3,7)],1,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,1),(3,8)],0,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,4),(3,1)],5,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,4),(3,5)],27,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,4),(3,6)],26,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,4),(3,7)],25,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,4),(3,8)],24,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,5),(3,1)],10,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,5),(3,4)],23,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,5),(3,6)],22,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,5),(3,7)],21,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,5),(3,8)],20,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,6),(3,1)],15,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,6),(3,4)],19,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,6),(3,5)],18,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,6),(3,7)],17,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,6),(3,8)],16,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,7),(3,1)],10,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,7),(3,4)],14,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,7),(3,5)],13,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,7),(3,6)],12,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,7),(3,8)],11,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,8),(3,1)],5,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,8),(3,4)],9,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,8),(3,5)],8,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,8),(3,6)],7,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,8),(3,7)],6,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 1 0) (cShape 1 0) 4 group := by
  let dat : List QCert := [
  ⟨[(1,4),(2,1),(3,2)],4,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,1),(3,5)],28,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,1),(3,6)],29,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,1),(3,7)],30,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,1),(3,8)],31,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,2),(3,1)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,2),(3,5)],32,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,2),(3,6)],33,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,2),(3,7)],34,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,2),(3,8)],31,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,5),(3,1)],11,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,5),(3,2)],23,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,5),(3,6)],35,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,5),(3,7)],36,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,5),(3,8)],37,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,6),(3,1)],16,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,6),(3,2)],19,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,6),(3,5)],38,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,6),(3,7)],39,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,6),(3,8)],40,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,7),(3,1)],20,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,7),(3,2)],14,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,7),(3,5)],41,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,7),(3,6)],42,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,7),(3,8)],37,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,8),(3,1)],24,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,8),(3,2)],9,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,8),(3,5)],43,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,8),(3,6)],44,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,8),(3,7)],45,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 1 0) (cShape 1 0) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(2,1),(3,2)],3,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,1),(3,4)],28,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,1),(3,6)],46,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,1),(3,7)],47,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,1),(3,8)],34,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,2),(3,1)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,2),(3,4)],32,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,2),(3,6)],48,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,2),(3,7)],47,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,2),(3,8)],30,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,4),(3,1)],6,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,4),(3,2)],27,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,4),(3,6)],49,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,4),(3,7)],50,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,4),(3,8)],45,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,6),(3,1)],17,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,6),(3,2)],18,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,6),(3,4)],38,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,6),(3,7)],51,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,6),(3,8)],39,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,7),(3,1)],21,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,7),(3,2)],13,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,7),(3,4)],41,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,7),(3,6)],52,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,7),(3,8)],36,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,8),(3,1)],25,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,8),(3,2)],8,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,8),(3,4)],43,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,8),(3,6)],53,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,8),(3,7)],50,(0,true),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 1 0) (cShape 1 0) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(2,1),(3,2)],2,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,1),(3,4)],29,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,1),(3,5)],46,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,1),(3,7)],48,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,1),(3,8)],33,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,2),(3,1)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,2),(3,4)],33,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,2),(3,5)],48,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,2),(3,7)],46,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,2),(3,8)],29,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,4),(3,1)],7,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,4),(3,2)],26,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,4),(3,5)],49,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,4),(3,7)],53,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,4),(3,8)],44,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,5),(3,1)],12,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,5),(3,2)],22,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,5),(3,4)],35,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,5),(3,7)],52,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,5),(3,8)],42,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,7),(3,1)],22,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,7),(3,2)],12,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,7),(3,4)],42,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,7),(3,5)],52,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,7),(3,8)],35,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,8),(3,1)],26,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,8),(3,2)],7,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,8),(3,4)],44,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,8),(3,5)],53,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,8),(3,7)],49,(0,true),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 1 0) (cShape 1 0) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(2,1),(3,2)],1,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,1),(3,4)],30,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,1),(3,5)],47,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,1),(3,6)],48,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,1),(3,8)],32,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,2),(3,1)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,2),(3,4)],34,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,2),(3,5)],47,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,2),(3,6)],46,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,2),(3,8)],28,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,4),(3,1)],8,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,4),(3,2)],25,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,4),(3,5)],50,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,4),(3,6)],53,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,4),(3,8)],43,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,5),(3,1)],13,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,5),(3,2)],21,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,5),(3,4)],36,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,5),(3,6)],52,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,5),(3,8)],41,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,6),(3,1)],18,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,6),(3,2)],17,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,6),(3,4)],39,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,6),(3,5)],51,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,6),(3,8)],38,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,8),(3,1)],27,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,8),(3,2)],6,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,8),(3,4)],45,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,8),(3,5)],50,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,7),(2,8),(3,6)],49,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 1 0) (cShape 1 0) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(2,1),(3,2)],0,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,1),(3,4)],31,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,1),(3,5)],34,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,1),(3,6)],33,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,1),(3,7)],32,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,2),(3,1)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,2),(3,4)],31,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,2),(3,5)],30,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,2),(3,6)],29,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,2),(3,7)],28,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,4),(3,1)],9,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,4),(3,2)],24,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,4),(3,5)],45,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,4),(3,6)],44,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,4),(3,7)],43,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,5),(3,1)],14,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,5),(3,2)],20,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,5),(3,4)],37,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,5),(3,6)],42,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,5),(3,7)],41,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,6),(3,1)],19,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,6),(3,2)],16,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,6),(3,4)],40,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,6),(3,5)],39,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,6),(3,7)],38,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,7),(3,1)],23,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,7),(3,2)],11,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,7),(3,4)],37,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,7),(3,5)],36,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,8),(2,7),(3,6)],35,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 1 0) (cShape 1 0) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ100
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 1 0) (cShape 1 1) :=
  ⟨[⟨[(1,1),(2,2),(3,3)],none⟩
  ,⟨[(1,1),(2,2),(3,5)],none⟩
  ,⟨[(1,1),(2,2),(3,6)],none⟩
  ,⟨[(1,1),(2,2),(3,7)],none⟩
  ,⟨[(1,1),(2,2),(3,8)],none⟩
  ,⟨[(1,1),(2,3),(3,2)],none⟩
  ,⟨[(1,1),(2,3),(3,5)],none⟩
  ,⟨[(1,1),(2,3),(3,6)],none⟩
  ,⟨[(1,1),(2,3),(3,7)],none⟩
  ,⟨[(1,1),(2,3),(3,8)],none⟩
  ,⟨[(1,1),(2,5),(3,2)],none⟩
  ,⟨[(1,1),(2,5),(3,3)],none⟩
  ,⟨[(1,1),(2,5),(3,6)],none⟩
  ,⟨[(1,1),(2,5),(3,7)],none⟩
  ,⟨[(1,1),(2,5),(3,8)],none⟩
  ,⟨[(1,1),(2,6),(3,2)],none⟩
  ,⟨[(1,1),(2,6),(3,3)],none⟩
  ,⟨[(1,1),(2,6),(3,5)],none⟩
  ,⟨[(1,1),(2,6),(3,7)],none⟩
  ,⟨[(1,1),(2,6),(3,8)],none⟩
  ,⟨[(1,1),(2,7),(3,2)],none⟩
  ,⟨[(1,1),(2,7),(3,5)],none⟩
  ,⟨[(1,1),(2,7),(3,6)],none⟩
  ,⟨[(1,1),(2,7),(3,8)],none⟩
  ,⟨[(1,1),(2,8),(3,2)],none⟩
  ,⟨[(1,1),(2,8),(3,5)],none⟩
  ,⟨[(1,1),(2,8),(3,6)],none⟩
  ,⟨[(1,1),(2,8),(3,7)],none⟩
  ,⟨[(1,2),(2,1),(3,5)],none⟩
  ,⟨[(1,2),(2,1),(3,6)],none⟩
  ,⟨[(1,2),(2,1),(3,7)],none⟩
  ,⟨[(1,2),(2,1),(3,8)],none⟩
  ,⟨[(1,2),(2,5),(3,6)],none⟩
  ,⟨[(1,2),(2,5),(3,7)],none⟩
  ,⟨[(1,2),(2,5),(3,8)],none⟩
  ,⟨[(1,2),(2,6),(3,5)],none⟩
  ,⟨[(1,2),(2,6),(3,7)],none⟩
  ,⟨[(1,2),(2,6),(3,8)],none⟩
  ,⟨[(1,5),(2,1),(3,6)],none⟩
  ,⟨[(1,5),(2,1),(3,7)],none⟩
  ,⟨[(1,5),(2,1),(3,8)],none⟩
  ,⟨[(1,5),(2,2),(3,6)],none⟩
  ,⟨[(1,5),(2,2),(3,7)],none⟩
  ,⟨[(1,5),(2,2),(3,8)],none⟩
  ,⟨[(1,5),(2,3),(3,6)],none⟩
  ,⟨[(1,5),(2,3),(3,7)],none⟩
  ,⟨[(1,5),(2,6),(3,7)],none⟩
  ,⟨[(1,5),(2,6),(3,8)],none⟩
  ,⟨[(1,5),(2,7),(3,6)],none⟩
  ,⟨[(1,5),(2,8),(3,6)],none⟩
  ,⟨[(1,5),(2,8),(3,7)],none⟩
  ,⟨[(1,6),(2,1),(3,7)],none⟩
  ,⟨[(1,6),(2,2),(3,7)],none⟩
  ,⟨[(1,6),(2,5),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ101
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 1 0) (cShape 1 1) 1 group := by
  let dat : List QCert := [
  ⟨[(1,1),(2,2),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,2),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,2),(3,7)],3,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,2),(3,8)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,3),(3,2)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,3),(3,5)],6,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,3),(3,6)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,3),(3,7)],8,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,3),(3,8)],9,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,2)],10,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,3)],11,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,6)],12,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,7)],13,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,8)],14,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,2)],15,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,3)],16,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,5)],17,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,7)],18,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,6),(3,8)],19,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,7),(3,2)],20,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,7),(3,3)],16,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,1),(2,7),(3,5)],21,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,7),(3,6)],22,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,7),(3,8)],23,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,8),(3,2)],24,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,8),(3,3)],11,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,1),(2,8),(3,5)],25,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,8),(3,6)],26,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,8),(3,7)],27,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 1 0) (cShape 1 1) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(2,1),(3,3)],5,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,1),(3,5)],28,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,1),(3,6)],29,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,1),(3,7)],30,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,1),(3,8)],31,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,3),(3,1)],5,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,3),(3,5)],31,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,3),(3,6)],30,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,3),(3,7)],29,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,3),(3,8)],28,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,5),(3,1)],10,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,5),(3,3)],24,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,5),(3,6)],32,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,5),(3,7)],33,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,5),(3,8)],34,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,6),(3,1)],15,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,6),(3,3)],20,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,6),(3,5)],35,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,6),(3,7)],36,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,6),(3,8)],37,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,7),(3,1)],20,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,7),(3,3)],15,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,7),(3,5)],37,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,7),(3,6)],36,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,7),(3,8)],35,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,8),(3,1)],24,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,8),(3,3)],10,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,8),(3,5)],34,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,8),(3,6)],33,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,8),(3,7)],32,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 1 0) (cShape 1 1) 3 group := by
  let dat : List QCert := [
  ⟨[(1,3),(2,1),(3,2)],5,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,1),(3,5)],9,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,1),(3,6)],8,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,1),(3,7)],7,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,1),(3,8)],6,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,2),(3,1)],0,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,2),(3,5)],4,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,2),(3,6)],3,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,2),(3,7)],2,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,2),(3,8)],1,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,5),(3,1)],11,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(2,5),(3,2)],24,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,5),(3,6)],27,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,5),(3,7)],26,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,5),(3,8)],25,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,6),(3,1)],16,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(2,6),(3,2)],20,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,6),(3,5)],23,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,6),(3,7)],22,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,6),(3,8)],21,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,7),(3,1)],16,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,7),(3,2)],15,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,7),(3,5)],19,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,7),(3,6)],18,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,7),(3,8)],17,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,8),(3,1)],11,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,8),(3,2)],10,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,8),(3,5)],14,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,8),(3,6)],13,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,8),(3,7)],12,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 1 0) (cShape 1 1) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(2,1),(3,2)],28,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,1),(3,3)],9,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,1),(3,6)],38,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,1),(3,7)],39,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,1),(3,8)],40,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,2),(3,1)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,2),(3,3)],4,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,2),(3,6)],41,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,2),(3,7)],42,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,2),(3,8)],43,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,3),(3,1)],6,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,3),(3,2)],31,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,3),(3,6)],44,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,3),(3,7)],45,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,3),(3,8)],40,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,6),(3,1)],17,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,6),(3,2)],35,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,6),(3,3)],23,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,6),(3,7)],46,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,6),(3,8)],47,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,7),(3,1)],21,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,7),(3,2)],37,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,7),(3,3)],19,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,7),(3,6)],48,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,7),(3,8)],47,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,8),(3,1)],25,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,8),(3,2)],34,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,8),(3,3)],14,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,8),(3,6)],49,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,8),(3,7)],50,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 1 0) (cShape 1 1) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(2,1),(3,2)],29,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,1),(3,3)],8,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,1),(3,5)],38,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,1),(3,7)],51,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,1),(3,8)],45,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,2),(3,1)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,2),(3,3)],3,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,2),(3,5)],41,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,2),(3,7)],52,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,2),(3,8)],42,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,3),(3,1)],7,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,3),(3,2)],30,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,3),(3,5)],44,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,3),(3,7)],51,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,3),(3,8)],39,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,5),(3,1)],12,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,5),(3,2)],32,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,5),(3,3)],27,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,5),(3,7)],53,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,5),(3,8)],50,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,7),(3,1)],22,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,7),(3,2)],36,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,7),(3,3)],18,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,7),(3,5)],48,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,7),(3,8)],46,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,8),(3,1)],26,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,8),(3,2)],33,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,8),(3,3)],13,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,8),(3,5)],49,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,8),(3,7)],53,(0,true),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 1 0) (cShape 1 1) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(2,1),(3,2)],30,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,1),(3,3)],7,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,1),(3,5)],39,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,1),(3,6)],51,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,1),(3,8)],44,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,2),(3,1)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,2),(3,3)],2,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,2),(3,5)],42,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,2),(3,6)],52,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,2),(3,8)],41,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,3),(3,1)],8,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,3),(3,2)],29,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,3),(3,5)],45,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,3),(3,6)],51,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,3),(3,8)],38,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,5),(3,1)],13,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,5),(3,2)],33,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,5),(3,3)],26,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,5),(3,6)],53,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,5),(3,8)],49,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,6),(3,1)],18,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,6),(3,2)],36,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,6),(3,3)],22,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,6),(3,5)],46,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,6),(3,8)],48,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,8),(3,1)],27,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,8),(3,2)],32,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,8),(3,3)],12,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(2,8),(3,5)],50,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(2,8),(3,6)],53,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 1 0) (cShape 1 1) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(2,1),(3,2)],31,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,1),(3,3)],6,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,1),(3,5)],40,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,1),(3,6)],45,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,1),(3,7)],44,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,2),(3,1)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,2),(3,3)],1,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,2),(3,5)],43,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,2),(3,6)],42,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,2),(3,7)],41,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,3),(3,1)],9,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,3),(3,2)],28,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,3),(3,5)],40,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,3),(3,6)],39,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,3),(3,7)],38,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,5),(3,1)],14,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,5),(3,2)],34,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,5),(3,3)],25,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,5),(3,6)],50,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,5),(3,7)],49,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,6),(3,1)],19,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,6),(3,2)],37,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,6),(3,3)],21,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,6),(3,5)],47,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,6),(3,7)],48,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,7),(3,1)],23,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(2,7),(3,2)],35,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,7),(3,3)],17,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,7),(3,5)],47,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(2,7),(3,6)],46,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 1 0) (cShape 1 1) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ101
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 0) (cShape 2 0) :=
  ⟨[⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,6)],none⟩
  ,⟨[(2,5),(3,6)],none⟩
  ,⟨[(2,5),(3,7)],none⟩
  ,⟨[(2,5),(3,8)],none⟩
  ,⟨[(2,6),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ200
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 0) (cShape 2 0) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,5)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],1,(0,false),(0,false),(4,true)⟩,
  ⟨[(2,2),(3,8)],0,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 0) (cShape 2 0) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,2)],0,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(3,7)],3,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(3,8)],4,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 0) (cShape 2 0) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,2)],1,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,5)],2,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,6),(3,8)],3,(1,true),(1,true),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 0) (cShape 2 0) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],1,(1,true),(1,true),(4,true)⟩,
  ⟨[(2,7),(3,5)],3,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,6)],5,(0,false),(0,false),(4,true)⟩,
  ⟨[(2,7),(3,8)],2,(1,true),(1,true),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 0) (cShape 2 0) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],0,(1,true),(1,true),(4,true)⟩,
  ⟨[(2,8),(3,5)],4,(0,false),(0,false),(4,true)⟩,
  ⟨[(2,8),(3,6)],3,(0,false),(0,false),(4,true)⟩,
  ⟨[(2,8),(3,7)],2,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 0) (cShape 2 0) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ200
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 0) (cShape 2 1) :=
  ⟨[⟨[(2,2),(3,4)],none⟩
  ,⟨[(2,2),(3,6)],none⟩
  ,⟨[(2,2),(3,7)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,4),(3,6)],none⟩
  ,⟨[(2,4),(3,7)],none⟩
  ,⟨[(2,4),(3,8)],none⟩
  ,⟨[(2,6),(3,7)],none⟩
  ,⟨[(2,6),(3,8)],none⟩
  ,⟨[(2,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ201
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 0) (cShape 2 1) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 0) (cShape 2 1) 4 group := by
  let dat : List QCert := [
  ⟨[(2,4),(3,2)],0,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,4),(3,6)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,8)],6,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 0) (cShape 2 1) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,2)],1,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,4)],4,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,7)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,6),(3,8)],8,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 0) (cShape 2 1) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],2,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,4)],5,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,6)],7,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,8)],9,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 0) (cShape 2 1) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,4)],6,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,6)],8,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,7)],9,(1,true),(1,true),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 0) (cShape 2 1) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ201
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 0) (cShape 2 2) :=
  ⟨[⟨[(2,2),(3,4)],none⟩
  ,⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,7)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,4),(3,5)],none⟩
  ,⟨[(2,4),(3,7)],none⟩
  ,⟨[(2,4),(3,8)],none⟩
  ,⟨[(2,5),(3,7)],none⟩
  ,⟨[(2,5),(3,8)],none⟩
  ,⟨[(2,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ202
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 0) (cShape 2 2) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 0) (cShape 2 2) 4 group := by
  let dat : List QCert := [
  ⟨[(2,4),(3,2)],0,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,4),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,8)],6,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 0) (cShape 2 2) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,2)],1,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,4)],4,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,7)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(3,8)],8,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 0) (cShape 2 2) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],2,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,4)],5,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,5)],7,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,8)],9,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 0) (cShape 2 2) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,4)],6,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,5)],8,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,7)],9,(1,true),(1,true),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 0) (cShape 2 2) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ202
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 0) (cShape 2 3) :=
  ⟨[⟨[(2,2),(3,4)],none⟩
  ,⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,6)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,4),(3,5)],none⟩
  ,⟨[(2,4),(3,6)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ203
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 0) (cShape 2 3) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 0) (cShape 2 3) 4 group := by
  let dat : List QCert := [
  ⟨[(2,4),(3,2)],0,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,4),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,6)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,8)],2,(1,true),(1,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 0) (cShape 2 3) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,2)],1,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,4)],4,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,6)],4,(1,true),(1,true),(1,true)⟩,
  ⟨[(2,5),(3,8)],1,(1,true),(1,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 0) (cShape 2 3) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,2)],2,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,4)],5,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,6),(3,5)],4,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,6),(3,8)],0,(1,true),(1,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 0) (cShape 2 3) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,4)],2,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,5)],1,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,6)],0,(0,false),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 0) (cShape 2 3) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ203
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 0) (cShape 2 4) :=
  ⟨[⟨[(2,1),(3,2)],none⟩
  ,⟨[(2,1),(3,5)],none⟩
  ,⟨[(2,1),(3,6)],none⟩
  ,⟨[(2,1),(3,8)],none⟩
  ,⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ204
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 0) (cShape 2 4) 1 group := by
  let dat : List QCert := [
  ⟨[(2,1),(3,2)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 0) (cShape 2 4) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,1)],0,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,2),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],1,(1,true),(1,true),(7,true)⟩,
  ⟨[(2,2),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 0) (cShape 2 4) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,1)],1,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,2)],4,(0,false),(0,false),(7,true)⟩,
  ⟨[(2,5),(3,6)],0,(1,true),(1,true),(7,true)⟩,
  ⟨[(2,5),(3,8)],5,(0,false),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 0) (cShape 2 4) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,1)],2,(0,false),(0,false),(7,true)⟩,
  ⟨[(2,6),(3,2)],1,(0,false),(0,false),(7,true)⟩,
  ⟨[(2,6),(3,5)],0,(0,false),(0,false),(7,true)⟩,
  ⟨[(2,6),(3,8)],3,(0,false),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 0) (cShape 2 4) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,1)],3,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,2)],5,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,5)],5,(1,true),(1,true),(7,true)⟩,
  ⟨[(2,8),(3,6)],3,(1,true),(1,true),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 0) (cShape 2 4) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ204
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 0) (cShape 2 5) :=
  ⟨[⟨[(2,1),(3,2)],none⟩
  ,⟨[(2,1),(3,5)],none⟩
  ,⟨[(2,1),(3,6)],none⟩
  ,⟨[(2,1),(3,7)],none⟩
  ,⟨[(2,5),(3,6)],none⟩
  ,⟨[(2,5),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ205
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 0) (cShape 2 5) 1 group := by
  let dat : List QCert := [
  ⟨[(2,1),(3,2)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,7)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 0) (cShape 2 5) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,1)],0,(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5)],3,(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6)],2,(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,7)],1,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 0) (cShape 2 5) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,1)],1,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,2)],3,(1,true),(1,true),(3,true)⟩,
  ⟨[(2,5),(3,6)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(3,7)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 0) (cShape 2 5) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,1)],2,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,2)],2,(1,true),(1,true),(3,true)⟩,
  ⟨[(2,6),(3,5)],4,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,7)],4,(1,true),(1,true),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 0) (cShape 2 5) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,1)],3,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,2)],1,(1,true),(1,true),(3,true)⟩,
  ⟨[(2,7),(3,5)],5,(0,false),(0,false),(3,true)⟩,
  ⟨[(2,7),(3,6)],4,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 0) (cShape 2 5) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ205
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 0) (cShape 2 6) :=
  ⟨[⟨[(2,2),(3,3)],none⟩
  ,⟨[(2,2),(3,6)],none⟩
  ,⟨[(2,2),(3,7)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,6),(3,7)],none⟩
  ,⟨[(2,6),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ206
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 0) (cShape 2 6) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 0) (cShape 2 6) 3 group := by
  let dat : List QCert := [
  ⟨[(2,3),(3,2)],0,(0,false),(0,false),(5,true)⟩,
  ⟨[(2,3),(3,6)],3,(0,false),(0,false),(5,true)⟩,
  ⟨[(2,3),(3,7)],2,(0,false),(0,false),(5,true)⟩,
  ⟨[(2,3),(3,8)],1,(0,false),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 0) (cShape 2 6) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,2)],1,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,3)],3,(1,true),(1,true),(5,true)⟩,
  ⟨[(2,6),(3,7)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,6),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 0) (cShape 2 6) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],2,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,3)],2,(1,true),(1,true),(5,true)⟩,
  ⟨[(2,7),(3,6)],4,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,8)],4,(1,true),(1,true),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 0) (cShape 2 6) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,3)],1,(1,true),(1,true),(5,true)⟩,
  ⟨[(2,8),(3,6)],5,(0,false),(0,false),(5,true)⟩,
  ⟨[(2,8),(3,7)],4,(0,false),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 0) (cShape 2 6) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ206
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 0) (cShape 2 7) :=
  ⟨[⟨[(2,2),(3,3)],none⟩
  ,⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,7)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,3),(3,5)],none⟩
  ,⟨[(2,3),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ207
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 0) (cShape 2 7) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 0) (cShape 2 7) 3 group := by
  let dat : List QCert := [
  ⟨[(2,3),(3,2)],0,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,3),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,3),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,3),(3,8)],2,(1,true),(1,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 0) (cShape 2 7) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,2)],1,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,3)],4,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,7)],4,(1,true),(1,true),(1,true)⟩,
  ⟨[(2,5),(3,8)],1,(1,true),(1,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 0) (cShape 2 7) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],2,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,3)],5,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,7),(3,5)],4,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,7),(3,8)],0,(1,true),(1,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 0) (cShape 2 7) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,3)],2,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,5)],1,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,7)],0,(0,false),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 0) (cShape 2 7) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ207
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 0) (cShape 2 8) :=
  ⟨[⟨[(2,1),(3,3)],none⟩
  ,⟨[(2,1),(3,5)],none⟩
  ,⟨[(2,1),(3,7)],none⟩
  ,⟨[(2,1),(3,8)],none⟩
  ,⟨[(2,3),(3,7)],none⟩
  ,⟨[(2,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ208
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 0) (cShape 2 8) 1 group := by
  let dat : List QCert := [
  ⟨[(2,1),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 0) (cShape 2 8) 3 group := by
  let dat : List QCert := [
  ⟨[(2,3),(3,1)],0,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,3),(3,5)],0,(1,true),(1,true),(6,true)⟩,
  ⟨[(2,3),(3,7)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,3),(3,8)],4,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 0) (cShape 2 8) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,1)],1,(0,false),(0,false),(6,true)⟩,
  ⟨[(2,5),(3,3)],0,(0,false),(0,false),(6,true)⟩,
  ⟨[(2,5),(3,7)],3,(0,false),(0,false),(6,true)⟩,
  ⟨[(2,5),(3,8)],2,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 0) (cShape 2 8) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,1)],2,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,3)],4,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,7),(3,5)],3,(1,true),(1,true),(6,true)⟩,
  ⟨[(2,7),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 0) (cShape 2 8) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,1)],3,(1,true),(1,true),(0,false)⟩,
  ⟨[(2,8),(3,3)],4,(1,true),(1,true),(6,true)⟩,
  ⟨[(2,8),(3,5)],2,(1,true),(1,true),(6,true)⟩,
  ⟨[(2,8),(3,7)],5,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 0) (cShape 2 8) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ208
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 1) (cShape 2 0) :=
  ⟨[⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,6)],none⟩
  ,⟨[(2,5),(3,6)],none⟩
  ,⟨[(2,5),(3,7)],none⟩
  ,⟨[(2,5),(3,8)],none⟩
  ,⟨[(2,6),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ210
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 1) (cShape 2 0) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,5)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],1,(0,false),(0,false),(4,true)⟩,
  ⟨[(2,2),(3,8)],0,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 1) (cShape 2 0) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,2)],0,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(3,7)],3,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(3,8)],4,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 1) (cShape 2 0) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,2)],1,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,5)],2,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,6),(3,8)],3,(1,true),(2,true),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 1) (cShape 2 0) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],1,(1,true),(2,true),(4,true)⟩,
  ⟨[(2,7),(3,5)],3,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,6)],5,(0,false),(0,false),(4,true)⟩,
  ⟨[(2,7),(3,8)],2,(1,true),(2,true),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 1) (cShape 2 0) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],0,(1,true),(2,true),(4,true)⟩,
  ⟨[(2,8),(3,5)],4,(0,false),(0,false),(4,true)⟩,
  ⟨[(2,8),(3,6)],3,(0,false),(0,false),(4,true)⟩,
  ⟨[(2,8),(3,7)],2,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 1) (cShape 2 0) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ210
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 1) (cShape 2 1) :=
  ⟨[⟨[(2,2),(3,4)],none⟩
  ,⟨[(2,2),(3,6)],none⟩
  ,⟨[(2,2),(3,7)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,4),(3,6)],none⟩
  ,⟨[(2,4),(3,7)],none⟩
  ,⟨[(2,4),(3,8)],none⟩
  ,⟨[(2,6),(3,7)],none⟩
  ,⟨[(2,6),(3,8)],none⟩
  ,⟨[(2,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ211
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 1) (cShape 2 1) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 1) (cShape 2 1) 4 group := by
  let dat : List QCert := [
  ⟨[(2,4),(3,2)],0,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,4),(3,6)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,8)],6,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 1) (cShape 2 1) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,2)],1,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,4)],4,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,7)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,6),(3,8)],8,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 1) (cShape 2 1) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],2,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,4)],5,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,6)],7,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,8)],9,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 1) (cShape 2 1) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,4)],6,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,6)],8,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,7)],9,(1,true),(2,true),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 1) (cShape 2 1) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ211
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 1) (cShape 2 2) :=
  ⟨[⟨[(2,2),(3,4)],none⟩
  ,⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,7)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,4),(3,5)],none⟩
  ,⟨[(2,4),(3,7)],none⟩
  ,⟨[(2,4),(3,8)],none⟩
  ,⟨[(2,5),(3,7)],none⟩
  ,⟨[(2,5),(3,8)],none⟩
  ,⟨[(2,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ212
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 1) (cShape 2 2) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 1) (cShape 2 2) 4 group := by
  let dat : List QCert := [
  ⟨[(2,4),(3,2)],0,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,4),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,8)],6,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 1) (cShape 2 2) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,2)],1,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,4)],4,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,7)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(3,8)],8,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 1) (cShape 2 2) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],2,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,4)],5,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,5)],7,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,8)],9,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 1) (cShape 2 2) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,4)],6,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,5)],8,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,7)],9,(1,true),(2,true),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 1) (cShape 2 2) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ212
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 1) (cShape 2 3) :=
  ⟨[⟨[(2,2),(3,4)],none⟩
  ,⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,6)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,4),(3,5)],none⟩
  ,⟨[(2,4),(3,6)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ213
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 1) (cShape 2 3) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 1) (cShape 2 3) 4 group := by
  let dat : List QCert := [
  ⟨[(2,4),(3,2)],0,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,4),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,6)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,8)],2,(1,true),(2,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 1) (cShape 2 3) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,2)],1,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,4)],4,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,6)],4,(1,true),(2,true),(1,true)⟩,
  ⟨[(2,5),(3,8)],1,(1,true),(2,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 1) (cShape 2 3) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,2)],2,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,4)],5,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,6),(3,5)],4,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,6),(3,8)],0,(1,true),(2,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 1) (cShape 2 3) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,4)],2,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,5)],1,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,6)],0,(0,false),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 1) (cShape 2 3) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ213
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 1) (cShape 2 4) :=
  ⟨[⟨[(2,1),(3,2)],none⟩
  ,⟨[(2,1),(3,5)],none⟩
  ,⟨[(2,1),(3,6)],none⟩
  ,⟨[(2,1),(3,8)],none⟩
  ,⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ214
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 1) (cShape 2 4) 1 group := by
  let dat : List QCert := [
  ⟨[(2,1),(3,2)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 1) (cShape 2 4) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,1)],0,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,2),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],1,(1,true),(2,true),(7,true)⟩,
  ⟨[(2,2),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 1) (cShape 2 4) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,1)],1,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,2)],4,(0,false),(0,false),(7,true)⟩,
  ⟨[(2,5),(3,6)],0,(1,true),(2,true),(7,true)⟩,
  ⟨[(2,5),(3,8)],5,(0,false),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 1) (cShape 2 4) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,1)],2,(0,false),(0,false),(7,true)⟩,
  ⟨[(2,6),(3,2)],1,(0,false),(0,false),(7,true)⟩,
  ⟨[(2,6),(3,5)],0,(0,false),(0,false),(7,true)⟩,
  ⟨[(2,6),(3,8)],3,(0,false),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 1) (cShape 2 4) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,1)],3,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,2)],5,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,5)],5,(1,true),(2,true),(7,true)⟩,
  ⟨[(2,8),(3,6)],3,(1,true),(2,true),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 1) (cShape 2 4) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ214
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 1) (cShape 2 5) :=
  ⟨[⟨[(2,1),(3,2)],none⟩
  ,⟨[(2,1),(3,5)],none⟩
  ,⟨[(2,1),(3,6)],none⟩
  ,⟨[(2,1),(3,7)],none⟩
  ,⟨[(2,5),(3,6)],none⟩
  ,⟨[(2,5),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ215
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 1) (cShape 2 5) 1 group := by
  let dat : List QCert := [
  ⟨[(2,1),(3,2)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,7)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 1) (cShape 2 5) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,1)],0,(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5)],3,(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6)],2,(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,7)],1,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 1) (cShape 2 5) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,1)],1,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,2)],3,(1,true),(2,true),(3,true)⟩,
  ⟨[(2,5),(3,6)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(3,7)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 1) (cShape 2 5) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,1)],2,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,2)],2,(1,true),(2,true),(3,true)⟩,
  ⟨[(2,6),(3,5)],4,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,7)],4,(1,true),(2,true),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 1) (cShape 2 5) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,1)],3,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,2)],1,(1,true),(2,true),(3,true)⟩,
  ⟨[(2,7),(3,5)],5,(0,false),(0,false),(3,true)⟩,
  ⟨[(2,7),(3,6)],4,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 1) (cShape 2 5) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ215
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 1) (cShape 2 6) :=
  ⟨[⟨[(2,2),(3,3)],none⟩
  ,⟨[(2,2),(3,6)],none⟩
  ,⟨[(2,2),(3,7)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,6),(3,7)],none⟩
  ,⟨[(2,6),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ216
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 1) (cShape 2 6) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 1) (cShape 2 6) 3 group := by
  let dat : List QCert := [
  ⟨[(2,3),(3,2)],0,(0,false),(0,false),(5,true)⟩,
  ⟨[(2,3),(3,6)],3,(0,false),(0,false),(5,true)⟩,
  ⟨[(2,3),(3,7)],2,(0,false),(0,false),(5,true)⟩,
  ⟨[(2,3),(3,8)],1,(0,false),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 1) (cShape 2 6) 6 group := by
  let dat : List QCert := [
  ⟨[(2,6),(3,2)],1,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,3)],3,(1,true),(2,true),(5,true)⟩,
  ⟨[(2,6),(3,7)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,6),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 1) (cShape 2 6) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],2,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,3)],2,(1,true),(2,true),(5,true)⟩,
  ⟨[(2,7),(3,6)],4,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,8)],4,(1,true),(2,true),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 1) (cShape 2 6) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,3)],1,(1,true),(2,true),(5,true)⟩,
  ⟨[(2,8),(3,6)],5,(0,false),(0,false),(5,true)⟩,
  ⟨[(2,8),(3,7)],4,(0,false),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 1) (cShape 2 6) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ216
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 1) (cShape 2 7) :=
  ⟨[⟨[(2,2),(3,3)],none⟩
  ,⟨[(2,2),(3,5)],none⟩
  ,⟨[(2,2),(3,7)],none⟩
  ,⟨[(2,2),(3,8)],none⟩
  ,⟨[(2,3),(3,5)],none⟩
  ,⟨[(2,3),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ217
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 1) (cShape 2 7) 2 group := by
  let dat : List QCert := [
  ⟨[(2,2),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 1) (cShape 2 7) 3 group := by
  let dat : List QCert := [
  ⟨[(2,3),(3,2)],0,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,3),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,3),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,3),(3,8)],2,(1,true),(2,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 1) (cShape 2 7) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,2)],1,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,3)],4,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,7)],4,(1,true),(2,true),(1,true)⟩,
  ⟨[(2,5),(3,8)],1,(1,true),(2,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 1) (cShape 2 7) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,2)],2,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,3)],5,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,7),(3,5)],4,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,7),(3,8)],0,(1,true),(2,true),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 1) (cShape 2 7) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,2)],3,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,3)],2,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,5)],1,(0,false),(0,false),(1,true)⟩,
  ⟨[(2,8),(3,7)],0,(0,false),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 1) (cShape 2 7) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ217
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 1) (cShape 2 8) :=
  ⟨[⟨[(2,1),(3,3)],none⟩
  ,⟨[(2,1),(3,5)],none⟩
  ,⟨[(2,1),(3,7)],none⟩
  ,⟨[(2,1),(3,8)],none⟩
  ,⟨[(2,3),(3,7)],none⟩
  ,⟨[(2,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ218
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 1) (cShape 2 8) 1 group := by
  let dat : List QCert := [
  ⟨[(2,1),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 1) (cShape 2 8) 3 group := by
  let dat : List QCert := [
  ⟨[(2,3),(3,1)],0,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,3),(3,5)],0,(1,true),(2,true),(6,true)⟩,
  ⟨[(2,3),(3,7)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(2,3),(3,8)],4,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 1) (cShape 2 8) 5 group := by
  let dat : List QCert := [
  ⟨[(2,5),(3,1)],1,(0,false),(0,false),(6,true)⟩,
  ⟨[(2,5),(3,3)],0,(0,false),(0,false),(6,true)⟩,
  ⟨[(2,5),(3,7)],3,(0,false),(0,false),(6,true)⟩,
  ⟨[(2,5),(3,8)],2,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 1) (cShape 2 8) 7 group := by
  let dat : List QCert := [
  ⟨[(2,7),(3,1)],2,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,3)],4,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,7),(3,5)],3,(1,true),(2,true),(6,true)⟩,
  ⟨[(2,7),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 1) (cShape 2 8) 8 group := by
  let dat : List QCert := [
  ⟨[(2,8),(3,1)],3,(1,true),(2,true),(0,false)⟩,
  ⟨[(2,8),(3,3)],4,(1,true),(2,true),(6,true)⟩,
  ⟨[(2,8),(3,5)],2,(1,true),(2,true),(6,true)⟩,
  ⟨[(2,8),(3,7)],5,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 1) (cShape 2 8) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ218
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 2) (cShape 2 0) :=
  ⟨[⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,6)],none⟩
  ,⟨[(1,5),(3,6)],none⟩
  ,⟨[(1,5),(3,7)],none⟩
  ,⟨[(1,5),(3,8)],none⟩
  ,⟨[(1,6),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ220
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 2) (cShape 2 0) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,5)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],1,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(3,8)],0,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 2) (cShape 2 0) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,7)],3,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,8)],4,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 2) (cShape 2 0) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,5)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,8)],3,(0,true),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 2) (cShape 2 0) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],1,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(3,5)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,6)],5,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,7),(3,8)],2,(0,true),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 2) (cShape 2 0) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],0,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,8),(3,5)],4,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(3,6)],3,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(3,7)],2,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 2) (cShape 2 0) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ220
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 2) (cShape 2 1) :=
  ⟨[⟨[(1,2),(3,4)],none⟩
  ,⟨[(1,2),(3,6)],none⟩
  ,⟨[(1,2),(3,7)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,4),(3,6)],none⟩
  ,⟨[(1,4),(3,7)],none⟩
  ,⟨[(1,4),(3,8)],none⟩
  ,⟨[(1,6),(3,7)],none⟩
  ,⟨[(1,6),(3,8)],none⟩
  ,⟨[(1,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ221
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 2) (cShape 2 1) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 2) (cShape 2 1) 4 group := by
  let dat : List QCert := [
  ⟨[(1,4),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,6)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,8)],6,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 2) (cShape 2 1) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,4)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,7)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,8)],8,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 2) (cShape 2 1) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,4)],5,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,6)],7,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,8)],9,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 2) (cShape 2 1) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,4)],6,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,6)],8,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,7)],9,(0,true),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 2) (cShape 2 1) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ221
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 2) (cShape 2 2) :=
  ⟨[⟨[(1,2),(3,4)],none⟩
  ,⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,7)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,4),(3,5)],none⟩
  ,⟨[(1,4),(3,7)],none⟩
  ,⟨[(1,4),(3,8)],none⟩
  ,⟨[(1,5),(3,7)],none⟩
  ,⟨[(1,5),(3,8)],none⟩
  ,⟨[(1,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ222
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 2) (cShape 2 2) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 2) (cShape 2 2) 4 group := by
  let dat : List QCert := [
  ⟨[(1,4),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,8)],6,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 2) (cShape 2 2) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,4)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,7)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,8)],8,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 2) (cShape 2 2) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,4)],5,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,5)],7,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,8)],9,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 2) (cShape 2 2) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,4)],6,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,5)],8,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,7)],9,(0,true),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 2) (cShape 2 2) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ222
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 2) (cShape 2 3) :=
  ⟨[⟨[(1,2),(3,4)],none⟩
  ,⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,6)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,4),(3,5)],none⟩
  ,⟨[(1,4),(3,6)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ223
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 2) (cShape 2 3) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 2) (cShape 2 3) 4 group := by
  let dat : List QCert := [
  ⟨[(1,4),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,6)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,8)],2,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 2) (cShape 2 3) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,4)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,6)],4,(0,true),(0,false),(1,true)⟩,
  ⟨[(1,5),(3,8)],1,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 2) (cShape 2 3) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,4)],5,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,6),(3,5)],4,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,6),(3,8)],0,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 2) (cShape 2 3) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,4)],2,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,5)],1,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,6)],0,(0,false),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 2) (cShape 2 3) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ223
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 2) (cShape 2 4) :=
  ⟨[⟨[(1,1),(3,2)],none⟩
  ,⟨[(1,1),(3,5)],none⟩
  ,⟨[(1,1),(3,6)],none⟩
  ,⟨[(1,1),(3,8)],none⟩
  ,⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ224
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 2) (cShape 2 4) 1 group := by
  let dat : List QCert := [
  ⟨[(1,1),(3,2)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 2) (cShape 2 4) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,1)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],1,(0,true),(0,false),(7,true)⟩,
  ⟨[(1,2),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 2) (cShape 2 4) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,1)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,2)],4,(0,false),(0,false),(7,true)⟩,
  ⟨[(1,5),(3,6)],0,(0,true),(0,false),(7,true)⟩,
  ⟨[(1,5),(3,8)],5,(0,false),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 2) (cShape 2 4) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,1)],2,(0,false),(0,false),(7,true)⟩,
  ⟨[(1,6),(3,2)],1,(0,false),(0,false),(7,true)⟩,
  ⟨[(1,6),(3,5)],0,(0,false),(0,false),(7,true)⟩,
  ⟨[(1,6),(3,8)],3,(0,false),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 2) (cShape 2 4) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,1)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,2)],5,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,5)],5,(0,true),(0,false),(7,true)⟩,
  ⟨[(1,8),(3,6)],3,(0,true),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 2) (cShape 2 4) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ224
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 2) (cShape 2 5) :=
  ⟨[⟨[(1,1),(3,2)],none⟩
  ,⟨[(1,1),(3,5)],none⟩
  ,⟨[(1,1),(3,6)],none⟩
  ,⟨[(1,1),(3,7)],none⟩
  ,⟨[(1,5),(3,6)],none⟩
  ,⟨[(1,5),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ225
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 2) (cShape 2 5) 1 group := by
  let dat : List QCert := [
  ⟨[(1,1),(3,2)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,7)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 2) (cShape 2 5) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,1)],0,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,5)],3,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,6)],2,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,7)],1,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 2) (cShape 2 5) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,1)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,2)],3,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,6)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,7)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 2) (cShape 2 5) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,1)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,2)],2,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,5)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,7)],4,(0,true),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 2) (cShape 2 5) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,1)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,2)],1,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(3,5)],5,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,7),(3,6)],4,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 2) (cShape 2 5) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ225
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 2) (cShape 2 6) :=
  ⟨[⟨[(1,2),(3,3)],none⟩
  ,⟨[(1,2),(3,6)],none⟩
  ,⟨[(1,2),(3,7)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,6),(3,7)],none⟩
  ,⟨[(1,6),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ226
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 2) (cShape 2 6) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 2) (cShape 2 6) 3 group := by
  let dat : List QCert := [
  ⟨[(1,3),(3,2)],0,(0,false),(0,false),(5,true)⟩,
  ⟨[(1,3),(3,6)],3,(0,false),(0,false),(5,true)⟩,
  ⟨[(1,3),(3,7)],2,(0,false),(0,false),(5,true)⟩,
  ⟨[(1,3),(3,8)],1,(0,false),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 2) (cShape 2 6) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,3)],3,(0,true),(0,false),(5,true)⟩,
  ⟨[(1,6),(3,7)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 2) (cShape 2 6) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,3)],2,(0,true),(0,false),(5,true)⟩,
  ⟨[(1,7),(3,6)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,8)],4,(0,true),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 2) (cShape 2 6) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,3)],1,(0,true),(0,false),(5,true)⟩,
  ⟨[(1,8),(3,6)],5,(0,false),(0,false),(5,true)⟩,
  ⟨[(1,8),(3,7)],4,(0,false),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 2) (cShape 2 6) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ226
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 2) (cShape 2 7) :=
  ⟨[⟨[(1,2),(3,3)],none⟩
  ,⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,7)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,3),(3,5)],none⟩
  ,⟨[(1,3),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ227
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 2) (cShape 2 7) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 2) (cShape 2 7) 3 group := by
  let dat : List QCert := [
  ⟨[(1,3),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,8)],2,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 2) (cShape 2 7) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,3)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,7)],4,(0,true),(0,false),(1,true)⟩,
  ⟨[(1,5),(3,8)],1,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 2) (cShape 2 7) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,3)],5,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,7),(3,5)],4,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,7),(3,8)],0,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 2) (cShape 2 7) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,3)],2,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,5)],1,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,7)],0,(0,false),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 2) (cShape 2 7) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ227
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 2) (cShape 2 8) :=
  ⟨[⟨[(1,1),(3,3)],none⟩
  ,⟨[(1,1),(3,5)],none⟩
  ,⟨[(1,1),(3,7)],none⟩
  ,⟨[(1,1),(3,8)],none⟩
  ,⟨[(1,3),(3,7)],none⟩
  ,⟨[(1,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ228
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 2) (cShape 2 8) 1 group := by
  let dat : List QCert := [
  ⟨[(1,1),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 2) (cShape 2 8) 3 group := by
  let dat : List QCert := [
  ⟨[(1,3),(3,1)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,5)],0,(0,true),(0,false),(6,true)⟩,
  ⟨[(1,3),(3,7)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,8)],4,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 2) (cShape 2 8) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,1)],1,(0,false),(0,false),(6,true)⟩,
  ⟨[(1,5),(3,3)],0,(0,false),(0,false),(6,true)⟩,
  ⟨[(1,5),(3,7)],3,(0,false),(0,false),(6,true)⟩,
  ⟨[(1,5),(3,8)],2,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 2) (cShape 2 8) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,1)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,3)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,5)],3,(0,true),(0,false),(6,true)⟩,
  ⟨[(1,7),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 2) (cShape 2 8) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,1)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,3)],4,(0,true),(0,false),(6,true)⟩,
  ⟨[(1,8),(3,5)],2,(0,true),(0,false),(6,true)⟩,
  ⟨[(1,8),(3,7)],5,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 2) (cShape 2 8) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ228
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 3) (cShape 2 0) :=
  ⟨[⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,6)],none⟩
  ,⟨[(1,5),(3,6)],none⟩
  ,⟨[(1,5),(3,7)],none⟩
  ,⟨[(1,5),(3,8)],none⟩
  ,⟨[(1,6),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ230
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 3) (cShape 2 0) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,5)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],1,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,2),(3,8)],0,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 3) (cShape 2 0) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,7)],3,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,8)],4,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 3) (cShape 2 0) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,5)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,8)],3,(0,true),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 3) (cShape 2 0) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],1,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,7),(3,5)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,6)],5,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,7),(3,8)],2,(0,true),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 3) (cShape 2 0) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],0,(0,true),(0,false),(4,true)⟩,
  ⟨[(1,8),(3,5)],4,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(3,6)],3,(0,false),(0,false),(4,true)⟩,
  ⟨[(1,8),(3,7)],2,(0,false),(0,false),(4,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 3) (cShape 2 0) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ230
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 3) (cShape 2 1) :=
  ⟨[⟨[(1,2),(3,4)],none⟩
  ,⟨[(1,2),(3,6)],none⟩
  ,⟨[(1,2),(3,7)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,4),(3,6)],none⟩
  ,⟨[(1,4),(3,7)],none⟩
  ,⟨[(1,4),(3,8)],none⟩
  ,⟨[(1,6),(3,7)],none⟩
  ,⟨[(1,6),(3,8)],none⟩
  ,⟨[(1,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ231
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 3) (cShape 2 1) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 3) (cShape 2 1) 4 group := by
  let dat : List QCert := [
  ⟨[(1,4),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,6)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,8)],6,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 3) (cShape 2 1) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,4)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,7)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,8)],8,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 3) (cShape 2 1) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,4)],5,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,6)],7,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,8)],9,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 3) (cShape 2 1) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,4)],6,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,6)],8,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,7)],9,(0,true),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 3) (cShape 2 1) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ231
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 3) (cShape 2 2) :=
  ⟨[⟨[(1,2),(3,4)],none⟩
  ,⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,7)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,4),(3,5)],none⟩
  ,⟨[(1,4),(3,7)],none⟩
  ,⟨[(1,4),(3,8)],none⟩
  ,⟨[(1,5),(3,7)],none⟩
  ,⟨[(1,5),(3,8)],none⟩
  ,⟨[(1,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ232
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 3) (cShape 2 2) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 3) (cShape 2 2) 4 group := by
  let dat : List QCert := [
  ⟨[(1,4),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,8)],6,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 3) (cShape 2 2) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,4)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,7)],7,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,8)],8,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 3) (cShape 2 2) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,4)],5,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,5)],7,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,8)],9,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 3) (cShape 2 2) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,4)],6,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,5)],8,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,7)],9,(0,true),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 3) (cShape 2 2) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ232
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 3) (cShape 2 3) :=
  ⟨[⟨[(1,2),(3,4)],none⟩
  ,⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,6)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,4),(3,5)],none⟩
  ,⟨[(1,4),(3,6)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ233
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 3) (cShape 2 3) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,4)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice4 : Slice (pShape 2 3) (cShape 2 3) 4 group := by
  let dat : List QCert := [
  ⟨[(1,4),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,6)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,8)],2,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 3) (cShape 2 3) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,4)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,6)],4,(0,true),(0,false),(1,true)⟩,
  ⟨[(1,5),(3,8)],1,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 3) (cShape 2 3) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,4)],5,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,6),(3,5)],4,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,6),(3,8)],0,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 3) (cShape 2 3) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,4)],2,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,5)],1,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,6)],0,(0,false),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 3) (cShape 2 3) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice4⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ233
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 3) (cShape 2 4) :=
  ⟨[⟨[(1,1),(3,2)],none⟩
  ,⟨[(1,1),(3,5)],none⟩
  ,⟨[(1,1),(3,6)],none⟩
  ,⟨[(1,1),(3,8)],none⟩
  ,⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ234
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 3) (cShape 2 4) 1 group := by
  let dat : List QCert := [
  ⟨[(1,1),(3,2)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 3) (cShape 2 4) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,1)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],1,(0,true),(0,false),(7,true)⟩,
  ⟨[(1,2),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 3) (cShape 2 4) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,1)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,2)],4,(0,false),(0,false),(7,true)⟩,
  ⟨[(1,5),(3,6)],0,(0,true),(0,false),(7,true)⟩,
  ⟨[(1,5),(3,8)],5,(0,false),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 3) (cShape 2 4) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,1)],2,(0,false),(0,false),(7,true)⟩,
  ⟨[(1,6),(3,2)],1,(0,false),(0,false),(7,true)⟩,
  ⟨[(1,6),(3,5)],0,(0,false),(0,false),(7,true)⟩,
  ⟨[(1,6),(3,8)],3,(0,false),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 3) (cShape 2 4) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,1)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,2)],5,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,5)],5,(0,true),(0,false),(7,true)⟩,
  ⟨[(1,8),(3,6)],3,(0,true),(0,false),(7,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 3) (cShape 2 4) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ234
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 3) (cShape 2 5) :=
  ⟨[⟨[(1,1),(3,2)],none⟩
  ,⟨[(1,1),(3,5)],none⟩
  ,⟨[(1,1),(3,6)],none⟩
  ,⟨[(1,1),(3,7)],none⟩
  ,⟨[(1,5),(3,6)],none⟩
  ,⟨[(1,5),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ235
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 3) (cShape 2 5) 1 group := by
  let dat : List QCert := [
  ⟨[(1,1),(3,2)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,6)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,7)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 3) (cShape 2 5) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,1)],0,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,5)],3,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,6)],2,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,7)],1,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 3) (cShape 2 5) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,1)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,2)],3,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,6)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,7)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 3) (cShape 2 5) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,1)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,2)],2,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,5)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,7)],4,(0,true),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 3) (cShape 2 5) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,1)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,2)],1,(0,true),(0,false),(3,true)⟩,
  ⟨[(1,7),(3,5)],5,(0,false),(0,false),(3,true)⟩,
  ⟨[(1,7),(3,6)],4,(0,false),(0,false),(3,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 3) (cShape 2 5) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨slice2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ235
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 3) (cShape 2 6) :=
  ⟨[⟨[(1,2),(3,3)],none⟩
  ,⟨[(1,2),(3,6)],none⟩
  ,⟨[(1,2),(3,7)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,6),(3,7)],none⟩
  ,⟨[(1,6),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ236
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 3) (cShape 2 6) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,6)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 3) (cShape 2 6) 3 group := by
  let dat : List QCert := [
  ⟨[(1,3),(3,2)],0,(0,false),(0,false),(5,true)⟩,
  ⟨[(1,3),(3,6)],3,(0,false),(0,false),(5,true)⟩,
  ⟨[(1,3),(3,7)],2,(0,false),(0,false),(5,true)⟩,
  ⟨[(1,3),(3,8)],1,(0,false),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice6 : Slice (pShape 2 3) (cShape 2 6) 6 group := by
  let dat : List QCert := [
  ⟨[(1,6),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,3)],3,(0,true),(0,false),(5,true)⟩,
  ⟨[(1,6),(3,7)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,6),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 3) (cShape 2 6) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,3)],2,(0,true),(0,false),(5,true)⟩,
  ⟨[(1,7),(3,6)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,8)],4,(0,true),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 3) (cShape 2 6) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,3)],1,(0,true),(0,false),(5,true)⟩,
  ⟨[(1,8),(3,6)],5,(0,false),(0,false),(5,true)⟩,
  ⟨[(1,8),(3,7)],4,(0,false),(0,false),(5,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 3) (cShape 2 6) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice6⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ236
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 3) (cShape 2 7) :=
  ⟨[⟨[(1,2),(3,3)],none⟩
  ,⟨[(1,2),(3,5)],none⟩
  ,⟨[(1,2),(3,7)],none⟩
  ,⟨[(1,2),(3,8)],none⟩
  ,⟨[(1,3),(3,5)],none⟩
  ,⟨[(1,3),(3,7)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ237
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice2 : Slice (pShape 2 3) (cShape 2 7) 2 group := by
  let dat : List QCert := [
  ⟨[(1,2),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,2),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 3) (cShape 2 7) 3 group := by
  let dat : List QCert := [
  ⟨[(1,3),(3,2)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,5)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,7)],5,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,8)],2,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 3) (cShape 2 7) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,2)],1,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,3)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,7)],4,(0,true),(0,false),(1,true)⟩,
  ⟨[(1,5),(3,8)],1,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 3) (cShape 2 7) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,2)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,3)],5,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,7),(3,5)],4,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,7),(3,8)],0,(0,true),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 3) (cShape 2 7) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,2)],3,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,3)],2,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,5)],1,(0,false),(0,false),(1,true)⟩,
  ⟨[(1,8),(3,7)],0,(0,false),(0,false),(1,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 3) (cShape 2 7) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice2⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ237
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def group : Group (pShape 2 3) (cShape 2 8) :=
  ⟨[⟨[(1,1),(3,3)],none⟩
  ,⟨[(1,1),(3,5)],none⟩
  ,⟨[(1,1),(3,7)],none⟩
  ,⟨[(1,1),(3,8)],none⟩
  ,⟨[(1,3),(3,7)],none⟩
  ,⟨[(1,7),(3,8)],none⟩], by decide +kernel⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ238
end

section
namespace H1Prefix.FourFiveNineLinked.H1FourFiveNineQ238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice1 : Slice (pShape 2 3) (cShape 2 8) 1 group := by
  let dat : List QCert := [
  ⟨[(1,1),(3,3)],0,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,5)],1,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,7)],2,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,8)],3,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice3 : Slice (pShape 2 3) (cShape 2 8) 3 group := by
  let dat : List QCert := [
  ⟨[(1,3),(3,1)],0,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,5)],0,(0,true),(0,false),(6,true)⟩,
  ⟨[(1,3),(3,7)],4,(0,false),(0,false),(0,false)⟩,
  ⟨[(1,3),(3,8)],4,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice5 : Slice (pShape 2 3) (cShape 2 8) 5 group := by
  let dat : List QCert := [
  ⟨[(1,5),(3,1)],1,(0,false),(0,false),(6,true)⟩,
  ⟨[(1,5),(3,3)],0,(0,false),(0,false),(6,true)⟩,
  ⟨[(1,5),(3,7)],3,(0,false),(0,false),(6,true)⟩,
  ⟨[(1,5),(3,8)],2,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice7 : Slice (pShape 2 3) (cShape 2 8) 7 group := by
  let dat : List QCert := [
  ⟨[(1,7),(3,1)],2,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,3)],4,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,7),(3,5)],3,(0,true),(0,false),(6,true)⟩,
  ⟨[(1,7),(3,8)],5,(0,false),(0,false),(0,false)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def slice8 : Slice (pShape 2 3) (cShape 2 8) 8 group := by
  let dat : List QCert := [
  ⟨[(1,8),(3,1)],3,(0,true),(0,false),(0,false)⟩,
  ⟨[(1,8),(3,3)],4,(0,true),(0,false),(6,true)⟩,
  ⟨[(1,8),(3,5)],2,(0,true),(0,false),(6,true)⟩,
  ⟨[(1,8),(3,7)],5,(0,false),(0,false),(6,true)⟩]
  exact ⟨dat, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slices : ∀ z : Fin 9, Nonempty (Slice (pShape 2 3) (cShape 2 8) z group) := by
  intro z
  fin_cases z
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice1⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice5⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨slice7⟩
  · exact ⟨slice8⟩
end H1Prefix.FourFiveNineLinked.H1FourFiveNineQ238
end

section
namespace H1Prefix.FourFiveNineLinked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover_groups (a : Fin 3) (k : Fin 4) (i : Fin 9) :
    ∃ g : Group (pShape a k) (cShape a i),
      ∀ z : Fin 9, Nonempty (Slice (pShape a k) (cShape a i) z g) := by
  fin_cases a
  · exact ⟨H1FourFiveNineQ000.group,H1FourFiveNineQ000.all_slices⟩
  · by_cases h : i=0
    · subst i
      exact ⟨H1FourFiveNineQ100.group,H1FourFiveNineQ100.all_slices⟩
    · have hh : cShape 1 i = cShape 1 1 := by simp [cShape,h]
      change ∃ g : Group (pShape 1 k) (cShape 1 i), ∀ z : Fin 9, Nonempty (Slice (pShape 1 k) (cShape 1 i) z g)
      rw [hh]
      exact ⟨H1FourFiveNineQ101.group,H1FourFiveNineQ101.all_slices⟩
  · fin_cases k <;> fin_cases i
    · exact ⟨H1FourFiveNineQ200.group,H1FourFiveNineQ200.all_slices⟩
    · exact ⟨H1FourFiveNineQ201.group,H1FourFiveNineQ201.all_slices⟩
    · exact ⟨H1FourFiveNineQ202.group,H1FourFiveNineQ202.all_slices⟩
    · exact ⟨H1FourFiveNineQ203.group,H1FourFiveNineQ203.all_slices⟩
    · exact ⟨H1FourFiveNineQ204.group,H1FourFiveNineQ204.all_slices⟩
    · exact ⟨H1FourFiveNineQ205.group,H1FourFiveNineQ205.all_slices⟩
    · exact ⟨H1FourFiveNineQ206.group,H1FourFiveNineQ206.all_slices⟩
    · exact ⟨H1FourFiveNineQ207.group,H1FourFiveNineQ207.all_slices⟩
    · exact ⟨H1FourFiveNineQ208.group,H1FourFiveNineQ208.all_slices⟩
    · exact ⟨H1FourFiveNineQ210.group,H1FourFiveNineQ210.all_slices⟩
    · exact ⟨H1FourFiveNineQ211.group,H1FourFiveNineQ211.all_slices⟩
    · exact ⟨H1FourFiveNineQ212.group,H1FourFiveNineQ212.all_slices⟩
    · exact ⟨H1FourFiveNineQ213.group,H1FourFiveNineQ213.all_slices⟩
    · exact ⟨H1FourFiveNineQ214.group,H1FourFiveNineQ214.all_slices⟩
    · exact ⟨H1FourFiveNineQ215.group,H1FourFiveNineQ215.all_slices⟩
    · exact ⟨H1FourFiveNineQ216.group,H1FourFiveNineQ216.all_slices⟩
    · exact ⟨H1FourFiveNineQ217.group,H1FourFiveNineQ217.all_slices⟩
    · exact ⟨H1FourFiveNineQ218.group,H1FourFiveNineQ218.all_slices⟩
    · exact ⟨H1FourFiveNineQ220.group,H1FourFiveNineQ220.all_slices⟩
    · exact ⟨H1FourFiveNineQ221.group,H1FourFiveNineQ221.all_slices⟩
    · exact ⟨H1FourFiveNineQ222.group,H1FourFiveNineQ222.all_slices⟩
    · exact ⟨H1FourFiveNineQ223.group,H1FourFiveNineQ223.all_slices⟩
    · exact ⟨H1FourFiveNineQ224.group,H1FourFiveNineQ224.all_slices⟩
    · exact ⟨H1FourFiveNineQ225.group,H1FourFiveNineQ225.all_slices⟩
    · exact ⟨H1FourFiveNineQ226.group,H1FourFiveNineQ226.all_slices⟩
    · exact ⟨H1FourFiveNineQ227.group,H1FourFiveNineQ227.all_slices⟩
    · exact ⟨H1FourFiveNineQ228.group,H1FourFiveNineQ228.all_slices⟩
    · exact ⟨H1FourFiveNineQ230.group,H1FourFiveNineQ230.all_slices⟩
    · exact ⟨H1FourFiveNineQ231.group,H1FourFiveNineQ231.all_slices⟩
    · exact ⟨H1FourFiveNineQ232.group,H1FourFiveNineQ232.all_slices⟩
    · exact ⟨H1FourFiveNineQ233.group,H1FourFiveNineQ233.all_slices⟩
    · exact ⟨H1FourFiveNineQ234.group,H1FourFiveNineQ234.all_slices⟩
    · exact ⟨H1FourFiveNineQ235.group,H1FourFiveNineQ235.all_slices⟩
    · exact ⟨H1FourFiveNineQ236.group,H1FourFiveNineQ236.all_slices⟩
    · exact ⟨H1FourFiveNineQ237.group,H1FourFiveNineQ237.all_slices⟩
    · exact ⟨H1FourFiveNineQ238.group,H1FourFiveNineQ238.all_slices⟩
end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked

private theorem turn0 (b : Fin 5) (i : Fin 4) :
    move (0,false) (b,false) (0,false) (S0 i)=S0 i := by
  change S0 (0+i)=S0 i; simp
private theorem turn2 (b : Fin 5) (i : Fin 9) :
    move (0,false) (b,false) (0,false) (S2 i)=S2 i := by
  change S2 (0+i)=S2 i; simp
private theorem turn1 (b j : Fin 5) :
    move (0,false) (b,false) (0,false) (S1 j)=S1 (b+j) := rfl
private theorem turn10 (b : Fin 5) :
    move (0,false) (b,false) (0,false) (S1 0)=S1 b := by rw [turn1,add_zero]

theorem optional_anchor (n : Chart→Chart) (hm : Function.Involutive n)
    (hn : ∀ x, n x≠x) (hno : NoPentChord n)
    (p : List WP) (c : List WC) (r : QRoot)
    (hP : ∀ w : WP, w∈wiresP n ↔ w∈p)
    (hC : ∀ w : WC, w∈wiresC n ↔ w∈c)
    (hQ : ∀ i j, n (S0 i)=S2 j ↔ (i,j)∈r.q)
    (hg : rootAnchorGood p c r=true) (hb : fullFixed p c r.q r.anchor∈existingFixed) :
    ∃ e : Chart ≃ Chart, (∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) ∧
      (∀ x, tag (e x)=tag x) ∧ BankRow (conjugate n e) := by
  cases ha : r.anchor with
  | none =>
    refine ⟨Equiv.refl _,fun x y => Iff.rfl,fun x => rfl,?_⟩
    have H := build_bank_row n hm hn hno p c r.q r.anchor hP hC hQ (by rw [ha];simp) hb
    change BankRow n
    exact H
  | some j =>
    have hg' : p=[] ∧ c=[] ∧ ∀ z∈r.q,z.2≠j := by
      have H := hg
      unfold rootAnchorGood at H
      rw [ha] at H
      exact of_decide_eq_true H
    have hj : tag (n (S2 j))=1 := by
      rcases tag_cases (n (S2 j)) with ht|ht|ht
      · obtain ⟨i,hi⟩ := (tag0_iff _).1 ht
        have H := hm (S2 j)
        rw [hi] at H
        exact (hg'.2.2 (i,j) ((hQ _ _).1 H) rfl).elim
      · exact ht
      · obtain ⟨v,hv⟩ := (tag2_iff _).1 ht
        have hne : j≠v := fun he => hn (S2 j) (hv.trans (congrArg S2 he.symm))
        rcases lt_or_gt_of_ne hne with he | he
        · have H := (hC (j,v)).1 ((wireC_mem n (j,v)).2 ⟨he,hv⟩)
          rw [hg'.2.1] at H; exact (List.not_mem_nil H).elim
        · have H := hm (S2 j)
          rw [hv] at H
          have H' := (hC (v,j)).1 ((wireC_mem n (v,j)).2 ⟨he,H⟩)
          rw [hg'.2.1] at H'; exact (List.not_mem_nil H').elim
    obtain ⟨b,hb'⟩ := (tag1_iff _).1 hj
    let e := move (0,false) (b,false) (0,false)
    let d := conjugate n e
    have heq (x y : Chart) : d x=y ↔ n (e x)=e y := by
      rw [←e.injective.eq_iff]
      change e (conjugate n e x)=e y ↔ _
      rw [conjugate_apply]
    have hP' (w : WP) : w∈wiresP d ↔ w∈p := by
      simp only [wireP_mem,heq,show e (S0 w.1)=S0 w.1 from turn0 _ _,show e (S1 w.2)=S1 (b+w.2) from turn1 _ _]
      have H := hP (w.1,b+w.2)
      simpa only [wireP_mem,hg'.1,List.not_mem_nil] using H
    have hC' (w : WC) : w∈wiresC d ↔ w∈c := by
      rw [wireC_mem,heq,show e (S2 w.1)=S2 w.1 from turn2 _ _,show e (S2 w.2)=S2 w.2 from turn2 _ _,←wireC_mem]
      exact hC w
    have hQ' (i : Fin 4) (j : Fin 9) : d (S0 i)=S2 j ↔ (i,j)∈r.q := by
      rw [heq,show e (S0 i)=S0 i from turn0 _ _,show e (S2 j)=S2 j from turn2 _ _]
      exact hQ i j
    have hAn (v : Fin 9) (hv : v∈r.anchor.toList) : d (S1 0)=S2 v := by
      have hv' : v=j := by simpa [ha] using hv
      subst v
      rw [heq,show e (S1 0)=S1 b from turn10 _,show e (S2 j)=S2 j from turn2 _ _]
      have H := hm (S2 j)
      rwa [hb'] at H
    exact ⟨e,move_pres _ _ _,move_tag _ _ _,
      build_bank_row d (conjugate_invol n e hm) (conjugate_ne n e hn)
        (noPent_conj n hno _ _ _) p c r.q r.anchor hP' hC' hQ' hAn hb⟩

theorem normalizeBank459 (m : Chart→Chart) (hm : Function.Involutive m)
    (hn : ∀ x, m x≠x) (hc : chordClass m) (a : Fin 3)
    (hp : pairCount m 0 1=a.val) (hch : pairCount m 2 2=2*a.val) :
    ∃ e : Chart ≃ Chart, (∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) ∧
      (∀ x, tag (e x)=tag x) ∧ BankRow (conjugate m e) := by
  have hPcnt : (wiresP m).card=a.val := (wiresP_card m).trans hp
  have hCcnt : (wiresC m).card=a.val := by
    have H := wiresC_card m hm hn
    omega
  obtain ⟨k,d,e,hP⟩ := orbitP m hm a hPcnt
  obtain ⟨i,f,hC⟩ := orbitC m hm a hCcnt hc
  let A := move d e f
  let n := conjugate m A
  have nhm := conjugate_invol m A hm
  have nhn := conjugate_ne m A hn
  have nhno := noPent_conj m (chord_no_pent m hc) d e f
  let p := pShape a k
  let c := cShape a i
  have P (w : WP) : w∈wiresP n ↔ w∈p := (pmove_wire m d e f w).trans (hP w)
  have C (w : WC) : w∈wiresC n ↔ w∈c := (cmove_wire m hm d e f w).trans (hC w)
  obtain ⟨z,hz⟩ := connect_bucket (no_freeSquare_nil a k) (qmath_complete n nhm nhno p c P C)
  obtain ⟨g,hg⟩ := cover_groups a k i
  obtain ⟨r⟩ := hg z
  obtain ⟨r,d',e',f',hgood,hbank,hP',hC',hQ'⟩ := root_from_slice r hz
  let B := move d' e' f'
  let N := conjugate n B
  obtain ⟨e'',heRing,heTag,heBank⟩ :=
    optional_anchor N (conjugate_invol n B nhm) (conjugate_ne n B nhn)
      (noPent_conj n nhno d' e' f') p c r
      (stable_p n p P d' e' f' hP')
      (stable_c n nhm c C (all_c_order a i) d' e' f' hC')
      (stable_q n nhm nhno p P r.q d' e' f' hQ')
      hgood hbank
  refine ⟨e''.trans (B.trans A), ?_, ?_, ?_⟩
  · intro x y
    exact (move_pres d e f _ _).trans ((move_pres d' e' f' _ _).trans (heRing x y))
  · intro x
    exact (move_tag d e f _).trans ((move_tag d' e' f' _).trans (heTag x))
  · have hEq : conjugate N e'' = conjugate m (e''.trans (B.trans A)) := by
      funext x; rfl
    exact hEq ▸ heBank

end H1Prefix.FourFiveNineLinked
end

section
namespace H1Prefix.FourFiveNineLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)

private theorem nine_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hle : F ≤ G) (hc : noSmallCyclicCut G)
    {u v : V} (p : F.Walk u u) (r : F.Walk v v) (hp : p.IsCycle) (hr : r.IsCycle)
    (hP : ∀ x, E x ∈ p.toSubgraph.verts ↔ tag x=0)
    (hR : ∀ x, E x ∈ r.toSubgraph.verts ↔ tag x=2) :
    4 ≤ (crossPorts m nineSide).card := by
  rw [crossPorts_eq_cut G E m nineSide hG]
  let T : Set V := {x | nineSide (tag (E.symm x)) = true}
  have A : (r.mapLe hle).toSubgraph.verts ⊆ T := by
    intro x hx
    have H := (hR (E.symm x)).1 (by simpa using hx)
    change nineSide (tag (E.symm x)) = true
    simp [nineSide,H]
  have B : (p.mapLe hle).toSubgraph.verts ⊆ Tᶜ := by
    intro x hx hx'
    have H := (hP (E.symm x)).1 (by simpa using hx)
    change nineSide (tag (E.symm x)) = true at hx'
    simp [nineSide,H] at hx'
  exact hc T ⟨v,r.mapLe hle,hr.mapLe hle,A⟩ ⟨u,p.mapLe hle,hp.mapLe hle,B⟩

theorem ambient459_even_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp4 : p.length=4) (hq5 : q.length=5) (hr9 : r.length=9)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (hSpans : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2)
    (hCyc : noSmallCyclicCut G)
    (mate : V → V) (hm : Function.Involutive mate)
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a=b)
    (hn : ∀ x, mate x ≠ x) (hsep : ∀ a, ¬ F.Adj a (mate a))
    (htri : G.CliqueFree 3) (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  obtain ⟨E,hP,hR,hEF⟩ := ordered459 p q r hp hq hr hp4 hq5 hr9 dpq dpr dqr hSpans hF
  have hQ (x : Chart) : E x∈q.toSubgraph.verts ↔ tag x=1 := by
    constructor
    · intro h
      rcases tag_cases x with t | t | t
      · exact (Set.disjoint_left.mp dpq ((hP x).2 t) h).elim
      · exact t
      · exact (Set.disjoint_left.mp dqr h ((hR x).2 t)).elim
    · intro ht
      have hs : E x∈p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) := by
        rw [hSpans]; trivial
      rcases hs with hs | hs | hs
      · have H := (hP x).1 hs; omega
      · exact hs
      · have H := (hR x).1 hs; omega
  let m (x : Chart) := E.symm (mate (E x))
  have em (x : Chart) : E (m x)=mate (E x) := E.apply_symm_apply _
  have hM : Function.Involutive m := fun x => E.injective (by rw [em,em,hm])
  have hN (x : Chart) : m x≠x := fun e => hn (E x) ((em x).symm.trans (congrArg E e))
  have hG (x y : Chart) : G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y := by
    rw [hdecomp,hEF,←em,E.injective.eq_iff]
  have hS (x : Chart) : ¬ ringAdj x (m x) := by rw [← hEF,em]; exact hsep _
  have hC := chord_classify G E m hN htri hG hS
  have hle : F≤G := fun x y h => (hdecomp x y).2 (Or.inl h)
  have hB := nine_bound G F E m hG hle hCyc p r hp hr hP hR
  have hCases := port_cases m hM (diag_pent m hC 0 (by decide)) (diag_pent m hC 1 (by decide)) hB
  obtain ⟨a,hd,hpc,_,_⟩ := hCases
  obtain ⟨e,hRing,hTag,hBank⟩ := normalizeBank459 m hM hN hC a hpc hd
  let E' := e.trans E
  let d := conjugate m e
  have G' (x y : Chart) : G.Adj (E' x) (E' y) ↔ ringAdj x y ∨ d x=y := by
    change G.Adj (E (e x)) (E (e y)) ↔ ringAdj x y ∨ conjugate m e x=y
    rw [hG,hRing,← conjugate_apply m e x,e.injective.eq_iff]
  have P' (x : Chart) : E' x∈p.toSubgraph.verts ↔ tag x=0 := by
    change E (e x)∈p.toSubgraph.verts ↔ _
    rw [hP,hTag]
  have Q' (x : Chart) : E' x∈q.toSubgraph.verts ↔ tag x=1 := by
    change E (e x)∈q.toSubgraph.verts ↔ _
    rw [hQ,hTag]
  exact rootTransport459 G F E' d (conjugate_invol m e hM) (conjugate_ne m e hN)
    G' hle hCyc p q hp hq P' Q' hBank hcub

end H1Prefix.FourFiveNineLinked
end
open SimpleGraph Finset

-- Credit: @sovrana
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro V _ _ G F _ mate rs hCycle hd hu hF hm hn hs hG htri hc hcut hN hLen
  obtain ⟨p,t,rfl,hp,hLen⟩ := List.map_eq_cons_iff.mp hLen
  obtain ⟨q,t,rfl,hq,hLen⟩ := List.map_eq_cons_iff.mp hLen
  obtain ⟨r,t,rfl,hr,hLen⟩ := List.map_eq_cons_iff.mp hLen
  have ht : t=[] := List.map_eq_nil_iff.mp hLen
  subst t
  have hp' := hCycle p (by simp)
  have hq' := hCycle q (by simp)
  have hr' := hCycle r (by simp)
  have hd' := List.pairwise_cons.mp hd
  have hdpq := hd'.1 q (by simp)
  have hdpr := hd'.1 r (by simp)
  have hdqr := (List.pairwise_cons.mp hd'.2).1 r (by simp)
  have hU : p.2.toSubgraph.verts ∪ (q.2.toSubgraph.verts ∪ r.2.toSubgraph.verts) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro v
    obtain ⟨s,hs,hv⟩ := hu v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  have hSafe : H1Prefix.FourSevenSeven.noSmallCyclicCut G := by
    intro S a b
    classical
    have hEq : (↑(H1Prefix.FourSevenSeven.supportCut G S) : Set (Sym2 V)) =
        {e | ∃ x y, e=s(x,y) ∧ x∈S ∧ y∉S ∧ G.Adj x y} := by
      ext e
      change e∈H1Prefix.FourSevenSeven.supportCut G S ↔ _
      rw [H1Prefix.FourSevenSeven.supportCut,Finset.mem_filter]
      constructor
      · rintro ⟨he,x,y,rfl,hx,hy⟩
        exact ⟨x,y,rfl,hx,hy,SimpleGraph.mem_edgeFinset.mp he⟩
      · rintro ⟨x,y,rfl,hx,hy,he⟩
        exact ⟨SimpleGraph.mem_edgeFinset.mpr he,x,y,rfl,hx,hy⟩
    rw [← Set.ncard_coe_finset,hEq]
    exact hcut S a b
  obtain ⟨X,Y,hX,hY,hXE,hYE,hUnion⟩ :=
    H1Prefix.FourFiveNineLinked.ambient459_even_pair G F p.2 q.2 r.2 hp' hq' hr'
      hp hq hr hdpq hdpr hdqr hU hF hSafe mate hm hG hn hs htri hc
  exact (hN ⟨X,Y,hX,hY,hUnion,hXE,hYE⟩).elim
