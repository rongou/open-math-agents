import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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

namespace H1Prefix.FiveSixSevenLinked
open SimpleGraph H1Prefix.CycleIndex H1Prefix.Seals

abbrev Chart := Fin 5 ⊕ (Fin 6 ⊕ Fin 7)
abbrev S0 (i : Fin 5) : Chart := .inl i
abbrev S1 (i : Fin 6) : Chart := .inr (.inl i)
abbrev S2 (i : Fin 7) : Chart := .inr (.inr i)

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
  (Equiv.sumCongr (Equiv.refl (Fin 5)) finSumFinEquiv).trans finSumFinEquiv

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

theorem ordered567 {V : Type*} [Finite V] {F : SimpleGraph V} {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp5 : p.length=5) (hq6 : q.length=6) (hr7 : r.length=7)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (hspan : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2) :
    ∃ E : Chart ≃ V,
      (∀ x, E x ∈ p.toSubgraph.verts ↔ tag x = 0) ∧
      (∀ x, E x ∈ r.toSubgraph.verts ↔ tag x = 2) ∧
      ∀ x y, F.Adj (E x) (E y) ↔ ringAdj x y := by
  obtain ⟨a,ar,aa⟩ := orderedCycle p hp hp5 (by decide)
  obtain ⟨b,br,ba⟩ := orderedCycle q hq hq6 (by decide)
  obtain ⟨c,cr,ca⟩ := orderedCycle r hr hr7 (by decide)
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
  have M0 (i : Fin 5) : E (S0 i) ∈ p.toSubgraph.verts := by rw [← ar]; exact ⟨i,rfl⟩
  have M1 (i : Fin 6) : E (S1 i) ∈ q.toSubgraph.verts := by rw [← br]; exact ⟨i,rfl⟩
  have M2 (i : Fin 7) : E (S2 i) ∈ r.toSubgraph.verts := by rw [← cr]; exact ⟨i,rfl⟩
  have subEq {z : V} (s : F.Walk z z) (hs : s.IsCycle) (t : V)
      (ht : t ∈ s.toSubgraph.verts) : s.toSubgraph.neighborSet t = F.neighborSet t := by
    have hsub : s.toSubgraph.neighborSet t ⊆ F.neighborSet t := fun _ h => h.adj_sub
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [hF,hs.ncard_neighborSet_toSubgraph_eq_two (s.mem_verts_toSubgraph.mp ht)]
  have A0 (i : Fin 5) (j : Chart) :
      F.Adj (E (S0 i)) (E j) ↔ p.toSubgraph.Adj (E (S0 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ p.toSubgraph.neighborSet _
    rw [subEq p hp _ (M0 i)]
  have A1 (i : Fin 6) (j : Chart) :
      F.Adj (E (S1 i)) (E j) ↔ q.toSubgraph.Adj (E (S1 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ q.toSubgraph.neighborSet _
    rw [subEq q hq _ (M1 i)]
  have A2 (i : Fin 7) (j : Chart) :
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

end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSevenLinked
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

theorem tagPart_card : (tagPart 0).card = 5 ∧ (tagPart 1).card = 6 ∧ (tagPart 2).card = 7 := by decide +kernel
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

def sevenSide (i : Nat) : Bool := decide (i = 2)
theorem cross_seven (m : Chart → Chart) :
    (crossPorts m sevenSide).card = pairCount m 2 0 + pairCount m 2 1 := by
  let A := pairPart m 2 0
  let B := pairPart m 2 1
  have hAB : Disjoint A B := pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))
  have hE : crossPorts m sevenSide = A ∪ B := by
    ext v
    have ht := tag_cases (m v)
    simp only [crossPorts,sevenSide,Finset.mem_filter,Finset.mem_univ,true_and,
      decide_eq_true_eq,decide_eq_false_iff_not, A,B,pairPart,tagPart,Finset.mem_union]
    omega
  rw [hE,Finset.card_union_of_disjoint hAB]
  rfl

def sixSide (i : Nat) : Bool := decide (i = 1)
theorem cross_six (m : Chart → Chart) :
    (crossPorts m sixSide).card = pairCount m 1 0 + pairCount m 1 2 := by
  let A := pairPart m 1 0
  let B := pairPart m 1 2
  have hAB : Disjoint A B := pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))
  have hE : crossPorts m sixSide = A ∪ B := by
    ext v
    have ht := tag_cases (m v)
    simp only [crossPorts,sixSide,Finset.mem_filter,Finset.mem_univ,true_and,
      decide_eq_true_eq,decide_eq_false_iff_not, A,B,pairPart,tagPart,Finset.mem_union]
    omega
  rw [hE,Finset.card_union_of_disjoint hAB]
  rfl

private def commonBit (x y : Chart) : Bool :=
  (List.finRange 18).any fun i => decide (ringAdj x (number.symm i) ∧ ringAdj y (number.symm i))
def chord6 (x y : Chart) : Prop := ∃ i : Fin 6, x=S1 i ∧ y=S1 (i+3)
def chord7 (x y : Chart) : Prop := ∃ i : Fin 7,
  (x=S2 i ∧ y=S2 (i+3)) ∨ (y=S2 i ∧ x=S2 (i+3))
instance (x y : Chart) : Decidable (chord6 x y) := by unfold chord6; infer_instance
instance (x y : Chart) : Decidable (chord7 x y) := by unfold chord7; infer_instance
private theorem chord_bits :
    ∀ x y : Chart, tag x=tag y → x≠y → ¬ ringAdj x y →
      commonBit x y=true ∨ chord6 x y ∨ chord7 x y := by decide +kernel

def chordClass (m : Chart → Chart) : Prop :=
  ∀ x, tag x=tag (m x) → chord6 x (m x) ∨ chord7 x (m x)
theorem chord_classify {V : Type*} (G : SimpleGraph V) (E : Chart ≃ V)
    (m : Chart → Chart) (hn : ∀ x, m x ≠ x) (htri : G.CliqueFree 3)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hSep : ∀ x, ¬ ringAdj x (m x)) : chordClass m := by
  intro x ht
  rcases chord_bits x (m x) ht (Ne.symm (hn x)) (hSep x) with h | h
  · obtain ⟨i,_,H⟩ := List.any_eq_true.mp h
    obtain ⟨hz,hz'⟩ := of_decide_eq_true H
    have a := (hG x (m x)).2 (Or.inr rfl)
    have b := (hG x (number.symm i)).2 (Or.inl hz)
    have c := (hG (m x) (number.symm i)).2 (Or.inl hz')
    exact ((G.isIndepSet_neighborSet_of_triangleFree htri (E (number.symm i))) b.symm c.symm a.ne a).elim
  · exact h

theorem no_pent (m : Chart → Chart) (hc : chordClass m) :
    ∀ x, tag x=0 → tag (m x)≠0 := by
  intro x h₀ h₁
  rcases hc x (h₀.trans h₁.symm) with ⟨i,hi,_⟩ | ⟨i,⟨hi,_⟩|⟨_,hi⟩⟩ <;>
    rw [hi] at h₀ <;> cases h₀

theorem diag_pent (m : Chart → Chart) (hc : chordClass m) : pairCount m 0 0 = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h : tag x=0 ∧ tag (m x)=0 := by simpa [pairPart,tagPart] using hx
  exact no_pent m hc x h.1 h.2

private theorem diag_even (m : Chart→Chart) (hm : Function.Involutive m) (hn : ∀ x, m x≠x) (i : Nat) :
    ∃ k : Nat, pairCount m i i=2*k := by
  let L := (pairPart m i i).filter fun x => label x < label (m x)
  let R := (pairPart m i i).filter fun x => label (m x) < label x
  have hEq : L.card=R.card := by
    apply Finset.card_bij (fun x _ => m x)
    · intro x hx
      simp only [L,pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and] at hx
      simpa [R,pairPart,tagPart,hm x] using And.intro (And.intro hx.1.2 hx.1.1) hx.2
    · intro x hx y hy h
      exact hm.injective h
    · intro x hx
      refine ⟨m x,?_,hm x⟩
      simp only [R,pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and] at hx
      simpa [L,pairPart,tagPart,hm x] using And.intro (And.intro hx.1.2 hx.1.1) hx.2
  have disj : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have un : L∪R=pairPart m i i := by
    ext x
    simp only [L,R,Finset.mem_union,Finset.mem_filter]
    have hne : label x≠label (m x) := fun e => hn x (label_inj e).symm
    exact ⟨fun h => h.elim And.left And.left, fun h => (lt_or_gt_of_ne hne).imp (And.intro h) (And.intro h)⟩
  refine ⟨L.card,?_⟩
  rw [pairCount,←un,Finset.card_union_of_disjoint disj,←hEq]
  omega

theorem port_cases (m : Chart → Chart) (hm : Function.Involutive m)
    (hn : ∀ x, m x≠x) (h0 : pairCount m 0 0 = 0) (h6 : 4≤(crossPorts m sixSide).card)
    (h7 : 4 ≤ (crossPorts m sevenSide).card) :
    ∃ a b : Fin 2, pairCount m 1 1 = 2*a.val ∧ pairCount m 2 2 = 2*b.val ∧
      pairCount m 0 1 + a.val = 2+b.val ∧ pairCount m 0 2 + b.val = 3+a.val := by
  have a := pairCount_row m 0
  have b := pairCount_row m 1
  have c := pairCount_row m 2
  rw [tagPart_card.1] at a
  rw [tagPart_card.2.1,pairCount_symm m hm 1 0] at b
  rw [tagPart_card.2.2,pairCount_symm m hm 2 0,pairCount_symm m hm 2 1] at c
  rw [cross_six,pairCount_symm m hm 1 0] at h6
  rw [cross_seven,pairCount_symm m hm 2 0,pairCount_symm m hm 2 1] at h7
  obtain ⟨k,hk⟩ := diag_even m hm hn 1
  obtain ⟨l,hl⟩ := diag_even m hm hn 2
  have hx : k < 2 := by omega
  have hy : l < 2 := by omega
  refine ⟨⟨k,hx⟩, ⟨l,hy⟩,?_⟩
  dsimp
  omega
end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSevenLinked
open Finset

def D {n : Nat} [NeZero n] (a : Fin n) (rev : Bool) : Fin n ≃ Fin n where
  toFun x := if rev then a-x else a+x
  invFun x := if rev then a-x else x-a
  left_inv x := by cases rev <;> simp
  right_inv x := by cases rev <;> simp
def move (a : Fin 5 × Bool) (b : Fin 6 × Bool) (c : Fin 7 × Bool) : Chart ≃ Chart :=
  Equiv.sumCongr (D a.1 a.2) (Equiv.sumCongr (D b.1 b.2) (D c.1 c.2))
private theorem D4_pres :
    ∀ (a : Fin 5) (r : Bool) (x y : Fin 5),
      (D a r y = D a r x+1 ∨ D a r x = D a r y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
private theorem D5_pres :
    ∀ (a : Fin 6) (r : Bool) (x y : Fin 6),
      (D a r y = D a r x+1 ∨ D a r x = D a r y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
private theorem D9_pres :
    ∀ (a : Fin 7) (r : Bool) (x y : Fin 7),
      (D a r y = D a r x+1 ∨ D a r x = D a r y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
theorem move_pres (a : Fin 5 × Bool) (b : Fin 6 × Bool) (c : Fin 7 × Bool) (x y : Chart) :
    ringAdj (move a b c x) (move a b c y) ↔ ringAdj x y := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y)
  all_goals first | exact D4_pres _ _ _ _ | exact D5_pres _ _ _ _ | exact D9_pres _ _ _ _ | rfl
theorem move_tag (a : Fin 5 × Bool) (b : Fin 6 × Bool) (c : Fin 7 × Bool) (x : Chart) :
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
theorem tag0_iff : ∀ x : Chart, tag x = 0 ↔ ∃ i : Fin 5, x=S0 i := by decide +kernel
theorem tag1_iff : ∀ x : Chart, tag x = 1 ↔ ∃ i : Fin 6, x=S1 i := by decide +kernel
theorem tag2_iff : ∀ x : Chart, tag x = 2 ↔ ∃ i : Fin 7, x=S2 i := by decide +kernel

theorem conjugate_compat (m : Chart → Chart) (e e' : Chart ≃ Chart) (x : Chart) :
    conjugate (conjugate m e) e' x = conjugate m (e'.trans e) x := rfl
end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSevenLinked
open Finset
abbrev D5 := Fin 5 × Bool
abbrev D6 := Fin 6 × Bool
abbrev D7 := Fin 7 × Bool

def freeQ (a : Fin 2) : List (Fin 6) :=
  if a=0 then List.finRange 6 else [1,2,4,5]
def freeO (b : Fin 2) : List (Fin 7) :=
  if b=0 then List.finRange 7 else [1,2,4,5,6]
theorem freeQ_spec : ∀ (a : Fin 2) (x : Fin 6), x∈freeQ a ↔ ¬(a=1 ∧ (x=0 ∨ x=3)) := by decide +kernel
theorem freeO_spec : ∀ (a : Fin 2) (x : Fin 7), x∈freeO a ↔ ¬(a=1 ∧ (x=0 ∨ x=3)) := by decide +kernel
theorem freeQ_nodup : ∀ a, (freeQ a).Nodup := by decide +kernel
theorem freeO_nodup : ∀ a, (freeO a).Nodup := by decide +kernel

def ChordProfile (m : Chart→Chart) (a b : Fin 2) : Prop :=
  ((a=1 → m (S1 0)=S1 3) ∧ (∀ i : Fin 6, tag (m (S1 i))=1 ↔ i∉freeQ a)) ∧
  ((b=1 → m (S2 0)=S2 3) ∧ (∀ i : Fin 7, tag (m (S2 i))=2 ↔ i∉freeO b))

def stable6 (a : Fin 2) (d : D6) : Prop :=
  a=0 ∨ (D d.1 d.2 0=0 ∧ D d.1 d.2 3=3) ∨ (D d.1 d.2 0=3 ∧ D d.1 d.2 3=0)
def stable7 (a : Fin 2) (d : D7) : Prop :=
  a=0 ∨ (D d.1 d.2 0=0 ∧ D d.1 d.2 3=3) ∨ (D d.1 d.2 0=3 ∧ D d.1 d.2 3=0)
instance (a d) : Decidable (stable6 a d) := by unfold stable6; infer_instance
instance (a d) : Decidable (stable7 a d) := by unfold stable7; infer_instance
private theorem stabFree6 :
    ∀ a d, stable6 a d → ∀ x, D d.1 d.2 x ∈ freeQ a ↔ x ∈ freeQ a := by decide +kernel
private theorem stabFree7 :
    ∀ a d, stable7 a d → ∀ x, D d.1 d.2 x ∈ freeO a ↔ x ∈ freeO a := by decide +kernel

theorem moveChord (m : Chart→Chart) (hm : Function.Involutive m) (a b : Fin 2) (h : ChordProfile m a b)
    (d : D5) (e : D6) (f : D7) (he : stable6 a e) (hf : stable7 b f) :
    ChordProfile (conjugate m (move d e f)) a b := by
  let R := move d e f
  have R6 (i : Fin 6) : R (S1 i) = S1 (D e.1 e.2 i) := rfl
  have R7 (i : Fin 7) : R (S2 i) = S2 (D f.1 f.2 i) := rfl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro ha
    apply R.injective
    rw [conjugate_apply,R6,R6]
    rcases he with h0|⟨h0,h3⟩|⟨h0,h3⟩
    · exact ((by decide : (0 : Fin 2)≠1) (h0.symm.trans ha)).elim
    · rw [h0,h3,h.1.1 ha]
    · have hh := hm (S1 0)
      rw [h.1.1 ha] at hh
      rw [h0,h3,hh]
  · intro i
    rw [← move_tag d e f (conjugate m R (S1 i))]
    change (tag (R (conjugate m R (S1 i)))=1 ↔ i∉freeQ a)
    rw [conjugate_apply,R6,h.1.2,stabFree6 a e he]
  · intro hb
    apply R.injective
    rw [conjugate_apply,R7,R7]
    rcases hf with h0|⟨h0,h3⟩|⟨h0,h3⟩
    · exact ((by decide : (0 : Fin 2)≠1) (h0.symm.trans hb)).elim
    · rw [h0,h3,h.2.1 hb]
    · have hh := hm (S2 0)
      rw [h.2.1 hb] at hh
      rw [h0,h3,hh]
  · intro i
    rw [← move_tag d e f (conjugate m R (S2 i))]
    change (tag (R (conjugate m R (S2 i)))=2 ↔ i∉freeO b)
    rw [conjugate_apply,R7,h.2.2,stabFree7 b f hf]

private theorem unique_pair (m : Chart→Chart) (hm : Function.Involutive m) (t : Nat)
    (h : pairCount m t t=2) {x y : Chart} (hx : tag x=t) (hy : tag y=t)
    (he : m x=y) (hne : x≠y) :
    pairPart m t t = {x,y} := by
  have hxy : ({x,y} : Finset Chart) ⊆ pairPart m t t := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · simp [pairPart,tagPart,hx,he,hy]
    · have H := hm x
      rw [he] at H
      simp [pairPart,tagPart,hx,H,hy]
  exact (Finset.eq_of_subset_of_card_le hxy (by change pairCount m t t ≤ _; rw [h]; simp [hne])).symm

private theorem shiftQ (u : Fin 6) (i : Fin 6) :
    u+i=u ∨ u+i=u+3 ↔ i=0 ∨ i=3 := by revert u i; decide +kernel
private theorem shiftO (u : Fin 7) (i : Fin 7) :
    u+i=u ∨ u+i=u+3 ↔ i=0 ∨ i=3 := by revert u i; decide +kernel

theorem normalizeChord (m : Chart→Chart) (hm : Function.Involutive m) (hn : ∀ x, m x≠x)
    (hc : chordClass m) (a b : Fin 2)
    (ha : pairCount m 1 1=2*a.val) (hb : pairCount m 2 2=2*b.val) :
    ∃ u : Fin 6, ∃ v : Fin 7, ChordProfile (conjugate m (move (0,false) (u,false) (v,false))) a b := by
  have pA : ∃ u : Fin 6, (a=1 → m (S1 u)=S1 (u+3)) ∧
      (∀ i : Fin 6, tag (m (S1 (u+i)))=1 ↔ i∉freeQ a) := by
    fin_cases a
    · refine ⟨0,by intro h; exact ((by decide : (0 : Fin 2)≠1) h).elim,fun i => iff_of_false ?_ (by simp [freeQ])⟩
      intro h
      have e : S1 (0+i) ∈ pairPart m 1 1 := by simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨rfl,h⟩
      have h' : 0 < pairCount m 1 1 := Finset.card_pos.mpr ⟨_,e⟩
      rw [ha] at h'
      contradiction
    · have hcard : pairCount m 1 1=2 := ha
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (pairPart m 1 1).card by change 0 < pairCount m 1 1; omega)
      have htag : tag x=1 ∧ tag (m x)=1 := by simpa [pairPart,tagPart] using hx
      rcases hc x (htag.1.trans htag.2.symm) with ⟨u,rfl,hu⟩|⟨i,⟨h,_⟩|⟨_,h⟩⟩
      · have H := unique_pair m hm 1 hcard rfl rfl hu (fun h => hn _ (hu.trans h.symm))
        refine ⟨u,fun _ => hu,fun i => ?_⟩
        have hMem : tag (m (S1 (u+i)))=1 ↔ S1 (u+i)∈pairPart m 1 1 := by simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
        rw [hMem,H,freeQ_spec]
        simp only [Finset.mem_insert,Finset.mem_singleton,Sum.inr.injEq,Sum.inl.injEq]
        rw [shiftQ]
        simp; tauto
      · rw [h] at htag
        exact (by decide : (2 : Nat)≠1) htag.1 |>.elim
      · rw [h] at htag
        exact (by decide : (2 : Nat)≠1) htag.1 |>.elim
  have pB : ∃ u : Fin 7, (b=1 → m (S2 u)=S2 (u+3)) ∧
      (∀ i : Fin 7, tag (m (S2 (u+i)))=2 ↔ i∉freeO b) := by
    fin_cases b
    · refine ⟨0,by intro h; exact ((by decide : (0 : Fin 2)≠1) h).elim,fun i => iff_of_false ?_ (by simp [freeO])⟩
      intro h
      have e : S2 (0+i) ∈ pairPart m 2 2 := by simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨rfl,h⟩
      have h' : 0 < pairCount m 2 2 := Finset.card_pos.mpr ⟨_,e⟩
      rw [hb] at h'
      contradiction
    · have hcard : pairCount m 2 2=2 := hb
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (pairPart m 2 2).card by change 0 < pairCount m 2 2; omega)
      have htag : tag x=2 ∧ tag (m x)=2 := by simpa [pairPart,tagPart] using hx
      have H : ∃ u : Fin 7, m (S2 u)=S2 (u+3) := by
        rcases hc x (htag.1.trans htag.2.symm) with ⟨i,e,_⟩|⟨i,⟨rfl,h⟩|⟨h,e⟩⟩
        · rw [e] at htag
          exact (by decide : (1 : Nat)≠2) htag.1 |>.elim
        · exact ⟨i,h⟩
        · subst x
          have H := hm (S2 (i+3))
          rw [h] at H
          exact ⟨i,H⟩
      obtain ⟨u,hu⟩ := H
      have H := unique_pair m hm 2 hcard rfl rfl hu (fun h => hn _ (hu.trans h.symm))
      refine ⟨u,fun _ => hu,fun i => ?_⟩
      have hMem : tag (m (S2 (u+i)))=2 ↔ S2 (u+i)∈pairPart m 2 2 := by simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
      rw [hMem,H,freeO_spec]
      simp only [Finset.mem_insert,Finset.mem_singleton,Sum.inr.injEq]
      rw [shiftO]
      simp; tauto
  obtain ⟨u,hu,hU⟩ := pA
  obtain ⟨v,hv,hV⟩ := pB
  let R := move (0,false) (u,false) (v,false)
  refine ⟨u,v,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    apply R.injective
    rw [conjugate_apply]
    change m (S1 (u+0))=S1 (u+3)
    simpa using hu h
  · intro i
    rw [← move_tag (0,false) (u,false) (v,false) (conjugate m R (S1 i))]
    change tag (R (conjugate m R (S1 i)))=1 ↔ _
    rw [conjugate_apply]
    exact hU i
  · intro h
    apply R.injective
    rw [conjugate_apply]
    change m (S2 (v+0))=S2 (v+3)
    simpa using hv h
  · intro i
    rw [← move_tag (0,false) (u,false) (v,false) (conjugate m R (S2 i))]
    change tag (R (conjugate m R (S2 i)))=2 ↔ _
    rw [conjugate_apply]
    exact hV i
end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSeven
open H1Prefix.Seals
def rings : List (Edge Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 5), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (17, 11)]
def verts := List.range 18
def allowed (u v : Nat) : Bool := decide (u < 11) != decide (v < 11)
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
end H1Prefix.FiveSixSeven
end

section
namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
abbrev allowed := H1Prefix.FiveSixSeven.allowed
abbrev verts := H1Prefix.FiveSixSeven.verts
def mate567 (m : Chart → Chart) (v : Nat) : Nat :=
  if v < 18 then label (m (decode v)) else
    if v % 2 = 0 then v+1 else v-1

theorem mate567_code (m : Chart → Chart) (x : Chart) :
    mate567 m (label x) = label (m x) := by
  simp [mate567,show label x < 18 from (number x).isLt]

theorem mate567_props (m : Chart → Chart)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x) :
    Function.Involutive (mate567 m) ∧ (∀ v, mate567 m v ≠ v) ∧
      ∀ v ∈ verts, mate567 m v ∈ verts := by
  have hdr (v : Nat) (hv : v < 18) : ∃ x, label x = v := ⟨decode v,label_decode hv⟩
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases hv : v < 18
    · obtain ⟨x,rfl⟩ := hdr v hv
      rw [mate567_code,mate567_code,hm x]
    · by_cases he : v%2=0
      · have h' : ¬ v+1 < 18 := by omega
        have h'' : (v+1)%2 ≠ 0 := by omega
        have hh : mate567 m v = v+1 := by simp [mate567,hv,he]
        rw [hh, mate567,if_neg h',if_neg h'']
        omega
      · have h' : ¬ v-1 < 18 := by omega
        have h'' : (v-1)%2 = 0 := by omega
        have hh : mate567 m v = v-1 := by simp [mate567,hv,he]
        rw [hh, mate567,if_neg h',if_pos h'']
        omega
  · intro v
    by_cases hv : v < 18
    · obtain ⟨x,rfl⟩ := hdr v hv
      exact fun h => hn x (label_inj ((mate567_code m x).symm.trans h))
    · by_cases he : v%2=0
      · rw [mate567,if_neg hv,if_pos he]; omega
      · rw [mate567,if_neg hv,if_neg he]; omega
  · intro v hv
    obtain ⟨x,rfl⟩ := hdr v (List.mem_range.mp hv)
    rw [mate567_code]
    exact List.mem_range.mpr (number (m x)).isLt


def freeFromFixed (fixed : List (Edge Nat)) : List Nat :=
  verts.filter fun v => !(fixed.any fun p => v == p.1 || v == p.2)

def inFixed567 (v : Nat) (fixed : List (Edge Nat)) : Prop :=
  ∃ a b : Nat, (a,b) ∈ fixed ∧ (v = a ∨ v = b)

private theorem free_iff (fixed : List (Edge Nat)) (v : Nat) :
    v ∈ freeFromFixed fixed ↔ v ∈ verts ∧ ¬ inFixed567 v fixed := by
  simp only [freeFromFixed, List.mem_filter]
  have hA : (fixed.any (fun p => v == p.1 || v == p.2)) = true ↔ inFixed567 v fixed := by
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, inFixed567]
    constructor
    · rintro ⟨⟨a,b⟩,h,e⟩
      exact ⟨a,b,h,e⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨(a,b),h,e⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hA]

theorem suffix_from_fixed567 (fixed : List (Edge Nat)) (mate : Nat → Nat)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (hV : ∀ v ∈ verts, mate v ∈ verts)
    (hF : ∀ a b, (a,b) ∈ fixed → mate a = b)
    (hFV : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hA : ∀ v ∈ verts, ¬ inFixed567 v fixed → allowed v (mate v) = true) :
    ∃ m : List (Edge Nat), Suffix allowed (freeFromFixed fixed) m ∧
      ∀ a b, ((a,b) ∈ fixed ++ m ∨ (b,a) ∈ fixed ++ m) ↔ a ∈ verts ∧ mate a = b := by
  have hFC (v : Nat) (h : inFixed567 v fixed) : inFixed567 (mate v) fixed := by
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
    by_cases hf : inFixed567 a fixed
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
    (hf : ∀ a b, (a,b) ∈ fixed → mate567 m a = b)
    (hv : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hr : ∀ x, ¬ inFixed567 (label x) fixed → allowed (label x) (label (m x)) = true) :
    ∃ s : List (Edge Nat), Suffix allowed (freeFromFixed fixed) s ∧
      ∀ x y : Chart, m x = y ↔ (label x,label y) ∈ fixed ++ s ∨ (label y,label x) ∈ fixed ++ s := by
  obtain ⟨hm',hn',hv'⟩ := mate567_props m hm hn
  have ha (v : Nat) (h : v ∈ verts) (hnv : ¬ inFixed567 v fixed) :
      allowed v (mate567 m v) = true := by
    obtain ⟨x,rfl⟩ : ∃ x, label x = v := ⟨decode v,label_decode (List.mem_range.mp h)⟩
    rw [mate567_code]
    exact hr x hnv
  obtain ⟨s,hs,he⟩ := suffix_from_fixed567 fixed (mate567 m) hm' hn' hv' hf hv ha
  refine ⟨s,hs,?_⟩
  intro x y
  rw [he,mate567_code,label_inj.eq_iff]
  exact ⟨fun h => ⟨List.mem_range.mpr (number x).isLt,h⟩, And.right⟩
end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSeven.Part00
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,5),(1,6),(2,11),(3,12),(4,13)],[7,8,9,10,14,15,16,17],[(0,false,7302619088260)]⟩,
  ⟨[(0,5),(1,6),(2,11),(3,12),(4,14)],[7,8,9,10,13,15,16,17],[(0,false,40287942755620)]⟩,
  ⟨[(0,5),(1,6),(2,11),(3,12),(4,15)],[7,8,9,10,13,14,16,17],[(0,false,40287942755620)]⟩,
  ⟨[(0,5),(1,6),(2,11),(3,12),(4,16)],[7,8,9,10,13,14,15,17],[(0,false,40287942755620)]⟩,
  ⟨[(0,5),(1,6),(2,11),(3,12),(4,17)],[7,8,9,10,13,14,15,16],[(0,false,40287942755620)]⟩,
  ⟨[(0,5),(1,6),(2,11),(3,13),(4,15)],[7,8,9,10,12,14,16,17],[(236,false,114779856380184),(122124,false,359146809755012),(122128,false,372341603599505),(122129,false,392148906444068),(123148,false,359147615061380),(123150,false,372341603599505),(123153,false,362119715654216),(241,false,114797032055064)]⟩,
  ⟨[(0,5),(1,6),(2,11),(3,13),(4,16)],[7,8,9,10,12,14,15,17],[(236,false,114779856380184),(122124,false,392131730769188),(122127,false,359134566581636),(122129,false,359137787807108),(122636,false,372341553267857),(122638,false,359134566581636),(122641,false,378612176161304),(241,false,114797032055064)]⟩,
  ⟨[(0,5),(1,6),(2,11),(3,13),(4,17)],[7,8,9,10,12,14,15,16],[(0,false,10278142233160)]⟩,
  ⟨[(0,5),(1,6),(2,11),(3,14),(4,17)],[7,8,9,10,12,13,15,16],[(0,false,10278142233160)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part00
end

section
namespace H1Prefix.FiveSixSeven.Part01
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,5),(1,7),(2,11),(3,12),(4,13)],[6,8,9,10,14,15,16,17],[(0,false,7302619926916)]⟩,
  ⟨[(0,5),(1,7),(2,11),(3,12),(4,14)],[6,8,9,10,13,15,16,17],[(0,false,40287943594276)]⟩,
  ⟨[(0,5),(1,7),(2,11),(3,12),(4,15)],[6,8,9,10,13,14,16,17],[(0,false,40287943594276)]⟩,
  ⟨[(0,5),(1,7),(2,11),(3,12),(4,16)],[6,8,9,10,13,14,15,17],[(0,false,40287943594276)]⟩,
  ⟨[(0,5),(1,7),(2,11),(3,12),(4,17)],[6,8,9,10,13,14,15,16],[(0,false,40287943594276)]⟩,
  ⟨[(0,5),(1,7),(2,11),(3,13),(4,15)],[6,8,9,10,12,14,16,17],[(204,false,114779856380184),(206,false,29141962398225),(208,false,29143573010961),(209,false,114797032055064)]⟩,
  ⟨[(0,5),(1,7),(2,11),(3,13),(4,16)],[6,8,9,10,12,14,15,17],[(204,false,114779856380184),(105740,false,466623576442136),(105743,false,371998006216850),(105745,false,466640752117016),(207,false,29156671822353),(209,false,114797032055064)]⟩,
  ⟨[(0,5),(1,7),(2,11),(3,13),(4,17)],[6,8,9,10,12,14,15,16],[(204,false,76317576995208),(206,false,1688342698593),(106252,false,428161297057160),(106254,false,362122131573320),(106256,false,378612176161304),(208,false,29146794236433)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part01
end

section
namespace H1Prefix.FiveSixSeven.Part02
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,5),(1,7),(2,11),(3,14),(4,17)],[6,8,9,10,12,13,15,16],[(204,false,114779856380184),(205,false,70820123713944),(207,false,76317828653448),(208,false,29146794236433)]⟩,
  ⟨[(0,5),(1,8),(2,11),(3,12),(4,13)],[6,7,9,10,14,15,16,17],[(0,false,7302619926916)]⟩,
  ⟨[(0,5),(1,8),(2,11),(3,12),(4,14)],[6,7,9,10,13,15,16,17],[(0,false,40287943594276)]⟩,
  ⟨[(0,5),(1,8),(2,11),(3,12),(4,15)],[6,7,9,10,13,14,16,17],[(0,false,40287943594276)]⟩,
  ⟨[(0,5),(1,8),(2,11),(3,12),(4,16)],[6,7,9,10,13,14,15,17],[(0,false,40287943594276)]⟩,
  ⟨[(0,5),(1,8),(2,11),(3,12),(4,17)],[6,7,9,10,13,14,15,16],[(0,false,40287943594276)]⟩,
  ⟨[(0,5),(1,8),(2,11),(3,13),(4,15)],[6,7,9,10,12,14,16,17],[(104686,false,20483341051025),(104688,false,7291013457284),(104689,false,40308574545188),(206,false,82001143286340),(208,false,82001948592708),(107244,false,40308574545188),(107246,false,40308675208484),(107248,false,362119715654216)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part02
end

section
namespace H1Prefix.FiveSixSeven.Part03
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,5),(1,8),(2,11),(3,13),(4,16)],[6,7,9,10,12,14,15,17],[(104686,false,36975801558113),(104687,false,7291013457284),(104689,false,40308574545188),(105708,false,466623576442136),(105711,false,7291114120580),(105713,false,40308675208484),(207,false,81988849781316),(209,false,81992071006788)]⟩,
  ⟨[(0,5),(1,8),(2,11),(3,13),(4,17)],[6,7,9,10,12,14,15,16],[(104686,false,36975801558113),(53600046,false,1483692729049480),(53600048,false,1522155813740824),(104688,false,20488172889233),(206,false,93013024197156),(106220,false,428161297057160),(106222,false,362122131573320),(106224,false,10280289737288),(208,false,82008391043652)]⟩,
  ⟨[(0,5),(1,8),(2,11),(3,14),(4,17)],[6,7,9,10,12,13,15,16],[(104685,false,40288026649892),(104687,false,40288429303076),(53600557,false,1830038728216984),(53600559,false,1835536433156488),(205,false,93013024197156),(207,false,71026482629220),(208,false,82008391043652)]⟩,
  ⟨[(0,5),(2,6),(1,11),(3,12),(4,13)],[7,8,9,10,14,15,16,17],[(0,false,7302619088260)]⟩,
  ⟨[(0,5),(2,6),(1,11),(3,12),(4,14)],[7,8,9,10,13,15,16,17],[(0,false,36632069949538)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part03
end

section
namespace H1Prefix.FiveSixSeven.Part04
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,5),(2,6),(1,11),(3,12),(4,15)],[7,8,9,10,13,14,16,17],[(0,false,36632069949538)]⟩,
  ⟨[(0,5),(2,6),(1,11),(3,12),(4,16)],[7,8,9,10,13,14,15,17],[(0,false,36632069949538)]⟩,
  ⟨[(0,5),(2,6),(1,11),(3,12),(4,17)],[7,8,9,10,13,14,15,16],[(0,false,10278142233160)]⟩,
  ⟨[(0,5),(2,6),(1,11),(3,13),(4,14)],[7,8,9,10,12,15,16,17],[(0,false,7288966628740)]⟩,
  ⟨[(0,5),(2,6),(1,11),(3,13),(4,15)],[7,8,9,10,12,14,16,17],[(236,false,108182811779169),(238,false,108182862110817),(123148,false,359147615061380),(123150,false,372341603599505),(123153,false,362119715654216),(241,false,114797032054857)]⟩,
  ⟨[(0,5),(2,6),(1,11),(3,13),(4,16)],[7,8,9,10,12,14,15,17],[(236,false,108182811779169),(238,false,108182862110817),(122636,false,372341553267857),(122638,false,359134566581636),(122641,false,309068279618072),(241,false,114797032054857)]⟩,
  ⟨[(0,5),(2,6),(1,11),(3,14),(4,15)],[7,8,9,10,12,13,16,17],[(0,false,7303072073092)]⟩,
  ⟨[(0,5),(2,7),(1,11),(3,12),(4,13)],[6,8,9,10,14,15,16,17],[(0,false,7302619926916)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part04
end

section
namespace H1Prefix.FiveSixSeven.Part05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,5),(2,7),(1,11),(3,12),(4,14)],[6,8,9,10,13,15,16,17],[(205,false,76283326308744),(207,false,76283527635336),(106765,false,428127046370696),(106767,false,428127247697288),(106769,false,466640752116809),(209,false,114797032054857)]⟩,
  ⟨[(0,5),(2,7),(1,11),(3,12),(4,15)],[6,8,9,10,13,14,16,17],[(205,false,108169058656353),(206,false,29141962398225),(208,false,92790697566345),(209,false,114797032054857)]⟩,
  ⟨[(0,5),(2,7),(1,11),(3,12),(4,16)],[6,8,9,10,13,14,15,17],[(205,false,108169058656353),(105741,false,460012778718305),(105743,false,428128858310024),(105745,false,428132079535496),(207,false,76285138248072),(209,false,76288359473544)]⟩,
  ⟨[(0,5),(2,7),(1,11),(3,12),(4,17)],[6,8,9,10,13,14,15,16],[(205,false,76317576995208),(105741,false,428161297057160),(105743,false,362122131573320),(54141229,false,1555422709420420),(54141231,false,1436521140984337),(106253,false,428161297057160),(106254,false,362122131573320),(106256,false,309068279618072),(208,false,29146794236433)]⟩,
  ⟨[(0,5),(2,7),(1,11),(3,13),(4,14)],[6,8,9,10,12,15,16,17],[(0,false,7288967467396)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part05
end

section
namespace H1Prefix.FiveSixSeven.Part06
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,5),(2,7),(1,11),(3,13),(4,15)],[6,8,9,10,12,14,16,17],[(204,false,108182811779169),(206,false,108182862110817),(208,false,29143573010961),(209,false,114797032054857)]⟩,
  ⟨[(0,5),(2,7),(1,11),(3,13),(4,16)],[6,8,9,10,12,14,15,17],[(204,false,108182811779169),(206,false,108182862110817),(207,false,29156671822353),(209,false,114797032054857)]⟩,
  ⟨[(0,5),(2,7),(1,11),(3,14),(4,15)],[6,8,9,10,12,13,16,17],[(0,false,7303072911748)]⟩,
  ⟨[(0,5),(2,8),(1,11),(3,12),(4,13)],[6,7,9,10,14,15,16,17],[(0,false,7302619926916)]⟩,
  ⟨[(0,5),(2,8),(1,11),(3,12),(4,14)],[6,7,9,10,13,15,16,17],[(205,false,81987037841988),(207,false,89683774425234),(106733,false,428127046370696),(106735,false,428127247697288),(106737,false,466640752116809),(209,false,115003189643334)]⟩,
  ⟨[(0,5),(2,8),(1,11),(3,12),(4,15)],[6,7,9,10,13,14,16,17],[(105198,false,7303155967364),(105200,false,20484951663761),(105201,false,466640752116809),(206,false,89683774425234),(208,false,82001948592708),(209,false,115003189643334)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part06
end

section
namespace H1Prefix.FiveSixSeven.Part07
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,5),(2,8),(1,11),(3,12),(4,16)],[6,7,9,10,13,14,15,17],[(105198,false,36632204187746),(105199,false,428128858310024),(105201,false,7311209031044),(105709,false,460012778718305),(105711,false,428128858310024),(105713,false,428132079535496),(207,false,81988849781316),(209,false,89687800957074)]⟩,
  ⟨[(0,5),(2,8),(1,11),(3,12),(4,17)],[6,7,9,10,13,14,15,16],[(105198,false,10278276471368),(53862190,false,1238206357070116),(53862192,false,1238207162376484),(105200,false,7311209031044),(105709,false,428161297057160),(105711,false,362122131573320),(54124845,false,1835536181498248),(54124847,false,1697960095259209),(106221,false,428161297057160),(106222,false,362122131573320),(106224,false,10280289737288),(208,false,89687800957074)]⟩,
  ⟨[(0,5),(2,8),(1,11),(3,13),(4,14)],[6,7,9,10,12,15,16,17],[(0,false,7288967467396)]⟩,
  ⟨[(0,5),(2,8),(1,11),(3,13),(4,15)],[6,7,9,10,12,14,16,17],[(204,false,114986013968454),(206,false,82001143286340),(208,false,82001948592708),(209,false,115003189643334)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part07
end

section
namespace H1Prefix.FiveSixSeven.Part08
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,5),(2,8),(1,11),(3,13),(4,16)],[6,7,9,10,12,14,15,17],[(204,false,114986013968454),(105708,false,460026531841121),(105711,false,7291114120580),(105713,false,20504593589393),(207,false,81988849781316),(209,false,81992071006788)]⟩,
  ⟨[(0,5),(2,8),(1,11),(3,14),(4,15)],[6,7,9,10,12,13,16,17],[(0,false,7303072911748)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,7),(3,12),(4,13)],[8,9,10,15,16,17],[(0,false,29292852482436)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,7),(3,12),(4,15)],[8,9,10,13,16,17],[(0,false,29155925234052)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,7),(3,12),(4,16)],[8,9,10,13,15,17],[(269,false,429501331047521),(271,false,429432867423329),(273,false,322578959075912)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,7),(3,12),(4,17)],[8,9,10,13,15,16],[(269,false,429501331047521),(271,false,429432867423329),(272,false,322595279112776)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,7),(3,15),(4,16)],[8,9,10,12,13,17],[(0,false,29281011962244)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,7),(3,15),(4,17)],[8,9,10,12,13,16],[(0,false,29244987085188)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,12),(4,13)],[7,9,10,15,16,17],[(0,false,82055656653969)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,12),(4,15)],[7,9,10,13,16,17],[(0,false,81987193029777)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part08
end

section
namespace H1Prefix.FiveSixSeven.Part09
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,12),(4,16)],[7,9,10,13,15,17],[(237,false,429501331047521),(239,false,429432867423329),(241,false,322578959075912)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,12),(4,17)],[7,9,10,13,15,16],[(237,false,429501331047521),(239,false,429432867423329),(240,false,322595279112776)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,15),(4,12)],[7,9,10,13,16,17],[(0,false,81932482528401)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,15),(4,13)],[7,9,10,12,16,17],[(236,false,429378156921953),(240,false,429516342461537),(241,false,429463997547617)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,15),(4,16)],[7,9,10,12,13,17],[(0,false,82070668067985)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,15),(4,17)],[7,9,10,12,13,16],[(0,false,82018323154065)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,16),(4,12)],[7,9,10,13,15,17],[(237,false,322573825247816),(239,false,429503243650145),(241,false,429506464875617)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,8),(3,16),(4,15)],[7,9,10,12,13,17],[(0,false,82057569256593)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,12),(4,13)],[7,8,10,15,16,17],[(0,false,82055656653969)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,12),(4,15)],[7,8,10,13,16,17],[(0,false,81987193029777)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part09
end

section
namespace H1Prefix.FiveSixSeven.Part10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,12),(4,16)],[7,8,10,13,15,17],[(121615,false,1431089689272712),(121617,false,29301442449796),(122637,false,1431089689272712),(122641,false,29164515201412),(123661,false,29301442449796),(123663,false,29164515201412)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,12),(4,17)],[7,8,10,13,15,16],[(121615,false,1431122329346440),(121616,false,29301442449796),(122637,false,1431122329346440),(122640,false,29164515201412),(123149,false,29301442449796),(123151,false,29164515201412)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,15),(4,12)],[7,8,10,13,16,17],[(0,false,81932482528401)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,15),(4,13)],[7,8,10,12,16,17],[(121104,false,29281045549444),(121105,false,29176355721604),(123148,false,29281045549444),(123153,false,29246731948420),(123660,false,29176355721604),(123664,false,29246731948420)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,15),(4,16)],[7,8,10,12,13,17],[(0,false,82070668067985)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,15),(4,17)],[7,8,10,12,13,16],[(0,false,82018323154065)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part10
end

section
namespace H1Prefix.FiveSixSeven.Part11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,16),(4,12)],[7,8,10,13,15,17],[(121615,false,29156814459268),(121617,false,29163256910212),(122637,false,29156814459268),(122641,false,1431092256186760),(123661,false,29163256910212),(123663,false,1431092256186760)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,9),(3,16),(4,15)],[7,8,10,12,13,17],[(0,false,82057569256593)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,12),(4,13)],[7,8,9,15,16,17],[(0,false,29292851643780)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,12),(4,15)],[7,8,9,13,16,17],[(0,false,29155924395396)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,12),(4,16)],[7,8,9,13,15,17],[(237,false,428126943387746),(239,false,322575739724360),(241,false,322578960949832)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,12),(4,17)],[7,8,9,13,15,16],[(237,false,322470848569928),(239,false,322539714847304),(240,false,322595280986696)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,15),(4,12)],[7,8,9,13,16,17],[(0,false,29210634896772)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,15),(4,13)],[7,8,9,12,16,17],[(236,false,322587580244552),(240,false,428141954801762),(241,false,322536090968648)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,15),(4,16)],[7,8,9,12,13,17],[(0,false,29281011123588)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,15),(4,17)],[7,8,9,12,13,16],[(0,false,29244986246532)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part11
end

section
namespace H1Prefix.FiveSixSeven.Part12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,16),(4,12)],[7,8,9,13,15,17],[(237,false,322573827121736),(239,false,322505363497544),(241,false,428132077215842)]⟩,
  ⟨[(11,14),(0,5),(1,6),(2,10),(3,16),(4,15)],[7,8,9,12,13,17],[(0,false,29294109934980)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,12),(4,13)],[8,9,10,15,16,17],[(0,false,23795294347656)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,12),(4,15)],[8,9,10,13,16,17],[(0,false,23658367099272)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,12),(4,16)],[8,9,10,13,15,17],[(269,false,429501331047716),(271,false,323950127383940),(273,false,323953348609412)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,12),(4,17)],[8,9,10,13,15,16],[(269,false,323845236229508),(271,false,323914102506884),(272,false,323969668646276)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,15),(4,12)],[8,9,10,13,16,17],[(0,false,23713077600648)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,15),(4,13)],[8,9,10,12,16,17],[(268,false,323961967904132),(272,false,429516342461732),(273,false,323910478628228)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,15),(4,16)],[8,9,10,12,13,17],[(0,false,23783453827464)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,15),(4,17)],[8,9,10,12,13,16],[(0,false,23747428950408)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,16),(4,12)],[8,9,10,13,15,17],[(269,false,323948214781316),(271,false,323879751157124),(273,false,429506464875812)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part12
end

section
namespace H1Prefix.FiveSixSeven.Part13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,6),(3,7),(2,16),(4,15)],[8,9,10,12,13,17],[(0,false,23796552638856)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,12),(4,13)],[7,9,10,15,16,17],[(0,false,27918462110280)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,12),(4,15)],[7,9,10,13,16,17],[(0,false,27781534861896)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,12),(4,16)],[7,9,10,13,15,17],[(237,false,429501331047716),(239,false,323950127383940),(241,false,323953348609412)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,12),(4,17)],[7,9,10,13,15,16],[(237,false,323845236229508),(239,false,323914102506884),(240,false,323969668646276)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,15),(4,12)],[7,9,10,13,16,17],[(0,false,27836245363272)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,15),(4,13)],[7,9,10,12,16,17],[(236,false,323961967904132),(240,false,429516342461732),(241,false,323910478628228)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,15),(4,16)],[7,9,10,12,13,17],[(0,false,27906621590088)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,15),(4,17)],[7,9,10,12,13,16],[(0,false,27870596713032)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,16),(4,12)],[7,9,10,13,15,17],[(237,false,323948214781316),(239,false,323879751157124),(241,false,429506464875812)]⟩,
  ⟨[(11,14),(0,5),(1,6),(3,8),(2,16),(4,15)],[7,9,10,12,13,17],[(0,false,27919720401480)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,9),(3,12),(4,13)],[6,8,10,15,16,17],[(0,false,29292852482436)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part13
end

section
namespace H1Prefix.FiveSixSeven.Part14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,7),(2,9),(3,12),(4,15)],[6,8,10,13,16,17],[(0,false,29155925234052)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,9),(3,12),(4,16)],[6,8,10,13,15,17],[(105231,false,1431089689272712),(105233,false,1431092910498184),(207,false,116705285184017),(209,false,116711727634961)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,9),(3,12),(4,17)],[6,8,10,13,15,16],[(205,false,116652537616913),(207,false,116652940270097),(208,false,116695407598097)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,9),(3,15),(4,16)],[6,8,10,12,13,17],[(0,false,29281011962244)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,9),(3,15),(4,17)],[6,8,10,12,13,16],[(0,false,29244987085188)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,12),(4,13)],[6,8,9,15,16,17],[(0,false,29292852482436)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,12),(4,15)],[6,8,9,13,16,17],[(0,false,29155925234052)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,12),(4,16)],[6,8,9,13,15,17],[(205,false,163983027938594),(207,false,116705285184017),(209,false,116711727634961)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,12),(4,17)],[6,8,9,13,15,16],[(205,false,116652537616913),(207,false,116652940270097),(208,false,116695407598097)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,15),(4,12)],[6,8,9,13,16,17],[(0,false,29210635735428)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part14
end

section
namespace H1Prefix.FiveSixSeven.Part15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,15),(4,13)],[6,8,9,12,16,17],[(204,false,116690273770001),(208,false,163971187418402),(209,false,116587295218193)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,15),(4,16)],[6,8,9,12,13,17],[(0,false,29281011962244)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,15),(4,17)],[6,8,9,12,13,16],[(0,false,29244987085188)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,16),(4,12)],[6,8,9,13,15,17],[(205,false,116704026892817),(207,false,116567099644433),(209,false,163990728680738)]⟩,
  ⟨[(11,14),(0,5),(1,7),(2,10),(3,16),(4,15)],[6,8,9,12,13,17],[(0,false,29294110773636)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,6),(2,12),(4,13)],[8,9,10,15,16,17],[(0,false,23795294347656)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,6),(2,12),(4,15)],[8,9,10,13,16,17],[(0,false,23658367099272)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,6),(2,12),(4,16)],[8,9,10,13,15,17],[(269,false,432799865931032),(271,false,432731402306840),(140077,false,1431092910498184),(140079,false,1218835022766217)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,6),(2,12),(4,17)],[8,9,10,13,15,16],[(269,false,432799865931032),(271,false,432731402306840),(139565,false,1431177895485832),(139567,false,1431040766910856)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,6),(2,15),(4,16)],[8,9,10,12,13,17],[(0,false,23783453827464)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,6),(2,15),(4,17)],[8,9,10,12,13,16],[(0,false,23747428950408)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part15
end

section
namespace H1Prefix.FiveSixSeven.Part16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,12),(4,13)],[6,9,10,15,16,17],[(0,false,71060541247641)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,12),(4,15)],[6,9,10,13,16,17],[(0,false,70992077623449)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,12),(4,16)],[6,9,10,13,15,17],[(205,false,167831316751433),(207,false,167694389503049),(209,false,328076517198404)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,12),(4,17)],[6,9,10,13,15,16],[(205,false,167831316751433),(207,false,167694389503049),(208,false,328092837235268)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,15),(4,12)],[6,9,10,13,16,17],[(0,false,70937367122073)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,15),(4,13)],[6,9,10,12,16,17],[(204,false,167749100004425),(208,false,167819476231241),(209,false,167783451354185)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,15),(4,16)],[6,9,10,12,13,17],[(0,false,71075552661657)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,15),(4,17)],[6,9,10,12,13,16],[(0,false,71023207747737)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,16),(4,12)],[6,9,10,13,15,17],[(205,false,328071383370308),(207,false,167832575042633),(209,false,167839017493577)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,8),(2,16),(4,15)],[6,9,10,12,13,17],[(0,false,71062453850265)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part16
end

section
namespace H1Prefix.FiveSixSeven.Part17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,7),(3,9),(2,12),(4,13)],[6,8,10,15,16,17],[(207,false,432731403133208),(106767,false,1836807751864612),(106769,false,1731285363069316),(209,false,116587295218193)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,9),(2,12),(4,15)],[6,8,10,13,16,17],[(205,false,432799866757400),(208,false,116692186372625),(209,false,116656161495569)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,9),(2,12),(4,16)],[6,8,10,13,15,17],[(205,false,432799866757400),(207,false,116705285184017),(209,false,116711727634961)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,9),(2,12),(4,17)],[6,8,10,13,15,16],[(205,false,116652537616913),(207,false,116652940270097),(208,false,116695407598097)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,9),(2,15),(4,16)],[6,8,10,12,13,17],[(204,false,432676692631832),(105228,false,1836753041363236),(105233,false,1731328233050500),(209,false,116711727634961)]⟩,
  ⟨[(11,14),(0,5),(1,7),(3,9),(2,15),(4,17)],[6,8,10,12,13,16],[(204,false,432676692631832),(205,false,116652537616913),(208,false,116695407598097)]⟩,
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,12),(4,13)],[7,9,10,15,16,17],[(0,false,77382732237348)]⟩,
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,12),(4,15)],[7,9,10,13,16,17],[(0,false,77314268613156)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part17
end

section
namespace H1Prefix.FiveSixSeven.Part18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,12),(4,16)],[7,9,10,13,15,17],[(237,false,432799865931032),(239,false,432731402306840),(241,false,108465389593745)]⟩,
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,12),(4,17)],[7,9,10,13,15,16],[(237,false,432799865931032),(239,false,432731402306840),(240,false,108449069556881)]⟩,
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,15),(4,12)],[7,9,10,13,16,17],[(0,false,77259558111780)]⟩,
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,15),(4,13)],[7,9,10,12,16,17],[(236,false,432676691805464),(240,false,432814877345048),(241,false,432762532431128)]⟩,
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,15),(4,16)],[7,9,10,12,13,17],[(0,false,77397743651364)]⟩,
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,15),(4,17)],[7,9,10,12,13,16],[(0,false,77345398737444)]⟩,
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,16),(4,12)],[7,9,10,13,15,17],[(237,false,108457688851601),(239,false,432801778533656),(241,false,432804999759128)]⟩,
  ⟨[(11,14),(0,5),(1,8),(3,6),(2,16),(4,15)],[7,9,10,12,13,17],[(0,false,77384644839972)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,13),(4,14)],[7,9,10,15,16,17],[(0,false,29279199184260)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,13),(4,15)],[7,9,10,14,16,17],[(0,false,161220493853988)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,13),(4,16)],[7,9,10,14,15,17],[(0,false,161220493853988)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,13),(4,17)],[7,9,10,14,15,16],[(0,false,161220493853988)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part18
end

section
namespace H1Prefix.FiveSixSeven.Part19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,14),(4,13)],[7,9,10,15,16,17],[(0,false,29292901975428)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,14),(4,15)],[7,9,10,13,16,17],[(0,false,29293304628612)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,14),(4,16)],[7,9,10,13,15,17],[(0,false,177713155687704)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,14),(4,17)],[7,9,10,13,15,16],[(0,false,177713155687704)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,15),(4,13)],[7,9,10,14,16,17],[(0,false,177713155687704)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,15),(4,14)],[7,9,10,13,16,17],[(0,false,29279400510852)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,15),(4,16)],[7,9,10,13,14,17],[(0,false,29281011123588)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,15),(4,17)],[7,9,10,13,14,16],[(0,false,177713155687704)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,16),(4,13)],[7,9,10,14,15,17],[(0,false,177713155687704)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,16),(4,14)],[7,9,10,13,15,17],[(0,false,177713155687704)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,16),(4,17)],[7,9,10,13,14,15],[(0,false,29300552385924)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,17),(4,13)],[7,9,10,14,15,16],[(0,false,23812473374088)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,17),(4,14)],[7,9,10,13,15,16],[(0,false,177713155687704)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,12),(3,17),(4,15)],[7,9,10,13,14,16],[(0,false,177713155687704)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,12),(4,14)],[7,9,10,15,16,17],[(0,false,161234246976804)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,12),(4,15)],[7,9,10,14,16,17],[(0,false,161234246976804)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part19
end

section
namespace H1Prefix.FiveSixSeven.Part20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,12),(4,16)],[7,9,10,14,15,17],[(0,false,161234246976804)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,12),(4,17)],[7,9,10,14,15,16],[(0,false,161234246976804)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,14),(4,16)],[7,9,10,12,15,17],[(0,false,161234297308452)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,14),(4,17)],[7,9,10,12,15,16],[(0,false,161234297308452)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,15),(4,12)],[7,9,10,14,16,17],[(122160,false,1779304120863268),(122161,false,1795812901407256),(240,false,6741257643617),(241,false,39758818731593)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,15),(4,17)],[7,9,10,12,14,16],[(236,false,39758818731593),(238,false,39758919394889),(240,false,116695406765585)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,16),(4,12)],[7,9,10,14,15,17],[(122159,false,1779304120863268),(122161,false,1691333531159140),(239,false,94715068573217),(241,false,94721511024161)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,16),(4,14)],[7,9,10,12,15,17],[(236,false,105708968502809),(239,false,116704479045137),(241,false,39758919394889)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part20
end

section
namespace H1Prefix.FiveSixSeven.Part21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,17),(4,12)],[7,9,10,14,15,16],[(62545744,true,145439),(62546255,true,145439),(62807376,true,145439),(62808398,true,145439),(63069519,true,145439),(63070030,true,145439)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,13),(3,17),(4,14)],[7,9,10,12,15,16],[(0,false,1825780811160)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,14),(3,12),(4,15)],[7,9,10,13,16,17],[(121648,false,1735323840301636),(121649,false,1729842656725576),(240,false,116692185540113),(241,false,105729818387993)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,14),(3,12),(4,16)],[7,9,10,13,15,17],[(121647,false,1735310741490244),(121649,false,1735313962715716),(239,false,116705284351505),(241,false,116711726802449)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,14),(3,13),(4,16)],[7,9,10,12,15,17],[(0,false,161220594517284)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,14),(3,13),(4,17)],[7,9,10,12,15,16],[(0,false,161220594517284)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,14),(3,16),(4,12)],[7,9,10,13,15,17],[(237,false,116704026060305),(239,false,39738673489481),(241,false,185993844253970)]⟩,
  ⟨[(5,8),(0,6),(1,11),(2,14),(3,17),(4,13)],[7,9,10,12,15,16],[(0,false,23812523705736)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,13),(4,15)],[9,10,16,17],[(0,false,645005610075428)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part21
end

section
namespace H1Prefix.FiveSixSeven.Part22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,13),(4,16)],[9,10,15,17],[(0,false,645005610075428)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,13),(4,17)],[9,10,15,16],[(0,false,116724733330820)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,15),(4,13)],[9,10,16,17],[(0,false,644730988021028)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,15),(4,16)],[9,10,13,17],[(0,false,117241941345668)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,15),(4,17)],[9,10,13,16],[(0,false,116999758038404)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,16),(4,13)],[9,10,15,17],[(0,false,159035223729737)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,16),(4,15)],[9,10,13,17],[(0,false,117255040157060)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,16),(4,17)],[9,10,13,15],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,17),(4,15)],[9,10,13,16],[(0,false,116996536812932)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,12),(3,17),(4,16)],[9,10,13,15],[(0,false,117245162571140)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,15),(3,12),(4,16)],[9,10,13,17],[(0,false,644470119089444)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,15),(3,12),(4,17)],[9,10,13,16],[(0,false,644470119089444)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,15),(3,13),(4,16)],[9,10,12,17],[(0,false,159023383209545)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,15),(3,16),(4,17)],[9,10,12,13],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,7),(2,15),(3,17),(4,16)],[9,10,12,13],[(0,false,117245162571140)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,13),(4,15)],[7,10,16,17],[(0,false,645005610075428)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part22
end

section
namespace H1Prefix.FiveSixSeven.Part23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,13),(4,16)],[7,10,15,17],[(0,false,645005610075428)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,13),(4,17)],[7,10,15,16],[(0,false,116724733330820)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,15),(4,13)],[7,10,16,17],[(0,false,644730988021028)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,15),(4,16)],[7,10,13,17],[(0,false,117241941345668)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,15),(4,17)],[7,10,13,16],[(0,false,116999758038404)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,16),(4,13)],[7,10,15,17],[(0,false,164395343825480)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,16),(4,15)],[7,10,13,17],[(0,false,117255040157060)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,16),(4,17)],[7,10,13,15],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,17),(4,15)],[7,10,13,16],[(0,false,116996536812932)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,12),(3,17),(4,16)],[7,10,13,15],[(0,false,117245162571140)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,15),(3,12),(4,16)],[7,10,13,17],[(0,false,644470119089444)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,15),(3,12),(4,17)],[7,10,13,16],[(0,false,644470119089444)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,15),(3,13),(4,16)],[7,10,12,17],[(0,false,164383503305288)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,15),(3,16),(4,17)],[7,10,12,13],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,9),(2,15),(3,17),(4,16)],[7,10,12,13],[(0,false,117245162571140)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,13),(4,15)],[7,9,16,17],[(0,false,645005610075428)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part23
end

section
namespace H1Prefix.FiveSixSeven.Part24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,13),(4,16)],[7,9,15,17],[(0,false,645005610075428)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,13),(4,17)],[7,9,15,16],[(0,false,116724733330820)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,15),(4,13)],[7,9,16,17],[(0,false,644730988021028)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,15),(4,16)],[7,9,13,17],[(0,false,117241941345668)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,15),(4,17)],[7,9,13,16],[(0,false,116999758038404)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,16),(4,13)],[7,9,15,17],[(239,false,378938824353313),(241,false,466369430971921)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,16),(4,15)],[7,9,13,17],[(0,false,117255040157060)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,16),(4,17)],[7,9,13,15],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,17),(4,15)],[7,9,13,16],[(0,false,116996536812932)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,12),(3,17),(4,16)],[7,9,13,15],[(0,false,117245162571140)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,15),(3,12),(4,16)],[7,9,13,17],[(0,false,644470119089444)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,15),(3,12),(4,17)],[7,9,13,16],[(0,false,644470119089444)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,15),(3,13),(4,16)],[7,9,12,17],[(236,false,27082021430881),(241,false,466906180249105)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,15),(3,16),(4,17)],[7,9,12,13],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(1,10),(2,15),(3,17),(4,16)],[7,9,12,13],[(0,false,117245162571140)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part24
end

section
namespace H1Prefix.FiveSixSeven.Part25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,12),(3,13),(4,15)],[9,10,16,17],[(0,false,422629639218713)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,12),(3,13),(4,16)],[9,10,15,17],[(0,false,634010493805862)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,12),(3,13),(4,17)],[9,10,15,16],[(0,false,116724733330820)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,12),(3,15),(4,16)],[9,10,13,17],[(0,false,117241941345668)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,12),(3,15),(4,17)],[9,10,13,16],[(0,false,116999758038404)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,12),(3,16),(4,17)],[9,10,13,15],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,15),(3,12),(4,13)],[9,10,16,17],[(0,false,117253781865860)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,15),(3,12),(4,16)],[9,10,13,17],[(0,false,422919272687129)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,15),(3,12),(4,17)],[9,10,13,16],[(0,false,422660769343001)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,15),(3,13),(4,16)],[9,10,12,17],[(0,false,422919272687129)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,15),(3,13),(4,17)],[9,10,12,16],[(0,false,116724733330820)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,15),(3,16),(4,17)],[9,10,12,13],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,16),(3,12),(4,13)],[9,10,15,17],[(0,false,117253781865860)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,16),(3,12),(4,15)],[9,10,13,17],[(0,false,116704537757060)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,16),(3,12),(4,17)],[9,10,13,15],[(0,false,422909395101209)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,7),(1,16),(3,15),(4,17)],[9,10,12,13],[(0,false,116999758038404)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part25
end

section
namespace H1Prefix.FiveSixSeven.Part26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,12),(3,13),(4,15)],[7,10,16,17],[(0,false,163846099716680)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,12),(3,13),(4,16)],[7,10,15,17],[(0,false,586607808890978)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,12),(3,13),(4,17)],[7,10,15,16],[(0,false,116724733330820)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,12),(3,15),(4,16)],[7,10,13,17],[(0,false,117241941345668)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,12),(3,15),(4,17)],[7,10,13,16],[(0,false,116999758038404)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,12),(3,16),(4,17)],[7,10,13,15],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,15),(3,12),(4,13)],[7,10,16,17],[(0,false,117253781865860)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,15),(3,12),(4,16)],[7,10,13,17],[(0,false,164383503305288)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,15),(3,12),(4,17)],[7,10,13,16],[(0,false,164141319998024)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,15),(3,13),(4,16)],[7,10,12,17],[(0,false,164383503305288)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,15),(3,13),(4,17)],[7,10,12,16],[(0,false,116724733330820)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,15),(3,16),(4,17)],[7,10,12,13],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,16),(3,12),(4,13)],[7,10,15,17],[(0,false,117253781865860)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,16),(3,12),(4,15)],[7,10,13,17],[(0,false,116704537757060)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,16),(3,12),(4,17)],[7,10,13,15],[(0,false,164403044567624)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,9),(1,16),(3,15),(4,17)],[7,10,12,13],[(0,false,116999758038404)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part26
end

section
namespace H1Prefix.FiveSixSeven.Part27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,12),(3,13),(4,15)],[7,9,16,17],[(240,false,466886638986769),(241,false,466644455679505)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,12),(3,13),(4,16)],[7,9,15,17],[(239,false,466899737798161),(241,false,466906180249105)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,12),(3,13),(4,17)],[7,9,15,16],[(0,false,116724733330820)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,12),(3,15),(4,16)],[7,9,13,17],[(0,false,117241941345668)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,12),(3,15),(4,17)],[7,9,13,16],[(0,false,116999758038404)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,12),(3,16),(4,17)],[7,9,13,15],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,15),(3,12),(4,13)],[7,9,16,17],[(0,false,117253781865860)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,15),(3,12),(4,16)],[7,9,13,17],[(237,false,27082021430674),(241,false,466906180249105)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,15),(3,12),(4,17)],[7,9,13,16],[(237,false,466640831800849),(240,false,466889860212241)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,15),(3,13),(4,16)],[7,9,12,17],[(236,false,730492894995730),(241,false,466906180249105)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,15),(3,13),(4,17)],[7,9,12,16],[(0,false,116724733330820)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,15),(3,16),(4,17)],[7,9,12,13],[(0,false,117261482608004)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,16),(3,12),(4,13)],[7,9,15,17],[(0,false,117253781865860)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part27
end

section
namespace H1Prefix.FiveSixSeven.Part28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,16),(3,12),(4,15)],[7,9,13,17],[(0,false,116704537757060)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,16),(3,12),(4,17)],[7,9,13,15],[(237,false,466640831800849),(239,false,466641234454033)]⟩,
  ⟨[(5,8),(11,14),(0,6),(2,10),(1,16),(3,15),(4,17)],[7,9,12,13],[(0,false,116999758038404)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FiveSixSeven.Part28
end

section
namespace H1Prefix.FiveSixSeven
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
  ⟨Part28.entries, Part28.checked⟩
]
theorem roots_count : (blocks.map fun b => b.entries.length).sum = 290 := rfl
theorem block_outcome (b : Block) (e : Entry) (he : e ∈ b.entries) {m}
    (hm : Suffix allowed e.free m) : Outcome e m :=
  outcome e ((List.all_eq_true.mp b.checked) e he) hm
end H1Prefix.FiveSixSeven
end

section
namespace H1Prefix.FiveSixSeven
open H1Prefix.Seals
def markedCut (b i : Nat) : Bool := b.testBit i
def knownCut (b : Nat) : Bool := ([145439] : List Nat).contains b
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
end H1Prefix.FiveSixSeven
end

section
namespace H1Prefix.FiveSixSevenLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)
open H1Prefix.FiveSixSeven (knownCut markedCut)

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

theorem mask_rules (b : Nat) (h : knownCut b=true) :
    ∀ x : Chart, (tag x=0 → markedCut b (label x)=true) ∧
                    (tag x=1 → markedCut b (label x)=false) := by
  have e : b=145439 := by simpa [knownCut] using h
  subst b
  decide +kernel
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

end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSevenLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)
open H1Prefix.FiveSixSeven (markedCut knownCut)
abbrev DataEntry := H1Prefix.FiveSixSeven.Entry
abbrev DataBlock := H1Prefix.FiveSixSeven.Block
abbrev tableBlocks := H1Prefix.FiveSixSeven.blocks
abbrev ringEdges := H1Prefix.FiveSixSeven.rings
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
      simp [allowed,H1Prefix.FiveSixSeven.allowed] at ha
    · exact ih p hp

/-- The only remaining normalization obligation is to supply one actual bank row
    whose fixed pairs agree with the conjugate mate and absorb all noncrossing pairs. -/
def BankRow (m : Chart → Chart) : Prop :=
  ∃ b ∈ tableBlocks, ∃ e ∈ b.entries,
    (∀ a d : Nat, (a,d)∈e.fixed → mate567 m a=d) ∧
    (∀ x, ¬ inFixed567 (label x) e.fixed →
      (tag x=2 ∧ tag (m x)≠2) ∨ (tag x≠2 ∧ tag (m x)=2))

theorem rootTransport567 {V : Type*} [Fintype V] [DecidableEq V]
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
  rcases H1Prefix.FiveSixSeven.safe_outcome b hb e he (hsE.symm ▸ hs) with ⟨cols,hcols⟩ | ⟨m,hKnown,hCut⟩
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
end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals

abbrev WP := Fin 5 × Fin 6
abbrev WO := Fin 5 × Fin 7
def pMove (d : D5) (e : D6) (p : WP) : WP :=
  (D d.1 d.2 p.1,D e.1 e.2 p.2)
def oMove (d : D5) (e : D7) (p : WO) : WO :=
  (D d.1 d.2 p.1,D e.1 e.2 p.2)
def connect {n : Nat} : List (Fin 5) → List (Fin n) → List (List (Fin 5 × Fin n))
  | [], _ => [[]]
  | x::xs, r => r.flatMap fun y => (connect xs (r.erase y)).map ((x,y):: ·)
theorem connect_complete {n : Nat} (xs : List (Fin 5)) (ys : List (Fin n)) (f : Fin 5 → Fin n)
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


def pts (m : Fin 32) : List (Fin 5) :=
  (List.finRange 5).filter fun x => m.val.testBit x.val
def pBucket (a b : Fin 2) (m : Fin 32) : List (List WP) :=
  if (pts m).length + a.val = 2 + b.val then connect (pts m) (freeQ a) else []
def freeP (p : List WP) : List (Fin 5) :=
  (List.finRange 5).filter fun i => !(p.map Prod.fst).contains i
def oBucket (b : Fin 2) (p : List WP) (z : Fin 7) : List (List WO) :=
  match freeP p with
  | [] => []
  | x::xs => if z∈freeO b then (connect xs ((freeO b).erase z)).map ((x,z):: ·) else []

theorem oBucket_complete {b : Fin 2} {p : List WP} {q : List WO}
    (hn : freeP p≠[]) (h : q∈connect (freeP p) (freeO b)) :
    ∃ z : Fin 7, q∈oBucket b p z := by
  cases eq : freeP p with
  | nil => exact (hn eq).elim
  | cons x xs =>
    rw [eq] at h
    obtain ⟨z,hz,hh⟩ := List.mem_flatMap.mp h
    exact ⟨z,by simpa only [oBucket,eq,if_pos hz] using hh⟩

def fullFixed (a b : Fin 2) (p : List WP) (o : List WO) : List (Edge Nat) :=
  (if a=1 then [(5,8)] else []) ++ (if b=1 then [(11,14)] else []) ++
    (p.map fun (i,j) => (label (S0 i),label (S1 j))) ++
    (o.map fun (i,j) => (label (S0 i),label (S2 j)))

def existingFixed : List (List (Edge Nat)) :=
  tableBlocks.flatMap fun b => b.entries.map fun e => e.fixed

structure PCert where
  raw : List WP
  k : Fin 12
  d : D5
  e : D6
structure OCert where
  raw : List WO
  canon : List WO
  d : D5
  e : D6
  f : D7

def pOK (a : Fin 2) (ps : Fin 12 → List WP) (w : PCert) : Bool :=
  decide (stable6 a w.e) && ((ps w.k).map (pMove w.d w.e)).isPerm w.raw
def oOK (a b : Fin 2) (p : List WP) (w : OCert) : Bool :=
  (existingFixed.contains (fullFixed a b p w.canon)) &&
  decide (stable6 a w.e ∧ stable7 b w.f) &&
  (p.map (pMove w.d w.e)).isPerm p &&
  (w.canon.map (oMove w.d w.f)).isPerm w.raw

structure PSlice (a b : Fin 2) (m : Fin 32) (ps : Fin 12 → List WP) where
  certs : List PCert
  keys : certs.map PCert.raw = pBucket a b m
  check : certs.all (pOK a ps)=true
structure OSlice (a b : Fin 2) (p : List WP) (z : Fin 7) where
  certs : List OCert
  keys : certs.map OCert.raw = oBucket b p z
  check : certs.all (oOK a b p)=true

theorem p_select {a b : Fin 2} {m : Fin 32} {ps : Fin 12 → List WP} {raw : List WP}
    (w : PSlice a b m ps) (h : raw∈pBucket a b m) :
    ∃ k d e, stable6 a e ∧ ((ps k).map (pMove d e)).Perm raw := by
  rw [←w.keys] at h
  obtain ⟨c,hc,e⟩ := List.mem_map.mp h
  have H := List.all_eq_true.mp w.check c hc
  rw [pOK,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at H
  exact ⟨c.k,c.d,c.e,H.1,e ▸ H.2⟩

theorem o_select {a b : Fin 2} {p : List WP} {z : Fin 7} {raw : List WO}
    (w : OSlice a b p z) (h : raw∈oBucket b p z) :
    ∃ q d e f, fullFixed a b p q∈existingFixed ∧ stable6 a e ∧ stable7 b f ∧
      (p.map (pMove d e)).Perm p ∧ (q.map (oMove d f)).Perm raw := by
  rw [←w.keys] at h
  obtain ⟨c,hc,e⟩ := List.mem_map.mp h
  have H := List.all_eq_true.mp w.check c hc
  simp only [oOK,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff,List.contains_iff_mem] at H
  exact ⟨c.canon,c.d,c.e,c.f,H.1.1.1,H.1.1.2.1,H.1.1.2.2,H.1.2,e ▸ H.2⟩
end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSevenLinked
open Finset

def pPorts (m : Chart→Chart) : List (Fin 5) :=
  (List.finRange 5).filter fun i => decide (tag (m (S0 i))=1)
theorem pPorts_spec (m : Chart→Chart) (i : Fin 5) :
    i∈pPorts m ↔ tag (m (S0 i))=1 := by simp [pPorts]
theorem pPorts_card (m : Chart→Chart) : (pPorts m).length=pairCount m 0 1 := by
  have hn : (pPorts m).Nodup := (List.nodup_finRange 5).filter _
  rw [← List.toFinset_card_of_nodup hn]
  apply Finset.card_bij (fun x _ => S0 x)
  · intro x hx
    have h := (pPorts_spec m x).1 (List.mem_toFinset.mp hx)
    simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,h⟩
  · intro x hx y hy h
    exact Sum.inl.inj h
  · intro x hx
    have he : tag x=0 ∧ tag (m x)=1 := by simpa [pairPart,tagPart] using hx
    obtain ⟨i,rfl⟩ := (tag0_iff x).mp he.1
    exact ⟨i,List.mem_toFinset.mpr ((pPorts_spec _ _).2 he.2),rfl⟩

private theorem mask5 :
    ∀ b₀ b₁ b₂ b₃ b₄ : Bool, ∃ m : Fin 32,
      m.val.testBit 0=b₀ ∧ m.val.testBit 1=b₁ ∧ m.val.testBit 2=b₂ ∧
      m.val.testBit 3=b₃ ∧ m.val.testBit 4=b₄ := by decide +kernel
theorem pPorts_has_mask (m : Chart→Chart) : ∃ i : Fin 32, pPorts m=pts i := by
  let f (x : Fin 5) := decide (tag (m (S0 x))=1)
  obtain ⟨i,h₀,h₁,h₂,h₃,h₄⟩ := mask5 (f 0) (f 1) (f 2) (f 3) (f 4)
  have he (x : Fin 5) : i.val.testBit x.val = f x := by
    fin_cases x
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  refine ⟨i,?_⟩
  unfold pPorts pts
  simp [he,f]

def iq : Chart → Fin 6
  | .inr (.inl j) => j
  | _ => 0
def io : Chart → Fin 7
  | .inr (.inr j) => j
  | _ => 0
theorem iq_eq : ∀ x : Chart, tag x=1 → S1 (iq x)=x := by decide +kernel
theorem io_eq : ∀ x : Chart, tag x=2 → S2 (io x)=x := by decide +kernel
theorem iq_code (j : Fin 6) : iq (S1 j)=j := rfl
theorem io_code (j : Fin 7) : io (S2 j)=j := rfl

def pmath (m : Chart→Chart) : List WP :=
  (pPorts m).map fun i => (i,iq (m (S0 i)))
theorem pmath_mem (m : Chart→Chart) (w : WP) :
    w∈pmath m ↔ m (S0 w.1)=S1 w.2 := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := List.mem_map.mp h
    obtain rfl := congrArg Prod.fst h
    exact (iq_eq _ ((pPorts_spec _ _).1 hi)).symm.trans (congrArg (S1 ∘ Prod.snd) h)
  · intro h
    have ht : tag (m (S0 w.1))=1 := by rw [h]; rfl
    exact List.mem_map.mpr ⟨w.1,(pPorts_spec _ _).mpr ht,by rw [h,iq_code]⟩

theorem pmath_complete (m : Chart→Chart) (hm : Function.Involutive m)
    (a b : Fin 2) (hc : ChordProfile m a b) (hn : (pPorts m).length+a.val=2+b.val) :
    ∃ w : Fin 32, pmath m∈pBucket a b w := by
  obtain ⟨w,hw⟩ := pPorts_has_mask m
  refine ⟨w,?_⟩
  have hfin (i : Fin 5) (hi : i∈pPorts m) : iq (m (S0 i))∈freeQ a := by
    have eq := iq_eq _ ((pPorts_spec _ _).mp hi)
    by_contra h
    have H := (hc.1.2 _).mpr h
    have he := hm (S0 i)
    rw [eq,he] at H
    cases H
  have hInj (i : Fin 5) (hi : i∈pPorts m) (j : Fin 5) (hj : j∈pPorts m)
      (h : iq (m (S0 i))=iq (m (S0 j))) : i=j := by
    have H := congrArg S1 h
    rw [iq_eq _ ((pPorts_spec _ _).1 hi),iq_eq _ ((pPorts_spec _ _).1 hj)] at H
    exact Sum.inl.inj (hm.injective H)
  have h := connect_complete (pPorts m) (freeQ a) (fun i => iq (m (S0 i)))
    ((List.nodup_finRange 5).filter _) (freeQ_nodup a) hfin hInj
  rw [hw] at h hn
  unfold pBucket
  rw [if_pos hn]
  simpa [pmath,hw] using h

def omath (m : Chart→Chart) (p : List WP) : List WO :=
  (freeP p).map fun i => (i,io (m (S0 i)))
theorem freeP_spec (p : List WP) (i : Fin 5) :
    i∈freeP p ↔ ∀ j : Fin 6, (i,j)∉p := by
  constructor
  · intro h j hj
    have H := List.mem_filter.mp h
    have J : i∈p.map Prod.fst := List.mem_map.mpr ⟨(i,j),hj,rfl⟩
    simp [J] at H
  · intro h
    apply List.mem_filter.mpr
    refine ⟨by simp,?_⟩
    simp only [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
    rintro hj
    obtain ⟨⟨x,y⟩,hp,he⟩ := List.mem_map.mp hj
    exact h y (he ▸ hp)

def NoPent (m : Chart→Chart) : Prop := ∀ x, tag x=0 → tag (m x)≠0
theorem noPent_move (m : Chart→Chart) (h : NoPent m) (d : D5) (e : D6) (f : D7) :
    NoPent (conjugate m (move d e f)) := by
  intro x hx ht
  apply h (move d e f x)
  · rwa [move_tag]
  · rw [←conjugate_apply m (move d e f) x,move_tag]
    exact ht

theorem free_to_o (m : Chart→Chart) (hN : NoPent m) (p : List WP)
    (hp : ∀ w : WP, w∈p ↔ m (S0 w.1)=S1 w.2) {i : Fin 5} (hi : i∈freeP p) :
    tag (m (S0 i))=2 := by
  rcases tag_cases (m (S0 i)) with h|h|h
  · exact (hN _ rfl h).elim
  · obtain ⟨j,hj⟩ := (tag1_iff _).mp h
    exact ((freeP_spec p i).mp hi j ((hp (i,j)).mpr hj)).elim
  · exact h

theorem omath_mem (m : Chart→Chart) (hN : NoPent m) (p : List WP)
    (hp : ∀ w : WP, w∈p ↔ m (S0 w.1)=S1 w.2) (w : WO) :
    w∈omath m p ↔ m (S0 w.1)=S2 w.2 := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := List.mem_map.mp h
    obtain rfl := congrArg Prod.fst h
    exact (io_eq _ (free_to_o m hN p hp hi)).symm.trans (congrArg (S2 ∘ Prod.snd) h)
  · intro h
    have hf : w.1∈freeP p := (freeP_spec p _).mpr (fun j hc => by
      have h' := (hp (w.1,j)).mp hc
      rw [h] at h'
      cases h')
    exact List.mem_map.mpr ⟨w.1,hf,by rw [h,io_code]⟩

theorem omath_complete (m : Chart→Chart) (hm : Function.Involutive m) (hN : NoPent m)
    (a b : Fin 2) (hc : ChordProfile m a b) (p : List WP)
    (hp : ∀ w : WP, w∈p ↔ m (S0 w.1)=S1 w.2) (hn : freeP p≠[]) :
    ∃ w : Fin 7, omath m p∈oBucket b p w := by
  have hfin (i : Fin 5) (hi : i∈freeP p) : io (m (S0 i))∈freeO b := by
    have eq := io_eq _ (free_to_o m hN p hp hi)
    by_contra h
    have H := (hc.2.2 _).mpr h
    have he := hm (S0 i)
    rw [eq,he] at H
    cases H
  have hInj (i : Fin 5) (hi : i∈freeP p) (j : Fin 5) (hj : j∈freeP p)
      (h : io (m (S0 i))=io (m (S0 j))) : i=j := by
    have H := congrArg S2 h
    rw [io_eq _ (free_to_o m hN p hp hi),io_eq _ (free_to_o m hN p hp hj)] at H
    exact Sum.inl.inj (hm.injective H)
  exact oBucket_complete hn
    (connect_complete (freeP p) (freeO b) (fun i => io (m (S0 i)))
      ((List.nodup_finRange 5).filter _) (freeO_nodup b) hfin hInj)

theorem move_p (m : Chart→Chart) (d : D5) (e : D6) (f : D7)
    (p r : List WP) (h : (p.map (pMove d e)).Perm r)
    (hr : ∀ w : WP, w∈r ↔ m (S0 w.1)=S1 w.2) :
    ∀ w : WP, w∈p ↔ conjugate m (move d e f) (S0 w.1)=S1 w.2 := by
  intro w
  have hInj : Function.Injective (pMove d e) := fun u v h =>
    Prod.ext ((D _ _).injective (congrArg Prod.fst h)) ((D _ _).injective (congrArg Prod.snd h))
  rw [← (move d e f).injective.eq_iff,conjugate_apply]
  change w∈p ↔ m (S0 (pMove d e w).1)=S1 (pMove d e w).2
  rw [← hr,← h.mem_iff]
  exact ⟨fun w => List.mem_map.mpr ⟨_,w,rfl⟩,
    fun hw => by obtain ⟨v,hv,eq⟩ := List.mem_map.mp hw; exact hInj eq ▸ hv⟩

theorem move_o (m : Chart→Chart) (d : D5) (e : D6) (f : D7)
    (p r : List WO) (h : (p.map (oMove d f)).Perm r)
    (hr : ∀ w : WO, w∈r ↔ m (S0 w.1)=S2 w.2) :
    ∀ w : WO, w∈p ↔ conjugate m (move d e f) (S0 w.1)=S2 w.2 := by
  intro w
  have hInj : Function.Injective (oMove d f) := fun u v h =>
    Prod.ext ((D _ _).injective (congrArg Prod.fst h)) ((D _ _).injective (congrArg Prod.snd h))
  rw [← (move d e f).injective.eq_iff,conjugate_apply]
  change w∈p ↔ m (S0 (oMove d f w).1)=S2 (oMove d f w).2
  rw [← hr,← h.mem_iff]
  exact ⟨fun w => List.mem_map.mpr ⟨_,w,rfl⟩,
    fun hw => by obtain ⟨v,hv,eq⟩ := List.mem_map.mp hw; exact hInj eq ▸ hv⟩

theorem pairCount_move (m : Chart→Chart) (d : D5) (e : D6) (f : D7) (i j : Nat) :
    pairCount (conjugate m (move d e f)) i j=pairCount m i j := by
  let R := move d e f
  have hp (x : Chart) : x∈pairPart (conjugate m R) i j ↔ R x∈pairPart m i j := by
    simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [← move_tag d e f (conjugate m R x),← move_tag d e f x]
    change tag (R x)=i ∧ tag (R (conjugate m R x))=j ↔ _
    rw [conjugate_apply]
  apply Finset.card_bij (fun x _ => R x)
  · intro x hx
    exact (hp x).mp hx
  · intro x hx y hy hh
    exact R.injective hh
  · intro x hx
    obtain ⟨y,rfl⟩ := R.surjective x
    exact ⟨y,(hp y).mpr hx,rfl⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pShapes00 (k : Fin 12) : List WP :=
  match k.val with
  | 0 => [(0,0),(1,1)]
  | 1 => [(0,0),(1,2)]
  | 2 => [(0,0),(1,3)]
  | 3 => [(0,0),(2,1)]
  | 4 => [(0,0),(2,2)]
  | _ => [(0,0),(2,3)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_3 : PSlice 0 0 3 pShapes00 :=
  ⟨[
  ⟨[(0,0),(1,1)],0,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,2)],1,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,3)],2,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,4)],1,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,5)],0,(0,false),(0,true)⟩,
  ⟨[(0,1),(1,0)],0,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,2)],0,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,3)],1,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,4)],2,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,5)],1,(0,false),(1,true)⟩,
  ⟨[(0,2),(1,0)],1,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,1)],0,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,3)],0,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,4)],1,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,5)],2,(0,false),(2,false)⟩,
  ⟨[(0,3),(1,0)],2,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,1)],1,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,2)],0,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,4)],0,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,5)],1,(0,false),(3,false)⟩,
  ⟨[(0,4),(1,0)],1,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,1)],2,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,2)],1,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,3)],0,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,5)],0,(0,false),(4,false)⟩,
  ⟨[(0,5),(1,0)],0,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,1)],1,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,2)],2,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,3)],1,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,4)],0,(0,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_5 : PSlice 0 0 5 pShapes00 :=
  ⟨[
  ⟨[(0,0),(2,1)],3,(0,false),(0,false)⟩,
  ⟨[(0,0),(2,2)],4,(0,false),(0,false)⟩,
  ⟨[(0,0),(2,3)],5,(0,false),(0,false)⟩,
  ⟨[(0,0),(2,4)],4,(0,false),(0,true)⟩,
  ⟨[(0,0),(2,5)],3,(0,false),(0,true)⟩,
  ⟨[(0,1),(2,0)],3,(0,false),(1,true)⟩,
  ⟨[(0,1),(2,2)],3,(0,false),(1,false)⟩,
  ⟨[(0,1),(2,3)],4,(0,false),(1,false)⟩,
  ⟨[(0,1),(2,4)],5,(0,false),(1,false)⟩,
  ⟨[(0,1),(2,5)],4,(0,false),(1,true)⟩,
  ⟨[(0,2),(2,0)],4,(0,false),(2,true)⟩,
  ⟨[(0,2),(2,1)],3,(0,false),(2,true)⟩,
  ⟨[(0,2),(2,3)],3,(0,false),(2,false)⟩,
  ⟨[(0,2),(2,4)],4,(0,false),(2,false)⟩,
  ⟨[(0,2),(2,5)],5,(0,false),(2,false)⟩,
  ⟨[(0,3),(2,0)],5,(0,false),(3,false)⟩,
  ⟨[(0,3),(2,1)],4,(0,false),(3,true)⟩,
  ⟨[(0,3),(2,2)],3,(0,false),(3,true)⟩,
  ⟨[(0,3),(2,4)],3,(0,false),(3,false)⟩,
  ⟨[(0,3),(2,5)],4,(0,false),(3,false)⟩,
  ⟨[(0,4),(2,0)],4,(0,false),(4,false)⟩,
  ⟨[(0,4),(2,1)],5,(0,false),(4,false)⟩,
  ⟨[(0,4),(2,2)],4,(0,false),(4,true)⟩,
  ⟨[(0,4),(2,3)],3,(0,false),(4,true)⟩,
  ⟨[(0,4),(2,5)],3,(0,false),(4,false)⟩,
  ⟨[(0,5),(2,0)],3,(0,false),(5,false)⟩,
  ⟨[(0,5),(2,1)],4,(0,false),(5,false)⟩,
  ⟨[(0,5),(2,2)],5,(0,false),(5,false)⟩,
  ⟨[(0,5),(2,3)],4,(0,false),(5,true)⟩,
  ⟨[(0,5),(2,4)],3,(0,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_6 : PSlice 0 0 6 pShapes00 :=
  ⟨[
  ⟨[(1,0),(2,1)],0,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,2)],1,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,3)],2,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,4)],1,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,5)],0,(1,false),(0,true)⟩,
  ⟨[(1,1),(2,0)],0,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,2)],0,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,3)],1,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,4)],2,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,5)],1,(1,false),(1,true)⟩,
  ⟨[(1,2),(2,0)],1,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,1)],0,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,3)],0,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,4)],1,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,5)],2,(1,false),(2,false)⟩,
  ⟨[(1,3),(2,0)],2,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,1)],1,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,2)],0,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,4)],0,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,5)],1,(1,false),(3,false)⟩,
  ⟨[(1,4),(2,0)],1,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,1)],2,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,2)],1,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,3)],0,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,5)],0,(1,false),(4,false)⟩,
  ⟨[(1,5),(2,0)],0,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,1)],1,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,2)],2,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,3)],1,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,4)],0,(1,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_9 : PSlice 0 0 9 pShapes00 :=
  ⟨[
  ⟨[(0,0),(3,1)],3,(0,true),(0,false)⟩,
  ⟨[(0,0),(3,2)],4,(0,true),(0,false)⟩,
  ⟨[(0,0),(3,3)],5,(0,true),(0,false)⟩,
  ⟨[(0,0),(3,4)],4,(0,true),(0,true)⟩,
  ⟨[(0,0),(3,5)],3,(0,true),(0,true)⟩,
  ⟨[(0,1),(3,0)],3,(0,true),(1,true)⟩,
  ⟨[(0,1),(3,2)],3,(0,true),(1,false)⟩,
  ⟨[(0,1),(3,3)],4,(0,true),(1,false)⟩,
  ⟨[(0,1),(3,4)],5,(0,true),(1,false)⟩,
  ⟨[(0,1),(3,5)],4,(0,true),(1,true)⟩,
  ⟨[(0,2),(3,0)],4,(0,true),(2,true)⟩,
  ⟨[(0,2),(3,1)],3,(0,true),(2,true)⟩,
  ⟨[(0,2),(3,3)],3,(0,true),(2,false)⟩,
  ⟨[(0,2),(3,4)],4,(0,true),(2,false)⟩,
  ⟨[(0,2),(3,5)],5,(0,true),(2,false)⟩,
  ⟨[(0,3),(3,0)],5,(0,true),(3,false)⟩,
  ⟨[(0,3),(3,1)],4,(0,true),(3,true)⟩,
  ⟨[(0,3),(3,2)],3,(0,true),(3,true)⟩,
  ⟨[(0,3),(3,4)],3,(0,true),(3,false)⟩,
  ⟨[(0,3),(3,5)],4,(0,true),(3,false)⟩,
  ⟨[(0,4),(3,0)],4,(0,true),(4,false)⟩,
  ⟨[(0,4),(3,1)],5,(0,true),(4,false)⟩,
  ⟨[(0,4),(3,2)],4,(0,true),(4,true)⟩,
  ⟨[(0,4),(3,3)],3,(0,true),(4,true)⟩,
  ⟨[(0,4),(3,5)],3,(0,true),(4,false)⟩,
  ⟨[(0,5),(3,0)],3,(0,true),(5,false)⟩,
  ⟨[(0,5),(3,1)],4,(0,true),(5,false)⟩,
  ⟨[(0,5),(3,2)],5,(0,true),(5,false)⟩,
  ⟨[(0,5),(3,3)],4,(0,true),(5,true)⟩,
  ⟨[(0,5),(3,4)],3,(0,true),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_10 : PSlice 0 0 10 pShapes00 :=
  ⟨[
  ⟨[(1,0),(3,1)],3,(1,false),(0,false)⟩,
  ⟨[(1,0),(3,2)],4,(1,false),(0,false)⟩,
  ⟨[(1,0),(3,3)],5,(1,false),(0,false)⟩,
  ⟨[(1,0),(3,4)],4,(1,false),(0,true)⟩,
  ⟨[(1,0),(3,5)],3,(1,false),(0,true)⟩,
  ⟨[(1,1),(3,0)],3,(1,false),(1,true)⟩,
  ⟨[(1,1),(3,2)],3,(1,false),(1,false)⟩,
  ⟨[(1,1),(3,3)],4,(1,false),(1,false)⟩,
  ⟨[(1,1),(3,4)],5,(1,false),(1,false)⟩,
  ⟨[(1,1),(3,5)],4,(1,false),(1,true)⟩,
  ⟨[(1,2),(3,0)],4,(1,false),(2,true)⟩,
  ⟨[(1,2),(3,1)],3,(1,false),(2,true)⟩,
  ⟨[(1,2),(3,3)],3,(1,false),(2,false)⟩,
  ⟨[(1,2),(3,4)],4,(1,false),(2,false)⟩,
  ⟨[(1,2),(3,5)],5,(1,false),(2,false)⟩,
  ⟨[(1,3),(3,0)],5,(1,false),(3,false)⟩,
  ⟨[(1,3),(3,1)],4,(1,false),(3,true)⟩,
  ⟨[(1,3),(3,2)],3,(1,false),(3,true)⟩,
  ⟨[(1,3),(3,4)],3,(1,false),(3,false)⟩,
  ⟨[(1,3),(3,5)],4,(1,false),(3,false)⟩,
  ⟨[(1,4),(3,0)],4,(1,false),(4,false)⟩,
  ⟨[(1,4),(3,1)],5,(1,false),(4,false)⟩,
  ⟨[(1,4),(3,2)],4,(1,false),(4,true)⟩,
  ⟨[(1,4),(3,3)],3,(1,false),(4,true)⟩,
  ⟨[(1,4),(3,5)],3,(1,false),(4,false)⟩,
  ⟨[(1,5),(3,0)],3,(1,false),(5,false)⟩,
  ⟨[(1,5),(3,1)],4,(1,false),(5,false)⟩,
  ⟨[(1,5),(3,2)],5,(1,false),(5,false)⟩,
  ⟨[(1,5),(3,3)],4,(1,false),(5,true)⟩,
  ⟨[(1,5),(3,4)],3,(1,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_12 : PSlice 0 0 12 pShapes00 :=
  ⟨[
  ⟨[(2,0),(3,1)],0,(2,false),(0,false)⟩,
  ⟨[(2,0),(3,2)],1,(2,false),(0,false)⟩,
  ⟨[(2,0),(3,3)],2,(2,false),(0,false)⟩,
  ⟨[(2,0),(3,4)],1,(2,false),(0,true)⟩,
  ⟨[(2,0),(3,5)],0,(2,false),(0,true)⟩,
  ⟨[(2,1),(3,0)],0,(2,false),(1,true)⟩,
  ⟨[(2,1),(3,2)],0,(2,false),(1,false)⟩,
  ⟨[(2,1),(3,3)],1,(2,false),(1,false)⟩,
  ⟨[(2,1),(3,4)],2,(2,false),(1,false)⟩,
  ⟨[(2,1),(3,5)],1,(2,false),(1,true)⟩,
  ⟨[(2,2),(3,0)],1,(2,false),(2,true)⟩,
  ⟨[(2,2),(3,1)],0,(2,false),(2,true)⟩,
  ⟨[(2,2),(3,3)],0,(2,false),(2,false)⟩,
  ⟨[(2,2),(3,4)],1,(2,false),(2,false)⟩,
  ⟨[(2,2),(3,5)],2,(2,false),(2,false)⟩,
  ⟨[(2,3),(3,0)],2,(2,false),(3,false)⟩,
  ⟨[(2,3),(3,1)],1,(2,false),(3,true)⟩,
  ⟨[(2,3),(3,2)],0,(2,false),(3,true)⟩,
  ⟨[(2,3),(3,4)],0,(2,false),(3,false)⟩,
  ⟨[(2,3),(3,5)],1,(2,false),(3,false)⟩,
  ⟨[(2,4),(3,0)],1,(2,false),(4,false)⟩,
  ⟨[(2,4),(3,1)],2,(2,false),(4,false)⟩,
  ⟨[(2,4),(3,2)],1,(2,false),(4,true)⟩,
  ⟨[(2,4),(3,3)],0,(2,false),(4,true)⟩,
  ⟨[(2,4),(3,5)],0,(2,false),(4,false)⟩,
  ⟨[(2,5),(3,0)],0,(2,false),(5,false)⟩,
  ⟨[(2,5),(3,1)],1,(2,false),(5,false)⟩,
  ⟨[(2,5),(3,2)],2,(2,false),(5,false)⟩,
  ⟨[(2,5),(3,3)],1,(2,false),(5,true)⟩,
  ⟨[(2,5),(3,4)],0,(2,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_17 : PSlice 0 0 17 pShapes00 :=
  ⟨[
  ⟨[(0,0),(4,1)],0,(0,true),(0,false)⟩,
  ⟨[(0,0),(4,2)],1,(0,true),(0,false)⟩,
  ⟨[(0,0),(4,3)],2,(0,true),(0,false)⟩,
  ⟨[(0,0),(4,4)],1,(0,true),(0,true)⟩,
  ⟨[(0,0),(4,5)],0,(0,true),(0,true)⟩,
  ⟨[(0,1),(4,0)],0,(0,true),(1,true)⟩,
  ⟨[(0,1),(4,2)],0,(0,true),(1,false)⟩,
  ⟨[(0,1),(4,3)],1,(0,true),(1,false)⟩,
  ⟨[(0,1),(4,4)],2,(0,true),(1,false)⟩,
  ⟨[(0,1),(4,5)],1,(0,true),(1,true)⟩,
  ⟨[(0,2),(4,0)],1,(0,true),(2,true)⟩,
  ⟨[(0,2),(4,1)],0,(0,true),(2,true)⟩,
  ⟨[(0,2),(4,3)],0,(0,true),(2,false)⟩,
  ⟨[(0,2),(4,4)],1,(0,true),(2,false)⟩,
  ⟨[(0,2),(4,5)],2,(0,true),(2,false)⟩,
  ⟨[(0,3),(4,0)],2,(0,true),(3,false)⟩,
  ⟨[(0,3),(4,1)],1,(0,true),(3,true)⟩,
  ⟨[(0,3),(4,2)],0,(0,true),(3,true)⟩,
  ⟨[(0,3),(4,4)],0,(0,true),(3,false)⟩,
  ⟨[(0,3),(4,5)],1,(0,true),(3,false)⟩,
  ⟨[(0,4),(4,0)],1,(0,true),(4,false)⟩,
  ⟨[(0,4),(4,1)],2,(0,true),(4,false)⟩,
  ⟨[(0,4),(4,2)],1,(0,true),(4,true)⟩,
  ⟨[(0,4),(4,3)],0,(0,true),(4,true)⟩,
  ⟨[(0,4),(4,5)],0,(0,true),(4,false)⟩,
  ⟨[(0,5),(4,0)],0,(0,true),(5,false)⟩,
  ⟨[(0,5),(4,1)],1,(0,true),(5,false)⟩,
  ⟨[(0,5),(4,2)],2,(0,true),(5,false)⟩,
  ⟨[(0,5),(4,3)],1,(0,true),(5,true)⟩,
  ⟨[(0,5),(4,4)],0,(0,true),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_18 : PSlice 0 0 18 pShapes00 :=
  ⟨[
  ⟨[(1,0),(4,1)],3,(1,true),(0,false)⟩,
  ⟨[(1,0),(4,2)],4,(1,true),(0,false)⟩,
  ⟨[(1,0),(4,3)],5,(1,true),(0,false)⟩,
  ⟨[(1,0),(4,4)],4,(1,true),(0,true)⟩,
  ⟨[(1,0),(4,5)],3,(1,true),(0,true)⟩,
  ⟨[(1,1),(4,0)],3,(1,true),(1,true)⟩,
  ⟨[(1,1),(4,2)],3,(1,true),(1,false)⟩,
  ⟨[(1,1),(4,3)],4,(1,true),(1,false)⟩,
  ⟨[(1,1),(4,4)],5,(1,true),(1,false)⟩,
  ⟨[(1,1),(4,5)],4,(1,true),(1,true)⟩,
  ⟨[(1,2),(4,0)],4,(1,true),(2,true)⟩,
  ⟨[(1,2),(4,1)],3,(1,true),(2,true)⟩,
  ⟨[(1,2),(4,3)],3,(1,true),(2,false)⟩,
  ⟨[(1,2),(4,4)],4,(1,true),(2,false)⟩,
  ⟨[(1,2),(4,5)],5,(1,true),(2,false)⟩,
  ⟨[(1,3),(4,0)],5,(1,true),(3,false)⟩,
  ⟨[(1,3),(4,1)],4,(1,true),(3,true)⟩,
  ⟨[(1,3),(4,2)],3,(1,true),(3,true)⟩,
  ⟨[(1,3),(4,4)],3,(1,true),(3,false)⟩,
  ⟨[(1,3),(4,5)],4,(1,true),(3,false)⟩,
  ⟨[(1,4),(4,0)],4,(1,true),(4,false)⟩,
  ⟨[(1,4),(4,1)],5,(1,true),(4,false)⟩,
  ⟨[(1,4),(4,2)],4,(1,true),(4,true)⟩,
  ⟨[(1,4),(4,3)],3,(1,true),(4,true)⟩,
  ⟨[(1,4),(4,5)],3,(1,true),(4,false)⟩,
  ⟨[(1,5),(4,0)],3,(1,true),(5,false)⟩,
  ⟨[(1,5),(4,1)],4,(1,true),(5,false)⟩,
  ⟨[(1,5),(4,2)],5,(1,true),(5,false)⟩,
  ⟨[(1,5),(4,3)],4,(1,true),(5,true)⟩,
  ⟨[(1,5),(4,4)],3,(1,true),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_20 : PSlice 0 0 20 pShapes00 :=
  ⟨[
  ⟨[(2,0),(4,1)],3,(2,false),(0,false)⟩,
  ⟨[(2,0),(4,2)],4,(2,false),(0,false)⟩,
  ⟨[(2,0),(4,3)],5,(2,false),(0,false)⟩,
  ⟨[(2,0),(4,4)],4,(2,false),(0,true)⟩,
  ⟨[(2,0),(4,5)],3,(2,false),(0,true)⟩,
  ⟨[(2,1),(4,0)],3,(2,false),(1,true)⟩,
  ⟨[(2,1),(4,2)],3,(2,false),(1,false)⟩,
  ⟨[(2,1),(4,3)],4,(2,false),(1,false)⟩,
  ⟨[(2,1),(4,4)],5,(2,false),(1,false)⟩,
  ⟨[(2,1),(4,5)],4,(2,false),(1,true)⟩,
  ⟨[(2,2),(4,0)],4,(2,false),(2,true)⟩,
  ⟨[(2,2),(4,1)],3,(2,false),(2,true)⟩,
  ⟨[(2,2),(4,3)],3,(2,false),(2,false)⟩,
  ⟨[(2,2),(4,4)],4,(2,false),(2,false)⟩,
  ⟨[(2,2),(4,5)],5,(2,false),(2,false)⟩,
  ⟨[(2,3),(4,0)],5,(2,false),(3,false)⟩,
  ⟨[(2,3),(4,1)],4,(2,false),(3,true)⟩,
  ⟨[(2,3),(4,2)],3,(2,false),(3,true)⟩,
  ⟨[(2,3),(4,4)],3,(2,false),(3,false)⟩,
  ⟨[(2,3),(4,5)],4,(2,false),(3,false)⟩,
  ⟨[(2,4),(4,0)],4,(2,false),(4,false)⟩,
  ⟨[(2,4),(4,1)],5,(2,false),(4,false)⟩,
  ⟨[(2,4),(4,2)],4,(2,false),(4,true)⟩,
  ⟨[(2,4),(4,3)],3,(2,false),(4,true)⟩,
  ⟨[(2,4),(4,5)],3,(2,false),(4,false)⟩,
  ⟨[(2,5),(4,0)],3,(2,false),(5,false)⟩,
  ⟨[(2,5),(4,1)],4,(2,false),(5,false)⟩,
  ⟨[(2,5),(4,2)],5,(2,false),(5,false)⟩,
  ⟨[(2,5),(4,3)],4,(2,false),(5,true)⟩,
  ⟨[(2,5),(4,4)],3,(2,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice00_24 : PSlice 0 0 24 pShapes00 :=
  ⟨[
  ⟨[(3,0),(4,1)],0,(3,false),(0,false)⟩,
  ⟨[(3,0),(4,2)],1,(3,false),(0,false)⟩,
  ⟨[(3,0),(4,3)],2,(3,false),(0,false)⟩,
  ⟨[(3,0),(4,4)],1,(3,false),(0,true)⟩,
  ⟨[(3,0),(4,5)],0,(3,false),(0,true)⟩,
  ⟨[(3,1),(4,0)],0,(3,false),(1,true)⟩,
  ⟨[(3,1),(4,2)],0,(3,false),(1,false)⟩,
  ⟨[(3,1),(4,3)],1,(3,false),(1,false)⟩,
  ⟨[(3,1),(4,4)],2,(3,false),(1,false)⟩,
  ⟨[(3,1),(4,5)],1,(3,false),(1,true)⟩,
  ⟨[(3,2),(4,0)],1,(3,false),(2,true)⟩,
  ⟨[(3,2),(4,1)],0,(3,false),(2,true)⟩,
  ⟨[(3,2),(4,3)],0,(3,false),(2,false)⟩,
  ⟨[(3,2),(4,4)],1,(3,false),(2,false)⟩,
  ⟨[(3,2),(4,5)],2,(3,false),(2,false)⟩,
  ⟨[(3,3),(4,0)],2,(3,false),(3,false)⟩,
  ⟨[(3,3),(4,1)],1,(3,false),(3,true)⟩,
  ⟨[(3,3),(4,2)],0,(3,false),(3,true)⟩,
  ⟨[(3,3),(4,4)],0,(3,false),(3,false)⟩,
  ⟨[(3,3),(4,5)],1,(3,false),(3,false)⟩,
  ⟨[(3,4),(4,0)],1,(3,false),(4,false)⟩,
  ⟨[(3,4),(4,1)],2,(3,false),(4,false)⟩,
  ⟨[(3,4),(4,2)],1,(3,false),(4,true)⟩,
  ⟨[(3,4),(4,3)],0,(3,false),(4,true)⟩,
  ⟨[(3,4),(4,5)],0,(3,false),(4,false)⟩,
  ⟨[(3,5),(4,0)],0,(3,false),(5,false)⟩,
  ⟨[(3,5),(4,1)],1,(3,false),(5,false)⟩,
  ⟨[(3,5),(4,2)],2,(3,false),(5,false)⟩,
  ⟨[(3,5),(4,3)],1,(3,false),(5,true)⟩,
  ⟨[(3,5),(4,4)],0,(3,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSlices00 : ∀ m : Fin 32, Nonempty (PSlice 0 0 m pShapes00) := by
  intro m
  fin_cases m
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice00_3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice00_5⟩
  · exact ⟨pSlice00_6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice00_9⟩
  · exact ⟨pSlice00_10⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice00_12⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice00_17⟩
  · exact ⟨pSlice00_18⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice00_20⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice00_24⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_0_0 : OSlice 0 0 (pShapes00 0) 0 :=
  ⟨[
  ⟨[(2,0),(3,1),(4,2)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,3)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,4)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,5)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,6)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,1)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(1,false)⟩,
  ⟨[(2,0),(3,2),(4,3)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(3,true)⟩,
  ⟨[(2,0),(3,2),(4,4)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,5)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,6)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,3),(4,1)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(1,false)⟩,
  ⟨[(2,0),(3,3),(4,2)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(2,false)⟩,
  ⟨[(2,0),(3,3),(4,4)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(4,true)⟩,
  ⟨[(2,0),(3,3),(4,5)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(5,true)⟩,
  ⟨[(2,0),(3,3),(4,6)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,4),(4,1)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,4),(4,2)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(2,false)⟩,
  ⟨[(2,0),(3,4),(4,3)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(3,false)⟩,
  ⟨[(2,0),(3,4),(4,5)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(5,true)⟩,
  ⟨[(2,0),(3,4),(4,6)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(6,true)⟩,
  ⟨[(2,0),(3,5),(4,1)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,2)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,3)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,4)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(4,false)⟩,
  ⟨[(2,0),(3,5),(4,6)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(6,true)⟩,
  ⟨[(2,0),(3,6),(4,1)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,2)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,3)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,4)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,5)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_0_1 : OSlice 0 0 (pShapes00 0) 1 :=
  ⟨[
  ⟨[(2,1),(3,0),(4,2)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,3)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,4)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,5)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,6)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,2),(4,0)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,3)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,4)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,5)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,6)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,0)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,2)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(2,false)⟩,
  ⟨[(2,1),(3,3),(4,4)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(4,true)⟩,
  ⟨[(2,1),(3,3),(4,5)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,6)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,4),(4,0)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,4),(4,2)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(2,false)⟩,
  ⟨[(2,1),(3,4),(4,3)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(3,false)⟩,
  ⟨[(2,1),(3,4),(4,5)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(5,true)⟩,
  ⟨[(2,1),(3,4),(4,6)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(6,true)⟩,
  ⟨[(2,1),(3,5),(4,0)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(0,true)⟩,
  ⟨[(2,1),(3,5),(4,2)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,5),(4,3)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(3,false)⟩,
  ⟨[(2,1),(3,5),(4,4)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(4,false)⟩,
  ⟨[(2,1),(3,5),(4,6)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(6,true)⟩,
  ⟨[(2,1),(3,6),(4,0)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(0,true)⟩,
  ⟨[(2,1),(3,6),(4,2)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,6),(4,3)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,6),(4,4)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,6),(4,5)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_0_2 : OSlice 0 0 (pShapes00 0) 2 :=
  ⟨[
  ⟨[(2,2),(3,0),(4,1)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(1,true)⟩,
  ⟨[(2,2),(3,0),(4,3)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,4)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,5)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,6)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(6,false)⟩,
  ⟨[(2,2),(3,1),(4,0)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,3)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,4)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,5)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,6)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,3),(4,0)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,1)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,4)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,5)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,6)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,0)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,1)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,3)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(3,false)⟩,
  ⟨[(2,2),(3,4),(4,5)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(5,true)⟩,
  ⟨[(2,2),(3,4),(4,6)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,5),(4,0)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(0,true)⟩,
  ⟨[(2,2),(3,5),(4,1)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,5),(4,3)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(3,false)⟩,
  ⟨[(2,2),(3,5),(4,4)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(4,false)⟩,
  ⟨[(2,2),(3,5),(4,6)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(6,true)⟩,
  ⟨[(2,2),(3,6),(4,0)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(0,true)⟩,
  ⟨[(2,2),(3,6),(4,1)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(1,true)⟩,
  ⟨[(2,2),(3,6),(4,3)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,6),(4,4)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(4,false)⟩,
  ⟨[(2,2),(3,6),(4,5)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_0_3 : OSlice 0 0 (pShapes00 0) 3 :=
  ⟨[
  ⟨[(2,3),(3,0),(4,1)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(1,true)⟩,
  ⟨[(2,3),(3,0),(4,2)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(2,true)⟩,
  ⟨[(2,3),(3,0),(4,4)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,0),(4,5)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(5,false)⟩,
  ⟨[(2,3),(3,0),(4,6)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(6,false)⟩,
  ⟨[(2,3),(3,1),(4,0)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(0,false)⟩,
  ⟨[(2,3),(3,1),(4,2)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(2,true)⟩,
  ⟨[(2,3),(3,1),(4,4)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,1),(4,5)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,1),(4,6)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,0)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,1)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,4)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,5)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,6)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,4),(4,0)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,1)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,2)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,5)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,6)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,0)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,1)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,2)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,4)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(4,false)⟩,
  ⟨[(2,3),(3,5),(4,6)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(6,true)⟩,
  ⟨[(2,3),(3,6),(4,0)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(0,true)⟩,
  ⟨[(2,3),(3,6),(4,1)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(1,true)⟩,
  ⟨[(2,3),(3,6),(4,2)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,6),(4,4)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(4,false)⟩,
  ⟨[(2,3),(3,6),(4,5)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_0_4 : OSlice 0 0 (pShapes00 0) 4 :=
  ⟨[
  ⟨[(2,4),(3,0),(4,1)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(1,true)⟩,
  ⟨[(2,4),(3,0),(4,2)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(2,true)⟩,
  ⟨[(2,4),(3,0),(4,3)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,0),(4,5)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(5,false)⟩,
  ⟨[(2,4),(3,0),(4,6)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(6,false)⟩,
  ⟨[(2,4),(3,1),(4,0)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(0,false)⟩,
  ⟨[(2,4),(3,1),(4,2)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(2,true)⟩,
  ⟨[(2,4),(3,1),(4,3)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(3,true)⟩,
  ⟨[(2,4),(3,1),(4,5)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,1),(4,6)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(6,false)⟩,
  ⟨[(2,4),(3,2),(4,0)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,2),(4,1)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(1,false)⟩,
  ⟨[(2,4),(3,2),(4,3)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(3,true)⟩,
  ⟨[(2,4),(3,2),(4,5)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,2),(4,6)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,0)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,1)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,2)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,5)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,6)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,5),(4,0)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,1)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,2)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,3)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,6)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,0)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(0,true)⟩,
  ⟨[(2,4),(3,6),(4,1)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,2)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,3)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,5)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_0_5 : OSlice 0 0 (pShapes00 0) 5 :=
  ⟨[
  ⟨[(2,5),(3,0),(4,1)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(1,true)⟩,
  ⟨[(2,5),(3,0),(4,2)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,3)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,4)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,6)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(6,false)⟩,
  ⟨[(2,5),(3,1),(4,0)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,1),(4,2)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(2,true)⟩,
  ⟨[(2,5),(3,1),(4,3)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(3,true)⟩,
  ⟨[(2,5),(3,1),(4,4)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,1),(4,6)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(6,false)⟩,
  ⟨[(2,5),(3,2),(4,0)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,1)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(1,false)⟩,
  ⟨[(2,5),(3,2),(4,3)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(3,true)⟩,
  ⟨[(2,5),(3,2),(4,4)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(4,true)⟩,
  ⟨[(2,5),(3,2),(4,6)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,0)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,1)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,2)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(2,false)⟩,
  ⟨[(2,5),(3,3),(4,4)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(4,true)⟩,
  ⟨[(2,5),(3,3),(4,6)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,0)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,1)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,2)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,3)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,6)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,6),(4,0)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,1)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,2)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,3)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,4)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_0_6 : OSlice 0 0 (pShapes00 0) 6 :=
  ⟨[
  ⟨[(2,6),(3,0),(4,1)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,2)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,3)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,4)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,5)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,1),(4,0)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,1),(4,2)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(2,true)⟩,
  ⟨[(2,6),(3,1),(4,3)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,1),(4,4)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,1),(4,5)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,2),(4,0)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(0,false)⟩,
  ⟨[(2,6),(3,2),(4,1)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(1,false)⟩,
  ⟨[(2,6),(3,2),(4,3)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(3,true)⟩,
  ⟨[(2,6),(3,2),(4,4)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(4,true)⟩,
  ⟨[(2,6),(3,2),(4,5)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,3),(4,0)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,3),(4,1)],[(2,0),(3,2),(4,5)],(1,true),(1,true),(1,false)⟩,
  ⟨[(2,6),(3,3),(4,2)],[(2,0),(3,1),(4,4)],(1,true),(1,true),(2,false)⟩,
  ⟨[(2,6),(3,3),(4,4)],[(2,0),(3,1),(4,5)],(1,true),(1,true),(4,true)⟩,
  ⟨[(2,6),(3,3),(4,5)],[(2,0),(3,2),(4,6)],(1,true),(1,true),(5,true)⟩,
  ⟨[(2,6),(3,4),(4,0)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,4),(4,1)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,4),(4,2)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,4),(4,3)],[(2,0),(3,1),(4,3)],(1,true),(1,true),(3,false)⟩,
  ⟨[(2,6),(3,4),(4,5)],[(2,0),(3,1),(4,6)],(1,true),(1,true),(5,true)⟩,
  ⟨[(2,6),(3,5),(4,0)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,1)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,2)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,3)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,4)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(6,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices00_0 : ∀ z : Fin 7, Nonempty (OSlice 0 0 (pShapes00 0) z) := by
  intro t
  fin_cases t
  · exact ⟨oSlice00_0_0⟩
  · exact ⟨oSlice00_0_1⟩
  · exact ⟨oSlice00_0_2⟩
  · exact ⟨oSlice00_0_3⟩
  · exact ⟨oSlice00_0_4⟩
  · exact ⟨oSlice00_0_5⟩
  · exact ⟨oSlice00_0_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_1_0 : OSlice 0 0 (pShapes00 1) 0 :=
  ⟨[
  ⟨[(2,0),(3,1),(4,2)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,3)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,4)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,5)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,6)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,1)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(1,false)⟩,
  ⟨[(2,0),(3,2),(4,3)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,0),(3,2),(4,4)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,5)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,6)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,3),(4,1)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(1,false)⟩,
  ⟨[(2,0),(3,3),(4,2)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(2,false)⟩,
  ⟨[(2,0),(3,3),(4,4)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(4,true)⟩,
  ⟨[(2,0),(3,3),(4,5)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(5,true)⟩,
  ⟨[(2,0),(3,3),(4,6)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,4),(4,1)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,4),(4,2)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(2,false)⟩,
  ⟨[(2,0),(3,4),(4,3)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(3,false)⟩,
  ⟨[(2,0),(3,4),(4,5)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(5,true)⟩,
  ⟨[(2,0),(3,4),(4,6)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(6,true)⟩,
  ⟨[(2,0),(3,5),(4,1)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,2)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,3)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,4)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(4,false)⟩,
  ⟨[(2,0),(3,5),(4,6)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(6,true)⟩,
  ⟨[(2,0),(3,6),(4,1)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,2)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,3)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,4)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,5)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_1_1 : OSlice 0 0 (pShapes00 1) 1 :=
  ⟨[
  ⟨[(2,1),(3,0),(4,2)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,3)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,4)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,5)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,6)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,2),(4,0)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,3)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,4)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,5)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,6)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,0)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,2)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(2,false)⟩,
  ⟨[(2,1),(3,3),(4,4)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(4,true)⟩,
  ⟨[(2,1),(3,3),(4,5)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,6)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,4),(4,0)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,4),(4,2)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(2,false)⟩,
  ⟨[(2,1),(3,4),(4,3)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(3,false)⟩,
  ⟨[(2,1),(3,4),(4,5)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(5,true)⟩,
  ⟨[(2,1),(3,4),(4,6)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(6,true)⟩,
  ⟨[(2,1),(3,5),(4,0)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(0,true)⟩,
  ⟨[(2,1),(3,5),(4,2)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,5),(4,3)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(3,false)⟩,
  ⟨[(2,1),(3,5),(4,4)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(4,false)⟩,
  ⟨[(2,1),(3,5),(4,6)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(6,true)⟩,
  ⟨[(2,1),(3,6),(4,0)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(0,true)⟩,
  ⟨[(2,1),(3,6),(4,2)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,6),(4,3)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,6),(4,4)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,6),(4,5)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_1_2 : OSlice 0 0 (pShapes00 1) 2 :=
  ⟨[
  ⟨[(2,2),(3,0),(4,1)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(1,true)⟩,
  ⟨[(2,2),(3,0),(4,3)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,4)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,5)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,6)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(6,false)⟩,
  ⟨[(2,2),(3,1),(4,0)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,3)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,4)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,5)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,6)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,3),(4,0)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,1)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,4)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,5)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,6)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,0)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,1)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,3)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(3,false)⟩,
  ⟨[(2,2),(3,4),(4,5)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(5,true)⟩,
  ⟨[(2,2),(3,4),(4,6)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,5),(4,0)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(0,true)⟩,
  ⟨[(2,2),(3,5),(4,1)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,5),(4,3)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(3,false)⟩,
  ⟨[(2,2),(3,5),(4,4)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(4,false)⟩,
  ⟨[(2,2),(3,5),(4,6)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(6,true)⟩,
  ⟨[(2,2),(3,6),(4,0)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(0,true)⟩,
  ⟨[(2,2),(3,6),(4,1)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(1,true)⟩,
  ⟨[(2,2),(3,6),(4,3)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,6),(4,4)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(4,false)⟩,
  ⟨[(2,2),(3,6),(4,5)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_1_3 : OSlice 0 0 (pShapes00 1) 3 :=
  ⟨[
  ⟨[(2,3),(3,0),(4,1)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(1,true)⟩,
  ⟨[(2,3),(3,0),(4,2)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(2,true)⟩,
  ⟨[(2,3),(3,0),(4,4)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,0),(4,5)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(5,false)⟩,
  ⟨[(2,3),(3,0),(4,6)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(6,false)⟩,
  ⟨[(2,3),(3,1),(4,0)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,3),(3,1),(4,2)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(2,true)⟩,
  ⟨[(2,3),(3,1),(4,4)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,1),(4,5)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,1),(4,6)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,0)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,1)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,4)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,5)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,6)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,4),(4,0)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,1)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,2)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,5)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,6)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,0)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,1)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,2)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,4)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(4,false)⟩,
  ⟨[(2,3),(3,5),(4,6)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(6,true)⟩,
  ⟨[(2,3),(3,6),(4,0)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(0,true)⟩,
  ⟨[(2,3),(3,6),(4,1)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(1,true)⟩,
  ⟨[(2,3),(3,6),(4,2)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,6),(4,4)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(4,false)⟩,
  ⟨[(2,3),(3,6),(4,5)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_1_4 : OSlice 0 0 (pShapes00 1) 4 :=
  ⟨[
  ⟨[(2,4),(3,0),(4,1)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(1,true)⟩,
  ⟨[(2,4),(3,0),(4,2)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(2,true)⟩,
  ⟨[(2,4),(3,0),(4,3)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,0),(4,5)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(5,false)⟩,
  ⟨[(2,4),(3,0),(4,6)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(6,false)⟩,
  ⟨[(2,4),(3,1),(4,0)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,4),(3,1),(4,2)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(2,true)⟩,
  ⟨[(2,4),(3,1),(4,3)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,4),(3,1),(4,5)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,1),(4,6)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(6,false)⟩,
  ⟨[(2,4),(3,2),(4,0)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,2),(4,1)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(1,false)⟩,
  ⟨[(2,4),(3,2),(4,3)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,4),(3,2),(4,5)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,2),(4,6)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,0)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,1)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,2)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,5)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,6)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,5),(4,0)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,1)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,2)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,3)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,6)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,0)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(0,true)⟩,
  ⟨[(2,4),(3,6),(4,1)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,2)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,3)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,5)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_1_5 : OSlice 0 0 (pShapes00 1) 5 :=
  ⟨[
  ⟨[(2,5),(3,0),(4,1)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(1,true)⟩,
  ⟨[(2,5),(3,0),(4,2)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,3)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,4)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,6)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(6,false)⟩,
  ⟨[(2,5),(3,1),(4,0)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,1),(4,2)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(2,true)⟩,
  ⟨[(2,5),(3,1),(4,3)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,5),(3,1),(4,4)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,1),(4,6)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(6,false)⟩,
  ⟨[(2,5),(3,2),(4,0)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,1)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(1,false)⟩,
  ⟨[(2,5),(3,2),(4,3)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,5),(3,2),(4,4)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(4,true)⟩,
  ⟨[(2,5),(3,2),(4,6)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,0)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,1)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,2)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(2,false)⟩,
  ⟨[(2,5),(3,3),(4,4)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(4,true)⟩,
  ⟨[(2,5),(3,3),(4,6)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,0)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,1)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,2)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,3)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,6)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,6),(4,0)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,1)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,2)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,3)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,4)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_1_6 : OSlice 0 0 (pShapes00 1) 6 :=
  ⟨[
  ⟨[(2,6),(3,0),(4,1)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,2)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,3)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,4)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,5)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,1),(4,0)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,1),(4,2)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(2,true)⟩,
  ⟨[(2,6),(3,1),(4,3)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,1),(4,4)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,1),(4,5)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,2),(4,0)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(3,2),(4,1)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(1,false)⟩,
  ⟨[(2,6),(3,2),(4,3)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,6),(3,2),(4,4)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(4,true)⟩,
  ⟨[(2,6),(3,2),(4,5)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,3),(4,0)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,3),(4,1)],[(2,0),(3,2),(4,5)],(1,true),(2,true),(1,false)⟩,
  ⟨[(2,6),(3,3),(4,2)],[(2,0),(3,1),(4,4)],(1,true),(2,true),(2,false)⟩,
  ⟨[(2,6),(3,3),(4,4)],[(2,0),(3,1),(4,5)],(1,true),(2,true),(4,true)⟩,
  ⟨[(2,6),(3,3),(4,5)],[(2,0),(3,2),(4,6)],(1,true),(2,true),(5,true)⟩,
  ⟨[(2,6),(3,4),(4,0)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,4),(4,1)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,4),(4,2)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,4),(4,3)],[(2,0),(3,1),(4,3)],(1,true),(2,true),(3,false)⟩,
  ⟨[(2,6),(3,4),(4,5)],[(2,0),(3,1),(4,6)],(1,true),(2,true),(5,true)⟩,
  ⟨[(2,6),(3,5),(4,0)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,1)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,2)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,3)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,4)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(6,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices00_1 : ∀ z : Fin 7, Nonempty (OSlice 0 0 (pShapes00 1) z) := by
  intro t
  fin_cases t
  · exact ⟨oSlice00_1_0⟩
  · exact ⟨oSlice00_1_1⟩
  · exact ⟨oSlice00_1_2⟩
  · exact ⟨oSlice00_1_3⟩
  · exact ⟨oSlice00_1_4⟩
  · exact ⟨oSlice00_1_5⟩
  · exact ⟨oSlice00_1_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_2_0 : OSlice 0 0 (pShapes00 2) 0 :=
  ⟨[
  ⟨[(2,0),(3,1),(4,2)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,3)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,4)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,5)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,6)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,1)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(1,false)⟩,
  ⟨[(2,0),(3,2),(4,3)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,0),(3,2),(4,4)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,5)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,6)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,3),(4,1)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(1,false)⟩,
  ⟨[(2,0),(3,3),(4,2)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(2,false)⟩,
  ⟨[(2,0),(3,3),(4,4)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(4,true)⟩,
  ⟨[(2,0),(3,3),(4,5)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(5,true)⟩,
  ⟨[(2,0),(3,3),(4,6)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,0),(3,4),(4,1)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,4),(4,2)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(2,false)⟩,
  ⟨[(2,0),(3,4),(4,3)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(3,false)⟩,
  ⟨[(2,0),(3,4),(4,5)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(5,true)⟩,
  ⟨[(2,0),(3,4),(4,6)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(6,true)⟩,
  ⟨[(2,0),(3,5),(4,1)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,2)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,3)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,4)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(4,false)⟩,
  ⟨[(2,0),(3,5),(4,6)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(6,true)⟩,
  ⟨[(2,0),(3,6),(4,1)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,2)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,3)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,4)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(2,0),(3,6),(4,5)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_2_1 : OSlice 0 0 (pShapes00 2) 1 :=
  ⟨[
  ⟨[(2,1),(3,0),(4,2)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,3)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,4)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,5)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,6)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,2),(4,0)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,3)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,4)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,5)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,6)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,0)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,2)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(2,false)⟩,
  ⟨[(2,1),(3,3),(4,4)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(4,true)⟩,
  ⟨[(2,1),(3,3),(4,5)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,6)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,4),(4,0)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(2,1),(3,4),(4,2)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(2,false)⟩,
  ⟨[(2,1),(3,4),(4,3)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(3,false)⟩,
  ⟨[(2,1),(3,4),(4,5)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(5,true)⟩,
  ⟨[(2,1),(3,4),(4,6)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(6,true)⟩,
  ⟨[(2,1),(3,5),(4,0)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(0,true)⟩,
  ⟨[(2,1),(3,5),(4,2)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,5),(4,3)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(3,false)⟩,
  ⟨[(2,1),(3,5),(4,4)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(4,false)⟩,
  ⟨[(2,1),(3,5),(4,6)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(6,true)⟩,
  ⟨[(2,1),(3,6),(4,0)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(0,true)⟩,
  ⟨[(2,1),(3,6),(4,2)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,6),(4,3)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,6),(4,4)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(2,1),(3,6),(4,5)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_2_2 : OSlice 0 0 (pShapes00 2) 2 :=
  ⟨[
  ⟨[(2,2),(3,0),(4,1)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(1,true)⟩,
  ⟨[(2,2),(3,0),(4,3)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,4)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,5)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,6)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(6,false)⟩,
  ⟨[(2,2),(3,1),(4,0)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,3)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,4)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,5)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,6)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,3),(4,0)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,1)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,4)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,5)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,6)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,0)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,1)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,3)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(3,false)⟩,
  ⟨[(2,2),(3,4),(4,5)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(5,true)⟩,
  ⟨[(2,2),(3,4),(4,6)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,5),(4,0)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(0,true)⟩,
  ⟨[(2,2),(3,5),(4,1)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(2,2),(3,5),(4,3)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(3,false)⟩,
  ⟨[(2,2),(3,5),(4,4)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(4,false)⟩,
  ⟨[(2,2),(3,5),(4,6)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(6,true)⟩,
  ⟨[(2,2),(3,6),(4,0)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(0,true)⟩,
  ⟨[(2,2),(3,6),(4,1)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(1,true)⟩,
  ⟨[(2,2),(3,6),(4,3)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(2,2),(3,6),(4,4)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(4,false)⟩,
  ⟨[(2,2),(3,6),(4,5)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_2_3 : OSlice 0 0 (pShapes00 2) 3 :=
  ⟨[
  ⟨[(2,3),(3,0),(4,1)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(1,true)⟩,
  ⟨[(2,3),(3,0),(4,2)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(2,true)⟩,
  ⟨[(2,3),(3,0),(4,4)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,0),(4,5)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(5,false)⟩,
  ⟨[(2,3),(3,0),(4,6)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(6,false)⟩,
  ⟨[(2,3),(3,1),(4,0)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,3),(3,1),(4,2)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(2,true)⟩,
  ⟨[(2,3),(3,1),(4,4)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,1),(4,5)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,1),(4,6)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,0)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,1)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,4)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,5)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,6)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,3),(3,4),(4,0)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,1)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,2)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,5)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,6)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,0)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,1)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,2)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,4)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(4,false)⟩,
  ⟨[(2,3),(3,5),(4,6)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(6,true)⟩,
  ⟨[(2,3),(3,6),(4,0)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(0,true)⟩,
  ⟨[(2,3),(3,6),(4,1)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(1,true)⟩,
  ⟨[(2,3),(3,6),(4,2)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(2,3),(3,6),(4,4)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(4,false)⟩,
  ⟨[(2,3),(3,6),(4,5)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_2_4 : OSlice 0 0 (pShapes00 2) 4 :=
  ⟨[
  ⟨[(2,4),(3,0),(4,1)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(1,true)⟩,
  ⟨[(2,4),(3,0),(4,2)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(2,true)⟩,
  ⟨[(2,4),(3,0),(4,3)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,0),(4,5)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(5,false)⟩,
  ⟨[(2,4),(3,0),(4,6)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(6,false)⟩,
  ⟨[(2,4),(3,1),(4,0)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,4),(3,1),(4,2)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(2,true)⟩,
  ⟨[(2,4),(3,1),(4,3)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,4),(3,1),(4,5)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,1),(4,6)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(6,false)⟩,
  ⟨[(2,4),(3,2),(4,0)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,2),(4,1)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(1,false)⟩,
  ⟨[(2,4),(3,2),(4,3)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,4),(3,2),(4,5)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,2),(4,6)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,0)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,1)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,2)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,5)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,6)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(2,4),(3,5),(4,0)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,1)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,2)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,3)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,6)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,0)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(0,true)⟩,
  ⟨[(2,4),(3,6),(4,1)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,2)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,3)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(2,4),(3,6),(4,5)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_2_5 : OSlice 0 0 (pShapes00 2) 5 :=
  ⟨[
  ⟨[(2,5),(3,0),(4,1)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(1,true)⟩,
  ⟨[(2,5),(3,0),(4,2)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,3)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,4)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,6)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(6,false)⟩,
  ⟨[(2,5),(3,1),(4,0)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,5),(3,1),(4,2)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(2,true)⟩,
  ⟨[(2,5),(3,1),(4,3)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,5),(3,1),(4,4)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,1),(4,6)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(6,false)⟩,
  ⟨[(2,5),(3,2),(4,0)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,1)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(1,false)⟩,
  ⟨[(2,5),(3,2),(4,3)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,5),(3,2),(4,4)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(4,true)⟩,
  ⟨[(2,5),(3,2),(4,6)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,0)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,1)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,2)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(2,false)⟩,
  ⟨[(2,5),(3,3),(4,4)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(4,true)⟩,
  ⟨[(2,5),(3,3),(4,6)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,0)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,1)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,2)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,3)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,6)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(2,5),(3,6),(4,0)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,1)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,2)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,3)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(2,5),(3,6),(4,4)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_2_6 : OSlice 0 0 (pShapes00 2) 6 :=
  ⟨[
  ⟨[(2,6),(3,0),(4,1)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,2)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,3)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,4)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,0),(4,5)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,1),(4,0)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,6),(3,1),(4,2)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(2,true)⟩,
  ⟨[(2,6),(3,1),(4,3)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,1),(4,4)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,1),(4,5)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,2),(4,0)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,6),(3,2),(4,1)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(1,false)⟩,
  ⟨[(2,6),(3,2),(4,3)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,6),(3,2),(4,4)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(4,true)⟩,
  ⟨[(2,6),(3,2),(4,5)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(2,6),(3,3),(4,0)],[(2,0),(3,3),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,3),(4,1)],[(2,0),(3,2),(4,5)],(1,true),(3,false),(1,false)⟩,
  ⟨[(2,6),(3,3),(4,2)],[(2,0),(3,1),(4,4)],(1,true),(3,false),(2,false)⟩,
  ⟨[(2,6),(3,3),(4,4)],[(2,0),(3,1),(4,5)],(1,true),(3,false),(4,true)⟩,
  ⟨[(2,6),(3,3),(4,5)],[(2,0),(3,2),(4,6)],(1,true),(3,false),(5,true)⟩,
  ⟨[(2,6),(3,4),(4,0)],[(2,0),(3,2),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,4),(4,1)],[(2,0),(3,2),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,4),(4,2)],[(2,0),(3,2),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,4),(4,3)],[(2,0),(3,1),(4,3)],(1,true),(3,false),(3,false)⟩,
  ⟨[(2,6),(3,4),(4,5)],[(2,0),(3,1),(4,6)],(1,true),(3,false),(5,true)⟩,
  ⟨[(2,6),(3,5),(4,0)],[(2,0),(3,1),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,1)],[(2,0),(3,1),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,2)],[(2,0),(3,1),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,3)],[(2,0),(3,1),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(2,6),(3,5),(4,4)],[(2,0),(3,1),(4,2)],(0,false),(0,false),(6,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices00_2 : ∀ z : Fin 7, Nonempty (OSlice 0 0 (pShapes00 2) z) := by
  intro t
  fin_cases t
  · exact ⟨oSlice00_2_0⟩
  · exact ⟨oSlice00_2_1⟩
  · exact ⟨oSlice00_2_2⟩
  · exact ⟨oSlice00_2_3⟩
  · exact ⟨oSlice00_2_4⟩
  · exact ⟨oSlice00_2_5⟩
  · exact ⟨oSlice00_2_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_3_0 : OSlice 0 0 (pShapes00 3) 0 :=
  ⟨[
  ⟨[(1,0),(3,1),(4,2)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,3)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,4)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,5)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,6)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,1)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,3)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,4)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,5)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,6)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(0,true)⟩,
  ⟨[(1,0),(3,3),(4,1)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(0,false)⟩,
  ⟨[(1,0),(3,3),(4,2)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(0,false)⟩,
  ⟨[(1,0),(3,3),(4,4)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,3),(4,5)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(0,true)⟩,
  ⟨[(1,0),(3,3),(4,6)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(0,true)⟩,
  ⟨[(1,0),(3,4),(4,1)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(0,false)⟩,
  ⟨[(1,0),(3,4),(4,2)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(0,false)⟩,
  ⟨[(1,0),(3,4),(4,3)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,4),(4,5)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(0,true)⟩,
  ⟨[(1,0),(3,4),(4,6)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,1)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(0,false)⟩,
  ⟨[(1,0),(3,5),(4,2)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,3)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,4)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,6)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,1)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,2)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,3)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,4)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,5)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_3_1 : OSlice 0 0 (pShapes00 3) 1 :=
  ⟨[
  ⟨[(1,1),(3,0),(4,2)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,3)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,4)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,5)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,6)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,2),(4,0)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,3)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,4)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,5)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,6)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,0)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(1,true)⟩,
  ⟨[(1,1),(3,3),(4,2)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,4)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,5)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,6)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,0)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(1,true)⟩,
  ⟨[(1,1),(3,4),(4,2)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,3)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,5)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,6)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(1,true)⟩,
  ⟨[(1,1),(3,5),(4,0)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(1,true)⟩,
  ⟨[(1,1),(3,5),(4,2)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(1,false)⟩,
  ⟨[(1,1),(3,5),(4,3)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(1,false)⟩,
  ⟨[(1,1),(3,5),(4,4)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,5),(4,6)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,0)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,2)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(1,false)⟩,
  ⟨[(1,1),(3,6),(4,3)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,4)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,5)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(1,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_3_2 : OSlice 0 0 (pShapes00 3) 2 :=
  ⟨[
  ⟨[(1,2),(3,0),(4,1)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(2,true)⟩,
  ⟨[(1,2),(3,0),(4,3)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(2,false)⟩,
  ⟨[(1,2),(3,0),(4,4)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,0),(4,5)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,0),(4,6)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,0)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,3)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,4)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,5)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,6)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,3),(4,0)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,1)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,4)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,5)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,6)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,0)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,1)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(2,true)⟩,
  ⟨[(1,2),(3,4),(4,3)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,5)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,6)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,5),(4,0)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(2,true)⟩,
  ⟨[(1,2),(3,5),(4,1)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(2,true)⟩,
  ⟨[(1,2),(3,5),(4,3)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(2,false)⟩,
  ⟨[(1,2),(3,5),(4,4)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(2,false)⟩,
  ⟨[(1,2),(3,5),(4,6)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,6),(4,0)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(2,true)⟩,
  ⟨[(1,2),(3,6),(4,1)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(2,true)⟩,
  ⟨[(1,2),(3,6),(4,3)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(2,false)⟩,
  ⟨[(1,2),(3,6),(4,4)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(2,false)⟩,
  ⟨[(1,2),(3,6),(4,5)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(2,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_3_3 : OSlice 0 0 (pShapes00 3) 3 :=
  ⟨[
  ⟨[(1,3),(3,0),(4,1)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(3,true)⟩,
  ⟨[(1,3),(3,0),(4,2)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(3,true)⟩,
  ⟨[(1,3),(3,0),(4,4)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(3,false)⟩,
  ⟨[(1,3),(3,0),(4,5)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(3,false)⟩,
  ⟨[(1,3),(3,0),(4,6)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,0)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,2)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,4)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(3,false)⟩,
  ⟨[(1,3),(3,1),(4,5)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,6)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,0)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,1)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,4)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,5)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,6)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,4),(4,0)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,1)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,2)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,5)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,6)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,0)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,1)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,2)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(3,true)⟩,
  ⟨[(1,3),(3,5),(4,4)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,6)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,6),(4,0)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,6),(4,1)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(3,true)⟩,
  ⟨[(1,3),(3,6),(4,2)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(3,true)⟩,
  ⟨[(1,3),(3,6),(4,4)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(3,false)⟩,
  ⟨[(1,3),(3,6),(4,5)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(3,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_3_4 : OSlice 0 0 (pShapes00 3) 4 :=
  ⟨[
  ⟨[(1,4),(3,0),(4,1)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,0),(4,2)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(4,true)⟩,
  ⟨[(1,4),(3,0),(4,3)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(4,true)⟩,
  ⟨[(1,4),(3,0),(4,5)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(4,false)⟩,
  ⟨[(1,4),(3,0),(4,6)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(4,false)⟩,
  ⟨[(1,4),(3,1),(4,0)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,1),(4,2)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(4,true)⟩,
  ⟨[(1,4),(3,1),(4,3)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(4,true)⟩,
  ⟨[(1,4),(3,1),(4,5)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(4,false)⟩,
  ⟨[(1,4),(3,1),(4,6)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(4,false)⟩,
  ⟨[(1,4),(3,2),(4,0)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,2),(4,1)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,2),(4,3)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(4,true)⟩,
  ⟨[(1,4),(3,2),(4,5)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(4,false)⟩,
  ⟨[(1,4),(3,2),(4,6)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,0)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,1)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,2)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,5)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,6)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,5),(4,0)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,1)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,2)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,3)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,6)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,0)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,1)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,2)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,3)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(4,true)⟩,
  ⟨[(1,4),(3,6),(4,5)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(4,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_3_5 : OSlice 0 0 (pShapes00 3) 5 :=
  ⟨[
  ⟨[(1,5),(3,0),(4,1)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,0),(4,2)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,0),(4,3)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,0),(4,4)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(5,true)⟩,
  ⟨[(1,5),(3,0),(4,6)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(5,false)⟩,
  ⟨[(1,5),(3,1),(4,0)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(5,false)⟩,
  ⟨[(1,5),(3,1),(4,2)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,1),(4,3)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(5,true)⟩,
  ⟨[(1,5),(3,1),(4,4)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(5,true)⟩,
  ⟨[(1,5),(3,1),(4,6)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(5,false)⟩,
  ⟨[(1,5),(3,2),(4,0)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(5,false)⟩,
  ⟨[(1,5),(3,2),(4,1)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,2),(4,3)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(5,true)⟩,
  ⟨[(1,5),(3,2),(4,4)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(5,true)⟩,
  ⟨[(1,5),(3,2),(4,6)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(5,false)⟩,
  ⟨[(1,5),(3,3),(4,0)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,1)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,2)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,4)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,6)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(5,false)⟩,
  ⟨[(1,5),(3,4),(4,0)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,1)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,2)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,3)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,6)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,6),(4,0)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,1)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,2)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,3)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,4)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_3_6 : OSlice 0 0 (pShapes00 3) 6 :=
  ⟨[
  ⟨[(1,6),(3,0),(4,1)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,2)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,3)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,4)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,5)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,0)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,2)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,3)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,4)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,5)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(6,true)⟩,
  ⟨[(1,6),(3,2),(4,0)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(6,false)⟩,
  ⟨[(1,6),(3,2),(4,1)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(6,false)⟩,
  ⟨[(1,6),(3,2),(4,3)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,2),(4,4)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(6,true)⟩,
  ⟨[(1,6),(3,2),(4,5)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(6,true)⟩,
  ⟨[(1,6),(3,3),(4,0)],[(1,0),(3,1),(4,4)],(2,true),(1,true),(6,false)⟩,
  ⟨[(1,6),(3,3),(4,1)],[(1,0),(3,2),(4,4)],(2,true),(1,true),(6,false)⟩,
  ⟨[(1,6),(3,3),(4,2)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,3),(4,4)],[(1,0),(3,2),(4,3)],(2,true),(1,true),(6,true)⟩,
  ⟨[(1,6),(3,3),(4,5)],[(1,0),(3,1),(4,3)],(2,true),(1,true),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,0)],[(1,0),(3,1),(4,5)],(2,true),(1,true),(6,false)⟩,
  ⟨[(1,6),(3,4),(4,1)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,2)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,3)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,5)],[(1,0),(3,1),(4,2)],(2,true),(1,true),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,0)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,1)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,2)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,3)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,4)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(6,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices00_3 : ∀ z : Fin 7, Nonempty (OSlice 0 0 (pShapes00 3) z) := by
  intro t
  fin_cases t
  · exact ⟨oSlice00_3_0⟩
  · exact ⟨oSlice00_3_1⟩
  · exact ⟨oSlice00_3_2⟩
  · exact ⟨oSlice00_3_3⟩
  · exact ⟨oSlice00_3_4⟩
  · exact ⟨oSlice00_3_5⟩
  · exact ⟨oSlice00_3_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_4_0 : OSlice 0 0 (pShapes00 4) 0 :=
  ⟨[
  ⟨[(1,0),(3,1),(4,2)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,3)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,4)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,5)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,6)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,1)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,3)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,4)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,5)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,6)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(0,true)⟩,
  ⟨[(1,0),(3,3),(4,1)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(0,false)⟩,
  ⟨[(1,0),(3,3),(4,2)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(0,false)⟩,
  ⟨[(1,0),(3,3),(4,4)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,3),(4,5)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(0,true)⟩,
  ⟨[(1,0),(3,3),(4,6)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(0,true)⟩,
  ⟨[(1,0),(3,4),(4,1)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(0,false)⟩,
  ⟨[(1,0),(3,4),(4,2)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(0,false)⟩,
  ⟨[(1,0),(3,4),(4,3)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,4),(4,5)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(0,true)⟩,
  ⟨[(1,0),(3,4),(4,6)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,1)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(0,false)⟩,
  ⟨[(1,0),(3,5),(4,2)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,3)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,4)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,6)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,1)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,2)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,3)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,4)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,5)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_4_1 : OSlice 0 0 (pShapes00 4) 1 :=
  ⟨[
  ⟨[(1,1),(3,0),(4,2)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,3)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,4)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,5)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,6)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,2),(4,0)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,3)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,4)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,5)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,6)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,0)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(1,true)⟩,
  ⟨[(1,1),(3,3),(4,2)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,4)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,5)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,6)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,0)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(1,true)⟩,
  ⟨[(1,1),(3,4),(4,2)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,3)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,5)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,6)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(1,true)⟩,
  ⟨[(1,1),(3,5),(4,0)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(1,true)⟩,
  ⟨[(1,1),(3,5),(4,2)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(1,false)⟩,
  ⟨[(1,1),(3,5),(4,3)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(1,false)⟩,
  ⟨[(1,1),(3,5),(4,4)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,5),(4,6)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,0)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,2)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(1,false)⟩,
  ⟨[(1,1),(3,6),(4,3)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,4)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,5)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(1,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_4_2 : OSlice 0 0 (pShapes00 4) 2 :=
  ⟨[
  ⟨[(1,2),(3,0),(4,1)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(2,true)⟩,
  ⟨[(1,2),(3,0),(4,3)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(2,false)⟩,
  ⟨[(1,2),(3,0),(4,4)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,0),(4,5)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,0),(4,6)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,0)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,3)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,4)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,5)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,6)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,3),(4,0)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,1)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,4)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,5)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,6)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,0)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,1)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(2,true)⟩,
  ⟨[(1,2),(3,4),(4,3)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,5)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,6)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,5),(4,0)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(2,true)⟩,
  ⟨[(1,2),(3,5),(4,1)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(2,true)⟩,
  ⟨[(1,2),(3,5),(4,3)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(2,false)⟩,
  ⟨[(1,2),(3,5),(4,4)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(2,false)⟩,
  ⟨[(1,2),(3,5),(4,6)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,6),(4,0)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(2,true)⟩,
  ⟨[(1,2),(3,6),(4,1)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(2,true)⟩,
  ⟨[(1,2),(3,6),(4,3)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(2,false)⟩,
  ⟨[(1,2),(3,6),(4,4)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(2,false)⟩,
  ⟨[(1,2),(3,6),(4,5)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(2,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_4_3 : OSlice 0 0 (pShapes00 4) 3 :=
  ⟨[
  ⟨[(1,3),(3,0),(4,1)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(3,true)⟩,
  ⟨[(1,3),(3,0),(4,2)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(3,true)⟩,
  ⟨[(1,3),(3,0),(4,4)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(3,false)⟩,
  ⟨[(1,3),(3,0),(4,5)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(3,false)⟩,
  ⟨[(1,3),(3,0),(4,6)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,0)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,2)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,4)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(3,false)⟩,
  ⟨[(1,3),(3,1),(4,5)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,6)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,0)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,1)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,4)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,5)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,6)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,4),(4,0)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,1)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,2)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,5)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,6)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,0)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,1)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,2)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(3,true)⟩,
  ⟨[(1,3),(3,5),(4,4)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,6)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,6),(4,0)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,6),(4,1)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(3,true)⟩,
  ⟨[(1,3),(3,6),(4,2)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(3,true)⟩,
  ⟨[(1,3),(3,6),(4,4)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(3,false)⟩,
  ⟨[(1,3),(3,6),(4,5)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(3,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_4_4 : OSlice 0 0 (pShapes00 4) 4 :=
  ⟨[
  ⟨[(1,4),(3,0),(4,1)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,0),(4,2)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(4,true)⟩,
  ⟨[(1,4),(3,0),(4,3)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(4,true)⟩,
  ⟨[(1,4),(3,0),(4,5)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(4,false)⟩,
  ⟨[(1,4),(3,0),(4,6)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(4,false)⟩,
  ⟨[(1,4),(3,1),(4,0)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,1),(4,2)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(4,true)⟩,
  ⟨[(1,4),(3,1),(4,3)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(4,true)⟩,
  ⟨[(1,4),(3,1),(4,5)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(4,false)⟩,
  ⟨[(1,4),(3,1),(4,6)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(4,false)⟩,
  ⟨[(1,4),(3,2),(4,0)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,2),(4,1)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,2),(4,3)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(4,true)⟩,
  ⟨[(1,4),(3,2),(4,5)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(4,false)⟩,
  ⟨[(1,4),(3,2),(4,6)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,0)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,1)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,2)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,5)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,6)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,5),(4,0)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,1)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,2)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,3)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,6)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,0)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,1)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,2)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,3)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(4,true)⟩,
  ⟨[(1,4),(3,6),(4,5)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(4,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_4_5 : OSlice 0 0 (pShapes00 4) 5 :=
  ⟨[
  ⟨[(1,5),(3,0),(4,1)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,0),(4,2)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,0),(4,3)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,0),(4,4)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(5,true)⟩,
  ⟨[(1,5),(3,0),(4,6)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(5,false)⟩,
  ⟨[(1,5),(3,1),(4,0)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(5,false)⟩,
  ⟨[(1,5),(3,1),(4,2)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,1),(4,3)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(5,true)⟩,
  ⟨[(1,5),(3,1),(4,4)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(5,true)⟩,
  ⟨[(1,5),(3,1),(4,6)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(5,false)⟩,
  ⟨[(1,5),(3,2),(4,0)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(5,false)⟩,
  ⟨[(1,5),(3,2),(4,1)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,2),(4,3)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(5,true)⟩,
  ⟨[(1,5),(3,2),(4,4)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(5,true)⟩,
  ⟨[(1,5),(3,2),(4,6)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(5,false)⟩,
  ⟨[(1,5),(3,3),(4,0)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,1)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,2)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,4)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,6)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(5,false)⟩,
  ⟨[(1,5),(3,4),(4,0)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,1)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,2)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,3)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,6)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,6),(4,0)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,1)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,2)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,3)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,4)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_4_6 : OSlice 0 0 (pShapes00 4) 6 :=
  ⟨[
  ⟨[(1,6),(3,0),(4,1)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,2)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,3)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,4)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,5)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,0)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,2)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,3)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,4)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,5)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(6,true)⟩,
  ⟨[(1,6),(3,2),(4,0)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(6,false)⟩,
  ⟨[(1,6),(3,2),(4,1)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(6,false)⟩,
  ⟨[(1,6),(3,2),(4,3)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,2),(4,4)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(6,true)⟩,
  ⟨[(1,6),(3,2),(4,5)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(6,true)⟩,
  ⟨[(1,6),(3,3),(4,0)],[(1,0),(3,1),(4,4)],(2,true),(2,true),(6,false)⟩,
  ⟨[(1,6),(3,3),(4,1)],[(1,0),(3,2),(4,4)],(2,true),(2,true),(6,false)⟩,
  ⟨[(1,6),(3,3),(4,2)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,3),(4,4)],[(1,0),(3,2),(4,3)],(2,true),(2,true),(6,true)⟩,
  ⟨[(1,6),(3,3),(4,5)],[(1,0),(3,1),(4,3)],(2,true),(2,true),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,0)],[(1,0),(3,1),(4,5)],(2,true),(2,true),(6,false)⟩,
  ⟨[(1,6),(3,4),(4,1)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,2)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,3)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,5)],[(1,0),(3,1),(4,2)],(2,true),(2,true),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,0)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,1)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,2)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,3)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,4)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(6,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices00_4 : ∀ z : Fin 7, Nonempty (OSlice 0 0 (pShapes00 4) z) := by
  intro t
  fin_cases t
  · exact ⟨oSlice00_4_0⟩
  · exact ⟨oSlice00_4_1⟩
  · exact ⟨oSlice00_4_2⟩
  · exact ⟨oSlice00_4_3⟩
  · exact ⟨oSlice00_4_4⟩
  · exact ⟨oSlice00_4_5⟩
  · exact ⟨oSlice00_4_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_5_0 : OSlice 0 0 (pShapes00 5) 0 :=
  ⟨[
  ⟨[(1,0),(3,1),(4,2)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,3)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,4)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,5)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,1),(4,6)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,1)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,3)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,4)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,5)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,2),(4,6)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(0,true)⟩,
  ⟨[(1,0),(3,3),(4,1)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,0),(3,3),(4,2)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,0),(3,3),(4,4)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(3,3),(4,5)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(0,true)⟩,
  ⟨[(1,0),(3,3),(4,6)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(0,true)⟩,
  ⟨[(1,0),(3,4),(4,1)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,0),(3,4),(4,2)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,0),(3,4),(4,3)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,4),(4,5)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(0,true)⟩,
  ⟨[(1,0),(3,4),(4,6)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,1)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,0),(3,5),(4,2)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,3)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,4)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,5),(4,6)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,1)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,2)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,3)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,4)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(3,6),(4,5)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_5_1 : OSlice 0 0 (pShapes00 5) 1 :=
  ⟨[
  ⟨[(1,1),(3,0),(4,2)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,3)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,4)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,5)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,0),(4,6)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,2),(4,0)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,3)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,4)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,5)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,2),(4,6)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,0)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(1,true)⟩,
  ⟨[(1,1),(3,3),(4,2)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,4)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,5)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,3),(4,6)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,0)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(1,true)⟩,
  ⟨[(1,1),(3,4),(4,2)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,3)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,5)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(3,4),(4,6)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(1,true)⟩,
  ⟨[(1,1),(3,5),(4,0)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(1,true)⟩,
  ⟨[(1,1),(3,5),(4,2)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(1,false)⟩,
  ⟨[(1,1),(3,5),(4,3)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(1,false)⟩,
  ⟨[(1,1),(3,5),(4,4)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,5),(4,6)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,0)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,2)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(1,false)⟩,
  ⟨[(1,1),(3,6),(4,3)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,4)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(3,6),(4,5)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(1,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_5_2 : OSlice 0 0 (pShapes00 5) 2 :=
  ⟨[
  ⟨[(1,2),(3,0),(4,1)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(2,true)⟩,
  ⟨[(1,2),(3,0),(4,3)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(2,false)⟩,
  ⟨[(1,2),(3,0),(4,4)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,0),(4,5)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,0),(4,6)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,0)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,3)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,4)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,5)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,1),(4,6)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(3,3),(4,0)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,1)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,4)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,5)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,3),(4,6)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,0)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,1)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(2,true)⟩,
  ⟨[(1,2),(3,4),(4,3)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,5)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,4),(4,6)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,5),(4,0)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(2,true)⟩,
  ⟨[(1,2),(3,5),(4,1)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(2,true)⟩,
  ⟨[(1,2),(3,5),(4,3)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(2,false)⟩,
  ⟨[(1,2),(3,5),(4,4)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(2,false)⟩,
  ⟨[(1,2),(3,5),(4,6)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(3,6),(4,0)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(2,true)⟩,
  ⟨[(1,2),(3,6),(4,1)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(2,true)⟩,
  ⟨[(1,2),(3,6),(4,3)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(2,false)⟩,
  ⟨[(1,2),(3,6),(4,4)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(2,false)⟩,
  ⟨[(1,2),(3,6),(4,5)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(2,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_5_3 : OSlice 0 0 (pShapes00 5) 3 :=
  ⟨[
  ⟨[(1,3),(3,0),(4,1)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,3),(3,0),(4,2)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,3),(3,0),(4,4)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(3,false)⟩,
  ⟨[(1,3),(3,0),(4,5)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(3,false)⟩,
  ⟨[(1,3),(3,0),(4,6)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,0)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,2)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,4)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(3,false)⟩,
  ⟨[(1,3),(3,1),(4,5)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,1),(4,6)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,0)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,1)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,4)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,5)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,2),(4,6)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(3,4),(4,0)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,1)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,2)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,5)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,4),(4,6)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,0)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,1)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,2)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,3),(3,5),(4,4)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(3,false)⟩,
  ⟨[(1,3),(3,5),(4,6)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,6),(4,0)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(3,6),(4,1)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,3),(3,6),(4,2)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,3),(3,6),(4,4)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(3,false)⟩,
  ⟨[(1,3),(3,6),(4,5)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(3,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_5_4 : OSlice 0 0 (pShapes00 5) 4 :=
  ⟨[
  ⟨[(1,4),(3,0),(4,1)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,0),(4,2)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(4,true)⟩,
  ⟨[(1,4),(3,0),(4,3)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(4,true)⟩,
  ⟨[(1,4),(3,0),(4,5)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(4,false)⟩,
  ⟨[(1,4),(3,0),(4,6)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(4,false)⟩,
  ⟨[(1,4),(3,1),(4,0)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,1),(4,2)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(4,true)⟩,
  ⟨[(1,4),(3,1),(4,3)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(4,true)⟩,
  ⟨[(1,4),(3,1),(4,5)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(4,false)⟩,
  ⟨[(1,4),(3,1),(4,6)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(4,false)⟩,
  ⟨[(1,4),(3,2),(4,0)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,2),(4,1)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,2),(4,3)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(4,true)⟩,
  ⟨[(1,4),(3,2),(4,5)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(4,false)⟩,
  ⟨[(1,4),(3,2),(4,6)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,0)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,1)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,2)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,5)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,3),(4,6)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(3,5),(4,0)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,1)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,2)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,3)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,5),(4,6)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,0)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,1)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,2)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(3,6),(4,3)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(4,true)⟩,
  ⟨[(1,4),(3,6),(4,5)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(4,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_5_5 : OSlice 0 0 (pShapes00 5) 5 :=
  ⟨[
  ⟨[(1,5),(3,0),(4,1)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,0),(4,2)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,0),(4,3)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,0),(4,4)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(5,true)⟩,
  ⟨[(1,5),(3,0),(4,6)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(5,false)⟩,
  ⟨[(1,5),(3,1),(4,0)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(5,false)⟩,
  ⟨[(1,5),(3,1),(4,2)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,1),(4,3)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(5,true)⟩,
  ⟨[(1,5),(3,1),(4,4)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(5,true)⟩,
  ⟨[(1,5),(3,1),(4,6)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(5,false)⟩,
  ⟨[(1,5),(3,2),(4,0)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(5,false)⟩,
  ⟨[(1,5),(3,2),(4,1)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,2),(4,3)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(5,true)⟩,
  ⟨[(1,5),(3,2),(4,4)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(5,true)⟩,
  ⟨[(1,5),(3,2),(4,6)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(5,false)⟩,
  ⟨[(1,5),(3,3),(4,0)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,1)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,2)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,4)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(5,true)⟩,
  ⟨[(1,5),(3,3),(4,6)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(5,false)⟩,
  ⟨[(1,5),(3,4),(4,0)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,1)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,2)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,3)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,4),(4,6)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(3,6),(4,0)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,1)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,2)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,3)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(3,6),(4,4)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(5,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice00_5_6 : OSlice 0 0 (pShapes00 5) 6 :=
  ⟨[
  ⟨[(1,6),(3,0),(4,1)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,2)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,3)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,4)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,0),(4,5)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,0)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,2)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,3)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,4)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,1),(4,5)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(6,true)⟩,
  ⟨[(1,6),(3,2),(4,0)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(6,false)⟩,
  ⟨[(1,6),(3,2),(4,1)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(6,false)⟩,
  ⟨[(1,6),(3,2),(4,3)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(3,2),(4,4)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(6,true)⟩,
  ⟨[(1,6),(3,2),(4,5)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(6,true)⟩,
  ⟨[(1,6),(3,3),(4,0)],[(1,0),(3,1),(4,4)],(2,true),(3,false),(6,false)⟩,
  ⟨[(1,6),(3,3),(4,1)],[(1,0),(3,2),(4,4)],(2,true),(3,false),(6,false)⟩,
  ⟨[(1,6),(3,3),(4,2)],[(1,0),(3,3),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,3),(4,4)],[(1,0),(3,2),(4,3)],(2,true),(3,false),(6,true)⟩,
  ⟨[(1,6),(3,3),(4,5)],[(1,0),(3,1),(4,3)],(2,true),(3,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,0)],[(1,0),(3,1),(4,5)],(2,true),(3,false),(6,false)⟩,
  ⟨[(1,6),(3,4),(4,1)],[(1,0),(3,2),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,2)],[(1,0),(3,2),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,3)],[(1,0),(3,2),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,4),(4,5)],[(1,0),(3,1),(4,2)],(2,true),(3,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,0)],[(1,0),(3,1),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,1)],[(1,0),(3,1),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,2)],[(1,0),(3,1),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,3)],[(1,0),(3,1),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(3,5),(4,4)],[(1,0),(3,1),(4,2)],(0,false),(0,false),(6,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices00_5 : ∀ z : Fin 7, Nonempty (OSlice 0 0 (pShapes00 5) z) := by
  intro t
  fin_cases t
  · exact ⟨oSlice00_5_0⟩
  · exact ⟨oSlice00_5_1⟩
  · exact ⟨oSlice00_5_2⟩
  · exact ⟨oSlice00_5_3⟩
  · exact ⟨oSlice00_5_4⟩
  · exact ⟨oSlice00_5_5⟩
  · exact ⟨oSlice00_5_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pShapes01 (k : Fin 12) : List WP :=
  match k.val with
  | 0 => [(0,0),(1,1),(2,2)]
  | 1 => [(0,0),(1,1),(2,3)]
  | 2 => [(0,0),(1,1),(2,4)]
  | 3 => [(0,0),(1,1),(2,5)]
  | 4 => [(0,0),(1,1),(3,2)]
  | 5 => [(0,0),(1,1),(3,3)]
  | 6 => [(0,0),(1,2),(2,4)]
  | 7 => [(0,0),(1,2),(2,5)]
  | 8 => [(0,0),(1,2),(3,1)]
  | 9 => [(0,0),(1,2),(3,3)]
  | 10 => [(0,0),(1,2),(3,4)]
  | _ => [(0,0),(1,3),(3,1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_7 : PSlice 0 1 7 pShapes01 :=
  ⟨[
  ⟨[(0,0),(1,1),(2,2)],0,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,1),(2,3)],1,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,1),(2,4)],2,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,1),(2,5)],3,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,2),(2,1)],3,(2,true),(1,false)⟩,
  ⟨[(0,0),(1,2),(2,3)],1,(2,true),(3,true)⟩,
  ⟨[(0,0),(1,2),(2,4)],6,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,2),(2,5)],7,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,3),(2,1)],7,(2,true),(1,false)⟩,
  ⟨[(0,0),(1,3),(2,2)],2,(2,true),(2,false)⟩,
  ⟨[(0,0),(1,3),(2,4)],2,(2,true),(4,true)⟩,
  ⟨[(0,0),(1,3),(2,5)],7,(2,true),(5,true)⟩,
  ⟨[(0,0),(1,4),(2,1)],7,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,4),(2,2)],6,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,4),(2,3)],1,(2,true),(3,false)⟩,
  ⟨[(0,0),(1,4),(2,5)],3,(2,true),(5,true)⟩,
  ⟨[(0,0),(1,5),(2,1)],3,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,5),(2,2)],2,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,5),(2,3)],1,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,5),(2,4)],0,(0,false),(0,true)⟩,
  ⟨[(0,1),(1,0),(2,2)],3,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,0),(2,3)],2,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,0),(2,4)],1,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,0),(2,5)],0,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,2),(2,0)],3,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,2),(2,3)],0,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,2),(2,4)],1,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,2),(2,5)],2,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,3),(2,0)],7,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,3),(2,2)],3,(2,true),(2,false)⟩,
  ⟨[(0,1),(1,3),(2,4)],1,(2,true),(4,true)⟩,
  ⟨[(0,1),(1,3),(2,5)],6,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,4),(2,0)],7,(2,true),(0,true)⟩,
  ⟨[(0,1),(1,4),(2,2)],7,(2,true),(2,false)⟩,
  ⟨[(0,1),(1,4),(2,3)],2,(2,true),(3,false)⟩,
  ⟨[(0,1),(1,4),(2,5)],2,(2,true),(5,true)⟩,
  ⟨[(0,1),(1,5),(2,0)],3,(2,true),(0,true)⟩,
  ⟨[(0,1),(1,5),(2,2)],7,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,5),(2,3)],6,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,5),(2,4)],1,(2,true),(4,false)⟩,
  ⟨[(0,2),(1,0),(2,1)],3,(2,true),(1,true)⟩,
  ⟨[(0,2),(1,0),(2,3)],7,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,0),(2,4)],6,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,0),(2,5)],1,(2,true),(5,false)⟩,
  ⟨[(0,2),(1,1),(2,0)],0,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,1),(2,3)],3,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,1),(2,4)],2,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,1),(2,5)],1,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,3),(2,0)],2,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,3),(2,1)],3,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,3),(2,4)],0,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,3),(2,5)],1,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,4),(2,0)],6,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,4),(2,1)],7,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,4),(2,3)],3,(2,true),(3,false)⟩,
  ⟨[(0,2),(1,4),(2,5)],1,(2,true),(5,true)⟩,
  ⟨[(0,2),(1,5),(2,0)],2,(2,true),(0,true)⟩,
  ⟨[(0,2),(1,5),(2,1)],7,(2,true),(1,true)⟩,
  ⟨[(0,2),(1,5),(2,3)],7,(2,true),(3,false)⟩,
  ⟨[(0,2),(1,5),(2,4)],2,(2,true),(4,false)⟩,
  ⟨[(0,3),(1,0),(2,1)],2,(2,true),(1,true)⟩,
  ⟨[(0,3),(1,0),(2,2)],7,(2,true),(2,true)⟩,
  ⟨[(0,3),(1,0),(2,4)],7,(2,true),(4,false)⟩,
  ⟨[(0,3),(1,0),(2,5)],2,(2,true),(5,false)⟩,
  ⟨[(0,3),(1,1),(2,0)],1,(2,true),(0,false)⟩,
  ⟨[(0,3),(1,1),(2,2)],3,(2,true),(2,true)⟩,
  ⟨[(0,3),(1,1),(2,4)],7,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,1),(2,5)],6,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,2),(2,0)],1,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,2),(2,1)],0,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,2),(2,4)],3,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,2),(2,5)],2,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,4),(2,0)],1,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,4),(2,1)],2,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,4),(2,2)],3,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,4),(2,5)],0,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,5),(2,0)],1,(2,true),(0,true)⟩,
  ⟨[(0,3),(1,5),(2,1)],6,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,5),(2,2)],7,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,5),(2,4)],3,(2,true),(4,false)⟩,
  ⟨[(0,4),(1,0),(2,1)],1,(2,true),(1,true)⟩,
  ⟨[(0,4),(1,0),(2,2)],6,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,0),(2,3)],7,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,0),(2,5)],3,(2,true),(5,false)⟩,
  ⟨[(0,4),(1,1),(2,0)],2,(2,true),(0,false)⟩,
  ⟨[(0,4),(1,1),(2,2)],2,(2,true),(2,true)⟩,
  ⟨[(0,4),(1,1),(2,3)],7,(2,true),(3,true)⟩,
  ⟨[(0,4),(1,1),(2,5)],7,(2,true),(5,false)⟩,
  ⟨[(0,4),(1,2),(2,0)],6,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,2),(2,1)],1,(2,true),(1,false)⟩,
  ⟨[(0,4),(1,2),(2,3)],3,(2,true),(3,true)⟩,
  ⟨[(0,4),(1,2),(2,5)],7,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,3),(2,0)],2,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,3),(2,1)],1,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,3),(2,2)],0,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,3),(2,5)],3,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,5),(2,0)],0,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,5),(2,1)],1,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,5),(2,2)],2,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,5),(2,3)],3,(0,false),(4,false)⟩,
  ⟨[(0,5),(1,0),(2,1)],0,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,0),(2,2)],1,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,0),(2,3)],2,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,0),(2,4)],3,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,1),(2,0)],3,(2,true),(0,false)⟩,
  ⟨[(0,5),(1,1),(2,2)],1,(2,true),(2,true)⟩,
  ⟨[(0,5),(1,1),(2,3)],6,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,1),(2,4)],7,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,2),(2,0)],7,(2,true),(0,false)⟩,
  ⟨[(0,5),(1,2),(2,1)],2,(2,true),(1,false)⟩,
  ⟨[(0,5),(1,2),(2,3)],2,(2,true),(3,true)⟩,
  ⟨[(0,5),(1,2),(2,4)],7,(2,true),(4,true)⟩,
  ⟨[(0,5),(1,3),(2,0)],7,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,3),(2,1)],6,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,3),(2,2)],1,(2,true),(2,false)⟩,
  ⟨[(0,5),(1,3),(2,4)],3,(2,true),(4,true)⟩,
  ⟨[(0,5),(1,4),(2,0)],3,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,4),(2,1)],2,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,4),(2,2)],1,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,4),(2,3)],0,(0,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_11 : PSlice 0 1 11 pShapes01 :=
  ⟨[
  ⟨[(0,0),(1,1),(3,2)],4,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,1),(3,3)],5,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,1),(3,4)],5,(1,true),(1,true)⟩,
  ⟨[(0,0),(1,1),(3,5)],4,(1,true),(1,true)⟩,
  ⟨[(0,0),(1,2),(3,1)],8,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,2),(3,3)],9,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,2),(3,4)],10,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,2),(3,5)],9,(1,true),(2,true)⟩,
  ⟨[(0,0),(1,3),(3,1)],11,(0,false),(0,false)⟩,
  ⟨[(0,0),(1,3),(3,2)],11,(1,true),(3,true)⟩,
  ⟨[(0,0),(1,3),(3,4)],11,(1,true),(3,false)⟩,
  ⟨[(0,0),(1,3),(3,5)],11,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,4),(3,1)],9,(1,true),(4,false)⟩,
  ⟨[(0,0),(1,4),(3,2)],10,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,4),(3,3)],9,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,4),(3,5)],8,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,5),(3,1)],4,(1,true),(5,false)⟩,
  ⟨[(0,0),(1,5),(3,2)],5,(1,true),(5,false)⟩,
  ⟨[(0,0),(1,5),(3,3)],5,(0,false),(0,true)⟩,
  ⟨[(0,0),(1,5),(3,4)],4,(0,false),(0,true)⟩,
  ⟨[(0,1),(1,0),(3,2)],4,(1,true),(0,false)⟩,
  ⟨[(0,1),(1,0),(3,3)],5,(1,true),(0,false)⟩,
  ⟨[(0,1),(1,0),(3,4)],5,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,0),(3,5)],4,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,2),(3,0)],4,(1,true),(2,true)⟩,
  ⟨[(0,1),(1,2),(3,3)],4,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,2),(3,4)],5,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,2),(3,5)],5,(1,true),(2,true)⟩,
  ⟨[(0,1),(1,3),(3,0)],9,(1,true),(3,true)⟩,
  ⟨[(0,1),(1,3),(3,2)],8,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,3),(3,4)],9,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,3),(3,5)],10,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,4),(3,0)],11,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,4),(3,2)],11,(0,false),(1,false)⟩,
  ⟨[(0,1),(1,4),(3,3)],11,(1,true),(4,true)⟩,
  ⟨[(0,1),(1,4),(3,5)],11,(1,true),(4,false)⟩,
  ⟨[(0,1),(1,5),(3,0)],8,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,5),(3,2)],9,(1,true),(5,false)⟩,
  ⟨[(0,1),(1,5),(3,3)],10,(0,false),(1,true)⟩,
  ⟨[(0,1),(1,5),(3,4)],9,(0,false),(1,true)⟩,
  ⟨[(0,2),(1,0),(3,1)],8,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,0),(3,3)],9,(1,true),(0,false)⟩,
  ⟨[(0,2),(1,0),(3,4)],10,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,0),(3,5)],9,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,1),(3,0)],4,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,1),(3,3)],4,(1,true),(1,false)⟩,
  ⟨[(0,2),(1,1),(3,4)],5,(1,true),(1,false)⟩,
  ⟨[(0,2),(1,1),(3,5)],5,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,3),(3,0)],5,(1,true),(3,true)⟩,
  ⟨[(0,2),(1,3),(3,1)],4,(1,true),(3,true)⟩,
  ⟨[(0,2),(1,3),(3,4)],4,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,3),(3,5)],5,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,4),(3,0)],10,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,4),(3,1)],9,(1,true),(4,true)⟩,
  ⟨[(0,2),(1,4),(3,3)],8,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,4),(3,5)],9,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,5),(3,0)],11,(1,true),(5,false)⟩,
  ⟨[(0,2),(1,5),(3,1)],11,(0,false),(2,true)⟩,
  ⟨[(0,2),(1,5),(3,3)],11,(0,false),(2,false)⟩,
  ⟨[(0,2),(1,5),(3,4)],11,(1,true),(5,true)⟩,
  ⟨[(0,3),(1,0),(3,1)],11,(1,true),(0,false)⟩,
  ⟨[(0,3),(1,0),(3,2)],11,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,0),(3,4)],11,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,0),(3,5)],11,(1,true),(0,true)⟩,
  ⟨[(0,3),(1,1),(3,0)],9,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,1),(3,2)],8,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,1),(3,4)],9,(1,true),(1,false)⟩,
  ⟨[(0,3),(1,1),(3,5)],10,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,2),(3,0)],5,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,2),(3,1)],4,(0,false),(3,true)⟩,
  ⟨[(0,3),(1,2),(3,4)],4,(1,true),(2,false)⟩,
  ⟨[(0,3),(1,2),(3,5)],5,(1,true),(2,false)⟩,
  ⟨[(0,3),(1,4),(3,0)],5,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,4),(3,1)],5,(1,true),(4,true)⟩,
  ⟨[(0,3),(1,4),(3,2)],4,(1,true),(4,true)⟩,
  ⟨[(0,3),(1,4),(3,5)],4,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,5),(3,0)],9,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,5),(3,1)],10,(0,false),(3,false)⟩,
  ⟨[(0,3),(1,5),(3,2)],9,(1,true),(5,true)⟩,
  ⟨[(0,3),(1,5),(3,4)],8,(0,false),(3,false)⟩,
  ⟨[(0,4),(1,0),(3,1)],9,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,0),(3,2)],10,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,0),(3,3)],9,(1,true),(0,true)⟩,
  ⟨[(0,4),(1,0),(3,5)],8,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,1),(3,0)],11,(1,true),(1,true)⟩,
  ⟨[(0,4),(1,1),(3,2)],11,(1,true),(1,false)⟩,
  ⟨[(0,4),(1,1),(3,3)],11,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,1),(3,5)],11,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,2),(3,0)],10,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,2),(3,1)],9,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,2),(3,3)],8,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,2),(3,5)],9,(1,true),(2,false)⟩,
  ⟨[(0,4),(1,3),(3,0)],5,(1,true),(3,false)⟩,
  ⟨[(0,4),(1,3),(3,1)],5,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,3),(3,2)],4,(0,false),(4,true)⟩,
  ⟨[(0,4),(1,3),(3,5)],4,(1,true),(3,false)⟩,
  ⟨[(0,4),(1,5),(3,0)],4,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,5),(3,1)],5,(0,false),(4,false)⟩,
  ⟨[(0,4),(1,5),(3,2)],5,(1,true),(5,true)⟩,
  ⟨[(0,4),(1,5),(3,3)],4,(1,true),(5,true)⟩,
  ⟨[(0,5),(1,0),(3,1)],4,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,0),(3,2)],5,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,0),(3,3)],5,(1,true),(0,true)⟩,
  ⟨[(0,5),(1,0),(3,4)],4,(1,true),(0,true)⟩,
  ⟨[(0,5),(1,1),(3,0)],8,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,1),(3,2)],9,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,1),(3,3)],10,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,1),(3,4)],9,(1,true),(1,true)⟩,
  ⟨[(0,5),(1,2),(3,0)],11,(0,false),(5,false)⟩,
  ⟨[(0,5),(1,2),(3,1)],11,(1,true),(2,true)⟩,
  ⟨[(0,5),(1,2),(3,3)],11,(1,true),(2,false)⟩,
  ⟨[(0,5),(1,2),(3,4)],11,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,3),(3,0)],9,(1,true),(3,false)⟩,
  ⟨[(0,5),(1,3),(3,1)],10,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,3),(3,2)],9,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,3),(3,4)],8,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,4),(3,0)],4,(1,true),(4,false)⟩,
  ⟨[(0,5),(1,4),(3,1)],5,(1,true),(4,false)⟩,
  ⟨[(0,5),(1,4),(3,2)],5,(0,false),(5,true)⟩,
  ⟨[(0,5),(1,4),(3,3)],4,(0,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_13 : PSlice 0 1 13 pShapes01 :=
  ⟨[
  ⟨[(0,0),(2,1),(3,2)],4,(3,true),(2,true)⟩,
  ⟨[(0,0),(2,1),(3,3)],9,(3,true),(3,true)⟩,
  ⟨[(0,0),(2,1),(3,4)],11,(2,false),(1,true)⟩,
  ⟨[(0,0),(2,1),(3,5)],8,(2,false),(1,true)⟩,
  ⟨[(0,0),(2,2),(3,1)],4,(2,false),(2,true)⟩,
  ⟨[(0,0),(2,2),(3,3)],5,(3,true),(3,true)⟩,
  ⟨[(0,0),(2,2),(3,4)],10,(2,false),(2,false)⟩,
  ⟨[(0,0),(2,2),(3,5)],11,(3,true),(5,false)⟩,
  ⟨[(0,0),(2,3),(3,1)],9,(2,false),(3,true)⟩,
  ⟨[(0,0),(2,3),(3,2)],5,(2,false),(3,true)⟩,
  ⟨[(0,0),(2,3),(3,4)],5,(2,false),(3,false)⟩,
  ⟨[(0,0),(2,3),(3,5)],9,(2,false),(3,false)⟩,
  ⟨[(0,0),(2,4),(3,1)],11,(3,true),(1,true)⟩,
  ⟨[(0,0),(2,4),(3,2)],10,(2,false),(4,true)⟩,
  ⟨[(0,0),(2,4),(3,3)],5,(3,true),(3,false)⟩,
  ⟨[(0,0),(2,4),(3,5)],4,(2,false),(4,false)⟩,
  ⟨[(0,0),(2,5),(3,1)],8,(2,false),(5,false)⟩,
  ⟨[(0,0),(2,5),(3,2)],11,(2,false),(5,false)⟩,
  ⟨[(0,0),(2,5),(3,3)],9,(3,true),(3,false)⟩,
  ⟨[(0,0),(2,5),(3,4)],4,(3,true),(4,false)⟩,
  ⟨[(0,1),(2,0),(3,2)],8,(2,false),(0,false)⟩,
  ⟨[(0,1),(2,0),(3,3)],11,(2,false),(0,false)⟩,
  ⟨[(0,1),(2,0),(3,4)],9,(3,true),(4,false)⟩,
  ⟨[(0,1),(2,0),(3,5)],4,(3,true),(5,false)⟩,
  ⟨[(0,1),(2,2),(3,0)],8,(2,false),(2,true)⟩,
  ⟨[(0,1),(2,2),(3,3)],4,(3,true),(3,true)⟩,
  ⟨[(0,1),(2,2),(3,4)],9,(3,true),(4,true)⟩,
  ⟨[(0,1),(2,2),(3,5)],11,(2,false),(2,true)⟩,
  ⟨[(0,1),(2,3),(3,0)],11,(3,true),(0,false)⟩,
  ⟨[(0,1),(2,3),(3,2)],4,(2,false),(3,true)⟩,
  ⟨[(0,1),(2,3),(3,4)],5,(3,true),(4,true)⟩,
  ⟨[(0,1),(2,3),(3,5)],10,(2,false),(3,false)⟩,
  ⟨[(0,1),(2,4),(3,0)],9,(2,false),(4,false)⟩,
  ⟨[(0,1),(2,4),(3,2)],9,(2,false),(4,true)⟩,
  ⟨[(0,1),(2,4),(3,3)],5,(2,false),(4,true)⟩,
  ⟨[(0,1),(2,4),(3,5)],5,(2,false),(4,false)⟩,
  ⟨[(0,1),(2,5),(3,0)],4,(2,false),(5,false)⟩,
  ⟨[(0,1),(2,5),(3,2)],11,(3,true),(2,true)⟩,
  ⟨[(0,1),(2,5),(3,3)],10,(2,false),(5,true)⟩,
  ⟨[(0,1),(2,5),(3,4)],5,(3,true),(4,false)⟩,
  ⟨[(0,2),(2,0),(3,1)],4,(2,false),(0,false)⟩,
  ⟨[(0,2),(2,0),(3,3)],11,(3,true),(3,true)⟩,
  ⟨[(0,2),(2,0),(3,4)],10,(2,false),(0,true)⟩,
  ⟨[(0,2),(2,0),(3,5)],5,(3,true),(5,false)⟩,
  ⟨[(0,2),(2,1),(3,0)],4,(3,true),(0,false)⟩,
  ⟨[(0,2),(2,1),(3,3)],8,(2,false),(1,false)⟩,
  ⟨[(0,2),(2,1),(3,4)],11,(2,false),(1,false)⟩,
  ⟨[(0,2),(2,1),(3,5)],9,(3,true),(5,false)⟩,
  ⟨[(0,2),(2,3),(3,0)],11,(2,false),(3,true)⟩,
  ⟨[(0,2),(2,3),(3,1)],8,(2,false),(3,true)⟩,
  ⟨[(0,2),(2,3),(3,4)],4,(3,true),(4,true)⟩,
  ⟨[(0,2),(2,3),(3,5)],9,(3,true),(5,true)⟩,
  ⟨[(0,2),(2,4),(3,0)],10,(2,false),(4,false)⟩,
  ⟨[(0,2),(2,4),(3,1)],11,(3,true),(1,false)⟩,
  ⟨[(0,2),(2,4),(3,3)],4,(2,false),(4,true)⟩,
  ⟨[(0,2),(2,4),(3,5)],5,(3,true),(5,true)⟩,
  ⟨[(0,2),(2,5),(3,0)],5,(2,false),(5,false)⟩,
  ⟨[(0,2),(2,5),(3,1)],9,(2,false),(5,false)⟩,
  ⟨[(0,2),(2,5),(3,3)],9,(2,false),(5,true)⟩,
  ⟨[(0,2),(2,5),(3,4)],5,(2,false),(5,true)⟩,
  ⟨[(0,3),(2,0),(3,1)],5,(2,false),(0,false)⟩,
  ⟨[(0,3),(2,0),(3,2)],9,(2,false),(0,false)⟩,
  ⟨[(0,3),(2,0),(3,4)],9,(2,false),(0,true)⟩,
  ⟨[(0,3),(2,0),(3,5)],5,(2,false),(0,true)⟩,
  ⟨[(0,3),(2,1),(3,0)],5,(3,true),(0,false)⟩,
  ⟨[(0,3),(2,1),(3,2)],4,(2,false),(1,false)⟩,
  ⟨[(0,3),(2,1),(3,4)],11,(3,true),(4,true)⟩,
  ⟨[(0,3),(2,1),(3,5)],10,(2,false),(1,true)⟩,
  ⟨[(0,3),(2,2),(3,0)],9,(3,true),(0,false)⟩,
  ⟨[(0,3),(2,2),(3,1)],4,(3,true),(1,false)⟩,
  ⟨[(0,3),(2,2),(3,4)],8,(2,false),(2,false)⟩,
  ⟨[(0,3),(2,2),(3,5)],11,(2,false),(2,false)⟩,
  ⟨[(0,3),(2,4),(3,0)],9,(3,true),(0,true)⟩,
  ⟨[(0,3),(2,4),(3,1)],11,(2,false),(4,true)⟩,
  ⟨[(0,3),(2,4),(3,2)],8,(2,false),(4,true)⟩,
  ⟨[(0,3),(2,4),(3,5)],4,(3,true),(5,true)⟩,
  ⟨[(0,3),(2,5),(3,0)],5,(3,true),(0,true)⟩,
  ⟨[(0,3),(2,5),(3,1)],10,(2,false),(5,false)⟩,
  ⟨[(0,3),(2,5),(3,2)],11,(3,true),(2,false)⟩,
  ⟨[(0,3),(2,5),(3,4)],4,(2,false),(5,true)⟩,
  ⟨[(0,4),(2,0),(3,1)],5,(3,true),(1,true)⟩,
  ⟨[(0,4),(2,0),(3,2)],10,(2,false),(0,false)⟩,
  ⟨[(0,4),(2,0),(3,3)],11,(3,true),(3,false)⟩,
  ⟨[(0,4),(2,0),(3,5)],4,(2,false),(0,true)⟩,
  ⟨[(0,4),(2,1),(3,0)],5,(2,false),(1,true)⟩,
  ⟨[(0,4),(2,1),(3,2)],5,(2,false),(1,false)⟩,
  ⟨[(0,4),(2,1),(3,3)],9,(2,false),(1,false)⟩,
  ⟨[(0,4),(2,1),(3,5)],9,(2,false),(1,true)⟩,
  ⟨[(0,4),(2,2),(3,0)],10,(2,false),(2,true)⟩,
  ⟨[(0,4),(2,2),(3,1)],5,(3,true),(1,false)⟩,
  ⟨[(0,4),(2,2),(3,3)],4,(2,false),(2,false)⟩,
  ⟨[(0,4),(2,2),(3,5)],11,(3,true),(5,true)⟩,
  ⟨[(0,4),(2,3),(3,0)],11,(2,false),(3,false)⟩,
  ⟨[(0,4),(2,3),(3,1)],9,(3,true),(1,false)⟩,
  ⟨[(0,4),(2,3),(3,2)],4,(3,true),(2,false)⟩,
  ⟨[(0,4),(2,3),(3,5)],8,(2,false),(3,false)⟩,
  ⟨[(0,4),(2,5),(3,0)],4,(3,true),(0,true)⟩,
  ⟨[(0,4),(2,5),(3,1)],9,(3,true),(1,true)⟩,
  ⟨[(0,4),(2,5),(3,2)],11,(2,false),(5,true)⟩,
  ⟨[(0,4),(2,5),(3,3)],8,(2,false),(5,true)⟩,
  ⟨[(0,5),(2,0),(3,1)],4,(3,true),(1,true)⟩,
  ⟨[(0,5),(2,0),(3,2)],9,(3,true),(2,true)⟩,
  ⟨[(0,5),(2,0),(3,3)],11,(2,false),(0,true)⟩,
  ⟨[(0,5),(2,0),(3,4)],8,(2,false),(0,true)⟩,
  ⟨[(0,5),(2,1),(3,0)],4,(2,false),(1,true)⟩,
  ⟨[(0,5),(2,1),(3,2)],5,(3,true),(2,true)⟩,
  ⟨[(0,5),(2,1),(3,3)],10,(2,false),(1,false)⟩,
  ⟨[(0,5),(2,1),(3,4)],11,(3,true),(4,false)⟩,
  ⟨[(0,5),(2,2),(3,0)],9,(2,false),(2,true)⟩,
  ⟨[(0,5),(2,2),(3,1)],5,(2,false),(2,true)⟩,
  ⟨[(0,5),(2,2),(3,3)],5,(2,false),(2,false)⟩,
  ⟨[(0,5),(2,2),(3,4)],9,(2,false),(2,false)⟩,
  ⟨[(0,5),(2,3),(3,0)],11,(3,true),(0,true)⟩,
  ⟨[(0,5),(2,3),(3,1)],10,(2,false),(3,true)⟩,
  ⟨[(0,5),(2,3),(3,2)],5,(3,true),(2,false)⟩,
  ⟨[(0,5),(2,3),(3,4)],4,(2,false),(3,false)⟩,
  ⟨[(0,5),(2,4),(3,0)],8,(2,false),(4,false)⟩,
  ⟨[(0,5),(2,4),(3,1)],11,(2,false),(4,false)⟩,
  ⟨[(0,5),(2,4),(3,2)],9,(3,true),(2,false)⟩,
  ⟨[(0,5),(2,4),(3,3)],4,(3,true),(3,false)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_14 : PSlice 0 1 14 pShapes01 :=
  ⟨[
  ⟨[(1,0),(2,1),(3,2)],0,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,3)],1,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,4)],2,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,5)],3,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,1)],3,(3,true),(1,false)⟩,
  ⟨[(1,0),(2,2),(3,3)],1,(3,true),(3,true)⟩,
  ⟨[(1,0),(2,2),(3,4)],6,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,5)],7,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,3),(3,1)],7,(3,true),(1,false)⟩,
  ⟨[(1,0),(2,3),(3,2)],2,(3,true),(2,false)⟩,
  ⟨[(1,0),(2,3),(3,4)],2,(3,true),(4,true)⟩,
  ⟨[(1,0),(2,3),(3,5)],7,(3,true),(5,true)⟩,
  ⟨[(1,0),(2,4),(3,1)],7,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(3,2)],6,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(3,3)],1,(3,true),(3,false)⟩,
  ⟨[(1,0),(2,4),(3,5)],3,(3,true),(5,true)⟩,
  ⟨[(1,0),(2,5),(3,1)],3,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,2)],2,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,3)],1,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,4)],0,(1,false),(0,true)⟩,
  ⟨[(1,1),(2,0),(3,2)],3,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,3)],2,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,4)],1,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,5)],0,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,2),(3,0)],3,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,3)],0,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,4)],1,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,5)],2,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,0)],7,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,2)],3,(3,true),(2,false)⟩,
  ⟨[(1,1),(2,3),(3,4)],1,(3,true),(4,true)⟩,
  ⟨[(1,1),(2,3),(3,5)],6,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,4),(3,0)],7,(3,true),(0,true)⟩,
  ⟨[(1,1),(2,4),(3,2)],7,(3,true),(2,false)⟩,
  ⟨[(1,1),(2,4),(3,3)],2,(3,true),(3,false)⟩,
  ⟨[(1,1),(2,4),(3,5)],2,(3,true),(5,true)⟩,
  ⟨[(1,1),(2,5),(3,0)],3,(3,true),(0,true)⟩,
  ⟨[(1,1),(2,5),(3,2)],7,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(3,3)],6,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(3,4)],1,(3,true),(4,false)⟩,
  ⟨[(1,2),(2,0),(3,1)],3,(3,true),(1,true)⟩,
  ⟨[(1,2),(2,0),(3,3)],7,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,4)],6,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,5)],1,(3,true),(5,false)⟩,
  ⟨[(1,2),(2,1),(3,0)],0,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,3)],3,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,4)],2,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,5)],1,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,3),(3,0)],2,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,1)],3,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,4)],0,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,5)],1,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,0)],6,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,1)],7,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,3)],3,(3,true),(3,false)⟩,
  ⟨[(1,2),(2,4),(3,5)],1,(3,true),(5,true)⟩,
  ⟨[(1,2),(2,5),(3,0)],2,(3,true),(0,true)⟩,
  ⟨[(1,2),(2,5),(3,1)],7,(3,true),(1,true)⟩,
  ⟨[(1,2),(2,5),(3,3)],7,(3,true),(3,false)⟩,
  ⟨[(1,2),(2,5),(3,4)],2,(3,true),(4,false)⟩,
  ⟨[(1,3),(2,0),(3,1)],2,(3,true),(1,true)⟩,
  ⟨[(1,3),(2,0),(3,2)],7,(3,true),(2,true)⟩,
  ⟨[(1,3),(2,0),(3,4)],7,(3,true),(4,false)⟩,
  ⟨[(1,3),(2,0),(3,5)],2,(3,true),(5,false)⟩,
  ⟨[(1,3),(2,1),(3,0)],1,(3,true),(0,false)⟩,
  ⟨[(1,3),(2,1),(3,2)],3,(3,true),(2,true)⟩,
  ⟨[(1,3),(2,1),(3,4)],7,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,5)],6,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,0)],1,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,1)],0,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,4)],3,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,5)],2,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,4),(3,0)],1,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,1)],2,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,2)],3,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,5)],0,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,0)],1,(3,true),(0,true)⟩,
  ⟨[(1,3),(2,5),(3,1)],6,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,2)],7,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,4)],3,(3,true),(4,false)⟩,
  ⟨[(1,4),(2,0),(3,1)],1,(3,true),(1,true)⟩,
  ⟨[(1,4),(2,0),(3,2)],6,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(3,3)],7,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(3,5)],3,(3,true),(5,false)⟩,
  ⟨[(1,4),(2,1),(3,0)],2,(3,true),(0,false)⟩,
  ⟨[(1,4),(2,1),(3,2)],2,(3,true),(2,true)⟩,
  ⟨[(1,4),(2,1),(3,3)],7,(3,true),(3,true)⟩,
  ⟨[(1,4),(2,1),(3,5)],7,(3,true),(5,false)⟩,
  ⟨[(1,4),(2,2),(3,0)],6,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,1)],1,(3,true),(1,false)⟩,
  ⟨[(1,4),(2,2),(3,3)],3,(3,true),(3,true)⟩,
  ⟨[(1,4),(2,2),(3,5)],7,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,0)],2,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,1)],1,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,2)],0,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,5)],3,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,5),(3,0)],0,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,1)],1,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,2)],2,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,3)],3,(1,false),(4,false)⟩,
  ⟨[(1,5),(2,0),(3,1)],0,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,2)],1,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,3)],2,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,4)],3,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(3,0)],3,(3,true),(0,false)⟩,
  ⟨[(1,5),(2,1),(3,2)],1,(3,true),(2,true)⟩,
  ⟨[(1,5),(2,1),(3,3)],6,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(3,4)],7,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,2),(3,0)],7,(3,true),(0,false)⟩,
  ⟨[(1,5),(2,2),(3,1)],2,(3,true),(1,false)⟩,
  ⟨[(1,5),(2,2),(3,3)],2,(3,true),(3,true)⟩,
  ⟨[(1,5),(2,2),(3,4)],7,(3,true),(4,true)⟩,
  ⟨[(1,5),(2,3),(3,0)],7,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,1)],6,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,2)],1,(3,true),(2,false)⟩,
  ⟨[(1,5),(2,3),(3,4)],3,(3,true),(4,true)⟩,
  ⟨[(1,5),(2,4),(3,0)],3,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,1)],2,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,2)],1,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,3)],0,(1,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_19 : PSlice 0 1 19 pShapes01 :=
  ⟨[
  ⟨[(0,0),(1,1),(4,2)],3,(1,true),(1,true)⟩,
  ⟨[(0,0),(1,1),(4,3)],2,(1,true),(1,true)⟩,
  ⟨[(0,0),(1,1),(4,4)],1,(1,true),(1,true)⟩,
  ⟨[(0,0),(1,1),(4,5)],0,(1,true),(1,true)⟩,
  ⟨[(0,0),(1,2),(4,1)],3,(4,false),(1,true)⟩,
  ⟨[(0,0),(1,2),(4,3)],7,(1,true),(2,true)⟩,
  ⟨[(0,0),(1,2),(4,4)],6,(1,true),(2,true)⟩,
  ⟨[(0,0),(1,2),(4,5)],1,(4,false),(5,false)⟩,
  ⟨[(0,0),(1,3),(4,1)],2,(4,false),(1,true)⟩,
  ⟨[(0,0),(1,3),(4,2)],7,(4,false),(2,true)⟩,
  ⟨[(0,0),(1,3),(4,4)],7,(4,false),(4,false)⟩,
  ⟨[(0,0),(1,3),(4,5)],2,(4,false),(5,false)⟩,
  ⟨[(0,0),(1,4),(4,1)],1,(4,false),(1,true)⟩,
  ⟨[(0,0),(1,4),(4,2)],6,(1,true),(4,false)⟩,
  ⟨[(0,0),(1,4),(4,3)],7,(1,true),(4,false)⟩,
  ⟨[(0,0),(1,4),(4,5)],3,(4,false),(5,false)⟩,
  ⟨[(0,0),(1,5),(4,1)],0,(1,true),(5,false)⟩,
  ⟨[(0,0),(1,5),(4,2)],1,(1,true),(5,false)⟩,
  ⟨[(0,0),(1,5),(4,3)],2,(1,true),(5,false)⟩,
  ⟨[(0,0),(1,5),(4,4)],3,(1,true),(5,false)⟩,
  ⟨[(0,1),(1,0),(4,2)],0,(1,true),(0,false)⟩,
  ⟨[(0,1),(1,0),(4,3)],1,(1,true),(0,false)⟩,
  ⟨[(0,1),(1,0),(4,4)],2,(1,true),(0,false)⟩,
  ⟨[(0,1),(1,0),(4,5)],3,(1,true),(0,false)⟩,
  ⟨[(0,1),(1,2),(4,0)],0,(1,true),(2,true)⟩,
  ⟨[(0,1),(1,2),(4,3)],3,(1,true),(2,true)⟩,
  ⟨[(0,1),(1,2),(4,4)],2,(1,true),(2,true)⟩,
  ⟨[(0,1),(1,2),(4,5)],1,(1,true),(2,true)⟩,
  ⟨[(0,1),(1,3),(4,0)],1,(4,false),(0,false)⟩,
  ⟨[(0,1),(1,3),(4,2)],3,(4,false),(2,true)⟩,
  ⟨[(0,1),(1,3),(4,4)],7,(1,true),(3,true)⟩,
  ⟨[(0,1),(1,3),(4,5)],6,(1,true),(3,true)⟩,
  ⟨[(0,1),(1,4),(4,0)],2,(4,false),(0,false)⟩,
  ⟨[(0,1),(1,4),(4,2)],2,(4,false),(2,true)⟩,
  ⟨[(0,1),(1,4),(4,3)],7,(4,false),(3,true)⟩,
  ⟨[(0,1),(1,4),(4,5)],7,(4,false),(5,false)⟩,
  ⟨[(0,1),(1,5),(4,0)],3,(4,false),(0,false)⟩,
  ⟨[(0,1),(1,5),(4,2)],1,(4,false),(2,true)⟩,
  ⟨[(0,1),(1,5),(4,3)],6,(1,true),(5,false)⟩,
  ⟨[(0,1),(1,5),(4,4)],7,(1,true),(5,false)⟩,
  ⟨[(0,2),(1,0),(4,1)],3,(4,false),(1,false)⟩,
  ⟨[(0,2),(1,0),(4,3)],1,(4,false),(3,true)⟩,
  ⟨[(0,2),(1,0),(4,4)],6,(1,true),(0,false)⟩,
  ⟨[(0,2),(1,0),(4,5)],7,(1,true),(0,false)⟩,
  ⟨[(0,2),(1,1),(4,0)],3,(1,true),(1,false)⟩,
  ⟨[(0,2),(1,1),(4,3)],0,(1,true),(1,false)⟩,
  ⟨[(0,2),(1,1),(4,4)],1,(1,true),(1,false)⟩,
  ⟨[(0,2),(1,1),(4,5)],2,(1,true),(1,false)⟩,
  ⟨[(0,2),(1,3),(4,0)],1,(1,true),(3,true)⟩,
  ⟨[(0,2),(1,3),(4,1)],0,(1,true),(3,true)⟩,
  ⟨[(0,2),(1,3),(4,4)],3,(1,true),(3,true)⟩,
  ⟨[(0,2),(1,3),(4,5)],2,(1,true),(3,true)⟩,
  ⟨[(0,2),(1,4),(4,0)],6,(1,true),(4,true)⟩,
  ⟨[(0,2),(1,4),(4,1)],1,(4,false),(1,false)⟩,
  ⟨[(0,2),(1,4),(4,3)],3,(4,false),(3,true)⟩,
  ⟨[(0,2),(1,4),(4,5)],7,(1,true),(4,true)⟩,
  ⟨[(0,2),(1,5),(4,0)],7,(4,false),(0,false)⟩,
  ⟨[(0,2),(1,5),(4,1)],2,(4,false),(1,false)⟩,
  ⟨[(0,2),(1,5),(4,3)],2,(4,false),(3,true)⟩,
  ⟨[(0,2),(1,5),(4,4)],7,(4,false),(4,true)⟩,
  ⟨[(0,3),(1,0),(4,1)],7,(4,false),(1,false)⟩,
  ⟨[(0,3),(1,0),(4,2)],2,(4,false),(2,false)⟩,
  ⟨[(0,3),(1,0),(4,4)],2,(4,false),(4,true)⟩,
  ⟨[(0,3),(1,0),(4,5)],7,(4,false),(5,true)⟩,
  ⟨[(0,3),(1,1),(4,0)],7,(1,true),(1,false)⟩,
  ⟨[(0,3),(1,1),(4,2)],3,(4,false),(2,false)⟩,
  ⟨[(0,3),(1,1),(4,4)],1,(4,false),(4,true)⟩,
  ⟨[(0,3),(1,1),(4,5)],6,(1,true),(1,false)⟩,
  ⟨[(0,3),(1,2),(4,0)],2,(1,true),(2,false)⟩,
  ⟨[(0,3),(1,2),(4,1)],3,(1,true),(2,false)⟩,
  ⟨[(0,3),(1,2),(4,4)],0,(1,true),(2,false)⟩,
  ⟨[(0,3),(1,2),(4,5)],1,(1,true),(2,false)⟩,
  ⟨[(0,3),(1,4),(4,0)],2,(1,true),(4,true)⟩,
  ⟨[(0,3),(1,4),(4,1)],1,(1,true),(4,true)⟩,
  ⟨[(0,3),(1,4),(4,2)],0,(1,true),(4,true)⟩,
  ⟨[(0,3),(1,4),(4,5)],3,(1,true),(4,true)⟩,
  ⟨[(0,3),(1,5),(4,0)],7,(1,true),(5,true)⟩,
  ⟨[(0,3),(1,5),(4,1)],6,(1,true),(5,true)⟩,
  ⟨[(0,3),(1,5),(4,2)],1,(4,false),(2,false)⟩,
  ⟨[(0,3),(1,5),(4,4)],3,(4,false),(4,true)⟩,
  ⟨[(0,4),(1,0),(4,1)],7,(1,true),(0,true)⟩,
  ⟨[(0,4),(1,0),(4,2)],6,(1,true),(0,true)⟩,
  ⟨[(0,4),(1,0),(4,3)],1,(4,false),(3,false)⟩,
  ⟨[(0,4),(1,0),(4,5)],3,(4,false),(5,true)⟩,
  ⟨[(0,4),(1,1),(4,0)],7,(4,false),(0,true)⟩,
  ⟨[(0,4),(1,1),(4,2)],7,(4,false),(2,false)⟩,
  ⟨[(0,4),(1,1),(4,3)],2,(4,false),(3,false)⟩,
  ⟨[(0,4),(1,1),(4,5)],2,(4,false),(5,true)⟩,
  ⟨[(0,4),(1,2),(4,0)],6,(1,true),(2,false)⟩,
  ⟨[(0,4),(1,2),(4,1)],7,(1,true),(2,false)⟩,
  ⟨[(0,4),(1,2),(4,3)],3,(4,false),(3,false)⟩,
  ⟨[(0,4),(1,2),(4,5)],1,(4,false),(5,true)⟩,
  ⟨[(0,4),(1,3),(4,0)],1,(1,true),(3,false)⟩,
  ⟨[(0,4),(1,3),(4,1)],2,(1,true),(3,false)⟩,
  ⟨[(0,4),(1,3),(4,2)],3,(1,true),(3,false)⟩,
  ⟨[(0,4),(1,3),(4,5)],0,(1,true),(3,false)⟩,
  ⟨[(0,4),(1,5),(4,0)],3,(1,true),(5,true)⟩,
  ⟨[(0,4),(1,5),(4,1)],2,(1,true),(5,true)⟩,
  ⟨[(0,4),(1,5),(4,2)],1,(1,true),(5,true)⟩,
  ⟨[(0,4),(1,5),(4,3)],0,(1,true),(5,true)⟩,
  ⟨[(0,5),(1,0),(4,1)],3,(1,true),(0,true)⟩,
  ⟨[(0,5),(1,0),(4,2)],2,(1,true),(0,true)⟩,
  ⟨[(0,5),(1,0),(4,3)],1,(1,true),(0,true)⟩,
  ⟨[(0,5),(1,0),(4,4)],0,(1,true),(0,true)⟩,
  ⟨[(0,5),(1,1),(4,0)],3,(4,false),(0,true)⟩,
  ⟨[(0,5),(1,1),(4,2)],7,(1,true),(1,true)⟩,
  ⟨[(0,5),(1,1),(4,3)],6,(1,true),(1,true)⟩,
  ⟨[(0,5),(1,1),(4,4)],1,(4,false),(4,false)⟩,
  ⟨[(0,5),(1,2),(4,0)],2,(4,false),(0,true)⟩,
  ⟨[(0,5),(1,2),(4,1)],7,(4,false),(1,true)⟩,
  ⟨[(0,5),(1,2),(4,3)],7,(4,false),(3,false)⟩,
  ⟨[(0,5),(1,2),(4,4)],2,(4,false),(4,false)⟩,
  ⟨[(0,5),(1,3),(4,0)],1,(4,false),(0,true)⟩,
  ⟨[(0,5),(1,3),(4,1)],6,(1,true),(3,false)⟩,
  ⟨[(0,5),(1,3),(4,2)],7,(1,true),(3,false)⟩,
  ⟨[(0,5),(1,3),(4,4)],3,(4,false),(4,false)⟩,
  ⟨[(0,5),(1,4),(4,0)],0,(1,true),(4,false)⟩,
  ⟨[(0,5),(1,4),(4,1)],1,(1,true),(4,false)⟩,
  ⟨[(0,5),(1,4),(4,2)],2,(1,true),(4,false)⟩,
  ⟨[(0,5),(1,4),(4,3)],3,(1,true),(4,false)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_21 : PSlice 0 1 21 pShapes01 :=
  ⟨[
  ⟨[(0,0),(2,1),(4,2)],8,(0,true),(0,false)⟩,
  ⟨[(0,0),(2,1),(4,3)],11,(0,true),(0,false)⟩,
  ⟨[(0,0),(2,1),(4,4)],9,(4,false),(4,false)⟩,
  ⟨[(0,0),(2,1),(4,5)],4,(4,false),(5,false)⟩,
  ⟨[(0,0),(2,2),(4,1)],4,(0,true),(0,false)⟩,
  ⟨[(0,0),(2,2),(4,3)],11,(4,false),(3,true)⟩,
  ⟨[(0,0),(2,2),(4,4)],10,(0,true),(0,true)⟩,
  ⟨[(0,0),(2,2),(4,5)],5,(4,false),(5,false)⟩,
  ⟨[(0,0),(2,3),(4,1)],5,(0,true),(0,false)⟩,
  ⟨[(0,0),(2,3),(4,2)],9,(0,true),(0,false)⟩,
  ⟨[(0,0),(2,3),(4,4)],9,(0,true),(0,true)⟩,
  ⟨[(0,0),(2,3),(4,5)],5,(0,true),(0,true)⟩,
  ⟨[(0,0),(2,4),(4,1)],5,(4,false),(1,true)⟩,
  ⟨[(0,0),(2,4),(4,2)],10,(0,true),(0,false)⟩,
  ⟨[(0,0),(2,4),(4,3)],11,(4,false),(3,false)⟩,
  ⟨[(0,0),(2,4),(4,5)],4,(0,true),(0,true)⟩,
  ⟨[(0,0),(2,5),(4,1)],4,(4,false),(1,true)⟩,
  ⟨[(0,0),(2,5),(4,2)],9,(4,false),(2,true)⟩,
  ⟨[(0,0),(2,5),(4,3)],11,(0,true),(0,true)⟩,
  ⟨[(0,0),(2,5),(4,4)],8,(0,true),(0,true)⟩,
  ⟨[(0,1),(2,0),(4,2)],4,(4,false),(2,true)⟩,
  ⟨[(0,1),(2,0),(4,3)],9,(4,false),(3,true)⟩,
  ⟨[(0,1),(2,0),(4,4)],11,(0,true),(1,true)⟩,
  ⟨[(0,1),(2,0),(4,5)],8,(0,true),(1,true)⟩,
  ⟨[(0,1),(2,2),(4,0)],4,(4,false),(0,false)⟩,
  ⟨[(0,1),(2,2),(4,3)],8,(0,true),(1,false)⟩,
  ⟨[(0,1),(2,2),(4,4)],11,(0,true),(1,false)⟩,
  ⟨[(0,1),(2,2),(4,5)],9,(4,false),(5,false)⟩,
  ⟨[(0,1),(2,3),(4,0)],5,(4,false),(0,false)⟩,
  ⟨[(0,1),(2,3),(4,2)],4,(0,true),(1,false)⟩,
  ⟨[(0,1),(2,3),(4,4)],11,(4,false),(4,true)⟩,
  ⟨[(0,1),(2,3),(4,5)],10,(0,true),(1,true)⟩,
  ⟨[(0,1),(2,4),(4,0)],5,(0,true),(1,true)⟩,
  ⟨[(0,1),(2,4),(4,2)],5,(0,true),(1,false)⟩,
  ⟨[(0,1),(2,4),(4,3)],9,(0,true),(1,false)⟩,
  ⟨[(0,1),(2,4),(4,5)],9,(0,true),(1,true)⟩,
  ⟨[(0,1),(2,5),(4,0)],4,(0,true),(1,true)⟩,
  ⟨[(0,1),(2,5),(4,2)],5,(4,false),(2,true)⟩,
  ⟨[(0,1),(2,5),(4,3)],10,(0,true),(1,false)⟩,
  ⟨[(0,1),(2,5),(4,4)],11,(4,false),(4,false)⟩,
  ⟨[(0,2),(2,0),(4,1)],4,(0,true),(2,true)⟩,
  ⟨[(0,2),(2,0),(4,3)],5,(4,false),(3,true)⟩,
  ⟨[(0,2),(2,0),(4,4)],10,(0,true),(2,false)⟩,
  ⟨[(0,2),(2,0),(4,5)],11,(4,false),(5,false)⟩,
  ⟨[(0,2),(2,1),(4,0)],8,(0,true),(2,true)⟩,
  ⟨[(0,2),(2,1),(4,3)],4,(4,false),(3,true)⟩,
  ⟨[(0,2),(2,1),(4,4)],9,(4,false),(4,true)⟩,
  ⟨[(0,2),(2,1),(4,5)],11,(0,true),(2,true)⟩,
  ⟨[(0,2),(2,3),(4,0)],9,(4,false),(0,false)⟩,
  ⟨[(0,2),(2,3),(4,1)],4,(4,false),(1,false)⟩,
  ⟨[(0,2),(2,3),(4,4)],8,(0,true),(2,false)⟩,
  ⟨[(0,2),(2,3),(4,5)],11,(0,true),(2,false)⟩,
  ⟨[(0,2),(2,4),(4,0)],10,(0,true),(2,true)⟩,
  ⟨[(0,2),(2,4),(4,1)],5,(4,false),(1,false)⟩,
  ⟨[(0,2),(2,4),(4,3)],4,(0,true),(2,false)⟩,
  ⟨[(0,2),(2,4),(4,5)],11,(4,false),(5,true)⟩,
  ⟨[(0,2),(2,5),(4,0)],9,(0,true),(2,true)⟩,
  ⟨[(0,2),(2,5),(4,1)],5,(0,true),(2,true)⟩,
  ⟨[(0,2),(2,5),(4,3)],5,(0,true),(2,false)⟩,
  ⟨[(0,2),(2,5),(4,4)],9,(0,true),(2,false)⟩,
  ⟨[(0,3),(2,0),(4,1)],9,(0,true),(3,true)⟩,
  ⟨[(0,3),(2,0),(4,2)],5,(0,true),(3,true)⟩,
  ⟨[(0,3),(2,0),(4,4)],5,(0,true),(3,false)⟩,
  ⟨[(0,3),(2,0),(4,5)],9,(0,true),(3,false)⟩,
  ⟨[(0,3),(2,1),(4,0)],11,(4,false),(0,false)⟩,
  ⟨[(0,3),(2,1),(4,2)],4,(0,true),(3,true)⟩,
  ⟨[(0,3),(2,1),(4,4)],5,(4,false),(4,true)⟩,
  ⟨[(0,3),(2,1),(4,5)],10,(0,true),(3,false)⟩,
  ⟨[(0,3),(2,2),(4,0)],11,(0,true),(3,true)⟩,
  ⟨[(0,3),(2,2),(4,1)],8,(0,true),(3,true)⟩,
  ⟨[(0,3),(2,2),(4,4)],4,(4,false),(4,true)⟩,
  ⟨[(0,3),(2,2),(4,5)],9,(4,false),(5,true)⟩,
  ⟨[(0,3),(2,4),(4,0)],11,(0,true),(3,false)⟩,
  ⟨[(0,3),(2,4),(4,1)],9,(4,false),(1,false)⟩,
  ⟨[(0,3),(2,4),(4,2)],4,(4,false),(2,false)⟩,
  ⟨[(0,3),(2,4),(4,5)],8,(0,true),(3,false)⟩,
  ⟨[(0,3),(2,5),(4,0)],11,(4,false),(0,true)⟩,
  ⟨[(0,3),(2,5),(4,1)],10,(0,true),(3,true)⟩,
  ⟨[(0,3),(2,5),(4,2)],5,(4,false),(2,false)⟩,
  ⟨[(0,3),(2,5),(4,4)],4,(0,true),(3,false)⟩,
  ⟨[(0,4),(2,0),(4,1)],11,(4,false),(1,true)⟩,
  ⟨[(0,4),(2,0),(4,2)],10,(0,true),(4,true)⟩,
  ⟨[(0,4),(2,0),(4,3)],5,(4,false),(3,false)⟩,
  ⟨[(0,4),(2,0),(4,5)],4,(0,true),(4,false)⟩,
  ⟨[(0,4),(2,1),(4,0)],9,(0,true),(4,false)⟩,
  ⟨[(0,4),(2,1),(4,2)],9,(0,true),(4,true)⟩,
  ⟨[(0,4),(2,1),(4,3)],5,(0,true),(4,true)⟩,
  ⟨[(0,4),(2,1),(4,5)],5,(0,true),(4,false)⟩,
  ⟨[(0,4),(2,2),(4,0)],10,(0,true),(4,false)⟩,
  ⟨[(0,4),(2,2),(4,1)],11,(4,false),(1,false)⟩,
  ⟨[(0,4),(2,2),(4,3)],4,(0,true),(4,true)⟩,
  ⟨[(0,4),(2,2),(4,5)],5,(4,false),(5,true)⟩,
  ⟨[(0,4),(2,3),(4,0)],9,(4,false),(0,true)⟩,
  ⟨[(0,4),(2,3),(4,1)],11,(0,true),(4,true)⟩,
  ⟨[(0,4),(2,3),(4,2)],8,(0,true),(4,true)⟩,
  ⟨[(0,4),(2,3),(4,5)],4,(4,false),(5,true)⟩,
  ⟨[(0,4),(2,5),(4,0)],8,(0,true),(4,false)⟩,
  ⟨[(0,4),(2,5),(4,1)],11,(0,true),(4,false)⟩,
  ⟨[(0,4),(2,5),(4,2)],9,(4,false),(2,false)⟩,
  ⟨[(0,4),(2,5),(4,3)],4,(4,false),(3,false)⟩,
  ⟨[(0,5),(2,0),(4,1)],8,(0,true),(5,false)⟩,
  ⟨[(0,5),(2,0),(4,2)],11,(0,true),(5,false)⟩,
  ⟨[(0,5),(2,0),(4,3)],9,(4,false),(3,false)⟩,
  ⟨[(0,5),(2,0),(4,4)],4,(4,false),(4,false)⟩,
  ⟨[(0,5),(2,1),(4,0)],4,(0,true),(5,false)⟩,
  ⟨[(0,5),(2,1),(4,2)],11,(4,false),(2,true)⟩,
  ⟨[(0,5),(2,1),(4,3)],10,(0,true),(5,true)⟩,
  ⟨[(0,5),(2,1),(4,4)],5,(4,false),(4,false)⟩,
  ⟨[(0,5),(2,2),(4,0)],5,(0,true),(5,false)⟩,
  ⟨[(0,5),(2,2),(4,1)],9,(0,true),(5,false)⟩,
  ⟨[(0,5),(2,2),(4,3)],9,(0,true),(5,true)⟩,
  ⟨[(0,5),(2,2),(4,4)],5,(0,true),(5,true)⟩,
  ⟨[(0,5),(2,3),(4,0)],5,(4,false),(0,true)⟩,
  ⟨[(0,5),(2,3),(4,1)],10,(0,true),(5,false)⟩,
  ⟨[(0,5),(2,3),(4,2)],11,(4,false),(2,false)⟩,
  ⟨[(0,5),(2,3),(4,4)],4,(0,true),(5,true)⟩,
  ⟨[(0,5),(2,4),(4,0)],4,(4,false),(0,true)⟩,
  ⟨[(0,5),(2,4),(4,1)],9,(4,false),(1,true)⟩,
  ⟨[(0,5),(2,4),(4,2)],11,(0,true),(5,true)⟩,
  ⟨[(0,5),(2,4),(4,3)],8,(0,true),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_22 : PSlice 0 1 22 pShapes01 :=
  ⟨[
  ⟨[(1,0),(2,1),(4,2)],4,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(4,3)],5,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(4,4)],5,(2,true),(1,true)⟩,
  ⟨[(1,0),(2,1),(4,5)],4,(2,true),(1,true)⟩,
  ⟨[(1,0),(2,2),(4,1)],8,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(4,3)],9,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(4,4)],10,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(4,5)],9,(2,true),(2,true)⟩,
  ⟨[(1,0),(2,3),(4,1)],11,(1,false),(0,false)⟩,
  ⟨[(1,0),(2,3),(4,2)],11,(2,true),(3,true)⟩,
  ⟨[(1,0),(2,3),(4,4)],11,(2,true),(3,false)⟩,
  ⟨[(1,0),(2,3),(4,5)],11,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(4,1)],9,(2,true),(4,false)⟩,
  ⟨[(1,0),(2,4),(4,2)],10,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(4,3)],9,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(4,5)],8,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(4,1)],4,(2,true),(5,false)⟩,
  ⟨[(1,0),(2,5),(4,2)],5,(2,true),(5,false)⟩,
  ⟨[(1,0),(2,5),(4,3)],5,(1,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(4,4)],4,(1,false),(0,true)⟩,
  ⟨[(1,1),(2,0),(4,2)],4,(2,true),(0,false)⟩,
  ⟨[(1,1),(2,0),(4,3)],5,(2,true),(0,false)⟩,
  ⟨[(1,1),(2,0),(4,4)],5,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(4,5)],4,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,2),(4,0)],4,(2,true),(2,true)⟩,
  ⟨[(1,1),(2,2),(4,3)],4,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(4,4)],5,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(4,5)],5,(2,true),(2,true)⟩,
  ⟨[(1,1),(2,3),(4,0)],9,(2,true),(3,true)⟩,
  ⟨[(1,1),(2,3),(4,2)],8,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(4,4)],9,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(4,5)],10,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,4),(4,0)],11,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,4),(4,2)],11,(1,false),(1,false)⟩,
  ⟨[(1,1),(2,4),(4,3)],11,(2,true),(4,true)⟩,
  ⟨[(1,1),(2,4),(4,5)],11,(2,true),(4,false)⟩,
  ⟨[(1,1),(2,5),(4,0)],8,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(4,2)],9,(2,true),(5,false)⟩,
  ⟨[(1,1),(2,5),(4,3)],10,(1,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(4,4)],9,(1,false),(1,true)⟩,
  ⟨[(1,2),(2,0),(4,1)],8,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(4,3)],9,(2,true),(0,false)⟩,
  ⟨[(1,2),(2,0),(4,4)],10,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(4,5)],9,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(4,0)],4,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(4,3)],4,(2,true),(1,false)⟩,
  ⟨[(1,2),(2,1),(4,4)],5,(2,true),(1,false)⟩,
  ⟨[(1,2),(2,1),(4,5)],5,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,3),(4,0)],5,(2,true),(3,true)⟩,
  ⟨[(1,2),(2,3),(4,1)],4,(2,true),(3,true)⟩,
  ⟨[(1,2),(2,3),(4,4)],4,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(4,5)],5,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(4,0)],10,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(4,1)],9,(2,true),(4,true)⟩,
  ⟨[(1,2),(2,4),(4,3)],8,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(4,5)],9,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,5),(4,0)],11,(2,true),(5,false)⟩,
  ⟨[(1,2),(2,5),(4,1)],11,(1,false),(2,true)⟩,
  ⟨[(1,2),(2,5),(4,3)],11,(1,false),(2,false)⟩,
  ⟨[(1,2),(2,5),(4,4)],11,(2,true),(5,true)⟩,
  ⟨[(1,3),(2,0),(4,1)],11,(2,true),(0,false)⟩,
  ⟨[(1,3),(2,0),(4,2)],11,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,0),(4,4)],11,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,0),(4,5)],11,(2,true),(0,true)⟩,
  ⟨[(1,3),(2,1),(4,0)],9,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(4,2)],8,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(4,4)],9,(2,true),(1,false)⟩,
  ⟨[(1,3),(2,1),(4,5)],10,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(4,0)],5,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(4,1)],4,(1,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(4,4)],4,(2,true),(2,false)⟩,
  ⟨[(1,3),(2,2),(4,5)],5,(2,true),(2,false)⟩,
  ⟨[(1,3),(2,4),(4,0)],5,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(4,1)],5,(2,true),(4,true)⟩,
  ⟨[(1,3),(2,4),(4,2)],4,(2,true),(4,true)⟩,
  ⟨[(1,3),(2,4),(4,5)],4,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(4,0)],9,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(4,1)],10,(1,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(4,2)],9,(2,true),(5,true)⟩,
  ⟨[(1,3),(2,5),(4,4)],8,(1,false),(3,false)⟩,
  ⟨[(1,4),(2,0),(4,1)],9,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(4,2)],10,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(4,3)],9,(2,true),(0,true)⟩,
  ⟨[(1,4),(2,0),(4,5)],8,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,1),(4,0)],11,(2,true),(1,true)⟩,
  ⟨[(1,4),(2,1),(4,2)],11,(2,true),(1,false)⟩,
  ⟨[(1,4),(2,1),(4,3)],11,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,1),(4,5)],11,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,2),(4,0)],10,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(4,1)],9,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(4,3)],8,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(4,5)],9,(2,true),(2,false)⟩,
  ⟨[(1,4),(2,3),(4,0)],5,(2,true),(3,false)⟩,
  ⟨[(1,4),(2,3),(4,1)],5,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(4,2)],4,(1,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(4,5)],4,(2,true),(3,false)⟩,
  ⟨[(1,4),(2,5),(4,0)],4,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(4,1)],5,(1,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(4,2)],5,(2,true),(5,true)⟩,
  ⟨[(1,4),(2,5),(4,3)],4,(2,true),(5,true)⟩,
  ⟨[(1,5),(2,0),(4,1)],4,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(4,2)],5,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(4,3)],5,(2,true),(0,true)⟩,
  ⟨[(1,5),(2,0),(4,4)],4,(2,true),(0,true)⟩,
  ⟨[(1,5),(2,1),(4,0)],8,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(4,2)],9,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(4,3)],10,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(4,4)],9,(2,true),(1,true)⟩,
  ⟨[(1,5),(2,2),(4,0)],11,(1,false),(5,false)⟩,
  ⟨[(1,5),(2,2),(4,1)],11,(2,true),(2,true)⟩,
  ⟨[(1,5),(2,2),(4,3)],11,(2,true),(2,false)⟩,
  ⟨[(1,5),(2,2),(4,4)],11,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(4,0)],9,(2,true),(3,false)⟩,
  ⟨[(1,5),(2,3),(4,1)],10,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(4,2)],9,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(4,4)],8,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(4,0)],4,(2,true),(4,false)⟩,
  ⟨[(1,5),(2,4),(4,1)],5,(2,true),(4,false)⟩,
  ⟨[(1,5),(2,4),(4,2)],5,(1,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(4,3)],4,(1,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_25 : PSlice 0 1 25 pShapes01 :=
  ⟨[
  ⟨[(0,0),(3,1),(4,2)],3,(3,false),(1,false)⟩,
  ⟨[(0,0),(3,1),(4,3)],7,(3,false),(1,false)⟩,
  ⟨[(0,0),(3,1),(4,4)],7,(0,true),(0,true)⟩,
  ⟨[(0,0),(3,1),(4,5)],3,(0,true),(0,true)⟩,
  ⟨[(0,0),(3,2),(4,1)],0,(0,true),(0,false)⟩,
  ⟨[(0,0),(3,2),(4,3)],2,(3,false),(2,false)⟩,
  ⟨[(0,0),(3,2),(4,4)],6,(0,true),(0,true)⟩,
  ⟨[(0,0),(3,2),(4,5)],2,(0,true),(0,true)⟩,
  ⟨[(0,0),(3,3),(4,1)],1,(0,true),(0,false)⟩,
  ⟨[(0,0),(3,3),(4,2)],1,(3,false),(3,true)⟩,
  ⟨[(0,0),(3,3),(4,4)],1,(3,false),(3,false)⟩,
  ⟨[(0,0),(3,3),(4,5)],1,(0,true),(0,true)⟩,
  ⟨[(0,0),(3,4),(4,1)],2,(0,true),(0,false)⟩,
  ⟨[(0,0),(3,4),(4,2)],6,(0,true),(0,false)⟩,
  ⟨[(0,0),(3,4),(4,3)],2,(3,false),(4,true)⟩,
  ⟨[(0,0),(3,4),(4,5)],0,(0,true),(0,true)⟩,
  ⟨[(0,0),(3,5),(4,1)],3,(0,true),(0,false)⟩,
  ⟨[(0,0),(3,5),(4,2)],7,(0,true),(0,false)⟩,
  ⟨[(0,0),(3,5),(4,3)],7,(3,false),(5,true)⟩,
  ⟨[(0,0),(3,5),(4,4)],3,(3,false),(5,true)⟩,
  ⟨[(0,1),(3,0),(4,2)],3,(0,true),(1,false)⟩,
  ⟨[(0,1),(3,0),(4,3)],7,(0,true),(1,false)⟩,
  ⟨[(0,1),(3,0),(4,4)],7,(3,false),(0,true)⟩,
  ⟨[(0,1),(3,0),(4,5)],3,(3,false),(0,true)⟩,
  ⟨[(0,1),(3,2),(4,0)],3,(0,true),(1,true)⟩,
  ⟨[(0,1),(3,2),(4,3)],3,(3,false),(2,false)⟩,
  ⟨[(0,1),(3,2),(4,4)],7,(3,false),(2,false)⟩,
  ⟨[(0,1),(3,2),(4,5)],7,(0,true),(1,true)⟩,
  ⟨[(0,1),(3,3),(4,0)],2,(0,true),(1,true)⟩,
  ⟨[(0,1),(3,3),(4,2)],0,(0,true),(1,false)⟩,
  ⟨[(0,1),(3,3),(4,4)],2,(3,false),(3,false)⟩,
  ⟨[(0,1),(3,3),(4,5)],6,(0,true),(1,true)⟩,
  ⟨[(0,1),(3,4),(4,0)],1,(0,true),(1,true)⟩,
  ⟨[(0,1),(3,4),(4,2)],1,(0,true),(1,false)⟩,
  ⟨[(0,1),(3,4),(4,3)],1,(3,false),(4,true)⟩,
  ⟨[(0,1),(3,4),(4,5)],1,(3,false),(4,false)⟩,
  ⟨[(0,1),(3,5),(4,0)],0,(0,true),(1,true)⟩,
  ⟨[(0,1),(3,5),(4,2)],2,(0,true),(1,false)⟩,
  ⟨[(0,1),(3,5),(4,3)],6,(0,true),(1,false)⟩,
  ⟨[(0,1),(3,5),(4,4)],2,(3,false),(5,true)⟩,
  ⟨[(0,2),(3,0),(4,1)],0,(0,true),(2,true)⟩,
  ⟨[(0,2),(3,0),(4,3)],2,(0,true),(2,false)⟩,
  ⟨[(0,2),(3,0),(4,4)],6,(0,true),(2,false)⟩,
  ⟨[(0,2),(3,0),(4,5)],2,(3,false),(0,true)⟩,
  ⟨[(0,2),(3,1),(4,0)],3,(3,false),(1,true)⟩,
  ⟨[(0,2),(3,1),(4,3)],3,(0,true),(2,false)⟩,
  ⟨[(0,2),(3,1),(4,4)],7,(0,true),(2,false)⟩,
  ⟨[(0,2),(3,1),(4,5)],7,(3,false),(1,true)⟩,
  ⟨[(0,2),(3,3),(4,0)],7,(0,true),(2,true)⟩,
  ⟨[(0,2),(3,3),(4,1)],3,(0,true),(2,true)⟩,
  ⟨[(0,2),(3,3),(4,4)],3,(3,false),(3,false)⟩,
  ⟨[(0,2),(3,3),(4,5)],7,(3,false),(3,false)⟩,
  ⟨[(0,2),(3,4),(4,0)],6,(0,true),(2,true)⟩,
  ⟨[(0,2),(3,4),(4,1)],2,(0,true),(2,true)⟩,
  ⟨[(0,2),(3,4),(4,3)],0,(0,true),(2,false)⟩,
  ⟨[(0,2),(3,4),(4,5)],2,(3,false),(4,false)⟩,
  ⟨[(0,2),(3,5),(4,0)],1,(3,false),(5,false)⟩,
  ⟨[(0,2),(3,5),(4,1)],1,(0,true),(2,true)⟩,
  ⟨[(0,2),(3,5),(4,3)],1,(0,true),(2,false)⟩,
  ⟨[(0,2),(3,5),(4,4)],1,(3,false),(5,true)⟩,
  ⟨[(0,3),(3,0),(4,1)],1,(3,false),(0,false)⟩,
  ⟨[(0,3),(3,0),(4,2)],1,(0,true),(3,true)⟩,
  ⟨[(0,3),(3,0),(4,4)],1,(0,true),(3,false)⟩,
  ⟨[(0,3),(3,0),(4,5)],1,(3,false),(0,true)⟩,
  ⟨[(0,3),(3,1),(4,0)],2,(3,false),(1,true)⟩,
  ⟨[(0,3),(3,1),(4,2)],0,(0,true),(3,true)⟩,
  ⟨[(0,3),(3,1),(4,4)],2,(0,true),(3,false)⟩,
  ⟨[(0,3),(3,1),(4,5)],6,(0,true),(3,false)⟩,
  ⟨[(0,3),(3,2),(4,0)],7,(3,false),(2,true)⟩,
  ⟨[(0,3),(3,2),(4,1)],3,(3,false),(2,true)⟩,
  ⟨[(0,3),(3,2),(4,4)],3,(0,true),(3,false)⟩,
  ⟨[(0,3),(3,2),(4,5)],7,(0,true),(3,false)⟩,
  ⟨[(0,3),(3,4),(4,0)],7,(3,false),(4,false)⟩,
  ⟨[(0,3),(3,4),(4,1)],7,(0,true),(3,true)⟩,
  ⟨[(0,3),(3,4),(4,2)],3,(0,true),(3,true)⟩,
  ⟨[(0,3),(3,4),(4,5)],3,(3,false),(4,false)⟩,
  ⟨[(0,3),(3,5),(4,0)],2,(3,false),(5,false)⟩,
  ⟨[(0,3),(3,5),(4,1)],6,(0,true),(3,true)⟩,
  ⟨[(0,3),(3,5),(4,2)],2,(0,true),(3,true)⟩,
  ⟨[(0,3),(3,5),(4,4)],0,(0,true),(3,false)⟩,
  ⟨[(0,4),(3,0),(4,1)],2,(3,false),(0,false)⟩,
  ⟨[(0,4),(3,0),(4,2)],6,(0,true),(4,true)⟩,
  ⟨[(0,4),(3,0),(4,3)],2,(0,true),(4,true)⟩,
  ⟨[(0,4),(3,0),(4,5)],0,(0,true),(4,false)⟩,
  ⟨[(0,4),(3,1),(4,0)],1,(3,false),(1,true)⟩,
  ⟨[(0,4),(3,1),(4,2)],1,(3,false),(1,false)⟩,
  ⟨[(0,4),(3,1),(4,3)],1,(0,true),(4,true)⟩,
  ⟨[(0,4),(3,1),(4,5)],1,(0,true),(4,false)⟩,
  ⟨[(0,4),(3,2),(4,0)],6,(0,true),(4,false)⟩,
  ⟨[(0,4),(3,2),(4,1)],2,(3,false),(2,true)⟩,
  ⟨[(0,4),(3,2),(4,3)],0,(0,true),(4,true)⟩,
  ⟨[(0,4),(3,2),(4,5)],2,(0,true),(4,false)⟩,
  ⟨[(0,4),(3,3),(4,0)],7,(0,true),(4,false)⟩,
  ⟨[(0,4),(3,3),(4,1)],7,(3,false),(3,true)⟩,
  ⟨[(0,4),(3,3),(4,2)],3,(3,false),(3,true)⟩,
  ⟨[(0,4),(3,3),(4,5)],3,(0,true),(4,false)⟩,
  ⟨[(0,4),(3,5),(4,0)],3,(3,false),(5,false)⟩,
  ⟨[(0,4),(3,5),(4,1)],7,(3,false),(5,false)⟩,
  ⟨[(0,4),(3,5),(4,2)],7,(0,true),(4,true)⟩,
  ⟨[(0,4),(3,5),(4,3)],3,(0,true),(4,true)⟩,
  ⟨[(0,5),(3,0),(4,1)],3,(3,false),(0,false)⟩,
  ⟨[(0,5),(3,0),(4,2)],7,(3,false),(0,false)⟩,
  ⟨[(0,5),(3,0),(4,3)],7,(0,true),(5,true)⟩,
  ⟨[(0,5),(3,0),(4,4)],3,(0,true),(5,true)⟩,
  ⟨[(0,5),(3,1),(4,0)],0,(0,true),(5,false)⟩,
  ⟨[(0,5),(3,1),(4,2)],2,(3,false),(1,false)⟩,
  ⟨[(0,5),(3,1),(4,3)],6,(0,true),(5,true)⟩,
  ⟨[(0,5),(3,1),(4,4)],2,(0,true),(5,true)⟩,
  ⟨[(0,5),(3,2),(4,0)],1,(0,true),(5,false)⟩,
  ⟨[(0,5),(3,2),(4,1)],1,(3,false),(2,true)⟩,
  ⟨[(0,5),(3,2),(4,3)],1,(3,false),(2,false)⟩,
  ⟨[(0,5),(3,2),(4,4)],1,(0,true),(5,true)⟩,
  ⟨[(0,5),(3,3),(4,0)],2,(0,true),(5,false)⟩,
  ⟨[(0,5),(3,3),(4,1)],6,(0,true),(5,false)⟩,
  ⟨[(0,5),(3,3),(4,2)],2,(3,false),(3,true)⟩,
  ⟨[(0,5),(3,3),(4,4)],0,(0,true),(5,true)⟩,
  ⟨[(0,5),(3,4),(4,0)],3,(0,true),(5,false)⟩,
  ⟨[(0,5),(3,4),(4,1)],7,(0,true),(5,false)⟩,
  ⟨[(0,5),(3,4),(4,2)],7,(3,false),(4,true)⟩,
  ⟨[(0,5),(3,4),(4,3)],3,(3,false),(4,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_26 : PSlice 0 1 26 pShapes01 :=
  ⟨[
  ⟨[(1,0),(3,1),(4,2)],4,(4,true),(2,true)⟩,
  ⟨[(1,0),(3,1),(4,3)],9,(4,true),(3,true)⟩,
  ⟨[(1,0),(3,1),(4,4)],11,(3,false),(1,true)⟩,
  ⟨[(1,0),(3,1),(4,5)],8,(3,false),(1,true)⟩,
  ⟨[(1,0),(3,2),(4,1)],4,(3,false),(2,true)⟩,
  ⟨[(1,0),(3,2),(4,3)],5,(4,true),(3,true)⟩,
  ⟨[(1,0),(3,2),(4,4)],10,(3,false),(2,false)⟩,
  ⟨[(1,0),(3,2),(4,5)],11,(4,true),(5,false)⟩,
  ⟨[(1,0),(3,3),(4,1)],9,(3,false),(3,true)⟩,
  ⟨[(1,0),(3,3),(4,2)],5,(3,false),(3,true)⟩,
  ⟨[(1,0),(3,3),(4,4)],5,(3,false),(3,false)⟩,
  ⟨[(1,0),(3,3),(4,5)],9,(3,false),(3,false)⟩,
  ⟨[(1,0),(3,4),(4,1)],11,(4,true),(1,true)⟩,
  ⟨[(1,0),(3,4),(4,2)],10,(3,false),(4,true)⟩,
  ⟨[(1,0),(3,4),(4,3)],5,(4,true),(3,false)⟩,
  ⟨[(1,0),(3,4),(4,5)],4,(3,false),(4,false)⟩,
  ⟨[(1,0),(3,5),(4,1)],8,(3,false),(5,false)⟩,
  ⟨[(1,0),(3,5),(4,2)],11,(3,false),(5,false)⟩,
  ⟨[(1,0),(3,5),(4,3)],9,(4,true),(3,false)⟩,
  ⟨[(1,0),(3,5),(4,4)],4,(4,true),(4,false)⟩,
  ⟨[(1,1),(3,0),(4,2)],8,(3,false),(0,false)⟩,
  ⟨[(1,1),(3,0),(4,3)],11,(3,false),(0,false)⟩,
  ⟨[(1,1),(3,0),(4,4)],9,(4,true),(4,false)⟩,
  ⟨[(1,1),(3,0),(4,5)],4,(4,true),(5,false)⟩,
  ⟨[(1,1),(3,2),(4,0)],8,(3,false),(2,true)⟩,
  ⟨[(1,1),(3,2),(4,3)],4,(4,true),(3,true)⟩,
  ⟨[(1,1),(3,2),(4,4)],9,(4,true),(4,true)⟩,
  ⟨[(1,1),(3,2),(4,5)],11,(3,false),(2,true)⟩,
  ⟨[(1,1),(3,3),(4,0)],11,(4,true),(0,false)⟩,
  ⟨[(1,1),(3,3),(4,2)],4,(3,false),(3,true)⟩,
  ⟨[(1,1),(3,3),(4,4)],5,(4,true),(4,true)⟩,
  ⟨[(1,1),(3,3),(4,5)],10,(3,false),(3,false)⟩,
  ⟨[(1,1),(3,4),(4,0)],9,(3,false),(4,false)⟩,
  ⟨[(1,1),(3,4),(4,2)],9,(3,false),(4,true)⟩,
  ⟨[(1,1),(3,4),(4,3)],5,(3,false),(4,true)⟩,
  ⟨[(1,1),(3,4),(4,5)],5,(3,false),(4,false)⟩,
  ⟨[(1,1),(3,5),(4,0)],4,(3,false),(5,false)⟩,
  ⟨[(1,1),(3,5),(4,2)],11,(4,true),(2,true)⟩,
  ⟨[(1,1),(3,5),(4,3)],10,(3,false),(5,true)⟩,
  ⟨[(1,1),(3,5),(4,4)],5,(4,true),(4,false)⟩,
  ⟨[(1,2),(3,0),(4,1)],4,(3,false),(0,false)⟩,
  ⟨[(1,2),(3,0),(4,3)],11,(4,true),(3,true)⟩,
  ⟨[(1,2),(3,0),(4,4)],10,(3,false),(0,true)⟩,
  ⟨[(1,2),(3,0),(4,5)],5,(4,true),(5,false)⟩,
  ⟨[(1,2),(3,1),(4,0)],4,(4,true),(0,false)⟩,
  ⟨[(1,2),(3,1),(4,3)],8,(3,false),(1,false)⟩,
  ⟨[(1,2),(3,1),(4,4)],11,(3,false),(1,false)⟩,
  ⟨[(1,2),(3,1),(4,5)],9,(4,true),(5,false)⟩,
  ⟨[(1,2),(3,3),(4,0)],11,(3,false),(3,true)⟩,
  ⟨[(1,2),(3,3),(4,1)],8,(3,false),(3,true)⟩,
  ⟨[(1,2),(3,3),(4,4)],4,(4,true),(4,true)⟩,
  ⟨[(1,2),(3,3),(4,5)],9,(4,true),(5,true)⟩,
  ⟨[(1,2),(3,4),(4,0)],10,(3,false),(4,false)⟩,
  ⟨[(1,2),(3,4),(4,1)],11,(4,true),(1,false)⟩,
  ⟨[(1,2),(3,4),(4,3)],4,(3,false),(4,true)⟩,
  ⟨[(1,2),(3,4),(4,5)],5,(4,true),(5,true)⟩,
  ⟨[(1,2),(3,5),(4,0)],5,(3,false),(5,false)⟩,
  ⟨[(1,2),(3,5),(4,1)],9,(3,false),(5,false)⟩,
  ⟨[(1,2),(3,5),(4,3)],9,(3,false),(5,true)⟩,
  ⟨[(1,2),(3,5),(4,4)],5,(3,false),(5,true)⟩,
  ⟨[(1,3),(3,0),(4,1)],5,(3,false),(0,false)⟩,
  ⟨[(1,3),(3,0),(4,2)],9,(3,false),(0,false)⟩,
  ⟨[(1,3),(3,0),(4,4)],9,(3,false),(0,true)⟩,
  ⟨[(1,3),(3,0),(4,5)],5,(3,false),(0,true)⟩,
  ⟨[(1,3),(3,1),(4,0)],5,(4,true),(0,false)⟩,
  ⟨[(1,3),(3,1),(4,2)],4,(3,false),(1,false)⟩,
  ⟨[(1,3),(3,1),(4,4)],11,(4,true),(4,true)⟩,
  ⟨[(1,3),(3,1),(4,5)],10,(3,false),(1,true)⟩,
  ⟨[(1,3),(3,2),(4,0)],9,(4,true),(0,false)⟩,
  ⟨[(1,3),(3,2),(4,1)],4,(4,true),(1,false)⟩,
  ⟨[(1,3),(3,2),(4,4)],8,(3,false),(2,false)⟩,
  ⟨[(1,3),(3,2),(4,5)],11,(3,false),(2,false)⟩,
  ⟨[(1,3),(3,4),(4,0)],9,(4,true),(0,true)⟩,
  ⟨[(1,3),(3,4),(4,1)],11,(3,false),(4,true)⟩,
  ⟨[(1,3),(3,4),(4,2)],8,(3,false),(4,true)⟩,
  ⟨[(1,3),(3,4),(4,5)],4,(4,true),(5,true)⟩,
  ⟨[(1,3),(3,5),(4,0)],5,(4,true),(0,true)⟩,
  ⟨[(1,3),(3,5),(4,1)],10,(3,false),(5,false)⟩,
  ⟨[(1,3),(3,5),(4,2)],11,(4,true),(2,false)⟩,
  ⟨[(1,3),(3,5),(4,4)],4,(3,false),(5,true)⟩,
  ⟨[(1,4),(3,0),(4,1)],5,(4,true),(1,true)⟩,
  ⟨[(1,4),(3,0),(4,2)],10,(3,false),(0,false)⟩,
  ⟨[(1,4),(3,0),(4,3)],11,(4,true),(3,false)⟩,
  ⟨[(1,4),(3,0),(4,5)],4,(3,false),(0,true)⟩,
  ⟨[(1,4),(3,1),(4,0)],5,(3,false),(1,true)⟩,
  ⟨[(1,4),(3,1),(4,2)],5,(3,false),(1,false)⟩,
  ⟨[(1,4),(3,1),(4,3)],9,(3,false),(1,false)⟩,
  ⟨[(1,4),(3,1),(4,5)],9,(3,false),(1,true)⟩,
  ⟨[(1,4),(3,2),(4,0)],10,(3,false),(2,true)⟩,
  ⟨[(1,4),(3,2),(4,1)],5,(4,true),(1,false)⟩,
  ⟨[(1,4),(3,2),(4,3)],4,(3,false),(2,false)⟩,
  ⟨[(1,4),(3,2),(4,5)],11,(4,true),(5,true)⟩,
  ⟨[(1,4),(3,3),(4,0)],11,(3,false),(3,false)⟩,
  ⟨[(1,4),(3,3),(4,1)],9,(4,true),(1,false)⟩,
  ⟨[(1,4),(3,3),(4,2)],4,(4,true),(2,false)⟩,
  ⟨[(1,4),(3,3),(4,5)],8,(3,false),(3,false)⟩,
  ⟨[(1,4),(3,5),(4,0)],4,(4,true),(0,true)⟩,
  ⟨[(1,4),(3,5),(4,1)],9,(4,true),(1,true)⟩,
  ⟨[(1,4),(3,5),(4,2)],11,(3,false),(5,true)⟩,
  ⟨[(1,4),(3,5),(4,3)],8,(3,false),(5,true)⟩,
  ⟨[(1,5),(3,0),(4,1)],4,(4,true),(1,true)⟩,
  ⟨[(1,5),(3,0),(4,2)],9,(4,true),(2,true)⟩,
  ⟨[(1,5),(3,0),(4,3)],11,(3,false),(0,true)⟩,
  ⟨[(1,5),(3,0),(4,4)],8,(3,false),(0,true)⟩,
  ⟨[(1,5),(3,1),(4,0)],4,(3,false),(1,true)⟩,
  ⟨[(1,5),(3,1),(4,2)],5,(4,true),(2,true)⟩,
  ⟨[(1,5),(3,1),(4,3)],10,(3,false),(1,false)⟩,
  ⟨[(1,5),(3,1),(4,4)],11,(4,true),(4,false)⟩,
  ⟨[(1,5),(3,2),(4,0)],9,(3,false),(2,true)⟩,
  ⟨[(1,5),(3,2),(4,1)],5,(3,false),(2,true)⟩,
  ⟨[(1,5),(3,2),(4,3)],5,(3,false),(2,false)⟩,
  ⟨[(1,5),(3,2),(4,4)],9,(3,false),(2,false)⟩,
  ⟨[(1,5),(3,3),(4,0)],11,(4,true),(0,true)⟩,
  ⟨[(1,5),(3,3),(4,1)],10,(3,false),(3,true)⟩,
  ⟨[(1,5),(3,3),(4,2)],5,(4,true),(2,false)⟩,
  ⟨[(1,5),(3,3),(4,4)],4,(3,false),(3,false)⟩,
  ⟨[(1,5),(3,4),(4,0)],8,(3,false),(4,false)⟩,
  ⟨[(1,5),(3,4),(4,1)],11,(3,false),(4,false)⟩,
  ⟨[(1,5),(3,4),(4,2)],9,(4,true),(2,false)⟩,
  ⟨[(1,5),(3,4),(4,3)],4,(4,true),(3,false)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice01_28 : PSlice 0 1 28 pShapes01 :=
  ⟨[
  ⟨[(2,0),(3,1),(4,2)],0,(2,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,3)],1,(2,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,4)],2,(2,false),(0,false)⟩,
  ⟨[(2,0),(3,1),(4,5)],3,(2,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,1)],3,(4,true),(1,false)⟩,
  ⟨[(2,0),(3,2),(4,3)],1,(4,true),(3,true)⟩,
  ⟨[(2,0),(3,2),(4,4)],6,(2,false),(0,false)⟩,
  ⟨[(2,0),(3,2),(4,5)],7,(2,false),(0,false)⟩,
  ⟨[(2,0),(3,3),(4,1)],7,(4,true),(1,false)⟩,
  ⟨[(2,0),(3,3),(4,2)],2,(4,true),(2,false)⟩,
  ⟨[(2,0),(3,3),(4,4)],2,(4,true),(4,true)⟩,
  ⟨[(2,0),(3,3),(4,5)],7,(4,true),(5,true)⟩,
  ⟨[(2,0),(3,4),(4,1)],7,(2,false),(0,true)⟩,
  ⟨[(2,0),(3,4),(4,2)],6,(2,false),(0,true)⟩,
  ⟨[(2,0),(3,4),(4,3)],1,(4,true),(3,false)⟩,
  ⟨[(2,0),(3,4),(4,5)],3,(4,true),(5,true)⟩,
  ⟨[(2,0),(3,5),(4,1)],3,(2,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,2)],2,(2,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,3)],1,(2,false),(0,true)⟩,
  ⟨[(2,0),(3,5),(4,4)],0,(2,false),(0,true)⟩,
  ⟨[(2,1),(3,0),(4,2)],3,(2,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,3)],2,(2,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,4)],1,(2,false),(1,true)⟩,
  ⟨[(2,1),(3,0),(4,5)],0,(2,false),(1,true)⟩,
  ⟨[(2,1),(3,2),(4,0)],3,(2,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,3)],0,(2,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,4)],1,(2,false),(1,false)⟩,
  ⟨[(2,1),(3,2),(4,5)],2,(2,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,0)],7,(2,false),(1,false)⟩,
  ⟨[(2,1),(3,3),(4,2)],3,(4,true),(2,false)⟩,
  ⟨[(2,1),(3,3),(4,4)],1,(4,true),(4,true)⟩,
  ⟨[(2,1),(3,3),(4,5)],6,(2,false),(1,false)⟩,
  ⟨[(2,1),(3,4),(4,0)],7,(4,true),(0,true)⟩,
  ⟨[(2,1),(3,4),(4,2)],7,(4,true),(2,false)⟩,
  ⟨[(2,1),(3,4),(4,3)],2,(4,true),(3,false)⟩,
  ⟨[(2,1),(3,4),(4,5)],2,(4,true),(5,true)⟩,
  ⟨[(2,1),(3,5),(4,0)],3,(4,true),(0,true)⟩,
  ⟨[(2,1),(3,5),(4,2)],7,(2,false),(1,true)⟩,
  ⟨[(2,1),(3,5),(4,3)],6,(2,false),(1,true)⟩,
  ⟨[(2,1),(3,5),(4,4)],1,(4,true),(4,false)⟩,
  ⟨[(2,2),(3,0),(4,1)],3,(4,true),(1,true)⟩,
  ⟨[(2,2),(3,0),(4,3)],7,(2,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,4)],6,(2,false),(2,true)⟩,
  ⟨[(2,2),(3,0),(4,5)],1,(4,true),(5,false)⟩,
  ⟨[(2,2),(3,1),(4,0)],0,(2,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,3)],3,(2,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,4)],2,(2,false),(2,true)⟩,
  ⟨[(2,2),(3,1),(4,5)],1,(2,false),(2,true)⟩,
  ⟨[(2,2),(3,3),(4,0)],2,(2,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,1)],3,(2,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,4)],0,(2,false),(2,false)⟩,
  ⟨[(2,2),(3,3),(4,5)],1,(2,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,0)],6,(2,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,1)],7,(2,false),(2,false)⟩,
  ⟨[(2,2),(3,4),(4,3)],3,(4,true),(3,false)⟩,
  ⟨[(2,2),(3,4),(4,5)],1,(4,true),(5,true)⟩,
  ⟨[(2,2),(3,5),(4,0)],2,(4,true),(0,true)⟩,
  ⟨[(2,2),(3,5),(4,1)],7,(4,true),(1,true)⟩,
  ⟨[(2,2),(3,5),(4,3)],7,(4,true),(3,false)⟩,
  ⟨[(2,2),(3,5),(4,4)],2,(4,true),(4,false)⟩,
  ⟨[(2,3),(3,0),(4,1)],2,(4,true),(1,true)⟩,
  ⟨[(2,3),(3,0),(4,2)],7,(4,true),(2,true)⟩,
  ⟨[(2,3),(3,0),(4,4)],7,(4,true),(4,false)⟩,
  ⟨[(2,3),(3,0),(4,5)],2,(4,true),(5,false)⟩,
  ⟨[(2,3),(3,1),(4,0)],1,(4,true),(0,false)⟩,
  ⟨[(2,3),(3,1),(4,2)],3,(4,true),(2,true)⟩,
  ⟨[(2,3),(3,1),(4,4)],7,(2,false),(3,true)⟩,
  ⟨[(2,3),(3,1),(4,5)],6,(2,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,0)],1,(2,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,1)],0,(2,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,4)],3,(2,false),(3,true)⟩,
  ⟨[(2,3),(3,2),(4,5)],2,(2,false),(3,true)⟩,
  ⟨[(2,3),(3,4),(4,0)],1,(2,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,1)],2,(2,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,2)],3,(2,false),(3,false)⟩,
  ⟨[(2,3),(3,4),(4,5)],0,(2,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,0)],1,(4,true),(0,true)⟩,
  ⟨[(2,3),(3,5),(4,1)],6,(2,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,2)],7,(2,false),(3,false)⟩,
  ⟨[(2,3),(3,5),(4,4)],3,(4,true),(4,false)⟩,
  ⟨[(2,4),(3,0),(4,1)],1,(4,true),(1,true)⟩,
  ⟨[(2,4),(3,0),(4,2)],6,(2,false),(4,false)⟩,
  ⟨[(2,4),(3,0),(4,3)],7,(2,false),(4,false)⟩,
  ⟨[(2,4),(3,0),(4,5)],3,(4,true),(5,false)⟩,
  ⟨[(2,4),(3,1),(4,0)],2,(4,true),(0,false)⟩,
  ⟨[(2,4),(3,1),(4,2)],2,(4,true),(2,true)⟩,
  ⟨[(2,4),(3,1),(4,3)],7,(4,true),(3,true)⟩,
  ⟨[(2,4),(3,1),(4,5)],7,(4,true),(5,false)⟩,
  ⟨[(2,4),(3,2),(4,0)],6,(2,false),(4,true)⟩,
  ⟨[(2,4),(3,2),(4,1)],1,(4,true),(1,false)⟩,
  ⟨[(2,4),(3,2),(4,3)],3,(4,true),(3,true)⟩,
  ⟨[(2,4),(3,2),(4,5)],7,(2,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,0)],2,(2,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,1)],1,(2,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,2)],0,(2,false),(4,true)⟩,
  ⟨[(2,4),(3,3),(4,5)],3,(2,false),(4,true)⟩,
  ⟨[(2,4),(3,5),(4,0)],0,(2,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,1)],1,(2,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,2)],2,(2,false),(4,false)⟩,
  ⟨[(2,4),(3,5),(4,3)],3,(2,false),(4,false)⟩,
  ⟨[(2,5),(3,0),(4,1)],0,(2,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,2)],1,(2,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,3)],2,(2,false),(5,false)⟩,
  ⟨[(2,5),(3,0),(4,4)],3,(2,false),(5,false)⟩,
  ⟨[(2,5),(3,1),(4,0)],3,(4,true),(0,false)⟩,
  ⟨[(2,5),(3,1),(4,2)],1,(4,true),(2,true)⟩,
  ⟨[(2,5),(3,1),(4,3)],6,(2,false),(5,false)⟩,
  ⟨[(2,5),(3,1),(4,4)],7,(2,false),(5,false)⟩,
  ⟨[(2,5),(3,2),(4,0)],7,(4,true),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,1)],2,(4,true),(1,false)⟩,
  ⟨[(2,5),(3,2),(4,3)],2,(4,true),(3,true)⟩,
  ⟨[(2,5),(3,2),(4,4)],7,(4,true),(4,true)⟩,
  ⟨[(2,5),(3,3),(4,0)],7,(2,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,1)],6,(2,false),(5,true)⟩,
  ⟨[(2,5),(3,3),(4,2)],1,(4,true),(2,false)⟩,
  ⟨[(2,5),(3,3),(4,4)],3,(4,true),(4,true)⟩,
  ⟨[(2,5),(3,4),(4,0)],3,(2,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,1)],2,(2,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,2)],1,(2,false),(5,true)⟩,
  ⟨[(2,5),(3,4),(4,3)],0,(2,false),(5,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSlices01 : ∀ m : Fin 32, Nonempty (PSlice 0 1 m pShapes01) := by
  intro m
  fin_cases m
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice01_7⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice01_11⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice01_13⟩
  · exact ⟨pSlice01_14⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice01_19⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice01_21⟩
  · exact ⟨pSlice01_22⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice01_25⟩
  · exact ⟨pSlice01_26⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice01_28⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_0_1 : OSlice 0 1 (pShapes01 0) 1 :=
  ⟨[
  ⟨[(3,1),(4,2)],[(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,4)],[(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,6)],[(3,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_0_2 : OSlice 0 1 (pShapes01 0) 2 :=
  ⟨[
  ⟨[(3,2),(4,1)],[(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,4)],[(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,6)],[(3,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_0_4 : OSlice 0 1 (pShapes01 0) 4 :=
  ⟨[
  ⟨[(3,4),(4,1)],[(3,1),(4,4)],(2,true),(2,true),(0,false)⟩,
  ⟨[(3,4),(4,2)],[(3,1),(4,6)],(2,true),(2,true),(3,true)⟩,
  ⟨[(3,4),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,6)],[(3,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_0_5 : OSlice 0 1 (pShapes01 0) 5 :=
  ⟨[
  ⟨[(3,5),(4,1)],[(3,1),(4,5)],(2,true),(2,true),(0,false)⟩,
  ⟨[(3,5),(4,2)],[(3,1),(4,5)],(2,true),(2,true),(3,true)⟩,
  ⟨[(3,5),(4,4)],[(3,4),(4,5)],(2,true),(2,true),(0,false)⟩,
  ⟨[(3,5),(4,6)],[(3,4),(4,5)],(2,true),(2,true),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_0_6 : OSlice 0 1 (pShapes01 0) 6 :=
  ⟨[
  ⟨[(3,6),(4,1)],[(3,1),(4,6)],(2,true),(2,true),(0,false)⟩,
  ⟨[(3,6),(4,2)],[(3,1),(4,4)],(2,true),(2,true),(3,true)⟩,
  ⟨[(3,6),(4,4)],[(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_0 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 0) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_0_1⟩
  · exact ⟨oSlice01_0_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_0_4⟩
  · exact ⟨oSlice01_0_5⟩
  · exact ⟨oSlice01_0_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_1_1 : OSlice 0 1 (pShapes01 1) 1 :=
  ⟨[
  ⟨[(3,1),(4,2)],[(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,4)],[(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,6)],[(3,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_1_2 : OSlice 0 1 (pShapes01 1) 2 :=
  ⟨[
  ⟨[(3,2),(4,1)],[(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,4)],[(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,6)],[(3,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_1_4 : OSlice 0 1 (pShapes01 1) 4 :=
  ⟨[
  ⟨[(3,4),(4,1)],[(3,4),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,2)],[(3,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,6)],[(3,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_1_5 : OSlice 0 1 (pShapes01 1) 5 :=
  ⟨[
  ⟨[(3,5),(4,1)],[(3,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,5),(4,2)],[(3,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,5),(4,4)],[(3,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,5),(4,6)],[(3,5),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_1_6 : OSlice 0 1 (pShapes01 1) 6 :=
  ⟨[
  ⟨[(3,6),(4,1)],[(3,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,2)],[(3,4),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,4)],[(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_1 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 1) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_1_1⟩
  · exact ⟨oSlice01_1_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_1_4⟩
  · exact ⟨oSlice01_1_5⟩
  · exact ⟨oSlice01_1_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_2_1 : OSlice 0 1 (pShapes01 2) 1 :=
  ⟨[
  ⟨[(3,1),(4,2)],[(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,4)],[(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,6)],[(3,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_2_2 : OSlice 0 1 (pShapes01 2) 2 :=
  ⟨[
  ⟨[(3,2),(4,1)],[(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,4)],[(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,6)],[(3,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_2_4 : OSlice 0 1 (pShapes01 2) 4 :=
  ⟨[
  ⟨[(3,4),(4,1)],[(3,4),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,2)],[(3,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,6)],[(3,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_2_5 : OSlice 0 1 (pShapes01 2) 5 :=
  ⟨[
  ⟨[(3,5),(4,1)],[(3,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,5),(4,2)],[(3,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,5),(4,4)],[(3,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,5),(4,6)],[(3,5),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_2_6 : OSlice 0 1 (pShapes01 2) 6 :=
  ⟨[
  ⟨[(3,6),(4,1)],[(3,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,2)],[(3,4),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,4)],[(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_2 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 2) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_2_1⟩
  · exact ⟨oSlice01_2_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_2_4⟩
  · exact ⟨oSlice01_2_5⟩
  · exact ⟨oSlice01_2_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_3_1 : OSlice 0 1 (pShapes01 3) 1 :=
  ⟨[
  ⟨[(3,1),(4,2)],[(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,4)],[(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,6)],[(3,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_3_2 : OSlice 0 1 (pShapes01 3) 2 :=
  ⟨[
  ⟨[(3,2),(4,1)],[(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,4)],[(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,6)],[(3,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_3_4 : OSlice 0 1 (pShapes01 3) 4 :=
  ⟨[
  ⟨[(3,4),(4,1)],[(3,4),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,2)],[(3,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,6)],[(3,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_3_5 : OSlice 0 1 (pShapes01 3) 5 :=
  ⟨[
  ⟨[(3,5),(4,1)],[(3,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,5),(4,2)],[(3,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,5),(4,4)],[(3,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,5),(4,6)],[(3,5),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_3_6 : OSlice 0 1 (pShapes01 3) 6 :=
  ⟨[
  ⟨[(3,6),(4,1)],[(3,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,2)],[(3,4),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,4)],[(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_3 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 3) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_3_1⟩
  · exact ⟨oSlice01_3_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_3_4⟩
  · exact ⟨oSlice01_3_5⟩
  · exact ⟨oSlice01_3_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_4_1 : OSlice 0 1 (pShapes01 4) 1 :=
  ⟨[
  ⟨[(2,1),(4,2)],[(2,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,4)],[(2,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,6)],[(2,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_4_2 : OSlice 0 1 (pShapes01 4) 2 :=
  ⟨[
  ⟨[(2,2),(4,1)],[(2,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,4)],[(2,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,6)],[(2,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_4_4 : OSlice 0 1 (pShapes01 4) 4 :=
  ⟨[
  ⟨[(2,4),(4,1)],[(2,4),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,2)],[(2,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,6)],[(2,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_4_5 : OSlice 0 1 (pShapes01 4) 5 :=
  ⟨[
  ⟨[(2,5),(4,1)],[(2,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(4,2)],[(2,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,5),(4,4)],[(2,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(4,6)],[(2,5),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_4_6 : OSlice 0 1 (pShapes01 4) 6 :=
  ⟨[
  ⟨[(2,6),(4,1)],[(2,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,2)],[(2,4),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,4)],[(2,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_4 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 4) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_4_1⟩
  · exact ⟨oSlice01_4_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_4_4⟩
  · exact ⟨oSlice01_4_5⟩
  · exact ⟨oSlice01_4_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_5_1 : OSlice 0 1 (pShapes01 5) 1 :=
  ⟨[
  ⟨[(2,1),(4,2)],[(2,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,4)],[(2,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,6)],[(2,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_5_2 : OSlice 0 1 (pShapes01 5) 2 :=
  ⟨[
  ⟨[(2,2),(4,1)],[(2,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,4)],[(2,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,6)],[(2,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_5_4 : OSlice 0 1 (pShapes01 5) 4 :=
  ⟨[
  ⟨[(2,4),(4,1)],[(2,4),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,2)],[(2,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,6)],[(2,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_5_5 : OSlice 0 1 (pShapes01 5) 5 :=
  ⟨[
  ⟨[(2,5),(4,1)],[(2,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(4,2)],[(2,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,5),(4,4)],[(2,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(4,6)],[(2,5),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_5_6 : OSlice 0 1 (pShapes01 5) 6 :=
  ⟨[
  ⟨[(2,6),(4,1)],[(2,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,2)],[(2,4),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,4)],[(2,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_5 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 5) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_5_1⟩
  · exact ⟨oSlice01_5_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_5_4⟩
  · exact ⟨oSlice01_5_5⟩
  · exact ⟨oSlice01_5_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_6_1 : OSlice 0 1 (pShapes01 6) 1 :=
  ⟨[
  ⟨[(3,1),(4,2)],[(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,4)],[(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,6)],[(3,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_6_2 : OSlice 0 1 (pShapes01 6) 2 :=
  ⟨[
  ⟨[(3,2),(4,1)],[(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,4)],[(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,6)],[(3,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_6_4 : OSlice 0 1 (pShapes01 6) 4 :=
  ⟨[
  ⟨[(3,4),(4,1)],[(3,1),(4,4)],(2,true),(4,true),(0,false)⟩,
  ⟨[(3,4),(4,2)],[(3,1),(4,6)],(2,true),(4,true),(3,true)⟩,
  ⟨[(3,4),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,6)],[(3,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_6_5 : OSlice 0 1 (pShapes01 6) 5 :=
  ⟨[
  ⟨[(3,5),(4,1)],[(3,1),(4,5)],(2,true),(4,true),(0,false)⟩,
  ⟨[(3,5),(4,2)],[(3,1),(4,5)],(2,true),(4,true),(3,true)⟩,
  ⟨[(3,5),(4,4)],[(3,4),(4,5)],(2,true),(4,true),(0,false)⟩,
  ⟨[(3,5),(4,6)],[(3,4),(4,5)],(2,true),(4,true),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_6_6 : OSlice 0 1 (pShapes01 6) 6 :=
  ⟨[
  ⟨[(3,6),(4,1)],[(3,1),(4,6)],(2,true),(4,true),(0,false)⟩,
  ⟨[(3,6),(4,2)],[(3,1),(4,4)],(2,true),(4,true),(3,true)⟩,
  ⟨[(3,6),(4,4)],[(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_6 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 6) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_6_1⟩
  · exact ⟨oSlice01_6_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_6_4⟩
  · exact ⟨oSlice01_6_5⟩
  · exact ⟨oSlice01_6_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_7_1 : OSlice 0 1 (pShapes01 7) 1 :=
  ⟨[
  ⟨[(3,1),(4,2)],[(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,4)],[(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,1),(4,6)],[(3,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_7_2 : OSlice 0 1 (pShapes01 7) 2 :=
  ⟨[
  ⟨[(3,2),(4,1)],[(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,4)],[(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,5)],[(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,2),(4,6)],[(3,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_7_4 : OSlice 0 1 (pShapes01 7) 4 :=
  ⟨[
  ⟨[(3,4),(4,1)],[(3,4),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,2)],[(3,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,4),(4,6)],[(3,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_7_5 : OSlice 0 1 (pShapes01 7) 5 :=
  ⟨[
  ⟨[(3,5),(4,1)],[(3,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,5),(4,2)],[(3,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,5),(4,4)],[(3,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(3,5),(4,6)],[(3,5),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_7_6 : OSlice 0 1 (pShapes01 7) 6 :=
  ⟨[
  ⟨[(3,6),(4,1)],[(3,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,2)],[(3,4),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,4)],[(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(3,6),(4,5)],[(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_7 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 7) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_7_1⟩
  · exact ⟨oSlice01_7_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_7_4⟩
  · exact ⟨oSlice01_7_5⟩
  · exact ⟨oSlice01_7_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_8_1 : OSlice 0 1 (pShapes01 8) 1 :=
  ⟨[
  ⟨[(2,1),(4,2)],[(2,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,4)],[(2,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,6)],[(2,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_8_2 : OSlice 0 1 (pShapes01 8) 2 :=
  ⟨[
  ⟨[(2,2),(4,1)],[(2,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,4)],[(2,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,6)],[(2,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_8_4 : OSlice 0 1 (pShapes01 8) 4 :=
  ⟨[
  ⟨[(2,4),(4,1)],[(2,1),(4,4)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,4),(4,2)],[(2,1),(4,6)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,4),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,6)],[(2,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_8_5 : OSlice 0 1 (pShapes01 8) 5 :=
  ⟨[
  ⟨[(2,5),(4,1)],[(2,1),(4,5)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(4,2)],[(2,1),(4,5)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,5),(4,4)],[(2,4),(4,5)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(4,6)],[(2,4),(4,5)],(1,true),(2,true),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_8_6 : OSlice 0 1 (pShapes01 8) 6 :=
  ⟨[
  ⟨[(2,6),(4,1)],[(2,1),(4,6)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(4,2)],[(2,1),(4,4)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,6),(4,4)],[(2,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_8 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 8) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_8_1⟩
  · exact ⟨oSlice01_8_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_8_4⟩
  · exact ⟨oSlice01_8_5⟩
  · exact ⟨oSlice01_8_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_9_1 : OSlice 0 1 (pShapes01 9) 1 :=
  ⟨[
  ⟨[(2,1),(4,2)],[(2,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,4)],[(2,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,6)],[(2,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_9_2 : OSlice 0 1 (pShapes01 9) 2 :=
  ⟨[
  ⟨[(2,2),(4,1)],[(2,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,4)],[(2,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,6)],[(2,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_9_4 : OSlice 0 1 (pShapes01 9) 4 :=
  ⟨[
  ⟨[(2,4),(4,1)],[(2,4),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,2)],[(2,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,6)],[(2,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_9_5 : OSlice 0 1 (pShapes01 9) 5 :=
  ⟨[
  ⟨[(2,5),(4,1)],[(2,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(4,2)],[(2,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,5),(4,4)],[(2,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(4,6)],[(2,5),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_9_6 : OSlice 0 1 (pShapes01 9) 6 :=
  ⟨[
  ⟨[(2,6),(4,1)],[(2,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,2)],[(2,4),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,4)],[(2,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_9 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 9) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_9_1⟩
  · exact ⟨oSlice01_9_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_9_4⟩
  · exact ⟨oSlice01_9_5⟩
  · exact ⟨oSlice01_9_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_10_1 : OSlice 0 1 (pShapes01 10) 1 :=
  ⟨[
  ⟨[(2,1),(4,2)],[(2,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,4)],[(2,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,6)],[(2,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_10_2 : OSlice 0 1 (pShapes01 10) 2 :=
  ⟨[
  ⟨[(2,2),(4,1)],[(2,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,4)],[(2,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,6)],[(2,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_10_4 : OSlice 0 1 (pShapes01 10) 4 :=
  ⟨[
  ⟨[(2,4),(4,1)],[(2,1),(4,4)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,4),(4,2)],[(2,1),(4,6)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,4),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,6)],[(2,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_10_5 : OSlice 0 1 (pShapes01 10) 5 :=
  ⟨[
  ⟨[(2,5),(4,1)],[(2,1),(4,5)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(4,2)],[(2,1),(4,5)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,5),(4,4)],[(2,4),(4,5)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,5),(4,6)],[(2,4),(4,5)],(1,true),(2,true),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_10_6 : OSlice 0 1 (pShapes01 10) 6 :=
  ⟨[
  ⟨[(2,6),(4,1)],[(2,1),(4,6)],(1,true),(2,true),(0,false)⟩,
  ⟨[(2,6),(4,2)],[(2,1),(4,4)],(1,true),(2,true),(3,true)⟩,
  ⟨[(2,6),(4,4)],[(2,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_10 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 10) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_10_1⟩
  · exact ⟨oSlice01_10_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_10_4⟩
  · exact ⟨oSlice01_10_5⟩
  · exact ⟨oSlice01_10_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_11_1 : OSlice 0 1 (pShapes01 11) 1 :=
  ⟨[
  ⟨[(2,1),(4,2)],[(2,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,4)],[(2,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(4,6)],[(2,1),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_11_2 : OSlice 0 1 (pShapes01 11) 2 :=
  ⟨[
  ⟨[(2,2),(4,1)],[(2,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,4)],[(2,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,5)],[(2,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(4,6)],[(2,1),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_11_4 : OSlice 0 1 (pShapes01 11) 4 :=
  ⟨[
  ⟨[(2,4),(4,1)],[(2,4),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,2)],[(2,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(4,6)],[(2,4),(4,6)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_11_5 : OSlice 0 1 (pShapes01 11) 5 :=
  ⟨[
  ⟨[(2,5),(4,1)],[(2,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(4,2)],[(2,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,5),(4,4)],[(2,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,5),(4,6)],[(2,5),(4,4)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice01_11_6 : OSlice 0 1 (pShapes01 11) 6 :=
  ⟨[
  ⟨[(2,6),(4,1)],[(2,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,2)],[(2,4),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,4)],[(2,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(4,5)],[(2,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices01_11 : ∀ z : Fin 7, Nonempty (OSlice 0 1 (pShapes01 11) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_11_1⟩
  · exact ⟨oSlice01_11_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice01_11_4⟩
  · exact ⟨oSlice01_11_5⟩
  · exact ⟨oSlice01_11_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pShapes10 (k : Fin 12) : List WP :=
  match k.val with

  | _ => [(0,1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice10_1 : PSlice 1 0 1 pShapes10 :=
  ⟨[
  ⟨[(0,1)],0,(0,false),(0,false)⟩,
  ⟨[(0,2)],0,(0,false),(3,true)⟩,
  ⟨[(0,4)],0,(0,false),(3,false)⟩,
  ⟨[(0,5)],0,(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice10_2 : PSlice 1 0 2 pShapes10 :=
  ⟨[
  ⟨[(1,1)],0,(1,false),(0,false)⟩,
  ⟨[(1,2)],0,(1,false),(3,true)⟩,
  ⟨[(1,4)],0,(1,false),(3,false)⟩,
  ⟨[(1,5)],0,(1,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice10_4 : PSlice 1 0 4 pShapes10 :=
  ⟨[
  ⟨[(2,1)],0,(2,false),(0,false)⟩,
  ⟨[(2,2)],0,(2,false),(3,true)⟩,
  ⟨[(2,4)],0,(2,false),(3,false)⟩,
  ⟨[(2,5)],0,(2,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice10_8 : PSlice 1 0 8 pShapes10 :=
  ⟨[
  ⟨[(3,1)],0,(3,false),(0,false)⟩,
  ⟨[(3,2)],0,(3,false),(3,true)⟩,
  ⟨[(3,4)],0,(3,false),(3,false)⟩,
  ⟨[(3,5)],0,(3,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice10_16 : PSlice 1 0 16 pShapes10 :=
  ⟨[
  ⟨[(4,1)],0,(4,false),(0,false)⟩,
  ⟨[(4,2)],0,(4,false),(3,true)⟩,
  ⟨[(4,4)],0,(4,false),(3,false)⟩,
  ⟨[(4,5)],0,(4,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSlices10 : ∀ m : Fin 32, Nonempty (PSlice 1 0 m pShapes10) := by
  intro m
  fin_cases m
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice10_1⟩
  · exact ⟨pSlice10_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice10_4⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice10_8⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice10_16⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice10_0_0 : OSlice 1 0 (pShapes10 0) 0 :=
  ⟨[
  ⟨[(1,0),(2,1),(3,2),(4,3)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,2),(4,4)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,2),(4,5)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,2),(4,6)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,3),(4,2)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,3),(4,4)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,3),(4,5)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,3),(4,6)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,4),(4,2)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,4),(4,3)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,4),(4,5)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,4),(4,6)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,5),(4,2)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,5),(4,3)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,5),(4,4)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,0),(2,1),(3,5),(4,6)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,6),(4,2)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,6),(4,3)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,6),(4,4)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,1),(3,6),(4,5)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,0),(2,2),(3,1),(4,3)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,1),(4,4)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,1),(4,5)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,1),(4,6)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,3),(4,1)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,0),(2,2),(3,3),(4,4)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,0),(2,2),(3,3),(4,5)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,3),(4,6)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,4),(4,1)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,4),(4,3)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,0),(2,2),(3,4),(4,5)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,0),(2,2),(3,4),(4,6)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,5),(4,1)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,5),(4,3)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,5),(4,4)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,0),(2,2),(3,5),(4,6)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,0),(2,2),(3,6),(4,1)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,6),(4,3)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,2),(3,6),(4,4)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,0),(2,2),(3,6),(4,5)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,0),(2,3),(3,1),(4,2)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,0),(2,3),(3,1),(4,4)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,3),(3,1),(4,5)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,3),(3,1),(4,6)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,0),(2,3),(3,2),(4,1)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,0),(2,3),(3,2),(4,4)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,0),(2,3),(3,2),(4,5)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,3),(3,2),(4,6)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,3),(3,4),(4,1)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,0),(2,3),(3,4),(4,2)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,0),(2,3),(3,4),(4,5)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,0),(2,3),(3,4),(4,6)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,0),(2,3),(3,5),(4,1)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,3),(3,5),(4,2)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,0),(2,3),(3,5),(4,4)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,0),(2,3),(3,5),(4,6)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,0),(2,3),(3,6),(4,1)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,0),(2,3),(3,6),(4,2)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,0),(2,3),(3,6),(4,4)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,0),(2,3),(3,6),(4,5)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,0),(2,4),(3,1),(4,2)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,0),(2,4),(3,1),(4,3)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,0),(2,4),(3,1),(4,5)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(3,1),(4,6)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,0),(2,4),(3,2),(4,1)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,0),(2,4),(3,2),(4,3)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,0),(2,4),(3,2),(4,5)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,0),(2,4),(3,2),(4,6)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(3,3),(4,1)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,0),(2,4),(3,3),(4,2)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,0),(2,4),(3,3),(4,5)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,0),(2,4),(3,3),(4,6)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,0),(2,4),(3,5),(4,1)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(3,5),(4,2)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(3,5),(4,3)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,0),(2,4),(3,5),(4,6)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,0),(2,4),(3,6),(4,1)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,0),(2,4),(3,6),(4,2)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(3,6),(4,3)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,4),(3,6),(4,5)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,0),(2,5),(3,1),(4,2)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,0),(2,5),(3,1),(4,3)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,0),(2,5),(3,1),(4,4)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,1),(4,6)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,2),(4,1)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,0),(2,5),(3,2),(4,3)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,0),(2,5),(3,2),(4,4)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,2),(4,6)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,3),(4,1)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,3),(4,2)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,0),(2,5),(3,3),(4,4)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,0),(2,5),(3,3),(4,6)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,4),(4,1)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,4),(4,2)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,4),(4,3)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,0),(2,5),(3,4),(4,6)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,0),(2,5),(3,6),(4,1)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,6),(4,2)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,6),(4,3)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,5),(3,6),(4,4)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,1),(4,2)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,0),(2,6),(3,1),(4,3)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,1),(4,4)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,1),(4,5)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,2),(4,1)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,2),(4,3)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,0),(2,6),(3,2),(4,4)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,2),(4,5)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,3),(4,1)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,3),(4,2)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,3),(4,4)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,3),(4,5)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,4),(4,1)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,4),(4,2)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,4),(4,3)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,4),(4,5)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,5),(4,1)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,5),(4,2)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,5),(4,3)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(0,true)⟩,
  ⟨[(1,0),(2,6),(3,5),(4,4)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice10_0_1 : OSlice 1 0 (pShapes10 0) 1 :=
  ⟨[
  ⟨[(1,1),(2,0),(3,2),(4,3)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,1),(2,0),(3,2),(4,4)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,2),(4,5)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,2),(4,6)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,3),(4,2)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,3),(4,4)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,1),(2,0),(3,3),(4,5)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,3),(4,6)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,4),(4,2)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,4),(4,3)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,4),(4,5)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,4),(4,6)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,5),(4,2)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,5),(4,3)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,5),(4,4)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,5),(4,6)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,6),(4,2)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,6),(4,3)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,6),(4,4)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,0),(3,6),(4,5)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,2),(3,0),(4,3)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,0),(4,4)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,0),(4,5)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,0),(4,6)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,1),(2,2),(3,3),(4,0)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,3),(4,4)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,3),(4,5)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,3),(4,6)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,4),(4,0)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,4),(4,3)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,4),(4,5)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,4),(4,6)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,5),(4,0)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,5),(4,3)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,5),(4,4)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,5),(4,6)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,6),(4,0)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,6),(4,3)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,6),(4,4)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,2),(3,6),(4,5)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,1),(2,3),(3,0),(4,2)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,0),(4,4)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,0),(4,5)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,1),(2,3),(3,0),(4,6)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,1),(2,3),(3,2),(4,0)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,2),(4,4)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,2),(4,5)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,2),(4,6)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,4),(4,0)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,4),(4,2)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,1),(2,3),(3,4),(4,5)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,1),(2,3),(3,4),(4,6)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,5),(4,0)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,5),(4,2)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,5),(4,4)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,1),(2,3),(3,5),(4,6)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,1),(2,3),(3,6),(4,0)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,1),(2,3),(3,6),(4,2)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,6),(4,4)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,3),(3,6),(4,5)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,1),(2,4),(3,0),(4,2)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,1),(2,4),(3,0),(4,3)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,4),(3,0),(4,5)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,1),(2,4),(3,0),(4,6)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,1),(2,4),(3,2),(4,0)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,4),(3,2),(4,3)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,1),(2,4),(3,2),(4,5)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,4),(3,2),(4,6)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,4),(3,3),(4,0)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,4),(3,3),(4,2)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,1),(2,4),(3,3),(4,5)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,1),(2,4),(3,3),(4,6)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,4),(3,5),(4,0)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,1),(2,4),(3,5),(4,2)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,1),(2,4),(3,5),(4,3)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,1),(2,4),(3,5),(4,6)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,1),(2,4),(3,6),(4,0)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,1),(2,4),(3,6),(4,2)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(1,false)⟩,
  ⟨[(1,1),(2,4),(3,6),(4,3)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,1),(2,4),(3,6),(4,5)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,1),(2,5),(3,0),(4,2)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,1),(2,5),(3,0),(4,3)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(3,0),(4,4)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(3,0),(4,6)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,1),(2,5),(3,2),(4,0)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,1),(2,5),(3,2),(4,3)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,1),(2,5),(3,2),(4,4)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,1),(2,5),(3,2),(4,6)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(3,3),(4,0)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(3,3),(4,2)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,1),(2,5),(3,3),(4,4)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,1),(2,5),(3,3),(4,6)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,1),(2,5),(3,4),(4,0)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,1),(2,5),(3,4),(4,2)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,1),(2,5),(3,4),(4,3)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,1),(2,5),(3,4),(4,6)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,1),(2,5),(3,6),(4,0)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,1),(2,5),(3,6),(4,2)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(3,6),(4,3)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,5),(3,6),(4,4)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,1),(2,6),(3,0),(4,2)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,0),(4,3)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,0),(4,4)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,0),(4,5)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,2),(4,0)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,2),(4,3)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,1),(2,6),(3,2),(4,4)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,1),(2,6),(3,2),(4,5)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,3),(4,0)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,3),(4,2)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,1),(2,6),(3,3),(4,4)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,1),(2,6),(3,3),(4,5)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,4),(4,0)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,4),(4,2)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,4),(4,3)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,1),(2,6),(3,4),(4,5)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,1),(2,6),(3,5),(4,0)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,1),(2,6),(3,5),(4,2)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,5),(4,3)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(1,true)⟩,
  ⟨[(1,1),(2,6),(3,5),(4,4)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(4,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice10_0_2 : OSlice 1 0 (pShapes10 0) 2 :=
  ⟨[
  ⟨[(1,2),(2,0),(3,1),(4,3)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,1),(4,4)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,1),(4,5)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,1),(4,6)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,3),(4,1)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,3),(4,4)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,0),(3,3),(4,5)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,2),(2,0),(3,3),(4,6)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,4),(4,1)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,4),(4,3)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,2),(2,0),(3,4),(4,5)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,2),(2,0),(3,4),(4,6)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,5),(4,1)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,5),(4,3)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,5),(4,4)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,2),(2,0),(3,5),(4,6)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,2),(2,0),(3,6),(4,1)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,2),(2,0),(3,6),(4,3)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,6),(4,4)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,0),(3,6),(4,5)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,2),(2,1),(3,0),(4,3)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,0),(4,4)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,0),(4,5)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,0),(4,6)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,3),(4,0)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,3),(4,4)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,1),(3,3),(4,5)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,3),(4,6)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,4),(4,0)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,4),(4,3)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,4),(4,5)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,2),(2,1),(3,4),(4,6)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,5),(4,0)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,5),(4,3)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,5),(4,4)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,5),(4,6)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,6),(4,0)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,6),(4,3)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,6),(4,4)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,1),(3,6),(4,5)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,3),(3,0),(4,1)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,0),(4,4)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,0),(4,5)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,0),(4,6)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,2),(2,3),(3,1),(4,0)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,3),(3,1),(4,4)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,1),(4,5)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,1),(4,6)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,4),(4,0)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,4),(4,1)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,4),(4,5)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,4),(4,6)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,5),(4,0)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,5),(4,1)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,5),(4,4)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,5),(4,6)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,6),(4,0)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,6),(4,1)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,6),(4,4)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,3),(3,6),(4,5)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,0),(4,1)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,2),(2,4),(3,0),(4,3)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,0),(4,5)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,0),(4,6)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,2),(2,4),(3,1),(4,0)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,4),(3,1),(4,3)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,1),(4,5)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,1),(4,6)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,2),(2,4),(3,3),(4,0)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,3),(4,1)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,3),(4,5)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,3),(4,6)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,5),(4,0)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,5),(4,1)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,5),(4,3)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,2),(2,4),(3,5),(4,6)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,2),(2,4),(3,6),(4,0)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,2),(2,4),(3,6),(4,1)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,6),(4,3)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,4),(3,6),(4,5)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,2),(2,5),(3,0),(4,1)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,2),(2,5),(3,0),(4,3)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,5),(3,0),(4,4)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,2),(2,5),(3,0),(4,6)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,2),(2,5),(3,1),(4,0)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,5),(3,1),(4,3)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,5),(3,1),(4,4)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,5),(3,1),(4,6)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,2),(2,5),(3,3),(4,0)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,5),(3,3),(4,1)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,2),(2,5),(3,3),(4,4)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,5),(3,3),(4,6)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,5),(3,4),(4,0)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,5),(3,4),(4,1)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(2,false)⟩,
  ⟨[(1,2),(2,5),(3,4),(4,3)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,2),(2,5),(3,4),(4,6)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,2),(2,5),(3,6),(4,0)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,2),(2,5),(3,6),(4,1)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,2),(2,5),(3,6),(4,3)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,2),(2,5),(3,6),(4,4)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,2),(2,6),(3,0),(4,1)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,2),(2,6),(3,0),(4,3)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,6),(3,0),(4,4)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,6),(3,0),(4,5)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,2),(2,6),(3,1),(4,0)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,2),(2,6),(3,1),(4,3)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,2),(2,6),(3,1),(4,4)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,6),(3,1),(4,5)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,6),(3,3),(4,0)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,6),(3,3),(4,1)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,2),(2,6),(3,3),(4,4)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,2),(2,6),(3,3),(4,5)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,2),(2,6),(3,4),(4,0)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,2),(2,6),(3,4),(4,1)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(2,true)⟩,
  ⟨[(1,2),(2,6),(3,4),(4,3)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,2),(2,6),(3,4),(4,5)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,2),(2,6),(3,5),(4,0)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,2),(2,6),(3,5),(4,1)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,2),(2,6),(3,5),(4,3)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,2),(2,6),(3,5),(4,4)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(4,false)⟩], by decide +kernel, by decide +kernel⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice10_0_3 : OSlice 1 0 (pShapes10 0) 3 :=
  ⟨[
  ⟨[(1,3),(2,0),(3,1),(4,2)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,3),(2,0),(3,1),(4,4)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,0),(3,1),(4,5)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,0),(3,1),(4,6)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,3),(2,0),(3,2),(4,1)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,3),(2,0),(3,2),(4,4)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,0),(3,2),(4,5)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,0),(3,2),(4,6)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,0),(3,4),(4,1)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,0),(3,4),(4,2)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,3),(2,0),(3,4),(4,5)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,3),(2,0),(3,4),(4,6)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,3),(2,0),(3,5),(4,1)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,3),(2,0),(3,5),(4,2)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,0),(3,5),(4,4)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,3),(2,0),(3,5),(4,6)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,3),(2,0),(3,6),(4,1)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,3),(2,0),(3,6),(4,2)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,3),(2,0),(3,6),(4,4)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,3),(2,0),(3,6),(4,5)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,3),(2,1),(3,0),(4,2)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,3),(2,1),(3,0),(4,4)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,0),(4,5)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,0),(4,6)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,3),(2,1),(3,2),(4,0)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,2),(4,4)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,2),(4,5)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,2),(4,6)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,4),(4,0)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,4),(4,2)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,4),(4,5)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,3),(2,1),(3,4),(4,6)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,3),(2,1),(3,5),(4,0)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,5),(4,2)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,5),(4,4)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,3),(2,1),(3,5),(4,6)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,3),(2,1),(3,6),(4,0)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,3),(2,1),(3,6),(4,2)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,6),(4,4)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,1),(3,6),(4,5)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,3),(2,2),(3,0),(4,1)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,0),(4,4)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,0),(4,5)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,0),(4,6)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,1),(4,0)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,1),(4,4)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,1),(4,5)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,1),(4,6)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,4),(4,0)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,4),(4,1)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,4),(4,5)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,3),(2,2),(3,4),(4,6)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,5),(4,0)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,5),(4,1)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,5),(4,4)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,5),(4,6)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,3),(2,2),(3,6),(4,0)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,6),(4,1)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,6),(4,4)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,2),(3,6),(4,5)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,3),(2,4),(3,0),(4,1)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,0),(4,2)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,0),(4,5)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,0),(4,6)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,1),(4,0)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(2,4),(3,1),(4,2)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,1),(4,5)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,1),(4,6)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,2),(4,0)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,2),(4,1)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,3),(2,4),(3,2),(4,5)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,2),(4,6)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,5),(4,0)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,5),(4,1)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,5),(4,2)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,5),(4,6)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,6),(4,0)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,6),(4,1)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,6),(4,2)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,4),(3,6),(4,5)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,0),(4,1)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,3),(2,5),(3,0),(4,2)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,0),(4,4)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,0),(4,6)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,3),(2,5),(3,1),(4,0)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(2,5),(3,1),(4,2)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,3),(2,5),(3,1),(4,4)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,1),(4,6)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,2),(4,0)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(2,5),(3,2),(4,1)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,3),(2,5),(3,2),(4,4)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,2),(4,6)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,4),(4,0)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,4),(4,1)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,4),(4,2)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,4),(4,6)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,6),(4,0)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,3),(2,5),(3,6),(4,1)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,6),(4,2)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,5),(3,6),(4,4)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,3),(2,6),(3,0),(4,1)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,3),(2,6),(3,0),(4,2)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,3),(2,6),(3,0),(4,4)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,3),(2,6),(3,0),(4,5)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,3),(2,6),(3,1),(4,0)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(2,6),(3,1),(4,2)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,3),(2,6),(3,1),(4,4)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,6),(3,1),(4,5)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,3),(2,6),(3,2),(4,0)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,3),(2,6),(3,2),(4,1)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,3),(2,6),(3,2),(4,4)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,3),(2,6),(3,2),(4,5)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,6),(3,4),(4,0)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,6),(3,4),(4,1)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,6),(3,4),(4,2)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,3),(2,6),(3,4),(4,5)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,3),(2,6),(3,5),(4,0)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,3),(2,6),(3,5),(4,1)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,6),(3,5),(4,2)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(3,false)⟩,
  ⟨[(1,3),(2,6),(3,5),(4,4)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(4,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice10_0_4 : OSlice 1 0 (pShapes10 0) 4 :=
  ⟨[
  ⟨[(1,4),(2,0),(3,1),(4,2)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,4),(2,0),(3,1),(4,3)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,0),(3,1),(4,5)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,4),(2,0),(3,1),(4,6)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,4),(2,0),(3,2),(4,1)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,4),(2,0),(3,2),(4,3)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,0),(3,2),(4,5)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(3,2),(4,6)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,4),(2,0),(3,3),(4,1)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,4),(2,0),(3,3),(4,2)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,4),(2,0),(3,3),(4,5)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,4),(2,0),(3,3),(4,6)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(3,5),(4,1)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(3,5),(4,2)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(3,5),(4,3)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,4),(2,0),(3,5),(4,6)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,4),(2,0),(3,6),(4,1)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,4),(2,0),(3,6),(4,2)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(3,6),(4,3)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,0),(3,6),(4,5)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,4),(2,1),(3,0),(4,2)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,4),(2,1),(3,0),(4,3)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,1),(3,0),(4,5)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,4),(2,1),(3,0),(4,6)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,4),(2,1),(3,2),(4,0)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,1),(3,2),(4,3)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,1),(3,2),(4,5)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,1),(3,2),(4,6)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,1),(3,3),(4,0)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,1),(3,3),(4,2)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,4),(2,1),(3,3),(4,5)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,4),(2,1),(3,3),(4,6)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,1),(3,5),(4,0)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,4),(2,1),(3,5),(4,2)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,1),(3,5),(4,3)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,4),(2,1),(3,5),(4,6)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,4),(2,1),(3,6),(4,0)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,4),(2,1),(3,6),(4,2)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,4),(2,1),(3,6),(4,3)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,1),(3,6),(4,5)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,4),(2,2),(3,0),(4,1)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,4),(2,2),(3,0),(4,3)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,0),(4,5)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,0),(4,6)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,4),(2,2),(3,1),(4,0)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,2),(3,1),(4,3)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,2),(3,1),(4,5)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,1),(4,6)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,3),(4,0)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,3),(4,1)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,3),(4,5)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,3),(4,6)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,5),(4,0)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,4),(2,2),(3,5),(4,1)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,5),(4,3)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,5),(4,6)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,4),(2,2),(3,6),(4,0)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,4),(2,2),(3,6),(4,1)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,6),(4,3)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,2),(3,6),(4,5)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,4),(2,3),(3,0),(4,1)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,0),(4,2)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,0),(4,5)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,0),(4,6)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,1),(4,0)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,1),(4,2)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,1),(4,5)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,1),(4,6)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,2),(4,0)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,2),(4,1)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,2),(4,5)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,2),(4,6)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,5),(4,0)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,5),(4,1)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,5),(4,2)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,5),(4,6)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,4),(2,3),(3,6),(4,0)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,4),(2,3),(3,6),(4,1)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,6),(4,2)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,3),(3,6),(4,5)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(4,true)⟩,
  ⟨[(1,4),(2,5),(3,0),(4,1)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,0),(4,2)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,0),(4,3)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,0),(4,6)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,1),(4,0)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,1),(4,2)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,1),(4,3)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,1),(4,6)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,2),(4,0)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,2),(4,1)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,4),(2,5),(3,2),(4,3)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,2),(4,6)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,3),(4,0)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,3),(4,1)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,3),(4,2)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,4),(2,5),(3,3),(4,6)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,6),(4,0)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,6),(4,1)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,6),(4,2)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,5),(3,6),(4,3)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,0),(4,1)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,4),(2,6),(3,0),(4,2)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,0),(4,3)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,0),(4,5)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,4),(2,6),(3,1),(4,0)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,4),(2,6),(3,1),(4,2)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,4),(2,6),(3,1),(4,3)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,1),(4,5)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,2),(4,0)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,2),(4,1)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,4),(2,6),(3,2),(4,3)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,4),(2,6),(3,2),(4,5)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,3),(4,0)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,3),(4,1)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,4),(2,6),(3,3),(4,2)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,4),(2,6),(3,3),(4,5)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,5),(4,0)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,5),(4,1)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,5),(4,2)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(4,false)⟩,
  ⟨[(1,4),(2,6),(3,5),(4,3)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(4,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice10_0_5 : OSlice 1 0 (pShapes10 0) 5 :=
  ⟨[
  ⟨[(1,5),(2,0),(3,1),(4,2)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,5),(2,0),(3,1),(4,3)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,1),(4,4)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,1),(4,6)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,5),(2,0),(3,2),(4,1)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,5),(2,0),(3,2),(4,3)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,0),(3,2),(4,4)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,2),(4,6)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,3),(4,1)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,3),(4,2)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,5),(2,0),(3,3),(4,4)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,0),(3,3),(4,6)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,4),(4,1)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,4),(4,2)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,5),(2,0),(3,4),(4,3)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,5),(2,0),(3,4),(4,6)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,6),(4,1)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,6),(4,2)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,6),(4,3)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,0),(3,6),(4,4)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(3,0),(4,2)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,5),(2,1),(3,0),(4,3)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(3,0),(4,4)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(3,0),(4,6)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,5),(2,1),(3,2),(4,0)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,1),(3,2),(4,3)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,1),(3,2),(4,4)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,1),(3,2),(4,6)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,5),(2,1),(3,3),(4,0)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,1),(3,3),(4,2)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,5),(2,1),(3,3),(4,4)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,1),(3,3),(4,6)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(3,4),(4,0)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(3,4),(4,2)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,5),(2,1),(3,4),(4,3)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,5),(2,1),(3,4),(4,6)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,5),(2,1),(3,6),(4,0)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,5),(2,1),(3,6),(4,2)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(3,6),(4,3)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,1),(3,6),(4,4)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,5),(2,2),(3,0),(4,1)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,5),(2,2),(3,0),(4,3)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,2),(3,0),(4,4)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,2),(3,0),(4,6)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,5),(2,2),(3,1),(4,0)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,2),(3,1),(4,3)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,5),(2,2),(3,1),(4,4)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,2),(3,1),(4,6)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,5),(2,2),(3,3),(4,0)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,2),(3,3),(4,1)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,5),(2,2),(3,3),(4,4)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,2),(3,3),(4,6)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,2),(3,4),(4,0)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,2),(3,4),(4,1)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,2),(3,4),(4,3)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,5),(2,2),(3,4),(4,6)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(6,true)⟩,
  ⟨[(1,5),(2,2),(3,6),(4,0)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,5),(2,2),(3,6),(4,1)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,5),(2,2),(3,6),(4,3)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,2),(3,6),(4,4)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,5),(2,3),(3,0),(4,1)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,5),(2,3),(3,0),(4,2)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,0),(4,4)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,0),(4,6)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(6,false)⟩,
  ⟨[(1,5),(2,3),(3,1),(4,0)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,5),(2,3),(3,1),(4,2)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,5),(2,3),(3,1),(4,4)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,1),(4,6)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,2),(4,0)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,2),(4,1)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,5),(2,3),(3,2),(4,4)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,5),(2,3),(3,2),(4,6)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,4),(4,0)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,4),(4,1)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,4),(4,2)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,4),(4,6)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,6),(4,0)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,5),(2,3),(3,6),(4,1)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,5),(2,3),(3,6),(4,2)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,3),(3,6),(4,4)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,0),(4,1)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,5),(2,4),(3,0),(4,2)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,0),(4,3)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,0),(4,6)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,1),(4,0)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,1),(4,2)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,1),(4,3)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,1),(4,6)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,2),(4,0)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,2),(4,1)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,2),(4,3)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,2),(4,6)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,3),(4,0)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,3),(4,1)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,3),(4,2)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,3),(4,6)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,6),(4,0)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,5),(2,4),(3,6),(4,1)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,6),(4,2)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,4),(3,6),(4,3)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(5,true)⟩,
  ⟨[(1,5),(2,6),(3,0),(4,1)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,0),(4,2)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,0),(4,3)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,0),(4,4)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,1),(4,0)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,1),(4,2)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,1),(4,3)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,1),(4,4)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,2),(4,0)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,2),(4,1)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,2),(4,3)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,2),(4,4)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,3),(4,0)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,3),(4,1)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,3),(4,2)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,5),(2,6),(3,3),(4,4)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,4),(4,0)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,4),(4,1)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,4),(4,2)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(5,false)⟩,
  ⟨[(1,5),(2,6),(3,4),(4,3)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(3,false)⟩], by decide +kernel, by decide +kernel⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice10_0_6 : OSlice 1 0 (pShapes10 0) 6 :=
  ⟨[
  ⟨[(1,6),(2,0),(3,1),(4,2)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,1),(4,3)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,1),(4,4)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,1),(4,5)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,2),(4,1)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,2),(4,3)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,2),(4,4)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,2),(4,5)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,3),(4,1)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,3),(4,2)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,3),(4,4)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,3),(4,5)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,4),(4,1)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,4),(4,2)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,4),(4,3)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,6),(2,0),(3,4),(4,5)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,5),(4,1)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,5),(4,2)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,5),(4,3)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,0),(3,5),(4,4)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,6),(2,1),(3,0),(4,2)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,0),(4,3)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,0),(4,4)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,0),(4,5)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,2),(4,0)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,1),(3,2),(4,3)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,1),(3,2),(4,4)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,2),(4,5)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,3),(4,0)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,3),(4,2)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,6),(2,1),(3,3),(4,4)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,1),(3,3),(4,5)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,4),(4,0)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,4),(4,2)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,4),(4,3)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,6),(2,1),(3,4),(4,5)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,6),(2,1),(3,5),(4,0)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,5),(4,2)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,1),(3,5),(4,3)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,6),(2,1),(3,5),(4,4)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,6),(2,2),(3,0),(4,1)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,6),(2,2),(3,0),(4,3)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,2),(3,0),(4,4)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,2),(3,0),(4,5)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,6),(2,2),(3,1),(4,0)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,2),(3,1),(4,3)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,2),(3,1),(4,4)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,2),(3,1),(4,5)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,2),(3,3),(4,0)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,2),(3,3),(4,1)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,6),(2,2),(3,3),(4,4)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,2),(3,3),(4,5)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,6),(2,2),(3,4),(4,0)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,2),(3,4),(4,1)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,6),(2,2),(3,4),(4,3)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,6),(2,2),(3,4),(4,5)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,6),(2,2),(3,5),(4,0)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,6),(2,2),(3,5),(4,1)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(6,false)⟩,
  ⟨[(1,6),(2,2),(3,5),(4,3)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(3,false)⟩,
  ⟨[(1,6),(2,2),(3,5),(4,4)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,6),(2,3),(3,0),(4,1)],[(1,0),(2,1),(3,5),(4,2)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,6),(2,3),(3,0),(4,2)],[(1,0),(2,2),(3,6),(4,3)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,6),(2,3),(3,0),(4,4)],[(1,0),(2,3),(3,6),(4,2)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,3),(3,0),(4,5)],[(1,0),(2,2),(3,5),(4,1)],(0,true),(0,false),(5,false)⟩,
  ⟨[(1,6),(2,3),(3,1),(4,0)],[(1,0),(2,1),(3,3),(4,6)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,3),(3,1),(4,2)],[(1,0),(2,1),(3,6),(4,3)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,6),(2,3),(3,1),(4,4)],[(1,0),(2,3),(3,1),(4,5)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,3),(3,1),(4,5)],[(1,0),(2,3),(3,5),(4,1)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,3),(3,2),(4,0)],[(1,0),(2,2),(3,3),(4,6)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,3),(3,2),(4,1)],[(1,0),(2,1),(3,2),(4,5)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,6),(2,3),(3,2),(4,4)],[(1,0),(2,2),(3,1),(4,5)],(0,true),(0,false),(4,true)⟩,
  ⟨[(1,6),(2,3),(3,2),(4,5)],[(1,0),(2,3),(3,2),(4,6)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,6),(2,3),(3,4),(4,0)],[(1,0),(2,3),(3,2),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,3),(3,4),(4,1)],[(1,0),(2,3),(3,2),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,3),(3,4),(4,2)],[(1,0),(2,2),(3,1),(4,4)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,6),(2,3),(3,4),(4,5)],[(1,0),(2,1),(3,2),(4,6)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,6),(2,3),(3,5),(4,0)],[(1,0),(2,2),(3,4),(4,1)],(0,true),(0,false),(0,true)⟩,
  ⟨[(1,6),(2,3),(3,5),(4,1)],[(1,0),(2,3),(3,1),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,3),(3,5),(4,2)],[(1,0),(2,3),(3,1),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,3),(3,5),(4,4)],[(1,0),(2,1),(3,6),(4,2)],(0,true),(0,false),(4,false)⟩,
  ⟨[(1,6),(2,4),(3,0),(4,1)],[(1,0),(2,1),(3,4),(4,2)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,6),(2,4),(3,0),(4,2)],[(1,0),(2,2),(3,5),(4,3)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,6),(2,4),(3,0),(4,3)],[(1,0),(2,2),(3,6),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,0),(4,5)],[(1,0),(2,2),(3,6),(4,1)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,1),(4,0)],[(1,0),(2,1),(3,4),(4,6)],(0,true),(0,false),(0,false)⟩,
  ⟨[(1,6),(2,4),(3,1),(4,2)],[(1,0),(2,1),(3,5),(4,3)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,6),(2,4),(3,1),(4,3)],[(1,0),(2,2),(3,5),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,1),(4,5)],[(1,0),(2,2),(3,5),(4,1)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,2),(4,0)],[(1,0),(2,2),(3,4),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,2),(4,1)],[(1,0),(2,1),(3,3),(4,5)],(0,true),(0,false),(1,false)⟩,
  ⟨[(1,6),(2,4),(3,2),(4,3)],[(1,0),(2,1),(3,6),(4,4)],(0,true),(0,false),(3,true)⟩,
  ⟨[(1,6),(2,4),(3,2),(4,5)],[(1,0),(2,2),(3,4),(4,1)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,3),(4,0)],[(1,0),(2,2),(3,3),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,3),(4,1)],[(1,0),(2,2),(3,3),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,3),(4,2)],[(1,0),(2,1),(3,2),(4,4)],(0,true),(0,false),(2,false)⟩,
  ⟨[(1,6),(2,4),(3,3),(4,5)],[(1,0),(2,2),(3,1),(4,6)],(0,true),(0,false),(5,true)⟩,
  ⟨[(1,6),(2,4),(3,5),(4,0)],[(1,0),(2,2),(3,1),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,5),(4,1)],[(1,0),(2,2),(3,1),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,5),(4,2)],[(1,0),(2,2),(3,1),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,4),(3,5),(4,3)],[(1,0),(2,2),(3,1),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,0),(4,1)],[(1,0),(2,1),(3,3),(4,2)],(0,true),(0,false),(1,true)⟩,
  ⟨[(1,6),(2,5),(3,0),(4,2)],[(1,0),(2,1),(3,6),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,0),(4,3)],[(1,0),(2,1),(3,6),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,0),(4,4)],[(1,0),(2,1),(3,6),(4,2)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,1),(4,0)],[(1,0),(2,1),(3,5),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,1),(4,2)],[(1,0),(2,1),(3,4),(4,3)],(0,true),(0,false),(2,true)⟩,
  ⟨[(1,6),(2,5),(3,1),(4,3)],[(1,0),(2,1),(3,5),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,1),(4,4)],[(1,0),(2,1),(3,5),(4,2)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,2),(4,0)],[(1,0),(2,1),(3,4),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,2),(4,1)],[(1,0),(2,1),(3,4),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,2),(4,3)],[(1,0),(2,1),(3,4),(4,3)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,2),(4,4)],[(1,0),(2,1),(3,4),(4,2)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,3),(4,0)],[(1,0),(2,1),(3,3),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,3),(4,1)],[(1,0),(2,1),(3,3),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,3),(4,2)],[(1,0),(2,1),(3,3),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,3),(4,4)],[(1,0),(2,1),(3,3),(4,2)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,4),(4,0)],[(1,0),(2,1),(3,2),(4,6)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,4),(4,1)],[(1,0),(2,1),(3,2),(4,5)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,4),(4,2)],[(1,0),(2,1),(3,2),(4,4)],(0,false),(0,false),(6,true)⟩,
  ⟨[(1,6),(2,5),(3,4),(4,3)],[(1,0),(2,1),(3,2),(4,3)],(0,false),(0,false),(6,true)⟩], by decide +kernel, by decide +kernel⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices10_0 : ∀ z : Fin 7, Nonempty (OSlice 1 0 (pShapes10 0) z) := by
  intro t
  fin_cases t
  · exact ⟨oSlice10_0_0⟩
  · exact ⟨oSlice10_0_1⟩
  · exact ⟨oSlice10_0_2⟩
  · exact ⟨oSlice10_0_3⟩
  · exact ⟨oSlice10_0_4⟩
  · exact ⟨oSlice10_0_5⟩
  · exact ⟨oSlice10_0_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pShapes11 (k : Fin 12) : List WP :=
  match k.val with
  | 0 => [(0,1),(1,2)]
  | 1 => [(0,1),(1,4)]
  | 2 => [(0,1),(1,5)]
  | 3 => [(0,1),(2,2)]
  | 4 => [(0,1),(2,4)]
  | _ => [(0,1),(2,5)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_3 : PSlice 1 1 3 pShapes11 :=
  ⟨[
  ⟨[(0,1),(1,2)],0,(0,false),(0,false)⟩,
  ⟨[(0,1),(1,4)],1,(0,false),(0,false)⟩,
  ⟨[(0,1),(1,5)],2,(0,false),(0,false)⟩,
  ⟨[(0,2),(1,1)],0,(0,false),(3,true)⟩,
  ⟨[(0,2),(1,4)],2,(0,false),(3,true)⟩,
  ⟨[(0,2),(1,5)],1,(0,false),(3,true)⟩,
  ⟨[(0,4),(1,1)],1,(0,false),(3,false)⟩,
  ⟨[(0,4),(1,2)],2,(0,false),(3,false)⟩,
  ⟨[(0,4),(1,5)],0,(0,false),(3,false)⟩,
  ⟨[(0,5),(1,1)],2,(0,false),(0,true)⟩,
  ⟨[(0,5),(1,2)],1,(0,false),(0,true)⟩,
  ⟨[(0,5),(1,4)],0,(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_5 : PSlice 1 1 5 pShapes11 :=
  ⟨[
  ⟨[(0,1),(2,2)],3,(0,false),(0,false)⟩,
  ⟨[(0,1),(2,4)],4,(0,false),(0,false)⟩,
  ⟨[(0,1),(2,5)],5,(0,false),(0,false)⟩,
  ⟨[(0,2),(2,1)],3,(0,false),(3,true)⟩,
  ⟨[(0,2),(2,4)],5,(0,false),(3,true)⟩,
  ⟨[(0,2),(2,5)],4,(0,false),(3,true)⟩,
  ⟨[(0,4),(2,1)],4,(0,false),(3,false)⟩,
  ⟨[(0,4),(2,2)],5,(0,false),(3,false)⟩,
  ⟨[(0,4),(2,5)],3,(0,false),(3,false)⟩,
  ⟨[(0,5),(2,1)],5,(0,false),(0,true)⟩,
  ⟨[(0,5),(2,2)],4,(0,false),(0,true)⟩,
  ⟨[(0,5),(2,4)],3,(0,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_6 : PSlice 1 1 6 pShapes11 :=
  ⟨[
  ⟨[(1,1),(2,2)],0,(1,false),(0,false)⟩,
  ⟨[(1,1),(2,4)],1,(1,false),(0,false)⟩,
  ⟨[(1,1),(2,5)],2,(1,false),(0,false)⟩,
  ⟨[(1,2),(2,1)],0,(1,false),(3,true)⟩,
  ⟨[(1,2),(2,4)],2,(1,false),(3,true)⟩,
  ⟨[(1,2),(2,5)],1,(1,false),(3,true)⟩,
  ⟨[(1,4),(2,1)],1,(1,false),(3,false)⟩,
  ⟨[(1,4),(2,2)],2,(1,false),(3,false)⟩,
  ⟨[(1,4),(2,5)],0,(1,false),(3,false)⟩,
  ⟨[(1,5),(2,1)],2,(1,false),(0,true)⟩,
  ⟨[(1,5),(2,2)],1,(1,false),(0,true)⟩,
  ⟨[(1,5),(2,4)],0,(1,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_9 : PSlice 1 1 9 pShapes11 :=
  ⟨[
  ⟨[(0,1),(3,2)],3,(0,true),(0,false)⟩,
  ⟨[(0,1),(3,4)],4,(0,true),(0,false)⟩,
  ⟨[(0,1),(3,5)],5,(0,true),(0,false)⟩,
  ⟨[(0,2),(3,1)],3,(0,true),(3,true)⟩,
  ⟨[(0,2),(3,4)],5,(0,true),(3,true)⟩,
  ⟨[(0,2),(3,5)],4,(0,true),(3,true)⟩,
  ⟨[(0,4),(3,1)],4,(0,true),(3,false)⟩,
  ⟨[(0,4),(3,2)],5,(0,true),(3,false)⟩,
  ⟨[(0,4),(3,5)],3,(0,true),(3,false)⟩,
  ⟨[(0,5),(3,1)],5,(0,true),(0,true)⟩,
  ⟨[(0,5),(3,2)],4,(0,true),(0,true)⟩,
  ⟨[(0,5),(3,4)],3,(0,true),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_10 : PSlice 1 1 10 pShapes11 :=
  ⟨[
  ⟨[(1,1),(3,2)],3,(1,false),(0,false)⟩,
  ⟨[(1,1),(3,4)],4,(1,false),(0,false)⟩,
  ⟨[(1,1),(3,5)],5,(1,false),(0,false)⟩,
  ⟨[(1,2),(3,1)],3,(1,false),(3,true)⟩,
  ⟨[(1,2),(3,4)],5,(1,false),(3,true)⟩,
  ⟨[(1,2),(3,5)],4,(1,false),(3,true)⟩,
  ⟨[(1,4),(3,1)],4,(1,false),(3,false)⟩,
  ⟨[(1,4),(3,2)],5,(1,false),(3,false)⟩,
  ⟨[(1,4),(3,5)],3,(1,false),(3,false)⟩,
  ⟨[(1,5),(3,1)],5,(1,false),(0,true)⟩,
  ⟨[(1,5),(3,2)],4,(1,false),(0,true)⟩,
  ⟨[(1,5),(3,4)],3,(1,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_12 : PSlice 1 1 12 pShapes11 :=
  ⟨[
  ⟨[(2,1),(3,2)],0,(2,false),(0,false)⟩,
  ⟨[(2,1),(3,4)],1,(2,false),(0,false)⟩,
  ⟨[(2,1),(3,5)],2,(2,false),(0,false)⟩,
  ⟨[(2,2),(3,1)],0,(2,false),(3,true)⟩,
  ⟨[(2,2),(3,4)],2,(2,false),(3,true)⟩,
  ⟨[(2,2),(3,5)],1,(2,false),(3,true)⟩,
  ⟨[(2,4),(3,1)],1,(2,false),(3,false)⟩,
  ⟨[(2,4),(3,2)],2,(2,false),(3,false)⟩,
  ⟨[(2,4),(3,5)],0,(2,false),(3,false)⟩,
  ⟨[(2,5),(3,1)],2,(2,false),(0,true)⟩,
  ⟨[(2,5),(3,2)],1,(2,false),(0,true)⟩,
  ⟨[(2,5),(3,4)],0,(2,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_17 : PSlice 1 1 17 pShapes11 :=
  ⟨[
  ⟨[(0,1),(4,2)],0,(0,true),(0,false)⟩,
  ⟨[(0,1),(4,4)],1,(0,true),(0,false)⟩,
  ⟨[(0,1),(4,5)],2,(0,true),(0,false)⟩,
  ⟨[(0,2),(4,1)],0,(0,true),(3,true)⟩,
  ⟨[(0,2),(4,4)],2,(0,true),(3,true)⟩,
  ⟨[(0,2),(4,5)],1,(0,true),(3,true)⟩,
  ⟨[(0,4),(4,1)],1,(0,true),(3,false)⟩,
  ⟨[(0,4),(4,2)],2,(0,true),(3,false)⟩,
  ⟨[(0,4),(4,5)],0,(0,true),(3,false)⟩,
  ⟨[(0,5),(4,1)],2,(0,true),(0,true)⟩,
  ⟨[(0,5),(4,2)],1,(0,true),(0,true)⟩,
  ⟨[(0,5),(4,4)],0,(0,true),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_18 : PSlice 1 1 18 pShapes11 :=
  ⟨[
  ⟨[(1,1),(4,2)],3,(1,true),(0,false)⟩,
  ⟨[(1,1),(4,4)],4,(1,true),(0,false)⟩,
  ⟨[(1,1),(4,5)],5,(1,true),(0,false)⟩,
  ⟨[(1,2),(4,1)],3,(1,true),(3,true)⟩,
  ⟨[(1,2),(4,4)],5,(1,true),(3,true)⟩,
  ⟨[(1,2),(4,5)],4,(1,true),(3,true)⟩,
  ⟨[(1,4),(4,1)],4,(1,true),(3,false)⟩,
  ⟨[(1,4),(4,2)],5,(1,true),(3,false)⟩,
  ⟨[(1,4),(4,5)],3,(1,true),(3,false)⟩,
  ⟨[(1,5),(4,1)],5,(1,true),(0,true)⟩,
  ⟨[(1,5),(4,2)],4,(1,true),(0,true)⟩,
  ⟨[(1,5),(4,4)],3,(1,true),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_20 : PSlice 1 1 20 pShapes11 :=
  ⟨[
  ⟨[(2,1),(4,2)],3,(2,false),(0,false)⟩,
  ⟨[(2,1),(4,4)],4,(2,false),(0,false)⟩,
  ⟨[(2,1),(4,5)],5,(2,false),(0,false)⟩,
  ⟨[(2,2),(4,1)],3,(2,false),(3,true)⟩,
  ⟨[(2,2),(4,4)],5,(2,false),(3,true)⟩,
  ⟨[(2,2),(4,5)],4,(2,false),(3,true)⟩,
  ⟨[(2,4),(4,1)],4,(2,false),(3,false)⟩,
  ⟨[(2,4),(4,2)],5,(2,false),(3,false)⟩,
  ⟨[(2,4),(4,5)],3,(2,false),(3,false)⟩,
  ⟨[(2,5),(4,1)],5,(2,false),(0,true)⟩,
  ⟨[(2,5),(4,2)],4,(2,false),(0,true)⟩,
  ⟨[(2,5),(4,4)],3,(2,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pSlice11_24 : PSlice 1 1 24 pShapes11 :=
  ⟨[
  ⟨[(3,1),(4,2)],0,(3,false),(0,false)⟩,
  ⟨[(3,1),(4,4)],1,(3,false),(0,false)⟩,
  ⟨[(3,1),(4,5)],2,(3,false),(0,false)⟩,
  ⟨[(3,2),(4,1)],0,(3,false),(3,true)⟩,
  ⟨[(3,2),(4,4)],2,(3,false),(3,true)⟩,
  ⟨[(3,2),(4,5)],1,(3,false),(3,true)⟩,
  ⟨[(3,4),(4,1)],1,(3,false),(3,false)⟩,
  ⟨[(3,4),(4,2)],2,(3,false),(3,false)⟩,
  ⟨[(3,4),(4,5)],0,(3,false),(3,false)⟩,
  ⟨[(3,5),(4,1)],2,(3,false),(0,true)⟩,
  ⟨[(3,5),(4,2)],1,(3,false),(0,true)⟩,
  ⟨[(3,5),(4,4)],0,(3,false),(0,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSlices11 : ∀ m : Fin 32, Nonempty (PSlice 1 1 m pShapes11) := by
  intro m
  fin_cases m
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice11_3⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice11_5⟩
  · exact ⟨pSlice11_6⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice11_9⟩
  · exact ⟨pSlice11_10⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice11_12⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice11_17⟩
  · exact ⟨pSlice11_18⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice11_20⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨pSlice11_24⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_0_1 : OSlice 1 1 (pShapes11 0) 1 :=
  ⟨[
  ⟨[(2,1),(3,2),(4,4)],[(2,1),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,2),(4,5)],[(2,1),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,2),(4,6)],[(2,1),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,4),(4,2)],[(2,1),(3,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,4),(4,5)],[(2,1),(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,4),(4,6)],[(2,1),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5),(4,2)],[(2,1),(3,5),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5),(4,4)],[(2,1),(3,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5),(4,6)],[(2,1),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6),(4,2)],[(2,1),(3,4),(4,2)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,1),(3,6),(4,4)],[(2,1),(3,6),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6),(4,5)],[(2,1),(3,6),(4,5)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_0_2 : OSlice 1 1 (pShapes11 0) 2 :=
  ⟨[
  ⟨[(2,2),(3,1),(4,4)],[(2,1),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,1),(4,5)],[(2,1),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,1),(4,6)],[(2,1),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,4),(4,1)],[(2,1),(3,4),(4,2)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,2),(3,4),(4,5)],[(2,1),(3,6),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,4),(4,6)],[(2,1),(3,6),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5),(4,1)],[(2,1),(3,5),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5),(4,4)],[(2,1),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5),(4,6)],[(2,1),(3,5),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6),(4,1)],[(2,1),(3,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6),(4,4)],[(2,1),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6),(4,5)],[(2,1),(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_0_4 : OSlice 1 1 (pShapes11 0) 4 :=
  ⟨[
  ⟨[(2,4),(3,1),(4,2)],[(2,1),(3,2),(4,6)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,4),(3,1),(4,5)],[(2,4),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,1),(4,6)],[(2,4),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,2),(4,1)],[(2,1),(3,2),(4,4)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,4),(3,2),(4,5)],[(2,4),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,2),(4,6)],[(2,4),(3,1),(4,6)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,4),(3,5),(4,1)],[(2,1),(3,5),(4,4)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,4),(3,5),(4,2)],[(2,1),(3,5),(4,6)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,4),(3,5),(4,6)],[(2,4),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,6),(4,1)],[(2,1),(3,6),(4,4)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,4),(3,6),(4,2)],[(2,1),(3,4),(4,6)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,4),(3,6),(4,5)],[(2,4),(3,6),(4,5)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_0_5 : OSlice 1 1 (pShapes11 0) 5 :=
  ⟨[
  ⟨[(2,5),(3,1),(4,2)],[(2,1),(3,2),(4,5)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,5),(3,1),(4,4)],[(2,4),(3,1),(4,5)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,5),(3,1),(4,6)],[(2,4),(3,2),(4,5)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,5),(3,2),(4,1)],[(2,1),(3,2),(4,5)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,4)],[(2,4),(3,2),(4,5)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,6)],[(2,4),(3,1),(4,5)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,5),(3,4),(4,1)],[(2,1),(3,4),(4,5)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,5),(3,4),(4,2)],[(2,1),(3,6),(4,5)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,5),(3,4),(4,6)],[(2,4),(3,6),(4,5)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,5),(3,6),(4,1)],[(2,1),(3,6),(4,5)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,5),(3,6),(4,2)],[(2,1),(3,4),(4,5)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,5),(3,6),(4,4)],[(2,4),(3,6),(4,5)],(1,true),(3,true),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_0_6 : OSlice 1 1 (pShapes11 0) 6 :=
  ⟨[
  ⟨[(2,6),(3,1),(4,2)],[(2,1),(3,2),(4,4)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,6),(3,1),(4,4)],[(2,4),(3,1),(4,6)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,6),(3,1),(4,5)],[(2,4),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,2),(4,1)],[(2,1),(3,2),(4,6)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,6),(3,2),(4,4)],[(2,4),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,2),(4,5)],[(2,4),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,4),(4,1)],[(2,1),(3,4),(4,6)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,6),(3,4),(4,2)],[(2,1),(3,6),(4,4)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,6),(3,4),(4,5)],[(2,4),(3,6),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,5),(4,1)],[(2,1),(3,5),(4,6)],(1,true),(3,true),(0,false)⟩,
  ⟨[(2,6),(3,5),(4,2)],[(2,1),(3,5),(4,4)],(1,true),(3,true),(3,true)⟩,
  ⟨[(2,6),(3,5),(4,4)],[(2,4),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices11_0 : ∀ z : Fin 7, Nonempty (OSlice 1 1 (pShapes11 0) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_0_1⟩
  · exact ⟨oSlice11_0_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_0_4⟩
  · exact ⟨oSlice11_0_5⟩
  · exact ⟨oSlice11_0_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_1_1 : OSlice 1 1 (pShapes11 1) 1 :=
  ⟨[
  ⟨[(2,1),(3,2),(4,4)],[(2,1),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,2),(4,5)],[(2,1),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,2),(4,6)],[(2,1),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,4),(4,2)],[(2,1),(3,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,4),(4,5)],[(2,1),(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,4),(4,6)],[(2,1),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5),(4,2)],[(2,1),(3,5),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5),(4,4)],[(2,1),(3,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5),(4,6)],[(2,1),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6),(4,2)],[(2,1),(3,4),(4,2)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,1),(3,6),(4,4)],[(2,1),(3,6),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6),(4,5)],[(2,1),(3,6),(4,5)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_1_2 : OSlice 1 1 (pShapes11 1) 2 :=
  ⟨[
  ⟨[(2,2),(3,1),(4,4)],[(2,1),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,1),(4,5)],[(2,1),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,1),(4,6)],[(2,1),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,4),(4,1)],[(2,1),(3,4),(4,2)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,2),(3,4),(4,5)],[(2,1),(3,6),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,4),(4,6)],[(2,1),(3,6),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5),(4,1)],[(2,1),(3,5),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5),(4,4)],[(2,1),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5),(4,6)],[(2,1),(3,5),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6),(4,1)],[(2,1),(3,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6),(4,4)],[(2,1),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6),(4,5)],[(2,1),(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_1_4 : OSlice 1 1 (pShapes11 1) 4 :=
  ⟨[
  ⟨[(2,4),(3,1),(4,2)],[(2,1),(3,2),(4,6)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,4),(3,1),(4,5)],[(2,4),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,1),(4,6)],[(2,4),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,2),(4,1)],[(2,1),(3,2),(4,4)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,4),(3,2),(4,5)],[(2,4),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,2),(4,6)],[(2,4),(3,1),(4,6)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,4),(3,5),(4,1)],[(2,1),(3,5),(4,4)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,4),(3,5),(4,2)],[(2,1),(3,5),(4,6)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,4),(3,5),(4,6)],[(2,4),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,6),(4,1)],[(2,1),(3,6),(4,4)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,4),(3,6),(4,2)],[(2,1),(3,4),(4,6)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,4),(3,6),(4,5)],[(2,4),(3,6),(4,5)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_1_5 : OSlice 1 1 (pShapes11 1) 5 :=
  ⟨[
  ⟨[(2,5),(3,1),(4,2)],[(2,1),(3,2),(4,5)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,5),(3,1),(4,4)],[(2,4),(3,1),(4,5)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,5),(3,1),(4,6)],[(2,4),(3,2),(4,5)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,5),(3,2),(4,1)],[(2,1),(3,2),(4,5)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,4)],[(2,4),(3,2),(4,5)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,6)],[(2,4),(3,1),(4,5)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,5),(3,4),(4,1)],[(2,1),(3,4),(4,5)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,5),(3,4),(4,2)],[(2,1),(3,6),(4,5)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,5),(3,4),(4,6)],[(2,4),(3,6),(4,5)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,5),(3,6),(4,1)],[(2,1),(3,6),(4,5)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,5),(3,6),(4,2)],[(2,1),(3,4),(4,5)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,5),(3,6),(4,4)],[(2,4),(3,6),(4,5)],(1,true),(3,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_1_6 : OSlice 1 1 (pShapes11 1) 6 :=
  ⟨[
  ⟨[(2,6),(3,1),(4,2)],[(2,1),(3,2),(4,4)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,6),(3,1),(4,4)],[(2,4),(3,1),(4,6)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,6),(3,1),(4,5)],[(2,4),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,2),(4,1)],[(2,1),(3,2),(4,6)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,6),(3,2),(4,4)],[(2,4),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,2),(4,5)],[(2,4),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,4),(4,1)],[(2,1),(3,4),(4,6)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,6),(3,4),(4,2)],[(2,1),(3,6),(4,4)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,6),(3,4),(4,5)],[(2,4),(3,6),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,5),(4,1)],[(2,1),(3,5),(4,6)],(1,true),(3,false),(0,false)⟩,
  ⟨[(2,6),(3,5),(4,2)],[(2,1),(3,5),(4,4)],(1,true),(3,false),(3,true)⟩,
  ⟨[(2,6),(3,5),(4,4)],[(2,4),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices11_1 : ∀ z : Fin 7, Nonempty (OSlice 1 1 (pShapes11 1) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_1_1⟩
  · exact ⟨oSlice11_1_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_1_4⟩
  · exact ⟨oSlice11_1_5⟩
  · exact ⟨oSlice11_1_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_2_1 : OSlice 1 1 (pShapes11 2) 1 :=
  ⟨[
  ⟨[(2,1),(3,2),(4,4)],[(2,1),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,2),(4,5)],[(2,1),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,2),(4,6)],[(2,1),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,4),(4,2)],[(2,1),(3,4),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,4),(4,5)],[(2,1),(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,4),(4,6)],[(2,1),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5),(4,2)],[(2,1),(3,5),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5),(4,4)],[(2,1),(3,5),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,5),(4,6)],[(2,1),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6),(4,2)],[(2,1),(3,4),(4,2)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,1),(3,6),(4,4)],[(2,1),(3,6),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,1),(3,6),(4,5)],[(2,1),(3,6),(4,5)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_2_2 : OSlice 1 1 (pShapes11 2) 2 :=
  ⟨[
  ⟨[(2,2),(3,1),(4,4)],[(2,1),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,1),(4,5)],[(2,1),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,1),(4,6)],[(2,1),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,4),(4,1)],[(2,1),(3,4),(4,2)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,2),(3,4),(4,5)],[(2,1),(3,6),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,4),(4,6)],[(2,1),(3,6),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5),(4,1)],[(2,1),(3,5),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5),(4,4)],[(2,1),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,5),(4,6)],[(2,1),(3,5),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6),(4,1)],[(2,1),(3,4),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6),(4,4)],[(2,1),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,2),(3,6),(4,5)],[(2,1),(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_2_4 : OSlice 1 1 (pShapes11 2) 4 :=
  ⟨[
  ⟨[(2,4),(3,1),(4,2)],[(2,1),(3,2),(4,6)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,4),(3,1),(4,5)],[(2,4),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,1),(4,6)],[(2,4),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,2),(4,1)],[(2,1),(3,2),(4,4)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,4),(3,2),(4,5)],[(2,4),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,2),(4,6)],[(2,4),(3,1),(4,6)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,4),(3,5),(4,1)],[(2,1),(3,5),(4,4)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,4),(3,5),(4,2)],[(2,1),(3,5),(4,6)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,4),(3,5),(4,6)],[(2,4),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(2,4),(3,6),(4,1)],[(2,1),(3,6),(4,4)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,4),(3,6),(4,2)],[(2,1),(3,4),(4,6)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,4),(3,6),(4,5)],[(2,4),(3,6),(4,5)],(0,false),(0,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_2_5 : OSlice 1 1 (pShapes11 2) 5 :=
  ⟨[
  ⟨[(2,5),(3,1),(4,2)],[(2,1),(3,2),(4,5)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,5),(3,1),(4,4)],[(2,4),(3,1),(4,5)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,5),(3,1),(4,6)],[(2,4),(3,2),(4,5)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,5),(3,2),(4,1)],[(2,1),(3,2),(4,5)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,4)],[(2,4),(3,2),(4,5)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,5),(3,2),(4,6)],[(2,4),(3,1),(4,5)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,5),(3,4),(4,1)],[(2,1),(3,4),(4,5)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,5),(3,4),(4,2)],[(2,1),(3,6),(4,5)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,5),(3,4),(4,6)],[(2,4),(3,6),(4,5)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,5),(3,6),(4,1)],[(2,1),(3,6),(4,5)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,5),(3,6),(4,2)],[(2,1),(3,4),(4,5)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,5),(3,6),(4,4)],[(2,4),(3,6),(4,5)],(1,true),(0,true),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_2_6 : OSlice 1 1 (pShapes11 2) 6 :=
  ⟨[
  ⟨[(2,6),(3,1),(4,2)],[(2,1),(3,2),(4,4)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,6),(3,1),(4,4)],[(2,4),(3,1),(4,6)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,6),(3,1),(4,5)],[(2,4),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,2),(4,1)],[(2,1),(3,2),(4,6)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,6),(3,2),(4,4)],[(2,4),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,2),(4,5)],[(2,4),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,4),(4,1)],[(2,1),(3,4),(4,6)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,6),(3,4),(4,2)],[(2,1),(3,6),(4,4)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,6),(3,4),(4,5)],[(2,4),(3,6),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(2,6),(3,5),(4,1)],[(2,1),(3,5),(4,6)],(1,true),(0,true),(0,false)⟩,
  ⟨[(2,6),(3,5),(4,2)],[(2,1),(3,5),(4,4)],(1,true),(0,true),(3,true)⟩,
  ⟨[(2,6),(3,5),(4,4)],[(2,4),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices11_2 : ∀ z : Fin 7, Nonempty (OSlice 1 1 (pShapes11 2) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_2_1⟩
  · exact ⟨oSlice11_2_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_2_4⟩
  · exact ⟨oSlice11_2_5⟩
  · exact ⟨oSlice11_2_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_3_1 : OSlice 1 1 (pShapes11 3) 1 :=
  ⟨[
  ⟨[(1,1),(3,2),(4,4)],[(1,1),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,2),(4,5)],[(1,1),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,2),(4,6)],[(1,1),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,4),(4,2)],[(1,1),(3,2),(4,4)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,1),(3,4),(4,5)],[(1,1),(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,4),(4,6)],[(1,1),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,5),(4,2)],[(1,1),(3,2),(4,5)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,1),(3,5),(4,4)],[(1,1),(3,4),(4,5)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,1),(3,5),(4,6)],[(1,1),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,6),(4,2)],[(1,1),(3,2),(4,6)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,1),(3,6),(4,4)],[(1,1),(3,4),(4,6)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,1),(3,6),(4,5)],[(1,1),(3,5),(4,6)],(2,true),(3,true),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_3_2 : OSlice 1 1 (pShapes11 3) 2 :=
  ⟨[
  ⟨[(1,2),(3,1),(4,4)],[(1,1),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,1),(4,5)],[(1,1),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,1),(4,6)],[(1,1),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,4),(4,1)],[(1,1),(3,2),(4,6)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,2),(3,4),(4,5)],[(1,1),(3,5),(4,6)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,2),(3,4),(4,6)],[(1,1),(3,4),(4,6)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,2),(3,5),(4,1)],[(1,1),(3,2),(4,5)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,2),(3,5),(4,4)],[(1,1),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,5),(4,6)],[(1,1),(3,4),(4,5)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,2),(3,6),(4,1)],[(1,1),(3,2),(4,4)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,2),(3,6),(4,4)],[(1,1),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,6),(4,5)],[(1,1),(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_3_4 : OSlice 1 1 (pShapes11 3) 4 :=
  ⟨[
  ⟨[(1,4),(3,1),(4,2)],[(1,4),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,1),(4,5)],[(1,4),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,1),(4,6)],[(1,4),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,2),(4,1)],[(1,4),(3,1),(4,2)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,4),(3,2),(4,5)],[(1,4),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,2),(4,6)],[(1,4),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,5),(4,1)],[(1,4),(3,1),(4,5)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,4),(3,5),(4,2)],[(1,4),(3,2),(4,5)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,4),(3,5),(4,6)],[(1,4),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,6),(4,1)],[(1,4),(3,1),(4,6)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,4),(3,6),(4,2)],[(1,4),(3,2),(4,6)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,4),(3,6),(4,5)],[(1,4),(3,5),(4,6)],(2,true),(3,true),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_3_5 : OSlice 1 1 (pShapes11 3) 5 :=
  ⟨[
  ⟨[(1,5),(3,1),(4,2)],[(1,5),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,1),(4,4)],[(1,5),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,1),(4,6)],[(1,5),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,2),(4,1)],[(1,5),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,2),(4,4)],[(1,5),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,2),(4,6)],[(1,5),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,4),(4,1)],[(1,5),(3,1),(4,4)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,5),(3,4),(4,2)],[(1,5),(3,1),(4,6)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,5),(3,4),(4,6)],[(1,5),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,6),(4,1)],[(1,5),(3,1),(4,6)],(2,true),(3,true),(0,false)⟩,
  ⟨[(1,5),(3,6),(4,2)],[(1,5),(3,1),(4,4)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,5),(3,6),(4,4)],[(1,5),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_3_6 : OSlice 1 1 (pShapes11 3) 6 :=
  ⟨[
  ⟨[(1,6),(3,1),(4,2)],[(1,4),(3,1),(4,2)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,6),(3,1),(4,4)],[(1,4),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,1),(4,5)],[(1,4),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,2),(4,1)],[(1,4),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,2),(4,4)],[(1,4),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,2),(4,5)],[(1,4),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,4),(4,1)],[(1,4),(3,2),(4,6)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,6),(3,4),(4,2)],[(1,4),(3,1),(4,6)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,6),(3,4),(4,5)],[(1,4),(3,5),(4,6)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,6),(3,5),(4,1)],[(1,4),(3,2),(4,5)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,6),(3,5),(4,2)],[(1,4),(3,1),(4,5)],(2,true),(3,true),(3,true)⟩,
  ⟨[(1,6),(3,5),(4,4)],[(1,4),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices11_3 : ∀ z : Fin 7, Nonempty (OSlice 1 1 (pShapes11 3) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_3_1⟩
  · exact ⟨oSlice11_3_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_3_4⟩
  · exact ⟨oSlice11_3_5⟩
  · exact ⟨oSlice11_3_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_4_1 : OSlice 1 1 (pShapes11 4) 1 :=
  ⟨[
  ⟨[(1,1),(3,2),(4,4)],[(1,1),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,2),(4,5)],[(1,1),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,2),(4,6)],[(1,1),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,4),(4,2)],[(1,1),(3,2),(4,4)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,1),(3,4),(4,5)],[(1,1),(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,4),(4,6)],[(1,1),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,5),(4,2)],[(1,1),(3,2),(4,5)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,1),(3,5),(4,4)],[(1,1),(3,4),(4,5)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,1),(3,5),(4,6)],[(1,1),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,6),(4,2)],[(1,1),(3,2),(4,6)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,1),(3,6),(4,4)],[(1,1),(3,4),(4,6)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,1),(3,6),(4,5)],[(1,1),(3,5),(4,6)],(2,true),(3,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_4_2 : OSlice 1 1 (pShapes11 4) 2 :=
  ⟨[
  ⟨[(1,2),(3,1),(4,4)],[(1,1),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,1),(4,5)],[(1,1),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,1),(4,6)],[(1,1),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,4),(4,1)],[(1,1),(3,2),(4,6)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,2),(3,4),(4,5)],[(1,1),(3,5),(4,6)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,2),(3,4),(4,6)],[(1,1),(3,4),(4,6)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,2),(3,5),(4,1)],[(1,1),(3,2),(4,5)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,2),(3,5),(4,4)],[(1,1),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,5),(4,6)],[(1,1),(3,4),(4,5)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,2),(3,6),(4,1)],[(1,1),(3,2),(4,4)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,2),(3,6),(4,4)],[(1,1),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,6),(4,5)],[(1,1),(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_4_4 : OSlice 1 1 (pShapes11 4) 4 :=
  ⟨[
  ⟨[(1,4),(3,1),(4,2)],[(1,4),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,1),(4,5)],[(1,4),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,1),(4,6)],[(1,4),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,2),(4,1)],[(1,4),(3,1),(4,2)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,4),(3,2),(4,5)],[(1,4),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,2),(4,6)],[(1,4),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,5),(4,1)],[(1,4),(3,1),(4,5)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,4),(3,5),(4,2)],[(1,4),(3,2),(4,5)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,4),(3,5),(4,6)],[(1,4),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,6),(4,1)],[(1,4),(3,1),(4,6)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,4),(3,6),(4,2)],[(1,4),(3,2),(4,6)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,4),(3,6),(4,5)],[(1,4),(3,5),(4,6)],(2,true),(3,false),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_4_5 : OSlice 1 1 (pShapes11 4) 5 :=
  ⟨[
  ⟨[(1,5),(3,1),(4,2)],[(1,5),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,1),(4,4)],[(1,5),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,1),(4,6)],[(1,5),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,2),(4,1)],[(1,5),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,2),(4,4)],[(1,5),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,2),(4,6)],[(1,5),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,4),(4,1)],[(1,5),(3,1),(4,4)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,5),(3,4),(4,2)],[(1,5),(3,1),(4,6)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,5),(3,4),(4,6)],[(1,5),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,6),(4,1)],[(1,5),(3,1),(4,6)],(2,true),(3,false),(0,false)⟩,
  ⟨[(1,5),(3,6),(4,2)],[(1,5),(3,1),(4,4)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,5),(3,6),(4,4)],[(1,5),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_4_6 : OSlice 1 1 (pShapes11 4) 6 :=
  ⟨[
  ⟨[(1,6),(3,1),(4,2)],[(1,4),(3,1),(4,2)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,6),(3,1),(4,4)],[(1,4),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,1),(4,5)],[(1,4),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,2),(4,1)],[(1,4),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,2),(4,4)],[(1,4),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,2),(4,5)],[(1,4),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,4),(4,1)],[(1,4),(3,2),(4,6)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,6),(3,4),(4,2)],[(1,4),(3,1),(4,6)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,6),(3,4),(4,5)],[(1,4),(3,5),(4,6)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,6),(3,5),(4,1)],[(1,4),(3,2),(4,5)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,6),(3,5),(4,2)],[(1,4),(3,1),(4,5)],(2,true),(3,false),(3,true)⟩,
  ⟨[(1,6),(3,5),(4,4)],[(1,4),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices11_4 : ∀ z : Fin 7, Nonempty (OSlice 1 1 (pShapes11 4) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_4_1⟩
  · exact ⟨oSlice11_4_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_4_4⟩
  · exact ⟨oSlice11_4_5⟩
  · exact ⟨oSlice11_4_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_5_1 : OSlice 1 1 (pShapes11 5) 1 :=
  ⟨[
  ⟨[(1,1),(3,2),(4,4)],[(1,1),(3,2),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,2),(4,5)],[(1,1),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,2),(4,6)],[(1,1),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,4),(4,2)],[(1,1),(3,2),(4,4)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,1),(3,4),(4,5)],[(1,1),(3,4),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,4),(4,6)],[(1,1),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,5),(4,2)],[(1,1),(3,2),(4,5)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,1),(3,5),(4,4)],[(1,1),(3,4),(4,5)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,1),(3,5),(4,6)],[(1,1),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,1),(3,6),(4,2)],[(1,1),(3,2),(4,6)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,1),(3,6),(4,4)],[(1,1),(3,4),(4,6)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,1),(3,6),(4,5)],[(1,1),(3,5),(4,6)],(2,true),(0,true),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_5_2 : OSlice 1 1 (pShapes11 5) 2 :=
  ⟨[
  ⟨[(1,2),(3,1),(4,4)],[(1,1),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,1),(4,5)],[(1,1),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,1),(4,6)],[(1,1),(3,2),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,4),(4,1)],[(1,1),(3,2),(4,6)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,2),(3,4),(4,5)],[(1,1),(3,5),(4,6)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,2),(3,4),(4,6)],[(1,1),(3,4),(4,6)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,2),(3,5),(4,1)],[(1,1),(3,2),(4,5)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,2),(3,5),(4,4)],[(1,1),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,5),(4,6)],[(1,1),(3,4),(4,5)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,2),(3,6),(4,1)],[(1,1),(3,2),(4,4)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,2),(3,6),(4,4)],[(1,1),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,2),(3,6),(4,5)],[(1,1),(3,4),(4,5)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_5_4 : OSlice 1 1 (pShapes11 5) 4 :=
  ⟨[
  ⟨[(1,4),(3,1),(4,2)],[(1,4),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,1),(4,5)],[(1,4),(3,1),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,1),(4,6)],[(1,4),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,2),(4,1)],[(1,4),(3,1),(4,2)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,4),(3,2),(4,5)],[(1,4),(3,2),(4,5)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,2),(4,6)],[(1,4),(3,2),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,5),(4,1)],[(1,4),(3,1),(4,5)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,4),(3,5),(4,2)],[(1,4),(3,2),(4,5)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,4),(3,5),(4,6)],[(1,4),(3,5),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,4),(3,6),(4,1)],[(1,4),(3,1),(4,6)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,4),(3,6),(4,2)],[(1,4),(3,2),(4,6)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,4),(3,6),(4,5)],[(1,4),(3,5),(4,6)],(2,true),(0,true),(0,false)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_5_5 : OSlice 1 1 (pShapes11 5) 5 :=
  ⟨[
  ⟨[(1,5),(3,1),(4,2)],[(1,5),(3,1),(4,2)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,1),(4,4)],[(1,5),(3,1),(4,4)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,1),(4,6)],[(1,5),(3,1),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,2),(4,1)],[(1,5),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,2),(4,4)],[(1,5),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,2),(4,6)],[(1,5),(3,1),(4,4)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,5),(3,4),(4,1)],[(1,5),(3,1),(4,4)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,5),(3,4),(4,2)],[(1,5),(3,1),(4,6)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,5),(3,4),(4,6)],[(1,5),(3,4),(4,6)],(0,false),(0,false),(0,false)⟩,
  ⟨[(1,5),(3,6),(4,1)],[(1,5),(3,1),(4,6)],(2,true),(0,true),(0,false)⟩,
  ⟨[(1,5),(3,6),(4,2)],[(1,5),(3,1),(4,4)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,5),(3,6),(4,4)],[(1,5),(3,4),(4,6)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def oSlice11_5_6 : OSlice 1 1 (pShapes11 5) 6 :=
  ⟨[
  ⟨[(1,6),(3,1),(4,2)],[(1,4),(3,1),(4,2)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,6),(3,1),(4,4)],[(1,4),(3,2),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,1),(4,5)],[(1,4),(3,2),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,2),(4,1)],[(1,4),(3,1),(4,2)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,2),(4,4)],[(1,4),(3,1),(4,6)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,2),(4,5)],[(1,4),(3,1),(4,5)],(0,false),(0,false),(3,true)⟩,
  ⟨[(1,6),(3,4),(4,1)],[(1,4),(3,2),(4,6)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,6),(3,4),(4,2)],[(1,4),(3,1),(4,6)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,6),(3,4),(4,5)],[(1,4),(3,5),(4,6)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,6),(3,5),(4,1)],[(1,4),(3,2),(4,5)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,6),(3,5),(4,2)],[(1,4),(3,1),(4,5)],(2,true),(0,true),(3,true)⟩,
  ⟨[(1,6),(3,5),(4,4)],[(1,4),(3,5),(4,6)],(0,false),(0,false),(3,true)⟩], by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices11_5 : ∀ z : Fin 7, Nonempty (OSlice 1 1 (pShapes11 5) z) := by
  intro t
  fin_cases t
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_5_1⟩
  · exact ⟨oSlice11_5_2⟩
  · exact ⟨⟨[],by decide,by decide⟩⟩
  · exact ⟨oSlice11_5_4⟩
  · exact ⟨oSlice11_5_5⟩
  · exact ⟨oSlice11_5_6⟩
end H1Prefix.FiveSixSevenLinked
end

section

namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pShapes (a b : Fin 2) : Fin 12 → List WP :=
  if a=0 then (if b=0 then pShapes00 else pShapes01) else (if b=0 then pShapes10 else pShapes11)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSlices (a b : Fin 2) (m : Fin 32) : Nonempty (PSlice a b m (pShapes a b)) := by
  fin_cases a <;> fin_cases b
  · exact pSlices00 m
  · exact pSlices01 m
  · exact pSlices10 m
  · exact pSlices11 m
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem oSlices (a b : Fin 2) (k : Fin 12) (z : Fin 7) : Nonempty (OSlice a b (pShapes a b k) z) := by
  fin_cases a <;> fin_cases b <;> fin_cases k
  · exact oSlices00_0 z
  · exact oSlices00_1 z
  · exact oSlices00_2 z
  · exact oSlices00_3 z
  · exact oSlices00_4 z
  · exact oSlices00_5 z
  · exact oSlices00_5 z
  · exact oSlices00_5 z
  · exact oSlices00_5 z
  · exact oSlices00_5 z
  · exact oSlices00_5 z
  · exact oSlices00_5 z
  · exact oSlices01_0 z
  · exact oSlices01_1 z
  · exact oSlices01_2 z
  · exact oSlices01_3 z
  · exact oSlices01_4 z
  · exact oSlices01_5 z
  · exact oSlices01_6 z
  · exact oSlices01_7 z
  · exact oSlices01_8 z
  · exact oSlices01_9 z
  · exact oSlices01_10 z
  · exact oSlices01_11 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices10_0 z
  · exact oSlices11_0 z
  · exact oSlices11_1 z
  · exact oSlices11_2 z
  · exact oSlices11_3 z
  · exact oSlices11_4 z
  · exact oSlices11_5 z
  · exact oSlices11_5 z
  · exact oSlices11_5 z
  · exact oSlices11_5 z
  · exact oSlices11_5 z
  · exact oSlices11_5 z
  · exact oSlices11_5 z
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pShape_free : ∀ (a b : Fin 2) (k : Fin 12), freeP (pShapes a b k) ≠ [] := by decide +kernel

end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSevenLinked
open H1Prefix.Seals

private theorem labelP : ∀ i : Fin 5, label (S0 i)=i.val := by decide +kernel
private theorem labelQ : ∀ i : Fin 6, label (S1 i)=5+i.val := by decide +kernel
private theorem labelO : ∀ i : Fin 7, label (S2 i)=11+i.val := by decide +kernel

private theorem occ1 {f : List (Edge Nat)} {u v : Nat} (h : (u,v)∈f) :
    inFixed567 u f := ⟨u,v,h,Or.inl rfl⟩
private theorem occ2 {f : List (Edge Nat)} {u v : Nat} (h : (u,v)∈f) :
    inFixed567 v f := ⟨u,v,h,Or.inr rfl⟩

theorem bank_from_geometry (m : Chart→Chart) (hm : Function.Involutive m)
    (hN : NoPent m) (a b : Fin 2) (hc : ChordProfile m a b)
    (p : List WP) (o : List WO)
    (hP : ∀ w : WP, w∈p ↔ m (S0 w.1)=S1 w.2)
    (hO : ∀ w : WO, w∈o ↔ m (S0 w.1)=S2 w.2)
    (hRoot : fullFixed a b p o∈existingFixed) : BankRow m := by
  let f := fullFixed a b p o
  have hpairs (u v : Nat) (hp : (u,v)∈f) : mate567 m u=v := by
    simp only [f,fullFixed,List.mem_append] at hp
    rcases hp with ((h|h)|h)|h
    · by_cases ha : a=1
      · simp [ha] at h
        obtain ⟨rfl,rfl⟩ := h
        change mate567 m (label (S1 0))=label (S1 3)
        rw [mate567_code,hc.1.1 ha]
      · simp [ha] at h
    · by_cases hb : b=1
      · simp [hb] at h
        obtain ⟨rfl,rfl⟩ := h
        change mate567 m (label (S2 0))=label (S2 3)
        rw [mate567_code,hc.2.1 hb]
      · simp [hb] at h
    · obtain ⟨⟨x,y⟩,he,hh⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      exact (mate567_code m (S0 x)).trans (congrArg label ((hP (x,y)).mp he))
    · obtain ⟨⟨x,y⟩,he,hh⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      exact (mate567_code m (S0 x)).trans (congrArg label ((hO (x,y)).mp he))
  have eQ {i : Fin 5} {j : Fin 6} (h : m (S0 i)=S1 j) :
      (label (S0 i),label (S1 j))∈f := by
    have H : (label (S0 i),label (S1 j))∈p.map (fun (x,y) => (label (S0 x),label (S1 y))) := List.mem_map.mpr ⟨(i,j),(hP _).mpr h,rfl⟩
    exact List.mem_append_left _ (List.mem_append_right _ H)
  have eO {i : Fin 5} {j : Fin 7} (h : m (S0 i)=S2 j) :
      (label (S0 i),label (S2 j))∈f :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),(hO _).mpr h,rfl⟩)
  have eC6 (h : a=1) : (label (S1 0),label (S1 3))∈f := by
    have e : (label (S1 0),label (S1 3))=(5,8) := by decide +kernel
    simp [f,fullFixed,h,e]
  have eC7 (h : b=1) : (label (S2 0),label (S2 3))∈f := by
    have e : (label (S2 0),label (S2 3))=(11,14) := by decide +kernel
    simp [f,fullFixed,h,e]
  have hfree (x : Chart) (hx : ¬ inFixed567 (label x) f) :
      (tag x=2 ∧ tag (m x)≠2) ∨ (tag x≠2 ∧ tag (m x)=2) := by
    rcases x with i | (i | i)
    · change ¬ inFixed567 (label (S0 i)) f at hx
      rcases tag_cases (m (S0 i)) with t|t|t
      · exact (hN _ rfl t).elim
      · obtain ⟨j,hj⟩ := (tag1_iff _).mp t
        exact (hx (occ1 (eQ hj))).elim
      · obtain ⟨j,hj⟩ := (tag2_iff _).mp t
        exact (hx (occ1 (eO hj))).elim
    · change ¬ inFixed567 (label (S1 i)) f at hx
      rcases tag_cases (m (S1 i)) with t|t|t
      · obtain ⟨j,hj⟩ := (tag0_iff _).mp t
        have h := hm (S1 i)
        rw [hj] at h
        exact (hx (occ2 (eQ h))).elim
      · have H := (hc.1.2 _).mp t
        have E : a=1 ∧ (i=0 ∨ i=3) := by rw [freeQ_spec,not_not] at H; exact H
        rcases E with ⟨ha,rfl|rfl⟩
        · exact (hx (occ1 (eC6 ha))).elim
        · exact (hx (occ2 (eC6 ha))).elim
      · exact Or.inr ⟨by change (1 : Nat)≠2; decide,t⟩
    · change ¬ inFixed567 (label (S2 i)) f at hx
      by_cases t : tag (m (S2 i))=2
      · have H := (hc.2.2 _).mp t
        have E : b=1 ∧ (i=0 ∨ i=3) := by rw [freeO_spec,not_not] at H; exact H
        rcases E with ⟨hb,rfl|rfl⟩
        · exact (hx (occ1 (eC7 hb))).elim
        · exact (hx (occ2 (eC7 hb))).elim
      · exact Or.inl ⟨rfl,t⟩
  obtain ⟨z,hz,he⟩ := List.mem_flatMap.mp hRoot
  obtain ⟨ent,hent,e⟩ := List.mem_map.mp he
  exact ⟨z,hz,ent,hent,by simpa only [e] using hpairs,by simpa only [e] using hfree⟩

theorem normalize567 (m : Chart→Chart) (hm : Function.Involutive m)
    (hn : ∀ x, m x≠x)
    (hc : chordClass m) (a b : Fin 2)
    (h6 : pairCount m 1 1=2*a.val) (h7 : pairCount m 2 2=2*b.val)
    (hp : pairCount m 0 1 + a.val=2+b.val) :
    ∃ R : Chart ≃ Chart, (∀ x y, ringAdj (R x) (R y) ↔ ringAdj x y) ∧
      (∀ x, tag (R x)=tag x) ∧ BankRow (conjugate m R) := by
  obtain ⟨u,v,hC⟩ := normalizeChord m hm hn hc a b h6 h7
  let A := move (0,false) (u,false) (v,false)
  let M := conjugate m A
  have hI := conjugate_invol m A hm
  have hN := noPent_move m (no_pent m hc) (0,false) (u,false) (v,false)
  obtain ⟨i,hi⟩ := pmath_complete M hI a b hC (by rw [pPorts_card,pairCount_move]; exact hp)
  obtain ⟨slice⟩ := pSlices a b i
  obtain ⟨k,d,e,hE,hPM⟩ := p_select slice hi
  let B := move d e (0,false)
  let n := conjugate M B
  let p := pShapes a b k
  have nI := conjugate_invol M B hI
  have nN := noPent_move M hN d e (0,false)
  have nC := moveChord M hI a b hC d e (0,false) hE (by
    rcases (show ∀ i : Fin 2, i=0 ∨ i=1 from by decide +kernel) b with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by decide)))
  have nP : ∀ w : WP, w∈p ↔ n (S0 w.1)=S1 w.2 :=
    move_p M d e (0,false) p (pmath M) hPM (pmath_mem M)
  obtain ⟨j,hJ⟩ := omath_complete n nI nN a b nC p nP (pShape_free a b k)
  obtain ⟨os⟩ := oSlices a b k j
  obtain ⟨q,d',e',g,hRoot,hE',hG,hP',hO'⟩ := o_select os hJ
  let C := move d' e' g
  let n' := conjugate n C
  have n'I := conjugate_invol n C nI
  have n'N := noPent_move n nN d' e' g
  have n'C := moveChord n nI a b nC d' e' g hE' hG
  have n'P := move_p n d' e' g p p hP' nP
  have n'O := move_o n d' e' g q (omath n p) hO' (omath_mem n nN p nP)
  let R := C.trans (B.trans A)
  have hB : BankRow (conjugate m R) := bank_from_geometry n' n'I n'N a b n'C p q n'P n'O hRoot
  refine ⟨R,?_,?_,hB⟩
  · intro x y
    change ringAdj (A (B (C x))) (A (B (C y))) ↔ _
    rw [move_pres,move_pres,move_pres]
  · intro x
    change tag (A (B (C x)))=tag x
    rw [move_tag,move_tag,move_tag]
end H1Prefix.FiveSixSevenLinked
end

section
namespace H1Prefix.FiveSixSevenLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)

private theorem side_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) (k : Nat) [DecidableRel G.Adj] (E : Chart ≃ V)
    (s : Nat → Bool) (hs0 : s 0=false) (hsk : s k=true)
    (m : Chart → Chart) (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hle : F ≤ G) (hc : noSmallCyclicCut G)
    {u v : V} (p : F.Walk u u) (r : F.Walk v v) (hp : p.IsCycle) (hr : r.IsCycle)
    (hP : ∀ x, E x ∈ p.toSubgraph.verts ↔ tag x=0)
    (hR : ∀ x, E x ∈ r.toSubgraph.verts ↔ tag x=k) :
    4 ≤ (crossPorts m s).card := by
  rw [crossPorts_eq_cut G E m s hG]
  let T : Set V := {x | s (tag (E.symm x)) = true}
  have A : (r.mapLe hle).toSubgraph.verts ⊆ T := by
    intro x hx
    have H := (hR (E.symm x)).1 (by simpa using hx)
    change s (tag (E.symm x)) = true
    rw [H]; exact hsk
  have B : (p.mapLe hle).toSubgraph.verts ⊆ Tᶜ := by
    intro x hx hx'
    have H := (hP (E.symm x)).1 (by simpa using hx)
    change s (tag (E.symm x)) = true at hx'
    rw [H,hs0] at hx'
    cases hx'
  exact hc T ⟨v,r.mapLe hle,hr.mapLe hle,A⟩ ⟨u,p.mapLe hle,hp.mapLe hle,B⟩

theorem ambient567_even_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp5 : p.length=5) (hq6 : q.length=6) (hr7 : r.length=7)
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
  obtain ⟨E,hP,hR,hEF⟩ := ordered567 p q r hp hq hr hp5 hq6 hr7 dpq dpr dqr hSpans hF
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
  have hb6 := side_bound G F 1 E sixSide (by decide) (by decide) m hG hle hCyc p q hp hq hP hQ
  have hb7 := side_bound G F 2 E sevenSide (by decide) (by decide) m hG hle hCyc p r hp hr hP hR
  obtain ⟨a,b,h6,h7,hpc,_⟩ := port_cases m hM hN (diag_pent m hC) hb6 hb7
  obtain ⟨e,hRing,hTag,hBank⟩ := normalize567 m hM hN hC a b h6 h7 hpc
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
  exact rootTransport567 G F E' d (conjugate_invol m e hM) (conjugate_ne m e hN)
    G' hle hCyc p q hp hq P' Q' hBank hcub

end H1Prefix.FiveSixSevenLinked
end
open SimpleGraph Finset

-- Credit: @sovrana
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
    H1Prefix.FiveSixSevenLinked.ambient567_even_pair G F p.2 q.2 r.2 hp' hq' hr'
      hp hq hr hdpq hdpr hdqr hU hF hSafe mate hm hG hn hs htri hc
  exact (hN ⟨X,Y,hX,hY,hUnion,hXE,hYE⟩).elim
