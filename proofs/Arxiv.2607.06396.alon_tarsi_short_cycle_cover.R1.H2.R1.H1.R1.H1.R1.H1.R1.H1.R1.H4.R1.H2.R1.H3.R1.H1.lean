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
namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals
def rings : List (Edge Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4), (8, 9), (9, 10), (10, 11), (11, 12), (12, 8), (13, 14), (14, 15), (15, 16), (16, 17), (17, 13)]
def verts := List.range 18
def ring (v : Nat) : Nat := if v < 4 then 0 else if v < 8 then 1 else if v < 13 then 2 else 3
def allowed (u v : Nat) : Bool := ring u != ring v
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
end H1Prefix.FourFourFiveFive
end

section
namespace H1Prefix.FourFourFiveFive.Part00
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(8,13),(0,14),(1,15),(2,16),(3,17)],[4,5,6,7,9,10,11,12],[(18432497388,true,253967),(18432497899,true,253967),(18432759020,true,253967),(18432760042,true,253967),(18433021163,true,253967),(18433021674,true,253967),(18566452972,true,253967),(18566453483,true,253967),(18566976236,true,253967),(18566977769,true,253967),(18567238379,true,253967),(18567239401,true,253967),(18700670188,true,253967),(18700671210,true,253967),(18700931820,true,253967),(18700933353,true,253967),(18701456106,true,253967),(18701456617,true,253967),(18834887915,true,253967),(18834888426,true,253967),(18835149547,true,253967),(18835150569,true,253967),(18835411690,true,253967),(18835412201,true,253967)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part00
end

section
namespace H1Prefix.FourFourFiveFive.Part01
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(8,13),(0,14),(1,15),(2,17),(3,16)],[4,5,6,7,9,10,11,12],[(18432497388,true,253967),(18432497899,true,253967),(18432759020,true,253967),(18432760042,true,253967),(18433021163,true,253967),(18433021674,true,253967),(18566452972,true,253967),(18566453483,true,253967),(18566976236,true,253967),(18566977769,true,253967),(18567238379,true,253967),(18567239401,true,253967),(18700670188,true,253967),(18700671210,true,253967),(18700931820,true,253967),(18700933353,true,253967),(18701456106,true,253967),(18701456617,true,253967),(18834887915,true,253967),(18834888426,true,253967),(18835149547,true,253967),(18835150569,true,253967),(18835411690,true,253967),(18835412201,true,253967)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part01
end

section
namespace H1Prefix.FourFourFiveFive.Part02
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(8,13),(0,14),(1,16),(2,15),(3,17)],[4,5,6,7,9,10,11,12],[(18432497388,true,253967),(18432497899,true,253967),(18432759020,true,253967),(18432760042,true,253967),(18433021163,true,253967),(18433021674,true,253967),(18566452972,true,253967),(18566453483,true,253967),(18566976236,true,253967),(18566977769,true,253967),(18567238379,true,253967),(18567239401,true,253967),(18700670188,true,253967),(18700671210,true,253967),(18700931820,true,253967),(18700933353,true,253967),(18701456106,true,253967),(18701456617,true,253967),(18834887915,true,253967),(18834888426,true,253967),(18835149547,true,253967),(18835150569,true,253967),(18835411690,true,253967),(18835412201,true,253967)]⟩,
  ⟨[(0,8),(4,13),(9,14),(1,15),(2,16),(3,17)],[5,6,7,10,11,12],[(0,false,1676665832601)]⟩,
  ⟨[(0,8),(4,13),(9,14),(1,15),(2,17),(3,16)],[5,6,7,10,11,12],[(0,false,1676665832601)]⟩,
  ⟨[(0,8),(4,13),(9,14),(1,16),(2,15),(3,17)],[5,6,7,10,11,12],[(0,false,1676665832601)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part02
end

section
namespace H1Prefix.FourFourFiveFive.Part03
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,8),(4,13),(9,15),(1,14),(2,16),(3,17)],[5,6,7,10,11,12],[(0,false,89619409552521)]⟩,
  ⟨[(0,8),(4,13),(9,15),(1,14),(2,17),(3,16)],[5,6,7,10,11,12],[(0,false,45636260086929)]⟩,
  ⟨[(0,8),(4,13),(9,15),(1,16),(2,14),(3,17)],[5,6,7,10,11,12],[(0,false,23665824646242)]⟩,
  ⟨[(0,8),(4,13),(10,14),(1,15),(2,16),(3,17)],[5,6,7,9,11,12],[(169,false,466609963012676),(171,false,466609963799108),(172,false,327968300798609)]⟩,
  ⟨[(0,8),(4,13),(10,14),(1,15),(2,17),(3,16)],[5,6,7,9,11,12],[(169,false,466609963012676),(171,false,466609963799108),(172,false,371946618425993)]⟩,
  ⟨[(0,8),(4,13),(10,14),(1,16),(2,15),(3,17)],[5,6,7,9,11,12],[(169,false,466609963012676),(171,false,466609963799108),(172,false,327968300798609)]⟩,
  ⟨[(0,8),(4,13),(10,15),(1,14),(2,16),(3,17)],[5,6,7,9,11,12],[(169,false,290724475572836),(171,false,290724476359268),(172,false,327968300798609)]⟩,
  ⟨[(0,8),(4,13),(10,15),(1,14),(2,17),(3,16)],[5,6,7,9,11,12],[(169,false,290724475572836),(171,false,290724476359268),(172,false,371918835356297)]⟩,
  ⟨[(0,8),(4,13),(10,15),(1,16),(2,14),(3,17)],[5,6,7,9,11,12],[(169,false,378680305521185),(171,false,378680306307617),(172,false,327968300798609)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,14),(3,15),(4,11),(5,12)],[6,7,16,17],[(0,false,709341234139490)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part03
end

section
namespace H1Prefix.FourFourFiveFive.Part04
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(8,13),(0,9),(1,10),(2,14),(3,15),(4,11),(6,12)],[5,7,16,17],[(0,false,709341234152546)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,14),(3,16),(4,11),(5,12)],[6,7,15,17],[(0,false,387651301806617)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,14),(3,16),(4,11),(6,12)],[5,7,15,17],[(175,false,1572870879791137),(177,false,1566057183070246)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,14),(3,17),(4,11),(5,12)],[6,7,15,16],[(0,false,714790205264273)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,14),(3,17),(4,11),(6,12)],[5,7,15,16],[(0,false,714790205277329)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,15),(3,14),(4,11),(5,12)],[6,7,16,17],[(0,false,709327342604642)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,15),(3,14),(4,11),(6,12)],[5,7,16,17],[(0,false,709327342617698)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,15),(3,16),(4,11),(5,12)],[6,7,14,17],[(0,false,709328953217378)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,15),(3,16),(4,11),(6,12)],[5,7,14,17],[(0,false,709328953230434)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,15),(3,17),(4,11),(5,12)],[6,7,14,16],[(0,false,714790205264273)]⟩,
  ⟨[(8,13),(0,9),(1,10),(2,15),(3,17),(4,11),(6,12)],[5,7,14,16],[(0,false,714790205277329)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,14),(3,15),(4,10),(5,12)],[6,7,16,17],[(0,false,393093830480456)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,14),(3,15),(4,10),(6,12)],[5,7,16,17],[(176,false,1550880915671140),(177,false,1594877151365188)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,14),(3,16),(4,10),(5,12)],[6,7,15,17],[(0,false,393093830480456)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part04
end

section
namespace H1Prefix.FourFourFiveFive.Part05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(8,13),(0,9),(1,11),(2,14),(3,16),(4,10),(6,12)],[5,7,15,17],[(175,false,1572870879791137),(177,false,1594877151365188)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,14),(3,17),(4,10),(5,12)],[6,7,15,16],[(0,false,732585140556164)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,14),(3,17),(4,10),(6,12)],[5,7,15,16],[(0,false,732585140569220)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,15),(3,14),(4,10),(5,12)],[6,7,16,17],[(0,false,732568027795844)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,15),(3,14),(4,10),(6,12)],[5,7,16,17],[(0,false,732568027808900)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,15),(3,16),(4,10),(5,12)],[6,7,14,17],[(0,false,357485236523618)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,15),(3,16),(4,10),(6,12)],[5,7,14,17],[(174,false,1594860038604868),(177,false,1594877151365188)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,15),(3,17),(4,10),(5,12)],[6,7,14,16],[(0,false,732585140556164)]⟩,
  ⟨[(8,13),(0,9),(1,11),(2,15),(3,17),(4,10),(6,12)],[5,7,14,16],[(0,false,732585140569220)]⟩,
  ⟨[(8,13),(0,9),(1,12),(2,14),(3,15),(4,10),(5,11)],[6,7,16,17],[(0,false,744937550319944)]⟩,
  ⟨[(8,13),(0,9),(1,12),(2,14),(3,15),(4,10),(6,11)],[5,7,16,17],[(0,false,744937550333000)]⟩,
  ⟨[(8,13),(0,9),(1,12),(2,14),(3,16),(4,10),(5,11)],[6,7,15,17],[(0,false,744937550319944)]⟩,
  ⟨[(8,13),(0,9),(1,12),(2,14),(3,16),(4,10),(6,11)],[5,7,15,17],[(0,false,744937550333000)]⟩,
  ⟨[(8,13),(0,9),(1,12),(2,14),(3,17),(4,10),(5,11)],[6,7,15,16],[(0,false,744937550319944)]⟩,
  ⟨[(8,13),(0,9),(1,12),(2,14),(3,17),(4,10),(6,11)],[5,7,15,16],[(0,false,744937550333000)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part05
end

section
namespace H1Prefix.FourFourFiveFive.Part06
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(8,13),(0,9),(1,12),(2,15),(3,16),(4,10),(5,11)],[6,7,14,17],[(0,false,369867845276198)]⟩,
  ⟨[(8,13),(0,9),(1,12),(2,15),(3,16),(4,10),(6,11)],[5,7,14,17],[(174,false,1584002754693145),(177,false,1570139204372617)]⟩,
  ⟨[(8,13),(0,9),(2,10),(1,14),(3,15),(4,11),(5,12)],[6,7,16,17],[(0,false,722521482137993)]⟩,
  ⟨[(8,13),(0,9),(2,10),(1,14),(3,15),(4,11),(6,12)],[5,7,16,17],[(0,false,722521482151049)]⟩,
  ⟨[(8,13),(0,9),(2,10),(1,14),(3,16),(4,11),(5,12)],[6,7,15,17],[(0,false,741144258810182)]⟩,
  ⟨[(8,13),(0,9),(2,10),(1,14),(3,16),(4,11),(6,12)],[5,7,15,17],[(0,false,741144258823238)]⟩,
  ⟨[(8,13),(0,9),(2,10),(1,14),(3,17),(4,11),(5,12)],[6,7,15,16],[(0,false,714790205264273)]⟩,
  ⟨[(8,13),(0,9),(2,10),(1,14),(3,17),(4,11),(6,12)],[5,7,15,16],[(0,false,714790205277329)]⟩,
  ⟨[(8,13),(0,9),(2,10),(1,15),(3,16),(4,11),(5,12)],[6,7,14,17],[(0,false,722536178979209)]⟩,
  ⟨[(8,13),(0,9),(2,10),(1,15),(3,16),(4,11),(6,12)],[5,7,14,17],[(0,false,722536178992265)]⟩,
  ⟨[(8,13),(0,9),(2,11),(1,14),(3,15),(4,10),(5,12)],[6,7,16,17],[(0,false,745762167329042)]⟩,
  ⟨[(8,13),(0,9),(2,11),(1,14),(3,15),(4,10),(6,12)],[5,7,16,17],[(0,false,745762167342098)]⟩,
  ⟨[(8,13),(0,9),(2,11),(1,14),(3,16),(4,10),(5,12)],[6,7,15,17],[(0,false,745762167329042)]⟩,
  ⟨[(8,13),(0,9),(2,11),(1,14),(3,16),(4,10),(6,12)],[5,7,15,17],[(0,false,745762167342098)]⟩,
  ⟨[(8,13),(0,9),(2,11),(1,14),(3,17),(4,10),(5,12)],[6,7,15,16],[(0,false,732585140556164)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part06
end

section
namespace H1Prefix.FourFourFiveFive.Part07
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(8,13),(0,9),(2,11),(1,14),(3,17),(4,10),(6,12)],[5,7,15,16],[(0,false,732585140569220)]⟩,
  ⟨[(8,13),(0,9),(2,11),(1,15),(3,16),(4,10),(5,12)],[6,7,14,17],[(0,false,370692462285449)]⟩,
  ⟨[(8,13),(0,9),(2,11),(1,15),(3,16),(4,10),(6,12)],[5,7,14,17],[(174,false,1594860038604868),(177,false,1594877151365188)]⟩,
  ⟨[(8,13),(0,9),(2,12),(1,14),(3,15),(4,10),(5,11)],[6,7,16,17],[(0,false,744937550319944)]⟩,
  ⟨[(8,13),(0,9),(2,12),(1,14),(3,15),(4,10),(6,11)],[5,7,16,17],[(0,false,744937550333000)]⟩,
  ⟨[(8,13),(0,9),(2,12),(1,14),(3,16),(4,10),(5,11)],[6,7,15,17],[(0,false,744937550319944)]⟩,
  ⟨[(8,13),(0,9),(2,12),(1,14),(3,16),(4,10),(6,11)],[5,7,15,17],[(0,false,744937550333000)]⟩,
  ⟨[(8,13),(0,9),(2,12),(1,14),(3,17),(4,10),(5,11)],[6,7,15,16],[(0,false,744937550319944)]⟩,
  ⟨[(8,13),(0,9),(2,12),(1,14),(3,17),(4,10),(6,11)],[5,7,15,16],[(0,false,744937550333000)]⟩,
  ⟨[(8,13),(0,9),(2,12),(1,15),(3,16),(4,10),(5,11)],[6,7,14,17],[(0,false,356660619514520)]⟩,
  ⟨[(8,13),(0,9),(2,12),(1,15),(3,16),(4,10),(6,11)],[5,7,14,17],[(174,false,1584002754693145),(177,false,1557605415929956)]⟩,
  ⟨[(8,13),(0,10),(1,11),(2,14),(3,15),(4,9),(5,12)],[6,7,16,17],[(0,false,709341248491874)]⟩,
  ⟨[(8,13),(0,10),(1,11),(2,14),(3,15),(4,9),(6,12)],[5,7,16,17],[(0,false,709341248504930)]⟩,
  ⟨[(8,13),(0,10),(1,11),(2,14),(3,16),(4,9),(5,12)],[6,7,15,17],[(0,false,387651275461145)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part07
end

section
namespace H1Prefix.FourFourFiveFive.Part08
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(8,13),(0,10),(1,11),(2,14),(3,16),(4,9),(6,12)],[5,7,15,17],[(175,false,1553685262125154),(177,false,1553688483350626)]⟩,
  ⟨[(8,13),(0,10),(1,11),(2,14),(3,17),(4,9),(5,12)],[6,7,15,16],[(0,false,362946514915985)]⟩,
  ⟨[(8,13),(0,10),(1,11),(2,14),(3,17),(4,9),(6,12)],[5,7,15,16],[(175,false,1553717877033058),(176,false,1550887358122084)]⟩,
  ⟨[(8,13),(0,10),(1,11),(2,15),(3,16),(4,9),(5,12)],[6,7,14,17],[(0,false,709328967569762)]⟩,
  ⟨[(8,13),(0,10),(1,11),(2,15),(3,16),(4,9),(6,12)],[5,7,14,17],[(0,false,709328967582818)]⟩,
  ⟨[(8,13),(0,10),(2,11),(1,14),(3,15),(4,9),(5,12)],[6,7,16,17],[(0,false,722521496490377)]⟩,
  ⟨[(8,13),(0,10),(2,11),(1,14),(3,15),(4,9),(6,12)],[5,7,16,17],[(0,false,722521496503433)]⟩,
  ⟨[(8,13),(0,10),(2,11),(1,14),(3,16),(4,9),(5,12)],[6,7,15,17],[(0,false,389300568461894)]⟩,
  ⟨[(8,13),(0,10),(2,11),(1,14),(3,16),(4,9),(6,12)],[5,7,15,17],[(175,false,1553685262125154),(177,false,1566881817577609)]⟩,
  ⟨[(8,13),(0,10),(2,11),(1,14),(3,17),(4,9),(5,12)],[6,7,15,16],[(0,false,362946514915985)]⟩,
  ⟨[(8,13),(0,10),(2,11),(1,14),(3,17),(4,9),(6,12)],[5,7,15,16],[(175,false,1553717877033058),(176,false,1566881817577609)]⟩,
  ⟨[(8,13),(0,10),(2,11),(1,15),(3,16),(4,9),(5,12)],[6,7,14,17],[(0,false,722536193331593)]⟩,
  ⟨[(8,13),(0,10),(2,11),(1,15),(3,16),(4,9),(6,12)],[5,7,14,17],[(0,false,722536193344649)]⟩,
  ⟨[(0,4),(8,13),(9,14),(1,15),(2,16),(3,17)],[5,6,7,10,11,12],[(0,false,185973309850692)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part08
end

section
namespace H1Prefix.FourFourFiveFive.Part09
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(8,13),(9,14),(1,15),(2,17),(3,16)],[5,6,7,10,11,12],[(0,false,185973309850692)]⟩,
  ⟨[(0,4),(8,13),(9,15),(1,14),(2,16),(3,17)],[5,6,7,10,11,12],[(0,false,10073930876004)]⟩,
  ⟨[(0,4),(8,13),(9,15),(1,16),(2,14),(3,17)],[5,6,7,10,11,12],[(0,false,10072320263268)]⟩,
  ⟨[(0,4),(8,13),(10,14),(1,15),(2,16),(3,17)],[5,6,7,9,11,12],[(169,false,398127447282308),(171,false,374461641790088),(172,false,398127463993988)]⟩,
  ⟨[(0,4),(8,13),(10,14),(1,15),(2,17),(3,16)],[5,6,7,9,11,12],[(169,false,374461641003656),(171,false,374461641790088),(172,false,376138305180296)]⟩,
  ⟨[(0,4),(8,13),(10,15),(1,14),(2,16),(3,17)],[5,6,7,9,11,12],[(169,false,398127447282308),(171,false,286518898070168),(172,false,398127463993988)]⟩,
  ⟨[(0,4),(8,13),(10,15),(1,16),(2,14),(3,17)],[5,6,7,9,11,12],[(169,false,398127447282308),(171,false,462432973885970),(172,false,398127463993988)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,15),(6,9),(7,10)],[11,12,16,17],[(0,false,602963081304392)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,15),(6,9),(7,11)],[10,12,16,17],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,15),(6,9),(7,12)],[10,11,16,17],[(0,false,442077327492134)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,15),(6,10),(7,9)],[11,12,16,17],[(0,false,147628231135586)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part09
end

section
namespace H1Prefix.FourFourFiveFive.Part10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,15),(6,10),(7,11)],[9,12,16,17],[(304,false,1689556803393892),(305,false,1733553039087940)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,15),(6,10),(7,12)],[9,11,16,17],[(0,false,147628264558946)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,16),(6,9),(7,10)],[11,12,15,17],[(0,false,602963081304392)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,16),(6,9),(7,11)],[10,12,15,17],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,16),(6,9),(7,12)],[10,11,15,17],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,16),(6,10),(7,9)],[11,12,15,17],[(367,false,1711546768300321),(369,false,1733553039874372)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,16),(6,10),(7,11)],[9,12,15,17],[(303,false,1711546767513889),(305,false,1733553039087940)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,16),(6,10),(7,12)],[9,11,15,17],[(303,false,745899995566408),(305,false,749149943632402)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,17),(6,9),(7,10)],[11,12,15,16],[(0,false,308517236450948)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,17),(6,9),(7,11)],[10,12,15,16],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,17),(6,9),(7,12)],[10,11,15,16],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,17),(6,10),(7,9)],[11,12,15,16],[(0,false,80853032592017)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,17),(6,10),(7,11)],[9,12,15,16],[(0,false,308517250803332)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part10
end

section
namespace H1Prefix.FourFourFiveFive.Part11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,8),(5,13),(2,14),(3,17),(6,10),(7,12)],[9,11,15,16],[(303,false,745899995566408),(304,false,727130585830024)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,14),(6,9),(7,10)],[11,12,16,17],[(0,false,308500123690628)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,14),(6,9),(7,11)],[10,12,16,17],[(336,false,635112267466852),(337,false,679124810614852)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,14),(6,9),(7,12)],[10,11,16,17],[(0,false,442091219026982)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,14),(6,10),(7,9)],[11,12,16,17],[(0,false,80818807071377)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,14),(6,10),(7,11)],[9,12,16,17],[(0,false,308500138043012)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,14),(6,10),(7,12)],[9,11,16,17],[(0,false,147614373024098)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,16),(6,9),(7,10)],[11,12,14,17],[(366,false,1499753340897673),(369,false,1278192017248657)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,16),(6,9),(7,11)],[10,12,14,17],[(334,false,679090585094212),(337,false,679124810614852)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,16),(6,9),(7,12)],[10,11,14,17],[(0,false,442092024333350)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,16),(6,10),(7,9)],[11,12,14,17],[(0,false,147615950213474)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,16),(6,10),(7,11)],[9,12,14,17],[(302,false,1733535926327620),(305,false,1733553039087940)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,16),(6,10),(7,12)],[9,11,14,17],[(0,false,147615983636834)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part11
end

section
namespace H1Prefix.FourFourFiveFive.Part12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,17),(6,9),(7,10)],[11,12,14,16],[(0,false,308517236450948)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,17),(6,9),(7,11)],[10,12,14,16],[(334,false,679090585094212),(336,false,451427992634500)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,17),(6,9),(7,12)],[10,11,14,16],[(334,false,1202080316940898),(336,false,1147926752093833)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,17),(6,10),(7,9)],[11,12,14,16],[(0,false,80853032592017)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,17),(6,10),(7,11)],[9,12,14,16],[(0,false,308517250803332)]⟩,
  ⟨[(0,4),(1,8),(5,13),(2,15),(3,17),(6,10),(7,12)],[9,11,14,16],[(302,false,745886104031560),(304,false,745887714644296)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,15),(5,9),(7,10)],[11,12,16,17],[(0,false,602963081304392)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,15),(5,9),(7,11)],[10,12,16,17],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,15),(5,9),(7,12)],[10,11,16,17],[(0,false,458638520033561)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,15),(5,10),(7,11)],[9,12,16,17],[(304,false,1689556803393892),(305,false,1733553039087940)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,16),(5,9),(7,10)],[11,12,15,17],[(0,false,602963081304392)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,16),(5,9),(7,11)],[10,12,15,17],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,16),(5,9),(7,12)],[10,11,15,17],[(0,false,458638520033561)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part12
end

section
namespace H1Prefix.FourFourFiveFive.Part13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,16),(5,10),(7,11)],[9,12,15,17],[(303,false,1700401260283537),(305,false,1733553039087940)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,17),(5,9),(7,10)],[11,12,15,16],[(0,false,308517236450948)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,17),(5,9),(7,11)],[10,12,15,16],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,17),(5,9),(7,12)],[10,11,15,16],[(0,false,458638520033561)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,14),(3,17),(5,10),(7,11)],[9,12,15,16],[(0,false,308517250803332)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,14),(5,9),(7,10)],[11,12,16,17],[(0,false,308500123690628)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,14),(5,9),(7,11)],[10,12,16,17],[(0,false,653197434819110)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,14),(5,9),(7,12)],[10,11,16,17],[(0,false,442091219026982)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,14),(5,10),(7,11)],[9,12,16,17],[(0,false,308500138043012)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,16),(5,9),(7,10)],[11,12,14,17],[(0,false,569828415260258)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,16),(5,9),(7,11)],[10,12,14,17],[(0,false,653198240125478)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,16),(5,9),(7,12)],[10,11,14,17],[(0,false,442092024333350)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,16),(5,10),(7,11)],[9,12,14,17],[(302,false,1733535926327620),(305,false,1733553039087940)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,17),(5,9),(7,10)],[11,12,14,16],[(0,false,308517236450948)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part13
end

section
namespace H1Prefix.FourFourFiveFive.Part14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,17),(5,9),(7,11)],[10,12,14,16],[(334,false,679090585094212),(336,false,451427992634500)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,17),(5,9),(7,12)],[10,11,14,16],[(334,false,1240611139655698),(336,false,1218639093602440)]⟩,
  ⟨[(0,4),(1,8),(6,13),(2,15),(3,17),(5,10),(7,11)],[9,12,14,16],[(0,false,308517250803332)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,15),(6,9),(7,10)],[11,12,16,17],[(0,false,321694263223826)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,15),(6,9),(7,11)],[10,12,16,17],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,15),(6,9),(7,12)],[10,11,16,17],[(0,false,428897079493784)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,15),(6,10),(7,9)],[11,12,16,17],[(0,false,107207086137926)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,15),(6,10),(7,11)],[9,12,16,17],[(0,false,321694277576210)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,15),(6,10),(7,12)],[9,11,16,17],[(0,false,160808512557449)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,16),(6,9),(7,10)],[11,12,15,17],[(0,false,321694263223826)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,16),(6,9),(7,11)],[10,12,15,17],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,16),(6,9),(7,12)],[10,11,15,17],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,16),(6,10),(7,9)],[11,12,15,17],[(0,false,107207086137926)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,16),(6,10),(7,11)],[9,12,15,17],[(0,false,321694277576210)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part14
end

section
namespace H1Prefix.FourFourFiveFive.Part15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,16),(6,10),(7,12)],[9,11,15,17],[(303,false,745899995566408),(305,false,732713103790369)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,17),(6,9),(7,10)],[11,12,15,16],[(0,false,308517236450948)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,17),(6,9),(7,11)],[10,12,15,16],[(0,false,643390682318948)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,17),(6,9),(7,12)],[10,11,15,16],[(0,false,643390682318948)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,17),(6,10),(7,9)],[11,12,15,16],[(0,false,80853032592017)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,17),(6,10),(7,11)],[9,12,15,16],[(0,false,308517250803332)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,14),(3,17),(6,10),(7,12)],[9,11,15,16],[(303,false,745899995566408),(304,false,732696796336417)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,15),(3,16),(6,9),(7,10)],[11,12,14,17],[(366,false,1304589356011846),(369,false,1278192017248657)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,15),(3,16),(6,9),(7,11)],[10,12,14,17],[(334,false,679090585094161),(337,false,679124810614801)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,15),(3,16),(6,9),(7,12)],[10,11,14,17],[(0,false,428884798571672)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,15),(3,16),(6,10),(7,9)],[11,12,14,17],[(0,false,160823175975305)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,15),(3,16),(6,10),(7,11)],[9,12,14,17],[(302,false,1733535926327569),(305,false,1733553039087889)]⟩,
  ⟨[(0,4),(2,8),(5,13),(1,15),(3,16),(6,10),(7,12)],[9,11,14,17],[(0,false,160823209398665)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part15
end

section
namespace H1Prefix.FourFourFiveFive.Part16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,15),(5,9),(7,10)],[11,12,16,17],[(0,false,321694263223826)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,15),(5,9),(7,11)],[10,12,16,17],[(0,false,653183543284262)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,15),(5,9),(7,12)],[10,11,16,17],[(0,false,442077327492134)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,15),(5,10),(7,11)],[9,12,16,17],[(0,false,321694277576210)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,16),(5,9),(7,10)],[11,12,15,17],[(0,false,321694263223826)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,16),(5,9),(7,11)],[10,12,15,17],[(0,false,669744735864857)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,16),(5,9),(7,12)],[10,11,15,17],[(0,false,458638520033561)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,16),(5,10),(7,11)],[9,12,15,17],[(0,false,321694277576210)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,17),(5,9),(7,10)],[11,12,15,16],[(0,false,291959265134993)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,17),(5,9),(7,11)],[10,12,15,16],[(0,false,643390682318948)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,17),(5,9),(7,12)],[10,11,15,16],[(0,false,432284466487652)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,14),(3,17),(5,10),(7,11)],[9,12,15,16],[(0,false,291959279487377)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,15),(3,16),(5,9),(7,10)],[11,12,14,17],[(0,false,569828415260258)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,15),(3,16),(5,9),(7,11)],[10,12,14,17],[(0,false,653198240125478)]⟩,
  ⟨[(0,4),(2,8),(6,13),(1,15),(3,16),(5,9),(7,12)],[10,11,14,17],[(0,false,442092024333350)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part16
end

section
namespace H1Prefix.FourFourFiveFive.Part17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,8),(6,13),(1,15),(3,16),(5,10),(7,11)],[9,12,14,17],[(302,false,1733535926327569),(305,false,1733553039087889)]⟩,
  ⟨[(0,4),(1,5),(2,13),(3,14),(6,8),(7,9)],[10,11,12,15,16,17],[(0,false,74853915960870)]⟩,
  ⟨[(0,4),(1,5),(2,13),(3,14),(6,8),(7,10)],[9,11,12,15,16,17],[(303,false,112787456623748),(156015,false,1726787929543057),(156017,false,1137591967966276),(305,false,168676523657288)]⟩,
  ⟨[(0,4),(1,5),(2,13),(3,15),(6,8),(7,9)],[10,11,12,14,16,17],[(334,false,319426923172241),(336,false,319427728478609),(172910,false,1308045730910497),(172912,false,1313530135712017)]⟩,
  ⟨[(0,4),(1,5),(2,13),(3,15),(6,8),(7,10)],[9,11,12,14,16,17],[(302,false,112773565088900),(304,false,112775175701636),(305,false,168676523657288)]⟩,
  ⟨[(0,4),(1,6),(2,13),(3,14),(5,8),(7,9)],[10,11,12,15,16,17],[(0,false,71747849324898)]⟩,
  ⟨[(0,4),(1,6),(2,13),(3,14),(5,8),(7,10)],[9,11,12,15,16,17],[(303,false,112787456623748),(156015,false,1726787929543057),(156017,false,1733003284079641),(305,false,115899965710664)]⟩,
  ⟨[(0,4),(1,6),(2,13),(3,15),(5,8),(7,9)],[10,11,12,14,16,17],[(334,false,325611273413657),(336,false,319427728478609),(337,false,325628386173977)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part17
end

section
namespace H1Prefix.FourFourFiveFive.Part18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(2,13),(3,15),(5,8),(7,10)],[9,11,12,14,16,17],[(302,false,112773565088900),(304,false,112775175701636),(305,false,115899965710664)]⟩,
  ⟨[(0,4),(2,5),(1,13),(3,14),(6,8),(7,9)],[10,11,12,15,16,17],[(0,false,71541690869400)]⟩,
  ⟨[(0,4),(2,5),(1,13),(3,14),(6,8),(7,10)],[9,11,12,15,16,17],[(303,false,112787456623748),(156015,false,1726787929543057),(156017,false,1733415600951622),(305,false,116106124166162)]⟩,
  ⟨[(0,4),(2,5),(1,13),(3,15),(6,8),(7,9)],[10,11,12,14,16,17],[(334,false,319426923172241),(336,false,319427728478609),(337,false,326040703045958)]⟩,
  ⟨[(0,4),(2,5),(1,13),(3,15),(6,8),(7,10)],[9,11,12,14,16,17],[(302,false,112773565088900),(304,false,112775175701636),(305,false,116106124166162)]⟩,
  ⟨[(0,4),(2,6),(1,13),(3,14),(5,8),(7,9)],[10,11,12,15,16,17],[(0,false,75060074416521)]⟩,
  ⟨[(0,4),(2,6),(1,13),(3,14),(5,8),(7,10)],[9,11,12,15,16,17],[(303,false,112787456623748),(156015,false,1726375612671076),(156017,false,1733003284079641),(305,false,115899965710664)]⟩,
  ⟨[(0,4),(2,6),(1,13),(3,15),(5,8),(7,9)],[10,11,12,14,16,17],[(334,false,319014606300260),(336,false,319015411606628),(337,false,325628386173977)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part18
end

section
namespace H1Prefix.FourFourFiveFive.Part19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(1,13),(3,15),(5,8),(7,10)],[9,11,12,14,16,17],[(302,false,112773565088900),(304,false,112775175701636),(305,false,115899965710664)]⟩,
  ⟨[(0,8),(1,13),(4,9),(5,14),(2,6),(3,7)],[10,11,12,15,16,17],[(0,false,93476894181513)]⟩,
  ⟨[(0,8),(1,13),(4,9),(5,14),(2,7),(3,6)],[10,11,12,15,16,17],[(0,false,93476894181513)]⟩,
  ⟨[(0,8),(1,13),(4,9),(5,15),(2,6),(3,7)],[10,11,12,14,16,17],[(334,false,458102827206212),(336,false,458103632512580),(172910,false,1291278178601032),(172912,false,1313530135712068)]⟩,
  ⟨[(0,8),(1,13),(4,9),(5,15),(2,7),(3,6)],[10,11,12,14,16,17],[(334,false,458102827206212),(336,false,458103632512580),(337,false,431181502451993)]⟩,
  ⟨[(0,8),(1,13),(4,9),(6,14),(2,5),(3,7)],[10,11,12,15,16,17],[(0,false,93476894181513)]⟩,
  ⟨[(0,8),(1,13),(4,9),(6,15),(2,5),(3,7)],[10,11,12,14,16,17],[(334,false,282180966783332),(336,false,282181772089700),(337,false,431181502432793)]⟩,
  ⟨[(0,8),(1,13),(4,10),(5,14),(2,6),(3,7)],[9,11,12,15,16,17],[(303,false,182125408621124),(156015,false,1865463833577028),(156017,false,1170439877857681),(305,false,99338571620744)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part19
end

section
namespace H1Prefix.FourFourFiveFive.Part20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,8),(1,13),(4,10),(5,14),(2,7),(3,6)],[9,11,12,15,16,17],[(303,false,182125408621124),(156015,false,1865463833577028),(156017,false,1838556400357657),(305,false,168676523869256)]⟩,
  ⟨[(0,8),(1,13),(4,10),(5,15),(2,6),(3,7)],[9,11,12,14,16,17],[(302,false,182111517086276),(304,false,182113127699012),(305,false,99338571620744)]⟩,
  ⟨[(0,8),(1,13),(4,10),(5,15),(2,7),(3,6)],[9,11,12,14,16,17],[(302,false,182111517086276),(304,false,182113127699012),(305,false,168676523869256)]⟩,
  ⟨[(0,8),(1,13),(4,10),(6,14),(2,5),(3,7)],[9,11,12,15,16,17],[(303,false,94164478429217),(156015,false,1689541973154148),(156017,false,1838556400338457),(305,false,168676523840072)]⟩,
  ⟨[(0,8),(1,13),(4,10),(6,15),(2,5),(3,7)],[9,11,12,14,16,17],[(302,false,168642298319432),(304,false,94152197507105),(305,false,168676523840072)]⟩,
  ⟨[(0,8),(2,13),(4,9),(5,14),(1,6),(3,7)],[10,11,12,15,16,17],[(0,false,71747849299593)]⟩,
  ⟨[(0,8),(2,13),(4,9),(5,15),(1,6),(3,7)],[10,11,12,14,16,17],[(334,false,458102827206212),(336,false,458103632512580),(337,false,325628386185572)]⟩,
  ⟨[(0,8),(2,13),(4,9),(6,14),(1,5),(3,7)],[10,11,12,15,16,17],[(0,false,71747849299593)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part20
end

section
namespace H1Prefix.FourFourFiveFive.Part21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,8),(2,13),(4,9),(6,15),(1,5),(3,7)],[10,11,12,14,16,17],[(334,false,325611273425252),(172398,false,1291245563693128),(172401,false,1313513828271172),(337,false,325628386185572)]⟩,
  ⟨[(0,8),(2,13),(4,10),(5,14),(1,6),(3,7)],[9,11,12,15,16,17],[(303,false,182125408621124),(156015,false,1865463833577028),(156017,false,1733003284091236),(305,false,115899965735969)]⟩,
  ⟨[(0,8),(2,13),(4,10),(5,15),(1,6),(3,7)],[9,11,12,14,16,17],[(302,false,182111517086276),(304,false,182113127699012),(305,false,115899965735969)]⟩,
  ⟨[(0,8),(2,13),(4,10),(6,14),(1,5),(3,7)],[9,11,12,15,16,17],[(303,false,112787456401796),(156015,false,1170436656632209),(156017,false,1733003284091236),(305,false,168676523840072)]⟩,
  ⟨[(0,8),(2,13),(4,10),(6,15),(1,5),(3,7)],[9,11,12,14,16,17],[(302,false,168642298319432),(304,false,112775175479684),(305,false,168676523840072)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourFourFiveFive.Part21
end

section
namespace H1Prefix.FourFourFiveFive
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
  ⟨Part21.entries, Part21.checked⟩
]
theorem roots_count : (blocks.map fun b => b.entries.length).sum = 231 := rfl
theorem block_outcome (b : Block) (e : Entry) (he : e ∈ b.entries) {m}
    (hm : Suffix allowed e.free m) : Outcome e m :=
  outcome e ((List.all_eq_true.mp b.checked) e he) hm
end H1Prefix.FourFourFiveFive
end

section
namespace H1Prefix.FourSevenSeven
open H1Prefix.Seals

def rings : List (Edge Nat) :=
  [(0,1),(1,2),(2,3),(3,0),
   (4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,4),
   (11,12),(12,13),(13,14),(14,15),(15,16),(16,17),(17,11)]

def verts : List Nat := List.range 18
def allowed (u v : Nat) : Bool := decide (u < 11) != decide (v < 11)

def code (m : List (Edge Nat)) : Nat :=
  m.foldl (fun x e => 512*x + 32*e.1 + e.2) 0

structure Entry where
  fixed : List (Edge Nat)
  free : List Nat
  certs : List (Nat × Nat)

def pickColor (bits i : Nat) : Fin 3 :=
  if bits.testBit (2*i+1) then 2 else if bits.testBit (2*i) then 1 else 0

def colours (es : List (Edge Nat)) (bits : Nat) : List (Colored Nat) :=
  es.zipIdx.map (fun ei => (ei.1,pickColor bits ei.2))

def certGate (e : Entry) (p : List (Edge Nat)) (r : List Nat) : Bool :=
  match e.certs.find? (fun z => z.1 == code p) with
  | none => false
  | some (_,bits) =>
    colorSeal verts r ((rings ++ e.fixed) ++ p) (colours ((rings ++ e.fixed) ++ p) bits) 2

def check (e : Entry) : Bool :=
  verifyAny allowed (certGate e) (fun _ => false) 6 [] e.free

def Colourable (e : Entry) (m : List (Edge Nat)) : Prop :=
  ∃ col, colorProperty verts ((rings ++ e.fixed) ++ m) col

theorem seal_sound (e : Entry) (p r m)
    (hp : certGate e p r = true) (hs : Suffix allowed r m) :
    Colourable e (p ++ m) := by
  cases h : e.certs.find? (fun z => z.1 == code p) with
  | none => simp [certGate,h] at hp
  | some pair =>
    rcases pair with ⟨id,bits⟩
    have hc : colorSeal verts r ((rings ++ e.fixed) ++ p)
        (colours ((rings ++ e.fixed) ++ p) bits) 2 = true := by
      simpa only [certGate,h] using hp
    refine ⟨colours ((rings ++ e.fixed) ++ p) bits ++ tag 2 m, ?_⟩
    simpa only [List.append_assoc] using colorSeal_sound hs hc

theorem outcome (e : Entry) (h : check e = true) {m} (hm : Suffix allowed e.free m) :
    Colourable e m := by
  simpa using verifyAny_sound allowed (certGate e) (fun _ => false) (Colourable e)
    (seal_sound e) (by intro p h; cases h) hm 6 [] h

theorem crossing_counts (x y z a b : Nat)
    (h₁ : x+y = 4) (h₂ : x+z+2*a = 7) (h₃ : y+z+2*b = 7) :
    x+a = 2+b ∧ y+b = 2+a ∧ z+a+b = 5 := by omega

end H1Prefix.FourSevenSeven
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice0
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,5),(2,11),(3,12)],[6,7,8,9,10,13,14,15,16,17],
    [(0,1378979222114)]⟩,
  ⟨[(0,4),(1,5),(2,11),(3,13)],[6,7,8,9,10,12,14,15,16,17],
    [(204,26544047409433),(105708,76558204216353),(105711,82055959487556),(27711904047,1294542360954952),(27711904049,1302544501589092),(54124815,328348173898052),(54124817,328351395123524),(105713,89370905354850),(54384910,317364956860772),(54384912,378388842055961),(54384913,317382082204004),(106222,82069863605316),(106224,82070668911684),(54387468,322883058700577),(54387470,391530431153702),(54387472,328367715160388),(54647054,317364956860772),(54647055,378388842055961),(54647057,317382082204004),(54648076,322848808014113),(54648079,328346563285316),(54648081,391530431153702),(106735,82057570100292),(106737,82060791325764),(209,26561223084313)]⟩,
  ⟨[(0,4),(1,5),(2,11),(3,14)],[6,7,8,9,10,12,13,15,16,17],
    [(204,26544047409433),(105196,82069410620484),(53862156,317365409845604),(53862160,328361272709444),(53862161,317382585520484),(27577686319,1489445367981124),(27577686321,1137591987627076),(53862671,328348173898052),(53862673,328351395123524),(105201,76589082682401),(106220,71074806047844),(54385420,328360014418244),(27845337388,1489445569307716),(27845337393,1313513814508612),(54385425,322879686480161),(106224,82070668911684),(106225,71091981722724),(54647053,328346261295428),(54647055,322848959009057),(27979293485,1302548024804452),(27979293487,1302548226131044),(54647564,328360014418244),(27979554604,1302527829230692),(27979554609,1302545004905572),(54647569,322879686480161),(106735,82057570100292),(106737,82060791325764),(209,26561223084313)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice0
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice1
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,6),(2,11),(3,12)],[5,7,8,9,10,13,14,15,16,17],
    [(173,7233899611780),(89325,75871009449609),(89327,75871210776201),(23416937263,1568458207793809),(23416937265,1302544501589092),(45736207,328348173898052),(45736209,328351395123524),(89329,114522154148889),(45996814,328360064749892),(45996816,306302136128132),(45996817,317382082204004),(89838,70387560949401),(89840,70388366255769),(89841,114522154148889),(46258958,328360064749892),(46258959,306302136128132),(46258961,317382082204004),(46259469,328346361958724),(46259471,328346563285316),(23684850477,1302547924141156),(23684850479,1170057074992153),(90351,75872821388937),(90353,114522154148889),(177,10346861709640)]⟩,
  ⟨[(0,4),(1,6),(2,11),(3,13)],[5,7,8,9,10,12,14,15,16,17],
    [(172,10312510359880),(174,7220247152260),(89836,114504978474009),(89838,81382668838470),(89840,81383474144838),(89841,114522154148889),(90348,114504978474009),(46259468,322848808014113),(46259471,328346563285316),(46259473,306291704894084),(90351,81370375333446),(90353,114522154148889),(177,10346861709640)]⟩,
  ⟨[(0,4),(1,6),(2,11),(3,14)],[5,7,8,9,10,12,13,15,16,17],
    [(172,10312510359880),(173,7233949943428),(175,7234352596612),(90348,114504978474009),(46258956,328360014418244),(46258959,306302186459780),(46258961,322879686480161),(90351,81370375333446),(90353,114522154148889),(177,10346861709640)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice1
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice2
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,7),(2,11),(3,12)],[5,6,8,9,10,13,14,15,16,17],
    [(173,20345567384209),(89293,29292902815812),(89295,29293305468996),(45719821,428058326894216),(45719823,428058528220808),(45719825,466365874213145),(89297,45531234640968),(45980430,422574878394008),(45980432,422575683700376),(45980433,466365874213145),(89806,29279401351236),(89808,29281011963972),(89809,45531234640968),(23676198191,1313508982670404),(23676198193,1225552146090052),(46242575,428060138833544),(46242577,466365874213145),(23676459823,1225562627655748),(23676459825,1436658378610756),(46243087,428060138833544),(46243089,466365874213145),(90319,29294110775364),(90321,29300553226308),(90829,18314920269924),(46505229,290447570540825),(46505231,362190851049800),(46505232,422582126151320),(46505741,428092577580680),(46505742,362190851049800),(46505744,422582126151320),(90832,29284233189444)]⟩,
  ⟨[(0,4),(1,7),(2,11),(3,13)],[5,6,8,9,10,12,14,15,16,17],
    [(172,20359320507025),(174,20359370838673),(89804,45496883291208),(89806,29279401351236),(89808,29281011963972),(89809,45531234640968),(90316,45496883291208),(46243084,466348698538265),(46243087,433557692778002),(46243089,466365874213145),(90319,29294110775364),(90321,29300553226308),(90828,18314920269924),(90830,89370905354850),(46505740,466348698538265),(46505742,362190851049800),(46505744,433577234040338),(90832,29284233189444)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice2
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice3
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(1,7),(2,11),(3,14)],[5,6,8,9,10,12,13,15,16,17],
    [(88269,29292852484164),(88271,18298247911524),(45195533,433555780175378),(45195535,428058477889160),(45195537,362160526231880),(88273,45531234640968),(173,20345668047505),(175,20345869374097),(90316,45496883291208),(46242572,466348698538265),(46242575,433557692778002),(46242577,466365874213145),(90319,29294110775364),(90321,29300553226308),(90828,45496883291208),(90829,23812524546081),(90831,18315423586404),(90832,29284233189444)]⟩,
  ⟨[(0,4),(2,5),(1,11),(3,12)],[6,7,8,9,10,13,14,15,16,17],
    [(0,4691254645385)]⟩,
  ⟨[(0,4),(2,5),(1,11),(3,13)],[6,7,8,9,10,12,14,15,16,17],
    [(204,19947002808676),(206,19947053140324),(54384910,290427324635417),(54384912,371791797455204),(54384913,388231858521752),(106222,82069863605316),(106224,82070668911684),(54387468,322539461317256),(54387470,388231908853400),(54387472,328367715160388),(54647054,391513255478822),(54647055,371791797455204),(54647057,283821207755108),(54648076,322505210630792),(54648079,328346563285316),(54648081,388231908853400),(106735,82057570100292),(106737,82060791325764),(209,26561223084313)]⟩,
  ⟨[(0,4),(2,5),(1,11),(3,14)],[6,7,8,9,10,12,13,15,16,17],
    [(204,26544047409433),(205,19933350349156),(207,19933551675748),(54647053,328346261295428),(54647055,378388842055961),(27979293485,1555131561809953),(27979293487,1291265292519457),(54647564,328360014418244),(27979554604,1558426812553288),(27979554609,1294574296385608),(54647569,371781366221156),(106735,82057570100292),(106737,82060791325764),(209,26561223084313)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice3
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice4
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,6),(1,11),(3,12)],[5,7,8,9,10,13,14,15,16,17],
    [(173,7027741182241),(89325,107894180750436),(89327,89340177883746),(23416937263,1163427289654372),(23416937265,1515273359336548),(45736207,328348173898052),(45736209,328351395123524),(89329,114522154148889),(89837,107894180750436),(89838,70387560949401),(89840,92653258613385),(89841,114522154148889),(90349,107894180750436),(46259469,328346361958724),(46259471,328346563285316),(23684850477,1568049917466724),(23684850479,1170057074992153),(90351,92653258613385),(90353,114522154148889),(177,10346861709640)]⟩,
  ⟨[(0,4),(2,6),(1,11),(3,13)],[5,7,8,9,10,12,14,15,16,17],
    [(172,10312510359880),(174,7014088722721),(89836,107907933873252),(89838,107907984204900),(45998348,358872737155361),(45998350,306289288974980),(45998353,328351395123524),(89841,114522154148889),(90348,107907933873252),(90350,107907984204900),(46259980,362158160644424),(46259982,328360467403076),(46259985,309618035429906),(90353,114522154148889),(177,10346861709640)]⟩,
  ⟨[(0,4),(2,6),(1,11),(3,14)],[5,7,8,9,10,12,13,15,16,17],
    [(172,10312510359880),(173,7027791513889),(175,7028194167073),(90348,114504978474009),(90349,107894281413732),(90351,107894482740324),(90353,114522154148889),(177,10346861709640)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice4
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice5
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(0,4),(2,7),(1,11),(3,12)],[5,6,8,9,10,13,14,15,16,17],
    [(173,20345567384209),(89293,29292902815812),(89295,29293305468996),(45719821,459737900814692),(45719823,428058528220808),(45719825,466365874213145),(89297,45531234640968),(89805,42212114113569),(89806,29279401351236),(89808,29281011963972),(89809,45531234640968),(90317,42212114113569),(46243085,459737900814692),(46243087,428060138833544),(46243089,466365874213145),(90319,29294110775364),(90321,29300553226308),(177,26973540782662)]⟩,
  ⟨[(0,4),(2,7),(1,11),(3,13)],[5,6,8,9,10,12,14,15,16,17],
    [(172,20359320507025),(174,20359370838673),(89804,45496883291208),(89806,29279401351236),(89808,29281011963972),(89809,45531234640968),(90316,45496883291208),(90318,42198461654049),(90319,29294110775364),(90321,29300553226308),(177,26973540782662)]⟩,
  ⟨[(0,4),(2,7),(1,11),(3,14)],[5,6,8,9,10,12,13,15,16,17],
    [(172,26956365107782),(173,20345668047505),(175,20345869374097),(90316,45496883291208),(90317,42212164445217),(90319,29294110775364),(90321,29300553226308),(177,26973540782662)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,12),(3,13)],[6,8,9,10,14,15,16,17],
    [(206,29004322117764),(106254,433294705723025),(54403374,1225274852264068),(54403377,1313513814508612),(106257,422316723177113),(106766,433294705723025),(54665006,1313522886788164),(54665009,1219807522474120),(106769,422316723177113),(209,23541018859656)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,12),(3,14)],[6,8,9,10,13,15,16,17],
    [(205,29018024908932),(207,29018427562116),(106765,433281002931857),(106767,433281204258449),(106769,466297154733638),(209,45531234637842)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice5
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice6
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,5),(1,11),(2,12),(3,15)],[6,8,9,10,13,14,16,17],
    [(105230,433295108376209),(105232,433295913682577),(105233,466297154733638),(206,29004523444356),(208,29006134057092),(209,45531234637842)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,12),(3,16)],[6,8,9,10,13,14,15,17],
    [(53878063,1313508982670404),(53878065,1225277268183172),(105231,433282814871185),(105233,433286036096657),(54139695,1269530161726564),(54139697,1269533382952036),(105743,433282814871185),(105745,433286036096657),(207,29019232868484),(209,29025675319428)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,12),(3,17)],[6,8,9,10,13,14,15,16],
    [(205,23537596307592),(105741,422320145729177),(54140717,1219806717167752),(54140720,1313523692094532),(105744,433302356133521),(106253,422320145729177),(54402349,1313508781343812),(54402352,1225277469509764),(106256,433302356133521),(208,29009355282564)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,13),(3,12)],[6,8,9,10,14,15,16,17],
    [(206,23506768173192),(106254,444289813612169),(54403374,1219777298319496),(54403377,1313513814508612),(106257,422316723177113),(106766,444289813612169),(54665006,1313522886788164),(54665009,1219807522474120),(106769,422316723177113),(209,23541018859656)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,13),(3,14)],[6,8,9,10,12,15,16,17],
    [(204,1516552394904),(207,29018427562116),(106764,444289813612169),(106767,433281204258449),(106769,444306989287049),(209,1550903744664)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,13),(3,15)],[6,8,9,10,12,14,16,17],
    [(204,45496883288082),(206,29004523444356),(208,29006134057092),(209,45531234637842)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,13),(3,16)],[6,8,9,10,12,14,15,17],
    [(204,45496883288082),(105740,466279979058758),(105743,433282814871185),(105745,433286036096657),(207,29019232868484),(209,29025675319428)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice6
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice7
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,5),(1,11),(2,13),(3,17)],[6,8,9,10,12,14,15,16],
    [(204,45496883288082),(206,1550903744664),(106252,427817699673698),(106254,444306989287049),(106256,433302356133521),(208,29009355282564)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,14),(3,12)],[6,8,9,10,13,15,16,17],
    [(205,29017974577284),(207,18023370004518),(106765,433280902268561),(106767,427783599982178),(106769,466297154733638),(209,45531234637842)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,14),(3,13)],[6,8,9,10,12,15,16,17],
    [(204,29004221454468),(106252,433294655391377),(54403372,1436394133264516),(54403377,1313513814508612),(106257,444306989287049),(106764,433294655391377),(54665004,1269542505563236),(54665009,1308042508518472),(106769,444306989287049),(209,1550903744664)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,14),(3,15)],[6,8,9,10,12,13,16,17],
    [(204,23506919168136),(105228,422300050818713),(105232,433295913682577),(105233,422317226493593),(208,29006134057092),(209,23541270517896)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,14),(3,16)],[6,8,9,10,12,13,15,17],
    [(204,45496883288082),(105228,466279979058758),(105231,433282814871185),(105233,433286036096657),(207,29019232868484),(209,29025675319428)]⟩,
  ⟨[(4,7),(0,5),(1,11),(2,14),(3,17)],[6,8,9,10,12,13,15,16],
    [(204,45496883288082),(205,23537646639240),(207,23538049292424),(208,29009355282564)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,12),(3,13)],[5,6,9,10,14,15,16,17],
    [(174,81382266213009),(89806,328360467384644),(89808,328361272691012),(45982510,1840738309653649),(45982512,1477917679962265),(46243119,1488895662508177),(46243121,1829760327107737),(90319,328348173879620),(90321,328351395105092),(177,70404283667097)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,12),(3,14)],[5,6,9,10,13,15,16,17],
    [(173,81368563421841),(175,81368764748433),(46242607,1840724808189073),(46242609,1873740758664262),(90319,328348173879620),(90321,328351395105092),(177,114384715223622)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice7
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice8
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,8),(1,11),(2,12),(3,15)],[5,6,9,10,13,14,16,17],
    [(88782,328360064731460),(88784,306370855586081),(88785,322879636130120),(174,81382668866193),(176,81383474172561),(177,114384715223622)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,12),(3,16)],[5,6,9,10,13,14,15,17],
    [(88782,328360064731460),(88783,284367742323044),(88785,284370963548516),(89293,328346361940292),(89295,328346563266884),(45720365,1488885986248849),(45720367,1840726418801809),(175,81370375361169),(177,81373596586641)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,12),(3,17)],[5,6,9,10,13,14,15,16],
    [(173,70407706219161),(89293,328346361940292),(89295,328346563266884),(45719853,1829763749659801),(45719855,1488902507612305),(45980462,1477920297207961),(45980464,1840745960064145),(89806,328360467384644),(89808,328361272691012),(176,81389916623505)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,13),(3,12)],[5,6,9,10,14,15,16,17],
    [(174,92377374102153),(89806,328360467384644),(89808,328361272691012),(45982510,1851733417542793),(45982512,1477917679962265),(46243119,1499890770397321),(46243121,1829760327107737),(90319,328348173879620),(90321,328351395105092),(177,70404283667097)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,13),(3,14)],[5,6,9,10,12,15,16,17],
    [(172,92377374102153),(175,81368764748433),(46242095,1840724808189073),(46242097,1851750593217673),(90319,328348173879620),(90321,328351395105092),(177,92394549777033)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,13),(3,15)],[5,6,9,10,12,14,16,17],
    [(172,114367539548742),(174,81382668866193),(176,81383474172561),(177,114384715223622)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,13),(3,16)],[5,6,9,10,12,14,15,17],
    [(172,114367539548742),(89292,322848807995720),(89295,328346563266884),(89297,306360424352033),(175,81370375361169),(177,81373596586641)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice8
end

section
namespace H1Prefix.FourSevenSeven.Part0.Slice9
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,8),(1,11),(2,13),(3,17)],[5,6,9,10,12,14,15,16],
    [(172,75905260163682),(174,92394549777033),(45979950,1851750593217673),(45979952,1840745960064145),(89806,328360467384644),(89808,328361272691012),(176,81389916623505)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,14),(3,12)],[5,6,9,10,13,15,16,17],
    [(173,81368462758545),(175,75871160472162),(46242607,1835227203912802),(46242609,1873740758664262),(90319,328348173879620),(90321,328351395105092),(177,114384715223622)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part0.Slice9
end

section

namespace H1Prefix.FourSevenSeven.Part0
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
def entries : List Entry := Slice0.entries ++ Slice1.entries ++ Slice2.entries ++ Slice3.entries ++ Slice4.entries ++ Slice5.entries ++ Slice6.entries ++ Slice7.entries ++ Slice8.entries ++ Slice9.entries
set_option maxRecDepth 100000 in
theorem checked : entries.all check = true := by
  simp [entries,List.all_append,Slice0.checked,Slice1.checked,Slice2.checked,Slice3.checked,Slice4.checked,Slice5.checked,Slice6.checked,Slice7.checked,Slice8.checked,Slice9.checked]
theorem certified (e : Entry) (he : e ∈ entries) {m}
    (hm : Suffix allowed e.free m) : Colourable e m :=
  outcome e (List.all_eq_true.mp checked e he) hm
end H1Prefix.FourSevenSeven.Part0
end

section
namespace H1Prefix.FourSevenSeven.Part1.Slice0
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,8),(1,11),(2,14),(3,13)],[5,6,9,10,12,15,16,17],
    [(172,81382215881361),(89804,284380086159716),(89808,328361272691012),(89809,322880089114952),(46242095,1488895612176529),(46242097,1851750593217673),(90319,328348173879620),(90321,328351395105092),(177,92394549777033)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,14),(3,15)],[5,6,9,10,12,13,16,17],
    [(172,70387611308697),(88780,328360014399812),(88784,284380941797732),(88785,322879686461768),(176,81383474172561),(177,70404786983577)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,14),(3,16)],[5,6,9,10,12,13,15,17],
    [(172,114367539548742),(88780,328360014399812),(88783,306370905917729),(88785,322879686461768),(175,81370375361169),(177,81373596586641)]⟩,
  ⟨[(4,7),(0,8),(1,11),(2,14),(3,17)],[5,6,9,10,12,13,15,16],
    [(172,114367539548742),(173,92394549777033),(175,70408008209049),(176,81389916623505)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,12),(3,13)],[5,6,8,10,14,15,16,17],
    [(89295,117254235691076),(45719823,1225274852251780),(45719825,727228460713096),(45720335,375381787035784),(45720336,380853143357572),(89806,117240331573316),(89808,117241942186052),(45982478,732691763971204),(45982480,680054456685124),(46243087,680067555496516),(46243089,727228460713096),(90319,117255040997444),(90321,117261483448388),(46505231,375381787035784),(46505232,380853143357572),(46505742,732691763971204),(46505744,1219807522461832),(90832,117245163411524)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part1.Slice0
end

section
namespace H1Prefix.FourSevenSeven.Part1.Slice1
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,9),(1,11),(2,12),(3,14)],[5,6,8,10,13,15,16,17],
    [(88783,95264019912737),(45457679,732705869415556),(45457681,749218676491282),(88785,111776826988616),(89805,73259900016740),(89808,117241942186052),(45982477,732705466762372),(45982480,1225294594840708),(46242575,732705869415556),(46242577,749218676491282),(90319,117255040997444),(90321,117261483448388),(90829,111773404436552),(46505741,732705466762372),(46505744,1241797738240018),(90832,117245163411524)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,12),(3,15)],[5,6,8,10,13,14,16,17],
    [(88782,117240130246724),(88784,73261711956068),(88785,111776826988616),(89293,117253833037892),(45719821,380862819616900),(45719825,749218676491282),(45720333,397371600160786),(45720336,732693575910532),(90317,95264623892513),(46243085,380862819616900),(46243089,749218676491282),(90321,117261483448388),(90829,111773404436552),(46505229,397371600160786),(46505232,732693575910532),(90832,117245163411524)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,12),(3,16)],[5,6,8,10,13,14,15,17],
    [(88782,117240130246724),(88783,73261711956068),(88785,111776826988616),(89293,117253833037892),(89295,117254235691076),(45720333,353365373634712),(45720335,732706674721924),(89805,73261510629476),(89806,117240331573316),(45982477,375382391015560),(45982478,380852539377796),(90829,73264731854948),(46505229,353365373634712),(46505231,732706674721924),(46505741,375382391015560),(46505742,380852539377796)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part1.Slice1
end

section
namespace H1Prefix.FourSevenSeven.Part1.Slice2
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,9),(1,11),(2,12),(3,17)],[5,6,8,10,13,14,15,16],
    [(88782,117240130246724),(45457166,1219806717155464),(45457168,732696797136004),(45457678,380852338051204),(45457679,375382592342152),(89293,117253833037892),(89295,117254235691076),(45719821,727225038161032),(45719823,680066750190148),(45980430,680052846072388),(45980432,732696797136004),(89806,117240331573316),(89808,117241942186052),(46242574,380852338051204),(46242575,375382592342152),(46243085,727225038161032),(46243087,1225277469497476),(90319,117255040997444)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,13),(3,12)],[5,6,8,10,14,15,16,17],
    [(89295,117254235691076),(45719823,1219777298307208),(45719825,727228460713096),(45720335,375381787035784),(45720336,375355589413000),(89806,117240331573316),(89808,117241942186052),(45982478,727194210026632),(45982480,680054456685124),(46243087,680067555496516),(46243089,727228460713096),(90319,117255040997444),(90321,117261483448388),(46505231,375381787035784),(46505232,375355589413000),(46505742,727194210026632),(46505744,1219807522461832),(90832,117245163411524)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,13),(3,14)],[5,6,8,10,12,15,16,17],
    [(88271,73273854466148),(45195535,732705869415556),(45195537,705238345598104),(88273,111776826988616),(89804,73259900016740),(89808,117241942186052),(45982476,705203994248344),(45982480,1225294594840708),(46242063,732705869415556),(46242065,705238345598104),(90319,117255040997444),(90321,117261483448388),(90828,106275850491929),(46505740,705203994248344),(46505744,1197817407346840),(90832,117245163411524)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part1.Slice2
end

section
namespace H1Prefix.FourSevenSeven.Part1.Slice3
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,9),(1,11),(2,13),(3,15)],[5,6,8,10,12,14,16,17],
    [(88270,73273854466148),(45195534,732691965297796),(45195537,749218676491282),(88273,111776826988616),(89292,95250065463329),(89296,95251776739361),(45720332,749184325141522),(45720336,732693575910532),(46242062,732691965297796),(46242065,749218676491282),(90318,73274710104164),(90321,117261483448388),(90828,106275850491929),(46505228,749184325141522),(46505232,732693575910532),(90832,117245163411524)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,13),(3,16)],[5,6,8,10,12,14,15,17],
    [(88270,111742576302152),(88271,95264825219105),(88273,73281907529828),(89292,106258725148697),(89295,117254235691076),(89297,73281957861476),(89804,73261510629476),(89806,117240331573316),(45982476,749184325141522),(45982478,380852539377796),(90828,73264731854948),(90830,95254192658465),(46505740,749184325141522),(46505742,380852539377796)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,13),(3,17)],[5,6,8,10,12,14,15,16],
    [(88270,111742576302152),(45195022,705238345598104),(45195024,732696797136004),(88272,73281907529828),(89292,106258725148697),(89295,117254235691076),(89296,73281957861476),(45979918,705238345598104),(45979920,732696797136004),(89806,117240331573316),(89808,117241942186052),(90316,95254091995169),(90318,73281152555108),(90319,117255040997444)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part1.Slice3
end

section
namespace H1Prefix.FourSevenSeven.Part1.Slice4
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,9),(1,11),(2,14),(3,12)],[5,6,8,10,13,15,16,17],
    [(88783,95264019912737),(45457679,721710811857958),(45457681,749218676491282),(88785,106279373707289),(89805,73259900016740),(89808,117241942186052),(89809,111777078646856),(46242575,721710811857958),(46242577,749218676491282),(90319,117255040997444),(90321,117261483448388),(90829,111773454768200),(90831,111773857421384),(90832,117245163411524)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,14),(3,13)],[5,6,8,10,12,15,16,17],
    [(88271,73273854466148),(45195535,380862970611844),(45195537,705238345598104),(45196047,375381787035784),(45196048,375355589413000),(89804,73259900016740),(89808,117241942186052),(89809,111777078646856),(46242063,380862970611844),(46242065,705238345598104),(90319,117255040997444),(90321,117261483448388),(46504207,375381787035784),(46504208,375355589413000),(90831,111773857421384),(90832,117245163411524)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,14),(3,15)],[5,6,8,10,12,13,16,17],
    [(88269,117253782706244),(45195533,380862769285252),(45195537,727228712371336),(45196045,353391621589144),(45196048,732693575910532),(88780,117240029583428),(88784,73261812619364),(88785,106279373707289),(46242061,380862769285252),(46242065,727228712371336),(90317,73274710104164),(90321,117261483448388),(46504205,353391621589144),(46504208,732693575910532),(90829,111773454768200),(90832,117245163411524)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part1.Slice4
end

section
namespace H1Prefix.FourSevenSeven.Part1.Slice5
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(0,9),(1,11),(2,14),(3,16)],[5,6,8,10,12,13,15,17],
    [(88269,117253782706244),(88271,106259178133529),(45196045,397371549829138),(45196047,732706674721924),(88780,117240029583428),(88783,73261812619364),(88785,106279373707289),(89804,111742727297096),(89805,95264674224161),(89809,111777078646856),(46504205,397371549829138),(46504207,732706674721924),(90829,111773454768200),(90831,73265235171428)]⟩,
  ⟨[(4,7),(0,9),(1,11),(2,14),(3,17)],[5,6,8,10,12,13,15,16],
    [(88269,117253782706244),(88271,106259178133529),(45195533,727225088492680),(45195535,727225491145864),(88780,117240029583428),(45457164,749184325141522),(45457168,732696797136004),(88784,95254997964833),(89804,111742727297096),(45980428,749184325141522),(45980432,732696797136004),(89808,117241942186052),(46242061,727225088492680),(46242063,727225491145864),(90317,73281152555108),(90319,117255040997444)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,12),(3,13)],[8,9,10,15,16,17],
    [(0,72160052844582)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,12),(3,15)],[8,9,10,13,16,17],
    [(0,71885430790182)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,12),(3,16)],[8,9,10,13,15,17],
    [(138031,1137588766393444),(138033,1313264786097220),(271,326080431163025),(273,326083652388497)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,12),(3,17)],[8,9,10,13,15,16],
    [(269,325563223148177),(271,325838247855761),(272,326099972425361)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,15),(3,12)],[8,9,10,13,16,17],
    [(0,71624561858598)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,15),(3,13)],[8,9,10,12,16,17],
    [(268,326092271683217),(139564,1225274856457249),(139569,1313513814508612),(273,325834623977105)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,15),(3,16)],[8,9,10,12,13,17],
    [(0,72175064258598)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,15),(3,17)],[8,9,10,12,13,16],
    [(0,71916560914470)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,16),(3,12)],[8,9,10,13,15,17],
    [(269,326078518560401),(271,325803896506001),(140077,1312993385268292),(140079,1313268409975876)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,6),(2,16),(3,15)],[8,9,10,12,13,17],
    [(0,72161965447206)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,12),(3,13)],[6,9,10,15,16,17],
    [(0,72022613922342)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,12),(3,15)],[6,9,10,13,16,17],
    [(0,71747991867942)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part1.Slice5
end

section
namespace H1Prefix.FourSevenSeven.Part1.Slice6
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,12),(3,16)],[6,9,10,13,15,17],
    [(105263,1832203546936345),(105265,1132094429468824),(207,326149150624145),(209,326152371849617)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,12),(3,17)],[6,9,10,13,15,16],
    [(205,325631942609297),(207,325906967316881),(208,326168691886481)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,15),(3,12)],[6,9,10,13,16,17],
    [(0,71487122936358)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,15),(3,13)],[6,9,10,12,16,17],
    [(204,326160991144337),(106796,1831942678004761),(106801,1832234677060633),(209,325903343438225)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,15),(3,16)],[6,9,10,12,13,17],
    [(0,72037625336358)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,15),(3,17)],[6,9,10,12,13,16],
    [(0,71779121992230)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,16),(3,12)],[6,9,10,13,15,17],
    [(205,326147238021521),(207,325872615967121),(107309,1220071662950536),(107311,1832480081593369)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,8),(2,16),(3,15)],[6,9,10,12,13,17],
    [(0,72024526524966)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,12),(3,13)],[6,8,10,15,16,17],
    [(106256,375352368187528),(106257,375385008261256),(106767,728033003717704),(106769,375646732830856),(209,115625222543492)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,12),(3,15)],[6,8,10,13,16,17],
    [(105232,375352368187528),(105233,375385008261256),(208,116142430558340),(209,115900247251076)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,12),(3,16)],[6,8,10,13,15,17],
    [(105231,728033003717704),(105233,375646732830856),(207,116155529369732),(209,116161971820676)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,12),(3,17)],[6,8,10,13,15,16],
    [(205,115896623372420),(207,115897026025604),(208,116145651783812)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,15),(3,12)],[6,8,10,13,16,17],
    [(205,116154271078532),(106765,375640089053320),(106769,728328223999048),(107277,1219809938380936),(107280,728570407306312)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part1.Slice6
end

section

namespace H1Prefix.FourSevenSeven.Part1
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
def entries : List Entry := Slice0.entries ++ Slice1.entries ++ Slice2.entries ++ Slice3.entries ++ Slice4.entries ++ Slice5.entries ++ Slice6.entries
set_option maxRecDepth 100000 in
theorem checked : entries.all check = true := by
  simp [entries,List.all_append,Slice0.checked,Slice1.checked,Slice2.checked,Slice3.checked,Slice4.checked,Slice5.checked,Slice6.checked]
theorem certified (e : Entry) (he : e ∈ entries) {m}
    (hm : Suffix allowed e.free m) : Colourable e m :=
  outcome e (List.all_eq_true.mp checked e he) hm
end H1Prefix.FourSevenSeven.Part1
end

section
namespace H1Prefix.FourSevenSeven.Part2.Slice0
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,15),(3,13)],[6,8,10,12,16,17],
    [(204,116140517955716),(106764,728293872649288),(106769,728328223999048),(209,115625222543492)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,15),(3,16)],[6,8,10,12,13,17],
    [(104717,375640089053320),(104721,728328223999048),(105228,728293872649288),(105233,728328223999048),(209,116161971820676)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,15),(3,17)],[6,8,10,12,13,16],
    [(104717,463599945533458),(104720,728570407306312),(205,115896623372420),(208,116145651783812)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,16),(3,12)],[6,8,10,13,15,17],
    [(205,116154271078532),(207,115605026969732),(107277,1220071662950536),(107279,728583506117704)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,9),(2,16),(3,15)],[6,8,10,12,13,17],
    [(204,115865895901316),(105228,1220065019173000),(105233,728589948568648),(209,115900247251076)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,12),(3,13)],[6,8,9,15,16,17],
    [(207,165014331794504),(106767,1832134828655641),(106769,1479470513162278),(209,115625222543492)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,12),(3,15)],[6,8,9,13,16,17],
    [(205,165563575903304),(208,116142430558340),(209,115900247251076)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,12),(3,16)],[6,8,9,13,15,17],
    [(205,165563575903304),(207,116155529369732),(209,116161971820676)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,12),(3,17)],[6,8,9,13,15,16],
    [(205,115896623372420),(207,115897026025604),(208,116145651783812)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,15),(3,12)],[6,8,9,13,16,17],
    [(205,116154271078532),(208,165551735383112),(209,165309552075848)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,15),(3,13)],[6,8,9,12,16,17],
    [(204,116140517955716),(208,165551735383112),(209,115625222543492)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,15),(3,16)],[6,8,9,12,13,17],
    [(204,165275200726088),(105228,1831873959724057),(105233,1832165958779929),(209,116161971820676)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,15),(3,17)],[6,8,9,12,13,16],
    [(204,165275200726088),(205,115896623372420),(208,116145651783812)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,16),(3,12)],[6,8,9,13,15,17],
    [(205,116154271078532),(207,115605026969732),(209,165571276645448)]⟩,
  ⟨[(4,7),(11,14),(0,5),(1,10),(2,16),(3,15)],[6,8,9,12,13,17],
    [(204,115865895901316),(105228,1479193324193830),(105233,1832414584538137),(209,115900247251076)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,12),(3,13)],[6,9,10,15,16,17],
    [(0,22558343795298)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part2.Slice0
end

section
namespace H1Prefix.FourSevenSeven.Part2.Slice1
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,12),(3,15)],[6,9,10,13,16,17],
    [(0,22009099686498)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,12),(3,16)],[6,9,10,13,15,17],
    [(205,425103284521241),(207,424828662466841),(107309,1220071662950536),(107311,1733524035093649)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,12),(3,17)],[6,9,10,13,15,16],
    [(205,425103284521241),(207,424828662466841),(106797,1733006827078801),(106799,1733281851786385)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,15),(3,12)],[6,9,10,13,16,17],
    [(0,22269968618082)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,15),(3,13)],[6,9,10,12,16,17],
    [(204,424567793535257),(208,425118295935257),(209,424859792591129)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,15),(3,16)],[6,9,10,12,13,17],
    [(0,22546503275106)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,15),(3,17)],[6,9,10,12,13,16],
    [(0,22304319967842)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,16),(3,12)],[6,9,10,13,15,17],
    [(105263,1733247500436625),(105265,1132094429468824),(207,425105197123865),(209,425108418349337)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,5),(2,16),(3,15)],[6,9,10,12,13,17],
    [(0,22559602086498)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,12),(3,13)],[5,9,10,15,16,17],
    [(175,165083049380168),(90415,1430071740090466),(90417,1733278227907729),(177,115556502242948)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,12),(3,15)],[5,9,10,13,16,17],
    [(173,165632293488968),(176,116073710257796),(177,115831526950532)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,12),(3,16)],[5,9,10,13,15,17],
    [(173,165632293488968),(175,165083049380168),(177,116093251520132)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,12),(3,17)],[5,9,10,13,15,16],
    [(173,165632293488968),(175,165083049380168),(176,116076931483268)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,15),(3,12)],[5,9,10,13,16,17],
    [(173,116085550777988),(176,165620452968776),(177,165378269661512)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,15),(3,13)],[5,9,10,12,16,17],
    [(172,165343918311752),(176,165620452968776),(177,165378269661512)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,15),(3,16)],[5,9,10,12,13,17],
    [(172,165343918311752),(88876,1429784019224674),(88881,1733527256319121),(177,165378269661512)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,15),(3,17)],[5,9,10,12,13,16],
    [(172,165343918311752),(173,115827903071876),(176,165620452968776)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,16),(3,12)],[5,9,10,13,15,17],
    [(173,116085550777988),(175,165633551780168),(177,165639994231112)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,6),(2,16),(3,15)],[5,9,10,12,13,17],
    [(172,115797175600772),(88876,1732986631505041),(88881,1733278630560913),(177,165639994231112)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,12),(3,13)],[5,6,10,15,16,17],
    [(0,22695782794338)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,12),(3,15)],[5,6,10,13,16,17],
    [(0,22146538685538)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part2.Slice1
end

section
namespace H1Prefix.FourSevenSeven.Part2.Slice2
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,12),(3,16)],[5,6,10,13,15,17],
    [(88783,1429784019224674),(88785,1429787240450146),(175,326011712541329),(177,326014933766801)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,12),(3,17)],[5,6,10,13,15,16],
    [(173,325494504526481),(175,325769529234065),(176,326031253803665)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,15),(3,12)],[5,6,10,13,16,17],
    [(0,22407407617122)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,15),(3,13)],[5,6,10,12,16,17],
    [(172,326023553061521),(90316,1430071740090466),(90321,1429814092384354),(177,325765905355409)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,15),(3,16)],[5,6,10,12,13,17],
    [(0,22683942274146)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,15),(3,17)],[5,6,10,12,13,16],
    [(0,22441758966882)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,16),(3,12)],[5,6,10,13,15,17],
    [(173,326009799938705),(175,325735177884305),(90829,1430061208193122),(90831,1429786586138722)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part2.Slice2
end

section

namespace H1Prefix.FourSevenSeven.Part2
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
def entries : List Entry := Slice0.entries ++ Slice1.entries ++ Slice2.entries
set_option maxRecDepth 100000 in
theorem checked : entries.all check = true := by
  simp [entries,List.all_append,Slice0.checked,Slice1.checked,Slice2.checked]
theorem certified (e : Entry) (he : e ∈ entries) {m}
    (hm : Suffix allowed e.free m) : Colourable e m :=
  outcome e (List.all_eq_true.mp checked e he) hm
end H1Prefix.FourSevenSeven.Part2
end

section
namespace H1Prefix.FourSevenSeven.Part3.Slice0
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,8),(1,9),(2,16),(3,15)],[5,6,10,12,13,17],
    [(0,22697041085538)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,12),(3,13)],[5,6,9,15,16,17],
    [(0,72091334640678)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,12),(3,15)],[5,6,9,13,16,17],
    [(0,71816712586278)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,12),(3,16)],[5,6,9,13,15,17],
    [(88783,1137588765477220),(88785,1313264785180996),(175,326011712541329),(177,326014933766801)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,12),(3,17)],[5,6,9,13,15,16],
    [(173,325494504526481),(175,325769529234065),(176,326031253803665)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,15),(3,12)],[5,6,9,13,16,17],
    [(0,71555843654694)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,15),(3,13)],[5,6,9,12,16,17],
    [(172,326023553061521),(90316,1225274855541025),(90321,1313513813592388),(177,325765905355409)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,15),(3,16)],[5,6,9,12,13,17],
    [(0,72106346054694)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,15),(3,17)],[5,6,9,12,13,16],
    [(0,71847842710566)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,16),(3,12)],[5,6,9,13,15,17],
    [(173,326009799938705),(175,325735177884305),(90829,1312993384352068),(90831,1313268409059652)]⟩,
  ⟨[(4,7),(11,14),(0,8),(1,10),(2,16),(3,15)],[5,6,9,12,13,17],
    [(0,72093247243302)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,12),(3,13)],[6,8,10,15,16,17],
    [(207,165083050219592),(106767,375640290379912),(106769,678575176041604),(107279,375381787035784),(107280,375355589413000)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,12),(3,15)],[6,8,10,13,16,17],
    [(205,165632294328392),(106765,375640089053320),(106769,678850200749188),(107277,1219809938380936),(107280,679092384056452)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,12),(3,16)],[6,8,10,13,15,17],
    [(205,165632294328392),(207,165083050219592),(107277,1220071662950536),(107279,679105482867844)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,12),(3,17)],[6,8,10,13,15,16],
    [(205,165632294328392),(207,165083050219592),(106765,678846576870532),(106767,678846979523716)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,15),(3,12)],[6,8,10,13,16,17],
    [(105232,375352368187528),(105233,375385008261256),(208,165620453808200),(209,165378270500936)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,15),(3,13)],[6,8,10,12,16,17],
    [(204,165343919151176),(208,165620453808200),(209,165378270500936)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,15),(3,16)],[6,8,10,12,13,17],
    [(204,165343919151176),(105228,1220065019173000),(105233,679111925318788),(209,165378270500936)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,15),(3,17)],[6,8,10,12,13,16],
    [(204,165343919151176),(105228,463586192410642),(105232,679095605281924),(208,165620453808200)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part3.Slice0
end

section
namespace H1Prefix.FourSevenSeven.Part3.Slice1
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,16),(3,12)],[6,8,10,13,15,17],
    [(105231,678554980467844),(105233,375646732830856),(207,165633552619592),(209,165639995070536)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,5),(2,16),(3,15)],[6,8,10,12,13,17],
    [(104717,375640089053320),(104721,678850200749188),(105228,678815849399428),(105233,678850200749188),(209,165639995070536)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,12),(3,13)],[5,6,10,15,16,17],
    [(0,72160052921382)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,12),(3,15)],[5,6,10,13,16,17],
    [(0,71885430866982)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,12),(3,16)],[5,6,10,13,15,17],
    [(173,424965846438425),(175,424691224384025),(90829,1479539231442982),(90831,1479264609388582)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,12),(3,17)],[5,6,10,13,15,16],
    [(173,424965846438425),(175,424691224384025),(90317,1479539231442982),(90319,1479264609388582)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,15),(3,12)],[5,6,10,13,16,17],
    [(0,71624561935398)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,15),(3,13)],[5,6,10,12,16,17],
    [(172,424430355452441),(176,424980857852441),(177,424722354508313)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,15),(3,16)],[5,6,10,12,13,17],
    [(0,72175064335398)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,15),(3,17)],[5,6,10,12,13,16],
    [(0,71916560991270)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,16),(3,12)],[5,6,10,13,15,17],
    [(88783,1479262042474534),(88785,1479265263700006),(175,424967759041049),(177,424970980266521)]⟩,
  ⟨[(4,7),(11,14),(0,9),(1,8),(2,16),(3,15)],[5,6,10,12,13,17],
    [(0,72161965524006)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,12),(3,13)],[8,9,10,15,16,17],
    [(0,19397247834264)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,12),(3,15)],[8,9,10,13,16,17],
    [(0,18848003725464)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,12),(3,16)],[8,9,10,13,15,17],
    [(269,431631634826822),(271,326080431163025),(273,326083652388497)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,12),(3,17)],[8,9,10,13,15,16],
    [(269,325563223148177),(271,325838247855761),(272,326099972425361)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,15),(3,12)],[8,9,10,13,16,17],
    [(0,19108872657048)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,15),(3,13)],[8,9,10,12,16,17],
    [(268,326092271683217),(272,431646646240838),(273,325834623977105)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,15),(3,16)],[8,9,10,12,13,17],
    [(0,19385407314072)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,15),(3,17)],[8,9,10,12,13,16],
    [(0,19143224006808)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,16),(3,12)],[8,9,10,13,15,17],
    [(269,326078518560401),(271,325803896506001),(273,431636768654918)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,6),(1,16),(3,15)],[8,9,10,12,13,17],
    [(0,19398506125464)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,12),(3,13)],[6,9,10,15,16,17],
    [(0,19259808912024)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,12),(3,15)],[6,9,10,13,16,17],
    [(0,18710564803224)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,12),(3,16)],[6,9,10,13,15,17],
    [(205,431700354287942),(207,326149150624145),(209,326152371849617)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part3.Slice1
end

section

namespace H1Prefix.FourSevenSeven.Part3
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
def entries : List Entry := Slice0.entries ++ Slice1.entries
set_option maxRecDepth 100000 in
theorem checked : entries.all check = true := by
  simp [entries,List.all_append,Slice0.checked,Slice1.checked]
theorem certified (e : Entry) (he : e ∈ entries) {m}
    (hm : Suffix allowed e.free m) : Colourable e m :=
  outcome e (List.all_eq_true.mp checked e he) hm
end H1Prefix.FourSevenSeven.Part3
end

section
namespace H1Prefix.FourSevenSeven.Part4.Slice0
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,12),(3,17)],[6,9,10,13,15,16],
    [(205,325631942609297),(207,325906967316881),(208,326168691886481)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,15),(3,12)],[6,9,10,13,16,17],
    [(0,18971433734808)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,15),(3,13)],[6,9,10,12,16,17],
    [(204,326160991144337),(208,431715365701958),(209,325903343438225)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,15),(3,16)],[6,9,10,12,13,17],
    [(0,19247968391832)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,15),(3,17)],[6,9,10,12,13,16],
    [(0,19005785084568)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,16),(3,12)],[6,9,10,13,15,17],
    [(205,326147238021521),(207,325872615967121),(209,431705488116038)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,8),(1,16),(3,15)],[6,9,10,12,13,17],
    [(0,19261067203224)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,12),(3,13)],[6,8,10,15,16,17],
    [(207,168381585102866),(106767,728033003717704),(106769,675276641158177),(209,115625222543492)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,12),(3,15)],[6,8,10,13,16,17],
    [(205,168930829211666),(208,116142430558340),(209,115900247251076)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,12),(3,16)],[6,8,10,13,15,17],
    [(205,168930829211666),(207,116155529369732),(209,116161971820676)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,12),(3,17)],[6,8,10,13,15,16],
    [(205,115896623372420),(207,115897026025604),(208,116145651783812)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,15),(3,12)],[6,8,10,13,16,17],
    [(205,116154271078532),(208,168918988691474),(209,168676805384210)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,15),(3,13)],[6,8,10,12,16,17],
    [(204,116140517955716),(208,168918988691474),(209,115625222543492)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,15),(3,16)],[6,8,10,12,13,17],
    [(204,168642454034450),(105228,728293872649288),(105233,728328223999048),(209,116161971820676)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,15),(3,17)],[6,8,10,12,13,16],
    [(204,168642454034450),(205,115896623372420),(208,116145651783812)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,16),(3,12)],[6,8,10,13,15,17],
    [(205,116154271078532),(207,115605026969732),(209,168938529953810)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,9),(1,16),(3,15)],[6,8,10,12,13,17],
    [(204,115865895901316),(105228,675517314516001),(105233,728589948568648),(209,115900247251076)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,12),(3,13)],[6,8,9,15,16,17],
    [(207,168381585102866),(106767,1426704486926488),(106769,1726612439860324),(209,115625222543492)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,12),(3,15)],[6,8,9,13,16,17],
    [(205,168930829211666),(208,116142430558340),(209,115900247251076)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part4.Slice0
end

section
namespace H1Prefix.FourSevenSeven.Part4.Slice1
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,12),(3,16)],[6,8,9,13,15,17],
    [(205,168930829211666),(207,116155529369732),(209,116161971820676)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,12),(3,17)],[6,8,9,13,15,16],
    [(205,115896623372420),(207,115897026025604),(208,116145651783812)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,15),(3,12)],[6,8,9,13,16,17],
    [(205,116154271078532),(208,168918988691474),(209,168676805384210)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,15),(3,13)],[6,8,9,12,16,17],
    [(204,116140517955716),(208,168918988691474),(209,115625222543492)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,15),(3,16)],[6,8,9,12,13,17],
    [(204,168642454034450),(105228,1479481246386214),(105233,1726861468271716),(209,116161971820676)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,15),(3,17)],[6,8,9,12,13,16],
    [(204,168642454034450),(205,115896623372420),(208,116145651783812)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,16),(3,12)],[6,8,9,13,15,17],
    [(205,116154271078532),(207,115605026969732),(209,168938529953810)]⟩,
  ⟨[(4,7),(11,14),(0,5),(2,10),(1,16),(3,15)],[6,8,9,12,13,17],
    [(204,115865895901316),(105228,1726320843457636),(105233,1726612842513508),(209,115900247251076)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,12),(3,13)],[6,9,10,15,16,17],
    [(0,75321148805769)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,12),(3,15)],[6,9,10,13,16,17],
    [(0,75046526751369)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,12),(3,16)],[6,9,10,13,15,17],
    [(205,425103284521241),(207,319552080857444),(209,319555302082916)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,12),(3,17)],[6,9,10,13,15,16],
    [(205,319034872842596),(207,319309897550180),(208,319571622119780)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,15),(3,12)],[6,9,10,13,16,17],
    [(0,74785657819785)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,15),(3,13)],[6,9,10,12,16,17],
    [(204,319563921377636),(208,425118295935257),(209,319306273671524)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,15),(3,16)],[6,9,10,12,13,17],
    [(0,75336160219785)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,15),(3,17)],[6,9,10,12,13,16],
    [(0,75077656875657)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,16),(3,12)],[6,9,10,13,15,17],
    [(205,319550168254820),(207,319275546200420),(209,425108418349337)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,5),(1,16),(3,15)],[6,9,10,12,13,17],
    [(0,75323061408393)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,12),(3,13)],[5,9,10,15,16,17],
    [(175,165083049380168),(90415,1838800616703046),(90417,1733278227907729),(177,112326686820641)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,12),(3,15)],[5,9,10,13,16,17],
    [(173,165632293488968),(176,112843894835489),(177,112601711528225)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,12),(3,16)],[5,9,10,13,15,17],
    [(173,165632293488968),(175,165083049380168),(177,112863436097825)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part4.Slice1
end

section
namespace H1Prefix.FourSevenSeven.Part4.Slice2
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,12),(3,17)],[5,9,10,13,15,16],
    [(173,165632293488968),(175,165083049380168),(176,112847116060961)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,15),(3,12)],[5,9,10,13,16,17],
    [(173,112855735355681),(176,165620452968776),(177,165378269661512)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,15),(3,13)],[5,9,10,12,16,17],
    [(172,165343918311752),(176,165620452968776),(177,165378269661512)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,15),(3,16)],[5,9,10,12,13,17],
    [(172,165343918311752),(88876,1838539747771462),(88881,1733527256319121),(177,165378269661512)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part4.Slice2
end

section

namespace H1Prefix.FourSevenSeven.Part4
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
def entries : List Entry := Slice0.entries ++ Slice1.entries ++ Slice2.entries
set_option maxRecDepth 100000 in
theorem checked : entries.all check = true := by
  simp [entries,List.all_append,Slice0.checked,Slice1.checked,Slice2.checked]
theorem certified (e : Entry) (he : e ∈ entries) {m}
    (hm : Suffix allowed e.free m) : Colourable e m :=
  outcome e (List.all_eq_true.mp checked e he) hm
end H1Prefix.FourSevenSeven.Part4
end

section
namespace H1Prefix.FourSevenSeven.Part5.Slice0
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,15),(3,17)],[5,9,10,12,13,16],
    [(172,165343918311752),(173,112598087649569),(176,165620452968776)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,16),(3,12)],[5,9,10,13,15,17],
    [(173,112855735355681),(175,165633551780168),(177,165639994231112)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,6),(1,16),(3,15)],[5,9,10,12,13,17],
    [(172,112567360178465),(88876,1732986631505041),(88881,1733278630560913),(177,165639994231112)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,12),(3,13)],[5,6,10,15,16,17],
    [(0,75458587804809)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,12),(3,15)],[5,6,10,13,16,17],
    [(0,75183965750409)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,12),(3,16)],[5,6,10,13,15,17],
    [(173,431562916205126),(175,326011712541329),(177,326014933766801)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,12),(3,17)],[5,6,10,13,15,16],
    [(173,325494504526481),(175,325769529234065),(176,326031253803665)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,15),(3,12)],[5,6,10,13,16,17],
    [(0,74923096818825)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,15),(3,13)],[5,6,10,12,16,17],
    [(172,326023553061521),(176,431577927619142),(177,325765905355409)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,15),(3,16)],[5,6,10,12,13,17],
    [(0,75473599218825)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,15),(3,17)],[5,6,10,12,13,16],
    [(0,75215095874697)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,16),(3,12)],[5,6,10,13,15,17],
    [(173,326009799938705),(175,325735177884305),(177,431568050033222)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,9),(1,16),(3,15)],[5,6,10,12,13,17],
    [(0,75460500407433)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,12),(3,13)],[5,6,9,15,16,17],
    [(0,19328529630360)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,12),(3,15)],[5,6,9,13,16,17],
    [(0,18779285521560)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,12),(3,16)],[5,6,9,13,15,17],
    [(173,431562916205126),(175,326011712541329),(177,326014933766801)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,12),(3,17)],[5,6,9,13,15,16],
    [(173,325494504526481),(175,325769529234065),(176,326031253803665)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,15),(3,12)],[5,6,9,13,16,17],
    [(0,19040154453144)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,15),(3,13)],[5,6,9,12,16,17],
    [(172,326023553061521),(176,431577927619142),(177,325765905355409)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,15),(3,16)],[5,6,9,12,13,17],
    [(0,19316689110168)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,15),(3,17)],[5,6,9,12,13,16],
    [(0,19074505802904)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,16),(3,12)],[5,6,9,13,15,17],
    [(173,326009799938705),(175,325735177884305),(177,431568050033222)]⟩,
  ⟨[(4,7),(11,14),(0,8),(2,10),(1,16),(3,15)],[5,6,9,12,13,17],
    [(0,19329787921560)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,12),(3,13)],[6,8,10,15,16,17],
    [(207,165083050219592),(106767,731331538600978),(106769,678575176041604),(209,112326687660065)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,12),(3,15)],[6,8,10,13,16,17],
    [(205,165632294328392),(208,112843895674913),(209,112601712367649)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part5.Slice0
end

section
namespace H1Prefix.FourSevenSeven.Part5.Slice1
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,12),(3,16)],[6,8,10,13,15,17],
    [(205,165632294328392),(207,165083050219592),(209,112863436937249)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,12),(3,17)],[6,8,10,13,15,16],
    [(205,165632294328392),(207,165083050219592),(208,112847116900385)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,15),(3,12)],[6,8,10,13,16,17],
    [(205,112855736195105),(208,165620453808200),(209,165378270500936)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,15),(3,13)],[6,8,10,12,16,17],
    [(204,165343919151176),(208,165620453808200),(209,165378270500936)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,15),(3,16)],[6,8,10,12,13,17],
    [(204,165343919151176),(105228,731592407532562),(105233,679111925318788),(209,165378270500936)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,15),(3,17)],[6,8,10,12,13,16],
    [(204,165343919151176),(205,112598088488993),(208,165620453808200)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,16),(3,12)],[6,8,10,13,15,17],
    [(205,112855736195105),(207,165633552619592),(209,165639995070536)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,5),(1,16),(3,15)],[6,8,10,12,13,17],
    [(204,112567361017889),(105228,678815849399428),(105233,678850200749188),(209,165639995070536)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,12),(3,13)],[5,6,10,15,16,17],
    [(0,19397247911064)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,12),(3,15)],[5,6,10,13,16,17],
    [(0,18848003802264)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,12),(3,16)],[5,6,10,13,15,17],
    [(173,424965846438425),(175,319414642774628),(177,319417864000100)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,12),(3,17)],[5,6,10,13,15,16],
    [(173,318897434759780),(175,319172459467364),(176,319434184036964)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,15),(3,12)],[5,6,10,13,16,17],
    [(0,19108872733848)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,15),(3,13)],[5,6,10,12,16,17],
    [(172,319426483294820),(176,424980857852441),(177,319168835588708)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,15),(3,16)],[5,6,10,12,13,17],
    [(0,19385407390872)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,15),(3,17)],[5,6,10,12,13,16],
    [(0,19143224083608)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,16),(3,12)],[5,6,10,13,15,17],
    [(173,319412730172004),(175,319138108117604),(177,424970980266521)]⟩,
  ⟨[(4,7),(11,14),(0,9),(2,8),(1,16),(3,15)],[5,6,10,12,13,17],
    [(0,19398506202264)]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : entries.all check = true := by decide +kernel
end H1Prefix.FourSevenSeven.Part5.Slice1
end

section

namespace H1Prefix.FourSevenSeven.Part5
open H1Prefix.Seals
open H1Prefix.FourSevenSeven
def entries : List Entry := Slice0.entries ++ Slice1.entries
set_option maxRecDepth 100000 in
theorem checked : entries.all check = true := by
  simp [entries,List.all_append,Slice0.checked,Slice1.checked]
theorem certified (e : Entry) (he : e ∈ entries) {m}
    (hm : Suffix allowed e.free m) : Colourable e m :=
  outcome e (List.all_eq_true.mp checked e he) hm
end H1Prefix.FourSevenSeven.Part5
end

section
namespace H1Prefix.FourSevenSeven
open H1Prefix.Seals

def allEntries : List Entry := Part0.entries ++ Part1.entries ++ Part2.entries ++ Part3.entries ++ Part4.entries ++ Part5.entries

-- The 4-ring's two endpoints heading to the first 7-ring are 0 and d.
def complementPair (d : Nat) : Nat × Nat :=
  if d = 1 then (2,3) else (1,3)

def noChordRoots : List (List (Edge Nat)) :=
  ([1,2] : List Nat).flatMap fun d =>
  ([1,2,3] : List Nat).flatMap fun a =>
  ([1,2,3] : List Nat).map fun b =>
  let (i,j) := complementPair d
  [(0,4),(d,4+a),(i,11),(j,11+b)]

def oneChordRoots : List (List (Edge Nat)) :=
  ([1,4,5] : List Nat).flatMap fun a =>
  ([1,2,3] : List Nat).flatMap fun b =>
  (([1,2,3,4,5,6] : List Nat).filter fun c => c != b).map fun c =>
  [(4,7),(0,4+a),(1,11),(2,11+b),(3,11+c)]

def chordReflect (u : Nat) : Nat := (10-u)%7

def orderedPorts : List (Nat × Nat) :=
  let free := ([1,2,4,5,6] : List Nat)
  free.flatMap fun a => free.filterMap fun b =>
    if a ≠ b ∧ 7*a+b < 7*(chordReflect a)+(chordReflect b)
    then some (a,b) else none

def twoChordRoots : List (List (Edge Nat)) :=
  ([1,2] : List Nat).flatMap fun d =>
  orderedPorts.flatMap fun (a,b) =>
  orderedPorts.map fun (c,e) =>
  let (i,j) := complementPair d
  [(4,7),(11,14),(0,4+a),(d,4+b),(i,11+c),(j,11+e)]

def canonicalRoots : List (List (Edge Nat)) :=
  noChordRoots ++ oneChordRoots ++ twoChordRoots

def freeFromFixed (fixed : List (Edge Nat)) : List Nat :=
  verts.filter fun v => !(fixed.any fun p => v == p.1 || v == p.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_shapes :
    (canonicalRoots.map fun s => (s,freeFromFixed s)) =
      (allEntries.map fun e => (e.fixed,e.free)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem all_checked : allEntries.all check = true := by
  simp [allEntries,List.all_append,Part0.checked,Part1.checked,Part2.checked,Part3.checked,Part4.checked,Part5.checked]

theorem canonicalRoot_colourable {fixed : List (Edge Nat)} (h : fixed ∈ canonicalRoots)
    {m : List (Edge Nat)} (hm : Suffix allowed (freeFromFixed fixed) m) :
    ∃ col, colorProperty verts ((rings ++ fixed) ++ m) col := by
  have hr : (fixed,freeFromFixed fixed) ∈ (allEntries.map fun e => (e.fixed,e.free)) := by
    rw [← root_shapes]
    exact List.mem_map.mpr ⟨fixed,h,rfl⟩
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
  have hf : e.fixed = fixed := congrArg Prod.fst heq
  have hfree : e.free = freeFromFixed fixed := congrArg Prod.snd heq
  have hm' : Suffix allowed e.free m := hfree.symm ▸ hm
  have hh := outcome e (List.all_eq_true.mp all_checked e he) hm'
  simpa only [Colourable,hf] using hh

end H1Prefix.FourSevenSeven
end

section
open H1Prefix.Seals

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



namespace H1Prefix.FourSevenSeven

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def ringVerts (tag : V → Fin 3) (i : Fin 3) : Finset V :=
  univ.filter fun v => tag v = i

def pairedVerts (tag : V → Fin 3) (mate : V → V) (i j : Fin 3) : Finset V :=
  (ringVerts tag i).filter fun v => tag (mate v) = j

def outPorts (tag : V → Fin 3) (mate : V → V) (i : Fin 3) : Finset V :=
  (ringVerts tag i).filter fun v => tag (mate v) ≠ i

def nPair (tag : V → Fin 3) (mate : V → V) (i j : Fin 3) : Nat :=
  (pairedVerts tag mate i j).card

def nOut (tag : V → Fin 3) (mate : V → V) (i : Fin 3) : Nat :=
  (outPorts tag mate i).card

theorem nPair_symm (tag : V → Fin 3) (mate : V → V)
    (hm : Function.Involutive mate) (i j : Fin 3) :
    nPair tag mate i j = nPair tag mate j i := by
  apply Finset.card_bij (fun v _ => mate v)
  · intro v h
    simp [pairedVerts, ringVerts] at h ⊢
    exact ⟨h.2, (congrArg tag (hm v)).trans h.1⟩
  · intro v hv u hu h
    exact hm.injective h
  · intro v h
    refine ⟨mate v, ?_, hm v⟩
    simp [pairedVerts, ringVerts] at h ⊢
    exact ⟨h.2, (congrArg tag (hm v)).trans h.1⟩

theorem nPair_row (tag : V → Fin 3) (mate : V → V) (i : Fin 3) :
    nPair tag mate i 0 + nPair tag mate i 1 + nPair tag mate i 2 =
      (ringVerts tag i).card := by
  let A := pairedVerts tag mate i 0
  let B := pairedVerts tag mate i 1
  let C := pairedVerts tag mate i 2
  have hadd1 : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    simp [A, B, pairedVerts, ringVerts] at hva hvb
    have hne : (0 : Fin 3) ≠ 1 := by decide
    exact hne (hva.2.symm.trans hvb.2)
  have hadd2 : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro v hvab hvc
    simp [A, B, C, pairedVerts, ringVerts] at hvab hvc
    rcases hvab with ha | hb
    · exact (show (0 : Fin 3) ≠ 2 by decide) (ha.2.symm.trans hvc.2)
    · exact (show (1 : Fin 3) ≠ 2 by decide) (hb.2.symm.trans hvc.2)
  have heq : (A ∪ B) ∪ C = ringVerts tag i := by
    ext v
    have hn : tag (mate v) = 0 ∨ tag (mate v) = 1 ∨ tag (mate v) = 2 := by
      generalize tag (mate v) = k
      fin_cases k <;> decide
    simp only [A, B, C, pairedVerts, ringVerts, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  change A.card + B.card + C.card = _
  rw [← Finset.card_union_of_disjoint hadd1, ← Finset.card_union_of_disjoint hadd2, heq]

theorem nPair_diag_add_out (tag : V → Fin 3) (mate : V → V) (i : Fin 3) :
    nPair tag mate i i + nOut tag mate i = (ringVerts tag i).card :=
  Finset.card_filter_add_card_filter_not (s := ringVerts tag i) (fun v => tag (mate v) = i)

theorem nPair_diag_even (tag : V → Fin 3) (mate : V → V)
    (hm : Function.Involutive mate) (hn : ∀ v, mate v ≠ v) (i : Fin 3) :
    ∃ k : Nat, nPair tag mate i i = k + k := by
  let key := Fintype.equivFin V
  let S := pairedVerts tag mate i i
  let L := S.filter fun v => key v < key (mate v)
  let R := S.filter fun v => ¬ key v < key (mate v)
  have hIn (v : V) (hv : v ∈ S) : mate v ∈ S := by
    simp [S, pairedVerts, ringVerts] at hv ⊢
    exact ⟨hv.2, (congrArg tag (hm v)).trans hv.1⟩
  have hne (v : V) : key (mate v) ≠ key v := fun h => hn v (key.injective h)
  have hLR : L.card = R.card := by
    apply Finset.card_bij (fun v _ => mate v)
    · intro v h
      obtain ⟨hS, hlt⟩ := Finset.mem_filter.mp h
      apply Finset.mem_filter.mpr
      exact ⟨hIn v hS, by rw [hm v]; exact not_lt.mpr hlt.le⟩
    · intro v hv u hu h
      exact hm.injective h
    · intro v h
      obtain ⟨hS, hlt⟩ := Finset.mem_filter.mp h
      refine ⟨mate v, Finset.mem_filter.mpr ⟨hIn v hS, ?_⟩, hm v⟩
      rw [hm v]
      exact lt_of_le_of_ne (le_of_not_gt hlt) (hne v)
  have hcard : L.card + R.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun v => key v < key (mate v))
  refine ⟨L.card, ?_⟩
  change S.card = L.card + L.card
  omega

/-- Exact port/chord counts for a partition into rings of lengths 4,7,7.
The lower bounds on outside ports are the (separate) cyclic-cut hypothesis. -/
theorem counts_477 (tag : V → Fin 3) (mate : V → V)
    (hm : Function.Involutive mate) (hn : ∀ v, mate v ≠ v)
    (h0 : (ringVerts tag 0).card = 4) (h1 : (ringVerts tag 1).card = 7)
    (h2 : (ringVerts tag 2).card = 7)
    (ho : ∀ i, 4 ≤ nOut tag mate i) :
    nPair tag mate 0 0 = 0 ∧
      ∃ a b : Nat, a ≤ 1 ∧ b ≤ 1 ∧
        nPair tag mate 1 1 = 2*a ∧ nPair tag mate 2 2 = 2*b ∧
        nPair tag mate 0 1 + a = 2+b ∧
        nPair tag mate 0 2 + b = 2+a ∧
        nPair tag mate 1 2 + a + b = 5 := by
  have hd0 := nPair_diag_add_out tag mate 0
  have hd1 := nPair_diag_add_out tag mate 1
  have hd2 := nPair_diag_add_out tag mate 2
  have ho0 := ho 0
  have ho1 := ho 1
  have ho2 := ho 2
  have hz : nPair tag mate 0 0 = 0 := by omega
  obtain ⟨a, ha⟩ := nPair_diag_even tag mate hm hn 1
  obtain ⟨b, hb⟩ := nPair_diag_even tag mate hm hn 2
  have hr0 := nPair_row tag mate 0
  have hr1 := nPair_row tag mate 1
  have hr2 := nPair_row tag mate 2
  have hs01 := nPair_symm tag mate hm 0 1
  have hs02 := nPair_symm tag mate hm 0 2
  have hs12 := nPair_symm tag mate hm 1 2
  exact ⟨hz, a,b,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

abbrev Dihedral (n : Nat) := Fin n × Bool

def dihedralAct {n : Nat} (g : Dihedral n) (i : Fin n) : Fin n :=
  if g.2 then g.1 - i else g.1 + i

def dihedralEquiv {n : Nat} [NeZero n] (g : Dihedral n) : Fin n ≃ Fin n where
  toFun := dihedralAct g
  invFun i := if g.2 then g.1 - i else i - g.1
  left_inv i := by
    cases h : g.2 <;> simp [dihedralAct, h]
  right_inv i := by
    cases h : g.2 <;> simp [dihedralAct, h]

def ringAdj {n : Nat} [NeZero n] (i j : Fin n) : Prop := j = i + 1 ∨ i = j + 1

theorem dihedral_ring_four :
    ∀ (g : Dihedral 4) (i j : Fin 4), ringAdj (dihedralAct g i) (dihedralAct g j) ↔ ringAdj i j := by
  unfold ringAdj
  decide +kernel

theorem dihedral_ring_seven :
    ∀ (g : Dihedral 7) (i j : Fin 7), ringAdj (dihedralAct g i) (dihedralAct g j) ↔ ringAdj i j := by
  unfold ringAdj
  decide +kernel

theorem normal_four_single :
    ∀ x : Fin 4, ∃ g : Dihedral 4, dihedralAct g x = 0 := by decide +kernel

theorem normal_four_two_ports :
    ∀ x y : Fin 4, x ≠ y → ∃ g : Dihedral 4,
      dihedralAct g x = 0 ∧ (dihedralAct g y = 1 ∨ dihedralAct g y = 2) := by decide +kernel

theorem normal_seven_two_ports :
    ∀ x y : Fin 7, x ≠ y → ∃ g : Dihedral 7,
      dihedralAct g x = 0 ∧ (dihedralAct g y = 1 ∨ dihedralAct g y = 2 ∨ dihedralAct g y = 3) := by
  decide +kernel

theorem normal_seven_three_ports (x y z : Fin 7) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ g : Dihedral 7, dihedralAct g x = 0 ∧
      (dihedralAct g y = 1 ∨ dihedralAct g y = 2 ∨ dihedralAct g y = 3) ∧
      dihedralAct g z ≠ 0 ∧ dihedralAct g z ≠ dihedralAct g y := by
  obtain ⟨g, h0, h123⟩ := normal_seven_two_ports x y hxy
  have hi : Function.Injective (dihedralAct g) := (dihedralEquiv g).injective
  exact ⟨g, h0, h123, fun hz => hxz (hi (h0.trans hz.symm)), fun hz => hyz (hi hz.symm)⟩

theorem seven_chord_or_triangle :
    ∀ a b : Fin 7, a ≠ b → ¬ (b = a+1 ∨ a = b+1) →
      (∃ k : Fin 7, (k = a+1 ∨ a = k+1) ∧ (k = b+1 ∨ b = k+1)) ∨
      (b = a+3 ∨ a = b+3) := by decide +kernel

theorem normal_seven_chord :
    ∀ a b : Fin 7, (b = a+3 ∨ a = b+3) → ∃ g : Dihedral 7,
      dihedralAct g a = 0 ∧ dihedralAct g b = 3 := by decide +kernel

def chordReflectFin (i : Fin 7) : Fin 7 := dihedralAct (3,true) i

theorem chordReflectFin_chord : chordReflectFin 0 = 3 ∧ chordReflectFin 3 = 0 := by decide +kernel

theorem normal_single_port_at_chord :
    ∀ x : Fin 7, x ≠ 0 → x ≠ 3 →
      (x = 1 ∨ x = 4 ∨ x = 5) ∨ (chordReflectFin x = 1 ∨ chordReflectFin x = 4 ∨ chordReflectFin x = 5) := by
  decide +kernel

theorem normal_two_ports_at_chord :
    ∀ x y : Fin 7, x ≠ y → x ≠ 0 → x ≠ 3 → y ≠ 0 → y ≠ 3 →
      (x < chordReflectFin x ∨ (x = chordReflectFin x ∧ y < chordReflectFin y)) ∨
      (chordReflectFin x < x ∨ (chordReflectFin x = x ∧ chordReflectFin y < y)) := by decide +kernel

end H1Prefix.FourSevenSeven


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

namespace H1Prefix.FourSevenSeven

open SimpleGraph

abbrev Chart477 := Sum (Fin 4) (Sum (Fin 7) (Fin 7))
abbrev L4 (x : Fin 4) : Chart477 := .inl x
abbrev A7 (x : Fin 7) : Chart477 := .inr (.inl x)
abbrev B7 (x : Fin 7) : Chart477 := .inr (.inr x)

def chartNumber : Chart477 ≃ Fin 18 :=
  (Equiv.sumCongr (Equiv.refl (Fin 4)) finSumFinEquiv).trans finSumFinEquiv

@[simp] theorem chartNumber_l (i : Fin 4) : (chartNumber (L4 i)).val = i.val := rfl
@[simp] theorem chartNumber_a (i : Fin 7) : (chartNumber (A7 i)).val = 4 + i.val := rfl
@[simp] theorem chartNumber_b (i : Fin 7) : (chartNumber (B7 i)).val = 11 + i.val := by
  change 4 + (7 + i.val) = 11 + i.val
  omega

def chartTag : Chart477 → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def chartRingAdj : Chart477 → Chart477 → Prop
  | .inl i, .inl j => ringAdj i j
  | .inr (.inl i), .inr (.inl j) => ringAdj i j
  | .inr (.inr i), .inr (.inr j) => ringAdj i j
  | _, _ => False

instance decidableChartRingAdj : DecidableRel chartRingAdj := by
  intro x y
  rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
    unfold chartRingAdj <;> try unfold ringAdj <;> infer_instance

def chartMove (d : Dihedral 4) (a b : Dihedral 7) : Chart477 ≃ Chart477 :=
  Equiv.sumCongr (dihedralEquiv d)
    (Equiv.sumCongr (dihedralEquiv a) (dihedralEquiv b))

theorem chartMove_preserves (d : Dihedral 4) (a b : Dihedral 7) (x y : Chart477) :
    chartRingAdj (chartMove d a b x) (chartMove d a b y) ↔ chartRingAdj x y := by
  rcases x with i | (i | i) <;> rcases y with j | (j | j)
  · exact dihedral_ring_four d i j
  · rfl
  · rfl
  · rfl
  · exact dihedral_ring_seven a i j
  · rfl
  · rfl
  · rfl
  · exact dihedral_ring_seven b i j

theorem chartTag_l : (ringVerts chartTag 0).card = 4 := by decide +kernel
theorem chartTag_a : (ringVerts chartTag 1).card = 7 := by decide +kernel
theorem chartTag_b : (ringVerts chartTag 2).card = 7 := by decide +kernel

theorem chart_has_ring_edges (x y : Chart477) :
  chartRingAdj x y ↔
    (((chartNumber x).val, (chartNumber y).val) ∈ rings ∨
     ((chartNumber y).val, (chartNumber x).val) ∈ rings) := by
  have h : ∀ x y : Chart477,
      chartRingAdj x y ↔
        (((chartNumber x).val,(chartNumber y).val) ∈ rings ∨
         ((chartNumber y).val,(chartNumber x).val) ∈ rings) := by decide +kernel
  exact h x y

end H1Prefix.FourSevenSeven



namespace H1Prefix.FourSevenSeven

open Finset

def chartMatchingPair (m : Chart477 → Chart477) (a b : Nat) : Prop :=
  ∃ x y : Chart477, (chartNumber x).val = a ∧ (chartNumber y).val = b ∧ m x = y

def conjugateMate (e : Chart477 ≃ Chart477) (m : Chart477 → Chart477) : Chart477 → Chart477 :=
  fun x => e (m (e.symm x))

private theorem tagA_iff (x : Chart477) :
    chartTag x = 1 ↔ ∃ i, x = A7 i := by
  rcases x with i | (i | i)
  · exact ⟨fun h => (show (0 : Fin 3) ≠ 1 by decide) |>.elim h, by rintro ⟨j,h⟩; cases h⟩
  · exact ⟨fun _ => ⟨i,rfl⟩, fun _ => rfl⟩
  · exact ⟨fun h => (show (2 : Fin 3) ≠ 1 by decide) |>.elim h, by rintro ⟨j,h⟩; cases h⟩

private theorem tagB_iff (x : Chart477) :
    chartTag x = 2 ↔ ∃ i, x = B7 i := by
  rcases x with i | (i | i)
  · exact ⟨fun h => (show (0 : Fin 3) ≠ 2 by decide) |>.elim h, by rintro ⟨j,h⟩; cases h⟩
  · exact ⟨fun h => (show (1 : Fin 3) ≠ 2 by decide) |>.elim h, by rintro ⟨j,h⟩; cases h⟩
  · exact ⟨fun _ => ⟨i,rfl⟩, fun _ => rfl⟩

private theorem square_A_count (m : Chart477 → Chart477) :
    (univ.filter fun i : Fin 4 => chartTag (m (L4 i)) = 1).card =
      nPair chartTag m 0 1 := by
  apply Finset.card_bij (fun i _ => L4 i)
  · intro i h
    simp only [pairedVerts,ringVerts,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    exact ⟨rfl,h⟩
  · intro i _ j _ h
    exact Sum.inl.inj h
  · intro x h
    have h' : chartTag x = 0 ∧ chartTag (m x) = 1 := by
      simpa [pairedVerts,ringVerts] using h
    rcases x with i | (i | i)
    · exact ⟨i,by simpa using h'.2,rfl⟩
    · exact ((show (1 : Fin 3) ≠ 0 by decide) h'.1).elim
    · exact ((show (2 : Fin 3) ≠ 0 by decide) h'.1).elim

private def squareCompFirst (d : Fin 4) : Fin 4 := if d = 1 then 2 else 1

private theorem squareComp_info (d : Fin 4) (hd : d = 1 ∨ d = 2) :
    squareCompFirst d ≠ 0 ∧ squareCompFirst d ≠ d ∧
      (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ d ∧ squareCompFirst d ≠ 3 ∧
      (complementPair d.val).1 = (squareCompFirst d).val ∧
      (complementPair d.val).2 = 3 := by
  rcases hd with rfl | rfl <;> decide +kernel

/-- Normalizes the four forced square-to-heptagon edges in the zero-chord
branch. It needs the square-port count, not any ordered port data. -/
theorem normalize_square_two_two (m : Chart477 → Chart477)
    (hm : Function.Involutive m)
    (hout : ∀ x : Fin 4, chartTag (m (L4 x)) ≠ 0)
    (hcount : nPair chartTag m 0 1 = 2) :
    ∃ (e : Chart477 ≃ Chart477) (fixed : List (Edge Nat)),
      fixed ∈ noChordRoots ∧
      (∀ x y, chartRingAdj (e x) (e y) ↔ chartRingAdj x y) ∧
      (∀ x, chartTag (e x) = chartTag x) ∧
      ∀ a b, (a,b) ∈ fixed → chartMatchingPair (conjugateMate e m) a b := by
  let P := univ.filter fun i : Fin 4 => chartTag (m (L4 i)) = 1
  have hp : P.card = 2 := (square_A_count m).trans hcount
  obtain ⟨x,y,hxy,hP⟩ := Finset.card_eq_two.mp hp
  have tagL (w : Fin 4) : chartTag (m (L4 w)) = 1 ↔ w = x ∨ w = y := by
    have h : w ∈ P ↔ chartTag (m (L4 w)) = 1 := by simp [P]
    rw [hP] at h
    simpa using h.symm
  obtain ⟨ax,hax⟩ := (tagA_iff _).1 ((tagL x).2 (Or.inl rfl))
  obtain ⟨ay,hay⟩ := (tagA_iff _).1 ((tagL y).2 (Or.inr rfl))
  have ha : ax ≠ ay := by
    intro h
    exact hxy (Sum.inl.inj (hm.injective (hax.trans (h ▸ hay.symm))))
  obtain ⟨d,hx,hd⟩ := normal_four_two_ports x y hxy
  let e4 := dihedralEquiv d
  let D := e4 y
  have hdD : D = 1 ∨ D = 2 := hd
  let I := squareCompFirst D
  let u := e4.symm I
  let v := e4.symm 3
  obtain ⟨hi0,hiD,hj0,hjD,hij,hci,hcj⟩ := squareComp_info D hdD
  have hIx : u ≠ x := fun h => hi0 ((e4.apply_symm_apply I).symm.trans
    ((congrArg e4 h).trans hx))
  have hIy : u ≠ y := fun h => hiD ((e4.apply_symm_apply I).symm.trans (congrArg e4 h))
  have hJx : v ≠ x := fun h => hj0 ((e4.apply_symm_apply 3).symm.trans
    ((congrArg e4 h).trans hx))
  have hJy : v ≠ y := fun h => hjD ((e4.apply_symm_apply 3).symm.trans (congrArg e4 h))
  have outputB (w : Fin 4) (hwx : w ≠ x) (hwy : w ≠ y) :
      ∃ b, m (L4 w) = B7 b := by
    apply (tagB_iff _).1
    have h0 := hout w
    have h1 : chartTag (m (L4 w)) ≠ 1 := fun h =>
      ((tagL w).1 h).elim hwx hwy
    generalize chartTag (m (L4 w)) = i at *
    fin_cases i
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    · rfl
  obtain ⟨bu,hbu⟩ := outputB u hIx hIy
  obtain ⟨bv,hbv⟩ := outputB v hJx hJy
  have huv : u ≠ v := fun h => hij ((e4.apply_symm_apply I).symm.trans
    ((congrArg e4 h).trans (e4.apply_symm_apply 3)))
  have hb : bu ≠ bv := by
    intro h
    exact huv (Sum.inl.inj (hm.injective (hbu.trans (h ▸ hbv.symm))))
  obtain ⟨da,ha0,ha23⟩ := normal_seven_two_ports ax ay ha
  obtain ⟨db,hb0,hb23⟩ := normal_seven_two_ports bu bv hb
  let A := dihedralAct da ay
  let B := dihedralAct db bv
  let e := chartMove d da db
  let fixed : List (Edge Nat) :=
    [(0,4),(D.val,4+A.val),((complementPair D.val).1,11),((complementPair D.val).2,11+B.val)]
  have hdM : D.val ∈ ([1,2] : List Nat) := by rcases hdD with h | h <;> simp [h]
  have haM : A.val ∈ ([1,2,3] : List Nat) := by
    change _ at ha23
    rcases ha23 with h | h | h <;> simp [A,h]
  have hbM : B.val ∈ ([1,2,3] : List Nat) := by
    rcases hb23 with h | h | h <;> simp [B,h]
  have hf : fixed ∈ noChordRoots := by
    unfold noChordRoots
    refine List.mem_flatMap.mpr ⟨D.val,hdM,List.mem_flatMap.mpr ⟨A.val,haM,
      List.mem_map.mpr ⟨B.val,hbM,?_⟩⟩⟩
    unfold fixed
    cases complementPair D.val
    rfl
  have ht (x : Chart477) : chartTag (e x) = chartTag x := by
    rcases x with i | (i | i) <;> rfl
  refine ⟨e,fixed,hf,chartMove_preserves d da db,ht,?_⟩
  have htransport (i j : Chart477) (hh : m i = j) :
      conjugateMate e m (e i) = e j := by simp [conjugateMate,hh]
  have E4 (i : Fin 4) : e (L4 i) = L4 (e4 i) := rfl
  have EA (i : Fin 7) : e (A7 i) = A7 (dihedralAct da i) := rfl
  have EB (i : Fin 7) : e (B7 i) = B7 (dihedralAct db i) := rfl
  have h0 : conjugateMate e m (L4 0) = A7 0 := by
    have hz4 : e4 x = 0 := hx
    simpa only [E4,EA,hz4,ha0] using htransport (L4 x) (A7 ax) hax
  have hD : conjugateMate e m (L4 D) = A7 A := by
    simpa only [E4,EA] using htransport (L4 y) (A7 ay) hay
  have hI : conjugateMate e m (L4 I) = B7 0 := by
    simpa only [E4,EB,u,Equiv.apply_symm_apply,hb0] using htransport (L4 u) (B7 bu) hbu
  have h3 : conjugateMate e m (L4 3) = B7 B := by
    simpa only [E4,EB,v,Equiv.apply_symm_apply] using htransport (L4 v) (B7 bv) hbv
  intro p q hpq
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hpq
  rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨L4 0,A7 0,rfl,rfl,h0⟩
  · exact ⟨L4 D,A7 A,rfl,rfl,hD⟩
  · exact ⟨L4 I,B7 0,hci.symm,rfl,hI⟩
  · exact ⟨L4 3,B7 B,hcj.symm,chartNumber_b B,h3⟩

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open H1Prefix.Seals

def inFixed (v : Nat) (fixed : List (Edge Nat)) : Prop :=
  ∃ a b : Nat, (a,b) ∈ fixed ∧ (v = a ∨ v = b)

private theorem free_iff (fixed : List (Edge Nat)) (v : Nat) :
    v ∈ freeFromFixed fixed ↔ v ∈ verts ∧ ¬ inFixed v fixed := by
  simp only [freeFromFixed, List.mem_filter]
  have hA : (fixed.any (fun p => v == p.1 || v == p.2)) = true ↔ inFixed v fixed := by
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, inFixed]
    constructor
    · rintro ⟨⟨a,b⟩,h,e⟩
      exact ⟨a,b,h,e⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨(a,b),h,e⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hA]

theorem suffix_from_fixed (fixed : List (Edge Nat)) (mate : Nat → Nat)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (hV : ∀ v ∈ verts, mate v ∈ verts)
    (hF : ∀ a b, (a,b) ∈ fixed → mate a = b)
    (hFV : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hA : ∀ v ∈ verts, ¬ inFixed v fixed → allowed v (mate v) = true) :
    ∃ m : List (Edge Nat), Suffix allowed (freeFromFixed fixed) m ∧
      ∀ a b, ((a,b) ∈ fixed ++ m ∨ (b,a) ∈ fixed ++ m) ↔ a ∈ verts ∧ mate a = b := by
  have hFC (v : Nat) (h : inFixed v fixed) : inFixed (mate v) fixed := by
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
    by_cases hf : inFixed a fixed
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

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open H1Prefix.Seals

def chartNatMate (m : Chart477 → Chart477) (v : Nat) : Nat :=
  if h : v < 18 then (chartNumber (m (chartNumber.symm ⟨v,h⟩))).val
  else if v % 2 = 0 then v+1 else v-1

theorem chartNatMate_code (m : Chart477 → Chart477) (x : Chart477) :
    chartNatMate m (chartNumber x).val = (chartNumber (m x)).val := by
  unfold chartNatMate
  rw [dif_pos (chartNumber x).isLt]
  have h : (⟨(chartNumber x).val,(chartNumber x).isLt⟩ : Fin 18) = chartNumber x := Fin.ext rfl
  rw [h, chartNumber.symm_apply_apply]

private theorem chartNatMate_props (m : Chart477 → Chart477)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x) :
    (∀ v, chartNatMate m (chartNatMate m v) = v) ∧
    (∀ v, chartNatMate m v ≠ v) ∧
    (∀ v ∈ verts, chartNatMate m v ∈ verts) := by
  constructor
  · intro v
    by_cases h : v < 18
    · let x := chartNumber.symm ⟨v,h⟩
      have hcode : (chartNumber x).val = v := congrArg Fin.val (chartNumber.apply_symm_apply ⟨v,h⟩)
      rw [← hcode, chartNatMate_code,chartNatMate_code,hm]
    · by_cases hev : v%2 = 0
      · have h1 : ¬ v+1 < 18 := by omega
        have ho1 : (v+1)%2 ≠ 0 := by omega
        have he : chartNatMate m v = v+1 := by unfold chartNatMate; rw [dif_neg h,if_pos hev]
        rw [he]
        unfold chartNatMate
        rw [dif_neg h1, if_neg ho1]
        omega
      · have h1 : ¬ v-1 < 18 := by omega
        have he1 : (v-1)%2 = 0 := by omega
        have he : chartNatMate m v = v-1 := by unfold chartNatMate; rw [dif_neg h,if_neg hev]
        rw [he]
        unfold chartNatMate
        rw [dif_neg h1,if_pos he1]
        omega
  constructor
  · intro v
    by_cases h : v < 18
    · let x := chartNumber.symm ⟨v,h⟩
      have hcode : (chartNumber x).val = v := congrArg Fin.val (chartNumber.apply_symm_apply ⟨v,h⟩)
      rw [← hcode, chartNatMate_code]
      intro hh
      exact hn x (chartNumber.injective (Fin.ext hh))
    · unfold chartNatMate
      rw [dif_neg h]
      split <;> omega
  · intro v hv
    have h : v < 18 := by simpa [verts] using hv
    let x := chartNumber.symm ⟨v,h⟩
    have hcode : (chartNumber x).val = v := congrArg Fin.val (chartNumber.apply_symm_apply ⟨v,h⟩)
    rw [← hcode, chartNatMate_code]
    exact List.mem_range.mpr (chartNumber (m x)).isLt

private theorem noChordUsesSquare (fixed : List (Edge Nat)) (hf : fixed ∈ noChordRoots)
    (v : Nat) (hv : v < 4) : inFixed v fixed := by
  unfold noChordRoots at hf
  obtain ⟨d,hd,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨a,ha,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨b,hb,hf⟩ := List.mem_map.mp hf
  have hd' : d=1 ∨ d=2 := by simpa using hd
  rw [← hf]
  have h : v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
  rcases hd' with rfl | rfl
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0,4,by simp [complementPair],Or.inl rfl⟩
    · exact ⟨1,4+a,by simp [complementPair],Or.inl rfl⟩
    · exact ⟨2,11,by simp [complementPair],Or.inl rfl⟩
    · exact ⟨3,11+b,by simp [complementPair],Or.inl rfl⟩
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0,4,by simp [complementPair],Or.inl rfl⟩
    · exact ⟨1,11,by simp [complementPair],Or.inl rfl⟩
    · exact ⟨2,4+a,by simp [complementPair],Or.inl rfl⟩
    · exact ⟨3,11+b,by simp [complementPair],Or.inl rfl⟩

private theorem chartNatMate_match (m : Chart477 → Chart477) (a b : Nat)
    (h : chartMatchingPair m a b) :
    a ∈ verts ∧ b ∈ verts ∧ chartNatMate m a = b := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  subst a b
  exact ⟨by simpa [verts] using (chartNumber x).isLt,
    by simpa [verts] using (chartNumber y).isLt, by rw [chartNatMate_code,hxy]⟩

theorem normalized_noChord_with_suffix (m : Chart477 → Chart477)
    (hm : Function.Involutive m) (hcross : ∀ x, chartTag (m x) ≠ chartTag x)
    (hcount : nPair chartTag m 0 1 = 2) :
    ∃ (e : Chart477 ≃ Chart477) (fixed sfx : List (Edge Nat)),
      fixed ∈ canonicalRoots ∧ Suffix allowed (freeFromFixed fixed) sfx ∧
      (∀ x y, chartRingAdj (e x) (e y) ↔ chartRingAdj x y) ∧
      (∀ a b, ((a,b) ∈ fixed ++ sfx ∨ (b,a) ∈ fixed ++ sfx) ↔
        a ∈ verts ∧ chartNatMate (conjugateMate e m) a = b) := by
  obtain ⟨e,fixed,hfixed,hRing,heTag,hmatch⟩ :=
    normalize_square_two_two m hm (fun x => hcross (L4 x)) hcount
  let M := conjugateMate e m
  have hM : Function.Involutive M := by
    intro x
    simp only [M,conjugateMate,Equiv.symm_apply_apply,hm (e.symm x),Equiv.apply_symm_apply]
  have hcrossM (x : Chart477) : chartTag (M x) ≠ chartTag x := by
    intro h
    change chartTag (e (m (e.symm x))) = chartTag x at h
    have htag := heTag (e.symm x)
    rw [e.apply_symm_apply] at htag
    exact hcross (e.symm x) (by rwa [heTag,htag] at h)
  have hNM (x : Chart477) : M x ≠ x := by
    intro h
    exact hcrossM x (congrArg chartTag h)
  let mate := chartNatMate M
  obtain ⟨hInv,hN,hV⟩ := chartNatMate_props M hM hNM
  have hF (a b : Nat) (h : (a,b) ∈ fixed) : mate a = b :=
    (chartNatMate_match M a b (hmatch a b h)).2.2
  have hFV (a b : Nat) (h : (a,b) ∈ fixed) : a ∈ verts ∧ b ∈ verts :=
    ⟨(chartNatMate_match M a b (hmatch a b h)).1,
     (chartNatMate_match M a b (hmatch a b h)).2.1⟩
  have hFC (v : Nat) (hv : inFixed v fixed) : inFixed (mate v) fixed := by
    obtain ⟨a,b,hab,hv⟩ := hv
    rcases hv with hv | hv
    · exact ⟨a,b,hab,Or.inr ((congrArg mate hv).trans (hF _ _ hab))⟩
    · have h : mate (mate a) = a := hInv a
      rw [hF _ _ hab] at h
      exact ⟨a,b,hab,Or.inl ((congrArg mate hv).trans h)⟩
  have hA (v : Nat) (hv : v ∈ verts) (hfree : ¬ inFixed v fixed) :
      allowed v (mate v) = true := by
    have hv18 : v < 18 := by simpa [verts] using hv
    let x := chartNumber.symm ⟨v,hv18⟩
    have hcode : (chartNumber x).val = v := congrArg Fin.val (chartNumber.apply_symm_apply ⟨v,hv18⟩)
    have hnk : ¬ inFixed (mate v) fixed := fun h => hfree (hInv v ▸ hFC (mate v) h)
    change allowed v (chartNatMate M v) = true
    rw [← hcode, chartNatMate_code]
    have h4x : 4 ≤ (chartNumber x).val := by
      rw [hcode]
      by_contra h
      exact hfree (noChordUsesSquare fixed hfixed v (by omega))
    have h4y : 4 ≤ (chartNumber (M x)).val := by
      have heq : (chartNumber (M x)).val = mate v := by
        dsimp [mate]; rw [← hcode,chartNatMate_code]
      rw [heq]
      by_contra h
      exact hnk (noChordUsesSquare fixed hfixed _ (by omega))
    have hc := hcrossM x
    generalize hk : M x = y at h4y hc ⊢
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      simp only [chartNumber_l,chartNumber_a,chartNumber_b,chartTag] at h4x h4y hc ⊢
    all_goals try exact (hc rfl).elim
    all_goals
      have hi := i.isLt
      have hj := j.isLt
      first
      | omega
      | have h1 : 4 + i.val < 11 := by omega
        have h2 : ¬ 11 + j.val < 11 := by omega
        simp [allowed,h1,h2] <;> done
      | have h1 : ¬ 11 + i.val < 11 := by omega
        have h2 : 4 + j.val < 11 := by omega
        simp [allowed,h1,h2] <;> done
  obtain ⟨sfx,hs,he⟩ := suffix_from_fixed fixed mate hInv hN hV hF hFV hA
  have hc : fixed ∈ canonicalRoots := by simp [canonicalRoots,hfixed]
  exact ⟨e,fixed,sfx,hc,hs,hRing,he⟩

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With two internal matched endpoints there is exactly one chord, including the
proof that all other matched endpoints are external to that ring. -/
theorem unique_chord_of_diag_two (tag : V → Fin 3) (mate : V → V)
    (hm : Function.Involutive mate) (hn : ∀ x, mate x ≠ x)
    (i : Fin 3) (h : nPair tag mate i i = 2) :
    ∃ x y : V, x ≠ y ∧ tag x = i ∧ tag y = i ∧ mate x = y ∧ mate y = x ∧
      ∀ z, (tag z = i ∧ tag (mate z) = i) ↔ z = x ∨ z = y := by
  have hCard : (pairedVerts tag mate i i).card = 2 := h
  obtain ⟨x,y,hxy,hS⟩ := Finset.card_eq_two.mp hCard
  have hiff (z : V) : (tag z = i ∧ tag (mate z) = i) ↔ z = x ∨ z = y := by
    have hE : z ∈ pairedVerts tag mate i i ↔ tag z = i ∧ tag (mate z) = i := by
      simp [pairedVerts,ringVerts]
    rw [hS] at hE
    simpa using hE.symm
  have hx := (hiff x).mpr (Or.inl rfl)
  have hy := (hiff y).mpr (Or.inr rfl)
  have hmxy : mate x = y := by
    have h' := (hiff (mate x)).1 ⟨hx.2, (congrArg tag (hm x)).trans hx.1⟩
    exact h'.resolve_left (hn x)
  have hmyx : mate y = x := by simpa only [hmxy] using hm x
  exact ⟨x,y,hxy,hx.1,hy.1,hmxy,hmyx,hiff⟩

theorem ring_no_chord_of_diag_zero (tag : V → Fin 3) (mate : V → V)
    (i : Fin 3) (h : nPair tag mate i i = 0) (v : V) (hv : tag v = i) :
    tag (mate v) ≠ i := by
  intro hmv
  have hv' : v ∈ pairedVerts tag mate i i := by simp [pairedVerts,ringVerts,hv,hmv]
  have hzero : pairedVerts tag mate i i = ∅ := Finset.card_eq_zero.mp h
  rw [hzero] at hv'
  simp at hv'

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 1000 in
theorem normalize_chord_ordered_pair :
    ∀ s t x y : Fin 7, (t = s+3 ∨ s = t+3) →
      x ≠ y → x ≠ s → x ≠ t → y ≠ s → y ≠ t →
      ∃ g : Dihedral 7,
        ((dihedralAct g s = 0 ∧ dihedralAct g t = 3) ∨
         (dihedralAct g s = 3 ∧ dihedralAct g t = 0)) ∧
        ((dihedralAct g x).val,(dihedralAct g y).val) ∈ orderedPorts := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem normalize_chord_ordered_single :
    ∀ s t x : Fin 7, (t = s+3 ∨ s = t+3) → x ≠ s → x ≠ t →
      ∃ g : Dihedral 7,
        ((dihedralAct g s = 0 ∧ dihedralAct g t = 3) ∨
         (dihedralAct g s = 3 ∧ dihedralAct g t = 0)) ∧
        (dihedralAct g x).val ∈ ([1,4,5] : List Nat) := by
  decide +kernel

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open Finset

theorem normalize_one_chord_root (m : Chart477 → Chart477)
    (hm : Function.Involutive m)
    (hout : ∀ x : Fin 4, chartTag (m (L4 x)) ≠ 0)
    (hcount : nPair chartTag m 0 1 = 1)
    (sA tA : Fin 7) (apartA : tA = sA+3 ∨ sA = tA+3)
    (mA : m (A7 sA) = A7 tA) :
    ∃ (e : Chart477 ≃ Chart477) (fixed : List (Edge Nat)),
      fixed ∈ oneChordRoots ∧
      (∀ x y, chartRingAdj (e x) (e y) ↔ chartRingAdj x y) ∧
      (∀ x, chartTag (e x) = chartTag x) ∧
      ∀ a b, (a,b) ∈ fixed → chartMatchingPair (conjugateMate e m) a b := by
  let P := univ.filter fun i : Fin 4 => chartTag (m (L4 i)) = 1
  have hp : P.card = 1 := (square_A_count m).trans hcount
  obtain ⟨x,hP⟩ := Finset.card_eq_one.mp hp
  have tagL (w : Fin 4) : chartTag (m (L4 w)) = 1 ↔ w = x := by
    have h : w ∈ P ↔ chartTag (m (L4 w)) = 1 := by simp [P]
    rw [hP] at h
    simpa using h.symm
  obtain ⟨ax,hax⟩ := (tagA_iff _).1 ((tagL x).2 rfl)
  obtain ⟨d,hx⟩ := normal_four_single x
  let e4 := dihedralEquiv d
  have hz4 : e4 x = 0 := hx
  have outputB (j : Fin 4) (hj : j ≠ 0) :
      ∃ b, m (L4 (e4.symm j)) = B7 b := by
    let w := e4.symm j
    have hwx : w ≠ x := fun h => hj ((e4.apply_symm_apply j).symm.trans
      ((congrArg e4 h).trans hz4))
    apply (tagB_iff _).1
    have h0 := hout w
    have h1 : chartTag (m (L4 w)) ≠ 1 := fun h => hwx ((tagL w).1 h)
    change chartTag (m (L4 w)) = 2
    generalize chartTag (m (L4 w)) = i at *
    fin_cases i
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    · rfl
  obtain ⟨b1,hb1⟩ := outputB 1 (by decide)
  obtain ⟨b2,hb2⟩ := outputB 2 (by decide)
  obtain ⟨b3,hb3⟩ := outputB 3 (by decide)
  have hdiff (i j : Fin 4) (a b : Fin 7)
      (hi : m (L4 (e4.symm i)) = B7 a) (hj : m (L4 (e4.symm j)) = B7 b)
      (hij : i ≠ j) : a ≠ b := by
    intro h
    have hh := Sum.inl.inj (hm.injective (hi.trans (h ▸ hj.symm)))
    exact hij (e4.symm.injective hh)
  have mAr : m (A7 tA) = A7 sA := by rw [← mA,hm]
  have hAS : ax ≠ sA := by
    intro hh
    subst ax
    have hf := hm.injective (hax.trans mAr.symm)
    cases hf
  have hAT : ax ≠ tA := by
    intro hh
    subst ax
    have hf := hm.injective (hax.trans mA.symm)
    cases hf
  obtain ⟨da,hca,haP⟩ := normalize_chord_ordered_single sA tA ax apartA hAS hAT
  obtain ⟨db,hb0,hb123,hb3ne0,hb3ne2⟩ := normal_seven_three_ports b1 b2 b3
    (hdiff _ _ _ _ hb1 hb2 (by decide))
    (hdiff _ _ _ _ hb1 hb3 (by decide))
    (hdiff _ _ _ _ hb2 hb3 (by decide))
  let A := dihedralAct da ax
  let B := dihedralAct db b2
  let C := dihedralAct db b3
  let e := chartMove d da db
  let fixed : List (Edge Nat) := [(4,7),(0,4+A.val),(1,11),(2,11+B.val),(3,11+C.val)]
  have hbM : B.val ∈ ([1,2,3] : List Nat) := by
    rcases hb123 with h | h | h <;> simp [B,h]
  have hcM : C.val ∈ ([1,2,3,4,5,6] : List Nat) := by
    have hC0 : C.val ≠ 0 := fun h => hb3ne0 (Fin.ext h)
    have hC7 := C.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have hcB : C.val ≠ B.val := fun h => hb3ne2 (Fin.ext h)
  have hf : fixed ∈ oneChordRoots := by
    unfold oneChordRoots
    exact List.mem_flatMap.mpr ⟨A.val,haP,List.mem_flatMap.mpr ⟨B.val,hbM,
      List.mem_map.mpr ⟨C.val,List.mem_filter.mpr ⟨hcM,bne_iff_ne.mpr hcB⟩,rfl⟩⟩⟩
  have ht (x : Chart477) : chartTag (e x) = chartTag x := by
    rcases x with i | (i | i) <;> rfl
  refine ⟨e,fixed,hf,chartMove_preserves d da db,ht,?_⟩
  have hp (i j : Chart477) (hh : m i = j) :
      conjugateMate e m (e i) = e j := by simp [conjugateMate,hh]
  have E4 (i : Fin 4) : e (L4 i) = L4 (e4 i) := rfl
  have EA (i : Fin 7) : e (A7 i) = A7 (dihedralAct da i) := rfl
  have EB (i : Fin 7) : e (B7 i) = B7 (dihedralAct db i) := rfl
  have hchA : conjugateMate e m (A7 0) = A7 3 := by
    rcases hca with ⟨hh1,hh2⟩ | ⟨hh1,hh2⟩
    · simpa only [EA,hh1,hh2] using hp (A7 sA) (A7 tA) mA
    · simpa only [EA,hh1,hh2] using hp (A7 tA) (A7 sA) mAr
  have h0 : conjugateMate e m (L4 0) = A7 A := by
    simpa only [E4,EA,hz4] using hp (L4 x) (A7 ax) hax
  have h1 : conjugateMate e m (L4 1) = B7 0 := by
    simpa only [E4,EB,Equiv.apply_symm_apply,hb0] using hp (L4 (e4.symm 1)) (B7 b1) hb1
  have h2 : conjugateMate e m (L4 2) = B7 B := by
    simpa only [E4,EB,Equiv.apply_symm_apply] using hp (L4 (e4.symm 2)) (B7 b2) hb2
  have h3 : conjugateMate e m (L4 3) = B7 C := by
    simpa only [E4,EB,Equiv.apply_symm_apply] using hp (L4 (e4.symm 3)) (B7 b3) hb3
  intro p q hpq
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hpq
  rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨A7 0,A7 3,rfl,rfl,hchA⟩
  · exact ⟨L4 0,A7 A,rfl,rfl,h0⟩
  · exact ⟨L4 1,B7 0,rfl,rfl,h1⟩
  · exact ⟨L4 2,B7 B,rfl,chartNumber_b B,h2⟩
  · exact ⟨L4 3,B7 C,rfl,chartNumber_b C,h3⟩

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open Finset

theorem normalize_two_chord_root (m : Chart477 → Chart477)
    (hm : Function.Involutive m)
    (hout : ∀ x : Fin 4, chartTag (m (L4 x)) ≠ 0)
    (hcount : nPair chartTag m 0 1 = 2)
    (sA tA sB tB : Fin 7)
    (apartA : tA = sA+3 ∨ sA = tA+3) (apartB : tB = sB+3 ∨ sB = tB+3)
    (mA : m (A7 sA) = A7 tA) (mB : m (B7 sB) = B7 tB) :
    ∃ (e : Chart477 ≃ Chart477) (fixed : List (Edge Nat)),
      fixed ∈ twoChordRoots ∧
      (∀ x y, chartRingAdj (e x) (e y) ↔ chartRingAdj x y) ∧
      (∀ x, chartTag (e x) = chartTag x) ∧
      ∀ a b, (a,b) ∈ fixed → chartMatchingPair (conjugateMate e m) a b := by
  let P := univ.filter fun i : Fin 4 => chartTag (m (L4 i)) = 1
  have hp : P.card = 2 := (square_A_count m).trans hcount

  obtain ⟨x,y,hxy,hP⟩ := Finset.card_eq_two.mp hp
  have tagL (w : Fin 4) : chartTag (m (L4 w)) = 1 ↔ w = x ∨ w = y := by
    have h : w ∈ P ↔ chartTag (m (L4 w)) = 1 := by simp [P]
    rw [hP] at h
    simpa using h.symm
  obtain ⟨ax,hax⟩ := (tagA_iff _).1 ((tagL x).2 (Or.inl rfl))
  obtain ⟨ay,hay⟩ := (tagA_iff _).1 ((tagL y).2 (Or.inr rfl))
  have ha : ax ≠ ay := by
    intro h
    exact hxy (Sum.inl.inj (hm.injective (hax.trans (h ▸ hay.symm))))
  obtain ⟨d,hx,hd⟩ := normal_four_two_ports x y hxy
  let e4 := dihedralEquiv d
  let D := e4 y
  have hdD : D = 1 ∨ D = 2 := hd
  let I := squareCompFirst D
  let u := e4.symm I
  let v := e4.symm 3
  obtain ⟨hi0,hiD,hj0,hjD,hij,hci,hcj⟩ := squareComp_info D hdD
  have hIx : u ≠ x := fun h => hi0 ((e4.apply_symm_apply I).symm.trans
    ((congrArg e4 h).trans hx))
  have hIy : u ≠ y := fun h => hiD ((e4.apply_symm_apply I).symm.trans (congrArg e4 h))
  have hJx : v ≠ x := fun h => hj0 ((e4.apply_symm_apply 3).symm.trans
    ((congrArg e4 h).trans hx))
  have hJy : v ≠ y := fun h => hjD ((e4.apply_symm_apply 3).symm.trans (congrArg e4 h))
  have outputB (w : Fin 4) (hwx : w ≠ x) (hwy : w ≠ y) :
      ∃ b, m (L4 w) = B7 b := by
    apply (tagB_iff _).1
    have h0 := hout w
    have h1 : chartTag (m (L4 w)) ≠ 1 := fun h =>
      ((tagL w).1 h).elim hwx hwy
    generalize chartTag (m (L4 w)) = i at *
    fin_cases i
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    · rfl
  obtain ⟨bu,hbu⟩ := outputB u hIx hIy
  obtain ⟨bv,hbv⟩ := outputB v hJx hJy
  have huv : u ≠ v := fun h => hij ((e4.apply_symm_apply I).symm.trans
    ((congrArg e4 h).trans (e4.apply_symm_apply 3)))
  have hb : bu ≠ bv := by
    intro h
    exact huv (Sum.inl.inj (hm.injective (hbu.trans (h ▸ hbv.symm))))
  have mAr : m (A7 tA) = A7 sA := by rw [← mA,hm]
  have mBr : m (B7 tB) = B7 sB := by rw [← mB,hm]
  have awayA (v : Fin 4) (w : Fin 7) (h : m (L4 v) = A7 w) : w ≠ sA ∧ w ≠ tA := by
    constructor
    · intro hh
      subst w
      have hf := hm.injective (h.trans mAr.symm)
      cases hf
    · intro hh
      subst w
      have hf := hm.injective (h.trans mA.symm)
      cases hf
  have awayB (v : Fin 4) (w : Fin 7) (h : m (L4 v) = B7 w) : w ≠ sB ∧ w ≠ tB := by
    constructor
    · intro hh
      subst w
      have hf := hm.injective (h.trans mBr.symm)
      cases hf
    · intro hh
      subst w
      have hf := hm.injective (h.trans mB.symm)
      cases hf
  obtain ⟨da,hca,haPairs⟩ := normalize_chord_ordered_pair sA tA ax ay apartA ha
    (awayA _ _ hax).1 (awayA _ _ hax).2 (awayA _ _ hay).1 (awayA _ _ hay).2
  obtain ⟨db,hcb,hbPairs⟩ := normalize_chord_ordered_pair sB tB bu bv apartB hb
    (awayB _ _ hbu).1 (awayB _ _ hbu).2 (awayB _ _ hbv).1 (awayB _ _ hbv).2
  let A0 := dihedralAct da ax
  let A1 := dihedralAct da ay
  let B0 := dihedralAct db bu
  let B1 := dihedralAct db bv
  let e := chartMove d da db
  let fixed : List (Edge Nat) :=
    [(4,7),(11,14),(0,4+A0.val),(D.val,4+A1.val),
      ((complementPair D.val).1,11+B0.val),((complementPair D.val).2,11+B1.val)]
  have hdM : D.val ∈ ([1,2] : List Nat) := by rcases hdD with h | h <;> simp [h]
  have hf : fixed ∈ twoChordRoots := by
    unfold twoChordRoots
    refine List.mem_flatMap.mpr ⟨D.val,hdM,List.mem_flatMap.mpr
      ⟨(A0.val,A1.val),haPairs,List.mem_map.mpr ⟨(B0.val,B1.val),hbPairs,?_⟩⟩⟩
    unfold fixed
    cases complementPair D.val
    rfl
  have ht (x : Chart477) : chartTag (e x) = chartTag x := by
    rcases x with i | (i | i) <;> rfl
  refine ⟨e,fixed,hf,chartMove_preserves d da db,ht,?_⟩
  have htransport (i j : Chart477) (hh : m i = j) :
      conjugateMate e m (e i) = e j := by simp [conjugateMate,hh]
  have E4 (i : Fin 4) : e (L4 i) = L4 (e4 i) := rfl
  have EA (i : Fin 7) : e (A7 i) = A7 (dihedralAct da i) := rfl
  have EB (i : Fin 7) : e (B7 i) = B7 (dihedralAct db i) := rfl
  have hchA : conjugateMate e m (A7 0) = A7 3 := by
    rcases hca with ⟨hh1,hh2⟩ | ⟨hh1,hh2⟩
    · simpa only [EA,hh1,hh2] using htransport (A7 sA) (A7 tA) mA
    · simpa only [EA,hh1,hh2] using htransport (A7 tA) (A7 sA) mAr
  have hchB : conjugateMate e m (B7 0) = B7 3 := by
    rcases hcb with ⟨hh1,hh2⟩ | ⟨hh1,hh2⟩
    · simpa only [EB,hh1,hh2] using htransport (B7 sB) (B7 tB) mB
    · simpa only [EB,hh1,hh2] using htransport (B7 tB) (B7 sB) mBr
  have h0 : conjugateMate e m (L4 0) = A7 A0 := by
    have hz4 : e4 x = 0 := hx
    simpa only [E4,EA,hz4] using htransport (L4 x) (A7 ax) hax
  have hD : conjugateMate e m (L4 D) = A7 A1 := by
    simpa only [E4,EA] using htransport (L4 y) (A7 ay) hay
  have hI : conjugateMate e m (L4 I) = B7 B0 := by
    simpa only [E4,EB,u,Equiv.apply_symm_apply] using htransport (L4 u) (B7 bu) hbu
  have h3 : conjugateMate e m (L4 3) = B7 B1 := by
    simpa only [E4,EB,v,Equiv.apply_symm_apply] using htransport (L4 v) (B7 bv) hbv
  intro p q hpq
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hpq
  rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨A7 0,A7 3,rfl,rfl,hchA⟩
  · exact ⟨B7 0,B7 3,rfl,rfl,hchB⟩
  · exact ⟨L4 0,A7 A0,rfl,rfl,h0⟩
  · exact ⟨L4 D,A7 A1,rfl,rfl,hD⟩
  · exact ⟨L4 I,B7 B0,hci.symm,chartNumber_b B0,hI⟩
  · exact ⟨L4 3,B7 B1,hcj.symm,chartNumber_b B1,h3⟩

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open Finset H1Prefix.Seals

theorem nPair_conjugate (m : Chart477 → Chart477) (e : Chart477 ≃ Chart477)
    (he : ∀ x, chartTag (e x) = chartTag x) (i j : Fin 3) :
    nPair chartTag (conjugateMate e m) i j = nPair chartTag m i j := by
  apply Finset.card_bij (fun x _ => e.symm x)
  · intro x hx
    have hx' : chartTag x = i ∧ chartTag (conjugateMate e m x) = j := by
      simpa [pairedVerts,ringVerts] using hx
    have hxx := he (e.symm x)
    rw [e.apply_symm_apply] at hxx
    simp [conjugateMate,he] at hx'
    simpa [pairedVerts,ringVerts] using
      (show chartTag (e.symm x) = i ∧ chartTag (m (e.symm x)) = j from
        ⟨hxx.symm.trans hx'.1,hx'.2⟩)
  · intro x _ y _ h
    exact e.symm.injective h
  · intro x hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    simpa [pairedVerts,ringVerts,conjugateMate,he] using hx

private theorem rootsUseSquare (fixed : List (Edge Nat)) (hf : fixed ∈ canonicalRoots)
    (v : Nat) (hv : v < 4) : inFixed v fixed := by
  have hAll : canonicalRoots.all (fun f =>
      ([0,1,2,3] : List Nat).all (fun v => f.any (fun p => v == p.1 || v == p.2))) = true := by
    decide +kernel
  have hvL : v ∈ ([0,1,2,3] : List Nat) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp hAll fixed hf) v hvL
  obtain ⟨⟨a,b⟩,hF,hM⟩ := List.any_eq_true.mp h
  exact ⟨a,b,hF,by simpa only [Bool.or_eq_true,beq_iff_eq] using hM⟩

private theorem fixed_code_match (m : Chart477 → Chart477)
    (a b : Chart477) (h : chartMatchingPair m (chartNumber a).val (chartNumber b).val) :
    m a = b := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  have ex : x = a := chartNumber.injective (Fin.ext hx)
  have ey : y = b := chartNumber.injective (Fin.ext hy)
  rwa [ex,ey] at hxy

private theorem internal_fixed_of_card_two (m : Chart477 → Chart477)
    (hm : Function.Involutive m) (i : Fin 3) (hD : nPair chartTag m i i = 2)
    (fixed : List (Edge Nat)) (a b : Chart477) (ha : chartTag a = i) (hb : chartTag b = i)
    (hab : a ≠ b) (hma : m a = b)
    (hfixed : ((chartNumber a).val,(chartNumber b).val) ∈ fixed) (x : Chart477)
    (hx : chartTag x = i) (hxm : chartTag (m x) = i) :
    inFixed (chartNumber x).val fixed := by
  have hmb : m b = a := by rw [← hma,hm]
  have hZ : pairedVerts chartTag m i i = {a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      change t ∈ insert a ({b} : Finset Chart477) at ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · simp [pairedVerts,ringVerts,ha,hb,hma]
      · have h : t = b := Finset.mem_singleton.mp ht
        subst t
        simp [pairedVerts,ringVerts,ha,hb,hmb]
    · change nPair chartTag m i i ≤ _
      rw [hD, Finset.card_pair hab]
  have hx' : x ∈ pairedVerts chartTag m i i := by simp [pairedVerts,ringVerts,hx,hxm]
  rw [hZ] at hx'
  have hX : x = a ∨ x = b := by simpa using hx'
  exact ⟨_,_,hfixed,hX.imp (congrArg (fun x => (chartNumber x).val))
    (congrArg (fun x => (chartNumber x).val))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem normalized_chordRoot_suffix (m : Chart477 → Chart477)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x) (e : Chart477 ≃ Chart477)
    (he : ∀ x, chartTag (e x) = chartTag x) (fixed : List (Edge Nat)) (hf : fixed ∈ canonicalRoots)
    (hmatch : ∀ a b, (a,b) ∈ fixed → chartMatchingPair (conjugateMate e m) a b)
    (hL : nPair chartTag m 0 0 = 0)
    (hA : nPair chartTag m 1 1 = 0 ∨ (nPair chartTag m 1 1 = 2 ∧ (4,7) ∈ fixed))
    (hB : nPair chartTag m 2 2 = 0 ∨ (nPair chartTag m 2 2 = 2 ∧ (11,14) ∈ fixed)) :
    ∃ sfx : List (Edge Nat), Suffix allowed (freeFromFixed fixed) sfx ∧
      ∀ a b, ((a,b) ∈ fixed ++ sfx ∨ (b,a) ∈ fixed ++ sfx) ↔
        a ∈ verts ∧ chartNatMate (conjugateMate e m) a = b := by
  let M := conjugateMate e m
  have hM : Function.Involutive M := by
    intro x
    simp only [M,conjugateMate,Equiv.symm_apply_apply,hm (e.symm x),Equiv.apply_symm_apply]
  have hN (x : Chart477) : M x ≠ x := by
    intro h
    exact hn (e.symm x) (e.injective (h.trans (e.apply_symm_apply x).symm))
  have hS (x : Chart477) (ht : chartTag (M x) = chartTag x) :
      inFixed (chartNumber x).val fixed := by
    have kL : nPair chartTag M 0 0 = 0 := (nPair_conjugate _ _ he _ _).trans hL
    have kA := nPair_conjugate m e he 1 1
    have kB := nPair_conjugate m e he 2 2
    rcases x with i | (i | i)
    · exact ((ring_no_chord_of_diag_zero chartTag M 0 kL (L4 i) rfl) ht).elim
    · rcases hA with h | ⟨h,hfA⟩
      · exact ((ring_no_chord_of_diag_zero chartTag M 1 (kA.trans h) (A7 i) rfl) ht).elim
      · have hp : M (A7 0) = A7 3 := fixed_code_match M (A7 0) (A7 3) (hmatch _ _ hfA)
        exact internal_fixed_of_card_two M hM 1 (kA.trans h) fixed (A7 0) (A7 3)
          rfl rfl (by decide) hp hfA (A7 i) rfl ht
    · rcases hB with h | ⟨h,hfB⟩
      · exact ((ring_no_chord_of_diag_zero chartTag M 2 (kB.trans h) (B7 i) rfl) ht).elim
      · have hp : M (B7 0) = B7 3 := fixed_code_match M (B7 0) (B7 3) (hmatch _ _ hfB)
        exact internal_fixed_of_card_two M hM 2 (kB.trans h) fixed (B7 0) (B7 3)
          rfl rfl (by decide) hp hfB (B7 i) rfl ht
  let mate := chartNatMate M
  obtain ⟨hInv,hN',hV⟩ := chartNatMate_props M hM hN
  have hF (a b : Nat) (h : (a,b) ∈ fixed) : mate a = b :=
    (chartNatMate_match M a b (hmatch a b h)).2.2
  have hFV (a b : Nat) (h : (a,b) ∈ fixed) : a ∈ verts ∧ b ∈ verts :=
    ⟨(chartNatMate_match M a b (hmatch a b h)).1,
     (chartNatMate_match M a b (hmatch a b h)).2.1⟩
  have hFC (v : Nat) (hv : inFixed v fixed) : inFixed (mate v) fixed := by
    obtain ⟨a,b,hab,hv⟩ := hv
    rcases hv with hv | hv
    · exact ⟨a,b,hab,Or.inr ((congrArg mate hv).trans (hF _ _ hab))⟩
    · have h : mate (mate a) = a := hInv a
      rw [hF _ _ hab] at h
      exact ⟨a,b,hab,Or.inl ((congrArg mate hv).trans h)⟩
  have hA' (v : Nat) (hv : v ∈ verts) (hfree : ¬ inFixed v fixed) :
      allowed v (mate v) = true := by
    have hv18 : v < 18 := by simpa [verts] using hv
    let x := chartNumber.symm ⟨v,hv18⟩
    have hcode : (chartNumber x).val = v := congrArg Fin.val (chartNumber.apply_symm_apply ⟨v,hv18⟩)
    have hnk : ¬ inFixed (mate v) fixed := fun h => hfree (hInv v ▸ hFC (mate v) h)
    change allowed v (chartNatMate M v) = true
    rw [← hcode, chartNatMate_code]
    have h4x : 4 ≤ (chartNumber x).val := by
      rw [hcode]
      by_contra h
      exact hfree (rootsUseSquare fixed hf v (by omega))
    have h4y : 4 ≤ (chartNumber (M x)).val := by
      have heq : (chartNumber (M x)).val = mate v := by
        dsimp [mate]; rw [← hcode,chartNatMate_code]
      rw [heq]
      by_contra h
      exact hnk (rootsUseSquare fixed hf _ (by omega))
    have hc : chartTag (M x) ≠ chartTag x := fun h => hfree (hcode ▸ hS x h)
    generalize hk : M x = y at h4y hc ⊢
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      simp only [chartNumber_l,chartNumber_a,chartNumber_b,chartTag] at h4x h4y hc ⊢
    all_goals try exact (hc rfl).elim
    all_goals
      have hi := i.isLt
      have hj := j.isLt
      first
      | omega
      | have h1 : 4 + i.val < 11 := by omega
        have h2 : ¬ 11 + j.val < 11 := by omega
        simp [allowed,h1,h2] <;> done
      | have h1 : ¬ 11 + i.val < 11 := by omega
        have h2 : 4 + j.val < 11 := by omega
        simp [allowed,h1,h2]
  exact suffix_from_fixed fixed mate hInv hN' hV hF hFV hA'

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open H1Prefix.Seals

private theorem oneRoot_has_A (fixed : List (Edge Nat)) (h : fixed ∈ oneChordRoots) :
    (4,7) ∈ fixed := by
  unfold oneChordRoots at h
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,h⟩ := List.mem_map.mp h
  rw [← h]
  simp

private theorem twoRoot_has_AB (fixed : List (Edge Nat)) (h : fixed ∈ twoChordRoots) :
    (4,7) ∈ fixed ∧ (11,14) ∈ fixed := by
  unfold twoChordRoots at h
  obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨a,b⟩,hab,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨c,e⟩,hce,h⟩ := List.mem_map.mp h
  rw [← h]
  cases complementPair d
  simp

/-- Complete graph-independent normalization of the 4/7/7 chart with the
heptagons ordered so that a sole chord lies on A. -/
theorem normalize_477_ordered (m : Chart477 → Chart477)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hOut : ∀ i, 4 ≤ nOut chartTag m i)
    (hOrd : nPair chartTag m 1 1 = 0 → nPair chartTag m 2 2 = 0)
    (hA : ∀ a b, m (A7 a) = A7 b → b = a+3 ∨ a = b+3)
    (hB : ∀ a b, m (B7 a) = B7 b → b = a+3 ∨ a = b+3) :
    ∃ (e : Chart477 ≃ Chart477) (fixed sfx : List (Edge Nat)),
      fixed ∈ canonicalRoots ∧ Suffix allowed (freeFromFixed fixed) sfx ∧
      (∀ x y, chartRingAdj (e x) (e y) ↔ chartRingAdj x y) ∧
      ∀ a b, ((a,b) ∈ fixed ++ sfx ∨ (b,a) ∈ fixed ++ sfx) ↔
        a ∈ verts ∧ chartNatMate (conjugateMate e m) a = b := by
  obtain ⟨h0,a,b,ha,hb,hAA,hBB,hX,hY,hZ⟩ :=
    counts_477 chartTag m hm hn chartTag_l chartTag_a chartTag_b hOut
  have noL (x : Fin 4) : chartTag (m (L4 x)) ≠ 0 :=
    ring_no_chord_of_diag_zero chartTag m 0 h0 _ rfl
  have existsA (h : nPair chartTag m 1 1 = 2) :
      ∃ x y : Fin 7, m (A7 x) = A7 y ∧ (y = x+3 ∨ x = y+3) := by
    obtain ⟨x,y,_,hx,hy,hxy,_,_⟩ := unique_chord_of_diag_two chartTag m hm hn 1 h
    obtain ⟨i,rfl⟩ := (tagA_iff x).1 hx
    obtain ⟨j,rfl⟩ := (tagA_iff y).1 hy
    exact ⟨i,j,hxy,hA _ _ hxy⟩
  have existsB (h : nPair chartTag m 2 2 = 2) :
      ∃ x y : Fin 7, m (B7 x) = B7 y ∧ (y = x+3 ∨ x = y+3) := by
    obtain ⟨x,y,_,hx,hy,hxy,_,_⟩ := unique_chord_of_diag_two chartTag m hm hn 2 h
    obtain ⟨i,rfl⟩ := (tagB_iff x).1 hx
    obtain ⟨j,rfl⟩ := (tagB_iff y).1 hy
    exact ⟨i,j,hxy,hB _ _ hxy⟩
  by_cases ga : a = 0
  · have kA : nPair chartTag m 1 1 = 0 := by omega
    have kB : nPair chartTag m 2 2 = 0 := hOrd kA
    have kX : nPair chartTag m 0 1 = 2 := by omega
    have hc (x : Chart477) : chartTag (m x) ≠ chartTag x := by
      rcases x with i | (i | i)
      · exact noL i
      · exact ring_no_chord_of_diag_zero chartTag m 1 kA _ rfl
      · exact ring_no_chord_of_diag_zero chartTag m 2 kB _ rfl
    exact normalized_noChord_with_suffix m hm hc kX
  have kA : nPair chartTag m 1 1 = 2 := by omega
  obtain ⟨xA,yA,hMateA,hDistA⟩ := existsA kA
  by_cases gb : b = 0
  · have kX : nPair chartTag m 0 1 = 1 := by omega
    have kB : nPair chartTag m 2 2 = 0 := by omega
    obtain ⟨e,f,hf,hRing,hTag,hMate⟩ :=
      normalize_one_chord_root m hm noL kX xA yA hDistA hMateA
    have hRoot : f ∈ canonicalRoots := by simp [canonicalRoots,hf]
    obtain ⟨suf,hs,hCov⟩ := normalized_chordRoot_suffix m hm hn e hTag f hRoot hMate h0
      (Or.inr ⟨kA,oneRoot_has_A f hf⟩) (Or.inl kB)
    exact ⟨e,f,suf,hRoot,hs,hRing,hCov⟩
  · have kX : nPair chartTag m 0 1 = 2 := by omega
    have kB : nPair chartTag m 2 2 = 2 := by omega
    obtain ⟨xB,yB,hMateB,hDistB⟩ := existsB kB
    obtain ⟨e,f,hf,hRing,hTag,hMate⟩ :=
      normalize_two_chord_root m hm noL kX xA yA xB yB hDistA hDistB hMateA hMateB
    have hRoot : f ∈ canonicalRoots := by simp [canonicalRoots,hf]
    have ⟨hfA,hfB⟩ := twoRoot_has_AB f hf
    obtain ⟨suf,hs,hCov⟩ := normalized_chordRoot_suffix m hm hn e hTag f hRoot hMate h0
      (Or.inr ⟨kA,hfA⟩) (Or.inr ⟨kB,hfB⟩)
    exact ⟨e,f,suf,hRoot,hs,hRing,hCov⟩

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open Finset H1Prefix.Seals

def swap77 : Chart477 ≃ Chart477 :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)

def swapTag77 : Fin 3 ≃ Fin 3 :=
  Equiv.swap 1 2

theorem swap77_adjacency (x y : Chart477) :
    chartRingAdj (swap77 x) (swap77 y) ↔ chartRingAdj x y := by
  rcases x with i | (i | i) <;> rcases y with j | (j | j) <;> rfl

theorem swap77_tag (x : Chart477) :
    chartTag (swap77 x) = swapTag77 (chartTag x) := by
  rcases x with i | (i | i)
  · change (0 : Fin 3) = swapTag77 0
    decide +kernel
  · change (2 : Fin 3) = swapTag77 1
    decide +kernel
  · change (1 : Fin 3) = swapTag77 2
    decide +kernel

private theorem swap_nPair (m : Chart477 → Chart477) (i j : Fin 3) :
    nPair chartTag (conjugateMate swap77 m) (swapTag77 i) (swapTag77 j) =
      nPair chartTag m i j := by
  apply Finset.card_bij (fun x _ => swap77.symm x)
  · intro x hx
    have hx' : chartTag x = swapTag77 i ∧
        chartTag (conjugateMate swap77 m x) = swapTag77 j := by
      simpa [pairedVerts,ringVerts] using hx
    have htag := swap77_tag (swap77.symm x)
    rw [Equiv.apply_symm_apply] at htag
    have hi := swapTag77.injective (htag.symm.trans hx'.1)
    have hj := swapTag77.injective ((swap77_tag (m (swap77.symm x))).symm.trans hx'.2)
    simpa [pairedVerts,ringVerts] using And.intro hi hj
  · intro x _ y _ h
    exact swap77.symm.injective h
  · intro x hx
    refine ⟨swap77 x, ?_, swap77.symm_apply_apply x⟩
    simpa [pairedVerts,ringVerts,conjugateMate,swap77_tag,Equiv.symm_apply_apply,
      swapTag77.injective.eq_iff] using hx

private theorem swap_nOut (m : Chart477 → Chart477) (i : Fin 3) :
    nOut chartTag (conjugateMate swap77 m) (swapTag77 i) = nOut chartTag m i := by
  apply Finset.card_bij (fun x _ => swap77.symm x)
  · intro x hx
    have hx' : chartTag x = swapTag77 i ∧
        chartTag (conjugateMate swap77 m x) ≠ swapTag77 i := by
      simpa [outPorts,ringVerts] using hx
    have htag := swap77_tag (swap77.symm x)
    rw [Equiv.apply_symm_apply] at htag
    have hi := swapTag77.injective (htag.symm.trans hx'.1)
    have hj : chartTag (m (swap77.symm x)) ≠ i := fun h =>
      hx'.2 ((swap77_tag (m (swap77.symm x))).trans (congrArg swapTag77 h))
    simpa [outPorts,ringVerts] using And.intro hi hj
  · intro x _ y _ h
    exact swap77.symm.injective h
  · intro x hx
    refine ⟨swap77 x, ?_, swap77.symm_apply_apply x⟩
    simpa [outPorts,ringVerts,conjugateMate,swap77_tag,Equiv.symm_apply_apply,
      swapTag77.injective.eq_iff] using hx

/-- Removes the ordering premise by swapping the two heptagons when necessary. -/
theorem normalize_477_chart (m : Chart477 → Chart477)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hOut : ∀ i, 4 ≤ nOut chartTag m i)
    (hA : ∀ a b, m (A7 a) = A7 b → b = a+3 ∨ a = b+3)
    (hB : ∀ a b, m (B7 a) = B7 b → b = a+3 ∨ a = b+3) :
    ∃ (e : Chart477 ≃ Chart477) (fixed sfx : List (Edge Nat)),
      fixed ∈ canonicalRoots ∧ Suffix allowed (freeFromFixed fixed) sfx ∧
      (∀ x y, chartRingAdj (e x) (e y) ↔ chartRingAdj x y) ∧
      ∀ a b, ((a,b) ∈ fixed ++ sfx ∨ (b,a) ∈ fixed ++ sfx) ↔
        a ∈ verts ∧ chartNatMate (conjugateMate e m) a = b := by
  by_cases hord : nPair chartTag m 1 1 = 0 → nPair chartTag m 2 2 = 0
  · exact normalize_477_ordered m hm hn hOut hord hA hB
  have hz : nPair chartTag m 1 1 = 0 := by by_contra h; exact hord (fun hh => (h hh).elim)
  have hnz : nPair chartTag m 2 2 ≠ 0 := by intro h; exact hord (fun _ => h)
  let M := conjugateMate swap77 m
  have hM : Function.Involutive M := by
    intro x
    simp only [M,conjugateMate,Equiv.symm_apply_apply,hm (swap77.symm x),Equiv.apply_symm_apply]
  have hNM (x : Chart477) : M x ≠ x := by
    intro h
    exact hn (swap77.symm x) (swap77.injective (h.trans (swap77.apply_symm_apply x).symm))
  have hMOut (i : Fin 3) : 4 ≤ nOut chartTag M i := by
    obtain ⟨j,rfl⟩ := swapTag77.surjective i
    exact (swap_nOut m j).symm ▸ hOut j
  have hOne : swapTag77 2 = 1 := by decide
  have hMord : nPair chartTag M 1 1 = 0 → nPair chartTag M 2 2 = 0 := by
    intro h
    have k := swap_nPair m 2 2
    rw [hOne] at k
    exact (hnz (k.symm.trans h)).elim
  have hMA (a b : Fin 7) (h : M (A7 a) = A7 b) : b = a+3 ∨ a = b+3 :=
    hB a b (swap77.injective h)
  have hMB (a b : Fin 7) (h : M (B7 a) = B7 b) : b = a+3 ∨ a = b+3 :=
    hA a b (swap77.injective h)
  obtain ⟨e,fixed,sfx,hf,hs,hR,hC⟩ := normalize_477_ordered M hM hNM hMOut hMord hMA hMB
  refine ⟨swap77.trans e,fixed,sfx,hf,hs,?_,?_⟩
  · intro x y
    exact (hR (swap77 x) (swap77 y)).trans (swap77_adjacency x y)
  · exact hC

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cut edge has precisely one endpoint tagged as belonging to the ring. -/
def CrossesRing (tag : V → Fin 3) (i : Fin 3) (e : Sym2 V) : Prop :=
  ∃ a b : V, e = s(a,b) ∧ tag a = i ∧ tag b ≠ i

noncomputable def ringCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (tag : V → Fin 3) (i : Fin 3) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (CrossesRing tag i)

theorem outPorts_card_ringCut (G F : SimpleGraph V) [DecidableRel G.Adj]
    (tag : V → Fin 3) (mate : V → V)
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (hinside : ∀ ⦃a b⦄, F.Adj a b → tag a = tag b)
    (i : Fin 3) :
    nOut tag mate i = (ringCut G tag i).card := by
  classical
  apply Finset.card_bij (fun v _ => s(v,mate v))
  · intro v hv
    have hv' : tag v = i ∧ tag (mate v) ≠ i := by
      simpa [outPorts, ringVerts] using hv
    apply Finset.mem_filter.mpr
    exact ⟨SimpleGraph.mem_edgeFinset.mpr ((hdecomp v (mate v)).2 (Or.inr rfl)),
      ⟨v,mate v,rfl,hv'.1,hv'.2⟩⟩
  · intro v hv w hw h
    have hv' : tag v = i ∧ tag (mate v) ≠ i := by
      simpa [outPorts, ringVerts] using hv
    have hw' : tag w = i ∧ tag (mate w) ≠ i := by
      simpa [outPorts, ringVerts] using hw
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.1
    · exact (hw'.2 ((congrArg tag h.1).symm.trans hv'.1)).elim
  · intro e he
    obtain ⟨hedge, hc⟩ := Finset.mem_filter.mp he
    obtain ⟨a,b,hed,ha,hb⟩ := hc
    have hadj : G.Adj a b := by
      rw [hed] at hedge
      exact SimpleGraph.mem_edgeFinset.mp hedge
    have hm : mate a = b := by
      rcases (hdecomp a b).1 hadj with h | h
      · exact (hb ((hinside h).symm.trans ha)).elim
      · exact h
    refine ⟨a, ?_, ?_⟩
    · simpa [outPorts, ringVerts, hm] using And.intro ha hb
    · rw [hm, hed]

theorem graph_counts_477 (G F : SimpleGraph V) [DecidableRel G.Adj]
    (tag : V → Fin 3) (mate : V → V)
    (hm : Function.Involutive mate) (hn : ∀ v, mate v ≠ v)
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (hinside : ∀ ⦃a b⦄, F.Adj a b → tag a = tag b)
    (h0 : (ringVerts tag 0).card = 4) (h1 : (ringVerts tag 1).card = 7)
    (h2 : (ringVerts tag 2).card = 7)
    (hc : ∀ i, 4 ≤ (ringCut G tag i).card) :
    nPair tag mate 0 0 = 0 ∧
      ∃ a b : Nat, a ≤ 1 ∧ b ≤ 1 ∧
        nPair tag mate 1 1 = 2*a ∧ nPair tag mate 2 2 = 2*b ∧
        nPair tag mate 0 1 + a = 2+b ∧
        nPair tag mate 0 2 + b = 2+a ∧
        nPair tag mate 1 2 + a + b = 5 := by
  apply counts_477 tag mate hm hn h0 h1 h2
  intro i
  rw [outPorts_card_ringCut G F tag mate hdecomp hinside]
  exact hc i

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open SimpleGraph H1Prefix.CycleIndex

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

private theorem three_cycle_union_adj {V : Type*} [Finite V] {F : SimpleGraph V}
    {u v w : V} (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hs : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2) :
    ∀ a b, F.Adj a b ↔ p.toSubgraph.Adj a b ∨ q.toSubgraph.Adj a b ∨ r.toSubgraph.Adj a b := by
  have subEq {z : V} (s : F.Walk z z) (hC : s.IsCycle) (a : V)
      (ha : a ∈ s.toSubgraph.verts) : s.toSubgraph.neighborSet a = F.neighborSet a := by
    have hsub : s.toSubgraph.neighborSet a ⊆ F.neighborSet a := fun _ h => h.adj_sub
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [hF,hC.ncard_neighborSet_toSubgraph_eq_two (s.mem_verts_toSubgraph.mp ha)]
  intro a b
  constructor
  · intro h
    have hsp : a ∈ p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) := by rw [hs]; trivial
    rcases hsp with ha | (ha | ha)
    · left
      change b ∈ F.neighborSet a at h
      rwa [← subEq p hp a ha] at h
    · right; left
      change b ∈ F.neighborSet a at h
      rwa [← subEq q hq a ha] at h
    · right; right
      change b ∈ F.neighborSet a at h
      rwa [← subEq r hr a ha] at h
  · rintro (h | h | h) <;> exact h.adj_sub

theorem ordered_chart_477 {V : Type*} [Finite V] {F : SimpleGraph V} {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp4 : p.length = 4) (hq7 : q.length = 7) (hr7 : r.length = 7)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (hs : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2) :
    ∃ e : Chart477 ≃ V,
      (∀ x, e x ∈ p.toSubgraph.verts ↔ chartTag x = 0) ∧
      (∀ x, e x ∈ q.toSubgraph.verts ↔ chartTag x = 1) ∧
      (∀ x, e x ∈ r.toSubgraph.verts ↔ chartTag x = 2) ∧
      (∀ x y, F.Adj (e x) (e y) ↔ chartRingAdj x y) := by
  obtain ⟨a,ar,aa⟩ := orderedCycle p hp hp4 (by decide)
  obtain ⟨b,br,ba⟩ := orderedCycle q hq hq7 (by decide)
  obtain ⟨c,cr,ca⟩ := orderedCycle r hr hr7 (by decide)
  have hd : Disjoint (Set.range b) (Set.range c) := by rw [br,cr]; exact dqr
  let bc := sumEmbedding b c hd
  have hbc : Set.range bc = q.toSubgraph.verts ∪ r.toSubgraph.verts := by
    rw [sumEmbedding_range,br,cr]
  have hd2 : Disjoint (Set.range a) (Set.range bc) := by
    rw [ar,hbc]
    exact disjoint_sup_right.mpr ⟨dpq,dpr⟩
  let f := sumEmbedding a bc hd2
  have hfRange : Set.range f = Set.univ := by
    rw [sumEmbedding_range,ar,hbc,hs]
  have hfOnto : Function.Surjective f := by
    intro x
    have hx : x ∈ Set.range f := by rw [hfRange]; trivial
    exact hx
  let e : Chart477 ≃ V := Equiv.ofBijective f ⟨f.injective,hfOnto⟩
  have Pa (i : Fin 4) : a i ∈ p.toSubgraph.verts := by rw [← ar]; exact ⟨i,rfl⟩
  have Qb (i : Fin 7) : b i ∈ q.toSubgraph.verts := by rw [← br]; exact ⟨i,rfl⟩
  have Rc (i : Fin 7) : c i ∈ r.toSubgraph.verts := by rw [← cr]; exact ⟨i,rfl⟩
  have e0 (i : Fin 4) : e (L4 i) = a i := rfl
  have e1 (i : Fin 7) : e (A7 i) = b i := rfl
  have e2 (i : Fin 7) : e (B7 i) = c i := rfl
  have nPb (i : Fin 7) : b i ∉ p.toSubgraph.verts := fun h => Set.disjoint_left.mp dpq h (Qb i)
  have nPc (i : Fin 7) : c i ∉ p.toSubgraph.verts := fun h => Set.disjoint_left.mp dpr h (Rc i)
  have nQa (i : Fin 4) : a i ∉ q.toSubgraph.verts := fun h => Set.disjoint_left.mp dpq (Pa i) h
  have nQc (i : Fin 7) : c i ∉ q.toSubgraph.verts := fun h => Set.disjoint_left.mp dqr h (Rc i)
  have nRa (i : Fin 4) : a i ∉ r.toSubgraph.verts := fun h => Set.disjoint_left.mp dpr (Pa i) h
  have nRb (i : Fin 7) : b i ∉ r.toSubgraph.verts := fun h => Set.disjoint_left.mp dqr (Qb i) h
  have memP (x : Chart477) : e x ∈ p.toSubgraph.verts ↔ chartTag x = 0 := by
    rcases x with i | (i | i)
    · change a i ∈ p.toSubgraph.verts ↔ (0 : Fin 3) = 0
      exact iff_of_true (Pa i) (rfl)
    · change b i ∈ p.toSubgraph.verts ↔ (1 : Fin 3) = 0
      exact iff_of_false (nPb i) (by decide)
    · change c i ∈ p.toSubgraph.verts ↔ (2 : Fin 3) = 0
      exact iff_of_false (nPc i) (by decide)
  have memQ (x : Chart477) : e x ∈ q.toSubgraph.verts ↔ chartTag x = 1 := by
    rcases x with i | (i | i)
    · change a i ∈ q.toSubgraph.verts ↔ (0 : Fin 3) = 1
      exact iff_of_false (nQa i) (by decide)
    · change b i ∈ q.toSubgraph.verts ↔ (1 : Fin 3) = 1
      exact iff_of_true (Qb i) (rfl)
    · change c i ∈ q.toSubgraph.verts ↔ (2 : Fin 3) = 1
      exact iff_of_false (nQc i) (by decide)
  have memR (x : Chart477) : e x ∈ r.toSubgraph.verts ↔ chartTag x = 2 := by
    rcases x with i | (i | i)
    · change a i ∈ r.toSubgraph.verts ↔ (0 : Fin 3) = 2
      exact iff_of_false (nRa i) (by decide)
    · change b i ∈ r.toSubgraph.verts ↔ (1 : Fin 3) = 2
      exact iff_of_false (nRb i) (by decide)
    · change c i ∈ r.toSubgraph.verts ↔ (2 : Fin 3) = 2
      exact iff_of_true (Rc i) (rfl)
  refine ⟨e,memP,memQ,memR,?_⟩
  have fP (x y : Chart477) (hn : chartTag x ≠ 0 ∨ chartTag y ≠ 0) :
      ¬ p.toSubgraph.Adj (e x) (e y) := by
    intro h
    exact hn.elim (fun hn => hn ((memP x).1 (p.toSubgraph.edge_vert h)))
      (fun hn => hn ((memP y).1 (p.toSubgraph.edge_vert h.symm)))
  have fQ (x y : Chart477) (hn : chartTag x ≠ 1 ∨ chartTag y ≠ 1) :
      ¬ q.toSubgraph.Adj (e x) (e y) := by
    intro h
    exact hn.elim (fun hn => hn ((memQ x).1 (q.toSubgraph.edge_vert h)))
      (fun hn => hn ((memQ y).1 (q.toSubgraph.edge_vert h.symm)))
  have fR (x y : Chart477) (hn : chartTag x ≠ 2 ∨ chartTag y ≠ 2) :
      ¬ r.toSubgraph.Adj (e x) (e y) := by
    intro h
    exact hn.elim (fun hn => hn ((memR x).1 (r.toSubgraph.edge_vert h)))
      (fun hn => hn ((memR y).1 (r.toSubgraph.edge_vert h.symm)))
  intro x y
  rw [three_cycle_union_adj p q r hp hq hr hs hF]
  -- For different ring tags all three residual adjacencies are excluded;
  -- within a ring use the cycle-walk adjacency theorem.
  rcases x with i | (i | i) <;> rcases y with j | (j | j)
  · have hq' := fQ (L4 i) (L4 j) (by left; change (0 : Fin 3) ≠ 1; decide)
    have hr' := fR (L4 i) (L4 j) (by left; change (0 : Fin 3) ≠ 2; decide)
    simp only [hq',hr',or_false]
    exact aa i j
  · simp [chartRingAdj, fP (L4 i) (A7 j) (by right; change (1 : Fin 3) ≠ 0; decide),
      fQ (L4 i) (A7 j) (by left; change (0 : Fin 3) ≠ 1; decide), fR (L4 i) (A7 j) (by left; change (0 : Fin 3) ≠ 2; decide)]
  · simp [chartRingAdj, fP (L4 i) (B7 j) (by right; change (2 : Fin 3) ≠ 0; decide),
      fQ (L4 i) (B7 j) (by left; change (0 : Fin 3) ≠ 1; decide), fR (L4 i) (B7 j) (by left; change (0 : Fin 3) ≠ 2; decide)]
  · simp [chartRingAdj, fP (A7 i) (L4 j) (by left; change (1 : Fin 3) ≠ 0; decide),
      fQ (A7 i) (L4 j) (by right; change (0 : Fin 3) ≠ 1; decide), fR (A7 i) (L4 j) (by left; change (1 : Fin 3) ≠ 2; decide)]
  · have hp' := fP (A7 i) (A7 j) (by left; change (1 : Fin 3) ≠ 0; decide)
    have hr' := fR (A7 i) (A7 j) (by left; change (1 : Fin 3) ≠ 2; decide)
    simp only [hp',hr',false_or,or_false]
    exact ba i j
  · simp [chartRingAdj, fP (A7 i) (B7 j) (by left; change (1 : Fin 3) ≠ 0; decide),
      fQ (A7 i) (B7 j) (by right; change (2 : Fin 3) ≠ 1; decide), fR (A7 i) (B7 j) (by left; change (1 : Fin 3) ≠ 2; decide)]
  · simp [chartRingAdj, fP (B7 i) (L4 j) (by left; change (2 : Fin 3) ≠ 0; decide),
      fQ (B7 i) (L4 j) (by left; change (2 : Fin 3) ≠ 1; decide), fR (B7 i) (L4 j) (by right; change (0 : Fin 3) ≠ 2; decide)]
  · simp [chartRingAdj, fP (B7 i) (A7 j) (by left; change (2 : Fin 3) ≠ 0; decide),
      fQ (B7 i) (A7 j) (by left; change (2 : Fin 3) ≠ 1; decide), fR (B7 i) (A7 j) (by right; change (1 : Fin 3) ≠ 2; decide)]
  · have hp' := fP (B7 i) (B7 j) (by left; change (2 : Fin 3) ≠ 0; decide)
    have hq' := fQ (B7 i) (B7 j) (by left; change (2 : Fin 3) ≠ 1; decide)
    simp only [hp',hq',false_or]
    exact ca i j

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven

open Finset SimpleGraph H1Prefix.Seals

/-- Ordinary graph cut at a support; no cycle ownership or labeling occurs in its definition. -/
noncomputable def supportCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ a b : V, e = s(a,b) ∧ a ∈ S ∧ b ∉ S

private theorem ringCut_eq_supportCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (tag : V → Fin 3) (i : Fin 3) (S : Set V)
    (h : ∀ a, tag a = i ↔ a ∈ S) : ringCut G tag i = supportCut G S := by
  classical
  ext e
  simp only [ringCut,supportCut,Finset.mem_filter,CrossesRing,h,ne_eq]

private theorem chart_adj_same_tag {x y : Chart477} (h : chartRingAdj x y) :
    chartTag x = chartTag y := by
  rcases x with i | (i | i) <;> rcases y with j | (j | j) <;> first | rfl | exact h.elim

set_option maxHeartbeats 3000000 in
/-- End-to-end graph-to-certificate-input normalization for the complete [4,7,7] branch.
The three cut-size hypotheses state the consequences of the no-small-cyclic-cut reduction
at these three actual component supports. -/
theorem normalize_477_original {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp4 : p.length = 4) (hq7 : q.length = 7) (hr7 : r.length = 7)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (hs : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2)
    (hPcut : 4 ≤ (supportCut G p.toSubgraph.verts).card)
    (hQcut : 4 ≤ (supportCut G q.toSubgraph.verts).card)
    (hRcut : 4 ≤ (supportCut G r.toSubgraph.verts).card)
    (mate : V → V) (hm : Function.Involutive mate) (hn : ∀ x, mate x ≠ x)
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (hsep : ∀ a, ¬ F.Adj a (mate a)) (htri : G.CliqueFree 3) :
    ∃ (e : Chart477 ≃ V) (fixed sfx : List (Edge Nat)),
      fixed ∈ canonicalRoots ∧ Suffix allowed (freeFromFixed fixed) sfx ∧
      ∀ x y, G.Adj (e x) (e y) ↔
        (((chartNumber x).val,(chartNumber y).val) ∈ (rings ++ fixed) ++ sfx ∨
         ((chartNumber y).val,(chartNumber x).val) ∈ (rings ++ fixed) ++ sfx) := by
  obtain ⟨E,hpTag,hqTag,hrTag,hFadj⟩ :=
    ordered_chart_477 p q r hp hq hr hp4 hq7 hr7 dpq dpr dqr hs hF
  let m : Chart477 → Chart477 := fun x => E.symm (mate (E x))
  have eMate (x : Chart477) : E (m x) = mate (E x) := E.apply_symm_apply _
  have hM : Function.Involutive m := by
    intro x
    apply E.injective
    rw [eMate, eMate, hm]
  have hN (x : Chart477) : m x ≠ x := by
    intro h
    exact hn (E x) ((eMate x).symm.trans (congrArg E h))
  have hChart (x y : Chart477) : G.Adj (E x) (E y) ↔ chartRingAdj x y ∨ m x=y := by
    rw [hdecomp,hFadj,← eMate]
    exact or_congr Iff.rfl E.injective.eq_iff
  let T : V → Fin 3 := fun v => chartTag (E.symm v)
  have hInside {a b : V} (h : F.Adj a b) : T a = T b := by
    apply chart_adj_same_tag
    apply (hFadj (E.symm a) (E.symm b)).1
    simpa using h
  have hP (a : V) : T a = 0 ↔ a ∈ p.toSubgraph.verts := by
    simpa [T] using (hpTag (E.symm a)).symm
  have hQ (a : V) : T a = 1 ↔ a ∈ q.toSubgraph.verts := by
    simpa [T] using (hqTag (E.symm a)).symm
  have hR (a : V) : T a = 2 ↔ a ∈ r.toSubgraph.verts := by
    simpa [T] using (hrTag (E.symm a)).symm
  have outTransfer (i : Fin 3) : nOut chartTag m i = nOut T mate i := by
    apply Finset.card_bij (fun x _ => E x)
    · intro x hx
      simpa [outPorts,ringVerts,T,m] using hx
    · intro x _ y _ h
      exact E.injective h
    · intro x hx
      refine ⟨E.symm x,?_ , E.apply_symm_apply x⟩
      simpa [outPorts,ringVerts,T,m] using hx
  have hOut (i : Fin 3) : 4 ≤ nOut chartTag m i := by
    rw [outTransfer,outPorts_card_ringCut G F T mate hdecomp (fun _ _ h => hInside h)]
    fin_cases i
    · change 4 ≤ (ringCut G T 0).card
      rw [ringCut_eq_supportCut G T 0 p.toSubgraph.verts hP]
      exact hPcut
    · change 4 ≤ (ringCut G T 1).card
      rw [ringCut_eq_supportCut G T 1 q.toSubgraph.verts hQ]
      exact hQcut
    · change 4 ≤ (ringCut G T 2).card
      rw [ringCut_eq_supportCut G T 2 r.toSubgraph.verts hR]
      exact hRcut
  have illegalCommon (x y z : Chart477) (hy : m x = y)
      (hxz : chartRingAdj x z) (hyz : chartRingAdj y z) : False := by
    have a := (hChart x y).2 (Or.inr hy)
    have b := (hChart x z).2 (Or.inl hxz)
    have c := (hChart y z).2 (Or.inl hyz)
    exact (G.isIndepSet_neighborSet_of_triangleFree htri (E z)) b.symm c.symm a.ne a
  have nonring (x y : Chart477) (hy : m x = y) : ¬ chartRingAdj x y := by
    intro h
    have hh := (hFadj x y).2 h
    rw [← hy,eMate] at hh
    exact hsep (E x) hh
  have hA (a b : Fin 7) (hy : m (A7 a) = A7 b) : b = a+3 ∨ a = b+3 := by
    have hne : a ≠ b := fun h => hN (A7 a) (hy.trans ((congrArg A7 h).symm))
    rcases seven_chord_or_triangle a b hne (nonring _ _ hy) with ⟨z,haz,hbz⟩ | hh
    · exact (illegalCommon (A7 a) (A7 b) (A7 z) hy haz hbz).elim
    · exact hh
  have hB (a b : Fin 7) (hy : m (B7 a) = B7 b) : b = a+3 ∨ a = b+3 := by
    have hne : a ≠ b := fun h => hN (B7 a) (hy.trans ((congrArg B7 h).symm))
    rcases seven_chord_or_triangle a b hne (nonring _ _ hy) with ⟨z,haz,hbz⟩ | hh
    · exact (illegalCommon (B7 a) (B7 b) (B7 z) hy haz hbz).elim
    · exact hh
  obtain ⟨d,fixed,sfx,hfixed,hSuffix,hRing,hMatch⟩ := normalize_477_chart m hM hN hOut hA hB
  refine ⟨d.symm.trans E,fixed,sfx,hfixed,hSuffix,?_⟩
  intro x y
  have hr' : chartRingAdj (d.symm x) (d.symm y) ↔ chartRingAdj x y := by
    simpa only [Equiv.apply_symm_apply] using (hRing (d.symm x) (d.symm y)).symm
  have hNew : m (d.symm x) = d.symm y ↔
      chartNatMate (conjugateMate d m) (chartNumber x).val = (chartNumber y).val := by
    rw [chartNatMate_code]
    constructor
    · intro hh
      simp [conjugateMate,hh]
    · intro hh
      have hv := chartNumber.injective (Fin.ext hh)
      exact d.injective (hv.trans (d.apply_symm_apply y).symm)
  have hVert : (chartNumber x).val ∈ verts := List.mem_range.mpr (chartNumber x).isLt
  have hx := hMatch (chartNumber x).val (chartNumber y).val
  simp only [hVert,true_and] at hx
  change G.Adj (E (d.symm x)) (E (d.symm y)) ↔ _
  rw [hChart,hr',chart_has_ring_edges,hNew,←hx]
  simp only [List.mem_append]
  tauto

end H1Prefix.FourSevenSeven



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

private theorem ringRoots_loopfree : ((rings ++ canonicalRoots.flatten).all fun p =>
    p.1 != p.2) = true := by decide +kernel

private theorem suffix_loopfree {free : List Nat} {sfx : List (Edge Nat)}
    (hs : Suffix allowed free sfx) (hn : free.Nodup) : ∀ p ∈ sfx, p.1 ≠ p.2 := by
  induction hs with
  | nil => simp
  | @pair v w rest sfx hw ha hs ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro hh
      change v = w at hh
      subst w
      exact (List.nodup_cons.mp hn).1 hw
    · exact ih ((List.nodup_cons.mp hn).2.erase _) p hp

/-- Ambient [4,7,7] branch: the exact checker produces a two-member even cover. -/
theorem even_pair_477_original {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp4 : p.length = 4) (hq7 : q.length = 7) (hr7 : r.length = 7)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (hs : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2)
    (hcycle : noSmallCyclicCut G) (hcub : ∀ v, (G.neighborFinset v).card = 3)
    (mate : V → V) (hm : Function.Involutive mate) (hn : ∀ x, mate x ≠ x)
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (hsep : ∀ a, ¬ F.Adj a (mate a)) (htri : G.CliqueFree 3)
    (checker : ∀ {fixed : List (Edge Nat)}, fixed ∈ canonicalRoots →
      ∀ {m : List (Edge Nat)}, Suffix allowed (freeFromFixed fixed) m →
      ∃ col, colorProperty verts ((rings ++ fixed) ++ m) col) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  have hle : F ≤ G := fun a b h => (hdecomp a b).2 (Or.inl h)
  obtain ⟨e,f,s,hf,hmS,hAdj⟩ := normalize_477_original G F p q r hp hq hr hp4 hq7 hr7
    dpq dpr dqr hs hF (cyclic_factor_cut_lb G F hle hcycle p q hp hq dpq)
    (cyclic_factor_cut_lb G F hle hcycle q r hq hr dqr)
    (cyclic_factor_cut_lb G F hle hcycle r p hr hp dpr.symm) mate hm hn hdecomp hsep htri
  obtain ⟨c,hc⟩ := checker hf hmS
  let num : V → Nat := fun v => (chartNumber (e.symm v)).val
  have hv (v : V) : num v ∈ verts := List.mem_range.mpr (chartNumber (e.symm v)).isLt
  have hinj : Function.Injective num := fun _ _ h => e.symm.injective (chartNumber.injective (Fin.ext h))
  have hadj (a b : V) :
      G.Adj a b ↔ (num a,num b) ∈ (rings++f)++s ∨ (num b,num a) ∈ (rings++f)++s := by
    simpa only [Equiv.apply_symm_apply,num] using hAdj (e.symm a) (e.symm b)
  have hf' : ∀ i ∈ rings ++ f, i.1 ≠ i.2 := by
    intro i hi
    apply bne_iff_ne.mp
    apply List.all_eq_true.mp ringRoots_loopfree i
    rw [List.mem_append] at hi ⊢
    exact hi.imp id (fun hi => List.mem_flatten.mpr ⟨f,hf,hi⟩)
  have hl : ∀ i ∈ (rings++f)++s, i.1 ≠ i.2 := by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact hf' _ h
    · exact suffix_loopfree hmS (List.nodup_range.filter _) _ h
  obtain ⟨colors,hSym,hProper⟩ := tait_of_colorProperty_indexed G num hinj hv hadj hl hc
  exact even_pair_of_symmetric_proper G colors hSym hProper hcub

end H1Prefix.FourSevenSeven


namespace H1Prefix.FourSevenSeven
open Finset SimpleGraph H1Prefix.Seals

theorem even_pair_477_checked {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp4 : p.length = 4) (hq7 : q.length = 7) (hr7 : r.length = 7)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (hs : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2)
    (hcycle : noSmallCyclicCut G) (hcub : ∀ v, (G.neighborFinset v).card = 3)
    (mate : V → V) (hm : Function.Involutive mate) (hn : ∀ x, mate x ≠ x)
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (hsep : ∀ a, ¬ F.Adj a (mate a)) (htri : G.CliqueFree 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset :=
  even_pair_477_original G F p q r hp hq hr hp4 hq7 hr7 dpq dpr dqr hs hF
    hcycle hcub mate hm hn hdecomp hsep htri (fun {fixed} h {m} hk => canonicalRoot_colourable (fixed := fixed) h (m := m) hk)


end H1Prefix.FourSevenSeven

end

section




namespace H1Prefix.FourFourFiveFive
open SimpleGraph

abbrev Chart4455 := Sum (Fin 4) (Sum (Fin 4) (Sum (Fin 5) (Fin 5)))
abbrev Ring0 (x : Fin 4) : Chart4455 := .inl x
abbrev Ring1 (x : Fin 4) : Chart4455 := .inr (.inl x)
abbrev Ring2 (x : Fin 5) : Chart4455 := .inr (.inr (.inl x))
abbrev Ring3 (x : Fin 5) : Chart4455 := .inr (.inr (.inr x))
def Tag4455 : Chart4455 → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

def ringAdj4455 : Chart4455 → Chart4455 → Prop
  | .inl a,.inl b => b=a+1 ∨ a=b+1
  | .inr (.inl a),.inr (.inl b) => b=a+1 ∨ a=b+1
  | .inr (.inr (.inl a)),.inr (.inr (.inl b)) => b=a+1 ∨ a=b+1
  | .inr (.inr (.inr a)),.inr (.inr (.inr b)) => b=a+1 ∨ a=b+1
  | _,_ => False

instance : DecidableRel ringAdj4455 := by
  intro a b
  rcases a with a | (a | (a | a)) <;> rcases b with b | (b | (b | b)) <;>
    unfold ringAdj4455 <;> infer_instance

def number4455 : Chart4455 ≃ Fin 18 :=
  (Equiv.sumCongr (Equiv.refl (Fin 4))
    ((Equiv.sumCongr (Equiv.refl (Fin 4)) finSumFinEquiv).trans finSumFinEquiv))
    |>.trans finSumFinEquiv

def code4455 (x : Chart4455) : Nat := (number4455 x).val
def decode4455 (v : Nat) : Chart4455 := number4455.symm ⟨v%18,Nat.mod_lt _ (by decide)⟩
theorem code4455_inj : Function.Injective code4455 := fun _ _ h => number4455.injective (Fin.ext h)
@[simp] theorem decode_code4455 (x : Chart4455) : decode4455 (code4455 x) = x := by
  apply number4455.injective
  simp [decode4455,code4455,Nat.mod_eq_of_lt (number4455 x).isLt]
theorem code_decode4455 {v : Nat} (hv : v < 18) : code4455 (decode4455 v) = v := by
  simp [decode4455,code4455,Nat.mod_eq_of_lt hv]

@[simp] theorem code_Ring0 (a : Fin 4) : code4455 (Ring0 a) = a.val := rfl
@[simp] theorem code_Ring1 (a : Fin 4) : code4455 (Ring1 a) = 4+a.val := rfl
@[simp] theorem code_Ring2 (a : Fin 5) : code4455 (Ring2 a) = 8+a.val := by
  change 4+(4+a.val)=8+a.val
  omega
@[simp] theorem code_Ring3 (a : Fin 5) : code4455 (Ring3 a) = 13+a.val := by
  change 4+(4+(5+a.val))=13+a.val
  omega

theorem ringAdj4455_tag {a b : Chart4455} (h : ringAdj4455 a b) : Tag4455 a = Tag4455 b := by
  rcases a with a | (a | (a | a)) <;> rcases b with b | (b | (b | b)) <;>
    first | rfl | exact h.elim

theorem noChordSquare :
    ∀ a b : Fin 4, a ≠ b → ¬ (b=a+1 ∨ a=b+1) →
      ∃ z : Fin 4, (z=a+1 ∨ a=z+1) ∧ (z=b+1 ∨ b=z+1) := by decide +kernel

theorem noChordPentagon :
    ∀ a b : Fin 5, a ≠ b → ¬ (b=a+1 ∨ a=b+1) →
      ∃ z : Fin 5, (z=a+1 ∨ a=z+1) ∧ (z=b+1 ∨ b=z+1) := by decide +kernel

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open SimpleGraph H1Prefix.CycleIndex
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



theorem ordered_chart_4455 {V : Type*} [Finite V] {F : SimpleGraph V} {u v w x : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w) (s : F.Walk x x)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle) (hs : s.IsCycle)
    (hp4 : p.length=4) (hq4 : q.length=4) (hr5 : r.length=5) (hs5 : s.length=5)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dps : Disjoint p.toSubgraph.verts s.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (dqs : Disjoint q.toSubgraph.verts s.toSubgraph.verts)
    (drs : Disjoint r.toSubgraph.verts s.toSubgraph.verts)
    (hSpans : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ (r.toSubgraph.verts ∪ s.toSubgraph.verts)) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2) :
    ∃ E : Chart4455 ≃ V,
      (∀ z, E z ∈ p.toSubgraph.verts ↔ Tag4455 z = 0) ∧
      (∀ z, E z ∈ q.toSubgraph.verts ↔ Tag4455 z = 1) ∧
      (∀ z, E z ∈ r.toSubgraph.verts ↔ Tag4455 z = 2) ∧
      (∀ z, E z ∈ s.toSubgraph.verts ↔ Tag4455 z = 3) ∧
      ∀ a b, F.Adj (E a) (E b) ↔ ringAdj4455 a b := by
  obtain ⟨a,ar,aa⟩ := orderedCycle p hp hp4 (by decide)
  obtain ⟨b,br,ba⟩ := orderedCycle q hq hq4 (by decide)
  obtain ⟨c,cr,ca⟩ := orderedCycle r hr hr5 (by decide)
  obtain ⟨d,dr,da⟩ := orderedCycle s hs hs5 (by decide)
  have hCD : Disjoint (Set.range c) (Set.range d) := by rwa [cr,dr]
  let cd := sumEmbedding c d hCD
  have hcdR : Set.range cd = r.toSubgraph.verts ∪ s.toSubgraph.verts := by
    rw [sumEmbedding_range,cr,dr]
  have hBCD : Disjoint (Set.range b) (Set.range cd) := by
    rw [br,hcdR]
    exact disjoint_sup_right.mpr ⟨dqr,dqs⟩
  let bcd := sumEmbedding b cd hBCD
  have hbcdR : Set.range bcd =
      q.toSubgraph.verts ∪ (r.toSubgraph.verts ∪ s.toSubgraph.verts) := by rw [sumEmbedding_range,br,hcdR]
  have hABCD : Disjoint (Set.range a) (Set.range bcd) := by
    rw [ar,hbcdR]
    exact disjoint_sup_right.mpr ⟨dpq,disjoint_sup_right.mpr ⟨dpr,dps⟩⟩
  let f := sumEmbedding a bcd hABCD
  have hfR : Set.range f = Set.univ := by rw [sumEmbedding_range,ar,hbcdR,hSpans]
  have hOnto : Function.Surjective f := by
    intro v
    have hv : v ∈ Set.range f := by rw [hfR]; trivial
    exact hv
  let E : Chart4455 ≃ V := Equiv.ofBijective f ⟨f.injective,hOnto⟩
  have mem_0 (z : Fin 4) : E (Ring0 z) ∈ p.toSubgraph.verts := by
    rw [← ar]
    exact ⟨z,rfl⟩
  have mem_1 (z : Fin 4) : E (Ring1 z) ∈ q.toSubgraph.verts := by
    rw [← br]
    exact ⟨z,rfl⟩
  have mem_2 (z : Fin 5) : E (Ring2 z) ∈ r.toSubgraph.verts := by
    rw [← cr]
    exact ⟨z,rfl⟩
  have mem_3 (z : Fin 5) : E (Ring3 z) ∈ s.toSubgraph.verts := by
    rw [← dr]
    exact ⟨z,rfl⟩
  have H0 (z : Chart4455) : E z ∈ p.toSubgraph.verts ↔ Tag4455 z=0 := by
    rcases z with z | (z | (z | z))
    · exact iff_of_true (mem_0 z) rfl
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpq h (mem_1 z)) (by simp [Tag4455])
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpr h (mem_2 z)) (by simp [Tag4455])
    · exact iff_of_false (fun h => Set.disjoint_left.mp dps h (mem_3 z)) (by simp [Tag4455])
  have H1 (z : Chart4455) : E z ∈ q.toSubgraph.verts ↔ Tag4455 z=1 := by
    rcases z with z | (z | (z | z))
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpq (mem_0 z) h) (by simp [Tag4455])
    · exact iff_of_true (mem_1 z) rfl
    · exact iff_of_false (fun h => Set.disjoint_left.mp dqr h (mem_2 z)) (by simp [Tag4455])
    · exact iff_of_false (fun h => Set.disjoint_left.mp dqs h (mem_3 z)) (by simp [Tag4455])
  have H2 (z : Chart4455) : E z ∈ r.toSubgraph.verts ↔ Tag4455 z=2 := by
    rcases z with z | (z | (z | z))
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpr (mem_0 z) h) (by simp [Tag4455])
    · exact iff_of_false (fun h => Set.disjoint_left.mp dqr (mem_1 z) h) (by simp [Tag4455])
    · exact iff_of_true (mem_2 z) rfl
    · exact iff_of_false (fun h => Set.disjoint_left.mp drs h (mem_3 z)) (by simp [Tag4455])
  have H3 (z : Chart4455) : E z ∈ s.toSubgraph.verts ↔ Tag4455 z=3 := by
    rcases z with z | (z | (z | z))
    · exact iff_of_false (fun h => Set.disjoint_left.mp dps (mem_0 z) h) (by simp [Tag4455])
    · exact iff_of_false (fun h => Set.disjoint_left.mp dqs (mem_1 z) h) (by simp [Tag4455])
    · exact iff_of_false (fun h => Set.disjoint_left.mp drs (mem_2 z) h) (by simp [Tag4455])
    · exact iff_of_true (mem_3 z) rfl

  have subEq {z : V} (t : F.Walk z z) (hT : t.IsCycle) (x : V)
      (hx : x ∈ t.toSubgraph.verts) :
      t.toSubgraph.neighborSet x = F.neighborSet x := by
    have hsub : t.toSubgraph.neighborSet x ⊆ F.neighborSet x := fun _ h => h.adj_sub
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [hF,hT.ncard_neighborSet_toSubgraph_eq_two (t.mem_verts_toSubgraph.mp hx)]
  have A0 (i : Fin 4) (y : Chart4455) :
      F.Adj (E (Ring0 i)) (E y) ↔ p.toSubgraph.Adj (E (Ring0 i)) (E y) := by
    change E y ∈ F.neighborSet (E (Ring0 i)) ↔ E y ∈ p.toSubgraph.neighborSet (E (Ring0 i))
    rw [subEq p hp _ (mem_0 i)]
  have A1 (i : Fin 4) (y : Chart4455) :
      F.Adj (E (Ring1 i)) (E y) ↔ q.toSubgraph.Adj (E (Ring1 i)) (E y) := by
    change E y ∈ F.neighborSet (E (Ring1 i)) ↔ E y ∈ q.toSubgraph.neighborSet (E (Ring1 i))
    rw [subEq q hq _ (mem_1 i)]
  have A2 (i : Fin 5) (y : Chart4455) :
      F.Adj (E (Ring2 i)) (E y) ↔ r.toSubgraph.Adj (E (Ring2 i)) (E y) := by
    change E y ∈ F.neighborSet (E (Ring2 i)) ↔ E y ∈ r.toSubgraph.neighborSet (E (Ring2 i))
    rw [subEq r hr _ (mem_2 i)]
  have A3 (i : Fin 5) (y : Chart4455) :
      F.Adj (E (Ring3 i)) (E y) ↔ s.toSubgraph.Adj (E (Ring3 i)) (E y) := by
    change E y ∈ F.neighborSet (E (Ring3 i)) ↔ E y ∈ s.toSubgraph.neighborSet (E (Ring3 i))
    rw [subEq s hs _ (mem_3 i)]
  refine ⟨E,H0,H1,H2,H3,?_⟩
  intro x y
  rcases x with i | (i | (i | i)) <;> rcases y with j | (j | (j | j))
  · rw [A0]
    exact aa i j
  · rw [A0]
    exact iff_of_false (fun h => (by decide : (1:Fin 4) ≠ 0)
      ((H0 (Ring1 j)).1 (p.toSubgraph.edge_vert h.symm))) id
  · rw [A0]
    exact iff_of_false (fun h => (by decide : (2:Fin 4) ≠ 0)
      ((H0 (Ring2 j)).1 (p.toSubgraph.edge_vert h.symm))) id
  · rw [A0]
    exact iff_of_false (fun h => (by decide : (3:Fin 4) ≠ 0)
      ((H0 (Ring3 j)).1 (p.toSubgraph.edge_vert h.symm))) id
  · rw [A1]
    exact iff_of_false (fun h => (by decide : (0:Fin 4) ≠ 1)
      ((H1 (Ring0 j)).1 (q.toSubgraph.edge_vert h.symm))) id
  · rw [A1]
    exact ba i j
  · rw [A1]
    exact iff_of_false (fun h => (by decide : (2:Fin 4) ≠ 1)
      ((H1 (Ring2 j)).1 (q.toSubgraph.edge_vert h.symm))) id
  · rw [A1]
    exact iff_of_false (fun h => (by decide : (3:Fin 4) ≠ 1)
      ((H1 (Ring3 j)).1 (q.toSubgraph.edge_vert h.symm))) id
  · rw [A2]
    exact iff_of_false (fun h => (by decide : (0:Fin 4) ≠ 2)
      ((H2 (Ring0 j)).1 (r.toSubgraph.edge_vert h.symm))) id
  · rw [A2]
    exact iff_of_false (fun h => (by decide : (1:Fin 4) ≠ 2)
      ((H2 (Ring1 j)).1 (r.toSubgraph.edge_vert h.symm))) id
  · rw [A2]
    exact ca i j
  · rw [A2]
    exact iff_of_false (fun h => (by decide : (3:Fin 4) ≠ 2)
      ((H2 (Ring3 j)).1 (r.toSubgraph.edge_vert h.symm))) id
  · rw [A3]
    exact iff_of_false (fun h => (by decide : (0:Fin 4) ≠ 3)
      ((H3 (Ring0 j)).1 (s.toSubgraph.edge_vert h.symm))) id
  · rw [A3]
    exact iff_of_false (fun h => (by decide : (1:Fin 4) ≠ 3)
      ((H3 (Ring1 j)).1 (s.toSubgraph.edge_vert h.symm))) id
  · rw [A3]
    exact iff_of_false (fun h => (by decide : (2:Fin 4) ≠ 3)
      ((H3 (Ring2 j)).1 (s.toSubgraph.edge_vert h.symm))) id
  · rw [A3]
    exact da i j

end H1Prefix.FourFourFiveFive

namespace H1Prefix.FourFourFiveFive

def D4455 {n : Nat} [NeZero n] (a : Fin n) (rev : Bool) : Fin n ≃ Fin n where
  toFun x := if rev then a-x else a+x
  invFun x := if rev then a-x else x-a
  left_inv x := by cases rev <;> simp
  right_inv x := by cases rev <;> simp

def moveChart4455 (a b : Fin 4) (u v : Fin 5) (ra rb rc rd : Bool) : Chart4455 ≃ Chart4455 :=
  Equiv.sumCongr (D4455 a ra)
    (Equiv.sumCongr (D4455 b rb) (Equiv.sumCongr (D4455 u rc) (D4455 v rd)))

private theorem d4Ring : ∀ (a : Fin 4) (r : Bool) (x y : Fin 4),
    let d := D4455 a r
    (d y=d x+1 ∨ d x=d y+1) ↔ (y=x+1 ∨ x=y+1) := by decide +kernel
private theorem d5Ring : ∀ (a : Fin 5) (r : Bool) (x y : Fin 5),
    let d := D4455 a r
    (d y=d x+1 ∨ d x=d y+1) ↔ (y=x+1 ∨ x=y+1) := by decide +kernel

theorem moveChart4455_ring (a b : Fin 4) (u v : Fin 5) (ra rb rc rd : Bool) (x y : Chart4455) :
    let d := moveChart4455 a b u v ra rb rc rd
    ringAdj4455 (d x) (d y) ↔ ringAdj4455 x y := by
  rcases x with i | (i | (i | i)) <;> rcases y with j | (j | (j | j)) <;> try rfl
  · exact d4Ring a ra i j
  · exact d4Ring b rb i j
  · exact d5Ring u rc i j
  · exact d5Ring v rd i j

theorem moveChart4455_tag (a b : Fin 4) (u v : Fin 5) (ra rb rc rd : Bool) (x : Chart4455) :
    Tag4455 (moveChart4455 a b u v ra rb rc rd x) = Tag4455 x := by
  rcases x with i | (i | (i | i)) <;> rfl

def small4455Map (f : Fin 4) : Fin 4 → Fin 5 :=
  fun i => match f.val with
  | 0 => ([1,2,3,4] : List (Fin 5))[i.val]!
  | 1 => ([1,2,4,3] : List (Fin 5))[i.val]!
  | _ => ([1,3,2,4] : List (Fin 5))[i.val]!

theorem firstOrbit4455_shape :
    ∀ p : Fin 4 → Fin 5, (∀ i, p i ≠ 0) → (∀ i j, p i = p j → i=j) →
      ∃ a : Fin 4, ∃ ra rd : Bool, ∃ f : Fin 3,
        ∀ i, p (D4455 a ra i) = (if rd then -small4455Map (Fin.castLE (by decide) f) i
          else small4455Map (Fin.castLE (by decide) f) i) := by
  decide +kernel

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open SimpleGraph

/-- In a triangle-free ambient graph, a matching disjoint from this factor has no in-ring chord. -/
theorem matching4455_chordless {V : Type*} (G : SimpleGraph V) (E : Chart4455 ≃ V)
    (m : Chart4455 → Chart4455) (hn : ∀ x, m x ≠ x)
    (htri : G.CliqueFree 3)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj4455 x y ∨ m x=y)
    (hsep : ∀ x, ¬ ringAdj4455 x (m x)) :
    ∀ x, Tag4455 x ≠ Tag4455 (m x) := by
  have noCommon (x y z : Chart4455) (hxy : m x=y) (hxz : ringAdj4455 x z)
      (hyz : ringAdj4455 y z) : False := by
    have a := (hG x y).2 (Or.inr hxy)
    have b := (hG x z).2 (Or.inl hxz)
    have c := (hG y z).2 (Or.inl hyz)
    exact (G.isIndepSet_neighborSet_of_triangleFree htri (E z)) b.symm c.symm a.ne a
  intro x hh
  cases hY : m x with
  | inl y =>
    rcases x with x | (x | (x | x))
    · have hne : x ≠ y := fun h => hn _ (hY.trans (congrArg Ring0 h).symm)
      have hnr := hsep (Ring0 x)
      rw [hY] at hnr
      obtain ⟨z,hxz,hyz⟩ := noChordSquare x y hne hnr
      exact noCommon (Ring0 x) (Ring0 y) (Ring0 z) hY hxz hyz
    · simp [Tag4455,hY] at hh
    · simp [Tag4455,hY] at hh
    · simp [Tag4455,hY] at hh
  | inr y =>
    rcases y with y | (y | y)
    · rcases x with x | (x | (x | x))
      · simp [Tag4455,hY] at hh
      · have hne : x ≠ y := fun h => hn _ (hY.trans (congrArg Ring1 h).symm)
        have hnr := hsep (Ring1 x)
        rw [hY] at hnr
        obtain ⟨z,hxz,hyz⟩ := noChordSquare x y hne hnr
        exact noCommon (Ring1 x) (Ring1 y) (Ring1 z) hY hxz hyz
      · simp [Tag4455,hY] at hh
      · simp [Tag4455,hY] at hh
    · rcases x with x | (x | (x | x))
      · simp [Tag4455,hY] at hh
      · simp [Tag4455,hY] at hh
      · have hne : x ≠ y := fun h => hn _ (hY.trans (congrArg Ring2 h).symm)
        have hnr := hsep (Ring2 x)
        rw [hY] at hnr
        obtain ⟨z,hxz,hyz⟩ := noChordPentagon x y hne hnr
        exact noCommon (Ring2 x) (Ring2 y) (Ring2 z) hY hxz hyz
      · simp [Tag4455,hY] at hh
    · rcases x with x | (x | (x | x))
      · simp [Tag4455,hY] at hh
      · simp [Tag4455,hY] at hh
      · simp [Tag4455,hY] at hh
      · have hne : x ≠ y := fun h => hn _ (hY.trans (congrArg Ring3 h).symm)
        have hnr := hsep (Ring3 x)
        rw [hY] at hnr
        obtain ⟨z,hxz,hyz⟩ := noChordPentagon x y hne hnr
        exact noCommon (Ring3 x) (Ring3 y) (Ring3 z) hY hxz hyz


end H1Prefix.FourFourFiveFive

namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals
def mate4455 (m : Chart4455 → Chart4455) (v : Nat) : Nat :=
  if v < 18 then code4455 (m (decode4455 v)) else
    if v % 2 = 0 then v+1 else v-1

theorem mate4455_code (m : Chart4455 → Chart4455) (x : Chart4455) :
    mate4455 m (code4455 x) = code4455 (m x) := by
  simp [mate4455,show code4455 x < 18 from (number4455 x).isLt]

theorem mate4455_props (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x) :
    Function.Involutive (mate4455 m) ∧ (∀ v, mate4455 m v ≠ v) ∧
      ∀ v ∈ verts, mate4455 m v ∈ verts := by
  have hdr (v : Nat) (hv : v < 18) : ∃ x, code4455 x = v := ⟨decode4455 v,code_decode4455 hv⟩
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases hv : v < 18
    · obtain ⟨x,rfl⟩ := hdr v hv
      rw [mate4455_code,mate4455_code,hm x]
    · by_cases he : v%2=0
      · have h' : ¬ v+1 < 18 := by omega
        have h'' : (v+1)%2 ≠ 0 := by omega
        have hh : mate4455 m v = v+1 := by simp [mate4455,hv,he]
        rw [hh, mate4455,if_neg h',if_neg h'']
        omega
      · have h' : ¬ v-1 < 18 := by omega
        have h'' : (v-1)%2 = 0 := by omega
        have hh : mate4455 m v = v-1 := by simp [mate4455,hv,he]
        rw [hh, mate4455,if_neg h',if_pos h'']
        omega
  · intro v
    by_cases hv : v < 18
    · obtain ⟨x,rfl⟩ := hdr v hv
      exact fun h => hn x (code4455_inj ((mate4455_code m x).symm.trans h))
    · by_cases he : v%2=0
      · rw [mate4455,if_neg hv,if_pos he]; omega
      · rw [mate4455,if_neg hv,if_neg he]; omega
  · intro v hv
    obtain ⟨x,rfl⟩ := hdr v (List.mem_range.mp hv)
    rw [mate4455_code]
    exact List.mem_range.mpr (number4455 (m x)).isLt


end H1Prefix.FourFourFiveFive
namespace H1Prefix.FourFourFiveFive

open H1Prefix.Seals

def freeFromFixed (fixed : List (Edge Nat)) : List Nat :=
  verts.filter fun v => !(fixed.any fun p => v == p.1 || v == p.2)

def inFixed4455 (v : Nat) (fixed : List (Edge Nat)) : Prop :=
  ∃ a b : Nat, (a,b) ∈ fixed ∧ (v = a ∨ v = b)

private theorem free_iff (fixed : List (Edge Nat)) (v : Nat) :
    v ∈ freeFromFixed fixed ↔ v ∈ verts ∧ ¬ inFixed4455 v fixed := by
  simp only [freeFromFixed, List.mem_filter]
  have hA : (fixed.any (fun p => v == p.1 || v == p.2)) = true ↔ inFixed4455 v fixed := by
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, inFixed4455]
    constructor
    · rintro ⟨⟨a,b⟩,h,e⟩
      exact ⟨a,b,h,e⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨(a,b),h,e⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hA]

theorem suffix_from_fixed4455 (fixed : List (Edge Nat)) (mate : Nat → Nat)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (hV : ∀ v ∈ verts, mate v ∈ verts)
    (hF : ∀ a b, (a,b) ∈ fixed → mate a = b)
    (hFV : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hA : ∀ v ∈ verts, ¬ inFixed4455 v fixed → allowed v (mate v) = true) :
    ∃ m : List (Edge Nat), Suffix allowed (freeFromFixed fixed) m ∧
      ∀ a b, ((a,b) ∈ fixed ++ m ∨ (b,a) ∈ fixed ++ m) ↔ a ∈ verts ∧ mate a = b := by
  have hFC (v : Nat) (h : inFixed4455 v fixed) : inFixed4455 (mate v) fixed := by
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
    by_cases hf : inFixed4455 a fixed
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

end H1Prefix.FourFourFiveFive

namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

def conj4455 (e : Chart4455 ≃ Chart4455) (m : Chart4455 → Chart4455) (x : Chart4455) :=
  e.symm (m (e x))

/-- The orbit classification only owes a legal fixed-prefix list, not a suffix enumeration. -/
theorem normalize_fixed4455 (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (e : Chart4455 ≃ Chart4455) (fixed : List (Edge Nat))
    (hV : ∀ a b, (a,b) ∈ fixed → a < 18 ∧ b < 18)
    (hF : ∀ a b, (a,b) ∈ fixed → m (e (decode4455 a)) = e (decode4455 b))
    (hAllow : ∀ x y, m (e x) = e y → allowed (code4455 x) (code4455 y) = true) :
    ∃ sfx : List (Edge Nat), Suffix allowed (freeFromFixed fixed) sfx ∧
      ∀ x y, m (e x) = e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ sfx ∨
        (code4455 y,code4455 x) ∈ fixed ++ sfx := by
  let d := conj4455 e m
  have d_apply (x : Chart4455) : e (d x) = m (e x) := e.apply_symm_apply _
  have d_invol : Function.Involutive d := by
    intro x
    exact e.injective (by rw [d_apply,d_apply,hm])
  have d_ne (x : Chart4455) : d x ≠ x := by
    intro hh
    exact hn (e x) ((d_apply x).symm.trans (congrArg e hh))
  obtain ⟨hmD,hnD,hvD⟩ := mate4455_props d d_invol d_ne
  have fixedRange (u v : Nat) (h : (u,v) ∈ fixed) : u ∈ verts ∧ v ∈ verts :=
    ⟨List.mem_range.mpr (hV u v h).1,List.mem_range.mpr (hV u v h).2⟩
  have fixedMate (u v : Nat) (h : (u,v) ∈ fixed) : mate4455 d u = v := by
    have hdu : d (decode4455 u) = decode4455 v :=
      e.injective ((d_apply _).trans (hF u v h))
    rw [← code_decode4455 (hV u v h).1,mate4455_code,hdu,code_decode4455 (hV u v h).2]
  have hAllowed (u : Nat) (hu : u ∈ verts) (hf : ¬ inFixed4455 u fixed) :
      allowed u (mate4455 d u) = true := by
    obtain ⟨x,rfl⟩ : ∃ x, code4455 x = u := ⟨decode4455 u,code_decode4455 (List.mem_range.mp hu)⟩
    rw [mate4455_code]
    exact hAllow x (d x) (d_apply x).symm
  obtain ⟨sfx,hS,hxs⟩ := suffix_from_fixed4455 fixed (mate4455 d) hmD hnD hvD fixedMate fixedRange hAllowed
  refine ⟨sfx,hS,?_⟩
  intro x y
  rw [hxs,mate4455_code,code4455_inj.eq_iff]
  have hv : code4455 x ∈ verts := List.mem_range.mpr (number4455 x).isLt
  simp only [hv,true_and]
  exact ⟨fun h => e.injective ((d_apply x).trans h),
    fun h => (d_apply x).symm.trans (congrArg e h)⟩

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

def smallest4455fixed (f : Fin 3) : List (Edge Nat) :=
  [(8,13)] ++ (List.ofFn fun i : Fin 4 =>
    (i.val,13+(small4455Map (Fin.castLE (by decide) f) i).val))

theorem tag4455_allowed : ∀ x y, Tag4455 x ≠ Tag4455 y →
    allowed (code4455 x) (code4455 y) = true := by decide +kernel

private theorem B4455 (f : Fin 3) : ∀ a b, (a,b) ∈ smallest4455fixed f → a<18 ∧ b<18 := by
  have h : ∀ f : Fin 3,
      (smallest4455fixed f).all (fun (a,b) => a<18 && b<18) = true := by decide +kernel
  intro a b hm
  have q := List.all_eq_true.mp (h f) (a,b) hm
  simpa using q

theorem smallest4455_dispatch (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (u v : Fin 5) (hbridge : m (Ring2 u) = Ring3 v)
    (hBundle : ∀ a : Fin 4, ∃ b : Fin 5, m (Ring0 a) = Ring3 b) :
    ∃ (e : Chart4455 ≃ Chart4455) (f : Fin 3) (ss : List (Edge Nat)),
      Suffix allowed (freeFromFixed (smallest4455fixed f)) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ smallest4455fixed f ++ ss ∨
        (code4455 y,code4455 x) ∈ smallest4455fixed f ++ ss := by
  classical
  let p : Fin 4 → Fin 5 := fun a => Classical.choose (hBundle a) - v
  have hp (a : Fin 4) : m (Ring0 a)=Ring3 (v+p a) := by
    change m (Ring0 a)=Ring3 (v+(Classical.choose (hBundle a)-v))
    rw [add_comm v,sub_add_cancel]
    exact Classical.choose_spec (hBundle a)
  have hne (a : Fin 4) : p a ≠ 0 := by
    intro h
    have hh := hp a
    rw [h,add_zero] at hh
    have eg : Ring0 a = Ring2 u := hm.injective (hh.trans hbridge.symm)
    cases eg
  have hpinj (a b : Fin 4) (h : p a=p b) : a=b := by
    have hh := hp a
    rw [h] at hh
    exact Sum.inl.inj (hm.injective (hh.trans (hp b).symm))
  obtain ⟨a,ra,rd,f,hf⟩ := firstOrbit4455_shape p hne hpinj
  let e := moveChart4455 a 0 u v ra false false rd
  have hmF (i j : Nat) (h : (i,j) ∈ smallest4455fixed f) :
      m (e (decode4455 i)) = e (decode4455 j) := by
    simp only [smallest4455fixed,List.singleton_append,List.mem_cons] at h
    rcases h with h|h
    · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
      have hi : decode4455 8 = Ring2 0 := rfl
      have hj : decode4455 13 = Ring3 0 := rfl
      rw [hi,hj]
      change m (Ring2 (u+0)) = Ring3 (if rd then v-0 else v+0)
      simpa using hbridge
    · obtain ⟨i',hi'⟩ := List.mem_ofFn.mp h
      obtain ⟨ri,rj⟩ := Prod.mk.inj hi'
      let b := small4455Map (Fin.castLE (by decide) f) i'
      have hi : decode4455 i = Ring0 i' := by
        change i'.val = i at ri
        rw [← ri]
        exact decode_code4455 (Ring0 i')
      have hj : decode4455 j = Ring3 b := by
        change 13+b.val = j at rj
        rw [← rj]
        simpa using decode_code4455 (Ring3 b)
      rw [hi,hj]
      change m (Ring0 (D4455 a ra i')) = Ring3 (if rd then v-b else v+b)
      rw [hp,hf]
      cases rd <;> simp [sub_eq_add_neg,b]
  have hAllowed (x y : Chart4455) (h : m (e x)=e y) : allowed (code4455 x) (code4455 y) = true := by
    have h' := hTag (e x)
    rw [h,moveChart4455_tag,moveChart4455_tag] at h'
    exact tag4455_allowed x y h'
  obtain ⟨ss,hs,he⟩ := normalize_fixed4455 m hm hn e _ (B4455 f) hmF hAllowed
  exact ⟨e,f,ss,hs,moveChart4455_ring _ _ _ _ _ _ _ _,he⟩

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open Finset SimpleGraph
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)

def crossPorts4455 (m : Chart4455 → Chart4455) (side : Fin 4 → Bool) : Finset Chart4455 :=
  univ.filter fun x => side (Tag4455 x)=true ∧ side (Tag4455 (m x))=false

set_option maxHeartbeats 2000000 in
theorem crossPorts4455_eq_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Chart4455 ≃ V)
    (m : Chart4455 → Chart4455) (side : Fin 4 → Bool)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj4455 x y ∨ m x=y) :
    (crossPorts4455 m side).card =
      (supportCut G {x | side (Tag4455 (E.symm x)) = true}).card := by
  classical
  have memP (x : Chart4455) : x ∈ crossPorts4455 m side ↔
    side (Tag4455 x)=true ∧ side (Tag4455 (m x))=false := by simp [crossPorts4455]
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
    have hx : side (Tag4455 x) = true := by simpa using hu
    have hy : side (Tag4455 y) = false := by simpa using hv
    have hadj : G.Adj (E x) (E y) := by rw [hpair] at hZ; exact SimpleGraph.mem_edgeFinset.mp hZ
    have hm : m x=y := ((hG x y).1 hadj).resolve_left (fun h => by
      have ht := ringAdj4455_tag h
      rw [ht,hy] at hx
      cases hx)
    exact ⟨x,(memP _).2 ⟨hx,by rwa [hm]⟩,by rw [hm,hpair]⟩

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open Finset

def tagPart (i : Fin 4) : Finset Chart4455 :=
  univ.filter fun x => Tag4455 x=i

def pairPart (m : Chart4455 → Chart4455) (i j : Fin 4) : Finset Chart4455 :=
  (tagPart i).filter fun x => Tag4455 (m x)=j

def pair4455 (m : Chart4455 → Chart4455) (i j : Fin 4) : Nat := (pairPart m i j).card

theorem tagPart_card : ∀ i : Fin 4, (tagPart i).card = if i<2 then 4 else 5 := by decide +kernel

theorem pair4455_symm (m : Chart4455 → Chart4455) (hm : Function.Involutive m) (i j : Fin 4) :
    pair4455 m i j = pair4455 m j i := by
  apply Finset.card_bij (fun v _ => m v)
  · intro v h
    simp [pairPart,tagPart] at h ⊢
    exact ⟨h.2, (congrArg Tag4455 (hm v)).trans h.1⟩
  · intro v hv u hu h
    exact hm.injective h
  · intro v h
    refine ⟨m v, ?_, hm v⟩
    simp [pairPart,tagPart] at h ⊢
    exact ⟨h.2, (congrArg Tag4455 (hm v)).trans h.1⟩

theorem pair4455_diag (m : Chart4455 → Chart4455)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x)) (i : Fin 4) :
    pair4455 m i i = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h : Tag4455 x=i ∧ Tag4455 (m x)=i := by simpa [tagPart,pairPart] using hx
  exact hTag x (h.1.trans h.2.symm)

private theorem pairPart_disjoint (m : Chart4455 → Chart4455)
    (i j k l : Fin 4) (h : i ≠ k ∨ j ≠ l) :
    Disjoint (pairPart m i j) (pairPart m k l) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
  exact h.elim (fun ne => ne (hx.1.symm.trans hy.1)) (fun ne => ne (hx.2.symm.trans hy.2))

theorem pair4455_row (m : Chart4455 → Chart4455) (i : Fin 4) :
    pair4455 m i 0 + pair4455 m i 1 + pair4455 m i 2 + pair4455 m i 3 = if i<2 then 4 else 5 := by
  let A := pairPart m i 0
  let B := pairPart m i 1
  let C := pairPart m i 2
  let D := pairPart m i 3
  have hAB : Disjoint A B := pairPart_disjoint m _ _ _ _ (Or.inr (by decide))
  have hABC : Disjoint (A ∪ B) C := by
    exact disjoint_sup_left.mpr ⟨pairPart_disjoint m _ _ _ _ (Or.inr (by decide)),
      pairPart_disjoint m _ _ _ _ (Or.inr (by decide))⟩
  have hABCD : Disjoint ((A ∪ B) ∪ C) D := by
    exact disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨
      pairPart_disjoint m _ _ _ _ (Or.inr (by decide)),pairPart_disjoint m _ _ _ _ (Or.inr (by decide))⟩,
      pairPart_disjoint m _ _ _ _ (Or.inr (by decide))⟩
  have decomp : ((A ∪ B) ∪ C) ∪ D = tagPart i := by
    ext v
    have ht : ∀ z : Fin 4, z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by decide +kernel
    have H := ht (Tag4455 (m v))
    simp only [A,B,C,D,pairPart,tagPart,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  change A.card + B.card + C.card + D.card = _
  rw [← Finset.card_union_of_disjoint hAB,← Finset.card_union_of_disjoint hABC,
    ← Finset.card_union_of_disjoint hABCD,decomp,tagPart_card]

def squares4455 (i : Fin 4) : Bool := decide (i=0 ∨ i=1)
def mixed4455 (i : Fin 4) : Bool := decide (i=0 ∨ i=3)
def mixedAlt4455 (i : Fin 4) : Bool := decide (i=0 ∨ i=2)

theorem cross_squares4455 (m : Chart4455 → Chart4455) :
    (crossPorts4455 m squares4455).card = pair4455 m 0 2 + pair4455 m 0 3 + pair4455 m 1 2 + pair4455 m 1 3 := by
  let A := pairPart m 0 2
  let B := pairPart m 0 3
  let C := pairPart m 1 2
  let D := pairPart m 1 3
  have h1 : Disjoint (A) B := pairPart_disjoint m _ _ _ _ (Or.inr (by decide))
  have h2 : Disjoint (A ∪ B) C := disjoint_sup_left.mpr ⟨pairPart_disjoint m _ _ _ _ (Or.inl (by decide)),pairPart_disjoint m _ _ _ _ (Or.inl (by decide))⟩
  have h3 : Disjoint (A ∪ B ∪ C) D := disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨pairPart_disjoint m _ _ _ _ (Or.inl (by decide)),pairPart_disjoint m _ _ _ _ (Or.inl (by decide))⟩,pairPart_disjoint m _ _ _ _ (Or.inr (by decide))⟩
  have decomp : ((A ∪ B) ∪ C) ∪ D = crossPorts4455 m squares4455 := by
    ext v
    simp only [A,B,C,D,pairPart,tagPart,crossPorts4455,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    have h : ∀ x y : Fin 4, (x=0 ∧ y=2 ∨ x=0 ∧ y=3 ∨ x=1 ∧ y=2 ∨ x=1 ∧ y=3) ↔
        (squares4455 x = true ∧ squares4455 y = false) := by decide +kernel
    simpa only [or_assoc] using h (Tag4455 v) (Tag4455 (m v))
  change _ = A.card + B.card + C.card + D.card
  rw [← Finset.card_union_of_disjoint h1,← Finset.card_union_of_disjoint h2,
    ← Finset.card_union_of_disjoint h3,decomp]

theorem cross_mixed4455 (m : Chart4455 → Chart4455) :
    (crossPorts4455 m mixed4455).card = pair4455 m 0 1 + pair4455 m 0 2 + pair4455 m 3 1 + pair4455 m 3 2 := by
  let A := pairPart m 0 1
  let B := pairPart m 0 2
  let C := pairPart m 3 1
  let D := pairPart m 3 2
  have h1 : Disjoint (A) B := pairPart_disjoint m _ _ _ _ (Or.inr (by decide))
  have h2 : Disjoint (A ∪ B) C := disjoint_sup_left.mpr ⟨pairPart_disjoint m _ _ _ _ (Or.inl (by decide)),pairPart_disjoint m _ _ _ _ (Or.inl (by decide))⟩
  have h3 : Disjoint (A ∪ B ∪ C) D := disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨pairPart_disjoint m _ _ _ _ (Or.inl (by decide)),pairPart_disjoint m _ _ _ _ (Or.inl (by decide))⟩,pairPart_disjoint m _ _ _ _ (Or.inr (by decide))⟩
  have decomp : ((A ∪ B) ∪ C) ∪ D = crossPorts4455 m mixed4455 := by
    ext v
    simp only [A,B,C,D,pairPart,tagPart,crossPorts4455,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    have h : ∀ x y : Fin 4, (x=0 ∧ y=1 ∨ x=0 ∧ y=2 ∨ x=3 ∧ y=1 ∨ x=3 ∧ y=2) ↔
        (mixed4455 x = true ∧ mixed4455 y = false) := by decide +kernel
    simpa only [or_assoc] using h (Tag4455 v) (Tag4455 (m v))
  change _ = A.card + B.card + C.card + D.card
  rw [← Finset.card_union_of_disjoint h1,← Finset.card_union_of_disjoint h2,
    ← Finset.card_union_of_disjoint h3,decomp]

theorem cross_mixedAlt4455 (m : Chart4455 → Chart4455) :
    (crossPorts4455 m mixedAlt4455).card = pair4455 m 0 1 + pair4455 m 0 3 + pair4455 m 2 1 + pair4455 m 2 3 := by
  let A := pairPart m 0 1
  let B := pairPart m 0 3
  let C := pairPart m 2 1
  let D := pairPart m 2 3
  have h1 : Disjoint (A) B := pairPart_disjoint m _ _ _ _ (Or.inr (by decide))
  have h2 : Disjoint (A ∪ B) C := disjoint_sup_left.mpr ⟨pairPart_disjoint m _ _ _ _ (Or.inl (by decide)),pairPart_disjoint m _ _ _ _ (Or.inl (by decide))⟩
  have h3 : Disjoint (A ∪ B ∪ C) D := disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨pairPart_disjoint m _ _ _ _ (Or.inl (by decide)),pairPart_disjoint m _ _ _ _ (Or.inl (by decide))⟩,pairPart_disjoint m _ _ _ _ (Or.inr (by decide))⟩
  have decomp : ((A ∪ B) ∪ C) ∪ D = crossPorts4455 m mixedAlt4455 := by
    ext v
    simp only [A,B,C,D,pairPart,tagPart,crossPorts4455,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    have h : ∀ x y : Fin 4, (x=0 ∧ y=1 ∨ x=0 ∧ y=3 ∨ x=2 ∧ y=1 ∨ x=2 ∧ y=3) ↔
        (mixedAlt4455 x = true ∧ mixedAlt4455 y = false) := by decide +kernel
    simpa only [or_assoc] using h (Tag4455 v) (Tag4455 (m v))
  change _ = A.card + B.card + C.card + D.card
  rw [← Finset.card_union_of_disjoint h1,← Finset.card_union_of_disjoint h2,
    ← Finset.card_union_of_disjoint h3,decomp]


theorem two_cut_shape4455 (m : Chart4455 → Chart4455) (hm : Function.Involutive m)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (hSq : 4 ≤ (crossPorts4455 m squares4455).card)
    (hMix : 4 ≤ (crossPorts4455 m mixed4455).card)
    (hAlt : 4 ≤ (crossPorts4455 m mixedAlt4455).card) :
    let x := pair4455 m 0 1
    let z := min (pair4455 m 0 2) (pair4455 m 0 3)
    (x=0 ∧ z=2) ∨ (x=1 ∧ z=1) ∨ (x=2 ∧ (z=0 ∨ z=1)) := by
  dsimp
  have h₀ := pair4455_row m 0
  have h₁ := pair4455_row m 1
  have h₂ := pair4455_row m 2
  have h₃ := pair4455_row m 3
  have s01 := pair4455_symm m hm 0 1
  have s02 := pair4455_symm m hm 0 2
  have s03 := pair4455_symm m hm 0 3
  have s12 := pair4455_symm m hm 1 2
  have s13 := pair4455_symm m hm 1 3
  have s23 := pair4455_symm m hm 2 3
  simp only [pair4455_diag m hTag] at h₀ h₁ h₂ h₃
  change 0 + pair4455 m 0 1 + pair4455 m 0 2 + pair4455 m 0 3 = 4 at h₀
  change pair4455 m 1 0 + 0 + pair4455 m 1 2 + pair4455 m 1 3 = 4 at h₁
  change pair4455 m 2 0 + pair4455 m 2 1 + 0 + pair4455 m 2 3 = 5 at h₂
  change pair4455 m 3 0 + pair4455 m 3 1 + pair4455 m 3 2 + 0 = 5 at h₃
  rw [cross_squares4455] at hSq
  rw [cross_mixed4455] at hMix
  rw [cross_mixedAlt4455] at hAlt
  by_cases hz : pair4455 m 0 2 ≤ pair4455 m 0 3
  · rw [min_eq_left hz]
    omega
  · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hz))]
    omega

end H1Prefix.FourFourFiveFive

namespace H1Prefix.FourFourFiveFive
open SimpleGraph
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)
set_option maxHeartbeats 2000000 in
theorem ambient4455_four_cases {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w x : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w) (s : F.Walk x x)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle) (hs : s.IsCycle)
    (hp4 : p.length=4) (hq4 : q.length=4) (hr5 : r.length=5) (hs5 : s.length=5)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dps : Disjoint p.toSubgraph.verts s.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (dqs : Disjoint q.toSubgraph.verts s.toSubgraph.verts)
    (drs : Disjoint r.toSubgraph.verts s.toSubgraph.verts)
    (hSpans : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ (r.toSubgraph.verts ∪ s.toSubgraph.verts)) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2)
    (hCyc : noSmallCyclicCut G)
    (mate : V → V) (hm : Function.Involutive mate)
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a=b)
    (hn : ∀ x, mate x ≠ x) (hsep : ∀ a, ¬ F.Adj a (mate a)) (htri : G.CliqueFree 3) :
    ∃ (E : Chart4455 ≃ V) (m : Chart4455 → Chart4455),
      Function.Involutive m ∧ (∀ x, m x ≠ x) ∧
      (∀ x, Tag4455 x ≠ Tag4455 (m x)) ∧
      (∀ a b, G.Adj (E a) (E b) ↔ ringAdj4455 a b ∨ m a=b) ∧
      let x := pair4455 m 0 1
      let z := min (pair4455 m 0 2) (pair4455 m 0 3)
      (x=0 ∧ z=2) ∨ (x=1 ∧ z=1) ∨ (x=2 ∧ (z=0 ∨ z=1)) := by
  obtain ⟨E,hP,hQ,hR,hS,hRings⟩ :=
    ordered_chart_4455 p q r s hp hq hr hs hp4 hq4 hr5 hs5 dpq dpr dps dqr dqs drs hSpans hF
  let m := fun a => E.symm (mate (E a))
  have em (a : Chart4455) : E (m a) = mate (E a) := E.apply_symm_apply _
  have hM : Function.Involutive m := by
    intro a
    exact E.injective (by rw [em,em,hm])
  have hG (a b : Chart4455) : G.Adj (E a) (E b) ↔ ringAdj4455 a b ∨ m a=b := by
    rw [hdecomp,hRings,← em]
    exact or_congr Iff.rfl E.injective.eq_iff
  have hN (x : Chart4455) : m x ≠ x := fun h => hn (E x) ((em x).symm.trans (congrArg E h))
  have hSep (x : Chart4455) : ¬ ringAdj4455 x (m x) := by
    intro h
    have hf := (hRings _ _).2 h
    rw [em] at hf
    exact hsep _ hf
  have hNo := matching4455_chordless G E m hN htri hG hSep
  have hle : F ≤ G := fun a b h => (hdecomp a b).2 (Or.inl h)
  have noSmallGen (side : Fin 4 → Bool) (i j : Fin 4)
      (hi : side i = true) (hj : side j = false) {a b : V}
      (pa : F.Walk a a) (pb : F.Walk b b) (ha : pa.IsCycle) (hb : pb.IsCycle)
      (hA : ∀ x, E x ∈ pa.toSubgraph.verts ↔ Tag4455 x=i)
      (hB : ∀ x, E x ∈ pb.toSubgraph.verts ↔ Tag4455 x=j) :
      4 ≤ (crossPorts4455 m side).card := by
    rw [crossPorts4455_eq_cut G E m side hG]
    let T : Set V := {x | side (Tag4455 (E.symm x)) = true}
    have A : (pa.mapLe hle).toSubgraph.verts ⊆ T := by
      intro x hx
      have h := (hA (E.symm x)).1 (by simpa using hx)
      change side (Tag4455 (E.symm x)) = true
      rwa [h]
    have B : (pb.mapLe hle).toSubgraph.verts ⊆ Tᶜ := by
      intro x hx hx'
      have h := (hB (E.symm x)).1 (by simpa using hx)
      change side (Tag4455 (E.symm x)) = true at hx'
      rw [h,hj] at hx'
      cases hx'
    exact hCyc T ⟨a,pa.mapLe hle,ha.mapLe hle,A⟩ ⟨b,pb.mapLe hle,hb.mapLe hle,B⟩
  have hsquares := noSmallGen squares4455 0 2 (by decide) (by decide) p r hp hr hP hR
  have hmixed := noSmallGen mixed4455 0 1 (by decide) (by decide) p q hp hq hP hQ
  have halt := noSmallGen mixedAlt4455 0 1 (by decide) (by decide) p q hp hq hP hQ
  exact ⟨E,m,hM,hN,hNo,hG,two_cut_shape4455 m hM hNo hsquares hmixed halt⟩

end H1Prefix.FourFourFiveFive

namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

def slot4 (n : Fin 2) : Fin 4 := ⟨n.val+1,by omega⟩
def slot5 (n : Fin 2) : Fin 5 := ⟨n.val+1,by omega⟩
def spare4 (n : Fin 2) : Fin 4 := if n=0 then 2 else 1

private theorem squareTwoPort :
    ∀ x y : Fin 4, x ≠ y → ∃ a : Fin 4, ∃ rev : Bool, ∃ k : Fin 2,
      D4455 a rev 0=x ∧ D4455 a rev (slot4 k)=y := by decide +kernel
private theorem pentTwoPort :
    ∀ x y : Fin 5, x ≠ y → ∃ a : Fin 5, ∃ rev : Bool, ∃ k : Fin 2,
      D4455 a rev 0=x ∧ D4455 a rev (slot5 k)=y := by decide +kernel

private theorem spare_ne_0 : ∀ k : Fin 2, spare4 k ≠ 0 := by decide +kernel
private theorem spare_ne_slot : ∀ k : Fin 2, spare4 k ≠ slot4 k := by decide +kernel
private theorem three_ne_slot : ∀ k : Fin 2, (3 : Fin 4) ≠ slot4 k := by decide +kernel
private theorem spare_ne_three : ∀ k : Fin 2, spare4 k ≠ 3 := by decide +kernel

def twoZeroFixed4455 (a b c d : Fin 2) : List (Edge Nat) :=
  [(0,4),((slot4 a).val,4+(slot4 b).val),((spare4 a).val,13),
    (3,13+(slot5 d).val),(4+(spare4 b).val,8),(7,8+(slot5 c).val)]

private theorem twoZeroFixedBound :
    ∀ (a b c d : Fin 2), ((twoZeroFixed4455 a b c d).all fun p => p.1<18 && p.2<18) = true := by
  decide +kernel

theorem twoZero4455_dispatch (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (x₁ x₂ y₁ y₂ : Fin 4) (hx : x₁ ≠ x₂)
    (h₁ : m (Ring0 x₁) = Ring1 y₁) (h₂ : m (Ring0 x₂) = Ring1 y₂)
    (otherA : ∀ a : Fin 4, a ≠ x₁ → a ≠ x₂ → ∃ b : Fin 5, m (Ring0 a) = Ring3 b)
    (otherB : ∀ a : Fin 4, a ≠ y₁ → a ≠ y₂ → ∃ b : Fin 5, m (Ring1 a) = Ring2 b) :
    ∃ (e : Chart4455 ≃ Chart4455) (a b c d : Fin 2) (ss : List (Edge Nat)),
      Suffix allowed (freeFromFixed (twoZeroFixed4455 a b c d)) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ twoZeroFixed4455 a b c d ++ ss ∨
        (code4455 y,code4455 x) ∈ twoZeroFixed4455 a b c d ++ ss := by
  have hy : y₁ ≠ y₂ := by
    intro h
    have h' := h₁.trans ((congrArg Ring1 h).trans h₂.symm)
    exact hx (Sum.inl.inj (hm.injective h'))
  obtain ⟨a,ra,i,ha0,ha1⟩ := squareTwoPort x₁ x₂ hx
  obtain ⟨b,rb,j,hb0,hb1⟩ := squareTwoPort y₁ y₂ hy
  let A := D4455 a ra
  let B := D4455 b rb
  obtain ⟨z₁,hz₁⟩ := otherA (A (spare4 i))
    (fun h => spare_ne_0 i (A.injective (h.trans ha0.symm)))
    (fun h => spare_ne_slot i (A.injective (h.trans ha1.symm)))
  obtain ⟨z₂,hz₂⟩ := otherA (A 3)
    (fun h => (by decide : (3 : Fin 4) ≠ 0) (A.injective (h.trans ha0.symm)))
    (fun h => three_ne_slot i (A.injective (h.trans ha1.symm)))
  obtain ⟨w₁,hw₁⟩ := otherB (B (spare4 j))

    (fun h => spare_ne_0 j (B.injective (h.trans hb0.symm)))
    (fun h => spare_ne_slot j (B.injective (h.trans hb1.symm)))
  obtain ⟨w₂,hw₂⟩ := otherB (B 3)
    (fun h => (by decide : (3 : Fin 4) ≠ 0) (B.injective (h.trans hb0.symm)))
    (fun h => three_ne_slot j (B.injective (h.trans hb1.symm)))
  have hz_ne : z₁ ≠ z₂ := by
    intro h
    have he := hz₁.trans ((congrArg Ring3 h).trans hz₂.symm)
    exact spare_ne_three i (A.injective (Sum.inl.inj (hm.injective he)))
  have hw_ne : w₁ ≠ w₂ := by
    intro h
    have he := hw₁.trans ((congrArg Ring2 h).trans hw₂.symm)
    exact spare_ne_three j (B.injective (Sum.inl.inj (Sum.inr.inj (hm.injective he))))
  obtain ⟨c,rc,k,hc0,hc1⟩ := pentTwoPort w₁ w₂ hw_ne
  obtain ⟨d,rd,l,hd0,hd1⟩ := pentTwoPort z₁ z₂ hz_ne
  let e := moveChart4455 a b c d ra rb rc rd
  let fixed := twoZeroFixed4455 i j k l
  have hV (v w : Nat) (h : (v,w) ∈ fixed) : v<18 ∧ w<18 := by
    have hh := List.all_eq_true.mp (twoZeroFixedBound i j k l) (v,w) h
    simpa using hh
  have hE (v w : Chart4455) (h : m (e v)=e w) :
      m (e (decode4455 (code4455 v))) = e (decode4455 (code4455 w)) := by simpa using h
  have hF (v w : Nat) (h : (v,w) ∈ fixed) :
      m (e (decode4455 v)) = e (decode4455 w) := by
    simp only [fixed,twoZeroFixed4455,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩
    · have hh : m (e (Ring0 0)) = e (Ring1 0) := by
        change m (Ring0 (D4455 a ra 0)) = Ring1 (D4455 b rb 0)
        rwa [ha0,hb0]
      simpa using hE _ _ hh
    · have hh : m (e (Ring0 (slot4 i))) = e (Ring1 (slot4 j)) := by
        change m (Ring0 (D4455 a ra (slot4 i))) = Ring1 (D4455 b rb (slot4 j))
        rwa [ha1,hb1]
      simpa using hE _ _ hh
    · have hh : m (e (Ring0 (spare4 i))) = e (Ring3 0) := by
        change m (Ring0 (A (spare4 i))) = Ring3 (D4455 d rd 0)
        rwa [hd0]
      simpa using hE _ _ hh
    · have hh : m (e (Ring0 3)) = e (Ring3 (slot5 l)) := by
        change m (Ring0 (A 3)) = Ring3 (D4455 d rd (slot5 l))
        rwa [hd1]
      simpa using hE _ _ hh
    · have hh : m (e (Ring1 (spare4 j))) = e (Ring2 0) := by
        change m (Ring1 (B (spare4 j))) = Ring2 (D4455 c rc 0)
        rwa [hc0]
      simpa using hE _ _ hh
    · have hh : m (e (Ring1 3)) = e (Ring2 (slot5 k)) := by
        change m (Ring1 (B 3)) = Ring2 (D4455 c rc (slot5 k))
        rwa [hc1]
      simpa using hE _ _ hh
  have hAllow (x y : Chart4455) (hxy : m (e x)=e y) :
      allowed (code4455 x) (code4455 y)=true := by
    have h := hTag (e x)
    rw [hxy,moveChart4455_tag,moveChart4455_tag] at h
    exact tag4455_allowed _ _ h
  obtain ⟨ss,hs,hl⟩ := normalize_fixed4455 m hm hn e fixed hV hF hAllow
  exact ⟨e,i,j,k,l,ss,hs,moveChart4455_ring _ _ _ _ _ _ _ _,hl⟩

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

def twoZeroSealShapes : List (List (Edge Nat) × List Nat) := [
  ([(0,4),(1,5),(2,13),(3,14),(6,8),(7,9)],[10,11,12,15,16,17]),
  ([(0,4),(1,5),(2,13),(3,14),(6,8),(7,10)],[9,11,12,15,16,17]),
  ([(0,4),(1,5),(2,13),(3,15),(6,8),(7,9)],[10,11,12,14,16,17]),
  ([(0,4),(1,5),(2,13),(3,15),(6,8),(7,10)],[9,11,12,14,16,17]),
  ([(0,4),(1,6),(2,13),(3,14),(5,8),(7,9)],[10,11,12,15,16,17]),
  ([(0,4),(1,6),(2,13),(3,14),(5,8),(7,10)],[9,11,12,15,16,17]),
  ([(0,4),(1,6),(2,13),(3,15),(5,8),(7,9)],[10,11,12,14,16,17]),
  ([(0,4),(1,6),(2,13),(3,15),(5,8),(7,10)],[9,11,12,14,16,17]),
  ([(0,4),(2,5),(1,13),(3,14),(6,8),(7,9)],[10,11,12,15,16,17]),
  ([(0,4),(2,5),(1,13),(3,14),(6,8),(7,10)],[9,11,12,15,16,17]),
  ([(0,4),(2,5),(1,13),(3,15),(6,8),(7,9)],[10,11,12,14,16,17]),
  ([(0,4),(2,5),(1,13),(3,15),(6,8),(7,10)],[9,11,12,14,16,17]),
  ([(0,4),(2,6),(1,13),(3,14),(5,8),(7,9)],[10,11,12,15,16,17]),
  ([(0,4),(2,6),(1,13),(3,14),(5,8),(7,10)],[9,11,12,15,16,17]),
  ([(0,4),(2,6),(1,13),(3,15),(5,8),(7,9)],[10,11,12,14,16,17]),
  ([(0,4),(2,6),(1,13),(3,15),(5,8),(7,10)],[9,11,12,14,16,17])
]

theorem twoZeroSealShapes_mem : ∀ a b c d : Fin 2,
    (twoZeroFixed4455 a b c d, freeFromFixed (twoZeroFixed4455 a b c d)) ∈ twoZeroSealShapes := by
  decide +kernel

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open Finset H1Prefix.Seals

private theorem pairMem4455 {m : Chart4455 → Chart4455} {i j : Fin 4} {x : Chart4455} :
    x ∈ pairPart m i j ↔ Tag4455 x=i ∧ Tag4455 (m x)=j := by simp [pairPart,tagPart]

private theorem chartLabel0 (x : Chart4455) (h : Tag4455 x=0) : ∃ i, x=Ring0 i := by
  rcases x with i | (i | (i | i)) <;> simp [Tag4455] at h
  exact ⟨i,rfl⟩
private theorem chartLabel1 (x : Chart4455) (h : Tag4455 x=1) : ∃ i, x=Ring1 i := by
  rcases x with i | (i | (i | i)) <;> simp [Tag4455] at h
  exact ⟨i,rfl⟩
private theorem chartLabel2 (x : Chart4455) (h : Tag4455 x=2) : ∃ i, x=Ring2 i := by
  rcases x with i | (i | (i | i)) <;> simp [Tag4455] at h
  exact ⟨i,rfl⟩
private theorem chartLabel3 (x : Chart4455) (h : Tag4455 x=3) : ∃ i, x=Ring3 i := by
  rcases x with i | (i | (i | i)) <;> simp [Tag4455] at h
  exact ⟨i,rfl⟩

theorem twoZero4455_actual_counts (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (hc01 : pair4455 m 0 1=2) (hc02 : pair4455 m 0 2=0) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ twoZeroSealShapes ∧
      Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  have c10 : pair4455 m 1 0=2 := (pair4455_symm m hm 0 1).symm.trans hc01
  have h₀ := pair4455_row m 0
  have h₁ := pair4455_row m 1
  have h₂ := pair4455_row m 2
  have h₃ := pair4455_row m 3
  simp only [pair4455_diag m hTag] at h₀ h₁ h₂ h₃
  change 0 + pair4455 m 0 1 + pair4455 m 0 2 + pair4455 m 0 3 = 4 at h₀
  change pair4455 m 1 0 + 0 + pair4455 m 1 2 + pair4455 m 1 3 = 4 at h₁
  change pair4455 m 2 0 + pair4455 m 2 1 + 0 + pair4455 m 2 3 = 5 at h₂
  change pair4455 m 3 0 + pair4455 m 3 1 + pair4455 m 3 2 + 0 = 5 at h₃
  have s02 := pair4455_symm m hm 0 2
  have s03 := pair4455_symm m hm 0 3
  have s12 := pair4455_symm m hm 1 2
  have s13 := pair4455_symm m hm 1 3
  have s23 := pair4455_symm m hm 2 3
  have c13 : pair4455 m 1 3=0 := by omega
  have c02z : pairPart m 0 2 = ∅ := Finset.card_eq_zero.mp hc02
  have c13z : pairPart m 1 3 = ∅ := Finset.card_eq_zero.mp c13
  have hlt : 1 < (pairPart m 0 1).card := by change 1 < pair4455 m 0 1; omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hlt
  obtain ⟨a',rfl⟩ := chartLabel0 a (pairMem4455.mp ha).1
  obtain ⟨b',rfl⟩ := chartLabel0 b (pairMem4455.mp hb).1
  obtain ⟨c,hc⟩ := chartLabel1 _ (pairMem4455.mp ha).2
  obtain ⟨d,hd⟩ := chartLabel1 _ (pairMem4455.mp hb).2
  have ha' : a' ≠ b' := fun he => hab (congrArg Ring0 he)
  have hmca := hm (Ring0 a')
  have hmdb := hm (Ring0 b')
  rw [hc] at hmca
  rw [hd] at hmdb
  have hcd : c ≠ d := fun h => hab (hm.injective (hc.trans ((congrArg Ring1 h).trans hd.symm)))
  have finA : pairPart m 0 1 = {Ring0 a',Ring0 b'} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
    · change (pairPart m 0 1).card ≤ _
      rw [show (pairPart m 0 1).card=2 from hc01,
        Finset.card_insert_of_notMem (by simp [hab]),Finset.card_singleton]
  have finB : pairPart m 1 0 = {Ring1 c,Ring1 d} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨pairMem4455.mpr ⟨rfl,by rw [hmca];rfl⟩,
        Finset.singleton_subset_iff.mpr (pairMem4455.mpr ⟨rfl,by rw [hmdb];rfl⟩)⟩
    · change (pairPart m 1 0).card ≤ _
      have hh : Ring1 c ≠ Ring1 d := fun hh => hcd (Sum.inl.inj (Sum.inr.inj hh))
      rw [show (pairPart m 1 0).card=2 from c10,
        Finset.card_insert_of_notMem (by simp [hh]),Finset.card_singleton]
  have otherA (x : Fin 4) (h₁ : x ≠ a') (h₂ : x ≠ b') : ∃ y, m (Ring0 x)=Ring3 y := by
    have h := hTag (Ring0 x)
    cases hh : m (Ring0 x) with
    | inl z => simp [hh,Tag4455] at h
    | inr z =>
      rcases z with z | (z | z)
      · have h' : Ring0 x ∈ pairPart m 0 1 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        rw [finA] at h'
        rcases Finset.mem_insert.mp h' with h'|h'
        · exact (h₁ (Sum.inl.inj h')).elim
        · exact (h₂ (Sum.inl.inj (Finset.mem_singleton.mp h'))).elim
      · have h' : Ring0 x ∈ pairPart m 0 2 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        simp [c02z] at h'
      · exact ⟨z,rfl⟩
  have otherB (x : Fin 4) (h₁ : x ≠ c) (h₂ : x ≠ d) : ∃ y, m (Ring1 x)=Ring2 y := by
    have h := hTag (Ring1 x)
    cases hh : m (Ring1 x) with
    | inl z =>
      have h' : Ring1 x ∈ pairPart m 1 0 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
      rw [finB] at h'
      rcases Finset.mem_insert.mp h' with h'|h'
      · exact (h₁ (Sum.inl.inj (Sum.inr.inj h'))).elim
      · exact (h₂ (Sum.inl.inj (Sum.inr.inj (Finset.mem_singleton.mp h')))).elim
    | inr z =>
      rcases z with z | (z | z)
      · simp [hh,Tag4455] at h
      · exact ⟨z,rfl⟩
      · have h' : Ring1 x ∈ pairPart m 1 3 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        simp [c13z] at h'
  obtain ⟨e,i,j,k,l,ss,hs,hRing,hMate⟩ := twoZero4455_dispatch m hm hn hTag a' b' c d ha' hc hd otherA otherB
  exact ⟨e,_,ss,twoZeroSealShapes_mem i j k l,hs,hRing,hMate⟩

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open Finset H1Prefix.Seals

def swapPent4455 : Chart4455 ≃ Chart4455 :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))

theorem swapPent4455_ring (x y : Chart4455) :
    ringAdj4455 (swapPent4455 x) (swapPent4455 y) ↔ ringAdj4455 x y := by
  rcases x with x | (x | (x | x)) <;> rcases y with y | (y | (y | y)) <;> rfl

def swapTag4455 : Fin 4 ≃ Fin 4 := Equiv.swap 2 3

theorem swapPent4455_tag (x : Chart4455) :
    Tag4455 (swapPent4455 x) = swapTag4455 (Tag4455 x) := by
  rcases x with x | (x | (x | x)) <;> simp [Tag4455,swapPent4455,swapTag4455,
    Equiv.swap_apply_def] <;> decide

theorem pair4455_under_swap (m : Chart4455 → Chart4455) (i j : Fin 4) :
    pair4455 (conj4455 swapPent4455 m) i j = pair4455 m (swapTag4455 i) (swapTag4455 j) := by
  have he (u : Chart4455) :
      swapPent4455 (conj4455 swapPent4455 m u) = m (swapPent4455 u) := swapPent4455.apply_symm_apply _
  apply Finset.card_bij (fun v _ => swapPent4455 v)
  · intro v h
    obtain ⟨ha,hb⟩ := pairMem4455.mp h
    apply pairMem4455.mpr
    exact ⟨by rw [swapPent4455_tag,ha],by rw [← he,swapPent4455_tag,hb]⟩
  · intro a _ b _ h
    exact swapPent4455.injective h
  · intro v hv
    obtain ⟨ha,hb⟩ := pairMem4455.mp hv
    let u := swapPent4455.symm v
    have hu : swapPent4455 u = v := swapPent4455.apply_symm_apply _
    refine ⟨u,pairMem4455.mpr ⟨?_,?_⟩,hu⟩
    · apply swapTag4455.injective
      rwa [← swapPent4455_tag,hu]
    · apply swapTag4455.injective
      rwa [← swapPent4455_tag,he,hu]

theorem twoZero4455_min_counts (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (hc01 : pair4455 m 0 1=2) (hMin : min (pair4455 m 0 2) (pair4455 m 0 3)=0) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ twoZeroSealShapes ∧
      Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  by_cases h : pair4455 m 0 2 = 0
  · exact twoZero4455_actual_counts m hm hn hTag hc01 h
  · have h03 : pair4455 m 0 3=0 := by omega
    let M := conj4455 swapPent4455 m
    have hm' (x : Chart4455) : swapPent4455 (M x) = m (swapPent4455 x) :=
      swapPent4455.apply_symm_apply _
    have hInv : Function.Involutive M := by
      intro x
      exact swapPent4455.injective (by rw [hm',hm',hm])
    have hNe (x : Chart4455) (h : M x=x) : False :=
      hn (swapPent4455 x) ((hm' x).symm.trans (congrArg swapPent4455 h))
    have hT (x : Chart4455) (h : Tag4455 x = Tag4455 (M x)) : False := by
      have hh := hTag (swapPent4455 x)
      rw [← hm',swapPent4455_tag,swapPent4455_tag,h] at hh
      exact hh rfl
    have h01' : pair4455 M 0 1=2 := by
      rw [pair4455_under_swap]
      exact hc01
    have h02' : pair4455 M 0 2=0 := by
      rw [pair4455_under_swap]
      exact h03
    obtain ⟨e,f,s,hf,hs,hR,hM⟩ := twoZero4455_actual_counts M hInv hNe hT h01' h02'
    refine ⟨e.trans swapPent4455,f,s,hf,hs,?_,?_⟩
    · intro x y
      exact (swapPent4455_ring (e x) (e y)).trans (hR x y)
    · intro x y
      change m (swapPent4455 (e x)) = swapPent4455 (e y) ↔ _
      rw [← hm',swapPent4455.injective.eq_iff]
      exact hM x y

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open Finset H1Prefix.Seals

set_option synthInstance.maxSize 1000 in
local instance : DecidableEq Chart4455 := by unfold Chart4455; infer_instance

/-- The 20 archived (2,1) prefix/free-list shapes, with no certificate payload. -/
def twoOneSealShapes : List (List (Edge Nat) × List Nat) := [
  ([(0,8),(1,13),(4,9),(5,14),(2,6),(3,7)],[10,11,12,15,16,17]),
  ([(0,8),(1,13),(4,9),(5,14),(2,7),(3,6)],[10,11,12,15,16,17]),
  ([(0,8),(1,13),(4,9),(5,15),(2,6),(3,7)],[10,11,12,14,16,17]),
  ([(0,8),(1,13),(4,9),(5,15),(2,7),(3,6)],[10,11,12,14,16,17]),
  ([(0,8),(1,13),(4,9),(6,14),(2,5),(3,7)],[10,11,12,15,16,17]),
  ([(0,8),(1,13),(4,9),(6,15),(2,5),(3,7)],[10,11,12,14,16,17]),
  ([(0,8),(1,13),(4,10),(5,14),(2,6),(3,7)],[9,11,12,15,16,17]),
  ([(0,8),(1,13),(4,10),(5,14),(2,7),(3,6)],[9,11,12,15,16,17]),
  ([(0,8),(1,13),(4,10),(5,15),(2,6),(3,7)],[9,11,12,14,16,17]),
  ([(0,8),(1,13),(4,10),(5,15),(2,7),(3,6)],[9,11,12,14,16,17]),
  ([(0,8),(1,13),(4,10),(6,14),(2,5),(3,7)],[9,11,12,15,16,17]),
  ([(0,8),(1,13),(4,10),(6,15),(2,5),(3,7)],[9,11,12,14,16,17]),
  ([(0,8),(2,13),(4,9),(5,14),(1,6),(3,7)],[10,11,12,15,16,17]),
  ([(0,8),(2,13),(4,9),(5,15),(1,6),(3,7)],[10,11,12,14,16,17]),
  ([(0,8),(2,13),(4,9),(6,14),(1,5),(3,7)],[10,11,12,15,16,17]),
  ([(0,8),(2,13),(4,9),(6,15),(1,5),(3,7)],[10,11,12,14,16,17]),
  ([(0,8),(2,13),(4,10),(5,14),(1,6),(3,7)],[9,11,12,15,16,17]),
  ([(0,8),(2,13),(4,10),(5,15),(1,6),(3,7)],[9,11,12,14,16,17]),
  ([(0,8),(2,13),(4,10),(6,14),(1,5),(3,7)],[9,11,12,15,16,17]),
  ([(0,8),(2,13),(4,10),(6,15),(1,5),(3,7)],[9,11,12,14,16,17])
]

/-- In the four-ring chart, the 4 cross edges are fixed by the four ring gaps;
the two leftover square-pairing edges can be straight or crossed. -/
def rawTwoOne (i j k l : Fin 2) (twist : Bool) : List (Chart4455 × Chart4455) :=
  [(Ring0 0,Ring2 0),(Ring0 (slot4 i),Ring3 0),
   (Ring1 0,Ring2 (slot5 k)),(Ring1 (slot4 j),Ring3 (slot5 l)),
   (Ring0 (spare4 i),Ring1 (if twist then 3 else spare4 j)),
   (Ring0 3,Ring1 (if twist then spare4 j else 3))]

def twoOneSquareAdjust (a b : Bool) : Chart4455 ≃ Chart4455 :=
  moveChart4455 0 0 0 0 a b false false

def adjustFirst (i : Fin 2) (twist : Bool) : Bool := twist && i != 0
def adjustSecond (i j : Fin 2) (twist : Bool) : Bool := twist && i == 0 && j != 0

def adjustedTwoOneFixed (i j k l : Fin 2) (twist : Bool) : List (Edge Nat) :=
  [(0,8),((slot4 i).val,13),(4,8+(slot5 k).val),
   (4+(slot4 j).val,13+(slot5 l).val),
   ((spare4 i).val,4+(if twist && i == 0 && j == 0 then (3 : Fin 4) else spare4 j).val),
   (3,4+(if twist && i == 0 && j == 0 then spare4 j else (3 : Fin 4)).val)]

theorem adjustedTwoOneShape :
    ∀ (i j k l : Fin 2) (twist : Bool),
      (adjustedTwoOneFixed i j k l twist,freeFromFixed (adjustedTwoOneFixed i j k l twist))
        ∈ twoOneSealShapes := by decide +kernel

def twoOneFixedValid (i j k l : Fin 2) (t : Bool) : Bool :=
  let d := twoOneSquareAdjust (adjustFirst i t) (adjustSecond i j t)
  (adjustedTwoOneFixed i j k l t).all fun (a,b) =>
    a<18 && b<18 && decide ((code4455 (d (decode4455 a)),code4455 (d (decode4455 b))) ∈
      (rawTwoOne i j k l t).map fun (x,y) => (code4455 x,code4455 y))

theorem adjustedTwoOneEdges : ∀ (i j k l : Fin 2) (tw : Bool), twoOneFixedValid i j k l tw = true := by
  decide +kernel

/-- Fold the remaining optional square reflection into fixed-prefix transport. -/
theorem twoOne4455_from_raw (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (a b : Fin 4) (u v : Fin 5) (ra rb ru rv : Bool)
    (i j k l : Fin 2) (tw : Bool)
    (hRaw : ∀ p ∈ rawTwoOne i j k l tw,
      m (moveChart4455 a b u v ra rb ru rv p.1) =
      moveChart4455 a b u v ra rb ru rv p.2) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ twoOneSealShapes ∧
      Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  let d := twoOneSquareAdjust (adjustFirst i tw) (adjustSecond i j tw)
  let E := moveChart4455 a b u v ra rb ru rv
  let e := d.trans E
  let f := adjustedTwoOneFixed i j k l tw
  have vh (a b : Nat) (he : (a,b) ∈ f) : a<18 ∧ b<18 ∧
      (d (decode4455 a),d (decode4455 b)) ∈ rawTwoOne i j k l tw := by
    have h0 := adjustedTwoOneEdges i j k l tw
    unfold twoOneFixedValid at h0
    have h := List.all_eq_true.mp h0 (a,b) he
    have hh : a<18 ∧ b<18 ∧
        (code4455 (d (decode4455 a)),code4455 (d (decode4455 b))) ∈
          (rawTwoOne i j k l tw).map (fun (x,y) => (code4455 x,code4455 y)) := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
    obtain ⟨⟨x,y⟩,hp,heq⟩ := List.mem_map.mp hh.2.2
    have hx := code4455_inj (congrArg Prod.fst heq)
    have hy := code4455_inj (congrArg Prod.snd heq)
    exact ⟨hh.1,hh.2.1,hx ▸ hy ▸ hp⟩
  have hF (a b : Nat) (h : (a,b) ∈ f) : m (e (decode4455 a)) = e (decode4455 b) :=
    hRaw _ (vh a b h).2.2
  have hV (a b : Nat) (h : (a,b) ∈ f) : a<18 ∧ b<18 := ⟨(vh a b h).1,(vh a b h).2.1⟩
  have hTag' (x : Chart4455) : Tag4455 (e x) = Tag4455 x := by
    change Tag4455 (E (d x)) = _
    rw [moveChart4455_tag]
    exact moveChart4455_tag _ _ _ _ _ _ _ _ _
  have hAllow (x y : Chart4455) (h : m (e x)=e y) : allowed (code4455 x) (code4455 y)=true := by
    have hh := hTag (e x)
    rw [h,hTag',hTag'] at hh
    exact tag4455_allowed x y hh
  obtain ⟨ss,hs,hM⟩ := normalize_fixed4455 m hm hn e f hV hF hAllow
  refine ⟨e,f,ss,adjustedTwoOneShape _ _ _ _ _,hs,?_,hM⟩
  intro x y
  exact (moveChart4455_ring a b u v ra rb ru rv _ _).trans
    (moveChart4455_ring 0 0 0 0 (adjustFirst i tw) (adjustSecond i j tw) false false x y)

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive

private theorem twoLeftoverShape :
    ∀ j : Fin 2, ∀ a b : Fin 4, a ≠ b → a ≠ 0 → a ≠ slot4 j →
      b ≠ 0 → b ≠ slot4 j →
      ∃ tw : Bool, a=(if tw then 3 else spare4 j) ∧ b=(if tw then spare4 j else 3) := by
  decide +kernel

/-- The four square/pentagon bridge pairs close the shape; the two pentagonal
partners left after those and the square-pairing are the checked suffix. -/
theorem twoOne4455_from_ports (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (x₀ x₁ y₀ y₁ : Fin 4) (u₀ u₁ v₀ v₁ : Fin 5)
    (h02 : m (Ring0 x₀)=Ring2 u₀) (h03 : m (Ring0 x₁)=Ring3 v₀)
    (h12 : m (Ring1 y₀)=Ring2 u₁) (h13 : m (Ring1 y₁)=Ring3 v₁)
    (hOther : ∀ a : Fin 4, a ≠ x₀ → a ≠ x₁ → ∃ b : Fin 4, m (Ring0 a)=Ring1 b) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (H1Prefix.Seals.Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ twoOneSealShapes ∧
      H1Prefix.Seals.Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  have hx : x₀ ≠ x₁ := by
    intro h
    have hh := h02
    rw [h,h03] at hh
    cases hh
  have hy : y₀ ≠ y₁ := by
    intro h
    have hh := h12
    rw [h,h13] at hh
    cases hh
  have hu : u₀ ≠ u₁ := by
    intro h
    have hh := hm.injective (h02.trans ((congrArg Ring2 h).trans h12.symm))
    cases hh
  have hv : v₀ ≠ v₁ := by
    intro h
    have hh := hm.injective (h03.trans ((congrArg Ring3 h).trans h13.symm))
    cases hh
  obtain ⟨a,ra,i,ha0,ha1⟩ := squareTwoPort x₀ x₁ hx
  obtain ⟨b,rb,j,hb0,hb1⟩ := squareTwoPort y₀ y₁ hy
  obtain ⟨u,ru,k,hu0,hu1⟩ := pentTwoPort u₀ u₁ hu
  obtain ⟨v,rv,l,hv0,hv1⟩ := pentTwoPort v₀ v₁ hv
  let A := D4455 a ra
  let B := D4455 b rb
  obtain ⟨p,hp⟩ := hOther (A (spare4 i))
    (fun h => spare_ne_0 i (A.injective (h.trans ha0.symm)))
    (fun h => spare_ne_slot i (A.injective (h.trans ha1.symm)))
  obtain ⟨q,hq⟩ := hOther (A 3)
    (fun h => (by decide : (3 : Fin 4) ≠ 0) (A.injective (h.trans ha0.symm)))
    (fun h => three_ne_slot i (A.injective (h.trans ha1.symm)))
  have p_ne_q : B.symm p ≠ B.symm q := by
    intro h
    have hh := B.symm.injective h
    have he := hp.trans ((congrArg Ring1 hh).trans hq.symm)
    exact spare_ne_three i (A.injective (Sum.inl.inj (hm.injective he)))
  have neY (c d : Fin 4) (h : m (Ring0 c)=Ring1 d) : B.symm d ≠ 0 ∧ B.symm d ≠ slot4 j := by
    constructor
    · intro he
      have he' : d=y₀ := (B.apply_symm_apply d).symm.trans ((congrArg B he).trans hb0)
      rw [he'] at h
      have ih := hm (Ring0 c)
      rw [h] at ih
      have hh : Ring0 c = Ring2 u₁ := ih.symm.trans h12
      cases hh
    · intro he
      have he' : d=y₁ := (B.apply_symm_apply d).symm.trans ((congrArg B he).trans hb1)
      rw [he'] at h
      have ih := hm (Ring0 c)
      rw [h] at ih
      have hh : Ring0 c = Ring3 v₁ := ih.symm.trans h13
      cases hh
  obtain ⟨tw,eP,eQ⟩ := twoLeftoverShape j (B.symm p) (B.symm q) p_ne_q
    (neY _ _ hp).1 (neY _ _ hp).2 (neY _ _ hq).1 (neY _ _ hq).2
  apply twoOne4455_from_raw m hm hn hTag a b u v ra rb ru rv i j k l tw
  intro xy hxy
  simp only [rawTwoOne,List.mem_cons,List.not_mem_nil,or_false] at hxy
  rcases hxy with rfl|rfl|rfl|rfl|rfl|rfl
  · change m (Ring0 (A 0)) = Ring2 (D4455 u ru 0)
    rwa [ha0,hu0]
  · change m (Ring0 (A (slot4 i))) = Ring3 (D4455 v rv 0)
    rwa [ha1,hv0]
  · change m (Ring1 (B 0)) = Ring2 (D4455 u ru (slot5 k))
    rwa [hb0,hu1]
  · change m (Ring1 (B (slot4 j))) = Ring3 (D4455 v rv (slot5 l))
    rwa [hb1,hv1]
  · change m (Ring0 (A (spare4 i))) = Ring1 (B (if tw then 3 else spare4 j))
    rw [← eP,B.apply_symm_apply]
    exact hp
  · change m (Ring0 (A 3)) = Ring1 (B (if tw then spare4 j else 3))
    rw [← eQ,B.apply_symm_apply]
    exact hq

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open Finset H1Prefix.Seals

theorem twoOne4455_chart_counts (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (h01 : pair4455 m 0 1=2) (hMin : min (pair4455 m 0 2) (pair4455 m 0 3)=1) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ twoOneSealShapes ∧
      Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  have c10 : pair4455 m 1 0=2 := (pair4455_symm m hm 0 1).symm.trans h01
  have h₀ := pair4455_row m 0
  have h₁ := pair4455_row m 1
  have h₂ := pair4455_row m 2
  have h₃ := pair4455_row m 3
  simp only [pair4455_diag m hTag] at h₀ h₁ h₂ h₃
  change 0 + pair4455 m 0 1 + pair4455 m 0 2 + pair4455 m 0 3 = 4 at h₀
  change pair4455 m 1 0 + 0 + pair4455 m 1 2 + pair4455 m 1 3 = 4 at h₁
  change pair4455 m 2 0 + pair4455 m 2 1 + 0 + pair4455 m 2 3 = 5 at h₂
  change pair4455 m 3 0 + pair4455 m 3 1 + pair4455 m 3 2 + 0 = 5 at h₃
  have s02 := pair4455_symm m hm 0 2
  have s03 := pair4455_symm m hm 0 3
  have s12 := pair4455_symm m hm 1 2
  have s13 := pair4455_symm m hm 1 3
  have s23 := pair4455_symm m hm 2 3
  have c02 : pair4455 m 0 2=1 := by omega
  have c03 : pair4455 m 0 3=1 := by omega
  have c12 : pair4455 m 1 2=1 := by omega
  have c13 : pair4455 m 1 3=1 := by omega
  have existsPair (i j : Fin 4) (h : pair4455 m i j=1) :
      ∃ a : Chart4455, Tag4455 a=i ∧ Tag4455 (m a)=j ∧ pairPart m i j = {a} := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (pairPart m i j).card by
      change 0 < pair4455 m i j
      rw [h]
      decide)
    have he : pairPart m i j = {a} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha)
      simp only [Finset.card_singleton]
      change pair4455 m i j ≤ 1
      omega
    exact ⟨a,(pairMem4455.mp ha).1,(pairMem4455.mp ha).2,he⟩
  obtain ⟨aA,haA,haB,Aset⟩ := existsPair 0 2 c02
  obtain ⟨bA,hbA,hbB,Bset⟩ := existsPair 0 3 c03
  obtain ⟨cA,hcA,hcB,Cset⟩ := existsPair 1 2 c12
  obtain ⟨dA,hdA,hdB,Dset⟩ := existsPair 1 3 c13
  obtain ⟨x₀,rfl⟩ := chartLabel0 aA haA
  obtain ⟨x₁,rfl⟩ := chartLabel0 bA hbA
  obtain ⟨y₀,rfl⟩ := chartLabel1 cA hcA
  obtain ⟨y₁,rfl⟩ := chartLabel1 dA hdA
  obtain ⟨u₀,h02⟩ := chartLabel2 _ haB
  obtain ⟨v₀,h03⟩ := chartLabel3 _ hbB
  obtain ⟨u₁,h12⟩ := chartLabel2 _ hcB
  obtain ⟨v₁,h13⟩ := chartLabel3 _ hdB
  have other (x : Fin 4) (h₁ : x ≠ x₀) (h₂ : x ≠ x₁) : ∃ y, m (Ring0 x)=Ring1 y := by
    have h := hTag (Ring0 x)
    cases hh : m (Ring0 x) with
    | inl z => simp [hh,Tag4455] at h
    | inr z =>
      rcases z with z | (z | z)
      · exact ⟨z,rfl⟩
      · have h' : Ring0 x ∈ pairPart m 0 2 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        rw [Aset] at h'
        exact (h₁ (Sum.inl.inj (Finset.mem_singleton.mp h'))).elim
      · have h' : Ring0 x ∈ pairPart m 0 3 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        rw [Bset] at h'
        exact (h₂ (Sum.inl.inj (Finset.mem_singleton.mp h'))).elim
  exact twoOne4455_from_ports m hm hn hTag _ _ _ _ _ _ _ _ h02 h03 h12 h13 other

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

def zeroTwoSealShapes : List (List (Edge Nat) × List Nat) := [
  ([(8,13),(0,9),(1,10),(2,14),(3,15),(4,11),(5,12)],[6,7,16,17]),
  ([(8,13),(0,9),(1,10),(2,14),(3,15),(4,11),(6,12)],[5,7,16,17]),
  ([(8,13),(0,9),(1,10),(2,14),(3,16),(4,11),(5,12)],[6,7,15,17]),
  ([(8,13),(0,9),(1,10),(2,14),(3,16),(4,11),(6,12)],[5,7,15,17]),
  ([(8,13),(0,9),(1,10),(2,14),(3,17),(4,11),(5,12)],[6,7,15,16]),
  ([(8,13),(0,9),(1,10),(2,14),(3,17),(4,11),(6,12)],[5,7,15,16]),
  ([(8,13),(0,9),(1,10),(2,15),(3,14),(4,11),(5,12)],[6,7,16,17]),
  ([(8,13),(0,9),(1,10),(2,15),(3,14),(4,11),(6,12)],[5,7,16,17]),
  ([(8,13),(0,9),(1,10),(2,15),(3,16),(4,11),(5,12)],[6,7,14,17]),
  ([(8,13),(0,9),(1,10),(2,15),(3,16),(4,11),(6,12)],[5,7,14,17]),
  ([(8,13),(0,9),(1,10),(2,15),(3,17),(4,11),(5,12)],[6,7,14,16]),
  ([(8,13),(0,9),(1,10),(2,15),(3,17),(4,11),(6,12)],[5,7,14,16]),
  ([(8,13),(0,9),(1,11),(2,14),(3,15),(4,10),(5,12)],[6,7,16,17]),
  ([(8,13),(0,9),(1,11),(2,14),(3,15),(4,10),(6,12)],[5,7,16,17]),
  ([(8,13),(0,9),(1,11),(2,14),(3,16),(4,10),(5,12)],[6,7,15,17]),
  ([(8,13),(0,9),(1,11),(2,14),(3,16),(4,10),(6,12)],[5,7,15,17]),
  ([(8,13),(0,9),(1,11),(2,14),(3,17),(4,10),(5,12)],[6,7,15,16]),
  ([(8,13),(0,9),(1,11),(2,14),(3,17),(4,10),(6,12)],[5,7,15,16]),
  ([(8,13),(0,9),(1,11),(2,15),(3,14),(4,10),(5,12)],[6,7,16,17]),
  ([(8,13),(0,9),(1,11),(2,15),(3,14),(4,10),(6,12)],[5,7,16,17]),
  ([(8,13),(0,9),(1,11),(2,15),(3,16),(4,10),(5,12)],[6,7,14,17]),
  ([(8,13),(0,9),(1,11),(2,15),(3,16),(4,10),(6,12)],[5,7,14,17]),
  ([(8,13),(0,9),(1,11),(2,15),(3,17),(4,10),(5,12)],[6,7,14,16]),
  ([(8,13),(0,9),(1,11),(2,15),(3,17),(4,10),(6,12)],[5,7,14,16]),
  ([(8,13),(0,9),(1,12),(2,14),(3,15),(4,10),(5,11)],[6,7,16,17]),
  ([(8,13),(0,9),(1,12),(2,14),(3,15),(4,10),(6,11)],[5,7,16,17]),
  ([(8,13),(0,9),(1,12),(2,14),(3,16),(4,10),(5,11)],[6,7,15,17]),
  ([(8,13),(0,9),(1,12),(2,14),(3,16),(4,10),(6,11)],[5,7,15,17]),
  ([(8,13),(0,9),(1,12),(2,14),(3,17),(4,10),(5,11)],[6,7,15,16]),
  ([(8,13),(0,9),(1,12),(2,14),(3,17),(4,10),(6,11)],[5,7,15,16]),
  ([(8,13),(0,9),(1,12),(2,15),(3,16),(4,10),(5,11)],[6,7,14,17]),
  ([(8,13),(0,9),(1,12),(2,15),(3,16),(4,10),(6,11)],[5,7,14,17]),
  ([(8,13),(0,9),(2,10),(1,14),(3,15),(4,11),(5,12)],[6,7,16,17]),
  ([(8,13),(0,9),(2,10),(1,14),(3,15),(4,11),(6,12)],[5,7,16,17]),
  ([(8,13),(0,9),(2,10),(1,14),(3,16),(4,11),(5,12)],[6,7,15,17]),
  ([(8,13),(0,9),(2,10),(1,14),(3,16),(4,11),(6,12)],[5,7,15,17]),
  ([(8,13),(0,9),(2,10),(1,14),(3,17),(4,11),(5,12)],[6,7,15,16]),
  ([(8,13),(0,9),(2,10),(1,14),(3,17),(4,11),(6,12)],[5,7,15,16]),
  ([(8,13),(0,9),(2,10),(1,15),(3,16),(4,11),(5,12)],[6,7,14,17]),
  ([(8,13),(0,9),(2,10),(1,15),(3,16),(4,11),(6,12)],[5,7,14,17]),
  ([(8,13),(0,9),(2,11),(1,14),(3,15),(4,10),(5,12)],[6,7,16,17]),
  ([(8,13),(0,9),(2,11),(1,14),(3,15),(4,10),(6,12)],[5,7,16,17]),
  ([(8,13),(0,9),(2,11),(1,14),(3,16),(4,10),(5,12)],[6,7,15,17]),
  ([(8,13),(0,9),(2,11),(1,14),(3,16),(4,10),(6,12)],[5,7,15,17]),
  ([(8,13),(0,9),(2,11),(1,14),(3,17),(4,10),(5,12)],[6,7,15,16]),
  ([(8,13),(0,9),(2,11),(1,14),(3,17),(4,10),(6,12)],[5,7,15,16]),
  ([(8,13),(0,9),(2,11),(1,15),(3,16),(4,10),(5,12)],[6,7,14,17]),
  ([(8,13),(0,9),(2,11),(1,15),(3,16),(4,10),(6,12)],[5,7,14,17]),
  ([(8,13),(0,9),(2,12),(1,14),(3,15),(4,10),(5,11)],[6,7,16,17]),
  ([(8,13),(0,9),(2,12),(1,14),(3,15),(4,10),(6,11)],[5,7,16,17]),
  ([(8,13),(0,9),(2,12),(1,14),(3,16),(4,10),(5,11)],[6,7,15,17]),
  ([(8,13),(0,9),(2,12),(1,14),(3,16),(4,10),(6,11)],[5,7,15,17]),
  ([(8,13),(0,9),(2,12),(1,14),(3,17),(4,10),(5,11)],[6,7,15,16]),
  ([(8,13),(0,9),(2,12),(1,14),(3,17),(4,10),(6,11)],[5,7,15,16]),
  ([(8,13),(0,9),(2,12),(1,15),(3,16),(4,10),(5,11)],[6,7,14,17]),
  ([(8,13),(0,9),(2,12),(1,15),(3,16),(4,10),(6,11)],[5,7,14,17]),
  ([(8,13),(0,10),(1,11),(2,14),(3,15),(4,9),(5,12)],[6,7,16,17]),
  ([(8,13),(0,10),(1,11),(2,14),(3,15),(4,9),(6,12)],[5,7,16,17]),
  ([(8,13),(0,10),(1,11),(2,14),(3,16),(4,9),(5,12)],[6,7,15,17]),
  ([(8,13),(0,10),(1,11),(2,14),(3,16),(4,9),(6,12)],[5,7,15,17]),
  ([(8,13),(0,10),(1,11),(2,14),(3,17),(4,9),(5,12)],[6,7,15,16]),
  ([(8,13),(0,10),(1,11),(2,14),(3,17),(4,9),(6,12)],[5,7,15,16]),
  ([(8,13),(0,10),(1,11),(2,15),(3,16),(4,9),(5,12)],[6,7,14,17]),
  ([(8,13),(0,10),(1,11),(2,15),(3,16),(4,9),(6,12)],[5,7,14,17]),
  ([(8,13),(0,10),(2,11),(1,14),(3,15),(4,9),(5,12)],[6,7,16,17]),
  ([(8,13),(0,10),(2,11),(1,14),(3,15),(4,9),(6,12)],[5,7,16,17]),
  ([(8,13),(0,10),(2,11),(1,14),(3,16),(4,9),(5,12)],[6,7,15,17]),
  ([(8,13),(0,10),(2,11),(1,14),(3,16),(4,9),(6,12)],[5,7,15,17]),
  ([(8,13),(0,10),(2,11),(1,14),(3,17),(4,9),(5,12)],[6,7,15,16]),
  ([(8,13),(0,10),(2,11),(1,14),(3,17),(4,9),(6,12)],[5,7,15,16]),
  ([(8,13),(0,10),(2,11),(1,15),(3,16),(4,9),(5,12)],[6,7,14,17]),
  ([(8,13),(0,10),(2,11),(1,15),(3,16),(4,9),(6,12)],[5,7,14,17])
]

abbrev ZTProfile := Nat × Nat × Nat × Nat × Nat × Nat

def ztDistinct : List (Nat × Nat) :=
  ([1,2,3,4] : List Nat).flatMap fun a =>
    (([1,2,3,4] : List Nat).filter (· != a)).map fun b => (a,b)

def zeroTwoProfiles : List ZTProfile :=
  ([1,2] : List Nat).flatMap fun i => ([1,2] : List Nat).flatMap fun j =>
    ztDistinct.flatMap fun (a,b) => ztDistinct.map fun (c,d) => (i,j,a,b,c,d)

def zeroTwoMoves : List Nat := [
  0,512,1024,1536,2048,2560,2688,2176,1664,1152,640,128,3072,3584,4096,4608,5120,5632,5760,5248,4736,4224,3712,3200,6144,6656,7168,6253,7680,6893,6765,7808,
  6381,7296,6784,6272,1541,2693,1157,5,2181,645,517,2053,133,1029,2565,1669,14336,14848,15360,14445,15872,15085,14957,16000,14573,15488,14976,14464,4717,5869,4333,3181,
  5357,3821,3693,5229,3309,4205,5741,4845,4613,5765,4229,3077,5253,3717,3589,5125,3205,4101,5637,4741,14440,14952,15464,14341,15976,14981,14853,16104,14469,15592,15080,14568,
  1645,2797,1261,109,2285,749,621,2157,237,1133,2669,1773,6248,6760,7272,6149,7784,6789,6661,7912,6277,7400,6888,6376,3176,3688,4200,4712,5224,5736,5864,5352,
  4840,4328,3816,3304,104,616,1128,1640,2152,2664,2792,2280,1768,1256,744,232,256,768,1280,1792,2304,2816,2944,2432,1920,1408,896,384,3328,3840,4352,4864,
  5376,5888,6016,5504,4992,4480,3968,3456,6400,6912,7424,6485,7936,7125,6997,8064,6613,7552,7040,6528,1797,2949,1413,261,2437,901,773,2309,389,1285,2821,1925,
  14592,15104,15616,14677,16128,15317,15189,16256,14805,15744,15232,14720,4949,6101,4565,3413,5589,4053,3925,5461,3541,4437,5973,5077,4869,6021,4485,3333,5509,3973,3845,5381,
  3461,4357,5893,4997,14672,15184,15696,14597,16208,15237,15109,16336,14725,15824,15312,14800,1877,3029,1493,341,2517,981,853,2389,469,1365,2901,2005,6480,6992,7504,6405,
  8016,7045,6917,8144,6533,7632,7120,6608,3408,3920,4432,4944,5456,5968,6096,5584,5072,4560,4048,3536,336,848,1360,1872,2384,2896,3024,2512,2000,1488,976,464,
  8192,8704,9216,8196,9728,8836,8708,9856,8324,9344,8832,8320,10240,10752,11264,10244,11776,10884,10756,11904,10372,11392,10880,10368,12288,12800,13312,12292,13824,12932,12804,13952,
  12420,13440,12928,12416,8198,8710,9346,8194,9858,8834,8706,9730,8322,9218,8838,8326,16384,16896,17408,16388,17920,17028,16900,18048,16516,17536,17024,16512,10350,10862,11498,10346,
  12010,10986,10858,11882,10474,11370,10990,10478,10246,10758,11394,10242,11906,10882,10754,11778,10370,11266,10886,10374,16488,17000,17512,16492,18024,17132,17004,18152,16620,17640,17128,16616,
  8302,8814,9450,8298,9962,8938,8810,9834,8426,9322,8942,8430,12392,12904,13416,12396,13928,13036,12908,14056,12524,13544,13032,12520,10344,10856,11368,10348,11880,10988,10860,12008,
  10476,11496,10984,10472,8296,8808,9320,8300,9832,8940,8812,9960,8428,9448,8936,8424,8448,8960,9472,8452,9984,9092,8964,10112,8580,9600,9088,8576,10496,11008,11520,10500,
  12032,11140,11012,12160,10628,11648,11136,10624,12544,13056,13568,12548,14080,13188,13060,14208,12676,13696,13184,12672,8454,8966,9602,8450,10114,9090,8962,9986,8578,9474,9094,8582,
  16640,17152,17664,16644,18176,17284,17156,18304,16772,17792,17280,16768,10582,11094,11730,10578,12242,11218,11090,12114,10706,11602,11222,10710,10502,11014,11650,10498,12162,11138,11010,12034,
  10626,11522,11142,10630,16720,17232,17744,16724,18256,17364,17236,18384,16852,17872,17360,16848,8534,9046,9682,8530,10194,9170,9042,10066,8658,9554,9174,8662,12624,13136,13648,12628,
  14160,13268,13140,14288,12756,13776,13264,12752,10576,11088,11600,10580,12112,11220,11092,12240,10708,11728,11216,10704,8528,9040,9552,8532,10064,9172,9044,10192,8660,9680,9168,8656
]

def ztRaw (p : ZTProfile) : List (Edge Nat) :=
  let (i,j,a,b,c,d) := p
  let other := ([1,2,3,4] : List Nat).filter fun n => n != a && n != b
  [(8,13),(0,8+a),(i,8+b),(if i=1 then 2 else 1,13+c),(3,13+d),
    (4,8+other[0]!),(4+j,8+other[1]!)]

def ztMove (z x : Nat) : Nat :=
  let a := z%4
  let b := (z/8)%4
  if x<4 then (a+(if z.testBit 2 then 4-x else x))%4
  else if x<8 then 4+(b+(if z.testBit 5 then 8-x else x-4))%4
  else if x<13 then 8+(if z.testBit 6 then 13-x else x-8)%5
  else 13+(if z.testBit 7 then 18-x else x-13)%5

def ztMoveCheck (p : ZTProfile) (z : Nat) : Bool :=
  match zeroTwoSealShapes[z/256]? with
  | none => false
  | some (f,_) => f.all fun (a,b) => (ztMove z a,ztMove z b) ∈ ztRaw p

theorem zeroTwoMoves_length : zeroTwoMoves.length = zeroTwoProfiles.length := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem zeroTwoMoves_checked :
    ((zeroTwoProfiles.zip zeroTwoMoves).all fun (p,z) => ztMoveCheck p z) = true := by
  decide +kernel

private theorem zip_row_exists {A B : Type} {as : List A} {bs : List B} {x : A}
    (hx : x ∈ as) (hlen : bs.length=as.length) : ∃ y, (x,y) ∈ as.zip bs := by
  induction as generalizing bs with
  | nil => simp at hx
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rcases List.mem_cons.mp hx with he|he
      · subst a
        exact ⟨b,by simp⟩
      · obtain ⟨y,hy⟩ := ih he (by simpa using hlen)
        exact ⟨y,by simp [hy]⟩

theorem zeroTwo_profile_orbit {p : ZTProfile} (hp : p ∈ zeroTwoProfiles) :
    ∃ f r, (f,r) ∈ zeroTwoSealShapes ∧
      ∃ z, ∀ a b : Nat, (a,b) ∈ f → (ztMove z a,ztMove z b) ∈ ztRaw p := by
  obtain ⟨z,hz⟩ := zip_row_exists hp zeroTwoMoves_length
  have h := List.all_eq_true.mp zeroTwoMoves_checked (p,z) hz
  change ztMoveCheck p z=true at h
  cases he : zeroTwoSealShapes[z / 256]? with
  | none => simp [ztMoveCheck,he] at h
  | some shape =>
    rcases shape with ⟨f,r⟩
    have hh : (f.all fun (a,b) => (ztMove z a,ztMove z b) ∈ ztRaw p) = true := by
      simpa only [ztMoveCheck,he] using h
    refine ⟨f,r,List.mem_of_getElem? he,z,?_⟩
    intro a b hAB
    exact of_decide_eq_true (List.all_eq_true.mp hh (a,b) hAB)

def zeroTwoBankShapes : List (List (Edge Nat) × List Nat) :=
  blocks.flatMap fun b => b.entries.map fun e => (e.fixed,e.free)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem zeroTwoBankMatching : (zeroTwoSealShapes.all fun p => p ∈ zeroTwoBankShapes)=true := by
  decide +kernel

theorem zeroTwo_bank_outcome (fixed : List (Edge Nat)) (free : List Nat)
    (hf : (fixed,free) ∈ zeroTwoSealShapes)
    (m : List (Edge Nat)) (hm : Suffix allowed free m) :
    (∃ c, colorProperty verts ((rings++fixed)++m) c) ∨
      (∃ s, cutProperty verts ((rings++fixed)++m) s) := by
  have H : (fixed,free) ∈ zeroTwoBankShapes := of_decide_eq_true (List.all_eq_true.mp zeroTwoBankMatching _ hf)
  obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp H
  obtain ⟨e,hee,hpair⟩ := List.mem_map.mp he
  have hfix : e.fixed=fixed := congrArg Prod.fst hpair
  have hfree : e.free=free := congrArg Prod.snd hpair
  have hs : Suffix allowed e.free m := hfree.symm ▸ hm
  simpa only [Outcome,hfix] using block_outcome b e hee hs

end H1Prefix.FourFourFiveFive



namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

def oneOneSealShapes : List (List (Edge Nat) × List Nat) := [
  ([(0,4),(1,8),(5,13),(2,14),(3,15),(6,9),(7,10)],[11,12,16,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,15),(6,9),(7,11)],[10,12,16,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,15),(6,9),(7,12)],[10,11,16,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,15),(6,10),(7,9)],[11,12,16,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,15),(6,10),(7,11)],[9,12,16,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,15),(6,10),(7,12)],[9,11,16,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,16),(6,9),(7,10)],[11,12,15,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,16),(6,9),(7,11)],[10,12,15,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,16),(6,9),(7,12)],[10,11,15,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,16),(6,10),(7,9)],[11,12,15,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,16),(6,10),(7,11)],[9,12,15,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,16),(6,10),(7,12)],[9,11,15,17]),
  ([(0,4),(1,8),(5,13),(2,14),(3,17),(6,9),(7,10)],[11,12,15,16]),
  ([(0,4),(1,8),(5,13),(2,14),(3,17),(6,9),(7,11)],[10,12,15,16]),
  ([(0,4),(1,8),(5,13),(2,14),(3,17),(6,9),(7,12)],[10,11,15,16]),
  ([(0,4),(1,8),(5,13),(2,14),(3,17),(6,10),(7,9)],[11,12,15,16]),
  ([(0,4),(1,8),(5,13),(2,14),(3,17),(6,10),(7,11)],[9,12,15,16]),
  ([(0,4),(1,8),(5,13),(2,14),(3,17),(6,10),(7,12)],[9,11,15,16]),
  ([(0,4),(1,8),(5,13),(2,15),(3,14),(6,9),(7,10)],[11,12,16,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,14),(6,9),(7,11)],[10,12,16,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,14),(6,9),(7,12)],[10,11,16,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,14),(6,10),(7,9)],[11,12,16,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,14),(6,10),(7,11)],[9,12,16,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,14),(6,10),(7,12)],[9,11,16,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,16),(6,9),(7,10)],[11,12,14,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,16),(6,9),(7,11)],[10,12,14,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,16),(6,9),(7,12)],[10,11,14,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,16),(6,10),(7,9)],[11,12,14,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,16),(6,10),(7,11)],[9,12,14,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,16),(6,10),(7,12)],[9,11,14,17]),
  ([(0,4),(1,8),(5,13),(2,15),(3,17),(6,9),(7,10)],[11,12,14,16]),
  ([(0,4),(1,8),(5,13),(2,15),(3,17),(6,9),(7,11)],[10,12,14,16]),
  ([(0,4),(1,8),(5,13),(2,15),(3,17),(6,9),(7,12)],[10,11,14,16]),
  ([(0,4),(1,8),(5,13),(2,15),(3,17),(6,10),(7,9)],[11,12,14,16]),
  ([(0,4),(1,8),(5,13),(2,15),(3,17),(6,10),(7,11)],[9,12,14,16]),
  ([(0,4),(1,8),(5,13),(2,15),(3,17),(6,10),(7,12)],[9,11,14,16]),
  ([(0,4),(1,8),(6,13),(2,14),(3,15),(5,9),(7,10)],[11,12,16,17]),
  ([(0,4),(1,8),(6,13),(2,14),(3,15),(5,9),(7,11)],[10,12,16,17]),
  ([(0,4),(1,8),(6,13),(2,14),(3,15),(5,9),(7,12)],[10,11,16,17]),
  ([(0,4),(1,8),(6,13),(2,14),(3,15),(5,10),(7,11)],[9,12,16,17]),
  ([(0,4),(1,8),(6,13),(2,14),(3,16),(5,9),(7,10)],[11,12,15,17]),
  ([(0,4),(1,8),(6,13),(2,14),(3,16),(5,9),(7,11)],[10,12,15,17]),
  ([(0,4),(1,8),(6,13),(2,14),(3,16),(5,9),(7,12)],[10,11,15,17]),
  ([(0,4),(1,8),(6,13),(2,14),(3,16),(5,10),(7,11)],[9,12,15,17]),
  ([(0,4),(1,8),(6,13),(2,14),(3,17),(5,9),(7,10)],[11,12,15,16]),
  ([(0,4),(1,8),(6,13),(2,14),(3,17),(5,9),(7,11)],[10,12,15,16]),
  ([(0,4),(1,8),(6,13),(2,14),(3,17),(5,9),(7,12)],[10,11,15,16]),
  ([(0,4),(1,8),(6,13),(2,14),(3,17),(5,10),(7,11)],[9,12,15,16]),
  ([(0,4),(1,8),(6,13),(2,15),(3,14),(5,9),(7,10)],[11,12,16,17]),
  ([(0,4),(1,8),(6,13),(2,15),(3,14),(5,9),(7,11)],[10,12,16,17]),
  ([(0,4),(1,8),(6,13),(2,15),(3,14),(5,9),(7,12)],[10,11,16,17]),
  ([(0,4),(1,8),(6,13),(2,15),(3,14),(5,10),(7,11)],[9,12,16,17]),
  ([(0,4),(1,8),(6,13),(2,15),(3,16),(5,9),(7,10)],[11,12,14,17]),
  ([(0,4),(1,8),(6,13),(2,15),(3,16),(5,9),(7,11)],[10,12,14,17]),
  ([(0,4),(1,8),(6,13),(2,15),(3,16),(5,9),(7,12)],[10,11,14,17]),
  ([(0,4),(1,8),(6,13),(2,15),(3,16),(5,10),(7,11)],[9,12,14,17]),
  ([(0,4),(1,8),(6,13),(2,15),(3,17),(5,9),(7,10)],[11,12,14,16]),
  ([(0,4),(1,8),(6,13),(2,15),(3,17),(5,9),(7,11)],[10,12,14,16]),
  ([(0,4),(1,8),(6,13),(2,15),(3,17),(5,9),(7,12)],[10,11,14,16]),
  ([(0,4),(1,8),(6,13),(2,15),(3,17),(5,10),(7,11)],[9,12,14,16]),
  ([(0,4),(2,8),(5,13),(1,14),(3,15),(6,9),(7,10)],[11,12,16,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,15),(6,9),(7,11)],[10,12,16,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,15),(6,9),(7,12)],[10,11,16,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,15),(6,10),(7,9)],[11,12,16,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,15),(6,10),(7,11)],[9,12,16,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,15),(6,10),(7,12)],[9,11,16,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,16),(6,9),(7,10)],[11,12,15,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,16),(6,9),(7,11)],[10,12,15,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,16),(6,9),(7,12)],[10,11,15,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,16),(6,10),(7,9)],[11,12,15,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,16),(6,10),(7,11)],[9,12,15,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,16),(6,10),(7,12)],[9,11,15,17]),
  ([(0,4),(2,8),(5,13),(1,14),(3,17),(6,9),(7,10)],[11,12,15,16]),
  ([(0,4),(2,8),(5,13),(1,14),(3,17),(6,9),(7,11)],[10,12,15,16]),
  ([(0,4),(2,8),(5,13),(1,14),(3,17),(6,9),(7,12)],[10,11,15,16]),
  ([(0,4),(2,8),(5,13),(1,14),(3,17),(6,10),(7,9)],[11,12,15,16]),
  ([(0,4),(2,8),(5,13),(1,14),(3,17),(6,10),(7,11)],[9,12,15,16]),
  ([(0,4),(2,8),(5,13),(1,14),(3,17),(6,10),(7,12)],[9,11,15,16]),
  ([(0,4),(2,8),(5,13),(1,15),(3,16),(6,9),(7,10)],[11,12,14,17]),
  ([(0,4),(2,8),(5,13),(1,15),(3,16),(6,9),(7,11)],[10,12,14,17]),

  ([(0,4),(2,8),(5,13),(1,15),(3,16),(6,9),(7,12)],[10,11,14,17]),
  ([(0,4),(2,8),(5,13),(1,15),(3,16),(6,10),(7,9)],[11,12,14,17]),
  ([(0,4),(2,8),(5,13),(1,15),(3,16),(6,10),(7,11)],[9,12,14,17]),
  ([(0,4),(2,8),(5,13),(1,15),(3,16),(6,10),(7,12)],[9,11,14,17]),
  ([(0,4),(2,8),(6,13),(1,14),(3,15),(5,9),(7,10)],[11,12,16,17]),
  ([(0,4),(2,8),(6,13),(1,14),(3,15),(5,9),(7,11)],[10,12,16,17]),
  ([(0,4),(2,8),(6,13),(1,14),(3,15),(5,9),(7,12)],[10,11,16,17]),
  ([(0,4),(2,8),(6,13),(1,14),(3,15),(5,10),(7,11)],[9,12,16,17]),
  ([(0,4),(2,8),(6,13),(1,14),(3,16),(5,9),(7,10)],[11,12,15,17]),
  ([(0,4),(2,8),(6,13),(1,14),(3,16),(5,9),(7,11)],[10,12,15,17]),
  ([(0,4),(2,8),(6,13),(1,14),(3,16),(5,9),(7,12)],[10,11,15,17]),
  ([(0,4),(2,8),(6,13),(1,14),(3,16),(5,10),(7,11)],[9,12,15,17]),
  ([(0,4),(2,8),(6,13),(1,14),(3,17),(5,9),(7,10)],[11,12,15,16]),
  ([(0,4),(2,8),(6,13),(1,14),(3,17),(5,9),(7,11)],[10,12,15,16]),
  ([(0,4),(2,8),(6,13),(1,14),(3,17),(5,9),(7,12)],[10,11,15,16]),
  ([(0,4),(2,8),(6,13),(1,14),(3,17),(5,10),(7,11)],[9,12,15,16]),
  ([(0,4),(2,8),(6,13),(1,15),(3,16),(5,9),(7,10)],[11,12,14,17]),
  ([(0,4),(2,8),(6,13),(1,15),(3,16),(5,9),(7,11)],[10,12,14,17]),
  ([(0,4),(2,8),(6,13),(1,15),(3,16),(5,9),(7,12)],[10,11,14,17]),
  ([(0,4),(2,8),(6,13),(1,15),(3,16),(5,10),(7,11)],[9,12,14,17])
]

abbrev OOProfile := Nat × Nat × Nat × Nat × Nat × Nat

def ooDistinct : List (Nat × Nat) :=
  ([1,2,3,4] : List Nat).flatMap fun a =>
    (([1,2,3,4] : List Nat).filter (· != a)).map fun b => (a,b)

def oneOneProfiles : List OOProfile :=
  ([1,2] : List Nat).flatMap fun i => ([1,2] : List Nat).flatMap fun j =>
    ooDistinct.flatMap fun (a,b) => ooDistinct.map fun (c,d) => (i,j,a,b,c,d)

def oneOneMoves : List Nat := [
  0,256,512,768,1024,1280,1344,1088,832,576,320,64,1536,1792,2048,2304,2560,2816,2880,2624,2368,2112,1856,1600,3072,3328,3584,3840,4096,4352,4416,4160,
  3904,3648,3392,3136,4608,4864,5120,5376,5632,5888,5952,5696,5440,5184,4928,4672,6144,6400,6656,6912,7168,7424,7488,7232,6976,6720,6464,6208,7680,7936,8192,8448,
  8704,8960,9024,8768,8512,8256,8000,7744,7808,8064,8320,8576,8832,9088,9152,8896,8640,8384,8128,7872,6272,6528,6784,7040,7296,7552,7616,7360,7104,6848,6592,6336,
  4736,4992,5248,5504,5760,6016,6080,5824,5568,5312,5056,4800,3200,3456,3712,3968,4224,4480,4544,4288,4032,3776,3520,3264,1664,1920,2176,2432,2688,2944,3008,2752,
  2496,2240,1984,1728,128,384,640,896,1152,1408,1472,1216,960,704,448,192,9216,9472,9728,9248,9984,9568,9504,10048,9312,9792,9536,9280,10240,10496,10752,10272,
  11008,10592,10528,11072,10336,10816,10560,10304,11264,11520,11776,11296,12032,11616,11552,12096,11360,11840,11584,11328,12288,12544,12800,12320,13056,12640,12576,13120,12384,12864,12608,12352,
  13312,13568,13824,13344,14080,13664,13600,14144,13408,13888,13632,13376,14336,14592,14848,14368,15104,14688,14624,15168,14432,14912,14656,14400,14464,14720,14976,14496,15232,14816,14752,15296,
  14560,15040,14784,14528,13440,13696,13952,13472,14208,13792,13728,14272,13536,14016,13760,13504,12416,12672,12928,12448,13184,12768,12704,13248,12512,12992,12736,12480,11392,11648,11904,11424,
  12160,11744,11680,12224,11488,11968,11712,11456,10368,10624,10880,10400,11136,10720,10656,11200,10464,10944,10688,10432,9344,9600,9856,9376,10112,9696,9632,10176,9440,9920,9664,9408,
  15360,15616,15872,16128,16384,16640,16704,16448,16192,15936,15680,15424,16896,17152,17408,17664,17920,18176,18240,17984,17728,17472,17216,16960,18432,18688,18944,19200,19456,19712,19776,19520,
  19264,19008,18752,18496,15364,15620,15876,16132,16388,16644,16708,16452,16196,15940,15684,15428,19968,20224,20480,20736,20992,21248,21312,21056,20800,20544,20288,20032,17028,17284,17540,17796,
  18052,18308,18372,18116,17860,17604,17348,17092,16900,17156,17412,17668,17924,18180,18244,17988,17732,17476,17220,16964,20096,20352,20608,20864,21120,21376,21440,21184,20928,20672,20416,20160,
  15492,15748,16004,16260,16516,16772,16836,16580,16324,16068,15812,15556,18560,18816,19072,19328,19584,19840,19904,19648,19392,19136,18880,18624,17024,17280,17536,17792,18048,18304,18368,18112,
  17856,17600,17344,17088,15488,15744,16000,16256,16512,16768,16832,16576,16320,16064,15808,15552,21504,21760,22016,21536,22272,21856,21792,22336,21600,22080,21824,21568,22528,22784,23040,22560,
  23296,22880,22816,23360,22624,23104,22848,22592,23552,23808,24064,23584,24320,23904,23840,24384,23648,24128,23872,23616,21508,21764,22020,21540,22276,21860,21796,22340,21604,22084,21828,21572,
  24576,24832,25088,24608,25344,24928,24864,25408,24672,25152,24896,24640,22660,22916,23172,22692,23428,23012,22948,23492,22756,23236,22980,22724,22532,22788,23044,22564,23300,22884,22820,23364,
  22628,23108,22852,22596,24704,24960,25216,24736,25472,25056,24992,25536,24800,25280,25024,24768,21636,21892,22148,21668,22404,21988,21924,22468,21732,22212,21956,21700,23680,23936,24192,23712,
  24448,24032,23968,24512,23776,24256,24000,23744,22656,22912,23168,22688,23424,23008,22944,23488,22752,23232,22976,22720,21632,21888,22144,21664,22400,21984,21920,22464,21728,22208,21952,21696
]

def ooRaw (p : OOProfile) : List (Edge Nat) :=
  let (i,j,a,b,c,d) := p
  [(0,4),(i,8),(4+j,13),(if i=1 then 2 else 1,13+a),(3,13+b),
    (4+(if j=1 then 2 else 1),8+c),(7,8+d)]

def ooMove (z x : Nat) : Nat :=
  let a := z%4
  let b := (z/8)%4
  if x<4 then (a+(if z.testBit 2 then 4-x else x))%4
  else if x<8 then 4+(b+(if z.testBit 5 then 8-x else x-4))%4
  else if x<13 then 8+(if z.testBit 6 then 13-x else x-8)%5
  else 13+(if z.testBit 7 then 18-x else x-13)%5

def ooMoveCheck (p : OOProfile) (z : Nat) : Bool :=
  match oneOneSealShapes[z/256]? with
  | none => false
  | some (f,_) => f.all fun (a,b) => (ooMove z a,ooMove z b) ∈ ooRaw p

theorem oneOneMoves_length : oneOneMoves.length = oneOneProfiles.length := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem oneOneMoves_checked :
    ((oneOneProfiles.zip oneOneMoves).all fun (p,z) => ooMoveCheck p z) = true := by
  decide +kernel

private theorem zip_oo_exists {A B : Type} {as : List A} {bs : List B} {x : A}
    (hx : x ∈ as) (hlen : bs.length=as.length) : ∃ y, (x,y) ∈ as.zip bs := by
  induction as generalizing bs with
  | nil => simp at hx
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rcases List.mem_cons.mp hx with he|he
      · subst a
        exact ⟨b,by simp⟩
      · obtain ⟨y,hy⟩ := ih he (by simpa using hlen)
        exact ⟨y,by simp [hy]⟩

theorem oneOne_profile_orbit {p : OOProfile} (hp : p ∈ oneOneProfiles) :
    ∃ f r, (f,r) ∈ oneOneSealShapes ∧
      ∃ z, ∀ a b : Nat, (a,b) ∈ f → (ooMove z a,ooMove z b) ∈ ooRaw p := by
  obtain ⟨z,hz⟩ := zip_oo_exists hp oneOneMoves_length
  have h := List.all_eq_true.mp oneOneMoves_checked (p,z) hz
  change ooMoveCheck p z=true at h
  cases he : oneOneSealShapes[z / 256]? with
  | none => simp [ooMoveCheck,he] at h
  | some shape =>
    rcases shape with ⟨f,r⟩
    have hh : (f.all fun (a,b) => (ooMove z a,ooMove z b) ∈ ooRaw p) = true := by
      simpa only [ooMoveCheck,he] using h
    refine ⟨f,r,List.mem_of_getElem? he,z,?_⟩
    intro a b hAB
    exact of_decide_eq_true (List.all_eq_true.mp hh (a,b) hAB)

def oneOneBankShapes : List (List (Edge Nat) × List Nat) :=
  blocks.flatMap fun b => b.entries.map fun e => (e.fixed,e.free)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem oneOneBankMatching : (oneOneSealShapes.all fun p => p ∈ oneOneBankShapes)=true := by
  decide +kernel

theorem oneOne_bank_outcome (fixed : List (Edge Nat)) (free : List Nat)
    (hf : (fixed,free) ∈ oneOneSealShapes)
    (m : List (Edge Nat)) (hm : Suffix allowed free m) :
    (∃ c, colorProperty verts ((rings++fixed)++m) c) ∨
      (∃ s, cutProperty verts ((rings++fixed)++m) s) := by
  have H : (fixed,free) ∈ oneOneBankShapes := of_decide_eq_true (List.all_eq_true.mp oneOneBankMatching _ hf)
  obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp H
  obtain ⟨e,hee,hpair⟩ := List.mem_map.mp he
  have hfix : e.fixed=fixed := congrArg Prod.fst hpair
  have hfree : e.free=free := congrArg Prod.snd hpair
  have hs : Suffix allowed e.free m := hfree.symm ▸ hm
  simpa only [Outcome,hfix] using block_outcome b e hee hs

end H1Prefix.FourFourFiveFive



namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

private theorem D4Vals : ∀ (u i : Fin 4) (r : Bool),
    (D4455 u r i).val = (u.val+(if r then 4-i.val else i.val))%4 := by decide +kernel
private theorem D5Vals : ∀ (i : Fin 5) (r : Bool),
    (D4455 0 r i).val = (if r then 5-i.val else i.val)%5 := by decide +kernel

def ztChartMove (z : Nat) : Chart4455 ≃ Chart4455 :=
  moveChart4455 ⟨z%4,Nat.mod_lt _ (by decide)⟩ ⟨(z/8)%4,Nat.mod_lt _ (by decide)⟩
    0 0 (z.testBit 2) (z.testBit 5) (z.testBit 6) (z.testBit 7)

theorem ztChartMove_code (z : Nat) (x : Chart4455) :
    code4455 (ztChartMove z x) = ztMove z (code4455 x) := by
  rcases x with i | (i | (i | i))
  · change code4455 (Ring0 (D4455 ⟨z%4,_⟩ (z.testBit 2) i)) = _
    change (D4455 ⟨z%4,_⟩ (z.testBit 2) i).val = ztMove z i.val
    rw [D4Vals]
    unfold ztMove
    rw [if_pos i.isLt]
  · change code4455 (Ring1 (D4455 ⟨(z/8)%4,_⟩ (z.testBit 5) i)) = _
    simp only [code_Ring1,D4Vals,ztMove]
    have hlt := i.isLt
    simp only [if_neg (show ¬ (4+i.val)<4 by omega),if_pos (show 4+i.val<8 by omega),
      show 8-(4+i.val)=4-i.val by omega, show 4+i.val-4=i.val by omega]
  · change code4455 (Ring2 (D4455 0 (z.testBit 6) i)) = _
    simp only [code_Ring2,D5Vals,ztMove]
    have hlt := i.isLt
    simp only [if_neg (show ¬ (8+i.val)<4 by omega),if_neg (show ¬ (8+i.val)<8 by omega),
      if_pos (show 8+i.val<13 by omega),show 13-(8+i.val)=5-i.val by omega,
      show 8+i.val-8=i.val by omega]
  · change code4455 (Ring3 (D4455 0 (z.testBit 7) i)) = _
    simp only [code_Ring3,D5Vals,ztMove]
    have hlt := i.isLt
    simp only [if_neg (show ¬ (13+i.val)<4 by omega),if_neg (show ¬ (13+i.val)<8 by omega),
      if_neg (show ¬ (13+i.val)<13 by omega),show 18-(13+i.val)=5-i.val by omega,
      show 13+i.val-13=i.val by omega]

theorem ztChartMove_ring (z : Nat) (x y : Chart4455) :
    ringAdj4455 (ztChartMove z x) (ztChartMove z y) ↔ ringAdj4455 x y :=
  moveChart4455_ring _ _ _ _ _ _ _ _ _ _
theorem ztChartMove_tag (z : Nat) (x : Chart4455) :
    Tag4455 (ztChartMove z x) = Tag4455 x := moveChart4455_tag _ _ _ _ _ _ _ _ _

theorem zeroTwoShapeEnvelope :
    (zeroTwoSealShapes.all fun (f,r) =>
      (freeFromFixed f == r) && (f.all fun (a,b) => a<18 && b<18)) = true := by
  decide +kernel

theorem oneOneShapeEnvelope :
    (oneOneSealShapes.all fun (f,r) =>
      (freeFromFixed f == r) && (f.all fun (a,b) => a<18 && b<18)) = true := by
  decide +kernel

theorem rawProfile_direct_transport (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (e₀ : Chart4455 ≃ Chart4455)
    (hR : ∀ x y, ringAdj4455 (e₀ x) (e₀ y) ↔ ringAdj4455 x y)
    (hT : ∀ x, Tag4455 (e₀ x)=Tag4455 x)
    (raw fixed : List (Edge Nat)) (r : List Nat) (z : Nat)
    (hRaw : ∀ a b, (a,b)∈raw → m (e₀ (decode4455 a)) = e₀ (decode4455 b))
    (hFix : ∀ a b, (a,b)∈fixed → (ztMove z a, ztMove z b) ∈ raw)
    (hv : ∀ a b, (a,b)∈fixed → a<18 ∧ b<18)
    (hFree : freeFromFixed fixed=r) :
    ∃ (e : Chart4455 ≃ Chart4455) (ss : List (Edge Nat)),
      Suffix allowed r ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  let e := (ztChartMove z).trans e₀
  have hF (a b : Nat) (h : (a,b)∈fixed) : m (e (decode4455 a))=e (decode4455 b) := by
    have ea : decode4455 (ztMove z a)=ztChartMove z (decode4455 a) := by
      have h' := (ztChartMove_code z (decode4455 a)).trans
        (congrArg (ztMove z) (code_decode4455 (hv a b h).1))
      exact (congrArg decode4455 h').symm.trans (decode_code4455 _)
    have eb : decode4455 (ztMove z b)=ztChartMove z (decode4455 b) := by
      have h' := (ztChartMove_code z (decode4455 b)).trans
        (congrArg (ztMove z) (code_decode4455 (hv a b h).2))
      exact (congrArg decode4455 h').symm.trans (decode_code4455 _)
    have hh := hRaw _ _ (hFix a b h)
    rw [ea,eb] at hh
    exact hh
  have heT (x : Chart4455) : Tag4455 (e x)=Tag4455 x := by
    change Tag4455 (e₀ (ztChartMove z x)) = _
    rw [hT,ztChartMove_tag]
  have hA (x y : Chart4455) (h : m (e x)=e y) : allowed (code4455 x) (code4455 y)=true := by
    have hh := hTag (e x)
    rw [h,heT,heT] at hh
    exact tag4455_allowed _ _ hh
  obtain ⟨ss,hs,he⟩ := normalize_fixed4455 m hm hn e fixed hv hF hA
  exact ⟨e,ss,hFree ▸ hs,fun x y => (hR _ _).trans (ztChartMove_ring _ _ _),he⟩

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

theorem decode4455_Ring1 (a : Fin 4) : decode4455 (4+a.val)=Ring1 a := by simpa only [code_Ring1] using decode_code4455 (Ring1 a)
theorem decode4455_Ring2 (a : Fin 5) : decode4455 (8+a.val)=Ring2 a := by simpa using decode_code4455 (Ring2 a)
theorem decode4455_Ring3 (a : Fin 5) : decode4455 (13+a.val)=Ring3 a := by simpa using decode_code4455 (Ring3 a)
theorem decode4455_Ring0 (a : Fin 4) : decode4455 a.val=Ring0 a := by simpa only [code_Ring0] using decode_code4455 (Ring0 a)

theorem decode4455_0 : decode4455 0=Ring0 0 := rfl
theorem decode4455_4 : decode4455 4=Ring1 0 := rfl
theorem decode4455_8 : decode4455 8=Ring2 0 := rfl
theorem decode4455_13 : decode4455 13=Ring3 0 := rfl
theorem decode4455_3 : decode4455 3=Ring0 3 := rfl
theorem decode4455_7 : decode4455 7=Ring1 3 := rfl

private theorem gap4_mem : ∀ a : Fin 2, (slot4 a).val ∈ ([1,2] : List Nat) := by decide +kernel
private theorem punctured_mem : ∀ a : Fin 5, a ≠ 0 → a.val ∈ ([1,2,3,4] : List Nat) := by decide +kernel

theorem oneOneProfiles_intro (i j : Fin 2) (a b c d : Fin 5)
    (hab : a ≠ b) (hcd : c ≠ d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ((slot4 i).val,(slot4 j).val,a.val,b.val,c.val,d.val) ∈ oneOneProfiles := by
  have pair (x y : Fin 5) (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0) :
      (x.val,y.val) ∈ ooDistinct := by
    unfold ooDistinct
    apply List.mem_flatMap.mpr
    refine ⟨x.val,punctured_mem x hx,List.mem_map.mpr ⟨y.val,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨punctured_mem y hy,bne_iff_ne.mpr (fun h => hxy (Fin.ext h).symm)⟩
  unfold oneOneProfiles
  exact List.mem_flatMap.mpr ⟨_,gap4_mem i,List.mem_flatMap.mpr ⟨_,gap4_mem j,
    List.mem_flatMap.mpr ⟨_,pair a b hab ha hb,List.mem_map.mpr ⟨_,pair c d hcd hc hd,rfl⟩⟩⟩⟩

theorem oneOne4455_from_ports (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (x₀ x₁ y₀ y₁ : Fin 4) (u v : Fin 5)
    (h01 : m (Ring0 x₀)=Ring1 y₀)
    (h02 : m (Ring0 x₁)=Ring2 u) (h13 : m (Ring1 y₁)=Ring3 v)
    (hOther0 : ∀ a : Fin 4, a ≠ x₀ → a ≠ x₁ → ∃ b : Fin 5, m (Ring0 a)=Ring3 b)
    (hOther1 : ∀ a : Fin 4, a ≠ y₀ → a ≠ y₁ → ∃ b : Fin 5, m (Ring1 a)=Ring2 b) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ oneOneSealShapes ∧
      Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  have hx : x₀ ≠ x₁ := by
    intro h
    have hh := h01
    rw [h,h02] at hh
    cases hh
  have hy : y₀ ≠ y₁ := by
    intro h
    have hh := hm (Ring0 x₀)
    rw [h01,h,h13] at hh
    cases hh
  obtain ⟨a,ra,i,ha0,ha1⟩ := squareTwoPort x₀ x₁ hx
  obtain ⟨b,rb,j,hb0,hb1⟩ := squareTwoPort y₀ y₁ hy
  let A := D4455 a ra
  let B := D4455 b rb
  obtain ⟨z₁,hz₁⟩ := hOther0 (A (spare4 i))
    (fun h => spare_ne_0 i (A.injective (h.trans ha0.symm)))
    (fun h => spare_ne_slot i (A.injective (h.trans ha1.symm)))
  obtain ⟨z₂,hz₂⟩ := hOther0 (A 3)
    (fun h => (by decide : (3 : Fin 4) ≠ 0) (A.injective (h.trans ha0.symm)))
    (fun h => three_ne_slot i (A.injective (h.trans ha1.symm)))
  obtain ⟨w₁,hw₁⟩ := hOther1 (B (spare4 j))
    (fun h => spare_ne_0 j (B.injective (h.trans hb0.symm)))
    (fun h => spare_ne_slot j (B.injective (h.trans hb1.symm)))
  obtain ⟨w₂,hw₂⟩ := hOther1 (B 3)
    (fun h => (by decide : (3 : Fin 4) ≠ 0) (B.injective (h.trans hb0.symm)))
    (fun h => three_ne_slot j (B.injective (h.trans hb1.symm)))
  let U := D4455 u false
  let V := D4455 v false
  have hU0 : U 0 = u := by change u+0=u; simp
  have hV0 : V 0 = v := by change v+0=v; simp
  let pa := V.symm z₁
  let pb := V.symm z₂
  let pc := U.symm w₁
  let pd := U.symm w₂
  have hab : pa ≠ pb := by
    intro h
    have hh := V.symm.injective h
    have he := hz₁.trans ((congrArg Ring3 hh).trans hz₂.symm)
    exact spare_ne_three i (A.injective (Sum.inl.inj (hm.injective he)))
  have hcd : pc ≠ pd := by
    intro h
    have hh := U.symm.injective h
    have he := hw₁.trans ((congrArg Ring2 hh).trans hw₂.symm)
    exact spare_ne_three j (B.injective (Sum.inl.inj (Sum.inr.inj (hm.injective he))))
  have hVne (t : Fin 4) (z : Fin 5) (h : m (Ring0 t)=Ring3 z) : V.symm z ≠ 0 := by
    intro hh
    have hz : z=v := (V.apply_symm_apply z).symm.trans ((congrArg V hh).trans hV0)
    rw [hz] at h
    have he := hm.injective (h.trans h13.symm)
    cases he
  have hUne (t : Fin 4) (w : Fin 5) (h : m (Ring1 t)=Ring2 w) : U.symm w ≠ 0 := by
    intro hh
    have hw : w=u := (U.apply_symm_apply w).symm.trans ((congrArg U hh).trans hU0)
    rw [hw] at h
    have he := hm.injective (h.trans h02.symm)
    cases he
  let p : OOProfile := ((slot4 i).val,(slot4 j).val,pa.val,pb.val,pc.val,pd.val)
  have hp : p ∈ oneOneProfiles := oneOneProfiles_intro _ _ _ _ _ _ hab hcd
    (hVne _ _ hz₁) (hVne _ _ hz₂) (hUne _ _ hw₁) (hUne _ _ hw₂)
  obtain ⟨f,r,hf,z,hz⟩ := oneOne_profile_orbit hp
  let E := moveChart4455 a b u v ra rb false false
  have hRaw (a b : Nat) (h : (a,b) ∈ ooRaw p) :
      m (E (decode4455 a))=E (decode4455 b) := by
    simp only [ooRaw,p,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩
    · rw [decode4455_0,decode4455_4]
      change m (Ring0 (A 0))=Ring1 (B 0)
      rwa [ha0,hb0]
    · rw [decode4455_Ring0 (slot4 i),decode4455_8]
      change m (Ring0 (A (slot4 i)))=Ring2 (U 0)
      rwa [ha1,hU0]
    · rw [decode4455_Ring1 (slot4 j),decode4455_13]
      change m (Ring1 (B (slot4 j)))=Ring3 (V 0)
      rwa [hb1,hV0]
    · have hSpare : (if (slot4 i).val=1 then 2 else 1) = (spare4 i).val := by
        have hh : ∀ i : Fin 2, (if (slot4 i).val=1 then 2 else 1)=(spare4 i).val := by decide
        exact hh i
      rw [hSpare,decode4455_Ring0 (spare4 i),decode4455_Ring3 pa]
      change m (Ring0 (A (spare4 i)))=Ring3 (V (V.symm z₁))
      rwa [V.apply_symm_apply]
    · rw [decode4455_3,decode4455_Ring3 pb]
      change m (Ring0 (A 3))=Ring3 (V (V.symm z₂))
      rwa [V.apply_symm_apply]
    · have hSpare : (if (slot4 j).val=1 then 2 else 1) = (spare4 j).val := by
        have hh : ∀ j : Fin 2, (if (slot4 j).val=1 then 2 else 1)=(spare4 j).val := by decide
        exact hh j
      rw [hSpare,decode4455_Ring1 (spare4 j),decode4455_Ring2 pc]
      change m (Ring1 (B (spare4 j)))=Ring2 (U (U.symm w₁))
      rwa [U.apply_symm_apply]
    · rw [decode4455_7,decode4455_Ring2 pd]
      change m (Ring1 (B 3))=Ring2 (U (U.symm w₂))
      rwa [U.apply_symm_apply]
  have hFix (a b : Nat) (h : (a,b)∈f) : (ztMove z a,ztMove z b)∈ooRaw p := hz a b h
  have env := List.all_eq_true.mp oneOneShapeEnvelope (f,r) hf
  simp only [Bool.and_eq_true,beq_iff_eq] at env
  have hvFix (a b : Nat) (h : (a,b)∈f) : a<18 ∧ b<18 := by
    have q := List.all_eq_true.mp env.2 (a,b) h
    simpa using q
  obtain ⟨e,ss,hs,hR,hM⟩ := rawProfile_direct_transport m hm hn hTag E
    (moveChart4455_ring a b u v ra rb false false)
    (moveChart4455_tag a b u v ra rb false false) _ f r z hRaw hFix hvFix env.1
  exact ⟨e,f,ss,env.1.symm ▸ hf,env.1.symm ▸ hs,hR,hM⟩

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open Finset H1Prefix.Seals

private theorem onePairWitness4455 (m : Chart4455 → Chart4455) (i j : Fin 4)
    (h : pair4455 m i j=1) :
    ∃ a : Chart4455, Tag4455 a=i ∧ Tag4455 (m a)=j ∧ pairPart m i j = {a} := by
  have hlt : 0 < (pairPart m i j).card := by change 0 < pair4455 m i j; omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hlt
  have he : pairPart m i j = {a} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha)
    simp only [Finset.card_singleton]
    change pair4455 m i j ≤ 1
    omega
  exact ⟨a,(pairMem4455.mp ha).1,(pairMem4455.mp ha).2,he⟩

/-- Equal-degree rows make the small-pair cases completely rigid. -/
private theorem pair4455_arithmetic (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x)) :
    let x := pair4455 m 0 1
    let y := pair4455 m 0 2
    let z := pair4455 m 0 3
    pair4455 m 1 0=x ∧ pair4455 m 1 2=z ∧ pair4455 m 1 3=y ∧
      pair4455 m 2 3=x+1 ∧ x+y+z=4 := by
  dsimp
  have h₀ := pair4455_row m 0
  have h₁ := pair4455_row m 1
  have h₂ := pair4455_row m 2
  have h₃ := pair4455_row m 3
  simp only [pair4455_diag m hTag] at h₀ h₁ h₂ h₃
  change 0 + pair4455 m 0 1 + pair4455 m 0 2 + pair4455 m 0 3 = 4 at h₀
  change pair4455 m 1 0 + 0 + pair4455 m 1 2 + pair4455 m 1 3 = 4 at h₁
  change pair4455 m 2 0 + pair4455 m 2 1 + 0 + pair4455 m 2 3 = 5 at h₂
  change pair4455 m 3 0 + pair4455 m 3 1 + pair4455 m 3 2 + 0 = 5 at h₃
  have s01 := pair4455_symm m hm 0 1
  have s02 := pair4455_symm m hm 0 2
  have s03 := pair4455_symm m hm 0 3
  have s12 := pair4455_symm m hm 1 2
  have s13 := pair4455_symm m hm 1 3
  have s23 := pair4455_symm m hm 2 3
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem oneOne4455_chart_counts (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (hx : pair4455 m 0 1=1) (hy : pair4455 m 0 2=1) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ oneOneSealShapes ∧
      Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  obtain ⟨h10,h12,h13,h23,hsum⟩ := pair4455_arithmetic m hm hTag
  have h10' : pair4455 m 1 0=1 := h10.trans hx
  have h13' : pair4455 m 1 3=1 := h13.trans hy
  obtain ⟨p₀,hp₀,hp₁,H01⟩ := onePairWitness4455 m 0 1 hx
  obtain ⟨q₀,hq₀,hq₁,H02⟩ := onePairWitness4455 m 0 2 hy
  obtain ⟨q₁,hq₂,hq₃,H13⟩ := onePairWitness4455 m 1 3 h13'
  obtain ⟨a₀,rfl⟩ := chartLabel0 p₀ hp₀
  obtain ⟨a₁,rfl⟩ := chartLabel0 q₀ hq₀
  obtain ⟨b₁,rfl⟩ := chartLabel1 q₁ hq₂
  obtain ⟨b₀,hab⟩ := chartLabel1 _ hp₁
  obtain ⟨u,hau⟩ := chartLabel2 _ hq₁
  obtain ⟨v,hbv⟩ := chartLabel3 _ hq₃
  have hba := hm (Ring0 a₀)
  rw [hab] at hba
  have he10 : pairPart m 1 0 = {Ring1 b₀} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      (pairMem4455.mpr ⟨rfl,by rw [hba];rfl⟩))
    simp only [Finset.card_singleton]
    change pair4455 m 1 0 ≤ 1
    omega
  have other0 (x : Fin 4) (h₁ : x ≠ a₀) (h₂ : x ≠ a₁) : ∃ y, m (Ring0 x)=Ring3 y := by
    have h := hTag (Ring0 x)
    cases hh : m (Ring0 x) with
    | inl z => simp [hh,Tag4455] at h
    | inr z =>
      rcases z with z | (z | z)
      · have h' : Ring0 x ∈ pairPart m 0 1 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        rw [H01] at h'
        exact (h₁ (Sum.inl.inj (Finset.mem_singleton.mp h'))).elim
      · have h' : Ring0 x ∈ pairPart m 0 2 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        rw [H02] at h'
        exact (h₂ (Sum.inl.inj (Finset.mem_singleton.mp h'))).elim
      · exact ⟨z,rfl⟩
  have other1 (x : Fin 4) (h₁ : x ≠ b₀) (h₂ : x ≠ b₁) : ∃ y, m (Ring1 x)=Ring2 y := by
    have h := hTag (Ring1 x)
    cases hh : m (Ring1 x) with
    | inl z =>
      have h' : Ring1 x ∈ pairPart m 1 0 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
      rw [he10] at h'
      exact (h₁ (Sum.inl.inj (Sum.inr.inj (Finset.mem_singleton.mp h')))).elim
    | inr z =>
      rcases z with z | (z | z)
      · simp [hh,Tag4455] at h
      · exact ⟨z,rfl⟩
      · have h' : Ring1 x ∈ pairPart m 1 3 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        rw [H13] at h'
        exact (h₂ (Sum.inl.inj (Sum.inr.inj (Finset.mem_singleton.mp h')))).elim
  exact oneOne4455_from_ports m hm hn hTag _ _ _ _ _ _ hab hau hbv other0 other1

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

private theorem zeroTwoProfiles_intro (i j : Fin 2) (a b c d : Fin 5)
    (hab : a ≠ b) (hcd : c ≠ d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ((slot4 i).val,(slot4 j).val,a.val,b.val,c.val,d.val) ∈ zeroTwoProfiles := by
  have pair (x y : Fin 5) (hxy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0) :
      (x.val,y.val) ∈ ztDistinct := by
    unfold ztDistinct
    apply List.mem_flatMap.mpr
    refine ⟨x.val,punctured_mem x hx,List.mem_map.mpr ⟨y.val,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨punctured_mem y hy,bne_iff_ne.mpr (fun h => hxy (Fin.ext h).symm)⟩
  unfold zeroTwoProfiles
  exact List.mem_flatMap.mpr ⟨_,gap4_mem i,List.mem_flatMap.mpr ⟨_,gap4_mem j,
    List.mem_flatMap.mpr ⟨_,pair a b hab ha hb,List.mem_map.mpr ⟨_,pair c d hcd hc hd,rfl⟩⟩⟩⟩

def zeroTwoLeft (a b : Fin 5) : List Nat :=
  ([1,2,3,4] : List Nat).filter fun n => n != a.val && n != b.val

def leftZeroTwo (a b : Fin 5) : Fin 5 :=
  ⟨(zeroTwoLeft a b)[0]! % 5,Nat.mod_lt _ (by decide)⟩
def rightZeroTwo (a b : Fin 5) : Fin 5 :=
  ⟨(zeroTwoLeft a b)[1]! % 5,Nat.mod_lt _ (by decide)⟩

private theorem zeroTwoLeft_spec : ∀ a b : Fin 5, a ≠ b → a ≠ 0 → b ≠ 0 →
    let s := leftZeroTwo a b
    let t := rightZeroTwo a b
    s≠0 ∧ t≠0 ∧ s≠a ∧ s≠b ∧ t≠a ∧ t≠b ∧ s≠t ∧
    s.val=(zeroTwoLeft a b)[0]! ∧ t.val=(zeroTwoLeft a b)[1]! := by decide +kernel

theorem zeroTwo4455_from_ports (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (x₀ x₁ : Fin 4) (u u₀ u₁ v : Fin 5)
    (hx : x₀ ≠ x₁) (hBridge : m (Ring2 u)=Ring3 v)
    (h02₀ : m (Ring0 x₀)=Ring2 u₀) (h02₁ : m (Ring0 x₁)=Ring2 u₁)
    (hOther0 : ∀ a : Fin 4, a ≠ x₀ → a ≠ x₁ → ∃ b : Fin 5, m (Ring0 a)=Ring3 b)
    (hOther2 : ∀ a : Fin 5, a ≠ u → a ≠ u₀ → a ≠ u₁ → ∃ b : Fin 4, m (Ring2 a)=Ring1 b) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ zeroTwoSealShapes ∧
      Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  obtain ⟨a,ra,i,ha0,ha1⟩ := squareTwoPort x₀ x₁ hx
  let A := D4455 a ra
  obtain ⟨z₁,hz₁⟩ := hOther0 (A (spare4 i))
    (fun h => spare_ne_0 i (A.injective (h.trans ha0.symm)))
    (fun h => spare_ne_slot i (A.injective (h.trans ha1.symm)))
  obtain ⟨z₂,hz₂⟩ := hOther0 (A 3)
    (fun h => (by decide : (3 : Fin 4) ≠ 0) (A.injective (h.trans ha0.symm)))
    (fun h => three_ne_slot i (A.injective (h.trans ha1.symm)))
  let U := D4455 u false
  let V := D4455 v false
  have hU0 : U 0 = u := by change u+0=u; simp
  have hV0 : V 0 = v := by change v+0=v; simp
  let pa := U.symm u₀
  let pb := U.symm u₁
  let pc := V.symm z₁
  let pd := V.symm z₂
  have hab : pa ≠ pb := by
    intro h
    have hh := U.symm.injective h
    exact hx (Sum.inl.inj (hm.injective (h02₀.trans ((congrArg Ring2 hh).trans h02₁.symm))))
  have hcd : pc ≠ pd := by
    intro h
    have hh := V.symm.injective h
    have he := hz₁.trans ((congrArg Ring3 hh).trans hz₂.symm)
    exact spare_ne_three i (A.injective (Sum.inl.inj (hm.injective he)))
  have notBridge2 (t : Fin 4) (w : Fin 5) (h : m (Ring0 t)=Ring2 w) : U.symm w ≠ 0 := by
    intro hh
    have hw : w=u := (U.apply_symm_apply w).symm.trans ((congrArg U hh).trans hU0)
    rw [hw] at h
    have he := hm (Ring0 t)
    rw [h,hBridge] at he
    cases he
  have notBridge3 (t : Fin 4) (w : Fin 5) (h : m (Ring0 t)=Ring3 w) : V.symm w ≠ 0 := by
    intro hh
    have hw : w=v := (V.apply_symm_apply w).symm.trans ((congrArg V hh).trans hV0)
    rw [hw] at h
    have he := hm.injective (h.trans hBridge.symm)
    cases he
  have hpa : pa ≠ 0 := notBridge2 _ _ h02₀
  have hpb : pb ≠ 0 := notBridge2 _ _ h02₁
  have hpc : pc ≠ 0 := notBridge3 _ _ hz₁
  have hpd : pd ≠ 0 := notBridge3 _ _ hz₂
  obtain ⟨s0,t0,sa,sb,ta,tb,hst,sNat,tNat⟩ := zeroTwoLeft_spec pa pb hab hpa hpb
  let S := leftZeroTwo pa pb
  let T := rightZeroTwo pa pb
  obtain ⟨b₀,hb₀⟩ := hOther2 (U S)
    (fun h => s0 (U.injective (h.trans hU0.symm)))
    (fun h => sa (U.injective (h.trans (U.apply_symm_apply u₀).symm)))
    (fun h => sb (U.injective (h.trans (U.apply_symm_apply u₁).symm)))
  obtain ⟨b₁,hb₁⟩ := hOther2 (U T)
    (fun h => t0 (U.injective (h.trans hU0.symm)))
    (fun h => ta (U.injective (h.trans (U.apply_symm_apply u₀).symm)))
    (fun h => tb (U.injective (h.trans (U.apply_symm_apply u₁).symm)))
  have hBn : b₀ ≠ b₁ := by
    intro h
    have hh := hm.injective (hb₀.trans ((congrArg Ring1 h).trans hb₁.symm))
    exact hst (U.injective (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hh))))
  obtain ⟨b,rb,j,hb0,hb1⟩ := squareTwoPort b₀ b₁ hBn
  let B := D4455 b rb
  let p : ZTProfile := ((slot4 i).val,(slot4 j).val,pa.val,pb.val,pc.val,pd.val)
  have hp : p ∈ zeroTwoProfiles := zeroTwoProfiles_intro _ _ _ _ _ _ hab hcd hpa hpb hpc hpd
  obtain ⟨f,r,hf,z,hz⟩ := zeroTwo_profile_orbit hp
  let E := moveChart4455 a b u v ra rb false false
  have hRaw (a b : Nat) (h : (a,b) ∈ ztRaw p) :
      m (E (decode4455 a))=E (decode4455 b) := by
    simp only [ztRaw,p,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩
    · rw [decode4455_8,decode4455_13]
      change m (Ring2 (U 0))=Ring3 (V 0)
      rwa [hU0,hV0]
    · rw [decode4455_0,decode4455_Ring2 pa]
      change m (Ring0 (A 0))=Ring2 (U (U.symm u₀))
      rwa [ha0,U.apply_symm_apply]
    · rw [decode4455_Ring0 (slot4 i),decode4455_Ring2 pb]
      change m (Ring0 (A (slot4 i)))=Ring2 (U (U.symm u₁))
      rwa [ha1,U.apply_symm_apply]
    · have hSpare : (if (slot4 i).val=1 then 2 else 1) = (spare4 i).val := by
        have hh : ∀ i : Fin 2, (if (slot4 i).val=1 then 2 else 1)=(spare4 i).val := by decide
        exact hh i
      rw [hSpare,decode4455_Ring0 (spare4 i),decode4455_Ring3 pc]
      change m (Ring0 (A (spare4 i)))=Ring3 (V (V.symm z₁))
      rwa [V.apply_symm_apply]
    · rw [decode4455_3,decode4455_Ring3 pd]
      change m (Ring0 (A 3))=Ring3 (V (V.symm z₂))
      rwa [V.apply_symm_apply]
    · change m (E (decode4455 4))=E (decode4455 (8+(zeroTwoLeft pa pb)[0]!))
      have hS : S.val = (zeroTwoLeft pa pb)[0]! := sNat
      rw [← hS,decode4455_4,decode4455_Ring2 S]
      change m (Ring1 (B 0))=Ring2 (U S)
      have hrev := hm (Ring2 (U S))
      rw [hb₀] at hrev
      rwa [hb0]
    · change m (E (decode4455 (4+(slot4 j).val)))=E (decode4455 (8+(zeroTwoLeft pa pb)[1]!))
      have hT : T.val = (zeroTwoLeft pa pb)[1]! := tNat
      rw [← hT,decode4455_Ring1 (slot4 j),decode4455_Ring2 T]
      change m (Ring1 (B (slot4 j)))=Ring2 (U T)
      have hrev := hm (Ring2 (U T))
      rw [hb₁] at hrev
      rwa [hb1]
  have env := List.all_eq_true.mp zeroTwoShapeEnvelope (f,r) hf
  simp only [Bool.and_eq_true,beq_iff_eq] at env
  have hvFix (a b : Nat) (h : (a,b)∈f) : a<18 ∧ b<18 := by
    have q := List.all_eq_true.mp env.2 (a,b) h
    simpa using q
  obtain ⟨e,ss,hs,hR,hM⟩ := rawProfile_direct_transport m hm hn hTag E
    (moveChart4455_ring a b u v ra rb false false)
    (moveChart4455_tag a b u v ra rb false false) _ f r z hRaw hz hvFix env.1
  exact ⟨e,f,ss,env.1.symm ▸ hf,env.1.symm ▸ hs,hR,hM⟩

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open Finset H1Prefix.Seals

private theorem twoPairWitness4455 (m : Chart4455 → Chart4455) (i j : Fin 4)
    (h : pair4455 m i j=2) :
    ∃ a b : Chart4455, a ≠ b ∧ Tag4455 a=i ∧ Tag4455 b=i ∧
      Tag4455 (m a)=j ∧ Tag4455 (m b)=j ∧ pairPart m i j = {a,b} := by
  have hlt : 1 < (pairPart m i j).card := by change 1 < pair4455 m i j; omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hlt
  have he : pairPart m i j = {a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
    rw [show (pairPart m i j).card=2 from h,
      Finset.card_insert_of_notMem (by simp [hab]),Finset.card_singleton]
  exact ⟨a,b,hab,(pairMem4455.mp ha).1,(pairMem4455.mp hb).1,
    (pairMem4455.mp ha).2,(pairMem4455.mp hb).2,he⟩

theorem zeroTwo4455_chart_counts (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (hx : pair4455 m 0 1=0) (hy : pair4455 m 0 2=2) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ zeroTwoSealShapes ∧
      Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  obtain ⟨h10,h12,h13,h23,hsum⟩ := pair4455_arithmetic m hm hTag
  have hc23 : pair4455 m 2 3=1 := by omega
  have hc20 : pair4455 m 2 0=2 := (pair4455_symm m hm 0 2).symm.trans hy
  have hNo01 : pairPart m 0 1 = ∅ := Finset.card_eq_zero.mp hx
  obtain ⟨w,hw₁,hw₂,H23⟩ := onePairWitness4455 m 2 3 hc23
  obtain ⟨a,b,hab,ha₁,hb₁,ha₂,hb₂,H02⟩ := twoPairWitness4455 m 0 2 hy
  obtain ⟨u,rfl⟩ := chartLabel2 w hw₁
  obtain ⟨v,hbridge⟩ := chartLabel3 _ hw₂
  obtain ⟨a',rfl⟩ := chartLabel0 a ha₁
  obtain ⟨b',rfl⟩ := chartLabel0 b hb₁
  obtain ⟨u₀,hu₀⟩ := chartLabel2 _ ha₂
  obtain ⟨u₁,hu₁⟩ := chartLabel2 _ hb₂
  have h₀ := hm (Ring0 a')
  have h₁ := hm (Ring0 b')
  rw [hu₀] at h₀
  rw [hu₁] at h₁
  have hne : Ring2 u₀ ≠ Ring2 u₁ := fun h => hab (hm.injective (hu₀.trans (h.trans hu₁.symm)))
  have h20 : pairPart m 2 0 = {Ring2 u₀,Ring2 u₁} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨pairMem4455.mpr ⟨rfl,by rw [h₀];rfl⟩,
        Finset.singleton_subset_iff.mpr (pairMem4455.mpr ⟨rfl,by rw [h₁];rfl⟩)⟩
    · rw [show (pairPart m 2 0).card=2 from hc20,
        Finset.card_insert_of_notMem (by simp [hne]),Finset.card_singleton]
  have other0 (x : Fin 4) (h₁ : x ≠ a') (h₂ : x ≠ b') : ∃ y, m (Ring0 x)=Ring3 y := by
    have h := hTag (Ring0 x)
    cases hh : m (Ring0 x) with
    | inl z => simp [hh,Tag4455] at h
    | inr z =>
      rcases z with z | (z | z)
      · have h' : Ring0 x ∈ pairPart m 0 1 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        simp [hNo01] at h'
      · have h' : Ring0 x ∈ pairPart m 0 2 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        rw [H02] at h'
        rcases Finset.mem_insert.mp h' with h'|h'
        · exact (h₁ (Sum.inl.inj h')).elim
        · exact (h₂ (Sum.inl.inj (Finset.mem_singleton.mp h'))).elim
      · exact ⟨z,rfl⟩
  have other2 (x : Fin 5) (h₁ : x ≠ u) (h₂ : x ≠ u₀) (h₃ : x ≠ u₁) :
      ∃ y, m (Ring2 x)=Ring1 y := by
    have h := hTag (Ring2 x)
    cases hh : m (Ring2 x) with
    | inl z =>
      have h' : Ring2 x ∈ pairPart m 2 0 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
      rw [h20] at h'
      rcases Finset.mem_insert.mp h' with h' | h'
      · exact (h₂ (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h')))).elim
      · exact (h₃ (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Finset.mem_singleton.mp h'))))).elim
    | inr z =>
      rcases z with z | (z | z)
      · exact ⟨z,rfl⟩
      · simp [hh,Tag4455] at h
      · have h' : Ring2 x ∈ pairPart m 2 3 := pairMem4455.mpr ⟨rfl,by rw [hh];rfl⟩
        rw [H23] at h'
        exact (h₁ (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Finset.mem_singleton.mp h'))))).elim
  exact zeroTwo4455_from_ports m hm hn hTag _ _ _ _ _ _ (fun h => hab (congrArg Ring0 h))
    hbridge hu₀ hu₁ other0 other2

end H1Prefix.FourFourFiveFive


namespace H1Prefix.FourFourFiveFive
open H1Prefix.Seals

def viable4455Shapes : List (List (Edge Nat) × List Nat) :=
  ((zeroTwoSealShapes ++ oneOneSealShapes) ++ twoZeroSealShapes) ++ twoOneSealShapes

def onlyColor (e : Entry) : Bool := e.certs.all fun p => !p.2.1

private theorem seal_colorOnly (e : Entry) (hColor : onlyColor e = true) (p r m)
    (hp : certGate e p r = true) (hs : Suffix allowed r m) :
    ∃ col, colorProperty verts ((rings ++ e.fixed) ++ (p ++ m)) col := by
  cases h : e.certs.find? (fun z => z.1 == code p) with
  | none => simp [certGate,h] at hp
  | some pair =>
    rcases pair with ⟨id,b,bits⟩
    have hMem : (id,b,bits) ∈ e.certs := List.mem_of_find?_eq_some h
    have hb : (!b) = true := List.all_eq_true.mp hColor _ hMem
    have hFalse : b=false := by cases b <;> simp_all
    subst b
    have hc : colorSeal verts r ((rings ++ e.fixed) ++ p)
        (colours ((rings ++ e.fixed) ++ p) bits) 2 = true := by
      simpa only [certGate,h] using hp
    exact ⟨_,by simpa only [List.append_assoc] using colorSeal_sound hs hc⟩

theorem outcome_colorOnly (e : Entry) (hColor : onlyColor e = true) (h : check e = true)
    {m} (hm : Suffix allowed e.free m) :
    ∃ col, colorProperty verts ((rings ++ e.fixed) ++ m) col := by
  simpa using verifyAny_sound allowed (certGate e) (fun _ => false)
    (fun m => ∃ col, colorProperty verts ((rings ++ e.fixed) ++ m) col)
    (seal_colorOnly e hColor) (by intro p h; cases h) hm 5 [] h

def viableRootBank : List Entry := blocks.flatMap fun b => b.entries

def viableBankShapes : List (List (Edge Nat) × List Nat) :=
  (viableRootBank.filter onlyColor).map fun e => (e.fixed,e.free)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem viable4455_shapes_colour : (viable4455Shapes.all fun p => p ∈ viableBankShapes)=true := by
  decide +kernel

theorem viable4455_colorable {f : List (Edge Nat)} {r : List Nat} (hf : (f,r)∈viable4455Shapes)
    {s : List (Edge Nat)} (hs : Suffix allowed r s) :
    ∃ col, colorProperty verts ((rings++f)++s) col := by
  have h := of_decide_eq_true (List.all_eq_true.mp viable4455_shapes_colour _ hf)
  obtain ⟨e,he,heq⟩ := List.mem_map.mp h
  obtain ⟨hE,hCol⟩ := List.mem_filter.mp he
  obtain ⟨b,hb,he'⟩ := List.mem_flatMap.mp hE
  have hF : e.fixed=f := congrArg Prod.fst heq
  have hR : e.free=r := congrArg Prod.snd heq
  have hS : Suffix allowed e.free s := hR.symm ▸ hs
  simpa only [hF] using outcome_colorOnly e hCol (List.all_eq_true.mp b.checked e he') hS

end H1Prefix.FourFourFiveFive




namespace H1Prefix.FourFourFiveFive
open Finset SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (noSmallCyclicCut)

theorem remaining4455_chart_dispatch (m : Chart4455 → Chart4455)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hTag : ∀ x, Tag4455 x ≠ Tag4455 (m x))
    (hCases :
      let x := pair4455 m 0 1
      let z := min (pair4455 m 0 2) (pair4455 m 0 3)
      (x=0 ∧ z=2) ∨ (x=1 ∧ z=1) ∨ (x=2 ∧ (z=0 ∨ z=1))) :
    ∃ (e : Chart4455 ≃ Chart4455) (fixed ss : List (Edge Nat)),
      (fixed,freeFromFixed fixed) ∈ viable4455Shapes ∧
      Suffix allowed (freeFromFixed fixed) ss ∧
      (∀ x y, ringAdj4455 (e x) (e y) ↔ ringAdj4455 x y) ∧
      ∀ x y, m (e x)=e y ↔
        (code4455 x,code4455 y) ∈ fixed ++ ss ∨
        (code4455 y,code4455 x) ∈ fixed ++ ss := by
  have ht := (pair4455_arithmetic m hm hTag).2.2.2.2
  rcases hCases with H|H|H
  · have h02 : pair4455 m 0 2=2 := by omega
    obtain ⟨e,f,s,hf,hs,hR,hM⟩ := zeroTwo4455_chart_counts m hm hn hTag H.1 h02
    exact ⟨e,f,s,by simp only [viable4455Shapes,List.mem_append]; exact Or.inl (Or.inl (Or.inl hf)),hs,hR,hM⟩
  · by_cases h02 : pair4455 m 0 2=1
    · obtain ⟨e,f,s,hf,hs,hR,hM⟩ := oneOne4455_chart_counts m hm hn hTag H.1 h02
      exact ⟨e,f,s,by simp only [viable4455Shapes,List.mem_append]; exact Or.inl (Or.inl (Or.inr hf)),hs,hR,hM⟩
    · have h03 : pair4455 m 0 3=1 := by omega
      let M := conj4455 swapPent4455 m
      have hm' (x : Chart4455) : swapPent4455 (M x) = m (swapPent4455 x) :=
        swapPent4455.apply_symm_apply _
      have hInv : Function.Involutive M := by
        intro x
        exact swapPent4455.injective (by rw [hm',hm',hm])
      have hNe (x : Chart4455) (h : M x=x) : False :=
        hn (swapPent4455 x) ((hm' x).symm.trans (congrArg swapPent4455 h))
      have hT (x : Chart4455) (h : Tag4455 x = Tag4455 (M x)) : False := by
        have hh := hTag (swapPent4455 x)
        rw [← hm',swapPent4455_tag,swapPent4455_tag,h] at hh
        exact hh rfl
      have h01' : pair4455 M 0 1=1 := by rw [pair4455_under_swap]; exact H.1
      have h02' : pair4455 M 0 2=1 := by rw [pair4455_under_swap]; exact h03
      obtain ⟨e,f,s,hf,hs,hR,hM⟩ := oneOne4455_chart_counts M hInv hNe hT h01' h02'
      refine ⟨e.trans swapPent4455,f,s,by simp only [viable4455Shapes,List.mem_append]; exact Or.inl (Or.inl (Or.inr hf)),hs,?_,?_⟩
      · intro x y
        exact (swapPent4455_ring (e x) (e y)).trans (hR x y)
      · intro x y
        change m (swapPent4455 (e x)) = swapPent4455 (e y) ↔ _
        rw [← hm',swapPent4455.injective.eq_iff]
        exact hM x y
  · rcases H.2 with h0|h1
    · obtain ⟨e,f,s,hf,hs,hR,hM⟩ := twoZero4455_min_counts m hm hn hTag H.1 h0
      exact ⟨e,f,s,by simp only [viable4455Shapes,List.mem_append]; exact Or.inl (Or.inr hf),hs,hR,hM⟩
    · obtain ⟨e,f,s,hf,hs,hR,hM⟩ := twoOne4455_chart_counts m hm hn hTag H.1 h1
      exact ⟨e,f,s,by simp only [viable4455Shapes,List.mem_append]; exact Or.inr hf,hs,hR,hM⟩

theorem ringAdj4455_edges (x y : Chart4455) :
    ringAdj4455 x y ↔ (code4455 x,code4455 y) ∈ rings ∨ (code4455 y,code4455 x) ∈ rings := by
  have h : ∀ x y : Chart4455, ringAdj4455 x y ↔
      (code4455 x,code4455 y) ∈ rings ∨ (code4455 y,code4455 x) ∈ rings := by decide +kernel
  exact h x y

private theorem roots4455_loopfree :
    (viable4455Shapes.all fun (f,_) => f.all fun (a,b) => a != b)=true := by
  decide +kernel

private theorem suffix4455_loopfree {free : List Nat} {sfx : List (Edge Nat)}
    (hs : Suffix allowed free sfx) (hn : free.Nodup) : ∀ p ∈ sfx, p.1 ≠ p.2 := by
  induction hs with
  | nil => simp
  | @pair v w rest sfx hw ha hs ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro hh
      change v = w at hh
      subst w
      exact (List.nodup_cons.mp hn).1 hw
    · exact ih ((List.nodup_cons.mp hn).2.erase _) p hp
theorem ambient4455_even_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w x : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w) (s : F.Walk x x)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle) (hs : s.IsCycle)
    (hp4 : p.length=4) (hq4 : q.length=4) (hr5 : r.length=5) (hs5 : s.length=5)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dps : Disjoint p.toSubgraph.verts s.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (dqs : Disjoint q.toSubgraph.verts s.toSubgraph.verts)
    (drs : Disjoint r.toSubgraph.verts s.toSubgraph.verts)
    (hSpans : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ (r.toSubgraph.verts ∪ s.toSubgraph.verts)) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2)
    (hCyc : noSmallCyclicCut G)

    (mate : V → V) (hm : Function.Involutive mate)
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a=b)
    (hn : ∀ x, mate x ≠ x) (hsep : ∀ a, ¬ F.Adj a (mate a)) (htri : G.CliqueFree 3)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  obtain ⟨E,m,hM,hN,hTag,hG,hCases⟩ := ambient4455_four_cases G F p q r s hp hq hr hs hp4 hq4 hr5 hs5
    dpq dpr dps dqr dqs drs hSpans hF hCyc mate hm hdecomp hn hsep htri
  obtain ⟨e,f,ss,hf,hS,hR,hMate⟩ := remaining4455_chart_dispatch m hM hN hTag hCases
  obtain ⟨c,hc⟩ := viable4455_colorable hf hS
  let ee := e.trans E
  let num : V → Nat := fun x => code4455 (ee.symm x)
  have hv (x : V) : num x ∈ verts := List.mem_range.mpr (number4455 (ee.symm x)).isLt
  have hni : Function.Injective num := fun _ _ h => ee.symm.injective (code4455_inj h)
  have har (x y : Chart4455) : G.Adj (ee x) (ee y) ↔
      (code4455 x,code4455 y) ∈ (rings++f)++ss ∨
      (code4455 y,code4455 x) ∈ (rings++f)++ss := by
    change G.Adj (E (e x)) (E (e y)) ↔ _
    rw [hG,hR,ringAdj4455_edges,hMate]
    simp only [List.mem_append]
    tauto
  have had (a b : V) : G.Adj a b ↔
      (num a,num b) ∈ (rings++f)++ss ∨ (num b,num a) ∈ (rings++f)++ss := by
    simpa only [num,Equiv.apply_symm_apply] using har (ee.symm a) (ee.symm b)
  have hRing : (rings.all fun (a,b) => a != b) = true := by decide
  have hRoot := List.all_eq_true.mp roots4455_loopfree (f,freeFromFixed f) hf
  have hFree : (freeFromFixed f).Nodup := List.nodup_range.filter _
  have hlo (p : Edge Nat) (h : p ∈ (rings++f)++ss) : p.1≠p.2 := by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact bne_iff_ne.mp (List.all_eq_true.mp hRing p h)
      · exact bne_iff_ne.mp (List.all_eq_true.mp hRoot p h)
    · exact suffix4455_loopfree hS hFree _ h
  obtain ⟨cd,hSym,hProper⟩ := tait_of_colorProperty_indexed G num hni hv had hlo hc
  exact even_pair_of_symmetric_proper G cd hSym hProper hcub

end H1Prefix.FourFourFiveFive

end
open SimpleGraph Finset

-- Credit: @sovrana
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro V _ _ G F _ mate rs hCycle hd hu hF hm hn hs hG htri hc hcut hN hLen
  obtain ⟨p,t,rfl,hp,hLen⟩ := List.map_eq_cons_iff.mp hLen
  obtain ⟨q,t,rfl,hq,hLen⟩ := List.map_eq_cons_iff.mp hLen
  obtain ⟨r,t,rfl,hr,hLen⟩ := List.map_eq_cons_iff.mp hLen
  obtain ⟨s,t,rfl,hL,hLen⟩ := List.map_eq_cons_iff.mp hLen
  have ht : t=[] := List.map_eq_nil_iff.mp hLen
  subst t
  have hp' := hCycle p (by simp)
  have hq' := hCycle q (by simp)
  have hr' := hCycle r (by simp)
  have hL' := hCycle s (by simp)
  have hd' := List.pairwise_cons.mp hd
  have hd'' := List.pairwise_cons.mp hd'.2
  have hdpq := hd'.1 q (by simp)
  have hdpr := hd'.1 r (by simp)
  have hdps := hd'.1 s (by simp)
  have hdqr := hd''.1 r (by simp)
  have hdqs := hd''.1 s (by simp)
  have hdrs := (List.pairwise_cons.mp hd''.2).1 s (by simp)
  have hU : p.2.toSubgraph.verts ∪ (q.2.toSubgraph.verts ∪
      (r.2.toSubgraph.verts ∪ s.2.toSubgraph.verts)) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro v
    obtain ⟨a,ha,hv⟩ := hu v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr hv))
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
    H1Prefix.FourFourFiveFive.ambient4455_even_pair G F p.2 q.2 r.2 s.2
      hp' hq' hr' hL' hp hq hr hL hdpq hdpr hdps hdqr hdqs hdrs hU hF hSafe
      mate hm hG hn hs htri hc
  exact (hN ⟨X,Y,hX,hY,hUnion,hXE,hYE⟩).elim
