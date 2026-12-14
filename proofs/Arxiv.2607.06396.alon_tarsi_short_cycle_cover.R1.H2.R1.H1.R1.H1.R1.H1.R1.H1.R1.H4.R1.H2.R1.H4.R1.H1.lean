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

/- The portable graph handlers and cloud graph handlers use the same proof
interfaces.  This module keeps the original import name while reusing the
single checked canonical definitions rather than redeclaring them. -/
end

section

namespace H1Prefix.FiveFiveSixLinked
open SimpleGraph H1Prefix.CycleIndex H1Prefix.Seals

abbrev Chart := Fin 5 ⊕ (Fin 5 ⊕ Fin 6)
abbrev S0 (i : Fin 5) : Chart := .inl i
abbrev S1 (i : Fin 5) : Chart := .inr (.inl i)
abbrev S2 (i : Fin 6) : Chart := .inr (.inr i)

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

def number : Chart ≃ Fin 16 :=
  (Equiv.sumCongr (Equiv.refl (Fin 5)) finSumFinEquiv).trans finSumFinEquiv

def label (x : Chart) : Nat := (number x).val
def decode (z : Nat) : Chart := number.symm ⟨z%16,Nat.mod_lt _ (by decide)⟩
theorem label_inj : Function.Injective label := fun _ _ h => number.injective (Fin.ext h)
@[simp] theorem decode_label (x : Chart) : decode (label x) = x := by
  apply number.injective
  simp [decode,label,Nat.mod_eq_of_lt (number x).isLt]
theorem label_decode {x : Nat} (hx : x < 16) : label (decode x) = x := by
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

theorem ordered556 {V : Type*} [Finite V] {F : SimpleGraph V} {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp5 : p.length=5) (hq5 : q.length=5) (hr6 : r.length=6)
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
  obtain ⟨b,br,ba⟩ := orderedCycle q hq hq5 (by decide)
  obtain ⟨c,cr,ca⟩ := orderedCycle r hr hr6 (by decide)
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
  have M1 (i : Fin 5) : E (S1 i) ∈ q.toSubgraph.verts := by rw [← br]; exact ⟨i,rfl⟩
  have M2 (i : Fin 6) : E (S2 i) ∈ r.toSubgraph.verts := by rw [← cr]; exact ⟨i,rfl⟩
  have subEq {z : V} (s : F.Walk z z) (hs : s.IsCycle) (t : V)
      (ht : t ∈ s.toSubgraph.verts) : s.toSubgraph.neighborSet t = F.neighborSet t := by
    have hsub : s.toSubgraph.neighborSet t ⊆ F.neighborSet t := fun _ h => h.adj_sub
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [hF,hs.ncard_neighborSet_toSubgraph_eq_two (s.mem_verts_toSubgraph.mp ht)]
  have A0 (i : Fin 5) (j : Chart) :
      F.Adj (E (S0 i)) (E j) ↔ p.toSubgraph.Adj (E (S0 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ p.toSubgraph.neighborSet _
    rw [subEq p hp _ (M0 i)]
  have A1 (i : Fin 5) (j : Chart) :
      F.Adj (E (S1 i)) (E j) ↔ q.toSubgraph.Adj (E (S1 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ q.toSubgraph.neighborSet _
    rw [subEq q hq _ (M1 i)]
  have A2 (i : Fin 6) (j : Chart) :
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

end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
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

theorem tagPart_card : (tagPart 0).card = 5 ∧ (tagPart 1).card = 5 ∧ (tagPart 2).card = 6 := by decide +kernel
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

def sixSide (i : Nat) : Bool := decide (i = 2)
theorem cross_six (m : Chart → Chart) :
    (crossPorts m sixSide).card = pairCount m 2 0 + pairCount m 2 1 := by
  let A := pairPart m 2 0
  let B := pairPart m 2 1
  have hAB : Disjoint A B := pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))
  have hE : crossPorts m sixSide = A ∪ B := by
    ext v
    have ht := tag_cases (m v)
    simp only [crossPorts,sixSide,Finset.mem_filter,Finset.mem_univ,true_and,
      decide_eq_true_eq,decide_eq_false_iff_not, A,B,pairPart,tagPart,Finset.mem_union]
    omega
  rw [hE,Finset.card_union_of_disjoint hAB]
  rfl

private theorem chord_options :
    ∀ x y : Chart, tag x=tag y → x≠y → ¬ ringAdj x y →
      (∃ z, ringAdj x z ∧ ringAdj y z) ∨ (∃ i : Fin 6, x=S2 i ∧ y=S2 (i+3)) :=
  by decide +kernel
theorem chord_classify {V : Type*} (G : SimpleGraph V) (E : Chart ≃ V)
    (m : Chart → Chart) (hn : ∀ x, m x ≠ x) (htri : G.CliqueFree 3)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hSep : ∀ x, ¬ ringAdj x (m x)) :
    ∀ x, tag x = tag (m x) → ∃ i : Fin 6, x=S2 i ∧ m x=S2 (i+3) := by
  intro x ht
  rcases chord_options x (m x) ht (Ne.symm (hn x)) (hSep x) with ⟨z,hz,hz'⟩ | hd
  · have a := (hG x (m x)).2 (Or.inr rfl)
    have b := (hG x z).2 (Or.inl hz)
    have c := (hG (m x) z).2 (Or.inl hz')
    exact ((G.isIndepSet_neighborSet_of_triangleFree htri (E z)) b.symm c.symm a.ne a).elim
  · exact hd

theorem diag_pent (m : Chart → Chart)
    (hc : ∀ x, tag x = tag (m x) → ∃ i : Fin 6, x=S2 i ∧ m x=S2 (i+3))
    (i : Nat) (hi : i ≠ 2) : pairCount m i i = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ht : tag x=i ∧ tag (m x)=i := by simpa [tagPart,pairPart] using hx
  obtain ⟨z,hz,_⟩ := hc x (ht.1.trans ht.2.symm)
  rw [hz] at ht
  exact hi ht.1.symm

theorem six_diag_cases (m : Chart → Chart) (hm : Function.Involutive m)
    (hn : ∀ x, m x ≠ x) (hc : 4 ≤ (crossPorts m sixSide).card) :
    pairCount m 2 2 = 0 ∨ pairCount m 2 2 = 2 := by
  have r := pairCount_row m 2
  rw [tagPart_card.2.2] at r
  rw [cross_six] at hc
  by_cases h : pairCount m 2 2 = 0
  · exact Or.inl h
  · right
    have hp : 0 < (pairPart m 2 2).card := by unfold pairCount at h; omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    have hmx : m x ∈ pairPart m 2 2 := by
      simp [pairPart,tagPart] at hx ⊢
      exact ⟨hx.2,by simpa only [hm x] using hx.1⟩
    have hl : 1 < (pairPart m 2 2).card :=
      Finset.one_lt_card.mpr ⟨x,hx,m x,hmx,Ne.symm (hn x)⟩
    change 1 < pairCount m 2 2 at hl
    omega

theorem pent_pair_cases (m : Chart → Chart) (hm : Function.Involutive m)
    (h0 : pairCount m 0 0 = 0) (h1 : pairCount m 1 1 = 0)
    (hr : pairCount m 2 2 = 0 ∨ pairCount m 2 2 = 2) :
    (pairCount m 2 2 = 0 ∧ pairCount m 0 1 = 2) ∨
      (pairCount m 2 2 = 2 ∧ pairCount m 0 1 = 3) := by
  have a := pairCount_row m 0
  have b := pairCount_row m 1
  have c := pairCount_row m 2
  rw [tagPart_card.1] at a
  rw [tagPart_card.2.1] at b
  rw [tagPart_card.2.2] at c
  rw [pairCount_symm m hm 1 0] at b
  rw [pairCount_symm m hm 2 0,pairCount_symm m hm 2 1] at c
  omega

end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
open Finset
abbrev Wire := Fin 5 × Fin 5
def idx0 : Chart → Fin 5 | .inl i => i | _ => 0
def idx1 : Chart → Fin 5 | .inr (.inl i) => i | _ => 0
theorem idx0_spec : ∀ x : Chart, tag x=0 → S0 (idx0 x)=x := by decide +kernel
theorem idx1_spec : ∀ x : Chart, tag x=1 → S1 (idx1 x)=x := by decide +kernel
noncomputable def wires (m : Chart → Chart) : List Wire :=
  (pairPart m 0 1).toList.map fun x => (idx0 x, idx1 (m x))
theorem wires_length (m : Chart → Chart) : (wires m).length = pairCount m 0 1 := by
  simp [wires,pairCount]
theorem wire_mem (m : Chart → Chart) (x y : Fin 5) :
    (x,y) ∈ wires m ↔ m (S0 x) = S1 y := by
  unfold wires
  rw [List.mem_map]
  constructor
  · rintro ⟨z,hz,hq⟩
    have ht : tag z=0 ∧ tag (m z)=1 := by simpa [pairPart,tagPart] using hz
    have h1 : idx0 z = x := congrArg Prod.fst hq
    have h2 : idx1 (m z) = y := congrArg Prod.snd hq
    rw [← h1,← h2,idx0_spec _ ht.1,idx1_spec _ ht.2]
  · intro h
    refine ⟨S0 x, ?_, by simp [idx0,idx1,h]⟩
    have hmTag : tag (m (S0 x)) = 1 := by rw [h]; rfl
    simpa only [pairPart,tagPart,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro (show tag (S0 x) = 0 from rfl) hmTag
theorem wires_nodup (m : Chart → Chart) (hm : Function.Involutive m) :
    ((wires m).map Prod.fst).Nodup ∧ ((wires m).map Prod.snd).Nodup := by
  unfold wires
  simp only [List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map,Function.comp_apply]
  have h := (pairPart m 0 1).nodup_toList
  rw [List.nodup_iff_pairwise_ne] at h
  constructor
  · apply h.imp_of_mem
    intro a b ha hb hn hh
    have ta : tag a=0 := by simpa [pairPart,tagPart] using And.left (show tag a=0 ∧ tag (m a)=1 by simpa [pairPart,tagPart] using ha)
    have tb : tag b=0 := by simpa [pairPart,tagPart] using And.left (show tag b=0 ∧ tag (m b)=1 by simpa [pairPart,tagPart] using hb)
    exact hn ((idx0_spec a ta).symm.trans ((congrArg S0 hh).trans (idx0_spec b tb)))
  · apply h.imp_of_mem
    intro a b ha hb hn hh
    have ta := (show tag a=0 ∧ tag (m a)=1 by simpa [pairPart,tagPart] using ha).2
    have tb := (show tag b=0 ∧ tag (m b)=1 by simpa [pairPart,tagPart] using hb).2
    exact hn (hm.injective ((idx1_spec (m a) ta).symm.trans ((congrArg S1 hh).trans (idx1_spec (m b) tb))))
end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
def D {n : Nat} [NeZero n] (a : Fin n) (rev : Bool) : Fin n ≃ Fin n where
  toFun x := if rev then a-x else a+x
  invFun x := if rev then a-x else x-a
  left_inv x := by cases rev <;> simp
  right_inv x := by cases rev <;> simp

def shift (a b : Fin 5) (c : Fin 6) (l r sw : Bool) : Chart ≃ Chart :=
  (Equiv.sumCongr (D a l) (Equiv.sumCongr (D b r) (D c false))).trans
    (if sw then ((Equiv.sumAssoc _ _ _).symm.trans
       ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)))
     else Equiv.refl _)

def moveWire (a b : Fin 5) (l r sw : Bool) (w : Wire) : Wire :=
  if sw then (D b r w.2, D a l w.1) else (D a l w.1,D b r w.2)

def shapeTwo (k : Fin 3) : List Wire :=
  if k=0 then [(0,0),(1,1)] else if k=1 then [(0,0),(1,2)] else [(0,0),(2,2)]
def shapeThree (k : Fin 6) : List Wire :=
  if k=0 then [(0,0),(1,1),(2,2)] else if k=1 then [(0,0),(1,1),(2,3)]
  else if k=2 then [(0,0),(1,1),(2,4)] else if k=3 then [(0,0),(1,1),(3,3)]
  else if k=4 then [(0,0),(1,2),(2,4)] else [(0,0),(1,2),(3,3)]

private theorem orbit2 :
    ∀ i r : Fin 5, i ≠ 0 → r ≠ 0 →
      ∃ (k : Fin 3) (a b : Fin 5) (l rr sw : Bool),
        ((shapeTwo k).map (moveWire a b l rr sw)).Perm [(0,0),(i,r)] := by
  decide +kernel

private theorem orbit3 :
    ∀ i j r s : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → r ≠ 0 → s ≠ 0 → r ≠ s →
      ∃ (k : Fin 6) (a b : Fin 5) (l rr sw : Bool),
        ((shapeThree k).map (moveWire a b l rr sw)).Perm [(0,0),(i,r),(j,s)] := by
  intro i
  fin_cases i <;> decide +kernel

private theorem D5_pres :
    ∀ (a : Fin 5) (rev : Bool) (x y : Fin 5),
      (D a rev y = D a rev x+1 ∨ D a rev x = D a rev y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
private theorem D6_pres :
    ∀ (a : Fin 6) (x y : Fin 6),
      (D a false y = D a false x+1 ∨ D a false x = D a false y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
theorem shift_pres (a b : Fin 5) (c : Fin 6) (l r sw : Bool) (x y : Chart) :
    ringAdj (shift a b c l r sw x) (shift a b c l r sw y) ↔ ringAdj x y := by
  cases sw <;> rcases x with x | (x | x) <;> rcases y with y | (y | y)
  all_goals first | exact D5_pres _ _ _ _ | exact D6_pres _ _ _ | rfl

def conj (m : Chart → Chart) (e : Chart ≃ Chart) (x : Chart) : Chart := e.symm (m (e x))
theorem conj_invol (m : Chart → Chart) (e : Chart ≃ Chart) (hm : Function.Involutive m) :
    Function.Involutive (conj m e) := by
  intro x; simp [conj,hm (e x)]
theorem conj_apply (m : Chart → Chart) (e : Chart ≃ Chart) (x : Chart) :
    e (conj m e x) = m (e x) := e.apply_symm_apply _
theorem conj_compat (m : Chart → Chart) (e e' : Chart ≃ Chart) (x : Chart) :
    conj (conj m e) e' x = conj m (e'.trans e) x := rfl

theorem wire_shift (m : Chart → Chart) (hm : Function.Involutive m)
    (a b : Fin 5) (c : Fin 6) (l r sw : Bool) (x y : Fin 5) :
    conj m (shift a b c l r sw) (S0 x) = S1 y ↔
      moveWire a b l r sw (x,y) ∈ wires m := by
  rw [← (shift a b c l r sw).injective.eq_iff,conj_apply]
  cases sw
  · exact (wire_mem m _ _).symm
  · exact Iff.trans ⟨fun h => (congrArg m h).symm.trans (hm _),
        fun h => (congrArg m h).symm.trans (hm _)⟩ (wire_mem m _ _).symm

private theorem zeroShift (a b x y : Fin 5) :
    moveWire a b false false false (x-a,y-b) = (x,y) := by simp [moveWire,D]

private theorem sub_nz : ∀ i a : Fin 5, i ≠ a → i-a ≠ 0 := by decide +kernel
private theorem add_shift : ∀ a i x : Fin 5, a+x = i ↔ x = i-a := by decide +kernel
private theorem moveWire_inj (a b : Fin 5) (l r sw : Bool) :
    Function.Injective (moveWire a b l r sw) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  cases sw <;> simp [moveWire] at h
  · exact Prod.ext h.1 h.2
  · exact Prod.ext h.2 h.1
theorem shift6_zero (a b : Fin 5) (l r sw : Bool) (x : Fin 6) :
    shift a b 0 l r sw (S2 x) = S2 x := by
  cases sw <;> simp [shift,D,Equiv.sumAssoc,Equiv.sumCongr]

theorem normalize_two (m : Chart → Chart) (hm : Function.Involutive m)
    (hc : pairCount m 0 1 = 2) :
    ∃ (e : Chart ≃ Chart) (k : Fin 3),
      (∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) ∧
      (∀ i : Fin 6, e (S2 i) = S2 i) ∧
      ∀ x y : Fin 5, conj m e (S0 x) = S1 y ↔ (x,y) ∈ shapeTwo k := by
  have hw := wires_length m
  rw [hc] at hw
  obtain ⟨⟨a,b⟩,⟨i,r⟩,hW⟩ : ∃ p q : Wire, wires m = [p,q] :=
    ⟨_,_,List.eq_getElem_of_length_eq_two _ hw⟩
  obtain ⟨hl,hr⟩ := wires_nodup m hm
  rw [hW] at hl hr
  have ha : i-a ≠ 0 := by simp at hl; exact sub_nz _ _ (Ne.symm hl)
  have hb : r-b ≠ 0 := by simp at hr; exact sub_nz _ _ (Ne.symm hr)
  let e0 := shift a b 0 false false false
  let n := conj m e0
  have anchored (x y : Fin 5) : (x,y) ∈ wires n ↔ (x,y) ∈ [(0,0),(i-a,r-b)] := by
    rw [wire_mem,wire_shift m hm,hW]
    simp [moveWire,D,Prod.mk.injEq,add_shift]
  obtain ⟨k,u,v,l,rr,sw,hmove⟩ := orbit2 (i-a) (r-b) ha hb
  let e1 := shift u v 0 l rr sw
  refine ⟨e1.trans e0,k, ?_, ?_, ?_⟩
  · intro x y
    exact (shift_pres a b 0 false false false (e1 x) (e1 y)).trans
      (shift_pres u v 0 l rr sw x y)
  · intro x
    change e0 (e1 (S2 x)) = S2 x
    rw [show e1 (S2 x) = S2 x from shift6_zero _ _ _ _ _ _]
    exact shift6_zero _ _ _ _ _ _
  · intro x y
    rw [← conj_compat,wire_shift n (conj_invol m e0 hm),anchored]
    rw [← hmove.mem_iff]
    exact ⟨fun hx => by
      obtain ⟨p,hp,he⟩ := List.mem_map.mp hx
      exact (moveWire_inj _ _ _ _ _ he) ▸ hp,
      fun hx => List.mem_map.mpr ⟨(x,y),hx,rfl⟩⟩
theorem normalize_three (m : Chart → Chart) (hm : Function.Involutive m)
    (hc : pairCount m 0 1 = 3) :
    ∃ (e : Chart ≃ Chart) (k : Fin 6),
      (∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) ∧
      (∀ i : Fin 6, e (S2 i) = S2 i) ∧
      ∀ x y : Fin 5, conj m e (S0 x) = S1 y ↔ (x,y) ∈ shapeThree k := by
  have hw := wires_length m
  rw [hc] at hw
  obtain ⟨⟨a,b⟩,⟨i,r⟩,⟨j,s⟩,hW⟩ : ∃ p q t : Wire, wires m = [p,q,t] :=
    ⟨_,_,_,List.eq_getElem_of_length_eq_three _ hw⟩
  obtain ⟨hl,hr⟩ := wires_nodup m hm
  rw [hW] at hl hr
  have ha : a ≠ i ∧ a ≠ j ∧ i ≠ j := by simpa [and_assoc] using hl
  have hb : b ≠ r ∧ b ≠ s ∧ r ≠ s := by simpa [and_assoc] using hr
  have hnz : i-a ≠ 0 ∧ j-a ≠ 0 ∧ r-b ≠ 0 ∧ s-b ≠ 0 :=
    ⟨sub_nz _ _ ha.1.symm, sub_nz _ _ ha.2.1.symm, sub_nz _ _ hb.1.symm, sub_nz _ _ hb.2.1.symm⟩
  have diff : ∀ a i j : Fin 5, i ≠ j → i-a ≠ j-a := by decide +kernel
  let e0 := shift a b 0 false false false
  let n := conj m e0
  have anchored (x y : Fin 5) : (x,y) ∈ wires n ↔ (x,y) ∈ [(0,0),(i-a,r-b),(j-a,s-b)] := by
    rw [wire_mem,wire_shift m hm,hW]
    simp [moveWire,D,Prod.mk.injEq,add_shift]
  obtain ⟨k,u,v,l,rr,sw,hmove⟩ := orbit3 (i-a) (j-a) (r-b) (s-b) hnz.1 hnz.2.1 (diff _ _ _ ha.2.2) hnz.2.2.1 hnz.2.2.2 (diff _ _ _ hb.2.2)
  let e1 := shift u v 0 l rr sw
  refine ⟨e1.trans e0,k, ?_, ?_, ?_⟩
  · intro x y
    exact (shift_pres a b 0 false false false (e1 x) (e1 y)).trans
      (shift_pres u v 0 l rr sw x y)
  · intro x
    change e0 (e1 (S2 x)) = S2 x
    rw [show e1 (S2 x) = S2 x from shift6_zero _ _ _ _ _ _]
    exact shift6_zero _ _ _ _ _ _
  · intro x y
    rw [← conj_compat,wire_shift n (conj_invol m e0 hm),anchored]
    rw [← hmove.mem_iff]
    exact ⟨fun hx => by
      obtain ⟨p,hp,he⟩ := List.mem_map.mp hx
      exact (moveWire_inj _ _ _ _ _ he) ▸ hp,
      fun hx => List.mem_map.mpr ⟨(x,y),hx,rfl⟩⟩
end H1Prefix.FiveFiveSixLinked
end

section

namespace H1Prefix.FiveFiveSix
open H1Prefix.Seals

def rings : List (Edge Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0), (5,6),(6,7),(7,8),(8,9),(9,5),
    (10,11),(11,12),(12,13),(13,14),(14,15),(15,10)]

def verts : List Nat := List.range 16

def allowed (u v : Nat) : Bool := decide (u < 10) != decide (v < 10)

def code (m : List (Edge Nat)) : Nat :=
  m.foldl (fun x e => 256*x + 16*e.1 + e.2) 0

inductive Table where
  | empty
  | node (key bits : Nat) (left right : Table)

def Table.lookup (key : Nat) : Table → Option Nat
  | .empty => none
  | .node j bits left right =>
    if key < j then Table.lookup key left
    else if j < key then Table.lookup key right
    else some bits

def pickColor (bits i : Nat) : Fin 3 :=
  if bits.testBit (2*i+1) then 2 else if bits.testBit (2*i) then 1 else 0

def colors (es : List (Edge Nat)) (bits : Nat) : List (Colored Nat) :=
  es.zipIdx.map (fun ei => (ei.1,pickColor bits ei.2))

def check (base : List (Edge Nat)) (T : Table) (p : List (Edge Nat)) (r : List Nat) : Bool :=
  match T.lookup (code p) with
  | none => false
  | some bits => colorSeal verts r (base ++ p) (colors (base ++ p) bits) 2

def Colourable (base : List (Edge Nat)) (m : List (Edge Nat)) : Prop :=
  ∃ col, colorProperty verts (base ++ m) col

theorem check_sound (base : List (Edge Nat)) (T : Table) (p r m)
    (hp : check base T p r = true) (hs : Suffix allowed r m) :
    Colourable base (p ++ m) := by
  cases h : T.lookup (code p) with
  | none => simp [check,h] at hp
  | some bits =>
    have hc : colorSeal verts r (base ++ p) (colors (base ++ p) bits) 2 = true := by
      simpa only [check,h] using hp
    refine ⟨colors (base ++ p) bits ++ tag 2 m,?_⟩
    simpa only [List.append_assoc] using colorSeal_sound hs hc

theorem sound (base : List (Edge Nat)) (T : Table) (free : List Nat) (fuel : Nat)
    (ok : verifyAny allowed (check base T) (fun _ => false) fuel [] free = true)
    {m : List (Edge Nat)} (hm : Suffix allowed free m) : Colourable base m := by
  simpa using verifyAny_sound allowed (check base T) (fun _ => false) (Colourable base)
    (check_sound base T) (by intro p h; cases h) hm fuel [] ok

/-- x is the number of edges between the two five-rings. -/
theorem crossing_counts (x y z : Nat)
    (h₁ : x+y = 5) (h₂ : x+z = 5) (h₃ : y+z = 6) :
    x = 2 ∧ y = 3 ∧ z = 3 := by omega

def base0 : List (Edge Nat) := rings ++ [(0,5),(1,6),(2,10)]
def free0 : List Nat := [3,4,7,8,9,11,12,13,14,15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def T0 : Table :=
(.node 0 142879037510
.empty
.empty)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 :
    verifyAny allowed (check base0 T0) (fun _ => false) 5 [] free0 = true := by
  decide +kernel

theorem outcome0 {m} (hm : Suffix allowed free0 m) : Colourable base0 m :=
  sound base0 T0 free0 5 checked0 hm


def base1 : List (Edge Nat) := rings ++ [(0,5),(1,7),(2,10)]
def free1 : List Nat := [3,4,6,8,9,11,12,13,14,15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def T1 : Table :=
(.node 4082799 2776982693144
(.node 3952491 2775696090392
(.node 3886958 27453891992
(.node 3886447 2776982693144
(.node 3886444 26950575512
(.node 3886191 371808347528
(.node 3886189 26950575512
.empty
.empty)
.empty)
(.node 3886446 369788790152
.empty
.empty))
(.node 3886703 2776982693144
(.node 3886701 369788790152
.empty
.empty)
(.node 3886956 371808347528
.empty
.empty)))
(.node 3951983 2776982693144
(.node 3951979 2775696090392
(.node 3951471 2776982693144
(.node 3951469 26950575512
.empty
.empty)
.empty)
(.node 3951982 726270024260
.empty
.empty))
(.node 3952237 726270024260
(.node 3952235 2775696090392
.empty
.empty)
(.node 3952239 2776982693144
.empty
.empty))))
(.node 4017775 371921593736
(.node 4017007 2776982693144
(.node 4017004 369675543944
(.node 3952494 727531461188
(.node 3952493 1415293508132
.empty
.empty)
.empty)
(.node 4017006 369776207240
.empty
.empty))
(.node 4017263 371820930440
(.node 4017259 369675543944
.empty
.empty)
(.node 4017771 369776207240
.empty
.empty)))
(.node 4082541 1414271146532
(.node 4018030 371921593736
(.node 4018028 371820930440
(.node 4018027 2775696090392
.empty
.empty)
.empty)
(.node 4082540 726144195140
.empty
.empty))
(.node 4082795 2775696090392
(.node 4082543 2776982693144
.empty
.empty)
(.node 4082797 727028144708
.empty
.empty)))))
(.node 994995343 29216586633289
(.node 4148333 371619603848
(.node 4083565 28337841560
(.node 4083055 2776982693144
(.node 4083052 727028144708
(.node 4083051 2775696090392
.empty
.empty)
.empty)
(.node 4083563 2775696090392
.empty
.empty))
(.node 4148078 369977533832
(.node 4148076 28212012440
.empty
.empty)
(.node 4148331 2775696090392
.empty
.empty)))
(.node 4148845 28337841560
(.node 4148590 28337841560
(.node 4148588 371619603848
(.node 4148587 2775696090392
.empty
.empty)
.empty)
(.node 4148843 369977533832
.empty
.empty))
(.node 994864783 29216586633289
(.node 994864781 27840282398857
.empty
.empty)
(.node 994995341 27497595179161
.empty
.empty))))
(.node 1045392523 29214655156297
(.node 1028419211 29214655156297
(.node 1011576461 27840282398857
(.node 995061134 27840534057097
(.node 995061132 27842201292937
.empty
.empty)
.empty)
(.node 1011576463 29216586633289
.empty
.empty))
(.node 1028549771 29214655156297
(.node 1028419215 29216586633289
.empty
.empty)
(.node 1028549775 29216586633289
.empty
.empty)))
(.node 1061973643 29214655156297
(.node 1061907852 27842201292937
(.node 1045392525 27842264207497
.empty
.empty)
(.node 1061907854 27840534057097
.empty
.empty))
(.node 1062104203 29214655156297
(.node 1061973645 27498831450265
.empty
.empty)
(.node 1062104205 27842264207497
.empty
.empty))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 :
    verifyAny allowed (check base1 T1) (fun _ => false) 5 [] free1 = true := by
  decide +kernel

theorem outcome1 {m} (hm : Suffix allowed free1 m) : Colourable base1 m :=
  sound base1 T1 free1 5 checked1 hm


def base2 : List (Edge Nat) := rings ++ [(0,5),(2,7),(1,10)]
def free2 : List Nat := [3,4,6,8,9,11,12,13,14,15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def T2 : Table :=
(.node 4082540 726144195140
(.node 3952237 2363410687073
(.node 3886956 371808347528
(.node 3886447 2776982692937
(.node 3886444 2362526737505
(.node 3886191 371808347528
(.node 3886189 1401335915657
.empty
.empty)
.empty)
(.node 3886446 369788790152
.empty
.empty))
(.node 3886701 369788790152
(.node 3886700 2362526737505
.empty
.empty)
(.node 3886703 2776982692937
.empty
.empty)))
(.node 3951979 2362526737505
(.node 3951469 2363410687073
(.node 3886958 727531461188
.empty
.empty)
(.node 3951471 2776982692937
.empty
.empty))
(.node 3951983 2776982692937
(.node 3951982 726270024260
.empty
.empty)
(.node 3952235 2362526737505
.empty
.empty))))
(.node 4017262 2362652566625
(.node 4017004 369675543944
(.node 3952493 2363410687073
(.node 3952491 2362526737505
(.node 3952239 2776982692937
.empty
.empty)
.empty)
(.node 3952494 727531461188
.empty
.empty))
(.node 4017007 2776982692937
(.node 4017006 369776207240
.empty
.empty)
(.node 4017259 369675543944
.empty
.empty)))
(.node 4017775 371921593736
(.node 4017771 369776207240
(.node 4017263 371820930440
.empty
.empty)
(.node 4017772 2363410687073
.empty
.empty))
(.node 4018028 371820930440
(.node 4018027 2775696090185
.empty
.empty)
(.node 4018030 371921593736
.empty
.empty)))))
(.node 4148588 371619603848
(.node 4083563 2775696090185
(.node 4082799 2363914003553
(.node 4082795 2775696090185
(.node 4082543 2363914003553
(.node 4082541 2362652566625
.empty
.empty)
.empty)
(.node 4082797 2362652566625
.empty
.empty))
(.node 4083052 727028144708
(.node 4083051 2775696090185
.empty
.empty)
(.node 4083055 2363914003553
.empty
.empty)))
(.node 4148331 2775696090185
(.node 4148076 726144195140
(.node 4083565 2362652566625
.empty
.empty)
(.node 4148078 369977533832
.empty
.empty))
(.node 4148334 2363914003553
(.node 4148333 371619603848
.empty
.empty)
(.node 4148587 2775696090185
.empty
.empty))))
(.node 1011576461 29008512454948
(.node 994864781 26465897058712
(.node 4148843 369977533832
(.node 4148590 2363914003553
.empty
.empty)
(.node 4148845 1402458940553
.empty
.empty))
(.node 995061132 29009358655780
(.node 994864783 29216586633496
.empty
.empty)
(.node 995061134 19243753314841
.empty
.empty)))
(.node 1061907852 19242630289945
(.node 1045392523 29214655156504
(.node 1011576463 29216586633496
.empty
.empty)
(.node 1045392525 29009421570340
.empty
.empty))
(.node 1062104203 29214655156504
(.node 1061907854 29008764113188
.empty
.empty)
(.node 1062104205 26468143108504
.empty
.empty))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 :
    verifyAny allowed (check base2 T2) (fun _ => false) 5 [] free2 = true := by
  decide +kernel

theorem outcome2 {m} (hm : Suffix allowed free2 m) : Colourable base2 m :=
  sound base2 T2 free2 5 checked2 hm

end H1Prefix.FiveFiveSix

end

section
namespace H1Prefix.FiveFiveSixLinked
open H1Prefix.Seals
abbrev allowed := H1Prefix.FiveFiveSix.allowed
abbrev verts := H1Prefix.FiveFiveSix.verts
def mate556 (m : Chart → Chart) (v : Nat) : Nat :=
  if v < 16 then label (m (decode v)) else
    if v % 2 = 0 then v+1 else v-1

theorem mate556_code (m : Chart → Chart) (x : Chart) :
    mate556 m (label x) = label (m x) := by
  simp [mate556,show label x < 16 from (number x).isLt]

theorem mate556_props (m : Chart → Chart)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x) :
    Function.Involutive (mate556 m) ∧ (∀ v, mate556 m v ≠ v) ∧
      ∀ v ∈ verts, mate556 m v ∈ verts := by
  have hdr (v : Nat) (hv : v < 16) : ∃ x, label x = v := ⟨decode v,label_decode hv⟩
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases hv : v < 16
    · obtain ⟨x,rfl⟩ := hdr v hv
      rw [mate556_code,mate556_code,hm x]
    · by_cases he : v%2=0
      · have h' : ¬ v+1 < 16 := by omega
        have h'' : (v+1)%2 ≠ 0 := by omega
        have hh : mate556 m v = v+1 := by simp [mate556,hv,he]
        rw [hh, mate556,if_neg h',if_neg h'']
        omega
      · have h' : ¬ v-1 < 16 := by omega
        have h'' : (v-1)%2 = 0 := by omega
        have hh : mate556 m v = v-1 := by simp [mate556,hv,he]
        rw [hh, mate556,if_neg h',if_pos h'']
        omega
  · intro v
    by_cases hv : v < 16
    · obtain ⟨x,rfl⟩ := hdr v hv
      exact fun h => hn x (label_inj ((mate556_code m x).symm.trans h))
    · by_cases he : v%2=0
      · rw [mate556,if_neg hv,if_pos he]; omega
      · rw [mate556,if_neg hv,if_neg he]; omega
  · intro v hv
    obtain ⟨x,rfl⟩ := hdr v (List.mem_range.mp hv)
    rw [mate556_code]
    exact List.mem_range.mpr (number (m x)).isLt


def freeFromFixed (fixed : List (Edge Nat)) : List Nat :=
  verts.filter fun v => !(fixed.any fun p => v == p.1 || v == p.2)

def inFixed556 (v : Nat) (fixed : List (Edge Nat)) : Prop :=
  ∃ a b : Nat, (a,b) ∈ fixed ∧ (v = a ∨ v = b)

private theorem free_iff (fixed : List (Edge Nat)) (v : Nat) :
    v ∈ freeFromFixed fixed ↔ v ∈ verts ∧ ¬ inFixed556 v fixed := by
  simp only [freeFromFixed, List.mem_filter]
  have hA : (fixed.any (fun p => v == p.1 || v == p.2)) = true ↔ inFixed556 v fixed := by
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, inFixed556]
    constructor
    · rintro ⟨⟨a,b⟩,h,e⟩
      exact ⟨a,b,h,e⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨(a,b),h,e⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hA]

theorem suffix_from_fixed556 (fixed : List (Edge Nat)) (mate : Nat → Nat)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (hV : ∀ v ∈ verts, mate v ∈ verts)
    (hF : ∀ a b, (a,b) ∈ fixed → mate a = b)
    (hFV : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hA : ∀ v ∈ verts, ¬ inFixed556 v fixed → allowed v (mate v) = true) :
    ∃ m : List (Edge Nat), Suffix allowed (freeFromFixed fixed) m ∧
      ∀ a b, ((a,b) ∈ fixed ++ m ∨ (b,a) ∈ fixed ++ m) ↔ a ∈ verts ∧ mate a = b := by
  have hFC (v : Nat) (h : inFixed556 v fixed) : inFixed556 (mate v) fixed := by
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
    by_cases hf : inFixed556 a fixed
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



theorem cross_allowed :
    ∀ x y : Chart, ((tag x=2 ∧ tag y≠2) ∨ (tag x≠2 ∧ tag y=2)) →
      allowed (label x) (label y) = true := by decide +kernel

theorem mate_chart_to_suffix (m : Chart → Chart)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (fixed : List (Edge Nat))
    (hf : ∀ a b, (a,b) ∈ fixed → mate556 m a = b)
    (hv : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hr : ∀ x, ¬ inFixed556 (label x) fixed → allowed (label x) (label (m x)) = true) :
    ∃ s : List (Edge Nat), Suffix allowed (freeFromFixed fixed) s ∧
      ∀ x y : Chart, m x = y ↔ (label x,label y) ∈ fixed ++ s ∨ (label y,label x) ∈ fixed ++ s := by
  obtain ⟨hm',hn',hv'⟩ := mate556_props m hm hn
  have ha (v : Nat) (h : v ∈ verts) (hnv : ¬ inFixed556 v fixed) :
      allowed v (mate556 m v) = true := by
    obtain ⟨x,rfl⟩ : ∃ x, label x = v := ⟨decode v,label_decode (List.mem_range.mp h)⟩
    rw [mate556_code]
    exact hr x hnv
  obtain ⟨s,hs,he⟩ := suffix_from_fixed556 fixed (mate556 m) hm' hn' hv' hf hv ha
  refine ⟨s,hs,?_⟩
  intro x y
  rw [he,mate556_code,label_inj.eq_iff]
  exact ⟨fun h => ⟨List.mem_range.mpr (number x).isLt,h⟩, And.right⟩
end H1Prefix.FiveFiveSixLinked
end

section

namespace H1Prefix.FiveFiveSixChord
open H1Prefix.Seals

def rings : List (Edge Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0), (5,6),(6,7),(7,8),(8,9),(9,5),
    (10,11),(11,12),(12,13),(13,14),(14,15),(15,10)]

def verts : List Nat := List.range 16

def allowed (u v : Nat) : Bool := decide (u < 10) != decide (v < 10)

def code (m : List (Edge Nat)) : Nat :=
  m.foldl (fun x e => 256*x + 16*e.1 + e.2) 0

inductive Table where
  | empty
  | node (key bits : Nat) (left right : Table)

def Table.lookup (key : Nat) : Table → Option Nat
  | .empty => none
  | .node j bits left right =>
    if key < j then Table.lookup key left
    else if j < key then Table.lookup key right
    else some bits

def pickColor (bits i : Nat) : Fin 3 :=
  if bits.testBit (2*i+1) then 2 else if bits.testBit (2*i) then 1 else 0

def colors (es : List (Edge Nat)) (bits : Nat) : List (Colored Nat) :=
  es.zipIdx.map (fun ei => (ei.1,pickColor bits ei.2))

def check (base : List (Edge Nat)) (T : Table) (p : List (Edge Nat)) (r : List Nat) : Bool :=
  match T.lookup (code p) with
  | none => false
  | some bits => colorSeal verts r (base ++ p) (colors (base ++ p) bits) 2

def Colourable (base : List (Edge Nat)) (m : List (Edge Nat)) : Prop :=
  ∃ col, colorProperty verts (base ++ m) col

theorem check_sound (base : List (Edge Nat)) (T : Table) (p r m)
    (hp : check base T p r = true) (hs : Suffix allowed r m) :
    Colourable base (p ++ m) := by
  cases h : T.lookup (code p) with
  | none => simp [check,h] at hp
  | some bits =>
    have hc : colorSeal verts r (base ++ p) (colors (base ++ p) bits) 2 = true := by
      simpa only [check,h] using hp
    refine ⟨colors (base ++ p) bits ++ tag 2 m,?_⟩
    simpa only [List.append_assoc] using colorSeal_sound hs hc

theorem sound (base : List (Edge Nat)) (T : Table) (free : List Nat) (fuel : Nat)
    (ok : verifyAny allowed (check base T) (fun _ => false) fuel [] free = true)
    {m : List (Edge Nat)} (hm : Suffix allowed free m) : Colourable base m := by
  simpa using verifyAny_sound allowed (check base T) (fun _ => false) (Colourable base)
    (check_sound base T) (by intro p h; cases h) hm fuel [] ok


def fixed0 : List (Edge Nat) := [(0,5),(1,6),(2,7),(10,13)]
def free0 : List Nat := [3, 4, 8, 9, 11, 12, 14, 15]
def T0 : Table := (.node 0 628210345033 .empty .empty)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0 : verifyAny allowed (check (rings++fixed0) T0) (fun _ => false) 4 [] free0 = true := by decide +kernel
theorem outcome0 {m} (hm : Suffix allowed free0 m) : Colourable (rings++fixed0) m :=
  sound _ T0 free0 4 checked0 hm

def fixed1 : List (Edge Nat) := [(0,5),(1,6),(2,8),(10,13)]
def free1 : List Nat := [3, 4, 7, 9, 11, 12, 14, 15]
def T1 : Table := (.node 0 692634851398 .empty .empty)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : verifyAny allowed (check (rings++fixed1) T1) (fun _ => false) 4 [] free1 = true := by decide +kernel
theorem outcome1 {m} (hm : Suffix allowed free1 m) : Colourable (rings++fixed1) m :=
  sound _ T1 free1 4 checked1 hm

def fixed2 : List (Edge Nat) := [(0,5),(1,6),(2,9),(10,13)]
def free2 : List Nat := [3, 4, 7, 8, 11, 12, 14, 15]
def T2 : Table := (.node 0 692634851398 .empty .empty)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : verifyAny allowed (check (rings++fixed2) T2) (fun _ => false) 4 [] free2 = true := by decide +kernel
theorem outcome2 {m} (hm : Suffix allowed free2 m) : Colourable (rings++fixed2) m :=
  sound _ T2 free2 4 checked2 hm

def fixed3 : List (Edge Nat) := [(0,5),(1,6),(3,8),(10,13)]
def free3 : List Nat := [2, 4, 7, 9, 11, 12, 14, 15]
def T3 : Table := (.node 0 705519962386 .empty .empty)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3 : verifyAny allowed (check (rings++fixed3) T3) (fun _ => false) 4 [] free3 = true := by decide +kernel
theorem outcome3 {m} (hm : Suffix allowed free3 m) : Colourable (rings++fixed3) m :=
  sound _ T3 free3 4 checked3 hm

def fixed4 : List (Edge Nat) := [(0,5),(1,7),(2,9),(10,13)]
def free4 : List Nat := [3, 4, 6, 8, 11, 12, 14, 15]
def T4 : Table := (.node 3886956 2652448561732 (.node 15947 5537440272932 (.node 15435 6087118492196 (.node 15182 5537440272932 (.node 15180 6087118492196 .empty .empty) .empty) (.node 15439 5538462634532 .empty .empty)) (.node 16204 5538462634532 (.node 15951 5813377241636 .empty .empty) (.node 16206 5813377241636 .empty .empty))) (.node 4082795 2925167450692 (.node 3952235 2650403838532 (.node 3886958 2926554716740 .empty .empty) (.node 3952239 2926554716740 .empty .empty)) (.node 4148076 2925167450692 (.node 4082799 2652448561732 .empty .empty) (.node 4148078 2650403838532 .empty .empty))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : verifyAny allowed (check (rings++fixed4) T4) (fun _ => false) 4 [] free4 = true := by decide +kernel
theorem outcome4 {m} (hm : Suffix allowed free4 m) : Colourable (rings++fixed4) m :=
  sound _ T4 free4 4 checked4 hm

def fixed5 : List (Edge Nat) := [(0,5),(1,7),(3,8),(10,13)]
def free5 : List Nat := [2, 4, 6, 9, 11, 12, 14, 15]
def T5 : Table := (.node 2838380 28184724922441 (.node 11851 5576094683273 (.node 11339 6125772902537 (.node 11086 5576094683273 (.node 11084 6125772902537 .empty .empty) .empty) (.node 11343 5577117044873 .empty .empty)) (.node 12108 5577117044873 (.node 11855 5852031651977 .empty .empty) (.node 12110 5852031651977 .empty .empty))) (.node 3034219 27635046703177 (.node 2903659 28184724922441 (.node 2838382 27635046703177 .empty .empty) (.node 2903663 27636069064777 .empty .empty)) (.node 3099500 27636069064777 (.node 3034223 27910983671881 .empty .empty) (.node 3099502 27910983671881 .empty .empty))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : verifyAny allowed (check (rings++fixed5) T5) (fun _ => false) 4 [] free5 = true := by decide +kernel
theorem outcome5 {m} (hm : Suffix allowed free5 m) : Colourable (rings++fixed5) m :=
  sound _ T5 free5 4 checked5 hm

end H1Prefix.FiveFiveSixChord
end

section
namespace H1Prefix.FiveFiveSixLinked
open H1Prefix.Seals
abbrev ringEdges := H1Prefix.FiveFiveSix.rings
def wireEdges (ws : List Wire) : List (Edge Nat) :=
  ws.map (fun (i,j) => (label (S0 i),label (S1 j)))
def fresh (k : Fin 3) : Fin 5 := if k=2 then 1 else 2
def fixTwo (k : Fin 3) : List (Edge Nat) := wireEdges (shapeTwo k) ++ [(label (S0 (fresh k)),label (S2 0))]
def fixThree (k : Fin 6) : List (Edge Nat) := wireEdges (shapeThree k) ++ [(label (S2 0),label (S2 3))]
theorem fresh_out :
    ∀ k : Fin 3, ∀ y : Fin 5, (fresh k,y) ∉ shapeTwo k := by decide +kernel
theorem ringAdj_edges :
    ∀ x y : Chart, ringAdj x y ↔ (label x,label y) ∈ ringEdges ∨ (label y,label x) ∈ ringEdges :=
  by decide +kernel
theorem chart_labels0 : ∀ i : Fin 5, label (S0 i) = i.val := by decide +kernel
theorem chart_labels1 : ∀ i : Fin 5, label (S1 i) = 5+i.val := by decide +kernel
theorem chart_labels2 : ∀ i : Fin 6, label (S2 i) = 10+i.val := by decide +kernel

set_option maxRecDepth 100000 in
theorem use_two (k : Fin 3) {s : List (Edge Nat)}
    (hs : Suffix allowed (freeFromFixed (fixTwo k)) s) :
    ∃ col, colorProperty verts ((ringEdges ++ fixTwo k) ++ s) col := by
  fin_cases k
  · exact H1Prefix.FiveFiveSix.outcome0 hs
  · exact H1Prefix.FiveFiveSix.outcome1 hs
  · exact H1Prefix.FiveFiveSix.outcome2 hs

set_option maxRecDepth 100000 in
theorem use_three (k : Fin 6) {s : List (Edge Nat)}
    (hs : Suffix allowed (freeFromFixed (fixThree k)) s) :
    ∃ col, colorProperty verts ((ringEdges ++ fixThree k) ++ s) col := by
  fin_cases k
  · exact H1Prefix.FiveFiveSixChord.outcome0 hs
  · exact H1Prefix.FiveFiveSixChord.outcome1 hs
  · exact H1Prefix.FiveFiveSixChord.outcome2 hs
  · exact H1Prefix.FiveFiveSixChord.outcome3 hs
  · exact H1Prefix.FiveFiveSixChord.outcome4 hs
  · exact H1Prefix.FiveFiveSixChord.outcome5 hs

theorem root_good_two : ∀ k : Fin 3, ((fixTwo k).all fun (a,b) =>
    decide (a < 16 ∧ b < 16 ∧ a ≠ b)) = true := by decide +kernel
theorem root_good_three : ∀ k : Fin 6, ((fixThree k).all fun (a,b) =>
    decide (a < 16 ∧ b < 16 ∧ a ≠ b)) = true := by decide +kernel
end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
open Finset H1Prefix.Seals

theorem tag2_iff : ∀ x : Chart, tag x=2 ↔ ∃ i : Fin 6, x=S2 i := by decide +kernel
theorem zeroTags : ∀ i : Fin 5, tag (S0 i)=0 := by decide +kernel
theorem sixShift (a b : Fin 5) (c : Fin 6) (l r sw : Bool) (i : Fin 6) :
    shift a b c l r sw (S2 i) = S2 (c+i) := by
  cases sw <;> rfl
theorem conj_ne (m : Chart → Chart) (e : Chart ≃ Chart) (hn : ∀ x, m x ≠ x) :
    ∀ x, conj m e x ≠ x := by
  intro x h
  exact hn (e x) ((conj_apply _ _ _).symm.trans (congrArg e h))
private theorem turn_pres₀ : ∀ c : Fin 6, ∀ i : Fin 5,
    shift 0 0 c false false false (S0 i) = S0 i := by decide +kernel
private theorem turn_pres₁ : ∀ c : Fin 6, ∀ i : Fin 5,
    shift 0 0 c false false false (S1 i) = S1 i := by decide +kernel
private theorem turn_pre (c j : Fin 6) :
    shift 0 0 c false false false (S2 (j-c)) = S2 j := by rw [sixShift]; simp
theorem pureSix_mem (e : Chart ≃ Chart) (r : ∀ i : Fin 6, ∃ j : Fin 6, e (S2 j) = S2 i)
    (s : ∀ i : Fin 6, ∃ j : Fin 6, e (S2 i) = S2 j) :
    ∀ x, tag (e x)=2 ↔ tag x=2 := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := (tag2_iff _).1 hx
    obtain ⟨j,hj⟩ := r i
    exact (tag2_iff _).2 ⟨j,e.injective (hi.trans hj.symm)⟩
  · intro hx
    obtain ⟨i,rfl⟩ := (tag2_iff _).1 hx
    exact (tag2_iff _).2 (s i)
theorem fixedSix_mem (e : Chart ≃ Chart) (h : ∀ i : Fin 6, e (S2 i) = S2 i) :
    ∀ x, tag (e x)=2 ↔ tag x=2 :=
  pureSix_mem e (fun i => ⟨i,h i⟩) (fun i => ⟨i,h i⟩)
theorem turnSix_mem (c : Fin 6) :
    ∀ x, tag (shift 0 0 c false false false x)=2 ↔ tag x=2 :=
  pureSix_mem _ (fun j => ⟨j-c,turn_pre c j⟩) (fun i => ⟨c+i,sixShift _ _ _ _ _ _ _⟩)

def edgeTagCase (m : Chart → Chart) (f : List (Edge Nat)) : Prop :=
  ∀ x, (tag x=2 ↔ tag (m x)=2) → inFixed556 (label x) f
theorem suffixViaTags (m : Chart → Chart) (hm : Function.Involutive m)
    (hn : ∀ x, m x≠x) (f : List (Edge Nat))
    (hfixed : ∀ (a b : Nat), (a,b) ∈ f → mate556 m a = b)
    (hgood : (f.all fun (a,b) => decide (a<16 ∧ b<16 ∧ a≠b)) = true)
    (ht : edgeTagCase m f) :
    ∃ s, Suffix allowed (freeFromFixed f) s ∧
      ∀ x y : Chart, m x = y ↔ (label x,label y) ∈ f ++ s ∨ (label y,label x) ∈ f ++ s := by
  apply mate_chart_to_suffix m hm hn f hfixed
  · intro a b h
    have hg := of_decide_eq_true (List.all_eq_true.mp hgood (a,b) h)
    exact ⟨List.mem_range.mpr hg.1,List.mem_range.mpr hg.2.1⟩
  · intro x hx
    by_cases ha : tag x=2 <;> by_cases hb : tag (m x)=2
    · exact (hx (ht x (iff_of_true ha hb))).elim
    · exact cross_allowed _ _ (Or.inl ⟨ha,hb⟩)
    · exact cross_allowed _ _ (Or.inr ⟨ha,hb⟩)
    · exact (hx (ht x (iff_of_false ha hb))).elim

theorem sameSide_fixed (m : Chart → Chart) (hm : Function.Involutive m)
    (ws : List Wire) (r : List (Edge Nat))
    (hw : ∀ i j : Fin 5, m (S0 i) = S1 j ↔ (i,j) ∈ ws)
    (hd : ∀ x, tag x=tag (m x) → tag x=2)
    (hz : ∀ x, tag x=2 → tag (m x)=2 → inFixed556 (label x) (wireEdges ws ++ r)) :
    edgeTagCase m (wireEdges ws ++ r) := by
  intro x hs
  by_cases h2 : tag x=2
  · exact hz x h2 (hs.1 h2)
  · have h2' : tag (m x)≠2 := fun ht => h2 (hs.2 ht)
    have hne : tag x≠tag (m x) := fun h => h2 (hd x h)
    cases x with
    | inl i =>
      have hmy : tag (m (S0 i)) = 1 := by
        rcases tag_cases (m (S0 i)) with hh | hh | hh
        · exact (hne hh.symm).elim
        · exact hh
        · exact (h2' hh).elim
      let j := idx1 (m (S0 i))
      have hm' : m (S0 i)=S1 j := (idx1_spec _ hmy).symm
      refine ⟨label (S0 i),label (S1 j),List.mem_append_left _ ?_,Or.inl rfl⟩
      exact List.mem_map.mpr ⟨(i,j),(hw _ _).1 hm',rfl⟩
    | inr y =>
      cases y with
      | inl j =>
        have hmy : tag (m (S1 j)) = 0 := by
          rcases tag_cases (m (S1 j)) with hh | hh | hh
          · exact hh
          · exact (hne hh.symm).elim
          · exact (h2' hh).elim
        let i := idx0 (m (S1 j))
        have hm' : m (S0 i)=S1 j := by
          rw [show S0 i=m (S1 j) from idx0_spec _ hmy, hm]
        refine ⟨label (S0 i),label (S1 j),List.mem_append_left _ ?_,Or.inr rfl⟩
        exact List.mem_map.mpr ⟨(i,j),(hw _ _).1 hm',rfl⟩
      | inr j => exact (h2 rfl).elim

theorem fixed_mate_wires (m : Chart → Chart) (ws : List Wire)
    (hw : ∀ i j : Fin 5, m (S0 i)=S1 j ↔ (i,j) ∈ ws) (a b : Nat)
    (h : (a,b) ∈ wireEdges ws) : mate556 m a=b := by
  obtain ⟨⟨i,j⟩,hp,he⟩ := List.mem_map.mp h
  have he' : (label (S0 i),label (S1 j))=(a,b) := he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
  rw [mate556_code,(hw _ _).2 hp]

theorem fixTwo_align (m : Chart → Chart) (k : Fin 3)
    (hd : ∀ x, tag x≠tag (m x))
    (hw : ∀ i j : Fin 5, m (S0 i)=S1 j ↔ (i,j)∈shapeTwo k) :
    ∃ c : Fin 6,
      let t := shift 0 0 c false false false
      (∀ i j : Fin 5, conj m t (S0 i)=S1 j ↔ (i,j)∈shapeTwo k) ∧
      conj m t (S0 (fresh k))=S2 0 := by
  have ht : tag (m (S0 (fresh k)))=2 := by
    rcases tag_cases (m (S0 (fresh k))) with h | h | h
    · exact (hd (S0 (fresh k)) h.symm).elim
    · obtain ⟨j,hj⟩ : ∃ j : Fin 5, m (S0 (fresh k))=S1 j := ⟨_,(idx1_spec _ h).symm⟩
      exact (fresh_out k j ((hw _ _).1 hj)).elim
    · exact h
  obtain ⟨c,hc⟩ := (tag2_iff _).1 ht
  refine ⟨c,?_,?_⟩
  · intro i j
    rw [← (shift 0 0 c false false false).injective.eq_iff,conj_apply,turn_pres₀,turn_pres₁]
    exact hw i j
  · apply (shift 0 0 c false false false).injective
    rw [conj_apply,turn_pres₀,sixShift,add_zero,hc]

theorem fixThree_align (m : Chart → Chart) (k : Fin 6) (c : Fin 6)
    (hm6 : m (S2 c)=S2 (c+3))
    (hw : ∀ i j : Fin 5, m (S0 i)=S1 j ↔ (i,j)∈shapeThree k) :
    let t := shift 0 0 c false false false
    (∀ i j : Fin 5, conj m t (S0 i)=S1 j ↔ (i,j)∈shapeThree k) ∧
    conj m t (S2 0)=S2 3 := by
  refine ⟨?_,?_⟩
  · intro i j
    rw [← (shift 0 0 c false false false).injective.eq_iff,conj_apply,turn_pres₀,turn_pres₁]
    exact hw i j
  · apply (shift 0 0 c false false false).injective
    rw [conj_apply,sixShift,sixShift,add_zero,hm6]

end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)

private theorem six_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hle : F ≤ G) (hc : noSmallCyclicCut G)
    {u v : V} (p : F.Walk u u) (r : F.Walk v v) (hp : p.IsCycle) (hr : r.IsCycle)
    (hP : ∀ x, E x ∈ p.toSubgraph.verts ↔ tag x=0)
    (hR : ∀ x, E x ∈ r.toSubgraph.verts ↔ tag x=2) :
    4 ≤ (crossPorts m sixSide).card := by
  rw [crossPorts_eq_cut G E m sixSide hG]
  let T : Set V := {x | sixSide (tag (E.symm x)) = true}
  have A : (r.mapLe hle).toSubgraph.verts ⊆ T := by
    intro x hx
    have H := (hR (E.symm x)).1 (by simpa using hx)
    change sixSide (tag (E.symm x)) = true
    simp [sixSide,H]
  have B : (p.mapLe hle).toSubgraph.verts ⊆ Tᶜ := by
    intro x hx hx'
    have H := (hP (E.symm x)).1 (by simpa using hx)
    change sixSide (tag (E.symm x)) = true at hx'
    simp [sixSide,H] at hx'
  exact hc T ⟨v,r.mapLe hle,hr.mapLe hle,A⟩ ⟨u,p.mapLe hle,hp.mapLe hle,B⟩

private theorem actual_chart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (hn : ∀ x, m x≠x)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (f s : List (Edge Nat)) (cols : List (Colored Nat))
    (hcol : colorProperty verts ((ringEdges++f)++s) cols)
    (hM : ∀ x y : Chart, m x=y ↔ (label x,label y)∈f++s ∨ (label y,label x)∈f++s)
    (hs : Suffix allowed (freeFromFixed f) s)
    (hgood : (f.all fun (a,b) => decide (a<16 ∧ b<16 ∧ a≠b)) = true)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  let num (v : V) := label (E.symm v)
  have numInj : Function.Injective num := label_inj.comp E.symm.injective
  have hv (v : V) : num v ∈ verts := List.mem_range.mpr (number (E.symm v)).isLt
  have hge (x y : Chart) : G.Adj (E x) (E y) ↔
      (label x,label y)∈(ringEdges++f)++s ∨ (label y,label x)∈(ringEdges++f)++s := by
    rw [hG,ringAdj_edges,hM]
    simp only [List.mem_append]
    tauto
  have hA (x y : V) : G.Adj x y ↔
      (num x,num y)∈(ringEdges++f)++s ∨ (num y,num x)∈(ringEdges++f)++s := by
    simpa only [num,Equiv.apply_symm_apply] using hge (E.symm x) (E.symm y)
  have ringN : (ringEdges.all fun e => e.1 != e.2) = true := by decide
  have sN : ∀ {r f}, Suffix allowed r f → ∀ e ∈ f, e.1 ≠ e.2 := by
    intro r f h
    induction h with
    | nil => simp
    | @pair v w r f hw ha hh ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · intro h
        change v=w at h
        subst w
        simp [allowed,H1Prefix.FiveFiveSix.allowed] at ha
      · exact ih e he
  have hL (e : Edge Nat) (he : e∈(ringEdges++f)++s) : e.1≠e.2 := by
    rcases List.mem_append.mp he with h | h
    · rcases List.mem_append.mp h with h | h
      · exact bne_iff_ne.mp (List.all_eq_true.mp ringN e h)
      · rcases e with ⟨u,v⟩
        exact (of_decide_eq_true (List.all_eq_true.mp hgood (u,v) h)).2.2
    · exact sN hs e h
  obtain ⟨colour,hSym,hProper⟩ := tait_of_colorProperty_indexed G num numInj hv hA hL hcol
  exact even_pair_of_symmetric_proper G colour hSym hProper hcub

private theorem no_six_chord (m : Chart → Chart) (h : pairCount m 2 2=0) :
    ∀ x, tag x=2 → tag (m x)=2 → False := by
  intro x hx hm
  have hx' : x ∈ pairPart m 2 2 := by simp [pairPart,tagPart,hx,hm]
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,hx'⟩)) h

private theorem unique_diameter (m : Chart → Chart)
    (hm : Function.Involutive m)
    (hc : ∀ x, tag x=tag (m x) → ∃ i : Fin 6, x=S2 i ∧ m x=S2 (i+3))
    (h : pairCount m 2 2=2) :
    ∃ c : Fin 6, m (S2 c)=S2 (c+3) ∧ pairPart m 2 2 = {S2 c,S2 (c+3)} := by
  have hp : 0 < (pairPart m 2 2).card := by change 0 < pairCount m 2 2; omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  have hh : tag x=2 ∧ tag (m x)=2 := by simpa [pairPart,tagPart] using hx
  obtain ⟨c,rfl,hc⟩ := hc x (hh.1.trans hh.2.symm)
  have hx' : S2 (c+3) ∈ pairPart m 2 2 := by
    have h := hm (S2 c)
    rw [hc] at h
    simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,by rw [h]; rfl⟩
  have sub : ({S2 c,S2 (c+3)} : Finset Chart) ⊆ pairPart m 2 2 := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hne : ∀ c : Fin 6, S2 c ≠ S2 (c+3) := by decide +kernel
  refine ⟨c,hc,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  change (pairCount m 2 2) ≤ _
  rw [h]
  simp [hne]

private theorem conj_adj {V : Type*} (G : SimpleGraph V) (E : Chart ≃ V)
    (m : Chart → Chart) (e : Chart ≃ Chart)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hp : ∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) :
    ∀ x y, G.Adj ((e.trans E) x) ((e.trans E) y) ↔ ringAdj x y ∨ conj m e x=y := by
  intro x y
  change G.Adj (E (e x)) (E (e y)) ↔ _
  rw [hG,hp,← conj_apply m e x,e.injective.eq_iff]

private theorem conj_sep (m : Chart → Chart) (e : Chart ≃ Chart)
    (h : ∀ x, ¬ ringAdj x (m x))
    (hp : ∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) :
    ∀ x, ¬ ringAdj x (conj m e x) := by
  intro x hx
  have hh := (hp x (conj m e x)).2 hx
  rw [conj_apply] at hh
  exact h _ hh

theorem ambient556_even_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp5 : p.length=5) (hq5 : q.length=5) (hr6 : r.length=6)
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
  obtain ⟨E,hP,hR,hEF⟩ := ordered556 p q r hp hq hr hp5 hq5 hr6 dpq dpr dqr hSpans hF
  let m (x : Chart) := E.symm (mate (E x))
  have mE (x : Chart) : E (m x) = mate (E x) := E.apply_symm_apply _
  have hmM : Function.Involutive m := fun x => E.injective (by rw [mE,mE,hm])
  have hmN (x : Chart) : m x≠x := fun h => hn (E x) ((mE x).symm.trans (congrArg E h))
  have hmA (x y : Chart) : G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y := by
    rw [hdecomp,hEF,← mE,E.injective.eq_iff]
  have hmS (x : Chart) : ¬ ringAdj x (m x) := by rw [← hEF,mE]; exact hsep _
  have hc := chord_classify G E m hmN htri hmA hmS
  have hle : F ≤ G := fun a b h => (hdecomp a b).2 (Or.inl h)
  have hbd := six_bound G F E m hmA hle hCyc p r hp hr hP hR
  have hpot := six_diag_cases m hmM hmN hbd
  rcases pent_pair_cases m hmM (diag_pent m hc 0 (by decide)) (diag_pent m hc 1 (by decide)) hpot with ⟨hz,hpc⟩ | ⟨hz,hpc⟩
  · obtain ⟨e,k,he,he6,hw⟩ := normalize_two m hmM hpc
    let m' := conj m e
    have hx (x : Chart) : tag x = tag (m' x) → False := by
      intro h
      have ha := conj_adj G E m e hmA he
      have hb := conj_sep m e hmS he
      have hc' := chord_classify G (e.trans E) m' (conj_ne m e hmN) htri ha hb
      obtain ⟨j,hj,hj'⟩ := hc' x h
      apply no_six_chord m hz (e x)
      · rw [hj,he6]; rfl
      · change tag (m (e x))=2
        rw [← conj_apply m e x]
        change tag (e (m' x))=2
        rw [hj',he6]; rfl
    obtain ⟨c,hw',ha⟩ := fixTwo_align m' k (fun x h => hx x h) hw
    let t := shift 0 0 c false false false
    let R := t.trans e
    let d := conj m R
    have hdEq (x : Chart) : d x = conj m' t x := (conj_compat m e t x).symm
    have hwe (i j : Fin 5) : d (S0 i)=S1 j ↔ (i,j)∈shapeTwo k := by rw [hdEq]; exact hw' i j
    have hae : d (S0 (fresh k))=S2 0 := by rw [hdEq]; exact ha
    have hRng (x y : Chart) : ringAdj (R x) (R y) ↔ ringAdj x y :=
      (he _ _).trans (shift_pres 0 0 c false false false x y)
    have hSix (x : Chart) : tag (R x)=2 ↔ tag x=2 :=
      (fixedSix_mem e he6 (t x)).trans (turnSix_mem c x)
    have hAdj := conj_adj G E m R hmA hRng
    have hSep := conj_sep m R hmS hRng
    have hChord := chord_classify G (R.trans E) d (conj_ne m R hmN) htri hAdj hSep
    have hSame (x : Chart) (h : tag x=tag (d x)) : tag x=2 := by
      obtain ⟨j,rfl,_⟩ := hChord x h
      rfl
    let f := fixTwo k
    have hfx (a b : Nat) (h : (a,b)∈f) : mate556 d a=b := by
      rcases List.mem_append.mp h with h | h
      · exact fixed_mate_wires d _ hwe a b h
      · have hx := List.mem_singleton.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
        rw [mate556_code,hae]
    have hT : edgeTagCase d f := by
      apply sameSide_fixed d (conj_invol m R hmM) (shapeTwo k) _ hwe hSame
      intro x hx hy
      have hx' := (hSix x).2 hx
      have hy' := (hSix (d x)).2 hy
      change tag (R (conj m R x)) = 2 at hy'
      rw [conj_apply] at hy'
      exact (no_six_chord m hz (R x) hx' hy').elim
    obtain ⟨s,hs,hh⟩ := suffixViaTags d (conj_invol m R hmM) (conj_ne m R hmN) f hfx (root_good_two k) hT
    obtain ⟨cols,hcol⟩ := use_two k hs
    exact actual_chart G (R.trans E) d (conj_ne m R hmN) hAdj f s cols hcol hh hs (root_good_two k) hcub
  · obtain ⟨c,hmc,hset⟩ := unique_diameter m hmM hc hz
    obtain ⟨e,k,he,he6,hw⟩ := normalize_three m hmM hpc
    let m' := conj m e
    have hm'6 : m' (S2 c)=S2 (c+3) := by
      apply e.injective
      change e (conj m e (S2 c)) = e (S2 (c+3))
      rw [conj_apply,he6,he6,hmc]
    obtain ⟨hw',ha⟩ := fixThree_align m' k c hm'6 hw
    let t := shift 0 0 c false false false
    let R := t.trans e
    let d := conj m R
    have hdEq (x : Chart) : d x = conj m' t x := (conj_compat m e t x).symm
    have hwe (i j : Fin 5) : d (S0 i)=S1 j ↔ (i,j)∈shapeThree k := by rw [hdEq]; exact hw' i j
    have hae : d (S2 0)=S2 3 := by rw [hdEq]; exact ha
    have hRng (x y : Chart) : ringAdj (R x) (R y) ↔ ringAdj x y :=
      (he _ _).trans (shift_pres 0 0 c false false false x y)
    have hSix (x : Chart) : tag (R x)=2 ↔ tag x=2 :=
      (fixedSix_mem e he6 (t x)).trans (turnSix_mem c x)
    have hAdj := conj_adj G E m R hmA hRng
    have hSep := conj_sep m R hmS hRng
    have hChord := chord_classify G (R.trans E) d (conj_ne m R hmN) htri hAdj hSep
    have hSame (x : Chart) (h : tag x=tag (d x)) : tag x=2 := by
      obtain ⟨j,rfl,_⟩ := hChord x h
      rfl
    let f := fixThree k
    have hfx (a b : Nat) (h : (a,b)∈f) : mate556 d a=b := by
      rcases List.mem_append.mp h with h | h
      · exact fixed_mate_wires d _ hwe a b h
      · have hx := List.mem_singleton.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
        rw [mate556_code,hae]
    have hmove (j : Fin 6) : R (S2 j) = S2 (c+j) := by
      change e (t (S2 j)) = _
      rw [show t (S2 j) = S2 (c+j) from sixShift _ _ _ _ _ _ _,he6]
    have hT : edgeTagCase d f := by
      apply sameSide_fixed d (conj_invol m R hmM) (shapeThree k) _ hwe hSame
      intro x hx hy
      have hx' := (hSix x).2 hx
      have hy' := (hSix (d x)).2 hy
      change tag (R (conj m R x)) = 2 at hy'
      rw [conj_apply] at hy'
      have hp : R x ∈ pairPart m 2 2 := by simp [pairPart,tagPart,hx',hy']
      rw [hset] at hp
      have q0 : R (S2 0) = S2 c := by rw [hmove,add_zero]
      have q3 : R (S2 3) = S2 (c+3) := hmove _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      have eq : x=S2 0 ∨ x=S2 3 := hp.imp
        (fun h => R.injective (h.trans q0.symm))
        (fun h => R.injective (h.trans q3.symm))
      exact ⟨label (S2 0),label (S2 3),List.mem_append_right _ (by simp), eq.imp (congrArg label) (congrArg label)⟩
    obtain ⟨s,hs,hh⟩ := suffixViaTags d (conj_invol m R hmM) (conj_ne m R hmN) f hfx (root_good_three k) hT
    obtain ⟨cols,hcol⟩ := use_three k hs
    exact actual_chart G (R.trans E) d (conj_ne m R hmN) hAdj f s cols hcol hh hs (root_good_three k) hcub
end H1Prefix.FiveFiveSixLinked
end
open SimpleGraph Finset

-- Credit: @sovrana
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  obtain ⟨X,Y,hX,hY,hXE,hYE,hUnion⟩ := H1Prefix.FiveFiveSixLinked.ambient556_even_pair G F p.2 q.2 r.2 hp' hq' hr' hp hq hr hdpq hdpr hdqr hU hF hSafe mate hm hG hn hs htri hc
  exact (hN ⟨X,Y,hX,hY,hUnion,hXE,hYE⟩).elim
