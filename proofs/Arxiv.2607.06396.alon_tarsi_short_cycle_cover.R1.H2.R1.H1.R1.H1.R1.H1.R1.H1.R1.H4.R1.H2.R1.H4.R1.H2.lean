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

namespace H1Prefix.FiveFiveEightLinked
open SimpleGraph H1Prefix.CycleIndex H1Prefix.Seals

abbrev Chart := Fin 5 ⊕ (Fin 5 ⊕ Fin 8)
abbrev S0 (i : Fin 5) : Chart := .inl i
abbrev S1 (i : Fin 5) : Chart := .inr (.inl i)
abbrev S2 (i : Fin 8) : Chart := .inr (.inr i)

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

theorem ordered558 {V : Type*} [Finite V] {F : SimpleGraph V} {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp5 : p.length=5) (hq5 : q.length=5) (hr8 : r.length=8)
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
  obtain ⟨c,cr,ca⟩ := orderedCycle r hr hr8 (by decide)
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
  have M2 (i : Fin 8) : E (S2 i) ∈ r.toSubgraph.verts := by rw [← cr]; exact ⟨i,rfl⟩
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
  have A2 (i : Fin 8) (j : Chart) :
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

end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.FiveFiveEight
open H1Prefix.Seals
def rings : List (Edge Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(5,6),(6,7),(7,8),(8,9),(9,5),
   (10,11),(11,12),(12,13),(13,14),(14,15),(15,16),(16,17),(17,10)]
def verts := List.range 18
def allowed (u v : Nat) : Bool := decide (u < 10) != decide (v < 10)
def code (m : List (Edge Nat)) : Nat := m.foldl (fun x e => 512*x + 32*e.1 + e.2) 0
structure Entry where
  fixed : List (Edge Nat)
  free : List Nat
  certs : List (Nat × Bool × Nat)
  exceptions : List (List (Edge Nat))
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
  (∃ s, cutProperty verts ((rings ++ e.fixed) ++ m) s) ∨ m ∈ e.exceptions
def check (e : Entry) : Bool :=
  verifyAny allowed (certGate e) (fun p => decide (p ∈ e.exceptions)) 8 [] e.free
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
      refine Or.inr (Or.inl ⟨bits.testBit, ?_⟩)
      simpa only [List.append_assoc] using cutSeal_sound hs hc
theorem outcome (e : Entry) (h : check e = true) {m} (hm : Suffix allowed e.free m) :
    Outcome e m := by
  simpa using verifyAny_sound allowed (certGate e) (fun p => decide (p ∈ e.exceptions))
    (Outcome e) (seal_sound e) (by intro p h; exact Or.inr (Or.inr (of_decide_eq_true h))) hm 8 [] h
end H1Prefix.FiveFiveEight
end

section
namespace H1Prefix.FiveFiveEightLinked
open H1Prefix.Seals
abbrev allowed := H1Prefix.FiveFiveEight.allowed
abbrev verts := H1Prefix.FiveFiveEight.verts
def mate558 (m : Chart → Chart) (v : Nat) : Nat :=
  if v < 18 then label (m (decode v)) else
    if v % 2 = 0 then v+1 else v-1

theorem mate558_code (m : Chart → Chart) (x : Chart) :
    mate558 m (label x) = label (m x) := by
  simp [mate558,show label x < 18 from (number x).isLt]

theorem mate558_props (m : Chart → Chart)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x) :
    Function.Involutive (mate558 m) ∧ (∀ v, mate558 m v ≠ v) ∧
      ∀ v ∈ verts, mate558 m v ∈ verts := by
  have hdr (v : Nat) (hv : v < 18) : ∃ x, label x = v := ⟨decode v,label_decode hv⟩
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases hv : v < 18
    · obtain ⟨x,rfl⟩ := hdr v hv
      rw [mate558_code,mate558_code,hm x]
    · by_cases he : v%2=0
      · have h' : ¬ v+1 < 18 := by omega
        have h'' : (v+1)%2 ≠ 0 := by omega
        have hh : mate558 m v = v+1 := by simp [mate558,hv,he]
        rw [hh, mate558,if_neg h',if_neg h'']
        omega
      · have h' : ¬ v-1 < 18 := by omega
        have h'' : (v-1)%2 = 0 := by omega
        have hh : mate558 m v = v-1 := by simp [mate558,hv,he]
        rw [hh, mate558,if_neg h',if_pos h'']
        omega
  · intro v
    by_cases hv : v < 18
    · obtain ⟨x,rfl⟩ := hdr v hv
      exact fun h => hn x (label_inj ((mate558_code m x).symm.trans h))
    · by_cases he : v%2=0
      · rw [mate558,if_neg hv,if_pos he]; omega
      · rw [mate558,if_neg hv,if_neg he]; omega
  · intro v hv
    obtain ⟨x,rfl⟩ := hdr v (List.mem_range.mp hv)
    rw [mate558_code]
    exact List.mem_range.mpr (number (m x)).isLt


def freeFromFixed (fixed : List (Edge Nat)) : List Nat :=
  verts.filter fun v => !(fixed.any fun p => v == p.1 || v == p.2)

def inFixed558 (v : Nat) (fixed : List (Edge Nat)) : Prop :=
  ∃ a b : Nat, (a,b) ∈ fixed ∧ (v = a ∨ v = b)

private theorem free_iff (fixed : List (Edge Nat)) (v : Nat) :
    v ∈ freeFromFixed fixed ↔ v ∈ verts ∧ ¬ inFixed558 v fixed := by
  simp only [freeFromFixed, List.mem_filter]
  have hA : (fixed.any (fun p => v == p.1 || v == p.2)) = true ↔ inFixed558 v fixed := by
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, inFixed558]
    constructor
    · rintro ⟨⟨a,b⟩,h,e⟩
      exact ⟨a,b,h,e⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨(a,b),h,e⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hA]

theorem suffix_from_fixed558 (fixed : List (Edge Nat)) (mate : Nat → Nat)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (hV : ∀ v ∈ verts, mate v ∈ verts)
    (hF : ∀ a b, (a,b) ∈ fixed → mate a = b)
    (hFV : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hA : ∀ v ∈ verts, ¬ inFixed558 v fixed → allowed v (mate v) = true) :
    ∃ m : List (Edge Nat), Suffix allowed (freeFromFixed fixed) m ∧
      ∀ a b, ((a,b) ∈ fixed ++ m ∨ (b,a) ∈ fixed ++ m) ↔ a ∈ verts ∧ mate a = b := by
  have hFC (v : Nat) (h : inFixed558 v fixed) : inFixed558 (mate v) fixed := by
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
    by_cases hf : inFixed558 a fixed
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
    (hf : ∀ a b, (a,b) ∈ fixed → mate558 m a = b)
    (hv : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hr : ∀ x, ¬ inFixed558 (label x) fixed → allowed (label x) (label (m x)) = true) :
    ∃ s : List (Edge Nat), Suffix allowed (freeFromFixed fixed) s ∧
      ∀ x y : Chart, m x = y ↔ (label x,label y) ∈ fixed ++ s ∨ (label y,label x) ∈ fixed ++ s := by
  obtain ⟨hm',hn',hv'⟩ := mate558_props m hm hn
  have ha (v : Nat) (h : v ∈ verts) (hnv : ¬ inFixed558 v fixed) :
      allowed v (mate558 m v) = true := by
    obtain ⟨x,rfl⟩ : ∃ x, label x = v := ⟨decode v,label_decode (List.mem_range.mp h)⟩
    rw [mate558_code]
    exact hr x hnv
  obtain ⟨s,hs,he⟩ := suffix_from_fixed558 fixed (mate558 m) hm' hn' hv' hf hv ha
  refine ⟨s,hs,?_⟩
  intro x y
  rw [he,mate558_code,label_inj.eq_iff]
  exact ⟨fun h => ⟨List.mem_range.mpr (number x).isLt,h⟩, And.right⟩
end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.FiveFiveEightLinked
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

theorem tagPart_card : (tagPart 0).card = 5 ∧ (tagPart 1).card = 5 ∧ (tagPart 2).card = 8 := by decide +kernel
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

def eightSide (i : Nat) : Bool := decide (i = 2)
theorem cross_eight (m : Chart → Chart) :
    (crossPorts m eightSide).card = pairCount m 2 0 + pairCount m 2 1 := by
  let A := pairPart m 2 0
  let B := pairPart m 2 1
  have hAB : Disjoint A B := pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))
  have hE : crossPorts m eightSide = A ∪ B := by
    ext v
    have ht := tag_cases (m v)
    simp only [crossPorts,eightSide,Finset.mem_filter,Finset.mem_univ,true_and,
      decide_eq_true_eq,decide_eq_false_iff_not, A,B,pairPart,tagPart,Finset.mem_union]
    omega
  rw [hE,Finset.card_union_of_disjoint hAB]
  rfl

private def commonBit (x y : Chart) : Bool :=
  (List.finRange 18).any fun i => decide (ringAdj x (number.symm i) ∧ ringAdj y (number.symm i))
private def chordBit (x y : Chart) : Bool :=
  (List.finRange 8).any fun i => decide
    ((x=S2 i ∧ (y=S2 (i+3) ∨ y=S2 (i+4))) ∨
      (y=S2 i ∧ (x=S2 (i+3) ∨ x=S2 (i+4))))
private theorem chord_bits :
    ∀ x y : Chart, tag x=tag y → x≠y → ¬ ringAdj x y → (commonBit x y || chordBit x y)=true := by
  decide +kernel
theorem chord_options :
    ∀ x y : Chart, tag x=tag y → x≠y → ¬ ringAdj x y →
      (∃ z : Chart, ringAdj x z ∧ ringAdj y z) ∨
      ∃ i : Fin 8, (x=S2 i ∧ (y=S2 (i+3) ∨ y=S2 (i+4))) ∨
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
  ∀ x, tag x=tag (m x) → ∃ i : Fin 8,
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
    (hr : 4 ≤ (crossPorts m eightSide).card) :
    ∃ a : Fin 3, pairCount m 2 2 = 2*a.val ∧ pairCount m 0 1 = 1+a.val ∧
       pairCount m 0 2 = 4-a.val ∧ pairCount m 1 2 = 4-a.val := by
  have a := pairCount_row m 0
  have b := pairCount_row m 1
  have c := pairCount_row m 2
  rw [tagPart_card.1] at a
  rw [tagPart_card.2.1,pairCount_symm m hm 1 0] at b
  rw [tagPart_card.2.2,pairCount_symm m hm 2 0,pairCount_symm m hm 2 1] at c
  rw [cross_eight,pairCount_symm m hm 2 0,pairCount_symm m hm 2 1] at hr
  have hx : pairCount m 2 2 / 2 < 3 := by omega
  refine ⟨⟨pairCount m 2 2 / 2,hx⟩, ?_⟩
  dsimp
  omega
end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.FiveFiveEight.Root00
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,11),(3,12)],[4,6,7,8,9,13,14,15,16,17],[(72398,false,99524194617873),(37068526,false,301972209083537),(37068528,false,301973014389905),(9717292604720,true,15391),(18979087120,false,1287141875552401),(18979347727,false,1273926593581444),(9717426037551,true,15391),(37069039,false,288765785482628),(37069041,false,288769006708100),(72401,false,116858615515410),(72909,false,99524194617873),(72911,false,99510652258833),(19113564943,false,1273926593581444),(19113564945,false,1284402614407321),(37331183,false,321751109149988),(37331185,false,321754330375460),(72913,false,116858615515410),(73421,false,111330151647522),(73422,false,99510652258833),(73424,false,99525201250833),(73425,false,116858615515410),(73933,false,111330151647522),(37854445,false,321749297210660),(37854447,false,321749498537252),(19381478157,false,1287141875552401),(19381478159,false,1272588148183432),(73935,false,99525201250833),(73937,false,99514678790673),(74445,false,72881606510994),(38116589,false,321749297210660),(38116591,false,321749498537252),(9992036031279,true,138271),(19515695375,false,1306913527861540),(19515955982,false,1303626886975585),(9992169464110,true,138271),(38117102,false,318464870917217),(38117104,false,318465676223585),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root00
end

section
namespace H1Prefix.FiveFiveEight.Root01
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,11),(3,13)],[4,6,7,8,9,12,14,15,16,17],[(71886,false,94026640673313),(36806382,false,288778069550468),(36806384,false,288778874856836),(9648573127984,true,15391),(18844869392,false,1273947736019332),(18845129999,false,1311035082707224),(9648706560815,true,15391),(36806895,false,325874274608408),(36806897,false,325877495833880),(71889,false,96792533551641),(72908,false,94026640673313),(72911,false,99510652258833),(19113564431,false,1267054651150744),(19113564433,false,1284402614407321),(37331183,false,325874274608408),(37331185,false,325877495833880),(72913,false,116858615515410),(73420,false,111330151647522),(73422,false,99510652258833),(73424,false,99525201250833),(73425,false,116858615515410),(73932,false,111330151647522),(73934,false,109969557178662),(73935,false,99525201250833),(73937,false,99514678790673),(74444,false,96792533551641),(74446,false,109969557178662),(19515955470,false,1303626886975585),(19515955472,false,1273947736019332),(38117102,false,326711201834057),(38117104,false,326712007140425),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root01
end

section
namespace H1Prefix.FiveFiveEight.Root02
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,11),(3,14)],[4,6,7,8,9,12,13,15,16,17],[(71885,false,99510400600593),(71887,false,111330403305762),(18845129487,false,1267054651150744),(18845129489,false,1272582863360392),(36806895,false,325874274608408),(36806897,false,325877495833880),(71889,false,96792533551641),(72396,false,99510400600593),(72399,false,111330403305762),(18979346703,false,1306911866917156),(18979346705,false,1272582863360392),(37069039,false,288765835814276),(37069041,false,288769057039748),(72401,false,116858615515410),(73420,false,72036877879905),(73421,false,109969557178662),(73424,false,99525201250833),(73425,false,116858615515410),(37853421,false,325872362005784),(37853423,false,321749448205604),(19380953869,false,1273948641988996),(19380953871,false,1287142177542289),(73933,false,109969557178662),(73935,false,99525201250833),(73937,false,99514678790673),(74444,false,96792533551641),(74445,false,72881707174290),(74447,false,72881908500882),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root02
end

section
namespace H1Prefix.FiveFiveEight.Root03
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,11),(3,15)],[4,6,7,8,9,12,13,14,16,17],[(71885,false,99510400600593),(71886,false,72036827548257),(71888,false,94027647306273),(71889,false,96792533551641),(72396,false,99510400600593),(72398,false,99524194617873),(72400,false,109970563811622),(72401,false,116858615515410),(72908,false,72036877879905),(72909,false,99524194617873),(72912,false,109970563811622),(72913,false,116858615515410),(73932,false,94027647306273),(37853932,false,288765785482628),(37853934,false,288765835814276),(19381216012,false,1272588148183432),(19381216014,false,1289890904182921),(73934,false,111330403305762),(73937,false,99514678790673),(74444,false,96792533551641),(38116076,false,326710748849225),(38116078,false,326710799180873),(19515433228,false,1306913527861540),(19515433230,false,1287126017937553),(74446,false,111330403305762),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root03
end

section
namespace H1Prefix.FiveFiveEight.Root04
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,11),(3,16)],[4,6,7,8,9,12,13,14,15,17],[(71885,false,99510400600593),(36805869,false,325872462669080),(36805871,false,325872663995672),(18844607245,false,1273947736019332),(18844607247,false,1284407899230361),(71887,false,94027647306273),(71889,false,96792533551641),(72396,false,99510400600593),(72398,false,99524194617873),(72399,false,109970563811622),(72401,false,116858615515410),(37329133,false,325872362005784),(19112517389,false,1273941394231684),(19112517393,false,1267059986305432),(37329137,false,321753474737444),(72909,false,99524194617873),(72911,false,99510652258833),(72913,false,116858615515410),(73420,false,94027647306273),(37591788,false,301959925015697),(37591790,false,301959975347345),(19246998284,false,1303635393024097),(19246998286,false,1289890904182921),(73422,false,99510652258833),(73425,false,116858615515410),(74444,false,72044930943585),(38116076,false,301963146241169),(38116078,false,301963196572817),(9991901550894,true,199711),(19515432718,false,1287126017937553),(19515693325,false,1273947736019332),(9992034983725,true,199711),(38116589,false,288785417971076),(38116591,false,288785619297668),(74447,false,72883519113618)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root04
end

section
namespace H1Prefix.FiveFiveEight.Root05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,11),(3,17)],[4,6,7,8,9,12,13,14,15,16],[(71885,false,99510400600593),(36805869,false,325872462669080),(36805871,false,325872663995672),(9648438647599,true,138271),(18844606735,false,1311036693319960),(18844867342,false,1272582863360392),(9648572080430,true,138271),(36806382,false,287420847302024),(36806384,false,287421652608392),(71888,false,72044075305569),(72396,false,99510400600593),(72398,false,99524194617873),(18979084558,false,1272582863360392),(18979084560,false,1306915893448996),(37068526,false,326711201834057),(37068528,false,326712007140425),(72400,false,111334429837602),(72908,false,111361061570850),(72909,false,99524194617873),(72911,false,99510652258833),(72912,false,111334429837602),(73420,false,111361061570850),(37591788,false,326710748849225),(37591790,false,326710799180873),(19246997772,false,1306916749087012),(19246997774,false,1273931878404484),(73422,false,99510652258833),(73424,false,99525201250833),(73932,false,72044930943585),(37853932,false,288769006708100),(37853934,false,288769057039748),(9923182074158,true,199711),(19381214990,false,1273931878404484),(19381475597,false,1311034780717336),(9923315506989,true,199711),(37854445,false,325872462669080),(37854447,false,325872663995672),(73935,false,99525201250833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root05
end

section
namespace H1Prefix.FiveFiveEight.Root06
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,12),(3,11)],[4,6,7,8,9,13,14,15,16,17],[(72398,false,99524194617873),(37068526,false,321763405800740),(37068528,false,321764211107108),(9717292604720,true,15391),(18979087120,false,1306933072269604),(18979347727,false,1272552205095304),(9717426037551,true,15391),(37069039,false,287391396996488),(37069041,false,287394618221960),(72401,false,80299884300873),(72909,false,99524194617873),(72911,false,99510652258833),(19113564943,false,1272552205095304),(19113564945,false,1311065715806488),(37331183,false,318452574266465),(37331185,false,318455795491937),(72913,false,116858615515410),(73421,false,111330151647522),(73422,false,99510652258833),(73424,false,99525201250833),(73425,false,116858615515410),(73933,false,111330151647522),(37854445,false,318450762327137),(37854447,false,318450963653729),(19381478157,false,1311069138358552),(19381478159,false,1272588148183432),(73935,false,99525201250833),(73937,false,99514678790673),(74445,false,80303306852937),(38116589,false,287423917532552),(38116591,false,287424118859144),(9992036031279,true,138271),(19515695375,false,1272588148183432),(19515955982,false,1306925421859108),(9992169464110,true,138271),(38117102,false,321763405800740),(38117104,false,321764211107108),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root06
end

section
namespace H1Prefix.FiveFiveEight.Root07
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,12),(3,13)],[4,6,7,8,9,11,14,15,16,17],[(71374,false,94026640673313),(36544238,false,321763418383652),(36544240,false,321764223690020),(9579853651248,true,15391),(18710651664,false,1306933084852516),(18710912271,false,1267054651150744),(9579987084079,true,15391),(36544751,false,281893843051928),(36544753,false,281897064277400),(71377,false,80299859135049),(72907,false,94026640673313),(72911,false,99510652258833),(19113563919,false,1267054651150744),(19113563921,false,1311890321215561),(37331183,false,301959975347345),(37331185,false,301963196572817),(72913,false,116858615515410),(73419,false,116827693009170),(73422,false,99510652258833),(73424,false,99525201250833),(73425,false,116858615515410),(73931,false,116827693009170),(19381475087,false,1267056261763480),(19381475089,false,1267059482988952),(37854447,false,318450988819553),(37854449,false,301962391266449),(73935,false,99525201250833),(73937,false,99514678790673),(74443,false,116827693009170),(38116587,false,287423917532552),(38116591,false,281926590080408),(38116592,false,288785417971076),(19515954958,false,1289900155768969),(19515954960,false,1152324988082713),(38117102,false,321763418383652),(38117104,false,321764223690020),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root07
end

section
namespace H1Prefix.FiveFiveEight.Root08
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,12),(3,14)],[4,6,7,8,9,11,13,15,16,17],[(71373,false,94026640673313),(71375,false,72022920284769),(18710911759,false,1267054651150744),(18710911761,false,1311065715806488),(18710912781,false,1306925837095204),(18710912785,false,1479402098821729),(18710913805,false,1311069138358552),(18710913807,false,1479402098821729),(71377,false,80299859135049),(72395,false,94026640673313),(72399,false,94013110897185),(18979346191,false,1306911866917156),(18979346193,false,1311890321215561),(37069039,false,288765835814276),(37069041,false,288769057039748),(72401,false,80299884300873),(73419,false,72036877879905),(73421,false,94013110897185),(73424,false,99525201250833),(73425,false,116858615515410),(73931,false,116827693009170),(37853931,false,321763003147556),(37853935,false,288765835814276),(37853937,false,288769057039748),(73935,false,99525201250833),(73937,false,99514678790673),(74443,false,116827693009170),(74445,false,80303306852937),(74447,false,72881908500882),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root08
end

section
namespace H1Prefix.FiveFiveEight.Root09
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,12),(3,15)],[4,6,7,8,9,11,13,14,16,17],[(18710125840,false,1501402597984801),(18710125841,false,1487674809813577),(36543216,false,321764022363428),(36543217,false,325903297094936),(18710387472,false,1306926441074980),(18710387473,false,1311065715806488),(18710389005,false,1267056463090072),(18710389009,false,1127559451679329),(18710389517,false,1311069138358552),(18710389520,false,1149565789313569),(71376,false,94027647306273),(71377,false,80299859135049),(72395,false,80282705480265),(72398,false,99524194617873),(37069035,false,287391396996488),(37069038,false,288765835814276),(18979349259,false,1311069125775640),(18979349262,false,1289903804813449),(72401,false,80299884300873),(72907,false,72036877879905),(72909,false,99524194617873),(19113563917,false,1311034780717336),(19113563921,false,1311890321215561),(37331181,false,318452800758881),(37331185,false,301963599226001),(72913,false,116858615515410),(73931,false,94027647306273),(73933,false,72024757389921),(37854443,false,318464921248865),(37854445,false,301973115053201),(19381478155,false,1272588148183432),(19381478157,false,1311069138358552),(73937,false,99514678790673),(74443,false,116827693009170),(74445,false,80303306852937),(74446,false,77005023627654),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root09
end

section
namespace H1Prefix.FiveFiveEight.Root10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,12),(3,16)],[4,6,7,8,9,11,13,14,15,17],[(18710125839,false,1501402597984801),(18710125841,false,1479402702801505),(36543215,false,321764022363428),(36543217,false,325903297094936),(18710387471,false,1306926441074980),(18710387473,false,1311065715806488),(18710388493,false,1306926642401572),(18710388497,false,1127559451679329),(18710389517,false,1306933084852516),(18710389519,false,1149565789313569),(71375,false,94027647306273),(71377,false,72027752122977),(72395,false,80282705480265),(72398,false,99524194617873),(72399,false,72024556063329),(72401,false,94017137429025),(72907,false,116827693009170),(72909,false,99524194617873),(72911,false,99510652258833),(72913,false,116858615515410),(73419,false,94027647306273),(73421,false,72024757389921),(73422,false,99510652258833),(73425,false,116858615515410),(74443,false,72044930943585),(74445,false,94017137429025),(19515692813,false,1311034780717336),(19515692815,false,1303614992978017),(38116589,false,288785417971076),(38116591,false,288785619297668),(74447,false,72883519113618)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root10
end

section
namespace H1Prefix.FiveFiveEight.Root11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,12),(3,17)],[4,6,7,8,9,11,13,14,15,16],[(9579584429872,true,138271),(9579584430383,true,138271),(9579584691504,true,138271),(9579584692526,true,138271),(9579584953647,true,138271),(9579584954158,true,138271),(9579718385456,true,138271),(9579718385967,true,138271),(9579718908720,true,138271),(9579718910253,true,138271),(9579719170863,true,138271),(9579719171885,true,138271),(9579852602672,true,138271),(9579852603694,true,138271),(9579852864304,true,138271),(9579852865837,true,138271),(9579853388590,true,138271),(9579853389101,true,138271),(9579986820399,true,138271),(9579986820910,true,138271),(9579987082031,true,138271),(9579987083053,true,138271),(9579987344174,true,138271),(9579987344685,true,138271),(72395,false,80282705480265),(72398,false,99524194617873),(18979084046,false,1289900155768969),(18979084048,false,1306915893448996),(37068526,false,304738164876425),(37068528,false,304738970182793),(72400,false,94017137429025),(72907,false,116827693009170),(72909,false,99524194617873),(72911,false,99510652258833),(37331179,false,318472974312545),(37331181,false,301980362810513),(19113565963,false,1272583316345224),(19113565965,false,1289900583587977),(73419,false,116827693009170),(37591787,false,326710748849225),(19246996747,false,1272583316345224),(19246996752,false,1287142177542289),(37591792,false,304738768856201),(73422,false,99510652258833),(73424,false,99525201250833),(73931,false,72044930943585),(73933,false,94017137429025),(19381475085,false,1311034780717336),(19381475087,false,1289901162401929),(37854445,false,301979557504145),(37854447,false,301979758830737),(73935,false,99525201250833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root11
end

section
namespace H1Prefix.FiveFiveEight.Root12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,13),(3,11)],[4,6,7,8,9,12,14,15,16,17],[(71886,false,94026640673313),(36806382,false,288778056967556),(36806384,false,288778862273924),(9648573127984,true,15391),(18844869392,false,1273947723436420),(18845129999,false,1267054651150744),(9648706560815,true,15391),(36806895,false,281893843051928),(36806897,false,281897064277400),(71889,false,96792558717465),(72908,false,94026640673313),(72911,false,99510652258833),(19113564431,false,1267054651150744),(19113564433,false,1311065715806488),(19113565964,false,1273940526010756),(19113565969,false,1506889830795793),(19113566988,false,1272586336244104),(19113566991,false,1506889830795793),(72913,false,96792609049113),(73420,false,111330151647522),(73422,false,99510652258833),(73424,false,99525201250833),(73425,false,116858615515410),(73932,false,111330151647522),(73934,false,109969569761574),(73935,false,99525201250833),(73937,false,99514678790673),(74444,false,80303306852937),(74446,false,96792609049113),(19515955470,false,1306925421859108),(19515955472,false,1273947723436420),(19515956492,false,1272586336244104),(19515956496,false,1506889830795793),(19515957516,false,1273948579074436),(19515957518,false,1506889830795793),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root12
end

section
namespace H1Prefix.FiveFiveEight.Root13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,13),(3,12)],[4,6,7,8,9,11,14,15,16,17],[(71374,false,94026640673313),(36544238,false,301972196500625),(36544240,false,301973001806993),(9579853651248,true,15391),(18710651664,false,1287141862969489),(18710912271,false,1273926568415620),(9579987084079,true,15391),(36544751,false,288765760316804),(36544753,false,288768981542276),(71377,false,116858615515410),(72907,false,94026640673313),(72911,false,99510652258833),(19113563919,false,1273926568415620),(19113563921,false,1289900155768969),(37331183,false,321751134315812),(37331185,false,321754355541284),(72913,false,96792609049113),(73419,false,116827693009170),(73422,false,99510652258833),(73424,false,99525201250833),(73425,false,116858615515410),(73931,false,116827693009170),(37854443,false,325872475251992),(37854447,false,321749523703076),(19381478155,false,1273948579074436),(19381478159,false,1267090619404696),(73935,false,99525201250833),(73937,false,99514678790673),(74443,false,116827693009170),(74446,false,96792609049113),(19515954958,false,1311873205309513),(19515954960,false,1287124684148881),(38117102,false,318464883500129),(38117104,false,318465688806497),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root13
end

section
namespace H1Prefix.FiveFiveEight.Root14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,13),(3,14)],[4,6,7,8,9,11,12,15,16,17],[(71372,false,99524131703313),(71375,false,72847550859666),(18710911247,false,1273926518083972),(18710911249,false,1311065715806488),(36544751,false,321751184647460),(36544753,false,321754405872932),(71377,false,116858615515410),(71883,false,99524131703313),(71887,false,94013110897185),(18845128463,false,1273926518083972),(18845128465,false,1289900155768969),(36806895,false,321751184647460),(36806897,false,321754405872932),(71889,false,96792558717465),(73419,false,116827693009170),(73420,false,94013110897185),(73424,false,99525201250833),(73425,false,116858615515410),(73931,false,116827693009170),(37853419,false,321763003147556),(19380952843,false,1267056576336280),(19380952849,false,1273931878404484),(37853425,false,325903297094936),(73935,false,99525201250833),(73937,false,99514678790673),(74443,false,116827693009170),(74444,false,80303306852937),(74447,false,72881908500882),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root14
end

section
namespace H1Prefix.FiveFiveEight.Root15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,13),(3,15)],[4,6,7,8,9,11,12,14,16,17],[(71372,false,99524131703313),(71374,false,80282743229001),(71376,false,76985214978438),(71377,false,116858615515410),(71883,false,99524131703313),(71886,false,94013110897185),(71888,false,72037645437537),(71889,false,96792558717465),(72907,false,96775430228505),(72908,false,94013110897185),(72912,false,94027710220833),(72913,false,96792609049113),(73931,false,116827693009170),(73932,false,72024757389921),(73934,false,94027710220833),(73937,false,99514678790673),(74443,false,116827693009170),(74444,false,80303306852937),(74446,false,96792609049113),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root15
end

section
namespace H1Prefix.FiveFiveEight.Root16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,13),(3,16)],[4,6,7,8,9,11,12,14,15,17],[(71372,false,99524131703313),(71374,false,80282743229001),(71375,false,72849161472402),(71377,false,116858615515410),(71883,false,99524131703313),(36805867,false,325872475251992),(18844606219,false,1273941280985476),(18844606225,false,1272584083902856),(36805873,false,321753600566564),(36806379,false,288778862273924),(18844867851,false,1311034893963544),(18844867857,false,1306916019278116),(36806385,false,287421665191304),(71889,false,94017137429025),(72907,false,96775430228505),(19112515343,false,1289884046495881),(19112515345,false,1272556269375880),(37329135,false,321764022363428),(37329137,false,325903297094936),(72911,false,99510652258833),(72913,false,96792609049113),(73419,false,116827693009170),(73420,false,72024757389921),(73422,false,99510652258833),(73425,false,116858615515410),(74443,false,116827693009170),(74444,false,94017137429025),(74446,false,72044993858145),(74447,false,72883519113618)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root16
end

section
namespace H1Prefix.FiveFiveEight.Root17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,13),(3,17)],[4,6,7,8,9,11,12,14,15,16],[(71372,false,99524131703313),(71374,false,80282743229001),(18710649102,false,1155055780928017),(18710649104,false,1273930544615812),(18710650124,false,1155055831259665),(18710650128,false,1306916019278116),(18710651148,false,1273931400253828),(18710651150,false,1306916824584484),(36544748,false,288768981542276),(36544750,false,321754405872932),(18710912780,false,1506900089014801),(18710912782,false,1487658700540489),(71883,false,99524131703313),(71886,false,111361124485410),(18844866318,false,1311873205309513),(18844866320,false,1273930544615812),(36806382,false,287420859884936),(36806384,false,287421665191304),(71888,false,94017137429025),(72907,false,96775430228505),(72908,false,109986698250534),(72911,false,99510652258833),(72912,false,72044188551777),(73419,false,116827693009170),(73420,false,109986698250534),(73422,false,99510652258833),(73424,false,99525201250833),(73931,false,116827693009170),(73932,false,94017137429025),(73934,false,72044993858145),(73935,false,99525201250833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root17
end

section
namespace H1Prefix.FiveFiveEight.Root18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,14),(3,11)],[4,6,7,8,9,12,13,15,16,17],[(71885,false,99510400600593),(71887,false,72022869953121),(18845129487,false,1267054651150744),(18845129489,false,1272582863360392),(36806895,false,301959899849873),(36806897,false,301963121075345),(71889,false,116858615515410),(72396,false,99510400600593),(72399,false,111330403305762),(18979346703,false,1267054651150744),(18979346705,false,1272582863360392),(37069039,false,287391447328136),(37069041,false,287394668553608),(72401,false,80299934632521),(19246734096,false,1289884059078793),(19246734097,false,1311890396713033),(37591280,false,288778862273924),(37591281,false,287420847302024),(19246995728,false,1273941280985476),(19246995729,false,1272583266013576),(37591792,false,304721640367241),(37591793,false,326727978001481),(73424,false,99525201250833),(73425,false,80300337285705),(19380951823,false,1272553866039688),(19380951825,false,1272557087265160),(37853423,false,318450913322081),(37853425,false,301962265437329),(19381213455,false,1303613332033633),(19381213457,false,1287124684148881),(37853935,false,287391447328136),(37853937,false,287394668553608),(73935,false,99525201250833),(73937,false,99514678790673),(19515169551,false,1487678458858057),(19515169552,false,1506889579137553),(38115567,false,287424068527496),(38115568,false,288785304724868),(19515431183,false,1272586487239048),(19515431184,false,1273947723436420),(19515432716,false,1306925874843940),(19515432720,false,1152325113911833),(19515433228,false,1273948579074436),(19515433231,false,1135836466027081),(74447,false,80303558511177),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root18
end

section
namespace H1Prefix.FiveFiveEight.Root19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,14),(3,12)],[4,6,7,8,9,11,13,15,16,17],[(71373,false,94026640673313),(71375,false,72022869953121),(18710911759,false,1306911942414628),(18710911761,false,1311890396713033),(36544751,false,288765760316804),(36544753,false,288768981542276),(71377,false,116858615515410),(72395,false,94026640673313),(72399,false,94013110897185),(18979346191,false,1306911917248804),(18979346193,false,1289900155768969),(37069039,false,288765785482628),(37069041,false,288769006708100),(72401,false,80299934632521),(73419,false,72036827548257),(73421,false,94013110897185),(73424,false,99525201250833),(73425,false,80300337285705),(73931,false,116827693009170),(37853931,false,325872475251992),(37853935,false,288765785482628),(37853937,false,288769006708100),(73935,false,99525201250833),(73937,false,99514678790673),(74443,false,116827693009170),(74445,false,72881606510994),(74447,false,80303558511177),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root19
end

section
namespace H1Prefix.FiveFiveEight.Root20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,14),(3,13)],[4,6,7,8,9,11,12,15,16,17],[(71372,false,99524131703313),(36544236,false,304720986055817),(36544240,false,321764324353316),(36544241,false,325903800411416),(18710911247,false,1272552142180744),(18710911249,false,1127558998694497),(36544751,false,287391434745224),(36544753,false,287394655970696),(71377,false,116858615515410),(71883,false,99524131703313),(71887,false,94013110897185),(18845128463,false,1272552142180744),(18845128465,false,1289900155768969),(36806895,false,301959925015697),(36806897,false,301963146241169),(71889,false,116858615515410),(73419,false,80283158465097),(73420,false,94013110897185),(73424,false,99525201250833),(73425,false,80300337285705),(73931,false,116827693009170),(37853419,false,318464468264033),(37853423,false,301972813063313),(19380953867,false,1284393211826329),(19380953871,false,1272588211097992),(73935,false,99525201250833),(73937,false,99514678790673),(74443,false,116827693009170),(74444,false,77004771969414),(74447,false,80303558511177),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root20
end

section
namespace H1Prefix.FiveFiveEight.Root21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,14),(3,15)],[4,6,7,8,9,11,12,13,16,17],[(71372,false,99524131703313),(71373,false,80282743229001),(71376,false,76985214978438),(71377,false,116858615515410),(71883,false,99524131703313),(71885,false,99510400600593),(18845128461,false,1272552142180744),(18845128465,false,1284403067392153),(36806893,false,301960126342289),(36806897,false,318456273642593),(71889,false,116858615515410),(72395,false,80282755811913),(72396,false,99510400600593),(72400,false,94027710220833),(72401,false,80299934632521),(73931,false,116827693009170),(37853419,false,301973001806993),(37853421,false,301973014389905),(19380953867,false,1289890904182921),(19380953869,false,1272588211097992),(73933,false,94027710220833),(73937,false,99514678790673),(74443,false,116827693009170),(38115563,false,287424068527496),(38115565,false,287424081110408),(19515171083,false,1127576580168289),(19515171085,false,1272588211097992),(38116075,false,325872475251992),(38116076,false,321749523703076),(38116080,false,304738819187849),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root21
end

section
namespace H1Prefix.FiveFiveEight.Root22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,14),(3,16)],[4,6,7,8,9,11,12,13,15,17],[(71372,false,99524131703313),(71373,false,80282743229001),(71375,false,72849161472402),(71377,false,116858615515410),(71883,false,99524131703313),(71885,false,99510400600593),(36806379,false,288778862273924),(36806381,false,288778874856836),(36806385,false,325903800411416),(71889,false,116858615515410),(72395,false,80282755811913),(72396,false,99510400600593),(72399,false,94027710220833),(72401,false,72027827620449),(73419,false,80283158465097),(37591275,false,288778862273924),(37591277,false,288778874856836),(19246736139,false,1289890904182921),(19246736141,false,1306933185515812),(73421,false,94027710220833),(73425,false,94017389087265),(74443,false,116827693009170),(38115563,false,288785304724868),(38115565,false,288785317307780),(19515170571,false,1311873620545609),(19515170573,false,1306926743064868),(74445,false,72044993858145),(74447,false,94017389087265)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root22
end

section
namespace H1Prefix.FiveFiveEight.Root23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,14),(3,17)],[4,6,7,8,9,11,12,13,15,16],[(71372,false,99524131703313),(71373,false,80282743229001),(18710649101,false,1135814342122057),(18710649104,false,1273930544615812),(18710649612,false,1152307079453209),(18710649616,false,1306916019278116),(18710651148,false,1273931400253828),(18710651149,false,1272557074682248),(36544748,false,288768981542276),(36544749,false,287394655970696),(18710912780,false,1506900089014801),(18710912781,false,1487658700540489),(71883,false,99524131703313),(71885,false,99510400600593),(36806379,false,287420847302024),(36806381,false,287420859884936),(18844868875,false,1287142718607505),(18844868877,false,1303635455938657),(36806891,false,301980299895953),(36806893,false,318473037227105),(18845130507,false,1272583266013576),(18845130509,false,1272583278596488),(72395,false,80282755811913),(72396,false,99510400600593),(37068523,false,326711201834057),(37068524,false,304738164876425),(18979086603,false,1272557087265160),(18979086604,false,1273931425419652),(37069035,false,287394668553608),(37069036,false,288769006708100),(18979348235,false,1311873620545609),(18979348236,false,1289900583587977),(73419,false,80283158465097),(37591275,false,287420847302024),(37591277,false,287420859884936),(19246735627,false,1272557489918344),(19246735629,false,1267090921394584),(73421,false,111361124485410),(73424,false,99525201250833),(73931,false,116827693009170),(37853419,false,301979444257937),(37853421,false,301979456840849),(19380952843,false,1272557489918344),(19380952845,false,1267090921394584),(73933,false,72044993858145),(73935,false,99525201250833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root23
end

section
namespace H1Prefix.FiveFiveEight.Root24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,15),(3,11)],[4,6,7,8,9,12,13,14,16,17],[(71885,false,99510400600593),(71886,false,72022869953121),(71888,false,94027647306273),(71889,false,116858615515410),(72396,false,99510400600593),(72398,false,99524194617873),(72400,false,109970777721126),(72401,false,116858615515410),(72908,false,72022920284769),(72909,false,99524194617873),(72912,false,109970777721126),(72913,false,96793011702297),(73932,false,94027647306273),(37853932,false,287391396996488),(37853934,false,287391447328136),(19381216012,false,1273948579074436),(19381216014,false,1311894020591689),(73934,false,111330403305762),(73937,false,99514678790673),(19515169550,false,1487678458858057),(19515169552,false,1506889579137553),(38115566,false,321763405800740),(38115568,false,288785304724868),(19515431182,false,1306925824512292),(19515431184,false,1273947723436420),(19515432204,false,1306925874843940),(19515432208,false,1155045975693841),(19515433228,false,1273948579074436),(19515433230,false,1155046781000209),(74446,false,80303558511177),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root24
end

section
namespace H1Prefix.FiveFiveEight.Root25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,15),(3,12)],[4,6,7,8,9,11,13,14,16,17],[(71373,false,72847248869778),(71374,false,72022869953121),(71376,false,94027647306273),(71377,false,116858615515410),(72395,false,116827693009170),(72398,false,99524194617873),(72400,false,72037444110945),(72401,false,116858615515410),(72907,false,96775832881689),(72909,false,99524194617873),(37331179,false,325874488517912),(37331181,false,321751335642404),(19113566987,false,1272586537570696),(19113566989,false,1289903804813449),(72913,false,96793011702297),(73931,false,94027647306273),(37853931,false,287391396996488),(19381214475,false,1306925874843940),(19381214481,false,1311066219122968),(37853937,false,288769006708100),(37854443,false,321763456132388),(19381476107,false,1272553815708040),(19381476113,false,1273931425419652),(37854449,false,325903800411416),(73937,false,99514678790673),(74443,false,116827693009170),(74445,false,72881606510994),(74446,false,80303558511177),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root25
end

section
namespace H1Prefix.FiveFiveEight.Root26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,15),(3,13)],[4,6,7,8,9,11,12,14,16,17],[(71372,false,99524131703313),(71374,false,96775832881689),(71376,false,80283749861961),(71377,false,116858615515410),(71883,false,99524131703313),(71886,false,94013110897185),(71888,false,72037444110945),(71889,false,116858615515410),(72907,false,96775832881689),(72908,false,94013110897185),(72912,false,94027710220833),(72913,false,96793011702297),(73931,false,96776638188057),(73932,false,72024556063329),(73934,false,94027710220833),(73937,false,99514678790673),(74443,false,116827693009170),(74444,false,77004771969414),(74446,false,80303558511177),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root26
end

section
namespace H1Prefix.FiveFiveEight.Root27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,15),(3,14)],[4,6,7,8,9,11,12,13,16,17],[(71372,false,99524131703313),(71373,false,72847349533074),(71376,false,80283749861961),(71377,false,116858615515410),(71883,false,99524131703313),(71885,false,99510400600593),(36806891,false,325874488517912),(18845129483,false,1273940073025924),(18845129489,false,1267085787566488),(36806897,false,321754808526116),(71889,false,116858615515410),(72395,false,116827693009170),(72396,false,99510400600593),(72400,false,94027710220833),(72401,false,116858615515410),(73931,false,96776638188057),(37853419,false,321763405800740),(37853421,false,321763418383652),(19380953867,false,1289890904182921),(19380953869,false,1273948641988996),(73933,false,94027710220833),(73937,false,99514678790673),(74443,false,116827693009170),(38115563,false,321763405800740),(38115565,false,321763418383652),(19515171083,false,1311036907229464),(19515171085,false,1273948641988996),(74445,false,72881707174290),(74448,false,99514678790673)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root27
end

section
namespace H1Prefix.FiveFiveEight.Root28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,15),(3,16)],[4,6,7,8,9,11,12,13,14,17],[(71372,false,99524131703313),(36543212,false,318452599432289),(36543214,false,318452649763937),(18710127372,false,1287142718607505),(18710127374,false,1311894020591689),(71374,false,96775832881689),(71377,false,116858615515410),(71883,false,99524131703313),(71885,false,99510400600593),(18844604173,false,1267056463090072),(18844604177,false,1273930544615812),(36805869,false,321764324353316),(36805873,false,325903800411416),(71889,false,116858615515410),(72395,false,116827693009170),(72396,false,99510400600593),(72398,false,99524194617873),(72401,false,116858615515410),(72907,false,96775832881689),(37329131,false,321764211107108),(37329133,false,321764223690020),(19112518411,false,1289890904182921),(19112518413,false,1273947836682628),(72909,false,99524194617873),(72913,false,94017389087265),(74443,false,116827693009170),(38115563,false,288785304724868),(38115565,false,288785317307780),(9991767070509,true,230431),(19515170061,false,1273947836682628),(19515430668,false,1287125539786897),(9991900503340,true,230431),(38116076,false,301963146241169),(38116078,false,301963196572817),(74446,false,94017389087265)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root28
end

section
namespace H1Prefix.FiveFiveEight.Root29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,15),(3,17)],[4,6,7,8,9,11,12,13,14,16],[(71372,false,99524131703313),(18710124814,false,1506899082381841),(18710124816,false,1273930544615812),(18710125836,false,1506899082381841),(18710125840,false,1272556470702472),(18710126860,false,1273931400253828),(18710126862,false,1306917227237668),(71374,false,96775832881689),(71376,false,80283749861961),(71883,false,99524131703313),(71885,false,99510400600593),(71886,false,109987151235366),(71888,false,111362131118370),(72395,false,116827693009170),(72396,false,99510400600593),(72398,false,99524194617873),(72400,false,111362131118370),(72907,false,96775832881689),(19112515341,false,1506899082381841),(19112515344,false,1272556470702472),(19112516363,false,1506899082381841),(19112516368,false,1273930670444932),(19112517899,false,1311036907229464),(19112517901,false,1267090921394584),(72909,false,99524194617873),(72912,false,94017389087265),(73931,false,96776638188057),(37853419,false,281928389436824),(37853421,false,281928402019736),(9923047593773,true,230431),(19380952333,false,1267090921394584),(19381212940,false,1273931400253828),(9923181026604,true,230431),(37853932,false,288769006708100),(37853934,false,288769057039748),(73934,false,94017389087265)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root29
end

section
namespace H1Prefix.FiveFiveEight.Root30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,16),(3,11)],[4,6,7,8,9,12,13,14,15,17],[(71885,false,99510400600593),(36805869,false,301958087910545),(36805871,false,301958289237137),(18844607245,false,1289890652524681),(18844607247,false,1311071050961176),(71887,false,94027647306273),(71889,false,72026896484961),(72396,false,99510400600593),(72398,false,99524194617873),(37068524,false,304721791362185),(18979085580,false,1287120506622097),(18979085585,false,1272556281958792),(37068529,false,326729185961033),(72401,false,116858615515410),(19112516367,false,1289884059078793),(19112516369,false,1272556281958792),(37329135,false,301958238905489),(37329137,false,318454939853921),(72909,false,99524194617873),(72911,false,99510652258833),(72913,false,116858615515410),(73420,false,94027647306273),(37591788,false,304721590035593),(37591790,false,304721640367241),(19246998284,false,1306933927907620),(19246998286,false,1289890904182921),(73422,false,99510652258833),(73425,false,80301142592073),(9991766809903,true,199711),(9991766810414,true,199711),(9991767071535,true,199711),(9991767072557,true,199711),(9991767333678,true,199711),(9991767334189,true,199711),(9991900765487,true,199711),(9991900765998,true,199711),(9991901288751,true,199711),(9991901290284,true,199711),(9991901550894,true,199711),(9991901551916,true,199711),(9992034982703,true,199711),(9992034983725,true,199711),(9992035244335,true,199711),(9992035245868,true,199711),(9992035768621,true,199711),(9992035769132,true,199711),(9992169200430,true,199711),(9992169200941,true,199711),(9992169462062,true,199711),(9992169463084,true,199711),(9992169724205,true,199711),(9992169724716,true,199711)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root30
end

section
namespace H1Prefix.FiveFiveEight.Root31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,16),(3,12)],[4,6,7,8,9,11,13,14,15,17],[(71373,false,72847248869778),(36543725,false,288763948377476),(36543727,false,288764149704068),(18710389517,false,1303634549968993),(18710389519,false,1311071050961176),(71375,false,94027647306273),(71377,false,72026896484961),(72395,false,116827693009170),(72398,false,99524194617873),(72399,false,72037444110945),(72401,false,94017137429025),(72907,false,116827693009170),(72909,false,99524194617873),(72911,false,99510652258833),(72913,false,116858615515410),(73419,false,94027647306273),(73421,false,72037645437537),(73422,false,99510652258833),(73425,false,80301142592073),(74443,false,72044075305569),(74445,false,94017137429025),(19515692813,false,1149548409166369),(19515692815,false,1306913527861540),(19515693835,false,1127575372208737),(19515693839,false,1306913553027364),(19515694859,false,1311036907229464),(19515694861,false,1306913754353956),(38117099,false,325874488517912),(38117101,false,321751335642404),(19515956491,false,1479419227310689),(19515956493,false,1501392289434145)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root31
end

section
namespace H1Prefix.FiveFiveEight.Root32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,16),(3,13)],[4,6,7,8,9,11,12,14,15,17],[(71372,false,99524131703313),(71374,false,76984208345478),(71375,false,80283749861961),(71377,false,116858615515410),(71883,false,99524131703313),(18844604175,false,1311036693319960),(18844604177,false,1272556168712584),(36805871,false,301958314402961),(36805873,false,318455065683041),(71887,false,72037444110945),(71889,false,94017137429025),(72907,false,116827693009170),(37329131,false,301971793847441),(37329135,false,318465487479905),(19112518411,false,1311880868302921),(19112518415,false,1311071050961176),(72911,false,99510652258833),(72913,false,72027022314081),(73419,false,80283963771465),(19246733070,false,1289884046495881),(19246733073,false,1311039914545432),(37591278,false,288778069550468),(37591281,false,287421665191304),(73422,false,99510652258833),(73425,false,80301142592073),(74443,false,80290406222409),(74444,false,94017137429025),(19515692812,false,1149548409166369),(19515692815,false,1311036693319960),(19515693323,false,1127575372208737),(19515693327,false,1267090619404696),(19515694859,false,1311036907229464),(19515694860,false,1306913754353956),(38117099,false,325874488517912),(38117100,false,321751335642404),(19515956491,false,1487665558227529),(19515956492,false,1501392289434145)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root32
end

section
namespace H1Prefix.FiveFiveEight.Root33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,16),(3,14)],[4,6,7,8,9,11,12,13,15,17],[(71372,false,99524131703313),(71373,false,72847349533074),(71375,false,80283749861961),(71377,false,116858615515410),(71883,false,99524131703313),(71885,false,99510400600593),(36806379,false,288778056967556),(36806381,false,288778069550468),(36806385,false,321754808526116),(71889,false,116858615515410),(72395,false,116827693009170),(72396,false,99510400600593),(72399,false,94027710220833),(72401,false,72027022314081),(73419,false,80283963771465),(37591275,false,288778056967556),(37591277,false,288778069550468),(19246736139,false,1311880868302921),(19246736141,false,1306933990822180),(73421,false,94027710220833),(73425,false,94017389087265),(74443,false,80290406222409),(19515168525,false,1479419076315745),(19515168527,false,1311036693319960),(19515169547,false,1479419076315745),(19515169551,false,1306913603359012),(19515170571,false,1311036907229464),(19515170573,false,1267090921394584),(74445,false,72044188551777),(74447,false,94017389087265)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root33
end

section
namespace H1Prefix.FiveFiveEight.Root34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,16),(3,15)],[4,6,7,8,9,11,12,13,14,17],[(71372,false,99524131703313),(36543212,false,321751134315812),(36543214,false,321751184647460),(18710127372,false,1152315132516889),(18710127374,false,1289890904182921),(36543724,false,288764149704068),(36543725,false,281894145041816),(36543729,false,287394051990920),(71377,false,116858615515410),(71883,false,99524131703313),(71885,false,99510400600593),(36805867,false,301972246832273),(36805869,false,318465789469793),(18844607243,false,1267090808148376),(18844607245,false,1267090820731288),(71889,false,116858615515410),(72395,false,116827693009170),(72396,false,99510400600593),(72398,false,99524194617873),(72401,false,116858615515410),(72907,false,116827693009170),(37329131,false,301972196500625),(37329133,false,301972209083537),(19112518411,false,1311880868302921),(19112518413,false,1267090921394584),(72909,false,99524194617873),(72913,false,94017389087265),(74443,false,80290406222409),(38115563,false,281928389436824),(38115565,false,281928402019736),(9991767070509,true,230431),(19515170061,false,1267090921394584),(19515430668,false,1306913527861540),(9991900503340,true,230431),(38116076,false,321751134315812),(38116078,false,321751184647460),(74446,false,94017389087265)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root34
end

section
namespace H1Prefix.FiveFiveEight.Root35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,16),(3,17)],[4,6,7,8,9,11,12,13,14,15],[(71372,false,99524131703313),(36543212,false,321754355541284),(36543214,false,321754405872932),(9579584690478,true,199711),(18710126350,false,1306917227237668),(18710386957,false,1272556168712584),(9579718123309,true,199711),(36543725,false,287393850664328),(36543727,false,287394051990920),(71375,false,80283749861961),(71883,false,99524131703313),(71885,false,99510400600593),(18844604173,false,1272556168712584),(18844604175,false,1311036693319960),(36805869,false,318472231920737),(36805871,false,318472433247329),(71887,false,111362131118370),(72395,false,116827693009170),(72396,false,99510400600593),(72398,false,99524194617873),(72399,false,111362131118370),(72907,false,116827693009170),(37329131,false,318472118674529),(37329133,false,318472131257441),(19112517387,false,1311036907229464),(19112517389,false,1272584184566152),(72909,false,99524194617873),(72911,false,99510652258833),(73419,false,80283963771465),(37591275,false,287421652608392),(37591277,false,287421665191304),(9854328117037,true,230431),(19246734605,false,1272584184566152),(19246995212,false,1306916749087012),(9854461549868,true,230431),(37591788,false,321754355541284),(37591790,false,321754405872932),(73422,false,99510652258833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root35
end

section
namespace H1Prefix.FiveFiveEight.Root36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,17),(3,11)],[4,6,7,8,9,12,13,14,15,16],[(71885,false,99510400600593),(36805869,false,325906820310296),(36805871,false,325907021636888),(9648438647599,true,138271),(18844606735,false,1311071050961176),(18844867342,false,1273940073025924),(9648572080430,true,138271),(36806382,false,288778056967556),(36806384,false,288778862273924),(71888,false,72026896484961),(72396,false,99510400600593),(72398,false,99524194617873),(18979084558,false,1273940073025924),(18979084560,false,1306933072269604),(37068526,false,326728380654665),(37068528,false,326729185961033),(72400,false,111334429837602),(72908,false,111361061570850),(72909,false,99524194617873),(72911,false,99510652258833),(72912,false,111334429837602),(73420,false,111361061570850),(37591788,false,326727927669833),(37591790,false,326727978001481),(19246997772,false,1306933927907620),(19246997774,false,1272557489918344),(73422,false,99510652258833),(73424,false,99525201250833),(73932,false,72027752122977),(37853932,false,287394618221960),(37853934,false,287394668553608),(9923182074158,true,199711),(19381214990,false,1272557489918344),(19381475597,false,1311069138358552),(9923315506989,true,199711),(37854445,false,325906820310296),(37854447,false,325907021636888),(73935,false,99525201250833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root36
end

section
namespace H1Prefix.FiveFiveEight.Root37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,17),(3,12)],[4,6,7,8,9,11,13,14,15,16],[(71373,false,72847248869778),(36543725,false,288763948377476),(36543727,false,288764149704068),(9579719170863,true,138271),(18710389007,false,1273928179028356),(18710649614,false,1287134212558993),(9579852603694,true,138271),(36544238,false,301972196500625),(36544240,false,301973001806993),(71376,false,72026896484961),(72395,false,116827693009170),(72398,false,99524194617873),(18979084046,false,1289900155768969),(18979084048,false,1303617358565473),(37068526,false,301972209083537),(37068528,false,301973014389905),(72400,false,94017137429025),(72907,false,116827693009170),(72909,false,99524194617873),(72911,false,99510652258833),(37331179,false,321771509196068),(19113564939,false,1267088794882456),(19113564943,false,1273926593581444),(37331183,false,325908632249624),(73419,false,116827693009170),(73421,false,109990120802598),(73422,false,99510652258833),(73424,false,99525201250833),(73931,false,96783080639001),(73933,false,94017137429025),(19381475085,false,1284393098580121),(19381475087,false,1273928179028356),(37854445,false,325906820310296),(37854447,false,325907021636888),(73935,false,99525201250833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root37
end

section
namespace H1Prefix.FiveFiveEight.Root38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,17),(3,13)],[4,6,7,8,9,11,12,14,15,16],[(71372,false,99524131703313),(71374,false,111361124485410),(18710649102,false,1287134212558993),(18710649104,false,1306933084852516),(36544238,false,326728380654665),(36544240,false,326729185961033),(71376,false,96783080639001),(71883,false,99524131703313),(71886,false,111361124485410),(18844866318,false,1289900155768969),(18844866320,false,1272556168712584),(36806382,false,288778069550468),(36806384,false,288778874856836),(71888,false,94017137429025),(72907,false,116827693009170),(72908,false,109990120802598),(72911,false,99510652258833),(72912,false,72027022314081),(73419,false,116827693009170),(73420,false,109990120802598),(73422,false,99510652258833),(73424,false,99525201250833),(73931,false,96783080639001),(73932,false,94017137429025),(73934,false,72027827620449),(73935,false,99525201250833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root38
end

section
namespace H1Prefix.FiveFiveEight.Root39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,17),(3,14)],[4,6,7,8,9,11,12,13,15,16],[(71372,false,99524131703313),(71373,false,72847349533074),(71375,false,72847550859666),(71376,false,96783080639001),(71883,false,99524131703313),(71885,false,99510400600593),(71887,false,109990372460838),(18845128461,false,1287120506622097),(18845128463,false,1273926518083972),(36806893,false,321771572110628),(36806895,false,325908632249624),(72395,false,116827693009170),(72396,false,99510400600593),(72399,false,109990372460838),(72400,false,72027022314081),(73419,false,116827693009170),(37591275,false,288778056967556),(37591277,false,288778069550468),(19246735627,false,1272557489918344),(19246735629,false,1306933990822180),(73421,false,111361124485410),(73424,false,99525201250833),(73931,false,96783080639001),(37853419,false,325906707064088),(37853421,false,325906719647000),(19380952843,false,1272557489918344),(19380952845,false,1267090921394584),(73933,false,111361124485410),(73935,false,99525201250833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root39
end

section
namespace H1Prefix.FiveFiveEight.Root40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,17),(3,15)],[4,6,7,8,9,11,12,13,14,16],[(71372,false,99524131703313),(36543212,false,326727927669833),(36543214,false,326727978001481),(18710126860,false,1273928179028356),(18710126862,false,1303618692354145),(71374,false,109990372460838),(71376,false,96783080639001),(71883,false,99524131703313),(71885,false,99510400600593),(71886,false,109990372460838),(71888,false,111362131118370),(72395,false,116827693009170),(72396,false,99510400600593),(72398,false,99524194617873),(72400,false,111362131118370),(72907,false,116827693009170),(37329131,false,325906707064088),(37329133,false,325906719647000),(19112517899,false,1284394419785881),(19112517901,false,1267090921394584),(72909,false,99524194617873),(72912,false,94017389087265),(73931,false,96783080639001),(37853419,false,325906707064088),(37853421,false,325906719647000),(9923047593773,true,230431),(19380952333,false,1311069239021848),(19381212940,false,1273928179028356),(9923181026604,true,230431),(37853932,false,288765785482628),(37853934,false,288765835814276),(73934,false,94017389087265)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root40
end

section
namespace H1Prefix.FiveFiveEight.Root41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,10),(2,17),(3,16)],[4,6,7,8,9,11,12,13,14,15],[(71372,false,99524131703313),(36543212,false,318455820657761),(36543214,false,318455870989409),(9579584690478,true,199711),(18710126350,false,1303618692354145),(18710386957,false,1306933084852516),(9579718123309,true,199711),(36543725,false,321770766804260),(36543727,false,321770968130852),(71375,false,72849161472402),(71883,false,99524131703313),(71885,false,99510400600593),(18844604173,false,1272556168712584),(18844604175,false,1287122318561425),(36805869,false,321770766804260),(36805871,false,321770968130852),(71887,false,111362131118370),(72395,false,116827693009170),(72396,false,99510400600593),(72398,false,99524194617873),(72399,false,111362131118370),(72907,false,116827693009170),(37329131,false,321770653558052),(37329133,false,321770666140964),(19112517387,false,1284394419785881),(19112517389,false,1273941394231684),(72909,false,99524194617873),(72911,false,99510652258833),(73419,false,116827693009170),(37591275,false,288778862273924),(37591277,false,288778874856836),(9854328117037,true,230431),(19246734605,false,1273941394231684),(19246995212,false,1287122318561425),(9854461549868,true,230431),(37591788,false,301959925015697),(37591790,false,301959975347345),(73422,false,99510652258833)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root41
end

section
namespace H1Prefix.FiveFiveEight.Root42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,13),(2,11)],[3,4,7,8,9,12,14,15,16,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root42
end

section
namespace H1Prefix.FiveFiveEight.Root43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,13),(2,12)],[3,4,7,8,9,11,14,15,16,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root43
end

section
namespace H1Prefix.FiveFiveEight.Root44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,13),(2,14)],[3,4,7,8,9,11,12,15,16,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root44
end

section
namespace H1Prefix.FiveFiveEight.Root45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,13),(2,15)],[3,4,7,8,9,11,12,14,16,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root45
end

section
namespace H1Prefix.FiveFiveEight.Root46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,13),(2,16)],[3,4,7,8,9,11,12,14,15,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root46
end

section
namespace H1Prefix.FiveFiveEight.Root47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,13),(2,17)],[3,4,7,8,9,11,12,14,15,16],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root47
end

section
namespace H1Prefix.FiveFiveEight.Root48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,14),(2,11)],[3,4,7,8,9,12,13,15,16,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root48
end

section
namespace H1Prefix.FiveFiveEight.Root49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,14),(2,12)],[3,4,7,8,9,11,13,15,16,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root49
end

section
namespace H1Prefix.FiveFiveEight.Root50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,14),(2,13)],[3,4,7,8,9,11,12,15,16,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root50
end

section
namespace H1Prefix.FiveFiveEight.Root51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,14),(2,15)],[3,4,7,8,9,11,12,13,16,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root51
end

section
namespace H1Prefix.FiveFiveEight.Root52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,14),(2,16)],[3,4,7,8,9,11,12,13,15,17],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root52
end

section
namespace H1Prefix.FiveFiveEight.Root53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(10,14),(2,17)],[3,4,7,8,9,11,12,13,15,16],[(0,false,11082160740422)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root53
end

section
namespace H1Prefix.FiveFiveEight.Root54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,13),(2,11)],[3,4,6,8,9,12,14,15,16,17],[(28384463,false,24620438726024),(14532845839,false,1782450655367305),(14532845841,false,1782481363964041),(28384465,false,23541126866312),(28384974,false,24620438726024),(28384976,false,23508807656840),(14533108494,false,1869325613174857),(14533108496,false,1783564702355593),(28385486,false,177438392919320),(28385487,false,23508807656840),(28385489,false,24628491789704),(28385998,false,23541126866312),(14533631758,false,1869325613174857),(14533631760,false,1782454681899145),(28386000,false,24628491789704),(28907727,false,24620388394376),(14800757007,false,1782450655367305),(14800757009,false,1782481363964041),(28907729,false,451400508824),(28909260,false,24620388394376),(28909264,false,1518679958936),(14801543948,false,1871524558835785),(14801543952,false,1781365756694665),(28909772,false,178537790252312),(28909775,false,1518679958936),(28909777,false,22429546128776),(28910284,false,178537790252312),(14802067212,false,1871524558835785),(14802067216,false,1760464554201241),(28910288,false,22429546128776),(29169870,false,177438392919320),(29169872,false,2618077291928),(29169873,false,45737412991556),(29170892,false,178537790252312),(29170896,false,1518679958936),(29170897,false,45737513654852),(29171916,false,178537790252312),(29171918,false,177438392919320),(29171921,false,46824878578244),(29172428,false,178537790252312),(29172430,false,177438392919320),(29172432,false,46824878578244),(29432014,false,177438392919320),(29432015,false,24621193700744),(29432017,false,24627636151688),(29433036,false,178537790252312),(29433039,false,22422298371464),(29433041,false,22428740822408),(29433548,false,24621193700744),(29433550,false,22422298371464),(15069979404,false,1871524558835785),(15069979406,false,1869325613174857),(29434572,false,24627636151688),(29434574,false,22428740822408),(15070502668,false,1871524558835785),(15070502670,false,1869325613174857),(29694158,false,177438392919320),(15203409678,false,1869325613174857),(15203409680,false,1782454681899145),(29694160,false,439267435928),(29695180,false,178537790252312),(29695183,false,46816825514564),(29695184,false,89688721398308),(29695692,false,178537790252312),(29695694,false,177438392919320),(29695696,false,46804692441668),(29696204,false,178537790252312),(29696206,false,177438392919320),(29696207,false,46804692441668)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root54
end

section
namespace H1Prefix.FiveFiveEight.Root55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,13),(2,12)],[3,4,6,8,9,11,14,15,16,17],[(28122319,false,24620438726024),(14398628111,false,1782450655367305),(14398628113,false,1869342741663817),(28122321,false,23541126866312),(28122830,false,24620438726024),(28122832,false,23508807656840),(28122833,false,177472649897240),(14399151375,false,1783564702355593),(14399151377,false,1869342741663817),(28123343,false,23508807656840),(28123345,false,24628491789704),(28123854,false,23541126866312),(14399414030,false,1782481363964041),(14399414032,false,1782454681899145),(28123856,false,24628491789704),(28907215,false,431214372248),(14800494863,false,1782450655367305),(14800494865,false,1869342741663817),(28907217,false,177472649897240),(28909259,false,178537790252312),(28909264,false,46804692441668),(28909265,false,177472649897240),(28909771,false,178537790252312),(28909775,false,46804692441668),(28909777,false,177472649897240),(28910283,false,178537790252312),(28910287,false,89714925312548),(28910288,false,46824878578244),(29169358,false,24606481130888),(29169360,false,24608091743624),(29169361,false,177472649897240),(29170891,false,24606481130888),(14935499019,false,1871524558835785),(14935499025,false,1869342741663817),(29170897,false,22441842779528),(29171915,false,24608091743624),(14936022283,false,1871524558835785),(14936022289,false,1869342741663817),(29171921,false,22443453392264),(29172427,false,178537790252312),(29172430,false,22441842779528),(29172432,false,22443453392264),(29431502,false,45703156013636),(29431503,false,2618077291928),(29431505,false,177472649897240),(29433035,false,178537790252312),(29433039,false,46816825514564),(29433041,false,177472649897240),(29433547,false,178537790252312),(29433550,false,46816825514564),(29433553,false,177472649897240),(29434571,false,178537790252312),(29434574,false,45737513654852),(29434575,false,1552936936856),(29693646,false,451400508824),(15203147534,false,1782481363964041),(15203147536,false,1782454681899145),(29693648,false,24611312969096),(29695179,false,178537790252312),(29695183,false,22438621554056),(15203934475,false,1871524558835785),(15203934479,false,1760494784647321),(29695691,false,178537790252312),(29695694,false,22438621554056),(29695696,false,1552936936856),(29696203,false,24611312969096),(15204457739,false,1871524558835785),(15204457743,false,1781382885183625),(29696207,false,1552936936856)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root55
end

section
namespace H1Prefix.FiveFiveEight.Root56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,13),(2,14)],[3,4,6,8,9,11,12,15,16,17],[(28121295,false,24620388394376),(14398103823,false,1871511079391305),(14398103825,false,1870442289991753),(28121297,false,177472750560536),(28122828,false,24620388394376),(28122832,false,1518679958936),(28122833,false,177472750560536),(14399150351,false,1871511079391305),(14399150353,false,1870442289991753),(28123343,false,178552062420248),(28123345,false,22429546128776),(28123852,false,451400508824),(28123855,false,178552062420248),(28123856,false,22429546128776),(28382927,false,178552062420248),(14532059407,false,1871511079391305),(14532059409,false,1870442289991753),(28382929,false,177472750560536),(28384971,false,177438392919320),(28384976,false,46804692441668),(28384977,false,177472750560536),(28385483,false,177438392919320),(28385487,false,178552062420248),(28385489,false,177472750560536),(28385995,false,177438392919320),(28385999,false,178552062420248),(28386000,false,46824878578244),(29169356,false,24606430799240),(29169360,false,23508644078984),(29169361,false,177472750560536),(29169867,false,24606430799240),(14934974731,false,1869325613174857),(14934974737,false,1870442289991753),(29169873,false,23541290444168),(29171915,false,23508644078984),(14936021259,false,1869325613174857),(14936021265,false,1870442289991753),(29171921,false,23543001720200),(29172427,false,177438392919320),(29172428,false,23541290444168),(29172432,false,23543001720200),(29431500,false,46802553346628),(29431503,false,178552062420248),(29431505,false,177472750560536),(29432011,false,177438392919320),(29432015,false,178552062420248),(29432017,false,177472750560536),(29433547,false,177438392919320),(15069976843,false,1869325613174857),(15069976849,false,1870442289991753),(29433553,false,177472750560536),(29434571,false,177438392919320),(29434572,false,45737412991556),(29434575,false,178552062420248),(29693644,false,22438143403400),(29693647,false,178552062420248),(29693648,false,23511865304456),(29694155,false,22438143403400),(29694159,false,23538069218696),(15203410187,false,1869325613174857),(15203410191,false,1871511079391305),(29695691,false,177438392919320),(29695692,false,23538069218696),(29695696,false,24611791119752),(29696203,false,23511865304456),(15204456715,false,1869325613174857),(15204456719,false,1871511079391305),(29696207,false,24611791119752)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root56
end

section
namespace H1Prefix.FiveFiveEight.Root57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,13),(2,15)],[3,4,6,8,9,11,12,14,16,17],[(28121294,false,178552062420248),(28121296,false,178539929347352),(28121297,false,45737412991556),(28122316,false,431214372248),(28122320,false,178539929347352),(28122321,false,45737513654852),(28123340,false,2618077291928),(28123342,false,178552062420248),(28123345,false,46824878578244),(28123852,false,45737412991556),(28123854,false,178552062420248),(28123856,false,178539929347352),(28382926,false,24606481130888),(28382928,false,24608091743624),(14532059918,false,1871511079391305),(14532059920,false,1871525628383305),(28384459,false,24606481130888),(28384464,false,178539929347352),(28384465,false,22441842779528),(28385483,false,24608091743624),(28385486,false,178552062420248),(28385489,false,22443453392264),(14533629710,false,1871511079391305),(14533629712,false,1871525628383305),(28385998,false,22441842779528),(28386000,false,22443453392264),(28907212,false,24606430799240),(28907216,false,23508644078984),(14800495372,false,1782450655367305),(14800495376,false,1871525628383305),(28907723,false,24606430799240),(28907728,false,178539929347352),(28907729,false,23541290444168),(28909771,false,23508644078984),(14801803531,false,1781365756694665),(14801803537,false,1782482433511561),(28909777,false,23543001720200),(14802065164,false,1759392115757209),(14802065168,false,1871525628383305),(28910284,false,23541290444168),(28910288,false,23543001720200),(29431500,false,22421983798664),(29431502,false,178552062420248),(15068930828,false,1783564702355593),(15068930830,false,1871511079391305),(29432011,false,22421983798664),(29432014,false,178552062420248),(29432017,false,1552936936856),(29433035,false,1518679958936),(15069714699,false,1781365756694665),(15069714705,false,1782482433511561),(29433041,false,24627950724488),(15070500620,false,1781382885183625),(15070500622,false,1871511079391305),(29434572,false,1552936936856),(29434574,false,24627950724488),(29693644,false,46802553346628),(29693646,false,178552062420248),(29693648,false,178539929347352),(29694155,false,46802553346628),(29694158,false,178552062420248),(29694160,false,178539929347352),(29695179,false,45703156013636),(29695180,false,89714925312548),(29695184,false,178539929347352),(15204456204,false,1781382885183625),(15204456206,false,1871511079391305),(29696204,false,1552936936856),(29696206,false,178552062420248)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root57
end

section
namespace H1Prefix.FiveFiveEight.Root58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,13),(2,16)],[3,4,6,8,9,11,12,14,15,17],[(14398102799,false,1871525628383305),(14398102801,false,1871515105923145),(28121295,false,24621193700744),(28121297,false,24627636151688),(14398626063,false,1871525628383305),(14398626065,false,1871515105923145),(28122319,false,22422298371464),(28122321,false,22428740822408),(28122828,false,24621193700744),(28122830,false,22422298371464),(28122833,false,178560115483928),(28123852,false,24627636151688),(28123854,false,22428740822408),(28123855,false,178539929347352),(28382926,false,45703156013636),(28382927,false,178539929347352),(28382929,false,178560115483928),(28384459,false,45703156013636),(28384463,false,178539929347352),(28384465,false,178560115483928),(28384971,false,2618077291928),(28384974,false,46816825514564),(28384977,false,178560115483928),(28385995,false,439267435928),(28385998,false,45737513654852),(28385999,false,178539929347352),(28907212,false,46802553346628),(28907215,false,178539929347352),(28907217,false,178560115483928),(28907723,false,46802553346628),(28907727,false,178539929347352),(28907729,false,178560115483928),(28909259,false,1518679958936),(14801541387,false,1781365756694665),(14801541393,false,1871515105923145),(28909265,false,178560115483928),(28910283,false,89688721398308),(28910284,false,45737412991556),(28910287,false,178539929347352),(29169356,false,22421983798664),(29169358,false,1518679958936),(29169361,false,178560115483928),(29169867,false,22421983798664),(14934973707,false,1783564702355593),(14934973713,false,1871515105923145),(29169873,false,178560115483928),(29170891,false,1518679958936),(14935496971,false,1781365756694665),(14935496977,false,1871515105923145),(29170897,false,24627950724488),(14936282892,false,1781382885183625),(14936282894,false,1782482433511561),(29172428,false,1552936936856),(29172430,false,24627950724488),(29693644,false,24610457331080),(29693646,false,23511059998088),(29693647,false,178539929347352),(29694155,false,24610457331080),(15203409163,false,1782454681899145),(15203409167,false,1871525628383305),(29694159,false,23538874525064),(29695179,false,23511059998088),(15203932427,false,1759383040331929),(15203932431,false,1871525628383305),(29695183,false,23538975188360),(15204194060,false,1781382885183625),(15204194062,false,1782482433511561),(29695692,false,23538874525064),(29695694,false,23538975188360)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root58
end

section
namespace H1Prefix.FiveFiveEight.Root59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,13),(2,17)],[3,4,6,8,9,11,12,14,15,16],[(28121294,false,177472750560536),(14398103310,false,1870442289991753),(14398103312,false,1871515105923145),(28121296,false,178560115483928),(28122316,false,177472649897240),(28122319,false,46816825514564),(28122320,false,178560115483928),(28122828,false,177472649897240),(28122830,false,177472750560536),(28122832,false,178560115483928),(28123340,false,177472649897240),(28123342,false,177472750560536),(28123343,false,46804692441668),(28382926,false,177472750560536),(14532058894,false,1870442289991753),(14532058896,false,1871515105923145),(28382928,false,24611312969096),(28384459,false,451400508824),(28384463,false,22438621554056),(28384464,false,178560115483928),(14533105422,false,1870442289991753),(14533105424,false,1871515105923145),(28384974,false,22438621554056),(28384976,false,178560115483928),(28385483,false,24611312969096),(28385486,false,177472750560536),(28385487,false,1552936936856),(28907212,false,22438143403400),(14800494348,false,1869342741663817),(14800494352,false,1871515105923145),(28907216,false,23511865304456),(28907723,false,22438143403400),(28907727,false,23538069218696),(28907728,false,178560115483928),(14801540876,false,1869342741663817),(14801540880,false,1871515105923145),(28909260,false,23538069218696),(28909264,false,24611791119752),(28909771,false,23511865304456),(28909772,false,177472649897240),(28909775,false,24611791119752),(29169356,false,177472649897240),(29169358,false,177472750560536),(29169360,false,178560115483928),(29169867,false,46802553346628),(29169870,false,177472750560536),(29169872,false,178560115483928),(29170891,false,45703156013636),(29170892,false,177472649897240),(29170896,false,178560115483928),(14936020748,false,1869342741663817),(14936020750,false,1870442289991753),(29171916,false,177472649897240),(29171918,false,177472750560536),(29431500,false,24610457331080),(29431502,false,23511059998088),(15068929804,false,1869342741663817),(15068929806,false,1870442289991753),(29432011,false,24610457331080),(29432014,false,177472750560536),(29432015,false,23538874525064),(29433035,false,23511059998088),(29433036,false,177472649897240),(29433039,false,23538975188360),(15069976332,false,1869342741663817),(15069976334,false,1870442289991753),(29433548,false,23538874525064),(29433550,false,23538975188360)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root59
end

section
namespace H1Prefix.FiveFiveEight.Root60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,14),(2,11)],[3,4,6,8,9,12,13,15,16,17],[(28383951,false,22421442733448),(14532583695,false,1870411568812105),(14532583697,false,1782481363964041),(28383953,false,451400508824),(28384973,false,22421442733448),(28384976,false,2618077291928),(28384977,false,88618673707556),(14533368591,false,1870411568812105),(14533368593,false,1761563951534233),(28385487,false,176353041261848),(28385489,false,24628491789704),(28385997,false,451400508824),(28385999,false,176353041261848),(28386000,false,24628491789704),(28645583,false,176353041261848),(14666539279,false,1870411568812105),(14666539281,false,1782481363964041),(28645585,false,451400508824),(28647116,false,178537790252312),(28647120,false,46804692441668),(14667326220,false,1871524558835785),(14667326224,false,1231479403485721),(28647628,false,178537790252312),(28647631,false,176353041261848),(28647633,false,46824878578244),(28648140,false,178537790252312),(28648143,false,176353041261848),(28648144,false,46824878578244),(29169869,false,431214372248),(29169872,false,2618077291928),(29169873,false,23541277861256),(29170380,false,178537790252312),(29170384,false,23508656661896),(29170385,false,44638015658564),(29171916,false,178537790252312),(29171917,false,23508656661896),(29171921,false,439770752408),(29172428,false,23541277861256),(29172429,false,44638015658564),(29172432,false,439770752408),(29432013,false,46816322198084),(29432015,false,24621193700744),(29432017,false,24627636151688),(29432524,false,178537790252312),(29432527,false,22422298371464),(29432529,false,22428740822408),(29433548,false,24621193700744),(29433549,false,22422298371464),(29433553,false,439770752408),(29434572,false,24627636151688),(29434573,false,22428740822408),(29434575,false,176353041261848),(29694157,false,23537653982600),(29694159,false,23538056635784),(29694160,false,90788169062948),(29694668,false,23537653982600),(29694671,false,176353041261848),(29694672,false,23511877887368),(29695692,false,23538056635784),(15204195084,false,1871524558835785),(15204195088,false,1782454933557385),(29695696,false,23512280540552),(29696204,false,178537790252312),(29696205,false,23511877887368),(29696207,false,23512280540552)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root60
end

section
namespace H1Prefix.FiveFiveEight.Root61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,14),(2,12)],[3,4,6,8,9,11,13,15,16,17],[(28121807,false,22421442733448),(14398365967,false,1782450655367305),(14398365969,false,1782481363964041),(28121809,false,451400508824),(28122829,false,22421442733448),(28122832,false,2618077291928),(28122833,false,89718133955108),(28123341,false,178551559103768),(28123343,false,2618077291928),(28123345,false,24628491789704),(28123853,false,178551559103768),(28123855,false,89714912729636),(28123856,false,24628491789704),(28645071,false,431214372248),(14666277135,false,1782450655367305),(14666277137,false,1782481363964041),(28645073,false,22441616287112),(28647115,false,178537790252312),(28647120,false,24608318236040),(28647121,false,89718146538020),(28647627,false,178537790252312),(28647631,false,24608318236040),(28647633,false,2638288594328),(28648139,false,22441616287112),(28648143,false,89714925312548),(28648144,false,2638288594328),(29169357,false,178551559103768),(29169360,false,24608091743624),(29169361,false,22441817613704),(29170379,false,178537790252312),(29170384,false,24608116909448),(29170385,false,22441842779528),(29171915,false,24608091743624),(29171917,false,24608116909448),(29171921,false,46824878578244),(29172427,false,22441817613704),(29172429,false,22441842779528),(29172432,false,46824878578244),(29431501,false,178551559103768),(29431503,false,2618077291928),(29431505,false,90804492245540),(29432523,false,178537790252312),(29432527,false,90798062377508),(29432529,false,2638288594328),(29433547,false,178537790252312),(29433549,false,178551559103768),(15069979403,false,1871524558835785),(15069979405,false,1871510827733065),(29434571,false,178537790252312),(29434573,false,178551559103768),(15070502667,false,1871524558835785),(15070502669,false,1871510827733065),(29693645,false,178551559103768),(29693647,false,22438596388232),(29693648,false,24611312969096),(29694667,false,178537790252312),(29694671,false,22438621554056),(29694672,false,24611338134920),(29695691,false,22438596388232),(29695693,false,22438621554056),(29695696,false,46804692441668),(29696203,false,24611312969096),(29696205,false,24611338134920),(29696207,false,46804692441668)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root61
end

section
namespace H1Prefix.FiveFiveEight.Root62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,14),(2,13)],[3,4,6,8,9,11,12,15,16,17],[(28121295,false,431214372248),(14398103823,false,1782450655367305),(14398103825,false,1870442289991753),(28121297,false,176373252564248),(28122828,false,178551559103768),(28122832,false,46804692441668),(28122833,false,176373252564248),(28123340,false,178551559103768),(28123343,false,46804692441668),(28123345,false,176373252564248),(28123852,false,178551559103768),(14399414028,false,1871510827733065),(14399414032,false,1231489951111705),(28123856,false,46824878578244),(28382927,false,431214372248),(14532059407,false,1782450655367305),(14532059409,false,1870442289991753),(28382929,false,22441616287112),(28384971,false,431214372248),(28384976,false,24608318236040),(28384977,false,176373252564248),(14533367567,false,1761574499160217),(14533367569,false,1870442289991753),(28385487,false,24608318236040),(28385489,false,176373252564248),(28385995,false,22441616287112),(28385999,false,88615477647908),(28386000,false,2638288594328),(29169356,false,23506932802952),(29169360,false,23508644078984),(29169361,false,176373252564248),(29169867,false,23506932802952),(29169872,false,90784973003300),(29169873,false,23541290444168),(29171915,false,23508644078984),(29171916,false,178551559103768),(29171921,false,23543001720200),(14936282892,false,1871510827733065),(14936282896,false,1782482433511561),(29172428,false,23541290444168),(29172432,false,23543001720200),(29431500,false,178551559103768),(29431503,false,22422285788552),(29431505,false,22428728239496),(29432011,false,46802553346628),(29432015,false,24621206283656),(29432017,false,24627648734600),(29433547,false,22422285788552),(29433548,false,24621206283656),(29433553,false,176373252564248),(29434571,false,22428728239496),(29434572,false,24627648734600),(29434575,false,453539603864),(29693644,false,178551559103768),(29693647,false,44617804356164),(29693648,false,23511865304456),(29694155,false,451400508824),(29694159,false,23538069218696),(29694160,false,2638288594328),(29695691,false,44617804356164),(29695692,false,23538069218696),(29695696,false,453539603864),(29696203,false,23511865304456),(29696204,false,178551559103768),(29696207,false,453539603864)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root62
end

section
namespace H1Prefix.FiveFiveEight.Root63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,14),(2,15)],[3,4,6,8,9,11,12,13,16,17],[(28121293,false,431214372248),(28121296,false,178539929347352),(28121297,false,23541277861256),(28121804,false,431214372248),(28121808,false,23508656661896),(28121809,false,44638015658564),(28123340,false,2618077291928),(28123341,false,23508656661896),(28123345,false,439770752408),(28123852,false,23541277861256),(28123853,false,44638015658564),(28123856,false,178539929347352),(28382925,false,431214372248),(28382928,false,24608091743624),(28382929,false,22441817613704),(28383947,false,176353041261848),(28383952,false,24608116909448),(28383953,false,22441842779528),(28385483,false,24608091743624),(28385485,false,24608116909448),(28385489,false,46824878578244),(28385995,false,22441817613704),(28385997,false,22441842779528),(28386000,false,178539929347352),(28645068,false,23506932802952),(28645072,false,23508644078984),(14666277644,false,1782450655367305),(14666277648,false,1871525628383305),(28645579,false,23506932802952),(28645584,false,178539929347352),(28645585,false,23541290444168),(28647627,false,23508644078984),(28647628,false,90798062377508),(28647633,false,23543001720200),(28648139,false,176353041261848),(28648140,false,23541290444168),(28648144,false,23543001720200),(29431500,false,2618077291928),(29431501,false,88599154465316),(29431505,false,22428929566088),(29432011,false,176353041261848),(29432013,false,24621004957064),(15069192971,false,1870411568812105),(15069192973,false,1761561812439193),(29432523,false,176353041261848),(29432524,false,24621004957064),(29432529,false,453539603864),(29434571,false,22428929566088),(15070501131,false,1870411568812105),(15070501133,false,1782482433511561),(29434573,false,453539603864),(29693644,false,46802553346628),(15203146508,false,1231471916653081),(15203146512,false,1871525628383305),(29693648,false,178539929347352),(29694155,false,176353041261848),(29694157,false,46816322198084),(29694160,false,178539929347352),(29694667,false,176353041261848),(29694668,false,46816322198084),(29694672,false,178539929347352),(29696203,false,176353041261848),(15204456715,false,1870411568812105),(15204456717,false,1782482433511561),(29696205,false,453539603864)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root63
end

section
namespace H1Prefix.FiveFiveEight.Root64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,14),(2,16)],[3,4,6,8,9,11,12,13,15,17],[(28121293,false,46816322198084),(28121295,false,24621193700744),(28121297,false,24627636151688),(28121804,false,46816322198084),(28121807,false,22422298371464),(28121809,false,22428740822408),(28122828,false,24621193700744),(28122829,false,22422298371464),(28122833,false,178560115483928),(28123852,false,24627636151688),(28123853,false,22428740822408),(28123855,false,178539929347352),(14532057871,false,1871525628383305),(14532057873,false,1871515105923145),(28382927,false,178539929347352),(28382929,false,178560115483928),(14532581135,false,1871525628383305),(14532581137,false,1871515105923145),(28383951,false,178539929347352),(28383953,false,178560115483928),(28384971,false,2618077291928),(28384973,false,90784973003300),(28384977,false,178560115483928),(28385995,false,90788169062948),(28385997,false,2638288594328),(28385999,false,178539929347352),(28645068,false,46802553346628),(28645071,false,22422285788552),(28645073,false,22428728239496),(28645579,false,46802553346628),(28645583,false,24621206283656),(28645585,false,24627648734600),(28647115,false,22422285788552),(28647116,false,24621206283656),(28647121,false,178560115483928),(28648139,false,22428728239496),(28648140,false,24627648734600),(28648143,false,178539929347352),(29169356,false,2618077291928),(29169357,false,89685512755748),(29169361,false,22428929566088),(29169867,false,2618077291928),(29169869,false,24621004957064),(29169873,false,178560115483928),(29170379,false,89685500172836),(29170380,false,24621004957064),(29170385,false,178560115483928),(29172427,false,22428929566088),(14936283403,false,1782454933557385),(14936283405,false,1782482433511561),(29172429,false,453539603864),(29693644,false,24610457331080),(29693645,false,89688733981220),(29693647,false,178539929347352),(29694155,false,24610457331080),(29694157,false,2638288594328),(29694159,false,178539929347352),(29694667,false,89688721398308),(29694668,false,2638288594328),(29694671,false,22439477192072),(29695691,false,439770752408),(15204194571,false,1782454933557385),(15204194573,false,1782482433511561),(29695693,false,22439477192072)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root64
end

section
namespace H1Prefix.FiveFiveEight.Root65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(10,14),(2,17)],[3,4,6,8,9,11,12,13,15,16],[(28121293,false,23537653982600),(28121295,false,23538056635784),(28121296,false,178560115483928),(28121804,false,23537653982600),(14398365452,false,1782481363964041),(14398365456,false,1871515105923145),(28121808,false,23511877887368),(28122828,false,23538056635784),(28122829,false,176373252564248),(28122832,false,23512280540552),(28123340,false,90804492245540),(28123341,false,23511877887368),(28123343,false,23512280540552),(28382925,false,176373252564248),(28382927,false,22438596388232),(28382928,false,24611312969096),(28383947,false,451400508824),(28383951,false,22438621554056),(28383952,false,24611338134920),(28384971,false,22438596388232),(28384973,false,22438621554056),(28384976,false,178560115483928),(28385483,false,24611312969096),(28385485,false,24611338134920),(28385487,false,46804692441668),(28645068,false,451400508824),(28645071,false,44617804356164),(28645072,false,23511865304456),(28645579,false,451400508824),(28645583,false,23538069218696),(28645584,false,178560115483928),(28647115,false,44617804356164),(28647116,false,23538069218696),(28647120,false,178560115483928),(28647627,false,23511865304456),(28647628,false,2638288594328),(28647631,false,453539603864),(29169356,false,46802553346628),(29169357,false,176373252564248),(29169360,false,178560115483928),(29169867,false,46802553346628),(29169869,false,176373252564248),(29169872,false,178560115483928),(14935234316,false,1231492090206745),(14935234320,false,1871515105923145),(29170380,false,46816322198084),(29170384,false,178560115483928),(29171915,false,439770752408),(14936021259,false,1782454933557385),(14936021261,false,1870442289991753),(29171917,false,176373252564248),(29431500,false,24610457331080),(29431501,false,176373252564248),(29431503,false,439770752408),(29432011,false,24610457331080),(29432013,false,176373252564248),(15069191947,false,1761581985992857),(15069191949,false,1870442289991753),(29432523,false,88605584333348),(29432524,false,2638288594328),(29432527,false,22439477192072),(29433547,false,439770752408),(15069976843,false,1782454933557385),(15069976845,false,1870442289991753),(29433549,false,22439477192072)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root65
end

section
namespace H1Prefix.FiveFiveEight.Root66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,13),(1,11)],[3,4,6,8,9,12,14,15,16,17],[(28384463,false,24620438726024),(14532845839,false,1761559925002393),(14532845841,false,1856148602130724),(28384465,false,23541126866312),(28384974,false,24620438726024),(28384976,false,23508807656840),(28384977,false,151084370830433),(28385486,false,177438392919113),(28385487,false,23508807656840),(28385489,false,24628491789704),(28385998,false,23541126866312),(14533631758,false,1869325613175064),(14533631760,false,1695610432688536),(28386000,false,24628491789704),(28907727,false,24620388394376),(14800757007,false,1858316939858212),(14800757009,false,1857248150458660),(28907729,false,151084471493729),(28909260,false,24620388394376),(28909264,false,89479341745289),(28909265,false,151084471493729),(28909772,false,178537790252105),(28909775,false,152163783353441),(28909777,false,22429546128776),(28910284,false,178537790252105),(28910287,false,152163783353441),(28910288,false,22429546128776),(29169870,false,152163783353441),(29169872,false,152151650280545),(29169873,false,45737412991556),(29170892,false,178537790252105),(29170896,false,152151650280545),(29170897,false,45737513654852),(29171916,false,178537790252105),(29171918,false,152163783353441),(29171921,false,46824878578244),(29172428,false,178537790252105),(29172430,false,152163783353441),(29172432,false,152151650280545),(29432014,false,177438392919113),(29432015,false,24621193700744),(29432017,false,24627636151688),(29433036,false,178537790252105),(29433039,false,22422298371464),(29433041,false,22428740822408),(29433548,false,24621193700744),(29433550,false,22422298371464),(29433553,false,152171836417121),(29434572,false,24627636151688),(29434574,false,22428740822408),(29434575,false,152151650280545),(29694158,false,151084471493729),(15203409678,false,1857248150458660),(15203409680,false,1858320966390052),(29694160,false,152171836417121),(29695180,false,151084370830433),(29695183,false,46816825514564),(29695184,false,152171836417121),(29695692,false,151084370830433),(29695694,false,151084471493729),(29695696,false,152171836417121),(29696204,false,151084370830433),(29696206,false,151084471493729),(29696207,false,46804692441668)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root66
end

section
namespace H1Prefix.FiveFiveEight.Root67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,13),(1,12)],[3,4,6,8,9,11,14,15,16,17],[(28122319,false,24620438726024),(14398628111,false,1695589277667736),(14398628113,false,1869342741664024),(28122321,false,23541126866312),(28122830,false,24620438726024),(28122832,false,23508807656840),(28122833,false,177472649897033),(28123342,false,151050113852513),(28123343,false,23508807656840),(28123345,false,24628491789704),(28123854,false,23541126866312),(14399414030,false,1856131473641764),(14399414032,false,1761563951534233),(28123856,false,24628491789704),(28907215,false,152163783353441),(14800494863,false,1858316939858212),(14800494865,false,1857248150458660),(28907217,false,151084471493729),(28909259,false,151050113852513),(28909264,false,46804692441668),(28909265,false,151084471493729),(28909771,false,151050113852513),(28909775,false,152163783353441),(28909777,false,151084471493729),(28910283,false,151050113852513),(28910287,false,152163783353441),(28910288,false,46824878578244),(29169358,false,24606481130888),(29169360,false,24608091743624),(29169361,false,177472649897033),(29170891,false,24606481130888),(29170896,false,152151650280545),(29170897,false,22441842779528),(29171915,false,24608091743624),(29171918,false,152163783353441),(29171921,false,22443453392264),(29172427,false,178537790252105),(29172430,false,22441842779528),(29172432,false,22443453392264),(29431502,false,45703156013636),(29431503,false,152151650280545),(29431505,false,152171836417121),(29433035,false,178537790252105),(29433039,false,152151650280545),(29433041,false,152171836417121),(29433547,false,178537790252105),(29433550,false,46816825514564),(29433553,false,152171836417121),(29434571,false,178537790252105),(29434574,false,45737513654852),(29434575,false,152151650280545),(29693646,false,151084471493729),(15203147534,false,1857248150458660),(15203147536,false,1858320966390052),(29693648,false,24611312969096),(29695179,false,178537790252105),(29695183,false,22438621554056),(29695184,false,152171836417121),(29695691,false,178537790252105),(29695694,false,22438621554056),(29695696,false,152171836417121),(29696203,false,24611312969096),(29696206,false,151084471493729),(29696207,false,89509572191369)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root67
end

section
namespace H1Prefix.FiveFiveEight.Root68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,13),(1,14)],[3,4,6,8,9,11,12,15,16,17],[(28121295,false,24620388394376),(14398103823,false,1871511079391512),(14398103825,false,1870442289991960),(28121297,false,177472750560329),(28122828,false,24620388394376),(28122832,false,46804692441668),(28122833,false,177472750560329),(28123340,false,152149511185505),(28123343,false,178552062420041),(28123345,false,22429546128776),(28123852,false,152149511185505),(28123855,false,178552062420041),(28123856,false,22429546128776),(28382927,false,178552062420041),(14532059407,false,1871511079391512),(14532059409,false,1856148602130724),(28382929,false,151084370830433),(28384971,false,152149511185505),(28384976,false,46804692441668),(28384977,false,151084370830433),(28385483,false,152149511185505),(28385487,false,178552062420041),(28385489,false,151084370830433),(28385995,false,152149511185505),(28385999,false,178552062420041),(28386000,false,46824878578244),(29169356,false,24606430799240),(29169360,false,23508644078984),(29169361,false,177472750560329),(29169867,false,24606430799240),(29169872,false,152151650280545),(29169873,false,23541290444168),(29171915,false,23508644078984),(14936021259,false,1869325613175064),(14936021265,false,1870442289991960),(29171921,false,23543001720200),(29172427,false,177438392919113),(29172428,false,23541290444168),(29172432,false,23543001720200),(29431500,false,46802553346628),(29431503,false,152151650280545),(29431505,false,152171836417121),(29432011,false,177438392919113),(29432015,false,152151650280545),(29432017,false,152171836417121),(29433547,false,177438392919113),(15069976843,false,1869325613175064),(15069976849,false,1858320966390052),(29433553,false,152171836417121),(29434571,false,177438392919113),(29434572,false,45737412991556),(29434575,false,152151650280545),(29693644,false,22438143403400),(29693647,false,178552062420041),(29693648,false,23511865304456),(29694155,false,22438143403400),(29694159,false,23538069218696),(29694160,false,152171836417121),(29695691,false,177438392919113),(29695692,false,23538069218696),(29695696,false,24611791119752),(29696203,false,23511865304456),(29696204,false,151084370830433),(29696207,false,24611791119752)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root68
end

section
namespace H1Prefix.FiveFiveEight.Root69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,13),(1,15)],[3,4,6,8,9,11,12,14,16,17],[(28121294,false,151050113852513),(28121296,false,178539929347145),(28121297,false,45737412991556),(28122316,false,152149511185505),(28122320,false,178539929347145),(28122321,false,45737513654852),(28123340,false,152149511185505),(28123342,false,151050113852513),(28123345,false,46824878578244),(28123852,false,152149511185505),(28123854,false,151050113852513),(28123856,false,178539929347145),(28382926,false,24606481130888),(28382928,false,24608091743624),(28382929,false,151084370830433),(28384459,false,24606481130888),(28384464,false,178539929347145),(28384465,false,22441842779528),(28385483,false,24608091743624),(28385486,false,178552062420041),(28385489,false,22443453392264),(28385995,false,152149511185505),(28385998,false,22441842779528),(28386000,false,22443453392264),(28907212,false,24606430799240),(28907216,false,23508644078984),(28907217,false,151084471493729),(28907723,false,24606430799240),(28907728,false,178539929347145),(28907729,false,23541290444168),(28909771,false,23508644078984),(14801803531,false,1856131473641764),(14801803537,false,1857248150458660),(28909777,false,23543001720200),(28910283,false,151050113852513),(28910284,false,23541290444168),(28910288,false,23543001720200),(29431500,false,22421983798664),(29431502,false,178552062420041),(29431505,false,152171836417121),(29432011,false,22421983798664),(29432014,false,178552062420041),(29432017,false,152171836417121),(29433035,false,45703156013636),(15069714699,false,1445052023081545),(15069714705,false,1858320966390052),(29433041,false,24627950724488),(15070500620,false,1693426249929112),(15070500622,false,1871511079391512),(29434572,false,89509572191369),(29434574,false,24627950724488),(29693644,false,151084370830433),(29693646,false,151084471493729),(29693648,false,152171836417121),(29694155,false,46802553346628),(29694158,false,151084471493729),(29694160,false,152171836417121),(29695179,false,45703156013636),(29695180,false,151084370830433),(29695184,false,152171836417121),(15204456204,false,1856148602130724),(15204456206,false,1857248150458660),(29696204,false,151084370830433),(29696206,false,151084471493729)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root69
end

section
namespace H1Prefix.FiveFiveEight.Root70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,13),(1,16)],[3,4,6,8,9,11,12,14,15,17],[(28121294,false,151050113852513),(28121295,false,24621193700744),(28121297,false,24627636151688),(28122316,false,152149511185505),(28122319,false,22422298371464),(28122321,false,22428740822408),(28122828,false,24621193700744),(28122830,false,22422298371464),(28122833,false,178560115483721),(28123852,false,24627636151688),(28123854,false,22428740822408),(28123855,false,178539929347145),(28382926,false,45703156013636),(28382927,false,178539929347145),(28382929,false,151084370830433),(28384459,false,152149511185505),(28384463,false,178539929347145),(28384465,false,151084370830433),(28384971,false,152149511185505),(28384974,false,46816825514564),(28384977,false,151084370830433),(28385995,false,152149511185505),(28385998,false,45737513654852),(28385999,false,178539929347145),(28907212,false,46802553346628),(28907215,false,152163783353441),(28907217,false,151084471493729),(28907723,false,151050113852513),(28907727,false,152163783353441),(28907729,false,151084471493729),(28909259,false,151050113852513),(14801541387,false,1856131473641764),(14801541393,false,1857248150458660),(28909265,false,151084471493729),(28910283,false,151050113852513),(28910284,false,45737412991556),(28910287,false,152163783353441),(29169356,false,22421983798664),(29169358,false,152163783353441),(29169361,false,178560115483721),(29169867,false,22421983798664),(29169870,false,152163783353441),(29169873,false,178560115483721),(29170891,false,89479341745289),(14935496971,false,1693405094908312),(14935496977,false,1871515105923352),(29170897,false,24627950724488),(14936282892,false,1445060076145225),(14936282894,false,1858316939858212),(29172428,false,45737412991556),(29172430,false,24627950724488),(29693644,false,24610457331080),(29693646,false,23511059998088),(29693647,false,178539929347145),(29694155,false,24610457331080),(29694158,false,151084471493729),(29694159,false,23538874525064),(29695179,false,23511059998088),(29695180,false,151084370830433),(29695183,false,23538975188360),(15204194060,false,1856148602130724),(15204194062,false,1857248150458660),(29695692,false,23538874525064),(29695694,false,23538975188360)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root70
end

section
namespace H1Prefix.FiveFiveEight.Root71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,13),(1,17)],[3,4,6,8,9,11,12,14,15,16],[(28121294,false,151050113852513),(14398103310,false,1856131473641764),(14398103312,false,1871515105923352),(28121296,false,178560115483721),(28122316,false,152149511185505),(28122319,false,46816825514564),(28122320,false,178560115483721),(28122828,false,152149511185505),(28122830,false,151050113852513),(28122832,false,178560115483721),(28123340,false,152149511185505),(28123342,false,151050113852513),(28123343,false,46804692441668),(28382926,false,177472750560329),(14532058894,false,1870442289991960),(14532058896,false,1871515105923352),(28382928,false,24611312969096),(28384459,false,152149511185505),(28384463,false,22438621554056),(28384464,false,178560115483721),(28384971,false,152149511185505),(28384974,false,22438621554056),(28384976,false,178560115483721),(28385483,false,24611312969096),(28385486,false,177472750560329),(28385487,false,46804692441668),(28907212,false,22438143403400),(28907215,false,152163783353441),(28907216,false,23511865304456),(28907723,false,22438143403400),(28907727,false,23538069218696),(28907728,false,178560115483721),(28909259,false,151050113852513),(28909260,false,23538069218696),(28909264,false,24611791119752),(28909771,false,23511865304456),(28909772,false,177472649897033),(28909775,false,24611791119752),(29169356,false,177472649897033),(29169358,false,152163783353441),(29169360,false,152151650280545),(29169867,false,46802553346628),(29169870,false,152163783353441),(29169872,false,152151650280545),(29170891,false,45703156013636),(29170892,false,177472649897033),(29170896,false,152151650280545),(14936020748,false,1869342741664024),(14936020750,false,1858316939858212),(29171916,false,177472649897033),(29171918,false,152163783353441),(29431500,false,24610457331080),(29431502,false,23511059998088),(29431503,false,152151650280545),(29432011,false,24610457331080),(29432014,false,177472750560329),(29432015,false,23538874525064),(29433035,false,23511059998088),(29433036,false,177472649897033),(29433039,false,23538975188360),(15069976332,false,1869342741664024),(15069976334,false,1870442289991960),(29433548,false,23538874525064),(29433550,false,23538975188360)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root71
end

section
namespace H1Prefix.FiveFiveEight.Root72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,14),(1,11)],[3,4,6,8,9,12,13,15,16,17],[(28383951,false,22421442733448),(14532583695,false,1870411568812312),(14532583697,false,1694520450519448),(28383953,false,88412313953417),(28384973,false,22421442733448),(28384976,false,90578789409929),(28384977,false,88412515280009),(28385485,false,152163280036961),(28385487,false,176353041261641),(28385489,false,24628491789704),(28385997,false,152163280036961),(28385999,false,176353041261641),(28386000,false,24628491789704),(28645583,false,176353041261641),(14666539279,false,1870411568812312),(14666539281,false,1857248150458660),(28645585,false,149984973497441),(28647116,false,152163280036961),(28647120,false,89479341745289),(28647121,false,149984973497441),(28647628,false,152163280036961),(28647631,false,176353041261641),(28647633,false,149984973497441),(28648140,false,152163280036961),(28648143,false,176353041261641),(28648144,false,89482562970761),(29169869,false,46816322198084),(29169872,false,152151650280545),(29169873,false,23541277861256),(29170380,false,178537790252105),(29170384,false,23508656661896),(29170385,false,44638015658564),(29171916,false,178537790252105),(29171917,false,23508656661896),(29171921,false,88399627232393),(29172428,false,23541277861256),(29172429,false,44638015658564),(29172432,false,152151650280545),(29432013,false,46816322198084),(29432015,false,24621193700744),(29432017,false,24627636151688),(29432524,false,178537790252105),(29432527,false,22422298371464),(29432529,false,22428740822408),(29433548,false,24621193700744),(29433549,false,22422298371464),(29433553,false,152171836417121),(29434572,false,24627636151688),(29434573,false,22428740822408),(29434575,false,152151650280545),(29694157,false,23537653982600),(29694159,false,23538056635784),(29694160,false,152171836417121),(29694668,false,23537653982600),(29694671,false,176353041261641),(29694672,false,23511877887368),(29695692,false,23538056635784),(29695693,false,149984973497441),(29695696,false,23512280540552),(29696204,false,178537790252105),(29696205,false,23511877887368),(29696207,false,23512280540552)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root72
end

section
namespace H1Prefix.FiveFiveEight.Root73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,14),(1,12)],[3,4,6,8,9,11,13,15,16,17],[(28121807,false,22421442733448),(14398365967,false,1857217429279012),(28121809,false,44638015658564),(28122829,false,22421442733448),(28122832,false,46804692441668),(28122833,false,89511975527561),(28123341,false,178551559103561),(28123343,false,149964762195041),(28123345,false,24628491789704),(28123853,false,178551559103561),(28123855,false,149964762195041),(28123856,false,24628491789704),(28645071,false,44617804356164),(14666277137,false,1857248150458660),(28645073,false,22441616287112),(28647115,false,178537790252105),(28647120,false,24608318236040),(28647121,false,149984973497441),(28647627,false,178537790252105),(28647631,false,24608318236040),(28647633,false,149984973497441),(28648139,false,22441616287112),(28648143,false,89508766885001),(28648144,false,46824878578244),(29169357,false,178551559103561),(29169360,false,24608091743624),(29169361,false,22441817613704),(29170379,false,149964762195041),(29170384,false,24608116909448),(29170385,false,22441842779528),(29171915,false,24608091743624),(29171917,false,24608116909448),(29171921,false,46824878578244),(29172427,false,22441817613704),(29172429,false,22441842779528),(29172432,false,152151650280545),(29431501,false,178551559103561),(29431503,false,152151650280545),(29431505,false,152171836417121),(29432523,false,178537790252105),(29432527,false,152151650280545),(29432529,false,152171836417121),(29433547,false,178537790252105),(29433549,false,178551559103561),(29433553,false,152171836417121),(29434571,false,178537790252105),(29434573,false,178551559103561),(29434575,false,152151650280545),(29693645,false,149984973497441),(29693647,false,22438596388232),(29693648,false,24611312969096),(29694667,false,178537790252105),(29694671,false,22438621554056),(29694672,false,24611338134920),(29695691,false,22438596388232),(29695693,false,22438621554056),(29695696,false,152171836417121),(29696203,false,24611312969096),(29696205,false,24611338134920),(29696207,false,46804692441668)],[[(3,11),(4,13),(6,16),(8,17),(9,15)],[(3,13),(4,11),(6,16),(8,15),(9,17)]]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root73
end

section
namespace H1Prefix.FiveFiveEight.Root74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,14),(1,13)],[3,4,6,8,9,11,12,15,16,17],[(28121295,false,149964762195041),(14398103823,false,1857217429279012),(14398103825,false,1870442289991960),(28121297,false,176373252564041),(28122828,false,152149511185505),(28122832,false,89479354328201),(28122833,false,176373252564041),(28123340,false,152149511185505),(28123343,false,149964762195041),(28123345,false,176373252564041),(28123852,false,152149511185505),(28123855,false,149964762195041),(28123856,false,89482575553673),(28382927,false,88392140399753),(14532059407,false,1694489729339800),(14532059409,false,1870442289991960),(28382929,false,22441616287112),(28384971,false,152149511185505),(28384976,false,24608318236040),(28384977,false,176373252564041),(28385483,false,152149511185505),(28385487,false,24608318236040),(28385489,false,176373252564041),(28385995,false,22441616287112),(28385999,false,88409319220361),(28386000,false,90582035801225),(29169356,false,23506932802952),(29169360,false,23508644078984),(29169361,false,176373252564041),(29169867,false,23506932802952),(29169872,false,152151650280545),(29169873,false,23541290444168),(29171915,false,23508644078984),(29171916,false,178551559103561),(29171921,false,23543001720200),(29172427,false,149964762195041),(29172428,false,23541290444168),(29172432,false,23543001720200),(29431500,false,178551559103561),(29431503,false,22422285788552),(29431505,false,22428728239496),(29432011,false,46802553346628),(29432015,false,24621206283656),(29432017,false,24627648734600),(29433547,false,22422285788552),(29433548,false,24621206283656),(29433553,false,152171836417121),(29434571,false,22428728239496),(29434572,false,24627648734600),(29434575,false,152151650280545),(29693644,false,178551559103561),(29693647,false,44617804356164),(29693648,false,23511865304456),(29694155,false,46802553346628),(29694159,false,23538069218696),(29694160,false,152171836417121),(29695691,false,44617804356164),(29695692,false,23538069218696),(29695696,false,152171836417121),(29696203,false,23511865304456),(29696204,false,178551559103561),(29696207,false,88410174858377)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root74
end

section
namespace H1Prefix.FiveFiveEight.Root75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,14),(1,15)],[3,4,6,8,9,11,12,13,16,17],[(28121293,false,88392140399753),(28121296,false,178539929347145),(28121297,false,23541277861256),(28121804,false,152149511185505),(28121808,false,23508656661896),(28121809,false,44638015658564),(28123340,false,152149511185505),(28123341,false,23508656661896),(28123345,false,46824878578244),(28123852,false,23541277861256),(28123853,false,44638015658564),(28123856,false,178539929347145),(28382925,false,152163280036961),(28382928,false,24608091743624),(28382929,false,22441817613704),(28383947,false,152149511185505),(28383952,false,24608116909448),(28383953,false,22441842779528),(28385483,false,24608091743624),(28385485,false,24608116909448),(28385489,false,46824878578244),(28385995,false,22441817613704),(28385997,false,22441842779528),(28386000,false,178539929347145),(28645068,false,23506932802952),(28645072,false,23508644078984),(28645073,false,149984973497441),(28645579,false,23506932802952),(28645584,false,178539929347145),(28645585,false,23541290444168),(28647627,false,23508644078984),(28647628,false,152163280036961),(28647633,false,23543001720200),(28648139,false,176353041261641),(28648140,false,23541290444168),(28648144,false,23543001720200),(29431500,false,90591891367049),(29431501,false,88392996037769),(29431505,false,22428929566088),(29432011,false,176353041261641),(29432013,false,24621004957064),(29432017,false,152171836417121),(29432523,false,176353041261641),(29432524,false,24621004957064),(29432529,false,152171836417121),(29434571,false,22428929566088),(15070501131,false,1870411568812312),(15070501133,false,1694525798257048),(29434573,false,88410174858377),(29693644,false,89508754302089),(29693645,false,149984973497441),(29693648,false,152171836417121),(29694155,false,176353041261641),(29694157,false,149984973497441),(29694160,false,152171836417121),(29694667,false,176353041261641),(29694668,false,89508766885001),(29694672,false,152171836417121),(29696203,false,176353041261641),(15204456715,false,1870411568812312),(15204456717,false,1857248150458660),(29696205,false,149984973497441)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root75
end

section
namespace H1Prefix.FiveFiveEight.Root76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,14),(1,16)],[3,4,6,8,9,11,12,13,15,17],[(28121293,false,46816322198084),(28121295,false,24621193700744),(28121297,false,24627636151688),(28121804,false,152149511185505),(28121807,false,22422298371464),(28121809,false,22428740822408),(28122828,false,24621193700744),(28122829,false,22422298371464),(28122833,false,178560115483721),(28123852,false,24627636151688),(28123853,false,22428740822408),(28123855,false,149964762195041),(28382925,false,152163280036961),(28382927,false,178539929347145),(28382929,false,178560115483721),(28383947,false,152149511185505),(28383951,false,178539929347145),(28383953,false,178560115483721),(28384971,false,152149511185505),(28384973,false,152163280036961),(28384977,false,178560115483721),(28385995,false,152149511185505),(28385997,false,152163280036961),(28385999,false,178539929347145),(28645068,false,152163280036961),(28645071,false,22422285788552),(28645073,false,22428728239496),(28645579,false,46802553346628),(28645583,false,24621206283656),(28645585,false,24627648734600),(28647115,false,22422285788552),(28647116,false,24621206283656),(28647121,false,149984973497441),(28648139,false,22428728239496),(28648140,false,24627648734600),(28648143,false,178539929347145),(29169356,false,46802553346628),(29169357,false,89479354328201),(29169361,false,22428929566088),(29169867,false,149964762195041),(29169869,false,24621004957064),(29169873,false,178560115483721),(29170379,false,149964762195041),(29170380,false,24621004957064),(29170385,false,178560115483721),(29172427,false,22428929566088),(14936283403,false,1857217429279012),(29172429,false,44638015658564),(29693644,false,24610457331080),(29693645,false,149984973497441),(29693647,false,178539929347145),(29694155,false,24610457331080),(29694157,false,149984973497441),(29694159,false,178539929347145),(29694667,false,89482562970761),(29694668,false,46816322198084),(29694671,false,22439477192072),(29695691,false,44617804356164),(15204194573,false,1857248150458660),(29695693,false,22439477192072)],[[(3,15),(4,17),(6,12),(8,13),(9,11)],[(3,17),(4,15),(6,12),(8,11),(9,13)]]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root76
end

section
namespace H1Prefix.FiveFiveEight.Root77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(2,7),(10,14),(1,17)],[3,4,6,8,9,11,12,13,15,16],[(28121293,false,23537653982600),(28121295,false,23538056635784),(28121296,false,178560115483721),(28121804,false,23537653982600),(28121807,false,149964762195041),(28121808,false,23511877887368),(28122828,false,23538056635784),(28122829,false,176373252564041),(28122832,false,23512280540552),(28123340,false,152149511185505),(28123341,false,23511877887368),(28123343,false,23512280540552),(28382925,false,152163280036961),(28382927,false,22438596388232),(28382928,false,24611312969096),(28383947,false,152149511185505),(28383951,false,22438621554056),(28383952,false,24611338134920),(28384971,false,22438596388232),(28384973,false,22438621554056),(28384976,false,178560115483721),(28385483,false,24611312969096),(28385485,false,24611338134920),(28385487,false,46804692441668),(28645068,false,152163280036961),(28645071,false,44617804356164),(28645072,false,23511865304456),(28645579,false,88412313953417),(28645583,false,23538069218696),(28645584,false,178560115483721),(28647115,false,44617804356164),(28647116,false,23538069218696),(28647120,false,178560115483721),(28647627,false,23511865304456),(28647628,false,152163280036961),(28647631,false,46804692441668),(29169356,false,89511975527561),(29169357,false,176373252564041),(29169360,false,152151650280545),(29169867,false,149964762195041),(29169869,false,176373252564041),(29169872,false,152151650280545),(29170379,false,149964762195041),(29170380,false,89511988110473),(29170384,false,152151650280545),(29171915,false,149964762195041),(14936021259,false,1857217429279012),(14936021261,false,1870442289991960),(29171917,false,176373252564041),(29431500,false,24610457331080),(29431501,false,176373252564041),(29431503,false,152151650280545),(29432011,false,24610457331080),(29432013,false,176373252564041),(29432015,false,152151650280545),(29432523,false,88399425905801),(29432524,false,90598346400905),(29432527,false,22439477192072),(29433547,false,88399627232393),(15069976843,false,1694495077077400),(15069976845,false,1870442289991960),(29433549,false,22439477192072)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root77
end

section
namespace H1Prefix.FiveFiveEight.Root78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,7),(10,13),(11,14)],[3,4,8,9,12,15,16,17],[(0,false,45221996995657)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root78
end

section
namespace H1Prefix.FiveFiveEight.Root79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,7),(10,13),(11,15)],[3,4,8,9,12,14,16,17],[(0,false,45221996995657)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root79
end

section
namespace H1Prefix.FiveFiveEight.Root80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,7),(10,13),(11,16)],[3,4,8,9,12,14,15,17],[(0,false,45221996995657)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root80
end

section
namespace H1Prefix.FiveFiveEight.Root81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,7),(10,13),(14,17)],[3,4,8,9,11,12,15,16],[(0,false,45235740681289)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root81
end

section
namespace H1Prefix.FiveFiveEight.Root82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,7),(10,14),(11,15)],[3,4,8,9,12,13,16,17],[(0,false,45221996995657)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root82
end

section
namespace H1Prefix.FiveFiveEight.Root83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,7),(10,14),(12,16)],[3,4,8,9,11,13,15,17],[(0,false,45235740681289)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root83
end

section
namespace H1Prefix.FiveFiveEight.Root84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,8),(10,13),(11,14)],[3,4,7,9,12,15,16,17],[(0,false,46252789143622)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root84
end

section
namespace H1Prefix.FiveFiveEight.Root85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,8),(10,13),(11,15)],[3,4,7,9,12,14,16,17],[(0,false,46252789143622)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root85
end

section
namespace H1Prefix.FiveFiveEight.Root86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,8),(10,13),(11,16)],[3,4,7,9,12,14,15,17],[(0,false,46252789143622)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root86
end

section
namespace H1Prefix.FiveFiveEight.Root87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,8),(10,13),(14,17)],[3,4,7,9,11,12,15,16],[(0,false,46266532829254)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root87
end

section
namespace H1Prefix.FiveFiveEight.Root88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,8),(10,14),(11,15)],[3,4,7,9,12,13,16,17],[(0,false,46252789143622)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root88
end

section
namespace H1Prefix.FiveFiveEight.Root89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,8),(10,14),(12,16)],[3,4,7,9,11,13,15,17],[(0,false,46266532829254)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root89
end

section
namespace H1Prefix.FiveFiveEight.Root90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,9),(10,13),(11,14)],[3,4,7,8,12,15,16,17],[(0,false,46252789143622)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root90
end

section
namespace H1Prefix.FiveFiveEight.Root91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,9),(10,13),(11,15)],[3,4,7,8,12,14,16,17],[(0,false,46252789143622)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root91
end

section
namespace H1Prefix.FiveFiveEight.Root92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,9),(10,13),(11,16)],[3,4,7,8,12,14,15,17],[(0,false,46252789143622)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root92
end

section
namespace H1Prefix.FiveFiveEight.Root93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,9),(10,13),(14,17)],[3,4,7,8,11,12,15,16],[(0,false,46266532829254)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root93
end

section
namespace H1Prefix.FiveFiveEight.Root94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,9),(10,14),(11,15)],[3,4,7,8,12,13,16,17],[(0,false,46252789143622)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root94
end

section
namespace H1Prefix.FiveFiveEight.Root95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(2,9),(10,14),(12,16)],[3,4,7,8,11,13,15,17],[(0,false,46266532829254)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root95
end

section
namespace H1Prefix.FiveFiveEight.Root96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(3,8),(10,13),(11,14)],[2,4,7,9,12,15,16,17],[(0,false,46458947782930)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root96
end

section
namespace H1Prefix.FiveFiveEight.Root97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(3,8),(10,13),(11,15)],[2,4,7,9,12,14,16,17],[(0,false,46458947782930)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root97
end

section
namespace H1Prefix.FiveFiveEight.Root98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(3,8),(10,13),(11,16)],[2,4,7,9,12,14,15,17],[(0,false,46458947782930)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root98
end

section
namespace H1Prefix.FiveFiveEight.Root99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(3,8),(10,13),(14,17)],[2,4,7,9,11,12,15,16],[(0,false,46472691468562)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root99
end

section
namespace H1Prefix.FiveFiveEight.Root100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(3,8),(10,14),(11,15)],[2,4,7,9,12,13,16,17],[(0,false,46458947782930)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root100
end

section
namespace H1Prefix.FiveFiveEight.Root101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,6),(3,8),(10,14),(12,16)],[2,4,7,9,11,13,15,17],[(0,false,46472691468562)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root101
end

section
namespace H1Prefix.FiveFiveEight.Root102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(2,9),(10,13),(11,14)],[3,4,6,8,12,15,16,17],[(55439,false,361263198179876),(28385487,false,187542180796996),(28385489,false,187562366933572),(55441,false,374488005415460),(56972,false,361263198179876),(56976,false,396462060540452),(29172428,false,183176366463556),(29172432,false,187562366933572),(29432015,false,169962081688132),(29432017,false,183176366463556),(57487,false,396462060540452),(57489,false,396451538080292),(57996,false,374488005415460),(29695692,false,169962081688132),(29695696,false,187542180796996),(58000,false,396451538080292)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root102
end

section
namespace H1Prefix.FiveFiveEight.Root103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(2,9),(10,13),(11,15)],[3,4,6,8,12,14,16,17],[(55438,false,374457296818724),(55440,false,378869878690340),(55441,false,387682104054308),(56460,false,374457296818724),(56464,false,370073863262756),(56465,false,392080187265572),(57484,false,378869878690340),(57486,false,370073863262756),(57489,false,396451538080292),(57996,false,387682104054308),(57998,false,392080187265572),(58000,false,396451538080292)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root103
end

section
namespace H1Prefix.FiveFiveEight.Root104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(2,9),(10,13),(11,16)],[3,4,6,8,12,14,15,17],[(28384463,false,161166921898564),(28384465,false,178778434247236),(55439,false,370073812931108),(55441,false,387682104054308),(28907727,false,147959784217156),(28907729,false,183176366463556),(56463,false,396447511548452),(56465,false,387682154385956),(56972,false,370073812931108),(56974,false,396447511548452),(29172428,false,183176366463556),(29172430,false,178778434247236),(57996,false,387682104054308),(57998,false,387682154385956),(29695692,false,147959784217156),(29695694,false,161166921898564)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root104
end

section
namespace H1Prefix.FiveFiveEight.Root105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(2,9),(10,13),(14,17)],[3,4,6,8,11,12,15,16],[(54924,false,396460990992932),(28122828,false,165581227629124),(28122832,false,152378531715652),(54928,false,352488388104740),(55435,false,396460990992932),(55439,false,352501490061860),(28385483,false,165555023714884),(28385487,false,152378531715652),(29169356,false,187540041701956),(29169360,false,165555023714884),(56972,false,352501490061860),(56976,false,396462060540452),(57483,false,352488388104740),(29432011,false,187540041701956),(29432015,false,165581227629124),(57487,false,396462060540452)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root105
end

section
namespace H1Prefix.FiveFiveEight.Root106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(2,9),(10,14),(11,15)],[3,4,6,8,12,13,16,17],[(55437,false,396447259890212),(55440,false,378869878690340),(55441,false,352498243670564),(55948,false,396447259890212),(55952,false,352481933070884),(55953,false,392080187265572),(57484,false,378869878690340),(57485,false,352481933070884),(57489,false,396451538080292),(57996,false,352498243670564),(57997,false,392080187265572),(58000,false,396451538080292)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root106
end

section
namespace H1Prefix.FiveFiveEight.Root107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(2,9),(10,14),(12,16)],[3,4,6,8,11,13,15,17],[(28121809,false,152378028399172),(54927,false,378869878690340),(28123853,false,152378028399172),(28645071,false,152357817096772),(28647115,false,152357817096772),(55953,false,392080187265572),(56971,false,378869878690340),(29170385,false,152378028399172),(29172429,false,152378028399172),(29693647,false,152357817096772),(57997,false,392080187265572),(29695691,false,152357817096772)],[[(3,11),(4,13),(6,15),(8,17)],[(3,11),(4,17),(6,15),(8,13)],[(3,13),(4,11),(6,17),(8,15)],[(3,13),(4,15),(6,17),(8,11)],[(3,15),(4,13),(6,11),(8,17)],[(3,15),(4,17),(6,11),(8,13)],[(3,17),(4,11),(6,13),(8,15)],[(3,17),(4,15),(6,13),(8,11)]]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root107
end

section
namespace H1Prefix.FiveFiveEight.Root108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(3,8),(10,13),(11,14)],[2,4,6,9,12,15,16,17],[(39055,false,361881673175177),(19996879,false,1770356068343881),(19996881,false,1783580875579465),(39057,false,375106480410761),(40588,false,361881673175177),(40592,false,397080535535753),(20783820,false,1770356068343881),(20783824,false,1805554930704457),(21043407,false,1805554930704457),(21043409,false,1805544408244297),(41103,false,397080535535753),(41105,false,397070013075593),(41612,false,375106480410761),(21307084,false,1783580875579465),(21307088,false,1805544408244297),(41616,false,397070013075593)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root108
end

section
namespace H1Prefix.FiveFiveEight.Root109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(3,8),(10,13),(11,15)],[2,4,6,9,12,14,16,17],[(39054,false,375075771814025),(39056,false,379488353685641),(39057,false,388300579049609),(40076,false,375075771814025),(40080,false,370692338258057),(40081,false,392698662260873),(41100,false,379488353685641),(41102,false,370692338258057),(41105,false,397070013075593),(41612,false,388300579049609),(41614,false,392698662260873),(41616,false,397070013075593)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root109
end

section
namespace H1Prefix.FiveFiveEight.Root110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(3,8),(10,13),(11,16)],[2,4,6,9,12,14,15,17],[(19995855,false,1779166683095113),(19995857,false,1796774974218313),(39055,false,370692287926409),(39057,false,388300579049609),(20519119,false,1805540381712457),(20519121,false,1796775024549961),(40079,false,397065986543753),(40081,false,388300629381257),(40588,false,370692287926409),(40590,false,397065986543753),(20783820,false,1779166683095113),(20783822,false,1805540381712457),(41612,false,388300579049609),(41614,false,388300629381257),(21307084,false,1796774974218313),(21307086,false,1796775024549961)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root110
end

section
namespace H1Prefix.FiveFiveEight.Root111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(3,8),(10,13),(14,17)],[2,4,6,9,11,12,15,16],[(38540,false,397079465988233),(19734220,false,1805553861156937),(19734224,false,1761581258268745),(38544,false,353106863100041),(39051,false,397079465988233),(39055,false,353119965057161),(19996875,false,1805553861156937),(19996879,false,1761594360225865),(20780748,false,1761594360225865),(20780752,false,1805554930704457),(40588,false,353119965057161),(40592,false,397080535535753),(41099,false,353106863100041),(21043403,false,1761581258268745),(21043407,false,1805554930704457),(41103,false,397080535535753)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root111
end

section
namespace H1Prefix.FiveFiveEight.Root112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(3,8),(10,14),(11,15)],[2,4,6,9,12,13,16,17],[(39053,false,397065734885513),(39056,false,379488353685641),(39057,false,353116718665865),(39564,false,397065734885513),(39568,false,353100408066185),(39569,false,392698662260873),(41100,false,379488353685641),(41101,false,353100408066185),(41105,false,397070013075593),(41612,false,353116718665865),(41613,false,392698662260873),(41616,false,397070013075593)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root112
end

section
namespace H1Prefix.FiveFiveEight.Root113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entry : Entry := ⟨[(0,5),(1,7),(3,8),(10,14),(12,16)],[2,4,6,9,11,13,15,17],[(19733199,false,1787962748854345),(19733201,false,1590479141751313),(38543,false,379488353685641),(19735245,false,1590479141751313),(19735247,false,1787962748854345),(20256463,false,1577268833176081),(20256465,false,1801173057429577),(20258507,false,1577268833176081),(20258513,false,1801173057429577),(39569,false,392698662260873),(40587,false,379488353685641),(20781771,false,1787962748854345),(20781777,false,1590479141751313),(20783819,false,1787962748854345),(20783821,false,1590479141751313),(21305037,false,1801173057429577),(21305039,false,1577268833176081),(41613,false,392698662260873),(21307083,false,1577268833176081),(21307085,false,1801173057429577)],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check entry = true := by decide +kernel
end H1Prefix.FiveFiveEight.Root113
end

section
namespace H1Prefix.FiveFiveEight
open H1Prefix.Seals
def degreeMask (es : List (Edge Nat)) (m v : Nat) : Nat :=
  (es.zipIdx.filter fun ei => m.testBit ei.2 && (ei.1.1 == v || ei.1.2 == v)).length
def maskSize (k m : Nat) : Nat :=
  ((List.range k).filter fun i => m.testBit i).length
def memberCheck (es : List (Edge Nat)) (m : Nat) : Bool :=
  decide (m < 2^es.length) && (verts.all fun v => decide (degreeMask es m v % 2 = 0))
def coverCheck (es : List (Edge Nat)) (ms : List Nat) : Bool :=
  (ms.all (memberCheck es)) &&
    (((List.range es.length).all fun i => ms.any fun m => m.testBit i) &&
      decide ((ms.map (maskSize es.length)).sum ≤ 37))
structure PhysicalCover (es : List (Edge Nat)) (ms : List Nat) : Prop where
  inRange : ∀ m ∈ ms, m < 2^es.length
  even : ∀ m ∈ ms, ∀ v < 18, degreeMask es m v % 2 = 0
  covered : ∀ i < es.length, ∃ m ∈ ms, m.testBit i = true
  budget : (ms.map (maskSize es.length)).sum ≤ 37
theorem coverCheck_sound (es : List (Edge Nat)) (ms : List Nat)
    (hc : coverCheck es ms = true) : PhysicalCover es ms := by
  simp only [coverCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hm,he,hb⟩ := hc
  refine ⟨?_,?_,?_,hb⟩
  · intro m h
    have hv := List.all_eq_true.mp hm m h
    simp only [memberCheck,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact hv.1
  · intro m h v hv
    have h' := List.all_eq_true.mp hm m h
    simp only [memberCheck,Bool.and_eq_true,decide_eq_true_eq] at h'
    exact of_decide_eq_true (List.all_eq_true.mp h'.2 v (List.mem_range.mpr hv))
  · intro i hi
    exact List.any_eq_true.mp (List.all_eq_true.mp he i (List.mem_range.mpr hi))
end H1Prefix.FiveFiveEight
end

section
namespace H1Prefix.FiveFiveEight
open H1Prefix.Seals

structure Witness where
  fixed : List (Edge Nat)
  suffix : List (Edge Nat)
  masks : List Nat

def witnessTable : List Witness := [
  ⟨[(0,5),(2,7),(10,14),(1,12)], [(3,11),(4,13),(6,16),(8,17),(9,15)], [11276397, 261120, 72893851, 50397984]⟩,
  ⟨[(0,5),(2,7),(10,14),(1,12)], [(3,13),(4,11),(6,16),(8,15),(9,17)], [84738652, 13640712, 36204674, 119967009]⟩,
  ⟨[(0,5),(2,7),(10,14),(1,16)], [(3,15),(4,17),(6,12),(8,13),(9,11)], [69928546, 26619952, 6324249, 100669696, 38297732]⟩,
  ⟨[(0,5),(2,7),(10,14),(1,16)], [(3,17),(4,15),(6,12),(8,11),(9,13)], [69526017, 13778952, 51120316, 120264002]⟩,
  ⟨[(0,5),(1,7),(2,9),(10,14),(12,16)], [(3,11),(4,13),(6,15),(8,17)], [56398418, 80808196, 27272200, 103694497]⟩,
  ⟨[(0,5),(1,7),(2,9),(10,14),(12,16)], [(3,11),(4,17),(6,15),(8,13)], [26084470, 2112512, 2342912, 1573277, 104895264]⟩,
  ⟨[(0,5),(1,7),(2,9),(10,14),(12,16)], [(3,13),(4,11),(6,17),(8,15)], [787329, 80777476, 52806704, 53098574]⟩,
  ⟨[(0,5),(1,7),(2,9),(10,14),(12,16)], [(3,13),(4,15),(6,17),(8,11)], [100795584, 1311235, 26763669, 6343680, 46469176]⟩,
  ⟨[(0,5),(1,7),(2,9),(10,14),(12,16)], [(3,15),(4,13),(6,11),(8,17)], [103662753, 1311260, 104479042, 29397000]⟩,
  ⟨[(0,5),(1,7),(2,9),(10,14),(12,16)], [(3,15),(4,17),(6,11),(8,13)], [56429138, 80777476, 27410440, 103556257]⟩,
  ⟨[(0,5),(1,7),(2,9),(10,14),(12,16)], [(3,17),(4,11),(6,13),(8,15)], [50600912, 76120198, 45228603, 6343680]⟩,
  ⟨[(0,5),(1,7),(2,9),(10,14),(12,16)], [(3,17),(4,15),(6,13),(8,11)], [56398418, 80808196, 27410440, 103556257]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witnessTable_checked : witnessTable.all (fun w => coverCheck ((rings ++ w.fixed) ++ w.suffix) w.masks) = true := by decide +kernel

theorem witness_valid (w : Witness) (hw : w ∈ witnessTable) :
    PhysicalCover ((rings ++ w.fixed) ++ w.suffix) w.masks :=
  coverCheck_sound _ _ (List.all_eq_true.mp witnessTable_checked w hw)
end H1Prefix.FiveFiveEight
end

section
namespace H1Prefix.FiveFiveEight
open H1Prefix.Seals

def candidates (e : Entry) : List Witness := witnessTable.filter fun w => w.fixed == e.fixed
structure Block where
  entry : Entry
  checked : check entry = true
  captured : entry.exceptions = (candidates entry).map Witness.suffix

def blocks : List Block := [
  ⟨Root00.entry, Root00.checked, by decide +kernel⟩,
  ⟨Root01.entry, Root01.checked, by decide +kernel⟩,
  ⟨Root02.entry, Root02.checked, by decide +kernel⟩,
  ⟨Root03.entry, Root03.checked, by decide +kernel⟩,
  ⟨Root04.entry, Root04.checked, by decide +kernel⟩,
  ⟨Root05.entry, Root05.checked, by decide +kernel⟩,
  ⟨Root06.entry, Root06.checked, by decide +kernel⟩,
  ⟨Root07.entry, Root07.checked, by decide +kernel⟩,
  ⟨Root08.entry, Root08.checked, by decide +kernel⟩,
  ⟨Root09.entry, Root09.checked, by decide +kernel⟩,
  ⟨Root10.entry, Root10.checked, by decide +kernel⟩,
  ⟨Root11.entry, Root11.checked, by decide +kernel⟩,
  ⟨Root12.entry, Root12.checked, by decide +kernel⟩,
  ⟨Root13.entry, Root13.checked, by decide +kernel⟩,
  ⟨Root14.entry, Root14.checked, by decide +kernel⟩,
  ⟨Root15.entry, Root15.checked, by decide +kernel⟩,
  ⟨Root16.entry, Root16.checked, by decide +kernel⟩,
  ⟨Root17.entry, Root17.checked, by decide +kernel⟩,
  ⟨Root18.entry, Root18.checked, by decide +kernel⟩,
  ⟨Root19.entry, Root19.checked, by decide +kernel⟩,
  ⟨Root20.entry, Root20.checked, by decide +kernel⟩,
  ⟨Root21.entry, Root21.checked, by decide +kernel⟩,
  ⟨Root22.entry, Root22.checked, by decide +kernel⟩,
  ⟨Root23.entry, Root23.checked, by decide +kernel⟩,
  ⟨Root24.entry, Root24.checked, by decide +kernel⟩,
  ⟨Root25.entry, Root25.checked, by decide +kernel⟩,
  ⟨Root26.entry, Root26.checked, by decide +kernel⟩,
  ⟨Root27.entry, Root27.checked, by decide +kernel⟩,
  ⟨Root28.entry, Root28.checked, by decide +kernel⟩,
  ⟨Root29.entry, Root29.checked, by decide +kernel⟩,
  ⟨Root30.entry, Root30.checked, by decide +kernel⟩,
  ⟨Root31.entry, Root31.checked, by decide +kernel⟩,
  ⟨Root32.entry, Root32.checked, by decide +kernel⟩,
  ⟨Root33.entry, Root33.checked, by decide +kernel⟩,
  ⟨Root34.entry, Root34.checked, by decide +kernel⟩,
  ⟨Root35.entry, Root35.checked, by decide +kernel⟩,
  ⟨Root36.entry, Root36.checked, by decide +kernel⟩,
  ⟨Root37.entry, Root37.checked, by decide +kernel⟩,
  ⟨Root38.entry, Root38.checked, by decide +kernel⟩,
  ⟨Root39.entry, Root39.checked, by decide +kernel⟩,
  ⟨Root40.entry, Root40.checked, by decide +kernel⟩,
  ⟨Root41.entry, Root41.checked, by decide +kernel⟩,
  ⟨Root42.entry, Root42.checked, by decide +kernel⟩,
  ⟨Root43.entry, Root43.checked, by decide +kernel⟩,
  ⟨Root44.entry, Root44.checked, by decide +kernel⟩,
  ⟨Root45.entry, Root45.checked, by decide +kernel⟩,
  ⟨Root46.entry, Root46.checked, by decide +kernel⟩,
  ⟨Root47.entry, Root47.checked, by decide +kernel⟩,
  ⟨Root48.entry, Root48.checked, by decide +kernel⟩,
  ⟨Root49.entry, Root49.checked, by decide +kernel⟩,
  ⟨Root50.entry, Root50.checked, by decide +kernel⟩,
  ⟨Root51.entry, Root51.checked, by decide +kernel⟩,
  ⟨Root52.entry, Root52.checked, by decide +kernel⟩,
  ⟨Root53.entry, Root53.checked, by decide +kernel⟩,
  ⟨Root54.entry, Root54.checked, by decide +kernel⟩,
  ⟨Root55.entry, Root55.checked, by decide +kernel⟩,
  ⟨Root56.entry, Root56.checked, by decide +kernel⟩,
  ⟨Root57.entry, Root57.checked, by decide +kernel⟩,
  ⟨Root58.entry, Root58.checked, by decide +kernel⟩,
  ⟨Root59.entry, Root59.checked, by decide +kernel⟩,
  ⟨Root60.entry, Root60.checked, by decide +kernel⟩,
  ⟨Root61.entry, Root61.checked, by decide +kernel⟩,
  ⟨Root62.entry, Root62.checked, by decide +kernel⟩,
  ⟨Root63.entry, Root63.checked, by decide +kernel⟩,
  ⟨Root64.entry, Root64.checked, by decide +kernel⟩,
  ⟨Root65.entry, Root65.checked, by decide +kernel⟩,
  ⟨Root66.entry, Root66.checked, by decide +kernel⟩,
  ⟨Root67.entry, Root67.checked, by decide +kernel⟩,
  ⟨Root68.entry, Root68.checked, by decide +kernel⟩,
  ⟨Root69.entry, Root69.checked, by decide +kernel⟩,
  ⟨Root70.entry, Root70.checked, by decide +kernel⟩,
  ⟨Root71.entry, Root71.checked, by decide +kernel⟩,
  ⟨Root72.entry, Root72.checked, by decide +kernel⟩,
  ⟨Root73.entry, Root73.checked, by decide +kernel⟩,
  ⟨Root74.entry, Root74.checked, by decide +kernel⟩,
  ⟨Root75.entry, Root75.checked, by decide +kernel⟩,
  ⟨Root76.entry, Root76.checked, by decide +kernel⟩,
  ⟨Root77.entry, Root77.checked, by decide +kernel⟩,
  ⟨Root78.entry, Root78.checked, by decide +kernel⟩,
  ⟨Root79.entry, Root79.checked, by decide +kernel⟩,
  ⟨Root80.entry, Root80.checked, by decide +kernel⟩,
  ⟨Root81.entry, Root81.checked, by decide +kernel⟩,
  ⟨Root82.entry, Root82.checked, by decide +kernel⟩,
  ⟨Root83.entry, Root83.checked, by decide +kernel⟩,
  ⟨Root84.entry, Root84.checked, by decide +kernel⟩,
  ⟨Root85.entry, Root85.checked, by decide +kernel⟩,
  ⟨Root86.entry, Root86.checked, by decide +kernel⟩,
  ⟨Root87.entry, Root87.checked, by decide +kernel⟩,
  ⟨Root88.entry, Root88.checked, by decide +kernel⟩,
  ⟨Root89.entry, Root89.checked, by decide +kernel⟩,
  ⟨Root90.entry, Root90.checked, by decide +kernel⟩,
  ⟨Root91.entry, Root91.checked, by decide +kernel⟩,
  ⟨Root92.entry, Root92.checked, by decide +kernel⟩,
  ⟨Root93.entry, Root93.checked, by decide +kernel⟩,
  ⟨Root94.entry, Root94.checked, by decide +kernel⟩,
  ⟨Root95.entry, Root95.checked, by decide +kernel⟩,
  ⟨Root96.entry, Root96.checked, by decide +kernel⟩,
  ⟨Root97.entry, Root97.checked, by decide +kernel⟩,
  ⟨Root98.entry, Root98.checked, by decide +kernel⟩,
  ⟨Root99.entry, Root99.checked, by decide +kernel⟩,
  ⟨Root100.entry, Root100.checked, by decide +kernel⟩,
  ⟨Root101.entry, Root101.checked, by decide +kernel⟩,
  ⟨Root102.entry, Root102.checked, by decide +kernel⟩,
  ⟨Root103.entry, Root103.checked, by decide +kernel⟩,
  ⟨Root104.entry, Root104.checked, by decide +kernel⟩,
  ⟨Root105.entry, Root105.checked, by decide +kernel⟩,
  ⟨Root106.entry, Root106.checked, by decide +kernel⟩,
  ⟨Root107.entry, Root107.checked, by decide +kernel⟩,
  ⟨Root108.entry, Root108.checked, by decide +kernel⟩,
  ⟨Root109.entry, Root109.checked, by decide +kernel⟩,
  ⟨Root110.entry, Root110.checked, by decide +kernel⟩,
  ⟨Root111.entry, Root111.checked, by decide +kernel⟩,
  ⟨Root112.entry, Root112.checked, by decide +kernel⟩,
  ⟨Root113.entry, Root113.checked, by decide +kernel⟩
]

def Reduced (e : Entry) (m : List (Edge Nat)) : Prop :=
  (∃ col, colorProperty verts ((rings ++ e.fixed) ++ m) col) ∨
  (∃ s, cutProperty verts ((rings ++ e.fixed) ++ m) s) ∨
  (∃ ms, PhysicalCover ((rings ++ e.fixed) ++ m) ms)

theorem block_outcome (b : Block) {m} (hm : Suffix allowed b.entry.free m) :
    Reduced b.entry m := by
  rcases outcome b.entry b.checked hm with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rw [b.captured] at h
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    have hp := List.mem_filter.mp hw
    have hf : w.fixed = b.entry.fixed := eq_of_beq hp.2
    refine Or.inr (Or.inr ⟨w.masks, ?_⟩)
    simpa only [hf,he] using witness_valid w hp.1
theorem blocks_count : blocks.length = 114 := rfl
end H1Prefix.FiveFiveEight
end

section
namespace H1Prefix.FiveFiveEight
open H1Prefix.Seals
def markedCut (b i : Nat) : Bool := b.testBit i
def knownCut (b : Nat) : Bool := ([15391,138271,199711,230431] : List Nat).contains b
def safe (e : Entry) : Bool := e.certs.all fun (_,q,b) => !q || knownCut b
def KnownOutcome (e : Entry) (m : List (Edge Nat)) : Prop :=
  (∃ col, colorProperty verts ((rings ++ e.fixed) ++ m) col) ∨
  (∃ b : Nat, knownCut b=true ∧ cutProperty verts ((rings ++ e.fixed) ++ m) (markedCut b)) ∨ m∈e.exceptions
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
      refine Or.inr (Or.inl ⟨bits,hb,?_⟩)
      simpa only [List.append_assoc] using cutSeal_sound hs hc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_safe : blocks.all (fun b => safe b.entry) = true := by decide +kernel
theorem safe_outcome (b : Block) (hb : b∈blocks)
    {m : List (Edge Nat)} (hm : Suffix allowed b.entry.free m) :
    (∃ col, colorProperty verts ((rings ++ b.entry.fixed) ++ m) col) ∨
    (∃ x : Nat, knownCut x=true ∧ cutProperty verts ((rings ++ b.entry.fixed) ++ m) (markedCut x)) ∨
    (∃ ms, PhysicalCover ((rings ++ b.entry.fixed) ++ m) ms) := by
  have hS := List.all_eq_true.mp all_safe b hb
  have ht : KnownOutcome b.entry m := by
    simpa using verifyAny_sound allowed (certGate b.entry) (fun p => decide (p∈b.entry.exceptions))
      (KnownOutcome b.entry) (safe_seal_sound b.entry hS)
      (by intro p h; exact Or.inr (Or.inr (of_decide_eq_true h))) hm 8 [] b.checked
  rcases ht with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rw [b.captured] at h
    obtain ⟨w,hw,he⟩ := List.mem_map.mp h
    have hp := List.mem_filter.mp hw
    have hf : w.fixed = b.entry.fixed := eq_of_beq hp.2
    refine Or.inr (Or.inr ⟨w.masks,?_⟩)
    simpa only [hf,he] using witness_valid w hp.1
end H1Prefix.FiveFiveEight
end

section
namespace H1Prefix.FiveFiveEightLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)
open H1Prefix.FiveFiveEight (knownCut markedCut)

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

private theorem mask_15391 : ∀ x : Chart, (tag x=0 → markedCut 15391 (label x)=true) ∧
          (tag x=1 → markedCut 15391 (label x)=false) := by decide +kernel
private theorem mask_138271 : ∀ x : Chart, (tag x=0 → markedCut 138271 (label x)=true) ∧
          (tag x=1 → markedCut 138271 (label x)=false) := by decide +kernel
private theorem mask_199711 : ∀ x : Chart, (tag x=0 → markedCut 199711 (label x)=true) ∧
          (tag x=1 → markedCut 199711 (label x)=false) := by decide +kernel
private theorem mask_230431 : ∀ x : Chart, (tag x=0 → markedCut 230431 (label x)=true) ∧
          (tag x=1 → markedCut 230431 (label x)=false) := by decide +kernel
theorem mask_rules (b : Nat) (h : knownCut b=true) :
    ∀ x : Chart, (tag x=0 → markedCut b (label x)=true) ∧
                    (tag x=1 → markedCut b (label x)=false) := by
  simp [knownCut] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact mask_15391
  · exact mask_138271
  · exact mask_199711
  · exact mask_230431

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

end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.FiveFiveEightLinked
open Finset

def D {n : Nat} [NeZero n] (a : Fin n) (rev : Bool) : Fin n ≃ Fin n where
  toFun x := if rev then a-x else a+x
  invFun x := if rev then a-x else x-a
  left_inv x := by cases rev <;> simp
  right_inv x := by cases rev <;> simp
def move (a : Fin 5 × Bool) (b : Fin 5 × Bool) (c : Fin 8 × Bool) : Chart ≃ Chart :=
  Equiv.sumCongr (D a.1 a.2) (Equiv.sumCongr (D b.1 b.2) (D c.1 c.2))
private theorem D5x_pres :
    ∀ (a : Fin 5) (r : Bool) (x y : Fin 5),
      (D a r y = D a r x+1 ∨ D a r x = D a r y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
private theorem D5_pres :
    ∀ (a : Fin 5) (r : Bool) (x y : Fin 5),
      (D a r y = D a r x+1 ∨ D a r x = D a r y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
private theorem D8_pres :
    ∀ (a : Fin 8) (r : Bool) (x y : Fin 8),
      (D a r y = D a r x+1 ∨ D a r x = D a r y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
theorem move_pres (a : Fin 5 × Bool) (b : Fin 5 × Bool) (c : Fin 8 × Bool) (x y : Chart) :
    ringAdj (move a b c x) (move a b c y) ↔ ringAdj x y := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y)
  all_goals first | exact D5x_pres _ _ _ _ | exact D5_pres _ _ _ _ | exact D8_pres _ _ _ _ | rfl
theorem move_tag (a : Fin 5 × Bool) (b : Fin 5 × Bool) (c : Fin 8 × Bool) (x : Chart) :
    tag (move a b c x) = tag x := by rcases x with x | (x | x) <;> rfl

def swapPent : Chart ≃ Chart where
  toFun x := match x with | .inl i => S1 i | .inr (.inl i) => S0 i | .inr (.inr i) => S2 i
  invFun x := match x with | .inl i => S1 i | .inr (.inl i) => S0 i | .inr (.inr i) => S2 i
  left_inv x := by rcases x with x | (x | x) <;> rfl
  right_inv x := by rcases x with x | (x | x) <;> rfl

def fullMove (d e : Fin 5 × Bool) (f : Fin 8 × Bool) (t : Bool) : Chart ≃ Chart :=
  if t then swapPent.trans (move d e f) else move d e f

theorem fullMove_pres (d e : Fin 5 × Bool) (f : Fin 8 × Bool) (t : Bool) (x y : Chart) :
    ringAdj (fullMove d e f t x) (fullMove d e f t y) ↔ ringAdj x y := by
  cases t
  · exact move_pres d e f x y
  · change (ringAdj (move d e f (swapPent x)) (move d e f (swapPent y)) ↔ _)
    rw [move_pres]
    rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> rfl

theorem fullMove_oct (d e : Fin 5 × Bool) (f : Fin 8 × Bool) (t : Bool) (x : Chart) :
    tag (fullMove d e f t x)=2 ↔ tag x=2 := by
  cases t <;> rcases x with x | (x | x) <;> first | rfl | change (0=2 ↔ 1=2); decide | change (1=2 ↔ 0=2); decide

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
theorem tag1_iff : ∀ x : Chart, tag x = 1 ↔ ∃ i : Fin 5, x=S1 i := by decide +kernel
theorem tag2_iff : ∀ x : Chart, tag x = 2 ↔ ∃ i : Fin 8, x=S2 i := by decide +kernel

theorem conjugate_compat (m : Chart → Chart) (e e' : Chart ≃ Chart) (x : Chart) :
    conjugate (conjugate m e) e' x = conjugate m (e'.trans e) x := rfl
end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.FiveFiveEightLinked
open Finset

abbrev WP := Fin 5 × Fin 5
abbrev WC := Fin 8 × Fin 8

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
end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.FiveFiveEightLinked
open Finset

def pShape (a : Fin 3) (k : Fin 6) : List WP :=
  if a = 0 then [(0,0)] else if a = 1 then
    [(0,0),(if k.val<2 then 1 else 2,if k.val=0 then 1 else 2)]
  else match k.val with
  | 0 => [(0,0),(1,1),(2,2)]
  | 1 => [(0,0),(1,1),(2,3)]
  | 2 => [(0,0),(1,1),(2,4)]
  | 3 => [(0,0),(1,1),(3,3)]
  | 4 => [(0,0),(1,2),(2,4)]
  | _ => [(0,0),(1,2),(3,3)]
def cShape (a : Fin 3) (k : Fin 6) : List WC :=
  if a=0 then [] else if a=1 then [(0,if k=0 then 3 else 4)] else
  match k.val with
  | 0 => [(0,3),(1,4)]
  | 1 => [(0,3),(1,5)]
  | 2 => [(0,3),(1,6)]
  | 3 => [(0,3),(4,7)]
  | 4 => [(0,4),(1,5)]
  | _ => [(0,4),(2,6)]

def pmove (d e : Fin 5 × Bool) (t : Bool) (p : WP) : WP :=
  if t then (D d.1 d.2 p.2,D e.1 e.2 p.1)
  else (D d.1 d.2 p.1,D e.1 e.2 p.2)
def csort (p : WC) : WC := if p.1<p.2 then p else p.swap
def cmove (e : Fin 8 × Bool) (p : WC) : WC :=
  csort (D e.1 e.2 p.1,D e.1 e.2 p.2)
def cLegal (p : WC) : Prop := 3≤p.2.val-p.1.val ∧ p.2.val-p.1.val≤5
instance cLegalDec (p : WC) : Decidable (cLegal p) := by unfold cLegal; infer_instance
private theorem ccover1 :
    ∀ p : WC, cLegal p →
      ∃ (i : Fin 6) (d : Fin 8×Bool), ((cShape 1 i).map (cmove d)).Perm [p] := by decide +kernel
private theorem ccover2_inner (u : Fin 8) :
    ∀ v x y : Fin 8, cLegal (u,v) → cLegal (x,y) → u≠x → u≠y → v≠x → v≠y →
      ∃ (i : Fin 6) (d : Fin 8×Bool), ((cShape 2 i).map (cmove d)).Perm [(u,v),(x,y)] := by
  fin_cases u <;> decide +kernel

private theorem Legal_of_chord :
    ∀ (p : WC) (i : Fin 8), p.1 < p.2 →
        ((S2 p.1=S2 i ∧ (S2 p.2=S2 (i+3) ∨ S2 p.2=S2 (i+4))) ∨
        (S2 p.2=S2 i ∧ (S2 p.1=S2 (i+3) ∨ S2 p.1=S2 (i+4)))) →
      cLegal p := by decide +kernel

private theorem p_inj (d e : Fin 5×Bool) (t : Bool) : Function.Injective (pmove d e t) := by
  cases t
  · exact fun _ _ h => Prod.ext ((D _ _).injective (congrArg Prod.fst h)) ((D _ _).injective (congrArg Prod.snd h))
  · exact fun _ _ h => Prod.ext ((D _ _).injective (congrArg Prod.snd h)) ((D _ _).injective (congrArg Prod.fst h))
private theorem csort_iff (f : Fin 8 ≃ Fin 8) (p q : WC)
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
private theorem c_inj (d : Fin 8×Bool) (p q : WC) (hp : p.1<p.2) (hq : q.1<q.2)
    (h : cmove d p=cmove d q) : p=q := csort_iff _ _ _ hp hq h

theorem pmove_wire (m : Chart → Chart) (hm : Function.Involutive m)
    (d e : Fin 5×Bool) (f : Fin 8×Bool) (t : Bool) (p : WP) :
    p ∈ wiresP (conjugate m (fullMove d e f t)) ↔ pmove d e t p∈wiresP m := by
  simp only [wireP_mem]
  rw [← (fullMove d e f t).injective.eq_iff,conjugate_apply]
  cases t
  · rfl
  · change m (S1 (D e.1 e.2 p.1)) = S0 (D d.1 d.2 p.2) ↔ _ 
    exact ⟨fun h => by simpa [h,pmove] using hm (S1 (D e.1 e.2 p.1)),
      fun h => by change m (S0 (D d.1 d.2 p.2)) = S1 (D e.1 e.2 p.1) at h; simpa [h] using hm (S0 (D d.1 d.2 p.2))⟩

theorem cmove_wire (m : Chart → Chart) (hm : Function.Involutive m)
    (d : Fin 5×Bool) (e : Fin 5×Bool) (f : Fin 8×Bool) (b : Bool) (p : WC) :
    p ∈ wiresC (conjugate m (fullMove d e f b)) ↔ p.1<p.2 ∧ cmove f p∈wiresC m := by
  simp only [wireC_mem]
  rw [← (fullMove d e f b).injective.eq_iff,conjugate_apply]
  let t := D f.1 f.2
  have eq8 (i : Fin 8) : fullMove d e f b (S2 i) = S2 (t i) := by cases b <;> rfl
  rw [eq8,eq8]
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

private theorem cShape_order :
    ∀ (a : Fin 3) (k : Fin 6) (p : WC), p∈cShape a k → p.1<p.2 := by decide +kernel

theorem orbitC (m : Chart → Chart) (hm : Function.Involutive m) (a : Fin 3)
    (h : (wiresC m).card=a.val) (hc : chordClass m) :
    ∃ (i : Fin 6) (d : Fin 8×Bool),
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
  suffices H : ∃ (i : Fin 6) (d : Fin 8×Bool), ((cShape a i).map (cmove d)).Perm l by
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


private theorem pcover2A :
    ∀ x y : Fin 5, x≠0 → y≠0 →
      ∃ (i : Fin 6) (d e : Fin 5×Bool) (t : Bool),
        ((pShape 1 i).map (pmove d e t)).Perm [(0,0),(x,y)] := by decide +kernel

private theorem pcover3A (x : Fin 5) :
    ∀ y u v : Fin 5, x≠0 → y≠0 → u≠0 → v≠0 → x≠u → y≠v →
      ∃ (i : Fin 6) (d e : Fin 5×Bool) (t : Bool),
        ((pShape 2 i).map (pmove d e t)).Perm [(0,0),(x,y),(u,v)] := by
  fin_cases x <;> decide +kernel

private def translate (u v : Fin 5) (p : WP) : WP := (u+p.1,v+p.2)
private theorem translate_pmove (u v : Fin 5) (d e : Fin 5×Bool) (t : Bool) (p : WP) :
    translate u v (pmove d e t p) = pmove (u+d.1,d.2) (v+e.1,e.2) t p := by
  cases t <;> cases hd : d.2 <;> cases he : e.2 <;>
    simp [translate,pmove,D,hd,he,add_sub_assoc,add_assoc]
private theorem pcover2 (p q : WP) (hx : p.1≠q.1) (hy : p.2≠q.2) :
    ∃ (i : Fin 6) (d e : Fin 5×Bool) (t : Bool),
      ((pShape 1 i).map (pmove d e t)).Perm [p,q] := by
  obtain ⟨i,d,e,t,h⟩ := pcover2A (q.1-p.1) (q.2-p.2)
    (fun h => hx (sub_eq_zero.mp h).symm) (fun h => hy (sub_eq_zero.mp h).symm)
  refine ⟨i,(p.1+d.1,d.2),(p.2+e.1,e.2),t,?_⟩
  have H := h.map (translate p.1 p.2)
  rw [List.map_map] at H
  simp only [Function.comp_def,translate_pmove] at H
  simpa [translate,add_comm p.1,add_comm p.2] using H

private theorem pcover3 (p q r : WP) (hpq : p.1≠q.1 ∧ p.2≠q.2)
    (hpr : p.1≠r.1 ∧ p.2≠r.2) (hqr : q.1≠r.1 ∧ q.2≠r.2) :
    ∃ (i : Fin 6) (d e : Fin 5×Bool) (t : Bool),
      ((pShape 2 i).map (pmove d e t)).Perm [p,q,r] := by
  obtain ⟨i,d,e,t,h⟩ := pcover3A (q.1-p.1) (q.2-p.2) (r.1-p.1) (r.2-p.2)
    (fun h => hpq.1 (sub_eq_zero.mp h).symm) (fun h => hpq.2 (sub_eq_zero.mp h).symm)
    (fun h => hpr.1 (sub_eq_zero.mp h).symm) (fun h => hpr.2 (sub_eq_zero.mp h).symm)
    (fun h => hqr.1 (sub_left_injective h)) (fun h => hqr.2 (sub_left_injective h))
  refine ⟨i,(p.1+d.1,d.2),(p.2+e.1,e.2),t,?_⟩
  have H := h.map (translate p.1 p.2)
  rw [List.map_map] at H
  simp only [Function.comp_def,translate_pmove] at H
  simpa [translate,add_comm p.1,add_comm p.2] using H

theorem orbitP (m : Chart → Chart) (hm : Function.Involutive m) (a : Fin 3)
    (h : (wiresP m).card=1+a.val) :
    ∃ (i : Fin 6) (d e : Fin 5×Bool) (t : Bool),
      ∀ p : WP, pmove d e t p∈wiresP m ↔ p∈pShape a i := by
  let l := (wiresP m).toList
  have hlen : l.length=1+a.val := by simpa [l] using h
  have hl (p : WP) : p∈l ↔ p∈wiresP m := Finset.mem_toList
  have nd : l.Nodup := (wiresP m).nodup_toList
  have sep (p q : WP) (hp : p∈l) (hq : q∈l) (hn : p≠q) :=
    wiresP_disjoint m hm ((hl p).1 hp) ((hl q).1 hq) hn
  suffices H : ∃ (i : Fin 6) (d e : Fin 5×Bool) (t : Bool), ((pShape a i).map (pmove d e t)).Perm l by
    obtain ⟨i,d,e,t,h⟩ := H
    refine ⟨i,d,e,t,?_⟩
    intro p
    rw [← hl,←h.mem_iff]
    exact ⟨fun h => by obtain ⟨j,hj,hh⟩ := List.mem_map.mp h; exact p_inj d e t hh ▸ hj,
      fun h => List.mem_map.mpr ⟨p,h,rfl⟩⟩
  fin_cases a
  · have H : l.length = 1 := hlen
    obtain ⟨p,ep⟩ := List.length_eq_one_iff.mp H
    rw [ep]
    refine ⟨0,(p.1,false),(p.2,false),false,?_⟩
    simp [pShape,pmove,D]
  · obtain ⟨p,q,el⟩ : ∃ p q : WP, l=[p,q] :=
      ⟨_,_,List.eq_getElem_of_length_eq_two _ hlen⟩
    have hn : p≠q := by rw [el] at nd; simpa using nd
    have h := sep p q (by simp [el]) (by simp [el]) hn
    rw [el]
    exact pcover2 _ _ h.1 h.2
  · cases el : l with
    | nil => simp [el] at hlen
    | cons p t =>
      have ht : t.length=2 := by simp [el] at hlen; omega
      obtain ⟨q,r,er⟩ : ∃ q r : WP, t=[q,r] := ⟨_,_,List.eq_getElem_of_length_eq_two _ ht⟩
      have E : l=[p,q,r] := by rw [el,er]
      rw [E] at nd
      have ne : p≠q ∧ p≠r ∧ q≠r := by simpa [and_assoc] using nd
      have hpq := sep p q (by simp [E]) (by simp [E]) ne.1
      have hpr := sep p r (by simp [E]) (by simp [E]) ne.2.1
      have hqr := sep q r (by simp [E]) (by simp [E]) ne.2.2
      rw [er]
      exact pcover3 _ _ _ hpq hpr hqr
end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.FiveFiveEightLinked
open H1Prefix.Seals
abbrev Table := H1Prefix.FiveFiveEight.blocks
def natP (p : List WP) : List (Edge Nat) := p.map fun (u,v) => (u.val,5+v.val)
def natC (c : List WC) : List (Edge Nat) := c.map fun (u,v) => (10+u.val,10+v.val)
def fixedBase (a : Fin 3) (k i : Fin 6) : List (Edge Nat) := natP (pShape a k) ++ natC (cShape a i)
def firstFree (k : Fin 6) : Fin 5 := if k.val < 2 then 2 else 1
def f0 (x y : Fin 8) : List (Edge Nat) := [(0,5),(1,10),(2,10+x.val),(3,10+y.val)]
def f1 (k i : Fin 6) (x : Fin 8) : List (Edge Nat) :=
  fixedBase 1 k i ++ [(firstFree k |>.val,10+x.val)]
def f2 (k i : Fin 6) : List (Edge Nat) := fixedBase 2 k i
def RootHas (f : List (Edge Nat)) : Prop := f ∈ Table.map (fun b => b.entry.fixed)
instance (f) : Decidable (RootHas f) := inferInstanceAs (Decidable (f ∈ Table.map _))
theorem lookup0 (x : Fin 8) :
    ∀ y : Fin 8, x≠0 → y≠0 → x≠y → RootHas (f0 x y) := by fin_cases x <;> decide +kernel
theorem lookup1 (k i : Fin 6) :
    ∀ x : Fin 8, ¬ (cShape 1 i).any (fun p => p.1==x || p.2==x) → RootHas (f1 k i x) := by
  fin_cases k <;> fin_cases i <;> decide +kernel
theorem lookup2 : ∀ k i : Fin 6, RootHas (f2 k i) := by decide +kernel
theorem bit1_free : ∀ k : Fin 6, ∀ j : Fin 5, (firstFree k,j)∉pShape 1 k := by decide +kernel
theorem bit0_free : ∀ k : Fin 6, ∀ i j : Fin 5, (i=1 ∨ i=2 ∨ i=3) → (i,j)∉pShape 0 k := by decide +kernel
theorem label_0 : ∀ x : Fin 5, label (S0 x) = x.val := by decide +kernel
theorem label_1 : ∀ x : Fin 5, label (S1 x) = 5+x.val := by decide +kernel
theorem label_2 : ∀ x : Fin 8, label (S2 x) = 10+x.val := by decide +kernel
theorem fixed0_exp (k i : Fin 6) (x y : Fin 8) :
    f0 x y = fixedBase 0 k i ++ [(1,10),(2,10+x.val),(3,10+y.val)] := rfl
end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.FiveFiveEightLinked
open H1Prefix.Seals

def NoPentChord (m : Chart→Chart) : Prop :=
  ∀ x, tag x=tag (m x) → tag x=2

theorem noPent_of_chord (m : Chart→Chart) (h : chordClass m) : NoPentChord m := by
  intro x hx
  obtain ⟨i,hi|hi⟩ := h x hx
  · rw [hi.1]; rfl
  · rcases hi.2 with hi | hi <;> rw [hi] <;> rfl

private theorem fullMove_tag (d e : Fin 5×Bool) (f : Fin 8×Bool) (t : Bool) (x : Chart) :
    tag (fullMove d e f t x) = if t ∧ tag x≠2 then 1-tag x else tag x := by
  cases t <;> rcases x with x | (x | x) <;> rfl

private theorem noPent_move (m : Chart→Chart) (h : NoPentChord m)
    (d e : Fin 5×Bool) (f : Fin 8×Bool) (t : Bool) : NoPentChord (conjugate m (fullMove d e f t)) := by
  intro x hx
  let E := fullMove d e f t
  apply (fullMove_oct d e f t x).mp
  apply h
  rw [← conjugate_apply m E x]
  change tag (fullMove d e f t x) = tag (fullMove d e f t (conjugate m E x))
  rw [fullMove_tag, fullMove_tag,hx]

private theorem occ1 {f : List (Edge Nat)} {u v : Nat} (h : (u,v)∈f) :
    inFixed558 u f := ⟨u,v,h,Or.inl rfl⟩
private theorem occ2 {f : List (Edge Nat)} {u v : Nat} (h : (u,v)∈f) :
    inFixed558 v f := ⟨u,v,h,Or.inr rfl⟩

def Props (m : Chart → Chart) (a : Fin 3) (k i : Fin 6) : Prop :=
  (∀ p : WP, p∈wiresP m ↔ p∈pShape a k) ∧
  (∀ c : WC, c∈wiresC m ↔ c∈cShape a i) ∧ NoPentChord m

theorem base_agrees (m : Chart → Chart) (a : Fin 3) (k i : Fin 6) (h : Props m a k i) :
    ∀ u v : Nat, (u,v)∈fixedBase a k i → mate558 m u=v := by
  intro u v hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨⟨z,w⟩,hq,he⟩ := List.mem_map.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have H := (wireP_mem m (z,w)).mp ((h.1 _).mpr hq)
    rw [← label_0 z,← label_1 w,mate558_code,H]
  · obtain ⟨⟨z,w⟩,hq,he⟩ := List.mem_map.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have H := ((wireC_mem m (z,w)).mp ((h.2.1 _).mpr hq)).2
    rw [← label_2 z,← label_2 w,mate558_code,H]

private theorem occBase (m : Chart → Chart) (hm : Function.Involutive m) (hn : ∀ x, m x≠x)
    (a : Fin 3) (k i : Fin 6) (h : Props m a k i) :
    ∀ x, (tag x=2 ↔ tag (m x)=2) → inFixed558 (label x) (fixedBase a k i) := by
  intro x hx
  have pW (z w : Fin 5) (hp : m (S0 z)=S1 w) :
      (z.val,5+w.val)∈fixedBase a k i :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(z,w),(h.1 _).mp ((wireP_mem _ _).mpr hp),rfl⟩)
  have cW (z w : Fin 8) (hLt : z<w) (hp : m (S2 z)=S2 w) :
      (10+z.val,10+w.val)∈fixedBase a k i :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(z,w),(h.2.1 _).mp ((wireC_mem _ _).mpr ⟨hLt,hp⟩),rfl⟩)
  rcases tag_cases x with ht|ht|ht
  · obtain ⟨z,rfl⟩ := (tag0_iff x).mp ht
    have hₙ : tag (m (S0 z)) ≠ 2 := by intro h; have E := (ht.symm.trans (hx.mpr h)); omega
    have h₀ : tag (m (S0 z)) ≠ 0 := by intro h₀; have E := h.2.2 (S0 z) (ht.trans h₀.symm); have eq := ht.symm.trans E; omega
    have h₁ : tag (m (S0 z)) = 1 := by rcases tag_cases (m (S0 z)) with t|t|t <;> first | assumption | contradiction
    obtain ⟨w,hw⟩ := (tag1_iff _).mp h₁
    rw [label_0]
    exact occ1 (pW z w hw)
  · obtain ⟨w,rfl⟩ := (tag1_iff x).mp ht
    have hₙ : tag (m (S1 w)) ≠ 2 := by intro h; have E := (ht.symm.trans (hx.mpr h)); omega
    have h₁ : tag (m (S1 w)) ≠ 1 := by intro h₁; have E := h.2.2 (S1 w) (ht.trans h₁.symm); have eq := ht.symm.trans E; omega
    have h₀ : tag (m (S1 w)) = 0 := by rcases tag_cases (m (S1 w)) with t|t|t <;> first | assumption | contradiction
    obtain ⟨z,hz⟩ := (tag0_iff _).mp h₀
    have hA := hm (S1 w)
    rw [hz] at hA
    rw [label_1]
    exact occ2 (pW z w hA)
  · obtain ⟨z,rfl⟩ := (tag2_iff x).mp ht
    obtain ⟨w,hw⟩ := (tag2_iff _).mp (hx.mp ht)
    have hzw : z≠w := by intro h; subst w; exact hn _ hw
    rcases lt_or_gt_of_ne hzw with hLt|hLt
    · rw [label_2]
      exact occ1 (cW z w hLt hw)
    · have hA := hm (S2 z)
      rw [hw] at hA
      rw [label_2]
      exact occ2 (cW w z hLt hA)

theorem p_to_oct (m : Chart→Chart) (a : Fin 3) (k i : Fin 6) (h : Props m a k i)
    (u : Fin 5) (hfree : ∀ j : Fin 5,(u,j)∉pShape a k) : ∃ z : Fin 8, m (S0 u)=S2 z := by
  apply (tag2_iff _).mp
  rcases tag_cases (m (S0 u)) with ht | ht | ht
  · have hbad := h.2.2 (S0 u) ht.symm
    cases hbad
  · obtain ⟨j,hj⟩ := (tag1_iff _).mp ht
    exact (hfree j ((h.1 _).mp ((wireP_mem _ _).mpr hj))).elim
  · exact ht

theorem chosen1_notChord (m : Chart→Chart) (hm : Function.Involutive m) (k i : Fin 6)
    (h : Props m 1 k i) (z : Fin 8) (hz : m (S0 (firstFree k))=S2 z) :
    ¬ (cShape 1 i).any (fun p => p.1==z || p.2==z) := by
  intro q
  obtain ⟨w,hw,hw'⟩ := List.any_eq_true.mp q
  have H := ((wireC_mem _ _).mp ((h.2.1 _).mpr hw)).2
  have eq : m (S2 z)=S0 (firstFree k) := by have J:=hm (S0 (firstFree k)); rwa [hz] at J
  simp only [Bool.or_eq_true,beq_iff_eq] at hw'
  rcases hw' with h' | h'
  · rw [h',eq] at H; cases H
  · have J := hm (S2 w.1)
    rw [H,h',eq] at J
    cases J

def BankRow (m : Chart → Chart) : Prop :=
  ∃ b ∈ Table,
    (∀ u v : Nat, (u,v)∈b.entry.fixed → mate558 m u=v) ∧
    (∀ x, ¬ inFixed558 (label x) b.entry.fixed →
      (tag x=2 ∧ tag (m x)≠2) ∨ (tag x≠2 ∧ tag (m x)=2))

theorem bank_of_root (m : Chart → Chart) (hm : Function.Involutive m) (hn : ∀ x, m x≠x)
    (a : Fin 3) (k i : Fin 6) (h : Props m a k i)
    (f : List (Edge Nat)) (hroot : RootHas f)
    (hBase : fixedBase a k i <+: f)
    (hF : ∀ u v : Nat, (u,v)∈f → mate558 m u=v) : BankRow m := by
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hroot
  refine ⟨b,hb,he ▸ hF,?_⟩
  rw [he]
  intro x hx
  by_cases ht : tag x=2 <;> by_cases ht' : tag (m x)=2
  · obtain ⟨u,v,hp,hv⟩ := occBase m hm hn a k i h x (iff_of_true ht ht')
    exact (hx ⟨u,v,hBase.sublist.subset hp,hv⟩).elim
  · exact Or.inl ⟨ht,ht'⟩
  · exact Or.inr ⟨ht,ht'⟩
  · obtain ⟨u,v,hp,hv⟩ := occBase m hm hn a k i h x (iff_of_false ht ht')
    exact (hx ⟨u,v,hBase.sublist.subset hp,hv⟩).elim

private theorem kind1_root (m : Chart→Chart) (hm : Function.Involutive m) (hn : ∀ x, m x≠x)
    (k i : Fin 6) (h : Props m 1 k i) : BankRow m := by
  obtain ⟨z,hz⟩ := p_to_oct m 1 k i h (firstFree k) (bit1_free k)
  apply bank_of_root m hm hn 1 k i h (f1 k i z) (lookup1 k i z (chosen1_notChord m hm k i h z hz))
  · exact ⟨_,rfl⟩
  · intro u v hp
    rcases List.mem_append.mp hp with hp | hp
    · exact base_agrees m 1 k i h u v hp
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hp)
      rw [←label_0,←label_2,mate558_code,hz]

private theorem kind0_root (m : Chart→Chart) (hm : Function.Involutive m) (hn : ∀ x, m x≠x)
    (k i : Fin 6) (h : Props m 0 k i) (h1 : m (S0 1)=S2 0) : BankRow m := by
  obtain ⟨x,hx⟩ := p_to_oct m 0 k i h 2 (fun j => bit0_free k 2 j (Or.inr (Or.inl rfl)))
  obtain ⟨y,hy⟩ := p_to_oct m 0 k i h 3 (fun j => bit0_free k 3 j (Or.inr (Or.inr rfl)))
  have hx0 : x≠0 := by
    intro H; rw [H,←h1] at hx
    have eq := hm.injective hx
    cases eq
  have hy0 : y≠0 := by
    intro H; rw [H,←h1] at hy
    have eq := hm.injective hy
    cases eq
  have hxy : x≠y := by
    intro H; rw [H,←hy] at hx
    have eq := hm.injective hx
    cases eq
  apply bank_of_root m hm hn 0 k i h (f0 x y) (lookup0 x y hx0 hy0 hxy)
  · rw [fixed0_exp k i]
    exact ⟨_,rfl⟩
  · intro u v hp
    rw [fixed0_exp k i] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact base_agrees m 0 k i h u v hp
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with hp|hp|hp
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
        change mate558 m (label (S0 1))=label (S2 0)
        rw [mate558_code,h1]
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
        simpa only [label_0,label_2,show (2 : Fin 5).val=2 by decide,show (3 : Fin 5).val=3 by decide] using (show mate558 m (label (S0 2))=label (S2 x) by rw [mate558_code,hx])
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
        simpa only [label_0,label_2,show (2 : Fin 5).val=2 by decide,show (3 : Fin 5).val=3 by decide] using (show mate558 m (label (S0 3))=label (S2 y) by rw [mate558_code,hy])

theorem normalize558 (m : Chart→Chart) (hm : Function.Involutive m) (hn : ∀ x, m x≠x)
    (hc : chordClass m) (a : Fin 3) (hpc : pairCount m 0 1 = 1+a.val)
    (hcc : pairCount m 2 2 = 2*a.val) :
    ∃ R : Chart ≃ Chart, ∃ b : Bool,
      (∀ x y, ringAdj (R x) (R y) ↔ ringAdj x y) ∧
      (∀ x, tag (R x)=if b ∧ tag x≠2 then 1-tag x else tag x) ∧
      BankRow (conjugate m R) := by
  obtain ⟨k,d,e,b,hP⟩ := orbitP m hm a ((wiresP_card m).trans hpc)
  obtain ⟨i,f,hC⟩ := orbitC m hm a (by
    have H := wiresC_card m hm hn
    rw [hcc] at H
    omega) hc
  let R := fullMove d e f b
  let n := conjugate m R
  have hmN := conjugate_invol m R hm
  have hnN := conjugate_ne m R hn
  have hN : Props n a k i :=
    ⟨fun p => (pmove_wire m hm d e f b p).trans (hP p),
      fun c => (cmove_wire m hm d e f b c).trans (hC c),noPent_move m (noPent_of_chord m hc) d e f b⟩
  fin_cases a
  · obtain ⟨z,hz⟩ := p_to_oct n 0 k i hN 1 (fun j => bit0_free k 1 j (Or.inl rfl))
    let T := fullMove (0,false) (0,false) (z,false) false
    let nn := conjugate n T
    have hN' : Props nn 0 k i := by
      refine ⟨?_,?_,noPent_move n hN.2.2 _ _ _ _⟩
      · intro p
        rw [pmove_wire n hmN]
        have hI (q : WP) : pmove (0,false) (0,false) false q=q := by
          rcases q with ⟨x,y⟩; simp [pmove,D]
        rw [hI]
        exact hN.1 p
      · intro p
        rw [cmove_wire n hmN]
        have hx : ∀ p : WC, p∉wiresC n := fun p h => by have q := (hN.2.1 p).mp h; simpa [cShape] using q
        simp [hx,cShape]
    have hf (u : Fin 5) : T (S0 u) = S0 u := by simp [T,fullMove,move,D]
    have h1 : nn (S0 1)=S2 0 := by
      apply T.injective
      rw [show T (nn (S0 1)) = n (T (S0 1)) from conjugate_apply n T _,hf,hz]
      change S2 z = S2 (z+0)
      rw [add_zero]
    refine ⟨T.trans R,b,fun x y => (fullMove_pres d e f b _ _).trans (fullMove_pres _ _ _ _ x y),?_ ,?_⟩
    · intro x
      change tag (R (T x)) = _
      rw [fullMove_tag,fullMove_tag]
      simp
    · exact kind0_root nn (conjugate_invol n T hmN) (conjugate_ne n T hnN) k i hN' h1
  · exact ⟨R,b,fullMove_pres d e f b,fullMove_tag d e f b,kind1_root n hmN hnN k i hN⟩
  · refine ⟨R,b,fullMove_pres d e f b,fullMove_tag d e f b,?_⟩
    exact bank_of_root n hmN hnN 2 k i hN (f2 k i) (lookup2 k i) ⟨[],by simp [f2]⟩ (base_agrees n 2 k i hN)

end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.CertifiedLists
abbrev Edge := Nat × Nat
def maskDegree (es : List Edge) (m v : Nat) : Nat :=
  (es.zipIdx.filter fun ei => m.testBit ei.2 && (ei.1.1 == v || ei.1.2 == v)).length
def maskSize (k m : Nat) : Nat :=
  ((List.range k).filter fun i => m.testBit i).length
def maskRow (es : List Edge) (m : Nat) : List Edge :=
  (es.zipIdx.filter fun p => m.testBit p.2).map Prod.fst
theorem maskRow_sublist (es : List Edge) (m : Nat) : (maskRow es m).Sublist es := by
  unfold maskRow
  simpa using (List.filter_sublist (p := fun p : Edge × Nat => m.testBit p.2) (l := es.zipIdx)).map Prod.fst
theorem maskRow_degree (es : List Edge) (m v : Nat) :
    ((maskRow es m).filter fun e => e.1 == v || e.2 == v).length = maskDegree es m v := by
  simp [maskRow,maskDegree,List.filter_map,List.filter_filter,Bool.and_comm,Function.comp_def]
theorem maskRow_length (es : List Edge) (m : Nat) :
    (maskRow es m).length = maskSize es.length m := by
  simp only [maskRow,maskSize,List.length_map]
  have h := List.filter_map (f := Prod.snd) (p := fun i : Nat => m.testBit i) (l := es.zipIdx)
  simpa [Function.comp_def,← List.range_eq_range'] using congrArg List.length h.symm
theorem rowsFromMasks (es : List Edge) (ms : List Nat) (n bound : Nat)
    (heven : ∀ m∈ms, ∀ v<n, maskDegree es m v % 2=0)
    (hcover : ∀ i<es.length, ∃ m∈ms, m.testBit i = true)
    (hbudget : (ms.map (maskSize es.length)).sum ≤ bound) :
    ∃ ls : List (List Edge), (∀ l∈ls, l.Sublist es) ∧
      (∀ p∈es, ∃ l∈ls, p∈l) ∧
      (∀ l∈ls, ∀ v<n, ((l.filter fun e => e.1 == v || e.2 == v).length) % 2 = 0) ∧
      (ls.map List.length).sum ≤ bound := by
  refine ⟨ms.map (maskRow es), ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    exact maskRow_sublist es m
  · intro p hp
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨m,hm,ht⟩ := hcover i hi
    refine ⟨maskRow es m,List.mem_map.mpr ⟨m,hm,rfl⟩,List.mem_map.mpr ⟨(p,i),?_ ,rfl⟩⟩
    apply List.mem_filter.mpr
    refine ⟨?_,ht⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i,by simpa using hi,?_⟩
    simp [List.getElem_zipIdx,hei]
  · intro l hl v hv
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    rw [maskRow_degree]
    exact heven m hm v hv
  · simpa only [List.map_map,Function.comp_def,maskRow_length] using hbudget
end H1Prefix.CertifiedLists
end

section
namespace H1Prefix.CertifiedLists
open SimpleGraph Finset

def liftVertex {V : Type*} {n : Nat} [NeZero n] (E : Fin n ≃ V) (i : Nat) : V :=
  E ⟨i%n,Nat.mod_lt _ (NeZero.pos n)⟩

def liftEdge {V : Type*} {n : Nat} [NeZero n] (E : Fin n ≃ V) (e : Nat × Nat) : Sym2 V :=
  s(liftVertex E e.1,liftVertex E e.2)

theorem liftVertex_eq {V : Type*} {n : Nat} [NeZero n] (E : Fin n ≃ V) (i : Fin n) :
    liftVertex E i.val = E i := by
  unfold liftVertex
  congr
  exact Nat.mod_eq_of_lt i.isLt

theorem liftVertex_eq_iff {V : Type*} {n : Nat} [NeZero n] (E : Fin n ≃ V)
    {a b : Nat} (ha : a<n) (hb : b<n) :
    liftVertex E a = liftVertex E b ↔ a=b := by
  unfold liftVertex
  rw [E.injective.eq_iff,Fin.ext_iff]
  change a % n = b % n ↔ a = b
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem rawLift_eq {V : Type*} {n : Nat} [NeZero n] (E : Fin n ≃ V)
    {a b : Nat × Nat} (ha : a.1<n ∧ a.2<n) (hb : b.1<n ∧ b.2<n)
    (h : liftEdge E a=liftEdge E b) : s(a.1,a.2)=s(b.1,b.2) := by
  unfold liftEdge at h
  rcases Sym2.eq_iff.mp h with h|h
  · exact Sym2.eq_iff.mpr (Or.inl ⟨(liftVertex_eq_iff E ha.1 hb.1).mp h.1,
      (liftVertex_eq_iff E ha.2 hb.2).mp h.2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨(liftVertex_eq_iff E ha.1 hb.2).mp h.1,
      (liftVertex_eq_iff E ha.2 hb.1).mp h.2⟩)

private theorem injectiveModelLists {V : Type*} {n : Nat} [NeZero n] (E : Fin n ≃ V)
    (l : List (Nat × Nat))
    (hB : ∀ e ∈ l, e.1<n ∧ e.2<n)
    (hNo : (l.map fun e => s(e.1,e.2)).Nodup) :
    (l.map (liftEdge E)).Nodup := by
  apply List.pairwise_map.mpr
  have H := List.pairwise_map.mp hNo
  exact List.Pairwise.imp_of_mem (fun ha hb hne he => hne (rawLift_eq E (hB _ ha) (hB _ hb) he)) H

private theorem listIncidence_card {V : Type*} [DecidableEq V] {n : Nat} [NeZero n]
    (E : Fin n ≃ V) (l : List (Nat × Nat))
    (hB : ∀ e ∈ l, e.1<n ∧ e.2<n)
    (hNo : (l.map (liftEdge E)).Nodup) (v : V) :
    (((l.map (liftEdge E)).toFinset.filter (v∈·)).card) =
      (l.filter (fun e => e.1==(E.symm v).val || e.2==(E.symm v).val)).length := by
  classical
  have ht : ((l.map (liftEdge E)).toFinset.filter (v∈·)) =
      ((l.map (liftEdge E)).filter (fun e => decide (v ∈ e))).toFinset := by
    ext e
    simp
  rw [ht, List.toFinset_card_of_nodup (hNo.filter _), List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro p hp
  have hB' := hB p hp
  have hV : v = liftVertex E (E.symm v).val := by rw [liftVertex_eq,Equiv.apply_symm_apply]
  have he : v ∈ liftEdge E p ↔ p.1=(E.symm v).val ∨ p.2=(E.symm v).val := by
    rw [liftEdge, Sym2.mem_iff]
    constructor
    · rintro (h|h)
      · exact Or.inl ((liftVertex_eq_iff E hB'.1 (E.symm v).isLt).mp (h.symm.trans hV))
      · exact Or.inr ((liftVertex_eq_iff E hB'.2 (E.symm v).isLt).mp (h.symm.trans hV))
    · rintro (h|h)
      · exact Or.inl (hV.trans ((liftVertex_eq_iff E hB'.1 (E.symm v).isLt).mpr h).symm)
      · exact Or.inr (hV.trans ((liftVertex_eq_iff E hB'.2 (E.symm v).isLt).mpr h).symm)
  apply Bool.eq_iff_iff.mpr
  simpa only [Function.comp_apply,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] using he

theorem rendered_to_ambient {V : Type*} [Fintype V] [DecidableEq V] {n : Nat} [NeZero n]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Fin n ≃ V)
    (es : List (Nat × Nat)) (ls : List (List (Nat × Nat)))
    (hB : ∀ p ∈ es, p.1<n ∧ p.2<n)
    (hNo : (es.map fun p => s(p.1,p.2)).Nodup)
    (hAdj : ∀ x y : Fin n, G.Adj (E x) (E y) ↔
        (x.val,y.val) ∈ es ∨ (y.val,x.val) ∈ es)
    (hSub : ∀ l ∈ ls, List.Sublist l es)
    (hCov : ∀ p ∈ es, ∃ l ∈ ls, p ∈ l)
    (hEven : ∀ l ∈ ls, ∀ i : Nat, i<n → (l.filter (fun p => p.1==i || p.2==i)).length % 2 = 0) :
    G.edgeFinset.card = es.length ∧ ∃ ss : List (Finset (Sym2 V)),
      (∀ t ∈ ss, t ⊆ G.edgeFinset ∧ ∀ v, Even (t.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ t ∈ ss, e ∈ t) ∧
      (ss.map Finset.card).sum = (ls.map List.length).sum := by
  classical
  let lift (l : List (Nat × Nat)) := (l.map (liftEdge E)).toFinset
  have base : lift es = G.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b =>
      obtain ⟨a,rfl⟩ := E.surjective a
      obtain ⟨b,rfl⟩ := E.surjective b
      simp only [lift,List.mem_toFinset,List.mem_map,SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet,hAdj]
      constructor
      · rintro ⟨⟨x,y⟩,hx,hx'⟩
        obtain ⟨hxB,hyB⟩ := hB _ hx
        rw [← liftVertex_eq E a,← liftVertex_eq E b,liftEdge,Sym2.eq_iff] at hx'
        rcases hx' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · exact Or.inl ((liftVertex_eq_iff E hxB a.isLt).mp h₁ ▸
            (liftVertex_eq_iff E hyB b.isLt).mp h₂ ▸ hx)
        · exact Or.inr ((liftVertex_eq_iff E hxB b.isLt).mp h₁ ▸
            (liftVertex_eq_iff E hyB a.isLt).mp h₂ ▸ hx)
      · intro h
        rcases h with h|h
        · exact ⟨_,h,by simp [liftEdge,liftVertex_eq]⟩
        · exact ⟨_,h,by simp [liftEdge,liftVertex_eq]⟩
  have hnBase := injectiveModelLists E es hB hNo
  have hN (l : List (Nat × Nat)) (hl : l∈ls) : (l.map (liftEdge E)).Nodup :=
    hnBase.sublist ((hSub l hl).map _)
  refine ⟨?_, ls.map lift, ?_, ?_, ?_⟩
  · rw [← base,List.toFinset_card_of_nodup hnBase,List.length_map]
  · intro t ht
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
    refine ⟨?_,?_⟩
    · rw [← base]
      intro e he
      exact List.mem_toFinset.mpr (((hSub l hl).map _).subset (List.mem_toFinset.mp he))
    · intro v
      change Even ((((l.map (liftEdge E)).toFinset).filter (v∈·)).card)
      rw [listIncidence_card E l (fun p hp => hB p ((hSub l hl).subset hp)) (hN l hl) v]
      exact Nat.even_iff.mpr (hEven l hl _ (E.symm v).isLt)
  · intro e he
    rw [← base] at he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨l,hl,hpl⟩ := hCov p hp
    exact ⟨lift l,List.mem_map.mpr ⟨l,hl,rfl⟩,List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨p,hpl,rfl⟩)⟩
  · rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    change ((l.map (liftEdge E)).toFinset).card=l.length
    rw [List.toFinset_card_of_nodup (hN l hl),List.length_map]


end H1Prefix.CertifiedLists
end

section
namespace H1Prefix.FiveFiveEightLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)
open H1Prefix.FiveFiveEight (markedCut knownCut)
abbrev DataEntry := H1Prefix.FiveFiveEight.Entry
abbrev DataBlock := H1Prefix.FiveFiveEight.Block
abbrev tableBlocks := H1Prefix.FiveFiveEight.blocks
abbrev ringEdges := H1Prefix.FiveFiveEight.rings
theorem ringAdj_edges :
    ∀ x y : Chart, ringAdj x y ↔ (label x,label y) ∈ ringEdges ∨ (label y,label x) ∈ ringEdges :=
  by decide +kernel
def rowShape (e : DataEntry) : Bool :=
  (e.free == freeFromFixed e.fixed) &&
    (e.fixed.all fun (a,b) => decide (a<18 ∧ b<18 ∧ a≠b)) &&
    (decide (2*e.fixed.length + e.free.length = 18))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allRowsShape : Table.all (fun b => rowShape b.entry)=true := by decide +kernel
theorem row_shape (b : DataBlock) (hb : b∈Table) :
    b.entry.free=freeFromFixed b.entry.fixed ∧
    (∀ p∈b.entry.fixed, p.1<18 ∧ p.2<18 ∧ p.1≠p.2) ∧
    2*b.entry.fixed.length+b.entry.free.length=18 := by
  have h := List.all_eq_true.mp allRowsShape b hb
  simp only [rowShape,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1.1,?_,h.2⟩
  rintro ⟨u,v⟩ hm
  exact of_decide_eq_true (List.all_eq_true.mp h.1.2 (u,v) hm)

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
      simp [allowed,H1Prefix.FiveFiveEight.allowed] at ha
    · exact ih p hp

private theorem edgeCount18 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) : G.edgeFinset.card=27 := by
  have hv : Fintype.card V=18 := by
    rw [← Fintype.card_congr E]
    decide
  have h := G.sum_degrees_eq_twice_card_edges
  have hd (v : V) : G.degree v=3 := (G.card_neighborFinset_eq_degree v).symm.trans (hcub v)
  simp only [hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hv] at h
  omega

private theorem suffix_len {r : List Nat} {s : List (Edge Nat)} (hs : Suffix allowed r s) :
    2*s.length=r.length := by
  induction hs with
  | nil => rfl
  | @pair u v r s h h' hs ih =>
    have he := List.length_erase_of_mem h
    change 2*(s.length+1)=r.length+1
    have hpos : 0 < r.length := List.length_pos_of_mem h
    omega

private theorem suffix_bounded {r : List Nat} {s : List (Edge Nat)} (hs : Suffix allowed r s)
    (hb : ∀ x∈r, x<18) : ∀ p∈s, p.1<18 ∧ p.2<18 := by
  induction hs with
  | nil => simp
  | @pair u v r s h h' hs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with hp | hp
    · cases hp
      exact ⟨hb u (by simp),hb v (by simp [h])⟩
    · exact ih (fun x hx => hb x (List.mem_cons_of_mem _ (List.mem_of_mem_erase hx))) p hp

private theorem decodeNodup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (es : List (Edge Nat))
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ (label x,label y)∈es ∨ (label y,label x)∈es)
    (hcard : G.edgeFinset.card=es.length) :
    (es.map fun p => s(p.1,p.2)).Nodup := by
  classical
  let t := es.map fun p => s(p.1,p.2)
  let f : Sym2 Nat → Sym2 V := Sym2.map (fun i => E (decode i))
  have hP : G.edgeFinset ⊆ t.toFinset.image f := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf a b =>
      obtain ⟨x,rfl⟩ := E.surjective a
      obtain ⟨y,rfl⟩ := E.surjective b
      have hh := (hG x y).mp (SimpleGraph.mem_edgeFinset.mp he)
      apply Finset.mem_image.mpr
      rcases hh with hx|hy
      · refine ⟨s(label x,label y),List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hx,rfl⟩),?_⟩
        simp [f]
      · refine ⟨s(label y,label x),List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hy,rfl⟩),?_⟩
        simpa [f] using (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩) : s(E y,E x)=s(E x,E y))
  have hL := (Finset.card_le_card hP).trans Finset.card_image_le
  have hM : t.length ≤ t.toFinset.card := by simpa [t,hcard] using hL
  have H : t.toFinset.card=t.length := le_antisymm (List.toFinset_card_le t) hM
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (Multiset.toFinset (↑t : Multiset (Sym2 Nat))).card=Multiset.card (↑t : Multiset (Sym2 Nat)) from H)

def NativeResult {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
    (∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset) ∨
    (G.edgeFinset.card=27 ∧ ∃ ss : List (Finset (Sym2 V)),
      (∀ t ∈ ss, t ⊆ G.edgeFinset ∧ ∀ v, Even (t.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ t ∈ ss, e ∈ t) ∧ (ss.map Finset.card).sum ≤ 37)

theorem rootTransport558 {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (hm : Function.Involutive m) (hn : ∀ x, m x≠x)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hle : F≤G) (hCyc : noSmallCyclicCut G)
    {u v : V} (p : F.Walk u u) (q : F.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (hP : ∀ x, E x∈p.toSubgraph.verts ↔ tag x=0)
    (hQ : ∀ x, E x∈q.toSubgraph.verts ↔ tag x=1)
    (hroot : BankRow m)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    NativeResult G := by
  obtain ⟨b,hb,hf,hrem⟩ := hroot
  obtain ⟨hsE,hshape,hcount⟩ := row_shape b hb
  let f := b.entry.fixed
  obtain ⟨s,hs,hM⟩ := mate_chart_to_suffix m hm hn f hf
    (fun a d h => ⟨List.mem_range.mpr (hshape _ h).1,List.mem_range.mpr (hshape _ h).2.1⟩)
    (fun x hx => different_allowed x _ (hrem x hx))
  have hge (x y : Chart) : G.Adj (E x) (E y) ↔
      (label x,label y)∈(ringEdges++f)++s ∨ (label y,label x)∈(ringEdges++f)++s := by
    rw [hG,ringAdj_edges,hM]
    simp only [List.mem_append]
    tauto
  have hsB : Suffix allowed b.entry.free s := hsE.symm ▸ hs
  rcases H1Prefix.FiveFiveEight.safe_outcome b hb hsB with ⟨cols,hcols⟩ | ⟨m,hKnown,hCut⟩ | ⟨ms,hms⟩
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
    exact Or.inl (even_pair_of_symmetric_proper G colour hSym hProper hcub)
  · exact (masks_forbid G F E _ hge hle hCyc p q hp hq hP hQ m hKnown hCut.2.2).elim
  · let es := (ringEdges++f)++s
    have hc := edgeCount18 G E hcub
    have hl : es.length=27 := by
      have h := suffix_len hsB
      have hg : ringEdges.length=18 := rfl
      change ((ringEdges++b.entry.fixed)++s).length=27
      simp only [List.length_append,hg]
      omega
    have hNo := decodeNodup G E es hge (hc.trans hl.symm)
    have hBV : ∀ p∈es, p.1<18 ∧ p.2<18 := by
      intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · rcases List.mem_append.mp hp with hp|hp
        · have H : ringEdges.all (fun p => decide (p.1<18 ∧ p.2<18))=true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp H p hp)
        · exact ⟨(hshape p hp).1,(hshape p hp).2.1⟩
      · apply suffix_bounded hs (fun x hx => ?_) p hp
        exact List.mem_range.mp (List.mem_filter.mp hx).1
    obtain ⟨ls,hSub,hCov,hEven,hBudget⟩ := H1Prefix.CertifiedLists.rowsFromMasks es ms 18 37
      hms.even hms.covered hms.budget
    let EF := number.symm.trans E
    have ha (a b : Fin 18) : G.Adj (EF a) (EF b) ↔
        (a.val,b.val)∈es ∨ (b.val,a.val)∈es := by
      simpa [EF,label,es] using hge (number.symm a) (number.symm b)
    obtain ⟨_,ss,hS,hC,hM⟩ := H1Prefix.CertifiedLists.rendered_to_ambient
      G EF es ls hBV hNo ha hSub hCov hEven
    exact Or.inr ⟨hc,ss,hS,hC,hM.le.trans hBudget⟩
end H1Prefix.FiveFiveEightLinked
end

section
namespace H1Prefix.FiveFiveEightLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)

private theorem eight_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hle : F ≤ G) (hc : noSmallCyclicCut G)
    {u v : V} (p : F.Walk u u) (r : F.Walk v v) (hp : p.IsCycle) (hr : r.IsCycle)
    (hP : ∀ x, E x ∈ p.toSubgraph.verts ↔ tag x=0)
    (hR : ∀ x, E x ∈ r.toSubgraph.verts ↔ tag x=2) :
    4 ≤ (crossPorts m eightSide).card := by
  rw [crossPorts_eq_cut G E m eightSide hG]
  let T : Set V := {x | eightSide (tag (E.symm x)) = true}
  have A : (r.mapLe hle).toSubgraph.verts ⊆ T := by
    intro x hx
    have H := (hR (E.symm x)).1 (by simpa using hx)
    change eightSide (tag (E.symm x)) = true
    simp [eightSide,H]
  have B : (p.mapLe hle).toSubgraph.verts ⊆ Tᶜ := by
    intro x hx hx'
    have H := (hP (E.symm x)).1 (by simpa using hx)
    change eightSide (tag (E.symm x)) = true at hx'
    simp [eightSide,H] at hx'
  exact hc T ⟨v,r.mapLe hle,hr.mapLe hle,A⟩ ⟨u,p.mapLe hle,hp.mapLe hle,B⟩

theorem ambient558_native {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp5 : p.length=5) (hq5 : q.length=5) (hr8 : r.length=8)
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
    NativeResult G := by
  obtain ⟨E,hP,hR,hEF⟩ := ordered558 p q r hp hq hr hp5 hq5 hr8 dpq dpr dqr hSpans hF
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
  have hB := eight_bound G F E m hG hle hCyc p r hp hr hP hR
  have hCases := port_cases m hM (diag_pent m hC 0 (by decide)) (diag_pent m hC 1 (by decide)) hB
  obtain ⟨a,hd,hpc,_,_⟩ := hCases
  obtain ⟨e,bs,hRing,hTag,hBank⟩ := normalize558 m hM hN hC a hpc hd
  let E' := e.trans E
  let d := conjugate m e
  have G' (x y : Chart) : G.Adj (E' x) (E' y) ↔ ringAdj x y ∨ d x=y := by
    change G.Adj (E (e x)) (E (e y)) ↔ ringAdj x y ∨ conjugate m e x=y
    rw [hG,hRing,← conjugate_apply m e x,e.injective.eq_iff]
  cases bs
  · have P' (x : Chart) : E' x∈p.toSubgraph.verts ↔ tag x=0 := by
      change E (e x)∈p.toSubgraph.verts ↔ _
      rw [hP,hTag]
      simp
    have Q' (x : Chart) : E' x∈q.toSubgraph.verts ↔ tag x=1 := by
      change E (e x)∈q.toSubgraph.verts ↔ _
      rw [hQ,hTag]
      simp
    exact rootTransport558 G F E' d (conjugate_invol m e hM) (conjugate_ne m e hN)
      G' hle hCyc p q hp hq P' Q' hBank hcub
  · have Q' (x : Chart) : E' x∈q.toSubgraph.verts ↔ tag x=0 := by
      change E (e x)∈q.toSubgraph.verts ↔ _
      rw [hQ,hTag]
      have h := tag_cases x
      rcases h with h|h|h <;> simp [h]
    have P' (x : Chart) : E' x∈p.toSubgraph.verts ↔ tag x=1 := by
      change E (e x)∈p.toSubgraph.verts ↔ _
      rw [hP,hTag]
      rcases tag_cases x with h|h|h <;> simp [h]
    exact rootTransport558 G F E' d (conjugate_invol m e hM) (conjugate_ne m e hN)
      G' hle hCyc q p hq hp Q' P' hBank hcub
end H1Prefix.FiveFiveEightLinked
end
open SimpleGraph Finset

-- Credit: @sovrana
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  rcases H1Prefix.FiveFiveEightLinked.ambient558_native G F p.2 q.2 r.2 hp' hq' hr' hp hq hr hdpq hdpr hdqr hU hF hSafe mate hm hG hn hs htri hc with ⟨X,Y,hX,hY,hXE,hYE,hUnion⟩ | ⟨hCard,ls,hR,hCov,hMass⟩
  · exact (hN ⟨X,Y,hX,hY,hUnion,hXE,hYE⟩).elim
  · exact ⟨ls,hR,hCov,by omega⟩
