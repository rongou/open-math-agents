import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1

namespace RamseyCubeCopy

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b

private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc

private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)

private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)

private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)

private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]

private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))

private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'

private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')

private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'

private def autsL_g0 : List (List Nat) := [
[0,1,2,3,4,5,6]
]
private def autsG_g0 : List (List Nat) := [
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
[1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12],
[2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9],
[3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11],
[4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14],
[5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13],
[6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10],
[7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]
]
private def specs_g0 : List (Nat × Nat × Nat) := [
(0,1,6),(0,2,6),(0,3,6),(0,4,6),(0,5,6),(0,6,6),(0,7,6)
]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 433344 ++ symClausesAux 7 autsL_g0 autsG_g0 specs_g0 (7 * 16)

private def cube0 : List (Nat × Nat) := []

private def cube1 : List (Nat × Nat) := cube0 ++ [(2 ^ 11, 0)]

def H1 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

end RamseyCubeCopy



namespace OMA.R45Rup

abbrev Clause := Nat × Nat

def Sat (a : Nat → Bool) (c : Clause) : Prop :=
  ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

/-- The two masks contain variables assigned true and false, respectively. -/
def Extends (a : Nat → Bool) (assignment : Clause) : Prop :=
  (∀ v, assignment.1.testBit v = true → a v = true) ∧
  (∀ v, assignment.2.testBit v = true → a v = false)

private def residual (assignment clause : Clause) : Clause :=
  (Nat.xor clause.1 (Nat.land clause.1 assignment.2),
   Nat.xor clause.2 (Nat.land clause.2 assignment.1))

private theorem residual_sat {a : Nat → Bool} {assignment clause : Clause}
    (h : Extends a assignment) (hs : Sat a clause) : Sat a (residual assignment clause) := by
  obtain ⟨v, hv⟩ := hs
  refine ⟨v, ?_⟩
  rcases hv with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · have hf : assignment.2.testBit v = false := by
      cases he : assignment.2.testBit v
      · rfl
      · have hv := h.2 v he
        simp [ha] at hv
    exact Or.inl ⟨by simp [residual, hp, hf], ha⟩
  · have ht : assignment.1.testBit v = false := by
      cases he : assignment.1.testBit v
      · rfl
      · have hv := h.1 v he
        simp [ha] at hv
    exact Or.inr ⟨by simp [residual, hn, ht], ha⟩

/-- A single pass over a clause either finds a contradiction, forces its sole
    remaining literal, or leaves the partial assignment as it is. -/
def step (assignment clause : Clause) : Option Clause :=
  let p := (residual assignment clause).1
  let n := (residual assignment clause).2
  match Nat.beq p 0, Nat.beq n 0 with
  | true, true => none
  | false, true =>
    match Nat.beq (Nat.land p (p - 1)) 0 with
    | true => some (Nat.lor assignment.1 p, assignment.2)
    | false => some assignment
  | true, false =>
    match Nat.beq (Nat.land n (n - 1)) 0 with
    | true => some (assignment.1, Nat.lor assignment.2 n)
    | false => some assignment
  | false, false => some assignment

theorem empty_unsat (a : Nat → Bool) : ¬ Sat a (0, 0) := by
  simp [Sat]

private theorem unique_bit {mask : Nat} (h₀ : Nat.beq mask 0 = false)
    (h₁ : Nat.beq (Nat.land mask (mask - 1)) 0 = true) : ∃ v, mask = 2 ^ v :=
  (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_beq_eq_false h₀)).mp
    (Nat.eq_of_beq_eq_true h₁)

theorem step_sound {a : Nat → Bool} {assignment clause : Clause}
    (h : Extends a assignment) (hc : Sat a clause) :
    match step assignment clause with
    | none => False
    | some next => Extends a next := by
  have hr := residual_sat h hc
  unfold step
  generalize residual assignment clause = rest at hr ⊢
  rcases rest with ⟨p, n⟩
  dsimp only
  cases hp : Nat.beq p 0 <;> cases hn : Nat.beq n 0 <;> dsimp only
  · exact h
  · cases hbit : Nat.beq (Nat.land p (p - 1)) 0 <;> dsimp only
    · exact h
    · obtain ⟨v, rfl⟩ := unique_bit hp hbit
      have ha : a v = true := by
        simpa [Sat, Nat.eq_of_beq_eq_true hn, Nat.testBit_two_pow] using hr
      refine ⟨fun w hw => ?_, h.2⟩
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact h.1 w hw
      · simp [Nat.testBit_two_pow] at hw
        subst w
        exact ha
  · cases hbit : Nat.beq (Nat.land n (n - 1)) 0 <;> dsimp only
    · exact h
    · obtain ⟨v, rfl⟩ := unique_bit hn hbit
      have ha : a v = false := by
        simpa [Sat, Nat.eq_of_beq_eq_true hp, Nat.testBit_two_pow] using hr
      refine ⟨h.1, fun w hw => ?_⟩
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact h.2 w hw
      · simp [Nat.testBit_two_pow] at hw
        subst w
        exact ha
  · exact empty_unsat a (by simpa [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn] using hr)

def scan {ι : Type} (clauseAt : ι → Clause) : List ι → Clause → Option Clause
  | [], assignment => some assignment
  | i :: is, assignment =>
    match step assignment (clauseAt i) with
    | none => none
    | some next => scan clauseAt is next

theorem scan_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    (pool : List ι) (assignment : Clause) (h : Extends a assignment)
    (hpool : ∀ i ∈ pool, Sat a (clauseAt i)) :
    match scan clauseAt pool assignment with
    | none => False
    | some next => Extends a next := by
  induction pool generalizing assignment with
  | nil => exact h
  | cons i is ih =>
    unfold scan
    have hs := step_sound h (hpool i List.mem_cons_self)
    cases he : step assignment (clauseAt i) with
    | none => rw [he] at hs; exact hs
    | some next =>
      rw [he] at hs
      exact ih next hs (fun j hj => hpool j (List.mem_cons_of_mem i hj))

theorem extends_negated {a : Nat → Bool} {c : Clause} (h : ¬ Sat a c) :
    Extends a (c.2, c.1) := by
  constructor
  · intro v hv
    cases ha : a v
    · exact False.elim (h ⟨v, Or.inr ⟨hv, ha⟩⟩)
    · rfl
  · intro v hv
    cases ha : a v
    · rfl
    · exact False.elim (h ⟨v, Or.inl ⟨hv, ha⟩⟩)

def passes {ι : Type} (clauseAt : ι → Clause) : List (List ι) → Clause → Bool
  | [], _ => false
  | pool :: pools, assignment =>
    match scan clauseAt pool assignment with
    | none => true
    | some next => passes clauseAt pools next

private theorem passes_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    (pools : List (List ι)) (assignment : Clause) (h : Extends a assignment)
    (hpools : ∀ pool ∈ pools, ∀ i ∈ pool, Sat a (clauseAt i))
    (hc : passes clauseAt pools assignment = true) : False := by
  induction pools generalizing assignment with
  | nil => cases hc
  | cons pool pools ih =>
    unfold passes at hc
    have hs := scan_sound pool assignment h (hpools pool List.mem_cons_self)
    cases he : scan clauseAt pool assignment with
    | none => rw [he] at hs; exact hs
    | some next =>
      rw [he] at hs hc
      exact ih next hs (fun p hp => hpools p (List.mem_cons_of_mem pool hp)) hc

/-- Reverse unit propagation with one supplied pool per pass. -/
def check {ι : Type} (clauseAt : ι → Clause) (pools : List (List ι)) (c : Clause) : Bool :=
  passes clauseAt pools (c.2, c.1)

theorem check_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    {pools : List (List ι)} {c : Clause} (hpools : ∀ pool ∈ pools, ∀ i ∈ pool, Sat a (clauseAt i))
    (hc : check clauseAt pools c = true) : Sat a c := by
  apply Classical.byContradiction
  intro h
  exact passes_sound pools (c.2, c.1) (extends_negated h) hpools hc

def repeatPass {ι : Type} (clauseAt : ι → Clause) (pool : List ι) : Nat → Clause → Bool
  | 0, _ => false
  | fuel + 1, assignment =>
    match scan clauseAt pool assignment with
    | none => true
    | some next =>
      match Nat.beq assignment.1 next.1 && Nat.beq assignment.2 next.2 with
      | true => false
      | false => repeatPass clauseAt pool fuel next

private theorem repeatPass_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    (pool : List ι) (hpool : ∀ i ∈ pool, Sat a (clauseAt i)) (fuel : Nat)
    (assignment : Clause) (h : Extends a assignment)
    (hc : repeatPass clauseAt pool fuel assignment = true) : False := by
  induction fuel generalizing assignment with
  | zero => cases hc
  | succ fuel ih =>
    unfold repeatPass at hc
    have hs := scan_sound pool assignment h hpool
    cases he : scan clauseAt pool assignment with
    | none => rw [he] at hs; exact hs
    | some next =>
      rw [he] at hs hc
      dsimp only at hc
      cases hh : Nat.beq assignment.1 next.1 && Nat.beq assignment.2 next.2 <;> rw [hh] at hc
      · exact ih next hs hc
      · cases hc

/-- Reverse unit propagation with repeated scans of one pool. -/
def repeatCheck {ι : Type} (clauseAt : ι → Clause) (pool : List ι) (fuel : Nat)
    (c : Clause) : Bool :=
  repeatPass clauseAt pool fuel (c.2, c.1)

theorem repeatCheck_sound {ι : Type} {clauseAt : ι → Clause} {a : Nat → Bool}
    {pool : List ι} {fuel : Nat} {c : Clause} (hpool : ∀ i ∈ pool, Sat a (clauseAt i))
    (hc : repeatCheck clauseAt pool fuel c = true) : Sat a c := by
  apply Classical.byContradiction
  intro h
  exact repeatPass_sound pool hpool fuel (c.2, c.1) (extends_negated h) hc

end OMA.R45Rup


namespace OMA.R45
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
end OMA.R45



namespace OMA.R45Rup.Indexed

/-- Each bit position names a clause. The six masks hold its remaining literal count. -/
structure Counts where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat

def Counts.dec (c : Counts) (mask : Nat) : Counts :=
  let b0 := Nat.xor c.b0 mask
  let m1 := Nat.land b0 mask
  let b1 := Nat.xor c.b1 m1
  let m2 := Nat.land b1 m1
  let b2 := Nat.xor c.b2 m2
  let m3 := Nat.land b2 m2
  let b3 := Nat.xor c.b3 m3
  let m4 := Nat.land b3 m3
  let b4 := Nat.xor c.b4 m4
  let m5 := Nat.land b4 m4
  ⟨b0, b1, b2, b3, b4, Nat.xor c.b5 m5⟩

def Counts.moreThanOne (c : Counts) : Nat :=
  Nat.lor c.b1 (Nat.lor c.b2 (Nat.lor c.b3 (Nat.lor c.b4 c.b5)))

def without (x y : Nat) : Nat := Nat.xor x (Nat.land x y)

/-- The highest set-bit index, within a mask of at most `2 ^ widthLog` bits. -/
private def loneVariable (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x8687f3884af49989544b60f5089ab78aef55594c00612af60e09c19b35b87d8bcdf05d56be5a754d42007862182ba6f7ac0f500a3ec2249cc63645b9927e678cd8ce00f1975eb55728bf7b5b7376a44e22436500b379a263a0191b2ceaa71df800ad2e108351ec0bca3fa9c3d5251f9dfdc7fa37e24600ba3a93af7fde68308de5d912cf6c0085f24998535f07b6ee5800290dc0347ccc5cbd74417717a5ab4f3d23c5449166d70096b4277a72a32164b2a19f1ae91cff2d82ebc9a8d41efcf9e10039aedd2fe4116b84485206ed000c33cbbc4016aa3cc490d695267120b19ee8fe81c8d3fbe038dce36a47050032bb153b8f9470b0e780d2dfdb690431148e6fe6d1da03136ed0026d010000 (8 * (x % 269))) 255

private def loneSlot (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x80180200c803e7d00d294804819e7e35f00eedd295688805fcb81a655e7faa136047300f4f7ede024296dd8689728806b6cfcc91081b3fc6566e8e80b09aa25c6361e9547489b010d294f87d6edfa280259db297e62dd961868a55d7292ac807557b6dab3fcdc8091107d81c0c83fdd04657df46e913be81831b0aadfaa36455c75e3362a09e96970475f3589ccd1011a57d2a3774f979a7d7422ee011ba295160267719dcc09298f0fe63aefddaef5619a5e68bebf55e31472ab732ad10a808dd3558f30b6e0e8ab46a0fce4d7c811f59120a607ea3b81d4520c95343fe633d0533c658fe3df5da46ea0ed13c233e82f08832b1ab0b1e6ae0961aa45b764666d5c82185e4f8c363e25a0aba8e97b95971d6a476a78f36b2989dab9cd28c30129d5a58d64d2b3b6378be14fa2be79b86b7d818342348bee11b311c841a2a88a517c420271bb7728d59dd6a5c0ae2d29950ff106c3e6445aaf05ffddbcb8ef6f1761a948a5f85268c839ec003c55f3a3315d3172b2eab742da2aefd310be52809ed9dd4e91559df0f3176db6f0a20e9214ab517f6a1944fcf17b4d8055c824101f6740913f530a724207f4dca3c59c81e7934532620ca578535c943ffb84634b4fd0605933dfa7659bd9fe414bdf6c2fda53bc6eb7ae0ee92813dc86234936e83d23f09e1f833bd3b1bf7eb0c32e1e70fcae141496212daa59cd5b871a64728666e7bc5c92fa219d4a5e51faf8d700364ccae266f9a0b269ba99a6e984a9b966ca972744d6b3ca477b21a794bbf37ca5b2a37e89e4b2abadb3cd39178c430301346e9d65dea59337d65c3dd2c73b3b77b7379f57be28f54fbb8d2bfe0479cead86cf5c7d999d184ce44240ab48c159ee2a021b42f311d58c8428b3a2bcc188bff2518246c431c4028f841bcc5f7732c78d6be79ded416a6a81c0b083e2ee4029a5c0510667f11b496c4fece6527d45b7eeaf14e0600fb5ddc5afcb9ec8ef7546f188fa61b12494934ba60a40853a1268dad883a713ec10d103d0675603253a4e6b3165a0d329f372cb122ebd14b7516c2db5002afe16fd4dc410c822e53b5d80ae7aedaa9edd53f9e92a2555ac7ddf1642f3279776eef2b700e50a36300ea1e3215b92ab63b31808876a24579453a0fd0ded17c40d4d9575056c2cc83bd04112831f7266741ca2914334f54eaa0a85892432c4080b464dd543a3d0ce59d16981f3f67941e04545722635860cb56f5793e953657cc95bc340044ab850d86353ecb50e09d0759305aacb33e539fa827065a076bdaf77fe557f14c990df7f4ac30461da6c983bd49c6ec1ed7af9c00efbc69297a113e04cc87786235403937095e84fc6d2482cf0a44de201ae834176bd49c8b1cb88f7f5aab0d0e032f4451e80db0fdeb2ae2764415a4a96363812e0bbaa65509ced1c5b93ef71b4ea648ed02877f466fb537bdc675ca1022fb08d21ae0cd4b8715e62d11fb4c3f8ed0a701250365722ccb22de275966fa153a0c39a26a0b5baa05d9a7434e99eb74aa044b97ace6cbf61973849745d90d6c3413cbbb0478611b22921a7a53c4bc198f38cafca6af7b2bfab37f74e89fae74b39b8abb273db47decd46ba9182048c565d304cf401429046f6e49d70795df41ea5a69c33895dd66bddc3e5fbd2d76973cc903b8f7a7b89a237ac39f588afbe3fe88f60634fca21b8ec282c0582e0598c79d1aaeae4e686d14ff5d1947da41a99e988185993ce51894258620ac19f48ddfa15ac1dee34f1a03fdd1b5f4d2f499711e3ad58d75e843c338b4952a2ca4fcc206e88c464ff3ce95198ba2476afc44da91c59ad029894f85fa01bdc9bc6018d774a6f2c86068d73c0be8d859df968d42ac36a749fa82429c0cb9f08438fe2f6efe4122229b35a5c1cff5111f0668866f1220fb4a0f76c57b2fed7e9e6663d27e3e445c9c37ef0b0af29584e17596010f2fb643adddb025b0b7dcbabc9ec91a3ef8eff547fbbf1992c8fb77b61c133125bbb94a7a434c491a61d9ba41f3f854141a13f6c68e64fad952e83b04f714dfeec262a0d243f03ec8a0683de5610c03265673a5789e6c15e317a325a1b3bd332389f4e9f72d909b1325b2ec406d15c21b764ce16dde22dc93a50187c2b0aabe171d8fd5098dc5ee710df27823c72e54e87b5ea9380b7ffe7b817edbfc9a9f4f5dd6b6a3fab07e93d27a26e6055b555c7e0c6df282f643a07f33a5579811976ff0def3ebdb71dd10e64d50a4450631fe10ebf061e45b5216e23b93a76ab79d33b42bc1811b18881b96a350d458cb69468373a12e8fd1ed7dee0a017d17940ef514da791576b82057bd7c2d7acc84d21bd132c4129cb2842f81f8cc82674a7742b1fca34b091546c335739f55b8beab99b0a9a0058acbf244f822c5d3f0815beb4727b4de5ad544122a3ead60cf32359eb1016ae14820e783f7c7b7950e31e13b1455deb573bce264332587b440cc3f457056d57a4483ea59153707457df48c961ebbc404a401fc444b174b860de0d976263654e3edeceb51100e0a2cfd0872059439805beb5acc84733f60f53acadfa9ae52716b865b28e07769abdb767f78c37fe6a1f5801a814d418991860df84eff4b3abc31a4d4628b8da7892c99a6d3be96649db9d6ed3581ee20d7b063b9c19560f0b00bc7efd92a1317a2d9913f64d04d628c880be787a302369074044cc938aa9096f25e857fdfc7b68d2555382da53f0bdcf44ef04e219d11af50b835ed517778fbd5d1f9c9cc6b1d46ab899fef805bc5abad4b0ee760e1de93303f24460721e9fc20dc54c0fe71eeb360dae328c765a1d4164eda4b890964356639afe12f64b0bc905aa77fb551dcd9cfed3d1d4685bae743f0fc071c28a4eb3546497f9ed1e722887f77f5ff7670ff9b54a8a7be672c686d15cbffb103e4b2fcb5608eced21ba8ce0df1ed4c7c0872bf25e76742d2dbc1fcc6a4c451df8f6d3d0b1cf7025cd251d53366ffd7232a7ccc10522e8bee28e4d5979316fb2fe154e3ba0db5839b16426b0900b624bbabcef05ec189a821d435f67e9aa8eeb82e34abe0f0456b3b98f20acf9006ccd4ef628de9747c284a9eb746874d91c48d6dbf4342b323cc5e9bb18e347967661230eb232d4922dada7bdbe53d7804bd1fe199389f39c6ccb031dca74c6af81c9b2c51ffac3d5380f9174f9798a06d5ae80354b4d0d9b99b1abc1d1274621db57047dfc50cd55cf6bb70b91925320502d8c6d5565e525305368cf57c7015fff2916854707256e58989d82a907a1385e0cce41fc06a5b10769da3833923095ef89d678c0bde488c3fe2a5fc84fd2ee4f76a94173d599c91fa43b9933f7b12a7b96fd9a33c737b300c3a8f2f591568b01c1be4e3dfe9fb28f7a0f0649f04fdb5aa22eefb8f39dc29c9f2c1166583bc0e0626d98d49979e0921ab5a7eaf0b84e7c6486e24d150431f5ebad19574b7dbcf141b5f899f060989191186c1a99494fce69aa18ad8242621f8637e60ad4371a077848ef69dfb3db15be9cc1e879ee4a904f2e5da04ebafdea731b62e5f4e7a92f54ad998d3c11fe113aeb4158e04775f2cc8446b5c3485d8b5b9a953d96a2df22a50508cc3ad106f60a88d902465351ff46ceceabef51ad508bbe38248f646b08dbc458e0daa3861c69769aec4d02a7c4895c03f8684cfa13c41be9edc9c496c6174818ed7f775876a70d392c9d93607bec8d8c4a3c1d7cbe9d6fd86d729e0bf69698ced43344ac4d896a8b344a0a66a833ce42ad75c0d5ebba0c57085bb33909e3e308e56f0f97e4247b223bf929c67835b0205c2614d0096c5123101f1da0669b258678d1f132d621023eb4b9240f8d466c6daf7b3ce0feea7d7ea347e67dc063e88327f53f3e5ac745d7829c4a467f04bf0b1d8caf32009598ab4e219b75a6ab60238b0f3755fb7f3b43bb37ddec6eb031155b1cb2b7e4a3cbb31fbcaf44ecaca91a4a69ef94c8f009fa548afafbca86f1a1cb92dc148fcb2e77c3d161d521134484126faebbc42d94b3d77a585934d382492d78a62f93d9ccdca42751f40c1085597b14297fa148a2f6d5ee68f6d76507d1adaaea52fba383c0370501467154b6dffc5aec3d0f62bea50d39bb44008803f9b3c8b983069abe3dfbb65621d30c12b73272765683933a662378aa18e6ddb715f9e6318706a338ed5a27e1b3ce33d34c522398a69f5cd7ea08e872e5d190a371b146bd25c6f32ed70d407f71d1691bc22f9ab772554cf73316e207de3e452dd02f93b5f25028c887d47e2b1d57aacd5de186601d9226fd6527099693dc6307ee8bfc10e36af285d6824cf7c7329fe557c9e886dbb5f017a9467b80c00080000be7c29381835eedc687fca654aa04724f6023dd7727b6b90f3fb6e7b085c5e9489ad287d5a279dae6161755c2ab556ab2c7f07c0c7d03df313a830ade6445e2a0896ff34cd0a5637679942111a515770c08f0eaeeef4a5debe313b72109dd2f2f0e769f4d61f40a5a3a45153363233bfe2da30ec232f07b191e59605b666c217f8be24ba7b94d69a77b28ab88c29d4d633b5be02bd86a18248a1b2840889c411ba8d46a4e2c50e6c24595fecb7f1694785183803b3a2d302e92d9fd2e51ed8e90def76c0a121317e94317a05440f73ff522414db59b792261577c93b83b4e058fa6bd814ac2e3bb7ad927c85935d22e1ebd2f7d32d0fb41312c9cc7192857bb2f9d491f96ffcc96f82689a54a86c97433c9b204baca437d4b1db291630246d5dd336c3c73a7b6f568f4b8ce03eacf5b99cce30aa158a012f258b8b2cc0ff12451c3f83c5e2c6be6d40a80082e3f5bf666b48feb27c7ed4dffb45aeec75458f912334aa3fa11ad77120d0066324e6a59f9f2b11d1316b4ffe15dc3821b5ce79a9d3f8a24c7c641796ef10e462f1e2b913b288645639fdec40c574c2bbcf282265ca1333ea95882c3b455420cd1683f51df57158556e3e857bbc24490d73ebe08592aca53826f075f7657e98ff49460c9749b1ec9bfbc57a004b785402094fc582b44c1ad1759c7b875a90df4440daeb1763a496370ba54fd1b3ee4e9ecf7f3b52c6610108ce0b8702d04c2d0924f72122c5951523990b405c433eb6043acdf60848d8f340baf61092053b197caeaf6faa74dae69b72727dd6b920365ccf328f6e307841d69b95cbdc5fa768c8ff799a1c388aefe7062a20c2758198b1a94e514e19341998799218886119edf9c1c4f0fdcf4c9963ac75dc32951a4e06d463ce88b96aeda89ac893f9fc9a18ca6e6053bfd84967ac249e428b9e38e6ee221359cfe1ef86520e0f67b17e863c3e39c20af9577580f1439b01b7cbc81a2efefba92b77a132bba7a3490d9af3e140f6b64e52d04edfd62943ec893dd0bf56678815da31b3a237e9e90825a405c204cdde193987baaa1d7097ee6f26c71e86a927fe816fc84f4b69b06d26e5f5540c582ea06a54118f0cebcdd04d444ffe0f055b4e22a759d22bb1b01b850ccb58362e7ed609f178f50790b81bd67abd2032b9ca2f7cc74a6b1e4af46b738b8a99a9ffcbef81d3e5bd27a5ac121ad5322b0fe13e77c7a0e23b0deabcd331b433f356c447590073f471ea049fc31730dd76154decd0ff2ce71f397eb484660ecacae46b728d699766c36a1e1a741785f4ee3aaa4c8b7891a6c965b9c35720c63a955affefc130d9864c6270bda2f9064cbaa8f247fcb67552a52dcef039d050aed478ed1ecc54699fd5bbad3e75de83f1071fc154b71d60c28ba1c4ec88f355afd64a9047fadcced2467e73fbf2893537f8e717f6ff6ff8a896716d0ffae4ab55ceca8bf1d7bfbf1673dbbc6951c6d21ce5ccd52ffc2a61048bde4c9302fde3ab5716308f24aceec1721cf66a8d2e2e0e6b2f1f8ffd4d8dd7c19ea873c47bf3b315e88e267530d2d3dacdbd77f1fd388c6b31c4c51c851e3d4f909786d4034d0c9b01d0620703c4f5ce70a25202cd545243677c6ffe6847248972a8137ccdc05106a3722ff888bf487e2984ee4e940598fa39321296fc3c62ff8f11551c0e3cfb1a0e9efb59eee39cc9e165bbf26c4980915a60b7c6324c430bac74acf05f705f190c1994e9a9d8121e7e5436777f683dae9b878a8fe5ceb9a722e47a84acd3be10b400462cb6b485cb99d95f21507ad06099013506cdbeed4fe37f638da8df385975c4c7c3c0284b3c39ec495747d7e875d38d92bebc49d7bd6ed71bf58cd343d88b33a653cdd745eac56bb29e28e4f9647abf867701f61396b30fd9fb248d02d523d923d45daecdfa7c346dbf88253eac6781a454bed8b1ff8aa19a6aa38a754f3ab36c6d114cb14a231ef43ca8a684c79f9af9a851cac13b2d3d0520483fad42c3d6858381d77f92cdb750c0f97a97e8a15ed6d67d0ae9ba20361454b5c59d0eea49ba0879b2982abdbb51d22b6275392622a17db69e57058ec7e0e32c518a5cd68e75d03706bc6f270cf7091af99254732206e4402e5f18c747dd56d5c65f225526692306bfb3695d5cf629e7c86da01667a00000a29235d68665347102272690e6e65c48997d49d96162aaab107bd02139add5e196eccf375420514c07aeda5c312108f2e69e1f3a3953233ada2231b1895f66bf8aba6d68b278c1d62bdf86948983fc408d3e2b6c15fdf1585003ad2f2d8e50e8f76b21294205373e24059a260c92b4dfa51493ba926934e1df7c0fa12b7187bad486fe6f79a46c83c84b937cdb13015dcc3b7b58f3e02f5ace21572f18b1ff01c2c5dbe5a7fe3e665fea7ecfb3ec68f8349a10711065e699f1d124fedc2b5ba9ca23640ef062eb9088539e40bc2a281ca0ea82c25411671de5843e7bc10d6e07ac926ef7598e45f49a9be79f78409382a1ac9c65a8443eb0a480b9d1a4e87f2c6508b86f4c124e22b1510b3432042f5fd8ebae91f196af574c9b67dc202cf26e241c95b5f9c8e9a08ad061c2698a4e419298618719dc1bfdb99575c95006cce76ad9abf9e18b604d83ac142738d220cfd8640f57e73e20ae757438b7b1a1fb9779bb948ff3df6a52cdfc43d3dc56515cb39e9d259c1fde087a1d6ee5c70a918154f3b05e5e0c4a05117ebb4d3fdf5b3a742ba1b7cb42e609ef4fb807aa32a2f64a54ae737999cbdd3d279120321e12c793afbccb4256b58ff46048172760ecc2cd396845cab6b6698c351a685e3a98b6a6bb9b20b954efbd97626a2e4caf23b66a51f0250978dcc49fcad2de707054a60ba1b88eafc903dcb466fbe352e70ff5a886cfe49cebf1cbf0dba51b1cdd512a58bc92fe39162249c16f652e16b18fe8dc9e9c46b308e130cdab77e38731b1c73d39770339af61fc4e70902b5237c5683896136c04a36f8748684d93ffa21283c58f01bffb09eeeedc9dbbe4975a5c6242f7495f618f94dd807e47763d9877e5ba717a7d3ab3f2ca85bd9450660834fbede368d9384c4bc013c2494d7dd37bead7ad708ccd87a64d73c559e1f95bf701e96ad9e8cf23cd44cde345881ac5a44d8a8a96a9753b351134a1f42a679f8a84c123cf48242b857d76cdac0e97d5ec7cfba1144c58ea3086981bb42b5391a169e48ebe318a48e636f6f1f6ff98731e435f047cd5b224691bfa5d429d6d967900935c65202190d5c37d3615ab0d01adc96d374513aec311f2d1f2531da1b1766aba5b26d6186883e8d26c0f140392d7e8e21105223f25fb4c148925e1c0f9717d476f66c74b8db05db7b4e01ce12f0fefc5ca7e6647ebec5348710e68d11dc1a9b63f62d88440a280ea75401dd3e60d5ac8f7445e9bd7838299c5442a47d197f108a4c022a0b2041d8d91eaf49b52016e195ac8d8acc254e398519cfda75b06b6acf9d603ac038ccfc0f43e1756b7afb8bb8f3c52b43c564b38258ddf1d5c6f814b040c31164d25b22b9cb309db7f3294a4736cbc278320c78bcb56af45171ecb395caa6971a53a8a6a20aefa6254c9b65f0178c9fbde6549a1aafbdcafbde6fa87e48f1bdb91cc2a492e161c152e08fd9e8b2f30b77d31a3d203261e708522682135a3548593e1278effafeecbbd5a442e5f594c7e33d8e5a7a6b3e85a50534ee35383c00493d36d798cba63c54f9401dd9d23bcdd880a438a8752112f419f7c11481856cd997c7ce143ea29802b4a158ea8a336ef6e7305efd5a6905d36d800865190c7d2aafadb373aebf2c530b16ba4d6083d6bf038e8d05125e147e1b7166f54b75dae002efc5b663ec470fd10a9a62c409ea61dc0d4f739bc828441d1808922904091d9b46e0c8cc24984fd906af9cabfcfb3e0b79bb752a5632571d48130c24d12b809c328735277c775691703946963a7209624b6478bde5a19dc9e6ee47db82a31602df9e730a319031707681a3493d8eeeeb5a35f47e2e59b3d504e34bffd358cac5301c23a87f8a71119f6480cd87cdea12b38e936d72fd595d200790baae372f2bb15d5f6bee8c25de1a6f45d92ee66270ea994081dbf72827d1722891c6dfc23fd8f9bcfab785292568124d009b734c7616f695208b63de4dc8e462a22de30903068093ceea5f3e58503bfe8c901b87e11047f7cc2b236cd58006aadf2ad5ee8be195d8661a981da8262276defd7cf952881109ac75694b62dc72a130867fee9e57bfd01a10f7cb36b005f29e8a5d7a978256ddcf8810c74b612a067ee560197ca004e89a966dc80fb6067d018003a9580e67c00280d001000000 (12 * (x % 4099))) 4095

private def lowOne (x : Nat) : Nat := Nat.xor x (Nat.land x (x-1))

def topBit (log x lo : Nat) : Nat :=
  lo + (if log == 8 then loneVariable (lowOne x) else loneSlot (lowOne x))

/-- A literal occurrence maps a variable to the sets of clauses with each sign. -/
structure Index where
  occurrences : Nat → Clause
  live : Nat
  widths : Counts
  variableLog : Nat
  slotLog : Nat

structure Open where
  live : Nat
  widths : Counts

def Open.assign (s : Open) (occ : Clause) (v : Bool) : Open :=
  let live := without s.live (if v then occ.1 else occ.2)
  let mask := Nat.land live (if v then occ.2 else occ.1)
  ⟨live, s.widths.dec mask⟩

def assignMask (ix : Index) (v : Bool) : Nat → Nat → Open → Open
  | 0, _, s => s
  | fuel + 1, m, s =>
    match Nat.beq m 0 with
    | true => s
    | false =>
      let i := topBit ix.variableLog m 0
      let next := Nat.xor m (Nat.shiftLeft 1 i)
      assignMask ix v fuel next (s.assign (ix.occurrences i) v)

def Open.select (s : Open) : Nat :=
  let candidate := without s.live s.widths.moreThanOne
  let conflict := without candidate s.widths.b0
  match Nat.beq conflict 0 with
  | true => candidate
  | false => conflict

def close (ix : Index) (clauseAt : Nat → Option Clause) : Nat → Clause → Open → Bool
  | 0, _, _ => false
  | fuel + 1, known, s =>
    let mask := s.select
    match Nat.beq mask 0 with
    | true => false
    | false =>
      let i := topBit ix.slotLog mask 0
      match clauseAt i with
      | none => false
      | some c =>
        match step known c with
        | none => true
        | some next =>
          match Nat.beq known.1 next.1, Nat.beq known.2 next.2 with
          | true, true => false
          | true, false =>
            let v := loneVariable (Nat.xor known.2 next.2)
            close ix clauseAt fuel next (s.assign (ix.occurrences v) false)
          | false, _ =>
            let v := loneVariable (Nat.xor known.1 next.1)
            close ix clauseAt fuel next (s.assign (ix.occurrences v) true)

private theorem close_sound (ix : Index) (clauseAt : Nat → Option Clause)
    (a : Nat → Bool) (hc : ∀ i c, clauseAt i = some c → Sat a c) :
    ∀ fuel known s, Extends a known → close ix clauseAt fuel known s = true → False := by
  intro fuel
  induction fuel with
  | zero => intro known s he h; cases h
  | succ fuel ih =>
    intro known s he h
    unfold close at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i c hget
        have hstep := step_sound he (hc _ _ hget)
        split at h
        · rename_i hs
          rw [hs] at hstep
          exact hstep
        · rename_i next hs
          rw [hs] at hstep
          split at h
          · cases h
          · exact ih _ _ hstep h
          · exact ih _ _ hstep h

def check (ix : Index) (clauseAt : Nat → Option Clause) (fuel : Nat) (c : Clause) : Bool :=
  let initial : Open := ⟨ix.live, ix.widths⟩
  let s := assignMask ix true fuel c.2 initial
  let s := assignMask ix false fuel c.1 s
  close ix clauseAt fuel (c.2, c.1) s

theorem check_sound (ix : Index) (clauseAt : Nat → Option Clause) (fuel : Nat) (c : Clause)
    (a : Nat → Bool) (hc : ∀ i d, clauseAt i = some d → Sat a d)
    (h : check ix clauseAt fuel c = true) : Sat a c := by
  apply Classical.byContradiction
  intro hn
  exact close_sound ix clauseAt a hc fuel _ _ (extends_negated hn) h

inductive Tree (α : Type) where
  | leaf (value : α)
  | node (left right : Tree α)

def Tree.fill {α : Type} (zero : α) : Nat → Tree α
  | 0 => .leaf zero
  | depth + 1 => let sub := Tree.fill zero depth; .node sub sub

def Tree.get {α : Type} : Tree α → Nat → α
  | .leaf value, _ => value
  | .node left right, key =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => left.get (Nat.shiftRight key 1)
    | false => right.get (Nat.shiftRight key 1)

def Tree.modify {α : Type} : Tree α → Nat → (α → α) → Tree α
  | .leaf value, _, f => .leaf (f value)
  | .node left right, key, f =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => .node (left.modify (Nat.shiftRight key 1) f) right
    | false => .node left (right.modify (Nat.shiftRight key 1) f)

def Counts.put (c : Counts) (slot width : Nat) : Counts :=
  let set (plane bit : Nat) :=
    match Nat.beq (Nat.land width bit) 0 with
    | true => without plane slot
    | false => Nat.lor plane slot
  ⟨set c.b0 1, set c.b1 2, set c.b2 4, set c.b3 8, set c.b4 16, set c.b5 32⟩

structure Data where
  occurrenceTree : Tree Clause
  live : Nat
  widths : Counts
  variableLog : Nat
  slotLog : Nat

def Data.empty (variableLog slotLog : Nat) : Data :=
  ⟨Tree.fill (0, 0) variableLog, 0, ⟨0, 0, 0, 0, 0, 0⟩, variableLog, slotLog⟩

def Data.view (d : Data) : Index :=
  ⟨d.occurrenceTree.get, d.live, d.widths, d.variableLog, d.slotLog⟩

def toggleOccurrences (variableLog slot : Nat) (sign : Bool) :
    Nat → Nat → Tree Clause → Tree Clause
  | 0, _, tree => tree
  | fuel + 1, m, tree =>
    match Nat.beq m 0 with
    | true => tree
    | false =>
      let v := topBit variableLog m 0
      let remaining := Nat.xor m (Nat.shiftLeft 1 v)
      let next := tree.modify v (fun (p, n) =>
        if sign then (p, Nat.xor n slot) else (Nat.xor p slot, n))
      toggleOccurrences variableLog slot sign fuel remaining next

def popCount : Nat → Nat → Nat → Nat
  | 0, _, count => count
  | fuel + 1, m, count =>
    match Nat.beq m 0 with
    | true => count
    | false => popCount fuel (Nat.land m (m - 1)) (count + 1)

def Data.put (d : Data) (i : Nat) (old new : Clause) : Data :=
  let slot := Nat.shiftLeft 1 i
  let old := match Nat.beq (Nat.land d.live slot) 0 with
    | true => (0, 0)
    | false => old
  let tree := toggleOccurrences d.variableLog slot false 128 (Nat.xor old.1 new.1) d.occurrenceTree
  let tree := toggleOccurrences d.variableLog slot true 128 (Nat.xor old.2 new.2) tree
  let width := popCount 64 (Nat.lor new.1 new.2) 0
  ⟨tree, Nat.lor d.live slot, d.widths.put slot width, d.variableLog, d.slotLog⟩

def test (get : Nat → Clause) (d : Data) (c : Clause) : Bool :=
  check d.view (some ∘ get) (Nat.shiftLeft 1 d.variableLog) c

theorem test_sound (get : Nat → Clause) (d : Data) (c : Clause) (a : Nat → Bool)
    (hall : ∀ i, Sat a (get i)) (h : test get d c = true) : Sat a c := by
  refine check_sound d.view (some ∘ get) _ c a ?_ h
  intro i e he
  cases he
  exact hall i

end OMA.R45Rup.Indexed



namespace OMA.R45Chronology

open R45Rup
open R45 (BTree)

def defaultClause : Clause := (1, 1)

private theorem default_sat (a : Nat → Bool) : Sat a defaultClause := by
  use 0
  cases h : a 0 <;> simp [defaultClause]

def Store := BTree Clause

def Valid (a : Nat → Bool) (t : Store) : Prop := t.All (Sat a)

private theorem all_default (a : Nat → Bool) :
    ∀ depth, Valid a (BTree.mkD defaultClause depth)
  | 0 => default_sat a
  | depth + 1 => ⟨all_default a depth, all_default a depth⟩

private theorem get_valid {a : Nat → Bool} :
    ∀ t : Store, Valid a t → ∀ i, Sat a (t.get i)
  | .leaf _, h, _ => h
  | .node l r, ⟨hl,hr⟩, i => by
    unfold BTree.get
    cases Nat.beq (Nat.land i 1) 0
    · exact get_valid r hr _
    · exact get_valid l hl _

private theorem put_valid {a : Nat → Bool} :
    ∀ t : Store, Valid a t → ∀ i c, Sat a c → Valid a (t.set i c)
  | .leaf _, _, _, _, h => h
  | .node l r, ⟨hl,hr⟩, i, c, h => by
    unfold BTree.set
    cases Nat.beq (Nat.land i 1) 0
    · exact ⟨hl,put_valid r hr _ c h⟩
    · exact ⟨put_valid l hl _ c h,hr⟩

structure Oracle (σ : Type) where
  empty : σ
  put : σ → Nat → Clause → Clause → σ
  test : (Nat → Clause) → σ → Clause → Bool
  sound : ∀ (get : Nat → Clause) (data : σ) (c : Clause) (a : Nat → Bool),
    (∀ id, Sat a (get id)) → test get data c = true → Sat a c

structure State (σ : Type) where
  store : Store
  index : σ

def add (o : Oracle σ) (s : State σ) (i : Nat) (c : Clause) : State σ :=
  ⟨s.store.set i c, o.put s.index i (s.store.get i) c⟩

private theorem add_valid (o : Oracle σ) (s : State σ) (i : Nat) (c : Clause) (a : Nat → Bool)
    (hs : Valid a s.store) (hc : Sat a c) : Valid a (add o s i c).store :=
  put_valid _ hs _ _ hc

def load (o : Oracle σ) : List Clause → Nat → State σ → State σ
  | [], _, s => s
  | c :: cs, i, s => load o cs (i+1) (add o s i c)

private theorem load_valid (o : Oracle σ) (a : Nat → Bool) :
    ∀ (cs : List Clause) (i : Nat) (s : State σ), (∀ c ∈ cs, Sat a c) →
      Valid a s.store → Valid a (load o cs i s).store
  | [], _, _, _, h => h
  | c :: cs, i, s, hcs, hs =>
    load_valid o a cs (i+1) (add o s i c) (fun d hd => hcs d (List.mem_cons_of_mem c hd))
      (add_valid o s i c a hs (hcs c List.mem_cons_self))

def replay (o : Oracle σ) : List (Nat × Clause) → State σ → Bool
  | [], _ => false
  | (i,c) :: rest, s =>
    if o.test s.store.get s.index c then
      if c == (0,0) then true else replay o rest (add o s i c)
    else false

private theorem replay_sound (o : Oracle σ) (a : Nat → Bool) :
    ∀ cs (s : State σ), Valid a s.store → replay o cs s = true → False
  | [], _, _, h => by cases h
  | (i,c) :: rest, s, hs, h => by
    simp only [replay] at h
    split at h
    next hk =>
      have hc := o.sound s.store.get s.index c a (get_valid _ hs) hk
      split at h
      next he => exact empty_unsat a ((beq_iff_eq.mp he) ▸ hc)
      next => exact replay_sound o a rest (add o s i c) (add_valid o s i c a hs hc) h
    next => cases h

def run (o : Oracle σ) (depth : Nat) (seeds : List Clause) (xs : List (Nat × Clause)) : Bool :=
  replay o xs (load o seeds 0 ⟨BTree.mkD defaultClause depth, o.empty⟩)

theorem run_sound (o : Oracle σ) (depth : Nat) (seeds : List Clause) (xs : List (Nat × Clause))
    (hr : run o depth seeds xs = true) (a : Nat → Bool) (h : ∀ c ∈ seeds, Sat a c) : False :=
  replay_sound o a xs _ (load_valid o a seeds 0 _ h (all_default a depth)) hr

end OMA.R45Chronology



namespace OMA.R45Chronology

private def unary : Nat → Nat → Nat → Nat × Nat
  | 0, _, acc => (acc, 0)
  | fuel + 1, value, acc =>
    if Nat.beq (Nat.land value 1) 0 then unary fuel (Nat.shiftRight value 1) (acc+1)
    else (acc, Nat.shiftRight value 1)

private def decodeLits : Nat → Nat → Nat → R45Rup.Clause → R45Rup.Clause
  | 0, _, _, c => c
  | fuel + 1, w, prev, c =>
    if Nat.beq w 0 then c else
    let (q, rest) := unary 49 (Nat.shiftRight w 3) 0
    let lit := prev + q*8 + Nat.land w 7
    let mask := Nat.shiftLeft 1 (Nat.shiftRight (lit-1) 1)
    let c' := if Nat.beq (Nat.land lit 1) 1 then (Nat.lor c.1 mask, c.2)
              else (c.1, Nat.lor c.2 mask)
    decodeLits fuel rest lit c'

def decode (w : Nat) : Nat × R45Rup.Clause :=
  (Nat.land w 4095, decodeLits 64 (Nat.shiftRight w 12) 0 (0,0))

end OMA.R45Chronology



namespace OMA.R45Chronology

def seedStore : List R45Rup.Clause → Nat → Store → Store
  | [], _, t => t
  | c :: cs, i, t => seedStore cs (i+1) (t.set i c)

theorem seedValid (a : Nat → Bool) :
    ∀ (cs : List R45Rup.Clause) (i : Nat) (t : Store),
    (∀ c ∈ cs, R45Rup.Sat a c) → Valid a t → Valid a (seedStore cs i t)
  | [], _, _, _, h => h
  | c :: cs, i, t, hc, ht => seedValid a cs (i+1) _
      (fun d hd => hc d (List.mem_cons_of_mem c hd)) (put_valid t ht i c (hc c List.mem_cons_self))

def initialStore (depth : Nat) (seeds : List R45Rup.Clause) : Store :=
  seedStore seeds 0 (R45.BTree.mkD defaultClause depth)

theorem initialStoreValid (a : Nat → Bool) (depth : Nat) (cs : List R45Rup.Clause)
    (h : ∀ c ∈ cs, R45Rup.Sat a c) : Valid a (initialStore depth cs) :=
  seedValid a cs 0 _ h (all_default a depth)

def fromIndex (o : Oracle σ) (depth : Nat) (ix : σ) (cs : List R45Rup.Clause)
    (xs : List (Nat × R45Rup.Clause)) : Bool :=
  replay o xs ⟨initialStore depth cs,ix⟩

theorem fromIndex_sound (o : Oracle σ) (depth : Nat) (ix : σ) (cs : List R45Rup.Clause)
    (xs : List (Nat × R45Rup.Clause)) (h : fromIndex o depth ix cs xs = true)
    (a : Nat → Bool) (hs : ∀ c ∈ cs, R45Rup.Sat a c) : False :=
  replay_sound o a xs _ (initialStoreValid a depth cs hs) h

private def bitmap : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    if Nat.beq w 0 then acc else
    bitmap fuel (Nat.shiftRight w 12) (Nat.lor acc (Nat.shiftLeft 1 ((Nat.land w 4095)-1)))

def seedBits (w : Nat) : Nat := bitmap 256 w 0

end OMA.R45Chronology


namespace OMA.R45Chronology

def advance (o : Oracle σ) : List Nat → State σ → State σ
  | [], s => s
  | w :: ws, s =>
    let (i,c) := decode w
    advance o ws (add o s i c)

def checkPacket (o : Oracle σ) : List Nat → State σ → Bool
  | [], _ => true
  | w :: ws, s =>
    let (i,c) := decode w
    if o.test s.store.get s.index c then checkPacket o ws (add o s i c) else false

theorem packet_valid (o : Oracle σ) (a : Nat → Bool) :
    ∀ ws (s : State σ), Valid a s.store → checkPacket o ws s = true →
      Valid a (advance o ws s).store
  | [], _, hs, _ => hs
  | w :: ws, s, hs, h => by
    simp only [checkPacket] at h
    split at h
    next hc =>
      exact packet_valid o a ws _ (add_valid o _ _ _ a hs
        (o.sound s.store.get s.index (decode w).2 a (get_valid s.store hs) hc)) h
    next => cases h

theorem finalPacket (o : Oracle σ) (a : Nat → Bool) (s : State σ) (ws : List Nat)
    (hs : Valid a s.store) (h : replay o (ws.map decode) s = true) : False :=
  replay_sound o a _ s hs h

end OMA.R45Chronology

namespace RamseyCubeCopy

open OMA.R45Chronology

private def oracle : Oracle OMA.R45Rup.Indexed.Data where
  empty := OMA.R45Rup.Indexed.Data.empty 8 12
  put := OMA.R45Rup.Indexed.Data.put
  test := OMA.R45Rup.Indexed.test
  sound := OMA.R45Rup.Indexed.test_sound


private abbrev Snap := State OMA.R45Rup.Indexed.Data

private def start : Snap := load oracle (baseF ++ cube1) 0 ⟨OMA.R45.BTree.mkD defaultClause 12,oracle.empty⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state0 : {s : Snap // s = start} := by
  reduce
  exact ⟨_, rfl⟩

private def packet0 : List Nat := [
0xaea95a1000005000, 0x10941d400006000, 0x2001ad00000002, 0x4aa0f7d80002004, 0x2480000018009006, 0x4aa0fb78002009, 0x9541e4800200a, 0xc001,
0x2138040900a, 0x14f80040900b, 0x205ea100500c, 0x3ba1d990aacc82640900d, 0x124000004a42900e, 0x2480068520cfbb8415e40900f, 0x1140759007010, 0x1b2f552b2d50a81caa4011,
0x2ee4eeb6400ca6012, 0x10bab215992aacaa841d239011, 0x6d494949594803012, 0x3e4a4a4aca41ca6012, 0x438642a2aacc841ca6012, 0x14bbcb75e642e40900f, 0x14bbcb77e42e40900d, 0x24800000042900f,
0x52495742f5615011, 0x809012, 0x297796efc80c0900d, 0x94b249013, 0x100002ea86593249014, 0x10a4068fe4209015, 0x52ef2d5c80c0900d, 0x490000b3cf43c29015,
0x11dfda180c09016, 0x137da180c09017, 0xdf800409019, 0x100006956765410d2064901b, 0x5fed66d5a1801901b, 0x66d5a180c0901b, 0x6d5a180c0901b, 0x10d6da180c09020,
0x87ed0c35c0900d, 0xbdc03a15021, 0x2028006a405721eb249011, 0x9b932007ee59022, 0x94afff004025, 0x17e8049027, 0x10fda180c09015, 0x14c94568049020,
0x94aff68049028, 0x7da180c09017, 0x149416d70940901b, 0x149406842b24901b, 0x1d286059020, 0x2bf1e34f249028, 0x4eb5b9542fc09029, 0x40000003735c8c3f24902a,
0x1f1e34f249028, 0x4a28af3e4902a, 0x87e3c0724902f, 0x3e3c0724901b, 0xa77c00e59028, 0x4fc780c09030, 0x9d9de1480a4d0e1, 0xe8cfa1480a14d0e8,
0x7c780c09017, 0x641800901b, 0x3ef28009030, 0x21f800409118, 0xf800409028, 0x20c2f180409119, 0x4118000911a, 0x41808040911b,
0x808040911c, 0x7eecf424e2911d, 0x5495a55fc343911d, 0x54b6b51d5439120, 0x4000024956c905439120, 0x75f5229121, 0xa81f6b859c0911d, 0x237b4a1b3ba29120,
0x8f47ed700409124, 0xbc7ed700409124, 0x2f1ffbdf81c09125, 0x4ad6c81ae59126, 0xc8e5465950802e5912a, 0x5a63ff2d81c09120, 0x5e3ff2d81c09120, 0xbc7fe500409120,
0x7415067c68f409125, 0x745067d448f409125, 0x178fc300409124, 0x178d63500409125, 0x248556c2164912d, 0x5e3354950b24912f, 0x5e3354d0b24912f, 0xbc66a80324912d,
0x1334064d12f, 0x1778c002e59131, 0x15a8cd500409132, 0x178cd500409125, 0x95ed065112d, 0xbc6d2802e59120, 0x178c0802e59017, 0x1025708a07249120,
0x1021d002b249015, 0x32ead9501a2912a, 0xaa490c16a29131, 0x2f18100409017, 0x2040803a29124, 0x408100409017, 0x205a005409015, 0xed80069022,
0xef8d5a01409125, 0xef9da01409125, 0x1d15a01409125, 0x20004ac94d3cc9af77ba2912a, 0x102d048740912a, 0x8edc07aa09131, 0x102d04b40912a, 0x4000048c215faa09131,
0x205a01409131, 0x1022437409132, 0x2040507409133, 0x204017409132, 0x1f5d9dc3c79133, 0x84a61bee59136, 0x40800409029, 0x2ff4ec94c0fa49120,
0x29f4acc94c37c0902a, 0x29f6bdce417c0902a, 0x20f80069120, 0x94035409133, 0x86542dbfa29136, 0x10be437c09011, 0x13e437c0902a, 0x80a00002d86407249014,
0x12a8540ec2b249136, 0x21c37c09014, 0xfc8429017, 0x100002c2ee0bf24902a, 0x4000fb53cee0bf24902a, 0x23837c09136, 0x400fc0902a, 0x2950170a80213d,
0x12aae852b80c09140, 0x13a8140914b, 0x9557425c1f409140, 0x259002a940914c, 0xa86420a843dcfd4114e, 0x406940914c, 0x150c84185cc3d4114e, 0x403ac09140,
0xa4a079cef40914e, 0x800409150, 0x4d002535b2cccad151, 0x4d00535752cccad152, 0x980000002000153, 0xacf80609154, 0x8000683576534aa09155, 0x4d41e597158,
0x8d0000d34014fcc629151, 0x11a0001a680284c629159, 0x93e1652af15a, 0x4dd1567c287915b, 0x800059ba2ac2879163, 0x98000001801169, 0x20b8cebaaed1caacad16f, 0x11d7cebaaed1caaaaad16f,
0x9ba07a879163, 0x13740187915b, 0x9ba3c6839151, 0x13747801916f, 0x26e80009159, 0x44808009171, 0x4aa60f90ad175, 0x54212b762aaad178,
0x1d52983fb31caaaaad185, 0x5c3b800000a8901b31caaaaad185, 0x170000067cc967b6632af187, 0xb80001ae7cc97f6630aaad187, 0x3a6f2af188, 0xabc97fa32aad189, 0x170efee0000c58d01b31caaaaad187, 0xb85b800003764bfb2aaaaaaad18c,
0x5c2dc000f951862e4bfb31caaaaad18c, 0xb85b8001f2a30c583fb31caaaaad18f, 0x4680004a8d17659cc62918f, 0xca190, 0x22a190, 0x4a0190, 0x520190, 0x3a4190,
0x424190, 0x642190, 0x2680000a190, 0x42000020190, 0x32000024190, 0x2a000342190, 0x32000244190, 0x3a000146190,
0x26800000a190, 0x420000020190, 0x2a0000342190, 0x320000244190, 0x3a0000146190, 0x268000000a190, 0x4200000020190, 0x3200000024190,
0x2a00000342190, 0x3200000244190, 0x3a00000146190, 0x5544ad190, 0xb5416d190, 0x1254a4d190, 0x5642af190, 0x126424f190,
0x674d91190, 0x12e8251190, 0x1095a15190, 0x1494a95190, 0x1505aa3190, 0x1d143a5190, 0x2a68541190, 0x55404ad190]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked0 : checkPacket oracle packet0 state0.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state1 : {s : Snap // s = advance oracle packet0 state0.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet1 : List Nat := [
0xb54016d190, 0x12540a4d190, 0x56402af190, 0x1264024f190, 0x6740d91190, 0x12e80251190, 0x10941a15190, 0x14940a95190,
0x15041aa3190, 0x1d1403a5190, 0x2a680541190, 0x554004ad190, 0xb540016d190, 0x125400a4d190, 0x564002af190, 0x12640024f190,
0x67400d91190, 0x12e800251190, 0x109401a15190, 0x149400a95190, 0x150401aa3190, 0x1d14003a5190, 0x2a6800541190, 0x2a3546d190,
0x322644f190, 0x742e851190, 0x4a694d5190, 0x20820823190, 0x8ad15a5190, 0x134a6941190, 0x2a03546d190, 0x3202644f190,
0x7402e851190, 0x4a0694d5190, 0x208020823190, 0x8a0d15a5190, 0x1340a6941190, 0x2a35406d190, 0x3226404f190, 0x742e8051190,
0x4a6940d5190, 0x208208023190, 0x8ad141a5190, 0x134a68141190, 0x808083190, 0x800000009190, 0x22424a029155, 0x22424049185,
0x8a7d28718f, 0x11e9ccbf92943a32aad190, 0x8f4759d5fefb9a09191, 0x11e8eb3abf5b9a09191, 0xd86f6d192, 0x1b780609193, 0x4570009194, 0x1000011ea7f7473eb0609191,
0x8fc1e51195, 0x9a0f6d196, 0x4480009187, 0xa8557ea0518c, 0x42059190, 0xfa957e1619191, 0x3f3e14a619197, 0x148cea5029198,
0x86304aaf3e1619189, 0x800006863052f3e161911a, 0xb8000000d435946b5993189, 0x17a56b2e52a9e19189, 0x3a305f3e161911a, 0x10a4095283a49189, 0x2f05f3e161911a, 0x1680009189,
0x9c11c1609197, 0x12858737eead199, 0x25505f3e069199, 0x2905f3e06919a, 0x17000000f5993cfa8e1aaaed19d, 0xeffaf83e06919e, 0x105f3e06911a, 0x52fb0f6552f19d,
0x80000002fbdb2caa0919e, 0x100000005f7a14aa091a9, 0x8000003add36924a6191ac, 0x17137a1312191b1, 0xb89bd7d12191b2, 0x2000006ef532802191b9, 0x84014691ba, 0x175bcfa0091a9,
0x175bce06919e, 0x2786ce02191ac, 0x2e000f68470d9461b5d590ad1b1, 0x20bceb0191ac, 0x20bce0691b1, 0x25d000591b2, 0x23de0291b2, 0x8c1a94a291b9,
0x4780191b9, 0x800001800091c1, 0x100005800091c4, 0x2aa7e2aaad1c5, 0x800091c8, 0x4ec001d911cb, 0x65c10402fa1cc, 0x2142c29031cd,
0x46aa455486d061ce, 0xa52b4f8011cf, 0x955e4a1d0, 0x12d81292871d1, 0xbe4014945d551d2, 0x1527c561d3, 0x3aae001a1d4, 0x407342f0815a21d5,
0x403b5a0ed6a1d6, 0x40ae815d3d40001d7, 0x2000002c5680811d8, 0x1056a31d9, 0x815d4a40c5061da, 0xec876e0041dd, 0x103e940b2ea1e3, 0x420a2c84c5061e5,
0xb406d04a1e8, 0x499093211e40021ed, 0x2600000058011ee, 0x15286eb021f4, 0x15152a2a4c5061f5, 0x10952a12a4a071f6, 0xb7415a1fd, 0x24a6414cbc106200,
0x2598000a201, 0x10b2aad28001204, 0x815d39f48001207, 0xe003, 0x3a04610f801208, 0x400000c0456801209, 0x208d24f20a, 0x5a12d55280120b,
0x11bc1ea10520c, 0x11e8006a4f20d, 0xca6542c80720e, 0x114759720f, 0x83e09275523210, 0x4004cec80e5907211, 0x10416a3212, 0x102159142b2001214,
0xbf80001a59d01215, 0x8d61eeb606216, 0x176bca501221, 0x32b01281224, 0x219800793229, 0x4a000054ce8c1222a, 0x8b51aa02d42231, 0x1500e597232,
0x20000129000239, 0x810a9a152ca0627e, 0x32aaa14acca97b21144281, 0x100f50aac20004628d, 0x1340000aa50a87298, 0x1000001a40494812c5, 0x3a00001d674d72cc, 0x2a680e0368,
0x4200020369, 0x800001ca0fcdd928136a, 0x25f145cace92136a, 0x212ca82d00136b, 0x228d428136c, 0x17f0692f36d, 0x2286a3540336e, 0x1d900c20436f,
0x495292a501d46370, 0x11a005a81c95081371, 0x100003e94b2ea372, 0x1281a55058afd287373, 0x800a854b5d0457ece87373, 0x8592a01724a84389, 0x1d065138b, 0x139879080138d,
0x228000a8060c87390, 0x640000dd55160393, 0x20007c875955160395, 0x1715b60397, 0x112e12d68139a, 0xf81096b754139c, 0x810e8a1d00da23a4, 0x5544f3a9,
0x16a8233a9, 0x24a9413a9, 0x6542cf3a9, 0x95492f3a9, 0x674d933a9, 0x12774933a9, 0xa949573a9, 0xc945973a9,
0x214a4213a9, 0x14b75233a9, 0x1d277413a9, 0x55404f3a9, 0x16a80233a9, 0x24a81413a9, 0x65402cf3a9, 0x954092f3a9,
0x6740d933a9, 0x127434933a9, 0xa9409573a9, 0xc9405973aa, 0x214824213aa, 0x14b435233aa, 0x1d2437413aa, 0x554004f3aa,
0x16a800233aa, 0x24a801413aa, 0x654002cf3aa, 0x9540092f3aa, 0x67400d933aa, 0x1274034933aa, 0xa94009573aa, 0xc94005973aa,
0x2148024213aa, 0x14b4035233aa, 0x1d24037413aa, 0x546a833aa, 0x2a3546f3aa, 0x742e8533aa, 0x4a694d73aa, 0xa4949213aa]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked1 : checkPacket oracle packet1 state1.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state2 : {s : Snap // s = advance oracle packet1 state1.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet2 : List Nat := [
0xb4568a33ab, 0x10ba17473ab, 0x5406a833ab, 0x2a03546f3ab, 0x7402e8533ab, 0x4a0694d73ab, 0xa40949213ab, 0xb40568a33ab,
0x124124a413ab, 0x546a8033ab, 0x2a35406f3ab, 0x742e80533ab, 0x4a6940d73ab, 0xa49481213ab, 0xb45680a33ab, 0x1252482413ab,
0x8080853ab, 0x10000000293ab, 0x13b3bc2901413ab, 0x1b0de33ab, 0x1341e33ab, 0x135e33ab, 0x3aba2eae9ea3c13c1, 0xeae81099aa78603c3,
0x1758ea4873c5, 0x757499099aa7813c8, 0x5decf9099aa7813cb, 0xbe400dd933cd, 0x45a8d51ea2443cf, 0x1026eab7e559555f9067dce72b553d2, 0x742aa9cd5075973d2, 0x1531aed55d6ca014aee813d4,
0x6d44aa84d35579233d4, 0x5eaa00a543a9d73d8, 0x1001321281d25013db, 0x820000fbe0ce813dc, 0x40008540ea528d463dd, 0x9e00009257d4d03de, 0x1700000ea15c63df, 0xa80000fb6a4e813f9,
0x228001bbb0d52946af73fb, 0x41800d50bbe4c833fd, 0x925078000ea5a0a400, 0x42aa9cd5075973fb, 0x3a50793a9d55400, 0x2a035408b50bbe4c83403, 0x100055fb50aaa845b552d98e3405, 0x10013025431ebc87dd74e463407,
0x1700127d43290b52ce8d4640a, 0xa9a0ffe0000240c, 0x3af03e921baf00241c, 0x655fe073c5abe85e5742a19863fd, 0x21d5542daa4f5973fd, 0x43aaa85b5075973fd, 0x32a6a80cf0085f5aa1986403, 0x4dd400cf75f390f423d0af94d7215405,
0x2ea0067b8ce439508f57555e7ab725405, 0xa9a6050005642a1986407, 0x103e947e8020a40a, 0xbaa920703531ca542eb2b2155b2984a403, 0xa80181addc864e1d5d507597403, 0x4000e1aa9cd507597403, 0x10e006a3b1d4fab54e8525405, 0x520001e8759081407,
0x5cb7ea01328c01a87358140c, 0x170865427c19c6094f5f0b8e341c, 0xba5203066518253952eaf84d9740c, 0x3b7720b0bea3556d57a9846541c, 0x80061aa9cd507597405, 0x425550380254157a98640c, 0x5def2017ea68546a5d55798640c, 0xd9e0707ea6eaa8ebb208641c,
0x21aa9cd507597403, 0xaa9cd507597405, 0x4025cdd7554ab2aaf595d550ae84a40c, 0x1020b2a948000141c, 0x4004ce81e59d0141d, 0x8a0001bb6a4e81422, 0x1020ba05c7283db549ade8142d, 0x13a8d501e4a454,
0x85950b2a00c4455, 0xe9ba9daa956555eb2baaa0d8140c, 0x20aaa8f550179740c, 0x542aaa84d3553d233d4, 0x85f7957576aaa8d3553c6e33d4, 0xc847a01741456, 0x40da1aaa8f5507c6e33d4, 0xaa9cd5507973d4,
0x54001d20f5948345a, 0x5cfd503aa3465, 0x1b06aa2554148d, 0x25aaca92aab2a34c4, 0x114000003f46ab2aeaab2aa14c5, 0xaaca846eaab2aa14c4, 0x23caaaa8532b2a34ca, 0xd8d5509aa34d5,
0x1280e925234fd, 0x56543eaeaab2aa14c4, 0x1396a1354234ca, 0x26103f41535, 0x13f55546b6aab2a356d, 0x248c0acaa85c6aab2a357a, 0x12574afaeaab2aa157a, 0x248000001aaaaaeaab2aa14c4,
0x25aea92aab2a34c5, 0x191cd080156d, 0x80000191c9280157a, 0x21003f41596, 0x400002dce50aa8ab32aa1599, 0x80006a9e0c80759e, 0x40000027294af2eaab2aa14c5, 0x5c70aa85c7b2ae05a7,
0x40002b4f064551aa35a9, 0x32700155055b0, 0x4000034066aaaeb32aa604c5, 0x1b1801fa55a9, 0x3270155055b1, 0x20639aaaaeaab2a35b2, 0x2103f415b3, 0x103a55403aaea5b6,
0x10eaa03d42ac825bc, 0x10a12aa05e40025cb, 0x82aaab542f216404613, 0x10101aa155542ea616, 0xcf8d42a6e3c9555797aaea61f, 0x10b85d905623, 0x2aaa2aaaaea4c4, 0x2724724952736baa34c5,
0x2fb224d76f3aa3627, 0x9a9c2ecb523629, 0x2a70d4d4e4ee94fd542362f, 0x1000001f249a72eaab2aa14c5, 0x271722957566dcaae062f, 0x139fb229d672eabaa3630, 0x4a000003e40a6aaeb32aa604c5, 0x20000e72d436676dd542362f,
0xa4070a532b2a3630, 0x4a4800003c0a6aaeb32aa604c5, 0xbbc03aa3632, 0x20000bf0376bceacbed21634, 0x400000b716d757599936a63a, 0x153c1280163b, 0xb96b725eab4fd42ae063e, 0x96576186640,
0xb97f25eab4fd42ae063e, 0x5601566743baa1641, 0xf9b852c8aa51421642, 0x1000001b259a72eb32aa6063e, 0x16801fa5643, 0x400006b99c9120c9de3644, 0x2aa2aaaaea4c4, 0x3278ae6aeabaaa14c5,
0x16bc5a63e, 0x10ea1f1ae9aaab2a3645, 0x92f2a1b5cb5432b2a3646, 0xb943b4569523647, 0x800000f938dc7b7555997a645, 0x100000384d47270cd76f3aa364f, 0x20000e72d7404d76eabaa3655, 0x10a12aa041e40265a,
0x82aaab542723640265f, 0x1b16b3a053abeaa1dd48a10664, 0xae6c94eaacac803d0a66a, 0x7dba196861545d266e, 0xdaaabcfaa841e402670, 0x6416a2aaaaea4c5, 0x416a2aaaaea4c5, 0x100000248ddae551d6564f,
0x23731c296bbb542b3a3676, 0x11e654a5977042aab2a3676, 0x100000248dc09aaeaab2a3678, 0x400000dc0ae6aeb32aa167c, 0x250000048dcb026aeaab2aa1678, 0xb96ba529beb4aabaa367d, 0x172c2e5eb4aabaa367d, 0x25000002dc166aeb2130ea63a,
0x4000019c0ae6aeb32aa1678, 0x2e5a853708eeaab23a67c, 0x11d4e3241357555997a67c, 0x400001cfea71a42db7555997a67e, 0x1046484174167f, 0x1580f5565643504208dd2680, 0x5e1e555d3dba149d2681, 0x1017b25ca8dd06682,
0x201d29fdd482683, 0x15cdeaacac8003d0a68b, 0xac7aab2b296aaa8403d0a68b, 0x1000025c3271adca6de75caeb6bd0a692, 0x80001a3938b0a94b36f2b2aa1696, 0x1000001b22daa6aea1b950a67c, 0x2fe995f016ae067e, 0x11d67cb77042b32ae0692,
0x2a2aaaaea4c4, 0x8e40ee6f3aa34c5, 0x1000003560d37555997a63a, 0x134b6186678, 0x20000d2c3213ee6eaab2a367c, 0x12800003a940ee6eaab2aa1696, 0xc96484174169b, 0x492800003a40ee6eaab2aa167c,
0x9cefd905696, 0x129400001e0d37599936a62f, 0x1000004a412e6fb2aa6067c, 0x21d5cb77042aab2a3676, 0x25000004a41e6eb32aa6067c, 0x40001ce585c598aeabaa3655, 0xbacd805d285236a0, 0x800002ed8aa1296fcde4efbaa16a6,
0x23400001c2e685b2eaab2aa16a6, 0x100000239a148a6e5b6a6ac, 0x3f649212e856674216b2, 0x2f2000d236b4, 0x400000cce489b0bc9dd236b8, 0x9400001ce09737599936a6a6, 0x40001a585c598aeaab2a3655, 0x4a0000d2ce2cc337599b6a655,
0x9400001ce2c537599936a655, 0x12ce5bbb542b32ae067d, 0x22aaaaea4c4, 0x7e40076fba562f, 0x11bdea105655, 0x2390aa15142167c, 0xfac124ae8167d, 0x56242aaaeeb2b321692]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked2 : checkPacket oracle packet2 state2.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state3 : {s : Snap // s = advance oracle packet2 state2.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet3 : List Nat := [
0x109a92390a7eab276aabaa36a6, 0x10b92390a7eaaaa76aabaa36a6, 0x1585d909216ac, 0x1392390a7eaaaaeeaabaaa16b9, 0x171cc721765b3aa36ba, 0x1256142aaaaeeaaab2aa16b9, 0x9fb8164852a36bb, 0x200000e70306bf2b6f2baaa16bd,
0x9afb805c854aa36bf, 0x200000d2560aaaaaeeaaab2aa16b9, 0x1bf000c216c7, 0x2613f416ce, 0xfd8124ae84216d2, 0xcd9a14c8aa36d7, 0x8e450955552b2aa16dc, 0x40004fccb4df64d06433aa36e2,
0x2ab27df9012a36e8, 0x400039fc8a639155532abab3aaa16ee, 0xb9c2ec835236f0, 0x800070c8e3915552aaabaaabaaa16ee, 0x2f20d236f7, 0x8000748eb155aaaabaaaab2aa16ee, 0x17d91326833ab3aa36fc, 0x800055f91df645906433aa36e2,
0xb9c75f91404aa36fd, 0x40200001560aaaaaeeaaab2aa1692, 0x11c890a84b32606b9, 0xafc8095ae816fe, 0x1392b0a7eaaabaaaab2aa16a6, 0x400001c2e061857e5432baaa16bd, 0x1000007392b0feaaabaaaab2aa16a6, 0x100000692b0feaaabaaaab2aa16a6,
0x40200001560aaaabaab32aa60692, 0x248000001c592816a6, 0x9cbdd7acaaaef2ab3216b9, 0x9697ac2aaaeeaaab2aa16b9, 0x2116f416bd, 0x969796aaaeeaaab2aa16b9, 0x8e4050955552b2aa16e2, 0xb9cbbd1405236ee,
0x57e4bbd1404aa36ff, 0x29796aaaeeaaab2aa1700, 0x272d2f58766542ae0701, 0x13969797b32b32ae0701, 0x969796aabaab32aa606b9, 0x11800bf85b606bf, 0x20100000f78eaaabaab32aa60692, 0xaaaaea692,
0x2000007a2accaa8ab32aa16b9, 0xc9407a17416bf, 0x9cf930dac96542f6aaaea6fc, 0x228cf56d5aaabaaf6aaaea6fc, 0x407a4aaaea5b2, 0x23993566419d5576b9, 0x8400001ab14a3bb759955576b9, 0x94000012b0bb757599955a6b9,
0xbd7e9576fc, 0x800001ab14a59b7d95557700, 0xc93618d495b7599597701, 0x4ae48d630a525d7702, 0x128000025605757599955a6b9, 0x8e44b64dcaa3701, 0xdac07597702, 0x1000001926d2092b6fb2a3703,
0xbe812eb606704, 0x2f605bac9ad4a1597705, 0x4a6eaa856eb267555d599597705, 0x103a854b24952a706, 0x9dc91bcf6f93dff550a708, 0x10000037157d436076b597709, 0xac0b6e5d3550a63a, 0x20000d2c36195b6fb2a36b9,
0x107f62874a159d55770a, 0x150b3610163711, 0x4d5fb30ca59b7d95557712, 0x2352d42801715, 0x42e5a852a95a159771a, 0x400001d205757599555770a, 0x200000e1912db75995557712, 0x8cc1e94a59771b,
0x200000e912db7599555770a, 0x41e4aaaea63a, 0x5205d7590afea70a, 0x8c254a8419d97712, 0x80000125239477599d5a712, 0x1b30cefc70acec8741721, 0x4000012916d757599955a712, 0x4000012916db7599955a634,
0x1907e1aaeb543ba3712, 0x9a470a56747721, 0x494be5752aa1d9597712, 0xa475ddd95d5995557738, 0x191cae5a82aa1d9597739, 0x66c6a64a159773b, 0x239a40f6e5d3550a676, 0x24a40f6e5d3550a676,
0x10124aaaea634, 0x2080000b39c3b2be575995557599, 0x10b9c3aaaa1bf599555759e, 0x800002ce05d7590afea599, 0x40000030bf94ab376159995759e, 0x37fba155a705, 0xb6c92801708, 0x4753fa8ab36b599555770a,
0x74e57a7c07a712, 0x45538759bb7b599955a721, 0x400001670dbb7599955a59e, 0x40000b23a9c371946fa7a721, 0x2ff67e93865d285a73c, 0x2000006a171659b7599955a721, 0x40000b25a85516fba373d, 0xf84b534252373f,
0x200000e171659b7599955a721, 0x12b8e49412a3741, 0xbe81ea3742, 0x11b8e570ff7ba5597744, 0xdac00759776f, 0x40000d1e570f95775995557744, 0x13a8540b24952a774, 0x85c0f6e5d3550a721,
0x27a9212e942b2157774, 0x40001c2e3a9c64946ea1d5a778, 0x213f4177c, 0xa864c7f90fbb21599597780, 0x10000701f90f9b7599955a774, 0x230c16a503778, 0x11b80b28c72a3780, 0x3a003c1784,
0x65d406a645597789, 0x8dcbf90f9b7d9555778a, 0x20000b721b18b21494761555778e, 0x24aaaea599, 0x1f0064ae842159e, 0x158e1aa7421721, 0x2134fd4d0a52a1957774, 0xb42c928178a,
0x11eb0a5555d55995557774, 0x210926fc2bb21555778e, 0x85c0755055752a378f, 0x17580ea487791, 0x10ac85599d0f83d9597792, 0x12800071eb09555d55995557774, 0x405615321599555778e, 0x119e3926fc999555778f,
0xb80f20952a3793, 0x2b14d62c8321d95557794, 0x2500000ab09555d55995557721, 0xec9cea190421774, 0x800000c818e30c843aa178f, 0x200000020839081794, 0x10000060290995d55995557795, 0x9400026c4864c19554ab32aa1797,
0x94a00001690a5555d55995557797, 0x5eec72545597798, 0x40c320dea15995557799, 0x94a500000f09555d55995557721, 0xaaaea692, 0x2b0939d797aaea61f, 0x2b0b9d797aaea61f, 0x8309b94bb2b2723959995721,
0x100000e190b9d7959993a721, 0x1bf00c21795, 0x2178322ae815d5797, 0x100000e9092ba657d95595797, 0x10b9d797aaea61f, 0x56155429d95595721, 0x190d7df595595797, 0x26943a192cecb6423799,
0x57c1fd98fbb2a995d595799, 0x5c03aacc83aa379a, 0x124157d79595595799, 0x12457d7959993a799, 0x5555e7d5420957e45007aa, 0x203d77caaea7aa, 0x81b376549d95977b2, 0x3270015557b9,
0x270231555654975baaea7bf, 0x20000b9d287362e85d9555557c0, 0x2173ae3aaea61f, 0x407ae3aaea61f, 0x54600215799, 0x40000d91c680157a, 0xb8c1e1957bf, 0xbd8e1957c0,
0x400000f9123bb7d955957c1, 0x20750a9615280a7c5, 0x2390e5bb7d99373a7c8, 0x400000f90bbb7d99373a7c9, 0x100005ac4acc07b2a37ca, 0x80000030bbb7d99373a7c9, 0x2b2e002a37cb, 0x2391259b79595595627,
0x200000e1912a19b7d95595721, 0x41a31e4dda59957cc, 0x2a4865ef415d52a9ae07cd, 0x100000db924259b7d99373a7cc, 0x2000007924259b7d99373a7cc, 0x54602157ce, 0x40000c725b5aa12df4607d1, 0x3224777caaea627,
0xb9a50a8554650a4d50a664, 0x4721df6e5b7350a664, 0x100001eb3e1ca9fafa85d3a3795dd566a, 0x1d0108c07a19566e, 0x100001e306938d3aab6f2a193a66a, 0x320f77caaea627, 0x2172ee5c2a945955375664, 0x854cb2c81529aa3670,
0x42e5965a55282b2a3670, 0x290a8a59b7d955375664, 0x1b1259b7d955375721, 0x20f77caaea721, 0x3be004217c8, 0x23912db7d9555557c9, 0x400000b9123bb7d955957c1, 0x20000506928adb7d9555557cc,
0x4a000007912db7d9555557c1, 0x47271f639555557c9, 0x64184672543a1957cc, 0x33a5142303721d9555557d4, 0x10f22643ca8027d9, 0x2e02c943908047da, 0xdb66654399951ab22cea7e1, 0x554b332a1cccaea52b22cea7e4]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked3 : checkPacket oracle packet3 state3.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state4 : {s : Snap // s = advance oracle packet3 state3.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet4 : List Nat := [
0x2768ad016aba74c85a7ef, 0x872874201caaeedfdc9c50a7f4, 0x943a19504a1caaeedfdc8d4150a7f4, 0x32aad9950e5555577566e6e54150a7f4, 0x406d55200f521924527f5, 0x10a12a09401c547f7, 0x641ee3aaea7c1, 0x9dcb50a095d57d4,
0x80000136303b7d9555557ca, 0x1900b977f4, 0x2e5a854946395977f5, 0x41ee3aaea61f, 0x116168000e4527f9, 0x406a8332a0e5424547fb, 0x2017f42e8f256450a7fc, 0x32be39950e556576fee7d54150a7fd,
0x9cd4b5db0cadafd6d5461350a7fe, 0xaac9665776f5657776e6d554150a7fd, 0xaaaa964a1690554147ff, 0xaaac967776f5657776e6d554150a7fd, 0x1708001d55800, 0x20000f555569400e44801, 0xaae98cb2bb619508f6aa3d5350a7fd, 0x9a96bb619508f6aa3d5350a7fd,
0x408646076a7d5350a7fd, 0x10b06dd554ab21993acaaa8675aabf527fe, 0x20270407e800a801, 0x208329064e48004802, 0xab64f6d5b6feaa9938e5552906452803, 0x299054b20a800057c3, 0x8556d46a72f3235595550ceb554550a7fe, 0x556d46a190daeaaa865f6aa2aaea7fe,
0x101616800e452804, 0x116102103e44805, 0x85596aa840c50552807, 0x9e191ea5f66aaea7fe, 0x4b93b57551bcb861555d0cb5554150a809, 0x4599e64320aaa8475d55d0cb5645280b, 0xcd9e191ed9b66aaea7ff, 0x155556a8400e452809,
0x8d5512aa1e40280b, 0x332155d3b990d955532484a31d61580c, 0x19b3c323d0f66aaea7ff, 0xca8c094c8780d, 0x27081d5580e, 0x13c323d0f66aaea7fe, 0x85950b2a00fc17ff, 0x11e5419d950f1c8c5480f,
0x10ea68400e452810, 0x10102ba0545a802811, 0x8000f555095656543d56aed55452812, 0x200093d6dcc75557ea85ddcb6aaf5352813, 0x19b000197821, 0xbe82005dd5851, 0x1914b229401c54861, 0x8155d33a85743d3a67d541550862,
0x40012075cbaa78577576395955863, 0x2751bb2d2945a9410546865, 0x2100214a8b5002865, 0x404323d0f66aaea861, 0x20ed490852a2d5741544a862, 0x87b132aa95096aba0aa6ea866, 0x2b21615867, 0x80f0a545a81546868,
0x10f615429516aba0aa6ea869, 0x80855d590a8553f3a10aa6ea869, 0x1d590a85433f3a10aaa2aea86a, 0x1480614a8b52820086b, 0x44cb5aa6843d2820086c, 0x410410400aa50a8c686d, 0x643aea99d4ff76e55755df576aae51ea86d, 0x875d5370a9feeafcedb8f6aae51ea86d,
0x11a0bad50800186e, 0x203ea9e1d02100086f, 0x2baaf0874084ea50a8c6870, 0x45985ca1dd5bdd08f6aa2aaea28d, 0x23ea81e1d02100086d, 0x74b3983dd55870, 0x891ea7e6b3970e55656de5f6aab1ea86c, 0x8553f3729cbb5e6656de5f6aab1ea86c,
0x11fb3210ea99d4fc39550bbcab98ed54d086b, 0x4323d0f66aaea28d, 0x86460766aaea7fd, 0x1538eaaba50cb8635b9597861, 0xa460766aaea7fd, 0xa461a6aaea5b2, 0x14943b78c217fd, 0xba80d597861,
0x40000d4a50ca85516f9786b, 0x800003864a036395555586c, 0x2a351865f5ca555064aaea86d, 0x2aaa0865ecdca55506a2aaea871, 0x20000eaa48400d46872, 0x1bd90a8bbb21d522cea873, 0xd80d5243d4d0874, 0xcf96f66e50aaaaa8d4aa2aaea871,
0x80865e026aaea871, 0xac82a195243a9554550873, 0x10bafa86565320d54aaa2aea875, 0xa92a195243a9554550876, 0x525eacec86657d52a2aaea875, 0x8641e6aaea875, 0x10161680e452876, 0x41f93203d42ea877,
0x83a41e6aaea878, 0x2131e7741e6aaea879, 0x4263ca41e6aaea879, 0x424ca41e6aaea87a, 0x463ca41e6aaea86d, 0x11aa4a840b50287b, 0x2ab3a630caceec9565655bddb087c, 0x44ca41e6aaea87d,
0x104016a387e, 0x21d75542a52a5541aa645287f, 0x45a4a151ab1416452880, 0xacaaa98ca6ea6e765b2552aa3f550881, 0x80000153c2801882, 0x40001615352ddceca108d52aa0aaea881, 0x267a41e6aaea879, 0x24ba490e6aaea873,
0x27a490e6aaea873, 0x27a41e6aaea881, 0x8d4c058e395595883, 0xa490e6aaea884, 0xa41e6aaea881, 0xac3923955555885, 0x43600421886, 0xac61a3955555887,
0x11ca8059555888, 0x57e54610d507ef2889, 0x101e1481d45488a, 0x41e6aaea5b6, 0x2d280e15889, 0x2a3a9fdbba7ead95555588b, 0x40000d52ce515f6395555588c, 0x262dca72545595588d,
0x8000012ce515f6395555588c, 0x7d2571602a388e, 0x200003631d490a5b6b595588f, 0x4a0000952ce51db6b5955890, 0x20000b31d42e51db6b597891, 0x940001a59ca0763955555890, 0x3e0ca0f95775891, 0x940001a59ca07639559b0892,
0xbc094945d55893, 0x138ebad2801894, 0x26e25ca0763955555895, 0x6cdc00b6b597896, 0x940000e6e49ca0763955555895, 0xa8a07d287897, 0x2ae12a85ca1e945597898, 0x9400012e49ca0763955555898,
0x2aa25ca0763955555899, 0x4aea10c9c32e9499789a, 0x100002ba842ab3fe136b595589b, 0x400016a485ca076399553a89b, 0xaaae92b3fa289bdd589c, 0x875292a506154e389d, 0x1010c92190f200489e, 0x25d04ba08000c689f,
0x203ac8f08aa90008a0, 0x4a6976525287903468a1, 0x2500078afd2a858a2, 0x1bd58baa3f555f71dbbb8555c61958a3, 0x10751aa01d5448a4, 0x405a820b5568048a5, 0xaca4708aaa59fdd2a858a6, 0x272411320b552c8048a7,
0x4a00005dd2a858a8, 0x2778072075552c8048a7, 0x80ac85590f20028a9, 0x2f00e40eaaa59fdd2a858a7, 0x40a8e2923baaea8aa, 0x100002aceeaa8c548ab, 0x40962923baaea88c, 0x1000075d5bd3fb994ef659b9b9595348aa,
0x4a6ade533a50eaaadfdd28c68a1, 0x80001c09ca708e30aa9cea8aa, 0x53200955541c80068ac, 0x4161ad8baabfeaaa51dbbb955c615558ad, 0x43024aaaa0e5b208048ac, 0x4161ad8baaad5552965d4dcb6bd53528ae, 0x40961a3baaea88c, 0x95d4293865d2815a895,
0x961a3baaea890, 0x200003432e49c304b6fa1375895, 0x100001a9724e1974b6fa1375898, 0x200003e7ea0a9c0f639559589a, 0x400000dd5d64538b28d6a38aa, 0x268000a8ae, 0x80000dd5b5514e2ca37d997a8af, 0x2000021f24e503b7d99373a895,
0x1000003d5555504e53a83f59559589a, 0x2f24e503b7d993770a680, 0x7c1a9cbe0ba36a681, 0xb8c01e19568b, 0x1000003d555518d4650b87f595595895, 0x151fb21589a, 0x82ab55542628dd28af, 0x54d0aaeaa80c505528b0,
0x961a6aaea5b2, 0x400005a59ce0363955555680, 0x20000636ca7d0b6f9788f, 0x743950a01d97892, 0x128000185d4b519c06c72a3895, 0x200006bb263aa8c0f6395d58af, 0x40000e63531d549d0b639555558b1, 0x940001a3a9ce03639555558b1,
0x549f2d96c3578b2, 0x200006a532d49d0b6b555558b3, 0x263532d419d0b63955555883, 0x42d4a9209d96c61578b4, 0x9fb6fd490874ae7d55558b5, 0x940001a59ce036399553a883, 0x400005a59cb286b5d5895, 0x400003a1c9c392863d978b5,
0x40000d4e1ca8555506f978b6, 0x108728e109978b7, 0x2000070ba9e1542582882, 0x940001a59ce1630aadea883, 0x10ea140255a8b6, 0xbc600f9555558b8, 0x80000439cfa16c655a8b9, 0x2e100021958ba]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked4 : checkPacket oracle packet4 state4.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state5 : {s : Snap // s = advance oracle packet4 state4.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet5 : List Nat := [
0x1140075978bb, 0x4d0556452deeddbec97f4597a9cea8bc, 0x101d2502d42b257d4d08bd, 0x10aa43dd46a984eaae3baaea8be, 0x20003542752957d4d08bf, 0x7c000065be96858c0, 0x8400db8001b768b528c1, 0x2aa37df63baaea8be,
0x1000f0e867d7775557c5528c2, 0x1505c8e74586432a19f0a567c5528c3, 0x80e9280d2a10028c4, 0xad8343ccaabe6de56667edcd5cdd77d41528c5, 0xcaaaabaeccdfaccb854d5cd5cc6beaf3528c2, 0xa4000721e92c858c3, 0x1d020a3001324828c5, 0x2a37df63baaea8be,
0x5469b63baaea8be, 0x2000fddd7eeca85310, 0x1b1e5471aa9ae8d4ed4ff75556d5415508c1, 0x80001aa84e757b338e5f42abe35953550310, 0x15550aaaa0aebc85f7aea8b1, 0x1904825002b8e4ee93a8c1, 0x203a4a5a84ad0048c2, 0x363caad666d54c339472eaaaa0aaea8c6,
0x401caa521ea006a8c7, 0xa80ab63baaea310, 0xa81363baaea310, 0x81b63baaea8be, 0x40001cd5fc65375425828c6, 0x20000eefa52a93aa12c35558c8, 0x10075243d54908c9, 0x101254a4a80b528ca,
0x150063baaea8cb, 0x100e3baaea883, 0x217a0533aa5d9958cb, 0x10000358eaa3f09b7d95d58cc, 0x200000ea3386fb7959993a8cd, 0x20000d2d46107b79595d58cc, 0x250000696a316db79595d58cc, 0x80000d792badd48ef2b23a8ce,
0x2ea3549d49b3a13a8cf, 0x80000d72a92a31a8adb79d993a8d0, 0x1792a338adb7d99373a8d0, 0xaa495d73ea5a19599958d1, 0x2a9254670564a1d99373a8d1, 0x9400001d46701b7d99373a8cc, 0xbb8a74c8078cd, 0x100001ae02a338fd7959993a8cf,
0x100001a0ea338fd7959993a8cf, 0x200006a72d42a5437d95d58d0, 0x2a1925467155463d955958d1, 0x200006a4a5461715437959993a8d2, 0x200006a02a338fd7959993a8d0, 0x9400001d4670b7d99373a8cc, 0x10000907d93bd01b7d99373a898, 0x400001487908018cf,
0x10000035d93b9501b7d99373a898, 0x22bc94952eacac8b32608d0, 0x2000008cc07528a17a8d1, 0x100e6aaea898, 0x14e80e958cc, 0x169e09412a38d0, 0x21b78c218d1, 0xcb83a094021958d2,
0x3a03c18d3, 0x40000a1737e136399553a8d4, 0x52603ee7254559558d5, 0x100003ac979bf692b6b59558d6, 0x4a05dd2b418d7, 0x8751aa002d448d8, 0xe8138001bb24828d9, 0x2591dc6515f63955553908da,
0x2d1dc6515f63955553908da, 0x80001c0dc625f63955553908d6, 0x2a9016158db, 0x80001d6386fcd1d6a38dc, 0x1d5494296415d9514c333b329d04a8dd, 0x1d54879d40d2c807a8de, 0x6fca15fe415d95308cfce4b2e69d04a8dd, 0x430ae1d4aa6ab32ae6192f9ed9eb8f50a8de,
0x1900004cb8e4ee958df, 0x2591dc653eac945d5350a8e0, 0x2d1dc653eac945d5350a8e0, 0x2d1dc65eac945d5350a8e0, 0x81363baaea310, 0xbcd95296fbf5955958cb, 0x2172a5285b7959993a8cb, 0x563c82502a19595d58d4,
0x964ff32a52742a195955958d6, 0x101995294efb795955958d4, 0x81366aaea8d6, 0xeac14c8078e0, 0x2d000010b94ceccca86399553a8e1, 0x4a0000073299d07a399553a8e1, 0x10066aaea64f, 0x803a94b2d59558e1,
0x158e4a8412a38e2, 0x4bbfe1a63f41a41d9596828e3, 0x3a142ee93a0d20008e4, 0x12eff84a89555934d7741d9596828e3, 0x3aa01a874929072b2008e5, 0x54a25f630aa9cea8e3, 0xb4058e6aaea8e5, 0x4295fac81955958e6,
0x1000763baaea8e5, 0x755253dd5a6ed84256cb8677f452a8e7, 0xeaa4a015374bd96802a8e8, 0x800f461011fd26aaea634, 0x363baaea634, 0x20753774a95955958de, 0x2550a86774a195955958e9, 0x852b123955958ea,
0x366aaea8eb, 0x26aaea599, 0x80002b4faaab25dee854595558ec, 0xafe40bbbaaba19555558ed, 0x128000075293f7aaba19555558ec, 0x2500000ea50f7aaba19555558ec, 0x100005696a5154feaba1955958ed, 0x400001d7280208aa38ee,
0x400001635492818ef, 0xce8f978f0, 0x5e52a8d5065a15558f1, 0x400001942d1575aba1955958f2, 0x200000ca54dbf64aad955958f3, 0x400000bc60f9555558f4, 0x84a000041d4a2a9c6ba19555558ed, 0x1580e4a852a38f3,
0x80000652a4a5255ba38f5, 0x103a5543aae800a8f6, 0x100214aa875028108f7, 0x80800f3993c18f8, 0xbdaa0f144aa8028f9, 0xed8216abb255512ab6a96818fa, 0x83daaf144aa8028fb, 0xb9fae7bcec8dd49d555b55391cac8418fa,
0x3a1742baa94035552b4e448fc, 0x5cfd73de7646ea4eaaabaaa9c8e74e5c18fa, 0x13aca9b5aaa8b5baaea8fd, 0xcd8124ae84218fe, 0x12a9455383baaea8f2, 0xa9455383baaea8ed, 0x96a27552aba1959558fd, 0x54500002972954a1532d9555558ff,
0x2480005a94d18c37eaba199553a900, 0x4500002f2954a286c6ba199553a8ff, 0x80001cee500ea83a19993a901, 0x4500000caa51756c6ba199553a8ff, 0x80000d1407597901, 0x170414aa87902, 0xa94387baaea8ec, 0x2e10021958ff,
0x13f80357903, 0xa4387baaea904, 0x8787baaea905, 0x200001954a33852ba1955555906, 0x12a94906baaea8f2, 0x200001cce492ad955555906, 0x4000013c60f95557907, 0xa4906baaea8ed,
0xc80e4a852a38f2, 0x450000f29a3185aba199553a900, 0x8a00001954a328d2ba199553a8f4, 0x272a921254295d5900, 0x8a00001954a38d2ba199553a906, 0x3a3c1908, 0x8a00001d2328d2ba199553a8f4, 0x7ca032542195d5907,
0x8a00001d4a38d2ba199553a906, 0x14802baaea8ed, 0x1006baaea8f4, 0x361002195906, 0x190b97909, 0x112aa550555a19590a, 0x2d2800e1590b, 0x21b1c29500190c,
0x128c2954a8aba19559590d, 0x1000007527d549090e, 0x40039503ab65574d4d090f, 0x7c000b91659d01910, 0x10e579555999d055d5d56aba6b9755090f, 0x107821d66674157596aaa8352911, 0x400b54c875556a84e44912, 0x102d81d666741575935aaa8352911,
0x816c1f55666741575935aa8752911, 0x200005bcaa7156d6aba95953550907, 0x802baaea907, 0xbaaea90a, 0x107323392a1959559590d, 0x4b0c8ced955d5959559590d, 0x4000011895375aba1955958ee, 0x109215525baba19559590f,
0x100000597b6dd5d595955958ee, 0x80000a2c09fd42b2b2a390d, 0x4679094ad955d5d955956e2, 0x46a3d59556f8395d59590f, 0x2100000b0f6dd5d595955956e2, 0x25eb854aa15d9553758ee, 0x420000161c7d5d5d9553756e2, 0x80000474aaa9ff2abab3aa38ee,
0x4000029bb6d955d595955958ee, 0xaf41e4854aa38f5, 0x23852d6ca854aae08f5, 0x19d1d2390d, 0x100e24236a90f, 0x11ca8d36a002a3911, 0x100000a26c555d5d99373a8ee, 0xaaea6e2,
0x19919c555b7d995551a7cc, 0x8001aaba74aa85a8ee, 0x80010c8553aeeecad8108f5, 0x23555b32a02d42ea913, 0x2e72aeadaa9d4c355b55572daea8f5, 0x64e015d6ab41914, 0x272aeadaa9d4555b55572daea8f5, 0x5d63a80d5955915,
0x10001ab3e4cad810916, 0x273d552a6caaafabb99d56d54d0917, 0x2068265554aa85aeb57d4d0918, 0xca956b2beaabea6a5b55b5557959553507c9, 0x1d3b2555741855bd97918, 0x96b2ab6b2beae5b55b55572abaea7c9, 0xa9c120c878f5, 0x138aa6aca555b2a3919]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked5 : checkPacket oracle packet5 state5.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state6 : {s : Snap // s = advance oracle packet5 state5.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet6 : List Nat := [
0x23e542ca871be591a, 0x3b6a3aaaae76d4dda35577aea91b, 0x12d436b2b36e5b55b55572abaea7c9, 0x5cfd5003aa386a, 0xc9c55377ed55b2a391b, 0x12d436b2b36e5b55b55b2abaea91b, 0x5646b959391c, 0xd9c014aa8791d,
0x11d5540952aad9595591e, 0x43248aab630aabaea7cc, 0x5248aab630aabaea7cc, 0x961729d7eb63955555863, 0x96729d76ab6395555586c, 0x2e10d9f4f67fd557dc6af3615b5fd59b08a6, 0xe84c75b929d76ab630cdea88c, 0x4003a82d65df5546ae958a1,
0x363d555402eba6355939b2adea8a7, 0x4b38aab630aabaea86c, 0x100001debd4670df639555558a7, 0x6c30eaaa0ca867d4d5ddf5556d4d091b, 0x2a2ca867d76575556d4d091f, 0x1b1fbeaaa0ca867d4d5cef5556d54550920, 0x808aab630aabaea8bd, 0x291566557541955d3920,
0x20000d2ce3a942be395955921, 0x13ebca501922, 0x808abe30aabaea920, 0xaaab557555543c85f7aea921, 0xce800f97923, 0x802cba9d57555576d5b36639b5f7aea921, 0x2003d38555656d543336555b5f2daea871, 0x14dce9eab630aabaea6b9,
0x96191f952aad955555871, 0x29b916ab630aabaea6b9, 0x12ec194abe39597921, 0x521aab630aabaea6b9, 0x436497e395595924, 0x3648ebe395595925, 0x15b1c750fa9aa6e554fd32f2a6ea926, 0x1555db50fabaceb65d4c6aad4baea926,
0x207576ac98b2aaad55528dd5ddf66c61555927, 0x55c3ab62aaaaab5554abeeaea6fb36399555927, 0x80d33be2eaa82a900810928, 0x4b16ab630aabaea86c, 0x82001d4074aa87927, 0x80aab630aabaea6b9, 0x80abe30aabaea8b1, 0x4286ab4a1ed048be,
0x363f6a8f2b6ed7575557abaea920, 0xc9fa9efca7572aeaf2575b5f9d930a7fc, 0xbfb6de5d546f2e11caacaeacec956450a803, 0x8007205aec957d4d0803, 0x96baa7db7f7975b55b2abaea7fc, 0x52492b630aabaea7cc, 0x13f9472aa17fc, 0x200000e1729d7eb6399553a890,
0x10000696729cafeb6395555588b, 0x400001ce514aeb630aadea890, 0x400001ce512eb630aadea88b, 0x80000ecb51fc97dd3639555553680, 0x43d6b630aabaea680, 0x200003392ce3a94beb5d5890, 0x812b630aabaea680, 0x4b7b9d4aeac8419d9388b,
0xb4b51aa1a1589b, 0x117aaa152952aa0d5322aea87f, 0xc9b4733a49d4eb261756452880, 0x4ae2bac9a8d54aa1b59d9b2daea87f, 0xa403e30aabaea87f, 0x20000d2ce3a854be395955880, 0x4000346485ce12a86399553a88b, 0x813e30aabaea680,
0xac3463955555388b, 0x2bd0bee725455955890, 0x5a3195ca0763955555895, 0x11e102103d468a7, 0x6fca15c3aeca98467e725973dd9504a8b5, 0x2be30aabaea88b, 0x5634be3955555885, 0x2386fd219292a3890,
0x15aa455578bd, 0x1586b55578c8, 0x8baa6aa9b639d53a905, 0x3e30aabaea680, 0x10000017dd14adb7d95557890, 0x7c1252a4a53905, 0x200000e91495f7d955593920, 0x5a07932d5993926,
0x11407597929, 0x2102d652aa1d959792a, 0x40000b0548776755b7d9555792b, 0xb80b285a5392c, 0x563504ca556652392d, 0x159f1d52174a1d959792e, 0x17075d230f4a1d9555792f, 0x9200000e90d5f7d955593920,
0x40001a59c7246fb2a13930, 0x3b2e3a9cb2545597931, 0xb9cb52455993932, 0x1000069671275f7d955593739, 0x1000069670f5f7d955593739, 0x8000127924e39aa7239d5a933, 0x800012f24e39aa7239955a933, 0xb8b29aa13934,
0x8000039271c95f7d99591a935, 0x40000978aa172c95b7d9d91a936, 0x40000978aa72c95b7d9d91a936, 0x8000039271275f7d99591a937, 0x124000041c055f7d99591a936, 0x211b652ab2d597938, 0x12400001c055f7d99591a739, 0x800001ab1495f7d955593700,
0x800001ab0d5f7d955593700, 0x47d032b295599d95993920, 0x124000000b5f7d99591a920, 0x9c65fb1575642a1d95557938, 0x41d229be30adaea936, 0x2000060a914a375b7d955593890, 0x5229be30adaea739, 0x229be30adaea87f,
0x403e30adaea680, 0x8f9132f0caae81c2d01890, 0x20e914675f7d0afea938, 0x20e91495f7d0afea939, 0x41d228cebe30afea938, 0x41d2292be30afea938, 0x5d21c97d95557493a, 0x20a91495f7d9555d193a,
0x7400a571d5565495773db555b5b959f093b, 0x415228cebe39555d30917, 0xfbcaaabaa48dc23f9555591918, 0xa92552574001ea93b, 0x82aaab5420f2164493c, 0x5d4d7c955055743aaacc7365dea93b, 0x4075906a902100093d, 0x21552292be30afea93e,
0x552292be30afea93e, 0x96fba24abe3955559193f, 0x52292be30afea739, 0x1f1ec2903917, 0x93eb2292bee559d193a, 0x2292be30afea87f, 0x41d219497d9955a93e, 0x41d219637d9955a7ca,
0x83a432c630afea7ca, 0x250290ca75f7d9955a92b, 0x12814865afbeccaefa92b, 0x1054865afbeccaefa92b, 0x2502190cb5f5f9555557c9, 0x97f630d2aad95555592f, 0x292fbcb63999593f, 0x32ae773aaebae85ddcd5cd5d556d6c1940,
0xea80e1d24a47d959506941, 0x1001ebb9fc3aeba1d9595482941, 0xebc965e5575d742eee6afabeab615591940, 0x40003aad65df5546ae95942, 0x4f03a9f932aa6a353f0e557575d6ecea6ea943, 0x4f03a98799351a9f872ababb655f555afea943, 0x80b0a545a81644944, 0x23521abe30afea943,
0x521abe30afea7c9, 0x21abe30afea700, 0xb45b8e694aa51709, 0x16808e694aa5178e, 0x2d2ce392befa1ea78e, 0x15f7d0adaea7ca, 0x2f24e1eab6399553a869, 0x400007c8971c995775995557871,
0x4b649c32e94b2155a73c, 0x20e3495f7d0afea73c, 0x9470b4d9778e, 0xb4b50a095d5871, 0x41c692be30afea887, 0x2001d45d0c8f775557c6920, 0x15bf039f59070a65433e14ac9a8292b, 0x56fc3c3ccaabe6de555667edcd66d6d74492f,
0x2b7e07239070a65433e133ada82930, 0xadf802ccaabe6de555667dd5cd66d6d74492f, 0xadf878fd1866de55e4e7edcd5cdd56d645492b, 0x3e0005ca87d905930, 0xcf80eb201765214ac54933, 0x23495f7d0afea73c, 0x200d8fdf5555bb9a867d4d5ceced556d4d091b, 0x42692be30afea8bc,
0x3a131d6c04ebe30aadea91b, 0x32a131d6c18c6be30aadea88c, 0x2b3ae151fc94673a7f5f0afea86c, 0xeb81a518a3, 0x2aa1b5551aabd85577ecc6ab6be09ea8ad, 0x9209257401ea935, 0x469c6be30afea6b9, 0x4692be30afea73c,
0x5239237d95557738, 0x92be30afea738, 0x4b5d714b5f7d955559186c, 0x2501d251887, 0xd96714b5f7d955559186c, 0x138a5afbeccaacfa86c, 0x7c5b80fb2a5188c, 0x1b2ce1d2aa1d959d18ad,
0x810b8a5afbeccaefa744, 0x10b8a5afbeccaefa744, 0x23591afc6558e4559786c, 0x138a5afbeccaefa744, 0x8b72d652aa1d959d188c, 0x4094df05d95978ad, 0x15f7d0afea744, 0x5a585c06b63955555863,
0x172d75c52c6395555588c, 0x4b5d714b5f1ccaacfa88c, 0x961714b5f1ccaacfa863, 0x3270155588c, 0x2264f055455d918d5, 0x10114b5f1ccaacfa863, 0x168aabae78336399553a8d5, 0x11542e782ab6399553a8d5,
0x1242e782ab6399553a8d5, 0x24a82532c6399553a91b, 0x5674953184a6eef597555ae9ea924, 0x80abe30afea869, 0x168ee35bcf36395555b08b1, 0x802be30afea8d5, 0x2a55bcf3630aadea8da, 0x6fca146acea98466aea725973dd9504a8e3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked6 : checkPacket oracle packet6 state6.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state7 : {s : Snap // s = advance oracle packet6 state6.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet7 : List Nat := [
0x2be30afea863, 0x12c3a092ab631eaea7d1, 0x12d74d2556c630ea88b, 0x2586452556c611ea895, 0x25a452556c611ea630, 0xac074854a7ea599, 0x40c5257c611ea664, 0x407257c611ea6dc,
0x876b40236a739, 0x84d257c611ea87a, 0x8d257c611ea73c, 0x1257c611ea87f, 0x1003e5a0b595528e08da, 0x405ba96e803d28de, 0x4755d97a9736309eaea8e7, 0x8000024755d9184b55b7959993a8e8,
0x2390d555e72a5543ba3905, 0x8eabb21aab630faea8e7, 0x8eabaa253219595bb191b, 0x80000247559590cb55b795990fa8e8, 0x4255e81b3aa5191b, 0x11d57643556c611ea8e7, 0x563b8d431eea642138e8, 0x8ee70cb55b795955d391b,
0x2e3025251924, 0x23a8643556c611ea925, 0x12f52903ddd482937, 0x45759555b496ab6f2b2aa1938, 0x22baeaada4b55b7d9936a938, 0x4a000003ca55526f748293f, 0x22baecda4b55b7d9936a938, 0x8000024b5d55d396ab6f2b2a51940,
0x12d7643556c611ea8e7, 0x259deaaacb5f79d55d3938, 0x259fcaaacb5f795955d3938, 0x8000024b0caa9d4b55b79599b2a919, 0x25eacaaa4cb55b7d9936a66a, 0x258643556c611ea66a, 0x25864357c611ea919, 0x4b08157c611ea938,
0x6de7d292393f, 0x23aa9421346f2a11ea940, 0x12d6ec1346f2a11ea945, 0x23aa43556c611ea721, 0x25a43556c611ea630, 0x25a4357c611ea670, 0x4b0157c611ea919, 0x125ca196ab6f2b2aa1925,
0x23b43556c611ea627, 0x40c3556c611ea627, 0x40c357c611ea645, 0x403d7c611ea645, 0xc92ba59737eb2aa1664, 0x17fb242529bf66c6136a670, 0x12574b2e6c6130ea670, 0x1081556c611ea721,
0x108157c611ea87a, 0x4000017eb5971a8cb55b79599b2a8aa, 0x495f38f615b7950dbfa91b, 0x40a802ab630dcea8aa, 0x56d7ae7aa54191b, 0x3a37aa82925ab25925, 0x336f5b1e7732b7eb321925, 0x866deb6b4a57552b25940,
0x11c03555f2355b51a9cb9afbfcbc8c60945, 0x81500556c611ea641, 0x6c924263d0a87421670, 0x200000fb231aceec8654baab6f2b2536b2, 0x101556c611ea641, 0x924a942bb3e30dcea670, 0x640dd551608aa, 0x10157c611ea670,
0x260e80d23925, 0x13654792e6eb2aa18cb, 0x211c86abb7e6eb606ae0704, 0x57c611ea4c4, 0xa8d50dee542166655d4d3eaa6b22cea704, 0x100f6840ebbbaaabe9d47e4, 0x46a15a9d56655d4155557d2ecea704, 0xabe8abaaaa1df37af2a3863,
0x25001d25187f, 0x1d72d5409532d95978d4, 0x5cb5d914955bd75cea704, 0xc80e694d18e9, 0x96bb2292ab7ae1ea946, 0x4749291d2a0002947, 0x171a8286555cc35557952ecea948, 0x75403a5545597949,
0x5cb5d90d55bd75cea704, 0x64b5d90d55b7d959d1948, 0x96bb21aab7ae1ea704, 0x12d7412a19597d2a946, 0x173f4606ab6f3aa3948, 0x158d2ba1d92ab6fa1ea88b, 0xac5cbcf55b7d959794a, 0x8e4b5d9b08355b7d959794b,
0x66e4b52d9547baaa195f56a94c, 0x4721ca96caafd55b795f56a94c, 0x96bb21aab6fa1ea88b, 0x5cb5d90d55bf595955905, 0xe8caaaba0155b5b5959771946, 0xacac8542aa5f55d0e8aad19ea948, 0x209267cad0fdd2a8594b, 0x84eca864dd0b9d9dcea9c81094c,
0x407749dd07a0494d, 0x427654326e85f4ee55556d4573094e, 0x26bb2a1970ebae85ddcd5f556d545730941, 0x8a6bb2a1970aaaa982fa6afaab6ab6b730941, 0x4b5d979eab635cea941, 0xab4ba18c3541946, 0x96bb21aab635cea875, 0x82854c35d35574ca8b595d59146811,
0x107295e72e67d0ad755decd46ab6ab6d70811, 0x100015500a96a1503914, 0x81059f4f80001941, 0x414dfca3d35593e8eadf50a9a15948, 0x806dc8eaa5b0a9eab6b6b2a170811, 0x803cb5d979eab6b6b2a170811, 0x3736176b597905, 0x12d7643556c61ea811,
0xfa9c06559d1875, 0x462cfecef755b7d9d5a8e7, 0x9bf21aab7af2e0a92a, 0x25716a7f2a554559794e, 0x95cdf90d55b7d9d5a8e7, 0xacb3f90d55b7d9d5a94f, 0x83a921f2254d0950, 0xecb9c2ef2aa11a46ab6ab72a70700,
0x42e4f0c234debdbeeeaa8c54950, 0x172c2aa1aab632fea873, 0x172c321aab632fea873, 0x158d27ea70d2aad95955951, 0x12c321aab632fea873, 0x200000950e5aa92a555a36a94f, 0x5cb3f550d55b7d9756a952, 0x87132241c4a953,
0x2300150aca106954, 0x42ea81d53c2004955, 0x1000001b8ea6f261aeab6f2b2e0a956, 0x5cb3f90d55b7d9756a956, 0x23b8d4346f23ea61f, 0xac06acbcba008e8, 0x801d5453acad9d4eaeab6e6eb2a628e8, 0xaf81e082ad3957,
0x12f555491556c61ea8e8, 0x25865412556c61ea7d1, 0x12f55543556c61ea895, 0x2585543556c61ea895, 0x258643556c61ea66a, 0x1d28030aea7d1, 0x4fd701caa631873, 0x4fd70012ea895,
0x4b081556c61ea938, 0xafac8c1701d63a952, 0x1919d755461afb23a958, 0x13b0810c83741959, 0x19257640b6fb23a95a, 0x6e5c95508e0afe295b, 0xaa8495508e0afe295c, 0x2012124086c290395d,
0x40001ba1ece9ca295e, 0x1015292a502ca295f, 0x9a05494e49ab2aab4ca85960, 0x4d0f734e2a9aaaaaab2aaaa85961, 0x2685ab81bdd4d55555df50aaa8a191961, 0x9a0548540b0806962, 0x2b384bbd76c368eb2a68e43ea963, 0x1500eae0c23d753555556cfd42aaa1352bfea961,
0x1580e0c80359000964, 0xa81071a11ebad86aaaab67e555509abfbfea961, 0x54029cb9e1240875c083965, 0xa96070c9649ab323950aaa87966, 0x150010c9649ab323950aaac83966, 0x23755415b0d5555743555b73572fea943, 0x4000056543ca85961, 0x2041ed2b0a82a6acaad9bca965465d2a966,
0x236cd5415b0d555574755b73572fea939, 0x1075d550d55b7772fea704, 0x1906a03541939, 0x202a152542a001943, 0x890954b42d200967, 0x206a155d59553f6543550efbfea968, 0x200d504085ea105969, 0x9320e342be7b0d655756d3213b2cbea963,
0x1075d550d55b7d2fea704, 0x8000780a55b2901e0a960, 0x200f2a07aca806963, 0x870b4947e8020a968, 0x100001af2150954a243b72eb2e0a96a, 0x40000c5b9555b2a150193820a96b, 0x230d276c501500496c, 0x124349db14a6a84e928396d,
0x100f215ebaa1d3aacaeadecca874196d, 0x1b1295d5d07b32ffb5aeaea96e, 0x40052baba1eae8020a968, 0x4380d837bb50a875732b3e9fbdf50ea96e, 0x4386fb48374e1f31d3ad396f, 0x21752dd4ac50006970, 0x201c6b9542a7aaaaaaaca86ab6e7630ea96e, 0x20ebaaa1aab6fa1ea704,
0x20ebb21aab6fa1ea96b, 0x6e5c9528ca0af2a6295b, 0x55e5c9528ca172a6295b, 0x1ff2575540b6fb2e0a96e, 0x2d2575540b6fb2e0a971, 0x15b0ea14145a972, 0x2bb21aab6fa1ea96b, 0x2a2fea8e54be772aab6bfe50971,
0x1274c79d80079195e5a50973, 0x490000dd0a6da2974, 0x49d31e76003999b3595e5a50975, 0x200d5040a96a1503976, 0x21d7643556c61ea975, 0x57643556c61ea975, 0xdf92155500aa3977, 0x37e49faa8056dcaa3978,
0x856c1930b8ff4bb2bbba51979, 0xf927f21aab6fb2e0a978, 0x200000b19c2aaaa990efb2a3979, 0x927f21aab6fb2e0a978, 0x540615979, 0x1bf0c2d0197a, 0x8643556c61ea978, 0xf92ba529b36fb23a97b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked7 : checkPacket oracle packet7 state7.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state8 : {s : Snap // s = advance oracle packet7 state7.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet8 : List Nat := [
0x74559924dc95b7d9d5a97c, 0xee8aa1bd19b92b6fb23a97d, 0xb9670acb412a397e, 0x148aab2aa131c8aab6fb2e0a97f, 0x4071642f0945120a980, 0x12742ee832241d20a981, 0x109fa040ca482982, 0xa495d532c555b7d971fa97f,
0x7749d539b2c8aab6fb23a97c, 0x11e9ba6329b36e5d5a97d, 0xadf802ccaabe6de5574eeae6af2abee6afe3192f, 0x804a495d751c555b7d971fa92f, 0x23786a100597c, 0x7554163d7982, 0x179d654d5c0a6427723a983, 0x11e9ba7724eec845a984,
0x15bf0341590e6ddcd5e4e6d5d5cd5cdd56d6454985, 0x54000bd0cbf5555647d4986, 0x402524aeb962aadbecbbefa920, 0x804a495d72c555b7d971fa92b, 0x7d426a94a3b8d63a92f, 0x3eb233aea99628dca3a664, 0x7d46a98c94c87933, 0x13fd19d54c239abbb23a97f,
0x27fa35ac9ab84caeeceefa983, 0x1000495d72c555b7d971fa664, 0x5740aab6fa1ea664, 0x2f21fc8576fc12a392b, 0x14c8d42a7726724bb23a681, 0x840aab6fa1ea681, 0x2178caa129b36b59792b, 0x8029e355952964555bf59d53a97b,
0x8000e8508f776547d497f, 0x80024aeb962aadfacbbacfa97b, 0xae81556c61ea721, 0x1081556c61ea983, 0xe872a1403a70985, 0x921ed6a3987, 0x4ee5aa812a65b2a3988, 0xd96b7648aab6fb23a989,
0x25a9491556c61ea989, 0xb4b50a928c72a398a, 0x55cb50a928c72a398b, 0x1b29d42b8ebefb2a398a, 0x253a8571d7c72a7098a, 0x4b500556c61ea988, 0x13bfb80146598b, 0x96eabab32557b779919575329d2a98c,
0x1d1d4dc20c8aab6fb2e0a956, 0x3a5a491556c61ea956, 0x4efee7252492e298d, 0x1b28d4dc20c8abefb2e0a98e, 0x25a491556c61ea98e, 0x87393c027a98f, 0x9bb6328ebefb2e0a990, 0x3a5a43556c61ea956,
0x9bb638eab6fa1ea627, 0x25a43556c61ea627, 0x23b94612b4ab2ea630, 0x4b01556c61ea627, 0x2f27ec936c723a94f, 0x43e4a8575bc67a956, 0xb4669741198e, 0x199552fc11d2bd72a990,
0x1792b761aab6fb2e0a991, 0x1692b7649b6fb2a3992, 0xf8750a0ba7a993, 0x168ceaeb632fa53b2a3994, 0x1d5d18fc2fe8bba3995, 0xbde9c03fa101996, 0x2aba4aa84171966c72a62997, 0x12bc3ca000fd2a998,
0x128055250ae9ea06ef2b277fb32a8c1, 0x12805522ae9ea06ef2b277fb32a8c1, 0x41ec0576c255143eef2aaa357fd2a8c1, 0xbc0003551ea503999, 0xa4000e53c2a50399a, 0x10149507d55056c2a50399b, 0x1254b55d9d55056c2a1550199c, 0x1001aaba07ce8399d,
0xd82e9caeceaa9e65f555b7772fea99e, 0x80e9296a12a81ec87d499f, 0x360755599d5507cfd665554673d499f, 0x41b649eaba55143e59019a0, 0xc933212ba94ae9ea01a10a9a1, 0x4483f8d5d755d9d5579f9aaba9faaba8a0a9a1, 0x11e1d395d19aabc265f555b7d2fea99e, 0x29001ea03accaaa83d09a2,
0x11e1d395d19aabc65f555b7d2fea99e, 0x1380523d456805d2a9a3, 0x100038541f9952e8c49a4, 0x202a50d55b7d2fea9a5, 0x2a50d55b7d2fea7c9, 0x8448bf1d9641a9a5, 0x10ebe9d5423fe84bbae09a6, 0x41b60755d2a855b77990609a7,
0xd81d555567556ca135f3f555b94accea881, 0x64cf07f01d755959d55b284d55d4fd55d4550ea9a8, 0x9a054854b080069a9, 0x26e003a78400d5d09aa, 0x3e043b6ba59b284d43eaab6e7630ea881, 0x4b210b9048402194a35d09a8, 0x2390001fca6acca859aa, 0x54a1aab6fa1ea991,
0x2b2f03ac8e2994, 0x495bb24555bf59775a94f, 0x643eb553f03541999, 0x8001d40e14aaf8109a5, 0x20003545f30dbd5a29a6, 0xac1b6696aba55143e59019aa, 0x4396aba5517cff655556da509aa, 0x2a701d40e2a8049ab,
0x15f869f8ab215f55d19aabcc2b6ee118106b9, 0x4f071fab2ae5f535579f9aad955d555520a9ac, 0x810a9a152ca0069ad, 0xb7641e4b595d5574fbaa81ad2ea9ae, 0x21a943556c61ea9af, 0x3211cfaa9f8a16b5419b0, 0xa943556c61ea94f, 0x1d18f408f7d9d5a975,
0x540155b7d2fea7c9, 0x94350a0ba7a8e5, 0x10d541aab6fa1ea9a8, 0x1f2554085b7d9b6a9b1, 0x5541aab6fa1ea5b2, 0xa802ab6fa1ea98e, 0x363d38aa2a542adea8f4, 0x11ec007d559b1,
0xaa83556c61ea8f4, 0x43500556c61ea6b9, 0x1500556c61ea941, 0x5d4ec7fd0a87419ae, 0x2ea607f42a1dd979b2, 0x148326ea60b5b7d95979b2, 0xb80a55455979b3, 0x2a90665c19b6395979b4,
0x1ff064dd4c16b63959559b5, 0x1f064ecc0eab639537f09b5, 0x8701556c61ea9b5, 0xe8d2ee58f7d9d5a9b6, 0x7469025239b7, 0x100001af9751aceec84dd4baab6f2b2536b2, 0x65412ab6fa1ea6b2, 0x40006aaa129e150aaa879b6,
0xa8509012a92552c0a0a9b8, 0xe8ae00033a28049b9, 0x5a301b400036a9ba, 0x641aab6fa1ea5b2, 0x80aab6fa1ea5b2, 0x2001eaaaaa0f0aaaaa85681, 0x1000012aa8b55056b2, 0x802865d746a65189555b5f953755881,
0x3bb6f59593b4c8f52be959bb, 0x17a494800e9d49bc, 0x10a94948001ca069bd, 0x4301556c61ea9bd, 0x101556c61ea641, 0x1d2d746aa854c7a1ea9bd, 0x2b64aa84a68bba629be, 0x21d740abefa1ea9bd,
0x74e4b5241929c849bf, 0xe8550128d6a39c0, 0x200012d00009c1, 0x5740abefa1ea9c2, 0x645a80d5d979c3, 0x101684ad09e1009c4, 0xae8157c61ea87a, 0x4074854ab2ea9c5,
0x1d2d6c0d42a63df2ea985, 0x1f256c0d5463d9d5a9c6, 0x10d00001f255429574ef2b2a629c7, 0x400006ba4a552429d6a39c8, 0x100001af7e4a9216f56ae09c8, 0x21d4492befa1ea9c6, 0x43a802befa1ea985, 0x200000ad0009bd,
0x1b2d4905542a63df2ea9c7, 0x52fe55b7840479c9, 0x4054015f7d2fea9ca, 0xee92b6f09542bef23ea9cb, 0x80a802befa1ea9c2, 0xa802befa1ea9c2, 0x1d2d6413c1ff2ea9c7, 0x4b50057c61ea9c7,
0x204007d559ca, 0x5d603a8d59559cb, 0x3a6ae04a4ad5d979cc, 0x7c95b7876542ad597753a9cd, 0x3ba52fbc3aaaa150419ce, 0x1000005aa1920239cf, 0x80001e8c53f74be395979d0, 0x2a1c01a159d1,
0x150057c61ea9cd, 0x6f4b3123550a98ea39ce, 0x7f42a8d59559d0, 0x336ee72a5422a85c37aa709d2, 0x23d397ed4212a854c36b2a709d2, 0x100001d2cc2d542a6ff2ea9ce, 0x2580abefa1ea9d2, 0x4b0157c61ea919,
0x1f24c2d54a63d953779ce, 0x3e68aafafb2ae09d3, 0x290c2d019d4, 0x3e4b40d9b6a9d5, 0x3e4980e7afb2e0a9ce, 0x3a580e7ab5979d6, 0x1d91d25019d7, 0x4692befa1ea73c,
0x2652ca5019d3, 0x80abefa1ea73c, 0x10157c61ea670, 0x125e56452556dcaa629c2, 0x8c972bcf55b7d95979ce, 0x561a9f6fb2a3701, 0xe92e524555b7d95979d8, 0x1d25ca48aab6fb23a646,
0xaf92e50d55b7d95979ce, 0x94ae50d55b7d953779ce, 0x27802ab6fa1ea646, 0x27802befa1ea988, 0x1d3d4492a9595979c2, 0x125c252aa95959559ce, 0x4f0057c61ea9c7, 0x101c955b7d2fea634]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked8 : checkPacket oracle packet8 state8.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state9 : {s : Snap // s = advance oracle packet8 state8.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet9 : List Nat := [
0x26943b4ab2ea630, 0x100f55b7d2fea634, 0x235d4e292ab6fb23a6dc, 0x409afac816d63a703, 0x1f254e1b36f2a1ea8e7, 0x169aadac816d63a92a, 0x1d254e48b36f2a30ea61f, 0x201eab6fa1ea61f,
0x201ebefa1ea627, 0x1b340a95634, 0x5d740b25455976ba, 0x1b1c29252aa95959556dc, 0x24a806ab6bf2a6506dc, 0x403d7c61ea627, 0x42bbcb499b7d9d34a645, 0x11dc492ab6fb2e0a6dc,
0x11ec2183b7d9d5a700, 0x40155b7d2fea744, 0x4d959904db7d9b6a7c9, 0xf8d6d49ba5efa36a8e7, 0x1b6c800d25193a, 0x802ab6fa1ea6dc, 0x11d4592ab6fb23a645, 0x11d40355b7d9d5a700,
0x10000010fafbe664136d6a3744, 0x200000f505dd56656febbf6f2b2e0a744, 0x11d4e183b7d9756a4c5, 0x3f202994bc636a701, 0x2ab6fa1ea4c5, 0x2befa1ea5b2, 0x2a90252014a7ca0061f, 0x212255646b663d4a94dddf4ed56cb37161f,
0x4a0b2094e404645, 0x5daf2941fa04700, 0x112ab3a52cab4a72ba0473c, 0x2a909120f08faaaab3e9d4744, 0x2d097568c001c547c9, 0x100556c61ea61f, 0x3603ab24eac8e26dc, 0x475f90d55bf597753a6dc,
0x8ebe0555bf597753a6dc, 0x17001d142c22804744, 0x151c17a28e1164b3e95078ad, 0x4ed3c255d955d9973bd0aa8191744, 0x1009c6e9caaa976557665f7655557c3918ad, 0x419774e55542bb2abb32fa77aab7e3b5744, 0x740b385dd558e7, 0x556c61ea4c4,
0x57c61ea5b2, 0x5c00b080e8e59015b2, 0x64000095d91c26dc, 0x4280006eb74ed4744, 0x87eaa42f75bad68eb, 0x74b595914955b7bb97a94a, 0x432a72eedacf84ef55576c20a988, 0x202b252eac8f242d498e,
0x403121d754c8f3efb7abeeea94a9c5, 0x540eaa40e4829d2, 0xe8eab2b2292ab6f763a94a, 0x173e5540801988, 0x654dc2af6bab2a3ce8aa1b5f49c5, 0x117a9559555d0720542d49d8, 0x27ab50caaaf9674eab6f76e0a9d9, 0x4eb094162a829da,
0x32a6e637b5d5951f6455d5b5f49db, 0x29029521355550f8613bb9d954fd09dc, 0x85d83d55557974e746a6e77aab7aa19d09dc, 0x200a957ab205ace85547d49dd, 0xe96b2a3ceab6e7ea9d9, 0x36007cb41e12839db, 0x400b59693a3acaace839dc, 0x2028bd0ba7595d9352d909dd,
0x4055b29501ed909de, 0x567e4ab55555d1acaaaaaa8459df, 0x564e1559f949caab6e7ea9df, 0x2a007c80b955059e0, 0x564b5aaaaaac8d655555542d79e1, 0x2a6b23aaa8d565766d6665dc695909dd, 0x2b25acfc8667cc6ab6e7ea28d, 0x15929f76f76e567555574c719dd,
0x10013207e95e5d49e1, 0x76403b0000e5969e2, 0x4d554bf2aabb7bb7a6faaaae1ff909dd, 0x5554a7593eede98d555c36a709dd, 0x200003ab064ed549e3, 0x2b253ee8772b3aab3a7e3719e4, 0xa40000c2752aea879e5, 0x26b3ee759f06f4aaa726cea9e2,
0x40000543064edd09e4, 0x1d2d6540aab6e7ea9dd, 0xe840000a1d0af8109df, 0x108006287eae8556f4509e2, 0xbb96b2a0f4eab6bb6a709e6, 0xee9c04ca8a39e7, 0x2a71d6749099d54a15979e8, 0x1fd1d6749099d554215979e8,
0xe96b2a0f4eab6bb6a709e6, 0xe96b2a3ceab6bb6a709e6, 0x1fd1a85554b0f98d555d40ea93b, 0x9ee80e4e8a39e7, 0xfe8caaaa755590f98d555d40ea80c, 0x403c97cba35655464a8793b, 0x4a007c807599059e8, 0x2303e4a05ec8069e9,
0x96165400ed909ea, 0x5dd554e1951aca9ced4dcfd4d2b39093b, 0x403c957320ab2af4c879eb, 0x192c2ca801c509ec, 0x46eaaaa8c3a355554da9b9daa9a4509ec, 0x8072c87b3200009ed, 0x20007212b21accac879ee, 0x7564e1951aaaa9cfcc6aa725dea93b,
0x4048b3d55908f47aa730cfa9869ec, 0x56475551aaaa9cfcc6aa725dea7fe, 0x6c00955535a865575d677555de7dd555c593b, 0x100eaa1e544c829ec, 0x320155541c8069ef, 0xd9e00ba6b555550e55555640aaa8109ef, 0x25901c1c950b55d92a849f0, 0x2000fe5469551aaaacd9a866d54d5540ea93b,
0xd9a5034a39ef, 0xac96b3f210f98d56d40ea7fe, 0xb40000a16af81080c, 0x1d395186554272bb673afaaaaeb239f093b, 0x15556a841cacc92aab22aea9f0, 0x202459d9ccf85743cecb564529f1, 0x3a5aca81556c2ea93b, 0xd8f32a68c6aab6f763a709,
0xd8f32a0f4eab6e7ea310, 0x8d470f6b5979e6, 0xd9f2a0f4eab6e7ea310, 0xfad97f55542d92bd7646, 0x80001567765465d49f0, 0xd8eab2a16d46ab6f76a39f1, 0x96b2a3ceab6e7ea932, 0x8b49291e42049d9,
0x10000b2b27ce859f1, 0x840b264070c8049f2, 0x1380a26554e7cab2abe1992daaafa842509f3, 0xd8eab2a0f4eab6bb6a70884, 0x12d6541e9d56c2ea884, 0x3aa6aaaaa89b255c2a397f, 0x12d65479d56c2ea932, 0x2d30d5611a864959f09f3,
0x554172f0000ca29f4, 0x4035ebbd5d52b51aaca8d67765465d49f5, 0x103de5555edea902ab2a3528556d909f6, 0x1d00bb203f43d2879f7, 0x100e6e75c9548155951ace854ea1d909f8, 0x25aca81556c2ea9e1, 0x3e6b8fe3fea9f5, 0x9899d3af8429f6,
0x259f830d7c2ea9f6, 0x135e4d905555c2ea9f8, 0x1d2cde479d56c2ea9f9, 0x1d2cde47232556c2ea9fa, 0xc8ea7f26116ab6e7ea9fb, 0x8ea6f32309caab6e7ea66a, 0xbc6e76b21dcaa5f659fb, 0x3a5ea81556c2ea66a,
0x1b28d4ed5e3157c2ea9f9, 0x11d75479d56c2ea931, 0x12f5479d56c2ea9f6, 0x25ea81556c2ea938, 0xe92eaaa6932af615979e1, 0x1d3e541e9d56c2ea9f3, 0x13e541e9d56c2ea310, 0x5740b25455979f3,
0x1d25e542d9d56c36a709e1, 0x21b01c295019f9, 0x57c7375552eecf37ab6a709fa, 0x102102150aca1069fb, 0xead8e6eaaa5dd9e6c22ea9fa, 0x13e5479d56c2ea310, 0x135e4d25555c2ea646, 0x11cd41f3eeb2ea630,
0x409aada836d63a9c7, 0x3a39abc8130d555c2ea9e1, 0x1ff1cd5e56b066c36a709f8, 0xac771840527ea9fc, 0x15ead250019fd, 0x3a7a39abc850556c2ea9fe, 0x3a1d479d56c2ea9e1, 0xd94aaeaa5c8eaae3fea630,
0x3fe39abaa85066c36a709f3, 0x21d479d56c2ea630, 0x43a81556c2ea646, 0xda86433ab20d66cb6bd7938, 0x42e9cbc92101e0a9f3, 0x1306ab2a6be9d56c2ea938, 0x2b210485770dd875458aab5979f8, 0x210e2c207cc8029fe,
0x260d56541e9d56c2ea938, 0x15001be39ff, 0x19000b97a00, 0x8d509aa102ca2a01, 0x85b2c84ba1e6caa3fd7a02, 0x2b2b2104abda9f7c0d65566d4aab2aeba5d2aa03, 0x270c840aa193e8042752aeaba82a04, 0x941c7282949f321dd06a05,
0x2bb21123b557f29d9fc8b086ce55ded6f4a0a639, 0x219086ca8554058405744a04, 0x2e07e94001e5d4a06, 0x21d65479d56c2ea639, 0x8f461a80ebd5a938, 0x10bc6b2aa529cf37615979f8, 0x1b58e92803a03, 0x565479d56c2ea932,
0x212dc3f9d84d979f8, 0x3e49b83ad6c363aa04, 0x75479d56c2ea983, 0xf940a92a85a07, 0x7c2319d8467494559f0a08, 0x2a118e55656563d1a3a09, 0x22e5479d56c2eaa09, 0xdf8c6772aafa71564f6a70a0a,
0x1bf18ced5554671565c36a70a0a, 0x1f054fd64915555c36a70a08, 0x40d479d56c2ea983, 0x2178e5554a539e6c363a9e1, 0x4086aa5216d69f8, 0x65479d56c2ea310, 0x5479d56c2ea706, 0x85d08ba100da2932]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked9 : checkPacket oracle packet9 state9.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state10 : {s : Snap // s = advance oracle packet9 state9.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet10 : List Nat := [
0x11ead952a8b352d90a08, 0x2a4ecaa8003a09, 0x2020a6ea72fb3ab2aba61baba99d4e436e50a0a, 0x2020a6ea72fb3ab2aba66ba98d54e436e50a08, 0x101b1c843f2f76aaa1eccbbda554d555a50a0a, 0xff93f2f76ab21f0ebbad9554e412eaa0a, 0x20200002d90a0b, 0xff93f2f76ab21f0eead9554e412eaa0a,
0xad942ab3a69f098d56c2eaa0c, 0xaa8495508f22ce2a0d, 0xad942ab3a69798d56c2eaa08, 0x1f2ecd5523d5f991abba8555541df0a0a, 0x101c0cd5523595f9939aba98d554f6b09dd, 0x1d900ed292742c514a2a0a, 0x47a9aaa7d6557d5667ddd4df5555c36e509dd, 0x4000da254e152aaf810a0c,
0x4a702e4d7548f461000a0e, 0x87f9766aa91eafcc8d5dd42aaa72bdf0a0f, 0x52005b40352c87a10, 0x4000da254750aaa8354a11, 0x10ff0a6aae31acafcc9cd5d67554e436e507c1, 0x80bf90edd52fba3555595a9554de6c2a0f, 0x1f0a6aa91e8d55567d4dd64ed54fec2a12, 0x800a56f6d790d55542ebb2b2aa73a5d2aa13,
0x20ab631ccfaaccfbd98d56c12ea7c1, 0x2fe91d9aab8c7abf325f52aaa8b09dd, 0x17f48dd4d55c63955f991dba85554c377f0a0c, 0xbf96ea6aa91ca8d5556675d64dd554de6c22a12, 0x2fe5ba9aab8c72a3555599d7599555379bb796a11, 0xca81556c2ea61f, 0x3eaa328d3eb59f07c1, 0x1037f2328d2b63fea7c1,
0xa9ad94eeab24a766de39dd, 0xe9f8fd5de46f36ec2a3a08, 0xa81556c2eaa08, 0x2020340aa0c, 0xf8337080159f0a11, 0x5ca757c9a5a12, 0x7c581556c2ea895, 0x46aa89550f2004a13,
0x42daaa8a1953b5cdc37fb2a845a14, 0x8955d06f21b3761d5aa14, 0x3fa1742558abad6a15, 0x155d17dcad166c36a3a16, 0x2aba2fb94066c36a3a17, 0x1592d5d4dca15366c365a18, 0x400008753fa149c2a19, 0x400076d675a3bbb5555c2eaa1a,
0xa8481556c2eaa1a, 0x40004ce9e59d01a1b, 0x1000010c9479285a1c, 0x866a902124a1d, 0x26a902124a1d, 0x26a12124a1d, 0x2a12124a1d, 0x2a1a124a1e,
0x21ce124a1f, 0x4100124a20, 0x21a124a1e, 0x29d000a4a21, 0x80ac855900f22a22, 0x214354cf4cac8a134f854dddf6c322a23, 0x401ad91aaf6a83a24, 0x101812c50ad20aa4a23,
0x4004c85a1e9685a25, 0x4e5dcb0eaca803d00a26, 0x21e0ce4a23, 0x402ac96c79a25, 0x4dbe1e0aa4242, 0x190a124a24, 0x130120e64a26, 0x9961e124242,
0x80003595d2855271badce8da2a26, 0x961e124242, 0x421e124a24, 0x2f2304a5009a26, 0x320e124a27, 0x21e124242, 0x2baa6aea9e103426a24, 0x212124a1d,
0x8000013ac75907a22, 0x116124a26, 0x2124a28, 0xfb8b2849a29, 0x10000020806a2a, 0x6efda2f924a2b, 0x4e35434e4a2c, 0x2538687dde4a2d,
0x11aceab839308a4a2e, 0x567542a0accd8a4a2d, 0xacea854215918a4a2e, 0xddf80f924a2b, 0x1bbf010e4a2b, 0x1000132129d2501a2d, 0x3200755005a2e, 0x127749dd01c6a2f,
0x1000019d147a283a30, 0x170416a083a31, 0x92504a9f9432ceeabaa9dbadaeaca6c26a32, 0x4a00065f010e4a32, 0x7c6009ebf55449cb57246a33, 0x2f7858cc354b8f55005a34, 0x200065f010e41f1, 0x25f010e41f1,
0x56ded70e4a2b, 0x3208024a32, 0xad9c570ca4a2b, 0x21f38039a33, 0x7cfe770e4a2b, 0x2100124a34, 0xe9fac350e4a35, 0x11f9dc5069a36,
0xf9cb0e4a2b, 0x11cc03fa2c, 0x1f010e41f1, 0xeac1e4a29, 0x1183635e4a2b, 0x12c50e4a2b, 0x8451fac9b524a25, 0x810e8ad1264a33,
0x5774f5d4d0e4a25, 0x8a7d2807a35, 0x6490e8495550e4a37, 0x10e8554950ea2a37, 0x1b04a82a0829a38, 0x9927d2807a39, 0x10f0e41f1, 0x135e4a25,
0x546aca407484a29, 0x46aca654aa1552f6574322a2b, 0x5a5010b4a1ed004a37, 0x13a82ac964a6a3097d675542a176426a37, 0x52012aa43ca000a38, 0x82ac9554a6a3097d675542a176426a37, 0x5642aabb26a37bf2aceaa428a59a37, 0x1023242924a2b,
0x1023241a4a2b, 0xe94f18e4a37, 0x6d61921e4a38, 0x44d93e1e4a3a, 0x12c8f28064a3b, 0x8eb235545ae8aaa2a3c, 0xbc0a9280c322a3d, 0x8193e1e4a38,
0xea83bbaaffaef206a2a3a, 0x103241a4a2b, 0x4a05dd280c6a38, 0x212eeeeee94f054aa2a3a, 0x11cab3ba03a652a2a3a, 0x1241a4a2b, 0x1b283824a37, 0x101de4a3a,
0x1b0164a37, 0x200a4a2b, 0xa5d4128e4a3b, 0x97c5824a3b, 0x100d4528e4a3e, 0x492a925501ca6a3f, 0x801aa283a74aa872f6, 0x4d0d5025ab5433a1ecaaa87a40,
0x114ae34d6524a41, 0x20b54528e4a42, 0x4f04a165d28022d4, 0x4ae35e524a41, 0x1167635aba51e4a43, 0x5dc2ece8007a44, 0x8bd1ad5d99550d24a45, 0xa52152801ca6a46,
0xa40949643c86a47, 0x5406aca47484a48, 0x102542b3b2a3eca84a49, 0x8f041e4a4a, 0x10e5900e4a4b, 0x95c0e524a41, 0x2935aecebece4a4c, 0x155d042bb6ad55d9dd3ecaaa87a40,
0x159770655576d415d959d3ecaaa8c6a4d, 0x3ee083cae05555f4a42f6, 0x20003cace97745eadc1a42ba, 0x3e00a570fe6f4aa22ba, 0x95c3258242d4, 0x12b84608242ba, 0x12b8418242ba, 0x12b818242d4,
0x2729428242eb, 0x45ece800ea22f6, 0x2ab333bb2a0daa4a40, 0x76674d5f41824a40, 0x102b3332f7a0daa4a41, 0x13bf848242eb, 0x11dc1e4a40, 0x365d51654a3a5aa4a41,
0x1292a550aa82b291f655b22a4c, 0x127749dd001c6a4d, 0x4074946d081aa21f0, 0x92343255516523a5aa4a4c, 0x4c0fc9b8dc782414e, 0x87a8d503c261f0, 0x20000956432a85a1f, 0x800099054e4a87a41,
0x80000b4a7dd2a85a4c, 0x8594ed3824a4e, 0x10a941c0014c84a00a4f, 0x325f06001e5904a50, 0x10b29c18242ba, 0x10b041e4a1f, 0x128482414e, 0x65e42ba,
0x1281242d4, 0x17056a083a26, 0xbc05e4a3a, 0x83de4a3a, 0x4000056804a3b, 0x101a4a3a, 0x641e4a40, 0x117c1e4a4e,
0x3a2ab4137597a824a4f, 0x106d57824a43, 0x20c17824a43, 0x74e30f57164a45, 0x20c78243a9, 0xa55ef584a1d, 0x15356404e4a3e, 0x478243a9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked10 : checkPacket oracle packet10 state10.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state11 : {s : Snap // s = advance oracle packet10 state10.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet11 : List Nat := [
0x8a5903824a1f, 0x157381ece4a3e, 0x81d0852d24a42, 0x1d0843d24a42, 0x2ae703824a3e, 0x107a080e4a42, 0x2ae06824a3e, 0x2a683824a43,
0x4e005c940fd905a45, 0x8c00f50403d287a49, 0x206a81b90043eb824332, 0x83550d0e524a4e, 0x178541d28f087426a4f, 0x10800506aa1a182422d, 0xbdaa0f6aa82a51, 0x4d0a9a1502c26a52,
0x1ff284af8f272d4003a53, 0x151be024a54, 0x800506aa1a182422d, 0x81ba638c5af49f1824a27, 0x106aa1a182422d, 0x801ea085d3caecea85332, 0x106ab0482422d, 0x81d0b94824332,
0x2558002934c, 0x20540608241f1, 0x21ca024982a2332, 0x9801294fa5c2729557ca4a23, 0x20d401e4a27, 0x1002523a5c2729557caa222c, 0xa82e40839a23, 0x964a0210201e5904a33,
0xeac81e2ca3f52a54824a45, 0x2ab048241f1, 0x54018241f1, 0x258482422c, 0x410182422d, 0x4018241f1, 0x101068382422c, 0x1068382422c,
0x8382422c, 0x200282422d, 0x800824242, 0x20038241b8, 0x82414e, 0x12c01e41b8, 0x5200e41b8, 0x89481e41f1,
0x3200f06422c, 0x11200e41b4, 0x13c1241f1, 0x4000e00e422c, 0x40000600e422d, 0x134053819e4242, 0x20013819e4242, 0x40005069642eb,
0x1381a964332, 0x540f28a77ecf83463a9, 0x400073819e43a9, 0xbc00741200e4230, 0x13819e4230, 0x27002422c, 0x200e4033, 0x8124034,
0x24008, 0x10000002a0862033, 0x4000007839034, 0x11212a9d080114e, 0x3e32d4aa596b41c61b4, 0x106a557f954e841d221b8, 0x964166861f1, 0x80000b50a405210522c,
0x80000b50c8408520522d, 0x2142cc12c1230, 0x14abc484242, 0xa8a9f06a2f2ba, 0x86e5428012d4, 0x103e947e80020a2eb, 0x1002d4a2bc1555098202f6, 0x8c0005522bc2903332,
0xbe4dd933a9, 0x1b3a86a4807a1e, 0x2a0342a1f, 0x16bca5001a20, 0x80754e841c4aa21, 0x846a35403a22, 0xa46752c8007a25, 0x152c809182a27,
0x42501c1a28, 0x217f004a29, 0x3a04ed000a2b, 0x17b002751a5a32, 0x2708001d55a33, 0x279eaad918c21ae9a50a34, 0x75d615bd1aecaa84f4aaff0a37, 0x25d04ba080c6a3a,
0x741294ce528ddf0a37, 0x94000256e10d8d4264e890a3c, 0x1280004adc21b1a84ce3050a3c, 0x21adc21b1a8ce3810a3c, 0xa95675865a3d, 0x172c206677645d55a3e, 0x9c93e6e070a3e, 0x100000755242a149a15a40,
0x9c93f2070a3c, 0x3b603a3e, 0x1b24e070a40, 0x124aa0cc803a42, 0x3a000fa01ece87a43, 0x80ac85590f206a45, 0x15b4d7a49, 0x20000fd4b7d72a85a4a,
0x407832a3352d90a4b, 0x23471ca8390fd55a4e, 0x8200eeaa87a50, 0x2bf0fae43a3c31a51, 0xdfa83c2d01a53, 0xadba9642e00e82a54, 0x467b21bac2ebac82a54, 0x1596c840803a55,
0xa8403f3415aa56, 0x159437d802a57, 0x9541e482a58, 0xa8101b929d7a59, 0x2eb705aba9d7a5a, 0x81095a1282c50a5b, 0x4fc1459081a5c, 0x10401d2940e4802a5d,
0x5400615a5e, 0x270801d55a5f, 0xadd400b25a60, 0x130000001004a61, 0x14943ca4aa62, 0x106fe92fa63, 0x2900c21a64, 0x46f68abba9f4c87454a65,
0x102d15657643e0875414a65, 0x10648401c292a66, 0x80ab415686d04a67, 0x40ead2879d56e86a68, 0x80e684da10802a69, 0x1025552aa1d5950cc984b366baba6a6a, 0x9291da842f968a10bfdef416a6b, 0x962d64d66d6d5de10ea9df55654e1a68,
0xafc8be17b36c7612f00d, 0x15f90617b36c7612f00d, 0xf80d50806d6a65, 0x2280357a6a, 0x199033205e40002a6b, 0x15902c500a6c, 0x3a0001a0ced820a6d, 0x2001720e0cec9820a6e,
0x940000d2ce83d2a6f, 0x1002c087a96766c1d2a6f, 0x3e505064ba4fa70, 0x1bb01c2d01a71, 0x1080e195a72, 0x80000f2808081a73, 0xa4a6929281a74, 0xb5d49281a75,
0x8616800c1d2a76, 0x46a8a9514e4804a77, 0x11e806a4fa78, 0x3a1800fa79, 0x80005810810801a7a, 0x840852a9294df084a7b, 0x109c294801a7c, 0x42ca845d08a168c37a7d,
0x3a0000fa1ece87a7e, 0x80592a1724a84a7f, 0x268002a80, 0x3fe000a0a81, 0x2e39075c2f66d8c26a82, 0x230d90657664067fa82, 0xbec032fa83, 0xbdb817b803a84,
0x87c174081a85, 0x1318067386a86, 0x9a0f2c857a87, 0x1b0de5901a88, 0x800000006742afa89, 0x250692fa8a, 0x40007540a43ac83a8b, 0x1000ba07d2960aa8c,
0x5a000e086d5481a8d, 0x1015292a52ca002a8e, 0x1096c0004212804a8f, 0x2900c2d001a90, 0x1486168057a91, 0x1b90aa14c2cc2a92, 0x1d30066195805a93, 0x1d3007a4c801a94,
0x16cedc89d24c2cc0aa95, 0x214dd86fd00ba5a96, 0x7c0dcacf3beeb3267b4c2a92, 0x15b802a95, 0x55664613a8d5d514c0aa97, 0x3e2e40ce956640b4c0aa92, 0x8f4074193de95aa97, 0x214dd80e95405a765a96,
0x3e2c4ce9566434c0aa92, 0x85a1b1de30afa96, 0x216854d01a97, 0x41bccaa4205f24aa98, 0x1d2aaadd8afb90adaa99, 0x8000707fa59fbd4bc611a9a, 0x83f952aaadd8afb90faa99, 0x1000007ca55522a87a9a,
0x8379952aaadd8ab5b4faa99, 0x2d5d391c9d5aa9a, 0x107fadfbd01d55a9b, 0x41bc9d956640ad40aa9b, 0x173b27413042a9c, 0x3e2c49bea6643c2a92, 0x2152c82903a9b, 0x656ca7302a9c,
0x1f3f449542aaab729bac2a9d, 0x130000058001a9e, 0x3e2c4954fd664f040aa9d, 0x46752c807a9f, 0x27e1ca570c8555640855aaa0, 0x200004a8d52ca821c0aaa1, 0x2a3b05aa5497c6aaa2, 0x8001fe0f70aa8555640bc0aaa0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked11 : checkPacket oracle packet11 state11.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state12 : {s : Snap // s = advance oracle packet11 state11.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet12 : List Nat := [
0x17900696805aa1, 0xeb4b6a82c2aa3, 0x7c589348e643c2a92, 0xeb864beea550801a9d, 0x75c2dfb2a843c2a9d, 0x3239700142aa0, 0xaa8ea19d53566400faaa4, 0x9c2db7e81c12aa5,
0x14a955413add956643c0aaa4, 0xc841990ab5e40040aaa6, 0x7c487531a6643c2a9d, 0xaa4e16dbf401d7aa4, 0x10da5556b7bb2e81c2aa4, 0x2952c857bb2ac81c0aaa4, 0xf803348e643c2a9d, 0x98000000d04aa4,
0x4c00000e152c807aa6, 0xf80334ae43c2a9d, 0x4c00001f6ea1500c0aaa7, 0x4c00000f6ea500c0aaa8, 0x854a4a5a92faa9, 0xa40fae155d005aaa, 0x9415080292faab, 0x108542a50b3a92faac,
0xf8030a855fcd0c0aaac, 0x2047d5005aad, 0x3e780a857554a1e30afaae, 0x1b70a854a1290afaaf, 0xf8030a855fc3c0aaac, 0x3e909d70aaeac807aaa, 0x420185766448993ab0, 0xc84f29142baab3a1e3d3ab0,
0x10810a84d28292fab1, 0x92aaba4aaae97201644ab2, 0x6577d6b2aaaa29b9eb4282a30afab2, 0xf83d950dcdfee6ec3c0aab0, 0x6654b3a6897ab2, 0x7c01d734f943c0aa98, 0x1b70a854a1f24aab0, 0x100000516425b8643aab3,
0x4000b51c1084b2ba5bc3aab4, 0x7c0d734f943c0aab0, 0x2a342ab5, 0x23d42af6aaba686f1aab6, 0x1516425b8643aab7, 0x2340542af6aaba1ef1aab6, 0xf80334f943c0aa9e, 0xf80334f943c2ab0,
0x1f006690c3c2a9d, 0x54206ff62aafab0, 0x8a75080292fab7, 0x15a6542a0d4eaafab8, 0x1d021aaaabaa2e8c11eaafab9, 0x3a0416555575420611eaafab9, 0x525786ca90afaba, 0x32aaa150bcaeb1eaafabb,
0x6654a027a51ecfabc, 0xe80859548aa905abd, 0x1d00b2aaabaa179411eaafabc, 0x10332abaa149414eaafabd, 0x405ab427904a3d3abe, 0x401caaaaea84b7e9f1eaafabd, 0x80395555d5096ce1f1eaafabd, 0xf80395555d50bc7f1eaafaba,
0x1f3c1655557542031eaafab9, 0x1d02b072baaa0d4eaafaba, 0xf9e0b32abaa7e031eaafab9, 0x3e0d2485565542f0a32fab9, 0x3e7a8085565542f0a32faba, 0x42e5754a1a92fabc, 0x3e782ccaacaa840632faba, 0xe85397aa900c2abd,
0x169fa2803abe, 0x742cb95550a840632fabf, 0x2b780142ac0, 0x3e00e655754fc0724aaba, 0x3e0c065555754fc0726abb, 0x5602080c2abf, 0x54c3a549592841722ac1, 0x2041bdcaaaaea840c32353ab8,
0x3e00e5555754fc0726ab8, 0x321d1402afabb, 0x46265565542035aaafac1, 0x3e008e655754fc0726ab9, 0x3e00cd20042191, 0x7c01ccabdbf98042a9d, 0x3e00d5655754fc0726ab8, 0xe9803555354245ab9,
0x3e00d56542a7ea1f26aae, 0x7c01ccabdbf80c2aa7, 0xbeb83c2aae, 0x7c180cca8555743c0aab8, 0x7c180aaca8555743c2aba, 0x11f8042ac1, 0xf83019957b280c2aa7, 0x1f0602157b280c2aa7,
0xf83017b57b01c2aaa, 0xf830155950aa843c2ab4, 0x8002f8030a855fc3c31178, 0x20000055081bc909aac, 0xf830155950a943c31178, 0x1f0602157b01c2178, 0x4000b50384b2ba5bc3aaa7, 0x4c000000d02aaa,
0x1d30602131c840f2aac, 0x576c6ba6abc31ab0, 0x8408532246bd7ab3, 0x1f06021bb01c2178, 0x3299d367457aa7, 0x200003503aaca557407c31ab4, 0x1f06021b183c31ab4, 0x1f06021b183c2ab6,
0x3e00d6100412aba, 0x7c180aacafb98c3c0aac2, 0x7c180aacafb98c3c31ac2, 0x3e0c04360042178, 0x2046e11ccaaafb84c032b173e, 0x2046e15aaaaafb84c032b173e, 0x2046e5aaaaafb84c032b173e, 0x3e00c3610804273e,
0x1f0106aa098c3c2a9d, 0x2693eaa532d6801ab6, 0x1486a931caa9bae9b943c2ab6, 0x14a57c0aa9baec943c2ab6, 0xf810355375298c3c2a9d, 0x3e00c361004273e, 0x24842449a9d, 0x2905aed8d46bc31ab0,
0xcb416b37f3a69acb0ab6, 0x4000e801dfc8c7070aba, 0x295281abbdfa83c31ab0, 0x4000950385322cbd7ab6, 0x419d3b04dd7aba, 0x15c9765abd, 0x495f595f65ac2, 0x149c25455d3b3cb925ac3,
0x29483a82aba762bc12ac3, 0x1257646701ac4, 0x1f0061bf00c2ab0, 0x81aeb56540bc12ac3, 0x98000050002ac5, 0x3e00c36004273e, 0x3e00d60042ab9, 0x2000124943c19ac3,
0x80000e9402c2eaac6, 0x1d280e282ac7, 0x4c0b412ac8, 0x49701593c3721ac9, 0x40001425abdeba3c2aca, 0x25702e8412934, 0x219d004acb, 0x5435d6acca9fabd932acc,
0x5d618e55eaa571d43acd, 0xf8faad2801ace, 0x13e9400b2eaacf, 0x14bd9d4ece4faa3ee84212ad0, 0x36d537753a841e84212ad0, 0x36d537b3a841e84212ad1, 0x8955965e8412acc, 0x8c7519d42e6e8412acd,
0x15be5450801ad0, 0x89519d42e6e8412acd, 0x112ab02e8412acc, 0x15f58f55a54a86bd91aacd, 0x46ab02e8412acd, 0x2ab02e8412ad1, 0x4eb21590ba9fc4ca80aad2, 0x54bffb3a841e8412ad3,
0x1020b2a94801ad4, 0x95aa1954c843c12ad5, 0x4205426ae81810ad6, 0x4a9550cad8d425a97412ad7, 0x9653af83e8412ad7, 0x755a534ba3c2ad8, 0x8afee33a841e8412ad9, 0x9655f83e8412ad9,
0x12cab02e8412ad9, 0x1d50203aa2c2ada, 0x13f800357adb, 0x40002c154190801adc, 0x17b7b91c841e8412add, 0x2759977900fabd34aade, 0x4f3acbcd8ed20c12ac5, 0x1156b02e8412ac5,
0x11eb02e8412ac5, 0x2bb3a106cafc2532ad9, 0x1064753807add, 0x3bba6f2b916a18412acc, 0x3bbbe1732a50c12ad9, 0x159ddf0b995959412ad9, 0x7774dc2391caa18412ad9, 0xca4a1954c840f4212adf,
0x13e9407e820aae0, 0x860a6840da12ae1, 0x95abb3aa354f0a42ae2, 0x4ababa69019e8412ae3, 0x178cf55016100ae4, 0x177b5965e8412ae3, 0x2ef6b02e8412ad9, 0x32e601fa5adf,
0x5dc2b02e84212ae3, 0xcaefbcae47abc237aae5, 0x5c2b02e8412acc, 0x3a0b51a5acd, 0x203d0207a2eaad9, 0x94bee391caa18412ae3, 0x1d770a84723eeaad4237aae5, 0x19dd0a847200842150ad6,
0x1d50807daae6, 0x33ad50faac2a550260bfad5, 0x252caece8560042ae7, 0x2b02e8412934, 0x2b02b412ac5, 0x426a58523aad1, 0x40003cd0f72545db2ad5, 0x74a1f25817ad6,
0x13bd274c12ae3, 0x452db86b04ba9779350ae5, 0x420a2c84cf081ae8, 0x4b6eb00fc212ae5, 0x80000381081081ae9, 0x14eb83c2aea, 0x1fd289509ba42bbe37aaeb, 0x42b00fc12ad5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked12 : checkPacket oracle packet12 state12.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state13 : {s : Snap // s = advance oracle packet12 state12.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet13 : List Nat := [
0x20006ecb47a283ae5, 0x1d00018407a5083aeb, 0x2021027f60042aec, 0x1000159285f505567c52aed, 0x2b010fc12ae3, 0x10eaecc729ba4bbe37aaee, 0x87d3614aa5404c2aef, 0x159e17c12af0,
0x10400001d0a9612af1, 0x2b00fc12af2, 0x7cc1fa53af3, 0x8c03dbad3a5af4, 0x8000186490abf9ebbfdd93af5, 0x806f43f53b2d9f5d91c50af6, 0x1030655d97d50aecb65cdd77dff41505c4, 0x40c1d765f57cfce7e5e5cc1412af7,
0x21fa383092d973bd2a9c12af8, 0x207a3e564ffaf2d9733ef4150af9, 0x13d0060956282afa, 0x9a6c1c58eba01975d3c2afb, 0x26183e9e3aea92d973bd2a9c12af8, 0x4000064a7dd2a85afb, 0x20017640b528e12afc, 0x14e83ef823aea92d973bd2a9c12af8,
0x8006a553e9507afd, 0x83ef823acaa83259973bd2a9c12af8, 0x740d9d0b074e4a87afe, 0x41f7c11d65543e723399732ed7412af8, 0x800faa5fff39f30dae9b98412afe, 0x204de6ffe5cc1412af8, 0x40c1c326b2aab66b672be732e60df4125c4, 0x2283d95b2aaa17d19aecaa9475505af9,
0x64024c8794bdd2a85afe, 0x45070725ea4aa1997375d2a9c2aff, 0x41c597a9d950ccb9dbb954ef3aff, 0x204feffe5cc14125c4, 0x5ce139b0c3d5aaf7, 0x3a0095641e9000af8, 0x54685d503a00c204aff, 0x54b6e032baa56e8173aa502b00,
0x42063950e8656429aa8ceddceddcbe7d5ab00, 0x409fdf9dcc14125c4, 0x238e57c6aaaf2067412afc, 0x202bb249eeda9e094212191, 0x409eef9e4094212afc, 0x8134f9dcc14125c4, 0x29d0142afc, 0x27d32412b00,
0x103bfea375d0eb72b01, 0x81348e42ad0a8c128e1, 0x8406a3543b02, 0x10261918dc1c12b01, 0x4725421ba5b03, 0x80000c098dfd4bfdbfdd91aaf5, 0x2682b04, 0x10565b04,
0x1d071b04, 0x26802b05, 0x11f8031b05, 0x104165b05, 0x83e0927547b06, 0x74c1afb06, 0x16a83b07, 0x12e851b07,
0xc8990017b07, 0x2020203b07, 0x149290247b07, 0xac805d7b08, 0xaa8495f065b08, 0x14929247b09, 0x129a5345b09, 0x2082083b09,
0x95ed071b09, 0xc9400d7b09, 0x16a8003b09, 0x14b40347b09, 0xb405685b0a, 0xb456805b0a, 0xa8d501a5b0a, 0xa8d51a5b0b,
0x15041a5b0b, 0x1505a5b0b, 0xac8005d7b0b, 0x12c80ad7b0c, 0xc899017b0d, 0x150401a5b0d, 0xa80d51a5b0d, 0x12e80051b0d,
0x1281a5011b0d, 0x20802083b0d, 0x20820803b0d, 0x129a50011b0d, 0xc8099017b0d, 0x148129247b0d, 0x129a50345b0d, 0x231877b0e,
0x1500ed7b0f, 0xdc80ad7b10, 0xc940d7b11, 0xac85d7b11, 0xc94d7b11, 0x12c8ad7b11, 0x12c800ad7b12, 0x1147d7b13,
0x2928014d1b14, 0x14b4347b14, 0x14b747b14, 0x292814d1b15, 0x29294d1b15, 0x252802491b16, 0x1281a5345b17, 0xb45685b18,
0x4ec00d91b18, 0x16a803b18, 0x12e8051b18, 0x129a5011b18, 0x25282491b18, 0x252a491b18, 0x2f20c7b19, 0x2a166c2000b19,
0xaa9cd550f7b1a, 0xcd9a14c8a5b1a, 0xf84b534247b1a, 0xb80f209525b1a, 0x12b8e494125b1b, 0xbe81e5b1b, 0xba80dd7b1c, 0xd8d5509a5b1c,
0x2f2000c7b1c, 0x1280e9247b1c, 0x80000d733922419382b1c, 0x17d0400a95b1c, 0x114007d7b1c, 0x1040165b1c, 0x320037b1c, 0x875292a5061546b1d,
0x40000c6d94fa16c77b1e, 0xbbc03a5b1e, 0x158e4a84125b1f, 0x32037b1f, 0x19d1c7b1f, 0xd9a50345b1f, 0x4fd701cae31b1f, 0x74690247b1f,
0x2501cd1b1f, 0x2e3024d1b1f, 0x25001cd1b1f, 0x11407d7b1f, 0x260e80c7b20, 0x921ed65b20, 0x2a00342b20, 0x3200037b20,
0x1586b957b20, 0xb806948521b21, 0x1026918dc109c128e1, 0x11c950e932dd93af5, 0x1026918dc09c128e1, 0x1026918dc1c128e1, 0x2a762e819dd287af5, 0xe8a6915c1c1292f,
0x1026915c1c128e1, 0x1694007d93b22, 0xd946b1c2c12b23, 0x82b0705765b24, 0x5ded701653b25, 0x1000019c8e354207b26, 0xd8e692c1c12b23, 0x17718f5a51ebd5ab27,
0xa56a3052a63026f3b28, 0x320267545a82b29, 0x847b30c960e992b28, 0x7c6a859549545a82b2a, 0x4394d297b2004b2b, 0x22c945928072004b2c, 0x2b3a7a7375395b97ecb8e74212191, 0x25902c700ac6b23d949412b2c,
0x7c330c9608eb72191, 0x954d05ae370c532b2c, 0x85950b2a00e44b2d, 0xa9a6192c1c12b28, 0x10a9a692c1c12b2c, 0xa9a692c1c12b2e, 0x102692c1c128e1, 0x40000f40a9fa4a5045d93b23,
0x1f3f09290c8ef6bd5ab2e, 0x80007983397bf69b6bd91ab2f, 0x472bfa81253b30, 0xf8153b953f549b6bd91ab30, 0x10f9691f74bfb65b31, 0x2692c1c12b2f, 0x168e7f7eb5945d932b30, 0x4000608d50852aa2cbd7b32,
0x100001392a6b77ebf045d551ab33, 0xf835301653b34, 0x1bdf799cfc1a1f73b35, 0x1240003c3290217242bd93b36, 0x21734d4a00412b33, 0x21734d200412b33, 0x15175de5252e945d932b35, 0x1f002152ac504b37,
0x134aa50a8007b38, 0x1529400a3bfb39, 0x27f27ebf49a570b3a, 0x984ebb495a570b3b, 0x1319495095a570b3c, 0x420cd200412b33, 0x2d1cd3eb5945d932b30, 0x40cd200412b30,
0x292860004325000b33, 0x10000ed3aecce8c12b35, 0x54ef321ee02aaab23865b3210bac8c12b3a, 0x42ea81d503c204b3d, 0xa4a1efe00006b3e, 0x8c67f600412b3a, 0x9fbbe753fce51ab3f, 0x9640b00133b200b40,
0x800395934dd4c22cec974e5b41, 0x118cd200412b3f, 0x8cd200412b42, 0x27ba00412b43, 0x11cd200412b44, 0x4d200412b45, 0x2d2843600412b46, 0x40000d670a9fc9045d7b47]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked13 : checkPacket oracle packet13 state13.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state14 : {s : Snap // s = advance oracle packet13 state13.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet14 : List Nat := [
0x40843600412b48, 0x168e1bd01412b49, 0x4fd5553194217e5b4a, 0x13843600412b44, 0x1267efc13d6f5412b49, 0x2f2cfdf827ad8412b49, 0x421b180bc12a04, 0x210dfa83c12b49,
0x421bf00c12b4b, 0x843600412a04, 0x4757bb1e80c12b44, 0xabddeb83c12b44, 0x40000f40ab940f6bd7b48, 0x15775bf00c12b4a, 0x157bb183c12b44, 0x10aa1b183c12b36,
0x40000461f0da10b6bd91ab4a, 0x2a1b183c12b4c, 0x543600412b4d, 0x656284af242532b4e, 0x495292a501c2b4f, 0x404204360042b50, 0x83c32600412b51, 0x83c3600412b52,
0x1000132d1e84bed6b53, 0x10021bf00c12b4b, 0x199bd01412b54, 0x20043600412b52, 0x2f7600412b51, 0x4360041273e, 0x11212a2842c52b55, 0x6cfa54cac83b56,
0x263e756d6467518d415412b56, 0x45b9540fd0457bbceac2626, 0x405543eb5a7425412626, 0xaa895f9c25412626, 0x533a04e576cebe9319eba8e5412928, 0x36f0f2c8f48004a17, 0x40396774c595d4cb7c9182b52, 0x200035551643accaaa87b56,
0xaa895f83d412626, 0x1793ae55a50b6bd5a928, 0x65540ca80ae9e395b57, 0xc895f83d412626, 0x191c6b035412928, 0x1912b035412b57, 0xd925bd03d8412871, 0xd8dbd03d8412871,
0x17d000ba53b25, 0x225600412871, 0x1000037b35567c3e945d7b47, 0x1d931eb1960cc12b57, 0x8fd775d87a412b58, 0x131eb1960cc12b57, 0x43fe72ae090c365b59, 0x26964153ce83dd93b5a,
0x25524aa48d406b5b, 0x202b1834c12b35, 0x66c6810b6bd5ab57, 0x2b1872412b58, 0x2b183c12b35, 0x5600412b4e, 0xfc8de6f21a3fdd91ab5a, 0xbde8c658ee28412b5a,
0x10e84c658e58412b5c, 0xe84e5546766b6969ab856c7932b5d, 0x201cb3a0f53b2004b5e, 0x40006aaa01ecaaa9612b5f, 0x129432480016282b60, 0x10e8c658ee28412b5a, 0x10e8c658e58412b5d, 0x1d02be0342b61,
0x547586bd7b62, 0x100007d3caecea9c2b63, 0x40fd6a840ca482b64, 0xdcec838384aaa0e56555a280ab65, 0x82caa55423aa641502b66, 0x175316383caaddaac972b2aab217b84212b65, 0xb800f32ea3372d556555466a284212b65, 0x4568ff2a6852a2d755642280a61d,
0x332f1ebc737d84212b65, 0x1d240744eb542073a482b67, 0x42f1ebc737d84212b65, 0x42f1ebc737d8412b68, 0x13f450fd968004b69, 0x15006b6d684c2ea606557555402ab69, 0x101d503aa02c2b6a, 0x5403db5baa61753f0e557555402ab69,
0x8013a01ece960ab6b, 0x9800000585d905b6c, 0x11212a6af081b6d, 0x49dd0a4013e2b6e, 0x8006b52b6d681b6f, 0x200066640b9081b70, 0x52001e80759081b71, 0x200000d4879081b72,
0x3a59493bba5b73, 0xd94dd99001b74, 0x2d7bdecab5404c2b75, 0x45bdecab5404c2b76, 0xc94a1483491b77, 0x23242900c31b78, 0x12a8352b79, 0x864fb002191b7a,
0x202135426801b7b, 0x2b30165b7c, 0x464ee945d7b7d, 0x17b869287b7e, 0x176803c7b7f, 0x1027fe5fd96dca5b80, 0xec8c16a87b81, 0x45ab4a12d7b82,
0x8fc3a2803b83, 0x6fcebf2190eefab84, 0x4a0000f0d4aa96d200b85, 0x406abda6d42ab2f7e6e1548432ed2ab86, 0xa557d5dd4129d74b86, 0x400000b73eea152529d5ab87, 0x14a8d5ec129d74b85, 0x11a6c214abab9555755425b86,
0x8d376e152daad542aa1d7b86, 0x8cd70a94e5eaabaaa1d3d0b88, 0xb7cddef42c85234b86, 0x7cddef42c85234b86, 0x4ddef42c85234b86, 0x19000001808081b89, 0x1597bd0b2ba9d74b86, 0x84cbd9bb3ba9d74b86,
0x4900000018081b8a, 0x5ec36b9525b8b, 0x402f66e975234b89, 0xaa9406b280005b8c, 0x16c80077b8d, 0x15eb85574b91a6b8e, 0x45e941f2a500b8f, 0x157784f1ca8dd6fb90,
0x3ba28654376171995522b91, 0x3679b72a94b3e303b90, 0x77657405c2303b92, 0x6cf36e5494e303b93, 0x400000e3549281b94, 0x4aaf4b807b95, 0x9364a83421b96, 0x1d31854e359559043b957b97,
0x24b8de6f3208557b97, 0x1342ae5165b98, 0x24b9abaae0a357b99, 0x497538d66470e1b9a, 0x4971bcde41a1b97, 0x24a6ca7b6f0e1ac2, 0x4971bcdc2f0e1ac2, 0x74aa2754e41461b0f,
0xac6b2a7608765b9a, 0x92e379b80a1ac2, 0x24da4ae1e957b0f, 0x20003f4a1f20b65b97, 0x3a50f1ab957b9b, 0x74aa150674c34611b9c, 0x74aa15065249a11b9d, 0x92e3798161ac2,
0x2b2a541595590677c61b99, 0x9dae98d2a0acaaafe77c61b99, 0x2b21ed87b9c, 0x929798161b99, 0x8001e4da8aba65cac22b9c, 0x74a7d5a98242a04, 0x10003c9b51574c1ac22b9c, 0x10003c9b51574c3422b9c,
0x151540a73fb9d, 0x424a5e1d5d3c2b9e, 0x10000126d6de13db65b9f, 0xe94006d65ba0, 0x74aa1524d2817ba1, 0xe94aa4eafe9f7c2ba2, 0x936aaefd53724a777ba3, 0x24dadbf54c2422ba2,
0x929798242a04, 0xa8abb273e81b9c, 0x24a5e7e6a5387ba2, 0x1d26fde132d5a57ba3, 0x24fdbcfc0817ba2, 0x24fdbcfc087ba2, 0x4aa152741f860ba3, 0x13936a50ae80460ba4,
0xb8497551575423460ba5, 0x105554ca841c54ba6, 0x80000b94a82aa31aeab56be4fba7, 0x400903e94079a0aba8, 0x10e534a05ec86ba9, 0x216ecea9c96ac854dd00baa, 0x25aca89550bd5646ec86bab, 0x24fdbcfc1e019c,
0x261ff85fd4ff7237f48d46b77ba5, 0x80acd8d4934e2bab, 0x261ff85fd4ff7237f48d4d77ba5, 0x4c0f85fd4ff7237f48d4d77ba5, 0x26840f22bac, 0x2033e4fc9bcfd203ba5, 0x2033e4fc9bcfc07ba5, 0x404e4fc9bcfc07ba5,
0x2e125d55debaba0257bad, 0xe94373194d01bae, 0x2bb3a1c8c2bb6900baf, 0x9c9b57593ea9eff77bad, 0x100049c9b5757ea9eff77bad, 0x400e092402ac822009, 0x4e4fdbcfc07ba5, 0x15d2a8564dfaba04257bad,
0x200073e9407ac822baf, 0xb98c2a6ea043e2bb0, 0x1156fdd3aa6ea043e2bb0, 0x22aa5d27e763d81bb0, 0x2e4fdbcff401bad, 0x100039f4a0b14d77bb0, 0xcbca4a807bb1, 0x24fdbcfc0719c,
0x8001cfa550a93be29a2ba5, 0xa4a55154a9507bad, 0x2738ed6dfa07fea0ba4, 0x20007936b6fd3d15fe2ba5, 0x3a550a8aba60fce5bb0, 0x4000f26d6dfa7a07e2bb2, 0x24fdbcc787ba2, 0x40000518c267716e2bb0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked14 : checkPacket oracle packet14 state14.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state15 : {s : Snap // s = advance oracle packet14 state14.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet15 : List Nat := [
0x4000195d2a856dfa7e19a2bb0, 0x271dadbf53bfabfe2ba4, 0x49fb7980619c, 0x36e4bbdd8c0df2e2ba2, 0x2000792ea76595d07a3f779d6, 0x279577fb099b6108f66c60ba4, 0x24b84d7935565ba5, 0x494bcc6ea809d6,
0x494bcc6e829d6, 0x1f918408525ba4, 0x100006574abaa76595d68d7c3e2bb0, 0x929798d009d6, 0x92979806ba2, 0x3b3675680a5bb0, 0x10921cc7b41bb2, 0xcaad7259f457bb3,
0x9dca0f4e9d5abb4, 0xfbc85deee429285f0bb5, 0x1f790eb641c35abb6, 0x6d74aa15772c80ac2b0f, 0x8e767f52a879f56c50bb4, 0x276ba555bb4c7ac2b0f, 0x2bb3aa595680ac2bb4, 0x20d492aa8003bb5,
0x10921cc787bb2, 0x23bf9dd19f457bb7, 0xa4aa0bf287bb8, 0x92704c7ac2a04, 0xdfcfd8cfa9777bb9, 0x54adbf948cfa9d5abba, 0x92704ce49e0bbb, 0x92704ce487a04,
0x92704c787a04, 0x37efd2a5250610bbb, 0x3a4feb86ea538f0bbb, 0x5dcb23727525bbc, 0x921cc787bbb, 0x6f521a168157bbd, 0x277a90aa9bb8ee30b83d30bbe, 0x13bd4855ddfd6bea70105a7,
0x4ef49136778a10bbe, 0x7c92efc994e0305a7, 0xae921a7183f0bbf, 0x42001a10bc0, 0x492efc994e0305a7, 0x9372129a3010bbf, 0x124a1994e030bbf, 0x2eee486daaa8c7d7bc1,
0x4682eb4bed04bc2, 0x2e12467bf265b5551259d6, 0x277a4aa9b943755518e5bc1, 0x8f096b40d5a0bc3, 0x150b4aad92dd8d64ad6abc4, 0x3277a190aa9bbfc9ed5557ca373dabc5, 0x9233df932faabd63a9d6, 0x9233df932faabd659d6,
0x12467bf265f551259d6, 0x248cf7e4ca351259d6, 0x1f2ae96640370dabc5, 0x248cf7e4ca71255a7, 0x24977e4ca71255a7, 0x4000dd28007229d6, 0x925d3994e015a7, 0x841bc808c7d7bc6,
0x124a1994e015a7, 0x925f299601bbf, 0x2386407a8a1d4bc7, 0x10a12aad2801bc8, 0x42f67401d1a4a2bc9, 0x1000374aa155b5f9d555508f74a2baf, 0xdbcaaa2a5401bca, 0x80e928d2a1002bcb,
0x150ca855572bf261567644bcc, 0x6f5fd56e6bf26357ac9490bcc, 0x9f42a9d28f5050bcd, 0x742ece803d00bce, 0x4928665bd65bca, 0x9250ccb1255a7, 0x20006e95401e6bca, 0x3ad99494f3dabcf,
0x124a198065a7, 0xb425163abd0, 0xb9ce5013dabd1, 0x212c8409f81bd2, 0xdaba4e329a0abd3, 0x55ce6494d3dabd3, 0x12439862a81bd4, 0x19595fb3b0a54139758a2bd5,
0x1241a98663811bd5, 0xedda9655a6f50df811ba3, 0x124398663811bd5, 0x12439866381bd5, 0x10640b0bfbd6, 0x20000079952ce8081bd7, 0x9f67401e9a0abd8, 0x1dbb56aa54c353cb81ba3,
0x1d29bea54feff3bd9, 0x1243986481ba3, 0x25bf9569fb417edfb1e, 0xe952b2e73fd082ab70fbc5, 0x93e498581b1e, 0x124398581ba3, 0x24edaba5eaa700bd3, 0x92e2e98161bd4,
0x12924f98161bd5, 0x125c098161ac2, 0x16848764a0e3d7bd4, 0x15dd2adbacab4d1e861bcb, 0x924f98161bd5, 0x2124398161bb2, 0x124398161ac2, 0xb4c02c17b99,
0x25dbb531ebdeca654d5664575abb2, 0x4552f4c0f5abd9, 0x492f4c0f5abda, 0x1580e0c835900bdb, 0x495292a52401bdc, 0x8003d376aff2a15931ba0baaaafbd9, 0x1d0071bdd, 0x492f4c0f7bd9,
0x925e9806bd3, 0x927c981a08ce, 0x9ee7575b90eaaa8159d7bd9, 0x2d959d53fa9dab36eae1acaa86b1e, 0xf927c9804a009, 0x927c9804a009, 0x927c9806009, 0x12439806009,
0x219d56aa841de55b08ce, 0x92756816128ce, 0x53eeadbf92ab87a9d5aac2, 0x49db4c8081d1ac2, 0x493ab404b77b1e, 0x9275680962a04, 0x495b4a581f1b1e, 0x927569c0a2ba2,
0x2d2ab9d5aa2c6b77baa, 0x17ceabadaa0d552577598, 0x9275681628ce, 0xb403417a04, 0xbcaaffad559492b77598, 0x3b3a95695604ba2, 0xb9aab0d4c0b7ba8, 0x9495b402b77598,
0x10001fa54932eb0765b97, 0x495b402b77598, 0x1000006552eb87a103a5465, 0x2495daf690297465, 0x2495daf61297465, 0x920003f4a904a63c57b97, 0x495b40b77465, 0x92b68162465,
0x92b681e0598, 0x92756806438cb, 0x49f956824390a, 0x9275682438cb, 0xe9541500d6590a, 0x92e1554807b1e, 0x92e1568681b20, 0x92e156807b1e,
0x15ddbb5b1ab9c2c35f0b20, 0x92756807b20, 0x1502316fc2b49, 0x6c7f3ba33e81b97, 0x774ab6177f9d2d9cec155ab97, 0x3a55b0bb5424157b97, 0x3a554987a094ec57ba1, 0x54ddcea39f4323aba8,
0x3a555bb5424157b04, 0x92b6941c2b97, 0x92b68c0664f, 0x92b6807465, 0x124a183415a7, 0x27dd57b5d5255421c177738, 0x82a9c725b65a10a51, 0x3baa15d5d6aa843822738,
0x25243858c1738, 0x1243858c1738, 0x195d9d09dad9f40f4250a37, 0x124e08582a37, 0x17815d55d51aa5aeb42a51, 0x87aeaaea941952d75ad4a51, 0x1d2a9dca8aadd308ec2a51, 0x4ee75deed4ef7c72d950f42ac9,
0x12438582738, 0x10001fa50e46a09bf65a51, 0x1243890c2ac2, 0x124382c2a51, 0x1243807009, 0x494da561e841ac9, 0x10fa93bd5591baf7cdf422fae2, 0x13bd0c99d566e5d7be6faf62fae2,
0x3249cfeb0f420afae2, 0x249cfeb0f420afae2, 0x2a285f6fc2a48ab0b96, 0x4939fd61e8411ac9, 0x1924df6a675e2ae2, 0x4939fc6e8411ac9, 0x956548b1b96, 0x3a553b9e4305a0fab96,
0x97ad52eb45b38c6b97, 0x9c6109294c77165b9e, 0x7766452cfb9f, 0x10bbbee5d5550b9f5a9d71afba1, 0x777dc19f73539842e76f1afb9e, 0x774ad59f7353c82761f1afb9e, 0x3ba52acacdaa8e4dd2aba9b1fba1, 0x5c3570aae8d54726e955ddd6fba8,
0x21a137bcea85740a9e415081ba9, 0x10a12aa074c181baa, 0x229545b555abcddc6aaef65fba9, 0x124f3e1cb57420afba1, 0x24cae932ba001ba8, 0x249e7c3907420afb9e, 0x4939c3907420afb9e, 0x82099d24ca0d556a3972f85c6ba1,
0x82099d24cbebb555aacd5fee4edd22ba1, 0x4939cb07420afb9e, 0xa8a738360e8411ba1, 0xe821993cacdefe74da50ba9, 0x2a084074ef054a5ecc802baa, 0x5e1995415752bcaccf9b99d57547baf, 0x402f6741e824a2bb0, 0x12a742e8c339146a8f63081bb2]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked15 : checkPacket oracle packet15 state15.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state16 : {s : Snap // s = advance oracle packet15 state15.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet16 : List Nat := [
0x219954151cabaaaccf9ba55754ae2baf, 0xa8a73960e8411ba1, 0x16800ca2ba9, 0x4d2b42153804eb0baf, 0x9273960e84116d2, 0x13b954b4f2a773d7411b96, 0x1797baaab2a14bac81542a590, 0x9f2a14001d44b9e,
0x2be35f9db50faf8e767aba1, 0x95401e4abaa, 0x2550131ca5baf, 0x4939c2f57411590, 0x3e49d57d4d5e8411b96, 0x997a6b4ec95273e81ba1, 0x7c93aaf815e8411b96, 0x11c29d058badd4ba1,
0x493aaf815e8411b96, 0x493cf815e8411b96, 0x324bcd9d4e81bb7, 0x125fe39da74fc1bb7, 0x7fe4e5907bbc, 0x3aba2eae9ea05a2bcd, 0x540721f80bd3, 0x1b580e95bd5,
0x5c93cf85e8411bd9, 0x493cf85e8411b96, 0x927385e8411590, 0x200000d0c9c908416d2, 0x13f80f25ac9, 0x200000e264481b96, 0x190064ae8167d, 0x2e4da41cad2b253bb7,
0x574aa1ecce9dbb3bd9, 0x9273921e8413cb, 0x1092b5f7eb552b253bda, 0x100004b90fbd8c7aba0ab7e10abde, 0x400012e43ef7653ed9c63f977b0abdf, 0x800025c87deecae1db38c7fe10abe0, 0x25c87deeca739cfa7f2e12bdf, 0x4939de6e841bda,
0x13e838525bdf, 0x800038404da5f68525be0, 0x40002e574aa1d955f2fb577541be1, 0x2000172ba556cfc97dabbaad3be1, 0x100000ea1a4a5ae81be2, 0x927385e841590, 0x14e9e5be1, 0x10000049dca3a8525be2,
0x100004927065ae841be2, 0x15dbf6aead8d76fe7432b0be3, 0xaefbab52e35d4ce841be3, 0x15d2ab52e7d4aae841be3, 0x2000007368c2d01be4, 0x75276f6042d01be5, 0x800002caed4e5907be6, 0x100004927016ae841bda,
0x2e1485deeda5460be6, 0x172546a06f4fbaad3bb7, 0x21fd9395c19182b25be7, 0x4000124a8d5278d77541be8, 0x4031fbd6f2e2be9, 0x800024951a838d775418cb, 0xbaea9743ab2db9b91460be8, 0x10000492e102751ae841bea,
0x1f316c29003beb, 0x332bb765706ccfbbb60bec, 0xcbfc8c6596de9f75460be6, 0x800024e33a9ab1ae8460be6, 0x200000e1354d01bec, 0x80002493a9ab1ae8460be6, 0x80002493a9ab1ae8418cb, 0x100c21d0725be6,
0x1000049270b1ae8418cb, 0x10000492706ae8418cb, 0x9275092e841bda, 0x400009254e51d6abbaa3f1598, 0x4951a8b7ae841598, 0x32bbeeba155518fdead9d7bb7, 0x6577dd775557a5d1ae8411be2, 0x777dd5b2aa0addcea8d1be7,
0x493a8b7ae8413cb, 0x927504ae8413cb, 0x92706ae841598, 0xb927307e8418cb, 0x4294ae397729432e31bb7, 0x1724e00e8418cb, 0x277a11cda95c7295291bb7, 0x13bd0aed765c07dd1be2,
0x9de8675ed4aeb70e8c325be2, 0x1014852909e102be3, 0x203a4b21a8675a2be7, 0xea77564b2b73508ccee2be9, 0x927506e8413cb, 0xee95409287bb7, 0x124e00e841590, 0x3a553f39584e81598,
0x2a1462d8418cb, 0x5417f93a6d25bda, 0x92784e841598, 0x190f96dfc630aaeaa84325bda, 0x49f16a5e841bda, 0x49f167e841bda, 0x93e04e841bda, 0x12403e841590,
0x3a551ca643c22f598, 0x921e16bc1bda, 0x11435509a5be2, 0x195d495fc6333854df25bea, 0x9254b54a1841bed, 0x179297de182ef97f3bee, 0x9254b521841bed, 0x124a90a1841bed,
0x130000000181bef, 0x13e81d25bf0, 0x20000524a9032841bf1, 0x1924a90350841bf2, 0x195d495fc653854df291bea, 0x124a90350841bea, 0xaedf9470d4dfd5f2e2bf1, 0x84aafefe32af4d7c2d3bf1,
0x124a9032841598, 0x124a903841598, 0x3a550afee2b8422fbea, 0x54ee2dff541bed, 0x15bbd2affab25bf1, 0x11ab77a554fc32e2bf1, 0x17f1ddfd25bf2, 0x2356e2d4fc32e2bed,
0x124a0f0841bed, 0x20000006264481bf1, 0x124a1c4841bf3, 0x2b7292be19777bf4, 0x124a078415a7, 0x22abd41bed, 0x7429ae48c3360bf3, 0x1f294e76b82a6b597f3bee,
0x2529ced5d59bc1bf4, 0x64a539c1b6c85bf5, 0x3b269d554351a5bf6, 0x2529ced51cdd325bf4, 0x1240dc728460bee, 0x1240dc58460bee, 0x9269dcb0841598, 0x1240dcb0841598,
0x5c56a5fdfd2fee3d7bea, 0x2fa556bfdfd26beef7bea, 0x1240dc5841598, 0x2594e85f07e31bea, 0x3ba2bdaaa986149d46e2bee, 0x25e8ba4a9fab3abba00bf2, 0x2e0f4a80069d4bf4, 0x40ebf1aaaa8f6020adabee,
0x77654ef327590b94afbf5, 0x76dd5d6ab3b6a7b79051bf7, 0x1d0aa9ddfb26f8411bf5, 0x150628e5bf7, 0xafc2458411bee, 0x1f4e8c3f3d41bf5, 0xafc245841bee, 0x124245841bf8,
0x17eac27f555b72541bf9, 0xaefd995de795b0c325bfa, 0x148420e6841bfb, 0x3e753aac8a950a5bfc, 0x2efeb74cc8eb28460be8, 0x2feb72ac9e78460be8, 0x2908401841bfb, 0x200000016a8c481bfc,
0x290801841bfd, 0x6d203e9d7bfe, 0x1247603841bff, 0xb86aa199534ee7bfab25c00, 0x2df0ce85f3d41bf5, 0x2b2d212aee84f24b1c01, 0x12f53a76a76b3ab5edd4c02, 0x10074a803d52a0c03,
0x2efa1550cac9ce5f8460c00, 0x2a05d6a800c6c01, 0x420768a59cb00c02, 0x7417baa1296452c7d7c04, 0x407dd5d55094e72c7dd1c02, 0x2047d55c04, 0x10c054a803d522c05, 0x82bbeaeaaeacac9ce5f841c02,
0x42075646a3d0219777c05, 0x47500f79ffc06, 0x177d0aaeacac9ce5f841bf5, 0x2efa1550cac9ce5f841bf5, 0x2ed55d3b5557dee8a19770fc00, 0x177d0aaa564e72fc2555b92, 0x177d0aaa564e72fc257b92, 0x92a005cadfc00,
0x5ddaaba76b2107fdd796c02, 0x400002475f0b9c3c2fc07, 0x16fde850de95c08, 0x5df42aba76aaa6b7ff541c02, 0x3248c00841bf5, 0x248c00841bfc, 0x9bae864fddd55546392a93e2bff, 0xb936785841bff,
0x2995d08644b42fc02, 0x10aec9219700c07, 0xbfac485841be8, 0x1724485841be8, 0x2aee1935aecbba4b2ffab2e2c08, 0x15d0aa995cf2e1929b25c09, 0x2e4801841c08, 0x170d54f6b202f3fba5c09,
0xa8c695505c0a, 0x1d952a9ad564ddd46779700c07, 0xeca853aaaab363f916ea0c0b, 0x2264b76199d0060c0c, 0x76542aad55559751b65c7b1fc07, 0x3bbaaaad0cfdaffc942fc02, 0x177d0aab55665ce2bf860c02, 0x248018415a7,
0x125c128481c02, 0x1092e768581be8, 0x929f0681c02, 0x321f7bb99d54b8ca5fb73fc07, 0x12470681c02, 0x3ba5504e42e132d7c07, 0x495ab65c581598, 0x400029a0537645c09]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked16 : checkPacket oracle packet16 state16.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state17 : {s : Snap // s = advance oracle packet16 state16.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet17 : List Nat := [
0x1f2560c8081598, 0xeeeaaaeeaaab9c2264e2be9, 0x1f25608481598, 0x125608481be9, 0x1d503aa042c2c07, 0x1000343d740aa963508f65c0b, 0x1092b3c58164f, 0x40ae815d03c2c0b,
0x1092b16ee181c0c, 0x1092b16e481c0c, 0x1092b16781c0c, 0x2125612081c0d, 0x212560481c0e, 0x4d095ca687f65c0f, 0x1495742d1d879fd7c10, 0x1dd2a8376eba770fc2c10,
0x4d09c6e31b21d7c11, 0x16bc2900c31c12, 0x92b29ae181c10, 0x3eeddd0ba3c31c13, 0x852b2a4950811b90, 0x674a924d7f3c14, 0x2038642784121d4c15, 0x102f64b2a85d002c16,
0x129565061811c13, 0x12565061811b90, 0x93b72bb7eb184d3c13, 0x118ebb2550cea857ab22810c16, 0xc92b28fa181c16, 0x92b28fa181c13, 0x1256506181b90, 0x175554ca95565d8721d93c10,
0x2b6801c2c11, 0x5d5577657674721d872d7c10, 0xb852753436181b93, 0xb852751b6181b93, 0x42e8c308642784121d4c10, 0x10074a83d52a00c13, 0xcbceb230ce3392aa1f957b599f6dfac16, 0x8a5f53afda3b5781c16,
0xb92752c76181c16, 0x55422aaaea8ab2c5c17, 0x1004924a96a1501ac18, 0x5e2cbbaf9c95d5b3fb0eca2c18, 0x22cbbaf9c95d5b3fb0eca2c18, 0x7546b9fa5c19, 0x850d04a03aa8b9081c1a, 0x74a1539d5f392abaae19d9081c1b,
0x103a854b2495002ac1c, 0x8c0f0940b50804c1d, 0x4a0b2094e40004c1e, 0x4dcec5539d5f392abaae7f25081c1c, 0x400d2926a9c95081c1f, 0x2fbe7539d5f392abaae7f25081c1b, 0x94133a529c841b2e9685c20, 0x4705a82f146a802c21,
0x137d77a9cbbaf9c95595b3f90acc81ba3, 0x8a01d507c20004bf6, 0x2005754153908a6855c9281c1b, 0x2317dc675fc9c326181ba3, 0x20175417908a6855e41281c1b, 0x216494c4810a802c1c, 0x94133a529c81b2e4e85c20, 0x2317dc675fc9c36181598,
0x11803cd82a7aaaebcaaa56557c2ba3, 0x272843fd42b7321145d559ff1aea81c20, 0x401fbb5ce42b57155555555f56fd667c2ba3, 0x4a007202e41281c22, 0xb92751b6181598, 0x11555400e3f77d, 0x752aaa0db0fc29fe, 0x92751b6181598,
0x92b1b6181598, 0x201e354680001832, 0x2600002ba7ce83b09, 0x20d9184673a2a9abaab7b283b93, 0x2ebe75839f6c4b93, 0x1003c812b2f20cac81c16, 0x3a00f204ebfbd657c50c18, 0x5d7ceb073e81590,
0x1001c322eadaaf7ed75476e222a, 0xba84ab356181b93, 0x17509560e181590, 0x65776577664e521d0365b93, 0x1751560e181590, 0x172560e181590, 0x2e30aa83369b7d0e45b93, 0x12560e181590,
0x125720081598, 0x12560481b90, 0xe8107e9d7b93, 0x24806081be9, 0x42480181be8, 0x2a5285259dfb73fc1f, 0x10a52e9002c20, 0xedfeed9cfd2f6b3a973fc23,
0x576ff46d0d5ed4bf6e2c1f, 0x2480181c1f, 0x1252003229d6, 0xc9290123f77d, 0x2b0c14950801c23, 0x25d9d0d5466e7eb422c24, 0x860a4a840da2c25, 0x332baaba1c8cc39530aa422ae4,
0x9290123fa51, 0x100001d2805850ae7, 0xb92903c7c26, 0x17972520086c27, 0x1d725204086c28, 0x15595f0d557c6190bd7360c29, 0xcb92990486c27, 0xb92990486c27,
0xaeabb98d75557c612e8c3fea0c28, 0x172532002c27, 0x17252006a51, 0x3efabb5553f09fa9cbeeb8e5c26, 0x65df43276aaa7e13f2ca8e4f2e2c26, 0xdbb6765413dacbcfe2c28, 0x5a5501d187e2c29, 0x555ddaabaaaa7a308565e7f3fc28,
0x295d2aaa829908dfe2c2a, 0xa94067f02c2b, 0x65df42abaaaa7a33f0aca8e4e2fc28, 0x117249555413fff2d84c2c, 0xfb8f6aaa5953f7970cf84c2d, 0x32efa155d555379f955546f96fc26, 0xface62402ba5, 0x93f6080619c,
0x65df42abb2a09f9555426f96fc28, 0x65df42aa5b6bb555426f96fc28, 0x93f26006ba5, 0x93f600619c, 0x1977d0aaea9b9bc25d022dac26, 0x1977d0aaea9b8212e8e4e2dac26, 0xcbbe85575ddd612ca8e4e2dac26, 0x125200619c,
0x74bf0150d6577d, 0xe9546f203829d6, 0x260095140783c26, 0x155054273a49abaa3ec26c28, 0x200cbaf080ae804c2a, 0x2132b2a5d539d5140783331, 0x104caca9754e7491aa3c8566331, 0x3e1ed6806955ecac26c2c,
0xaa8c6139d5f9abaa3c86c26331, 0xc8c6139d5f9abaa3c86c26331, 0x960a684ca90002c1c, 0x424d09cea421e08566c1e, 0x158c2726e56baab6084ae6017, 0x9235d00e6017, 0x1246a0066331, 0x124600e6897,
0x8526011af9ca5c1c, 0x215d2a98d64ae1aaafa8cae2c1c, 0x7d7e3682247bb7, 0x9236819c7bb7, 0x1087866c207c1c, 0x10e851ec3a01c1e, 0x37249fe13c1b94c26, 0x1246d0302bb7,
0x1498d4dc267aaf94ee0ac26, 0x124658502c26, 0x12460f02bb7, 0xa94d3ee2c26, 0x5fda0864b6349dafc28, 0x954326faa1daaa84c7d0dac28, 0x1924660c07c2c, 0x124660c07c28,
0x248cc000c2c, 0x109552aa96d200c2d, 0x176bd2baa0784dd4c2e, 0x248c0019d6, 0x45864207853322bb7, 0x15d9d50754e75570a6bb7, 0x24800290a, 0x1930242bb7,
0x1d283041afc2e, 0x3b206e94be4ac2f, 0x941823eafc30, 0xb46d006c31, 0xeeb652f2fad163fc32, 0xaea6774a52acec866c33, 0x276904f5c9592866c34, 0x1d02b2eb6b176421afc35,
0x276907dc26d26c33, 0x276907c3ed26c33, 0xeae821aa80a30afc35, 0x3aba96cab89030afc36, 0x1d53565555fc065632fc37, 0x1d53665554e5c065630afc37, 0x3aa2c85554e5c065630afc37, 0x1d5d4c9556c49cd0afc36,
0x1d5d4ca56c49f410afc36, 0x1d5d4ca56c3f4e6c36, 0x4ed20f8b2866c34, 0x4ed20f87866c33, 0x15d4ce8320dfcac61c36, 0xaea6527a7d9d7721c36, 0x276904f4fb3ac61bb3, 0x1064b0b87c36,
0x276904f4fb39a1bb3, 0x6d20b7ae84218fe, 0x4ed209e8939a1bb3, 0xe9652338ae2c37, 0x2187a2ce9f5e2bd0, 0x13774b210c855752e2c38, 0x4ed209e89387bb3, 0x5ef40bbd145ac38,
0x276904f4f4c962c39, 0x1d08293d3f6efcee2c3a, 0x4ed209e9e0962c39, 0x9da4abf076ecfc7c3a, 0x138cab9555c3b, 0x1d53540422c2c3c, 0x4ed255bceceedd8b21c3d, 0x276904f4f3d87c3d,
0x4ed209e9e087c3e, 0x9fe79f28a3ac3f, 0x1b4957e97f2a85c40, 0x4ed209e8787b04, 0xb533bab7e55297525c40, 0x13b4fbef86a529d81c40, 0x1718ce90523ac41, 0x13b4977cdf2986c40]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked17 : checkPacket oracle packet17 state17.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state18 : {s : Snap // s = advance oracle packet17 state17.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet18 : List Nat := [
0x1714e90523ac42, 0xcd8129287c43, 0x9da7537ae69f29865c44, 0x21d4e8752bf3e80c45, 0x4000287532a6bed534f94f4e5c46, 0x74ed3afed534f94f4e5c47, 0x1b530f54fd525497525c0d, 0x276907cdf29860e3,
0x4000005808081bb5, 0x26840f2181c0d, 0x470b42a13da102c34, 0x2006ecb407a283c40, 0x843d15d46c47, 0x2190aa82a614de94fec4ac47, 0x10c85574aa64de94fec6c47, 0x2ae73ea2a96d0a46c47,
0x8d550ce85752a11d55742109546c48, 0x2a5154dd642a168ed09546125, 0x1341aba9453f4a83955d56cb544ac48, 0x2f673ea2c8ed0a46125, 0x3336f57f4eeac927d082c47, 0x21a8d5016ad6c48, 0x196eabfa65655554293e8646c47, 0x664ce7b99030a46c47,
0xaac9af83bb2bb948452fc49, 0xcc99ce39030a46c4a, 0x173da81361c4a, 0x416a94f8bbad6c4b, 0x150c200421c4c, 0x77429dd08f061c4d, 0x1501aa1c56c4e, 0xef85c4f,
0x151ac29066d6c7ac50, 0x8d271dad81c51, 0x272ce1c86dac52, 0x1b51a460aecca42dac53, 0x6643950a3dafc54, 0x15196266d6c7ac50, 0x4e05fc82c53, 0x26503ecf86c55,
0x1396995b1da84ac51, 0x1334691fcc847ac56, 0x1298ee34cab9efc0fac57, 0x272c4cda84ac50, 0x16aac0024fc51, 0x10f6037c52, 0x25d00071c56, 0x8753a1d4ac080c57,
0x10edb943a6a30d81f9d7c58, 0x1738a1ddd0d81f9d7c58, 0x2e7143bba1b03e57c59, 0x2a52647d0b5d7f1ac59, 0x1b795b5ccef802177c59, 0x75745d5d03c2c5a, 0x43b6b0e9e802177c59, 0x148031322c5b,
0xdba642101572ce2c5c, 0x6dd321955f08ee0422c5d, 0x11940d5990005c5e, 0xe9471565c5f, 0x56740d285c60, 0x1180d5083c16c61, 0xa86757dca003c62, 0xa93b2be004c63,
0x4c0000752c8007c64, 0x546a9e3f41c65, 0x134c6a2a807c66, 0x46d5de94d2fc67, 0x2751aa05c68, 0x74352415082cfc69, 0x87a8d53741c6a, 0x13d00071c6b,
0xf8fc21342fc6c, 0x55c032fc6d, 0x43e5ab21e57450ac6e, 0x872642016d92c6f, 0x85955026357db5fa8cf536c70, 0x32ab61398d5f6c951a4e1c70, 0x3e375b228de12fc71, 0x4dc2154a95dd1bc21c72,
0x2e13655eca5ee8c21c73, 0x195095aa0982c74, 0x6f456ac92a7ac75, 0x6dce7957b9590a74f46150fc76, 0xd83957b5559098bb2aef2c76, 0x2e76a77b21317655c1c76, 0xaaaad93eaafb668f5dce1c77, 0x2e3655eca1f5f421c73,
0xaaad93eaafb721e55dce1c78, 0x3a0d6fce3f5f41c78, 0x741aa4e3f5f41c73, 0x3e375b228dee4ac76, 0x23eefaf65400afc78, 0x40b3bbad59d1d64d7f0c79, 0x179146e6ea1d9507ba5968ce, 0x41aa4e3f5f418ce,
0xa85563f41c76, 0x800007a4948081c7a, 0x10000064a494801c7b, 0x4d2a4a54801c7c, 0x940d2864ac7d, 0x14a87e3adddfd24fc7e, 0x26a027801c7f, 0x15512aa240d46c80,
0x214954903c81, 0x8993968e405c82, 0xc84deab7af639f525a2c83, 0x214b7595d997abac83516520ac84, 0x2266ecdec73ea04c83, 0x74087c39f25c7c84, 0x20001269787c39f25c7c84, 0x10000553b6aec9fcb3e0358af,
0x2b7cdca873e068af, 0x2b7cde8473e06c83, 0x2b7cde873e06c84, 0x21686d200c85, 0x3a148dc1c86, 0x42fd280f502c87, 0x1b19fa28003c88, 0xe85d2840f084c89,
0x80b7e40386644c8a, 0x23ca641041aca44c8b, 0xbc0dd900ca2c8c, 0x2d380243c8d, 0xca940d2897c8e, 0x10c82e5c1c8f, 0x16803c7c90, 0x9c80e14a4d1c91,
0x74a098cc74a64a03c92, 0x259cc66a854a3a9e5c92, 0x2e5036da81a53c93, 0x1494a6336ed5a5b0653c94, 0x2026336ed45a9e5c92, 0x26336ed45a9e5c94, 0x1dbf00061c95, 0x107a190cee945aea40ac96,
0x3b22ca847a8b24ac97, 0x7645950818b24ac98, 0x94150803e4ac99, 0x104a35897c9a, 0x7420eacbda41483ac9b, 0x1d00071c9c, 0x199951abb82eea772a5fbd7c9d, 0x80000b64b5d91c2c9e,
0x200005764b5285c9f, 0x32b68ec77b3b939ffb7772eb, 0x656d1d92bb7267fb770f2eb, 0x8991caaedcabfc8d755c1fb770fb87, 0x7412483565fe66d755c14bbeafca0, 0x1d1ff336baaeab7bbd0fca1, 0x412483565fe66d7525eeafb87, 0x1049204bad9b8d7525eeafbc5,
0x10b4056b657f5743aa31abb956c14afbc5, 0x64aed6a8cee1b5b9fb4af2eb, 0xc95dad39dc3f67b2aafbc5, 0xc95dad3b43f67b2aafbc5, 0x40001086561485ca0, 0x2000423039baecea8c4ca1, 0x10b807214921ca2, 0x1550677b573bbe85547e5ca3,
0x150902aad850ca4, 0x742e894855465fca5, 0xaaaac8d7b573bbe85547e5ca6, 0x251af4c6e73519547e5ca6, 0x4a31cc6e73519547e5ca7, 0xbe66520873e5ca7, 0x130000000d06ca8, 0xfa4dc678a5d7ca9,
0x100002f404336d5f147caa, 0x100002b2b2a06666ce90a843b1caa, 0x11cdc6797e5caa, 0x29282ca2cab, 0x8ca5f2565cac, 0xbe801e5cad, 0x9e12a14257cae, 0x1683c7caf,
0x2038320d652d6cb0, 0x203ca641aca44cb1, 0x20ca419483c4cb2, 0x22c72c09cb3, 0x47bdf4f801cb4, 0x8159f4f801cb5, 0x54550f7f0b2fcb6, 0x124213e086cb7,
0x20000e48424481cb8, 0x5663348d4c61684692cb9, 0x2b319a4e6fa1684692cba, 0x5663349cc61684692b42, 0xe805d284f084cb9, 0x402ca854295f2844cba, 0x566549cc61684692b42, 0x46955cead506dacbb,
0x566549ca134692b42, 0x4d51a4e0f75f41cbc, 0x86a0ded9203cbd, 0x100038170d74aaf7a0afe8c0dacbe, 0x10855292750c21cbf, 0x855b72e954d4e0d674612dacc0, 0x2eb3a4e50fe8c6928ce, 0x2b3a4e50fe8c6928ce,
0x56749ca158c692cbe, 0x9e69f91fa9ba12dacc0, 0x2b29a7e41534692b42, 0x40001c95d2532a4847cbe, 0x2b29957c9534692cc1, 0x29000c21cc2, 0x191cdf4a52a8d659f2cc3, 0x279957c950b4b2cc4,
0x2b29957c9534b2b32, 0x103a8545a9a4ab32, 0x4e5eb413ad3cc4, 0x9e673b50a57cb7ae92cc5, 0x1342655655421d5247cc6, 0x7de35385c752741cc7, 0xaaca557ee642f6d50dc7151, 0x15594aaf8e42f7a15247151,
0x9a35385c752741151, 0x8f5385c752741cc8, 0xb840eafb803cc9, 0x148006e6cca, 0x12524accb, 0x1000015494e9287ccc, 0x200016354d0801ccd, 0xcaa9554aa1687504cce]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked18 : checkPacket oracle packet18 state18.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state19 : {s : Snap // s = advance oracle packet18 state18.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet19 : List Nat := [
0x47f692943accf, 0x114e082087cd0, 0x2354fe4e7f4b2302cd1, 0x546864c6a5d952945cd2, 0x4c79fc9eb8a5045cd3, 0x98f0a545d9241cd4, 0x13f0214a821905cd5, 0x263cfe4c6a0bbce945cd3,
0x1512a673f54caecbb945cd5, 0x10007d03caecea9c2cd6, 0x2026b727eaa5d772945cd7, 0x9cf5d292945cd8, 0x404fe4c6a5d772945cd3, 0x404fe4c6a5dd2945ccf, 0x32242bb9bb8d574b5050cd2, 0x27614e5dd46a0ca9cac9630cd3,
0x4ec22846acaa4d7cd8, 0x1d0a7eea352ecadaad230cd3, 0x404fdd46a5d9529521cd3, 0x320ea5003cd3, 0x148083f0cd8, 0x1f007a04003c0acd9, 0xe8ad969840acda, 0x1bd286c6530840a97d,
0x200019d4a8e92c85cdb, 0x43a017647a82c2903cdc, 0xb402ec8f559959a190a9b9c2cdd, 0x10f805d55357c2f57f5fcaee921cde, 0x10807aa8f0e86547d0ee921cdf, 0x42007aaa6af8752a39fca9de921cdf, 0x1d141da2ce0, 0x16d82ce5ce1,
0x843a950333d80ce2, 0x7c02e9b9aaaae13e986299ce4a6ce3, 0x10801ec9a30ea549f953385ce2, 0x3e183820ce2, 0x170156425f4a4b26ce3, 0x80ab3aa55b4a4b24ace4, 0x800e812d40e14abc0ace5, 0x10749290d52002ce6,
0x14b46d0006ce7, 0x1015292a50245ce8, 0xbbd941d18d641081ce9, 0xabbd9403976841cea, 0x5deca0e8cf6b202cea, 0x3200c9081ceb, 0x76ca0e936b202cea, 0xb9e1363c1cec,
0x173c26c00ced, 0x2a0406342cee, 0x2af650749b50f7cef, 0x6ca0e936b202cf0, 0x6eca01975ae8c2cf1, 0x4013207ab9579537aaa8c210acf2, 0x66ca0e8a6ea6b501cf3, 0xeeaacae87abb3a506cf4,
0xd941d06b202c18, 0xeeacaaec95c3b3a1a311e4, 0x32b365074fe7661a2cf2, 0x76ca0e8faa06cf2, 0x3b650749bf3c2cf3, 0x5215d2e936b6041cf5, 0x75ec2aa48cf2f60811cf6, 0xed8541d06a0b1cf6,
0xed8541d06a06cf6, 0x1900e2427acf7, 0x2baa592e8cf7e0460cf8, 0xed941d06a06cea, 0x3650749b50f7cef, 0x66ca0e936a2c1cf2, 0x7eca0e936a2c1cf0, 0x6ca0e936a2c1cf0,
0x6ca0e936a06cef, 0x15285400a6fcf2, 0xd941d06a06822, 0x4602a06823, 0xd808353ec2c18, 0x1b0106a242822, 0x5c2ea70997b507c18, 0x76c04a953536c3cf5,
0x17082072e7e01cf6, 0xed8095a6a1c3cf5, 0xed8095a6a06cf5, 0x1db01026a06c44, 0x1b01026a06c44, 0x21080c9081cf5, 0x757776542ee0c00cf9, 0x6edc595ea06cfa,
0x1957b95d6bb9361a462cfb, 0x541aec32ceb541cfc, 0xcabdcaeb741dceab41cfb, 0xcabdc85ba57dceab41bd0, 0x2080c9081cfc, 0x1957b93741dceab41bd0, 0x1bb0106a06bd0, 0x2eeb2a93704975534e5c33,
0x11bd96dfca4ab41cf0, 0x13b186eefef7ab41cfa, 0x1d5d4ca8655c3bb9d180cfb, 0x9d8c3d7f7dceab41cfa, 0x1b0106a06822, 0x8764dd1866068fe, 0x260ea73e9c8dab23ac33, 0x10a9491b805cfa,
0x1b9b76ca8cfeb041cfb, 0x13f90cb5467f90c325cfd, 0x138aa09717c6a8938c26b7e31cfe, 0x1b90b65467f5ab41be5, 0x1b90b7467f5ab41be5, 0x86755ba52eb57427acfb, 0x4fd2dd2975abbaa7acfd, 0x1b90b749f5ab41be5,
0x1b90b749f7b41be5, 0x2f7216e93e2c1cfb, 0x37216e93e2c1cfb, 0x33696e93e242cfe, 0x10a41e902cff, 0x4fe432017b3c2d00, 0x890000c2752aeae81d01, 0x4ddd54b93876d67755764e2d02,
0x10000ba7d2960ad03, 0x8200000eeaa87d04, 0x803efcb89d3eeaaaaae81d05, 0x2eeaaf22cfaeede9deaa98ce2d06, 0x97e1e12a90d6c277953c9c2d07, 0x890f09549f555c2a3773b0c9c22d07, 0x37216e93f601639, 0x1255724ad06,
0x1b90b7467f787d07, 0x1b90b749f787be5, 0x37216e93e06639, 0xb8d0f2ed00be5, 0xa4194833e06ce9, 0x853fbe001cfb, 0x10821083320a87cfe, 0x2f695f932e06be5,
0x19750e48525cfe, 0x1b7b909d7c9d6a8712a, 0x5ee42493e0612a, 0x6e42493e06639, 0x852f4d85bb3, 0x3725f93e06d07, 0x2f72fb0a43e06d08, 0x321997b2e93a6581d09,
0x2f72f5a43e06d08, 0x13f913367dd28a5d0a, 0x5ee4493e0612a, 0xcd813e482d08, 0x6e4493e06639, 0x1f02148b215d07, 0xa8555653be187ecc7ad3ad09, 0xa85556574ba287eca76b25d09,
0xa98e6574ba2eaeeec980d09, 0x2e3995d2e8fe76081d09, 0x2a020037d0b, 0x5215d9bf0211bc81d0c, 0x5c732ba08fe76081d09, 0x2ee3995d1f854acc81d0d, 0x206fba6eaabb2b3be194fa842f831, 0x1777d995d0453b5b1cc81831,
0x149403ca4a833, 0x5c732ba08fe6581831, 0x154e8644801c01, 0x157b55590ca4299f5d6c3971, 0xcdc890e06971, 0x432f58fe6480ad09, 0x656ab0093ad0d, 0x1305e4e85d0e,
0x4329758fe606d0f, 0x1905320a5c106d10, 0x1fb96b64f38d5d11, 0xd9f726e87481b5d12, 0xa4bfb96875e90b83b5146, 0x1397f72d6baa85217062d13, 0x4bfb96875e90b83b5146, 0xc9fa757655dfaa618519a,
0x15508abb2a72bd56a45d13, 0x2aa1095775d57aa6240ad13, 0x93f72d0eba9a103519a, 0x3f72d0e870b83b5146, 0x190c8290019519a, 0x210421042e06d11, 0x471aa340da2d12, 0x3f72d6870b8d5146,
0x10ca402e305d13, 0x5e5ee56e90095d14, 0x23e821164a06dd4d15, 0x1d1983d287d16, 0x266be85d28a5d17, 0x7ee448738d5146, 0x400001a6532905c1122d18, 0xfdc890e06146,
0xdc890e06639, 0xe921f6e06971, 0xe9320bae06d0f, 0x1b7b0102e06be5, 0x191cc838be77f65c44, 0x434fd2375f94aeba74aacae81d19, 0x43c4b95c6ba575d39a8d5654efc2a09, 0x4ec2e392e87ae606a09,
0x126de54559d2ac0ad19, 0x1b7b010ca06d1a, 0x4d6e39183b73b08325d1b, 0x4d6e391f8b6e76101d1b, 0x4ec2e391f8b6e606d1b, 0x9252815d391a87d1c, 0x1b7b010e06be5, 0x2f696e9f3601d1b,
0x136c8c24481d1d, 0xa8529097619d41d1e, 0x5642e392e8b6e7202d1f, 0x9fa5ba50aec957427acfd, 0x400002a12ac974a15d92ae81cfd, 0x20001a682f1aec9576423ad20, 0x2f696e8b7206d1f, 0x5ed248b7206d1f,
0x10ba006ad21, 0xbd808b7206d1f, 0x5ec2e9f206d1b, 0xbd809f206d22, 0xc8411f932e06d23, 0x527be86f2a604ad24, 0x80003da85fd65e5f455d928457cfd, 0x5ec79193f202cfd]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked19 : checkPacket oracle packet19 state19.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state20 : {s : Snap // s = advance oracle packet19 state19.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet20 : List Nat := [
0x2a103d80a84b568baa280ad25, 0x11a0aaaa085d5410025cb, 0x8542d001555d285d5532dd5155465cb, 0x42a1548bb1aaa155d3822ea8b29d2ad25, 0x5ec79193e1a05cb, 0x5ec79193e065cb, 0xbd81093e06cfd, 0xbd8093e0612a,
0x2f217f50a40b764c6a5cb, 0xa942a548a1684dc3abfa, 0xbd9290f2025cb, 0x11e149d465ce9, 0x2a50a8c7eaa5664c6acfd, 0x17b010f202d11, 0x20000002d00d20, 0xc8c53b5d2a825d23,
0xbd8eb0e06d23, 0x17b010ed00d24, 0x524bbe85d28a5d25, 0x17b010e06d11, 0xe854013787d26, 0x15318574606606d27, 0x5c6f6ba3f0a606d0c, 0x191ea3ceaaaeb777983,
0x376021ef66c77d28, 0x542ababa5d1fcef67c1fd29, 0x6ec043dec87d28, 0xdd80873c87d29, 0x20035450fd0a6da2d2a, 0x6ec0470de897d2b, 0x139b50152081d2c, 0xdd8087bd03d28,
0x4006b4035696c2ad2a, 0x2006ec821fa48535f, 0x800bbf54fd43ab2a157550d6fd4fdd44d2b, 0xb86b7775203a7420542ad2d, 0x9e12a1401d44d2e, 0x401cb537d0aca82eaa39cfb837831, 0x100ea1401d44d2b, 0x800815379550eca85429cfb946d2d,
0xc9d808738557831, 0xc9d80873897bf2, 0x17531976522eadfa84231fbf4, 0x1bb010e70335f, 0x546f6ba5d0a606bd0, 0x19b00e528c1bf2, 0x1b010f601bf4, 0x1b010e06822,
0x2a0460342bd0, 0xaaabba83f019382cfd, 0x1553b19e3feedc82d0c, 0x2aa678c000d27, 0x3a05ff5c1f528d65d29, 0x15508dc2b3a3fec8f65d2d, 0x155508dc3ba3fec8f65d2d, 0x155084ceb3a3fec821d7d2f,
0xaabd8cfba3feeda42d2d, 0xaa8959f17d372b6b23ad2f, 0x5554fc6e1dd1ff76e467ad30, 0xaaa84959d79f4b639d7d31, 0x55542133acebe7d64f239d7d32, 0xaaa9f84ff4a3facedc8c1985, 0x1557b19e3feedc82985, 0x20006d0aa5accaaa87d2d,
0x80d13abba3553366303d2f, 0xbf81a5283c2d30, 0x44d9adfa85952faceabc822d32, 0x44d9adfa85952facedc822d32, 0x4a5ba9aacc72b56cba9beabc822d33, 0x5c0394a7d5d08957eecc87d34, 0x157b19e3feedc82d0c, 0x152823f014b8c1d32,
0x157b07e3feeeb82d33, 0x3a104bb254e96c77d35, 0x1d082ffa3face8c77d36, 0xac847f3bb26e94ad7d37, 0x155508fe77479759d0c2d38, 0x2aaf633c7fdd1842d39, 0x40000fd082ffb2d0eec87d3a, 0x19075509a5d3b,
0xacbd8ffa3feeeb8c1d3a, 0x9db401257d3c, 0x1d0fc36f361e9463d7d3d, 0xac847f3bb26e96c657d35, 0x555423f9ddb6fac96c657d31, 0xaaa847f3ba3facecab8c1d31, 0xaabd93ba28775ddc657d35, 0x15557b5164229fe8defc1d37,
0x2e7ad70c8746fd3e, 0x2aaf633c7fdd182d31, 0x8001b42acb5d665654d7d35, 0x805a42a17268412b, 0x2af633c7fdd182d33, 0x2aa12e8fc7f59d182d39, 0x2af60fc7fdd182d39, 0x2a48fc7a5f4b42e2d3f,
0x1550941d197d676d365d40, 0x1550941d1fd676e4365d41, 0x2a48fc7a5f49ae2d42, 0x7dd420b1ca9b986d43, 0xaabd808ffbb273e97d44, 0xaa84990b83234a2d45, 0x2aaf6023feec9c82d44, 0xf8de15508b25d46,
0x2aaf6023feedc82985, 0x32a12ca82e08e764e47f0cfa, 0x2af6023feedc82aca, 0x15285461dddcdad8cf63acfa, 0x15508547fa3faceca9c0acfa, 0x2aa10ae974659f0cab84227c1, 0x15508541d9354df65765d0c, 0x15508574ba3facecab8427c1,
0x2000000ed40875de6c723a86d, 0x2a5015555c7e0a9f5, 0xaa8495508f207e2d29, 0xabfbdaec99c2aca9bc817d3f, 0xaa842ba15d97facecab82d41, 0x1015284329081e2d47, 0x155085742ba3facecab82d41, 0x2aaf6023feecd827c1,
0x2aa6b6568450caebb85d24, 0x555ec047fdd182985, 0x55ec047fdd182aca, 0x2a05f4000d24, 0x3a105ff42acecd82d39, 0xaaa841049d59d182d41, 0x52af70c9ba5d48, 0x2eaf60fc9ddd03d49,
0x3e5ba9ab47a75939abacec9c822d4a, 0x542408aab764fad4b, 0x10003685d0d66564bd4d4c, 0x1d5b185d3acacaaac9ca2d4d, 0x40394a7d5d08957eecc9c4d34, 0x40052a70b40aaaa85f5654de4c9d4d4e, 0x44ba9ad8c6aaa7593bbacec9c822d4d, 0x1509022aaab840aa1a,
0x194c94d2800001d4e, 0x5e134094faba101db09bac9bab822d4e, 0x2af633c2eecd82a0a, 0x3a73e92eeaa82c250d39, 0x55ec6785dd182a0a, 0x55425d049d59d182d4d, 0x19509564ba4eacecd8261f, 0xabd8085dd1829dd,
0x2aa04607819ec, 0x7d642ace9523ad4d, 0x3a105ff47f59d281d4e, 0x15557b2657465fd9241d4f, 0x1557b19e3feec87d50, 0x2aaf637847fdd03d37, 0xdf92e3180e5d4f, 0x155508ffc63cbacebf81d38,
0x2aaf633c7fdd03d31, 0xaa842a3fd1fd676747acfa, 0x2aaf63ac7fdd03cfa, 0x2aaf6023feecac2d0c, 0x2aaf6023feec986d38, 0x92a7b5916dd6654d777d3e, 0x554fc2bb27f32d0acbbc8155d3f, 0x554215d93f914fd67656457d3e,
0x6f435fd2a825d3f, 0x2aa10866423feece8460d40, 0x2aaf6023feec877c1, 0x555ec047fdd037c1, 0x5d5c685f495e2d0c, 0x10f12ea6b631c9d5576ce5d4df6ede2d38, 0x2000007e9472af3fd3e, 0x40d0f12ea6b631c9d557765d4df6ede2d38,
0x2af637847fdd03d37, 0x2af633c7fdd03d31, 0x10077535b2954a319cba6ede2d33, 0x55ec047fdd039f3, 0x55ec1f85dd03d31, 0x32f61749ddd28112a, 0xc85599395d7533b273fd33, 0x1775b96c9d7755f5df5575e2d38,
0x55ec6f085dd03a0a, 0x13753f0411afaebbec9d830d33, 0xddb95abb2b1e9ed25d35, 0x214b16ca7369d7d37, 0x5dd6cd29aeeabebbeaae81d02, 0xabd81085dd03a0a, 0xabd8085dd0312a, 0x800003a94105e57959141d02,
0x157b0101d03d02, 0x1f51aa1503d1a, 0xaabd80852a8726d33, 0x155043ea0ea18c1d35, 0x296e9cbca41e082d38, 0x1590cc86776da9084676d40, 0x2aaf633a96dbf608c1d43, 0x555ec4c8fe9182d49,
0xaabd808fe9182985, 0x1f0dea1503d49, 0x85d08ba10da02d4c, 0x2a003da154b50ac87d50, 0x10016ab210aa5aacaac87d51, 0x24ae84bbb4faab210aa11cabfcd82d52, 0x2eed3eaac842aae8e55dd566f44199, 0x5c005cc8075907d53,
0x2002e64154b5595503d53, 0xabd808fe9182199, 0x5555ec047f9d50c61aca, 0xaaabd8108ff210c61d54, 0xaaabd8108fe550c61aca, 0x800003fd454a9656493ad55, 0xaaabd8108fe90c61d54, 0x40005abd966ed7429564d57d56,
0xaabd8108fe90c61d56, 0xaabd808fe90c61d57, 0xe821071a8a9d7d58, 0x5555ec7b08fe550c2d59, 0x5555ec7b08fe90c2d55, 0x15508333323fabda97c22d5a, 0x75ecb75d1e5e7529d7d5b, 0xaaabd8108f2e550c2aca,
0x32a0403e181d5b, 0xebdd82e114e5e5b29d55d1f, 0xce97417f3d5c, 0xaaabd8108fe90c2d1f, 0x10b2aa041e402d54, 0x555ec7b08f2e550c2d59, 0xaabd8108f2e550c2aca, 0xaa84baf6baf957557b50c22d33]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked20 : checkPacket oracle packet20 state20.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state21 : {s : Snap // s = advance oracle packet20 state20.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet21 : List Nat := [
0xaabd8108fe550c2d33, 0x555ec7b08f2e90c2cfa, 0x3e6bdab8bd55d55, 0x85bb5342affb2f755d55, 0xaabd8108f2e90c2aca, 0xda81d54e8215cfa, 0xaabd8108fe90c2aca, 0xb820a67643ad1f,
0xaabd808fe90c2d56, 0x7cc7abf8b2e2d59, 0xda80abf943e0ad5d, 0x15508333323cbabda95e2d5a, 0x1557b24ddecbbbb4841d5e, 0x2aaf76f97b195c2841d5f, 0xaabd8cf211c15c1d60, 0xaabd8108fe5503d33,
0x65ed7e6f336577bb9065d5e, 0x2aaf65bcc8a11bec841bfc, 0x2aa106657475bb92c1d55, 0xaabd8108fe903aca, 0x197d0aa51421bfc, 0xa429d5550aed5ed27b7ad55, 0x2aa108642aa13cbabda942f61d5e, 0x2aa1087ee479757b528421d5e,
0x554210f8c79757b528421d5e, 0x155d87dd46abcb95c6d5f, 0xaa8421f185579728421d5f, 0xaabd808fe90a1d55, 0x32e02a503d57, 0x217dd46abf95e2d5e, 0x15550833f7aaa39752943e2d5f, 0x155083fea3aababda943e2d60,
0x42fb9c337529525d61, 0xaabd808fe9037c1, 0x2a04262806d55, 0x4ec20bdae9c3ea5281d56, 0x202e25d4d564205555655dd5d5755574ca6d51, 0x2af6042ead5b2a9761d51, 0x400b512aa796aa84e44d5f, 0x3332a255575e4dd57554273a4ad60,
0x1713aab32aa155575e4dd5754a73a6348, 0x175355908e54eaaa3373750a94eb1348, 0x10f42afd60, 0x5a0003a8b55281d62, 0x401b867d5599902aaa0baeaa94e6d63, 0x2af6042eadf2a9761197, 0xa9aab987a1754afbcbac8a5348, 0x55ec0cc8fe550a1197,
0x55ec0cc8fe90a1197, 0xabd8108fe90a1348, 0x1757b26665d5a397c2264f, 0x4ec20855665fea5281d2f, 0x55ec0cc8fe90364f, 0xabd8108fe90364f, 0xa8533e30aa52821d2f, 0x5c15ba4bf63ad51,
0xabd808fe9039f3, 0x32159d74928bb7a9f3, 0x157b0210a91861199, 0x1557b0210a90a19f3, 0x2ea11bcbdaed96a5281d0c, 0xbf94fabb3205555e6ebaab3b7a6d34, 0x8000841545aa947ad34, 0x41ba9ae8472a355579ba9fa98ccab1c2a,
0x55ec086cb2a9761c2a, 0x8005d00ea16c2ad56, 0x3a53005cadf9fcacaad654bbb33b2b26d5f, 0x55ec086cb49761348, 0x1904a0ff2817ef, 0x1000239d425baea557645a05, 0xabd81990a90a1197, 0x157b0210a90a1197,
0xf86f529523a348, 0x1557b0210a90334f, 0x157b0210a903197, 0x155712a0ea186164f, 0x15285d2eb24eaa9f97619f3, 0x1557b010a9182985, 0x157b010a91829f3, 0x1557b010a9037c1,
0x157b010a9037c1, 0x157b0210d03985, 0xad890577f141a05, 0x157b010d03a05, 0x197b02ba176ded7a0f, 0x1557b0210a5842aca, 0xcbd815773df6cfd7c2a, 0xaabd81b70ba041c2a,
0x1557b0210a582d02, 0x4ec2990ae8559b142d0c, 0x9d853215d0aa32842d2f, 0x157b0210a582d2f, 0xcbd815d0a7142a0f, 0x1557b0210a0734f, 0x9d853215d0aa3142c2a, 0x157b0210a07197,
0x2af6042001d0c, 0x256eaa94db6e2d3d, 0x805ec806596d56, 0x10b2aa052500c2d5e, 0x103e947e820ad5f, 0x4900f64dd1a4a2d63, 0xaabd8085d7842aca, 0x40823daacd9d25d64,
0xaabd8085d3c2d65, 0xa412152c807d66, 0x574fd2aaf2eb32ba7aa8365d67, 0x815d391c155005d68, 0x15d391ce6d66564dc0765d69, 0x5654fd2aa6a3995937afaea9422758, 0x27ae9cba6400f422d6a, 0x1950a555e6e64d59b2842758,
0x32a14aabcdc8559b2842758, 0x15d3f4aa98d67654f51422d67, 0x15d391cdced66564c1365d6b, 0xaca9fa554dc332b295acb422d67, 0xaca852ab2f732a999db5042d67, 0xbfe8e0c807d6b, 0xba40952c807d6c, 0x26ea14cfdc8559b2842758,
0xaca9c8f3f72aaa5595529b422d67, 0x1d3f4aa9beeeaaa81c22d6d, 0x4dd4e47952eaa82c22d6e, 0x54dd4fd326ff72aaa7eab422d6d, 0x1d3974cceeeaaa81c22d6f, 0xa9ba85333f72aaa5d5553c2d67, 0x4dd4299f18559b2842758, 0xabd8085d3c2d67,
0x157b010a2c2d6a, 0xaabd83f0ba01cfd, 0x2d92cb5b33be50e86d31, 0xaa96742d99df287741d2d31, 0x5d2aa0a55438aad56ad6d, 0x1132a9d08001d6f, 0x40c92852d246dd4d70, 0x742e44cce861120d71,
0x2112aa0865564f0a5a2d72, 0x5542aba150caace861282a0d71, 0xaaabd808c3d782d72, 0xc9ab81a528257d73, 0x15b716fb2d5d905d74, 0x8dd5ea392c9d5b59d7d75, 0x5555ec042ebc779cc, 0x1f7550e5f4553b928ce5d75,
0x8dd5eab2c9d5b596fd76, 0xaaabd8085d782d77, 0xaabd808c3d782d72, 0xcaa8135f59d90566c3aa577d78, 0x6554d5cbf59d905556c7f77d78, 0x8595502552c807d79, 0x23d545f5f5912b7aff75ad7a, 0x32aa6a7dba952a76ab7aff77d7b,
0x555ec042ebc779cc, 0x1fb0d65f4553b951e8c60d76, 0x3eeaa15be942a772a017d1, 0xaabd8085d782aca, 0xaabd8085d0579cc, 0x1557b010ba019cc, 0x2ed07d7cfd7cfd, 0x825975f0ab3655b59d7d02,
0x2a25fd540aaad86b25d65, 0x200000e954c82ad5b655aa0d72, 0x5642aaaeace86c24820d74, 0x1908b2a7eaa767f61155aa0d74, 0xabd8085d782946, 0x157b010ba0112a, 0x155712a0ea0a164f, 0xaaae842ffba4abe9465764f,
0xaa9f85d2565ba157b50f9cc, 0x11a40950f9dd, 0x32aa7e10bcdc8d676b6afbebb2aca, 0x554fc21797d34dd57df4a5b29cc, 0x2aa1085e5f42abe9465764f, 0x55554e6d642a152ac5049cc, 0xbe9cbca542aaab3a3a654ba0aca, 0x55ec75976582aca,
0xabd8eb0a58264f, 0x81dd0a5df42de8757aca, 0xa7469247d65, 0x26b64bbac965d28c1d74, 0xa8a9492a28157d75, 0x55ec4c852c77d43, 0x92197900b2fd76, 0x81dd0a5dd642deb5a0d77,
0x157b010a58264f, 0x157b010a077c1, 0x2aaf602001946, 0x1f31765f4055bba539f3, 0x2af602001d2f, 0x2a146282c1d43, 0x400001612a86d5daa0982d74, 0x5455d7b08c7705f421d78,
0xaad2505c7d7a, 0x230d04a5a83452d7c, 0x21ca9bb57674f2a70974c3fd7d, 0x32764864e1c6e6b50f831, 0xa9abc3259603d7e, 0x3764864e1c6e6b2fd7f, 0x9219f6a806d80, 0xdd81083d361d78,
0x150a03d0d741d7d, 0x1b085524217ad7f, 0x56de631a543f41d81, 0xa98fb3aaa757aa9f9547d82, 0x16ae85557a7535185741d83, 0x20c0f6542bb32ab36aba75350ce6d84, 0x560062a82c9281d85, 0x4975d5d5aaeb9bca98d42aeee6d86,
0x236cd541fd93aacacd7d42bae6d86, 0x8dd552eadeaabc3eafff7ad3d87, 0x201214842c2903d88, 0x1243c6857dc37a7559fa854fd5741d88, 0x12434c697dc21ae767ea7ea6cfd89, 0x107e7eaaddefeaabe67d4d6d4c6aee2fd89, 0x3764c846a4f94e6d82, 0x1bb02100f61d78,
0x1530c20f08e45d82, 0xdd8f6103c61cf1, 0x27200ce181d84, 0x1bb02103c61cf1, 0x15276423952dab937321d86, 0x2100003a9c29501d8a, 0x3250153cca98d4fec4d8b, 0x1280003d790674e44d8c]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkPacket oracle packet21 state21.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state22 : {s : Snap // s = advance oracle packet21 state21.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet22 : List Nat := [
0x84cdd80aacab9bca98d4272795d8d, 0x10102607ba157fdd3555db0acaf57293, 0x3ea287fe9640b5995f555294e44c1d, 0x2a287fe9640b5995737555294e44c1d, 0x151434fdc313a3accab9baaa9af94e433c1d, 0x803a93a0f415544d8e, 0x46004c2555ec232dacaccbaaabdad4653c1d, 0x1bb02100de1293,
0x20ba49334e, 0x23764abd553aaccbe9a8cbb25c1d, 0x3760420021d85, 0xa98c2baf61078422d86, 0x20e80c7d8b, 0x2a155d51ac638f7323ad8d, 0x66c2ac8c3995615d8f, 0x80a95757401e82d90,
0x6ec7b99186a80d91, 0xcda8772b1fdc6e7725d92, 0x6ec7b9918682d91, 0x66d41ef1215d92, 0x2319e15d93, 0xdd8f6118682d91, 0x2a155d5187aa9b323ad94, 0x401caa53ea0006ad95,
0x1180096465082a8ea503d96, 0x45fcd8f732342fb37e2d97, 0x8bf9b1ec2342fb37e2d97, 0x20e2ee4c1bd4ab72e2d98, 0x201a9200f4aad6d99, 0x22e54d43d7b991af2ab2b37e2d98, 0xdd8f610782d86, 0x13195e086850d97,
0x54c615d9480bec5d98, 0x2a630aecdf891d65d99, 0x74c3c9870bbd4afd286aab6bfe0ad9a, 0x214c7983bab954b3aaeb2e766be159b5ffb5d9b, 0x845d084a4a940075d2d9c, 0x27e4c9f92175755d52ad7542bf6eb36bfe2782, 0x4fc993f242eb6baa57caa847aaaab6bfea0d9a, 0x1bb0210d1a80782,
0x202000324a84d9a, 0x101099b2776f542af9b7dfb596e, 0x3761ec7aa8fdb6facca9a15d9b, 0x103da957aaa2d5665c752bca2d95, 0xdd810868cb5362, 0x870de18374ef31d3ad3966, 0x853f2b4ed4a1b094a6aea80496e, 0x853f2b4fcab096d4af5d5d0d5564c7e0a95b,
0x21c378603d65423caa94196d, 0x21fcaff2ac3ebaa57aeacaabd64e47e0a95b, 0x1bb0210d18235f, 0x1bb0210782361, 0x153185401d07c0a362, 0x150aaea8d632fac93323a95b, 0x2a48ec232face943e0a965, 0xdd8f61187a0195b,
0x54a15d7b08c17907c22965, 0xdd8f6119e0195b, 0xa98c2ba05b0fc2965, 0x2a630aebd82abf95e296e, 0x4e6c7b0970de296e, 0x19b50ff42ee95c6596f, 0x1bb1ec200195b, 0x150b36078196e,
0x5c0425545ae9cf9eadacca98d21596f, 0x81003141fa9481970, 0xa98f3095516b2a73e766b6b32b3a6db596f, 0x8170102d7475555f30d555dcda27e2, 0x1013099b02ba7abb2b7b2b3a6db57e2, 0x261e4c39d5cb67d575fd357559952817b0, 0x2000084b53eaecaa85e27b0, 0xdd81085dd380293,
0xb808dd9b17576c3bfb2a55dfb57b0, 0x5c046ecd8babb733bfb2b3aa77e27b0, 0x4296d2eb95477e2, 0x101099b175747b3fb2b3aa77e27b0, 0xdd81085dd03293, 0x1bb0210ba01293, 0x376042020135f, 0x12ca192801cb1362,
0xa9be85766423fab9f5e27b0, 0x270e5450800195d, 0x5450cc87e0fd25966, 0x1537d0aecc847f570de27b0, 0x1bb0210a077b0, 0x376042001965, 0x6ec758cf782966, 0x20e2e5dd697a9546e296d,
0x407bda9643a9cc696f, 0x4079cb821d4e63d7973, 0x40065f4a1d4e63d7973, 0xa80d527401e82985, 0x800a84abb61282e82985, 0xdd8eb0178296d, 0x1bb0101782973, 0x54a0fafa8f68c21985,
0xa55401b3879be, 0x1bb010782831, 0x150bea0781985, 0x54a151cb83f52523a9e4, 0x1bb010ba01293, 0x26a780c00a0a, 0x376020201293, 0x176aadde5f5530d45a35f,
0x1530c3e286a6a181a6d, 0x2a630aef8c7f570ce635f, 0x54c615df18feae18135f, 0x3760200135f, 0x80000457e956da50965, 0x17086b67e0019e4, 0x10148329041e2a6d, 0x2a6e10427e0201ae2,
0x2b2f63fe8f237482b3c, 0x2b2f63fe9d23782b3c, 0x564ed41990985a07e2bfa, 0x1597b02101782b3c, 0x4a3d1a0563ac1d, 0xb99cba131a0565d1b, 0x197b0210178296a, 0x26aeba37909f8c79782d28,
0x153b1bdf9bc9404b77d2a, 0xdb8352472e0b60d33, 0x9daea436f530cbaaa89777965, 0x9dae92aa10a8fd4c73fb6e2d36, 0x9daea527e151cba9afcee2d36, 0x36a76379f947fa01d36, 0x54ec6f3f01782b3c, 0x3a02006ad28,
0xbd813f01782b3c, 0x17b02101782d3a, 0x4ce0faf899782d4d, 0xb5aa558c65f5973fd87, 0x1552fb9be855932c1ad88, 0x80000f94a96543bb2a16a7fd89, 0x200003c0456801d8d, 0x8061683d2820d8f,
0x159d552cbcbe8997a820d87, 0xa9b841f1899782d87, 0x8641ebb04d92, 0x400000e75557565e5f44cbfc3d88, 0x197b010178296a, 0x10a417ea0215d87, 0x26b7a392faaf97d676524fd88, 0x26ae11bcfaf8ca397a80d88,
0x26ae11bcfaf8e397a80707, 0x5dd775ffd7c94d954371b8, 0x8bd75d4975468cbeb25d88, 0xbd8c1f01782707, 0xbd83f01782d88, 0x17b0101782d94, 0xcbd813f00e6d95, 0xcbd83f0782d96,
0xcbd815d00e6017, 0xaca9d8eb0782d98, 0x1595d990ceac8e370496d40, 0x3ba14bbedbca0a1d99, 0x15953b010782aca, 0x1953b010782aca, 0x2e7e00021d40, 0xe85323f0012fd77,
0x9dae84215d1e0842d98, 0x17b010782d98, 0x10657569f3d4ed7d99, 0xabbeccaebef8ad3c82d9b, 0x15357d0aebef899782d9b, 0x2a6afa15d1f899782d9c, 0x33a5555d775b4dacaeadeb422d9d, 0x4fa54c8ecdda9d29ae2d9e,
0x4fa52aceacaa7555470a42d9f, 0x27d295675ecc34efbd922d9e, 0x24e9532951654b0942d9f, 0x4ec7df01782749, 0x9d83f01782749, 0xd83f01782749, 0xb7c1d000d9c, 0x8ec7b08ce9782c29,
0x8ec7b08cf782c29, 0x11d8f6101782c29, 0x2a556e8cab7482d91, 0x372f58cf782966, 0xd8f6101782966, 0x16fcbe8c359125c29, 0x2aa723d0bfa541caa465d9e, 0xd8eb017827d1,
0x1539b55d5d92b84a53bc82257c, 0x20003c264aaab2ab2184a0495d2966, 0x2001be014aaab2ab2184a06415d21df, 0x1b01017821df, 0xbd97a28357c, 0xba8c2afff2decefa7a704, 0x1000055294125245a77f, 0x9a8c2ba3f12e082704,
0x1b010782704, 0xbd8fbe0201966, 0xb9d8254528796d, 0xd8fbe0201973, 0xbd8c1f19e01d91, 0xbd83f19e01da0, 0xa9b8419bf01057da1, 0x5ec60f8ffa0112a,
0xbd8c1f0ba0112a, 0x17b183e020112a, 0x17b07e0201707, 0x8203e9d7cfe, 0x1b07e0201d36, 0xa56d572525d88, 0xbb847eeb182f2081d91, 0x3aba3da9d9ea1a2da0,
0x400001cc3bdcc9eaf2081da1, 0x1d53b1ec20201da1, 0x15701d7da2, 0x1708206b67e081da3, 0x4276708e7429e77da4, 0x754ec758095677b75, 0x1738f2fae1d9e19d5ada4, 0x754ec7594d2817b75,
0x12942122645da5, 0xa9d8cab01057b75, 0x3b2ff537d934bbba5da6, 0xbde8fdfd4df64952e860da7, 0x800001410cad7bd681da7, 0x400001cc3a4ad7bd681da8, 0xea9d8eb3c60609f3, 0x800004ba9d9cb6a56cceb525d22]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked22 : checkPacket oracle packet22 state22.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state23 : {s : Snap // s = advance oracle packet22 state22.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet23 : List Nat := [
0x1000007327dd6d4b250eb42fda9, 0x153b19560201b75, 0x17b19560201d4e, 0x840460bc89d7d91, 0x153b1d602019f3, 0x17b1d60201d22, 0x153b0101057d4e, 0xeaea642ba6df770ba5d91,
0x75777665df4c65751b860cfcf9, 0xeacaacec9564c0bbf5aa0da1, 0x2a76020201cf8, 0xe9daa666574d521759d141bfa, 0x2f6020201bfa, 0x2e71ed74775379125cf9, 0x109d8eb01057b92, 0x9d8eb01057b92,
0x13b1d60201cf3, 0x276020201cf9, 0x36020201bf4, 0x6c7df00e6d4e, 0x5ec7df0a07d91, 0xeb55b69f29b21d5ada1, 0x6c7df0a07973, 0x7dec9bf00e6d95,
0x5ec9bf00e6d95, 0x52b71f808421da9, 0x11a108fdc158421daa, 0x2ea1a9d84de465f570d7421daa, 0x26d9a736557b481dab, 0x1750d4ec7fea5f570d7421daa, 0xd83f0a066daa, 0x1d023043d25dab,
0xcbd83f0a1a1dac, 0x10b0821082e2de2dad, 0xcbd83f0a07dae, 0xebd83f0a1a1d77, 0x2f637b793f28094e2dac, 0xebd83f0a2c2b0f, 0xebd813f0a07d2a, 0xebd83f0a07b0f,
0xbd83f0a07b0f, 0xd83f0a07973, 0x1b07e001d77, 0x15f0152523ad95, 0xcbd8f6104a07dac, 0x202fd381daf, 0xbd8eb04a07dac, 0x74098de1a929d7db0,
0x190833210405e2dad, 0x3210664208081db1, 0x27b64bb9a552966db2, 0x2e6fba94a9d5adb3, 0x197b0104a07db2, 0x843790807f5adb4, 0x17b02104a07db5, 0x852171807f5adb6,
0x4290bbe94149417adb7, 0x17b0104a07db7, 0x7dfa757165db8, 0xa9d8f610a0a5db9, 0xbd8f610a0a5d91, 0x32126420021dac, 0x16ae962ba94a9d7dba, 0xcaeaacaeca6e77e54a5fb777dbb,
0xcbd8108c31677dbb, 0x9fd41e1d7dbc, 0x8d46a94b21d5adbd, 0x1157c02d7dbe, 0xcbd810851677a0f, 0x1d5342afd3ab8619777dbb, 0x13a80dd7dbf, 0x5ce18d642a94a9d5adc0,
0xea81d50157072e2dc1, 0xbe9e5dc2, 0x2ee1042baf3ab8619777dbb, 0x197b0210a017bb2, 0x46961eb87ba5db9, 0x75ec0cc8513a5d2a, 0x85541908001dbb, 0x1597b0210a07dc3,
0x197b0210a0734f, 0x490bcbabdeae181dc3, 0x1370843efaf3ab867f7dc3, 0x197b010a066dc3, 0x4767dc8505d7dc4, 0xe9d92908a1a1dc5, 0x1d033a955573a4a9777dc6, 0x197b010a017dc7,
0x17fb25c6001dc8, 0x237dd46ab87ba5dc9, 0x3ba14ee845b246dca, 0xca9d80e9207dcb, 0xcbd80e9207960, 0x197b010a07960, 0x4d5c2990aac85570ce6c2a, 0x26ae14c975e7570ce6c2a,
0x17b0210a07197, 0xbd8990a07d2a, 0x17703eed5573ab869777dae, 0x17b010a07b0f, 0x11edda150c89b1c7c2a, 0x2d548f321eb547dae, 0x1b010a066db2, 0x15776a8ed7461ab869d5adb5,
0x11d810850d57d85, 0x15357d0aeaaee855716e2c2a, 0x23b0210a017c2a, 0x6d742abf9427ac5c, 0x23b0210a07d5d, 0x23b010a07d85, 0x1351aacaeccae85b0c157db7, 0x921991bf54081dc4,
0x2b3e005d7cbe779fe, 0x1dd0a75554c1ab9fae2dc6, 0xd81990a0179fe, 0x1b0210a0179fe, 0x1b0210a077b0, 0x1b010a07973, 0x1370bd800f61c2a, 0xd8f2370026027,
0x197b0100e6017, 0x470b42a10b09c7027, 0x8d2ee595240fe460ffd59, 0x1fb0100e6d5d, 0x1d5d05ed5664559154157db7, 0xd8eb00e6d4e, 0x1b0100e6db7, 0x3aba0bdae81970d25dc3,
0xcbd8f610057d0d, 0x197b1ec2001dc6, 0x11d8ae700157dc9, 0xbd8f230057dcb, 0x197b1d6001da8, 0x197b0210057c10, 0x32f604200134f, 0x26e10652040821cf4,
0x2a6e1065df41bb869d7cf4, 0x32f60200134f, 0x400018ec758c0f57cf4, 0x26000000581d0d, 0xafd8eb00157cf4, 0x2a77a117645d2876e2d14, 0x1535184ffa35e943b777dc6, 0xa9de842f6bb36b5970c32e31bea,
0xafd8eb0057bea, 0xa54d0a40957dc6, 0xfd8eb0057dc9, 0x3f6020060dcc, 0x2bf6020021027, 0x2a6a30a83a6eb81b777c5d, 0x2bf602001bea, 0x12c52c801c16c5d,
0x3f6020021027, 0x5df575764ae1df770f6e21e4, 0x3f6020011e4, 0xd8eb0057968, 0x3aba08574cab915525bea, 0x1b0100157bea, 0x1b010057c5d, 0x3602001cf4,
0x740bef807f7d14, 0x129401f26dae, 0xbab8d005f7dc3, 0xe811f8065f7dc8, 0x32e37c1e9f7dc9, 0xdbc850063f7dcb, 0x5c6f807f7dcb, 0xeda7dec0801dcc,
0x2637acbbd0157a86, 0x1558c0f555b92, 0x65552b755591af65eaee355adcd, 0x10964fed001dce, 0x6555257755d1af65eaee357dcd, 0xaa98df61786f5d9f7dcd, 0x2aaa606c20f5d9f7dcd, 0x5554c0d841ea5f7dcf,
0x4d1abec8db72f7b1aefadd0, 0x754b217b5d1b6e5ef635d1dd0, 0xaa98df61786f7b9f7a86, 0x5554c0d841e19f7a86, 0x4e7c136e07dd0, 0x168aa2bd9bad8f57dd1, 0x8f42ea84d57dd2, 0x5554c0d841e9f7a86,
0x2aaaab630bcbec8218b26d5e, 0xcaaa9c817b2b69f7f7dcf, 0xe80948ab2150fdd1, 0x3a6065f42acbd9741dd3, 0x5554c0ac05e9f7d5e, 0x5554c0ac1e9f7dcf, 0x16bc91dd3, 0x3ea0d5d6494aeafdd4,
0xaab5426b6ab259de19f7dd5, 0xaaab542f6ab259de19f7dd5, 0x11a4950fdd6, 0x124fea1dd6494aeafdd7, 0x83b45683d5a0079b, 0x55aaaf72ba6af2f5481081d02dd8, 0x5f546f21557970d52bb2aaab97995959f7dd8, 0x82aaa965436905406dd9,
0xaab81b991d7275d9f7dcd, 0x15570373203275d9f7dcd, 0x74c01afdd8, 0x15570373202f5d9f7dcd, 0x1d02724126dda, 0x555c0d8405e19f7dcd, 0x555c0d841e19f7dd5, 0x555c0ac1e19f7dd7,
0x67c1361c9518e9, 0x139c7a78dd2e3f951ddb, 0x11fd46aaa84a1d1c676ddc, 0x82cab542720ad04ddd, 0x8000182ef2ad53f3557555afdddb5c93dde, 0x100001604294801ddf, 0x1055556a84d54004de0, 0x555c0d8405e9f7dcd,
0x555c0d841e9f7a86, 0xa52150fdd5, 0x5e33fd6dc7b5d1ddb, 0x17192950fddc, 0x43ae9c8ca0aa8ed04de1, 0x2aae05678de9f7ddb, 0xaaaa9e8c212abab6f97f7de2, 0x555c0ac05e9f7d5e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked23 : checkPacket oracle packet23 state23.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state24 : {s : Snap // s = advance oracle packet23 state23.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet24 : List Nat := [
0x32eb65cafde83de2, 0x555c0ac1e9f7d5e, 0x5dc0d842ac817f79f3, 0x65c0d841e9f79f3, 0x65c0ac1e9f7dcf, 0x32a94804081dd7, 0x159f185ed40df9f7dd4, 0x150a033c257de3,
0x9a17b5d0a68421de4, 0x2b3e30bdae8027f7dd4, 0x2b3e30bcb81bf26de5, 0xa921039617f7de6, 0xa8a179728124257de7, 0x1529421224e6de8, 0xcb815807f7dd4, 0x320f1c895591de5,
0x12400038460cc83de9, 0x40036403acc86d6dea, 0x1001641574795505deb, 0x295594c843c102dec, 0x1055554aa840d64102ded, 0xcbc97be168de19f7dee, 0xcbc97be13de19f73d9, 0x75327ea0210a86a7d1dee,
0x25d8595355f70fe5566565d5fcffd42def, 0x9e4c01a8d591df0, 0x8fd0ba1e4a24230667c4df1, 0x65c2c1e19f73d9, 0x467078e414aacafde5, 0x20007213a1accaaa87def, 0xd8255edbb2e02ec82a82df0, 0x820d592bd52075545ac83df2,
0x100195c66aa903aaa2d64c6e372df2, 0x15571611e46fbff7df0, 0x116a339422d657735eafdf2, 0x100b92ae41276472e83df3, 0x2a35564ab9049959f0c8575ca6df4, 0x2aae2c23c81bff778c, 0xcaf8615d1e5d647b7f7df0, 0x1d0263786a105df2,
0x10677a77a85ba157df5, 0x82caa554262aa83452df6, 0x555c58479029f778c, 0xa8a37492a630157df6, 0xbd2aad5908001df7, 0x11aaad2cae8a3d6426df8, 0x105d2aaa84c15006df9, 0x96d5552aaa865745f25556426dfa,
0x2aae2c278de9f7dcd, 0x555dc284f029f7df9, 0x3a0554ad3b59f7abbff9466dfa, 0x2aaa555509baaaebf95ded57fa92680, 0x555c3a84f029f7680, 0x22d653212a84705ba16dfa, 0x10b51aa99d79033a9902dfb, 0x555c584f029f7680,
0x171812950fa86, 0xeb4a63951e6e64ee6b57dcd, 0x5554fdf54ebac9ba844fd2d, 0x2aae163c8de9f7ddb, 0x1d027af2f2baaea897df9, 0x105592ca840d5a00dfa, 0xb407521935550950cacdbab744dfb, 0x555c2c79029f778c,
0x2a28dddd649719e4357ddb, 0x5454a437728f57ded, 0x155152eeb24b8defa150fddb, 0x2a2a5dd64677082ed57ded, 0x15b06efa529c7e9f7a37, 0x7cd34a150c82c52df9, 0x82ea554207a9902dfb, 0x555c2cf029f7680,
0x107c84ad51fbad92a37, 0x5555ab6e6ea6fa1aac2f29f36ded, 0x275552ca86577d52a3b142192dfc, 0x229d554e6d55433ba5f927646dfd, 0x3a4cce965421c8664900dfe, 0x4eaaa736aaa1959d39b7955256646dfd, 0x3a4ccac965421c8654d00dff, 0x5555ab6f2a6fa1aac2f29f36ded,
0x3a04c7ab91acc8957dfd, 0x5555ab6f2a6fa1aacf29f36ded, 0xaa82b7ea6faa11fd8d46ab932dff, 0x5555ab6e6ea6eb21a8dc7f2f932dff, 0x5555ab6f2a6fa1aa47e9f36dff, 0x2dd48de0faabadc8108f5fe4dcf44e00, 0x555d552b2eb2aabd5486664216c47, 0x555c2c7129f778c,
0xa8a97186e908157c47, 0x45ab5642550807a16ded, 0xaaaf8c33ba4cae817f7dfa, 0x5554aaaa19d5955907a95df7ded, 0x1055554aa840c5054152dfc, 0x97f2b2a57c9529908c7f273ba6dff, 0x555c2c0da9f7ded, 0x555c2c1e9f7680,
0x56745948065f7807, 0x174812950fc49, 0x95201f6857d5e, 0x254bf543902ed55aded, 0xa9bf8c332ba493e37f7df1, 0x1537f186657541637f7ded, 0xbb9ef47a3cd8ee6b57dcd, 0x1b338ab2a5f3536e6dfa,
0x65c5841e9f79f3, 0x1295ed004dcd, 0xbb8f59db0fa9a76157dc7, 0x98cae03d3b857ded, 0x1df2d2a6ed908ba1593df1, 0x41bb837b9d143277d7f796a, 0x65c2c1e9f796a, 0x5556c6a1901265fd1dc7,
0x5557c6199080265f7dc7, 0x1555f1865238b5b9f7dc9, 0xc80f4abd5202df1, 0xaab8b08e01f7dc7, 0x151421224157dc9, 0x2b608ddd64e1a42ba157df0, 0xc825034c617f7df1, 0xaab85807f7df0,
0xcb85807f7017, 0x276ddfb5027ea503dd4, 0x13b6ecbdae8e38c326dd4, 0x1277c1006dfc, 0x13b6ecbdae8e24326dd4, 0x13bf5cbfe8e24326dd4, 0x13bf5cbfe8e2526dff, 0x40b53474854a00e00,
0x83492a172684e01, 0x1b018e0e675d52c21552954b36e02, 0xd9e01aa675d50a8d42155295542736e02, 0xc80e7a5e7f774ea7caaa9c56e03, 0x36780a5dd39b55d550793542d4e04, 0x361e85839aaadaeace8d5552ab7abeaaba736e03, 0x7c109687b320000e04, 0x4f901713aaaaa02ab3ab955503e04,
0x2eaeabee3951aaaa966c32a6aaba736e02, 0xbc0e36dd547d1aaaa554eb3e19f7e05, 0x43038db3555b54e8d5552ab7abeaaba736e03, 0x40e36dd547d1aaaa554eb3e19f7e03, 0x4380b8e3d555b16ab3ab955503e04, 0x5d5e47591aac96573e19f7e02, 0x4dc159d91214981afe03, 0x80818e5caf50fe04,
0x5da2a55416e903e05, 0x10015a05747d505e06, 0x200b5436895d1ca9667c4e07, 0x9205524611407a283e07, 0xbb83b755ffbd5f0875d5ed4fde542e05, 0x5d5e47955f09656e15d9f7e05, 0x4004aab41ea083e08, 0x49001dbaab6f54f57d53b42e09,
0x8c004aa86847aa1083e0a, 0x943dcec104b203e4ad6e0b, 0x252800dd54e6db2aa70cabe9d552954e0c, 0x8f4e7d21e2e82e0d, 0x4a05dd28f40000e0e, 0x8fd0ba0d6402e0f, 0x4a173aa016d6e10, 0xbabc8f2abe12c8e5c219f7e0a,
0x2018f43aa82aacc8e5755667c4e11, 0x803a3dbaab6f54f57d53a542e09, 0xbabaab6e557c215737553b7042e09, 0x8f43aa940aacc8e5755667c4e12, 0x2002554152f59483e13, 0x1001dd54d54a3955f0855e55dd54e52954e0c, 0x2702ec0b3aa016d6e10, 0x128147babcd942a755d19ad4dcdcc3254d52,
0xbabc8eb2be12cace19f7d52, 0x175791d657c2590219f79e7, 0x55c2c71219f79e7, 0x3207555d52, 0x809879554aae96ababae903dee, 0x64cea65daaac8cec2aba7a7555199, 0x2909fcd54a30faacc8d2ab327ba6e02, 0x55c2c7129f7199,
0x403cab81b4aeaf78c, 0x9ba9326b6bb2d50e19f79e7, 0x9bab765ed74550e19f778c, 0x3a06642487bff79e7, 0x8135b5d95b87bff7e02, 0x1375f5c857490e19f778c, 0x55c5841e9f778c, 0x47eab4ba6eb32a10caf9326e03,
0x85ab4befb250ca879f7e03, 0x9baf8e67df490e19f7e03, 0x55c2c5169f7e05, 0x55c2c1e9f7199, 0xeb4a0a36491e03, 0xab4a1a16491e07, 0x657c610401f9f7e09, 0x1d6a8414681e0a,
0x19554a84ba14aa53f7f7df1, 0x65552b325d1fcd3f7f7e0c, 0x49dffd0aa12421e0e, 0xcaaa5664ba14a93f7f7df1, 0x495997f593657ef542157de2, 0xcaaa5664ba14d3f7f7de2, 0xab85807f7de2, 0x12543b2a15096abaab3a6df1,
0x1010a543b2b2593d565526e09, 0x56402acce83d00e0c, 0x1240aa0c80c5004e10, 0x8154bb2a32922e806e10, 0x40fd6a8400ca6e10, 0x204d6ede6c2a4357e11, 0x10342950bbaaaccec9eab2abb26e09, 0x3aa9509fabbc8aab55d5d9f7e09,
0x5c2c51619f7dd4, 0x9abfae5ff432c69f7e02, 0x5c2c34619f7e09, 0x277ffb2ffa1bdf7e6e13, 0x5c2c1e19f7e14, 0x100b2a15994af945fe15, 0x9c0b1accacca56d4b2f50fe16, 0x5c2c5169f7dd4,
0x2b22b9e5afe157e05, 0x2000210941e1283e17, 0x3600425de65dc0caaeaaafc86f57e18, 0x82abbc82aaaacaaa8ebe9f7e19, 0x5c2c3469f7e02, 0x276b7eb32ffa19255f7f7dff, 0x5c2c1e9f79e7, 0x3a05ff64d50a8726dff]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkPacket oracle packet24 state24.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state25 : {s : Snap // s = advance oracle packet24 state24.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet25 : List Nat := [
0x755257fd958d25979f7dff, 0x1197e381431e02, 0x864afe905e0e, 0x95e46d0e94a7fd1e13, 0x755257fd92b965979f7dff, 0xae4aff21283e13, 0x5df43b2ffa18ff9f7dff, 0x2900de5b5f4b0eaabb9d42be3fe13,
0xa80e85d0002a14e4ae19, 0xa55416f500007e1a, 0x5c2e405439f7e13, 0x113e957e1b, 0x3af2577aeafe1c, 0x1000016a06d40ae1d, 0x2e16e2e479f7e1e, 0x6cf6c3aacc8cecfd42bf26e1f,
0x99d43a846aaaf6b32bf26e20, 0x20000577475481e21, 0x14892de2bdfda95567d5555656d52afe7b24ae22, 0x5c2c25439f7e09, 0x5c2c2479f7e09, 0x66409559901c2e13, 0x203a1747b448460cc83e1f, 0x1374bbd990ecf6d43a8472aff33eb26e20,
0x40742e9e1006a14e6e19, 0x13a80d550eda1c2d6c86e22, 0x5c2c0f9f7dff, 0x7cc5dfd12129421e13, 0x5c2c064ff7e05, 0x5c2c24ff7d50, 0x10a77ff40b250aaefe09, 0xb85807f7e09,
0x92a00b97fe14, 0xac2a8497b50fe19, 0x20001b323adbd8435082957e20, 0x216127bff7e20, 0x42c241ff7e23, 0x2ae1d751ac51772150fe24, 0x1338a114234217b0, 0x175000ed7e25,
0x205628bbff7e24, 0x9a1e2866fe26, 0x2160fbff7e27, 0x42c09ff7e28, 0x1570ebae92590d2fa150fe29, 0x2e675ac50afbf421e2a, 0x40ac5169f7e24, 0x4a1c514e9f7e2a,
0x5c14514e9f773d, 0x42c514e9f7e2a, 0xab875d7652297d2fa150fe2b, 0x49900cfea477e2c, 0x100f5083c216e2d, 0x42c5169f7d81, 0x2a71aebac31ae3f7e2b, 0x4000066b71d8195ba57e2e,
0xc9afe02c21e2f, 0x26e0bbc24e9f7e30, 0x2eb655d3708d508d7e31, 0x2e3bc24e9f7dfa, 0x11a9760037e30, 0x26bc24e9f7e32, 0x3325d8195ba57e2e, 0x80001aeb54ed575c9384f36157e33,
0x5c1424e9f773d, 0x100214aa87528100df5, 0x83290e0ae550fdfa, 0x42c24e9f773d, 0x20001648644801e2a, 0x42c1e9f7e2b, 0xa9c61019e17f7e32, 0x54e30bac015d7f7de7,
0x2a71aeca4509aad57e33, 0x9c9afa02a12421e2f, 0x65ccb0052a3f7e34, 0x42c24ff773d, 0x85807f7de7, 0xe817df00150fe2e, 0x32ed2ac24eba350f2da, 0x3a1fbef808f70f7c3,
0x740a846ee30893bd7d14, 0xac827eeb778bf3b770fe33, 0x2b3a50a86fa053bd0fe34, 0x49019ff64afe35, 0x1573c9bd56776c353abaeeeafe36, 0x86a01aaaa67550da43aaa1ca9c8212e37, 0x2aa6b36ab54ae85eab2a73677b2e38, 0x32ed2ac61ceba70fe36,
0x32ed2ac24eba70f2da, 0x3a05d61765ad50fe36, 0x65da55849c270f2da, 0x3be1be80dbdf0e38, 0x740a87a328cfd7e39, 0xaaaab54205a9644e3a, 0x159f185d61275db95f0e3b, 0x2b3e30bac24e1b95f0e3b,
0x15902ffa28a7f3b7755d14, 0x159042ffa1275db77f0706, 0x65da55849c277d14, 0xa412150fe3c, 0x6540946ee308959d7e3d, 0xac82150ebbee8b5f9d0fe3e, 0x2b2085c1d08e7f59777e3f, 0x2b2085d61275f9d0fe3e,
0x40ff5c12e5d7e40, 0x43bba04e399555e41, 0x65da558a29c77e42, 0x65da55849c77e42, 0x1d02fbe07dedbfe43, 0x1590547eb2127b0caccfe36, 0x159f1aebac24e1bd0fe34, 0x159f1aebac24e1bd7706,
0xef9f5d628a7f59d7e34, 0xcb815849c77706, 0x159f185f7c0fbd7e34, 0x204d5736152b957e36, 0x1d6986591556c35dd93e3b, 0x54a502956c35dd93e3d, 0xaaaa95554216d06e3e, 0x5ae0eaaa72a339739b599953b7655456e3f,
0x2aaa72a339735fd9953927754e53e41, 0x567c67e6ab91e95db950fe42, 0x80001eaaa95509adaecea543555d3a9ffe43, 0x155556a8415503502e44, 0x2aae70dd66566642beb2373a9dafb20, 0x65da155c81c2350fa37, 0x3a054fde15361950fb20, 0x55552aa15b75995908f3ab2757e42,
0x65da55c81c2350fa37, 0x65da5583c2350fa37, 0x200002c0afec07d7e2e, 0x567c67e6ab91e95db770fe3b, 0xacf8cfcd5723d21b770fca9, 0x159f0d4ed56d361194a177e3b, 0x159f0d4fde1521b770fe3b, 0xacf8cfdd723d21b770fca9,
0x65da5583c270f2da, 0x2a71a80ab61aeeccf7c3, 0x5540c002aaa82ca9, 0xacf8d74d5723d21bd0f152, 0x567cfaa7fa0e90deccf7c3, 0xcb81583c270f152, 0x2aab7eaa135b5d7fa86aaba753d02da, 0x2ab2555094ab20d555275367c3,
0x8ce07d9003ab20, 0x155539f90ecaccacc8657d652d6df7, 0x1555bf5509afeecd92aaaaaba753d07c3, 0x65da15583c23572da, 0xaab4a6bfa50bdf7777c3, 0x100003d556c6aba6b6ba54a86aaba753d0a37, 0x65cd5583c2772da, 0x1df1854fde308bbd77c3,
0x2a65198f5764f24277a37, 0xacf8cc7ab2b2b675738c27f09fc, 0x159f1854d7361521bdf09fa, 0x159f1854d723d21bdf09fa, 0xef8c2a7fafa1521bdf0630, 0x155054a52a57554eb3bd735f, 0xcb81583c277152, 0x2b3e19aac1d239d735f,
0x3a1757c30b5aa57630, 0x1768c3b36286fc6579c3, 0xcb8158c34779c3, 0x1973c2b32b276a46579ce, 0x1070a95543aae80a9fa, 0x32e785665641a46579ce, 0x1973c2b3b276a46579ce, 0xcb81583c7735f,
0x363505b8bbd7706, 0x271afa5c6e1512a6b7885, 0x138d74d6cfc09f61d7885, 0x10000938d426eb6ed50aec82d5a9c3, 0x100009db1aee8ff2b2094259fc, 0xe9c9c33e9f9591861d79fc, 0x80004ed8d40ab20943aa37, 0x7c0ef83c277885,
0x4000a30f6c6a008fcaf4a9fc, 0x1000007a72705fec3186d369fc, 0x2a0b33fe150b86ba5b1e, 0xcbc0dd900c4b26, 0xa555415085764a7ab44d14, 0x27041047e80ad69, 0x5566c6ba15599d90abc361f6b1e, 0xa92e1e7d7d7b,
0x7cd5583c277b1e, 0x15709c27fbe1a4e1bd5adcf, 0x40002d541908001df7, 0xf81583c277152, 0x80004ed8d4011f845a885, 0x2f268dde6ec0c65369fb, 0x157500690936a37, 0x7cd5583c779fb,
0x666c6a1d5ddd0275bdd7d14, 0x24ab49187ceda95dcf, 0x2aa12a84ec213b639d55e33, 0x554c23509d8424e39d7d14, 0x2ae11aea9d8424e39d7e33, 0x2ae11aea9ac24e39d7e34, 0x15243c506e36, 0x8ce138dc05697e38,
0x2aa611aea9d841e39d7d14, 0x86c73b0fa9d437ff9d5ae38, 0x2ae11aea9d841e39d7e33, 0x55553a150a9643a9546e3b, 0xf81583c77e33, 0x83b45683c12e34, 0x815956a8415503502e3b, 0x65552b326b612875995dbd7e3f,
0x1375569bc9ad841e421bd7e3f, 0x21d479487dbd7e40, 0x803a96416d4e41, 0x13755b19bc9aac3c21bd7e3f, 0x64cd5583c277e3f, 0x56cfa54e9b85401e42, 0x6cd5583c277e3f, 0x1f0010c941c56e42,
0x4d5583c2779c7, 0x8008d655555652b6b3b2f536e16, 0x4d5583c779c7, 0x4ed45953b083c365e16, 0x276a2ca9ac1e1bd7e16, 0x3be30a9d845161bd77c3, 0x195b51cca9d841e1bd7e3f, 0x40ec2f270e7d7e43]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked25 : checkPacket oracle packet25 state25.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state26 : {s : Snap // s = advance oracle packet25 state25.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet26 : List Nat := [
0x15d39f9d52a9641aae942e44, 0x13bf1cca9ac1e1bd7e16, 0x81583c77e16, 0xacf8c26f7e174fbd7d5e, 0xaed8c26f2bb2d2c21bd7e3f, 0x201d543aaa82e45, 0x654cdf08a2c277e46, 0xe8131e86a2565e47,
0xe8131ec283d7e48, 0x1593784df74a60521bd36e3d, 0x1593784de57640e1bd7e3d, 0x46be7a95a1d7e49, 0x65cdf083c277d5e, 0x654cd783c277e46, 0x12c50e853e49, 0x65cd783c2772da,
0xaed8d766c0f4fbd73d9, 0x7cdf08a2c2778c6, 0x11e86a2565d5e, 0x7cd783c2772da, 0x1000029c80f6e07b1e, 0x177f0cfcfc617819d7e3f, 0x5c0caa867740276e47, 0x2fed5194dd7a12,
0x200016ee6f9ff8046579c7, 0xab40bd7a12, 0x80005d983553f143a041e4a, 0x263318007b1e4b, 0x800049dc98d7dd5423f31abd5ae4c, 0x400024ee4c6a537c608a3ae4d, 0x7cd0f83c779c7, 0x3a04fd741e39d7e4c,
0x3a6ff78c62c779fc, 0x1d143a286c5002c91, 0xbd52b32950d85d55c2e5ea82e4e, 0xaa9bd8d74de5765dc3baeb2b2a3f77e4e, 0x1577b1ae9bcaecbb87754f754657e4e, 0x74cdf08a2c778c6, 0x76c6ba6fba30bee89d79fc, 0x74cdf083c778c6,
0x7cdf083c77e4e, 0x2aa0dd22ca85dbe57e4f, 0x265184ddd693cbd7e50, 0x92a19dd55d0eabaaaf55e51, 0x2a6eb6309bbb9dcedbe9e575437e46, 0x1595b184dddf641c239d7e46, 0x5541ba4595087e57e4f, 0x10cae5c1e50,
0xaec85433bab33a5a95454e52, 0x2aa2a8657656643a95544e52, 0x15375b18654df7c04239d7e52, 0x80a5454a8b502e53, 0x41a8aa1375d9d94e8d765465e54, 0x803a542a16af7e55, 0x15375b184dd677554332a7d9f9d5587c, 0x1595b184dddf43c239d787c,
0x74cd783c777b2, 0xac9ad432efbed0a39d787c, 0x1593d184dddf41e39d7919, 0x7cd783c779fb, 0x1d192a338545cc81573fd0fd44, 0x2aaad50aaaa8f02ae1d793b, 0x2b3e30aac85161bd7d44, 0x3a4cce965421c8426490d73,
0x2b3e30aaa45161bd7de5, 0xf858a2c277152, 0xac82155b007d72da, 0x2aabe30aaaa8f02ae1d793b, 0x362e4d554274b366faaa72aaab793c, 0x1172f23ac9e557ca9fdfd7011, 0x82aaa96542169054687a, 0x65e47593caaf9be39d7011,
0x65c587ce2c77011, 0x1555f1855554178215f9d77cc, 0x49499c22e94b2572a803, 0xaaaa956420f29902918, 0x101d04ba0bc102921, 0x82aaa965436900545493b, 0xcb8b08a2c777cc, 0x564f461977df38b5f9d787c,
0x8595502a1481d46919, 0xaafeb8555df42a3f5554493c, 0xaaab542b6ea95246bab3e59ce, 0xaaaa9cdaaa8542d001ab6, 0xaaa9ad42aaefa72eaa2d555555c3011d, 0xcb858a2c7711d, 0x7c59f8a2c7787c, 0x22d55425595072b33ae5b557dbf782,
0x45ca9cb9877e874feaa3d7782, 0x3e3f7cf60477782, 0xa9cb987585f41ff59775580f, 0xaa9aeebaeaaeef80855522812, 0x55d56a155ddf017b5bdd7813, 0x7c587ce2c77011, 0xf8b08a2c77011, 0xf858a2c77152,
0x151bbbe51e86e1d7782, 0x1555502b2bbe151aa7d780f, 0xaaa98b083c7780f, 0x94d0ea36c2587c, 0x2b571a14a8b55d59386af5a93c, 0x190b87bcfbaf6e6665d4155b97d6f948, 0x191af810a9cfa43e1d5b0556d54655bf, 0xca98b083d4375bf,
0xca98b083c775bf, 0x2b26b50aac8431aae1d7646, 0x4d554fdf54ac87e1bd7803, 0x4006c9aaa8eaaa7955d59021bd7803, 0xaa82496af95fb7bd786f, 0xaaaab542ba0e40493c, 0x82aaab5425a9541452951, 0x2009d69ba1ece87983,
0x40ea06d54d55477acaaaaaaa84feea6a3f951, 0x81d477e8c3aaaa96f665646d49ce, 0x1055556a840d54049d0, 0x102aaad4aaaaa94eaa0ac7d14, 0x20326aaa3ac8d555667edc3eead7951, 0x924a5565211ddaaa84aeaaaaa8eb6eae3f9ce, 0xc9ac8eb279509feea1d7614, 0x193591d64f2a11aea1d7614,
0x65c5841f6d7614, 0x5544aa837487e555803, 0xcb8b083c777cc, 0xcb8583c772da, 0x10751aa1d540486f, 0x20214a85420750292e, 0x420aa4840d406951, 0x2b263f41f6d796a,
0x150b3600379ce, 0x2ab3290aacc8e958c659dc, 0x206ab205564ff0cad469f3, 0x981aaca5432a7959d5b5a86522d14, 0x1d0ba0a842c1502d30, 0x10e0a6840e4502d44, 0xac9875083c7796a, 0xac98b083c77361,
0x3b255d91636c2580f, 0x103abd796a, 0x4eec6bb327e18f4ad9d79dc, 0x54eec6baaaaa11f9bcb72f7119, 0xaec98d75575fa196e46d14, 0xe98b083c77119, 0x1575d1aeaaa431abd7361, 0xf8583c77119,
0x64c6f8a2c77361, 0x74098f461e89d75bf, 0x21935852156493fd7812, 0x64c3945176d7813, 0xa9bae98e64baaba108e55a1778c6, 0xa9baad8e64baaba108e55a1778c6, 0x64c2c5176d78c6, 0xe855956a8400e44d02,
0x219d65742b332beea13e56655544d02, 0x15caac8566657dfdcf95559555fd7d73, 0x655642b326fba16b32aa3d7d02, 0xac82a1d0a5a9644d73, 0x665d7d432a63eb7d56555544dd9, 0xa9bf8d426ea4d92aa555fd7de5, 0x210214a80b502e12, 0xc9858a2c77361,
0x8f402ece807d02, 0x17b80692807de5, 0x1f9485aa1933aae8aaf2aa177bd7e31, 0xeac98e66522ead4361d7e31, 0x135426a84b502e35, 0x100752943d4d0e3b, 0x8f35426ea63d0746a557dd7e46, 0xca855d6a8400d544e4e,
0x2bba15993753d71372b2ab23d7292, 0xeac85664dd4c6246b3323d7292, 0x9858a2c77292, 0x14ef8005e31, 0x54a5f797dc25e3b, 0x77cbe3f185e5fdbd7e46, 0x199b5eccfe4e, 0x9eb764afe51,
0x42f1acaacf94b5f577bd5ae52, 0xe855956a840e404e54, 0x7d721f72961097d219e674a92fe56, 0x15c86d5f6458764735d09f54eaed7e06, 0x3ae6ec987647b55dd04aaed7199, 0x4ad2caaa5425a964142e54, 0x8f931471a7d3eaee778c6, 0x64dc09403f6e77199,
0x1956a55dceea1948f566f4beef661d, 0x80009640b5d91c28c6, 0x248155a9535751badbca6d565566f4beef661d, 0x24878f535751badbca5d5565566f42beee99261d, 0x201c77f9ccec932abaaabe105b68, 0x1001d54a84b5002e06, 0x1b31471a7d3eaee7761d, 0x36628e348feaee7761d,
0x7490ae85512ba58c6, 0x4dc09403f6e7761d, 0x10c9ac293df493fd794c, 0xef97c7e30bcbe7d797f, 0x4dc09403f6d7811, 0x4c39403f6d794c, 0x64dc094f036e77b65, 0x17016a0403c2b68,
0x11e863d0000c56e18, 0x19597ad9dc800e5541a9c2e3f, 0x64dc0941f6e77199, 0xe811f8cf551c2813, 0x98084d9ca80aacaacca8215dbd79db, 0x361ec7ecb495d09f542ea7d794b, 0x40004a13a1eaaea85b65, 0x4dc094b0b6e77199,
0x10c9ac2bb26cac921d761d, 0x10c9ac2bb21dce921d761d, 0x4dc0941f6d7199, 0x195571a874a610c8a15dbd7812, 0xa43786e7e5813, 0x32aae350ca943342ae1d7812, 0x4042d55c6a1d50daaeacde9ed494b, 0x333b20f364a4b203e4ad69db,
0x118098cdd377554c366b749db, 0x4c3941f6d7812, 0x9b81296147794c, 0xf8035021fa2829db, 0x2e51dca0038200b67, 0x5c1554e7d32ab550d8beaa3d0fb67, 0x46a8d51611407a283360, 0x1756add5af5d9549ba1b959319c4e0b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked26 : checkPacket oracle packet26 state26.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state27 : {s : Snap // s = advance oracle packet26 state26.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet27 : List Nat := [
0x4dc0944a7c77e18, 0x9b812807c77811, 0x8775132ab2150ea8e5549285546989, 0x21dd43ba8b08a137a05360, 0x9b81283c77199, 0xc987994a8542007811, 0x987283c77199, 0x98583c77811,
0x6c9f90542166c82866, 0x203075f51bfa7c77866, 0x49d0949b926c594c, 0x9e0722cf54e97eaa575aaabd7989, 0x3e5bba9eb2175939adcec9c82a0e, 0x8728c6e14777fe, 0x8728c62c777fe, 0x87508a2c77011,
0x177df1d54a6a9bd7866, 0x26ea7232ca97554d5833989, 0x13b35accca98ca170abd7989, 0x9d9ad66654c6509bebd7810, 0x13b391e54c7ee16bd7866, 0x26ea7232ca97555255849ed, 0x33e7d53b9f9751f2aae1db2a0e, 0x404d9d3643c86b67,
0x8728a2c77011, 0xeb7664ef463161bd77fe, 0x4ab2094155005810, 0xe9c8d664dcef4a3f427794c, 0x12775d41002989, 0xe9ad65555ef75542d5a8421ac, 0xa8d535405a829ed, 0x858a2c77152,
0x4075a9d54826c21ac, 0x1956eecaaa4f22ec21ac, 0x4075a9d6806d47fe, 0xcab77655554271a985bd794c, 0x564ae7acaecad98a1bd0fa0e, 0x25282404dd4c2eab32ba7590b9fcf81d4b67, 0x1001eac8f2a7590cfc95d543354d3d, 0x1001e80174856c13fd4a,
0x544ca9664075aa15d1a410aea8422d6b, 0x872891d437a0e, 0x10081eac8fa759384dd5656c17790d3d, 0x80a4cae41432b5955059e8, 0x75647951aaccccf9b856c77428d, 0x15301c04dd4c36b32ba7590cf9bf841d478c, 0x1f0332add516aab20ad49e8, 0x4394bf1c771ac,
0x2a596ab764fa28d, 0xcaa556556555767d5575f7daa95477b, 0x75641556666e5655564eb7478c, 0x872891c771ac, 0x32ad555555950720542d9077b, 0x9ae6ce800378c, 0x101954aacaaae97320542d9078c, 0xcab56555654b991d5d42d478c,
0x27601554e5c55194c, 0x40eccab57540e4094129ea, 0x1b0f2ad5d516ab3aa0a84129f2, 0x10f64940b0a82a0e, 0x40655ab2aaba5ccea85d6c2f3534, 0x743cad8d4ed41eac8eaa73a1f31e1, 0xcab565556543999d53ad84221e1, 0x819956acaa875559174ad4534,
0x1956aaaaaaca8392d5c2d456e, 0x80caa55655574b9917542d4646, 0xcab56555654b9915d5c2d4534, 0x54190125420750aea8256e, 0x83cab543aa1caacea85755742256e, 0x32ad5955959df2ce921bd7614, 0x6542caaa815b572d80a646, 0x87283c77011,
0x8583c77199, 0x2ab2955d0631b21d71ac, 0x54194a84ad0fb8171e1, 0x2a71ae84228dfbd71ac, 0x155306108c6e0a8c2571e1, 0xaa983084631d4619d71e1, 0x2bad084231bb87c39d7534, 0x54e353b084631a9d71e1,
0x549684a770f8657534, 0xaa93a109423a8c25756e, 0x423422a9b87dea57614, 0x54e353b08451a9d71e1, 0x170d56382c3156e, 0x2aab1c04aaf776, 0x542f8ca697425777b, 0x5c235df180829d95178c,
0x10b140171ac, 0x32084aa59e1fbd778c, 0xaaabaa407546fef7321d7812, 0x13e9407e8020a94c, 0xcb8b08c1a77812, 0x65e418613c219d76fe, 0x2aa096765431a94a67d771782, 0x23556cbd52aa84b55d5d4c95469d8,
0xb80b2941fa5029e8, 0x7d2bf4802c4845ac, 0x153ed56cb5954acc96aab2067546862, 0x197161180375ac, 0x1555f184212f9e1fbd76fe, 0x159f184212f9e1fbd76fe, 0x159f184212f8ffbd7782, 0x197161008576fe,
0x19716100576fe, 0x2b2087c29e1fbd7782, 0x159f187c618ffbd7782, 0x921f0a78432578c, 0x490fa80f9d778f, 0x1025d2fcd9a9d77cc, 0x155694ba5f1e19d7862, 0x1970b0057017,
0x5c59f81e7734f, 0x803823756d59081782, 0x4edab3215d1866da1fbd7862, 0xab8b08d6067792d, 0xab8b08da027794b, 0x49005375d0a855555647737751fc319d8, 0x32aa955d2d4b2274509e8, 0x100b2641e40c8109ea,
0xab8b08c1a7792d, 0xab8b081e7794b, 0x9db56642ba30c8e1fbd79d8, 0x2efeb90aefa86e74fbdd19d8, 0x5c58461b5e7d19e8, 0x5c58461b5e77862, 0x176bc37c86ea355fbea04f4509e8, 0x5c58463de779ea,
0x361ec7bf8609aaccaa8f554326e1773b19f2, 0xb8b08d20a77870, 0x5dfd7215d186e74fbdd19d8, 0x2002b7448460cc83b00, 0xb8b08c316779d8, 0x100055a0b32b6a0cca81b66, 0xb8b08c1a77812, 0x204ba5f90e9d78c6,
0xd93e7f692d, 0xeaa752ba5b5b297ce59d8, 0xeac8752ba5b5b508321d5a9e8, 0xbca5524595559ea, 0xbbe87642ba5ff0321d7b66, 0xb8b081e7734f, 0x15697c785fbd794b, 0xba6d36e0017b67,
0x10c876f5f43b245d7c19, 0xb8581e7794b, 0x19132b7c34, 0x25843d5d595069d55782, 0xb8b08d20b7782, 0x13ac07d55870, 0x19554a84211aed9413f9d7014, 0x1db955d57537dd9d77d6da5c6,
0xba877516bb2592574372b3aaa35fd5502f, 0x1001bba1741eacc4866cb2aabb679588d, 0x1b0f6001ca2848be, 0xba877516bb259255556556cdf42175f9555016, 0xb8b08cf057014, 0x1716118037016, 0x2d2825f950619d702f, 0xeaa7642ba5fb297ce5360,
0x171610057360, 0x2d2f8c390e19d702f, 0x540d853f9d75c6, 0x4290df43789d5561d, 0x756ff67df43b28267d76fe, 0x170b005702f, 0xaed8d7476274fbd76fe, 0x1570eb84a3d08cdfbd77d0,
0x15708d747d0c87fbd7862, 0xaed8d7427e17647bd73d9, 0x2ae11ae8421c87fbd73d9, 0x6c6a0b01bd76fe, 0x1316a0457862, 0xaedfaae84230da865321d7867, 0x9c6ba062ae4588d, 0x4584679e777d0,
0xeba87b43fbd5a812, 0x158d740ec769fbd7812, 0x5c3ae11e4a3a642591e, 0x8b081e773d9, 0x8581e77812, 0x1db1ae84fc611e8219d788d, 0x2ae1d70aa6e4a3a525942, 0x52aa0b705d79c3,
0xed8c325b92cb81999d79d8, 0x4dc4e8d2705735a, 0x55652abaabaf0c877b9d5562f, 0x98b08d2705735a, 0x8b08d2705762f, 0x1db1ae84fc6178219d77df, 0xc87cb6a35418be, 0x4c58461ec8d7867,
0x98b08c3d05767d, 0xab4bd7867, 0x86c67b5d19d437ff9d53a88d, 0x98b08cf05735a, 0x8b08cf05762f, 0x16ae84c5ca94a9d77d0, 0x363505b9a9d5a7df, 0x437eaba157ae6ed4aa5d788d,
0x17392e4308eed219d788d, 0x1316118601767d, 0x131611803788d, 0x116118037016, 0x89195a3a4325942, 0xed8d74212fcde8219d7534, 0x15db1ae8425f1e8219d7534, 0x131610105735a,
0x1d6ae8425f1d8619d77d0, 0x131610057125, 0x5a5d2f8f6529d77d0, 0x11610057360, 0xa5556e0807942, 0x10b005778f, 0xa98b08c62d267d0, 0x20964f951,
0xe8109f8c2f53419d8, 0x159f0c2ba33e4feae69f2, 0x74084230bdd3eae6b00, 0x54c58467bd267d7, 0xe810982bdd5283be0, 0xa98b08c3526be0, 0x1df18414681be6, 0x54c58461ec9e6bf5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkPacket oracle packet27 state27.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state28 : {s : Snap // s = advance oracle packet27 state27.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet28 : List Nat := [
0xe8084617bac2e4ac00, 0xa98b08cf0e6bf5, 0x153161180a6bf5, 0x1094714612fc00, 0xa98b08a2d26c40, 0x11b2e5352dcaa9e6bbf, 0xa98b080bd267d7, 0x54c59f83d26bbf,
0x2be0d74a99508aa12fc44, 0x159dea12421c5c, 0xa98b083d267d7, 0x3e308425f1e82b2ae6bbf, 0x3be308574a09baae6bbf, 0x42d5de9cb5505d01, 0x262c25fd5f04e6d0c, 0x554c2ca9357154e6d2e,
0x15316100e6bf5, 0x1592b46083c1d0c, 0x5fcab64ad2e, 0xaaa98e5436ea5931d8dd2b7616d3d, 0x2aaa59509aababd7ec6ff6f3616d3e, 0x654f5f42f61afb5d3eae16d3e, 0xe9ebe85ec231b5feae6d3e, 0x1953d7d084231b5eb6ae6d3d,
0x1d3d7d084231b5eb6ae6d3d, 0xffcb7565564b61cc216d4a, 0x5c584636bd2666e, 0x3a6785746314feae6d3a, 0xb8b08c62d2666e, 0x3a67857461cfeae69f2, 0xb8b08c35269f2, 0xe9e8610941508aae6c44,
0xf80f94c16e4a972, 0x15040c0eb33a0f65524ad3a, 0x41ca5055664b72094a16d3d, 0xaaae85436eba5087babee6d3a, 0xaaaa9cfaa84155005d3d, 0x8654e46a139394e5f27baa5d56d3e, 0x654f461084a13f54ba0d3a, 0xa9ce80e9b0c5d3e,
0xe9e8c2109422d4ba0d3a, 0xb8b08a2d266a1, 0xb8b083d267d7, 0x1716100e689f, 0xb95e5502458e9, 0x15306551421521972, 0xa98db5142066b0f, 0x54c6f8c39d26bbf,
0xa9858c39d26bbf, 0x1f265d544afcbd421bf5, 0xa9858c62d267d0, 0xa9858c3526972, 0x54b3a152accef8bb2a5dd2be0, 0xaaab4dd0d556656566c44, 0x2e05633e76d4a6d3a, 0x82ca9ad420ea994820d4a,
0x19533aa8552ab2efea5592a82027b, 0x1003a9465528664f, 0x5c0ac63176d26d4a, 0x55554e6d55422cbd200d6b, 0x4ae0f552805d74, 0x105d2aaa8400c1561eb, 0xb8158c629d26d83, 0xca99d542abb2abb3a1f28d60d84,
0x2e1631a776d2627b, 0x1074aa9436ca820c44, 0x5c2c634e9d2627b, 0xb858c629d2627b, 0x1d3d7d0bc8a30af86aae6126, 0x235642ac803d2757, 0x3a7a30f8c630d37fa0126, 0x23d65de1afbf41d4a,
0xac98f432eef1dbaadbc66d6b, 0xb858c62d26126, 0xb8158c39d26d3a, 0x32a6b50cb8c652f9d4ba0d6b, 0x200b1eb230d655566566d83, 0xb858c39d26bbf, 0xb858c3526972, 0x40b8d555675d5484219f2,
0x1d042ff2abfaa30aa42e69f2, 0x40a5664657d548421d3a, 0x3a085e5f47aa1aa42e69f2, 0x4d0ca55e5f681d6b, 0xead8c3efa3d1d53aae6d83, 0x85862ace6d84, 0x170b180a69f2, 0x5c6f849d2669b,
0x154ca8656576642ea05cc26a82, 0xb556fe00b0f, 0x9471432fd83, 0xb858a29d26a82, 0x92e35375950f8d575ed1fd88, 0xaa82a555952aaf8caf750fbf8ca, 0xb85849d2669b, 0x5c6f8d1668ca,
0xa9812ba822d26d35, 0x2ab27a3082aad52d86a4fd88, 0xb812ba822d26d35, 0x54c0fa9b9da4207d88, 0x2ab27afa10552d86a4fdb0, 0xb812b8a2d26d35, 0xb8158a2d26015, 0xb81583d266a1,
0x1706eeb253f0cdbc7a82, 0xb8583d2669b, 0x9a12acc9a54817d7, 0x400000d4e30827d76aa4e68ca, 0x1702b00e69e7, 0x654b20a93a4daa82, 0x170b00e6a82, 0x8b3f14206689f,
0x46f8a2d2689f, 0xa94d7e80a6d2a, 0x229c24fd35, 0xa9c6109f86353a0d88, 0x46f83d26d88, 0x2ae38ff4630a84557b2fdb5, 0x981b08a2d26c40, 0x56f4e010d36b64adb9,
0x55d74e010d3f64adb9, 0x8158c62d26bfc, 0x8158a2d26c40, 0xab8bd1e8c2066db5, 0x490cfd8c1ee6dc4, 0x8b08c62d2666e, 0x4a57baa895f067b0, 0x155505420aa81aa454dcb,
0x858c62d2666e, 0x858a2d2666e, 0x9c6a3fd18faa7f57b2f67c, 0x1538d75ff4611beae667c, 0x1538d75ff431beae6be0, 0x15708d76775f421766bfc, 0x2ae11ae974611beae667c, 0x8583d2667c,
0x54e35d051bb66be0, 0x271aeb83a1d3b66d81, 0x54e35d758c3a4fa0d81, 0x54e35d7584a4fa0d81, 0x10000035708d7677460d53aae67d7, 0x10b00e67d7, 0x567c61758c629d72608ca, 0x494c8299078209cc,
0x4f556942c2282bfc, 0x100132a13a1ece87d81, 0x11aeaaaa736aaa16cfe8022d84, 0x5554f467ead7d7773bc9955aa0d84, 0xab450d65db9, 0xaaa9e8c2ad7777d3bc9955aa0d84, 0x567c61758c629d7608ca, 0xe8172fd85065d84,
0x5554f46170ec61a5760dd4, 0x7d7f461a565ddd, 0x567c61758c62d7608ca, 0x2b3e30badfc27e8a0dd4, 0xca99d6392843203ddd, 0xaaaa965420aabe402dde, 0xaaaecca84ab2ab2a1761bd2de1, 0x554d4d51cce85a803e3,
0xaab9aa39145823e3, 0xaaaece854c733a10aa85d6b25802, 0x55576742a6399d08556f56b25802, 0xaaa9cdca854c732d0aa841596fd3b, 0x15553d7d0a9fe95754b7bbe4fd91, 0x55554f5e542a637fa96c7d6fdb0, 0x15570239145823e3, 0x155702b14582802,
0x9ba9811cce843203d3b, 0x197023914582015, 0x19702b14582015, 0xcb8df18c58235f, 0xaa983dd18c582361, 0xaaaa9cdca841550053e3, 0x82aaab54272034547d0, 0x23f42e8704b0152858ca,
0x15973eaa9a83ae553ae85ed26dfd0c, 0xaf86ab674ea87c65b75557f5fb32ad2f, 0xaab9af18d21182d0c, 0xaa8290f4652b541d2f, 0xaab9af18d2182d0c, 0x200265201eeaa87341, 0x820827939cc921b0eeaa8d1d3b, 0x1065554e46a72e6e675530ab9cebba4d465f,
0x5d554e46a7e6faaaaaa77298beb2565f, 0xaab9af18c58265f, 0x2a0308c261a07cd, 0xaa8290f532e05417d0, 0x105592ca8400d5a09f6, 0x2b2d032a82a387f3a8227b5, 0x554d4f0e9d6c6e1182d3b, 0x5541487a3f772d417d0,
0x155539b9509565554bbb2823e3, 0x15570b18d21823e3, 0x1555d9d2aeaa895f067d0, 0xbe955542af7aaa6abad77a820d0c, 0x5554e7d542abbaaa7233bbc594d0c, 0x155535a8557766c6537d18a07d0, 0x14bd4d0801820d2f, 0x2aaaa72350801820d3b,
0x20801bcaddca8554aaae1573bcaaf8a09f5, 0x2a70aa6b237f0a9bda80d3d, 0x1f53552d52a6b3ae53f518227b, 0x80255b2042b52c879f5, 0x410378203d5a282a10, 0xaab85af8ca518227b, 0x56526aaca6d4dd64dcb3f341, 0x15570b18ca518227b,
0xaaa9ad42abbaab633be8c5947d0, 0x8155355696fbadf0ba80342, 0x15570b18c918227b, 0x175552ca8554aaa653dffca820342, 0x15570b18c58227b, 0x1537fd70c9630e5eb25342, 0x1375306918c2306342, 0xcb9af18c582126,
0x56765aab2186a820342, 0x1970b18c582359, 0xaaa99af14582361, 0x2aabb32a19dd55d58f46be2f3e3, 0x2aabb32a19dd55d374c2b6a2f3e3, 0x208c124f7d0, 0x5557665426faee5374c2b6a2f3e3, 0x1555d99509bee9429578a03e3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked28 : checkPacket oracle packet28 state28.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state29 : {s : Snap // s = advance oracle packet28 state28.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet29 : List Nat := [
0x5554e46a1949448d4f60797, 0x877480a987e41a87a, 0x5554f46137494248d760599, 0x5554e46a137494a95aa82093b, 0xaab9af145823e3, 0xca98b6a914207599, 0x46f761fe12f65f, 0x555766542abba50a5747ea2f93b,
0x555766542abba50a556bea2f93b, 0x15570b1458227b, 0xca98df1458235f, 0x54dd6f5c33aee516bab6a2f599, 0x554550ca5666cd52820797, 0xaea5433bab3366a854f60802, 0xca99af14582361, 0x259925dd40caacd86599,
0x19d99590dd56f08c725599, 0xcb9af14582126, 0x19530b1458235f, 0xacf8edd544801361, 0x19d9d176cb951aac13e3, 0x1970b14582015, 0x775b3ebe4ae8ffa511d, 0x8642b326b2fa6e8d42a7b1f126,
0x77453d7786a304359, 0xbd4054aae80735f, 0x7402eaa8b504361, 0x20214a840b5023e3, 0x1007dd5559b3eda411f599, 0x800bebbecdfe8caa7b1f599, 0x170b14582015, 0x98df1458211d,
0x124000018494801126, 0x20000e92aca9afe8a2d7601c1, 0x2528aaab22746aadd2599, 0xa932015bc86430a797, 0x15d92aca9746324c2bbd2599, 0x137051491821c1, 0x54a3afe8aa19565599, 0x400000ca29bee8ce9b282797,
0x13705145821c1, 0x20000785a175b74d8141599, 0x10a5574d7f41feb25802, 0x2000006a4e9bee8ce1a856593b, 0x130b14582292, 0x2020016a93b, 0x800007b4554801946, 0x2b7667d3558a2d760960,
0x1b2f838209f7, 0xda640024fa05, 0xac76ea62c0cf60aca, 0x2b76155d533a8a2d760b1e, 0xade9c7fa2954235b596fbbf, 0x20e6b6ee50eaba34edac29, 0x55532abaa7eee50eabaaaea2fd0c, 0x2b76635d758a2d760b1e,
0x1b784dc48060bbf, 0x55532aba63df71fb2e4fc29, 0x9a9714582c29, 0x9af14582960, 0x2a592caaaaaeca4151ca820d0c, 0x10b054582d3d, 0x55532aba577f71fb2e4fd3e, 0x105714582c29,
0x8f2a9955d05ac6e4fd3e, 0x10b14582363, 0x42d09aac31beb25599, 0x40000136eefe51e9ba3a914, 0x15d931aea9ae5263d1360885, 0xe9b965704782885, 0x12743c16960, 0x1d0400775b1e,
0xe9b96570782d3d, 0xa9b96750782d76, 0x94a71aa810bc69352d91, 0xe9b96b0782872, 0x9b96b0782d76, 0x1302b0782599, 0xb4d7f431e9ba5d91, 0x170257047826a1,
0x4b205ddea3565d9e, 0x7ecc6baa62c0cf60aca, 0xb96570782db0, 0x2760800e0dcb, 0x131c92aa1336cd3eb25dcf, 0xaaaecc956423008a0dd4, 0x3a7661a99d7c3ad760dcf, 0x363990554274d9a565dd4,
0xb96b0782aca, 0xaaaa96542a49e404dcf, 0x102570782613, 0xcbc8d42550ab84a14a820616, 0x32f2350a865654e35760616, 0x1074aa9437558a06a1, 0x17f91a85432baee6ad7607b5, 0x102b0782613,
0x80000f537d31866e5d5e34725616, 0xbb87970782616, 0x9b87970782616, 0x420020891, 0x1000003d93184deed55e3472598a, 0x9b8e1f078298a, 0x9b87f07828e9, 0xfa89f078298a,
0x98df078211d, 0x200000624df76526e978298a, 0x54a509bebb8263576098a, 0xaf9e0802ad39d8, 0x2b59125d5a8a3545d21de, 0x2b3bb3aa6fa6aee95032b295d50b64, 0x159dd9d537d35769abff565a101de, 0xe9b8e9707821de,
0x74dc7bab47827aa, 0xe9b8f7505827b2, 0x153b35575dc7e63d1ec187d, 0xe9b8f7047827aa, 0xee833a01da080f, 0xe9b8f707821de, 0x2fba18dfd6f7aa, 0x9b8f70782616,
0x2000006514df74611beb257b2, 0x135e5fcd949291e40413c, 0x642e053baf66e67d4df3727f011, 0x1d37050782011, 0x1370550582015, 0x137051c48213c, 0x1481081f2b4dd3eeaaea855a8, 0x13705121a82335,
0x1370505a82335, 0x137050782015, 0x100001eab2e70cebb8c2f78213c, 0x1d3057078213c, 0x5f74611beb23a1c1, 0x15556a8577555f21778a01de, 0x74cf6a856d821de, 0xe99ed500d821de,
0x1d30b181d821de, 0x1d30b186821de, 0x400000d4509bfba982f782335, 0x1d30b0782011, 0x130b078213c, 0x7f46137486357601de, 0xb8f718682292, 0x170518682292,
0x17050782335, 0x4104130483a8909dc7342, 0x42d7c76d82342, 0x85af81d825a8, 0xa81f5655af, 0x10b18e1a82616, 0x10b18e382341, 0x10b18682292,
0x65e6e542abaee63f7be5d41341, 0x10b07821de, 0x852b3740725341, 0x10b1407342, 0x2605630003e1, 0x205630005a8, 0x1684ba5f5583ab25616, 0xad5c3ab427a6a1,
0x10000035db185ff494ab4325153, 0x214aff5544ab4323a7aa, 0x260560201153, 0x169fa53e1, 0x9e0863d3607aa, 0x10b194067b5, 0x21630007b7, 0x216001616,
0x57d67d01b26669, 0x426b3e836bc3267e3, 0x14bd40802180d, 0x250007e6872, 0x4c0e836bc3267e3, 0x134be542ad2ad8b2687c, 0x2761dc9542bc32687d, 0x23d561ee8542a3a85ab1885,
0x4c08f6bc3267e3, 0x4770bda4aa3c9f4187d, 0x5b6e17184aaa1539f42187d, 0x427638b554bdc6687d, 0x213b1c5ab5e9f787d, 0x4761a87acf86fa089f, 0x8f51a85c3537418ca, 0x1d35b6542631eb2ba168da,
0x4761a9c217c2fae68e8, 0x574ec35382f846e68e8, 0x427638f6bd2687d, 0x13023099c72c2189f, 0x84c08b56bd268e9, 0x15702a5c6e4a914, 0x15db1876557542195392691e, 0x1297248400e92931,
0x23e54150eca84a7843a19293c, 0x43e54251ebba14a93d, 0x574c08f6bd266bf, 0x84c08f6bd268e9, 0x2558d7d42ad0fa85a928ce, 0x2485dd642a152a87b6e693c, 0x1725774dd42b32a550f42b1948, 0xbb86ba6afa150a9555fb6eb193c,
0x8996e8403d0293c, 0x25355daa94abc6e68ce, 0x2605daa96bd26948, 0x2605dad6bd26948, 0x26f1faf83c0f972, 0x4c08f6bd26948, 0x40e817bd26976, 0x109df9cfd4b1acf8232f978,
0x133cfd4b1acf8326978, 0x981184bc326978, 0x98105bc3267e3, 0x2b2109f9dca8542e350cee698a, 0x42761abe84bd2687d, 0x213916e542a71a87b6e68e8, 0x4266abe84bd2687d, 0x2ba762cca85635902e68da,
0x2ba7629bca9635902e68e8, 0x427629bca9635902e68e8, 0x2e529fa854e3590e929e0, 0x84c0be84bd2687d, 0x10981184bd2687d, 0x981184bd268e8, 0x98105bd267e3, 0x11b8082197f7e3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked29 : checkPacket oracle packet29 state29.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state30 : {s : Snap // s = advance oracle packet29 state29.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet30 : List Nat := [
0x85a2ab8e1577838e9, 0x13b9fa283948, 0x10b42a150a94aaa5041976, 0x426b38c6aa9bca2f14c, 0x1302301d2614c, 0x103aa002689f, 0x1099faad0801976, 0x13020252689f,
0xde943633ea840a97d, 0x135756875642a152d743a69e0, 0x4fda7fba509ebb33ab19ee, 0x8b021021f269f5, 0x20000c59abae866774a116cbab269f6, 0x84cd0b84bc326978, 0x9d9ad36e3567d7212f9e0, 0x15d335edc6acf86e69f6,
0x4266bdb9a15902e6aca, 0x13b68deddc251aa526fb64, 0x2ba66bdb8d5902e69f6, 0xb85c55196e6fb64, 0x84cd0b84bd26978, 0x1099a1701d269f6, 0x8cff700f26aca, 0xe9ad2aee3567d7212f9e0,
0x4267adb9a1590e6b65, 0x15d33d6dc6ac93e69e0, 0x2ba635cb3fe426b69, 0x574c6b84bd269e0, 0x425001c1b65, 0x1098d701d26b69, 0x98d701d26bc0, 0x464a5201f26c29,
0x2f081d516c508242c40, 0x2694952a403c2c82, 0x27e6928d4c72aaaac2b2687c, 0x9dab5564ee54a152a9f43ab1c98, 0x1099a701c32687c, 0x7ceed6149fd75bbe69ee, 0x2130301c3269ee, 0x9db46faafe4ac93212fc97,
0x815d306b2a4a876d7ae6c98, 0x2ba761bea9255902e6c98, 0x2ba66bea9255902e6c97, 0x8d5fc7231c3fcbb, 0x1577d0ae9bacaa843320e426cbc, 0x2ba669ca96bd2666e, 0x3aee71a920ecc8576bf, 0x15953b0df54a357d59174216bf,
0x574ec33942bd266bf, 0x5656c6f72b2aa199d067d2691e, 0x1595b184dd655421774c9c6e691e, 0x4e5aea82e7f504c98, 0x574cd3942bd2666e, 0x13b958d46dfd02e691e, 0x2ba7619cf5bd26c97, 0x2139f39cd3f59f0c21cbc,
0x2ba669cf5bd26cc8, 0x2ba7769384bd26cf3, 0x15d3b0a565a990f9f421d0c, 0x2b2aee109beb4559905d14, 0x2b2a6ae11bea8d2fab20421d14, 0x574ec3384bd266bf, 0x574cd384bd2666e, 0x109cfa8dc27fac86f212f6bf,
0x84cd384bd2666e, 0x754ec484bd266bf, 0x84ec484bd266bf, 0x84c0cf5bd268da, 0x1098184bd266bf, 0x6da07793be94187d, 0x2130301d2687d, 0x2669cab5bd268e9,
0x2669cf5bd2691e, 0x13b38f54abf555147978, 0x4c0cf5bd268da, 0x5f74a766eb292ca6cb27f91e, 0x2ee5f1a94959905978, 0x8dd9d4eacaa847550849ee, 0x4cd3942bd2666e, 0x17dd0bdaaa859dd18f418e9,
0x4c3e942bd268e9, 0x981942bd2691e, 0x8da37d553199c2a302978, 0x98184bd266bf, 0x130301d268da, 0x159549080191e, 0x13002526978, 0x85a3bd286c61a840a9ee,
0x102133a416c2a48, 0x36e7616ac9f8540dd4597d, 0x80001aec9574ef42a1548ef7721c72, 0x1099abae038297d, 0x4ad0810ecada002c72, 0x840ea9dc86c508242c40, 0x19b01d9000ca2c72, 0x1901d90555b3a3ac9a0ac97,
0x2134942e0382c72, 0x200eab259952e655644c97, 0x84ec23799011d742cbc, 0x19b01d90005cbe, 0x1901d905564b32a3acc84bdb, 0x213b0c2e023842cc8, 0x200048000e82cf3, 0x84eded2ab27bf2d1d7c1bcc,
0x84ec23799011d7c1136, 0x213b0c2e02382cc8, 0x84e463799011d74287c, 0x9cfb5492bb9f3e5d0c, 0xae9cfaa5565b2d1d7c19bf, 0x15d391a5565b2d1d7c18b3, 0x109c8c6f32023a8087c, 0x213342e023828b3,
0x15d3b991bdae43243555738, 0x213b0c2e0382738, 0x42d1bccb89254e59bf, 0x213342e03829f6, 0x119e7ab2801d14, 0x11954eaae7801d33, 0x84ec25555915a3a80bcc, 0x248000003bb268ebb6ac97,
0x109d9aa6e023a80bcc, 0x4af5357011d65c97, 0x109d9aee023826a0, 0x2130eee023826a0, 0x1000029dd4006d63abcc, 0x1528aaa5147a80c97, 0x10ba4caec8ea14106d3d, 0x2130eee0382c83,
0x2131ae0382b69, 0x119943533a85c842a54, 0x99abae038296d, 0x2aa2e8a0f2b7a54, 0x13342e0382c79, 0x94f956943c61027, 0x1303ae0382d3e, 0x131ae0382bc1,
0x1000016606102382d44, 0x84ecd59086ab82d4a, 0x1099ab720382676, 0x2133546038297d, 0x109d87f2023a80136, 0x213b2556c79dd2847b80, 0x807556942c2acbc, 0x109d87f202382b80,
0x1099bf202382676, 0x109d92ba7bfaaba081787c, 0x15ae5412801c92, 0x401d74b32786644d4a, 0x109dbb4e023a80bcb, 0x109df94e023a80c3d, 0x213b0ce023a80136, 0x572a094147bcb,
0x1684ee5ca7f74e9d756c766e, 0xca8b4c807c3d, 0x213b0ce0238266e, 0x21334e023a80b80, 0x21334e02382676, 0x213b0ce03a80136, 0x213b0ce0382738, 0x21334e03a80136,
0x21334e0382136, 0x133546038287c, 0x1334e03828b3, 0x138cab3e596d, 0x109d89011f449f6, 0x213b120238266e, 0x2703e5d4a71a656ce59c0, 0x2000739a3b14dcdd4b1e956ce59c0,
0x217fa9cbbfca0479f6, 0x9baa76319bca8dd2a8259c0, 0x213b1c603829c0, 0x800017239bca9671d6729f6, 0x426046038297d, 0x4260602382676, 0x9cdd7bb91aaeac0d5d4e5b75, 0x4e6ebddc8d5654b7355d4e5b75,
0x109d9ba038267f, 0x213b12038266e, 0x426060382136, 0x75cd41ca98b519e566e, 0x130f6a86554aa52d5764667f, 0x82ace85756554aa52d5764667f, 0x981ac3543787d, 0x130301d43787d,
0x1199f32a691eaa8d65d766e, 0x1302301c7787c, 0x4667065c64ed9e58b2, 0x2606038266e, 0x2130ee0e3826a0, 0x21d0555652aba928d6577d, 0x85332b2955d31acdd8a587c, 0x2130e09a38277d,
0x2130e1a382676, 0x85212543b78287d, 0x2131a06828b2, 0x2130384d828b3, 0x426070182980, 0x42600482676, 0x1530ee08682976, 0x130ee08682981,
0x3ea679bbad574ba3009c0, 0x1530eeb0182976, 0x130eeb0182730, 0x130ee068293c, 0x1530e0bb8382027, 0x12542b0023f976, 0x9b981a343f011, 0x1930e0bb8382011,
0x130e0bb8382011, 0x130e0b8682011, 0x8541597f37e801027, 0x261c10182011, 0x261c018267f, 0x250b2a58019c0, 0x9a5268682ae4, 0x5dc50a49dd700af5,
0x134a40482027, 0x260470182599, 0x26070182ae4, 0x260048267f, 0x116e006ab47, 0x4d51dfc2d842b69, 0x2349470241b75, 0x4d51c26c326b80]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkPacket oracle packet30 state30.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state31 : {s : Snap // s = advance oracle packet30 state30.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet31 : List Nat := [
0x8efcaa3942d82bab, 0x9f2a1076542a594ba8b26bb1, 0x8efcaa394782bc1, 0x9aa398c2d842bcc, 0x27e109de8542a16c6e6c3a, 0xebd86a398c2d82bcc, 0x11d86a3a842d842c3b, 0xebd86a3942d82bcc,
0xa42a0a85426d24ac3a, 0x11d86a3942d82bab, 0x32a1076542a154cbc326c3b, 0x3a7e109abe942a0f526c3e, 0xebd86a394782bcc, 0x11d86a394782bcc, 0x11d86a2c782c3e, 0x3f65f1d426d26c40,
0xd86a3942d82b69, 0x4a6a8e94abd268ce, 0xd86a3947828ce, 0xd86a2c782bab, 0x6c31d4a16d26c3e, 0x6c32ca16d26b69, 0x134a52a4aa02d43265cc, 0x477e52ca3d26777,
0x1784dd428041bc1, 0x8ec32ca3d26777, 0x6c32ca3d26777, 0x4000050c82a6ea7ea4e9425d5ab69, 0xd863a94782b69, 0x80000a190854dd4c64e945d5ac3e, 0xd865947824d5, 0xd863c782b69,
0x1b0d4701842b80, 0x1b0d47018298a, 0x2b7e4a841d2aae947b80, 0xd865852d82c3e, 0xd865857824d5, 0x17056e082b80, 0x1b0d40482bab, 0x65553210791ad92c40,
0x1b0c01d82c3e, 0x1b0c0682b69, 0x9a3a80c326c6f, 0x54e309dca8542a550cee6c70, 0x25aadc9c212a52866c72, 0x2aaaad508497d33a6c79, 0x9aa380d26914, 0x9a580c326c70,
0x4d2c26d2b1c73, 0x4d2c26d2600d, 0x32e35b94d2d5552b1a68, 0x9a580d2600d, 0x134b01842a68, 0x1480086e5957a69, 0x150a92a604c3e, 0x134b01827ca,
0x13540482a69, 0xa8d5058f64abc1, 0x546aca844bc6e4ac73, 0x808165cb2e12fc74, 0x9aaaa990ecaa9566d73b630fbfc40, 0x26aaa8213759552ac8b3b630fbfc40, 0x13400e82c6e, 0x1340682931,
0xfd800d94326c40, 0x1032a1076542a594ba8b26bb1, 0x40be94a3c326c83, 0x7ec006d3eeb1cbb, 0x4776d194a0bc6eb1bcc, 0x6c71942c9c6e73cbb, 0x1b13776d194a0bc6eb1bcc, 0x3763be94a0bd268e8,
0x195b000e6bcc, 0x215e9cbca41e082cbb, 0x1bb68ca57d9c6e92cbb, 0x363be94a3d268ce, 0x55cde1040156cf8e8, 0x20e41d903fccfb42, 0x40be94a3d268e8, 0x2ae6ca84a2d8543266bf,
0x1b365575422ba5266bf, 0x336756ca85422ba43268e9, 0x55557c6177955077556d53eeb1bf5, 0xadbc2b32abaa14acbbc66bf5, 0x817d280d266bf, 0x3f23a8542a51d53b268e9, 0x81194a3c326bf5, 0x81194a3d26bf5,
0x1023280d2614c, 0x52baa529654995b0460d5556442d1, 0x366e94a3d26286, 0x43e94a3d262d1, 0x8194a3d265cc, 0x87d280c326777, 0x5fc95080fee4a8ce, 0x5d4682bdc668e8,
0x6cdd280d26286, 0x546a816d3ef61914, 0x6c3e956252633b, 0xd87d280d2633b, 0x87d280d2633b, 0x103280d2600d, 0x520266d2e7e57db, 0xf817d29a3842bb1,
0x1f02fa501842b2e, 0x102fa501842b2e, 0x26854d0a961002783, 0x1bb1fd6ec7a85555c1783, 0x6ec77d29a3a80783, 0x6ec77d29a382783, 0x6c77d29a382783, 0xd855296718c14c5,
0x22fa41831, 0xd8efa501828d2, 0x817d29a38257a, 0x102fa501826bf, 0xd9ba501842783, 0xd9ba50182286, 0x10fa50182677, 0x118efce91783,
0x409ca936c36588e, 0x2a55fab7ce918d2, 0x20465018428d2, 0x2be7a4b3210c82a4f8dc, 0x7cf0c8567ee664d37a58dc, 0x102329a38257a, 0x2046501828d2, 0x2a53183c28e6,
0x10329a38257a, 0x206501824c5, 0xca8a12a841eba1928dc, 0x102fa03826bf, 0x6cdd2d44829f6, 0x3624d6bdc7a3d, 0xd9ba0382286, 0x43e9e25c7704,
0x87d3c482704, 0x10fa0382286, 0x10233c482126, 0xd8e309782677, 0x1924603821eb, 0x20860826bf, 0x204603821eb, 0x5fa992ea65e097c1677,
0x94bba56a520f29065be, 0x40b5570a1664027d1, 0x1033c48228f, 0x190a80a9f0c215be, 0x1f90bac9555432f6be335774c85267d1, 0x41c60601a825a6, 0x105d2aaa840c5065ae, 0x46060382136,
0x20603825a6, 0x8b03c3265ae, 0x102025265ae, 0x291429529fac9f5c2566e, 0x1495742959f12ae1dd166e, 0x204044842126, 0x2040484266e, 0x23160782136,
0x1486482417d1, 0x4fc2a1d54eff9ff25809, 0x5dd5eba06640dc586e, 0x87c2babaa9599712bf25809, 0x2040482613, 0x81e2d742363, 0x10025742363, 0x2004842363,
0x43a8aba06f3e0a809, 0x1181d626c5809, 0x2303ac482809, 0x10a57ea021586e, 0x80004df942bb253f9e7f4a87c, 0x103ac48287c, 0xe8532abfbe172fd6588e, 0x200448228f,
0x20048288e, 0x26ae9e1f26669, 0x3ae00420689f, 0x8d5ed5630d78e8, 0x19001326918, 0x4d519e1326669, 0x13540065969, 0x104b270e49197d,
0xeb80349e32f980, 0x803f13269c0, 0x1354900429d0, 0x81246e13269f6, 0x8125213269f6, 0x102480326a3d, 0x10354065a68, 0x4f24d203d7aa8,
0x8cf24c189dd1ab6, 0x20490042aca, 0x9aa021326669, 0x1020213269f6, 0x10201326ae4, 0x5cf0a954e1365b08, 0x20404242126, 0x4000f1810b5d3c256e,
0x118118dd3c256e, 0x23023093c20e3, 0x4604601c256e, 0x102305b42ae3, 0x204601c21eb, 0x233f410801aa3, 0x204024266e, 0x8cd51d60f7aa3,
0x75c01a49ff7aca, 0x1d735473182011ae3, 0x23354731820118e8, 0x4c000000781ae3, 0x233547318018e8, 0xac4cea801b08, 0x13545801b1c, 0x119aa3ac06669,
0x3ae1f4ad4817fd13da, 0x119aa38505d1151, 0xbd8129264218ca, 0x75cd57c8551458ca, 0x20000010432b5c02aa3, 0xeb9aaf90a0118ca, 0x100001f7361abe5cf1471ba, 0x233547306011151]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked31 : checkPacket oracle packet31 state31.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state32 : {s : Snap // s = advance oracle packet31 state31.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet32 : List Nat := [
0x23354730601151, 0x55fccb28971ba, 0xb82b7d048ca, 0x23354730028e8, 0x2335470a01151, 0x233547003669, 0x135450047ca, 0x13540067ca,
0x10232ac086140, 0x811956b0e68e8, 0xdc811da1e6969, 0x75c0cad4817f700d, 0x230232850e63e2, 0x10232ac60598a, 0x11ace328307d19d0, 0x80007bace3b405a69,
0x230232816614c, 0x230238166969, 0x5ec4a94679125519d0, 0x234a4650a019d0, 0x4604650a010e3, 0x46046500314c, 0x4604700314c, 0x4604006151,
0x1023850e63e2, 0x1023ac02656e, 0x102381665ae, 0x10232ac06140, 0x14a4650a018e8, 0x204650a010e3, 0x204650031d1, 0x1023ac06126,
0x2047003126, 0x204006140, 0x235553a59fb05251eb, 0x1bd2c2900356e, 0x12a42abab3ae748219d77d1, 0x1292abab3b254829d78d2, 0x5c2fd281a58e8, 0x9ceab2b276d71819d7972,
0x25708d42951b8a53f9d798a, 0x1292abab3ad48219d77d1, 0x25255433ad48219d71eb, 0x4a4aa84ad48219d71eb, 0x94955095a9043257d1, 0x253575675a9043258d2, 0x4a6a8675a9043259d0, 0x3232d9dab9ca243259f6,
0x3b26abba95a904325a69, 0x3b26aea95a904325aa3, 0x4a6aea95a904325aa3, 0x400075410836a87aca, 0x4006aa80e59081b1c, 0x260001d34270ecca87b23, 0x203f945aaaac95cd432f2a6beb32aee6ab555b23, 0x1002148f517433e1d0aad810b2e,
0x94e75095a904325b23, 0x94d5095a904325aa3, 0x80ac85591e2c1b2f, 0xec9c2f3a52cee8219d7b45, 0x1d559f3caaa8f0ae57b69, 0x3b275d7373757f6baf829d77b6, 0xec9c2f3afed718219d77b6, 0xec9c2f3afed48219d77b6,
0xcc9d81525ff9d7b45, 0x8cae6befed48219d7b45, 0x7653ef2aaa52fbe97525bab, 0xeca7de564a5948219d7bab, 0x1d91dcafed48219d7b45, 0x251dcafed48219d7bab, 0x5fe601eb25bb1, 0x4a3b95fda904325bb4,
0x764e1737d9d2cd9e19777bb9, 0x3aba2eae831fe2bba, 0x124374951d2a16d681bcc, 0xf8076556675a375529d41d1be0, 0x20166c351d6555565cef2b76d5908130be6, 0x3e02aa435d0000bf2, 0x2002666408c9081bf4, 0xcba86acaaaacb9ecdc9cabdda857541d1bf5,
0x10000ba2faa536d6bfa, 0x5a0bb07d502f23f30bcab41c32, 0x5a1b36ed51d6555565ccafb76d5908130c3a, 0x2d0d9757696b2aaab2e657dbbb1acae811c3a, 0x45d00b65640bd0c3b, 0x3ea1ab2aaab2e7b37272af27e15db7f77bf5, 0x45d00e86564c1691c32, 0x40002e8bea9481c3a,
0x1d9385e74ad48219d77b6, 0x104957b2519e9d7be0, 0x82c03ab2babb299b70fae8411bf5, 0x8000acb53ed681c32, 0x2a0700b3a7ba8f4a0efac3d, 0x1503b5e475dd739d1dd9bddaa9da8415ac40, 0x1503b5e475dd7355d194de4fd4ed754193c43, 0x867acaaaab9aaecd94defc2baba5951c43,
0x2716b2aaababb299b70fae8411c61, 0x2a00a5543ecaaeb46aa10ae81c6f, 0x13c1aa085ce9ea50a87c70, 0x40ee53791d65565cd5747766f7ea6eabb6577c40, 0x15c81bb2abf287c6f, 0x402aaab2ae6abae773a6f6b615db7f77c40, 0x258007c9474a965e2c43, 0x8007c947550a966ca2c6f,
0x20deb2b2ae6abae773b36b65db7f77c40, 0x83d1eeab9afce967ecba19d7c40, 0x107a3dd5735f9d2cfd8219d7c70, 0x10013320ea484d46c70, 0x80000e684da12c72, 0x83591eacab9cddbb56d6cba19777c78, 0x1058e5eeaccd9cb9d5dd5576ea63dd1c3d, 0xb8e12becaab9aad9cd8d5dd5576ea5dd1c3d,
0x204003d07a97436d6c79, 0x3ad058ea3eea87a97436d6c83, 0x20002ecc94752aeae81c94, 0x2482c751f755a2fa97436d6c96, 0x1b00002117d4081c98, 0xeb4163a8fbab233973daa97437e5c83, 0x200638675f755cd56ce6c6af6abb7bf777c3d, 0x20061e75f755cd56cdcec6af6b61577bfd7c3d,
0x124124a8fbab23b73abffe85c65ca9, 0x83d1eeab9afc9db7ec2aee19d7cba, 0x81f6d0c84f755cd575cee5d55d54c3ebb6fe2c61, 0x764a0bb697bab233973daa97437e5cbb, 0x2b2a901db4fd54229c8f656c514a0acc0, 0x43c8f755cd56e4ee6d5d6ec2b2b6f25c61, 0x33b20298c00d3581cc1, 0x95a0212b43ca000cc3,
0xda84aaa59274c7d4fab424ae4ef55e2cc1, 0x129554264a599908a725bf5b6b5d2122dd, 0x4aa0531c321b539cecdfad967755d222dd, 0x83d1eeab9afc9db7ec2ba19d7c61, 0x83d1eeab9afc9db7ecba19d7c61, 0x83d1eeab9afceb7ecba19d7c40, 0x3b270b94ad48219d7792, 0x3b23b94ad48219d77b6,
0x4a3b94ad48219d7b45, 0x1307a13d595739d9b6dd956543ea02dd, 0x124160dfbaae63b73dbaaf8d5dc65bab, 0x92092565fbaae63b73dffe85c65bfb, 0x920b06fdd5735f3731ddbaada85ddc65c40, 0xd81009c6aa3ccaab9afdbaedbaa4ed75c65c61, 0x2382ca5555d3ceab9aaddbab553abaf72e2c61, 0x1001c619594a550aac81c78,
0x20f5e1735f93b6bcd97433602dd, 0x8518b0a017206a2af, 0x9201a0203a148e2c40, 0x1065f55d57355b931cdcfd755dd25137, 0x134160e77d42ae6ab7639b9fa85dd2e2137, 0x1d9385cb76d4974325137, 0x4000fa5eeaa96daa02af, 0x10eaba1caaeb9327ea7edf56a2dd,
0xb80069d0bed681911, 0x10c02eaaca106c40, 0x2e00174032a8e0ac43, 0x49049837eacab9af9d9fed5d5ed565ea0c61, 0x102b2d640cc84539d1a81e0a2e5, 0x94aaad274c7d4fab424b96ef55d2a0ca9, 0x64174c7ddd539559b355d1fcba86ed655ea0ca9, 0x41263ee84e55655cd56cee7e5d5d5eed75ea021a,
0x80129590bed681911, 0x20b07a1b5d57355b3759ff755b2e86021a, 0x3b270b94ad4974325137, 0x11e0001224d5a021a, 0x5c39f32aaeee2aceaa64daa02af, 0x764e17295a904325137, 0xaac8feb2b60d6dfa52af, 0x5d7475a9a152a412dd,
0x1928ef4bb775b0022b23, 0x76477298db21043252dd, 0x118159b6faaaac8550a5b23, 0x76477295a904325137, 0x9477295a9043252af, 0xecc8a537d92c9fab43360b45, 0x76645bb37d6c9fab43252dd, 0x76645bb9d6c9fab43360a69,
0x76645bb9d6c9fab4325131, 0x764dbb9d6c9fab43252dd, 0xec9b773ad90ab43252dd, 0x41e841539b37d6baf85743360b45, 0x76645bb9d6dfab43360a69, 0x76645bb9d6dfab4325131, 0x764dbb9d6dfab4325131, 0xec9b773ad4ab4325131,
0x666cea16a555ed5a9d72dd, 0x7666d652aa6fd5a19d71eb, 0x1d936ecad4ab4325131, 0x1d924aa592df9bc3251eb, 0x3b26dd95a9043252dd, 0x157bb7a85325fb052578c, 0x4a6dd95a9043257d1, 0x9e13678418d2,
0x1d9257552dbf043259d0, 0x2570d42aa16eb427f2598a, 0x764d295a904325630, 0x157bb7a85c6dfb052578c, 0x94d295a90432578c, 0x25b2ccbca9642d6ea098a, 0x25b2cb9cba942aad6e298a, 0x1d91dedd4ad90a9b2598a,
0x1d91dedd4ad4a9b259d0, 0xecdb5f554ad71bd4f60a69, 0x3b23b854ad4a9b25a69, 0x764770a95a90325aa3, 0x1559d29655a5395d345473c, 0x40a9baaaa84bf2339bb5951645473c, 0xa85a55552aa940d5a0b23, 0x54dd555455b91b5e6d56a7b9473c,
0x40fd56cadb3bb206986, 0x40957b55bb4dc8cb61255a0b45, 0x9abaaaa85372339bb5951555a0b45, 0x1d5555156dcc6d71aad4f60986, 0x201d56764a0e3d5ab45, 0x4d50b52ab3b25391a3d7b45, 0x3b23b94ad4a9b2597b, 0x4025b85564f731aa2a820986,
0x1d5555156dcc6d719b54f60986, 0x656477295a90325899, 0x76477295a90325899, 0x1000004dba9af803a3a8b4, 0xeaac8fd6dd5fcfe10336097b, 0x1d55916dd4ad90a9b2597b, 0xbf836a87986, 0x20003b8995fadbabbc81b6098a]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked32 : checkPacket oracle packet32 state32.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state33 : {s : Snap // s = advance oracle packet32 state32.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet33 : List Nat := [
0x1d55916dd4ad4a9b25131, 0x11cc67a97b, 0x3aab22dba95a90325131, 0x9bc8b6ea56c85e39b6a98a, 0x326f2303c855fc1d79d0, 0x3b322dba95b21032598a, 0x200000db7531b7edffa3a8b4, 0x179056dd4ad71bc7360a69,
0x3b322dba95a90325131, 0x3b26dba95a90325131, 0x19902aaaa4a56abf2598a, 0x899552c9542d001a69, 0x84aa554b69500454b05, 0x15a8203d52a282b45, 0xaa9b94aa1550fadfaed541971b45, 0x764d0a95a90325627,
0x200001eb27279b75996a5ffa598a, 0x764d295a90325899, 0x4a6dba95a903258b4, 0x4a6dd95a903257d1, 0x94d0a95a903257c5, 0x94d295a9032578c, 0x555e199d1a564f46ba7e3d27d1, 0x776d24f98a,
0x24a814c1bf755cd7ce4b376af3aab2e36fa1c, 0x7556daf6ea736d35b3607d1, 0x10ab97a5929fe53a5a1c, 0x5ef4d5ef7a0c080b45, 0xaaaaebddd5dc6959f1ae8460c18, 0x1000155d0b2575c54c40, 0x4000860e90ec9820c46, 0x1254a13dd50eb86fcb3aba15dfc61,
0xeaadb5edd4c6d35b3607d1, 0x1d551dedd4c6d35b360c18, 0x42ca859507202c46, 0x21b18ab61de9d3a5c61, 0x1d551dedd4ad35b360c61, 0x4950d572c3c22baceb64d5a0c78, 0x40e0d55555437b7536cdcfad3360c84, 0x15955576bdba98da053360c84,
0xbde986f6ee0c080ca9, 0x64baa6eb2a128576454ad6c1cba, 0x15955576bdba98da133607d1, 0x2b2aaa1bdba98da133607d1, 0x2ef653a98e435360c84, 0x3aaa3bdba98da133607d1, 0x93bab585c84, 0x2151dedd543a9f07360cc1,
0x3aaa3bdba95a13360c61, 0x6ecaa05296435d4845b548654d46cc1, 0x93ba1480241cc3, 0x1d5550dedd4c6d352b25cc3, 0x3a0058401cca85cc5, 0x800015d17d4081cc7, 0x12800003527e44cc8, 0x856c2aaaf6ea636c8aa379d7cc8,
0x10ca86cc69555d37775d39fd7ccf, 0x42aa7597b7531b674dc265fd7910, 0x4002acccc875556a84e44ccf, 0x42aa7597b7531b67dc265fd7cd2, 0x64aa0496435555d0f09567c4cf3, 0x1387b5a2d642804cf9, 0x100b4b21aaaaca86cc637555d3d7595355fd7d07, 0x2155bd597b7531b674ce65fd7910,
0x42ab7ab2f6ea636c8a779d7910, 0x100d9555b59d57b7531b5c3b67fd7cc8, 0x1d5550dedd4c6d35b25910, 0x1d551dedd4c6d35b25bab, 0x75566477537264ce93b59d0fbab, 0xeaaa936ea63696b59d7bab, 0xb9d5224208755f552bb23aabc95fc6bfb, 0x16a86a841d5d575555dd5d91d55e5d6dfd44219,
0x2e75008410eabeaa5764b5792b85bfb, 0x2d50d5083abaaeaaabb2abb253abcbadb85bfb, 0x1b002e5403ce85c18, 0x102bd821955b550b9cba9b66d46fee3f9555bfb, 0xcccaadaaccbdba9b66cefee3fd7219, 0x66556c32f6ea63696e379d7219, 0x66ce4b2eaabb3baa73e72bfb, 0x4100e943ca82d576777c52c37,
0x10a5d35559550ba9c966d55e5dd2abe5cba, 0x218000f45795354e44cc1, 0x55216c650c84e5533a2daabcea5544cc1, 0xb42d8ca909caeaccd9c966d55e752abe5cc1, 0x1b03674b950002cc3, 0x195555b0cbdba98db3fba5fd0fcba, 0x408016a07956a84e44cc1, 0x82c72e575666cdb2eb27732a139fd7bfb,
0x2d503ead4f55d094352cca84d46c83, 0x200042a2a4b9281cc8, 0x5c76ca9aaacaa85d4db3726ae6f279fd7bfb, 0x2004c854079281c37, 0xb8ed9535559550ba98b76b2f2e1979d7bfb, 0x1559696dd64951499555c83, 0x20001507457956a84e44cc1, 0x16a86ab8ca1555593955d9975b2d5dcfdefc4cf3,
0x168055c652aaadcaeaccbac9ce13f7bff9555cf3, 0x47603b94b950002d07, 0x3aaaa1bdba98da1325219, 0x3aaa3bdba98da1325219, 0x3aaa3bdba95a13257d1, 0x8f95f51a852d75784ce5273, 0x3aaa6dba95a1325273, 0x3b26dba95a1325131,
0x75745d5d0607c1273, 0x214955630817d1, 0x1d5537577521b25919, 0x764d0a95a1325131, 0x1f5a54e1841aa3, 0x854d295a1325bab, 0x94d295a1325185, 0xac0aec83c106bfb,
0x764d2ce80b25c61, 0x10126576532ea14104acba, 0xec9a5280b251d5, 0x2132042ab2a0abb9dc964a820cba, 0x129a5280b25cba, 0xb41760fab2b325f1baa9f85566ca2cc1, 0x5a0bb68647ab2aeeb76eabeaf26b6ba1bfdd1792, 0x5a0bb697aa07c610fa8d1cf3,
0x107aba6a557b7528d5feedc2b765792, 0x403d83eaaaacc96d57dd54ff55566ca2c96, 0x2764e84d542af7776beaf26b6b2a157fd77b6, 0x107aba6a557b75bb1abfd842b7652e5, 0x3a002f43d43b2b36a19d07b6, 0x20f574d4aaf6ea51abfd842b7652e5, 0x15d935c7295b7287792, 0x2000332a68d4281c3d,
0x27002d2529e4a83cbb, 0x2d05d83865664a0baa9f9566ca2cc0, 0x2015d5550d946af72f76b3f6e2cc1, 0x3aaa3bdba946ae9054a52e5, 0x3aaa6dba946ae9054a5cc1, 0x2151dc2b3b254974ce5d08, 0x3aaa6dba946ae90525b76, 0x6c1f55557575cee7dd54ff55566ca2c96,
0x1049db4b95595955d94faa9facaae81cc1, 0x1049db4b95595955d94cbaa9feaae811bf5, 0x1300caaaaabbaeb9dce9baa9cb85755ca2bf5, 0x980655655edd4dcee74de4e5c2baae577a99, 0x360e1555955d92ebaa9f9566ca2bb9, 0x10a8ef6eb3a537bf054a5a99, 0x1d551dedd4a77bf054a52e5, 0x1d5536dd4a77bf054a52e5,
0x1342aa4855fd52a1a5a99, 0x2151dedd4a537bf04ce5ab4, 0x1d5536dd4a77bf05252e5, 0x3aaa6dba94ee90525178, 0x4d0a8efaaafe77bf05252dd, 0x7554d0a94ee90525178, 0x42aa4852a95287b652dd, 0x2151dedd4a954975252af,
0x2151dedd675aa50ce52e5, 0x7554d0a95a905252af, 0x2d05d8a1a5664a939af4d932e5, 0x2d05830aad65edd4ad39ccbe58b4, 0x10abe5edd4ad39f5258b4, 0x3aaa6854ad375258b4, 0xb4176d2e42a055fb81910, 0x16a81eda035296a683a99,
0x5a0bb0790acaa95273594593aa2, 0x403d83c856554a555b93594593ab4, 0xb4033aa90cea8f248aa02ab8, 0x5a0935b03aa6aabab3252a9ce56e4272b932e5, 0x3aaa6856eda25252e5, 0x7554d0a95a25252e5, 0x112aa32d46bbdf842918b4, 0xeaa9a15280d658b4,
0x6664b92e8665564f425092b, 0x5a0128bbaaa7332ae6aaef2286ed5e5f420a9e1, 0x40dbb03aaa6ab2aaae6aaef25086ed5e54f4229e1, 0x101509aa13c2004b45, 0x5a1be2c3f32ba13756ed5ff420ab76, 0x4038bd5535555555775777318f56eef4f4292b, 0x219d058475092f6e73eaddb84da29e1, 0x100e2c2eaab2aaeeaef22eaddb84f4229e1,
0xb4161d755d366aaef22eadf95a0ab76, 0x45eaa9aaaaaaabbabbb9dcdceadd9cf4292b, 0x250000256747779e1, 0x2d058750ba42bb22eade9f42263c, 0x10aaae5edd64ec72b052563c, 0x7402eaa80b5492b, 0x16804b213f54b21f43bb7a1d4bb9, 0x10aaae5edd67472b052563c,
0x10006ceae8350a65e2bb9, 0x7555490ace8512563c, 0x4003429d50619085b76, 0xeaaa921528512563c, 0xeaa9a152851252af, 0x199d00dd9a93c62e9acfea8363c, 0x2d00d879aaae94661e9aaafea8c2bf5, 0x20005565574d3ad8d6557c2c61,
0x1b061d32aabbaba953aeabfaabf65c72, 0x40d1a155539d5579375930f5d56d7557c2bf5, 0xeaa9a15281a52e5, 0x565745f79d6a4bbf65bf5, 0x3aaa69674ee90525178, 0x2577737012a825bf5, 0x3aaa69674ee9125178, 0x5261d7f77f3bfd83f65c72,
0x12af5fddfcee90525bb4, 0x40001e0b2094e404c72, 0x200038195555f2bca9b98ce55096c91c83, 0x75546b294ee9125a16, 0x6d7402bbdf8491c83, 0x101acc8ba63298ddf4dd7c96, 0x7554d294ee9125178, 0x7554d295a9125bb4,
0xeaa9a52b4025c96, 0xeaa9a5281a5cbb, 0xb816e0a765cc0, 0x1379142a51abe853fd728d, 0x4dcd0a946ae0f6528d, 0xec9a529dc0259d0, 0x5c04d5d12765cc1, 0x5aeb525a924321ccf,
0x764d295a9125888, 0xec9a52b4025185, 0xec9a5281a5ccf, 0x94d0a95a928a57c5, 0x94d295a928a578c, 0x129a528c165cd2, 0x6c6294a53b5b65ad5, 0x2494f2181cd5]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked33 : checkPacket oracle packet33 state33.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state34 : {s : Snap // s = advance oracle packet33 state33.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet34 : List Nat := [
0x129a5281a58cd, 0x2a390105360ad5, 0xcd86aaaaaaaaac95f6ed54d6edd4e596b46, 0xcd86aaaaaaaaac95f6ed54d6eece596b46, 0x755404a3574d8f25b73, 0x1280058af05436d6be6, 0xeaa80946ae903251eb, 0x5556575e5082ab2b6d6b73,
0xaaaccaafcecfbaabd83f6e27b6, 0xeaa80946ae9125c79, 0x4693c92905360c94, 0xee813e0f41cf3, 0x3aaa34afac8aa90325cf6, 0x3b2393a4a154829d7d08, 0xaaacaaaafcec856d6cabb777d0f, 0x2151e66ca375495765b46,
0x67cb3203bd0fd14, 0xeaa8094769125b46, 0x54693c83291360c79, 0x2aa59e74b291360d17, 0x554b394b291360d1b, 0x1595599f9d0bbdad819777d22, 0x3aaa32d674ee903251eb, 0x3b6fd770654a01a16,
0x3aaa32d675a903251eb, 0x10a8c5759d29ba4fbd77b6, 0x10a8c5759d2ca4abbd701b, 0x3aaa32d675a912501b, 0x3aaa33e75a91257b6, 0x15529cf3ad4819d77c5, 0xbae8617927ec90eefa96b, 0x75540675a91257c5,
0x85c332d74caabdaaa6dc196b, 0x1d55196a56df97432596b, 0x22c23df9fb9950a9d976dc19e4, 0x5547215f57f2974ba19d7c6f, 0x755647b7aa56cae974325137, 0x2eb1daba9d79e4, 0x170d595d54accacecdd42bb657d1215, 0x800000031a842ad5d19f6,
0x10dd704aacaa5475d950aad810c42, 0xc85ad7555435d994acc9d2501d0f, 0x259092c9647d2543ece8c6d17, 0x190b5bdaaa86b2b3295559386566575c6d0f, 0x2e01d543ca8002d0f, 0x860006d09cd081d22, 0x5dd4fc7acaaaaa8dd555cdf5574dd6655dcd4d0d2c, 0x20003d0b4270ecca87d2d,
0x5dd4c3556555546eaaae6faaa766eb32aee6ab57d17, 0xba98b09aa865f5d555e7674dd42bb6e57d17, 0x2bb22e8bf7a0841d2c, 0x54c1a8779557b52fbb5463dd1d38, 0x4f5dd356beabf965dcecbaa5d7d38, 0x3aaa32d4ad4974325137, 0x20a34b4ebabda96657575541d5a0e3, 0x421ad555952c2badb196b,
0x25842eb211abda9665ecb639d360e3, 0x1d551b7d4ad495b250e3, 0x56038d1d674f29764ecbd4c3b, 0x3aaa32d4ad9095b25c6f, 0x3aaa32d4b25495b250e3, 0x3aaa32d4ad495b250e3, 0x755465a95a903251eb, 0x20003403a11abda942efd4eefa627,
0x2b01258eb2b94ce9764ece5d2a9df, 0xa4c3039613acae55ed66542a7726eabb7736c6f, 0x22ceb211abda9665d5c2abb7736310, 0x10a004206b2f6b73a16b6570c3b, 0xac2ba13550c8d5fe76643eeae1bd7c6f, 0x13f426aa191abf9665ecabbd7310, 0x13f426aa191abf967ecabbd7310, 0x755465a95a91251eb,
0x168007a0b6ac85c16310, 0x4009dd0423ecca85aa4c, 0x22d646bbaa177b53599c2ba19dd1310, 0x2d000d654d0af7556575c6b85, 0x1685f85aaaa8432a159abe85754cb1c6f, 0x3e6bd5675432a159abe85754cb1c6f, 0x412aaaab2a19509d4cf32ba6b6157c93, 0xda9b2aab2721550b9accc8cd66cbb6e5d17d3,
0x8000970d595d54accacecdd42baaebd1215, 0x9642f5d40d65421950acef66575c691f, 0xbc00395503ea5575c6c6f, 0x74fd1aacea85de5cb3f65d53b9d7215, 0x32aaa33cad4974325215, 0x3aaa33cad4974325137, 0x158005b472747d4310, 0x103c6a06ba10e867def6555547d4310,
0x116b2aaaa6a1d0b9af9b98cd66cb6e6ab5a310, 0x1d55f53cad4943b25215, 0x1d55f53cad495b25215, 0x5d74ad52463d7310, 0x3aaa33cad495b250e3, 0x1001c002aa39d50bbdaec974bb21777137, 0x4174e85d2ca805215, 0x861e3a74b3bdaec9ce94bab3b1630,
0x263f4bbd0aaea9615d5bd3b1664, 0x23a74bbd0aacaa965d5bd3b1664, 0x54286983dd0ba0057d3, 0x2b32fa15d77f2c985c2b61b7777d3, 0x49d0d06654b0848af, 0x2b32fa15d77f2c985cb61b777215, 0x2a1205e5f764fa630, 0x75546795a928a50e3,
0x75546795a9125137, 0x17753d6cf7ca53b1234215, 0x40000ef6904129741bfd5a664, 0x5dd74375d287774a3b9d74310, 0x21572e65fca3d6917b6, 0x5dd743755928774ecb639d74310, 0xec95cf26efe595257691721, 0xeaa8095a928a50e3,
0xeaa8095a9125310, 0x2b21569cda8dd28a5721, 0x2b215698d40ee953a5721, 0xec8095a91360721, 0x74081dbe9d7738, 0x800037646a95a905257d3, 0x74098f42e945d7899, 0x76465a95a91257d3,
0x20200378af, 0xec8095a9125888, 0x756493b595992dac9cf1f8bc, 0x3aaa0ed675b618b608bc, 0x150c9bb3a3b39d3a58bf, 0x3aaa35675b618b608bc, 0x13b81fa591f, 0x291d56d4cb0d8d75360920,
0x42a0ed4addb38b60920, 0x75546a95a68b608bc, 0x4fd5d4b742b27592c9c18bf, 0x2b2aaaa1aada81bd28f608bf, 0x75541da95b60f608bf, 0xfa8caa359012596b, 0xaad820b4296fa18, 0x5402f65d3d667422bace8764d5a0a1c,
0xeaa83b52b4036012c, 0xeaa8d52b4036014d, 0x1d55012b4036057e, 0xee9f64c8aaaa1d9d78bf, 0x8016aaabaaa3d64ab2ab3ed4920, 0x80ac85590f202a1c, 0x41e84d543336a54aa8aba9d701b, 0x5642e0f555053253546fd,
0xeaa83b52b402501b, 0xaf9ea4e8112c, 0x17dbf4aec98d75256fd, 0xea9caeb2b3ad328bd78bf, 0x42a05654ad39c5d7933, 0x75546a95a68a58bc, 0x157d02ce5933, 0xb9401dd9003b2e,
0x55475b952cbf9c5f9d7a9f, 0x800010160942c2ab2e, 0xa40950a9610000b46, 0x75546a95a1325131, 0x15703e55540dd36a9f, 0x1552d5e54ad394e1d7b73, 0xeaa8d52b4025131, 0xabbada71852514d,
0xccf96d64309f9d78bc, 0x11940670b52865664ea630a85c6b73, 0x94077a0eaabaa19597370a9dc85574d46b73, 0x1d55012b402557e, 0x201c48608bc, 0x9b8d336a525aba9d7b73, 0x400001d5e54d7b928525b84, 0x2000070372a56fc9db25b86,
0x80001dcb5795027165b84, 0xec8d52b4025185, 0x1d9012b40256fd, 0x54b1a95a91360888, 0x5d4b395a91360b73, 0x13d817a5b84, 0x2ea356565a71760b88, 0xba9672b40360b88,
0x5203e9d7bab, 0x8546a95a9125888, 0x8546795a90525bd4, 0x10a8095a90525bd4, 0x10a8095a9125c42, 0x10a8d52b4025c78, 0x215012b402557e, 0x25012b40256fd,
0x10000007c94d281b88, 0x400000349ccfa8d4b82c79, 0x1d550128513601d5, 0x215012851360b73, 0x8fd0ba0d64002c93, 0x200e423ccc8002c96, 0x801eb3ab22e5433ab3e1d2ac43, 0xacacacf96fe542559fb775ac43,
0x3aaa35674297525c43, 0x101590ab3b21b4dd4c9b, 0x100b0647eac811ab42bed4ca3, 0x75541dace850525ca3, 0x75546ace850525c9b, 0x75546a947f0525ca3, 0x403a15f575b154c7ba9d5a627, 0xe81a3b57254c7bb7e5ca4,
0x2001378fd3da8cc2b6773b2b65b58db, 0x3aaa356ec2975250e3, 0x75546a94297525627, 0x23b57d6a9a96da8db, 0x12c0107406c50ab89, 0xacaac863579f1aee7d2564d, 0x80006ab320e12aacc81bc5, 0x3aaa356ec2ca52564d,
0x10009645ac8baf0c856647a8db, 0xaa95e1e507ac8d484280, 0xae9fa9ba8435955554aaabf5654ed6647ab87, 0x2ba7ea7610afeaaaa8d4d555d276b2a76a6f3e37ab87, 0x75546add8505250e3, 0x1bd0bb6b32a735979ade9abbb9c264d, 0x1df9951abb82eea772a5fbd7c43, 0xeaa8d528505250e3,
0xec957c6afe9d0a6523a2af, 0x10a8d528505252af, 0x4cf55995b599575773555056cecd5d4fed42627, 0x40aeac9ceaaa85cd557c6bb6eeff6a77627, 0x40aeac9ceaaa85cd557c6bb7aff6a77627, 0x20684003d755541f54b32abe3f8db, 0x40acaa8d217b5f1ac7e9d72eb, 0x7fed36e0523a8db]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked34 : checkPacket oracle packet34 state34.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state35 : {s : Snap // s = advance oracle packet34 state34.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet35 : List Nat := [
0x98359db5995bd35735bad9d9abbb42b2e, 0xaacacdecaf9b9ab9bc8c36eeff6a7d1c43, 0x2b2aa33cb268fd252eb, 0x854a6942837e5664, 0x333321df909ab85fd46a75abc6, 0x56421d9790bb865654e77c9b, 0x20003d0b4e10eccac83c9d, 0x85820098033a8cc21b5b02c9f,
0x9292a852916a002ca3, 0x2000480000eaca4, 0xeaa80964d05252eb, 0x1d550128505250e3, 0x10a80bf850525c9b, 0x854a69493525c9f, 0x215012850525bd4, 0x13d774d42aabeaea7186e674f44ca6,
0x4d0bb3728435d0a5423ece87cde, 0x13d65654d4b3eaea7186e4a7ab7ca6, 0x200a7a58fa1777b3eaeaeccaaa8c0acdf, 0x3e5ca9d77575dd67c3aa773aabeb5ad15, 0x13d1a435d5555777b3eaeaeccaaa8c0acdf, 0x7cb92baeaaaabbbba9c3aa773aabeb34acdf, 0x23eacaebabdac843b32aaa3bd5ad17, 0x4303ac23ac8565d5fe41d9d5dbbfea73b,
0x10007d505aecea9c29df, 0x7cb0d56555575d5fe43aa773aaadd5a73b, 0x1d559b2d5fe4d1251eb, 0x373321df909d85fd46b5a73b, 0x20012a90efc85dd765654e778b4, 0x9a05306a75d0b8d4e35d57970850b81, 0xd8407528f50002bc6, 0x1d559b3dfe4d125137,
0x3aab225fe4d125137, 0x7555c5bf851251eb, 0xeaa80bf85125137, 0x1240aa0c8c5041eb, 0xeaa80964d125215, 0x1d5501285125215, 0x215012851252eb, 0x402eaa9bb6b32a35f748642a6e7bd7310,
0x40b3a9f9f2aab2a2bdc3508173b, 0x8546abf838e5310, 0x813a15674e56655d5dfdeed4732eee7bd77b6, 0x85405fc5e8e57b6, 0x1d9080ef547e80e59018b4, 0x8177aa3d55665457ea955667c0a8b4, 0x1b0219539dd0cacbddfed5666d40a8b4, 0x46ae815d3c2068db,
0x10a80bf838e57b6, 0x1d00bb23d522bc29039bf, 0x10a80bf81a57b6, 0x2b2aa1654a4bc7d7131, 0x1b04207d017aaa5ca84d9542e5, 0x42a32d4a4bc7d7131, 0x85465a94905d72e5, 0x8546794905d7a15,
0xceaf6d64a0a9a3bd7b81, 0x43eedecafaacecb4d656a3bd0fb81, 0x202553eba97640ad0fbd1, 0x575429ba947047d72af, 0x85465a941c7d7131, 0x85465a940dd72af, 0x85467940dd7310, 0x10a80940dd7a15,
0x2d152486555554399d00a9f, 0x21501281a5a9f, 0xab8c00fd7b81, 0x7dc6939e03d76d7, 0x1280940dd7bab, 0x4739a8cdd72d360bd1, 0x2501281a5933, 0x9d6f029d7bd1,
0x13a800dd7be0, 0x2a349dfc0a9d714d, 0x2a349dfc0dd7c3b, 0x54691a940a9d78bf, 0x54693940a9d714d, 0x54693940dd714d, 0x8000075599695fca72c57c78, 0x2a33dfc0dd7938,
0xaab6542155955096b32d1ce17742a3, 0x2a32d4ab169d72a3, 0x1f5599356494c81d73d8, 0x33aa14af4e9f6579, 0x26ee29e555a767d1fadad36c3b, 0x1d07332d995f773cf869d7c3b, 0x5465a945029d7c3b, 0x5fdb32b2ee90d8c29f6579,
0x2fed9959774ab846ba9d36579, 0x5465a940a9d72a3, 0x5467940a9d7579, 0x5467940dd7c3b, 0x2500001f64504a72d415ac78, 0xa80940dd7c78, 0x9f9d8525999f0a9d23ac9d, 0x5465abf81525b34,
0x8d7d4b59005360c9d, 0xbec21e9507c9f, 0x46a132f4055bab23aca3, 0x557cb5281525ca6, 0x10a52690725cbb, 0x13d8017a5cde, 0x856ed21685360cdf, 0xa8cb52815253dd,
0xa8cf281525579, 0x214ac21284cdf, 0x8472bdf72c95e6d41b1fd14, 0xa8cb5281a5d14, 0x450e8a1d0c206d15, 0x263cb2950aeba19082d17, 0xeaaac9932b2eb0dbc5f1d17, 0xa8cf281a53ce,
0x1501281a5952, 0x1938ebee308cbf77368e8, 0x33326a942829d78e8, 0x4684595559774dbd869f6197, 0xacc9b2b6ae308461bff6197, 0xcc9b2bee308461bfd36197, 0x864dd934b2ba9d7972, 0x1990abee308461bfd36197,
0x33326a940a9d7197, 0x10c8037b048e8, 0x56dece5bf274aba5d797e, 0x10aab42d09ee7524f9e4, 0x232d5fc0dd797e, 0x54fc4cbeb66dfad6958, 0x465a940dd7958, 0x1f2ef74bb05360b86,
0x1000012fe53db8cbb1360b86, 0x7d4b5281a5b86, 0x7c2a94bb05360d1b, 0x214ac248c1d38, 0x465abf85125d3b, 0x10aaaa9ab3a156bfa5d3d, 0x54fe448ca125760d09, 0x8cb5285125d09,
0x8cb5281a5d0e, 0x404000d3b, 0x449cbbd147d3d, 0x644942829d7d3e, 0x7cff5e5136fdfdd18ea, 0x40001e694d2801d3f, 0x800015d7dd4dfdd42a529edfe97d44, 0x3225fc289d78ea,
0x64494289d797e, 0x644940dd79e4, 0xc89285125c7e, 0xc89281a5cdf, 0x100001646f0c2837e5d09, 0xa54dbb032a8291d1b, 0x40ddacefe86dfbe91d3e, 0x10273f233debd7d44,
0x408dfe46797e91d46, 0x41b9c1bbd48c4d4a, 0x1012941125712, 0x10128512528d, 0x101281a56db, 0x3aba6c9cf94a77bb36b7d09, 0x7416652ab2a720ae844d3e, 0x3af329559539055ddec71d3e,
0x40030db55ff739d50ae84d6c, 0x1595597fcdf927699bfd7d09, 0x216cc9cd865fd5ad6c, 0x2aaaaaaa6cdf92767bbfd7d70, 0x66557c39bf24ec1bfd7d09, 0xcca8c39bf24ec1bfd7d70, 0x2f00e8a1fb2002d76, 0xde85aaccacaec942eb3baaaeeeb555c32,
0x2177545d0695006d7b, 0x4a16ebbaa995d95acaecaa95a086d90, 0x20783dd5a9dd9355595595d950cb9dddeabd81ae8, 0x150630546aac215d950a086d90, 0x2042ae8f6b2aaae10aecaa5a084ad90, 0xcca8ca7bf24ec1bfd7ae8, 0xcca8cbbf24ec1bfd7ae8, 0x10a8cbbf24ec1bfd7ae8,
0x19136379bfd7b0b, 0x7544c9cf9566eeed66c4c32, 0x7544c9cf8eb699bfd78e2, 0x8d204a6542cb3b0b, 0x155555932d54d556f64dd4d56dd5ceaed33cf, 0x10a8c39bf2ec1bfd73cf, 0x21db2cdcc2ada49578e2, 0x2a1b04bdf9e357b0b,
0x10a8cbbf2ec1bfd73cf, 0x9c60e13969d7c32, 0x3634eb576491ca2, 0x2603e52aaad5ba9c2d90, 0xd9d8a1959755956c97e4dd7555dd67c22d94, 0x66565d423939f2dd9da67c22d09, 0x40546a8abb6282ead94, 0xca8c39bf24ed329d7d09,
0x1b59f385a2e829d7d70, 0x1518737e49d829d7191, 0x555574bb390e7699d3bd7a9a, 0x4a3550efcefba1559d59d77d3, 0x1252102149407ad09, 0x82001ae81f7557565c6d98, 0xa8cbbf24ed329d77d3, 0x43634eb577c2a9a,
0x1529eaecfb53babaa772a4fd99, 0x1d3954fb46e76eeb2aa76ef55d9d, 0x151977e49d829d7191, 0x3a1f264359b2f437d3, 0x11a815efd25dd7a9a, 0x151977e5d829d77d3, 0x20eab08f4e7ca6bea6ff736a96a9a, 0x42a32efd7fa99b5bd7a9a,
0x3b6b538c3231fc2d99, 0x85465df93a99b5bd7a9a, 0x3a142673afbbc6f25ca2, 0x100ea141d42ad99, 0x332174e7dbab23fb79d7c54, 0x3aab24acdf92b299b79d7d3e, 0x3aab24edf92b299b79d7d3e, 0x85465df93a99bfd7d98,
0x2a1b7e9cf9c6b27bb5bd7d9d, 0x57fb3a154d1d9e, 0x10a8cbbf2741b5bd7a9a, 0xaac815592aaae992abf6596d9d, 0xa540716102168d414a2da3, 0x6555649dbf5bcac836f25d3e, 0x2f000ba07d285ad9d, 0x1d000308ad3eacacc8c54da3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked35 : checkPacket oracle packet35 state35.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state36 : {s : Snap // s = advance oracle packet35 state35.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet36 : List Nat := [
0x100000ea15d44da4, 0x8546fdbf2741bfd7c54, 0x80851aa9355552ad9c9665ddd65ec2e3d714c, 0x10a8cbbf2741bfd714c, 0x1512a71834c2ae8, 0x1000b2b207ce85b9f, 0x10002ba2b47d505c54, 0x6674d542b3936d641d3bd36d3e,
0x361d4cb6aa19d7d98, 0xaaaaebef4e6d5a7fb63d59d36da6, 0x2151977e4e829d7191, 0x151977e4e829d72e5, 0x206aa57de9cfaf5e41b5bd7d3e, 0xcca8cbbf5ac1b5bd7d3e, 0x1538c32a17c2d70, 0x19951977e141b5bd7a9a,
0x421e43d53f06dc1d3e, 0x2151977e141bfd714c, 0x2685a1b85dd73cf, 0x2a32efc2829d72e5, 0x21db2ce43ec99d3607d3, 0x21db2ce43ed9d3607d3, 0x64914fab25a9a, 0x2a32ce43ed9d3607d3,
0x11a846f2b5a4fab25d3e, 0x5465df8505257d3, 0x5255af89d7a9a, 0x3a5d0df776757c37bab77b34, 0x2559d25677647a904a2d3e, 0x2b3a1beeeaaea9e85f6577b34, 0x12ca31c9457d70, 0x4ab3a1beeecebad5b6b7d98,
0x1db4beeeaaebac1bfd7792, 0x42a348d25041bfd7792, 0x4902a833afa037d98, 0x2b70742eec807d9e, 0x4106a820390564a83da6, 0x21519692bac1bfd7bb9, 0x43b6b09d8432a52c4d98, 0x42a32d25041bfd7792,
0x251c9d252df829d7d08, 0x75747f3b0147d98, 0x42a32d2141bfd714c, 0x15dd15777542a7a1a0a792, 0x461f37b32ba3f9481da0, 0x774f2afbbaabaee507451da6, 0x213e9e1d50cc8743da7, 0x10a8dfa955d75829d7792,
0xb7d74081da6, 0x42a32d2a175829d7792, 0x151bf742194829d7da7, 0x85465a5420829d7792, 0x853fbe01da7, 0x76dfbbf73290457a16, 0x4760f4945d7da8, 0x85465a4a0829d7792,
0xeae8fe760201a16, 0x85465a42829d7dab, 0x5465a42829d7db0, 0xa8cb49410525db8, 0x10a8dfa765355bab25d08, 0x8ee40e9507dc6, 0x215196765355bab25dcc, 0xa8cb48505257d3,
0x1013c57ca3, 0x820096541c8006dcc, 0x10b0a4786424804dcf, 0x4001ba01ece9ca2dd0, 0x81d5db4bbaadefed841bfd7707, 0xeaa8dee3d53ac1bfd7707, 0x17992bd95baa5789a, 0x2aaa1d52bf57655574da28c1,
0x155995d52bf57655664da2dd1, 0x2127e90c846ab32baaa10ad9daecaa84da2dd1, 0xeaa8e4ee3d53d86529d78c1, 0x1d551c9dc7aa7b0829d78c1, 0x1d551bdc7aa7b0829d78c1, 0xa42a17668000399b, 0x546a57755b094e47321ddd7dd1, 0x1d551bdc7aa75829d7707,
0xaedbd542109aade829d78c1, 0x33aae1aa84793a817779cf, 0xeaa8df27e29fec81d7dd4, 0x1d551bd3aa75829d7707, 0xeaa8f4727e3adec81d78c1, 0x1d551bd3ab5829d7707, 0x2151bd3ab5829d78c1, 0x42a30fab5829d78c1,
0xfa8c0bd0525d58, 0x200184ba1f4eeaaaaae81ddd, 0x2001ae82b66709a8d554df457dde, 0x85461f42829d7dde, 0x5461f42829d7dde, 0x15815360de0, 0xceab86eab3ebb0f8c5789a, 0xaceab876b3ebb0ca52589a,
0x56576df6b3eb5ca52589a, 0x2495c1581de1, 0xaeedbed67d6b052589a, 0x7540cad9e555ed4bbbf65de4, 0xa8c0d6b052589a, 0x151bed64b4829d7de4, 0x1000c25d5aafbe9daaace81a9c, 0x5c120c9c1502de6,
0x401757f54bab3ed90ca525a4e, 0x4017574f53ab3ed4ca5258e1, 0x1595591f77da905258e1, 0x15181850525a4e, 0x2a041f400a9c, 0x654094ec2e829d7aee, 0x2b23394ec2e829d7c9b, 0x54c00400ddd,
0x1000002c049481de4, 0x1919d42950bf9a9d7dea, 0x1d3fb58d619129d7d51, 0x8c0c2829d7c9b, 0x1181850525d51, 0x159d535d1adadeaec33b6bd5adea, 0x54b7a357553abecfd46b775a9aa, 0xeaa8d6b211e5f6745d79ac,
0xeaa8caea9d5ae745d5a9aa, 0xa801f565deb, 0x1d551ad53ab5c81d5a707, 0x15991d9ca772b32b32d7779aa, 0x15991d9d6554d7d665645777dea, 0xbf83aaaa8cf56f54ebf2aab272a7775adec, 0x20d54ecbec84d55ddcfd7c37966, 0x20003d15a1accaaa87dee,
0x1d551adbaa75c81d5adec, 0x85950b2a0e404def, 0xe8d56556cf555f4eb3af3b6b7779a2, 0xbf83aaaa9756f4d2b6b2aaaabe7d5adea, 0x1d551adbab5c81d5a707, 0xa82aa2556c7e0a941, 0x74fa7755aa8ec32b36b775a966, 0x42916b33366aa1d5566765ae29a2,
0x22c001ca1061283b5a, 0x3a13559990adeaec33b6bd5adea, 0x2eaa7918c2b36b775a966, 0x3aaa30fab5c81d5a966, 0x409aa9c5bc879cf, 0x80e4a840da0adea, 0x22e85d572eb7ab5bf87dec, 0x1d551adbab5945d5adec,
0x1d551adbab589d5a707, 0xcaa9affb235ba565df1, 0x7554de414ec85aef2aebd5a965, 0x3aaa30fab589d5a310, 0x25712bd698c1, 0x2aa30fab589d7310, 0x2a30fab589d7965, 0x2a557d1daade80cd82a0966,
0x2b3aafa3f5bd5af66d760700, 0x8aaa2556c7e0a966, 0x74b99f29b2ef7fa5df7, 0x20003545fd0a6da2df8, 0x11fa7d6afec9ad765657d2a0df9, 0xa8007a816a1503dfb, 0x4003d40b5d550e0dfe, 0x767d65abfab5ca9b60966,
0x499093211e402df7, 0x80000b0c1733ac9419382df9, 0xecfac83fab5ca9b60966, 0x755461f56b9025966, 0xecfac83fab5bf8b60700, 0x24caec8291c106997, 0x470119caa4e8e0ae02, 0x3aaabe1f56b28a5df1,
0x755461f56b28a5700, 0x75765ab6b6b2b07756e0a707, 0x200003f5764ce6f5991add2b6a2f02a, 0x755461f56b12502a, 0x46b24a540e9ba3a4d5, 0x5461f56b12502a, 0x20003591643accac87700, 0x25375a131832e7d34a707,
0xfaaccfe9cfad7b36bd7966, 0x2aaa3d51ac9cf95ff6ed694adf1, 0x4284829d5666d5652abbaf579f6eeaa40, 0x11e1021494d4502abb9, 0x3a6aa1fd39f5acb6bd7707, 0x10726a7fb1a40, 0xb8605506438405aa83ca2, 0x2e0b55991aa9cfb846b32b2aa3b7774ca2,
0xa859556843d02dec, 0x2e0b55991aa9cfb846b2aab2aa3bd74ca2, 0xfaaccef9cfad7b361bd7ca2, 0xafa9695af645d7966, 0x15f52d2b5945d7707, 0x2a32d2b5945d7ca2, 0x2a32d2b589d7df1, 0x67d64339f3aa85d666c556e02,
0x2bea5a56b28a5e02, 0x21495c106e05, 0x5465a56b125e06, 0x10035d5555554e3b555f9f550bbc2772ae08, 0x10006ab2aaa0f7e7d57b361bd7e08, 0x10005aaac8d5cefe772b32b2aadd7e0b, 0xa81002ebaaedadaa8dfcd4af2b2ae1bd7e0b, 0x2000f0b5abd2cc83e0c,
0x8001e9aaaedada9d4fcd4af2b361bdd1e0b, 0xafa819d572b2bbd7e08, 0xe85f5cfa8f2d9d7e0b, 0x15f5033aae5645d7e0b, 0x80035551a6d6f7d546abbe75dbd72c3, 0x80d013b2391aaec9527771a, 0x5a301b40061686e10, 0x2d14d2b42502c086e13,
0x4001acea9a952b3f239df59b5dbd72c3, 0x1512a719b6c2bdbd72d8, 0x21742caa4aa2d545671a, 0x8b7494ab26dcda8545a82b41, 0x1bb1215de424ac9aeb36baaa1d55456b41, 0xafa81ad72b2bbd72c3, 0x4591a873639d91a2d8, 0x54a4abaad423d4374e08,
0x15243c56e15, 0x15f50391ae5645d72d8, 0x190b86aa0b74a7f9d36b12, 0x4003eca9aecde9bcfd4dfde54639d5ae16, 0xcae9a86aa094e5d27f9d36b12, 0x15f5035ae5645d72c3, 0xe8d54273592adb95dde6c277a17, 0x838f75c6155a869]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkPacket oracle packet36 state36.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state37 : {s : Snap // s = advance oracle packet36 state36.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet37 : List Nat := [
0x15f5035af645d7a17, 0x949539580b6b12, 0x2b20acfcfaae566d7606b8, 0x150a92f2b55d366d4f609a8, 0x8003d0ba86a6b3f212ccacd8a0941, 0x2bea07231ccac8a56b8, 0x175292a500d546b52, 0x2bea07235cac8a52d8,
0x3efe0008d6472a6b53f3550b96dde08a2, 0x32500774b4036ca820945, 0x2bea06755cac8a58a2, 0x2a5f5acece85458a0bbe, 0x1055552ac85e402e16, 0x1002cdd2d5aaa954572da820e17, 0x4002ef41555295f4de76d4f60e18, 0x8003ddb35554bea6572d8a0e1f,
0x2bea06b1ccac8a56b8, 0x2bea06b5cac8a52d8, 0x93aaaae3bcafc8379b5dcdf6b8, 0x20120cbb86d6cdaa96bacecaa41e18, 0x800cab654dd5556fcce6aaa51dbacecaa411e18, 0x42afa8e6b25508e5de6d760e1f, 0x2bea06b5ec8a56b8, 0x1b060b20a84e404e1f,
0x3a4ca8bfd1755645d7924502ae20, 0x2a3ee495955557d5fd75527f554ed46b5ae22, 0x2d0792bae284ea935, 0xa4094c83d1643acce83d0e24, 0xeaacbaccdadacfce9a95e4eec734a935, 0xeaacbaccdfacfce9a95e4eec734a935, 0x54264375955557d5f55575527f554ed4d5a9df, 0xa64a36de52a12dcaa82aa52facc9d87b3b,
0x1f5592755c81d7935, 0x1f5592b5c81d72c3, 0x2007f954363396ed6656647569df, 0xbabda94d1fba9e54639f4ab3b, 0x1757b55054e30bae4ebb56d42, 0x1f5592755ca9a58a2, 0x10014c83591643acce83d09df, 0x423591facfce9aa85e4eec556b3b,
0x402e4a0b9681a0d42, 0x42beab24eab9025b3b, 0x1ff535918ec13550bced8a0d42, 0x8e7509ac256a87e20, 0x4beab24eab9025b3b, 0x114b661380756d42, 0x3eab24eab90258a2, 0x2beab256b90252d8,
0x152ce8552ab3be509541d2935, 0x555756742b216c24820935, 0x3eab256b90252c3, 0x3eab256b1252c3, 0xaafac95acabbd72d8, 0x155f592b5945d72d8, 0xaae9bd7c723597cf608a2, 0x22eaaae9af4d64aa1596d760965,
0x42abeb256b28a5965, 0x155d37af8e46b28b608a2, 0x756555aaa3b93adfc32b2586c, 0x93aaaaaa6b555359754badf6aa0fab3b, 0x2abeb256b28a586c, 0x5de5b2ea7529336bd78a2, 0x1132a9d0801965, 0x546b256b28a589a,
0x4000077559692b596d658a2, 0x46b256b28a58a2, 0x23718d55d6a4a86bd5aaf3, 0x199379ff557df4eca86a7d5aaf3, 0x23592b589d7310, 0xee942aa9955d07be4daad3, 0x774a15552e85e53baa2fdaaf3, 0x32aef2d55bf950b83bab6a2daad3,
0x46b256b125af3, 0x1537995b9a133a8c7777b3b, 0x8c0d6b125b3b, 0x453f09121ae8c2d17555564777bbe, 0x112af55551a9badfa8dd32b2af23d7881, 0x402b6aaa35dbf3bf6541d7881, 0x19990ec967d65656666d4149b4, 0x47487332bbb33a175959d99b5fd5a9bc,
0x4057502a0f7765a3d2ac54bbe, 0x556d56ba93bf645d7881, 0x8001ae81f755757c69bb, 0x556d56a7693bfdc5d79bc, 0x2a6003ccfaaccdaacd9f4e6ddeedf54a0abe2, 0x2a038d4631d2b6a8e1502bfb, 0x17001e67d56556d54defd574e6dded5c6996c25, 0x2a6003ccfaaccdaacd8d74e6ddeedecd4a2be2,
0x26001869b559355f9d39d50aa5c1ac44, 0x13001c3e9b559355f9d39d50a865c1ac44, 0x1001e67d56556d54dce7e74e755ed5edcd22be2, 0x556d56ba99f7945d79bc, 0xaadaad75277945d7be2, 0xbd40ec4aaaae9ae8cd7640d6654e175a60d, 0x103b12aaaba6ba335d92f7555654e75a60d, 0x3aaaaef35b49dd3b361bd700e,
0x4015d2aec942ea5959575f9d7460d, 0x20f6075d4ec9665c32abaaea7dd18ad, 0x2975d19aecfb85d32b2ae39d760d, 0x2a5535d19aecfb85d32b3639d760d, 0x152812a50dc5613, 0x11c5dfd28654332ea55995755b9d72aa8f, 0x8e2efe952b6f32ea5d95755b9d5a9d0, 0xbc1dd40eee8f7765a3d2ac52aa8f,
0xba84e9c8565764a175d9599b95f955a9b4, 0x556d56f693bf645d700e, 0x1955f5d9b95533aa5675554dd4e17760d, 0x4b61b6087559164a1acaaac878e3, 0x202dca43aac8b2508f555654d78e3, 0xcaafaaccdcaa9cf9df75554dd4e177460d, 0xeb641ec0800039b4, 0x332b6aa1b37949df2b21bbd79d0,
0x80632bbd46bab5769f75665465779f4, 0x3af50b2aad001a8f, 0x11ccabbd46bab5755285d67566546577af9, 0x8095ca8b5d15521eeaa9ca2afe, 0x11ccabbd46ab3235755285d67765465774af9, 0x10001327e95e5d4bbe, 0x203a4a5a8400ad4c25, 0x403fa47a85ad0de9656d4c25,
0x807e9154eb32357686e56764ead4c25, 0x332b6aa1b37949d2fb21bbd79d0, 0x333eab3372aa73e773f9d9b5db777af9, 0x556d56149dfb2bbd760d, 0xbe4e399555681, 0x3aef075945aeb5a1bd2c878e3, 0x202b94a2d75b2599b952c8d4148e3, 0x1000308ad3acacacc8d4149d0,
0x42bf8ceaaab2a6ba337936cb9ba9bbbbbc8c52a8dd, 0x10afe48654d54366f26d99753b95379bdf955a8dd, 0x10afe48654d54366f26d99753b9779bdf955a599, 0xaadaac293bf645d700e, 0x20e00aea764b32e7f33b6ae1dd1599, 0x3aaaaef35b49dd3776bd72dd, 0x4c07ca5555a0a9c2599, 0x1d2c8241180002881,
0x3ea100de426f50b2aad0018a1, 0x2a7f21f66f211fa859552c8c1a858ad, 0x895557d19bca4a6f2aef3a1bb777191, 0x1d6878ca53c366f36b6a7e6e67b50318ad, 0xfa803791f85561b95568b5028b1, 0x77c09d5666cde4e7cee1993bb5dbd78ad, 0xe805d284f080048b1, 0xaadaac293bcabbd7191,
0x155b5585277945d7191, 0x55555554ddaf693ba766d6501b, 0x6555575a6f37ee174b93652dd, 0xaaaaaaa9bb4293ba766d652dd, 0x155f585277945d72dd, 0x10c55db5d4ec942ea63d9bfd6f599, 0x15aac8b253eacaaac9e060d, 0xaadaac26d0ba766d760599,
0x1955f585277ec8a501b, 0x204d760707, 0x155f585277ec8a5599, 0xae819ef0d418a1, 0x32aeb336f66729b99eeec67a8ad, 0x130141d4e9b559355f9d390857565c1a77d, 0x80840aea5425aa44a8b5, 0x13016f5411d23b5538078d5,
0x3a481abf869593908e4e7e43aa5a08dd, 0x7c60990674e4048e3, 0x10c0c2e556d77e4ddc65393da976077d, 0x32ab6ab0a4ef28a501b, 0x2ab6ab0a4ef28a501b, 0x2abeb0a4ef28a501b, 0x106bc85215575d055521d1aa865d4599, 0x179242aaeab25d5685d4c6aab37a5774176,
0x179242aaeab25d55985d4c72b37a577477d, 0x3be0eba2a9ced4dd4c6a6f2a6ba5778ad, 0x5d295d55535d19ea9d4fcdd4c6a6f2afab5a8ad, 0x1d728185a393b09d9667ca28b5, 0xebc83aaaaceeaacfcdd4ee5de6f4a28b5, 0x17908755559b3d53a9f9ba98dde4e74a28b5, 0xb810aaa9aaaacd9ea9d4fcdd4c7b37ab7477d, 0x2e02ab6add59ecc72b27fd748ad,
0x800096af65665465778b5, 0x1d080c62546bab57685f754de5465778d5, 0x20684151aaccdfa9dfcdd7654de55c17746a0, 0x43caaaabaaaacdfade9af9ba954de55c17746a0, 0x2024651fa2b43d29ca28b5, 0x410002dabd2c878d5, 0x75e41d5556742a90bacacbbc9ca28dd, 0x2f210eaaab366151bbc9ba95de4e74a28dd,
0x6556d56dd3d97645d76a0, 0xcaadaac93d97645d76a0, 0x41ef214eaaabae8cf555cdefcdc6eaab2afa577477d, 0x12800b59056541acaaac878ad, 0x4601e42370aadac82aaaa0c9f655c778dd, 0x1703aaaaeab233d5394dccfb2afa57777d, 0x2aaaaaaa6ab23f5394dccfb37ab777d, 0xaaa85f5cfb987361bd7178,
0xaaaede8fd4e51647ea578e3, 0x843de49d55575d19d9ae87e5ecdd55655c778e4, 0x1087bc853aaaaeb2a33b35b30f9b985f655c1778d9, 0x201e42370aabaac82aaaa0c9f655c778ad, 0x10eb2aaaeab23f53bf9b99f655c21778ad, 0xcaadaac93bf645d700e, 0x320190555554e40a826a0, 0x8e0190555554e410a826a0,
0x100e6eeb55d3975dd8426a0, 0x150812aaba4aaa8fab2a00077d, 0x10021f55554d65466eeb2b6fe7211421d48ad, 0x2be02f827ae80048dd, 0xa8037dd25556d76cddd655d4a72105545677d, 0x10faaaaa6ab337ea729b99eed5c27777d, 0x32aaaaa6ab337ea729ba6eec2775c4, 0x54b7a355084a720964677d,
0x1955b559277945d700e, 0x540caaecb654001191, 0x5252ecb64128015c4, 0x1955f59277945d7191, 0x675433be1c1c277d, 0x4ed555dfeb3ba94b6bd78ad, 0x33ab32d05aa53c291c, 0x9daaa8beb3ba94b6bd78ad,
0x155f59277945d7191, 0x1995bd1fd85416e47601d5, 0xcaaaabbfd677496d7602dd, 0x20b576077d, 0x15950faf20a57eb258ad, 0x2abeb24ef28a58ad, 0x21d5555fdbd7938, 0xfc83aa77f642f7bb27ba77966]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkPacket oracle packet37 state37.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state38 : {s : Snap // s = advance oracle packet37 state37.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet38 : List Nat := [
0x80b250d555472a6752fbffa879a8, 0x12803f2746aaaa397551bbccb8cfd4e421d400e, 0x7426aaaa33d5bd2aabeb98ec217700e, 0x128a01143a35951ca8aaba6159aa82966, 0x10ca9aa86c674aa4b61bd700e, 0x75555debf4aa93639d72bd, 0x2a5255d54ea1932ed4378b3, 0xa9ecbd55966,
0xaecbae8c672aba8d64639d559a8, 0x155b559217645d79a8, 0x2002a590ea4b4616af8109aa, 0x2ab6ab242945d700e, 0x15959596cbada90f422bd, 0x2a5255d54ea1936d4378a6, 0x2abeb242945d7191, 0x557d6148528a501b,
0x25555b5592e7acc8a34285, 0x83b45683d5a02bd, 0x20576554f902552a02d8, 0x5556d56482528a5285, 0xcaaaabbff7d206e4760285, 0x556d5648528a5285, 0x17a9495285b54657f, 0x56555566c7fbe555d1f8b6058a,
0x5557d648528a558a, 0x557d648528a5191, 0x865aaef552ee9567758a, 0x3332d5dbf552a4b639d5a597, 0xaa9bcb496a4b6bd760d, 0xb5e40fb36b8, 0x5764ceaba955d37496d76073c, 0x9f54ceaa65f9d54a89bb37b6,
0x2a35aea64d28a573c, 0x546b5d48528a56bc, 0xa8d6148528a501b, 0x1d533cb5a3a5657b6, 0xa8d648528a586c, 0x2eaa48994bd6589a, 0x6665aaee96a4b6bd5a58a, 0x46b5142945d758a,
0x8d6a28528a5597, 0x46b242945d78a6, 0x3a7f5d0fcb1c18ad, 0x174c829905a8208ea, 0x2e955d0a84fe5fc1b2a82091c, 0xbd55e7d754fe7641b2a82075d, 0x8d648528a5597, 0x2a535aeddaaaecaad65a9675d,
0x100001e549533a3ac86a8ad, 0x976752d555d1d555259691c, 0x13f5509dddac95557654eaaaaf979691c, 0x151ad7533a089d773c, 0x2a35aea4a089d76bc, 0x546b0a4a089d775d, 0x9856aeaa5aacea987d791c, 0x3619765aaaad50801921,
0x4e35520aa807940, 0x546b514a089d76bc, 0x546b24a089d7934, 0x741e7d125941, 0x80000d1aeb9e75326dc8e3a73c, 0xa8d6148512573c, 0x546bb78512591c, 0x130c8d64b254ada5659a8,
0x213b2a8aa54abce59aa, 0x1d909d85556ce1554a92b2500f, 0x3b32a15552caaecbf74556137, 0x13d6665642eab397072b2d569aa, 0xa8d648512500f, 0x46b24a089d7137, 0x8d649411257b6, 0xbc094c82c5091c,
0x9bccb491da47abd7758, 0x8d6485125597, 0xaacc829d92a5ebf6758, 0x100002c9480801934, 0x118185125758, 0x15d9574ba8aabae938a59a8, 0x8e10214a84da00a9aa, 0x2abeabb79428a59a8,
0x8b2ab2b61b537532e575cf3fe59b4, 0x757453b53b0da0619bb, 0x401e800ca4ab2ebbfaa736aaba612f9a40a7bb, 0x103edfe54bab326ab32b2bb2aaf2f152d491c, 0xe807650755564d565555cede56d57756f3bed47bb, 0x4e05aaa435d555d4964c8391c, 0x2155f55933a157657bb, 0x155f55933a157657bb,
0x37aa0f1e83eafbdb4262cc84a91c, 0x2abeab24a157657bb, 0x4ea6303764f555550b6dcd819bc, 0x1480016d5ca98e4ee959d0, 0x7554c12f9172aaaaa0ae2c9d819bc, 0x557d5649428a531e, 0x57d5649428a57bb, 0x148aa5283c619a8,
0x190cb6e5c2a1d06753219b4, 0x195d91deb9d42f03659df, 0xaa8d64a8428a531e, 0x1d7180779b4, 0xa8d649428a59df, 0xa8d64941259f0, 0x15f55babd460c5d7161, 0x15f55babd4145d7161,
0x15f55dbd4145d700e, 0x75546bd681a5161, 0x57d564a828a500e, 0x57d564848a5285, 0xaa8d6a2a8c18a531e, 0x150652338a57bb, 0x12543798690e, 0x546b5154145d731e,
0x546b254145d79a8, 0xa8d6a2a828a531e, 0x1551af5a3be92b259f3, 0xa8d64a828a59f4, 0x546b24245d7a06, 0xaa8d64848a5a16, 0x42ea81d501e0a17, 0xa8d64848a59df,
0x1dd242951aef97755a34, 0x57d564a8125a36, 0x10d8c29590afee3777919, 0x546b25409d7919, 0x92090a7562869a8, 0x8b0d8c23795df149d49a8, 0xa8d6a2a812531e, 0xaa8d64a8125a34,
0xa8d64a8125ab0, 0x57d56481a5ab3, 0xfaacc9ba51fe9d7ac5, 0xaa8d6481a5161, 0xa8d6481a59df, 0x7d56481a59f3, 0x46b240dd7a16, 0x8d6481a5a34,
0x32170f4ed55557ce599593fd714c, 0x8013425a967561dd16cb1ade, 0x47e0b37baaa2646f5aaed, 0x15f515d27067fd7aed, 0x1938072b7aef, 0xcacabb466752933b6b7af0, 0x15f515d2127fd7aed, 0x642e1ca9daaacfb4e7fd714c,
0x15f52d2127fd714c, 0xacae93a76aaaaa1906774c2af3, 0x15f52d2a3645d7af6, 0x2bea5a54145d700e, 0xfac86931f29dd7af6, 0x2bea5a4245d700e, 0xa4948540a65faf6, 0xb7dca3d7af7,
0x1381e1296abb253c2d01af9, 0x2002a15096abb253c29501af9, 0x80bd284f5d929e4a86c4afb, 0x2f2bb212d565554ba19fa5666c4afd, 0xccabbc2b3eab2aab673a187ed4de4e44afd, 0x179528475559555bb0ba4ffed4fec4afb, 0x47d9f515d202e9fd7afb, 0x15f515d20ffd7aed,
0x8160c85c11210aaf6, 0x15d957a8ccea53fe543afb, 0x158e55b0390a5cabdd7afd, 0x805e8a0f3a2804afe, 0x276a8d66666cd6153b79f7fd5fb5aff, 0x15f5055d2534dd7aff, 0xac72ad9e59155cabdd7afd, 0x15875f54cd9afe53eeb59d7b01,
0xac72ad9e5925cab59d55afd, 0x2bea0aba404dd7afd, 0xac7d95b0b065cf59dd1aff, 0x32a15096abb2516c295081af9, 0x47d9f50cde02e57d777aff, 0x2bea2ba404dd7af9, 0x2bea2ba40dd7aed, 0x7cbaa7552fb9ccbffeff6b7af9,
0x432b3a2d9ba9b854bed4afd, 0x100034a4beb4bed4aff, 0x2a001ebb2b3a2dcac854bed4b01, 0x11f42ea19f738bfeff6b7af9, 0x5fc7a965d4fd57dd4efd6d4ffc231b01, 0x1d0541a528eabadf9d79b30bcc9c2b06, 0x17f2ae9d756677d54f55e552ab33ed4b06, 0x8000eb228ae90acc81b1f,
0x47d9f51d526f50d7a5b06, 0x2bea5a40dd7aed, 0x14dc99c19c5d7af9, 0x17528540ad0fafb, 0x1694a3d7b01, 0x5465a5409d7b06, 0x2a105a5b694ed7b28, 0x5465a40dd7b28,
0x532349db25b2a, 0x117eb22c0dd2b25b2c, 0x3a32d3a0b53a5b30, 0x4eb3aae761995d5537aae860b31, 0x153ac85cec332baaa611ae860b31, 0x57d4b4848a500e, 0x11d765429484f24b1b2c, 0x9656686b30,
0x2bea5955469a5b31, 0x57d4b2aa8125b31, 0x57d4b4a81252f6, 0x57d4b481a500e, 0x5652aa59db25b31, 0x11d774decea50977d36eea991b2c, 0xa8cb4a81252f6, 0x65473a85b2c,
0xec9a7d4cfa39d2b25b31, 0xa8cb481a5b31, 0x20956a181b34, 0xafabd5fca498bd7b3f, 0x260000000381b43, 0x20000007081081b4a, 0x15181a82425b9a, 0x15181a828a59f4,
0x14c837e50e8b79d7b9c, 0xa8c0d417e5b9c, 0x15181a81252f6, 0x1518181a59b0, 0xfa8181a59f4, 0x8c0d41f65ab0, 0x8c0d409d7124, 0x1181a81252f6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked38 : checkPacket oracle packet38 state38.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state39 : {s : Snap // s = advance oracle packet38 state38.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet39 : List Nat := [
0x8c0c0dd7ab0, 0x118181a52f6, 0x8565655db36675534bbe77af9, 0xaebb926755684bbe77af9, 0xacb9e955341fbd7af9, 0x74ee537dd29a5dfbd7b66, 0xaf9e955341fbd7af9, 0xcabb5f74a68219d7b9a,
0x1d026fba534ad9d7ba2, 0xeacdb9df74a68219d7ba2, 0x15d26574a689d7bbe, 0x15f3d326829d78c6, 0x3a180f9e8, 0x8d320a56b280faf9, 0x2be7a42829d7b66, 0x2e929520860bc7,
0x8dc933c9a0860bda, 0x57cf4850525bda, 0x4e1b142c1fbd7be2, 0x12d84667934ba9d7be7, 0x15d958cde6921d0fbfb, 0x151a99341fbd7bfb, 0x9c36285829d7c10, 0x757656fbbaaad08de50fc19,
0x2a35326829d78c6, 0x546a42829d7be7, 0xa9a14850525bfb, 0xa8d48505257d3, 0x2be7a64d125c19, 0x22fb8475d9565c24, 0x2b67634bae96b7c25, 0x2b676339ded82a77c25,
0x8b3a9642168b500ac27, 0x2172a59d57bddd9568e5744c28, 0x8054b3aa14a854704c2c, 0xaf9fba14fbd7c25, 0x15973d214fbd7c44, 0x55ce10a54291d4e5c58, 0x15f3d214fbd7b4c, 0x2a485dc21cde96e57c98,
0x742b9ed5ae57ca1, 0x14a825c1ca2, 0x15242eeba10dded82e57c98, 0x15f3f74289d7c25, 0x134abb3b214945a9644c98, 0x5765427bbf702ab3aaa3d7c98, 0xa9baddc87552a12d77542acb3, 0x1006928c325000cd7,
0x12dc12eaca96401a8655445ab, 0x2b2e7a4289d75ab, 0x4590a562947258d8, 0x15f3d2f389d7b03, 0x2be7a4289d78d8, 0x57cf48512500e, 0x2b228532689d7b03, 0x40b2c8475500ab66,
0x200f7ed21e96ab9, 0x56450a4289d7c27, 0x9d4a4e8547e80ac58, 0x42eab42a02d42d4c98, 0x438aa950b416d6cd7, 0xaaaeaa8554276150f32bad54ce7, 0x55575542aa13b29b65dfd354ce7, 0x2a68532689d770a,
0x54d0a4289d7cf0, 0x1b950d8c2d0ccea9ab25d17, 0x2a6bda65a11256b8, 0x36f2bfc3a7ad1b, 0x54d0a64d28a501b, 0x54d0a64d1256b8, 0x6e543630b40d9576070a, 0x1bd9b4bab4259f1c18ad,
0xcaab421c95760d17, 0x46a1b1eab40d9576070a, 0x37a685a190c9ba58ad, 0x1b50eca5a11d2b6dad17, 0xa9a14851256b8, 0x95d6d4a63494750470a, 0x15954a94e4fba7a8a77d2f, 0x2b2aa5529beeeaaa82aaeb295bd7d31,
0x40fd027b24802d39, 0x42a352a04bfd7a0e, 0x3e03e941ed504b9c, 0x8546a54089d7d31, 0x8546a4289d7d2f, 0x217564a1594943845d4d31, 0x546a4289d7d3e, 0xa8d485125b9c,
0x742ef953fd9f733ec874a4b, 0x742ef975bd396f674b4a4b, 0x1d0eee8e7ca72d25d39, 0x215f7921767525a4b, 0x10afbdbb2697525d71, 0x1d502495ff6ce9995d74, 0x217eb80566cf9555d76, 0x10afbc9934bb7e5664,
0x215f7932697525664, 0x332bef242975258e1, 0x1d4a95c5381d39, 0x42bef24297525d71, 0x10a9417e903d74, 0x43aeedb5b1ff6ec5d5ad76, 0x857c1c297525d89, 0x10a9524929700d8f,
0x854d2428fd25d90, 0x21528129700d94, 0x10af83850525d98, 0xaf83850525bda, 0x84aa08252ee9525d9e, 0x10cb74c3956ce72b7da0, 0x742e98f3ac57da3, 0x854d2429752592f,
0x10a814297525da0, 0x2bb20a852ed9edc1db8, 0x21502850525bd4, 0x1502850525d9e, 0x16be8fd4f3eff7b36bd7178, 0xb85cb70585d18e3, 0xb85cb7010fd1db8, 0x6564a99569ca70c2dbb,
0x21597792174dd7178, 0x25069287dbb, 0x42be0e174dd7dde, 0x1d1da8f49497de6, 0x5aeee3f53c8d7776bd7de6, 0xe85f476aa792a6eec778b3, 0x1955d1654d4f2590ddd8426a0, 0xeaac8bad92b8eed765bb4,
0x10acbbc9934abbd76a0, 0x2159779326945d7664, 0xe85dd32ad5aeeed656a0, 0x32ad4cab4f20ad4755, 0x19593655a28fbd7755, 0x7665df2ad6c86ca1bd7809, 0x4b2fbaf2ad6a6ca1bd7809, 0x42b2ef242945d7664,
0x8565c1c2945d76a0, 0x74a0d0ab96765809, 0xecbbc80aaa729db6f7db, 0x42b2e2f4289d78b3, 0xecbf9546ae9676fa40, 0x2ee10e5c1b5d, 0x8565c1c289d75ab, 0x857c1c289d7747,
0x42b2ef242ec8a52dd, 0x536e9539580b687d, 0x536e95504132b68b3, 0x20290eeaaa6542e50ec82756, 0xceac9bd55325714abbd28d6, 0x42b2ef256b28a5752, 0x8565dee18528a51d5, 0x87a3f0e1dcb608d6,
0xaaacbbe416a6ec5b1f994, 0x15d555525d41a6eed4f602d8, 0x9294854a1dfa4b, 0x66565de48528a58e1, 0x2e354eaa9aaad29287994, 0xab4050d65a4b, 0x20003d1643accca9612c25, 0x800990540e4a87c44,
0x27fae3d95353d8e666755d760de6, 0x8a955055542b2ff32193a820df1, 0x11c0352d2a9c8dd216ca820945, 0x5320aaaecc96c22a820df1, 0x27fae3d95353d8e64de76d760945, 0x8565de48528a51d5, 0x15b769c80bdf6285, 0x10acb838528a52d8,
0x2d774a9cafcb4c6a3002dd, 0x56564a1905a918f606a0, 0x8565de485125752, 0x10acb838512520e, 0x10af8385125133, 0x10a9417e3062d8, 0x1d550aa5555a537f092d478c, 0x1dd5992e9ab403e5558a5,
0x42b229217645d778c, 0x42b229214abbd7755, 0x85645242945d760d, 0x8554e2c2bbc8b60664, 0x15996aaa664bf777e71dda78c, 0x104bb20aa9554b6d1a07fe, 0xcaccb4e36fddd8b608d6, 0xaccb64192fddd8b6001b,
0xa42a52429574778c, 0x21599552aaa9554a70a95552a08e1, 0x10ac8a48528a501b, 0x9bacce8496a461dbd71d5, 0x21591545934fbd7664, 0x2f6904aec95e7778c, 0x42b22a8a14fbd7664, 0x14aa84ddd721d555557424fc,
0x21d95550caa523aaae8420a86c, 0x42b229214fbd71d5, 0x2b33a15505fc7dd5979d74fc, 0xcacce8496a461f9d7664, 0x40566555520aa83d006bc, 0xaccca95d5720f47d7755, 0x2f6b33af5c83eba1f9d78d6, 0x8564524289d71d5,
0x190b6854fc, 0x25d96aaa9554b6a9512060d, 0x9d6656401ac86a8e1, 0x4bb3a15552ca9fc99ee7541947fe, 0x19599d092d4dc84f6092f, 0x157b4a5e5695d9f120940, 0x976742ab7f33a3e811f945, 0x82aaa964b2af4820994,
0x55ef65642aaa5953f94dce8a07fe, 0x10ac8a485125752, 0x820833a951a57fe, 0x856462c289d71b8, 0x644c80697fe, 0x12ece955d6d55eb42292f, 0xabacce95d5720f47d7124, 0x55ed6674b6b9296f465777755,
0x856434289d71b8, 0x2000007945928011d5, 0x1000003064f6955528015ab, 0x4d6d6674aa999d95ae8caea06bc, 0x10ac86851255ab, 0x2150a0851251eb, 0x21502851256bc, 0x46e31d614b6bd7752]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked39 : checkPacket oracle packet39 state39.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state40 : {s : Snap // s = advance oracle packet39 state39.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet40 : List Nat := [
0x46e3705615ebd7755, 0x11ebf96d4ee359098747778c, 0x57c1c289d7747, 0x419566742b26a74acccbe8c15a78c, 0x654d514289d7664, 0x54d514289d7664, 0x54d24289d778c, 0xa814289d7124,
0xaf83851256a0, 0x13ac8a5900a5752, 0x46a16bcad43a5760755, 0xeaaaaaaa5556ee542eb2d8a07db, 0x42acaaacb55532a11d32fa501b, 0x5562cf7125191, 0xaac58512501b, 0x19502851257db,
0x4bb3a19355381bd0208d0, 0x25d96aaa964aa1aade08d6, 0x326eaae803d0208d8, 0x150285125755, 0x9253cf81a58d0, 0x5c004008d8, 0x1570001d78f4, 0x459290a545a964492f,
0x3ee6920fabd7940, 0x12814a089d7945, 0x1d3919dccfb2a587477990, 0x74a0292a853677994, 0x12814289d7866, 0x261cefb7cb381940, 0x26a8a504ba9d7940, 0x927d28a5990,
0x269214ba9d7940, 0x7c2eaeeefdaebd4e586e, 0x135bab5945d786e, 0xda989708329284787c, 0x13709290e449cf, 0x26aa742945d79d7, 0x800005ddfaa8ff675a7aa4a, 0x26a8ab5945d78a2,
0x26a8b26945d758a, 0x80001baa98377f1841478c1, 0x4d5142945d758a, 0x135ba14a7fd78a2, 0x26b742945d786e, 0x10bbebf16ed4e59d7, 0x3f26eadfecb9f6a7d7310, 0x10b9a686525f73fd79d7,
0x10b9ba0cccc84b6a7d7a4a, 0x10b9ae51865c7f9fd7aba, 0x4d242945d7310, 0x214afdfabd78a6, 0x7cd6919caf61f81a4a, 0x1f35a477ab347d7aba, 0x1b56964555d990fc57ad7, 0x23ac06741e82ae7,
0x102f66425db500ab03, 0x26d8f4a089d7b14, 0xf819370832924c4b15, 0x10d4d55775ddd90aed855dc4b23, 0x36ad2aeaeeec8576e655dc4b23, 0x92025527643c82b27, 0x26b74a089d7b44, 0x1306dd9517e9d7b59,
0xda9ada99d2a47b67e34b73, 0x2d5535c85b2b20f7744748, 0xf9ad2a67d5550a4637fd7152, 0x26b7540867d7b7a, 0x26d8f4289d7152, 0x943f55545ac82aa5, 0xa98d5432dd55516aabaa954aa5, 0x3e6b7b973eca8b5f75bd71a9,
0x7cd61973eca9235f75bd71a9, 0x26b9f4289d71a9, 0x26b74289d7152, 0x7cd6919d4210fc571a9, 0x5e4d721b973f2cc86d56556444d0, 0x4d24289d71a9, 0x4d73ee9d55d06c1fd74d0, 0x814a089d74d0,
0x42e5b99d22b41d77fe, 0x830c289d77fe, 0x40ab589d786e, 0x814289d78a6, 0x1d3585005360936, 0x10a57e384994, 0x32aa592adb99da2c949c6, 0xec9a4850ce588a,
0xec9a48512588a, 0x129a48512588a, 0x7d65dec9a0860936, 0x2a6e5396cb0df45949c6, 0x1759dc528060a4a, 0xca9acf3b6fb338f4594a92, 0x250285125936, 0x2172805053609c6,
0xe9a49411257b6, 0x9a48c3125152, 0x9a485125898, 0x102851259ae, 0x10a9a481a59c6, 0x197728031659c8, 0x129a481a5a92, 0x66540ab3c5d7aa5,
0x32b218d259345d7aba, 0x32b218d2db0c5d7ad7, 0x665473a4245d7a5a, 0xc825934b38a5aba, 0xcca814245d7a5a, 0x66546a5603d7ad7, 0x4a352cc9ad4fc57af0, 0x85da506024afaf3,
0x332a3523acdd7af3, 0x94ed3e9c2fb14, 0x66546a40dd7af3, 0xcca8140dd7b44, 0xca965848b60b59, 0x19950281a5b59, 0x42a352b3c5d7428, 0x17b49c6672c9fe45d7aa5,
0x17bdd27642b149d4b7a, 0x8546a40645d7aa5, 0x8546a4245d7428, 0x10a814245d77bb, 0xbb831981b307c574904, 0xb8679b33966f7dc7d7a5a, 0x17bdd27642b0dd4af0, 0x8541da404dd7a5a,
0xbfaf56e4c6e94777d1ba4, 0x8546a404dd766f, 0x94e0f4f6f904, 0x10a8140dd7af3, 0x5ed277ddd95d5fc8a5af7, 0xbda4e538338b606ee, 0x87775ba958badd4af7, 0x437a0b58e15b2a,
0x2150281a56ee, 0x250281a5904, 0x1f18020ce81af0, 0xecb42675bbae74754b2a, 0x177952532906754a570c, 0x54d0a40645d7a06, 0x2a6fac04dd7aa5, 0x654d2404dd7b2a,
0x2000003f60f029d7b2c, 0x54d2404dd7b2a, 0x237193bb224a9d770c, 0xa81404dd770c, 0x13b8b21818c6, 0xa8140dd7ac5, 0x366af2550554f94b7a, 0x2aaaab630eecaefaaa94d5949a8,
0x1502809a56a6, 0x119cb90c3b3716, 0x150281a5716, 0x81404dd79a8, 0x8140dd7b7a, 0x10281a5ba4, 0x2102133c9bb3a7f7bb4, 0x10c921fb28fd64bb57bc3,
0x213ac2679374a7f7bb4, 0x21396679374a7f7bc4, 0x32a1b5e830f943f5abd6, 0x109d7aa92987f4bf5abd6, 0x800bd19ad5e96644fbe2, 0xcacd966d08d66564dd4150fc03, 0x86e55613381761c25, 0x215196675af67457c03,
0x109d7aa6004361c2b, 0x42a32cce1767457c03, 0x8546599c2e9457c25, 0x84e69caa1dd2821c79, 0x854669c2e9457c55, 0xca86d690cf87f643f5ac79, 0x42a358533a0e9457bc3, 0x15342a59bf2ec85a152,
0x2151ac2b3b2672ebf813dd, 0x2159b5855fee7f675cf57c79, 0x215342ae0cd9f865b57c9b, 0x42b36b0abfdc97f5cf57c79, 0x42a3585326e9457152, 0x5321c1041573dd, 0x10de82c29281bb4, 0x3ef06aaab2ad08d757655667c2c9b,
0x6ca04a9255db086f4b32ae1d482acbb, 0x2e07546b5c769506ccf, 0x215f54dca9675ff4edffc2b2e, 0x21519699d75e9457280, 0x2d5955533827f7b2e, 0x100002ed87ad99537083e32fb87, 0x42a32d33a0e9457b2e, 0x104aa82bb321795595590fcdbeb74e9547a8,
0x2d04c82bb321795595590fcdbeb746a967a8, 0x566d2352cdcefe94577a8, 0x876cb6adddad8cf50f8bf, 0x1b01edf92957b87, 0xdcdcaf547faaa7e01bc3, 0x202b2b2154ca8f6a44cd7, 0x10acd96997fe94577a8, 0xaa5dde6d649bf081578bf,
0x2eef655fdfcc8157d31, 0x42abefae359d97fea8255a2af, 0x215196997fe94572af, 0x920925741e8002d42, 0x40006ac93fa485d6c, 0x42b36a51aa8e42f2763fbdf7d6e, 0x1d959b76ca8b614a9cc71d71, 0x42b36e2aa97e763fbdf7d71,
0x42a32d3235e9457d71, 0x2db0e55421959083f26d89, 0x42a32d326e9457152, 0x1032affe94157bc4, 0x10acd9695efe9457c79, 0x43b65a5fe6ff4a7f7b0b, 0x85460daa9a43c7bd6, 0x2159b5855563bf097421d71,
0x2159b2d23fe94577a8, 0x21bd2d251fe94157b0b, 0x42a32d23fe94572af, 0x42a306efca0e94572e5, 0xb6d615296ef74a7f78bf, 0xeac8559d54db8dff26b0b, 0x402aaab2ad08d4fcee554ffc2c79, 0x2a597552debfbfbf9de9457c79]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked40 : checkPacket oracle packet40 state40.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state41 : {s : Snap // s = advance oracle packet40 state40.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet41 : List Nat := [
0x42b365a4a0e94572e5, 0x85465a4a0e9457792, 0x43a2855424ee94e68bf, 0xccacda946aa390bc9d827f7b2e, 0x42ea81d53c04c79, 0xb86b8b21e54692803c9b, 0x42b3691aaf67cef4a7f7b2e, 0x44caaaacfaaedcaaf55d4dcef64edc6307,
0x32790d6b577af, 0x2baaaa6ca95f55f7767457307, 0x56aaabb632ebaaceeaae81c9b, 0x2159b2d21767457307, 0x42b365a42e9457307, 0x85465a42e94572af, 0x10edafd6174a7f7792, 0x3200006ec94e68bf,
0x876c95cfbf4a7f7b2e, 0x13f8357c03, 0x17555d5f175757655574e6c25, 0x4003ea82b25765574e6c9b, 0x200026564fd905d89, 0x124007a81c295081d8f, 0x253555d9b53731c84fd675574e6c25, 0x210003a81c29501d90,
0x80e8155929407ad9f, 0x11e817603552dac84ab6eab76ef3f26dab, 0xd80ebaa857cdcdbe6bf3aef27f764d, 0x4b00039654ec94e6dab, 0x217a6aabb3e6e639098e74a7f764d, 0x2159b0391674b2d764d, 0x566c0b28f550002c25, 0x46b2b204aea801096c284ccf,
0x8d674090a82ed64255754a4b24accf, 0x10acd8d79374b2d7627, 0x2159b039374b2d7627, 0x100002f5409ab95e906a64d, 0xc8a159000c26c43, 0x42b360726e9457152, 0x80ac855900f2664d, 0x45875d43217d50ce6ea5979f7b2e,
0x8565d5217d50ce765979f7b2e, 0x42b2ea06174b2d7627, 0x401aa554b691424ab2e, 0x8565d40c2e9457627, 0x8566c0c2e9457152, 0x10a8c0c2e9457792, 0x17ba8024a4ac9e, 0x852537b8692fccf,
0x4f36b0a4a6f0c35a137, 0x2b360da4a0e9457d2c, 0x2b360da42e9457db8, 0xa9a1496ecaaa7eef7dd2, 0x2b2ea5a4a0e9457dd2, 0x2b365a4a0e94572e5, 0x8d65d4b550450e4ade6, 0xacd9691ff4be777a8,
0x159b2d2174be777a8, 0x9e64d6abaa1085fe55767a597, 0x17c983040a1555abf, 0x11acdbd6554213fca8a55a597, 0x2b365a42e9457307, 0xdad5c06e9081555597, 0x100005b99f715250754217f73dd, 0x46aa89550f204597,
0x159552aca5be1847b5b27a8, 0x2a5d6ac8003bb6, 0x169c954e9475a8257bc4, 0x46af2a5a461ea8157c3b, 0x5c06150fdb8, 0x5465a42e94572af, 0xc8763841573dd, 0x3bfe0caeb57c3b,
0x4f2ea4ac2e9457c3b, 0x566c0c2e9457152, 0xa8c0c2e9457792, 0x2b2152174b2d7a4e, 0x5642a42e9457307, 0x17bdd07d9de964ac62, 0x564342e9457c62, 0x19d00b574dea,
0x546a4a0e9457df1, 0x546a42e9457e02, 0xce85abdfe06, 0xa8142e9457224, 0x202929774b977792, 0x19d9752cdc25d2e8c355ae08, 0x2597556d99ca0ca8c355a6b2, 0x81ca8d757273f3f7b32a3b71aeafa8b,
0x77d64592ae56656644fb3a, 0x4a1ee7609e1184b23e4ad6e0b, 0x3a5005320d40bd905e13, 0x1287b9a951aaccdcaa98d55b2b32a72f3696e0b, 0x332bfab975f2bb975ae75aa8b, 0x41d46a8abea6a452b4c, 0x207caa521f20024ae0b, 0x4003d4203950a87c4e0b,
0x801eab20664ceabaf2fbad377f5ae17, 0x21590a92e975ad5aa8b, 0x42b21525d2e895ae08, 0xccfa96e64ceabaeaaeaaba9597f5ae17, 0x332b6af994aaebaa8f5ad5a280, 0x42b21525075ad5a280, 0x85642a4a0e895a280, 0x23d750601826b2,
0x2b25da4a0e895aa4e, 0x8f5d57326751bdee3f5aa8b, 0x5642a4a0e895a137, 0x5642a4a0e897307, 0x10aa9752d695e9b7aa4e, 0x373376bb33a874bbea9f7ab2, 0x6e64abb33a874bbea9f7ab2, 0x8c76e793397653e77b57022,
0x546a4a0e897022, 0x148cf1819198, 0x546a42e897198, 0x253469977307, 0xbd40a4af792, 0x1334064843c82ab2, 0x4a05dd2a80005b58, 0x940102aaab239f55539f91ac8ab3ad68ac,
0x2928a5bed9f2a000c4ac8, 0x42b2e04e7b2e8675a8ac, 0xcecba92a706566543b2155ac19, 0x2a6325419fb2e8557d2f, 0x765d4d6ae566566452fb3a, 0x19d975254e7b2e8c655ab3a, 0x131ab8001b55ad2f, 0x8565c09c12e8675a8ac,
0x8565c09c12e895ab3a, 0x2aa137e4a1e47b26ae8, 0x2af02a9ba859552ddd557dc66fa80c19, 0x74000d40fd5503df1, 0x87a12a6ea1656d4baeeaabee32eaaadaa80c19, 0x292814d5d416aa97aaaa5000e08, 0x2784bb8995fd28557dc6ff2aab6b3a77c19, 0x100eef322eaaa9ea5dd556d42d55456b41,
0x13c254dd766532b6ab33aeeaabee335d55456c55, 0x80d0759704277a8f4fa75ab41, 0x8565c09c2e8675a8ac, 0xaa85c3970c1a76ae8, 0xb8ce5f67551cbd547b55ab41, 0x1550ad92a73c9f457b55ac19, 0x13b02155355e4ea1f3a4ac55, 0x238002da3d65692e08,
0x2087aca5acaa82d4f86565692e17, 0x8565c09c2e895ab3a, 0x2bba280875c99b55ac19, 0x21d9358074f9b55ae17, 0x405ba96e83d02e18, 0x42b3264a9ce3d0155ae20, 0x856439c2e895ae22, 0xba4009fb55ae24,
0x74c001afe27, 0x11b86950fe29, 0x1f59b7da9c2bc2350f3a1, 0x46b364a9c2bc2355a3a1, 0x2ab2e04e1756f5ab3a, 0x6556439c2e895ab3a, 0x37b201abec8cf57e2e, 0x9e5deaaad07675d436157e2f,
0xb8edf67551c9e54bb55ab41, 0xbbdcbaafd6a4ce8a155ab41, 0x756439c2e895ab3a, 0x8990ceaaa1d3aaab41a90a572, 0x56439c2e895a572, 0x10136ee55d68556c2b24a682, 0x6c0865d56421735f3398e55547a750fb41, 0x1b680b252d3f6142a82c3b,
0x104aeccbdcaf99cd42e6f3e19f5ae2f, 0x5d54a92f555565564f361e32, 0x98000ad09d2501e33, 0x404aca58665ee5433e672da842e34, 0x8000d540e150aa8ca6e35, 0x45aeebabedca28654619f5ae32, 0x6c097fd9d2d55547ee54bdb57ca6e37, 0x76656d746531a6ee655ea77e38,
0x57565c3142ca8675a682, 0x3a014a3d540e152a8ca6c25, 0x57565c3142e8675aa19, 0xe81380001bb24ad2d, 0x42b2ef31c2aaa8675a71a, 0x2596849fe8050947a82ab9, 0x803954a43c0ae2f, 0x490d95485545a82e32,
0x21597798eb5ca8675a178, 0x57565c1c2ca8675a178, 0x57565c1c2e8675a178, 0xcaaaaacaeddcc0b5b2b262b1, 0x57564342e8675a2c9, 0x8564342e8675a593, 0x56422ac8436932662d, 0xaaa85aaab263db5bb24a682,
0x2ab3259555931edadd9b55a682, 0x5645242e8675a682, 0x564342e8675a1cb, 0xa49b5005f771a, 0x2aee1042aa6db9dc81c6a8ac, 0x75564538c2e895a9ee, 0x64df6d7ee536654637f79e0, 0x85645242e895a9e0,
0x1d9d97f95c676157a19, 0x5645242e895aa19, 0x2baa6bab830df5aa9f, 0xb40a12c80c5006ab9, 0x85d0108ba11e2806c19, 0x86000f6c8b5505dde, 0x6c5d0faaeac85cd7ef54732a3ddf0f2df, 0x200035550b470ecaaa87ab9,
0x3604235999f3735b5498cdf4772150fb41, 0x1b0211acaacf9b9afac66fa3b97f0fb41, 0x2968685dd543baba72a50ec87d2501dde, 0x22f576c33e6e630ba3b97f5a373, 0x94001f41659d01b41, 0x20001d164f2ce9c6dde, 0x1b176676f565e4dcc77bb732a395df0f2df, 0x4e536555646b50f930,
0x7556458c2e895a2df, 0x11ebaa6aea9e1a6373, 0x8564342e895a930, 0x564342e895a9ee, 0x1026aa7041182ab9, 0x42ae3aa80cacca8a12fc3b, 0x742e805cb7b50fc62, 0x2a3deaa564ead9177214bfe32]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked41 : checkPacket oracle packet41 state41.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state42 : {s : Snap // s = advance oracle packet41 state41.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet42 : List Nat := [
0xdbba8674ea3931af721fb0ae34, 0x854d2412e895ae37, 0x10a81412e895ae38, 0x235745d55695c282ae39, 0x1b9552eeaab543b2a1070ae3a, 0xa81412e895ae3a, 0x85479c2e895ae3b, 0x10a8142e895ae38,
0x11c2071df80421e3b, 0xa8142e895ae38, 0xa8142e897224, 0x43b6f3b33cbf7c57f5ad70, 0x2159b79d99c17728a55ad70, 0x852fb33808557e39, 0x42b249d99c1770a895ae3e, 0x20005774075481e3f,
0x21c002c21061283316, 0x201bc0e66565742e757770a8463f651, 0x20006ad0430eaa94e4aa8d, 0x5542b2bbaa1aeeaa854e4aa8d, 0x400043214964c83e40, 0x20002b2968e0c87e43, 0x2000021095e12832fb, 0x2900de06ab32b2bbaad75d0a854e4aa8d,
0x45003c2168fa15083e43, 0x642b2a950d5675542bf24ae43, 0x42b25d99c1770a8675a2fb, 0x42b25d99c1770a895a2fb, 0x3b6f3b6825211651, 0x6495d9001c2e3e, 0x755c12f916aaaaaaa0ae2c9d819bc, 0x10acd83661ddde5c39f5a91c,
0x42b25d99c1772895a91c, 0x55664292e57556654e4ad70, 0x806e9035599595dd4b9dca9daa854e4a316, 0x806e9035599595dd4b9dca9fa854e4a316, 0x806f3656e67656cf6fdf654fd42a6e4faa8d, 0x42b25d99c1d28675aa8d, 0x12a92603d21d70, 0x470810a5425bf01ae43,
0x10eb86766726fcc6ba150dae44, 0x10eb86766726ed457f5ae44, 0x42b25d99c1d0a895a2fb, 0x8566d6ba6756cafb8557316, 0x42b249d99c1d2895a919, 0x42b25d99c1d2895a91c, 0x124032f9bc, 0x400f0eb86b267075fc39f5aa5a,
0x400f55902aa6e6753fa5a7a4ad49, 0x1555502aaaa24141e39, 0x400f5599515564ce08fc57f5ad49, 0x46582d83095054217a92e43, 0x42b24e99c1d0a895aa5a, 0x12cdbfced5d284675ad49, 0x42b24e99c1d2895a316, 0x1b00c7a6efa87670655fcde44f919,
0x2902522ccad8472aa6750ecabda863fa8f, 0x200d4c66ca9d3e6abe09ba85667c2aa06, 0x8564299c1d0a895a2fb, 0x36af51aa01579aa, 0x43a3bc99dabaff2b9f5a97d, 0x8564299c1d2895a2fb, 0x1db79db41f36197d, 0xba86f4b6a02419bb,
0x1d095d550d98fd56ddcd6d5762fa06, 0xaccae8472e3775d599bb7f5aa8f, 0x40002a4754b5c24ab4b, 0x42b22aea41d0a895aa06, 0x9cb0a9a151ae02a5a, 0xacea9237d1c369d0ecfa8f, 0x42b21bea41d2895aa8f, 0x201eda0c2baa52afaacec855c24ab77,
0x6f4b0afccaeaec966d5dcd7e66c24a164, 0xf842191d756642ae1f5ab77, 0x200dad0b48ea15c24ad49, 0x42b24ea41d2895a164, 0x11c003cd3a92abf24a316, 0x2a15596d46b3aabaabf24a316, 0x40000fd027b24aa06, 0xc94025968b59934e4a83a8f,
0x27acedaaceb9cba96c2fa50c0aa8f, 0x80050ea9a35d2854e4a302, 0x200d408b5d5d06a683b86, 0x5a0bb91e190a4b70e44fc3a, 0x2d05d92f999573552a46ef761f59f5aaa2, 0x100e0d554361b3551afd5ddd6c239f5aaa2, 0x9eaaab32eab39b37d6abbbf84675a302, 0x56015343d4a000316,
0x2bab2287741d28675a301, 0x5756450a41d28675a301, 0x856450a41d28675a301, 0xaaf947728555a302, 0x20b0e155b99577575b715c721d97b57316, 0x82c1a8556c2af6eb32a0eec84a55a316, 0x400015d5d06a6a81958, 0x9eab32abe99759d076ec3b255a92b,
0x42b217741d28495a316, 0x5a0570ebaaf2bab2abb23dafe4a4a31a, 0x42b217741d2895a164, 0x15d59b2b85574b71e4a302, 0x85642a41d2895a302, 0x2b25d99c1d28675a316, 0x564299c1d28675a92b, 0x46b25d9d83728a150f958,
0x7643912ba7a9bb, 0x23592eccd0b94257f5a958, 0x47b60d9d8631a150fa8d, 0x2f673e529aba7a9bb, 0x3ab22bd99c1d2895a658, 0x2b22bd99c1d2895a316, 0x2b25d99c1d2895a91c, 0x80e4a84da082958,
0x5f566d6ab26b09dcaaea84c650fa8d, 0x75645099c1d2895a658, 0x5645099c1d2895a316, 0x564299c1d2895a2fb, 0x3332500ac8aa0aefa91c, 0xb980e9280ca6a8d, 0x200e18554593f557b5909de7dcf42a8d, 0x56450a41d28675a91c,
0x37aab657738ceba57b57b7f5a92b, 0x3ab2287741d2895a92b, 0x756450a41d2895a658, 0x56450a41d2895a316, 0x5642a41d2895a2fb, 0xa4ab20a84155aa8d, 0x41aaec9aac8dd5d432f3eeb3e15f97f63c, 0x2bab36b7b2fdd67c39f5a63c,
0x5a0b0eab3373aef6a115d61d97f53aa8f, 0x2bab36b7b2fdd67cbf5a2bf, 0x42b36b7b2fdd67cbf5a31a, 0x2558e404aaef31a, 0x756457b4820895a2bf, 0x56457b4820895a42b, 0x1db4cdb7c0324a615, 0xa98ed2f55554ab9d547f34a63c,
0x564bb4820895a615, 0x5774599dd4c82a1f9f5a63c, 0x856450ee8208675a63c, 0x8d5512aa1c0097d, 0x10ac8a148208675a301, 0x11b806950fa8f, 0xa6740a040adaa99, 0xac8a148208675a91c,
0x5756450ee820895a2bf, 0x856450ee820895a2bf, 0x7566d61555b4f997f5aaa2, 0x10ac8a14820895a9e0, 0x47a15664090aaefaa2, 0x5f7459959dbf90457f5a92b, 0x56450ee820895a2bf, 0xeac8a14820895a658,
0xac8a14820895a316, 0x6ca50495556640b5442b, 0x102ba9eb3aa1ab98d66c3aaabe9b4ff42b, 0x2fe50495556640b5492b, 0x42dd6de1ea6afeb74ed49e0, 0x114036af0aaaea86b22ab567deb21542a4, 0x2282d5e1555d5b9955572acd8d5d67cbf21542a4, 0x15f00000412812ed,
0x2a7aa5d42ab655905d67c39f5a2a4, 0x8c000ea5b04194aa872ed, 0x5c02d6c2d4b655550c9bc99d436a94a42b, 0x17340aa528000792b, 0xb9aa0575b2800079e0, 0x575642ee8208675a164, 0x362e9d5566564219f3b3551a842f2a4, 0x21eeeb650eab2ab6309c9508142b,
0x8000ad085cd08163c, 0x200177420869908130d, 0x400dfaaaa5355999b30f8cab36a5b59f36ab4, 0x575642a41758675a2a4, 0x100f62e85d5542ae09cf9bc9a8d43e355aab4, 0x807b1552eaa5b084e7e64ceaf9f5a546, 0xaeac8548208675a164, 0x10ac8548208675a164,
0xac8548208675a164, 0xe9d642ae5d1bc82abb6e155a2a4, 0x127ca1b3a7799e412c9, 0x3ab21774105ad5a2c9, 0x1552baa6cba3755055742155a2a4, 0xda9ebbaea9b2e8de6cea5d7f5a2a4, 0x3ab2e7ee820895a2a4, 0x75642ee820895a2c9,
0x5642ee820895a2bf, 0x400354ad05c950812ed, 0x1482fcae4841e63c1301, 0x40586fad85765272ab2aaae32acbcbc8d574e5c1301, 0x5493392555302, 0x4055754955d51e4002148, 0x10161beb610aaa854e557555c65597975aae841010, 0x1010c921900f204148,
0x401c042d0a8646394e59d04a301, 0x80038ec215559953955595579b2acbcb95d57427a010, 0x360caccada6e6cbaf2eb55d997f5a010, 0x20025575408c950812cb, 0x157aa854d1aaca5576c2a2ef, 0x3ab2e7a41064ad5a010, 0x5e1faf767199c97f552cb, 0x3ab2e7a4105ad5a010,
0x556557d37aa14aa82ababa7a2cb, 0x522aacaaa8772aa10ccd9d4ba7a2cb, 0x7565cf4820895a010, 0x2924a4e819ff5a2cb, 0x404ee564150a4b198c172ed, 0xeac854820895a2ed, 0xac854820895a164, 0x26e84ea55ba35db19ddcb2a59373d6ff2ef,
0x102abb26aabf5bd3d9bdf8f540a2ef, 0x40032aaaa33cbef9d5cdefe563f2fb, 0x101caa53e2e82301, 0x7564524f608675a2ef, 0x1275645f536e554213b97f5a2fb, 0x8450eacbe9fa7b053a55a302, 0x49d59717a7b057655a2a4, 0x93ab203a7b057655a2c9,
0x96deaaad55fb0853a57302, 0x94010ab2b2eb2397df530d8fd3a2f308, 0x402e92b2bfee7351dae542b337650f329, 0x3ab2ef24f60895a2a4, 0xb861555594924a8d2b572fb, 0x10e93aaab325f59284ea61fbb7b572fb, 0x7564524f60895a2a4, 0x1d5917c1ccaa842619f5a2c9]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkPacket oracle packet42 state42.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state43 : {s : Snap // s = advance oracle packet42 state42.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet43 : List Nat := [
0x7564524105ad5a2c9, 0xbeacb86b6b69baa84323f5a2ef, 0xeac8a4820895a2a4, 0x107656c720e9439f5a2c9, 0xac8a4820895a2a4, 0x14bac9ed6f41085c6d572c9, 0xeac8cf7faad05c66b572c9, 0xac86820895a2c9,
0x564519c05ad5a2ef, 0xac8a3380895a2fb, 0xa9ab810aa9b6e772ff29c6a302, 0x56452405ad5a302, 0xac8a480895a2a4, 0x159b48c0bfa8bf5a2fb, 0x3ab2fa7d480895a308, 0x7565c3d480895a316,
0x190ea1684155a329, 0x205742ecb802355542b, 0x1d597d0d33a68675a178, 0x4007de0acdaaac85d667664273eabdf53a42b, 0x1d597d0d33a6895a178, 0x3ab2fa1a4a6895a178, 0x66f4ef684155a42b, 0x7565f43480895a178,
0x7565cf480895a178, 0x112a37285415a546, 0xa856be007593, 0x75642a4a6895a137, 0x75664e4eb25ebbc8e3f5a615, 0x290dd49b7d0265f5a63c, 0xeac85480895a137, 0x15992b8cd509b947f5a63c,
0x155992b8c3ec9463f5a658, 0xac85480895a164, 0xde81aaaa843b7fefeb6eaae59f5a63c, 0x46e033a8f5d0000658, 0x1080acbac9cf6b61965dc553a308, 0x4e06aaaa10ecbdfbda855574ca4a627, 0x2b2ea0722967455a308, 0xaa97d2a550a8554fce6627,
0x1bd07550a876d6fcd7d42a7e65f53a627, 0xaa97cee550a8554fcca4a63c, 0x565d40e4529455a152, 0x565d40e452895a152, 0x5666c21735c77639db5552b1, 0x566c0e452895a308, 0x19551dd5df555e5506a3ce, 0x565d40cd2895a627,
0x566c0cd2895a63c, 0x360432a73ba1d35fed766d40a658, 0x10015516aaaaad0834aaa85662, 0x2014a2cadaac85d5dc2a1b5b395b01a662, 0x565d40e44895a152, 0xacba8180895a178, 0x7566c0e44895a627, 0x566c0e44895a152,
0x5664d2f6faaafd95035a14d, 0xacd8180895a14d, 0x13fb820972181152, 0x4f32a70ae42372855a178, 0xac8680895a152, 0x2bea5a41d2895a178, 0x552287f7061572b1, 0x26fd28a1572c9,
0x2e3fd28a150f308, 0x1577c852a1dd7f03627, 0x5465a4d2895a2b1, 0xeaa9cdec854abfeea092658, 0xd853b377b333bb219b51966514, 0x57d5614820895a514, 0xecddebcd96f2282157662, 0x57d4b4820895a178,
0x3a131c86e3797538a55a514, 0x17b35846e379b3895a514, 0xca8aeeb2ad4dc94f50f662, 0x10d5414a8b554c84669, 0x8575432375953564aa7fdbf73b, 0xa8cb4820895a178, 0xa8cb480895a514, 0xa8d480895a627,
0x2a0806082662, 0x19551dd5d6e9f7f01a3ce, 0x1155d24a80773b, 0xa8c0cd2895a3ce, 0x1518180895a79e, 0x150280895a152, 0x1502808977e3, 0x4210ca4e90a8ac,
0x65d56f6672eaccca455a8b4, 0xacbaaded25dd90455a8b4, 0x564c19420d9ce4a8c0, 0x1d92dfd6cdf5a912, 0xec9adecce506ce7f5a919, 0xacdaded25dd90455a91c, 0xacbaaded25dd9055a010, 0xca9bc98e4299591d6565740a508,
0x52f36f023a4355a9bf, 0x8594d28725000785, 0x2aab33b32eea736aa6f213aaa846a28b, 0xb4fd1401e4450b, 0x4fd165215993e764450b, 0x32b327732f673ea109d5575740a28b, 0xacdaded25dd9055a010, 0x159b5bda41d9055a010,
0x1b99b575d9ad2aa178c2128b, 0xdcaafbaeda95d9b28c212e2, 0x2a35bda41d9055a2e2, 0x5460da41d9055a28b, 0x12ad876b6bc59f5a508, 0x642e3d872d8ef61585, 0x1597558525dd90455a75d, 0x1b5875e7f97f785,
0xac9abecbd2d9c21577a8, 0x6564d73265e96ce7f5a7a8, 0x764d73265e96ce7f5a785, 0x159b58525dd90455a2e5, 0x2b36b992ff66cdf5a75d, 0xebaae64ce096ca9f5a585, 0xcac124af7a8, 0x764d732672ca95e19f5a8b4,
0x15d96cc99ca0ba82e150da91c, 0x66564d732672e95d477f5aa06, 0x37b2d0b423a4355aa36, 0x2b36b0a41d9055a010, 0x8000018cb906e17b572e5, 0xb6543b06a0d26585, 0x157d5cc99c1d0d5a585, 0x2086080275d,
0x546b0a41d9055a2e2, 0xc9bce3fb4d9c7a585, 0x21aaab26f59551bceabfdb468b4, 0x980b534e484491c, 0xae996abbb32368212ad62b7, 0x2b365a41d9055a010, 0x2d1dc982dec212f2b7, 0x9a0559d0a80c6585,
0x107e9427843a928cb, 0x42aba6faf72b3aa4c84c6e75b2131, 0x774baf65f96f84c7a157a06, 0x5465a41d90455a131, 0x5465a41d9055a131, 0xbc3e19f5a2af, 0x2b36599de7055a2e7, 0x5465a4d9055a7a5,
0xbd800e195912, 0x800039459725142e6a06, 0x36684e9ce4aa06, 0x2aaaa684ceb7951be830aa42, 0x24eca97660ca1421a4d, 0x125676d5b660d4250421a4d, 0x32b36b099c1d7d02aa42, 0x7cbb2a395d199d5edde554aef26fb24b1,
0x2b36599c1d0d5a4b1, 0xe8032e83a42, 0xa8cb52775f4df5aa4d, 0x5b3e5b3b54fdaebe9ce4aa4e, 0x208000164c83a75, 0x20b09c257acc9bf76501a8b, 0xe80ee500bb1ed87a8d, 0x5765642faa565656c52911,
0x740d9d2e556403ac83a98, 0x4100006a975692aa5, 0x1d00b4b3297d95955d0556dddecec37f334, 0x100d9edb59d95f4fadbbbd99a4a334, 0x228007841ea975692911, 0x557d6154b75f4df5a911, 0xa8d6154b75f4df5a911, 0x7dc1252e83a8b,
0x151ac2a175f4df5a911, 0x54699b597ad4ba57f5aa8d, 0x5465a41d0d5a911, 0x5465a4d0d5a2b1, 0x2b364a9c1509e75a2fb, 0x1000ba0c91ac9bc94f44a4d, 0x40005cd9046aaaab3b3e72fa8d, 0x1d555086aa35baccb4a55aab2,
0xacd9a70767fc95aab4, 0x159b34e0ecf875aab4, 0x55ee16f2a304ab8, 0x2a334e0ecf875aab9, 0x2b364a9c129e75a2fb, 0x159b34eb7d9055aab2, 0x15757a8d50bf5aabf, 0x32b6fb0eb3b6fabf5aac8,
0x159b5fbd2bb36fa637f5aac8, 0x1b0eaab2595556a8407aad8, 0xcaaac9ad555aa1955a85467a9f0, 0x1555b254ed5286cb5a9f0, 0x2b3669c1d9055a2fb, 0x55ee16fa31c19f0, 0x42555c6afe16e1f2ab2, 0x12fe542501ebba14aac8,
0x8d557b2ce9ac12b954655aae5, 0x54669c1d9055aab9, 0x159b254e4e87c275a3a1, 0x8d05954aa84e404ae5, 0x76d7eb53a9eca37f5a582, 0x82aaab4a72ad04645, 0x415a8203d524aaed, 0x2b3669cd9055a3a1,
0x54669cd9055a582, 0x7dc01f26b06, 0x1db70c596c59f5ab0b, 0x1b95b06aec77f5ab2a, 0x6e64deaee64baecb8b2fb3a, 0x75556c0c1d9055ab3e, 0x5556c0c1d9055ab2a, 0xa9bcb554d5cad2abab9c14a1f5,
0xda9bcb7dcad7f502534a1f5, 0x36a194bab841d92d84b3e, 0x566c0c1d9055a2fb, 0x1055552aaa84c506b0b, 0xdabeafdcad52b94b5ab0b, 0x3aadd7f303db09c1b2a, 0xa8c0c1d9055ab0b, 0x817b5b80afb2a,
0x1b243eddf24ab3e, 0x15281373357e64c77b57b46, 0x2b3a52aad8e1bf05b4c, 0xcedbd56c79375d990421b4c, 0xbaeaabcad5dcc2dcc9e4ab6f, 0xaca832aa3eaaaaaca8c26b77, 0x5320b70016d900b86, 0x10021284b559595b51b9565dc2a6e72eeba14a31b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkPacket oracle packet43 state43.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state44 : {s : Snap // s = advance oracle packet43 state43.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet44 : List Nat := [
0x3a015320d6403d905b86, 0x200429906b216847d9901b87, 0x4c074946d084b89, 0xb9e53aaeebaa9b9adab5dd6554dceba14a31b, 0x566c0cd9055a2fb, 0x540eaac9d9f57e64d7a15731b, 0xa8c0cd9055a31b, 0x3a4bbe84aa95929af9dfc357b46,
0x3a4a9baaabd98fd5545505db5b2589, 0x42eaaabd97d4eb483a757589, 0x54606b7d0d5a589, 0x1f243a87df4557928, 0x746f51aba283b46, 0x1b7092794a86ef4a157b6f, 0xa8c0c1d0d5a51e, 0xeba84e60f55ba57f5a589,
0x2b2aaa54baaaf83065450a928, 0xa8c0cd0d5a51e, 0xbd80e1905589, 0x85460da560f5a8e2, 0x12f87727bc59f5a508, 0x401a55d555790da9ba95610ab5a145, 0x4f0810d8e17262e3, 0x80015d555790da9ba94ae10ab5a145,
0x8001595555f0f9ba98d610ab5a145, 0x5465a56e095a1ed, 0x238005b427d08667c0a2cf, 0x800595555f7ca98d615855a137, 0x5465a560f5a137, 0x4a65db481ff9f9f5a145, 0x155d284dec75599142f2cf, 0xa8cb480675a145,
0x159b06c1dedc217f5a2cf, 0xacd83617eec77f5a2cf, 0x566cb33851415a2e0, 0x8001e03aaaa173ca98c157b09491a2e3, 0x10159590aa6547d97a4a30d, 0x5a2967477901316, 0x5555d439553555ee497f5a316, 0x5556cb482a1055a2e3,
0x8000301595550b654c661bdcb491a30d, 0xf835285403b0e4a316, 0x5556cb48a1055a2e7, 0x232d75567cf32a6709d6a777f0f30d, 0x4075567e4f2a6354a9cd96e55a2df, 0x3a4eeaac9eccb9bca98cb3ef3b76ee55a219, 0x8000210aa4b52aea87280, 0x4007490f3333a36967426cf30d,
0xeaaaafbe54ad539b0255a219, 0x7d7465f5282ec21280, 0x55556cb4825055a010, 0x195b90398d42a76a6b55a219, 0x5556cb485055a010, 0x566cb485055a010, 0x5460da4150acb5a2df, 0x2000036b64c192eae17f5a2b7,
0x20000fab26f90a4508ba1572e0, 0x200003557950e54ad557b02153732e0, 0x55465a415b7055a2e0, 0xaa8cb482a1055a2b7, 0xaa8cb48a1055a2e0, 0xa8c1b482a1055a28b, 0x800000d0584212f2cf, 0x228000001810812df,
0x8f476eb327d8ad2f2e3, 0xeafdbb84dd64e35bb0e190a2e5, 0xa8cb482a1055a178, 0xa8cb48a1055a178, 0xa8cb485055a28b, 0x8f4bb53598062b7, 0xaaaaaa9eea56adb99aed1a2a3, 0xa8d47482a055a1ed,
0x557d4748a055a2a3, 0xa8d4748a055a010, 0xa8cb48a055a010, 0x5d55742a98daa48ec21178, 0x557cb48095a178, 0x556f550a74761ed, 0x1000068547d74b864aad7f5a280, 0xa8cb48095a010,
0x1501b042150f178, 0x921f67f9f5a2a3, 0x1518185055a219, 0x151818095a2a3, 0x190064af2e0, 0x25006950f2e5, 0x2a3526c83e75a2e7, 0x2a352b1c9e75a2ed,
0x67655ba950ca86d5e4ada30d, 0x372b325977ff5991e55554275a32b, 0x2b21526c9e75a30d, 0x6e54add4b565556de4fa32b, 0x2af2e97b4accaaa96e656c913ba, 0x19528643b2ab27aaca40a508, 0x201954295992d665644514, 0x40fd0207b24a615,
0x9ded52eea375996daacaa840a631, 0x2a0ed26c9e75a3ba, 0x2a3526c9e75a145, 0x2a5252b1cd9c27a32b, 0x2b4c84194aeaf508, 0x2029066d6c7a638, 0x54a90eca9b36b36f67a638, 0x2a3526cf8c55a508,
0x546a4d90455a2e7, 0x2a1ad2b1c92d5a638, 0x2a6852b1cf875a638, 0x2a352b1cf875a658, 0x11ba42675d8667c6150f785, 0x546a5639055a137, 0x4dd664b2370a954b72aabed5a2ef, 0x1591429367d6d5a2ef,
0x565dd214b5766d43367a32b, 0x462a4055ded2f50b, 0x2b228526cf875a32b, 0x55e5d214a864bebbf22f785, 0xd9292642179d, 0x55fd2f692aa956d77e42179e, 0x153429367d6d5a2ef, 0x1b95002ba61282785,
0x8ee5df66728757cfa17a022, 0x55fd2f6925556d5367a022, 0x2a68526cf875a2ef, 0x1d3a4e3599518c1732b, 0x1d9bf3cd99d423aa8355a638, 0x1d957b58d2ad5ca835a638, 0x2a3526cf875a508, 0x8d4e0b5d309477638,
0x231b92673bacca8417b57638, 0x32556aaa954bab502a658, 0x47b7a52d901779e, 0x832a5999d5486d0842a8a1, 0x654d0a41d9055a2e2, 0x322800357638, 0x54d0a4d9055a2e2, 0x95d6d4e349475042ef,
0x3279d380557658, 0x546a41d9055a131, 0x80000cac8759072ef, 0x546a4d9055a131, 0x11810d87f5a2e7, 0x1180dda8c150da2ef, 0x230128b24a319, 0x8c06ecdf5a2ef,
0xa8d485055a28b, 0x54a90a542e37d04321, 0x271e6b85f4e7f5a4b1, 0x54d0a4d0d5a321, 0xa95bbbb2611beb44a4b1, 0x1559f43d7d57198c174b6, 0x74069247658, 0x5642a4d0d5a164,
0x546a4d0d5a2b1, 0xa8d48095a4b1, 0xa9be755be9976774b6, 0x1d552f9d6409aaad8f5d64de7dcf4479e, 0x55c7904aef2a3048a1, 0x2a68ceb19b9e75a4b6, 0xca801508295779e, 0x1b57ca82d59164d18b4,
0x5fc03ca4a8c0, 0x40004aab5ea0832f9, 0x8000b9b208d5555676452f8c4, 0x2a68ceb1c9e75a4b6, 0x6e402a841ff5a8b4, 0x2a68ceb7d9055a8c4, 0x564519d639055a8c6, 0x54d19d639055a8c4,
0x3eb2280eaa8479f5a8c6, 0x1fd7780ea8b9f5a8e2, 0xcc94a94eea822aeaf911, 0x11accddca82aa16baa75a682, 0x159157ce6c8b675a682, 0x2b228ce6c8b675a682, 0xa8d50a80b504911, 0x2b228ce6c9e75a30d,
0x2a154aabaa8da9750540a664, 0x2a68ce6c9e75a664, 0x17343a4997f5a682, 0x5c601a3f5a792, 0x2e99355382478c6, 0x1f3e8b708ba157919, 0xacbc9d7ce77718ef5a30d, 0x2b2ef19da90255a3a1,
0x1599692a9493255a928, 0xaa9aa8350dbc7930, 0x405a9bc0f67a9d8, 0x564519da90255a572, 0x1055554aa84e404928, 0x2b6e7f3a6b55b85ee7655a9f0, 0x10155b9f95f3deca932e6f5a30d, 0x2bef19da90255a2e1,
0xa85bad54a5cbf255a30d, 0x54d19cd9055a2e1, 0x40fd56cac5133bb2630d, 0x44a852a9552c94b5023a1, 0x2a692b1c9e75a2ed, 0x1b1bc92aea8b9f5a30d, 0x159954aaab4b2ab5140a3a1, 0x159954cbb952aa575140a3a1,
0x2a6926c9e75a2ed, 0x6d4d25631255a30d, 0xb5feb6a4997f5a3a1, 0x228003574b6, 0x2a6926c92d5a3a1, 0x15914aa16a5dfa55a1f5, 0x33a9d372b55665dfa157572, 0x10159954aaab4be9502a580,
0x564524d9055a1f5, 0x54d24d9055a1f5, 0x3e614736f4aeaf2e1, 0x10a9552ab250acabd765c3a2fb, 0x4792552643c0a572, 0xac9aba8eddcad5d9b5040a572, 0x2702dd416ae8d2e950f582, 0x2be0e6c9e75a572,
0x557320811d21aeada58b, 0x10accaaa555a5955aaac3a645, 0x4f0d52aa9475142664, 0x215995554a9554a3aaab40a745, 0x80b52aa9475140a664, 0x1599596d4b9275a1cb, 0x540a6c9e75a2e1, 0x8479bb2150f2ed]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked44 : checkPacket oracle packet44 state44.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state45 : {s : Snap // s = advance oracle packet44 state44.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet45 : List Nat := [
0xa815639055a137, 0x15f0650ea57f255a2fb, 0x367aadec8ab250a8ea15ddf5a572, 0x159904250caaacab66b5a572, 0x540a6c92d5a2fb, 0x1f73856d48ba157572, 0x4f0954b41c6582, 0x543bcd9055a58b,
0x94d599550001645, 0x15995fb42b83655a4f4, 0xa9f9ed5ced2abbf421664, 0x80754b41c4a682, 0xa814d9055a2e1, 0x54d256302d5a137, 0x2bef24d02d5a31b, 0x57c1cd02d5a2ed,
0x134bb2d904af95044f4, 0x54d24d02d5a137, 0xa814d02d5a3a1, 0x7dd3eb58df5af730d, 0x1d052aaafeaafe0f61f25c4, 0x2bef24d0d5a30d, 0x15083c631c15c4, 0x2a154c9aac1cab44a664,
0x202d4c5e8b7617a6da, 0x54d24d0d5a4f4, 0x1f738566beac15a2ed, 0x543bcd0d5a664, 0xa814d0d5a2ed, 0x7c16ecf2950f745, 0xa9a48095a2ef, 0x6c6ea0509945ccf747,
0x4b209850dd9c157781, 0xa814292d5a1cb, 0xa8141ad5a2fb, 0x15028095a572, 0x11aac2671efff69747, 0x2bef0a4d02d731b, 0x7d63ded69730, 0x54d24d02d7137,
0x2538344931b, 0xa814d02d73a1, 0x54d24d3469747, 0x25380969781, 0xa814d0d714b, 0x54d241ad7730, 0x200000a58540569747, 0x4d0806ca96ae6ea795b8df5475578c,
0x546a41ae7730b, 0x546a41ad731b, 0xa8141ad731f, 0xa9a480973a5, 0x1908d21590ed52569747, 0xa8d48097747, 0x150280973a3, 0x15070ca6cf3e4a78c,
0x11bc2950ca6cf2b64a885, 0x23894dbe42118a1, 0x26bd533bfca6cf3212da8a1, 0xeaa4a10833212da8b0, 0x54d099ca3f245885, 0x1503ca6cf3e4a78c, 0x54d0a4a3f2458a1, 0xa9a149461c58c4,
0x2000000394592818cb, 0x15d172046ddfdf18e2, 0x2a15240054a18e2, 0x15914293afecab45315, 0x6e5e14a8343948, 0x54d0a4a0eb45315, 0x54d0a4a6b450e8, 0x17b8007e4a94d,
0x11bc2950976deaae4a9ee, 0x57de149412459ee, 0x15083c51c19f0, 0x400000784ce5990833212da8b0, 0x1396a13543a0e, 0x742eaa80b504a0e, 0xac8a13394124548d, 0xa9a13394124548d,
0xa9a14941245315, 0x2a684d7fbd0d42148d, 0x846f0a5a53641885, 0x237852d29aaa2f885, 0x5420b193aa52f8b0, 0xa9a1494245315, 0x23558523f92aa12f9ee, 0x363525f26421a19,
0x4ea6f4a947f2560a1b, 0x54d0a47f2458a1, 0x3a14a6fdd903a1b, 0x81594b5c661f57979032bf, 0x57de1480b452bf, 0x564bb5e8029ee, 0x846a3543a1b, 0x56450a4f1b45a3b,
0x54d0a4f1b45a4c, 0xac8a14820b4550a, 0xbc329aa4fa19, 0xa9a1480b450e8, 0xa9a148e1c52bf, 0x4251c150a, 0x115401ea4f885, 0x94c0bd559060a3b,
0x12996349ceecf2931fa4d, 0xa9a148345315, 0x100000008d07a12fa4d, 0x15342928c004f3, 0x2b2eae57b51c30e4a8c4, 0x57de148f2e012e3, 0x57de148fe018c4, 0x360f90a85a12fa67,
0x54d0a4797d032e3, 0x4729b2c92a2fa8d, 0x54d0a47fd03a93, 0x46aaaea2b96595243a055f, 0x23593dd232cafac3555f, 0xa9a148f230355f, 0x1753ca3b509f95c3a0495, 0xac8a148eb03a94,
0xa9a148eb0355f, 0x27935a94d1bab9a6a94, 0x9ad547d2cbdac7a0a94, 0xa9a148fe018a1, 0x4357d56157c975dd72ae4a334, 0x1534291c00334, 0x8d4d0a54e3359864f3, 0x11ed83f5dd6472ea12f8c4,
0x54d099cf7d032e3, 0x54d099d6bd034f3, 0xe80e3c2359184f1ecd9454254, 0x775c0079d77aea55767656556e4da254, 0xebbc2676ecaeac3a0254, 0xac8a13385d03254, 0xa9a13385d032e3, 0x4dcefdb18a19c331d,
0x1d1426725ded66ea12f8c4, 0x676dfad3fec986ae631d, 0x55676caf3267276cb2eae4a314, 0x800007ebaac267276daeae4a314, 0x43b6b099c19182eaf6131d, 0x1d9379dd8d255b1c217a5, 0x5d742b45db1c21a4e, 0xacdac2670a01314,
0x228e9531d, 0xebba4267276d66ea2f513, 0x765aa7765955d57a12f73c, 0x55dde4d71a80e4a7a5, 0x159142670a01513, 0x15342670a01022, 0x1534267010355f, 0x153426700348d,
0x3272074a9a19573c, 0xa9a1485d030e8, 0x19d395842ca9da92a12f7a5, 0x3aeab0a95ba76aeb950ecf7a5, 0x8d56152b74ed5ceb2a12da7a5, 0xec8b234deeab86a2f8c4, 0x1534290a017a5, 0x1534290032b7,
0x1d755fa812be8dc7a048f, 0x159778ceb5aca47700, 0x159778ceb5ea4748f, 0xbac8ff4b48b2a2f700, 0x2b2ef19c2ea477d1, 0x15bbc7a08c4, 0x764c97a57df47eae4a90c, 0x2b32d240aaca470e8,
0x564519c2ea470e8, 0x75d495a810cba073c, 0x2fd52c975325b73fc1677, 0x2eab332518d572f7080928, 0xdcd80a284a4a948, 0x564519d6bd034f3, 0x1d52c975325b73fc1677, 0xac8a3385d03254,
0x56d5f67d6a1eefd24f3, 0x10152b87fa074d, 0xaf8e7d6adf1ada0928, 0x54d19c2ea47928, 0x36aee3b782543948, 0x554ee767d40adea5dd2958, 0xa9a3385d03224, 0x1b77555095491aadb8b21dd22e3,
0x2b2eab19d6b1472c3, 0x565d5633851472c3, 0x155559358d57c5aacc62e3, 0xb5e4a49015a4, 0x566d6351851472be, 0x566d633851472be, 0x56d5f67d6a2d6fd22e3, 0xa8d633851472e3,
0x46ee95504123d56314, 0x2f200c74f3, 0x2aaa602adaa8ad2f757, 0x8cd4325248e4a921, 0x565de33851472c3, 0xac8a33851470e8, 0x1b70caa8216d72a12f2be, 0xa9a33851472be,
0x566d64a81b4802e3, 0xa8d64a81b48031c, 0x25599dd554ca85ca12a8201eb, 0x400006417a975692677, 0x974dddf7d67d6bb48201eb, 0x19774fa9d6bb48201eb, 0x55ba55928058202f9, 0xacbbc670a011eb,
0x15914670a010e8, 0x3679539580b6254, 0xee9c0024f2dd, 0x9e7d6b5da4ba0254, 0x1974fac2da4ba0254, 0x1534670a01224, 0x2bea1b9505931e541254, 0x565de33ac7032be,
0x7565de33ac062e3, 0x565de33ac064d2, 0x15f55f87383eae660d, 0x5555de3382472c3, 0xaaabbc670032c3, 0xacbbc6700357d, 0xa84b5ad2026dd, 0x54dcd041952ac66de]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked45 : checkPacket oracle packet45 state45.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state46 : {s : Snap // s = advance oracle packet45 state45.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet46 : List Nat := [
0x15914670036de, 0x1000001b8e0c95e181756, 0x153467003756, 0x3aeab795850fa073c, 0x1d9577a8ab59da47a048f, 0x655d56abbb2575e97a048f, 0x54a4a877c70b47a0666, 0xcabaae5dca2c85a3d56757,
0x195755fb956b0fa048f, 0xa94759290379d, 0x5555de4ad601314, 0x195755fb95a90fa048f, 0x3ee9f728247666, 0xaaabbc90a0148f, 0xacbbc90a011eb, 0xac8a4ad601700,
0x27b5000c2173c, 0xaac9afdcad7bde079d, 0xaaadac90a0179d, 0x155514904a017d1, 0x15551490a017d1, 0x400000ae606df19b432f80f, 0xacdac90a0187d, 0x1373b4fb942bbc5a8a9,
0x1591490a010e8, 0x2b679f701fa01eb, 0xa85a4ad6014ca, 0x7dca6fba45a700, 0x7dcad4bb97a0700, 0x13d5ca897aade074d, 0xaafac90a0100f, 0x376a1ca828d572a7a31c,
0x1552490a0131c, 0x153490a01361, 0x5555d564ac7032be, 0x5555d564ac062be, 0x5555de4ac062be, 0xaaabbc90032e3, 0xaaeb49003314, 0x1552490031eb,
0x150b490034d2, 0x15349003580, 0x3a054eade060d, 0x10ebfad733ad20260d, 0xaaab9e6700360d, 0x202baa6aea9e1a6666, 0x21db07ca9da9a12f677, 0x3a01740ae866827d285a2f3,
0x5555cf4851472f3, 0xaaab9e90a0148f, 0x3aa375541d7705e0677, 0xbace86a2f700, 0x5555cf48e0c7677, 0x208164f74d, 0x101d950c7a976a92b2f757, 0x5555cf4820a47495,
0x4b60f52c8324f757, 0x5555cf482472f3, 0x1580035b2f9285495, 0x5555cf4ac062be, 0xaaab9e90032be, 0x15550a6700342a, 0x15550a900342a, 0x2ed7b500f64a495,
0x4ab61aea813366677, 0x2aaed70b81eae4a757, 0x10000007c956a0279d, 0xaaab8382472f3, 0x155570700387d, 0xa84b5d9c2818a9, 0x15550d0a018a9, 0x15550d0036dd,
0x1b93cef64770fa08b3, 0x55cb14ad15478c6, 0x4e41e926438d6, 0xaad9e670a018b3, 0xa8d501d24a8de, 0xacaa895285147928, 0xaad9e90a0100e, 0xaad9e6700348f,
0x4385640f9343a0928, 0xaad9e90032be, 0x155b0270a0148f, 0x11c850547a08b3, 0x1d530afa4ca9ad2a2f984, 0x1553e5e74f7938298a, 0x2ab62f4f71479f3, 0x556c1cf7147a3b,
0x1000000d1c81427a413, 0xaad83851472f3, 0x77c35d283543a41, 0x556c5e9ee0198a, 0xaad839ee0198a, 0x155b070a0198a, 0x155b070031eb, 0xa841f39e0487d,
0xa8563509147a09f3, 0xaa89485147a41, 0x177806a4fa4e, 0x1551290a0100e, 0x1551670a01a67, 0xaa804f7147a3b, 0x15500851472f3, 0x2aa010a0100e,
0x5544a4f2c731c, 0x554df381247434, 0xaa8948247434, 0x155129003665, 0x2aa0100300e, 0xaf9e9003669, 0x151a670a01851, 0x177935df6406ea12f8b3,
0x151a6700370a, 0x151a900387d, 0x833e1538052f8b3, 0x15f070a01361, 0x200000e12d55280120b, 0x15f0700379d, 0x92153802a12f8b3, 0x1592c30038c6,
0x3b22e94d3d06a3b, 0x1590d0a010e8, 0x1590d00320b, 0x2a050031d5, 0x7dde301326413, 0x20000044aa9d99ca571d74218b3, 0x25575aa9d99c970ee68b3, 0x7dde61001f79bb,
0x100001764aa7542d142157a6f, 0x3a738ef41dbb141a77, 0x2aaef7d38097a77, 0x555de338097a93, 0xb4a16956381a94, 0xb6655755252b9e92fa94, 0x3672f19c91726a99, 0x4e1aaea542534295aa3,
0x10000176638cea58e17f7aa3, 0x5472b553b4a84a09826aaf, 0xd9cbdf4e78df7aa3, 0x2b6f7d38097a6f, 0x56de338097a6f, 0xad8138097a99, 0x555dea7a70038b3, 0x555defa70038b3,
0x14bad55415080421a77, 0xaabbc670032c3, 0xadbc67003a05, 0x15b027003a77, 0x36aef24a109f26a93, 0x20000155a550b42083295d1aa3, 0x16ccaabda94a55314232faaf, 0x376f294a1f26a93,
0x6d4529542132150fab2, 0x200002c18aaa1912ba157ab4, 0x10000176a2bf94a017f75cc, 0xb6ceae1d611c21ab2, 0x25575abda94a55032e6ab2, 0xaabbdc328015cc, 0x20023c18b3, 0x8000014820259e6421ab2,
0x152674a51f72593ab8, 0x955459d2956128c607d1, 0x555de4942457d1, 0x400002b833704a02bae6935, 0xaabbc928012c3, 0x80000128a0259e64212e3, 0x94190a499345ab2, 0x56dee194245ab8,
0x4000058370cb2257421ab4, 0xadbdc328015cc, 0x56de4942452e3, 0xadbc928012c3, 0x1000000216fede9e30af52a, 0xdda81433c6115cc, 0xd805abc57d1, 0xadbc900c2935,
0x400000054a39f39c27aa93, 0x1bb17ca334f3212fab2, 0xa8d2eb80c1ab8, 0x56de481645ab9, 0x56de48345ac3, 0x25794a33d3ae659e, 0x20a8357ad2, 0x96d6a157ceda8ceba157ad3,
0xea83c3b1c21ad7, 0xadbc90281ad3, 0xc96d6af6a155f3cabaacd61ad8, 0x12dad5ed4b72751b426ad8, 0x2aef161bdc64aadd, 0xadbc90a0198a, 0xadbc900398a, 0x1b5954a52a4bf26ad8,
0x376d394a03f26329, 0x376d394a1f2678c, 0x32007555ad8, 0x15b0728081329, 0x3639c948df22fadd, 0x4000004b9f294a582ae5, 0x15b07280178c, 0xc850b4aeafadd,
0x15b0700c25cc, 0x66c3939b2950daae9, 0xddb67cb72073212f154, 0x42a3de94616d7ab2, 0xad8381645154, 0x5c0cf96c2d741ab9, 0x15716fd16d2faec, 0xad83809457af5,
0xad8381457ad3, 0x15b070281329, 0xad838345154, 0x11e5b5956656495704216ab2, 0xad8a18097982, 0x12da872de82feed2fab2, 0xad838097982, 0x15b07003154,
0x65b3a739404e6ab2, 0x3ef24a68ec91ad3, 0xaab6655754cea12cf95d4c71af5, 0x15166755257b53941afaf9, 0x7de339425c2a94, 0x3ef24a92b45ad3, 0x4d90a57e71c1af5, 0x7de3394245ad3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked46 : checkPacket oracle packet46 state46.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state47 : {s : Snap // s = advance oracle packet46 state46.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet47 : List Nat := [
0x1f79254956f7af9, 0x2d90ceb15a7fafa, 0x19094bf60021b0b, 0x100000932965245ab12, 0x3ef19cbaf04afa, 0x7de3394057af9, 0xfbc6728018c1, 0x1f02728014dc,
0x8000015569542d09679ff7781, 0x4b76a55095556d6beb1a05, 0x56b5f9d55d2a8d57432fa4a, 0x3ef6e94905c2a4a, 0x40042b32aa12ebaa924a4f5, 0x3ef6e9425c24f5, 0x7de49425c24f5, 0x15535c86ecaa1528e75dc4030,
0x252a855423aa926a4a, 0x7de494245030, 0xfbc928012c3, 0x1f0728012e3, 0x800009569542df39cf2f26781, 0x20000254d72170c6073e6781, 0xa995e42e18c0ce68c1, 0xaa9ae42e7d5f0deea7ab1629,
0x43ef25606e7752a, 0x80b0a545a964479b, 0x43ef241ae77935, 0x3a18000fa47, 0x7de4834518c, 0xfbc900359e, 0x155694e6d233853df7629, 0x1f07003629,
0x9a338165c26d0, 0xa5a49402195748, 0x9a3381645781, 0x25492a13476dd1307, 0x11408f198428c1, 0x426eb4a3edc2514, 0x9a33835c2307, 0x6c9b24a12957514,
0x8a04e702d76d0, 0x4d19c1ad79f5, 0x74124a636d43a9e, 0x9a338345781, 0x1052aba5528081aa3, 0xc9a3380897132, 0x9a3380897132, 0x212ca82d01aaf,
0x133b5f4e3d7a12fab2, 0x1000004b0054ed7aab4, 0x14aaa554ed2a129d66b57ab4, 0x80000c48e2ecb47ab9, 0x9a33809751f, 0x134670103132, 0x13467003731, 0x2769252cf2e35d18cb,
0x84d24a12e77a05, 0x107492aea4d5742771a9, 0x1f9f6942aa11d54bb268e9, 0x1979b7d7f295b72b79f78e9, 0x4d24a12e771a9, 0x200001d290190cf2950f4f5, 0x2177c9259d29dd45631, 0x4d24a12d74f5,
0x2ad4a854a52a53ae6514, 0x100000f4808081631, 0x2ad4a92529ceba150f8cb, 0x2025bb485ba578e9, 0x9a49405368e9, 0x1d531652c85565ba95aa3, 0x9a494057514, 0x4728c32d4b47d282708,
0xc9a49490458cb, 0xc9a494245a4a, 0x9a494245030, 0x800001874296eca5054f5, 0x9a494076a9e, 0x9a494905030, 0x134928013b8, 0x10652808632f3bb,
0x134901281132, 0x9c00cff264bb, 0x542a854a30b9cf2950f4f5, 0x27694a334f32150f748, 0x1028f38607af, 0x1000038316e1928547a9b, 0x9a486b481a9b, 0xd80956199d47aa3,
0x9a48d481a9b, 0x13490281748, 0x40fd02007b26aa3, 0x574dd6a8928c22d9, 0x84d2468e772d9, 0x3aa555d5550b458542d46ac, 0x4d2468e774d3, 0x2695a8a49df21576c9,
0x64d25618d792f, 0x66c32468d76c9, 0x21968b76dada1aa6, 0x321556a84e1728caed57ab2, 0x64d2468d7ab2, 0x964151c2e7095f41ab4, 0x4d2468d7ad3, 0x3a1566450677c6820ae7,
0xacc8a4ac304592f, 0x742acc8a4e8e2820708, 0xacc8a48d045708, 0xac9a48d045708, 0xc9a48d045781, 0xc9a48d05781, 0x94d7806a4f8cb, 0xe9a48d0592f,
0xbfcbbd46080a0ab4, 0x135f975aac96e395da60ae7, 0x13ac071faf9, 0xac812042a2fafa, 0xbd24a47eb454b12, 0x9a48d05030, 0xaa984373eafbb5eea7ab1680, 0x21b0c900c2680,
0x2134900c22d9, 0x2534900c26d0, 0x134900c2307, 0x66e56480976ac, 0x6c6e0355e957708, 0x1132ae304d001753, 0xc8d64809751d, 0xc9a480973a5,
0x152803abd4a1708, 0x1591ac900379b, 0x191ac900351d, 0x9dc0612f8c1, 0x15934900379b, 0x1934900351d, 0x1d349003717, 0x1349003935,
0x83d38d05960, 0x8f38d0596f, 0x159028d503433, 0x1d028d5039f5, 0x1028d5039fa, 0xed859a105a05, 0xed858d05280, 0x1d028d1c2a34,
0x875c0b5082957ab8, 0x14caa9552552c9d200ad7, 0x10556749d2c9d200ad7, 0x21a8d5064060ffae7, 0xac814d08d7af5, 0xc859647f7b12, 0xac81468d7ab2, 0x159028d05ad7,
0x422eea8ba0d200ae7, 0x8354e8401c26b14, 0xe814d0bc6b1e, 0xe81468d7b21, 0x1d028d059f5, 0x1028d05b23, 0x1d1e7003b27, 0x11e7003b28,
0xe814d0e773a1, 0x1d14080677ae5, 0x1591408097b2e, 0x1d0c1806773e0, 0x1dd901003b32, 0x159028097b33, 0x1d1c3003b37, 0x1d028097b3d,
0x3a05003b3e, 0x2050034e4, 0xaafaaf5740fbd7b42, 0x1555f7bbc08435b777887, 0x17d9d0142b4b, 0x1955f558740fb957b4c, 0x15555f787640847b957b50, 0x32b6187640845dd7b53,
0x1555b57b9e40847bd7887, 0x2b2be194696e1d93b66, 0x32be29dc187bd7b66, 0x1595fb2b9e408413f777b69, 0x195b57be81847b957b76, 0x195b57be81847bd7887, 0x32b61be81847bd5ab66, 0x155b57b9e4084379777b69,
0x1955f5584ec4899957b76, 0xaaaadabdf6e4084379d7b69, 0x1d5f55a9942c99957681, 0x15555b57be8c0843fd5a681, 0x2aaab6af7d181081d5a681, 0x9bc084d32f258b7, 0x2aab6af7d181081d5a681, 0x1d5f575084ec0b79d7b69,
0x1595fb5084ee4084379d7b69, 0x15375fb2be8c084379d7b76, 0x1375fb2be8c084379d730d, 0x32b6af7d181081d5a30d, 0x11bc3a19042b979d5a8b7, 0x32b6af7d03081d5a30d, 0x656c37d03081d5a30d, 0x155f5584ec0b5bd78b7,
0xebdcbc23025989, 0xaaa9baa772539c7bd7b4c, 0xaaaafbdf4678c35b777b76, 0x1550aba773238c7b957b77, 0xaaaafbdf4678c35bd7b76, 0x857df746014a0ab85, 0x290ca0d21b86, 0x1d51757742389b955ab87,
0xaaafbdf4678c35bd5a8b7, 0x2b2beaea109dc9e30423ab88, 0x52aab7005d7b89, 0x10a5e902b97, 0xacafd95f4678c35bd5ab76, 0x195b57be8c0435bd5a8b7, 0x1955534fcee40453bd7b76, 0x55557deba77278c53bd7b77,
0x179283c91ba6, 0xcaaafbc277278c53bd7b76, 0xacafda8427720f8e5a763ab77, 0x195b57be8c047bd5a8b7, 0x40001d67d5ebb2a19789bd7b77, 0x195b57be80c7bd5a887, 0xacadbb4277278c7bd7b77, 0x2b2b61be80c7bd5ab77]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked47 : checkPacket oracle packet47 state47.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state48 : {s : Snap // s = advance oracle packet47 state47.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet48 : List Nat := [
0xcadb9a77278c7bd5ab88, 0x10e8aaab32ad294fab2042ba7, 0x10932aaaab2a952a8547ab2042ba7, 0x32b61be80c7bd5a887, 0x5765455d9500325bad, 0xcaafaac277278c99d7ab3, 0x420420c22c1bb6, 0xecc8a6305bb9,
0xaca9b6e77278c99d7bbb, 0x195552a54dc320327b9d7bc2, 0x55556d5efb7278c99d7ab3, 0x32aabefba3b9d0c69b79d5abc3, 0x32aabefbb6e77278c99d5abc3, 0x1555b57bedc8081d5aab3, 0x2aab6af7d18081d5a681, 0x5556c37d18081d5a681,
0x5aab73003d78b7, 0x12543a19087c6fb9d7ab3, 0x12542b2f7278c99d7ab3, 0x1795f7550a9ed8703d5abc2, 0x9baa4afb7278c99d5abc2, 0x656c37d18081d5abc2, 0x15dd77aeca941b25bc3, 0xaaaaafbd5de5438b9d777b,
0x2aaab6af57796bcdf9d5a77b, 0x194824a97c6bf9d7aba, 0x55556c357792cbc6bf9d5a77b, 0x1b51bd4d46f638b9d7aba, 0x92a57903d7bc3, 0xcaa95aaef2a11c6bf9d7bc4, 0x1555b0d4d53638c99d5a77b, 0x5556c37d0181d5a681,
0x656c37d0181d5a77b, 0x155553577640847b957aba, 0x2f2be1a967450819593b50, 0xaaad86ab33b2a2847bd93aba, 0x2aab61db98c047bd5aaba, 0x32b61db98c047bd5ab50, 0x1551af576407bd7b76, 0xaec8991c2bc2,
0x654a06b8bd7bc4, 0x2aab6184ee4047bd5aaba, 0x21bd0142b51, 0x13751b9754c0bfbd5ab54, 0x1d6a82776f24321d7bc6, 0x656c3098c047bd5ab50, 0xaaaa81599528a11c2bc6, 0x17555b57aa9b98187b957bc8,
0x2aab61db981847bd5abc8, 0x5557c355995286242bcc, 0xbaafabd56742a189b955ab87, 0x800019baaa85aab32550c7abbdb2bd2, 0x2aab61db980c7bd5ab87, 0x32b61db980c7bd5abc8, 0x55554d5555371a11c2bc6, 0x36a37ea9d81f65bd2,
0xa8d5031a77bd7, 0x2aaa6aaaa9b89508f65bc6, 0x2aabe1aaaa9ba871365bdb, 0x1497ca06bf4, 0x1555b0d5554dd2189bd7bcc, 0x5556c30980c7bd5ab87, 0x2a6ea6aadba89021d7bcc, 0x2102105081d55bdb,
0x332a5550aac9b8d081d5abfa, 0x656c30981847bd5abfb, 0xac8255b7160c25c12, 0x9ce9dd286b081c13, 0x1f1da855554dd4389bd7c13, 0x12ca85654eca18c7bd7c19, 0x2592acbba8dde30d42c23, 0x656c30980c7bd5ab50,
0xaaaf8726e7726784379d7bc8, 0x1555375764084379d7c13, 0x6d46f08284379d7c19, 0x5556c309dc81081d5abc8, 0x2b3e1aac9ba45081d7c13, 0x2a166dd460f9d7c23, 0x36a37aac8228499d7c25, 0x5556c309d89081d5abc8,
0x5557c3559372eb665c39d7ad0, 0x2eaa37aac828499d7ba5, 0xaaad861303081d5aad0, 0xaaaa9b3277278c99d7ba5, 0x15555b0e64ec38c99d7ba5, 0x2aaab61cc9808c99d79d9, 0x5d540caa9dc9e3241bbb, 0x17550332772668c99d5abbb,
0x22556dcaaf51655ac13, 0x195b0e64dcaa118b9d5ac13, 0x150b365500c1c19, 0x5556c309d8481d5aba5, 0xaaad86130181d5a9d9, 0x159593f5084ee408499d7b53, 0x102ea96c9b9c0aae7ab69, 0x5656c309d89081d5ab53,
0x57640cc81d7bbb, 0x656c309d89081d5abfa, 0xcad861303081d5a30d, 0x5656c309d8481d5aab3, 0x1f694259001ad0, 0x5e56fcb2aa77278c99d7b53, 0x1d74835c1b69, 0x1ffb55084dd5c0579d5ac13,
0x656c309d8481d5aab3, 0xcad86130181d5a30d, 0x10ca429025b53, 0xaa8495509e2c5bfa, 0x1156449b851c13, 0x2a0135654c4a82c25, 0x100000546aaaa33775b995166435bd5a12a, 0x800000d90fd854a9d5ac27,
0x2000f0b5aead29bc83c28, 0x2143dc6aaabaaaaaad9d9adcd8e7ee1df777c28, 0xaaadea8cc373248435bd5a12a, 0x1555b08cc373248435bd5a12a, 0x1555b0cc373248435bd5a64a, 0x2000f08ec773ddc87aba, 0x2f0012128af52a84bd4b16, 0x82507f8003ca0ac2a,
0x2140d93c257bbb57557bd9599bd2caceac2c, 0x8502c8642b2b2aea1b3b39728e572f3a5d2a5b6, 0x3e6caca9aaccd9bbaabdabadd66564ea952a5b6, 0x15555b08c6ae266435bd5a599, 0x1b1c22aca8115b6, 0x2aaab6118d5c48435bd5a12a, 0x2aaab618d5c48435bd5a64a, 0x4278781753b2175cc7fa12ea998,
0x8159555539919eaab976a7e9fbd5ac28, 0x10f790a75555d55557cecd6cc1908e55c1778d9, 0x36019547c820ac2a, 0x2d687be74164559537a84e41d71c13, 0x5ba10971f41e8002c2d, 0x7da1ee990eaaaf5cdd4d55cbfaeeeab2a720cab9eac13, 0x7fc2000054aea87c2d, 0x2aaab6118d5c33847bd5ac13,
0x208003d00f6564bd4c2d, 0x87b81595557995f3d5572ed4fdc21b7778e4, 0x13c3c73e5567765c755d92aa820ac2d, 0xac0007540e4a87c2e, 0x5c6aaabcccd9eaab942f6a7f3e1b775ab60, 0x25006f24aeca9aaaa8cf555e4d595555f5dbd5a027, 0x13c3dc2eaaa9ea7554d9d96820a160, 0x2aaab6118d5c4847bd5a027,
0x2aaab618d5c4847bd5a027, 0x2aab618d5c4847bd5a027, 0x4de56451d855081d91a160, 0x2aab618ec4847bd5a027, 0x85001d541f2555081160, 0x2050aaaaaaa73239535b364ee74ad7176, 0x2001aaaa83f26eaaaaae81599, 0x33aa6ab233d97904ef66577c0a599,
0x102855555b5595f3775b0e575e755c217764a, 0x4e58072b21d51b57432aab7a7769c, 0x15555b9918ec0647bd5a176, 0x1702baaa15eaa93b2a0458f, 0x2aaab6118ec0647bd5a176, 0x2aaab6118ec247bd5a176, 0x2ba56842e89d7599, 0x2aaab618ec247bd5a176,
0x2eaaaa1d6c29dc8f6564a, 0x2eaaaa4fad85318f63a64a, 0x2aab618ec247bd5a027, 0x5556c3180c7bd5a64a, 0x1011e5769c, 0x40006aaa030accaaa877a0, 0xf815d95b551aabd954c2bf32fb97753a8a8, 0x803f01e8c6a84ee54ea9d2a8d9,
0x155953554d7c206499d53a8a8, 0x1020000b2a04e448d9, 0x2002ee0ea2c85572aaa7eb3a72e958e4, 0x8000d516a06c2a938, 0x2aaab61dcd8481d5a8a8, 0x55556c31d8481d5a176, 0x400016eaaa054c61566499d5a8e4, 0x2fa069f9dc9325998,
0xbaaa81531aebd976499d5a8e4, 0x5e5406abd81d79cd, 0x175553554d7c22499d5a8e4, 0x5556c31d8481d5a176, 0xacad86aa6b65d34e39db0a6b9, 0x80002dd5540a8ce0a8499d5a880, 0x1555b0d54d7462499d5a880, 0xaaad8630181d5a681,
0x202037880, 0x2b2d52aba85921d5a89d, 0xacb552eb761e47bd5a89d, 0xa9bb4b2eb763c7bd5a89d, 0x7d6fcaa90ea976413f9d3176, 0x32b618ec247bd5a027, 0x656c3180c7bd5a027, 0x2a6ea06fc6789d7176,
0x2a6ea92aabf809d5a176, 0x1f5496d7c0864379d5a6c2, 0x1f5497d6c0864379d5a6c2, 0x13754965d6c2499d5a6c2, 0x5656c61557b2e95277d995b0a6b9, 0xcad8630181d5a6b9, 0x541ca49c71aeaf6c2, 0x2aaa69ad980c79f5a77b,
0x2aaa6bd980c79f5a651, 0x555540aaa9a528295d131b, 0x2be957d5d03c277b, 0xf926eba7617641ff5a19c, 0xbca80d50a897871, 0xaaad8613018e75a887, 0x150231a7789d, 0xcad8613018e75a8a8,
0x2aa7dc9f8129578c7, 0x43bd09245a9a10048e4, 0x4dd0970c1ca8b3322baec94e68bf, 0x2254272aa33d52b9214cffefa17e, 0x21395db3d52a54614c9efefa96d, 0x100001d51ea1503324, 0x1002540b50a964aad1, 0x54272aa33d52b46171cffefa8bf,
0x8566403b003e4a0096d, 0x10b2a116542001ada, 0x2154272aa33d52b4614cffefa8bf, 0x55556c3181853e75a17e, 0x29902bba81d5524dd4d553fee9182301, 0xaaaad8630308e75a17e, 0xaaaad863018e75a301, 0x230d40e1a11324]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked48 : checkPacket oracle packet48 state48.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state49 : {s : Snap // s = advance oracle packet48 state48.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet49 : List Nat := [
0xaaad863018e75a301, 0xcad863018e75a501, 0x55e5c38f7f5a8bf, 0xbc32a40a6f8e4, 0x20001ea054ee4aa765283212f95b, 0xa8d50a74245ae8, 0x1555b0d566532a550832150fb2b, 0xaaad86aeed5d294197f5a95b,
0x2054ee4aba52b45ab2b, 0xa9c3550a74147b40, 0x5d556c7524150b741b4b, 0x5556c3b73018d5a95b, 0xaaa81904231e155ab4b, 0xdaa9ba04aa12421b56, 0x1555535655a124197f5ab5e, 0x155535655a124197f5ab60,
0x655df2f7a17bf72b415ab66, 0x655c70e84550b41d1b77, 0x80001d414ecc8a505b9f, 0x56554df2b2ba17ba85ba155ab77, 0x1243f2024ac13, 0xaaad8613018d5a9d9, 0x200000e2463c1b60, 0x15d6c9de8094f63bfc18,
0x100007d54e9deecc8a5121b9f, 0x100000f50bc216234, 0x17e94207843a92c28, 0xa75a9d681c6c2d, 0x4002f40a9baa74eceda2a85ad57c2e, 0xcad8613018d5ac18, 0x2aaa6ad9e90832157137, 0x5556d5eb6f24d3b0aeafc2e,
0xa9c3553552c147c2f, 0x2000003c849481c30, 0x8559554ceaadbae87dcaf577fb0ac36, 0xaaaad8630308d5a17e, 0xaaad8630308d5a137, 0xfa808b7f5a178, 0x17e8b32a94f83abba9217e, 0xa49dd276c06301,
0x15d71a6de09fb57301, 0x100005cbaff8000dac2e, 0x153b4a6de4841ff5ac2f, 0x3ea1340a6afc3a, 0x1700cfe56db702c42, 0x520d950ca5e082c43, 0x8001ab512aaa72f6e136dbec21c42, 0x40000d54dd642feb27e10a42fb7b5b2b5b,
0x1000007f029c212dac42, 0x656d363018d5ac43, 0x9bac9a9e564212477d7f5ac47, 0x9badae564e5c2148497f5ac50, 0x656c31d848d5ac47, 0xcad863018d5a137, 0x4b3e83d652dd, 0x2482449c2f,
0x57cf3aa2811c219c43, 0x5554595d30308e769c43, 0x5554595d3018e769c43, 0xaaad8613018e776c9, 0xcad8613018e776c9, 0x5461ada94782d69c43, 0x5461fa94782d6964b, 0xcad863018e7764b,
0x232b802e593a2, 0x23280ee59c43, 0xcad863018d7013, 0x15553574d61247bdd1034, 0x15553574d61247bd5a64b, 0x15553574d62947bdd1034, 0x15553574d6247bd5a034, 0x2aaa684d6247bd5a64b,
0x1952a574d6247bd7aea, 0x32a684d6247bd5aaea, 0xaaa9aab276114a0ffefa19c, 0x5554d09ac48e75a19c, 0x16800b2631b, 0x1952b6574212479f5a651, 0x654d09ac48e75a19c, 0x15553574dc65847bd76c2,
0x15553574d25847bd76c2, 0x15553574c2e47bd5a7a8, 0x557415d348d4672fdeefa871, 0x540aca98ccb318f691887, 0x15553574c063deefa871, 0x2aaa6ae980c7bd5a6c2, 0x5554d0980c7bd5a6c2, 0x20000f3753574d25847bd773e,
0x100007ca9675574dc6718e521dd17a8, 0x20000f3753574d22c7bd773e, 0x654d0980c7bd5a73e, 0x5ed2f1324a7a8, 0xac801508e77871, 0xca9a13018e75a19c, 0x200001bae8005d5a887, 0x2bd0142989,
0x195d3fc0fbd5aab8, 0x75607508e357aea, 0xad871324ab42, 0xca9a3018e75ab4c, 0x19536dcec248499dd1b87, 0x150203701d7bc6, 0x2aaa6db9d849081d5a034, 0x5554d09d849081d5a034,
0x2a064957a8b9d795b, 0x15572d7742a18b9d7bc6, 0x5554d09d84481d5a034, 0x5554d09d8481d5a034, 0xa4125750a64b, 0x100002dc07f07d76c2, 0x20000f9571edcecaa0499dd198d, 0x2000070ab8e10205d7b87,
0x654d09d8481d5a98d, 0x200004ae98003d5ab87, 0xca9a130181d5a73e, 0x2aaa68c68f7f5aba5, 0x2aaa6db9d855092e4abc6, 0x5554d09d8908d5a034, 0x6e4a48f7f5ab66, 0x32a68c16b84ff5ab77,
0x1375f7abb9d84529e4abc6, 0x1375d77ee84252897a9f5, 0x449dc5bb304b9f, 0x42aedb8a531c21bc8, 0x5dd6752bba17b2a84c1df5abcc, 0x654d09d8908d5a9f5, 0x47764a8b7f5ab77, 0x654d09d848d5ab77,
0x84d56bb255d294ff5abc6, 0xcae82bb255d2a84ff5abc6, 0x80000bacaebdbd8dcedb09212dabcc, 0xaaa9a130308d5a034, 0x1d9937a414969f79d9, 0x1d53f0a415e9f5ab5e, 0xca9a130308d5a034, 0xca9a13018d5a9f5,
0x5765a684a63025ba5, 0xca9a30181d5aba5, 0xc96a0037bc6, 0xaaa8d6b27e1242fb7f5ab56, 0x32b372beb27e1242fb7f5ab5b, 0xa41b2a192a801bcc, 0xe864a54b741bd2, 0xcacabad6fc248497f5ab5b,
0x42ae3aa81baccb86150fbdb, 0x36eaeeeb5b3cbee65ba150f00f, 0xcaebad6fc248497f5a00f, 0x1553fedc49875717e, 0xcaacc8eb6266497f5a301, 0x1955991d6c48497f5a17e, 0x654d1d848d5a00f, 0xca8d63018d5a17e,
0xca9a3018d5a3dd, 0x15d59f42a8479f751e, 0xae8213018d6951e, 0xe8005d5539d0, 0xcae80150a86779d9, 0xca9a3018d751e, 0x199974d84e4b835b7776c9, 0x195579584c6b87bd5a6c9,
0x32aaf2b098187bd5a6c9, 0xaaa9bcb423dfc9bd5a9f5, 0x32b72b098187bd5a161, 0x200003d42b3a52a47502a6c9, 0x1b95bb2ce9d80ba82b63a9f5, 0x20aac942a5d903084a0aaea, 0x23ca6401aca44b56, 0x2eb2b7650aec854b5084a0a877,
0xbbf4a2aec841aca42b5b, 0x20aac966542bb215909f4aa355ab5e, 0x45d2a754b32aaa13eaa842b29, 0x20aca955655754a155509e55542355a145, 0xacadd95754c61590ed842a75a145, 0x656c3098187bd5a145, 0x1dd30d74ca4949bd5a877, 0x231801e158a8,
0x195b9584c68dbd5ab54, 0x32b72b09809bd5ab76, 0x1fd357ae9940ff632abdb, 0x179593574ae98d51363a57d, 0x43a61ea9ba831a77b0c, 0x195930d74c68dbd5a57d, 0x195b0d74c68dbd5a57d, 0x1d308f5740fbd7877,
0xce987aa6af215949bd7b0c, 0x32b6184c68dbd5ab0c, 0x33a61ae994b309363ab54, 0xadda57c0f9849bd5ab85, 0x199fb2aae9d8530ac57ba7, 0xbcfd95574ec298569d5abdb, 0x42b765509b4318dc77bfb, 0x32b61ae9809bd5a57d,
0xe987aa6af26989bd7b54, 0x1559529542023581bdb, 0x1d274c2106be4, 0xacadd95754554986c29d5abdb, 0x199f7a84ec2986c29d7c12, 0x656ecabaa769549969d5aab3, 0x656c309809bd5aab3, 0x15292a5070c53b50,
0xccac8ab60febfbd5ab54, 0x15512aa0b0ce2bdb, 0x17959b27c04fbd7bfb, 0x19959156c1fc9bd5ab54, 0x195930d7c04bfbd5ab85, 0x332b261af809bd5ab54, 0x80001ecadd5283ae423ab85, 0x32b261af809bd5ab85,
0x10ab2a0427581c12, 0x32b61af809bd5a57d, 0xc83a3999b3757508dee56ed576c4c36, 0x102c1aa9d92ce5de57de5c551c50, 0x6764e6467aa07ebfbd5a6ac, 0x1559593958c0c9fbd5a161, 0x2ab2b2618c0c9fbd5ac36, 0x44bc92bba61d9775bb4bac99e76d40a500,
0x15595939918c0bfbd5a500, 0x1559593958c0bfbd5a161, 0x205565675c67aaa34bfbd7500, 0x2ab2b2618c0bfbd5a161, 0xd847b3f9005500, 0xbcac98bbe0febbd5554d, 0x32b2618c0bfbd5a54d, 0x10006054aa9f2aa337bbbb5553b959599bd2cacea5b6]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkPacket oracle packet49 state49.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state50 : {s : Snap // s = advance oracle packet49 state49.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet50 : List Nat := [
0x1000484a12c9f565664e5d46ac, 0x84a12c9d6565664e5d46ac, 0x2000c3c0b2aa33d52a5d4eca61d5b7734a12a, 0x4003aa743aceeaa878d5, 0x20df274733366eaea11bd9baddc9c4aba, 0x10ef55559573d528b7e9d5b7734a12a, 0x4100532000e94bd4213, 0x4014c80f43ace94e5d4213,
0x1b001aa4a4bd9035b6, 0x21ef24865d55567756ed4b677ee61d5b775a213, 0x13f0f5a435d0000aca, 0x556564c2318187bd5a12a, 0x556564c231809bd5a12a, 0x556564c31809bd5a12a, 0x66564c31809bd5a12a, 0x6564c31809bd5a145,
0x40cca95575642aaeebecc4161, 0x4fb952aaca80ec8fdd563a213, 0x656c31809bd5a027, 0x2b2a679d809d5a161, 0x565409d8383d5a1a5, 0x40001e09406037213, 0x80003e54a55098172dd1284, 0x42ba084ec2eb83d5a022,
0x19283c91306, 0x800002fdbc080154d, 0x655631809bd5a306, 0x654d1809bd5a284, 0xaeebdd5df6c079d7306, 0xaace9cad74e49e19d5555f, 0xcac9cad7479e19d5555f, 0x32a56a42a5345d757d,
0xcac9db5dcc1bd69d758f, 0x75745d5d063c164a, 0x199593b4ea98d3c323a680, 0x32b26184c69e9d5a55f, 0x159d30d5dce58d619d55306, 0x155902b2ba16e4b9d55125, 0x1959395ae808d619d55125, 0x6564c3098169d5a125,
0xcadd965dcc1d9569d7306, 0xccfbd574d618f9d7680, 0x32b6184c69e9d5a306, 0x332a54aee8541183d755f, 0xcadd956dcc79a19d7680, 0x1995bb2a84c79a19d76ac, 0x654a505306476e57730, 0x656c3098169d5a306,
0x20000732a35aeb541a472531e, 0x7d564c01a39db2680, 0x656e5613003d5a31e, 0xccacea575aba0ba4655a613, 0x6564c3b73003d5a6ac, 0x199593b4ea9960bc655a513, 0xcac98613003d5a125, 0x332a52aaeb541183d5a513,
0x656c3b73003d5a513, 0x10fd95754ca35239d755f, 0x24c83aed2bd7613, 0xcad8613003d5a30d, 0xa40001217d681055f, 0x1db95daa805619d5a55f, 0x2a14c558157f, 0x155092aa100fc15c6,
0x2a6eb61adf809d5a176, 0x32b72b18169d5a55f, 0xca940184bd76ac, 0xca9536be28dbfd7730, 0x656c318169d5a306, 0x1527c506730, 0xa4a5768f788f, 0x25b5aba815239d5a8b5,
0x195b95aaa8315239d78d5, 0x46b72381e39d795b, 0x19d1ae55cf0c579d789c, 0x656e563003d5a176, 0x1000240ccac9da55425504699b9d5a31e, 0x1000244cac9da55425504699b9d5a4c8, 0x1021d9d0cca854580e864455f, 0x80b503ea0242a874,
0x128034a843d468d5, 0x4040cca854aaa953fd1d675554455f, 0x1995bb2aaba8152bd5a55f, 0x656c3b9003d5a4c8, 0x1fd30f405bd79d755f, 0xcadda655cb31a39d7013, 0xccac9863003d5a12a, 0xcac9863003d5a125,
0xcad863003d5a013, 0x32a6db98169d5a125, 0xb9fa6feebe2a563a12a, 0x15d75abb98052bd5a145, 0xaca96e63f5cb9d72a306, 0x11aecccacbb80d2bd5a31e, 0x654db73003d5a31e, 0x654db9003d5a4c8,
0x32ba6a9805619d5a513, 0x2bae381d239d5a55f, 0x5764502383d5a613, 0xca9a13003d5a022, 0xca9a3003d5a30d, 0x19280b2631e, 0x47e1aecfd823024a513, 0x1f0d767ef4a3024a513,
0x33e1dc94681f5a6b9, 0x2a1470d8173e, 0x13ad654ca357f24a851, 0x654a9d53090275a883, 0x7ec05d72950f89c, 0x32a6aca9817e75a851, 0x32a6acb817e75a89c, 0x13af5764a039f5a8b5,
0x32a6ea9817e75a851, 0x1000b2a4a4bd9035b6, 0x2e15656e49552a875d7dc39f5a2e4, 0xee92beb2a80e9000305, 0xb815d5b90aceab5aebef3a7b24a01d, 0x32b72b1817e75a01d, 0x656c31817e75a01d, 0x3a37c8448e19b50f2e4,
0x32a064227d219b50f305, 0x23864a5a43361313, 0xcad87aa50aaead4a19b2f3ce, 0xcad86301275a3ce, 0x567f5c23ac27a501, 0x32a6ac8211d617f5a5ba, 0x32bd0840175fa6de, 0x3b272bd083a46e4a8a0,
0x6553b2eea7636a4ab2aee90a8bf, 0x656e57aa764aad336e4a8d4, 0x656e563b0055a8a0, 0x656e56300f5a176, 0x32b2769d0849f528c218d4, 0x11ab2150cea5262a843a14a95b, 0x545e94322c84c550842a9aa, 0x5554b332b2199b731eba843a14a95b,
0x1555bb4ac842105cb7f5a95b, 0x195bb4ac842105cb7f5a95b, 0x195bb4ac84211cb7f5a8d4, 0xcad86300f5a013, 0x2e38411c99f5a137, 0x654d1817e75a01d, 0x1000017ee0ea4aaba3c2851, 0x199020332013689c,
0x134ba50ce932584b24a8d4, 0x32bb36f3aa59955d5a94324a883, 0x200006154dd5de532a92aead65b26163, 0x195d0741991d219f5a163, 0x1590ab2140e44851, 0x8334a68c2d000883, 0xcca9a301275a2dc, 0x1d5156757432ae1681086a2ec,
0x1595d90c9bd86aa94324a123, 0xca9a301275a01d, 0x2000006a4847581123, 0xa97dd4035fa163, 0x55c76eba381f5a2dc, 0x8545254a9021572ec, 0x17794ab3a9021572ec, 0x654db900f5a313,
0x6553b2fb6369baabb0a3ce, 0x32a12ea8a116b2ba190a6b9, 0xaaa8d63b01055a3ce, 0xca8d63b01055a219, 0xca8d63b0055a219, 0x400007a94a023a9a4a3ce, 0x195d94ac842105cb7f5a1f5, 0x656566e5d4dc210be54a9b5789c,
0x8035554c842c50a8a0, 0xca9a3b0055a00f, 0xca8d6300f5a013, 0xca9a300f5a176, 0x654083c9b77691f5, 0x20bc93219, 0x11470c80f2b1501, 0x400003ca940b202d695ba,
0x3736aea2a9493ac87934c, 0x117a50943213d7542b32289c, 0x654d5f012177121, 0x2128d0c49194, 0xca9a301277121, 0xca9a300f7194, 0x3a5ec809b7771f5, 0x1951be42534abbd75ba,
0x52012aa7ca00756, 0x20002d4b69f729dc6f6a5f0befa89c, 0x800079519a5b8c2a5f0befa63c, 0x19519a5b86a5f0be9ea14d, 0x19519a5b869f0be9ea14d, 0x19519a5b869f0befa14d, 0x654ad49463a419363c, 0x1951e5b869f0befa14d,
0x74b7124a64e10a89c, 0x2318e1040523a8bf, 0x19512e5c82a5550eefa8d4, 0x32a3cb253e175a14d, 0x32a37c84a14e1bd789c, 0x654a14a31c61bd5a8d4, 0x654796e18e175a95b, 0x65479648e175a14d,
0x101484aa91e128029aa, 0x202427e5555d5b9995977265d4dded4bed49d9, 0x11f956567d54bee33cdc8435b1cea9df, 0x23cacfaa94a4cda4350bbcea9df, 0x75406b9fa5a03, 0x40016aab2a6dafe9d5556457648, 0x13f7d55425266d3ab0bbcea648, 0x84fcab3beab2b33aa2aabcabdabc49df,
0x320098c21aaaeccea8bf2baab32b6d6a40, 0x23004ba7a9a1004aac, 0x1240001214947aab3, 0x26186aaab2ab3abe6fef26eaf6b3b6b5aaba, 0x4c30d5556556757cd43e6eaf6a6fb6b75b6, 0x27edaaaa84a4ccaf561772aa40, 0x4fdb5555094990f561772a648, 0x8400cbd98c2aaabbeba1084aaba342637,
0x108019098c2aaabbeba1d5f3bb557772869d0148, 0x402c3555595f52ce8cf3aef7abb7f3148, 0x2691800eaaa0f52ace8116b, 0x9a10d0986b3beab2b33aa2aabcabdabc42b3, 0x4f59f5555d9d19e6e5ef561f1a148, 0x2002d421d48555e542aa1bfd716b, 0x27efaaa867499187561791a148, 0x4fdf55509499187561791a148]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkPacket oracle packet50 state50.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state51 : {s : Snap // s = advance oracle packet50 state50.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet51 : List Nat := [
0x27edaac84a4c87ab0befa148, 0x4024c359df559555977265d65ed4b6a1d416b, 0x47959f55295219186da175a16b, 0x2240afe550d575aaeaa659ddb901637, 0x4e002fe550d5766757cc2b29b9081637, 0xaaccbed54250ef961d0f648, 0x200b86a1aaecceaf9855cf76d5664577a7, 0x4fdb559094990c70befa148,
0x200b86a1aaeccbbaf995cecf6d56645716b, 0x97a00001656cb3648, 0x4001d61a86ab2aab2eebe65730cdaa84591a16b, 0xca8cd0218e175a148, 0x32a56a4a31cd779316b, 0x2aaab62e810c70befa19c, 0xaaab9f2bb3ad4a7c0a2b8, 0x5557c0810c70befa19c,
0x657c0810c70befa19c, 0xca8f0218e175a148, 0x4228654eca1538d21dd119c, 0x32be7983381b77719c, 0xca8f018e175a14d, 0x7d5e90243212b8, 0x654a58de308e75a2b9, 0xafb8a19d9bb4e8a5637,
0x657c08de18e75a2b9, 0xca9416301d55637, 0xcaf810218e75a2b9, 0x1d09bd4a59b09b955a63c, 0x20001e542a09336308d7648, 0x1950ab533a130d4a2fea70b, 0xca8f021a8675a70b, 0xca8f0218e75a148,
0xca8f018e75a63c, 0x2abd555f725cdddcbb3e774648, 0x11803318b5d990843d7f0370b, 0x986aacccea8572aaaff3b6ad2a7a7, 0x8000ea354e14a847a832, 0x986aacccea85732aff2b36a772a7a7, 0x2b2abe68187b775a5ba, 0x4280035d0b25555541ea648,
0x4000759550725555541ea648, 0x55655565dca3996c3e791a7a7, 0x170cb5d99b3199d756d55d5564f40a89c, 0x23c95d433ea6539c24dbbefa62c, 0x2ab59555f5ffd996c3e75a648, 0x360001fd7e556caa8c508ed, 0x20077f2a57d7665dd4a11dacbca9c28ed, 0x5fcaa55f5d99775285f56e5d5567c0a8b1,
0x5c79d5f5d997752866d6e6d77c20a8b1, 0x15512aa0270ce0a8ed, 0x5c79d5f5d997535166d6e6d77c20a8b1, 0x4fdf54940424deefa62c, 0x563286baaab2ee51cf66c3e791a19c, 0x5c79d5f5d99753536d6d56d74f420a648, 0x200008160a5c11210a648, 0x32bea6809bd5a19c,
0x32b2e2e8109b775a62c, 0x32be2e8109b775a62c, 0x657c08109b775a62c, 0x556ed529424964321648, 0x657c08109bd5a648, 0x1379482aef0925fbd77a7, 0x9be9740017f389c, 0x32be040bfb775a8b1,
0x657c0809b775a62c, 0x657c0809bd5a95b, 0x54b2b790941861775a9cd, 0x7426928049b775a9d9, 0x7426928049bd5aa0f, 0x2b2a153bc84a0c9b775aa40, 0x137950af9dc082bfbd7121, 0x76572700573e0,
0x32b21c0bfb775a7a7, 0x6654a59494494579cd, 0x32a3c0bfb775a121, 0x32a56a4a2461bd5a8d4, 0x5e54de5450c9baeb2dbd5a1cb, 0xcca854a72e19d06b3a1b775a3ba, 0x8a6ea159dd553b9d3e555675420aac8, 0x6542d809b775a1cb,
0x6547809b775a1cb, 0xd94b270c595553ba, 0x10001ea153ba4a0d721955a3ba, 0x6547809bd5a3ba, 0xca8f01275a809, 0x2000058e919553eb481756, 0x777d54b3aa2aacb954d7772b3, 0x77d54b3aa4acb954a9775a2b3,
0x554b3a333ac9ba854a9d5a8d4, 0x130c355559559d5095e4dd42b3b6b5a5b6, 0x1df549406a5999775a9df, 0x9eb2a3eb9fabd36a57b9775a9f5, 0x77d54b3a6acb954ae3775a2b3, 0x32bea0e810d4a9775a2b3, 0x77d536726a86a57b9d5a5b6, 0xe9e3995dbfa5258d4,
0xcaae87672335997d4a19775a9f5, 0x6675d52ee375b09da54a19775aa0f, 0x41d6a9b392ace5caa5bf775a9c9, 0x32bea2c810d4a9775a966, 0x32bea6810d4a9775a966, 0x1595553e418297b97779c9, 0x3ab55d997735dc36a575fd5a9f5, 0x20003555d59b3d864dfdd6747aa0f,
0x2b27559999772bcf6a57579775a9f5, 0x1dd0956aba9f5a57a0f, 0x8200d51c0ea0ce814a4, 0x32bea0e80d4a9775a2b3, 0x32bea680d4a9775a966, 0x199d750c94ad0cce19775a8d4, 0x32bea680d29775a636, 0x1d2434fc06b33366aa1d5566764b2e264f,
0x3e256b333aaa0e8eb3639775a64f, 0x4fc990afac86cd547fee7959bf5fb3a65d, 0x43d7d53b27bbc854639775a65d, 0x195f51645a54d775a65d, 0x8f55563d779f, 0x1512ab7afe0a4c4, 0x32bea2c80d4d775a64f, 0xaa8495508e17e265d,
0x657d4d0181775a64f, 0xa80595253e280c, 0x15d1f64ad05619775a881, 0x2b2abe6810569775a881, 0x2b2abe2c80569775a8d4, 0x8e0b4945a9a100490e, 0x1001586aae9cfded2766be63b797753a966, 0x109ce0b2130f757d4b3aa5000a2d0,
0x15955f34d15ca9775a2d0, 0x1120186aae9cfdec32766be63b797753a30e, 0x80582caacaace9572766be63b797753a30e, 0x27eafceacbb9eabafe57b97753a30e, 0x435555957990cbba836ab73f3b6fe22ab, 0xaaaebcc8642153aa9aad575ec12ab, 0x15955f05dcf5504a97753a2ab, 0x2b2abe0e805ca9775a2ab,
0x2aa10ed5c1bfda7a2d0, 0x11c00054d0ad250130e, 0x33228694a52d495095d250130e, 0x32bea68169775a2ab, 0x4e0148f515a1d674775a2d0, 0x657d4d003775a2d0, 0x15955b73bb8ca31619775a30e, 0x2b2be4c810d29775a30e,
0x543bc84a30cc79d73de, 0x5657c0810d29775a30e, 0x657c0810d29775a3de, 0x57dc17e91824c4, 0xcaf8102181775a3de, 0x15951e7ad9d4a197772b3, 0x2b2bee583054a197772b3, 0x5657c080d29775a2b3,
0x657c080d29775a4c8, 0xafafdd252eec8d760a, 0xcaf810181775a3de, 0x195f76a4a304b97755633, 0x2b2be0469e9775a637, 0x1595f76a4a08dca9775a70b, 0x5657c08169775a637, 0x657c08169775a58f,
0xafb82c1482633, 0xacaf81003775a27a, 0xcaf81003775a62c, 0x155082a48c324170b, 0x2b2b320a94a14997777a7, 0x1bf054a52d9d29d78b1, 0x6546680d29775a8d4, 0x6546681169775a881,
0x654668169775a2ab, 0x3aa153b8f0c997778dd, 0x1595995ba4a14997777a7, 0x56542a580d2197777a7, 0x1d9594afb3c55a8dd, 0x32a3c69d29775a8e7, 0xbcaccab54a50aea542977790e, 0xbcacca9dd252e9529775a90e,
0x4ab294a728d7966, 0x654780d29775a14d, 0x2b255ba419e19d77a7, 0xacacca9dd252bcb9d5a8d4, 0x2b2a153ba4a0d619775a8d4, 0x32a3c69e9775a8dd, 0x17959953ba4a08d69775a8e7, 0x65478169775a121,
0x6542780ce39777776, 0xaca8cd0203775a41c, 0xaca8f0203775a41c, 0xa6564a92ec83d4a2881, 0xcacabd9baaba0d64abee2881, 0x195957b5b9de941ac946e0a881, 0xaca8f003775a27a, 0xca8f0203775a41c,
0x9bac87003775a881, 0xcac87003775a881, 0xacca854a0aab74eaa7d9d5a8d4, 0x5de542a52eaa8fddd79775a508, 0x5e55ed6e67295fba39775a131, 0x11654698c03f775a8e7, 0xdba855ab20e8eaa95fd5a90e, 0x665469805f775a8e7,
0x4e750aaa807500a99e, 0x66547805f775a99f, 0xec97c0dd19a1, 0x65469805f775a508, 0x6547805f775a508, 0xca8f003775a131, 0x4b01cdb40eb571cb, 0x1000394f995294e42a41c,
0xcafa966043ddbfd5a14c, 0x32aabea9b3555bf9a55dc6eaf23a508, 0xcafa9a043ddbfd5a14c, 0xcafa9a03ddbfd5a14c, 0x86c2553b255eaddb8ce42a5b6, 0x4fc075d53ae6572eadda4d542a4ae, 0x195f534069bfd5a14c, 0x32bea680d29d5a14c,
0x3ab2eed4947e0b2119c, 0x654a4e8541045d72b8, 0x5657c0810d29d5a19c, 0x5657c080d29d5a19c, 0x4de54ba1e2c323a30e, 0x657c080d29d5a4ae, 0x15df59ba4a14ebd74c8, 0x42be324a31239957508]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkPacket oracle packet51 state51.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state52 : {s : Snap // s = advance oracle packet51 state51.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet52 : List Nat := [
0xcaf810181d5a3de, 0x86d5951aaeceb995ca6e3f9597579d5a4c8, 0x1f28f5d555d552acdc6b677272e7a41c, 0x5657c08169d5a19c, 0x657c08169d5a30e, 0x415952ce9c343b2b55a41c, 0x49db9d00a7574c8, 0x42ea2d9c9562c6572a5b6,
0x1010addcececa8547e80a5e4, 0xcaf81003d5a41c, 0x1d59959479a19955a4c8, 0x565478169d5a4c8, 0x654668169d5a2ab, 0x5e5420a4a35c93255e4, 0x32a3c2e529d5a5e4, 0x2a153b9a308c99d7636,
0x654780d29d5a14d, 0x65478169d5a121, 0x6540a42a192399575e4, 0xaca8f003d5a2b8, 0xca83d003d5a593, 0x215b74810aec9f674a5e4, 0xc9ba854b2a61ae8eb255fd5a636, 0x213597554a52e8547e80a637,
0xcca856ea50ae8f9b9955a2e1, 0xbca856ea50ae8f9b9955a2e1, 0xca8f003d5a131, 0x4a7af0dc24a47a2e1, 0x7656d2e67b7094afb7b57593, 0x200b2b3ea2c81754a955dc15b6, 0x810a9a152ca0065e4, 0x64e0feabf50afaa7645d73750ad8542a17f,
0x32707f51ab2ea9d730dbaecbabda9c8542a17f, 0x8c05b24c7bea68217950ac9c4295, 0x32bea6810ddf455a17f, 0x32bea6810f7455a17f, 0x40377d645b1d36a6beaee17a295, 0x806efaa4a5b86afeaee17a295, 0x1481e51c7389, 0x657d4d021a455a17f,
0x657d4d01a455a14c, 0x657d4d02c55a14c, 0xca94b021a455a148, 0x5556742878615717e, 0xca94b01a455a148, 0xcaf8102c55a14c, 0x153eabcbe7504a150f17e, 0xefaa5d215d48efa150f17f,
0x765dae92e95574c657f5a17e, 0xadcb2a1414931cb, 0xcafb9dd25d71237f5a295, 0xecbb5d25d24ca37f5a2b9, 0x657c085c8d5a2b9, 0xcaf81018d5a17e, 0x170d215296d56d2f301, 0x657dcee90a9dca5d4ae6b50da593,
0xcaf8100f5a295, 0xa841e1b741593, 0x4a6974843224155a5b6, 0x1509a5d21092dd7f5a5e4, 0x800012534ba4211d6ad55a5b6, 0xcabd9bc90e8439b7f5a60d, 0x19509a5d215d07b7f5a5b6, 0xca8f018d5a148,
0x1000003b891d6ad55a3dd, 0x1950a9dd455dd5ab424a5e4, 0xca8f00f5a5b6, 0x857d5250181d695e4, 0xcaf810181d75e4, 0x129612d693a8, 0x5556543294ee0976960d, 0x657d4d021877730c,
0x8e5280756960d, 0x657d4d018d730c, 0x80000ebee72810ce9f591611, 0x657c085c8d7611, 0xcaf81018d75e4, 0xca8f018d7148, 0x540b0520fcf51e, 0x11a0a4a84b500025e4,
0x800a96a8ab594832f5, 0x657d4d00f7033, 0xcaf810b057175, 0xcaf8100f71b5, 0x426975294608f691eb, 0x94d2506905692f5, 0xca8cd00f71eb, 0xca941608f692f5,
0xca8f0b057175, 0xca8f00f7148, 0x7545d80829d72f5, 0xba800dd730c, 0x416747a45734c, 0x172aad7eec7a4e62e1, 0x2e5558ca3d27f72e1, 0x150a652c01555361,
0x2267ec1d67f933a8, 0x25558ec1d67f933a8, 0x5caa6940e7f72e1, 0x2b53aafdd81a6361, 0x2e5558eec0df7361, 0x77d4db005717f, 0x77d4d00f7033, 0xaa9fc829bb583fb77932e1,
0x11fc3741361, 0x1577996aa4aa706977932e1, 0xeccb57ecf06977932e1, 0xeccb57ecf069d932e1, 0x746b180d29d73a2, 0x55a67552ad9c0e353a8, 0xe8d6301a45734c, 0x174ac77634367f73a2,
0x23bb1afb27f91a3a8, 0x1739ac7763567f73a2, 0xe8d6302c5734c, 0x4e6b1ce960173a2, 0x10ab200093a8, 0x3a14060191eb, 0x4330193e0, 0x40f80093a6,
0x15aa5e00093e0, 0x15b43e000945a, 0x15b5e000945a, 0x159fa00094ac, 0x158b028694bb, 0x2b16000945a, 0x205052049006, 0x40a08009501,
0x4031c26d0806191c1960d, 0x4db1d927d5f77719e59633, 0x37af649f54ba0259633, 0x15803564213abeaaa12a85636, 0x40a0009020, 0x10e05960d, 0x15b82633, 0x10104849636,
0x40001a964c1d204900a, 0x1692000900a, 0x113a0009193, 0x20a00091c4, 0x20800914b, 0x200093a0, 0x3e19375bb9d51426b0813a7, 0x22d4076de16ad42637,
0x47cccbbc9656de13582f637, 0x8f93f9fac8f172563c, 0x45ac8a1501f6565c, 0x40f864ee4c3795d39cf8972a4, 0x4d29a52d44a8f908163c, 0x946b2976741e824a265d, 0x155280e400000667, 0x361999502bb94dd50161006c9,
0x3611ba815dca6ea9a85d0a100345, 0x3732950a5d772953aa6a156543f79300345, 0x40003cff329f5e74897345, 0x80001be653ebce07345, 0x567b9dd97f59d0a670a159c, 0x4f73bb2559590a90a159c, 0x11e0693b2b20e9874e90a163c, 0x11e0230232ca852a7aa30b4fd25776,
0x47801bf4cf2b32efd695360781, 0x8f034a670bb7a71554267f65d3, 0x23c00e43303cab4be77785, 0x11e0693b2b20e9874e903785, 0x11a0000f9c29508178c, 0x40bca2ca839051f794, 0x40bca1d9555303250079f, 0x20693b2b20e8f4e903785,
0x271ecaca65642a4bf759c, 0x329b02ace70bb85437a17098d54c27d0f6c9, 0x2e3ec817a1007a7, 0x9c0006aa8e59017a9, 0x25ca82d73e5c80077f6, 0x56e3cacc9574d098d54ced0f7f8, 0x29b03ce3d959085555e7489759c, 0x19182f64e58503437f8,
0x4399b028e4efd9b0de992ac3743, 0x400079fe73ebce077f6, 0x5ca00d15daf21777599d017f8, 0x9204a529f51866b2bafaa950860776, 0x124e005d9590747a74897781, 0x81490003e73ebce077fa, 0x80d0003e73ebce077fa, 0x41d802be76fe5643c9432b77fc,
0x2f9d00852a13bbf0da031, 0x4f5b0057cedfcac854b84377fd, 0x5297ca9b954a2cc98d54cea90f806, 0x461ea0677654dd257dd4b52a70f808, 0x15f0343cacd9f47a74897811, 0x47215007ad460e137955509820816, 0x42be0687959b3e8f4e903816, 0x8001df2a7d2ce85826,
0x158c007d96aa854f4fae72860639, 0x135ec0d4be566dc2aaafdb489783e, 0x20ec0d4be566fd5564d949c377fc, 0x800401be73ebce07806, 0x12ca00632b657499554a9f81846, 0x4780c08f656533a3d71b8f2b7874, 0x4c60597b2b20e8f4e903485, 0x27840000084c54a55b,
0x11e005d9590747a7909c355031, 0x80001be73ebce07345, 0x9400bb2b20e8f4e903031, 0x4017ea33ebce903031, 0x10003ea33ebce903776, 0x108c003959b3e8f4e90e0639, 0x3ea33ebce903031, 0x401be73ebce90359c,
0xa83c3379529a9d42aa7a1a9cf83973146, 0x20010c9dd9f47a748993146, 0x3e73ebce903146, 0x3e73ebce072a4, 0x373aee4aaa879d04338, 0x675dc9555186704345, 0x2ee7e9664004f34d, 0x40baceec97749d307f371,
0x1b9d7792eac85067f3a7, 0x46eefe5d5550a00f371, 0x453ebce073a7, 0x46eee7ebce07371, 0x54ff56b01c655b, 0x87f394e6076059c, 0x549d2e96c2e60c55d3, 0x893c36528643a637]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkPacket oracle packet52 state52.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state53 : {s : Snap // s = advance oracle packet52 state52.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet53 : List Nat := [
0x26ebda9764df54dcabb21d5a639, 0x52ee0fe96ce6065d3, 0x52ee0febce6065d3, 0x5d5420c8645d539582e25cb, 0x3f6eeb9d5550a60c5639, 0x7c97141f23a667, 0x554fca50aa85317256c9, 0x52ee7ebce606639,
0x1d28403ae02743, 0x1553f7792eebcea05776, 0x2aa7e05fe1a95779f, 0x5d54ff4ababa594ab961df07e3, 0x52ee7ebce077e3, 0x5a67d28a57f6, 0x32a7fab5bce0a57f8, 0xca9fecebfebce0719e,
0xf9400be4a7fa, 0x8001e7617f599dd79cec93fd77fc, 0x4dd4fdff6775e7d2457fc, 0x32ee7ebce1457fc, 0x32ee7ebce0719e, 0x2ee7ebce07345, 0x32b79d2ebce72026c9, 0x1064d03413776,
0x10ea1401d42a7c1, 0x40aac820ac86fba017fd, 0xaebeae755549dd06c460a, 0x15d7d5ceaaa85d06c460a, 0x2bafa7aaabce738160a, 0x42fa7aaabce738160a, 0x2152c8029037fd, 0x521f86573e5806,
0x1991b94aaaa4eed9744811, 0x200001cc8de755ed55437f7a451540, 0xcc8de74aaaa1bfdbfc3540, 0x1991bce955549dd782540, 0x42fa7aaabce07540, 0x42fa7acbce076c9, 0x124124a811, 0x2f5249f7494124f35f,
0x17a833209774a17b9079435f, 0x42fa7ebce07112, 0x8d0002494c15f9969aee9ced5776dc135f, 0x11a00272cce531fafca565ea30a9adc44bb, 0x8653b91bcca9756ab361c44bb, 0x1492653954b3a18754a51c1754, 0x9d616b745908f33a0678b, 0x4000091c8610210257816,
0x873b91bcca9756ab361c42b9, 0x272cca1cad8e6754799b3198e9914bb, 0x216fa7ebd46072b9, 0xa56f261e54b32a18754a51c14bb, 0x2fa7ebd46072b9, 0x16abf8dc14bb, 0x200049298bf2a5d30ebbd9dabd9dc135f, 0x20653b91bcca974c3ae1d28d5c135f,
0x1039dc8de656774c3ae1d29dc135f, 0x104dcdcbce974c3ae1d2b4135f, 0x209b9b979d2e9875c20b4135f, 0x3aa528f2bae39d1c14bb, 0x10b2a9ba67652fbaea5096ce1612, 0x8100eb6416d00754, 0x209b9b979d2e9875c23414bb, 0x8aa9030545f9c295081612,
0x23550ce838a2ff55c2950161c, 0xaaeacea818a2cf755c29508161c, 0x7ce68f7d3f4f5654e970013e, 0x4e68f7d3f4f5654e970013e, 0xaec945369c3a13f, 0x9cd1efa7e98654ef0013e, 0x13816fa7e98654ef0013e, 0x168b57580c243f,
0x816fa7e9874ef0013e, 0xa41ea1410b044770, 0x104dcdcbce975eeba08c635f, 0x104dcdcbce975eeba08735f, 0xa80d52741e80256b, 0x1319a63003d200587, 0x209b9b979d2ebdc208777a, 0x86fd35f54d7e7435dd95d5f05587,
0x17d3f5f3e087342, 0x1040106741e802587, 0xbe9ea08035cf, 0x40012113a1ecca8c16226, 0x26800eaba0b2aaea8777a, 0x21708e4bdb31a855dd4a51b2, 0x11e10210003d463fb, 0x13800d5082ca50178b,
0xa94000073ea52c85790, 0x336a74e812956d4e5790, 0x46a74e812956d4e535f, 0x46a748d2956d4e5155, 0x27f212a8764323d6535f, 0x865b954a069d4826ba, 0x413f90957575326356535f, 0x40000375350017606ba,
0x1143212aac85326e1d760790, 0x36252b36d7606bc, 0x21909575753263576035f, 0x800013263874faa25760790, 0x435e4c748a6e1d4f606bc, 0x2f263eae826354f607e1, 0x2f263eae82635760015, 0x2f263ea9a6357601f6,
0x5e4c709a6357601f6, 0x64c709a6357601f6, 0x6c709a6357601f6, 0x1282c0e8235f, 0x2136392acaa55fe4a51beeeaa8c5467e, 0x175483ca50016ba, 0x80c1caa954aab2b2a19b2abbc59412d, 0x5d4709e3576012d,
0x6c709e3576067e, 0x5d7d2e91256bc, 0xf865b78a0790, 0x10c837b047c9, 0x2ad007766d657e1, 0x9ede656f0525816, 0x17bcde656f0525816, 0x17bcde6563d12583e,
0x178c2a6f2b7bd65841, 0x4eb2a6f2b7bd65846, 0x873b53795bdffa5874, 0x4faa6f2b7bd65846, 0xa9acd90ecaffdf6874, 0x2086b32b79f65882, 0x272370d66576512500b, 0x27a50d66576512500b,
0x9f8cf9b3a5fdb25118, 0x4c10d6656f12500b, 0x410d6656f125118, 0x10000037e756656f125874, 0xf956657651360874, 0x450d665765125021, 0x450d6656f125021, 0x3ab225665727125690,
0x543664152bad25888, 0x5470d6656f70652da, 0x5470d6656f1252da, 0x4b0d6656f1252da, 0x10d6656f125021, 0x11e656f125021, 0x3ef1e43b2bd615215, 0xacb9472aaa057dcb6bd5a2da,
0x2f1e43b2bd65215, 0xc8034b6e4042da, 0x1b28f21c9d367d7660, 0x101d503aa0047690, 0x2f1e437bd65660, 0x3e6e1bf901fb550256ba, 0x12533a15d55dd1e2a827c5, 0x3ab71e4393a5d6e2292,
0x26ee51ac891e3f67c5, 0x3a51e4393a41d7292, 0x411e4393a41d7292, 0x411e439389d7816, 0x823c87271256ba, 0x5400bd0c83f5555647594816, 0xbfd55a554966c4a82248, 0x4cf674865b0325019,
0x1305d752196dee5d7292, 0x4cf674865b125019, 0x4cf67865b125019, 0x9827865b12500b, 0xa94505c3496d65019, 0x1528aaa514782292, 0x135555c7296cc841c545ad, 0x827865b125118,
0x2596842486557fa55ad, 0xa82786f125028, 0x413c355bd65646, 0x82786ab125646, 0x9827921905256ba, 0x413c3789d77b2, 0x82786f125028, 0xaac0207565118,
0x7409ec19dd287646, 0x294825d9dd2876ba, 0x1027492912157b2, 0x21f9ec374bd656ba, 0x3e9bf3d9290525816, 0x754a93d86e9287153, 0x29bf3d86e9125224, 0x29b5cfba94a956860816,
0x3ab36b3d86e904325029, 0x80000174d94f61bc7ff6548f, 0x43f3d86e9125029, 0x200001ceb3d8eb9481224, 0x8ecdf2fbe764b648f, 0xa5a17f80366ba, 0x27df3d86f125224, 0x43f3d86f125029,
0xaaafd565554db3a525224, 0x45ac85590e16583e, 0xe87e086f90250e3, 0x87e086f9025224, 0x87e086f125029, 0x1d5c86f1250ad, 0x845d86ea505251da, 0x1d59572dec374bad251da,
0x2faa0e5c374ba565215, 0x756434ab86e970651da, 0x15550aae006215, 0x2b21a55c374c9d652da, 0x214a5ee4175a5252f5, 0x756434ab86e91251da, 0x864b86f1251da, 0x2355fdda8463dd38202b3,
0x2eb2a393bba86f9052b3, 0xbcaa92fe9f3cc817772da, 0x4c7abb0b603d8, 0x5cfa786f90250e3, 0xaec80379052da, 0xe8053b03ccb431ad97644f48f, 0x433cbfa390252c4, 0x86787a390252b3,
0x4a0a72e04270c856dcaf096da02c4, 0x10004eb5547accca96122db, 0x2000025095e12832ea, 0x8009d81e5552aa056d66656433f2db, 0x86786f90250e3, 0x800005b02509dec1a224, 0x86786f125029, 0x23c86f125021]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkPacket oracle packet53 state53.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state54 : {s : Snap // s = advance oracle packet53 state53.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet54 : List Nat := [
0x2786f70650ad, 0x27861f1250e3, 0x2786e905251da, 0x2786e9125015, 0x10f437bd6501b, 0x13c37bd6501b, 0x2786f125028, 0x7c35fd0525029,
0x435fd0525029, 0xad8359d147821da, 0x1d5f24b6b75bc94a224, 0x126f42eb355bc96224, 0x7435fd1251f6, 0x86e597ac1493224, 0x42af2f3a70ac28371a224, 0x435fd1251f6,
0xca643b00d3224, 0x1f958ceeeed65277, 0x1485958f676d653293, 0x6ce68951a532b3, 0x36072b1e96d6531c1, 0x363b432dbd760277, 0x37f3aa3b3d801293, 0x6c0c1319d96d65277,
0x6c0c131e96d651c1, 0x2021fb9d5d5013d847277, 0x465eca855575527d39a86ced4a2c4, 0x365eab66540b0842db, 0x465ecadbaceacaedee9cd43617fd5a2ea, 0x80006694d28001333, 0x6c0c31e96d6512d, 0x6c0c31ebd6512d,
0x43431ebd6512d, 0x7c03748f5651c1, 0x40431ebd651df, 0x105b2774a53fd7340, 0x643786e7e5370, 0x3e1bfac8c3d1253d8, 0x409bac965656543d59015b72ea19f, 0x4001e694d2800148f,
0x3fa1287478abad651d, 0x201d543aaa80256c, 0x200f2a7aca806578, 0x218f4b61bd75a8, 0x200d3e8f4b6bd75ff, 0x80218f4b6bd7611, 0x13e8f4b6bd75ff, 0x218f4b6bd7199,
0x40a9b1e96d65248, 0x29b1e96d655a8, 0x33a73494a86d7605ff, 0x431e96d655a8, 0x431ebd6501b, 0xa850431e8d3e55ff, 0x150a0863d18e55ff, 0x5c9342ac8296f611,
0x102863d18e55ff, 0x21863d18e5611, 0x104863d18e515b, 0x863d18e515b, 0xf8686359125293, 0x10586359125293, 0xeac2863d902519f, 0x12641c1187567,
0xe87863d902519f, 0xe87863d12500b, 0x862431eb83d7014, 0x52061654ba9bb3153, 0x105863d7065014, 0x400018462dc3dd28a50ad, 0xf8fcd2776775250ad, 0x5ce3c31e897b5133,
0x82c31e897755133, 0x291ea174ba9bb3153, 0x105863d1215133, 0x10005e46590be85f4ed54ecd53619f, 0x1001d55dc63e9f4ed54ef47b1281, 0x105863d12500b, 0x43431e89f6014, 0x6425431e89d70ad,
0x643431e89d70ad, 0x43431e89d7014, 0x86863d125014, 0x4d2a46731a85754a50ad, 0x863d125014, 0x230e4aaed784a5d70ad, 0x230e52e9578a5d70ad, 0x564260ba439fd7133,
0x230e52f5789d70ad, 0x46182f5789d70ad, 0x94ba0beefca7fd7153, 0x5f49018bdd5a19f, 0x4282f5789d70ad, 0x42832b789d71b2, 0x85043789d70ad, 0x21467a8566554782544133,
0x1580e0c83590001b2, 0x4f34a680ca902277, 0x40a1bcbfd55277, 0x5cfd73c003c2281, 0x20039343d55ee764a76293, 0x1699ce05cb2247b727f767fd36153, 0x1d6a857c0f6741e824a0a2b9, 0x1d6a85463f6741d02ca22b9,
0x40a1bcbfd7128, 0x8143789d70ad, 0xbc35252b54128, 0x10321ba4a9dd74128, 0x190dfeca9dd74128, 0x200025a0e43bb78a513a, 0x857c86ff7b29dd7277, 0x101c86ff7b29dd7128,
0x1b70d6ecba9d7277, 0x10952a12a4c506294, 0x80ca4aec855c250a422b9, 0xb4772b2d945d7294, 0x10108ba11562862b9, 0x10182ad055619e802c4, 0x10586ff7b29dd7128, 0x40361bfd945d932b9,
0x156f8b21ddbf5253120, 0x555463d8bdd713a, 0x20b0dfeca9dd700b, 0x10dfeca9dd700b, 0x1347bf2ba4aefd740e3, 0x21ba4a9dd700b, 0x2ae03a50e3, 0x21bcddd7120,
0x4378c7d7128, 0x1b021d480ca215b, 0x10dbf2f9f94eb71e3, 0x45874204bfd72b9, 0x433c89d72c4, 0x332b789d735a, 0x64378e3d5500b, 0x64378e3d700b,
0x830ba16c2280021d2, 0x9e14600024a0a3cf, 0x40085665543c94a062ad, 0x5ed4c6aa10adacaaacda9aab94e594a400, 0x251428cf000864350ecea1db, 0x12643789d36217, 0x643789d36217, 0x800eb9953d776fed5774991400,
0x94006040692a85534, 0x9a1742ba9ca7876fed64dcb77592, 0xd8610bae242b1fbea600ea35e, 0x3aa95d87b000a7e0159a, 0x36d5db401648459d, 0x643789d700b, 0x43789d70ad, 0x10000000d9292e841120,
0x4f96b4001da0138, 0x1553800ab523a1e3, 0x11893cb7577ca5b1c65217, 0x3ebaa5b125021, 0x8c13fd5995d4943f50ae2217, 0x2d96eaca8465b125277, 0xa8e40055bba3a294, 0x22eaca8465b125217,
0x47aa5b12500b, 0x2000000b06520841021, 0x865b125217, 0x86f125014, 0x13963704325028, 0x2916025277, 0x13a8dd72ad, 0x4ca00422b9,
0x2e190525028, 0xb5e92805735a, 0x87709b89d72c4, 0x40002c05250cee943b2535e, 0x10ee1371252c4, 0x27342590ceaca852b2535e, 0x2fa0cd7ac953a72370, 0x9fe8c6a63bda4dd5639bd233f,
0xe806e1371360191, 0x806e1371360191, 0x2e1371360191, 0x800005dc75d31cea9be8d9d7199, 0x40000ee3aececea9bea9879d5a12a, 0x15d143250a4dde39d5a022, 0x2e137125022, 0x100004833426750b2512a,
0x20000b7730c27ba5feb2512a, 0x806e1918e5118, 0x806e19125118, 0x2e19125022, 0x20bb8c197f9f6028, 0x10fbd674a106566dca512a, 0x1067912512a, 0x4000121c908041191,
0x279125028, 0x100001473421ba512a, 0x8e5e401a94ba53199, 0x20000b5f7afb9565674ed576c7251a1c1, 0x40003caaaef59d2eaca54aeb6b253199, 0x400016b2ef59772eaceea855c7251a199, 0x20000b5f7afb975674ed576c7251a199, 0x23579020061c1,
0x55e5e35841253277, 0x57e4900f5a2c4, 0x2000035f7afb97567ed576c7251a199, 0x400006bef5f72eacfda86c7251a199, 0x7c1af0325199, 0x8755354027a2e2, 0x2000010fee5d59355c6d1a33f, 0x4a54bed55c6d1a351,
0x80002d42482e750a94ab253352, 0x40b7b9725022, 0x20000d1d2509efed32512a, 0x816f0325022, 0x2f032512a, 0x1d032a7b294ee742add1199, 0xe99f2a7b294dfb2d733f, 0xa98c03d5f0191351,
0x92f125199, 0x2f125126, 0x2294dc0251a9, 0x2514dc02533f, 0x2514c0e514d, 0x271a02533f, 0x2f1c0e515b, 0x11c0e5125]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkPacket oracle packet54 state54.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state55 : {s : Snap // s = advance oracle packet54 state54.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet55 : List Nat := [
0xa8d68c0e5351, 0xa8d3c0ca5352, 0xa9253c0e52ad, 0x15240c0e5352, 0x1702c0e535e, 0x1902c0e5351, 0xf8340e5363, 0x102c0e5370,
0x40e5395, 0x17312e080a53009, 0x105061a5009, 0x10701a514d, 0x25050210b7159, 0x100229e15159, 0x2303cc2b011e4, 0x20043025159,
0x42067af3a6c87397, 0x2003025397, 0x200c0251a9, 0x2000653cc, 0x100d253cf, 0x575297169d7400, 0x17d143273a94dd7415, 0xbea7432179194dd7415,
0x21b1c2065465, 0x6da1240d2534c, 0x5765e28b654bd, 0x4ae1022d25415, 0x2e1022d25400, 0x5a1240d25415, 0x8d647f3b007a01d, 0xbc70dbc163a01d,
0x1ffd5ade0bd748d, 0x82e1240d2501d, 0x97ca1484252548d, 0x2e1240d2501d, 0x2e102d2501d, 0x2a1d4040525340, 0x565b0ee395254c5, 0x10aca72c0525592,
0xaca72c0525592, 0x2529965352559a, 0x14c955cfd5539d2534ae, 0xba9e2bfc8159d, 0x25396535254ae, 0x4a72c0525592, 0x27991742052559a, 0x1396368d2559d,
0x2797063785255ff, 0x139633d2559a, 0xb4e00429d759d, 0xacf320405255ff, 0x27912568525608, 0x1904bd933a9, 0x229c04052560f, 0x272c0525608,
0xbb4e7048d25611, 0x561caa705fa53616, 0x10ce7048d36061d, 0x87e01029d9361f, 0x10ce7048d25611, 0x4e7048d2561d, 0x6dfe00dbb361f, 0x2e1971976ed4eb48162b,
0x114e702d252ab, 0x19075aae572c923a2e1, 0x320bb82a75c923a415, 0x190764aae55c923a62f, 0x159032ee305400215, 0x2ab385c32bd35291637, 0x552673895a525215, 0x55673a415a525415,
0x100628e562f, 0x55673895a525215, 0x87e0ba9481415, 0xace701a525637, 0x75524df80564f, 0x42274a391eb2565d, 0x2a73894ad25611, 0x155dd4c87657dae8165d,
0x577ce7120d25215, 0x77ce7120d25215, 0x2df94837f365d, 0x84273894ad2e2660, 0x2aa194ca6fc2fb081663, 0xace7120d2519a, 0xace702d2519a, 0x4e702d25215,
0xaac0d29523a59d, 0xb940d29436a611, 0x1755f2e5f75c192923461d, 0x5d57cb97bf756c949d7461d, 0x11270320d2559d, 0x224e5dadab7611, 0x36179c5a9a9d761d, 0x2b79c0f9a9d7637,
0x56f381169d765d, 0x2d69c599e9d759a, 0x103e01029d7660, 0x89381169d759a, 0x9ba7022d25400, 0x1127022d25400, 0xb64a122525359d, 0x97e7029d2565d,
0x97e702d2565d, 0x112702d234663, 0x1127039525676, 0x1712702d2561d, 0x8938169d71e1, 0x112702d2559a, 0x2000012979c3dbab2565d, 0xeca8461f0a0663,
0x2b695285aa6ab5c63a676, 0x2a1b7c935469b6a120, 0x2f9326de0bbb3663, 0x138169bb3120, 0x213817ba5365d, 0x4d09c0bbfd72b3, 0x42702d2532b3, 0x1002108d2548d,
0x11e702d2532ab, 0x2702d2532ab, 0x3e93ede17d90252b3, 0x10270b05252b3, 0x2702d360120, 0x10270e152548d, 0x102702d2519a, 0x2702d25215,
0x32ad4cab436a442ab, 0x6f457d3dc2a4d1, 0x6410564a7253e3a62b, 0x87ca144952565d, 0x5e50a24a9d7676, 0x4a069536067e, 0x5e502a4bba567f, 0x20000a035480c200680,
0x5e5034bba567f, 0x47a528f59525333, 0x8f4a5049525333, 0xbca3059525592, 0x8032a59d07a96a44676, 0xbca069525333, 0x1bf9d2bc59525592, 0x37e52bc5952565d,
0x37efe504952567f, 0x6fca504952565d, 0x226f457d0ab5a67f, 0x7d61a9407c802680, 0xfa8952db9e567cccffda852516f, 0xaea99c152db65c3ecaa9ea1fbd5a61c, 0x41e7f28e0b6d4fcce516f, 0x26854d0a816100061c,
0xaeaeab42a158a6aea82d0061c, 0x200006664b9081681, 0xbdaeaddef54b61094d59559dd59f815b4, 0x40010843474a92561c, 0x105ed756ef7aaf0caa94d59559dd59f815b4, 0x20bdaeaddec2e90b9aa8cdc7595555dd59f815b4, 0x8f6ba59bb559782a2fe65c2950815ce, 0x82ffad572bbdaaa133274a8523a5ce,
0x255b40c1516f332ef695081624, 0x12e8423b573abdaaa0332f4a8523a2c2, 0x5ff652eb786565cdcf595555399d4de523a363, 0x4baa7619dd7b0801aae8045b4, 0x4b61ec78a06667470815cd, 0x2509ae5eb17e51e643a84ce52c2, 0x2ff91229fca3823a84ce511f, 0x27f28e0b6d4fcce516f,
0x15949572b5, 0xc834fe51c14fa84ce511f, 0x6536f0c48a0f77f0ed422c2, 0xca4b044baafe547d95952876b652c2, 0x4fe51c14fa84ce511f, 0x9fca3823a84ce511f, 0x1680aa93145f9c29508116f, 0x367bd96a52dcacab5d429d72c2,
0x4356ff32ac976da5429d55363, 0x4356ff32ac976da5429d7363, 0x4344f99e4bb6fed429d7363, 0x21fcce90a430e9d752a, 0x10ef27a0e64b0fd5a5b4, 0x400ab292e3fda8525363, 0x8dca10549525371, 0x400f292e3fda8525363,
0xa95290801d74c5, 0x52524d495255cd, 0x400f2926fda8525363, 0x2524b595255ce, 0x200be6155921d865429d7612, 0x1003ca482a8525363, 0x2007e6174926865429d7612, 0x25246ca8525486,
0x1f32ac976d8dd429d72c2, 0x268017ccab905db76afbfd7612, 0x4d002f995720bb6ed5e9d7612, 0x801f99564bb6fed429d72c2, 0x54322b429d5a5d3, 0x4a482a85252c2, 0xa41fea4a52185b206004, 0x21c063d5f9cada435954ab9d9baaa8a5004,
0x405d5da9cfa435954a8cdd557525004, 0x9d4a383a85250e2, 0x200283e57755cfe5429d5a016, 0x2e51cf0ca8525016, 0x2e51cb54a852511f, 0x2f9706acf951d2eb2a353b31e84c62a9, 0x2e95280c2654274e6afa6fbef57310, 0x5f290b09950cfa5d6546eae7af2baeab72a9,
0x2e51cf4a8525016, 0x251cf4a8525016, 0xfa5201029d70e2, 0x10015a03875676455a11f, 0x251cf49525016, 0x4a035952511f, 0x4a069525016, 0x105e303d2523b,
0x1b029509bb67bfd5a2a9, 0x36054a534e7bfd72c2, 0x55af029ce9d7310, 0x1120bf415765c69d36363, 0x13dd576b2a39fb6a3fbd716e, 0x40008a0fd4a7c0a371, 0x80031402aafa90aa81372, 0x2a55803833a0f6425044486]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkPacket oracle packet55 state55.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state56 : {s : Snap // s = advance oracle packet55 state55.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet56 : List Nat := [
0x54a04aa952a0ce83d95d2ab4452a, 0x406a833a0f64504541, 0x96502ac69d716e, 0x200515609d55f57666557c221d, 0x80141783da9dc29d7029, 0xadf32264108121d, 0x67462800d5002139, 0x417480533aa9d72a9,
0x82f00a9dc29d7029, 0x2a9281f7372f3a5d35dd77bf3c12a9, 0x155f701800b71a983e157363, 0x965029a9d7029, 0x41784da4e9d7002, 0x12ca0029d7002, 0x259400525029, 0xaa940052511f,
0x64a03ad2516e, 0x2b22c8674a990519f, 0xace86a2f1e2, 0x2914b2a66ccfaa2f218, 0xc940052511f, 0xba55ca0a3477316e, 0x21906104218, 0x4ae060a52501d,
0x20ed216afbea54716e, 0x4a4820a54a523b, 0x1f503d252a9, 0x965c5d9e9d72c2, 0x25f5820a5252c2, 0x134210cb4633381310, 0x4a4820a52523b, 0x104c61120a5252c2,
0x104a1120a525280, 0x2aab2a6d8bdd713a, 0x4a1120a52513a, 0x25094ca52523b, 0x4a120a52501d, 0x25f16252513a, 0x32994cab478e53280, 0x29933cac9478e53280,
0x4628ca31812c2, 0x29552eab4c6905251a280, 0x2e00000069252081340, 0x259014f8d25280, 0x4b2029052513a, 0x460021523b, 0x4a12252501d, 0x214332955d59953809653280,
0x253d40f5251a0, 0x85a4a3901555464a860a29a, 0x807a9417aa50429b, 0x40006490fd0a6da22c2, 0x449819c8ccbe591aaacd9fb5a3a00b, 0x4aa04352529a, 0x13c810c821d72c2, 0x940052500b,
0x279870d9d23a1a0, 0x2010d9d25280, 0x2b2aa925512529a, 0x178cf497523a2c2, 0x1506d9d252c2, 0x154879d25340, 0x15d8e19005363, 0x2a039d25340,
0x81582e9d2539a, 0x102b009d252b3, 0x12941f2e032c2, 0x2b009d251a0, 0x2059d251a0, 0x1359aa15251d8, 0x20540546384602b3, 0x290951429d55340,
0x169a350c32539a, 0x169a350d2539a, 0x212350d2539a, 0x10c837b0043d2, 0xa5212a1285251d8, 0x54d0e9a515360340, 0xa9521270d251d8, 0xa521270d25197,
0x44a831963d71d8, 0x1021270d25197, 0x21270d25197, 0x2ef50e50527bd6f1d8, 0x1060f0d251d8, 0xfe8d12125333, 0x20f0d25340, 0x1020e2d250e2,
0x14a400525004, 0x20400525004, 0x212252519a, 0x25524aa480d4629a, 0x1180d50bc1046333, 0x3214005c65333, 0x234005c651e8, 0xba5eede46e001333,
0x400525333, 0x1529432303c2539c, 0x2aaa6f0c9baeab448253c3, 0x555e46abb231458253fb, 0xabec32303c253fb, 0xaaa9bc33210448253c3, 0x3a517553eb706403, 0x5554d6a199d51c10653c3,
0xabec329070c253c3, 0xa82aa57f00ec2548d, 0xa8f4348a1d2a856049f, 0x55eb99d502a84254bb, 0xabec32904842548d, 0x15577aecfba85d90454bb, 0xabec329024253c3, 0x12432701653fb,
0x12a80350a48d, 0x3e93ba87e406722e1, 0x4617ee8116d654bb, 0x46e4ee8116d654c5, 0xa82992a87c2c272561, 0x15243248242556f, 0x7efc2f51b8425574, 0x9c07b0d8e5579,
0x4507efc3226c2557d, 0x150414f8406c25592, 0x2a5286420042559d, 0x2a486420042559d, 0x80002ae964210a65c0c255c9, 0xadcfa66408015cb, 0x2a4864004253c3, 0x1bb28640042539c,
0xdbc3224242551e, 0xf99f267505042559d, 0x7ccf933f8640c2559d, 0x75dfc3226c255c9, 0x957c215dec255cd, 0x2aa255554485fd5ec3a286, 0x3e2cd351a955f42a5ce, 0x1ff1927a9e755c355a1d0,
0x81e25d55aa10f55665757cfc7e91486, 0xdbc3238584251d0, 0xdbc32382c251d0, 0x5c670ceb7e4086722e1, 0x2f20a7ec3e2dd67201b, 0x1b78640042501b, 0x124324824251d0, 0x124321c2c252e1,
0x5f4d94f8dc206539c, 0xbadf3600e5400, 0x5f5a19b68c125486, 0x248640042501b, 0x5d6429d8312bd71d0, 0x40000dd64d9d35c06539c, 0x20000025b0165486, 0x75639d35c06539c,
0xed847225c06549c, 0x277be39b3c12551e, 0xe9b224242549c, 0xbefbe400425175, 0x11c3ab3aa55d51acaacc86e4fad6529, 0x8594d28006d652a, 0x80d56a8541ecdacfd756f, 0x17d36400425175,
0x1d36400425175, 0x6cd651d0, 0x4000256cf9f01e8a556f, 0x4000256cf91e29e556f, 0xe812e81145d702f, 0xf9e01157655bf, 0xe99f2904228a55cd, 0x320b5a15d901605d3,
0x4a0eeca42d0015fa, 0xaaeacc9554dd5de52e10a55aa039c, 0xa899127794255bf, 0xa8990f7942502f, 0x1513206942502f, 0x2d92c987bf29a549f, 0x55d6594829509a5016, 0x15132242425207,
0x2a19e40042549c, 0xcee8554649c291561, 0x2a26400425207, 0x43600001687aebd72cc, 0x877e41caa95d2b2aebd72cc, 0x9656020003650c43c3, 0x8602243a190f775d908c449c, 0xc9dcb250c2c291139,
0x412cebbbe40c291561, 0xbdcb21c2c291139, 0xd9a1c06c2556f, 0x114b21c39429102f, 0x114b21c2c29102f, 0x12b55f268e72139, 0x20c82a13b361afea286, 0x114b250c2c25286,
0x114b21c2c2502f, 0x27f2143937565286, 0x11321c2c2502f, 0x33613c9de82e78a52e1, 0x20000126370c2143a403, 0x80004d9f251542145499, 0x2a1640043604bb, 0x336e0ccae82e03d7561,
0x1d2c824118256f, 0x2a16400425499, 0x22640042502f, 0x9c9ee2c125175, 0x9ae009725200, 0xd8d6eb047065207, 0x261c10470c25207, 0xd9490a409d65499,
0x261c1042425207, 0x290165499, 0x16c8774bb, 0xa832095f87574, 0xaab55655fc593dab672579, 0x4909cb3d67e501b, 0x8b529743c25002127, 0xa94ab3aba599b5d4a89084579,
0x13c060940b0a82564, 0x800ac966540b0a82564, 0x8939693ac2501b, 0x2a0c8277efd6e2127, 0x87aa5a0ea94a821f2, 0x2d0954c95c50520024a, 0x101576564ae10a91a224a, 0x11272d20425006]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkPacket oracle packet56 state56.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state57 : {s : Snap // s = advance oracle packet56 state56.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet57 : List Nat := [
0x11272c2425006, 0x17192383d701b, 0x85719209d7127, 0x2240424251c6, 0x47aac942a5d9d56edcaa84a224a, 0x1b3c0242524a, 0x22402425200, 0x987044ac7d727f,
0x99c11f8901d72ca, 0x9871f8901d72ca, 0x130e08901d72ca, 0x1053a56ee8543aa462d2, 0xa8a5568901d72d7, 0x1514a08901d7016, 0x44e94f2ae76264c2b32f72d7, 0x9c3044ac7d7249,
0x138608901d7016, 0xcdb8253b028a5006, 0x11208901d7006, 0xa9412e809d7016, 0x42bac0ad9d7249, 0x272a51ac891e3d727f, 0x2353ee8d295541d7155, 0x10c04245365554677aaaaaabea577297,
0x2aa679565e0bd7249, 0x55409565e0bd7017, 0x5429565e0bd7017, 0x5de593708209d7155, 0xa852ac809d7017, 0xa852e809d7016, 0x150a0809d7017, 0x1132a6a9004155,
0x9d8548b6e76011e1, 0x891f809d7155, 0x1120809d71e1, 0x9d9a5d0e0615207, 0x139d0c10e0651e8, 0x8061ed65249, 0x1393c10e0651e8, 0x130e5d0e065207,
0xd809d83d6512d, 0xce8123d0c6513c, 0x130e5d012513c, 0x361ab691ead6527f, 0x261c10125155, 0x100000350a3f014b8c128f, 0x1d3410e06528f, 0xaf9e76aab20ae6ed615297,
0xaad9e76aaa4ae6d5c7215248, 0x5402bf6d3e2248, 0x2aaa5175555c3f264760248, 0xaaadd8baaaa4f9323b791248, 0xca84c6f7a101127b, 0x810e8a1d0000da2297, 0x4075745f91ddfb41c96daa01c7, 0x401d49d392741546297,
0x406a833a0f42454297, 0x24a95e1fc8eefda0e4b6d5941c7, 0x2695e1fc8eefda0e4b6d5941c7, 0x8000cb407929602ad, 0x1120bd2065016, 0x40000155dd664aab2a6cffad5454019, 0x1557750955657652e10a55aa0100, 0x113290e065019,
0x22410e065016, 0x41bb84b7905c725006, 0x1b3c2104125006, 0x1b49c104125006, 0x1b3c104125006, 0x200000ca4a090ba5017, 0x224104125006, 0xc9a0bd60360017,
0x6efc63502199102f, 0x80000e29410125100, 0x22941012502f, 0x22410125016, 0x224012502f, 0x13842f0165100, 0x13823d01650e8, 0x1382f01650e8,
0x10ef0165100, 0x2f0165100, 0x4000010a01ba5112, 0x84d5d02049d713c, 0x10aa34032511c, 0x200001bac00bd5a13c, 0xda81990832924c414a, 0x3726865f72021f614a,
0x7fefc20414a5155, 0x6e4950cbec242514a, 0x1fb0021d7155, 0xdc92aa3412514a, 0xc92aa34125027, 0xb9ea524125127, 0xa99d33204147171, 0x15b7303ca5175,
0x1b02aa3412514a, 0x102aa34125027, 0x10aa34125027, 0x260c20412511c, 0x21420412511c, 0x21404125027, 0x15860bd7112, 0x214c00f60017,
0x5654e47b20aa836c2127, 0x214c00e5017, 0x10a75003e5127, 0x10a700be5127, 0xb9e017f21139, 0xb9e0e0be511a, 0xb83e017e514a, 0xb9e017e511a,
0x997aaaa15995016bad6139, 0x15021206b6514a, 0x1502016f25175, 0x1502017e5139, 0x10fb2559d1d6412d614a, 0x10a017e511a, 0x2140125127, 0x9a5039e5139,
0x218dc27955fa5155, 0x26842f7293ddab87175, 0x5618ce7955fa5155, 0x1f550129e5187, 0x86dae070fa500b, 0x865413b8b29e5155, 0x2e171f9ec12edd8718a, 0x10e8270129e5155,
0x1f5adee9dff801187, 0x1f1b9806d4ba511c, 0x108ee070fa500b, 0x10b8e702d8a511c, 0x2a1d952cfbc8a1b465118, 0x2102d41155, 0x10b82ed003a518a, 0x2e357df1aba85292d8200a,
0x432ba568d19e500a, 0x108eed003a500a, 0x108ee01ba500b, 0xbd3ea733801015, 0x109a01ba511c, 0x9a01ba5139, 0x114012e200b, 0x2d084290025189,
0x228061dd118a, 0x2d04202425189, 0x8201f65199, 0x3e7eea1a86ecad719e, 0x10201f6519e, 0x2480f6501b, 0x201f65175, 0x2b0c201251a0,
0x234202125189, 0x23420125189, 0x11a1e1651a0, 0x271c0125118, 0x234012500a, 0x40125118, 0x150b085d125150, 0x10785d13601a0,
0x87842ebd65119, 0x10f085d125119, 0x43f07e9d7150, 0x1d28c00573f1ab, 0x41a9495287b2c41b1, 0x973219597d91c69f4af1b4, 0x546acac8097e511a, 0x10c0041faa0651b1,
0x8406a81610e51b9, 0x134a02d992a43e8477d4019, 0x87840469fd711a, 0x807a9fa0e51ab, 0x12e4c001af1b4, 0x19070808c7d7019, 0x10f0808c7d711a, 0x80af8db2ba70b93bf65128,
0x170908089d7128, 0xc837567d52b2aabf634139, 0x190708089d7019, 0x875c0d5904cccdaddce9d81124, 0x10f08089d7019, 0x21e10112511a, 0x17091291360124, 0x10f0089d7019,
0x2e60e011250e8, 0x2e18e01125128, 0x2e12011250e8, 0x21e01125124, 0x2a38030965128, 0xa854d298bf6134, 0xda92a3d64f59b56139, 0x1b5240d64f59b56139,
0x25b55140d65c959f6153, 0xa8e2818f9d7002, 0x151c5031f25002, 0x8a1bce07139, 0x2a38a00325002, 0x2a1600325002, 0x83daaf144aa802153, 0x1026c6af20e4328d4b2a1575bf6132,
0x2b602060ca5132, 0x2b602060e5132, 0x75aad09677552f9096153, 0x400d543163ab4bf6515b, 0x2ea16062865153, 0x24a556532a147efff54179, 0x2a16062865128, 0x76565083eac1d36153,
0x9610421950a09a5179, 0x2a16060e5029, 0x2a160125029, 0x4a505b165128, 0x22ca0a0a5132, 0x866079a9d7153, 0x2199604136015b, 0x22960a0a50e8,
0x16a89500a5153, 0x400004a921370023a179, 0x21e04a0a5199, 0x21e0a0a50e8, 0x10bb3e6e839f6132, 0x12981652824e21b1, 0x118001e0fb67f61b4, 0x1000038668d520bd36132]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkPacket oracle packet57 state57.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state58 : {s : Snap // s = advance oracle packet57 state57.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet58 : List Nat := [
0x8416ea3c84bd1eeafaa55655a5132, 0x86a49f203d7132, 0x86a49e0bd7132, 0x3aeaffd1de0134, 0x177c86cd3eca19f57d6f197, 0x86a49ef1a5197, 0x10d493c165132, 0x11c93c165132,
0x239270065197, 0x23920125132, 0x21e600e5197, 0x21e04136015b, 0x21e041251b1, 0x2ab785554c5d076f1b4, 0x10f009d7019, 0x21e0125124,
0xb4b02516b2519c, 0x2a02417601b9, 0x203417601b9, 0x20341651c6, 0x203005d7145, 0x437301ca51c7, 0x20007d7145, 0x20f500a51da,
0x40200e50a7, 0x20cb01651c7, 0x20d01651c7, 0x4000e51db, 0x4205718bbb31e1, 0x13a54348bbb31e3, 0x1dd04053601e7, 0x8474812951e8,
0x27d080ba151f5, 0x10ca40536015b, 0xca40536015b, 0x100000f90abf6bfee2c32e21e8, 0x82d15360153, 0x1070405360200, 0x8fc053601e8, 0x10850675f4a975b1a028,
0x810001cb2aa94cf60207, 0x100009321b0db865267756a12a, 0x10405360028, 0x10bc7718bbb312a, 0x10f8775f176015b, 0x10bc775f176015b, 0x40a7307251e1, 0x490bc853f21072911e3,
0x278e2d36012a, 0xb46fb5971f6015b, 0x1d52aa819c0407e823b6a000, 0x41ae1eaf4f2e4dacb9c29b6a000, 0x13cd9351d360000, 0x13cd971d360000, 0x4933ee9aa1360120, 0x10d403ea60f6015b,
0xc9eff53d1760120, 0xb97f495795176015b, 0x7d3f21fb57555176016a, 0xf8f421fb57555176016a, 0xf8f42fb57555176016a, 0xfbc2fb57555176016a, 0xcaab765574755176016d, 0x1f3cdf50d36016a,
0x13cdf50d360120, 0x210fcb53f136015b, 0x3722556741630716a, 0x2b678b70536016d, 0x173a4df1d36013a, 0x2bb1c2084119c, 0x13cdf1d360000, 0x278b1d360000,
0x8a1ea81391760120, 0x2e7853536001d, 0x8320155dd92ca84f0dac15465120, 0x6400382af52aba6a3b6a13a, 0x13cbb35360120, 0x740ca592836013a, 0x427833d360154, 0x95ba9581bd6f15b,
0x42d567416319a016a, 0x27833d36013a, 0x4f00536001d, 0x1319a59d01120, 0x1538f005360154, 0xa8b005360154, 0x805daa8b212015b, 0x4021866cd91f6016d,
0x8f00536016d, 0x2301995058de76f1d8, 0x138cdd55549f79071e1, 0x8d15360153, 0x8934b00536015b, 0x4049fc5a53601e1, 0xadecb0804cf60154, 0x10585004cf600f8,
0x2022bdc8ce2525154, 0x100f0053600f8, 0x1005360153, 0xc9268b60154, 0x190e076015b, 0x100d1c2076016d, 0x104b8f4d5c3fdd760022, 0x100d0e0760022,
0x80d09268b6016d, 0x101a124036016d, 0x6c2d5403aa965190, 0x1284070f7251b4, 0x100d240360094, 0x8242859f600a5, 0x806859f600a5, 0x8350b4551c087601b9,
0x267828c1a855c2357b528ec33eaab64f1d8, 0xa9a1613d4a698d54bea173ac801e1, 0x200a0d4202a51abdb43b1f006, 0xa85090129a53c2282159, 0xb5a300000ad6a1a0, 0x2042a04a6fb943d4ee121b9, 0x1090150209360006, 0x107492900d5221b9,
0xda64024f1d8, 0x4b503079d524e6d55aeaba28221e1, 0x23090150093600ef, 0x408540ce9bee0f4feb73f126, 0x100610a534a5aae8aa7756a126, 0x56752a6714a52c8eb2a050cdcd82147, 0x805996a62e4ec990d565654bed75f31cd8a0147, 0x807f09015009360147,
0x1f090150093600e7, 0x109015009360006, 0x10905009360006, 0x848f7013600e7, 0x10902a1013600ef, 0x1090630136011a, 0x1090501360006, 0x100d01360006,
0x230701360022, 0x83869b6002a, 0x10701360022, 0x124036002a, 0x19d38de54e95007094, 0x859f60094, 0x101360006, 0x819670ca961650a5,
0x40dfa790a8148b250a5, 0x10151aa5012e20e7, 0x9672c805d702f, 0x13c854f1f250ef, 0x9af0a811b2511a, 0x4b61a5547739e5126, 0x809670ca96e0ae20e7, 0x2790a81b2502f,
0xebdf40f977700b, 0x131ba81320650a5, 0x13c849b1f250e7, 0xbf4f210032500b, 0x12cf210032500b, 0x10a177a040a5, 0x4f2100325002, 0x4e900325002,
0x4ee3012500b, 0x134e55012502f, 0x9a1749bc1250e7, 0x55baf0c9a0a50ef, 0x134e904052e211a, 0x9da90c81d65126, 0x1342e9041250e7, 0x1342e901250e7,
0x134e90125029, 0x46a90125302f, 0x27529ee0a530e7, 0x13b7c3297b03f650e2, 0x4e904052502f, 0x27483d65016, 0x76c0dbc03650e2, 0x45a8d5900f650e7,
0x2eab1aea9e1342060e8, 0x2b0caa81ecfcb2a17952c841590cabd8e50ed, 0x200df2c8ea19f374bcbcdf95250ef, 0x100fff2c8ea19f374bcfdf95250ef, 0x2596fb74bca43fb7d40ed, 0x80ee52d55766420abcb556554c5611a, 0xbce86d755dd9082b29f5993dbf4a009, 0x25872190ba5e7efca7b6e20e3,
0x4e948025009, 0x2baa6aea9e1342060e2, 0x4e9012500b, 0xf9b82f036501d, 0x9270b81f6501b, 0x920bb81f6501d, 0x57477528cd39425017, 0x426abf8cd2c25017,
0x426abf8f2c25017, 0x84d481f65017, 0x14a865253b125029, 0x27abbc81f65022, 0x15a800d55502f, 0x8d5281f65022, 0x8d481f65017, 0x1294ed554c0792bdf022,
0xa84b2aaaa63aa83792bdf022, 0x4aa2aa895507e5550e2, 0x101ccaebde8305f2150e3, 0x1305690125022, 0x130eaa51814650e2, 0x40f7d5919c0250e3, 0x1316a51814650e2, 0x1316a501c650e3,
0x115267041250e3, 0x11526701250e7, 0x4c5ee8f41650e2, 0x98bdd180e50e2, 0x13169180e50e2, 0x131690125022, 0x11a9280a50e2, 0x8dbf0125027,
0x11a9014a50e3, 0x8d4961e50e7, 0x11a90125020, 0x85d5d0125022, 0x575646717b615017, 0x80155541ca80e5019, 0x21ec3d9614995955b931cacc8410e3, 0xaeac8ceaa0ce15002]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkPacket oracle packet58 state58.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state59 : {s : Snap // s = advance oracle packet58 state58.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet59 : List Nat := [
0xa854d7507d7017, 0xaeac8cea1ce15002, 0xaeac8cea1ce5002, 0x150c8cea1ce5002, 0x150c92a1ce5002, 0xfd94aa1ce5017, 0xadd92a1ce50e2, 0x15492a1ce5002,
0x1f1e92a1ce5017, 0x1492a1ce5002, 0xbdbc922ce5017, 0xbdf922ce5017, 0x174922ce5017, 0x2b4922ce5029, 0x14922ce5017, 0x14962965029,
0x148568ce50e2, 0x228763f7f59650e3, 0x520df853ce50e3, 0xac1529413ce50e7, 0x9f8ee18d25028, 0x20df853ce50e3, 0x12abfc657959650e7, 0xdf853ce5027,
0x14853ce5027, 0x168f40810e2, 0x674599d15e741b230a6cee2032, 0x2948794e5002, 0x10cc18265250e3, 0x1485a4e5002, 0xd9f367800c200094, 0x29010ce501e,
0x640cc8194854a900dc91032, 0x2900ce5002, 0x14bc165017, 0x1dd0125019, 0x14878d25027, 0x8909487965014, 0x800001d690125016, 0x81555401aaa8e501e,
0x2970065016, 0x3a784ab9f2a097028, 0x815554011e8e5032, 0x529012500b, 0x29012500b, 0xb830125014, 0xbc816d65016, 0x83cb2a95f4f2a8776564eec4027,
0x42804d851d4f2a875db77eb0000, 0x22f974125000, 0x40000f0bc8c3d291009, 0x45f04125000, 0x4182b1e5009, 0x8304125000, 0x8300ce5002, 0x1000021097c1281009,
0x2a0c9937925016, 0x77c70400525f6018, 0x419320925016, 0x41924925016, 0x8300925016, 0x830125000, 0x874965002, 0x807b01784e76afeca53014,
0x22cf05ceb049f6009, 0x8970081307f6004, 0x1902e065004, 0x1b060e5009, 0x10e065002, 0x9e165004, 0x10125000, 0x290025002,
0x4909d7004, 0x92125002, 0x360004, 0x4000615006, 0x2125002, 0x25000, 0x2499ca50801002, 0x4bf263cfc0295004,
0x80757782c52006, 0x13943b7f3000009, 0x1933dd94c1e555004, 0x877deee7c907553a00a, 0x52aa00bada19500b, 0x1d94dd94c1e55500a, 0x2000032c80ae900014, 0x10800e195016,
0x100001955540170e195017, 0x8000246aa970b4815a018, 0x15b94abd94cb38353a019, 0x200030215995552a84a12c9de93a01a, 0x400060a194abd94c1e1553a004, 0x194abd94c12e97200a, 0x65252980791019, 0x194abd94c12f501b,
0x1f0150803c1601d, 0x873ac942a52a757d2fa2f01e, 0x8003e965ca856eca670fae76020, 0x131addec98037022, 0x5c655a027, 0x4143b6eaaf654ed82fa7601e, 0x200c9555eca61baef2020, 0xc9555eca61baef2009,
0x12400000f0808101e, 0x7c1a8d50b06020, 0x5c53ece8007022, 0x194abd94c12ef200a, 0x32957b298247101b, 0x32957b29824400a, 0x200030e1f96a9f83a46155a01b, 0x40b2957b38245201b,
0x32957b382452028, 0x100eae0242a029, 0x10902a, 0x1b70e078c11032, 0x32d775180465d1032, 0x2a77295703c5d10a6, 0x15d94aa9dac2c5d10a6, 0x26f3299303c25d10a7,
0x432957b180c25d10a7, 0x4d7c1504a53421950ad, 0x32957b3825c1032, 0x9fa043c20a7, 0x6c175f01a75a0ad, 0x1f90acb81fe7d10ad, 0x53f61a14910e3, 0x192aabd80be7d10a6,
0x32957b3824400a, 0x7c357b00c277028, 0x15cebbd8401caaf0a7, 0x1fb4abd9c1a7701c, 0xa52100255a028, 0x52957b381cc710a7, 0x7dcb2ae00c15a0ad, 0x5e6d2ae00c1d10e7,
0x211a853c8fa55a0e8, 0x52957b3824710a7, 0x1000072a8525f380210e7, 0x422e85dd50d2000ed, 0x19776abda8c0aae17a0ef, 0x2ba554abba490c7570f8, 0x1000075d31aa955ecba092d55a100, 0x642957b3815440f8,
0x1000075d79b4abd8f0e155a100, 0x11bc86ae00c15a107, 0x52957b3815440f8, 0x1786a114243a100, 0x40000952ca8003a10c, 0x52957b38244023, 0x10843bb380370a7, 0x2957b38244012,
0x3b600307e, 0x2aaa170d74550d9af5a0a7, 0x210b500c210e8, 0x2aab2b63bd8216f5a10e, 0x1555559776a8152b9af5a0a7, 0x2b33e3bd9ec2d42a0a7, 0x211a84ba0f8757112, 0x2a1f1dee7ec2d42a0a7,
0x80000d4ad242535c4a118, 0x21f1dee7ec2d42a0a7, 0x43e3bd9ec12d42a119, 0x32ee0bd9c3dd42a11a, 0x43e3bd9ec2d42a0a7, 0x902a, 0x22007, 0x10005,
0x43e3bd9ec3c40a7, 0x8e5e746e0037119, 0x3e3bd9ec3c40a7, 0x291400011a, 0xa941d81ad711b, 0x42a16ce8a12ad711c, 0x26bd9ec34c411d, 0x10b0107111f,
0xca8450d3417121, 0x26bd9ec3c411d, 0x665429d1fc1417124, 0xbd9ec3c40a7, 0x2ef7b550017124, 0xcaefd46f33f41125, 0x1d791decf1af7107, 0x17b38244012,
0x14faf6555e522c170ef, 0x6674d23241711a, 0xbcaf667d22c170ef, 0xbcad6667c7341711a, 0xe815b041657125, 0x149e51c7126, 0x1795acc9c7341711a, 0x1797cc9c7341711a,
0x1971e554e9f3417127, 0x1971e64e9f3417127, 0x171e64e9f3417127, 0xd86dce103a05128, 0x2e3cc9c7341711a, 0x74284ebd0d7127, 0x32384ebd3417128, 0x3323687f341712a,
0x1991e5e9f34170af, 0x80055e546b2bab555dd0bca9455512a, 0x46aac94bba00512d, 0x101aaad99592e546814131, 0x8e471c800e686132, 0x40626d4f65cdcee4b95770b9baf8414135, 0x40626de567cef56aab210bca96c412a, 0x203136eef3e77bab7a90bca6c412a,
0x10deea9c7255c4135, 0x21bdb7f00413a, 0x2355dc995d00d7115, 0x81e26d4f65e4ed556556a50fca98cc4131, 0x21bd09c732d4c413c, 0x464e854f822ddc1145, 0x16c95230c85cafaf7147, 0x21bd09c732dc413c,
0x49000e7403d9d901145, 0x200172b2195c7d9555901145, 0x4e001ce81e5901147, 0x1f7955079f6eaa7bf2765aacaaaaa8e6f7452148, 0x400cfbb77359f3b2cdecaacfaac9f440e4, 0x21bd09c735c40e4, 0x23ea9c735c401f, 0x4709c735c4034]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkPacket oracle packet59 state59.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state60 : {s : Snap // s = advance oracle packet59 state59.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet60 : List Nat := [
0xfb9c53c70af, 0x11273cb211a, 0x1b06a141741128, 0x17aacaa8a73ddc1135, 0x17aacaa8a73dc4135, 0x43509fc15c40af, 0x6654c15a8d7128, 0x15f0d655654fa2c17135,
0xf86b2ab2a7d17a5713c, 0x4351aa15417145, 0xd80312ba57148, 0x5eb950cf80ddc113c, 0xbc350cf80ddc10ef, 0x4350cf80ddc113c, 0x83e107d3c17149, 0x155243ba7e9fa5714b,
0x5d494caab8755cf6e5f65714d, 0x86a1380ddc114b, 0x43509d22dc4149, 0x86a1380dc40af, 0x45f0cac8a1b3c714d, 0x17caca821b3c714d, 0x43f1bca845b7847150, 0xdd81e116c7153,
0x2a48de575415b6a44154, 0x21f8de57545b3dc4150, 0xf8de57545b3dc4150, 0x4709d625c4150, 0x94c13c8d7153, 0x8e1380dc4034, 0x8e5e756665dcd4eef04d4213a, 0x805ec8659144154,
0x8e5cbb2b326b352cbbc4154, 0x5a029646282a9c29501159, 0x81754b21314154e14abc2159, 0x56f3ab3253592ffb64415b, 0x7470e9aaa404413a, 0x470e9aaa404413a, 0x470e9ca4044154, 0x22877159,
0x81e78554d73a3aaaaceafacae45215b, 0xaeec0d2b54ef950f217c1160, 0x21b2824b3b21b3c05a82161, 0x2b2841b3b25532feaca875558e65c111e, 0x21b00baaa52a9e9c32a00e4415d, 0x10d800aadd954ddfe432a00e4415d, 0xa80007aa8ea1550115e, 0x5c203edab8ae50003160,
0x109c01baabbd4ddfd32a00e44160, 0x43607aeed6e6b23ad654365c1160, 0x116c0b3b54e3a9f4b217c10fb, 0x40039d1d6aaa91acae5c10fb, 0x1d1e46b291acae5c10fb, 0x11835654f85c3a3d00211e, 0x15c9800ea77ca9d566d0654215b, 0x7564216b500005160,
0xbacac82d652be9c32a00e542160, 0x15ce82cf2becf8654ead54bae54215b, 0x29481fc56c9403c2160, 0xa821ffa6af6b405a82165, 0x2aef3a1eb16dca507f2cd9420ea, 0x200d2b95e75654eaad1acae5420ea, 0x4000b95e75654eaad1acae5420ea, 0xcebe54eaad1acae5420ea,
0x2387e523590c40ea, 0x46387e5272c40fb, 0x8a387e527908c4147, 0x451c3f293ca6c412a, 0x8a387e52790c4100, 0x45a5a0030b764412a, 0x2387e52790c40ea, 0x203555b32a0f64284100,
0x10068a02bbe4e85131, 0x2387e5272c40ea, 0x11eaad99507b2a591440fb, 0xbc3780065344131, 0x406aab66541e802131, 0x20200026452147, 0x200003a9c29508115b, 0x6430179629aaaad2da6c4160,
0x22433a02aabb2a516440fb, 0x33a3c8d64aa516440fb, 0x470fca40440ea, 0x8e13a40440cc, 0x8cf9550268570fb, 0xa6de190834513e, 0x431e642eb152d70e1, 0x104aaab33f21b1ad7154,
0x27d74aaae9c7ac4147, 0x13f97dcaac9c668c370e2, 0x215526664ea7d2c370fb, 0x4374aaae9c7ac4147, 0x437aaae9c7ac4147, 0x7d57aaaab2fe1ae77154, 0x542afb955502e542160, 0x29b7cae9c7ac40e2,
0x437cae9c7ac40e2, 0x7fe40ed7165, 0x10c709c7ac40e2, 0x94f5f2aaabb7610d6e77166, 0x2182e138244154, 0x9f470fc82542160, 0x10c70fc82542160, 0x148657166,
0x12fbe664ebd2c37167, 0x10c70fc8244160, 0x218e1382440e2, 0x451d55ebb4acc4136, 0xafac80e2849513e, 0x8e138244034, 0x25d48b0bc150e2, 0xa95201f12089d7a9dc84d7136,
0xba9740bb0c656cae9c66f2675081167, 0x4d597b3c37a57b1aa84dcc4167, 0x2af37e084e57f1a84dcc4101, 0x8000a9a07527e44167, 0xa80000fb6a4e8116b, 0x13000d8f214c85d79572ce4416b, 0x540000bd7551576c5216c, 0x1b0d5c76b7e17edada8d574dcc4167,
0x20000213ac29508116b, 0x2a0b5640e48416d, 0x17feb94a0738d5516f, 0x1579bfb1a8546bf384dcc4101, 0x3af2b217c1c326f5017, 0x5725ff83c5167, 0xad55431f83c15174, 0x41002c3175,
0x75e5642f8386415167, 0x2280e95167, 0x1000007aa9416381174, 0x6d55a0231e6460174, 0xa40f14695177, 0x252b5e9b1b92aa95179, 0x1b75687b19eaa95179, 0x7c10119f2375174,
0x4f0119f2375177, 0x11b93295180, 0x4329a032375177, 0x129a032375174, 0x9c03d976c0adbe54fa63903179, 0x428ec572cddadc9e66ced54d73b26b711c, 0x128075707d255577caaebaaa98e674e440aa, 0x8075706d5255577caaebaaa98e674e440aa,
0x200faa0daae82172a04e44179, 0x403d836abb255577caacabaaa98e674e440aa, 0x25034b23a403b6a4e810aa, 0x403dbf554a5513b6aa61e841179, 0x1079d9bb5577aeebaabc8e764dc1032, 0x40801b9d9bf577aeedafaf6641032, 0x40000bd755274e45211c, 0x4302d82f15df2b2aafa590311c,
0x40801b28c6176d7d7b3295032, 0x810036518c2edafaf6415032, 0x4058765545a834416c, 0x2518c2edafaf6415032, 0xbbe941edaaa55fe4150aa, 0x217d28f92a7e4150bc, 0x1f7d286fa7e415179, 0xbe947ffa7e4150aa,
0x99e133de75aaa13b2183179, 0x8cf53977799535f57a856de536b2eb50aa, 0x467a85665543c835420aa, 0x8010accaa8790280180, 0x9e33d4e5d4de65e7d72f793dc2179, 0x16ac9cec82acaaabcbcdc94e4400a, 0x13066ab665a4fb6129c3700a, 0x1066ab665a4faae129c370f6,
0x2f04d82f15deaab2aafa555281144, 0x1066ab665a4fb617143700a, 0x1066ab665a4fab71437094, 0x21552521940800bc, 0x36e2d64b7e2470f6, 0x42e2d554b6b341712e, 0x32e39564f7ba05144, 0x2e2d64bbba05144,
0x85c5aaa9450d7144, 0x85c5ac9450d7144, 0x85c5e9450d714f, 0x4135185740555162, 0x3a67494eca2f8f7181, 0x74ce929d9450d7181, 0x20000613826350a825382182, 0x99cfb28017162,
0x1505b28017181, 0x800004dca9506541a57182, 0x105b28017162, 0x101553b85677556545f482182, 0x20aa6576a55654a1f482182, 0x10003c24ca1a5565450d93182, 0x4cad733cca8017182, 0x9d56a90a9203183,
0x2a77aa42a9d5b902184, 0x4caf54cca8017184, 0x3be1ae850aba57185, 0x148929822c17189, 0x99434cca8017182, 0x9434bf8017184, 0x13286928017182, 0x405d9fa5718a,
0x3e24e6ad6ba5718b, 0x4ba7495209718c, 0x943495209718c, 0x1286928017184, 0x892a84c1b03a57169, 0x42aca34ba57190, 0x863594203a57193, 0x85594203a57193,
0x8559403a57190, 0x855941a57193, 0x84add02559901c2194, 0x564a5dd0a3491197, 0x6c0e812acc86d1542194, 0x10ab28017193, 0xaa8eb017194, 0x25194d1199,
0x4e52f094e0bd119a, 0x4e52794e0bd119a, 0x26f6f605b4b74119b, 0x1073dbb3aeaa94eead010e5, 0x413c2a75f09719e, 0x17397b7cd943f411a0, 0xcfdbe64e5583a571a0, 0x80003893c2e307f411a3]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked60 : checkPacket oracle packet60 state60.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state61 : {s : Snap // s = advance oracle packet60 state60.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet61 : List Nat := [
0x1000003e785c590811a5, 0x800004594a75f0971a0, 0x4f4f294e0b70e5, 0x9e9e5280170e5, 0x13db0ce6ad6ba5719a, 0x3a549cab354771a0, 0x74a9395604771a0, 0x557ed33ab332a5559f4821a3,
0x13d032801719a, 0x9879520971a0, 0x130f28017182, 0x2ea685e517a5719b, 0x276a694addf0619e, 0x10f280171a0, 0x40000580accc8a071a3, 0xd80ecc81471a8,
0x46ee1a85ab1c931a9, 0x45985ca19fa571ab, 0x1534b8ef742a55d531c171ac, 0x2ef6985ca913a571ac, 0x2f6985ca913a571ab, 0x45985ca913a571ab, 0x200002d4278f342571ac, 0x2b07d5ca913a571ae,
0x2b055de67520dc71af, 0x5608dca913a571ae, 0x458dca913a571ab, 0x1950179c1821ae, 0xa7523024171af, 0x2b792eca9452425714c, 0x86aadf97652f53c17184, 0x521a4a913a5718c,
0x5421fbc0f71af, 0x262f564a913a571b1, 0x2358d65554a1b5e571b2, 0xacacb7540bbac7a571b4, 0x22f564a90aba5716d, 0x45864a90aba5716d, 0x45864a913a5716d, 0x15d07280718c,
0x45a4a913a5716d, 0x4f74fd2954281181, 0x6c32c8031ab, 0x80000b994955664a13a571b1, 0x4056754955592c84031b4, 0x80ca913a5716d, 0xa8359a2741190, 0x3f25864baa154ec11b1,
0x10eb33b2113a571b1, 0x24865554b27e2471b4, 0x3b6a1974a91fc571b5, 0x21d64b2113a571b1, 0x17b5de79357411b4, 0x22e4b2113a571b1, 0x1bb0328420471b6, 0x40cb2113a571b1,
0x25fd9403a571b7, 0x94b0c9411bc171b8, 0x864be318f71b9, 0xfc9411a5551c3, 0x20654c8dfa571b8, 0x13ca54adfa571b9, 0x20654adfa571b8, 0x269ca913a5551b9,
0x2738d4a91c7a5714c, 0x268d4a91c7a5714c, 0x98b5340e4844184, 0x1951e9d5555421f082043aad6122, 0x269ca91c7a5709a, 0x269ca913a5709a, 0xad9fb2b1e85ba57122, 0x40ca913a5709a,
0x254d9fa57122, 0x3b254b5ba570f6, 0x764a913a570f6, 0x64a913a5714c, 0x4a913a5716d, 0x655a995686144183, 0x952241716d, 0x332a35aaac87066a755184,
0xc98006d7190, 0x15590bc8d5564db066a7551b1, 0x9fcdead5565a1b066a7551b2, 0x193ad55664a1b066a7551b1, 0x4094a9b0f71b1, 0x414a9b0f71b2, 0x4a9b0f7181, 0x8395209714f,
0x10cb55664b49e451b2, 0x4ee39520971b2, 0x43b2e702d71b5, 0x5a39520971b2, 0x229520971b7, 0x11601d141e441b8, 0x952097164, 0x8164b23e437183,
0xa4b174a2c17184, 0x1484a0ce80417193, 0xa46c9642417184, 0x21752d764a1aeedc4193, 0x2752d764a0f6eb70ad, 0x41432ff23cb7144, 0x415764b23cb70ad, 0x9af2c857144,
0x8164b23cb70ad, 0x8c7ae92dd8316e, 0x84c66c9d941183, 0x102c964241712e, 0x102c9640970ad, 0x8166743709712e, 0x816674909712e, 0x23d54a29a6f716e,
0x102c9490497184, 0x102c9474837193, 0x102c9470b7193, 0x2059280170ad, 0x1b2801712e, 0x4a9280417162, 0x4152942a31c5716e, 0x2928041716e,
0x1280417184, 0x128017193, 0x13c8e3002d71a5, 0x20a3900c371b2, 0xb45cc941c371b5, 0x103cc941c371b5, 0x178550802d71b8, 0x524aa84c1b282dd11b9,
0x151819550802d71c3, 0x2aeb6acacc802e7713a, 0x5465acacc82c371b9, 0x3294acaac842e12771c4, 0x2b259d50b42e086dd11c6, 0x81e6417a771b9, 0x103cc82c371b5, 0x108750a807e571b8,
0xba84ac807e571b8, 0x43b2955d2d57434521c4, 0x8761d04aa19280e4521c6, 0x4bd92aaacaa867e43ce441c4, 0x205ec943d0021c6, 0x20750a84b2a8021c7, 0x22806542b325e82441c8, 0x82592a9226451c9,
0x6543642ab32a3a8292441d0, 0x86caeaacca86bb21dd0a441c8, 0x439b956655565564d764265c11d0, 0xd984e0ac8072e571d0, 0xd9843ac8072e571d0, 0xd9843ac807e571d3, 0x40001a2b874b1c72b71d7, 0xd84ac8072e57017,
0xd84ac807e57017, 0xdcacfbea843532aa571b8, 0x101ac807e57017, 0xcf8d5002dd11b8, 0x373b250aaac81e7551c4, 0x11e855900c37146, 0x17855900c37146, 0x112b7ee5955d9799ddbb18c5b11d0,
0x54b7d5001c21d3, 0x2b3df557400e9541a7, 0x225774bd957ed9fa7361a7, 0xa806b01551d0, 0x9e192406a680e8021d7, 0x9a05180154e14abc21d9, 0x40074b0b09d4e14ad9421d9, 0x13c0410a6d6fcae14beac9f6555d67421da,
0x13c0406b61baac97d5776ed5d56fc51d7, 0x225774bdd74ed9fa7703d, 0xc8126e149fc95523aacccad957cb5517d, 0xf8010a562802421a7, 0x14a41c23051d7, 0x2b034df5b6eaeef6dd1ac8655ebeab2a77103, 0xac0d37dffb75777b6e8d675655ebf32a77103, 0x1594212528009908115d,
0x2b1424c65902e564be15508115d, 0x2b03dabf6eaeef6dd1aceaca87f32a77103, 0x9d406acc9ce500031da, 0x42eaa058e676c2e5080031da, 0x804b476eaee6b6dd1aceaca87f32a77103, 0x800b9f1ead5b0c89551d0, 0x4003d840d6437e437103, 0x7ec09759527a1799d1e9dc70111e,
0xfd81eb2dbabbbdb747a9502ab2a7711e, 0xd840d6437e437103, 0x250f1f4d9111e, 0x5290b0f84d71d0, 0x20f2a007aca8061da, 0x4301121d0c87bdec846b71db, 0x21035900c3703d, 0x4366c3fa9728766d326bd10f1,
0x3bbb2a01371742aa1508fbaba9244100, 0x259dcd97bae50e8d272a770f1, 0x21d6429d5906d242103, 0x80d64b132b70f1, 0xebbadad654f69277103, 0x552a592a871a64511e, 0x47e070e401aca8060f5, 0xf82ac962437129,
0x2143740f8207d56c9c213b, 0x101ac9624370f1, 0x80e684da108002129, 0x4b3b3096971eee4327a77129, 0x6c6784ebb90ccf1101, 0x2035900c37017, 0x207900c37017, 0xa8e64b7b003d1031,
0x1735416b600eaaaa7931aaad4203d, 0x2a68f7521d7999f93186a770a6, 0x96076b4030e8020f1, 0x106093535640d5795350ad6101, 0x13640eb6b004aad6db1129, 0x9aaa0175b693203a9d6ca7713b, 0x102e055b3c105952a9d56a736129, 0x2b0001d4304b6d613b,
0x8f44c81e77031, 0xbc4c81e770a6, 0xacd9614a694b0940a84101, 0x5745ec81e770e5, 0xae83c81e770e5, 0x2b36bcf95e5423559995b28ca755101, 0x8010a562815597accaabc2129, 0x1016e002542146]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked61 : checkPacket oracle packet61 state61.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state62 : {s : Snap // s = advance oracle packet61 state61.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet62 : List Nat := [
0x11e856a7757401aaa8ea15501152, 0xbc287b95530edcee6cd5992daccaad942129, 0x2e7f6b41c284152, 0x1581a59d950726ec806157, 0x87e0a7fb00157, 0x80c3dcc9b5edcd5ee4d595550fcccab942129, 0x10823cac0a77101, 0x10823c81e77101,
0x1006b64085e5901103, 0x1553d0bcb65c1ea6bd10ca, 0xec876041d1103, 0x1083c81e770ca, 0xca8085950d70e5, 0x3277b003d110b, 0x10665b322d85eadd1129, 0xca665b322adf677129,
0x19b0ce5e9481113a, 0x1065b3259daea77146, 0x20ce86645931826bd1152, 0x1062cc8a0677129, 0x1062cc80e77129, 0x103cc80e77129, 0x2b76090f84d713a, 0x804df5b5572ad66f755cd5d74fe75d42146,
0x8700f9ab21089d7a9dc84e77136, 0x1023c9602a77146, 0x807cd590844ebd4ee664e77152, 0x1023c960a770e9, 0x3e6ac8422655646a773333e770f5, 0x10164a8e415000013a, 0x4900f9ab21089d7a9dc84e77136, 0x7cb3d09540caac8d4ee433e770f5,
0x2017cb3d0954b7995a98c33e7703d, 0x7dfea92859991bcd8656c20f5, 0x2e0403eff5908541e1485136, 0x1021272cd65d5fcd40eacab9bbadcc86c40f0, 0x12cd65d5fcd40acaaaab9bbadcc86c40f0, 0xd80035021fa485146, 0xe80000f2fa4c81156, 0x4b31d94f72ebb52b67703d,
0x5fea92859991bcd8656c20f0, 0x2581255f9085742c90810f5, 0x9663b29ee51b52b67703d, 0x10f9a420f0, 0x1023c81e7703d, 0x83203ebc70e9, 0x1064075a8910f0, 0x10068227746990810f5,
0x10037fac8422655646f36bb3ed40f4, 0x1f7fac842265565f432ab33ed4101, 0x7c001064161485136, 0x4006ac921fa48513a, 0x40010864161485136, 0x10037e9e84325beefab8d7656c20f4, 0x260297a7677efeecdb8d36d6101, 0x1959b7994ecb821066b36146,
0x81e4d34e770f4, 0x4dd7bbd35e6543b736f3e77101, 0x103c824e770f0, 0x103c81e7703d, 0x83aec817907d10af, 0x3a3ceaec8170abd10af, 0x4000059dbbaa8477fb2a1ad60f0, 0x12b940779010f1,
0x1b35ecb656a37b0570f0, 0x3663cccec8170f70f0, 0x6cc790ec8170f70af, 0x891c0b9fa570ef, 0x6c94ec8170f70af, 0xaa99de46ae1ac40f0, 0x9c2a592e67d3a570f1, 0x4e1554f8ee65b7a570f1,
0x139542adb99fa570f4, 0x1166554aa5c9eee570f0, 0x1071ab2bb6d90ad60f1, 0x6d4590acca830f7066, 0x6d4590eca830f7066, 0x138177755742d30f0, 0x6f4975d0bbb9aece760fa, 0x41fcf3abaae16c9eee570f0,
0x6d4590ec870f7066, 0x6d454ec870f70f0, 0x11e46e5185470f1, 0x6cc708f27f91a847100, 0x364a764cbb0f7101, 0xde92eba17357314e570fa, 0x6c94ec9850f70fa, 0x55c085e09fa57101,
0x17b3954a2bac8b7a570f4, 0x6c674ec870f7066, 0x6c94ec870f70af, 0x134a394170f0, 0xd94a2c870f70eb, 0xa8363498f08410ef, 0x233d66520aaac96ad000f4, 0xd922c870f70af,
0x6c26729fcbc0770eb, 0xd84ce50cbc0770eb, 0x405864abb695c40ef, 0x1794d29628108060f4, 0x2301099509d4abbbcf860fa, 0x6c672aecbc077066, 0x134a2c170e4, 0x4a2824ecc8b5020f4,
0xd8ce50cbc077066, 0x4fafd548522410eb, 0x546fdd59990ee9dae570f4, 0xd8ce53f900570eb, 0x1b19ca19005701f, 0x411c9ecaa241066, 0x237d8e42f7ba241039, 0x1b19c590057039,
0xd9471aa890d70d9, 0x100003d4a05566523712570eb, 0x1b246390057066, 0x17ff6b84599512570d9, 0xd922c83b20170d9, 0x1753a86aef23fbf0bec101f, 0x1b245904a01701f, 0x1b24590405701f,
0x1b245906037029, 0x1b2977a7f99548570a3, 0xd922c9a0970a3, 0x1b2459005701f, 0x2af0eca79571f41029, 0x1062c890d7039, 0x20c59005701f, 0xbc4c870f7066,
0xbc4c9b2017020, 0x42d283f71c7030, 0x178990057020, 0x2772af5e19ba57030, 0x103c890d7030, 0x210790057039, 0x1000034082e1804066, 0xac6c960b36066,
0x103c960b36066, 0x103c960b7066, 0x400f0373aa352cd7dba5550a3, 0x801ea68c279d75d7db0810a6, 0x400cb3536cabae9399fa5550a3, 0x259a9b7b2174fc99eee5550a3, 0x2079005550a3, 0x1d08173f410a6,
0x844eeabac99d54ed60af, 0xafc9943591efdacaee760af, 0x2079005701f, 0x27b8c377185745709a, 0x1b52fc3f3a3eeabb8c2baead60a3, 0x20e9e15d2fae810af, 0x407ea42b7248108060c5, 0x32e90c9fa5709a,
0x32e949fa5709a, 0x65c09fa5709a, 0x8410410ca941953834520a3, 0x65c3f16570a3, 0xcb8116570a6, 0x17b7083c10af, 0x4a99d92a9ca861acaa955dff4e56440c5, 0x100001aa9c2a1551800d9,
0x65c11be570c5, 0x65c1be5700a, 0x403ca0aa1a9554b6d60c5, 0x40006afe84bed60e2, 0x400856655541ca85a020eb, 0x1b08f2afaceaa856dc10c5, 0x10bfc932fabaeba61c1032, 0x10bbccb765f477855c10c5,
0x649999265e7640b3659070e2, 0xcb86a0a57032, 0xcb861257032, 0x2275543519ba570a3, 0xcb81657032, 0x360eed9176770a3, 0x84cb83c170c5, 0x363e5db60970e2,
0x5de4d51a116770ed, 0xe8552a8b206770f0, 0x84cb8e0970e2, 0x746cb80f701c, 0x6c1ddb20a770a3, 0xce8e1381c50f0, 0xd847120372943d0020f1, 0x361c2482cbb8542a1ace8040f1,
0x20e069ba9b854ab2b36b273f2ada840f1, 0x41c7d50f2ee128e1dd495556440f4, 0x41c1a87555370a85435d95955295556440f4, 0x1b0254d6c10abb857dd6755f5a94a820f5, 0x5a54cb80f70f1, 0x84098dd9901555955735b550abd9800c2, 0x814cb80f70c2, 0x84cb80f7017,
0x13d6c6535d20b2a77019, 0x455cbbc017019, 0x23e5dfe03701c, 0x47cbbc017019, 0x47cb9e01701c, 0x47cb80f7019, 0x42aa4cae871a7701c, 0x132cfd321555082573c91031,
0x4fd4b67502fe01d104e, 0x9673e4aa9412b93a77031, 0xcb80f7017, 0x32365e70ad7019, 0x646cbce017019, 0x11b2ad3a9af701c, 0xaa92155d9d70b9fac5092031, 0x191ef642a9e82f701b,
0x191ef642a99af701b, 0x2f3eeaac6a105031, 0x11a197f4a419d550864704e, 0x210b50c1094, 0x191ef642a9ef701b, 0x23655a702f701c, 0x6473c8506f701b, 0x3236540a9ef7031,
0x8a1d09424704e, 0x42aab0ecaf571f410a3, 0x323642a9ef7031, 0x646c8506f701b, 0x42a696dcd02ad701c, 0x32364c9b508d7066, 0x5ce95f98615082d709a, 0x646c983508d7066]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked62 : checkPacket oracle packet62 state62.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state63 : {s : Snap // s = advance oracle packet62 state62.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet63 : List Nat := [
0x8554d7ba0405709a, 0x6e4c5c986150d701c, 0x32364c39950d701c, 0x159f420a855d7e4fc50a3, 0x646c986150d701c, 0x646c98350d701c, 0xc8d930601701c, 0xc8d90a017019,
0x40000b1cb2aa4948101b, 0x646ca80ad701c, 0x400018d5d550aabab6b73b74101b, 0xc8d95001701b, 0x10aa927e940001c, 0xc8d902057030, 0xc8d9005701c, 0x49d9904057030,
0x80000d1e554801031, 0x859904057030, 0x85995001701b, 0x85990057030, 0x8d90057065, 0x963b90057066, 0x8db90057066, 0x26b96c84c487a570a3,
0x118595004170a3, 0x11859500170a3, 0x83ca83c370aa, 0x83ca80ad70ad, 0x10795001701b, 0x10790141707f, 0x5fc2c910a3, 0x83c890e770aa,
0x83c890d700a, 0x1079005700a, 0x6654c5a85a3654301b, 0x4166439be5701b, 0x200000a27ce3f1c947039, 0x41dccc8716570aa, 0x46ccc871657039, 0x200001c29564252ba570ad,
0x82cc87165701b, 0x105559002570a6, 0x128199002570ad, 0x10599002570ad, 0x199002570c5, 0x1079900570ca, 0x10ee850a0d10d6, 0x453790057019,
0x108e190050d9, 0xcc858b70df, 0x1990057019, 0xaaca98e40aa0a41930ca, 0x15900570ca, 0x104d90057012, 0x4d9005701f, 0x8000001c2716570e2,
0x190057017, 0x25d3422deac17022, 0x4ba68453ac17022, 0x20080acd1065, 0x4ba685ac17022, 0x37766ea154843bc7065, 0x4ba680ba5932065, 0x4ba680ba593065,
0x974d014193065, 0x11a5d37c16e7700f, 0x4ba6807a7700f, 0xf807e570ec, 0x974d005930ed, 0x8fcd00570f0, 0x104d00c3700f, 0xcbcc3838f74020,
0x6dd43b181874075, 0x104d005700f, 0xdd8900257020, 0xdd890057020, 0x8774281e77022, 0x1194481e7703d, 0x94481e7703d, 0x12987005701d,
0x12890a01703f, 0x12890057020, 0x10d005700f, 0xb8b0057020, 0x8b00257022, 0x8b00536028, 0x45960b703d, 0x8b0057065,
0x9c9083293c2075, 0x10f9c295d509709a, 0x5b2f3843a8e5709e, 0xbce16ef8f7075, 0x42b68f703d, 0x2f38438f703d, 0x4e4adcfc3c2019, 0x5e70805703d,
0x850805701f, 0xf807703d, 0x10057019, 0x13cd0804101f, 0xb8cd00f7033, 0x477580257013, 0x2a374aaca9754a341002, 0x964e2bb806023,
0x400006a1376acafbea8041002, 0xa84c75b840257002, 0x5656df2b2a0814101d, 0xa83791b840257023, 0x546bd5b84025701d, 0x80005b95f2bbefaab2f41023, 0x4aabd5b840257023, 0x46bd5b84025701d,
0xb8c35919c0257023, 0x3aaa06557dc216ef201c, 0x8c75b840257002, 0x25070804101c, 0x8e084025701c, 0x12400007908008101d, 0x8dc332080257023, 0x3a135526af5b790103d,
0x55de554108dfc204736075, 0x5c267995b80257075, 0x5c67995b80257030, 0x467995b80257023, 0x2ba4cac9526158741030, 0x3a37cadc71657030, 0x13e8aaf041033, 0x46f95b80257023,
0x200002d463aaaec802f2030, 0x1571b7d57f4165700a, 0x8c75b8025700a, 0x40000a5065004106f, 0x8e080257013, 0xabb9fa6641f2d2ba5701c, 0x565499518fc0d5dc103d, 0x84299907c0c253601c,
0x8499907c0c253601c, 0xbcee40603703d, 0x10000347eb9907c0c257075, 0x171ccfe927484107f, 0x642a150a98c2b377a5535f90841086, 0x499907c0c253601c, 0x7f6460b35f05075, 0x230b86e41f2e4ba5707f,
0x554a697cb2052086, 0x4613dc83e5c8253607f, 0x8dc01c1709a, 0x463dc83e5c82536028, 0x1786501c5607f, 0x1717f4172ad309e, 0x208208020a5, 0x2a10e85b8ba570a6,
0x80ecabbd6565b064ba570aa, 0x574c721d12351f410ab, 0xeacbbd641f2e4ba57020, 0x1f4dc83e5c82536020, 0x81907c0c253601c, 0x8427b27c182555020, 0x423da8be0d6e555020, 0x13380241023,
0x23da8be0d6e555020, 0x108e95028, 0x6d7c2fc185702f, 0x13e80b8295065, 0x3a52cae814b6b55012, 0x81907c0c25701c, 0x40c83e7a825707f, 0x815507c182570a6,
0x81907c1825707f, 0x81907c065701c, 0x4abb5503865707f, 0x4483e738e570a6, 0x2b367cb9e38f410aa, 0x2d683e68e570aa, 0x4483e68e570a6, 0x2a6eb3a2aa84152ac8a53601b,
0xa9be9ab8ab2632cd9d3a760aa, 0x5ec483e51e5701b, 0xa4012570aa, 0x4483e51e5701b, 0x8907c065701b, 0x89550c8025701c, 0x895548025701c, 0x74339bc71657039,
0x400002e89948025700a, 0x400001da80d0ed6039, 0x7c49bc58e555018, 0x80000089948025700a, 0x87b52ffab64250ee53601a, 0x899480257006, 0x893780257002, 0x7cd0b4251a5700a,
0x112080257006, 0x203230041018, 0x1d0451a57018, 0x3a08025701a, 0x8bd286f04101c, 0x107c0657013, 0x208025701b, 0x2242308084101c,
0x80840425701c, 0x217840425702b, 0x27840425702b, 0x840425701e, 0xc81b026477039, 0x404b21bc6254657002, 0x10254840257002, 0x1026840257002,
0x8165aef6fea4657004, 0x1b06840257004, 0x106840257002, 0x840257009, 0x5490a4d55a5c700a, 0x171c3c657017, 0x1343c657017, 0x43c657006,
0x4eb3c52925701a, 0x2e114edee5d8425701c, 0x4eb3c51a5701a, 0x15b08e12872c101c, 0x813c51965701c, 0x813c51a5701a, 0x200003c5ad2a3c25701c, 0x10022ac25701e]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked63 : checkPacket oracle packet63 state63.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state64 : {s : Snap // s = advance oracle packet63 state63.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet64 : List Nat := [
0x41caec61e5701c, 0x83c51a5701a, 0x9ad92925701c, 0x17500e5900701e, 0x20003c0840800101f, 0x13452925701c, 0x13451a57012, 0x4505a57017,
0x2a05d6ac803018, 0x1952dd6554bab6a45201c, 0x451a5701a, 0x129aa190041020, 0xab6449257027, 0x86a4ddaadfa4257022, 0x32a5bacaa97423a45201c, 0x4b7240de5701c,
0x17240de5701c, 0x2e48025701c, 0x15160e80257012, 0x10351415a57017, 0x202a280257022, 0x11ea280257004, 0x2ae03a2803012, 0x2a280257004,
0x206480257002, 0x116480257012, 0x2480257002, 0x80257002, 0x8057002, 0x1021e77004, 0x9a71a77006, 0x8b71677009,
0x101e77004, 0x11e77006, 0x277004, 0x1072e017006, 0x116e017006, 0x20014b7009, 0x176857010, 0x2e017006,
0x2787700f, 0x15877010, 0x9ba017011, 0x2738b7012, 0x138b7006, 0x4a01700f, 0x2017006, 0x10f700d,
0x17002, 0x42004, 0x44006, 0x4000000005009, 0x4268f518100d, 0x101518100f, 0x40b518100d, 0x92f51c13381010,
0x54d5382779c5011, 0xb8c029481012, 0xe83d401013, 0x47272c3381013, 0x46f2c3381010, 0x6df210645013, 0x41726ff72b381017, 0x2d06dd32b381017,
0x6c6132b381017, 0x1000026c1f842d381018, 0x577c970f84601019, 0x21b061fb7f508d301a, 0x7dd252e8301b, 0xd8c243381017, 0x41dd5dfcd381018, 0x2aeff65f7081018,
0x2a01b500201a, 0x8c24338100f, 0x8c0b381010, 0x41c5381017, 0xac705381018, 0x7ca0bc369ab89501c, 0x4705381018, 0x21026ca0301c,
0x100cf6f5708101c, 0x40b38101c, 0x8490419081021, 0x1f5249017181022, 0x22c90417181022, 0x849041481021, 0x124212f581022, 0x1f38f3802024,
0x84904481027, 0x6d4212f581028, 0x22800f502b, 0x4212f581022, 0x43d74c373c98b502d, 0x3e901502e, 0xada84724218102f, 0xb6d4212249500b,
0x80ae986e79303102d, 0x16da842448100b, 0x16f842448100b, 0x25842448100b, 0x151eac02948101d, 0x842448100b, 0x214941c581101d, 0xc840948100d,
0x54a500011022, 0x257f080081017, 0x23b84099081017, 0x1155c3e43503028, 0xb840948100d, 0x15080081017, 0x4d08008101d, 0x8400547028,
0x108008100d, 0x23c00641502d, 0x203ae4502d, 0x9c0758102f, 0x407581017, 0x4000246caa9a06e67049502e, 0x1014b253448101e, 0x152afd746aab49301f,
0x940054c601e, 0x940054701e, 0x2122554501f, 0x4005545010, 0x20e2d4701f, 0x1055559b3f4c335ab4702d, 0x40054700f, 0x12a81263c501e,
0x104904c38101e, 0x10c9048101f, 0x21490448101e, 0x470c481012, 0x42448100b, 0x490481018, 0x168008101e, 0x8008100b,
0x4a7187ec55264500d, 0x20269c2b08101c, 0x325afbece2e4501c, 0x64ff1e0ae4501f, 0xa49481027, 0x64b5f24e2e4501c, 0x1951c60264501c, 0x1951c02e4501c,
0x32a102014701f, 0x554e1eaaaa835c6020, 0x5471ecaaa825c6020, 0xa8fae63015c6020, 0xb492a8561dc602d, 0x1951f40781020, 0xa84a193f0904702d, 0xe8455319e1dc602e,
0x1d0018102e, 0x1509803d4701f, 0x12983601547020, 0x129960154700d, 0x947f0481018, 0xa40547020, 0x554924d7ad47028, 0x27485415955041481021,
0x10b577e00002d, 0x129803dc600d, 0x13803dc600d, 0xfa803dc6018, 0x5c143b3d4b200e, 0xa803a5c601f, 0xa803dc6018, 0x808254701f,
0xb4a6b80bc7021, 0x802adc6017, 0x5b32b64a4246021, 0x803dc600d, 0x2b508058100e, 0x173b8002014, 0x1508058100e, 0x13b8002017,
0x9cb3802018, 0x107048101c, 0x107808100e, 0x116e153c06017, 0x10078101c, 0x1750f6613c5011, 0x201a40e45017, 0x5362645011,
0xa40e45012, 0x42e427779481013, 0x921a742381013, 0x21a742381013, 0x21a74381013, 0x21a5e281017, 0xa4195ffea181011, 0x106f82080201d,
0x12c3482181011, 0x12c348181011, 0x8434818101d, 0x21a43e81021, 0x4348181011, 0x148181011, 0x102581012, 0x10581011,
0x808100e, 0x82c581013, 0x23c581017, 0xbc6038101d, 0xbc0481020, 0x41ca028101e, 0x202924681021, 0x1d281d2a02027,
0x105291a6381027, 0x1905291e381012, 0x2254a0281012, 0x259068100c, 0x4a028100c, 0x4048100c, 0x124781012, 0x20e081017,
0x101dc600d, 0x101d4700f, 0x21e0c281010, 0x204381019, 0x9e0381013, 0x2038100d, 0x20028100d, 0x8100b]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkPacket oracle packet64 state64.val = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private def state65 : {s : Snap // s = advance oracle packet64 state64.val} := by
  reduce
  exact ⟨_, rfl⟩

private def packet65 : List Nat := [
0x40000c, 0x2000600d, 0x20600e, 0x100300f, 0xa9fe810b046010, 0x32fa6ae8f06010, 0x1505f0cd01011, 0x2a0be0200012,
0x1192a10045013, 0x3a51fd4d2ce947017, 0x8c955d005010, 0x14a83c3306013, 0x1d25fe5a5529c106017, 0x125fe52a5529c106017, 0x965a15529c106017, 0x8b55d005017,
0xa541529ad306018, 0x849396f504019, 0x6c22ae9652f06019, 0x212765de432f06018, 0xda8e19d005010, 0x6c5cbb8f06018, 0x6dc0ee8d505019, 0xd8b977005010,
0x4000097d0006018, 0x1077903504019, 0x216bca0001a, 0xacbb85318dd01013, 0xd8b9d005010, 0x8b9d005013, 0x118eae003017, 0x21003d0201b,
0x5766543795160001c, 0x3b26ea5f79500501c, 0x3276f57d00501c, 0x8d7d00501c, 0x864bd005015, 0x1083d005010, 0x103d005015, 0x8cd59680101c,
0x119aa280101c, 0xaadd8f5480201d, 0x554b2595dd00701e, 0x119aa00301c, 0x11819007017, 0x2e302003019, 0x2302003017, 0x6fc7ac076012,
0x206003012, 0x1075b006015, 0x101d5b0046016, 0x101d5b006016, 0x23b006017, 0x10b4db00c5019, 0x15b006015, 0x1701e82a455010,
0x100006836b401c6016, 0x10f502c6010, 0x21ea003010, 0x150345014, 0x10ea0403016, 0x10ea003016, 0x2a00300a, 0x2010b06014,
0x10b06014, 0x3271a003015, 0x138a90784016, 0x251d2003019, 0x22d2003010, 0x56003015, 0x32a001016, 0x372003010,
0x32003010, 0x14807013, 0x2a001012, 0x200300a, 0x2002010, 0x1006012, 0x4002013, 0x15014,
0x805015, 0x2000000003016, 0x40204017, 0x10e1c15087019, 0x1d0b287019, 0x40000681ed90701a, 0xd8ee1d410701b, 0x3a160101b,
0x6da0edb38301c, 0xb8668520301d, 0x8e1d0f30601c, 0x8e1d0f0701c, 0x2380301e, 0x808301f, 0xa801017, 0x803017,
0x400601a, 0x1008b907011, 0x10f6010701b, 0x42d0130001b, 0x103f00011, 0x4e59acd90701c, 0x13585f0001b, 0x1685f0001b,
0x201f0001b, 0xebc00301c, 0x87f0001e, 0xd803c501f, 0xb44824b4584020, 0x10df0001f, 0x2157f4d9903020, 0x19700020,
0x80bf00021, 0x200004ea8089907022, 0x1005f00022, 0x6d4394e85a501023, 0x6dc05ad907024, 0x1f00011, 0x3e0010001c, 0x21b076830001e,
0x8c0101f, 0x42020f0001b, 0x170ccce80e280020, 0x169c15007900021, 0x21c200f00021, 0x4200f0001b, 0x200f0001b, 0x100011,
0x2160201b, 0x40000009, 0x21a01016, 0x11c24a01019, 0x112160101c, 0x1580b24501e, 0x1034e0100a, 0x200601003,
0x20002003, 0x20100a, 0x40001016, 0x85019, 0x8401c, 0x20401e, 0x200701b, 0x403001,
0x80201f, 0x2000017, 0x4004015, 0x106021, 0x102019, 0x800022, 0x100000000400f, 0x10005023,
0x80701d, 0x20004018, 0x800301c, 0x103014, 0x100000000200b, 0x1400b, 0x80000004, 0x10001005,
0x47006, 0x10004007, 0x20000005, 0x40005003, 0x8006003, 0x80002008, 0x400160000a, 0x2000200001,
0x2005002, 0x107003, 0x8000002, 0x400005005, 0x200000001, 0x400001002, 0x100005001, 0x400000002,
0x100004001, 0x0]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem donePacket : replay oracle (packet65.map decode) state65.val = true := by decide +kernel

private structure Good (s : Snap) : Prop where
  valid : ∀ a : Nat → Bool, (∀ c ∈ baseF ++ cube1, OMA.R45Rup.Sat a c) → Valid a s.store

private theorem transport (s : Snap) (p : {t : Snap // t = s}) (a : Nat → Bool)
    (h : Valid a s.store) : Valid a p.val.store :=
  p.property.symm ▸ h

private theorem nextGood (prev : Snap) (ws : List Nat)
    (p : {t : Snap // t = advance oracle ws prev}) (hprev : Good prev)
    (hcheck : checkPacket oracle ws prev = true) : Good p.val :=
  ⟨fun a h => transport (advance oracle ws prev) p a
    (packet_valid oracle a ws prev (hprev.valid a h) hcheck)⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem firstGood : Good state0.val :=
  ⟨fun a h => transport start state0 a
    (OMA.R45Chronology.load_valid oracle a (baseF ++ cube1) 0
      ⟨OMA.R45.BTree.mkD defaultClause 12, oracle.empty⟩ h (OMA.R45Chronology.all_default a 12))⟩

private theorem good1 : Good state1.val :=
  nextGood state0.val packet0 state1 firstGood checked0

private theorem good2 : Good state2.val :=
  nextGood state1.val packet1 state2 good1 checked1

private theorem good3 : Good state3.val :=
  nextGood state2.val packet2 state3 good2 checked2

private theorem good4 : Good state4.val :=
  nextGood state3.val packet3 state4 good3 checked3

private theorem good5 : Good state5.val :=
  nextGood state4.val packet4 state5 good4 checked4

private theorem good6 : Good state6.val :=
  nextGood state5.val packet5 state6 good5 checked5

private theorem good7 : Good state7.val :=
  nextGood state6.val packet6 state7 good6 checked6

private theorem good8 : Good state8.val :=
  nextGood state7.val packet7 state8 good7 checked7

private theorem good9 : Good state9.val :=
  nextGood state8.val packet8 state9 good8 checked8

private theorem good10 : Good state10.val :=
  nextGood state9.val packet9 state10 good9 checked9

private theorem good11 : Good state11.val :=
  nextGood state10.val packet10 state11 good10 checked10

private theorem good12 : Good state12.val :=
  nextGood state11.val packet11 state12 good11 checked11

private theorem good13 : Good state13.val :=
  nextGood state12.val packet12 state13 good12 checked12

private theorem good14 : Good state14.val :=
  nextGood state13.val packet13 state14 good13 checked13

private theorem good15 : Good state15.val :=
  nextGood state14.val packet14 state15 good14 checked14

private theorem good16 : Good state16.val :=
  nextGood state15.val packet15 state16 good15 checked15

private theorem good17 : Good state17.val :=
  nextGood state16.val packet16 state17 good16 checked16

private theorem good18 : Good state18.val :=
  nextGood state17.val packet17 state18 good17 checked17

private theorem good19 : Good state19.val :=
  nextGood state18.val packet18 state19 good18 checked18

private theorem good20 : Good state20.val :=
  nextGood state19.val packet19 state20 good19 checked19

private theorem good21 : Good state21.val :=
  nextGood state20.val packet20 state21 good20 checked20

private theorem good22 : Good state22.val :=
  nextGood state21.val packet21 state22 good21 checked21

private theorem good23 : Good state23.val :=
  nextGood state22.val packet22 state23 good22 checked22

private theorem good24 : Good state24.val :=
  nextGood state23.val packet23 state24 good23 checked23

private theorem good25 : Good state25.val :=
  nextGood state24.val packet24 state25 good24 checked24

private theorem good26 : Good state26.val :=
  nextGood state25.val packet25 state26 good25 checked25

private theorem good27 : Good state27.val :=
  nextGood state26.val packet26 state27 good26 checked26

private theorem good28 : Good state28.val :=
  nextGood state27.val packet27 state28 good27 checked27

private theorem good29 : Good state29.val :=
  nextGood state28.val packet28 state29 good28 checked28

private theorem good30 : Good state30.val :=
  nextGood state29.val packet29 state30 good29 checked29

private theorem good31 : Good state31.val :=
  nextGood state30.val packet30 state31 good30 checked30

private theorem good32 : Good state32.val :=
  nextGood state31.val packet31 state32 good31 checked31

private theorem good33 : Good state33.val :=
  nextGood state32.val packet32 state33 good32 checked32

private theorem good34 : Good state34.val :=
  nextGood state33.val packet33 state34 good33 checked33

private theorem good35 : Good state35.val :=
  nextGood state34.val packet34 state35 good34 checked34

private theorem good36 : Good state36.val :=
  nextGood state35.val packet35 state36 good35 checked35

private theorem good37 : Good state37.val :=
  nextGood state36.val packet36 state37 good36 checked36

private theorem good38 : Good state38.val :=
  nextGood state37.val packet37 state38 good37 checked37

private theorem good39 : Good state39.val :=
  nextGood state38.val packet38 state39 good38 checked38

private theorem good40 : Good state40.val :=
  nextGood state39.val packet39 state40 good39 checked39

private theorem good41 : Good state41.val :=
  nextGood state40.val packet40 state41 good40 checked40

private theorem good42 : Good state42.val :=
  nextGood state41.val packet41 state42 good41 checked41

private theorem good43 : Good state43.val :=
  nextGood state42.val packet42 state43 good42 checked42

private theorem good44 : Good state44.val :=
  nextGood state43.val packet43 state44 good43 checked43

private theorem good45 : Good state45.val :=
  nextGood state44.val packet44 state45 good44 checked44

private theorem good46 : Good state46.val :=
  nextGood state45.val packet45 state46 good45 checked45

private theorem good47 : Good state47.val :=
  nextGood state46.val packet46 state47 good46 checked46

private theorem good48 : Good state48.val :=
  nextGood state47.val packet47 state48 good47 checked47

private theorem good49 : Good state49.val :=
  nextGood state48.val packet48 state49 good48 checked48

private theorem good50 : Good state50.val :=
  nextGood state49.val packet49 state50 good49 checked49

private theorem good51 : Good state51.val :=
  nextGood state50.val packet50 state51 good50 checked50

private theorem good52 : Good state52.val :=
  nextGood state51.val packet51 state52 good51 checked51

private theorem good53 : Good state53.val :=
  nextGood state52.val packet52 state53 good52 checked52

private theorem good54 : Good state54.val :=
  nextGood state53.val packet53 state54 good53 checked53

private theorem good55 : Good state55.val :=
  nextGood state54.val packet54 state55 good54 checked54

private theorem good56 : Good state56.val :=
  nextGood state55.val packet55 state56 good55 checked55

private theorem good57 : Good state57.val :=
  nextGood state56.val packet56 state57 good56 checked56

private theorem good58 : Good state58.val :=
  nextGood state57.val packet57 state58 good57 checked57

private theorem good59 : Good state59.val :=
  nextGood state58.val packet58 state59 good58 checked58

private theorem good60 : Good state60.val :=
  nextGood state59.val packet59 state60 good59 checked59

private theorem good61 : Good state61.val :=
  nextGood state60.val packet60 state61 good60 checked60

private theorem good62 : Good state62.val :=
  nextGood state61.val packet61 state62 good61 checked61

private theorem good63 : Good state63.val :=
  nextGood state62.val packet62 state63 good62 checked62

private theorem good64 : Good state64.val :=
  nextGood state63.val packet63 state64 good63 checked63

private theorem good65 : Good state65.val :=
  nextGood state64.val packet64 state65 good64 checked64

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem cube_closed : H1 := by
  intro a hF hU
  apply finalPacket oracle a state65.val packet65
  · apply good65.valid a
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (hF c h).2
    · exact (hU c h).2
  · exact donePacket

end RamseyCubeCopy

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := RamseyCubeCopy.cube_closed
