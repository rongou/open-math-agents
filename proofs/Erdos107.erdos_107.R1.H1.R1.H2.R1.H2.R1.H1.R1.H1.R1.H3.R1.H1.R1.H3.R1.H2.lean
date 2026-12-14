import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/- The bit-mask propagation verifier is adapted from the merged anchored cup-cap
proof in Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1. The clauses and trace
below certify the present branch independently. Each unit is inferred from its mask. -/

namespace OMA.CupCapBranch

private abbrev Clause := Nat × Nat

private def Holds (val : Nat → Bool) (p : Clause) : Prop :=
  ∃ i, (p.1.testBit i = true ∧ val i = true) ∨ (p.2.testBit i = true ∧ val i = false)

private def Extends (val : Nat → Bool) (known : Clause) : Prop :=
  (∀ i, known.1.testBit i = true → val i = true) ∧
  (∀ i, known.2.testBit i = true → val i = false)

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)

private def remaining (p known : Clause) : Clause := (clearBits p.1 known.2, clearBits p.2 known.1)

private theorem remaining_sound {val : Nat → Bool} {p known : Clause}
    (hv : Holds val p) (hk : Extends val known) : Holds val (remaining p known) := by
  rcases hv with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
  · have hnot : known.2.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro hn
      simpa [he] using hk.2 i hn
    exact ⟨i, Or.inl ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩
  · have hnot : known.1.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro hn
      simpa [he] using hk.1 i hn
    exact ⟨i, Or.inr ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩

private theorem not_holds_empty (val : Nat → Bool) : ¬ Holds val (0, 0) := by
  simp [Holds]

private def point (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_point (i j : Nat) : (point i).testBit j = decide (i = j) := by
  simp [point, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem positive_unit {val : Nat → Bool} {i : Nat} (h : Holds val (point i, 0)) :
    val i = true := by
  simpa [Holds] using h

private theorem negative_unit {val : Nat → Bool} {i : Nat} (h : Holds val (0, point i)) :
    val i = false := by
  simpa [Holds] using h

private theorem extend_pos {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = true) : Extends val (known.1 ||| point i, known.2) := by
  refine ⟨?_, h.2⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.1 j) (fun e => e ▸ hi)

private theorem extend_neg {val : Nat → Bool} {known : Clause} {i : Nat}
    (h : Extends val known) (hi : val i = false) : Extends val (known.1, known.2 ||| point i) := by
  refine ⟨h.1, ?_⟩
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h.2 j) (fun e => e ▸ hi)

private def unitPropagate (database : Nat → Clause) (known : Clause) : List (Nat × Nat) → Bool
  | [] => false
  | (i, unit) :: rest =>
    let (p, n) := remaining (database i) known
    if p = 0 ∧ n = 0 then true
    else if n = 0 ∧ p = point unit then
      unitPropagate database (known.1 ||| point unit, known.2) rest
    else if p = 0 ∧ n = point unit then
      unitPropagate database (known.1, known.2 ||| point unit) rest
    else false

private theorem unitPropagate_sound {database : Nat → Clause} {val : Nat → Bool}
    {known : Clause} {hints : List (Nat × Nat)} (hk : Extends val known)
    (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database known hints = true) : False := by
  induction hints generalizing known with
  | nil => simp [unitPropagate] at checked
  | cons hint rest ih =>
    rcases hint with ⟨i, unit⟩
    have hr := remaining_sound (hh (i, unit) (by simp)) hk
    simp only [unitPropagate] at checked
    generalize hpn : remaining (database i) known = pair at hr checked
    rcases pair with ⟨p, n⟩
    split at checked
    · rename_i h0
      change p = 0 ∧ n = 0 at h0
      exact not_holds_empty val (by simpa [h0.1, h0.2] using hr)
    · split at checked
      · rename_i hp
        change n = 0 ∧ p = point unit at hp
        have hu : val unit = true := positive_unit (by simpa only [← hp.2, hp.1] using hr)
        have hk' := extend_pos hk hu
        exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
      · split at checked
        · rename_i hn
          change p = 0 ∧ n = point unit at hn
          have hu : val unit = false := negative_unit (by simpa only [← hn.2, hn.1] using hr)
          have hk' := extend_neg hk hu
          exact ih hk' (fun j hj => hh j (List.mem_cons_of_mem _ hj)) checked
        · contradiction

private theorem rup_sound {database : Nat → Clause} {clause : Clause} {hints : List (Nat × Nat)}
    {val : Nat → Bool} (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database (clause.2, clause.1) hints = true) : Holds val clause := by
  by_contra h
  apply unitPropagate_sound (val := val) (known := (clause.2, clause.1)) ?_ hh checked
  constructor
  · intro i hi
    cases he : val i
    · exact (h ⟨i, Or.inr ⟨hi, he⟩⟩).elim
    · rfl
  · intro i hi
    cases he : val i
    · rfl
    · exact (h ⟨i, Or.inl ⟨hi, he⟩⟩).elim

private def addLiteral (i : Nat) (b : Bool) (clause : Clause) : Clause :=
  if b then (point i ||| clause.1, clause.2) else (clause.1, point i ||| clause.2)

private theorem holds_add (val : Nat → Bool) (i : Nat) (b : Bool) (clause : Clause) :
    Holds val (addLiteral i b clause) ↔ val i = b ∨ Holds val clause := by
  cases b
  · simp only [addLiteral, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨j, hp | ⟨hn, hv⟩⟩
      · exact Or.inr ⟨j, Or.inl hp⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hn
        exact hn.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inr ⟨hm, hv⟩⟩)
    · rintro (hf | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inr ⟨by simp [Nat.testBit_or], hf⟩⟩
      · exact ⟨j, Or.inl hp⟩
      · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hn.1], hn.2⟩⟩
  · simp only [addLiteral, ↓reduceIte]
    constructor
    · rintro ⟨j, ⟨hp, hv⟩ | hn⟩
      · simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hp
        exact hp.elim (fun e => Or.inl (e.symm ▸ hv)) (fun hm => Or.inr ⟨j, Or.inl ⟨hm, hv⟩⟩)
      · exact Or.inr ⟨j, Or.inr hn⟩
    · rintro (ht | ⟨j, hp | hn⟩)
      · exact ⟨i, Or.inl ⟨by simp [Nat.testBit_or], ht⟩⟩
      · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hp.1], hp.2⟩⟩
      · exact ⟨j, Or.inr hn⟩

private def ofLiterals : List (Nat × Bool) → Clause
  | [] => (0, 0)
  | (i, b) :: rest => addLiteral i b (ofLiterals rest)

private theorem holds_ofLiterals (val : Nat → Bool) (xs : List (Nat × Bool)) :
    Holds val (ofLiterals xs) ↔ ∃ l ∈ xs, val l.1 = l.2 := by
  induction xs with
  | nil => simp [ofLiterals, not_holds_empty]
  | cons l ls ih => rcases l with ⟨i, b⟩; simp [ofLiterals, holds_add, ih]

private abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : Coloring) : Prop := ∀ a b c d, a < b → b < c → c < d →
  (h a b c = h a b d ∧ h a b d = h a c d) ∨
  (h a b c = h a b d ∧ h a c d = h b c d) ∨
  (h a b d = h a c d ∧ h a c d = h b c d)

private def CupCap (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private def Anchors (h : Coloring) : Prop :=
  h 6 7 8 = false ∧ h 7 8 9 = false ∧ h 5 6 7 = true ∧ h 8 9 10 = true ∧ h 6 9 11 = true ∧ h 1 2 3 = true ∧ h 11 13 14 = true ∧ h 3 4 5 = true ∧ h 12 13 14 = false ∧ h 6 9 12 = false ∧ h 4 6 9 = false

private def atom (a b c : Fin 16) : Nat := 256*a.val + 16*b.val + c.val

private def value (h : Coloring) (i : Nat) : Bool :=
  h (Fin.ofNat 16 (i / 256)) (Fin.ofNat 16 (i / 16)) (Fin.ofNat 16 i)

@[simp] private theorem value_atom (h : Coloring) (a b c : Fin 16) :
    value h (atom a b c) = h a b c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold value atom
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> omega

private def lit (a b c : Fin 16) (bval : Bool) : Nat × Bool := (atom a b c, bval)

private theorem block_if (val : Nat → Bool) (test : Prop) [Decidable test]
    (xs : List (Nat × Bool)) (hs : test → ∃ l ∈ xs, val l.1 = l.2) :
    Holds val (ofLiterals (if test then xs else [(0, true), (0, false)])) := by
  rw [holds_ofLiterals]
  split
  · exact hs ‹test›
  · cases hv : val 0
    · exact ⟨(0,false), by simp, hv⟩
    · exact ⟨(0,true), by simp, hv⟩

private def packetVariables (a b c d : Fin 16) (skip : Fin 4) : Nat × Nat × Nat :=
  (![(atom a b d, atom a c d, atom b c d), (atom a b c, atom a c d, atom b c d),
    (atom a b c, atom a b d, atom b c d), (atom a b c, atom a b d, atom a c d)] : Fin 4 → Nat × Nat × Nat) skip

private def packetLits (a b c d : Fin 16) (skip : Fin 4) (flip : Bool) : List (Nat × Bool) :=
  let (i, j, k) := packetVariables a b c d skip
  [(i, !flip), (j, flip), (k, !flip)]

private lemma packet_clause_sound (h : Coloring) (a b c d : Fin 16) (skip : Fin 4) (flip : Bool)
    (p : (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) :
    ∃ l ∈ packetLits a b c d skip flip, value h l.1 = l.2 := by
  fin_cases skip <;> cases flip <;>
    simp [packetLits, packetVariables, value_atom] <;>
      cases e1 : h a b c <;> cases e2 : h a b d <;> cases e3 : h a c d <;>
      cases e4 : h b c d <;> simp_all

private def guard (p : Prop) [Decidable p] (xs : List (Nat × Bool)) : List (Nat × Bool) :=
  if p then xs else [(0, true), (0, false)]

private def slot (w j : Nat) : Fin 16 := Fin.ofNat 16 (w >>> (5 + 4*j))

private def premise (w : Nat) : List (Nat × Bool) :=
  let a := slot w 0
  let b := slot w 1
  let c := slot w 2
  let d := slot w 3
  let e := slot w 4
  let f := slot w 5
  match w % 32 with
  | 0 => [lit 6 7 8 false]
  | 1 => [lit 7 8 9 false]
  | 2 => [lit 5 6 7 true]
  | 3 => [lit 8 9 10 true]
  | 4 => [lit 6 9 11 true]
  | 17 => [lit 1 2 3 true]
  | 18 => [lit 11 13 14 true]
  | 19 => [lit 3 4 5 true]
  | 20 => [lit 12 13 14 false]
  | 21 => [lit 6 9 12 false]
  | 22 => [lit 4 6 9 false]
  | 13 => guard (a < b ∧ b < c ∧ c < d ∧ d < e)
      [lit a b c false, lit b c d false, lit c d e false]
  | 14 => guard (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f)
      [lit a b c true, lit b c d true, lit c d e true, lit d e f true]
  | 15 => guard (a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b)
      [lit a c d false, lit c d b false, lit a e f true, lit e f b true]
  | 16 => guard (a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b)
      [lit a c b false, lit a d e true, lit d e f true, lit e f b true]
  | i => guard (a < b ∧ b < c ∧ c < d)
      (packetLits a b c d (Fin.ofNat 4 ((i-5)/2)) (i % 2 == 0))

private theorem premise_sound {h : Coloring} (hp : Packet h) (ha : Anchors h)
    (hc : ¬ CupCap h) (w : Nat) : Holds (value h) (ofLiterals (premise w)) := by
  unfold premise
  split
  · simpa [holds_ofLiterals, lit] using ha.1
  · simpa [holds_ofLiterals, lit] using ha.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.2.2
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inl ⟨_, _, _, _, _, hab, hbc, hcd, hde, by simpa using hn.1,
      by simpa using hn.2.1, by simpa using hn.2.2⟩)
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde, hef⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inr (Or.inl ⟨_, _, _, _, _, _, hab, hbc, hcd, hde, hef,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩))
  · apply block_if
    rintro ⟨hac, hcd, hdb, hae, hef, hfb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hac, hcd, hdb, hae, hef, hfb,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩)))
  · apply block_if
    rintro ⟨hac, hcb, had, hde, hef, hfb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, lit,
      value_atom]
    by_contra! hn
    exact hc (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, hac, hcb, had, hde, hef, hfb,
      by simpa using hn.1, by simpa using hn.2.1, by simpa using hn.2.2.1,
      by simpa using hn.2.2.2⟩)))
  · apply block_if
    rintro ⟨hab, hbc, hcd⟩
    exact packet_clause_sound h _ _ _ _ _ _ (hp _ _ _ _ hab hbc hcd)

private def premiseCount : Nat := 909
private def finalIndex : Nat := 1611
private def premiseWords : Array Nat := #[
0x18c84910b89a4f001b2c8912a25810151b3ccf016ea86d001930e9152d9e9000192c851470d64f0ed53a8f042c8e0f01fd950d17593b0f0862581012c85830001930cb130f9ad01b8dde9012a698500c68542f1db8820e014e620d19269c50171b9ecf0170ea0d0000001217539a50086254100e6cb04f01db6e6d170e9850,
0xeb89a4f00eca60d1daca64e01750cad042cae0f00000014001db96c1b0d9c901d1b7ecf0eb49a4f1d75242e1b50ec8e16fb1ccf01db72cd1daf9ed016c99a5012c49830001b72891952ec8e0019530c01fdb4ed10c79a5001f750ed01d4ca6d01750e6d001b9487001b70c51952c80e1d92c84e01d6ecad12ca9850016ec42d,
0x1b739e901fd92c8e01db2cad0008420a12c85810000ea60a170d3a50000eca66130e985016f4daaf00eca62d1fdb884e01fd0e6d1526583014b0f66f01db4cad10e8522f01b950ad192c420e14f89a6f10e852300172420d1f92840e01fdb4cd1fdb8c8e014ea86d0174c86d1d952c8e00150c891d92864e1b2e9c50014ec62d,
0x174a42d1fdb4c8e14fb3ccf01b90ead15129a4f1db2c84e1da8420e01db74ed1286583010f2d46f000ca8490172642d1670da4f1b2d5c901fd8c42e1db9440e1db93eef14b29a4f001b50c5001886471fdb880e0010ec8900ec642d0170c86d10eb5890001b0e6a0170e42d14cb9a9016f4d8af1950ea8e01d70e6d00a8642d,
0x1074d64f010a620d17299a501306985000130ea712a4983000150ec912c758501db2c64e0150e86d1950ec8e10f4d8af0c75164f16f53acf192ca42e001753081282581001d0ea6d01fb530d0cb53a8f0c429410014ea20d0ca6945015189a6f000000161f952c8e01fd4cad01fdb66d1acb9c9015299a5000ea820d1b2d9e90,
0xec840d17519ad01d48420e0006420a170b9a9012ea9850130ec82e130ec80e1930e64e1db94a8e150ed8b0001752c90eb4984f1f92c64e1285583001fd4e6d10a8522f1f92ec8e01b52cad000ec8481d930ece14b2966f16f4da6f01d74ead1b70ec8e0010a64b146cb64f1db93f0f1952c84e0000000301f74e4d00ec420d,
0xea84810cb9a900170ca6d001b5289010ea62d01fdb0ed01fdb6cd001b0ecb1fb8420e16f2daaf0172ca4d0010ec6501d4ecad00192809014eca6d001fd948010a642d01fd70ed0170a60d01b9302d016a642d17539a901db8ca8e00eca42d10e9345016f2ba6f0170e60d0000000410c59a300174ea6d192d9c900eac906f,
0x12ca583000ec842d014c842d0170620d14c59a300a284c0f1dad9e9015079a5001fd4ead170d9a9000ec860d01d74e6d1d92a64e01b0ca6d1952420e01752a6d150f9ad01f92864e01fdb70d016ea42d106cb64f01d4c86d10f8ba4f1952ca8e01fd50ed1db9420e016eca2d1972842e0a64300f14f29a4f01db0cad00172ec7,
0xa72944f0018842915099a50001db9671db2ec8e1d75282e10ac946f12c79a501fd4842e10ac966f0150ca6d0019286910ec9250001b9527192c864e17259a3010f4984f10eb9a9001fd530d17099a5001752c6d00ec862d0012c8471952864e0e6c542f1fb9480e0a682e0f1fdb940e16b51a6f0174e86d0a72d44f10f2944f,
0x166420d001db0e81f88420e1074d84f14db1c8f01fd6e6d017530ad130ca64e016ea62d01db4ead1db90ece1930e84e000ca645000000021f930ece00eca20d00170ea80a684c2f0016ea6800150e6a016ea60d01d0c86d000a842a175d9f2f0150c86d062c900f00a6420d001b93080ca8502f00192ecb192d5c9001d972cd,
0x14f89a4f192ca80e1db8842e01750a6d06284e0f0150ea6d10879a500843581001d4ea6d00eca40d001d0e681db59f300170a20d01fb92ed0a642e0f1db52c8e12c99a50170f9ad0001b970a1fdb882e00192c4701db6ead001fd8870170a86d01b92ead10429210001b8c8712c9581012e4983001daca6d1952c64e1b099c50,
0xeb8da4f1db5284e001b752b01db4e6d194ca64e1b539c50001750e60172e62d0e42921012d5388f0628500f01daecad014a620d1db2864e1d593f0f10e79a5000130ca912c854101518ba4f0014ea68000eca2a16fb3ccf001f8c870172ea6d1952840e1d92ec8e14eb369001f74e6d016ec86d00ea420d01d70cad016e642d,
0x172ca801b9506d01fd6ead171adcaf1928640e175298500170a42d00e8420d16789a4f001952851950864e1d7b3f0f14f0d66f14eb9a901714daaf1db8c64e130ea64e175dbf0f10ead270150e9a50000eca8b14f2d6af12c698501f92c80e14e79a5010f2946f0a6c8e4f0ea8502f0ea692500a684c0f10f4d84f1b899c50,
0x170ea6d001b90c71fdb90ce14e99a5015059a300015306a192ca64e0175042d000c842a01750a2d10e7365017153acf1952842e001d92c714ecb66f10c9345000192a8b16d51a8f001b96ea1930ec8e00192c890012ca8b1752daaf16eb9a901db8840e014e642d1b2c9c5016ed9a901930ea6e001b94470146420d0106420d,
0x152a985012c8543000ea842d000ea649001b974a10c6925001d6c86d1930c84e01b9306d1db8c84e00e6420d0eb2946f0ca6583016b91a6f0019530a0018c8091d92ea8e1fdb944e16f93aaf0174ca6d0e72944f001f928712e6985016ecba6f000ec868130ec84e01db0ead00ea840d1b75284e1d7b5eef016ea20d00ec820d,
0x14a642d10ea5230000ea868171b5ecf1b793f0f1b2d9c90150d9a50000ec86a0e72b44f042a900f1678da4f1b30ec8e00170e6a10a69250010e620d06284c0f01fb50ed10f89a4f10ed9a9001fdb74d00192ca701f70ead1d92ca8e01db50ed00ea620d0172e42d1b539c9010eb34901b72864e062c4e0f10f4d86f00190ca5,
0x1930ca8e0012c84912cb589010b2d66f1db95f0f0010eca5001f952701fd930d1672fa4f014ec86d01db74cd01db530d001b96aa12c958500ea8522f010ea42d12a6583000150e4a00152a8b01b90a6d01b52c6d10f89a6f10fb3ccf000ec62a0172c62d1d92c80e0000000101db506d0172c42d1928420e0a68502f1f92ca8e,
0x10e65230000e642a01d750ed01b8ea6d1072d64f192c842e001752c61fd8420e0010c86c0e6a904f174f9ad00ed5168f0150e42d10f29a4f1b759f3014cb369006284a0f01d50e6d001952ca0172ca6d016eca6d0eb5168f10f2d6af14ed9a90001750ec1930c80e1b5d9ecf00152c87001b930a1952c42e0eac946f12c49430,
0x172a42d0ca698500a628c1014fb1ccf10b2946f12cb9a901fdb840e1db8864e0cb5168f01fdb50d1712daaf150edab014c99a501fc8420e0170e86d001528471952ea8e00ea642d14b2d66f10ea927010a6381000130e451db9484e0c72944f010ea86d12ca941001db0e2d10f49a4f0a4294100c4298100e6c904f010e420d,
0x1928490170642d0150a42d0175086d192d5e900170e62d01b90e6d1fd8840e01db0c6d192c840e16f2da6f01db0e6d0015284900c8420d000ca4291b5d9f2f01db70ed0864320f0eb5166f1d92842e1d5b7f0f00170e6819752a8e16b2fa6f128758501b539e9016eb3a90042a8e0f10f2d4af1fdb8a8e001fb92800a8420d,
0x1db6cad1072b44f10ed589016b0da6f01d0642d001d50e81d8ca64e1072944f1472d64f151b7ccf0000001110f2d66f00130ec5150d9a90001d92c9171dbecf150a985014f2966f12ca981016f51acf1072d44f1fdb842e0e72942f01fdb6ad1672da4f1950c42e001f75080a4298101d7b5ecf1284381001fdb6ed016ec62d,
0x175062d1fdb948e10eb369010b4984f001286471fdb942e10ec927016cb9a900a264c0f1fdb8ece00eca86d171b5ccf001db74800192ca91db8c82e001930e70a48320f0ca79a50130ed8b0001d952c1db8c80e0000001301750ead00000015130a987010fb5ccf01d70ead1950e84e0a6c4e2f001750c601db706d12c65830,
0x1db7080a684e2f10b2d46f1db94c8e01b9530d1fdb528e192ca84e130e9870062c8e0f0a428c1001b950ed01b930ad0e75164f014eca2d175b9ecf1526985001db50ad01fd0ead10b49a4f016a620d152c9850016c842d1fdb820e01752ead00172c6801f70e6d10e99a5001fd6cad130ed8701f48420e14b0966f14b8da4f,
0x14f2d66f0e6c502f1db52a8e1518daaf001fb94610c65230010e642d1d5b7ecf10b4d84f001fdb680ea9345010f536cf016e620d01db74ad175b3d0f152d9c9001d6ca6d10f8daaf0a642c0f001fdb870012c84512c5583016db1c8f10b8da4f0170a62d10f4b84f16ac9a6f1d4ca62e124298101718daaf10ea925016b53a6f,
0x14ea60d10f8da4f175b9f0f1fdb2c8e16b93a6f001db0c801d0ca6d01f70e4d14e7365001db6c6d001d52c501b0c86d130f58d010ed34900175284d0ca75850001db8c700150ec70a6c8e2f174d9a50166cba4f01db750d1ac99c501068522f0a26500f128558101b593f0f12c4981010cb349016753a4f0eb2944f00192429,
0x150e62d1524983001f7506d175dbf2f1fb9442e1b8dbc9000130ec916a4983015189a4f1db92c8e1d88420e175dbecf1db2ca8e130ec64e14ea98501d92c64e1f92842e1d7b5f0f1db95e900017506a1928620e1948420e01f74ead01daea6d10a65230010a842d000a620a1fb9482e1930ec6e192ca82e192c620e0c625410,
0xec620d192ca62e00130a2b14f2b66f01fdb30d01fb930d01f750ad01db0a6d01fdae6d0ea6320f01fd74ed01d94e6d01db4a6d1b299c500174e62d12d4986f0e72542f16b09a6f00172a46174d9a9014ac966f00152c890172a62d0174ecad1f92c84e1db2420e1db19ed0150b9a90152d9a9001752e6d01db746d1b2a9c50,
0x16b29a6f014ea62d000000000170ea2d106c944f1db59e9017193aef1db53f0f000eca6a01fb2cad0174e42d001952c516f8daaf1db2c80e01752cad1db39e901d759f300012e645150f36d001db70ad172b9a90130ea84e166eba4f175b3ccf1af8dcaf0a682c0f1758daaf0010ea6810c99a501b95de9014f8ba4f1930ea8e,
0x16b2da6f10e69250001d952700170eaa1db95eef1f92c42e01d50ead00150eaa150e98501b593d0f1db2ea8e128434100eb5368f]
private def learned0 : Array (Nat × Nat) := #[
(0x26f8d38,0x1980060),
(0x2f3f79c,0x1d00060),
(0x6f85b3a8db,0x24003b0),
(0x6f8533a49b,0x2a803b0),
(0x6f8533a09b,0x36003b0),
(0x5674ab6057,0x38803b0),
(0x2af8f58,0x3c80060),
(0x37c077c,0x4280060),
(0x4d6da6e48f,0x5200880),
(0x56756b68b7,0x5b803b0),
(0x267a73ed3b,0x6100880),
(0x137c,0x1c700c50),
(0x36755b68af,0x65003b0),
(0x15a84ae,0x6b00c50),
(0x37c0d7c,0x6d00060),
(0x1e72cf5,0x7080c50),
(0x56746b6037,0x73803b0),
(0x37c117c,0x7700060),
(0x6f86b3a15b,0x82803b0),
(0x9a848f,0x8500880),
(0x2bc135e,0x8700a30),
(0xe70a72255,0x8883990),
(0x34ecd1e46b,0x8900880),
(0x179d,0x47401d80060),
(0x179f,0x1c783a50),
(0x137a,0x4841d300c50),
(0x257a73ed3b,0x9100880),
(0x4675e36cf3,0x9b003b0),
(0x26b0b14,0x9d00a30),
(0x569a7608f,0xa280880),
(0x1ef8af8,0xa580060),
(0x6f8533a29b,0xa6803b0)]
private def learned1 : Array (Nat × Nat) := #[
(0x22fb17a,0xa703a50),
(0x1671a7a48f,0xa800880),
(0x56fe6bad37,0xa880880),
(0x95c04c,0xab81330),
(0x267493624b,0xaf003b0),
(0x5622ae,0xb601330),
(0x159a6e08f,0xb780880),
(0x1f7ccfc,0xba81330),
(0x4d6926cd3b,0xbb80880),
(0x26b9359,0xbf03990),
(0x167933a49b,0xc0803b0),
(0x4e85a7608f,0xc480880),
(0x2b51eb2af7,0xc580c50),
(0x3674db646f,0xc8803b0),
(0x1672ad4,0xd000c50),
(0x267493604b,0xd4003b0),
(0x11688af,0xd580880),
(0x1a768da,0xd600880),
(0x1efaf7a,0xd703a50),
(0xe2e714,0xdd80a30),
(0x6f8633ad1b,0xdf003b0),
(0x6f86b3a55b,0xe7803b0),
(0x26b513b,0xe900a30),
(0x36751b648f,0xeb803b0),
(0x2afb57a,0xee03a50),
(0x959a6e28f,0xef80880),
(0x24e4d2a46b,0xf203990),
(0x37c157c,0xf680060),
(0x267a77ed3d,0xfd80880),
(0x9a824e,0x10200c50),
(0x4e7da7608f,0x10380880),
(0xda826e,0x10400c50)]
private def learned2 : Array (Nat × Nat) := #[
(0x1569a7648f,0x10980880),
(0x16fab7a,0x10a03a50),
(0x2b7d35c,0x10a80a30),
(0x2af8d58,0x10b00060),
(0x1b516326b3,0x10e80c50),
(0x92848f,0x10f80880),
(0x1a6e936,0x11280880),
(0x2b51e32af3,0x11500c50),
(0x19f06ae,0x11601330),
(0x15a86ae,0x11680c50),
(0x26b0d59,0x11d00c50),
(0x34ec91e24b,0x11d80880),
(0x1350e32473,0x11e00c50),
(0x950de6271,0x12002060),
(0x56752b6497,0x125003b0),
(0xa284f5,0x12582060),
(0x1a515e66b1,0x12682060),
(0x1b516b26b7,0x12700c50),
(0x2674d3646b,0x12c803b0),
(0x6f84b3a05b,0x12d003b0),
(0x6f8573a8bb,0x131803b0),
(0x22f8f18,0x13800060),
(0x34ec91e04b,0x13b80880),
(0x2582742d3b,0x13e00880),
(0x37c0f7c,0x14100060),
(0x37c0b7c,0x14480060),
(0x6f84b3a25b,0x145803b0),
(0x1a28cf5,0x14a02060),
(0x1b51e326f3,0x14a80c50),
(0x35f22bed17,0x14b80060),
(0x1350eb2477,0x14c00c50),
(0xe3c472,0x14e02960)]
private def learned3 : Array (Nat × Nat) := #[
(0x1af8ad8,0x15000060),
(0x22f8718,0x15100060),
(0x8da,0x1df82a90),
(0x93a,0x6015483f00),
(0x46a,0x18414b02ab0),
(0x68f,0xe9015483f20),
(0x1b3a08f,0xab001d83f00),
(0x2b6a276af3,0x15702060),
(0x2276f3a,0x15882060),
(0x1b3a28f,0xac801d83f00),
(0x15b4ad5,0x15982a90),
(0x2b7f57c,0x15a00060),
(0x8ae,0xad809982ab0),
(0x8b4,0x1df03fa0),
(0x8ba,0x6c01f883fb0),
(0x6f85f3acfb,0x15b803b0),
(0x2671afaad9,0x15c83fa0),
(0x1a519e66d1,0x15d02060),
(0x6f86b3a35b,0x15d803b0),
(0xd2a494,0x15e03f20),
(0x6f86b3a95b,0x15f803b0),
(0x1b6a2766f3,0x16202060),
(0xe726d4,0x16400c50),
(0x6f8473a03b,0x165003b0),
(0x19ec2ae,0x16981330),
(0x1a6a2766f3,0x16c82060),
(0x15aa48d,0xb6815483fa0),
(0x2b3935a,0x16e00a30),
(0x5675ab68d7,0x16e803b0),
(0x237f17c,0x17000060),
(0x12515e64b1,0x17102060),
(0x23716fa6b9,0x17303f30)]
private def learned4 : Array (Nat × Nat) := #[
(0xd689aa24f,0x17582a90),
(0x9a8495,0x17600880),
(0x37c39e0,0x176803b0),
(0x267a6bed37,0x17880880),
(0x2af8b58,0x17980060),
(0x37c17e1,0x17b80060),
(0xde4470,0x17d02960),
(0x56fe6bab37,0x17f03fb0),
(0x1b51eb26f7,0x18000c50),
(0x24d9a2ead3,0x18203fa0),
(0x2689aa04f,0x18282a90),
(0x56892a04b,0x18383f10),
(0x2af9158,0x18580060),
(0x1b7cd9d,0x188003b0),
(0x356a276cf3,0x18a02060),
(0x1a388d2,0x18a83f30),
(0x1af86d8,0x18b80060),
(0x6f8677ed3d,0x18e80880),
(0x1b544de029,0x19102a90),
(0x15aa28d,0xc8c15483fa0),
(0x44ed9e66d1,0x19202060),
(0x1a544d6029,0x19603f10),
(0x25837c299d,0x197003b0),
(0x4e8492a24b,0x19803f10),
(0x4e7cdaa46f,0x19882a90),
(0x33ccda246f,0x19982060),
(0x4efda7aad5,0x19a03fa0),
(0x139d,0x66e00ec15480880),
(0x19e8cf3,0x19d02060),
(0x137cd9d,0xcec01d83f00),
(0x2af8758,0x1a100060),
(0x26726bad37,0x1a200880)]
private def learned5 : Array (Nat × Nat) := #[
(0x274248f,0xd2015480880),
(0x1eb0cf6,0x1a481330),
(0x1a6e8d6,0x1a580880),
(0x23616b26b7,0x1a603f30),
(0x2568d2c6d5,0x1a882a90),
(0x338113a,0x1ad84290),
(0x2b54d5e26d,0x1af82a90),
(0x44ed5e68b1,0x1b082060),
(0x2bcd16248d,0x1b582060),
(0x1338b39,0xdb01cc83fb0),
(0x22f8b18,0x1b680060),
(0x4565e2ecf3,0x1b700c50),
(0x4efda7a08f,0x1b980880),
(0x26b6d5a,0x1ba82a90),
(0xd626ae,0x1bc01330),
(0x4d837c31bf,0x1bc80a30),
(0x3cea2faf19,0x1bd04290),
(0xcf4,0x215037e0),
(0xf39,0x1ce843f0),
(0xcfa,0x48c154843f0),
(0xd14,0x1f4843f0),
(0xd1a,0x4015484420),
(0x4e849aa24f,0x1c402a90),
(0x1250de6471,0x1c602060),
(0x227648e34d22c4de9358,0x18602d203405280aa816862ea81e209ad08800a581bf02060),
(0x2342b0008e36a13c9a6c46c,0x43904684d6840a9ade324c03409bf02960),
(0x6702b00d9d,0x2740d093c105ae2cf810884392176256c8b48986388e02d4223005813944628a0a024817360ef460183f507f003001f00bbb17342fd01e2814612a606b40350c2208660a581bf0440018a081815482ab07e40fe81f804290),
(0xdf067022bb580,0x19b03ca21fe035c4dd11d90036493c4eb0116025030d40d200b800b002fc5c3012d041e00a8595016501440d704781236201e71201e483e60440285c8d6843305521108155829607e608181bf03fa0),
(0x19c06aecd622b0f16,0x1ba039a0dc8032942d07c0493c60391a400500aa80470afc143444c8de20c3307b00aa41fd03f2052c0818051837e0),
(0xdf067833815be,0x88c0728a0a0248177a300c1fa80c007c02eec5cd0bc5028c23c0225031e2252512412b804902a602b0cd683a9203421a8611043305560fc81fd03f006fc0a5810304290),
(0xcf06701a6cd9d,0x1b9012927f011205cd08ac38660fe81bf02060),
(0x6702b7ed9c78c4d61e2eaf2,0x1e60202280c99b186611fe0054d1381d9024c01a44dd0008287807ac8e001ad06e4062808603b0011c2bf050d1132378821a8611043307e2110814b03f305520df805182060)]
private def learned6 : Array (Nat × Nat) := #[
(0x6f833815bf6ce4d61ab0f17,0x24903cc280c99b18aa03ac058492112c700ca63dc40419cd11bc46e85de93e4149e27780e281a400c611341f3002d2440253c9cf818a021801a8611040806e40ec00470afc143444c8de20c3307e20a581fd02a9040c028c1bf04420),
(0xdf06783381581,0x1ba01e6093c43701a4089467c0555044e06e40b4898f1129215868805d4901a18980ec0225808e15f828688991bc418660aa414b020601460df822103fa0),
(0x6f833c19c0,0x2020798501933633bc10200eb005804c8018c05c031903d60b1c1430c3923e01124627814f28980ec0225808e15f828688991bc4105a50cc1cf83f1052c08181bf00a30),
(0x3c62b015bf24644ee6baf17,0x2020798501933633bc075802c006301700c640f582c7050c30e481693f1052c08181bf00a30),
(0x37c19e06ce5602b7ead5,0x6e81278916034802fc5c3002a18a20ca811b1093142e45908749220135a0f1050c840803d46f241f3014f273e0aa414b020607e60fe8221037e0),
(0x37c0d9cac02b52276f16,0x66c0f2887f80d713b2006c8eb0128186a02e002c00bf170c04b4107802a17cc0d7040798a202ca0ca811b1217235a0f2422102ab052c0fcc103037e0),
(0xf18ac02b51a6cf17,0x1eb050c2990a1c937e0),
(0x1be06ce56015a8f16,0x1308a620a85e484290),
(0x1efad9c3579bcd5e739f,0x1368445225e058449c012e16e84a689278bde008626cc41203f1052c0fc815480880),
(0x1be0cf03672b00ad4,0x7940cd8d3b094213ac058483508ff072c016005c0422035a0f1050c8456063207ac163828618a830e4a2a83d707cc053c9cf835c101e6a58103037e0),
(0xdf06781b39580,0x12781a403740e1808b032a017e28d88150a1721e048804d68257043211484f51c5707920a5810302a907e60df81fd04420),
(0xdf03c615ab13b6ac5700936af3,0x4040f30a03266c675805c0319058e07c00fe986e20922194ce688f321bc4ef48dd09de038a093c61a81a40810088044988e9278825908d683e607e20a5810303fa05520fcc1bf04420),
(0x26b135d24dd6fc04e24b,0x31203cc280c99b1bf10),
(0xdf06781b38ad5,0x3fa01a492a19d911fe316806c1126020006e812b8bb3087803c0dbe81eb23800aa862c818a04e26430049884610d4259087493d8012230880d683c4125248640f51be608a0053c9cf845807e6110814b02a906fc0fe805182060),
(0x2df66b624b4cf91d66b846c,0x168833625c2049806612960),
(0x1be0cf0367273d35c,0x22600ae2a68c0d93f5286a07004be118638b802389f303e7029e4e7c1eb841c21fe0e580d68411274403444229875180825084350c2206e424a4a2c045b0788286415580a3052c0df804402060),
(0xdf06781b3939e,0x28080e03c09f00a57085a4ec0a2e8372112224a490c845808b60df81f900a30),
(0x1efad9c357ce7e2b0f16,0x115801402aa0),
(0x19e02473c5cde6d3749bbc6cd6246d,0x8120f7082292741028311494f009633ba2618444037e0),
(0x33c19c1137bc5cde6d3778d809c93e8d1,0x601e204a62f702050b630812211480a0a9e012c70c0044037e0),
(0xdf06781b386f3,0x6c61024488086614a6717145f101531fe1184004831c024c0330a3001c000fa2ec04c38c5610ee2f9c22801bf229e4e7c1cc13a820480f301e68075180830984350bff0086295c4781c5f002642b09e4845e07ae116c1f30429052c0df810303f207e20aa404404430),
(0xb7dce0bc6133e95f24702388eaf1b9ae11b093e8d0,0xd8c204891010cc294ce2e28be202a63fc09302960),
(0x2df73c19c178c4e7de2ef1b158b4de6b846c,0x42409d01298bdc06c61024422901412900a7804b196728c6002418e012601984e609d41024079801d46020c2610d42ffc0218bd4011010a41bf043f052c0fc81f882a90),
(0x16fb9e0ce0bc6273ef17adfbc6d5e4d37,0x1ee040914e821148c2001412900a7804b1967230c31901d80bd4004807001be808808520df821f82a90),
(0x2afb39f78b9ac66b246d,0x30807100a4031302ce4618412042906fc10fc15480880),
(0xdf06781b38af2,0x38500cc2cd880a98ff012c013c56f192601a051980899372245c51940e003e708a0053c9cf839820480f30213086a17fe010c52b88f038be004c85613c908bc0f5c22d83e604f431880df937e052c10a41548443040c0fc81f880880),
(0x6f833c0d9c,0x22804a83dc0814302442290680028206c45b1b742534493c618018e14c8319c13d0c6208be1098435081327fe02b082189b318bc0f5c22d81bf27920f9804402ab052c0818214837e07e20fc815484430),
(0x367673e46d579d675ab4f1b,0x2e503d02c5845e8ba2017c0460c7f829e17b8222804a83c507ae0fe01cd0ba825242638613086a17fe04541f00946152c0df81f883f207e0081815483fa0),
(0x9cf9bcc92e24b,0x3ac111405f026d17504a581f882a90),
(0x1efab389cf91b4d6026c,0xf4039c0d2849c14290),
(0x7bee781b3b39f69b91b5e2eaf3,0x12e00c845848451c4508d429b4497846b04f411a42050c09108a405045b198e17800f141de0bd707f00e68613086a17fe04541f00946124a22b0a18029607e20220103042906fc0fc81f803fa0),
(0x8bece7d5e46b0,0x10f80e811c022d2292062002ab0)]
private def learned7 : Array (Nat × Nat) := #[
(0x37c19e09cfb4dc8daf17,0x4ae1194c1a98a8230c31b403e8c6c073e0f981f38450078a11a009288ac26fc10a410303f00),
(0x1be0cf04e7da6e46d,0x18e03d05a09260139c094c96b912e23ac0584a22826d125e11ac0c70828055411b81f303c507e80038228039b07782f5c1fc039a184c21a85ff811507c02518634001327920d7051208ac28520a581f8820606fc0fc81f803fa0),
(0xdf0678273ed37,0x4ae1194c1a98a821fe494c555087d10120f7858e0126049e4330a37839f07ce0f140070450024a204c85613c900ea3010613086a17fe04541f0094618d00df8214829607e20fc81f802060),
(0x5be92393c26949cfc561a6c46c,0x1fe02581298aaa109e20241ef0ade3638049812790d0219841d46020c2610d42ffc089922e26fc10a414b02a90),
(0x1be09cfcd648daaf2,0x233046d05542e7c00990ac279210a41bf02060),
(0x6f833c139f,0x18e03d05a09260139c094c96b912e23ac0584a22826d125e11ac014018e14c871c8238837228e00d704099224184c22b09e483e607ce0f141fa000e08a00e6c1de0bd707f00e684350bff022a0f804a30c6808520a581f8820606fc0fc81f803fa0),
(0x37c19e0,0x4e81a127820b5c59f0211087242ec4ad9169130c711c09498b5088c072882c098a277a305012408c0080e0fd40d683f6043211cc0350bff073604541fc03e017342fd01e2814618d00fc01fd03f207e20aac1548206018a11001bf02960),
(0x6f815e46b0,0x67c0f0459e989d288c08901ae03833430251092089a122804b5c5088001117627289cd800b177a2fe01f009c101800e685fb83f4078a051861c9414015010f88a7815b26ca27008b48b95075c0e7c1240c29052c00ec1f903fa07e00df822002ab0),
(0x2afa46d3588a39e3115a49bac55631359,0xc00058a8c05480d9c13f899f05d00338135891323e6511448a0a2e2196071005a843c03ba2aa401d8296085208181bf00c50),
(0x1df4d62f3c14d3cec0da026,0x144043005484a012960),
(0x3be91b4d6248e46bac61e7895b9ac267453426d,0xbe00cd088c35ae51dc083840a181220b8c67020d1592252055201f32308645054003b2125e0e6c0dd143c0172049456a8433135a661861f8429040c0df81f882a90),
(0x1be023692391a2937058ac612b73589ae26744de26c,0x35700a62b24170802e259a502411c89f124c20f709dc13bd076409d054009f305d02f9c23a007605aa06b4e1f83f108520df810303fa0),
(0x1be02369ac491c93746b82c563095b9ac4d704e299d,0xce03e64d9c940000b076431e0497847904120ffc08a83e0172a10f005d02d5035a64709ae09f5330c2fc401d837e07e410fc10304290),
(0xdf011b4d6248e49ba35c162b184adcd626b8271,0x23900a60d4c170838016ae2b348f8912f24c205a00da020903080ffc1648109105c5024013947a07ce11d021e007606b827d4cc30b7e07e410fc10303fa0),
(0x1be0236abc9e2e48e,0x472014c1a982e107002d5c56691f1279a0508435092f24c20ffc164816803680424417140907b849d0622927b18f60ec05b90c76053c01f452b8930100e0d7056a8125108820d4d898096315047d4cd698ba00d6261843b039f07920f9c23a01dd137450f023a830f152c0df81f9043f085208181fd02a90),
(0x2df51a0f1878db4f1ab405604709b04b426f,0x3c409ec5909ad8359a0e3495092a90),
(0x5be9ac55a848f78c3c6da79358,0x810c85b003cd18fa036042e830e23820f1c1da033c03462e4c1ee0c0a181229d05cb13d4008c2dc85ec03ce27a62f6408581c8138e29889bb93f3085208181bf02a90),
(0x1e2e26b3683c6126c26e,0x187084649ec5b002091),
(0xf1702509ade308f349b5670d66029,0xa940ae084f14f60970cc394232),
(0x37c06b178b923d6311819aea4dab3828e,0xd20a448d8930a32f628e4950840d271a0b34a4002e810ba0c388e083e708e80c3c5ec83e404a427e452b88f030f64d704079c7f029e4f149cf81c81216071c5f982a9040c0df81f800880),
(0xdf0345c91f181adfcd751ba59e,0x34829123624c28cbd8bf30),
(0x1be078b923d6311819ac896c05026c,0x970137984f006c0a94c6401992472120820692cd25d02f9c23a030f17b203d812909f9138e253c9cf825711e06d5851b13c52134304c1db89c417a62f24089922e216a10a415480c506fc0fc01f982060),
(0x55f4d62f1712523cd63157fce0cd644b626d,0x8300ce00ba213059410d805aa00d8002813531900b7c50304290),
(0xdf011b55e4f17,0x240048315d032100088481022648b88e20bb7116a11f8131137720f64d584f5913016b821f45290a36229e403ccdf91f912160f901ec83d3178a471c63e009a173e0f241f38413037450f023a8088055210a4062837e040c110c1f983f00),
(0x6f808daaf2,0x128017e27645e29186035a004c155148508ea0f241f9844207e008181bf04290),
(0x7be8129a788b0,0x40801ae071440d92ab0),
(0x3df4a76d3c37980a04de25a,0x17a027627b60a8498082a90),
(0x6f80d6048f24644e8de66ae,0x6f005a282e0d1c841928d05fe2f6c8498b8425e82e58416092e1812064ccd491a32770236091c948806c028c082b039f00be51d002c8820179c4f4c4a60964218628d89e48217238e321c03d935c101e6f149f203e60866213853083d9074224cc154808806fc08181f803f30),
(0xdf011b5e2c48f,0x1b101e441a4604805a23464d1c86c12ff17b6522017a0b60146044e009708d7207a26e889c948900500138409943314c210d4a1b048700f64d70407994c17c80f641e713c527422e7c1e483e600b2264064303f3055211082148088040c0df81f801330),
(0xf7d358123809499c,0x18302580f580d491a52180471483b03fa0),
(0x19e124726744b649b,0x47209cc1dc13b20),
(0xf7d237b4f0de649a,0x2c209d8a22818a25000a5815483f10)]
private def learned8 : Array (Nat × Nat) := #[
(0x7be91b4d6048c69e01284b46f9,0x8c002b036003742a8446b8276025c416449982a90),
(0xf7d2369ac1a7826c,0x6b81ba2270415855481330),
(0x6f80d60f1624734f04da04a,0x5301e58c88537032305d9048d0050004c9b009ad3460522c06013c907cc11d0035085910ec0aa4214820606fc0fe814b01330),
(0x1be0236bc59a7849a,0x116017e297c9cd13f52440204c014148d17920f980350859132032181fd044208520a5809982060),
(0x1be0236b4f1b39159,0x1ae06e880d9116086a088045f881307920f9824302a905560fe822104290),
(0x37c046d24734f093699c4cf1bceb0313b,0x55024930ca699c4e68c59266a4210c4989c911d246e8501913e31ae07580b0901b21fe059085c0435035a0f105f3006a10b22640643014f228c4e7c1fd02a907e20a5815583f3040c0df81f801330),
(0xdf011bd33899eac09ab8496470,0x4920798455004910ca673459a9084340647244eb0161212623a4a048027243c0f5c5eb0be607f40fc414b02a90),
(0x6f808de48e025a67133d158379d6062746ae,0xe100248a8d10ca705c4e688de154625a087b944524843250204802721fe08780d28bd717ac2e7c1f3005f28e80fe815480880),
(0xdf011b5e2cd3c,0x382076c2e7808982d6250e61d017709402164080c01c94452484236c4b0890f325804b840d88d7207a24bc0dd1139292a124c01510280924051893c93bd29221240247839507cc11d003508591320321824502a908520a581f882ab08840fc009982060),
(0xdf011b5e2c99c,0xb5c07683742280103012f9998250009e45e5143a06b82f5c1cd800f3916296c8a3139507cc11d00c80c860914125814b03f1040c0df81fd03f00),
(0x1be0236bc58d5e49a,0x253068204bc0638b4a001a49804e702d7225c47580b0914a188a0f28a1d002806b8204c9120bf514be6a001e483e608e8122824b013410d421644c80c86077826e8a14829607e20aa409982060),
(0xdf011b5e2c6af,0x1e6809813e26d704f401f5325e43009d903bd093001a842c8990190c122824b0497040c0df814b01330),
(0x6f808daf16,0x3c1ae039a28504fe05eb8c99092c0fe81bf02060),
(0xad5adfa4dcda8495,0x40901d26f709060a7412fe48781fd02a90),
(0x6f808daad54ce812805049b,0x4d603f4a228b0929360584550948e047229841dc13b207cc11d00a7939f04ae23c0e140b5c101e6e689fc09e509340d8042c899013b010d48e29408090c0a581548429026608181bf03fa0),
(0x56abc633828b778d893404f35a,0x6605ce40f0d221a47172e241c2048a2e043c04cc15483fa0),
(0xf7d67cab56b7f57f4cec56926e6d412681348e735b,0x16026c158029f023610540861093133e03a488991ec10760fe821482a90),
(0x1be02369ab933a04a,0x88414400a112804c9424e8c09145c127813f8bb1019209ac53d0914104432344c512800938083861989e500c670d491811c5272a0f9803508591320321802b03d6143c10200df914f273e095c4781b56146c4f2404d0c9a082610a05ae080f37344fe05eb8a96055204cc103037e07e20fec1fd04430),
(0x37c046d357267526e026,0x1928221081228b824f043310c670d4841100b00600a200508940272a0f5850f042104ae23c0dab0a362792026864d04130314445054000c90762008853f8a6b191a2ef464f842816b8203cc350859132032181f3014f27344fe05eb8b9f055200ec14b037e07f404cc10303f10),
(0x2b55e30f1b126a2dc04f35a,0x10cc24eabc40),
(0x1be02369ab933a937,0x132806600c60e1464f34a1094008385eb095f04ae23c0dab0a362792026864d0413031449e84df90c90762008853f8a6b191a2ef464f842816b8203cc350859132032181f3014f27344fe05eb8b9f07f60a581bf03fa0266081815484430),
(0xdf011b4d5c99d,0xc014400a11280402c532908200cc079448094a202282a001de8c9f072a121824d015f0842053c9cf842816b8203cdcd13f817ae2aa414b003b040c0df81f883fa0),
(0x6f815aa99c02592c1a32026,0x210148830c158e49e48490a423330058c4eb1140272a11d00a7939a27f02f9047b8b9f07f40aa414b037e0),
(0xdf011b4d5c936,0x33010124ca680ca5200de21c027780e2841703ca32181878c9a02be10200a7939a27f02f5c5cf84a307e20df81fd02a90),
(0x6f808da6ae,0x4f203000c503d3021805fc0f300cb294a024c4749409004e4694651825711e06e689fc0a1e07ae2f585e483e608e801a842c8990190c126815483fa06fc0a5809982060),
(0x1be0236a670928d3c,0xa002d7151040941118c09004e41a013d0c4514e42584476812e1036235c9ca83e6026821a842c899014c826e8a53049a037e4518a060486052c0220155844307e00aa409982060),
(0x1be0236a670096494,0x1da0b5c9ba114004be666093c8bca2874129c206039507cc11d009a0ca600d421644c80c8606b8203cca3129606fc08181f801330),
(0xdf011b533804b,0x12f0164323c1cf0bca081229e49c10168350032a01f20be608e806405ea02641374529824d048606b8203cca313f105520df810303f00),
(0x6f808da99c,0x13d048836c023604341a3024c2068c41384360812321c247814c172c41ec9ec83ce2742322ca54844e56b82f4040799bf285a25189f3005913202f6005a92641374529824d048605520220103037e08860fc006281330),
(0xdf011b5a7804a,0x34027a17b83220d1c8c0914c209d04a60bb826c02e589ec83d317422080518118318e801645ea0264193412a8247812c032030d80928c352036235c8dd14a607cc121815483f008520aac10301330),
(0x11b55e66af46bbc6d2b759d,0x11402541ee040a1),
(0x6f808dad3c,0x14005ae2a208128223181212b0139086801da09e8606048d15000ef46558125186a406c46b939507cc04d04350859132030c013209ba294c126824304aa052c02201f8842905560aa409982060)]
private def learned9 : Array (Nat × Nat) := #[
(0x46d579bc5cd5f15d,0x3e08362954078037e0),
(0x2ded67135b0130934a6e29a,0x960d3859f8b392),
(0x1be0236cd6cde4026,0x36806b021c883389f605de6fdc5b3880b095e0c0c1b5096312804e541e783e708e80ef05d80a57195c097ce06016817a80f2c1660bbd1306016c06303d513202e5825502641374529824d048600760a5815482060),
(0xdf011b66b66f2,0x680f1039c0780876926015ae52c02060168177a260c02d80c607cc04d0435085913202ef05ea88b527a812a81cb002504c826e8a53049a090c10a41548088018a0a5809982060),
(0x8db3589ad92d567649a,0x3c400691e02),
(0xd606af4ce92384de49b,0x1e8025e47c49d903bd0),
(0x7be91b56713589ad926896024c,0xed039c52c85300c290),
(0x6f808db35b,0x5ae075825a044508180a0025984b1079a0508412839607cc04d0435085913202ef045a92641374529824d048609540a581f88088018a0aa409982060),
(0x11b55e66af8ce5785ab408e4af923092824d,0x9e804a9c451114675888c0ad7125404d0435085913202a5809982060),
(0x37c046d,0x25e02f85a5008a001a41900e700ed22c612d8206028009660f3403b0073013030e803d835c18142e88512092518122ab45e204b5095a12a82180264177826e8a53049a00d421644c80c8607800f9802f947408520fc41fd008805520a5809982060),
(0x6f8093424a,0x601e207b810286048c141598672856f094814d206dc54f0212323842c083e8b7d06b8204c96a8125115047d4cd69bcb11fe46e047f139f07920f9c06610d020400a001ef0a4f296e0f340c5106a17fe0454036942906fc10fc10302a9052c0fc41f903f00),
(0x4f59d78d925849e4f3,0x20e0230088098208662f102050c30045c044c15484290),
(0x2724a023ab3af1b38d893c9e4f18,0x27a0230d3f890704d62a782228815147e41982198bc4081430c01170113052c0df815484290),
(0xdf0126811d59d,0x269008447288f38c14002a6fa8054043e297412e41e581a614a6452845f13ca20e60d704e9807d144824945e20113073e11d0093028007bc293c9c6898a20d42ffc08a806d219852dc1f384b808800df80440429052c0aa41f883f20),
(0x37c024b6ce93d5e7b13a,0x94c021000e06b830cc5120926096e0fc021482960),
(0x1be024d12cc11cf19,0x4a6052842103ca267a0d689481446005a52f01348c39239448d08f38c14002a60045f500a8087c453c1d7039f08e804980ff124f20400e344c5106a17fe045403690cc296e0f9c25c00a306fc110014b02a907e20fc81f802ab0),
(0xdf0126ab384f3,0x3d042b131a03c012b83b025bc213c1c29aaa10264160de480d0224c0f7852794b805c22b44a048075180826288350bff022a01b49f380cc296e0df82148206052c0aa41f883f20),
(0xdf0126896608e,0xec016f0a57109e00d4c4b1aaa102646b4c0a8866097c12f41708ad1281212ec1e483e70198434089303de149e52dc03a8c04131441a85ff811500da4df82148206052c0aa41f883f20),
(0x6f81a7a08f,0x1ae000f38744fd0503037e0),
(0x37c049a,0x33412fc56b94c007a42e344c5113410d42ffc08a806d27ce033086811260878093ca5b82a9052c0df81f883f20),
(0x6f81a7a24b,0x35c001e6f284a313363764449825b84c1040c0df81f802960),
(0x6f80da899c,0x14c11c8ae106ae2d4c0bf92c90700295c4e2102e22122c4c01a991408120aa84108827202647c48d2929e035a69e407f91b8179441ec003835c10fa253c80799bf228c4e7c1e483e608e8049826083cd031c493ca61038d119852dc1f3843f07e40df810304290110110c1f802960),
(0x6f80da8d9c,0x1648357305c414c60482e107b845fc93a09c424ae2c4c01a9aaa1160204c96a8154153c06b4c7d91f121fe4ecc03d837d000e0d7043e894f201e66fc9cf83c9079a063892793d211a053081c688cc27ce0ef411c8bb82986130409304b708e810fc1bf0429040c022022182960),
(0x37c06d4,0x5920d5cc17105318120b841ee117f24e8271092b8b13006a6a780580aaa10fa2550403801325aa049459308a8235a67c487f912f278a131011c8bb8277a130c26103d2131c4e345e6839f07920f9c23a00cc21a0449821e024f296e130421f837e085208181f802960),
(0x6f81a7ad9d,0x4c006a16b82ffc0fa991501fe4f805e28146198a130814b037e040c0fc41f903f00),
(0x9e3388d134a94ec562937,0xff830100fa036054f19a317b830244849a74186626b4d340401040c0df81f903f10),
(0x37c0d3d,0x50411c934f160226584ff818515ac2aa80899313376c531c0e108fb21cc036c4d781a523dc6a4cd3313e0207a25cc88a881322982ffc8d6986b179629e403510ff259646e04b803ca213001ec214035c101e66fca6304c207380f241f303e708e8033089301fe249e52dc26084c507e40818214837e055204cc1f882960884022022182ab0),
(0x6f8049519c4689a5522e2b1,0x28208e49a78b01132c27fc0c28ad61554044c9899bb6298e0f9c23a00cc224c12dc00991ad379205305e589b8138e036c4f71be0222a2fc8103042906fc0aa41f882960),
(0x1be012536711a2695,0xa042138c2015702c980e104c9035e0e1081608e60452669493313e0233805cc88a8b9c07cc017ca3a01fe298a06fc9ae080f325e50f012794b70596471c217817a102646b4de4814f273e0df809983f207e210a4103029608860aac15480880),
(0x37c08d11361b4055e02d,0x34a0a049de942011f60c981f304c1098a071c103037e0),
(0xdf00929b388d1,0x5080570c0902004f7091c897f24e82d4c05809541996095c589803537660a781550b7d026021f44350b8017bc2ffc265012f20264b540e381ad37920f9c23a00cc224c10f012794b7098a06fc8a7939f06b8203cd54837e052c10a410304430),
(0xabeb67091f159,0x4a00ec88bf10260fcc22104290)]
private def learned10 : Array (Nat × Nat) := #[
(0x1be06ce33e491f13b,0x44240823912fe2c2812b8a9101e0624c43492aa13d644c05cb091323b226905e20be608e8093c893040d219852dc1f3814f273e0f4c66683c901100aa41bf03f30852110810302960),
(0x1be078c09acda048f78bbc6c55e25a,0xe2047e08fe24009508bc907ce093ca5b84c509900f4c55482960),
(0xdf04671e313bf67c89acda048fce0bc5eb7eaf2,0x3d4021250240498380034652089a990d82472533c1d9837d03d641f45f30474024c103486614b707ce0f389e98b0f17e40df815482960),
(0x6f81b38cf91359b4091ef17,0xd1840911b04424c3c01e507bc534012b88f0324c07f892794b7037e453c9cf835c101e6f38a198cce07e40fc41bf02a9040c110c15582960),
(0x6f80494d9c,0x146838423626124479125435f6011854e840905462d90cd190f726c023609f0142300f004544608bde255413442198cce099a0f3887f89c812160590a66039f07920f981f3805f28e803309279126096e11081f983f207e20aa414b00880),
(0x37c024a,0x8120508dee137214e82710858095411f64c4c1d9829e05542df403e886a10264b540928bde17fe095885411ad322a0fe007f93bd07c02e685e2814619a40e7c1e4824f296e130426284c806fc0a58214820607e20fc81fd03f00),
(0x37c08d1,0x6d803933dc61ac5d9133639820a744ed906a17fe100450194d3024c0330a5b83e706fc0a581f884420),
(0x6f809e6f17,0x10240d1914231b0424c226b1e62196495c48088f037920f9808f8b36329e45189d914c1073e0f78527909900d42ffc2008a0329a6049825b84c502c853501bf03f305520a581f883f00),
(0x37c0f16,0x1c818f02502ca885f8b8615544cd8def0a4f253a276c8350bff0802280c89300cc296e0f9c11b121729a80f240a313b229a613041f983f0052c0fc4221037e0),
(0x1be0,0x10240d1902531b0424c226b1e621964a6453f8a6b188a205411f90660208095c66a88f039ac0590a6a009900d42f785ff814f2802251899b1a03223e2ec8a6984c50982049812790cc296e0f9c1f303c9073e022014b037e07e60aa41f803f10),
(0xd9d,0xe401f804d70),
(0xb9d,0xf881fe04d70),
(0x19e0,0x20804d70),
(0xf9d,0xff422084d70),
(0x119d,0xf0822184d70),
(0x113d,0x1e0df810304d80),
(0x139f,0xbe0aa404404da0),
(0x22b86b146824d9e3248e,0x2d002aa4970c599c0117a4480c89300d021fe061883509c81870053cddb8af517a8335c15483f1052c0df826c03f30),
(0x2688dad36adf009c96e24f,0xd50160990234866138a6c02a90),
(0xd6209a2681ac84e224e,0x1e3013e106015213cb1),
(0x1e36f1d2369ac66b08d1,0x2c9005c4610e04828008042e4414f01ee087e0fc426b837e0),
(0x1355a6e24f,0x400081230389119cd70),
(0x1a6e48f,0x20483c3172c4f38a6b82a90),
(0x2b404b13582bdd33849a,0x32907124100d991cd70),
(0x1a6e24b013b3f6b404962589ac15ee99c,0xca401b983226f625a889f1ce507a030b466b83f00),
(0x69ba34049e02757913c99fb35b,0x6520600dc4924336646e481c884e601862618c680bd2087008444a79ad720cc4e6c00a9b2b21d225084128087332e23fc2720236242e506844888b520d4272066c04d7052c0df81fd008807e20fcc05180c50),
(0x91c8d0013abc89e559d,0xca4020187028480f9456198b4017668f44b4898631a02f4821c0211129e6b5c833139b002a687884c9159375610081e183a001fe01a84e40cd70552136c220029606fc13601fd03f30),
(0x1a6e8d0127809d5e44f2,0x102c0a798e220cc436480a9ce7104a102427404e404360df826c00880),
(0x1a6e24b127809de3a4f3,0x1970656702412283a016f62f404ac813e385a27bc1c90a43063e0fc426b84d80),
(0x1a6e6b224b56fc9669a0,0xd641671c3d06f62064e6b80880),
(0x1a6e24b0139acab4049656b09322fa99c,0x10e03592520607cc9f14eb0334264883f8bd0185a30c00ae8891116a535c05180c50),
(0xd37125809d5e735b,0x24307960ba41660b5914384a40ccd0ae324be6e481c884ec07c62b5c8451bd517ae0e6c19590e9104a021cccb895d13e6493c5ef04011754080c84888b529b0135c1fd008807e2028c06282960)]
private def learned11 : Array (Nat × Nat) := #[
(0x69b892c04eaf3,0x6b2007cc52942407ca2b0cd5e819a15c64f8c5889ad727aa2f5c1cd821e22b26eac20103c3074010245e204ed041a27cc9278bde075402d4a008a0329ae0aa426c03fa09b80a581f880c50),
(0x91c027125abc893495a,0xe301ef314a50901f28ac3322013a06048bc4053c265c83e8cd705520df81f884dc0),
(0xd37013892c934f1d,0x7120cc8d9490c319c443405e90438029e61988bc118036de290cc698343072400b88f704e949d401f451b109a1554306844888b520ea30104c5106a17fe1004501908737960b305088ad7273603a44128409080433bc27204ee09ae0a581bf04d807e210fc04403fa0552028c06284dc0),
(0x69b809c49649a,0x1500cc0e1444b014f2438102c0e314f0004a021ce04840219de13901550cee012222d49bf04d809ae022005180c50),
(0x34dc04e24b,0x68018627a40ca421c0037329e684443312d7248a4054c19139b065647b846c88e9128420940cb89c611c42dec604843d07a02e8040c996a285a256409f1b9119e201a85ff821b080233b810194e4052c0df826c04d707f402201f883f00),
(0xd371252bcc92b35b,0x1e681f1328427a0035092f27bc0ffc1eb8168021223a45ea04e4052c0df81f903fa0),
(0x69b8929e391be,0x1f1079a07a004c912f20d42f5c1ef03ff043c49a0a0c840207860e802048cf300a029180e304e405520a581bf03fa07e20fc826b82060),
(0xd379d089b0d666b0,0x1280f881f303d0093c67203aa016a4f34059886a17fe03bc5f8829605520df81f900c50),
(0x34dc49499c,0x4384090438300844b1a9e055421f45ef0cf505d024bc9eb820111de22f08528c0b09e807b8c4888b5264e41d80d698ff29c8022026b837e09b80aa41fd03f107e4081805180c50),
(0x1a6e24a,0x2e305d0497ccf993e3149e2f545ef007d053c64bca0103d70812245401112cc35000f805c884f601922f2c49509b811fe4ea805a907609c8136014b04dc06fc135c1f882a907e404cc1fd00c50),
(0x34dd5e75a056b1bc9efa99c,0x21c04ea418cc87981b10ae41fc5e80c2d186000a044888b529ae0aac05180c50),
(0x69babccd5f35b,0x43809d485b1aef34be6e4427c0002105027d0622897c2368221ce1d83d4012222d48eb13d513744498a790cf709ae1360003008805520a5805180c50),
(0x34dd5e66af,0x360dd0834080214f427d062288b22622700820003c3081233e41ea89ba224c4758a790cf70556136000304dc07e2135c15482960),
(0x1a6ead5,0x102420108e9343c135c1fd02a90),
(0x1a6f59d,0x7de0f684a79ce3238042844c31914153c22c8a01040009c804988d094f219ee01f467d0bd709f60df826c020607e2135c26e02960),
(0xd37,0x164802e230866184e0014f27de2f6867190a1122826d060484fc09f42f5c27d81a1224c53c867b84e407a802d4a1f837e09b0081814b00c50),
(0x135a,0x8b815484fd0),
(0x159d,0x44c21484fe0),
(0xd5a,0x21d84fe0),
(0x159f,0xe2c26f04fe0),
(0x236abc8928f18,0x174819a14866b5c8d103ec0858004cd5510f0240a2a30c1813ad072407b81520359138c2ba013f88a523e6455493588af35aa02b8a228948135a62e409a09ba23ba2610cc30c3c038004c05e9811410d42ffc2008cd8052c10a41bf04fd0552135c21f82060),
(0x8da49438ccd75e3a6b1,0x87210680f4836635fa620093f14e015ae429c8d083da006053840bc81552394497ccf990af375a0e481c882d5029027b80d698b9026827744c2198618780f4c08a086a17fe10045bf04d809fa0a58154844009ae10fc21482060),
(0x23691beafa027047126896c6af,0x40036625ae497cc9a0cd80),
(0x4717ac2cd804e49a04d0a6ab7cad5,0xbe836233f06dd8542989b20786324147082213d8336409982a90),
(0x8daaf224a009cd5e99d,0x5301721bcb16a013801aa82db26646c0850889f21a082b5c92f09d103362e481c8836511b80f180618a362134306861c915b2a0607186058bb715ea2fbc0a79d02026821a85ff8401155213f428084d707e00a581bf04d80),
(0x46d579125004e6af,0x1dc815505ae05f490881cc3604464cc658d06026829204350bff080230501b288c3146c426860d0c3922b6540c0e30c0b176e2bd45f7814f3a040aa426b84d806fc13f414b02ab0),
(0x45892526b2471abeabdeb7c99c,0x2fa0730cc998cb1),
(0x236abc8928027,0xa0a0eb41c903910a1005549009bd71a0e092060a0365118628d884d0a6a178c106861c915b2a0607186058bb717de053cd7a8d0209ae0aa41fd04fd06fc0fec26c02ab0),
(0x11b55e4494,0x75a032c018029917b442844d09509065a106861c915b2a0607185db8c0b17de0bd44a79d020228335c154829606fc13f426c02060),
(0x133957d0131c5d5ac6ae,0x1ec837c04c22d3460401cd27ae268495482960),
(0x22c6afb35901323415ee24a,0x1f40011000a070457b005d14c2535c04402a90),
(0x9ab35d78f8e709ae24f,0x7e02a702aa51109bf04d70)]
private def learned12 : Array (Nat × Nat) := #[
(0x5791256afb35d9ac809a2b06b0,0x5080ad1a1a02802028b4d25060df046003d91a180cb41f7814f3186223c8e01248181e2e4454009a12626271051b109a1554335c1f882a906fc136014b02ab0),
(0x11b55e557d9aecd6404d158,0x3e8037a004409b89c112aa543042e8999285c2f640c3050e020627e451b131311342aa852409c41a14135c04402a907e613601bf02ab0),
(0x236abcaafb159,0xc3015b035a133461c8813040c0df826c04290),
(0x4ce3d6126c8d058b9ac5eba59d,0x26835210246b60c4f825c261c41e0808885c17d00f8408583f101100aa426b83f30),
(0x1338f5849b2340494b1735891c5abaf5d,0x57004f835205be44688c411bd14a8544408189f917c803fc5f982a90),
(0x46d4ce3d6126c8d012556f962e6b1,0x3e800f009500ea8222126e1448028897c23ba30f008580ff19ae0fc41f985000),
(0x24d91a004a37909b4dee59d,0x7ae102052f1a3013e40a2884811c1002221705f403e107e2022015484d70),
(0x46d57955f66bb359,0x3e40420918130d15ec21188028a542a2805f40c99aa70186237004793651a260b400aa942e17c803fc4270a031626343c4e20a48181e2e445400d0a01e068d884d0aaa1a200fcc1bf04d705520fc426c02ab0),
(0x11b55e5358,0x87806e84e0037205ea6aa427e837e0),
(0xaf2238ce80b386f3,0x5281c6217065c4e6b82060),
(0x6b124789c4d6c490,0xba015c25be4f641f202a90),
(0x5792d64d6247178c123d1e659c,0x9d405292c6326a7460029127b0a2e10b866b82060),
(0x2d65e308d004709504d8271,0x2e8014896c13db1),
(0x236abc9e308d0,0x7be0a848ba13601024282c0e308a5217069ec68d030e2602004442e0be807c214642170897130c07e44e4090b07222a004a60c0f1a1410480ee895b0872306828a93b71a2c0aa426b820601100fcc1bf03f10),
(0x11b55e4f18,0xba03df03e242cc540806a125e4ffc025042501de22944e311a523dc671c0d69d1b07582e285c88a801a14104821e015b0872306828a93b71a2c0aa414b037e07e20fc826b82060),
(0x358bc751a048f4799ad8052271,0x7c20b1802e051805b0135c04402a90),
(0x4ce3c58d6247178e923cd6c029,0x1207c2082c0b883401a3a042c04b89f913dc335c1f9837e0),
(0xd62f1d46823cc49426d,0x7d00b1800882df161c135c04402a90),
(0x2671e2c6b1238bc7491e6b6,0xba051e0a3e0f6404b89f913dc2df81f982a90),
(0x115f68e923d1b259c,0x3eb025040c4db213f30),
(0x8daaf2,0x4160048da00b6004122a845f403e10a4210c49ef9520030c072048581ee11c42718605894f3a3807744ad8387287230682090515276e34581c88a801a14086c15484d707e60df826c03f10),
(0x2368128052ad5,0x2b02303374302009982a90),
(0x8da26b247bc580b4029,0x52600f44b8012715800224a6681e9172825549dd08ae26fe49789eb85230024664069103e4085c2e44410085c1884136026b84fd055202201f802060),
(0x6b067c923e37cf162ce00a0d5c24e89d4561eb95be,0x65039a2a10186913b221020d0d7a082b325c2bc091c122b34b069f408f120212ba0c18da2917d03d221a842c8c2e172220804f40b2723bc50201eb8bd908342fe81f982a909ae0fc014b01330),
(0xcf9247c6f8b3826f013a2c62fb35c,0x5f603c853c025116c86e040348bac036a424cddb83d3188413f81f984fd0),
(0x35833e491f1be78b16700506ae12744eab7caf7,0x26685252728264ccb31b91104022789e989de28100f5c5ec84d805520e6426b83f00),
(0x11b59f24d5247c6f9e2c59c57b80a2b7c6ae,0xa4e10d482709de24c210201eb89901a440f6415482060),
(0x8dacf926a923e37cf162ce2bdc0515be,0xae8202368a44784a48a7d199a095891c0b9417c620ac9dd0bd511c426e889c952803d221a842c8bd9072220805d789e81320348815584d807e60aa4221020609ae0fc014b01330),
(0x46d468135491f1be78b16715ee028,0x29301de24c20f8c6040228115c08d88aa8bf90a520d8042c89901a44059090b93d9085c33f426c04d705520fcc09982060),
(0x6ae24a347526e99c56c56fa2bcf16,0xcb07282f604d919cd234e4194a22806e145e07a454b03fa0),
(0x2756a9aba2fa49468ea4dc49649b,0x33c1421ab530ca67345ec00cb283430e4a95801c36e2499cc6e8adb236a245886f12f021be4ff812d993e3722253c8130bfa06fc135c27e84d80),
(0x56a9ab892849b68ea4dc04f17d,0x3fc035852c11ee2f4c06f10df27222df826b83fa0)]
private def learned13 : Array (Nat × Nat) := #[
(0x2b54d5c49424db47526e027,0x28f00c0269c97c8c4507fc28bc074152b30386dc489f18ff005241ac032929310dc27a461c8c1a0728037456d90cb376e2bd45f1852d07a6100452d991621be4e445cc829609ae0df81fd04fd0),
(0x2671a2e9372399bc895d17c,0x45e10e45f58c1a07fc232cc760af517de0f8c1bf04fd0),
(0x2b54d5c494258126da3a937,0x7b0032c8e6942c10ca4298d5a82db27fc01888da8826129e54bc0490c4512c627588d111a12a5c037888b10df27222fe826b84fd06fc136015482960),
(0x1aba2b357d,0x440045840980bf17f4110821484d80),
(0x9d01b48d5cd1c,0x2941101a7821e6335c1fd04420),
(0xad52582b60eb2026,0x4900a602c6268895482960),
(0x24755f53386ae68cbc62b7c6f2,0x69a0df04e6920500ca43c0d5a827f105021889358d3117f40df826c02960),
(0x15aa4940139ab8de6f17,0x31414b8c3b81871a64076c8350bff08022804d5484fd07f4110814b037e0),
(0x2b5492957d4ce009d5e717d,0x27c0dc419c007c16d226e44e691f730ca4d144370a3e23d234d429a00ff00d6055487b89b5129e457c1e9825b32ba34c44f9909c11bc437ca9901db20d42ffc10099ba149e2f782008cd707f40df827e84d805520a5822102060),
(0x15aa494abea67004eaf3,0x6e204f8c718960041425f44ab11cc36ec2fb460a026533bc0a648aa953513ca232c5db8b2d04500bd45f783e30a6c08d8a9888d22374293c5ef020132be10202008a5b39ae0df827e84d802660aa414b03fa0),
(0x91d57d4ce1ac5e2ef19,0x626137cc658af511e06df827e84d80),
(0x13a024a45708e6936,0xaa8205276e2a64d8914d70),
(0x9d026715e48d1,0x71805291ee335a735c1bf02060),
(0x4e8092957d4ce34f04d86b1013926cde4f17,0xcf016b365e6dc493398dd112624f8c580154164c308008603aa019654e413f8a09075829ac53d838a154c44c069c00f037a60ffc0b2153a07bc300466b84fd052c0df826c03f30),
(0x9d01252afa0275792341340f16,0xe306ec24dc5b8881532aa4bc85138128176e22a480980bf11224e185551236242e535c26e844207e610a426c00a30),
(0xad524a55f53386af,0x33c05acd979b7124ce63744498bac130e2e28553153b1a7003c0e9e013e31fe0590a9d03de104404981279134186806e81009bd300d42ffc2008a5b39ae13f41bf04d807e60aa414b03fa0),
(0x56a9252afa99c,0x86018a219654c0a9c80f0305031144eb11a12a6e3030291024f1a6234c821e0d3d0402676c8350bff080233f4154837e09b00a5822103fa0),
(0x2b5493409a14d1b519eef17,0x1a10a0aaa7c9350a36278c1050102841a10ee43c0e1c910c22aa4830900989b219200884f60a9607f6136027e837e055204cc1fd04d70),
(0x92809a126bc5a2bb158,0x51c0dc83dd12dc479c5429a3f13ac111401400d309b2110014b03f10),
(0x9d012681340ae126bc58de4027,0x9d405290ea30b068d0542983c39ae136410301330),
(0x2b5492899d,0x1803ec21422688aa08445134e305821603940a6215000f48d3f01a4455489a10c904184a38411098a275a0e481c88201322821a85ff840115520a5809984d709fa0df810303fa0),
(0x15aa99c37945662be026,0x4ea02948879c3521c054ccdff03eb222c50b006f95310a6406e869101262402702006a84d707f40aa414b037e0),
(0x2b55338f16013abce77ef1d,0xdc409f1a3313de08d0501926533bc043c4af840809ae0fc415483fa0),
(0xad54ce3c58de46ae,0x16011a093e24ca67780b50c35068c029413a95440038245886f915b1a6410f0500995f0810096cc6a8543045e40a090303f009ae0fe81bf02a90),
(0x99c69e1bc8ded15f138809cd6eb59,0x16201f8d361b7120c060bc4558c01127c680c87f852127d02a840c5020900d4272050b91ee14ea29e0605894f30a430c49ef90d509ae0e641f882a9052c0fcc1bf04d80),
(0x56aa671e2c6f2,0xff035a080c409853e299a30486a30200237415142a18340045e44b4414125b340c0df81f8842909b00a5815483fa0),
(0x92a2b357d,0x35a03fc80984cd140c0df821484d80),
(0x1eb253b37980a04de25a,0x5041607b60a8498082a90),
(0xf167aca34091f1be56a809d16246d,0xb40d1c86f12ff17b6437c805087e14ba0f8c4b68958257c74a844f13e81a920d8069189901374348810b91c817a62f900a60a5b3a8e0e44410084e17422fe81cc84d7040c0aa41f803f30),
(0xf5967b923e37c8b146cc57ebc059c,0x3e012e99662a4262789e98b990),
(0x1359b413391be3799ac4daa59d,0x4160048ce30b6007bc2a8443c13e807c20aa41f884d70),
(0x1ef86f8,0x100060)]
private def learned14 : Array (Nat × Nat) := #[
(0x4b428f,0x4415480880),
(0x4566afb13a,0x984290),
(0x15f08b0,0xd82ab0),
(0x1a7a8dc,0xf00880),
(0x93448f,0x1003f00),
(0x2b549344af,0x1102a90),
(0x1efccf8,0x1181330),
(0x1278939,0x1783990),
(0xd5c06c,0x1f81330),
(0x1ab08d6,0x2303f30),
(0x15ec8b0,0x2382ab0),
(0x12c92b3a1,0x2503f10),
(0x135404e24f,0x2702a90),
(0x22b4b16,0x2784ff0),
(0x9289282f3,0x2802060),
(0x93699d,0x1c884d70),
(0xd5c26c,0x2b01330),
(0x44ec9344f3,0x2c02060),
(0xda26b0,0x2c81330),
(0x24e53417c1,0x3003990),
(0x2671abaad7,0x3283fa0),
(0x1a308d2,0x3483f30),
(0xda046e,0x3502960),
(0x11a48d1,0x35837e0),
(0x13699d,0x1c904d70),
(0x91c48d,0x3b03fa0),
(0x1b51e2e6f3,0x3b84fd0),
(0x9acd2a25a,0x3c03f10),
(0x34f53413c1,0x4080880),
(0x24da6b8add,0x4683fa0),
(0x2b5495e24d,0x4902a90),
(0x33e5efb35c,0x4984fd0)]
private def learned15 : Array (Nat × Nat) := #[
(0x3c5d1a315b,0x4b037e0),
(0x1628af3,0x4e02060),
(0x1254b38939,0x4f03990),
(0x4e8237f13a,0x5284d70),
(0x15a935c,0x5704fd0),
(0x11be7426d5,0x5982a90),
(0x1bce276471,0x5c02060),
(0x52026,0x5e82960),
(0x4566afad17,0x5f84d80),
(0x1ac55e68d2,0x6083f30),
(0x95c24c,0x6481330),
(0x2274314,0x6684290),
(0xd6446c,0x6802960),
(0x19ec6ae,0x6901330),
(0x1ebccf6,0x6a01330),
(0x2671a3aad3,0x6f83fa0),
(0x92c92a939,0x7283a70),
(0x19f02ae,0x7301330),
(0x1abc8d6,0x7583f30),
(0x2742695,0x3bc1f903f10),
(0x1e2f15d,0x3c026c037e0),
(0x9ca6e255,0x7904fe0),
(0x26811badbf,0x7d04d70),
(0x2b544b42af,0x8002a90),
(0x126e695,0x42427f03f20),
(0x11a026a,0x8583f30),
(0x26b06d4,0x8604fd0),
(0x9284d1,0x4501bf02060),
(0xd34695,0x8a83f10),
(0x1acd6328d8,0x8b83f30),
(0x1acd1acb17,0x8d03f30),
(0x8d8026,0x9302960)]
private def learned16 : Array (Nat × Nat) := #[
(0x1a2c8d2,0x9403f30),
(0x1a3c8d2,0x9583f30),
(0x55c02c,0x9881330),
(0x274313b,0x4c81bf02060),
(0x16308b2,0xa482ab0),
(0xa744d5,0xa602a90),
(0x22faf19,0x53c26c037e0),
(0x4e826bb5bf,0xaa84d70),
(0x167123a693,0xad03f20),
(0x19f08d0,0xb203f30),
(0x1254096937,0xb404fe0),
(0x1b429a0,0xb503f00),
(0x15a8ad3,0xb804420),
(0x274208f,0x1dc82a90),
(0x1b548de49a,0xc502a90),
(0x11a28b0,0xc603fa0),
(0x2bccd626d4,0xc702060),
(0x2bcc8da6b1,0xc802060),
(0x45fefc33c0,0xca84dd0),
(0xd2a049,0x6701f883f20),
(0x8e4026,0xd082960),
(0x8ec026,0xd102960),
(0x1ac55e713b,0xd202060),
(0xdec470,0xd382960),
(0x22768d1,0x6b41bf02060),
(0x92c92a937,0xda04fe0),
(0x34662fb35c,0xda84fd0),
(0x2b548da6af,0xdd02a90),
(0x11a248f,0x71c103037e0),
(0x11a06d1,0xe403f30),
(0x27429a0,0xe583f10),
(0x13408f,0xe883f00)]
private def learned17 : Array (Nat × Nat) := #[
(0x8e0026,0xeb02960),
(0x123d1a713b,0xec84420),
(0x1afc8d8,0xed03f30),
(0x12508de6d3,0xed84420),
(0x1634adb,0xf084430),
(0x1272695,0x1e403f20),
(0x1674ad5,0xf602a90),
(0x2671e3a8d1,0xf7037e0),
(0x11606b1,0xff02ab0),
(0xac55e6254,0xff82060),
(0xd6c46c,0x10002960),
(0x2742ad5,0x8041fd02a90),
(0x9c496495,0x10183f10),
(0xda935c,0x10604fd0),
(0x19ec8d0,0x10b83f30),
(0x2276ad3,0x88022103fa0),
(0x234e27608f,0x11384420),
(0x3565270ad7,0x11883fa0),
(0x55f59eef59,0x11b04d80),
(0xda4693,0x11c03f30),
(0x91e24b,0x1ec82a90),
(0xd6046c,0x12782960),
(0x2b662b0916,0x12c03fa0),
(0x133a69b,0x1f003f20),
(0xb3a05b,0x1f084d70),
(0x2bcd5a8f17,0x13204fd0),
(0x91e04b,0x1f202a90),
(0x934495,0x14003f10),
(0x125409603a,0x14183f10),
(0x4b659d,0x1f404d70),
(0x1b544de25a,0x15082a90),
(0x56f9e3ed5c,0x153837e0)]
private def learned18 : Array (Nat × Nat) := #[
(0xd286d1,0x1ff837e0),
(0x7639d,0x20284d70),
(0x1e2d15a,0x16b04ff0),
(0x24de6bb5bf,0x16d84d70),
(0x1accda8b17,0x16f04fd0),
(0x45f5632ada,0x17184d80),
(0x2bcde3aada,0x17784d80),
(0x456677d57f,0x17904dd0),
(0x26b0f19,0xbd427e837e0),
(0x9bcda6254,0x17d84420),
(0x45755b4b17,0x17e84d80),
(0x1e2ed16,0x187837e0),
(0x3c5d26c8d1,0x189837e0),
(0x277ed3d,0x20f84d70),
(0xda246f,0x213837e0),
(0x3475b411bf,0x1a304d70),
(0x22b2f17,0x21c837e0),
(0x24f677e9a0,0x1b884d70),
(0x26b0ad4,0x1b904fd0),
(0x2be55b4f7d,0x1ba04d80),
(0x2ce3d659ef13a458ce8091f15f,0x5fe00286ad023024c209d40fd0b7f02da30d80879d8e1b3e14881b215b804ba10c407c0d4b32e470480f48dde08340fe46e01571174237082e4055d0aa42598ab803d31),
(0x1671eb2cf789d22c674048f,0x18843125f216e04fe1d9f17c6256015f18e825362e1c2f1058014a841444b315bf0ae00f4c5e883f91824177820d05c02),
(0x92d5e646c,0x4010b740f78ac685c31),
(0x8da494125809deb2ad5,0x2f90ac203a089f1beb1b380ff860b128f136420a4ad28d62088a01b86a381e91bbc0458a0d03f91afa14f869905420b5216e46008db10ac815806cf85220),
(0x11bc4960272ce2b5127a6d5,0x5df027c6178ace01193),
(0x2bcc4960274589bc9a3a49b,0x2ee82752b32243cc9f1d5d0),
(0x57992c004e4af89d1bc9efaada,0x166c16b857121da09d4af095d41),
(0x46d24a092c04ef59,0x57104f056b06f3893e34be17a02a689f4188a369421a916d1ab00ee81ea8bd70736179420605b10ac815806cf85220),
(0x26715a4f588becefa781159,0x2c4168087b93562b1c17542bb03941),
(0x1ac9338ad27ac26826b2f1678c2b722bad3d,0xce80cf1b242dc0da28a3e22ba37a82c2056a0bb635442d60be31),
(0x8da494013926d5a424b,0x16f82c7054f0aec0b5c0ae9080068a41bcac905df2354495882f15eb06a827a44901be31b2a032c5579bd51b8e15c82f00bd7073614f8ed60dcb072824f8c8f8de903e655bc691055d0),
(0x46d24a009c9371be,0x12305b51ab803fcaf6057d04f02f4c2d885640ac0367c291055d0)]
private def learned19 : Array (Nat × Nat) := #[
(0x48e359267237e24a,0xf5c0979db905d015c485e15a6164e43fcab3840b0),
(0x236925004e49b,0xa7c16685ca0dec1bd217b82f6855d07a607ccab78d220),
(0x8da6b2013926aafaad4,0xb360b5c2ca919a03d24a406ec115d1a9e574c5fa8be31ba0097cdea8dc707ae0e6c2dd859c2ac815806cf85220),
(0x236925004f57d,0x14f82a105f003e655bc69105ef0),
(0x11b4928027,0xdfc09793ba07ae154cabc092a1bd24e502f885ef0b3e14882b383d30),
(0x2369250934ad4,0xfb02220c2c0ae2553c53a93f51ba820a092f9dc707ae14882d188a11b1211146d70df20),
(0x1250de4ad5,0x41a0bbc34f86a38d420),
(0x2bcc8ee24f3792b5133957c,0x13a8571121e70d4a22155807d84ee821603940),
(0x8da494,0x17542ed88f521ae37002a80dbc186a16982a785f50a9a35740fa092d105057cc5ea8dc70be811144508dae1b4637c82c485220),
(0x579ab52afa6f2,0xbaa176c47a90d71b8015406de0c350b4c15346a781f4125a20a0ae383d51),
(0x8daad456d89ac91e59d,0x1e803a834902e58dc60b3e0f5c2e385220),
(0x236ab52afb13b,0x5d80f402c0040443e48ae811e114e2d1493e899a1b24170412b102b275e37e020e8daf1b9009c82a408ff1ab416e84f48dae0b0e16542ba03f52b4c16446b205601b3e103c6ae85c91bec0e6c2b905c707c62f546fb85220),
(0x12566baf16379b45d1a048e,0x14981e9148436542d70c252b7443fc2ae85c91),
(0x11b5e2caf7468123e37c026,0x54e0b962704695105d1aea303c6fb05c20),
(0x8daf16135923cd6659d,0x65007a058085240b9637182cf856f1a44164c6078df60),
(0x236bc5a2b0af767c89ac91f5be8df3474498b18,0x23c05d853e8ac00b8203e481595291bf8029c4cd095d068a56482b205601b3e14882078d5d0b9237d82e401e91),
(0x236ab52afa8d0,0x17e01d795d304ac37f4139055a0bf603886b88d95085c37e82c38597181e37d81cd85720b8e0f8c6fb803d1b34030c4bd0d4f2bf20f546cf85220),
(0x11b55a957d,0x7c40f403cd025e55cc2ac94250b2a47a49499daa0aca37f801e8d4f2bf215902b00d9f0aba17246fb059a07ae15c82e385220),
(0x4955691abe2fa75903689b62748d1,0x17018843885770da31b9e15c46dd15ca0ab204bc0c180f72b5415946ae85c91),
(0x11b55a848e,0x1ee005c52108c421c437d4ee785711b4622846e504252b7442b446000ff0aba17246d2816d1c0010d4aac037f06400ee81ca059f085817fc1f18bd51a440f5c2cd05f60),
(0x8daad4,0x2a482750b962d806b88de3646050b86e406010b7838000879c36086a4dfc1900558077410b01ca05ff07c62f545eb859a0ac0367c291055d0b92364c6078df60),
(0x236a34091f57c,0x5de0a9510681ca02610ae230d48ef15c2081014882dc8e020),
(0x236923eafaf17,0x29303e3110677582e580cb2b9807942b413d61b5209841b00d231b9015806cf82750ae230d4adc890f33bc570820406020aba17246fb05220),
(0x11b51a048f,0x7a42ca83453b7605746e615fc1b9634a8b0200c31b8014c4701857116c030d4a9189de264e57202e105601b3e14882078d5d0b9237d82dc8c080af636a430105870),
(0x46d468456237c8b1,0x17803fe0508507849d909435a866f0872095d068a4c18cf48d950ad6250c41a1b1b1ac435f44e688de154623dc9210a3717c629d415f19e5321e70d4ab205601b3e14882ae85c91b7230202ab03d61b5218082d3857e0b5c36e887f85cf0b94030030285f60),
(0x46d46855f637cf16,0x17803fe0508507849d909435a866f0872095d068a4c18cf48d950ad635884a189cd10686c6c5518d7d11ee400c6ba0a42146e2f8c6a382281ac815806cf85220aba17246dc8d5607ac369c2d70dcf0b9403002e0057b1ad8258c4700e060a6236a420405ba21fe18142fb06020),
(0x46d46855f637d5be,0x1c03fe10a843b06e68a3237de15886eb0d941a1634d0902855d0b9236e46d10d8201bc4c688019c170bb2181c2d3856c12c6238070305311b52102030105ae1b7443fc30285f60),
(0x236a342afb1be,0x3e30bac16a05db85951c100378a0b85d90c0e16e46d486020b4e03fc30285f60),
(0x11b51a157d,0xb2a14d06d400de2ae856f42ca0571081618242ae85c91b7236a430105ae1b7443fc30285f60),
(0x8da8d0,0x7fc0be40fe1d3321624f8c4700b18236c65985d189581bae0974d3c057d122c35c46fd15741a8e00a4aef03d00b7e10b020d03f917a20e5030503601b9e16b86ba8dca0afc16e886000ff0c0a15806cf85220aba17246fb05b9181015ec6d486020),
(0x8db57c,0x5cb042015c05ae816602fa04dc1fc8b94086e16d06af059d0452782c2ae85c91bec15ec6d486020),
(0x11b6b7c939,0x3600a4637306cc0d6823ca07a41a2995d16504c0419395cb1afc55c06b78d601b3e14882c98c0f181015782ce82750b6a35742e48df60ae2369870585b91a6238302d486020)]
private def learned20 : Array (Nat × Nat) := #[
(0x11b6b7c25a,0x3ca16600f48523268a6d800ae8dd726504c9c980811f0ade35806cf8593181e30202af05311c1809e02be88de11ee4f8c55f1e0d0b3a14882b28da90aba17246fb05711b4c382c2dc8e020),
(0x11b6b7c24a,0x5741a29202364e55742e48c080abc04784f48dda210657d81e802350a6238301eb0da90c04182c2e5860e0),
(0x8db5be,0x1bc0b9e0390526015d068a4b5011b8dae1b74583c0f48dda2106572c30703d0081016c85fc0d5604ea16d46b88da61b7235340d29e0b0aba17246fb03d61a6238302d486020),
(0x15e646d,0x13c057d1bae23785b00d8301ee548c53983e31b30369c9288dd6002c0edc2ca8e10076a04fc6b88db51b5416986b28e0b0b5216e4701055d0b9237d82b00d9f0),
(0x46d,0x30885220),
(0x6b2,0x2bd06120),
(0x6b6,0x2dc06120),
(0x6b0,0x2e186120),
(0x26,0x2c686120),
(0x8b0,0x2db06150),
(0x6ae,0x21e06150),
(0x56fd338937,0xb2e15b4a9d03ac1ae62e286b205880bac0f786e705d1119656181fc86150),
(0x56fc92a8d0,0x1d603813ada2edc2ca8c2e11fe365c6dd0e190aba172470b86160),
(0x2b7e495,0x76a04fc40b1d711b2a36045ef12aa0bb456d46d30e1a0c3215206ae85ba1b922fe430a86160),
(0x2b7e936,0x2a01982ca05da020250e05550bd21a9e55cc2c8859b0b2a4edc58913f907bc35902e704011c36185830986150),
(0x15bf,0x2a105721c32374470e061b0),
(0x135c,0x1e8061d0),
(0xd293a1,0x55416086a792d0182437481ef8d730b220f786b205ce0c3a184c30a06150),
(0x24deafa99c,0x5cb0b0a220c1d9853e26fa17802eb00cb27bc361830f06150),
(0x24dd1a157d,0xa9e157c955120f0b042dd856808153ba416b42ce15661aba38802e003de1ac817382c305bc1c3a185830986150),
(0x49ba341ebe24b,0x8c807e0b96177c48f893e31ba36f06ce03df282418842b205ce0b0c185830a061e0),
(0x24dd1a113a,0x8241a005cc1a98772c6f1b0ff1c4403e04b91d711c3e16f06c38394070e4e186ef041a07bc35742ce03df282418842b205ce0b0c185430b86140),
(0xda026b36abc5a27659d,0x80e0048da00b60041237306e58dc60),
(0x126e8d0,0xca00f72b4a3638222826c0038551c07c15610bbe3798b11093e31fe16c41e981193ae05890311855d070c2e1cace05de01562f7ca0d0412072818842c380dd17bc35902e705860c2c185030a861e0),
(0x937,0x55415b8aa7955b182437481ef8d9c2aba34e8ad30e250c3e15901ef0dce0b0c184c30a06150),
(0x6d4,0x55f046824f880a9d3c1b7c16982c88d8e0b74153c2bb0548255456085680c121ba40f7c6cf16160c3a184c30a06150),
(0x4682bc9e2d57d,0x14f009f1dba0a9056702b98d640b560aa8b0b06270),
(0x2340b3915f57b3d64dee939,0x3dc136058e01f0407083f1d610bbe24f8cca08ff0b620f4c2b815551b7835742ce01193ac816ac30b06270),
(0x59c89dc57d1b248f,0x10742d78d213),
(0x4681672276f16,0x22285470b4a1798b148d55115630046dd00ff0c5410c4a0903940c500e185c3955d0b3815902d585a41c4e185830a06150),
(0x2340b3913b,0xc401c058b046470e02eb0d94154c2ad4d67958f1ac637346d78a5431fe36e8600858c14b80b4020d0d820bbc38ac2d20d731ac816ac309861d0c2c189830a86270),
(0x2340b38f17,0xc401c058b046470e02eb0d94154c2ad4d67958f1ac637345b2125431fe36e8600858c14b80388568041708342794ac105d90bbc35c471605731ac816ac309861d0c2c189830b86270)]
private def learned21 : Array (Nat × Nat) := #[
(0x2340b3824a,0xb600a10818919e27dc28acee2111e224836405930a543868155c2cd0aa31068638821180f726c86f78abb83e31c5055205140b941bc6a3fc6cb8dbc1b0e15742ce0571160c67a471685731ac816ac31606170c301854313861d0),
(0x11a059c,0x177c2aa887e115623e060901723c500e185c39401127c77906dd062e0c5a18b008c9dbc1b3815cc6b205ab0c28185830906270),
(0x8d0,0x15302b88b401c4836085680a5c341235a46e60dcb1c5e15742b98d9c0ac816ac2c386150c4e187431306130),
(0x8d2,0x2b286300),
(0x113b,0x2d306300),
(0x48f,0x2d506300),
(0xf17,0x176831306300),
(0x314,0x2bc86320),
(0x48d,0x2b386330),
(0x115c,0x7a430e86340),
(0x15e4694,0xaba167029d15640c3e173831386300),
(0xaf2,0x2e2853a2b14360471c06300),
(0x694,0xf7830a86390),
(0x13a1,0x2c0863a0),
(0x69a,0x2c5063a0),
(0x939,0x2d9863a0),
(0x49,0x2d0863a0),
(0x11bf,0x15c4319063b0),
(0x15c1,0x60c18c831b863b0),
(0x99d,0x2e2863c0),
(0xf19,0x57c18e430b863d0),
(0xd17,0x52618c431b86410),
(0x117c,0x1f186420),
(0x928da059d,0x590003a36142da0d9a16bc20f40db854817282598c9b8229308257306e58dc6068a4c9cb1a86430c7a185c30e86410c60189c31b86360),
(0x2ce45605662ae,0x4dc03e49d60308134a76402bf8e150c6e18f832086300),
(0x928b39158,0x58a070cd751d541b2c28d4ee2127d023c44907230229385e05e841e81b705964d1499396400c7e18c031b86410c84190c31b06330),
(0x4946d0,0x5840434acb01851278022c4430b2612e4708014d90410af828a489b8dbf02cc50481e883940a9e391c322812f21fc585032206390c7e18c831d86270c681904318061d0c7a185c31986180),
(0x49459c,0x1610596021a44f00c28886111625c8d5c129b280c15f051491371b7e0598a0903d10728153c72380fe2bb8192030a06440c7e18e4319063b0c7c18d032086300c3a18f430b86330),
(0x494af6,0x80c0ae0d14908b026e377032405b72602172c7248593179626e071f06410c60187431c86330),
(0x24a,0xb2000746c285b41b342d7841e81b70a902e504b31e4a0b9637183248345264e58d4321863d0c2e190431b86360),
(0x0,0xbc8184832586390)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12,learned13,learned14,learned15,learned16,learned17,learned18,learned19,learned20,learned21]
private def unpackLiterals : Nat → Nat → Clause
  | 0, _ => (0, 0)
  | fuel+1, w =>
    if w = 0 then (0, 0) else
    let c := w % 8192
    addLiteral ((c - 2)/2) (c % 2 == 1) (unpackLiterals fuel (w >>> 13))

private def premiseWord (i : Nat) : Nat :=
  (premiseWords[i/32]! >>> (32 * (i%32))) % 2^32

private def learnedWords (i : Nat) : Nat × Nat :=
  let k := i - premiseCount
  (learned[k/32]!)[k%32]!

private def database (i : Nat) : Clause :=
  if i < premiseCount then ofLiterals (premise (premiseWord i))
  else unpackLiterals 150 (learnedWords i).1


private def exceptional : Array (Nat × Nat) := #[]

private def lookupUnit (j k : Nat) : Nat :=
  if j < premiseCount then ((premise (premiseWord j)).getD k (0,false)).1
  else (((learnedWords j).1 >>> (13*k)) % 8192 - 2) / 2

private def unpackHints : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, w =>
    if w = 0 then [] else
      let idx := (w >>> 4) % 2048 - 1
      let slot := w % 16
      let loc := if slot = 15 then exceptional[idx]! else (idx,slot)
      (loc.1,lookupUnit loc.1 loc.2) :: unpackHints fuel (w >>> 15)

private def hints (i : Nat) : List (Nat × Nat) := unpackHints 500 (learnedWords i).2

private def checkStep (i : Nat) : Bool :=
  let p := database i
  let parents := hints i
  parents.all (fun j => decide (j.1 < i)) && unitPropagate database (p.2, p.1) parents

private def checkWindow (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checkWindow start n && checkStep (start+n)

private theorem window_sound {start count : Nat} (checked : checkWindow start count = true)
    {i : Nat} (lo : start ≤ i) (hi : i < start+count) : checkStep i = true := by
  induction count with
  | zero => omega
  | succ n ih =>
    simp only [checkWindow, Bool.and_eq_true] at checked
    by_cases h : i = start+n
    · exact h.symm ▸ checked.2
    · exact ih checked.1 (by omega)

private theorem derived_sound {h : Coloring} (hp : Packet h) (ha : Anchors h) (hc : ¬ CupCap h)
    (checked : ∀ i, premiseCount ≤ i → i ≤ finalIndex → checkStep i = true) :
    ∀ i ≤ finalIndex, Holds (value h) (database i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hle
    by_cases hinput : i < premiseCount
    · simpa [database, hinput] using premise_sound hp ha hc (premiseWord i)
    · have chk := checked i (by omega) hle
      simp only [checkStep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
      apply rup_sound (hints := hints i) (database := database) ?_ chk.2
      intro j hj
      exact ih j.1 (chk.1 j hj) (by have := chk.1 j hj; omega)

set_option maxRecDepth 10000 in
private theorem block909 : checkWindow 909 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block973 : checkWindow 973 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1037 : checkWindow 1037 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1101 : checkWindow 1101 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1165 : checkWindow 1165 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1229 : checkWindow 1229 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1293 : checkWindow 1293 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1357 : checkWindow 1357 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1421 : checkWindow 1421 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1485 : checkWindow 1485 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1549 : checkWindow 1549 63 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h1229 : i < 1229
  ·
    by_cases h1037 : i < 1037
    ·
      by_cases h973 : i < 973
      ·
        exact window_sound block909 (by omega) (by omega)
      ·
        exact window_sound block973 (by omega) (by omega)
    ·
      by_cases h1101 : i < 1101
      ·
        exact window_sound block1037 (by omega) (by omega)
      ·
        by_cases h1165 : i < 1165
        ·
          exact window_sound block1101 (by omega) (by omega)
        ·
          exact window_sound block1165 (by omega) (by omega)
  ·
    by_cases h1421 : i < 1421
    ·
      by_cases h1293 : i < 1293
      ·
        exact window_sound block1229 (by omega) (by omega)
      ·
        by_cases h1357 : i < 1357
        ·
          exact window_sound block1293 (by omega) (by omega)
        ·
          exact window_sound block1357 (by omega) (by omega)
    ·
      by_cases h1485 : i < 1485
      ·
        exact window_sound block1421 (by omega) (by omega)
      ·
        by_cases h1549 : i < 1549
        ·
          exact window_sound block1485 (by omega) (by omega)
        ·
          exact window_sound block1549 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapBranch
open OMA.CupCapBranch in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro g hp hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9 hyp10 hyp11
  apply anchored hp
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> grind only
