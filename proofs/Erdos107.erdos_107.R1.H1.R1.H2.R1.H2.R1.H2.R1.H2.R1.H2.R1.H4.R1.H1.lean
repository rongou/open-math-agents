import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
  h 6 7 8 = true ∧ h 7 8 9 = true ∧ h 4 5 6 = false ∧ h 2 3 4 = true ∧ h 11 12 13 = true ∧ h 9 10 11 = true ∧ h 1 2 3 = false ∧ h 4 7 8 = false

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
  | 0 => [lit 6 7 8 true]
  | 1 => [lit 7 8 9 true]
  | 2 => [lit 4 5 6 false]
  | 3 => [lit 2 3 4 true]
  | 4 => [lit 11 12 13 true]
  | 17 => [lit 9 10 11 true]
  | 18 => [lit 1 2 3 false]
  | 19 => [lit 4 7 8 false]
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
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2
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

private def premiseCount : Nat := 1432
private def finalIndex : Nat := 2702
private def premiseWords : Array Nat := #[
0x1ae99c70173b5f0f150e860e1970ea8e0cae924f0a426e1000193069175b9d0f01db4ecd10e95a7012d75a4f1fdb060e01daa80d0018e6291970fccf01b6c84d01db90cd001b72c80852f62f128714101d48620e1b6f1c7012d0f64f0ca86e5001fb752d10847410190e420e1db7308e1b06420e0014e86916eb58901db90e8e,
0xcae944f0130ec6d172f9a900014c8471fd4862e0eca74501f950e6e000000001b52a86e1730facf173dbf0f0e42741012ae744f19750a8e12b0f64f12c8744f16e718301db59e90001d086701d950cd1f88620e1950fecf0130ca0d12d0744f16cb189014eb1890001d97070e8718301f48620e001b97461db79f100012864a,
0x174c4a12d0542f016ca64d10e89470172f58701db97f2f10e878300ca8f4700172c40d000a86480eca420e01fb96ad1fc8620e01b2c84d1db95f1010cb56900ca914700a6294101fdb8a8e1b0e7c50000ca869175078500012ea48001b94ca16cb9a901530f8cf01b6e84d12d4984f10e874300ecb56901fd8862e10c8764f,
0x1fda860e00190e670e86703001b7484d173098701538facf0172a40d1734984f001752e604286a0f01b96a8d1b52ca8e17519a700a48720f0eca842e1908620e152f9a90001db96a012a864d12f75a8f1fd94e6e01db2c4d12e714301db0ea8e173d9f0f12c918701948620e0130c42d01b950cd1970ca8e1b7d9f4f12ceb44f,
0xc4e762f1fdb942e01fb94cd174e987010863410001748671b7d9f0f01950ecd04286c0f1b951cf01fc6420e01fdb2ad1b2f1c7018eca86e0c4e742f01b970ad0010e8450863141001b7442d1538faaf170e78501d90860e16ae984f124e742f1fd4620e10b4964f1b751ccf01db8ecd174b189016b2fa8f0ca918700c50942f,
0x152e891b759d10018e864d1db9086e00152e8714d0984f000c842a150e7c5001fb8cad196ca86e00150e89001464270014ca8912d47a4f16ca9870150e642e01b7242d12d0b44f1f94862e01daa84d1fdb948e1d0e862e0000000401fdaecd1db74e8e01b74cad14eca86e1db91e901d931ef00174e64d1f08620e0428700f,
0x1752cad1d88620e170f58900172c84d0010e8691b95df101730f8cf1fdb946e0c4314101db9462e16d0f84f001fb9480a94fa6f001f50651294d64f16d0984f173b5d0f14e87a501d50860e012e864d01fd8ecd0012ca8b00a8420d1fdb882e152e9a700a4e922f01db2c2d0172a20d152f1a901b93df100e6430101fa6420e,
0x150ea86e16d8fa8f1db8e86e190e7c50150e420e012c864d001508690000000301fdb2cd0ca86e4f0ca912701f06420e14d87a4f12eb14901b90860e01dac84d001fd9471730784f00130caa12e8744f001b886901b74ecd1d90862e042a740f12d75aaf00150e670428720f1974620e1db9062e00172ca6001752aa1966420e,
0xc50962f1db7460e01f72cad001b95061fb8860e16b95a8f0130ea4d1b88620e1d06420e0172a42d001975070cb0964f0e87141001b6864d01b72cad01b970cd1db97f0f001530291fd0620e194f1e701b935d1016d4f8af001db9680cb4fa8f0012e84814ea987001fdb72d0130ca2d0010e6291fd90e6e1db74a8e0019508b,
0x1db8862e10ca7450152b9a9001b4e64d04286e0f0172c42d19491a701294f66f1b4f9c701db9508e0ea690101d795f0f1946420e10e95c701b94860e01db0ecd150e98700014ca6b14d0764f1748783010c8420e16e758300cb0944f0014e86b172e9870001d8867172f189014c71830172f58901d94860e1b95de7001fb72cd,
0x174c84d12e914701b4f1c7000174caa001f90691f94860e10e8744f00ca420d192f1a700c50722f0010ec8a12e75a301b52e62e12b4f68f0e6290101db0e62e001b95070e843010174f1890175dbf0f16b4984f00130a4a14d07a4f0010ea8b1fd4e86e01db524d1b0e620e0cb0764f190e7a501ae95c70001b6caa16b5388f,
0x1fdb8701fd72cd0174864d016a420d012a840d16d0f8af01b952ad196f1c901fd0e86e0010e847152878500010e2091508620e12f87a4f01fd952d0175264d190e860e01b6ca4d1298fa6f1fda862e1b731c9014c5183017315870001db90801b72a4d0870340f12b8fa6f1d90e86e0c4e962f01d952ad1db7462e16b49a4f,
0x1b8caa1db92e8e14cb9a90001b94e912f0744f001f886712d0f6af016a840d10e8785012d95a8f0150842d01f72c4d01db2a4d0016ca4801b4e84d19291c7012b75a8f0ea8704f0a4270100c851230108274100012e84a1b715c900019686901f72ecd1974862e1b95de9019751cf01d94620e01fdb6ad1f46420e0a462e0f,
0x1d90642e148518300cb97a8f1db7086e1b0e420e1db6e86e001b52ca01fd972d0172864d1506420e0015306900000012001fd96812f0784f08462c0f01db72ad0014ca8b1fd4860e1974ca8e001752ca01fb0c4d01d72c4d01b8864d1b74fccf1db8620e0ec4743001b96ecd10e79a301d950e8e1fdb750e1b751c9010e87c50,
0x10eb9a9019751ef001db6cad1b90e86e001b97061930fccf1fd9020e001952ca16c8784f1db95f2f1949de701fdb880e1db7502e1fdb902e0130ec2d1750facf15287830001b94871950e86e042a6e0f1950ca8e16ae9a4f16c958701972ca8e01b74a2d00172ca80cae984f1db79e901db0642e0174e84d12c914701b6f1c90,
0x1db4642e01b9728d1952e86e0c642e1012ce944f01b92c4d01b6a84d12c9587014e8785001db0cad1fdb686e001fd90716d0fa4f01f2ca4d1db19e700150a64d0ca46e301b50fccf1974ea8e01db2ecd1974c86e1b791ecf16db3c8f0ca84e2f0842781014eb9a9001b94cad1fdb500e1fdb462e001d75281747183001fb8ecd,
0x1758facf01b8ca4d001f0e67001b752c1fdb020e1db39f10016a842d01d94ecd01b6c42d001b90891746983000e8620d0170864d1751bc7000190e6901b72ecd0cb73a8f19491c7016b4f84f01fb6cad1731bc901db0e86e00175069001b752801b94ecd1b739d1019531af0174878500014e84a1f94e86e0172ca4d0c50762f,
0x12a51430190ea86e1db4e86e10c8744f001752c81db95e9000172ec8016e864d00170eca0cb2f68f1db95e701968420e1b94fccf14cb18901db952ee1972e86e10f67a4f001974e91530facf1975062e0643581015287a300a486e2f012ca64d0010ec860a486c2f152918700ec4783000197307012ea42d196f5c9016b0f84f,
0x1906420e001d0e67190e620e001f9467001b968a1d50e62e1087583014e79a3001fb90cd1d94e62e0c286e0f18e95a700010e80912d07a4f10e474301909bc7010e47a300c426e1012db9c8f0e64f0301d94862e10a8784f0019086716cb58901b751c701b94862e1950facf19730a8e00130ea81b759c90000ec86b1f90620e,
0x1f90ecd1d50e86e1950860e12a8744f01b4ca4d001286480a62981016db5c8f1b7d9f2f0130864d014ea42d000a840a1db59e701b50e86e1fd0862e1d08620e01fd96cd000ca42a0e851830001b970814e918701db52e6e10e6420e1db91ef001db50cd01b92cad12e694301908420e0c462e0f01b4ea4d00194609001530c5,
0x16d4f86f1db94e8e10ea947001fd90cd14e718301b70fccf1d96e86e1973080e06431810172f187001b6c64d1fdb062e12d0f4af1974e86e1b397d0f001b92eb016a864d000000131db52e8e0172ca0d12ae944f001952eb0016864810ea78501b89de700130e64d152b1890174f9a900012ca48001d906708431410190e842e,
0x1f97486e1b395d0f1b319c9016e91870001db9481750987012851830001950890130ec0d01b752ad12cb16900e6518300a428e101d46420e0172e84d173b9d0f016ca42d1974642e1973060e0ea690300e87181012d4f8af0010e8291db51e701fdb860e01fb972d001b906700ca620d1d0e642e001b96ca14c99a701d50ea8e,
0xc486e2f10e8741001fb92cd01752a4d1694f86f150e862e0175284d12c71430001d0e87152a987014e718100172420d17395d0f15389a4f1db8642e0cb0924f00130eca001b908701b70ecd1fd8e86e0e631810001fb90810eb5690012c420d01fdb50d014e864d000ea8691fda642e1fd4642e0130ea2d1734784f12c95a70,
0x1b8ca6152e7850174c78501d95bf1001fdb6cd0cb8fa8f1d97508e12851a30000a864a00190e87001b88671db9080e1db8860e1db5082e0e871430000ca86712e3141001fb94ed1fb8620e1db9506e0019752c14e47a3015269a3016b4f88f01fb96cd1949bc7001b96cad1f90862e12b8fa8f14c918700c4a6e2f12cb5690,
0x12cb18901fdb950e12e71410012a420d01db52cd0cae724f1d50862e10ca9470018a864d17395b0f001b6c881fd94e8e10e99a7012d4f64f12b4f64f001b0eca16b4fa8f00a8640d17391acf01db950d01b2e42d01b74c4d10c47430000000021b951c9010e99c7001752c8d12c8784f14d89a4f1968620e0cae784f0e90742f,
0x172a64d13197a8f01b9528d01fb0ecd16d0faaf0cae542f1db9502e1b952e8e0e82701001db968d1fd0860e1b531cf00e851430174f9a700a486e0f00190e890a48340f01db972d1950fccf1b0e860e19750e8e1db9308e1fdb886e10e478301fdb506e152f1870001b972a1084743001b972ad001d95071fdb908e1f90ea8e,
0x1d952e6e14851a30152f1890001b948916e4783014e99a70001db9470174ca4d0cb95a8f12d0784f152698301062941001fd94cd1fdb482e174a78500190864d001528691d951ef016b53a8f0c4e922f16d91aaf1b86420e01b752cd0a284e0f0a48740f0cb0724f1b759c7012db9e8f190e9a701f86420e0cb4764f1db7506e,
0x172a84d00190eca17315a700172ca2d1b8f1c900194864d10ca542f0eca542f1b2f9c900017508701fb952d01db2a8d172b189010a694301db50e8e01b6ea4d0c50742f16b4f86f0a48702f10e698101f0e620e1fdb730e01db94cd042a720f1fd8620e0a46320f10e67430000a842a1734f8af1b0e642e1fd9086e150e842e,
0x1087581010e8781016d4784f0e6470300174a64d0012eca6000ec84b106298101b0e842e14e91c7001d752cd15291a7001fd6cad10a698101082781001db96ad0014e60901752c4d12b0744f000eca8b0a62901000194867001daca8086358100010620900190869174a98701b751cf00012ea4a016c864d0a94f86f0ca82e10,
0x1fb9486e1d90ea8e1b08620e0eca78500012ca89001db907000ec4290c85143010a69830000642090a28540f1f90e86e194f1a7000195307152718300174c64d0168420d12ae542f12eb9a9014e4783018e91a700ca62e0f01b50ecd0130ca4d14e91a70001b72ca150e7850001da8670a46340f1f50862e1975020e1b795f0f,
0x1fdb4cd12d49a4f0e90744f1b50862e01b96c4d16b4d84f000000011731589001530ecd01d92cad16d0784f00193029000e864a1b951c7012b6fa4f0842701010e6983001db92cd12cb5a901fdb480e1fd50e8e00a8620d1b491c700172a80d12f0764f01f752cd150e9c701b795d0f0130c20d10f69a4f172fbc901b950e6e,
0x1db91e7010d89a4f0c428e100a462c0f0130e42d16d4984f12d87a4f01fdacad01750ecd00150e6910eb58900a486c0f172958700128420d0172c20d01aca42d01b74a4d1fb90e8e001950691db8820e0a4e722f0ea8744f1b52ea8e012a842d10cb9a9001b9684d01b4c84d1f0e862e01d72cad016c420d10ea987017499a70,
0x1db9500e0130ec4d0010e867064314101950ea8e108478101751bc90012e420d1db7486e0eca642e17511830001b8e8717319a901db9460e0ec8744f01b9524d1b931ef01ad95c8f15287a4f001b9508001b6ca8152b1a900ca9567001730ecd14ea9a700cae964f1fb8862e10ea74501b0e862e10f4764f012ca40d00174eca,
0x1729187001b750cd1b915c7001b2ca4d1974860e1b795d2f001b96aa1b931cf001d70ecd01930ecd00190ea712e758301fdb930e001950ca01db752d1fa8620e0c98fa6f1d7b9f4f190e862e16b2f88f1fd9420e19499c70148638101b519c90000eca4b12b0944f10a6941012a914701db79e700174ea4d0ca42e0f0a842c0f,
0x1db92e6e01fd0ecd16d93a8f0e8470101d7b9f2f15307a4f14ca987001fb52cd0a48320f1db51ef001db2cad1b731cf01f0e842e0175242d1db7508e0019686501fd92cd190fde9012d0944f0c50922f01b8e84d014ea64d1b30fccf1975080e128514300cae744f10e8620e01b94c4d1fdb460e16c7183016b4da8f17591acf,
0x1738fa8f01daca4d10f89a4f01db952d10e89870175b9f0f0cb5368f1970e86e00194e8700170ecc001948691fb0e86e12f4784f1950862e1db9486e1fdb508e0cb4f68f1b72ca8e1970e62e000c864c10e874501fd8860e01db72cd1694d84f1952ea8e14e69830001d48671fdb420e150f9a901973020e16c9187001fd4ecd,
0x10e8784f1f50860e1950e62e1db9060e01fdb52d1fdb486e10e8420e174e78501b4f9c90012e842d0000001112cb5890042e720f01b92ecd1db0fecf1734f8cf01b30ecd01b6a64d01b7464d1975086e01b90ecd01d2ca4d001fd0671973082e0cae522f0ca8724f1084783000172caa01fb92ad10e6941001ac864d0e863010,
0x12d0964f1975060e16e958701fdb708e1db51e901db31ef01748784f1fdb502e0ea4743010e6943000130ec81728784f1d94e86e1b58fccf000e864c0ca8744f0172c64d1b94642e1f94620e1b709c701fb8e86e08427410001db94900150eca172f9a7010ca98700172e42d1530784f01752ecd1b4e7c501fdb820e12b4d68f,
0x16b4d88f1fda820e1f0e860e12d4f6af0a98fa6f01b8a84d1b50ea8e0170842d10e87a30001db7470172ea4d10ca96701db7480e1b90fccf01b952cd0130a42d016ca20d12b0784f1952ca8e001b930501db4cad01fd752d1b90ea8e1b94e86e10e87a5001b8a64d01b9752d12cb14901ae91c701b9d5f0f17519a9008631810,
0x1b2ca2d190e9c70016ca40d0cb75a8f174f18701d97486e0e63141018e9bc700a28520f1949be70001db5070c4e942f1b715c701d7b9f0f01b6e42d0e65143012ca94701b735d1014d0784f01db52ad001db7281db95f0f1db15e70000ec64b012ca20d1d0e842e1db70a8e170e98700a48742f10cb5890001950871f50e86e,
0x1d90e62e01b94c8d1fdb086e01b4c42d1d86420e0014ea4a1fdb900e1744783012e9587010e956701d92e62e12f47a4f10e758300170a64d12ce744f0c4e722f1db9482e01db96cd1b8f1c700ea8784f1db79f5012cb9a9012eb5a900a48722f150e620e0ca8f270042e920f01fdb96d01d72ecd01b6e64d012ca42d1b52e86e,
0x152e7a501b91de7001b4864d0019748919735d100ca26e100172e64d12eb589001d952cd0cb0744f194e7a501d0e620e1952c86e1f0e642e0010642700150e871fd9486e1f90860e175118700ec4340f1528784f0c846e301b719c700014864a001fb9680014e8671fd0642e01752a2d1b6f5c7001b72c4d1930facf0ecb5890,
0x1b94820e1ad93c8f0a94f66f1db59f101fdb906e01b972cd1d0e860e128714300150864d0a482e0f001d72c8173d5f0f16b0fa4f0130a64d0e48702f172b58901fdb940e01db284d12d8fa8f000ca84701fdb68d0cb4f88f14c8784f108638101db7500e1db9480e15271a301694da4f190e642e0e84703012e95a7012ae964f,
0x10e958701b90862e1973086e1d71be90152a9a700130ecad16d4f88f1b94620e0019462901d90ecd012ea64d1b951ef01f50ea8e1b90e62e0010e6091fda620e15299a701d952e8e0174ca2d1974e62e0012ca4a1972ea8e14c51a3016b4fa4f00150ea712d4784f150ca86e0e4270101db35f101db7482e1b591ccf16f4784f,
0x1d6ca4d0014ec8b0130c40d001972e9174918701952e62e15287a5012c8542f152e9870190f9e901750f8cf01fd724d10ea7a501fdb8e8e15387a4f0018e86719531cf001db4c4d0c482e0f0430720f1fdb862e1530984f152ca86e0174c42d]
private def learned0 : Array (Nat × Nat) := #[
(0x1e286d0,0x3f00390),
(0x3c6a6b6d37,0x4700390),
(0x22b4f16,0x9900390),
(0x3c6a6f6d39,0xda00390),
(0x11a868e,0xfb00f90),
(0x337d7bf,0x10a00aa0),
(0x22f4d18,0x11100aa0),
(0x12f8698,0x11300f90),
(0x237cf1c,0x13100390),
(0x11a68d0,0x15600390),
(0x1a59e2e4f3,0x15a00f90),
(0x12b0696,0x17e00f90),
(0x1a495e64b1,0x18f00f90),
(0x1ef4cf8,0x1a600aa0),
(0x133869a,0x1aa00f90),
(0x1c5c8e6027,0x1b701b50),
(0x1270694,0x1b800f90),
(0x25e95ba8af,0x1be00aa0),
(0x467ce36473,0x1c001b50),
(0x46fce3a473,0x1c401b50),
(0x3c72afad59,0x1d100390),
(0x1e282d0,0x1d200390),
(0x1a69af64d9,0x1d800f90),
(0x3c7a73ed3b,0x1db00390),
(0x233b17c,0x1dc00aa0),
(0x3c7ab7ed5d,0x1ef00390),
(0x26f4938,0x1ff00aa0),
(0x56fceba477,0x20001b50),
(0x1230692,0x21400f90),
(0x11e68d2,0x22800390),
(0x5688f6027,0x22c01b50),
(0x3c726bad37,0x22e00390)]
private def learned1 : Array (Nat × Nat) := #[
(0x1e30cf9,0x23800390),
(0x11f0690,0x23900f90),
(0x1a59a2e4d3,0x23d00f90),
(0x3c72b3ad5b,0x24600390),
(0x1a696364b3,0x24b00f90),
(0xbc8de6471,0x24d01b50),
(0x12fa97a,0x25c00aa0),
(0x1c6c8e6027,0x26001b50),
(0x1bcc8e2027,0x26a01b50),
(0x233b17a,0x26d00aa0),
(0x1228692,0x27700f90),
(0xd28495,0x27b00f90),
(0x1a5966e4b5,0x27d00f90),
(0x2340f1a,0x28000390),
(0xd30499,0x28a00f90),
(0x8d2,0x5b6028f0),
(0x8d0,0x5a205c80),
(0x117068c,0x29000f90),
(0x4688f6027,0x29801b50),
(0x3c7af7ed7d,0x29b00390),
(0x1afad7a,0x2a300aa0),
(0x3c7cde6471,0x2a401b50),
(0x338137a,0x2a700aa0),
(0x524291,0x2aa028f0),
(0x55eceb2477,0x2af01b50),
(0x1d7c8ee027,0x2b301b50),
(0xc68df6471,0x2b501b50),
(0x1e280d0,0x2b800390),
(0x5784ebe477,0x2c401b50),
(0x6f84f7e47d,0x2c501b50),
(0x11ec690,0x2c700f90),
(0x22f8f18,0x2ce00390)]
private def learned2 : Array (Nat × Nat) := #[
(0x1e28cf5,0x2d000390),
(0x66fcf3a47b,0x2d201b50),
(0x1e3e91e,0x2d8028f0),
(0x3c5cd2226b,0x2db028f0),
(0x1d9e2e091,0x2df028f0),
(0x1af4ad8,0x2e600aa0),
(0x3380d7a,0x2e800aa0),
(0x1e3691a,0x2f7028f0),
(0xd1846d,0x2f800f90),
(0x1a69a764d5,0x30500f90),
(0x1e79e3e691,0x307028f0),
(0xd18048,0x30f00f90),
(0x1e38cfd,0x31100390),
(0x1e71e3a691,0x314028f0),
(0x117468c,0x31800f90),
(0x2469a76ad5,0x32003090),
(0x26f4b38,0x32400aa0),
(0x26fb37a,0x32600aa0),
(0x55ee2b2f17,0x32c028f0),
(0x3c74d2206b,0x32d028f0),
(0x3c7ab3ed5b,0x32e00390),
(0x337d37a,0x32f00aa0),
(0x1e368fa,0x331028f0),
(0x337c97a,0x33700aa0),
(0x1c852202b,0x338028f0),
(0x2380f1c,0x33d00390),
(0x25ea27a915,0x33f00aa0),
(0x1e848f6027,0x34301b50),
(0x1e748f6027,0x34b01b50),
(0x1234692,0x35100f90),
(0x56712b4add,0x35803090),
(0x3c5c92224b,0x361028f0)]
private def learned3 : Array (Nat × Nat) := #[
(0x3c74de6471,0x36301b50),
(0x56fe2baf17,0x372028f0),
(0x12b4696,0x37b00f90),
(0x1e34cfb,0x37f00390),
(0xc15a208d,0x38103090),
(0x11b068e,0x38300f90),
(0x8b0,0x38d05c903090),
(0x8b2,0x149028f05ff0),
(0x337cb7a,0x39100aa0),
(0x3c7492224b,0x398028f0),
(0x9c8de6471,0x39d01b50),
(0x1e9e36091,0x39f028f0),
(0x22b8f16,0x3aa00390),
(0x2671e7aaf5,0x3ae05ff0),
(0x4685e36691,0x3b5028f0),
(0x50027,0x3b701b50),
(0x15aa8b4,0x3bc03090),
(0x467de36af3,0x3bf05ff0),
(0x57862bef17,0x3cc028f0),
(0x2571a7aad5,0x3ce03090),
(0xd20471,0x3d400f90),
(0x226cf14,0x3d800390),
(0x6d0,0x59903da0),
(0x2d0,0x5ae03da0),
(0xd0,0x5d403da0),
(0xcf5,0x5d903da0),
(0x1136,0x60e03da0),
(0x1af44d8,0x3dc00aa0),
(0x3c84d2226b,0x3e5028f0),
(0x12f4498,0x3e700aa0),
(0x2671a3aad3,0x3e803090),
(0x4d75e6eaf5,0x3ea05ff0)]
private def learned4 : Array (Nat × Nat) := #[
(0x1a595ee4b1,0x3eb00f90),
(0x670633af1b,0x3ef028f0),
(0x2569e36af3,0x3f605ff0),
(0x22b0f16,0x3f800390),
(0x9e4250,0x3fc03da0),
(0x3c74d2226b,0x404028f0),
(0x1138,0x40903da00390),
(0x1d615b268d,0x40a03090),
(0x1a726ba537,0x40e00f90),
(0x1a599ee4d1,0x41200f90),
(0x26726fa915,0x414061f0),
(0x2b44d5e46d,0x41701b50),
(0x456de2eaf3,0x41c05ff0),
(0x4588ee027,0x41d01b50),
(0xde4691,0x41e028f0),
(0x4d0,0x41f03da00390),
(0x93804c08d,0x42103090),
(0x9604af,0x42806280),
(0x3c6cd2226b,0x42e028f0),
(0x113a,0x43703da00390),
(0x22fcf18,0x43800390),
(0x16fab7a,0x43a00aa0),
(0x1a444d6029,0x446028f0),
(0x3c7a77ed3d,0x44a00390),
(0x2782342f1b,0x44f028f0),
(0x3c8492224b,0x454028f0),
(0x1c892204b,0x45d028f0),
(0x23c0f1e,0x45f00390),
(0x4dec62a033,0x463061f0),
(0x26722baf17,0x464028f0),
(0x4d6de6eaf5,0x46805ff0),
(0x11d9e2e491,0x46c028f0)]
private def learned5 : Array (Nat × Nat) := #[
(0x91c46f,0x46d00f90),
(0x4df5a72ad5,0x46f03090),
(0x3d611ecad9,0x47003090),
(0x4705e3a691,0x475028f0),
(0x1a30cf9,0x47700390),
(0x45ede32691,0x479028f0),
(0x4d6126cad9,0x47a03090),
(0x1a69e36691,0x47c028f0),
(0xc8d2206b,0x481028f0),
(0x11b868e,0x48200f90),
(0x1a515aa4af,0x48700f90),
(0x4ded22a293,0x489061f0),
(0x2338f1a,0x48c00390),
(0x113c,0x49003da00390),
(0x3c837c2dbf,0x49200390),
(0x2738f3a,0x49306120),
(0x2569a76ad5,0x49503090),
(0x1244496027,0x49a028f0),
(0x1a69e364f3,0x4a000f90),
(0xf36,0x4a4049606120),
(0x1e2ccf7,0x4a900390),
(0x5674eb6477,0x4af01b50),
(0x1a595ae4af,0x4b100f90),
(0x920471,0x4b200f90),
(0x1a6a6f6539,0x4b500f90),
(0xd15,0x4b603da00390),
(0x1a6aaf6559,0x4ba00f90),
(0x2459a6ead5,0x4c503090),
(0x157a,0x4c600aa04960),
(0x11f1e3a491,0x4c8028f0),
(0x4675e36af3,0x4ca05ff0),
(0x2fc157e,0x4cb04960)]
private def learned6 : Array (Nat × Nat) := #[
(0x273b19c,0x4cd06460),
(0x4d6da6ead5,0x4ce03090),
(0x3c7b37ed9d,0x4d300390),
(0x9f1e3a291,0x4d8028f0),
(0x4575e2eaf3,0x4da05ff0),
(0x3c84d2206b,0x4de028f0),
(0x4585e2e691,0x4e1028f0),
(0x2569a36ad3,0x4e303090),
(0x5efe2fab19,0x4e606000),
(0x3c7c92224b,0x4e7028f0),
(0x8e046f,0x4e906280),
(0x457af7f37d,0x4ef061f0),
(0xc58dee471,0x4f101b50),
(0x5e7d2b2697,0x4fb06550),
(0x1c69eb26f7,0x4fc06550),
(0x55f12b0add,0x4fd03090),
(0x4d751ea691,0x501064c0),
(0x26fcf38,0x50406120),
(0x37c19be,0x50500aa0),
(0x1bd15aa68d,0x50703090),
(0x2571e7aaf5,0x50a05ff0),
(0x2671a7aad5,0x50b03090),
(0x1a695f64b1,0x50d00f90),
(0x337cd7a,0x50f00aa0),
(0x1d61e32691,0x517028f0),
(0x9e8ab2257,0x51906550),
(0x1e7c8f6027,0x51c01b50),
(0x25699f6ad1,0x52103090),
(0x3c7273ad3b,0x52200390),
(0x166c2b4,0x52504960),
(0x4784e3e473,0x52601b50),
(0x33817c1,0x52800aa0)]
private def learned7 : Array (Nat × Nat) := #[
(0xd2c477,0x52900f90),
(0x9c091e24b,0x52b05c90),
(0x1a6a6b6537,0x52c00f90),
(0x95804ccf7,0x52d06110),
(0x1c6a2b2717,0x52e06550),
(0x1e2e916,0x531028f0),
(0x8e6272,0x53201b50),
(0x3c84de6471,0x53301b50),
(0x2569e76af5,0x53905ff0),
(0x457af3f37b,0x53c061f0),
(0x12b4959,0x53d06550),
(0x12b8696,0x53e00f90),
(0x11f26ba4f5,0x540064c0),
(0x9c892224b,0x543028f0),
(0x3c6cde6471,0x54401b50),
(0x1a69ab64d7,0x54a00f90),
(0x3d691ecadb,0x54b03090),
(0x95c48d,0x54d03090),
(0x57822bd381,0x555061f0),
(0x122c692,0x55800f90),
(0x3c7cd2206b,0x55a028f0),
(0x26f4d38,0x55b00aa0),
(0x45837c33bf,0x56406460),
(0x345d5a668d,0x56603090),
(0x4dede72af5,0x56b05ff0),
(0x3d64dee271,0x56d06550),
(0x567e6b68f5,0x56f064c0),
(0x4585e2eaf3,0x57405ff0),
(0x233cf1a,0x57700390),
(0xad0,0x57b03da00390),
(0x4ded22a693,0x57e061f0),
(0x1d69e36691,0x580028f0)]
private def learned8 : Array (Nat × Nat) := #[
(0x34dd5aa68d,0x58203090),
(0xa4005404f,0x58606280),
(0x3c7ab3f35b,0x588064c0),
(0x1e34d59,0x58e003906550),
(0x2682342f1b,0x58f028f0),
(0x1a6a6b66f5,0x590064c0),
(0x4d6cdea271,0x593064c0),
(0x1c692b2697,0x59406550),
(0x9a404e,0x59606520),
(0x11ee8d6,0x59705c90),
(0x56a12c40d4690,0x402033220f720f906960),
(0x66ff380ad447d9a6c96299d,0x22502c9107721a81284150203cb03bd109301e100fe26a305da02f402f611400628069603090),
(0x66ff38135d78eab511f699c,0x56c02dd03bd113e25da006e25e6209300cd11e1007014152496069600f90309064c0),
(0x66ff380af478dab5133a69b,0x1e100fe222532e011a812c913cb02841077223f062a0223011a16a412f402f6114005ef062805ff03da0),
(0x19bfce04d766b6d37,0x4a7022913a915e100f722c6064006a606a5025805ef0001207515b8259a2618065200f9069605ff028f0309064c0),
(0x19bfce0356e6b6f3b56ab5609aa69a,0x3cb053500ab062710cd119f0439051100f612de1581069e007c15e2168805cf028f00f90309061f0),
(0x19bfce04575ab6f3b56ab562b02691,0x31b05ce0460043902de135905e8123320bd147b061c1273262710dc1309028f0),
(0x1af66901353c68d244b1,0x2b0017b222a25a510f7269600f90),
(0x19bf6bdabd0d2091b13501a89e919d,0xd6055233e324191077222306aa00bd000112c602e0228f062805ff0),
(0xdf067026fb5be,0x159022a213c211a061d062503a6161c047b26ab02ff15da02f402f61140035e007000f720cd26a906a803c7238f023c10e006a7028b16180317037602ef009e049c035a02c8066b05df03da064c00f906960496061f0),
(0x337f9c0adfd7015aa8f5,0x4720031112401950188101f35fa159b01371376165a26542459028e21c925cf00f90612061f064c03090),
(0x337f9c09beab54d22f17,0x64902de0472110c2317127f31ce305d062c061f028f0),
(0x337f9c09bed6feb80ad5,0x3e305112077253512b0019313cb0028231b266c05ce00ab068d00bd126b033502cb0459138f05f21654120b248d14f6161c160516ae062710dc10cd16ad05df0309028f064c0496065500f90),
(0x16f63166ad093491e68c,0x3b904e0036505ca105710f90),
(0x19bfce034dcde6d3838b11cce3468d,0xca011800091662025f15ce039a165b20dd00b811c22082304c11b50309069606280),
(0x16f6d37348bd7eb3a4d52399c71172027,0x2e903b423972512111835c1162711b50),
(0x66fd6f759d18b22e4496491,0x2e90097133436622),
(0xcdfe701a6e6918dfbd7da704af8cf8c58e2c4d5,0x22702f2117d11fc108a21c216b300dd13b920ca16b204e005ca105716b105ac15ab10290055062710fe11e115fc05bc0376159a100112cb05f2120b20f9028f00aa0),
(0x337f9c069b9a45a704afacea3e862c716127a2e51ae24b,0x17d0227209820ab068d065b20b811c211c6308a20dd16b303b92055028f00aa0),
(0x337f9c069b9a45a704afacea3e862c11638b356849e68c,0x3d00d830ba20ca06b504e005ca1057105500f900aa0),
(0x5bd9bcc22cd5a127923c494027,0x4e0021a203d200910d835c1130906960),
(0x66fd6f697b379d67462c1166ad093c91e24a,0x2dc0097166515ce25c7100903b020ca26b7030906960)]
private def learned9 : Array (Nat × Nat) := #[
(0x337f9e0ce04df52f75bfaf02b50d2315d,0xb80082365b00e41662268626b8039a10dd01c2204c16b6013b06b405bc02ed0420033a00fe137611e1159a15fc006800011202011e22cb003725f21461120b264d059b14f615fa005500e0162713090628061f028f0039049600aa0),
(0x19bfcf067026fa97badfd782b80691,0x1e100fe267415ef0472159c2317111e11ce305d001f360506b905cf06af0696061f028f0),
(0xcdfe78338137d4bdd6febc15c0,0x25804a7300126a6059c23450229120221f323a915e1059d10f722c6024206ba039b16af05cf028f065200f9069605ff060f06120),
(0x19bf9bdd674d20d39,0x472062221240491023a20cd229f15d71628061200f90),
(0xcdfd782b3af5a69c2b54d2cd3b,0x2a1068b159b011a1195213716190031265422ab01d9023215ff03da00f9064c0),
(0x337f9c0af05674d2095b,0x271022a018102b004fe04d60266102820f3253a10bd10fa259505c3019f1659032b02de16bd05100472030805df00cd260d029f15d7120216bc05cf00f7264c030905ff062c069600f90),
(0xcdfd674d2069779c013449a916,0x181006a108f1420033a022a059b14d6067e10f3253a160d064c05ff0),
(0x19bfce05782b3a690,0x11a02a11332361c00ce048d26bf068b12b004fe018825c30249212423d915fb06be00f720cd25cf05df03da05ff065506120309061f00f906960),
(0x66ff38137dace9a452b44ae,0x511053513e313cb007720ab068d04600439042d15ca138f0050115f265412ed013702de159b164916ae0202135912b0019310550627124925df069c059c05ef10fe11e1167415cf028f04960309064c069600aa0),
(0x19bfcf067026fa97badfd7812b4f16,0x5ce031b04390158142d15ac15ca12de134700f61649115f21b606b922ed0605159b1055062713bb164515ef10fe11e1167416c106c000d506bb0309064c0613069600aa0),
(0xcdfe78338137d4bdd6febc095a,0x11e068b06ae227f36c2059c05ef10fe11e1167415cf06c000d506bb028f06960),
(0x66ff3c19c09bea5eeb7f5e0,0x3e305112077253512b0019313cb064300ab068d0350046004390141042d15ca138f02de10f61028265415e811b600bd16b922ed01501605159b10c000fa205d3003247206c3062710dc16c0023210d506bb005505df028f049603090613064c00aa0),
(0xcdfe7026fb5bf348a56de2cad5,0x3e305112077253512b0019313cb064300ab068d0350046004390141042d15ca10f6115f21b602ed04720232138f02de10d5065415e816af10550627159b148d161c102820bd12cb05f2120b24f6160510dc15df028f0309064c06130496065500aa0),
(0xcdfe7026fa97badf9a452b6f16,0xb80082365b00e41662268626b8039a10dd01c2204c16b6013b003125bc02ed0420033a04720376159a120200e016c500fe11e115fc000112cb003725f2120b24f61605159b105506271309062800f90496028f003900aa0),
(0x67026fa97badfe6fcd2295b,0x317047221ce305d06c6028f061f0),
(0xcdfe7011f4f177af123095e68d,0x5d200ca043e063825f8008201c600b8023420a6364515ef130906960),
(0x19bf8cebc5ce2e48c157acec96a24a,0x43e04cf15d225a8163820ca01e916960),
(0xcdfe7026fb5e1348a3e9670f17,0x5d20133003b065b223400b8117d01c6308a25f816c9011711f0150813cb06c80484037d02020009110c214826ae20b115dc00e7160b10b6105506271645159c05ef15cf028f06960309062c01b500aa0),
(0x66ff38069147d33d9a6e4af18b0458e2c490,0x13b06b616b4004c023411c210b810dd11c6339a0695159c05cf05bc0376159a120b23bb164515ef13090628028f0),
(0x66ff38119dace8c5892224b,0xb80082365b00e415ca0662268626b32055030900aa0),
(0x337f9c04bd9bce33ed3869bd67462c11638b356849468d,0x6b105ab1029013b16b820dd01c2204c1055030900aa0),
(0xcdfe7012f66917cec56d9ecad4,0x30200b8050e1234211836b4602905c1113b10ca06b6105716cd06cc06cb05bc02ed0420033a0376159a120200e016271695159c05cf020b23bb164515ef10fe11b500f90496028f0),
(0x66ff38137d4bdd6febc2691,0x31b05c11158142d10ca05ac15ca105716cc034700f6101c015f21b606c102ed033a02de10d5064916af16ce064d059b16ca00e313bb159c064515ef10fe11e11249267416c70627105505cf05df00f90309064c0613069600aa0),
(0x337f9c0af09a40e2f59d,0x2e2038c229e12990264011a113b005805c314b71619003120fa05100472064922ab01d902de010c267e060b159b020212ed129f16bc023215d710f72287160d055315e102c6024515cf0628061f03da00f9062c064c060005ff06960),
(0x19bfce04df6b7e4ae9ae23548d959c,0x4a7025806a600012345059a222911f32637045906af037600d513a9128f064c06520),
(0xdf067833817be,0x2710181022a006a14d6053a12b004fe037c0126202821e110bd15fc068c00f32001133a01370150159b10e726d016d1028715e1059d128e20f7260d02c6024200cd20be26cf06c406ac05bf054c0106066b05cf05df064c030905ff028f03da00f90696060f0),
(0x66ff38069018b2bd0d2719d,0x2710181022a006a137c04d6053a12b004fe01e11126202825fc00bd100115cf05df00be20cd260d00f7264c0309028f069600f90),
(0x19bfce05efce2c690,0x6a306ad111a008b00d5160a05e00150264506d3068c00f321d4045200bf061c159b10e72287160d00cd24d71008167803da05ff064c00f904960),
(0x19bfce056fde3559c,0xe0059a06af037600d51121159c05cf067804960),
(0xcdfe700e2c6918dfc67c22c3167af9232b3aad4,0x6b700ba20ca06cc013b06cb06b4020200e01055064d00e726271645159c05cf00fe11e115fc016525bc020b2496028f00aa0),
(0xcdfe702f7e716,0x460042d131b12de15ca16c105e810f616c526d606d5000915ce05cc21a9120d1028212110bd159c0645116521d4054800bf04f6164d061c160510e7215f262710dc16d401b6005505cf05df04d71008167803090696028f064c0613049600aa0),
(0xcdfe702f7e691,0xfe01e115ef0674159c247211210376166403b3227f31ce305d05cf061c034116d70008167806960613028f04960)]
private def learned10 : Array (Nat × Nat) := #[
(0x19bfce01c5cd2159d,0x6d006c02),
(0x6f833c19c0,0x6a60345013001f3263703b316ad16d5137600d516d90287159d10f7260d024200cd26d8061c034116d704d716d200081678066b064c061303da00f90696060f04960),
(0x3485efeafa27034da56c962ad4,0x24305a410df3066222a01810502040200f7269600f90),
(0xd217bf38dbc5ef8135b,0x61d03a6113c36731159022a231a00ce05c30283166420050207012111c926db011a04e21130049e062503b312ec20f72287160d067e0008161f030903da06130496069600f90),
(0x6f3bdfbc5eafaf5835bb45da72ad5,0x4f02e20264029e16a10065011a14b715bb0619056304d4041804dd02e10628065203da03090),
(0x6780d2159cbdf9c6de2f7c0,0x2c902e02077224c01230319019702291284143d250206dd01210064031731a4217216dc039c110210a81008159d124205e102c60287160d03a910f721b016a205d71628061f028f049603090652069600f903da05ff060f0),
(0x690ace345eb3ead4,0x2c902e02077224c01230319019702291284143d2502059d124205e102c603a910f726280652069600f905ff060f0),
(0x19e078ddf052b0af3,0x9a05d8160a22ca35ff0),
(0xcf01a42f7ef1b78bdf062b537c68bb4dd5ab57d,0x9601d600fd03a1109a05d8108c261d113c36731159022a211a06e0042b024c01230418112402241031168e152306dd139c110210a810cd20f725e102c60287160d01b016a205d7117213b3221111b503da061f00f906120613030905ff06960),
(0x348567de72ad5abe1a5c962958,0x24c0124022a068e13f102e1366800cd20f72309069600f90),
(0x33c069078ddf062b4f3956ad5f0d2e4b1,0x9601d600fd03a1109a05d8108c261d113c367311590224122a242b01b9043c01870683166626e200f7217213b321b5061f06550613069600f90),
(0x69078ddf062b4f3956ae782af8697,0x224001d31b905d80666209a26e0160a211a16e303da05ff061f0),
(0xcdfe780d2159cbdfbc6de2f15a,0x6b02be366e10df3140226402e0009d025706a1006505c310eb120815bb003120fa062216e406e106df021114d201721064031733b3267e03f716de007f1287160d064606280655065200f90612061f061303da0),
(0x66ff3c0690ace5efde36f17,0x43f006221cc21a436e506de05eb13a910f7207f1287160d0309028f065503da0652069600f90),
(0x123715d34dd6fc4d6029,0x429068c10df30712),
(0x19e078dc5eef82af3,0x5d8009a201d260a25ff0),
(0x348246e2ba69b13856fc962ad4,0x6e7022a01810502040200f7269600f90),
(0x6f833c0690ace5efce2ef1b,0x29406e9011a06e8049c121d1104034a0209100822bb022d03412116161c160516e605e0066b0287160d03da049606550),
(0x66ff3c0690bdf9c5de35159,0x61052306aa059c027001b902fa368c114000bd02cf11ee114e00eb134a0209164d02bb034125eb05d71645165505ff04960),
(0x37c19e03485672f7e717,0x4d705fa243f261c06eb01cc240d011d064516ea066b03a910f723090652069600f90),
(0x19bfcf01a42b397bf8acbd6de3557d,0x179027131b9122a0181059c15020402020226540257042304d201721027235e30bd168c00a3145200a810cd25ba15d7160d05a6163d0063211613a910f7264515ff064c0652069600f9030906550),
(0x66ff3c0690ace5efce2cf1a,0x5ab06a0202900311523059c01b9037712fa368c10bd014e00eb134a020916ed0695164515d7161c1208164d00e72287160d00f90655049603da0),
(0x6908aebc6ef824b156a56fdaf719f,0x1eb0631116f205430b224a7318106e9452004ff0287160d03a915e00402022915e102c6022a050200f7269600f905ff065203da0),
(0x33c06908aec5ed2377c1258ab52b7f19e,0x46e06e935d804a7009a229d0287160d03a910f7222915e102c605ff0652069600f903da0),
(0x37c19e03483c59e3757c,0x2fa0270168c16ef108b16f006a3149c1294211a021d16e8034a0209100826051116161c15e0065503da04960),
(0x1be0cf01a42b397bf,0x288003e0096312110fd006234a6261d1693213c34d211ad11590654122a26a3338710ea008b019c211a068c05ab060a045200bf06f1007f15e006ee061c10e726ec066b06da00cd20f72287160d01b50496064c03da069600f90),
(0x33826906bebc6e33e693,0xfd0096261d1288013c3048015904fe222a2332238710ea008b00f725e0011a060a01b5030903da069600f90),
(0x19bfce09a4096299d8df81a9e3a69b,0x4d061d1096213c3159022a2288014000f721b5069600f90),
(0x1ab04d59adb56c4e069a,0x58105112688069e0),
(0x66ff3826909beb5f5e36d5826acd6dab719f,0xfd061d1096213c3159022a22880140011c06f5062325c316f3011a0520060a00f72287160d01b503da069600f90),
(0x6f833826906bec56de375814ce92c40d469b,0x61c014d23a626f4361d133c113c3289215905da022a22f61140066b04fe233220f7269600f90),
(0x6f80d20d7d8adbc6dab04d5ac0cd6dab669a,0x151033c114d005e261c16f5145a113023e22287160d035910f72576163705e102c605ff064c069600f903da0)]
private def learned11 : Array (Nat × Nat) := #[
(0x37c19e03485671e36d36,0x1f400692329214d03e32419161c107726251223004a111a11a812e0221506f722f61140011c06f8003e0188106836f603540693263704d213c7238f023c166b06da00cd22c602fc0317010606f205ff03da06280612061f064c049600f90),
(0x33c06908adb4dc0d4af2,0x17201a4365a229416a3311a028f03da0),
(0xcdfe780d2137d8adbc6da6e06a,0x2e0014003e202c91077228415020576103e065a06370188117200683323260a26fa00cd20f725e102c60628064c0612061f05ff069600f90),
(0xcf06704d2137d8adbc6c0d6af3,0x3e2011c1576103e06370188117200683323260a20cd25e102c6064c0612061f05ff00f90),
(0x337e6909bec670962ad4,0x140003e04a7022a030e023a22291502020220cd25e102c603a910f726120652069600f905ff0),
(0x1be0cf01a42b38f1b,0x17201a4365a229416fd011a06fc06fb06f90001266b06da0317010606f2028f03da061f0),
(0x1bcca6e0921492bcc960f5b34d1ab84aa6b1,0x89009d1152242322a5010722ad16550),
(0x6704d2137b4adb4e1a6f59f29ba67412429257992c1eb606b,0x257026410a3138c11ee22e2044b26ff02d513fe1058013b065104f01031211c11231287160d0553124515e102c6020210f72254062805ff065500f9028f0696061f060003da0),
(0xd2137b4adb4e1a6f59f29b8248524af32583d6c0d469a,0x257026410a3138c11ee22e2044b26ff02d510982058013b04f010312651047602420287160d0553124515e102c6020210f7262805ff065500f90696061f060003da060f0),
(0x1be0cf01a42b38d37,0x15900a1236e205f00af004b113b15da02e022f61140070103f2125627000208103315a50294064d061c12f302f500bd02cf11a4149c12b91411017210753654259a166b06da0317011b018305ca12c6011d06451202159c06fe05ea010606f200f72655062806100600028f0309069600f905ff061f0),
(0x6f36ac2b5c9ab35b6ad82484d869a,0x2a50152145a16f51),
(0x66ff3826906bdc675ab04d59adb56c524af3,0x6ab0140011c0703004a12ad15a50287160d035910f72576163705e102c602cf10bd02f5035e00cd20f9064c05ff069603da0),
(0xdf06780d2159c,0x45a0140105e16aa317b211a0704064405c310bd02cf1354035e069324d2138f07020359169c064516fe05cd05ea02fc010606f2066b06da00cd20f725e102c603da064c049605ff069600f90),
(0x12b89aaaf278d1a68e2809004b09c0e2ed7b,0x15703e3135522b4118102b004fe05af017b211a03da0),
(0x6f833824ae379d675eb4d365794674d3491b,0x159049423ec2128116800b00211100522fc15cd1706036420e7148314b71619159b0547051003c0013713d90254068c15c312f500bd038f011a0001166b007c1651068e11ad1612061f028f049603da0),
(0x19c134812c633a69379c457ce3ef17,0x64800c321b3348a253f109630b904a6161d15a8113c3159022a20ce031a00e7167e00f72287160d062c01b503da069600f90),
(0x19bfce09a42b3b37b258c67523579f,0x13c015904a6022a219c23360272067700db02ed059b1708002e1179068225ba15a6163d0063222413a910f725f6012620cd264c00f9065206960309061f0),
(0x337f9c13485674d26f3802689344d715b,0x30805fb127226bf40db01370),
(0x19bfcf06704d2159d69b2bca33a91a,0x51606480181110c2174031a367e059b070a022a02b004fe017b22700709053a112625f600cd260d00f7268e11ad145011d91232111a0001162c028f03da064c0496069600f90),
(0x37c19e034834d95e519d,0x61d013c35a30159059b03c0022a213713d90140011c068c15c3170710bd02cf170b06da00f72287160d029f170505d7166b068e11ad111a061f03da0496069600f90),
(0x1be0ce09a42b3b37b258bc5c498915,0x494012810b002111005265102fc111c15cd113c010b361d0483161915a3054701cf13c003d90287160d029f15d7166b015902b020f72612061f069600f903da0),
(0x37c19e03484dec962f1b79dbc5e33e24c,0x5d20474046611221222009634a6127010fd01242249361d13c0113c30fa108b05c3070d02b0215906da00cd25ba170505a6163d0063222413a910f725e0067e01b503090652069600f9061f0),
(0x1be0cf01a41a6caf2,0x5021122fc112825cd13ec110b307a14fe2364218121401619105401cf13c0018603d905c310ea122a070e052004ff029d1433159b064805e0015006591645070c011a06da00f72287160d029f170505d7166b0261068e11ad161f061203da04960613069600f90),
(0x337f9e0ce09a42b3b37b9cfabcc962f17,0x174022a0181051602b004fe053a124921242270064803c01682110c20fa12a1367e00cd260d00f725a52309062c05ff069600f90),
(0x19bfcf06704d2159d9bdce7d5e64b1,0x70a022a02b004fe002822700709012620bd1150159b171005a520cd20f72309069600f90),
(0x337e8f5acecdec96115b,0x12604d620bd168c00f32150113705ff064c0),
(0x19bfce0a3d6b3b37b2583cee33a693,0x4d60681012623c010bd10fa167e059b07120),
(0xdf06780d20d36,0x3e301cd22e220d6261d04261373129e15a30547051003c003d905c31713064512700648060a1682110c229d156812a13433159b07120711070f055312451450168e11d9126101ad16da00cd25e102c602321705066b0628061f062c05ff060006130496064c00f90),
(0x19bfce0d675a6eaf369c1acde2e95b,0x2e2013b0373129e1031251003c00568162800f90),
(0x66ff382690aceb4dc96137b,0x4d60681012427150648010c22a1359b0553171206bc024510cd25e102c6011a162c05ff0600061f03da00f90),
(0xd2069712693512bf5e1,0x2c902e02077203c01af02c6062805ff0),
(0xcdfe704d2159d579b4e6f3e95a,0x2c902e0207722720336068c00db0137059b12a124c30717022201790284150205a6164512e12043361b168305fb05ba12c600f7262805ff0309069600f90)]
private def learned12 : Array (Nat × Nat) := #[
(0xcdfe704d2159d258247c9a915b,0x2c902e02077222302720336068c00f320db013702c6062805ff064c0),
(0xdf06780d204b0,0x2c901cd22e2242613731513166105b10645160a129d143316dd239b0576261d029e15a30568159b0719003125470510030803c00718039c1102110611b9168e05ea1716011a16da05e102c60287160d01b016a20023022f029f170505d7166b07140628061200f903da065500aa030905ff0),
(0x3483d6096291f04b13515ec24e,0x449061c168c12541483327122b4001b022a0502060814dd22c9013b20f72287160d0655028f03da069600f90),
(0x337f9c1acea47c4d715b,0x272068c00db01370),
(0xdf06780d2095b,0x6140201317b34ad116f15d8108624e524ff23c63106159f129d1355205425ea14d534a73319318106bc32291402020222ab218901fb15f3232b25c310fa04b7140520e7167e059b071c014012e0071b06191031267905470510030801cf13c0018606da05e102c60287160d03a910f7222f029f170505d7166b0714071a0646062c062800f906550652069603da05ff0),
(0xcf067051f24ae37992c4d2e9588cf89ade2f37a,0x64504c32520225b3181103c300c0402022202e121b9168e05a61043330906960),
(0x19bfcf06704d2159d258a5684d6f17,0x181017404fe017b251602700648071115e01682110c245010ea231a3649153a15c30202112423d916bc071e067e00cd25ba1287160d05fb0683029d166013a910f7262c061f0652069600f903da0),
(0x19bfcf06704d2159d69b92c52b426b,0x1b9059c1202217930011654071c21501137059b171f05ba10f725a610433683028f0696030900f90),
(0x6f833c0690,0x648070e365916450708502e15c3012423d9159b01790682268e14e2227012e136542249350222b0222a272005a6129d104336601683071d071a0714070503a910f725ba10cd266b06da061f03090696065200f90),
(0x66fde2e4b1ace813452675b,0x557018c1044141300d7067e028f0),
(0xcdf9a45e2e4b156acdec9aa914ace813492024f,0x5110508105c13cb02b220f61518216a1722044d062715dc0648010c227f3309061f062c028f0),
(0x66fcd22f17258ab566f64d548a2b62b3a4ae,0x2ae00f605721077101b03e3072305f8136502b004fe0193101e000910b11627161f0309069601b5028f0),
(0x1a45e2ef3b56acdec95e75a,0xca05f805a8001c03470518216a10e7100910b11627161f0696030901b50),
(0x66ff3c06914ad3c5c962ad5,0x34904d002c301e92638040520071325164e041300d7072502d10724011d2249264512700165268213d9129d11fb068e1660164912e130ee0683067e02733648010c227f33da06960309028f061f0652062c0),
(0x66fcde6f17257d67492e0af78d2dec49675b,0x25202210422117d21f014ab1366141300d706960),
(0xcdf9a45e2ed3b257d6749aa49769c02bc55f5e15bebc69f7e490,0x17d05a801cb23570143243e122725d511f91567072700dd11e9039a00e7162715dc062e0645169606280),
(0x1be0cf03c5d5a84aface935492ed38,0x357043e15a815d510ca063825f8072800a9164515e50165220b2183068b206800360664137d028d011e211220e7100910b116271267110c227f3721066b028f061f062c0696030901b50),
(0xd22f5a257d675a7337b,0x64e0698203b059c249106960),
(0x66ff3c06914ad3c5c95f59d24bace51f0f1b,0x4ab01e9031d0105054121f0166006380366129d064e041300d701653698262716960652028f0),
(0x1be0cf02569e2e4b1257d6755b04d5,0x4d0034921e920071325141300d702c305671638040524c005d501bd14c315b10645172b01330012129a110611b915ea15e9072a0729004506da00dc15a610433683067e047820b612671726010c227f3721066b05de169603da028f0039062c03090),
(0xdf06781ef691756c45f492e49015881d849937a,0x349000714d004d911e924ab231d054121bd129a110611b915ea15e900dc17210696028f0),
(0x37c19e07bdbc5deb4ad4257d6755b0f1a24b924056275b,0x62e0727218301e90664137d028d0112272a172d01f01366141300d7066b0627167e027f372105b106451696028f0),
(0x37c069178b92bd5a84903ad1352bc2d38,0x8802520143022101cb117d23cb062e00982227204c018301f913ba166410dd113b0112201e05dc0267110c227f339a00a915e5020b23bb16451698166b03090628028f062c0),
(0x6f833c0f17257a5688ec75a,0x31d0098222721ca1218001111a92541210615e900373491372f039e2148220b25de14c313bb14073645156724be269816da001e05dc04b4217213b321ce30b612671726062a110c227f3721066b05a610433683003b339a06380039028f062806960309062c06130),
(0xdf06781e2e4aface925c8ed37a,0x72e0407372b029a11b915e904b4217213b321ce30b61726066b05a610433683063802c30405262a173003c0105d072106da028f03da0696030906130),
(0x6f833c0f17257d67492e476,0x165072e40680485111e272a1731073002c30638040524b4217213b321ce30b61726062a166b05a61043368303c0105d072106da028f061f03da0696030906130),
(0x6f833c0f17257d674eb4d38,0xca00fc05f8017713ba172f413b072c0485100910b11627172603c0105d062a166b04c316451698127f372106da028f06280696030901b50),
(0x37c19e078b92beb3a477,0xca05f805a80407014505de04f41012210611b91037359c1733013335d514c3164515d814be269816711017364e15d115b410e7127f32c81273300910b1162715a61043368303c0105d072106da0039028f06550696030901b50),
(0x37c19e078b92beb3b37a,0x1a90148221824c3124f23fb2645131d05de1165254124073026129a110611b915ea15e900b6127f35a61043303b36380390041303f71091108734d111f0136610d70730066b062712441405262a17321734068303c0105d072106da0628028f00aa03da069603090),
(0x1be0cf03c5c95f59d,0x554017d2252220b2183024f13ba10360664113b011e2112272a173501f0139003661045241300d70732173007340267172603c016da03f71627105d010c227f366b04b4217213b321ce30b61721062a128f0628061f06960613062c0),
(0xdf06781e2e4af,0x18400b513cb0698203b00a606450208011d1736027335dc04b4217213b321ce30b6172101b506960309028f06130),
(0x9172571a440d537cbdf9a3233d9e013b093892137b,0x7702c9050204c021c91121009a31bd132525d81497063e1231122410dc12111309061f0612028f0)]
private def learned13 : Array (Nat × Nat) := #[
(0x5699a5e33d79f,0x59f00513026066613090),
(0x1e2e4aeace1a46f7f9e0,0x738063801a710b52208018414b421b9017210b6167e001e03b32317369823cb0690006401ce35dc073901653645011d1273305d03a9162801b50652028f061f06130),
(0x78b92b8d239e19bd9d6f7c159c,0xc7016803f10044155125f70184153013cb006e23c512311690010612111064031733a9105d01ce35dc05d8163e1224128f00f90612061f06520),
(0x95c6919bda5680ec290048124167137c,0xb00079250634ab3159049700c722311168021116120),
(0xf172571a466f719cdf0567496337d,0x72401fb0249264915cd020212fc030e2664127f369710dc165916601472105d066b03a913090652028f0),
(0x3c5c95c691cf0cdede37be0,0x50204b8160913640551173c173d011a063805dd0044161b064e041300d70472129f173b066b00b6105d01dd369823da028f0),
(0x9bdbd6891c8b4,0x49100a630dd206e10cb2309069600f90),
(0x78b92b8d2337bace9d6e6f895a,0x73c05dd0044141300d7059e11b12551273f039a0638064e04c920b6128f06280),
(0x25701a84d537bacebd68eb6d39,0x1a7057912c913cb007720a602841502049101c91628030906960),
(0x3c5c95c6919bdd674eb737c,0x67803c031212740005d074104c920b615dc001e028f0),
(0xace9d6ef7cd7a,0xd902fc267015cd1),
(0x78b92b8d2337bace9d6ef839bf,0x3e30077234d21000713611a1724704411fb064800d7010c269710dc16491202174104c920b615dc001e019312b00645160711eb116f2249274306641742027f366013c01678105d03a915ff03da028f062c065203090),
(0x245cd2337b026d6ff7c2f3d57a135452024f,0x18c0557044404d605420231234d144d069710dc128f0),
(0x1e2e6919bdab5449a027,0x572001b02ae011a00f6010020771627101e061f03da030905ff028f0),
(0x3c5c95c6919bdd674eb77c1,0xf6037e13cb21e411840044074513e31746006b066d060c11ed149b168f066b174400d012d4155622b004fe01931598224923c01678167e0273305d01ce365f2202174104c920b615dc001e074306641742027f3309061f028f06120),
(0x2b60d2337b78b92b849e68d,0x7450044166d01ed11e4049b168f066b1724a38f037e069920f6000f2202149124c922682064211a0690210020a6369710dc10b6167e0273305d01ce365f23a9116f24fe028f06120496061f030903da05ff069606520),
(0x6919bdbc5c09a24f56ad6fc521be1,0x745006b066d060c11ed149b168f067e005d065f2612028f0),
(0x56c1a466f6f17257093d5aa290,0x23104d6234d172471fb0681064916480472110c266b0749069710dc105d027f34fe00d01556259822733317100f21c9216f21ce362c028f061f03090),
(0x348cdec92024f1381d69a7539c,0x5c02b22511151821fb06480),
(0x2b60d2337b78b92b849ead5,0x5c051112b2206b0542260c11ed11e4149b168f066b110c374b0649138b21842044074a00d012d4155621c92273305d01ce327f365f259825f8136502b0000910b1150813cb074805dc06271612062c028f061f0309069601b50),
(0xd2337b78b92b9a7359d,0x74104c920b6101e05dc0698259c228f0),
(0x6919bdbc5f37e75b2573c6c052277,0x5a104eb25e6173e01a82172257814ae318433b321ce3613028f0),
(0x1a466f6f1756a66fceb64ae,0x63c01ac25a1061714eb232a173e0172220334b43491130a21a7374e02c9107723cb069000640640274d059c22841502020223a910b6101e05dc03b321ce362806520613028f0),
(0x348cdede2f9bf257b4e449e276,0x60402a803fe05e6231d05a1003224eb21b1010623c53317320334b4329f249111f0125221a73366162715d8163e122410b611ce359c23ba1628061f0696028f0),
(0xd22f173ad89deb395a1,0xa603cb220804ae020320b615dc03090696028f0),
(0xd2315acdf89eeb41be1,0x5a105e614eb25841),
(0xd2317d78be6fceb6277,0xa603cb2208018404b423c5110617520751031730d7257810b611ce35dc03090696061f028f0),
(0x1a466f6f17cdf89d895ed39,0x25200320419131d21e812a803ff05e621f715a104eb232a11b10106213f23c530640317320334b4329f2108149704911065175016402231159c223a25d8163e122410b611ce3638003b30b521f013661627161f06520612069601b5028f0),
(0x1a45e2f9bf3ad89db7c337b,0x74f075411c9146a002225d8163e1224131730d911ce360726450052165f2309061f028f0),
(0x4b104812b849cad4,0x2c902b4128415020),
(0x1eb02769df345da6e99c69cbc7638007a23d01d81204ae,0x61d047e203521e831590591031304b8120510c6006b04dd02e1066e1756030a11ac061713a9111a01e026550309065203da05ff0),
(0x8ec691269809c0f4ad2df0a671eb715a,0x3ff01f711e834eb21e90203363800b6159b01050696028f06520)]
private def learned14 : Array (Nat × Nat) := #[
(0x348b4dde36027157935737f159,0x432052a3074367325da119801e9126515d8144e063e120a148d111610dc15e0002915c0107f16271496028f069606550),
(0x4af013e6fa2b2f1b,0x8503bd34ac25f514f315e6265815a10019316915ef01dd362d163e122415ee00f71696028f00f9061f0),
(0x2459a7157e,0x65403e4039601e314960),
(0x1a44920cf69ad567496b59e,0x28c04c9116302191),
(0xd22027df092422b2d3846ab4dc96a8f6,0x4ed045725b8165e25ec209801c214bf1572124f013b028c319221fc2627165506280),
(0x1a4404f9be125c575a70f9d69bab511ef5bf,0x4bb021e245620f533df30290291113b1595109832b22114128231c2115f21e50328049b162715ee066b164a20dd112c200311b5064c05c80),
(0x9c49715948b34dc8e44d5,0x3d104bf044e002916550),
(0x1a4404e24ccdf092e2bb15967b34e1f3ad37,0x5ec009805a101c2101524bf1572124f013b075f000423a80018175e075d011711c716540627166b164a248d10dc10dd112c2655062801b505c8028f0),
(0x4af013e6f8496f16,0x4bf015f03d1001c12d100e007600085159c05fc075a064d061c16051056169715ee00dc10f7164a2655064c0496028f069600f90),
(0x69756cd6feb3b9be,0x35d0249049b1670066b13090),
(0x26f68f556cef822bc95a,0x66402fc121125cd11242249361203090),
(0x9bd809de2e6b334866feb3b59fce089315b3be0,0x42601cd0568129e111a170d361d05c315a300fa054703c00763060b10f01721167e00cd23da00f90),
(0x3c5cd219bf1266f82b3b37b,0x5530764824515e102c6015902b020f726d930e71287160d04aa1600061f03da069600f905ff0),
(0x1e2e690cdf89337c159d,0x1d05d8059f16611041351321890426246b11cd013c0568129e161d011a15a3061904d40418024304dd02e10106168e05ea1765022f029f102300b615e102c6015905022065126f15aa23f120f7272115ff00f903da0309065500aa06960652028f0),
(0x1a4337e24cdf056726f515a,0x5da035202f6137a166e20e803c410f8025622bf343c04761418253025bb20640065126f172115f713f1210615ea12e1068e050220f72655065206100646069600f903090),
(0x1e2e690cdf89337c137a,0x61904dd041800a8143f211a01cc2625076702e10106168e05ea10b615eb13a9150220f7276603da0309069600f906520655028f0),
(0x1e2e690cdf89337c0696,0x1060623124332f4246b2130013c0064161d05c3134a25bb15a300fa003135a4167e0287160d0159006517211766013b11c927680502226f10f7249600f906960309065203da0),
(0x1e2e690cdf89337c17be,0x61d03a6113c35da02f402f61048031702fc0106015902b02476176905f7176603f120f72309061f069600f90),
(0x78ba3d404e47234d91daf7f15babebce677e250,0x52a03c815d8130c1403337823461127267323a6061d1),
(0x1e2e690013ef82b38d3834d91daf7f15b,0x2be05c3146b227e113c076b00f813a71211120721032645011d15fa14d7143f21cc25eb167e00cd23a910f725a810e71287160d072116460612061f030903da0652069600f906550),
(0xf1734866fc499be0,0xf803a712bf3317376c076a0134238b14761530276901c9276805f717660721115903f1250220f72646061f01b50309069600f90),
(0x23d77c37bf34ba56de7a06b,0x50c006d115b343c26550),
(0x6f86f7f15a23c1d6c9e67a0,0x5a1023034eb2424125d2),
(0x690013934d2f7be1cf0defe2b499c23c34f0d2e95b,0x3c3023525a10591011021f6120512c030411051059f008c35f4176f061d113c376e05d800c601ed13c522bf34d2038b153021cf20cd23a910f723b3265500f90309061206460613065206960),
(0x47aab55e7295a,0x68e02e13124368303090),
(0xd219bf013ab549a697bdf0defe2b469b,0x5bb0064077011cf266e10e1232a1451118017710211136b10cd21b500f90612061f0),
(0x690cdf809d5aa4d34bdef86f7f15a,0x5bb00640476077200ac17710211136b10cd20f90612061f0),
(0xf1734866fc4997bf,0x43f050c11cc203a377305eb1287160d03a9115905022065126f15aa23f120f7276d0309069600f9065203da06550),
(0x245d5ab7be4ce12c5eb0696,0x46a062314dd35c3161910fa0),
(0x1e2e690cdf89322b6959,0x3a6061d15da013c33e1043c01590775028520b61432111a0625032a11300287160d076d0774050220f7267e0655069600f903da0496028f0),
(0xf1734866fc49915b,0x1ed021b2515369d1274119b25f423a604a6161d113c327e05c3003e2623046a12e137760134238b177502682645028526361322111a032a11cc22b914e21625013000b6167e00cd2287160d03a91159050220f7276d0432177406120646030901b503da0496069600f90652028f0),
(0x337e0272396f86b3a4f5,0xd3015c168f221b01ed217332361182347401b31648043410d905b715500646061201b5062c0)]
private def learned15 : Array (Nat × Nat) := #[
(0x91734866fc04e472df0defa2b4d38,0x64505e0105213a0349f313c04a6077805c303d9112420ac05500317146a168e10cd261f00f90),
(0x34866fc499be1abeb4e677c697,0x5a1047e311021e8308c3591019a10c602892223166e1205161d16450606032a15da02a8013c355c147613e102c0343c06a0215901ad02e10771023a250220f720cd21ed1655061200f90696030904960),
(0x78b9a4337e24c,0x5bb077a006400ac14ec1771063a223a2779077704321774076d006515a81502226f1159067e00cd20f720e71287160d06120496065203da069600f90),
(0xde79bf01381af7c2d399df345de36ad5,0x1d5036d066e224f006b1065003125bb043c12e101ad0628065200f90655030904960),
(0x122e690cdf89362b4027df0b4e677c95b,0x1e005a1011a14eb222a332a115b3066147613190229177c06450064032210ac110115e10287160d03a910f72608107702c605ff03da0652069600f90),
(0x337e029df09a5c2b426b,0x5a7023b138930243),
(0x3c5cd219bf014ef85e7295a,0x6450052161b1694211a122a377e05500197143d277125fb00cd20f7259d1242077b03da060f069600f90),
(0x47bc5680d7be1cf0a56eb393bf,0x20806221315115b12bf11d713b32628064606130),
(0x3c5cd219bf8ad009f7c337c,0x76e0031146a2523077d21ed14d2078000ac177f021110b6167e00cd23b32608107702c6077b018010f9061205ff0613028f0),
(0x1e2e690cdfc56804fbe1,0x77906bc036b231715ea0781067e05a810e71287160d061f03da0),
(0x245cd2024d014bcee6f695a,0x174022a05c304d603d91124268100cd261f00f90),
(0x3c5cd219bf013d675e7737b,0x1cd0426129e1568111a101b361d048315a305470472078305531245167e05e102c60287160d077b060813da0600061f05ff0),
(0x78b9a4049a027cf0d5f6f7e696,0x661051325d8142624e521cd059f129e15681041311a1065101b324f218905f32483146b161d05c314d4024305a300fa05a4167e05e10287160d007702c600f903da06520628064605ff0),
(0x1e2e690cdf809f7c159d,0x1f50336369511c1061b1371211a122a317415b5018a15d810de2002259f15a61051304331af2530143c2785010615ea17840648010c260b10f014aa1023067e05ba13a910f72608107702c6077b072113da028f05ff030906960655062c00aa065200f90),
(0x456b3c2f1bbdf9a5d2b0af3,0x3c505d8153022ca361b25ff0),
(0x3485671e7295a,0x43d0197377120cd20f7259d1242060f069600f90),
(0xd2024d8ad00a40d79e178ddefd2b6697,0x11a022a37870066143c23da06550),
(0xf1734866fe2b4027,0x66e00f802f422bf309d0315222920eb1208131917852622178907880106121116450317340d10640786072117820077060810b615e102c603a910f723f71287160d077b0646065506280612061f03da0652069600f905ff028f0),
(0x78b9a4337f15a34b6f826f959c,0x39c06dd310210eb209d2140166e20f802e002bf35231229206503152031231915bb020814d2006401b016a200b615e102c603a910f723f71287160d03b3262217211106165506280646065200f9061303da069605ff0309028f0),
(0x1e2e69614b1acc49eaf3,0x2e20373129e156816280),
(0xf172360934d2d37c7ad09c0d3537b,0x6190364011a0168129e23ec357611281691021113da06120),
(0x3c5c8d824d0131a5a6f97bf7ad0a5812cf581381add5aa69a,0x59f0041301d36a115d802642661104f151322e2078c229e111a12c91619003124dd01ad068e078d018905f325c310fa067e00f905ff062803da049606460),
(0x3c5cd2024d0131a59e7226a,0x691068e157621ad129e1031311a12c9222a32e025e102c6049600f903da062805ff0),
(0x3c5cd219bf8ad1a5b7c137c,0x20104ad16140054235525d810b2318104e5216f111a059f1086229e24d5331932c91576122912841402039b178e11890140178f060b139c14b710f0110210a81547051001cf1186029f14aa16d93023078b0106121111b016a200b615e102c603a910f720e71287160d077b078a05fb15f325c310fa067e072113da061200aa06460652069600f905ff0309028f0),
(0x1a40e2f9bf1268098d2d39c9bda675eb409656a89c1af64b1,0x3550157018103e311fb04fe05af007c12ab310b21401619122a00f7261f069600f90),
(0x1e2e690cdfc568d2dbe0,0x360069318821f4169113e32576278c129e111a179105cd04b71202155312fc05470510029f16bc024510053623231715ea079000b610f725e102c600e71287160d077b078a05fb15a3032b25c310fa067e061f05ff061203da0600062c069600f9028f0),
(0xf1734866fe2b4696,0x2e2027a2107126404dd03d0109d21d500c9032a066e206b12bf3523122926a1006503152031231915bb0645020814d20317306404c7132210ac104e118017920101162215fb10b6167e05e105e712c603a910f723f71287160d03b3262806550646065200f9061f061303da069605ff028f0),
(0x4df12b15a04ce4efaafaad5,0x50c00f8246a266e12e133090),
(0x115a34bcdf12b0f1bad026733c2af3,0x4eb05a1110621e0378735ff0),
(0x1a4337f15a34bcdf04d759c,0x1a505a104a214eb210623c535d8146e242a018116a3111a079504020794006d11ed12bf3172214020ae324c3066047616450788040d10cd2287160d03b32211159f1051318723a910f723da061206460652069600f90309065506130),
(0xde695a02680a06b4f1b,0x181011a0514161b03da0),
(0x122e6907bdd67d5a8af8cf09a4c050f7c,0x42c012b009c018116a313710503160d040200f7269600f90)]
private def learned16 : Array (Nat × Nat) := #[
(0x9173480934d2f37c135d67d2b5be0,0x9c06a3142c011a0797161b069501f5027231c10798017405b5018a171710f01106172115ba1287160d000225a61043340202841771221110cd25d810de259f1051318723a910f723da0652069600f903090655028f061205ff0),
(0x1e2e690cdfc56a6f826b,0x5f603a31322005206451797009f077f379904020771224724aa1796067e00cd20f72287160d077b07930211161203da069600f90),
(0x34b93555e6ad5df0c6fc9e4d39,0x110001d32c0300a12e105ff065503090),
(0x78be6fe2b402634bcdf00524b026aab552b7be1,0x5d8001d23c52224146a268e179b025224ae141914eb104a15a1160601e031ed1530232a168f01801694211a1476138b15ff061f061203da0),
(0xf1734866fe2b537c,0x1a8067222f6167c2016066e20eb00f8041822bf3787153021061721179c01ee2061164504d2040d1476147227710284211a12c9222a32e02215079a021110cd20f7277b03b3278a0793064605ff065503da062806120613069600f90),
(0xf1734866fe2b5be0,0x42c009c04350332018114d60783368104fe06480763310c260b10f01721167e00f7277b04aa153a112420cd260d05c303d914721317179305ea079d062c061f00f906960),
(0x78b9a4337f15a,0x64505e01052125a33a3321517833648009f0434179e05c303d91472131715ea079d0793067e077b062c061f0),
(0x122f5a0258d5f44d699c7ac4df2f7cad5,0x1870794577504ec16550),
(0x122e4ae34d89c2b4095b258d5f44d699c7ac4df2b7fbe1,0x2f0684102c30662181040207a0050c2),
(0x3c5cd219bf,0x79402be36db024310422106172117a1026826231285263615c311402473122a043f211a01cc24e2103a349e06250130079f077b00b615eb167e0287160d03a910f7264603da03090652069600f90655028f0),
(0x48b92ba6f7be18add670d362709ad92c533a26b,0x42f0396217f265a11c92402220c318125c3116d21190406347310ec14960309061f0),
(0x3c5cd2115b,0x17f020c342f35c31080211c327e113c061d039623a6165a11c925f515022159022a27a302f610ec16362268111a02bc147d01cc249e0625013003c1367e0287160d03a910f725ee066b17a2061f0496030903da0652069600f90),
(0x11eed7b56c92c6b3f9e1,0x10b061913151530024903090),
(0x1a437c202778d9a7633a9bf,0x144061d15d6013c33a510800),
(0x8f73485e7b7c2d7b8bdc56ab3a02756c934da70915258bc6cd3719d,0x4f7013510c1362d1144008c261d113c313205bb202d07a511b4217f220c37a600ec15f512f611cf124901b5061f03090),
(0x8f734866fa2b424c48a92c5e3669b,0x8c062d061d14f3213c33c0313205bb2433017f201002b137a705f512f6106f166b122411590065126f11c9250225ee01cf124902b020f72670030d161f0309069600f9065200aa0),
(0x47b9a4337d15a12609a922a4b1,0x17f020c31b417a6034407a50659053823cf103135e2147607a806aa2287160d006f166b13b32159024902b02670013b11c92502226f10f7269705ee061f00f906960309061300aa03da0),
(0x78b9a404984b0,0x1cd04a60426129e10ed23cd076240d0166a16911568165d2223211a166b1553124515ee05e102c60159035d124902b020f72670030d17a407a200f9064c061f03da0309069605ff06000),
(0x66fa2b495b34b93cde3737f,0x5d6014402e702b102d4166b161f0),
(0x78b9a40498693,0xc1014404f704f30135117f27ab062d108c217b161d140525f5113c313422f613c03132038b138710fa167e02241159002801c9250225ee01cf124902b020f72670030d17a407a207aa01b50309069600f9061f0),
(0x3c5cd2024c,0x20c0080217f134401b410101315313c04331538210b161d05bb1031361915a30247117b17a925a515c317ac07aa013b11c922490065150222b0226f115900b610f72287160d006f15ee066b167003b3230d17a407a2061f00f903090652061300aa03da0696028f0),
(0x3486f85af624d8cea6fd5b2af2,0x16d0344022a017b111a0287160d03da0),
(0xf173484dfcd2caf3,0x1cd03e30426178c13cd035300d620d0129e16571568165d266b16700553124515ee05e102c602b107a20684161d05a3061f05ff06000),
(0x78b9a426fe696,0x31c03cd20c837063511138f04f0320214b7159c007c1560134420ec055703e3116d105e14fe019312b4122a07ae111a07af05d00254020c0644029905c311cf10fa068415fb167e00f725e102c600e71287160d05ee066b1670030d17a407ad02b107a2064c0496061f03da028f05ff069600f90),
(0x122e6909bdef86b3a24d9bf9a5c09a4b1,0x15501ed1465168f018110d0109c03a3317403dd35c3053a13d9112422472332022a00cd260d0612061f00f90),
(0x78b9a426fe4b0,0x4d60124266d035d01ed149b168f00d01694265d211a10cd25ee066b130d17a407a207b00612061f03da00f90),
(0x3c5cd2137f,0x24904fe224727b1122a07b207b0067e00f725ee066b1670030d17a407a207ad0309069600f90),
(0x3c5cd20697,0x65704f300d6117f2252262d11c92419101d2284204a111a12c923e32579122a32e022150077224703c03132038b12c600f726700224130d17a407ad012400cd2691066a07b305ee07a2030905ff03da062800f9061f06960),
(0x66fde3719d,0x1028f0),
(0x3ded2b4af9,0x205ff0),
(0x9ce3a473,0x401b50),
(0x2f8157c,0x804960)]
private def learned17 : Array (Nat × Nat) := #[
(0x8e048d,0x9069603090),
(0x35eef3ef1e,0x1200390),
(0x1a45e3a75c,0x17028f0),
(0xe34715,0x1a062c0),
(0x45ed5e6f19,0x1d05ff0),
(0x3c5cd2206b,0x1e028f0),
(0xd28475,0x2100f90),
(0x2b3b57c,0x2300aa0),
(0x2469eb6af7,0x2705ff0),
(0x35ed5b291a,0x2803090),
(0x15a40ae,0x2a06520),
(0x5685ab6f20,0x2b00390),
(0x1a589aad37,0x3100f90),
(0x22b2b17,0x33065506000),
(0x6f827031be,0x36061f0),
(0x4df5a72f1c,0x3700390),
(0x12bc8eccf7,0x3b06960),
(0x12b0cf9,0x43069603090),
(0x3c5c4ec291,0x44028f0),
(0x2b65338d7d,0x4803090),
(0x45648f4517,0x4b06550),
(0xd1c68d,0x4c03090),
(0x1c595ae68d,0x5003090),
(0x2b4d2b0d19,0x5103090),
(0x9c95e24d,0x5606960),
(0xd1848d,0x5700f90),
(0x1bd95ae68d,0x5903090),
(0x3c6c4f4291,0x5a028f0),
(0x3c5cd22696,0x5d028f0),
(0x2b4e2f6d19,0x6303090),
(0x9a424e,0x6506520),
(0x4e073c119e,0x68061f0)]
private def learned18 : Array (Nat × Nat) := #[
(0x2bce37ef1d,0x6905ff0),
(0x1bd44e2316,0x6a064c0),
(0x116868c,0x6e00f90),
(0x337d79f,0x6f00aa0),
(0x23d66ba99c,0x70064c0),
(0x91a24b,0x72069603090),
(0x2b55a6f35d,0x7503090),
(0x16f48b8,0x7600aa0),
(0x1eb2f38,0x7804960),
(0x1a444d6272,0x7e028f0),
(0x22dd234b59,0x8406550),
(0x9e4493,0x90028f0),
(0x22f4b18,0x9100aa0),
(0x19f668d,0x93069603090),
(0x9cfc247f,0x9601b50),
(0x1bddeb269a,0x9d06550),
(0x19ee68d,0xa6069603090),
(0x1a45e3e26b,0xab028f0),
(0x3c5cde6471,0xb101b50),
(0x15ae8b6,0xb403090),
(0x8ee276,0xb501b50),
(0x1e2e8f6,0xb6028f0),
(0x35ecd1aad9,0xb703090),
(0x126c8f5,0xbc064c0),
(0x11f4690,0xbe00f90),
(0x11ec8f5,0xc0064c0),
(0x23d66ba91c,0xc4064c0),
(0x1bd4d3935d,0xc8064c0),
(0x11aa8b4,0xcb03090),
(0x11e8690,0xcd00f90),
(0x4dfeb7d15c,0xd0061f0),
(0xd24691,0xdc028f0)]
private def learned19 : Array (Nat × Nat) := #[
(0x1a6cad4,0xe004960),
(0x1672b36,0xe204960),
(0xa44ee759,0xe506550),
(0x122caf5,0xf3064c05ff0),
(0x9ce42473,0xf501b50),
(0x2b54d1a714,0xf603090),
(0xd204af,0xf7069600f90),
(0x3c5d5e668d,0x10005ff0),
(0x15a42ae,0x10506520),
(0x23d9eb8add,0x10903090),
(0x66fe2bd39d,0x10c062c0),
(0x62c315,0x10f06130),
(0x22f5159,0x11606550),
(0x9ce3e473,0x11801b50),
(0x15e44b0,0x11a03da0),
(0x92c04e48f,0x12c05c80),
(0x25644f4297,0x12d06550),
(0x1a45e3e75e,0x133028f0),
(0x23dd234f59,0x14e06550),
(0x12c922032,0x14f028f0),
(0x1bd66ba271,0x154064c0),
(0x1a44e2c8f5,0x15f064c0),
(0x1a45e3719f,0x165028f0),
(0x4deceb4715,0x16a061f0),
(0x1a45e3606b,0x170028f0),
(0xe6c474,0x17104960),
(0x9e4491,0x177028f0),
(0x1a45e3f1e1,0x178028f0),
(0x9c8ee761,0x18201b50),
(0x3d66f3ef1e,0x18506550),
(0x1a5c4d6959,0x18706550),
(0x3c6c8f4491,0x198028f0)]
private def learned20 : Array (Nat × Nat) := #[
(0x1c588e44f5,0x19c064c0),
(0x26715aed5d,0x19e03090),
(0x1245e3e47e,0x1a1028f0),
(0x93c4eccf7,0x1a706280),
(0x1a72d36,0x1ad04960),
(0x1ab2ad7,0x1ae065503090),
(0xe2c715,0x1b606130),
(0x4deda72ad5,0x1c903090),
(0x3c5cd2315b,0x1ce028f0),
(0x1a4633af1b,0x1dd028f0),
(0x3d66f42f20,0x1df06550),
(0x2bcd338f1d,0x1e005ff0),
(0x9dc634759,0x1e206550),
(0x2afd37f,0x1e304960),
(0x26715eef5d,0x1e705ff0),
(0x124055e24a,0x1e906960),
(0x235cd1ed59,0x1ec06550),
(0x277cf3c,0x1ed06120),
(0x1eb2af7,0x1ee065505ff0),
(0x9c095e24d,0x1f006960),
(0x12406046f,0x1fd060f0),
(0x1a466b68f5,0x1fe064c0),
(0x25648f4497,0x20506550),
(0x3c72b3b35b,0x206064c0),
(0x2af937d,0x20904960),
(0x1a4637ef1d,0x20b028f0),
(0x4dfd22a9be,0x20c061f0),
(0x2b766f8938,0x21003090),
(0x26f8f38,0x21106120),
(0x9dc534759,0x21606550),
(0x26f935d,0x21d04960),
(0x26f717a,0x224061f0)]
private def learned21 : Array (Nat × Nat) := #[
(0x93c4f4cfb,0x22506280),
(0x4564e2e273,0x22d06550),
(0x1eb4f59,0x22f06550),
(0x2b5d234d5b,0x23303090),
(0x2b651e8f38,0x23703090),
(0x1e70d39,0x23a06120),
(0x1ab2d36,0x23c04960),
(0x3c6cd1aaf3,0x23f05ff0),
(0xd2068f,0x242060f0),
(0x162aaf2,0x24403da0),
(0x26f6b15,0x245061f06000),
(0x35ed2b4ad9,0x24903090),
(0x9c0e024f,0x24f06280),
(0x124091,0x254028f0),
(0x1a400d402f,0x25606100),
(0xa04e004f,0x26406280),
(0x1bd452c271,0x266064c0),
(0x3c5cd2315d,0x273028f0),
(0x3c5cd2315f,0x27f028f0),
(0x3c6c496491,0x281028f0),
(0xde4470,0x28703da0),
(0x1eb6f3a,0x28b064c0),
(0x5e7a77f17a,0x29206460),
(0x23dcd22f59,0x29306550),
(0x4ded22a093,0x299061f0),
(0x4dec0e6715,0x2ae061f0),
(0xeb2477,0x5d106550),
(0x66fa33937f,0x2b1061f0),
(0x2b55a72918,0x2b603090),
(0x2af8b36,0x2b704960),
(0x4564d34717,0x2bb06550),
(0x456ab3d3bf,0x2bf06460)]
private def learned22 : Array (Nat × Nat) := #[
(0x1a5d2b37a1,0x2c006550),
(0x15e42b0,0x2c303da0),
(0xd2068d,0x2c605ff0),
(0x2bcd2b0f19,0x2ca05ff0),
(0x456ab3d37f,0x2d4061f0),
(0x126c494,0x2da04960),
(0x166c4b4,0x2dd04960),
(0x1a4049e26a,0x2e006280),
(0x25615aad39,0x2e103090),
(0x1ac049e26c,0x2e206280),
(0x4580622f5,0x2f0064c0),
(0xd5c68d,0x2f103090),
(0x2b75f388fa,0x2fb03090),
(0x11e9ab24d7,0x2fe06550),
(0x4d6c8f44f5,0x2ff064c0),
(0x1a6c8d4,0x30604960),
(0x456ab3937d,0x317061f0),
(0x1bd40e2116,0x31e064c0),
(0x2bcde371a1,0x32105ff0),
(0x4d6ce346f5,0x327064c0),
(0x56fde3d35d,0x335064c0),
(0x23d6b3b35b,0x339064c0),
(0x12f4915,0x5f306460),
(0x2af8d36,0x34a04960),
(0x11e96b24b7,0x35206550),
(0x23d523535b,0x35e064c0),
(0x1bd66b759f,0x360064c0),
(0x4df77c37bf,0x36b061f0),
(0x9319ee4b6,0x37906100),
(0x4df4eb8715,0x37e061f0),
(0x6008d,0x5fd06960),
(0x1a68d6eb59,0x38606550)]
private def learned23 : Array (Nat × Nat) := #[
(0x1a6c4d4,0x38f04960),
(0x2afcd36,0x39604960),
(0x92048f,0x39a06280),
(0x15eaad4,0x39b06120),
(0x4564066317,0x3a206550),
(0x15a44ae,0x3a906520),
(0xa04e00af,0x3ab06960),
(0x26b715a,0x3b306130),
(0x4a024f,0x3ba06280),
(0x12bc8f4cfb,0x3bd06960),
(0x2b00d36,0x3c704960),
(0x634315,0x3d5062c0),
(0x4ded2b4915,0x3d9061f0),
(0x26baaf5,0x618064c0),
(0x24004e24f,0x3fe06280),
(0xd2ccf7,0x62206280),
(0x4564634317,0x41606550),
(0xd5e46d,0x62406960),
(0x9815e250,0x42206960),
(0x2f7d57c,0x43204960),
(0x66ff7c339d,0x434062c0),
(0x1a5c0d6959,0x43c06550),
(0x456522e093,0x44906550),
(0xa6c254,0x45304960),
(0x26b6af5,0x637064c0),
(0x126cad9,0x63f04960),
(0x1a4d22f159,0x48d06550),
(0x11e9eb24f7,0x49906550),
(0xd34559,0x65306550),
(0x45640e6717,0x4bf06550),
(0x1c055e02d,0x53b06960),
(0x8f72575e79af735a9bf1a58962d38,0x7a50538259811b427c50556117f21ab0)]
private def learned24 : Array (Nat × Nat) := #[
(0x1e2e690,0x651058d011921b41181031534b7102d2560131935570229140208200491189805d0022a0644080705c3129e20fa088807b4057611cf16910124066a07b307ad030d188017a4067005ee07dc07a2087e184d15e107ff060d085b07f617ee067e0),
(0x78b92b9a739be,0x74d030d15ee082108990),
(0x78b92b9a7337b,0x74f06982820059c2899089a0),
(0x1e2e75bace00a449f59f,0x81c0208018414b427ee08990),
(0xf17cdf9d6c052277,0x67105d807fb075348990),
(0x3c5d5a79bf34d934ab41be1,0x63c01ac25a1061714eb232a182108990),
(0x78bab4f37f37c1269351e3759c,0x59f063e27d005d8041813c52106189e020330eb2208130a281c089d089c02c9107723cb0690006407d5082107be05dc085007ee0640269828990),
(0x3c5c9624ae6bdb4e55a8f1b,0x81c01a907561148216f25dd010610f017a5341300d700d934aa189f01b92739080f069827ee07d50899087e189a05ea189b050202841),
(0x3c5c9624ae6bdabc9a72ad4,0x81c02c91088107723cb0690080a01a9008605cc21482106116f24c31052317b264518a00284150207ee084b07be05dc065f2899087e189a05cf15ea189b0),
(0x78be6fe6f8ad54accef8499be0,0x87105da087502f610e800eb066e241820f80106185007ee0476168317d508990),
(0x1e2e4b125735ed5e4d39,0x7570604026205da02a8063c25e625a10110232a18a2006404b816450476138b147227fb184f15c21666285906831671263e23cb0861219a14dd069908a105ea189b089a081d07d5082105dc0850089907ee0),
(0x1e2f37e25892b9af6af2,0x86903c0246a14f313c53822162d15d817a5117b1844163e159811b4268218380556117f268e18a307ee07d50821084b08990),
(0x78bcdf895cd7b01489de2fed38,0x38b084414ae259811351556117f27d5082108990),
(0xf179bf12c495cd7b,0x80a05cc25d51106116f24c3105238440645138b28a005ea15cf17531861189b089a08a5062d15d81671109b285317ed03cb0405080008a407d5084b05dc065f28990),
(0x3c5daf537c78c09349a8277,0xa0052412c910882508107723cb06200162110617c004c31052311d2046264514be26981753184a084b07be05dc065f25de05df1614067015d815a615b905f8136507b907eb062718990),
(0x78b92c5af4f187ad01344ec24f,0x1bd01201743172214be02082164181c07f818990614067015d815a615b907cb0),
(0x3c5c9624ae6bd34e5e3095a,0x6450052169811062413111f30eb2208262027e915dd2077175632c908a808a702841502040208611478268307be065f2850089907ee05de067015ea189b0),
(0x1e2e4b125735e9a72f18,0x89f02841502019a240527ed1645075300bd2472238b110118a905d8167e07f817d50899087e167015ea189b0),
(0x3c5c95d9bf9be3c6eb38ad4,0x89f02841502087e1),
(0xf1725892b9af4d39,0x7570604026205da02a8063c25e625a1032a111028a204b814dd08ab07fb13cb06900064084f147226982640266628590683164507d015c2159f0671263e28aa05ea189b081d07d5082105dc0850089907ee087e16701),
(0x1e2e4ae9bde786f7ef1b,0x22073e060725d8163e183808990),
(0x3c5de724aecdfb4e33c337c,0x5d5043e02c200ef10b010e633f4183405a813f1215903ec250813cb07fe105c18100747111d264518ad0168055120f0153013c51121246a284a07d5082107be05dc00e716271609020215d8163e1838068e18990),
(0x78bcdf89624ae,0x64506981052174322fc2664186918ae01b42682117f268e18ac067015cd18a60821084b065f2899066a0),
(0x78bcdf895f37d,0x64e06382725001c03e4072a14c925951231186915ea07ee08210899066a0),
(0x3c5c95f37c9bda3d1e76d38,0x7ed07530638259e1725001c046a211205d8163e183808990),
(0x78bc5f4eb6477,0x30d0753264e27ed082108990),
(0xf1779c92be6f937b,0x7530754230d24c9349117c908b20698259c28b105d8163e15951231183807ee082108990),
(0xf1723b3d6d5a5be14ce01e8120027,0x7d707587887082108990),
(0xf17257cdf16739bf23b45f449959c,0x3ad0312088b031d28b4060402a805e625a104eb2752232a110623c5364027c3020334b43645013f2208140d106408210850089907ee07c90),
(0x3c5e6f42761262461e30026,0x88102c9125214c020320325231d20ca167e07b907eb0627189905e9068e0),
(0x91725789d80ec95a48c009c9b224b,0x5de03fb311534ab33252),
(0x78b92be6f937a3ad91d856317d,0x349000714e804d9182818b70218188708b6063e11a927e51148286111bd166100f016830106173725dd04aa147210d9341308b5082c0366175307ee067e07f8162717d5089905e905ee168e07c906380)]
private def learned25 : Array (Nat × Nat) := #[
(0x69724855f4eb2b1968c92cc04f7bf,0x828080104ab27d02087011f04181),
(0x78b92be6f99bf3ad91d9e3675958cb464966027,0x8b4060402a805e625a104eb2203313f22081064032a10d9110628b907d50821063800eb27c9085007ee064028990),
(0x78b92bf37e75b23b00989efbe1,0x3ad088b075227c30203313f2208106400d917ee0821089907c90),
(0x3c5c95f37c9bd1d6c8ecb1478dc5e8eb224c,0x35c0368188b087f27c3036617d023d201bb2346016204181095010618bb084f11b9229a33120541131d28ba04d1162717d505e905ee163800eb25a6140117c90850089907ee07e5059f0),
(0x3c5c9624af9be4de8eb6476,0x7520751010620d7216230131366082c28bc02121671263e264505d805b118b8085a084210eb240527c9062718210850089907ee05ee1),
(0x1e2e4b1257cdf26f475b,0x5d8067118b2285318bd08990),
(0x1e2e4af47c35f0e3424d,0x46205de10111407387b05f81365022715dc07b907eb062718990),
(0x3c5c95eb393ad35f0e34490,0x21803d6209835a811ca131d05de101115412407387b07be00e7162718bf04be25a617ca0683038b27d508990),
(0x3c5c95eb39cdf9d6af7e75e,0x3d6021815de1881014530fc15a810ca05f8081318c004f4143e10e717b907eb062715b105cc081411f5173720523645165f2695169818990),
(0x3c5e6fc4b1,0x845031d021802272572039e21ca149d05de101118c015412407387b063805d508c105cc081411f514be2106173725a614c3105237ca0695164516830698138b28be05ee15e905cf18b308b008af062717d5084b05dc065f2899066a0),
(0x78bbc611f137c126935049ed7a,0x7cb016408a706140),
(0x78b92c0eb57bf,0x88081c180a01a905cc216f284408c302c912841861168e0374316810772384122306810148264804c310bd1803066406d8259e17ee07f8184b07be062a07db13cb080005dc06451698185c080714be25a617ca0683038b27d508990),
(0xf172574676f7cd39,0x10605ea1052389b089a065f28990),
(0x3c5e6fc75a,0x5202fc267015cd18442598155618c508c406451698138b27d5065f2899062a08c20),
(0xf179bf5efb37f19d,0x598084405561743047218c5011d284a07d50899062a08c208c60),
(0x78bcdfaf7d9bf,0x79c0077206b0223066e1606082a032a18ab04ec110628690472261b2640264508c707d5082107be062a03cb0800080718c205dc08990),
(0x3c5e6fd9be,0x82204f300d613c0325223e32844134d24191077262d159817cb004a1223063e1556117f21ab0579169102311838089a130d167005ee07d5082107be066a062a03cb0800080718c205dc089908c60),
(0x3c5e6fd19d,0x16f01a927c2181c08c301bb12c913712077228417b60223086115a6168e0681041815b901482742347217c0063e14c310bd111d25c207ee07f8184a07d507be062a089d03cb0800080718c205dc08c60648080306d8266408c818c9084b08990),
(0x3c5e6fc026,0x1a8067222f61016066e20f8079c02c9267c264028ab0664084b08580530281c20eb04182787173a0472261b262a064508ca082107d508c8185007ee089d08c903cb0800080718c205dc089908c60),
(0x1e2f37e,0x32a060628a20223207738cb082a08580530278718ab073a0472261b2640264508ca066408c818c90800062a080718c207d50821084b07be08990),
(0x3c5f37e95b,0x73a01061737018028690530347227d5085d18cc082108990),
(0x1e2f9bf9be5efc95d59c,0x85508ab08ae2645073a040d1821083501bd15d8163e159f17d0087e168308cd07f818990),
(0xf1725734e4962af2,0x8ac08a32),
(0x78b92b9a72af2,0x8cf08070),
(0x1e2f9bf9be5efc95d9e1,0x1bb037128c358ac3844216f15cc081411f512c916951077261b180008d002841502085528ae27be07b605a617ca083501bd15d8163e159f17d0087e168308cd07f818990),
(0x1e2ef7b9be5efc95cf18cf0246abc2d39,0x81c008811a9080a016f27ba07c218c302c9107723cb029a18000284150201b918d00855289b07be05dc01bd15d817f81148289907ee0),
(0xf17cdfcdf2f7e4ae,0x8c4072617421202168e18d204c310bd1645180f129d18d108ce063e159f17d00660187e17f8184b05a617ca068308cd06d828990),
(0x78be6fe6f9be0,0x845031d021802272572039e21ca149d05de101118c015412407387b01a9263807c9064515d504be269818c1014828be05e900f018b30737262a18d3010617ee062715dc085d18cc0821089905a617ca068308cd08350),
(0x3c5f37fbe1,0x8cf068e07c9275507ed118413cb07e90208080700d9161b06982645005215dc065f24b4285d18cc082107ee089908cd0),
(0x3c5f37e4ae,0x3e3074c1746020212b00193189b15ea084405cd02fc066418d4184b089908d508cd0),
(0x78be6fd1aa24d,0x26701f93725375313660227182c262715dc06480803084b05d8163e183805ea08d418d5089908d60),
(0x78be6fc04cad4,0x567072f25d507531143025200a9155405e50832088b07c70267128d011e280305d8163e183800f0173721cb117d28d700dd187b072a18d604b4285d18cc07ee05ea086918210183066418d4184b08d505f810ca17b907eb062718990)]
private def learned26 : Array (Nat × Nat) := #[
(0x3c5f37e026,0xd70325072502d108d800ca167e07b907eb062716480803084b08691821069715ea08d418d507f8189908d60),
(0x3c5f37ead5,0x4d003492828185a0007132514052638041300d7064e072502d1067e0648080308691821069715ea07f8184405cd02fc066418d4184b089908d508cd062a18d60),
(0x3c5f37e75b,0x45013b14ab3887082805dd06380413064e08cd08d9037d072a18d604b4285d18cc07ee05ea086918d418d50821026718da0803084b08990),
(0x3c5f37e490,0x7280045072f28cd0183066410f01737228d037d02671803084b00a915e5083207c7011e28da072a18d604b4285d18cc07ee05ea086918d4182108d5069818db08990),
(0x1e2f9bf,0x357013b143e188105d510fc1638281318dc0645169818db026718da05a818d900f0172a173728d6086915ea08d418d50803084b00e7162714b4285d18cc082107ee08990),
(0x3c5ce28491,0x25304ea113b145615a11881034737bb12b010fc15a8181505b4136510ca063825f8081310e717b907eb0627176237f7184a030d182107d5068f066b165f259c0822085418cc089905ee08dd0),
(0x1e2e49026a92bda7a477,0x4ea0253181505a8117d0227208a25a112c1125527bb15b415dc00e7162717f7184a0601066b108515fc00dd187b059c0822085418cc089905ee08dd0),
(0xf17248135495ead4,0x2210252217d288b082c04ab1366144401e400b318df03df08280456137d028d06271601068f065f249b166b17d507f7184a059c0822085418cc089905ee08dd0),
(0x78b9c509aa4af,0x32501e400ca154205a8001c134702d108e0067e00e717b907eb062717f718cc084a069715ee07f8182a068f066b18dd065f289908de0),
(0x1e2e4ae,0x3e3074c1746020212b00193176237f7184a030d182107d5059c0822085418cc089905ee08dd0),
(0x3c5ce2824d,0x1e402c103660227182c262715dc07f7184a00dd187b08de059c0822085418cc05ee006b18e118e2068f066b18dd065f28990),
(0x3c5ce284b9,0x1e4025202550221008a17f7184a0601066b108515fc08de0881113b08e118e2059c0822085418cc089905ee08dd0),
(0x1e2e714,0x444039012c108451098117d08e408e3006b113b08e110dd187b08de07be052717ee07f7184a068f066b165f259c0822085418cc089905ee08dd08e20),
(0x1e2e493,0x4d00828134923251007167e076237d501e404440876146a159c08220854159e07f718cc084a066b1638085a0405264e081018e505ee030d18dd08210899062a18e20),
(0xf17,0x221017d225228452881113b08e022d138e6082c0366163801e40572064e08761852181018e508e2046a159c082206971854130d166b160105ee059e08dd07f718cc0821084a062717f818990),
(0x115a,0x59b08e70),
(0x115c,0x60508e70),
(0x1158,0x61c08e70),
(0xcf7,0x64d08e70),
(0x117a,0x80508ea0),
(0xb17,0x7c608ea0),
(0x1240d22ad41384def7c24b9128acd9e3b35a,0x571087f24f90250028d00cc108a1221059c05fc0601080f131f22fd3323117a2163263c28e80),
(0x1a444d5be13cea3ee33827b,0x7e603cb208502ee04ac24f3165810193584262d163e18ea08ec0),
(0x490348ab509247171264def7c2026,0x65804f3301934ac358b207b183908ef082215ef059a28ee05b8207404ed185614273881131d22c9117d262d163e144e27f9189317f81104084d165007e2183a032828ea08e908ec0),
(0x24812bd5a824b2491c5e6f7be1,0x5810304222021e8388202a805f51074088c002220fe260725ef059c232a113b2761284508f004cc132825d8163e144e27f9112a389317f817ff185715720896182c0104083a084d165008ea08e708e908ec0),
(0x691125ef85abb9bf4ce009c8e44d7,0x1f205f425a110f405e612a811e8014a13040),
(0x4af125ef85e3671b6aeb5611ae027,0x2a802a2060420981887258108f2032a176125c01640281107ff18e70),
(0x348ef85e36f9d,0x65804f3301934ac358b262d163e15ef082218ea08ec0),
(0x490257b4dc496492df0b3e8498f1b,0x31d08f30427216014ed0220207b38f4088c04cc1022255d207f1607287b084d165005d8163e112a389317f817ff18e908ea08ec0),
(0x1240d2249256b6f859f424c8ceb5626b4f9c,0x98031d0581042722e312ac10bb217a01e6151a00bd155c031f144c1085289317f81160187b08e808ea0),
(0x4af125924b7c319d6ac235df3a027,0x98058102e3165e00bb21e6126900bd155c031f1761212a389317f817ff18e808e708ea0),
(0x6f84e2c4b9127d674e3af1c,0x295037003db05bc05a11601031f28e80)]
private def learned27 : Array (Nat × Nat) := #[
(0x490257ab50496492df0b3e8e2c24c,0x14603cb08ee761e08f807ce03ac01c2108a10dd1601059c031f25e9117a27fa14273419131d22c9117d28f708f60160159a169c064518f5087b084d1650044e27f9112a389317f81108180e07ff18e808ea0),
(0x3799a4516bbe138b09c5a72f9d,0x3cb036c06150425126907fa05ee15e9059c18f41),
(0x24712bf7c224dcdfa3edab6f1a,0x227002512e3116011d3055c069c064517ff1),
(0x91c4af69b892c925be178d9c6c498f1c,0x31d042728f3016014ed05ad05b814cc155d212a389317f8188c0022260725d8163e17ff18ec08ea08e90),
(0x6f3348ab599f55bf013893af7f57c,0x52a0673212e1866251d14b322cd25c0109a107f180f05ef069c10a717b815d8163e18ec0),
(0x3799a45af649226a2b5b7c0cfa78e56fc04e24e,0x81405cc20db021821e620d120bb30bd16451581180f15ad00bf08fd06d8210617c8213b27f8166b08e808ea0),
(0x348ef8092424c2484d68e3557d56c3c71e3d59c,0x7c8010600e32385311721c32427226c217a0208189317f818eb08ea0),
(0x691df0124804e24c127b4de6b471aabeab61e38f1e,0x10605cc17c8201120dd246221c22098111411c3183b0097142008ff066b064a28080196089317f8189605721845162715de18e808ea0),
(0x691df012495ac027126093da6ef1a,0xdb01e626da02e331f520981814068d09000832015d10a72160149d13bb159a169c06951645166b08080196089317f815721845162718e808ea0),
(0x95fbe067d124804e24f,0x4b303e622cd2829209a10a717b810bf210617c8283204f610dd249c11c2207b309810fe280f081105ef090107f9101c380e089605721845162715d8163e166b012a37d1064a28080196089317f817ff18ea08e908ec0),
(0x4afdf0124804e47278e34deaf824e,0x51d012e25b2052a15e31673288218fe4627144e249c15b810a7112a389315de111531bd188c17f815d8163e17ff18ec08ea0),
(0x257ef8092402778dbc71a6f57c,0x5b205e313e626732829288210981902390300a7112a38080196089317f8181105c0107f162717ff149c15b818ea0),
(0x12bf7c0492013bc6de38d37,0x17a0534342730981117113b00dd10e317c81106015d10bf35ad0904044e212a37d108080196089317f81811080f0150282217ff18ea08e80),
(0x2579242b38d36,0x82e001c14d217f907ff1),
(0x4afdf0124804ef1b,0x7b0882049c05da04f625e6283219051906015020fe282215ef066b064a2196089317f817ff18e908e808ea0),
(0x257ef80924027,0x7f9044e301c38fe780e035a12ed01e620bb35de18320581115d10bd13bb1902069c064515fc0907064a2627166b0196012a389317f817ff18e808ea0),
(0x12bc924d36,0x697068e12d1181d17f907f817ff1),
(0x12bf7c00267dfcdf5af759d2481a384e71e1,0x1cb04c4217d210e222723cb02f21183057a045530971814133a02b2280e02ed066b07ff17ce05fe18e80),
(0xdf0467eb3b1e0,0x6da00db31f528e80),
(0x4afdf01249f7ed38aceb56a3c2490,0x3db017d262e082c0183037031040455390a11c210dd12b2287b062712c919080523244e25de148516540909089317f8180e02ed066b081417ff18e808ea0),
(0x918d3718b0459eb48bb69c123c4e28b8,0x2d904b011b2166304fa16650382019905ca0),
(0x37c024b69b8c5822cf1c78f35edab8f5a46c235117737d,0x863000e082d1616029605e402dc32a0255e25a006651316153a05cc045511831442390d07da23b9367a20dd07c817de183b0),
(0x6f80496d3756a1c5862c11678d467de38f1e6bdb571eb4491,0x443029611b2166301da14fa1665080c0382017c07db067a2153201101b925e905cc059c11061112190e04db130011c221a015fe0689057a233437de165b066b07ba183b0),
(0x257ef8092559d,0xe4046201041227182c231d1011142725cc07fa010615e902f217c8259c11c3190c487b090f083b009715b200a915de181415bc05e5015d190b0832069c032313bb17b51420033a035a14aa12ed01501627166b0196012a390806540909089317f817ff18e808ea0),
(0xd239bf56b3d6da737bf78f09cd16af1a,0x1530385126c25e900a720e4159c169c06451),
(0x69169bd672f7eb36,0x80f059a20bf017a185618ea0),
(0x95e492bdf8935ab8f1b,0x82903e610a7187b00bf2227184c080f062b0196012a389317f817ff18ea0),
(0x95f9bf2493d6dab6d39bdfd6fc49af1e,0x1da080c029c01c3055e0385126c217c07db017220a720e41911159a169c06951645191301fa140c15cc05ed15b2012a37de119608931909011531bd17f815d8163e1104182c262717ff18ec08ea0),
(0x337ed5b1399a3c91cf1a,0x2e3016010e4169c06451),
(0x257ef8092537c,0x9a02cd37b814b310bf2913180f05ef091507e6187b022713cb266217ea053509140104182c231d14272912049c110611121837062715d8163e166b0196090806540909020811e61910012a389317f817ff18ea08eb08ec0),
(0x4afdf01249e3624d,0x4f60832149c17c8007b30dd27e611c223cb283a125e01041227182c262719090916062b00fe25ef066b087b084c0196089317f817ff18e908ea0),
(0x348ef81a6f37d7ce123a6b668d,0x83204f617c8049c10dd207b353417e617ce18e90)]
private def learned28 : Array (Nat × Nat) := #[
(0x4afdf034ddf38f1d,0x7b0882049c05da04f625e6283217ff166b08e90),
(0x257ef80924f1b,0x36807d810200329011e20a9155407c815e5091903cb0918017a142731cb131d217d29170183087b00bf30fe284c080f062b05ef066b01960654088112c9144e2909089317f817ff190809100831191608ea0),
(0x4afcdfb4ddab6f1a69c093409a48e,0x2d9087d03fd1641262f03f5022704b0191526390104182c262717ff18ea0),
(0x12bf7c0492,0x183043b344235ed15b20662203d287b191b05ca1425183a1104149c182c207a05b811170380142720bb283201c7117a00bd13bb159c059a1645191a05ea091601e619100654090907de112a31960627189317f817ff166b08ea0),
(0x1be09bed6fc91f35a1268135ab668c,0x442018303b9343b387d05ed15b2080c06622275036505ca17d2087b18ea0),
(0xde7be09beace2b7e48f8cfcd6966e24d0131c5809ad5b,0x16b054501da154c0172243b35ed15b2017513b025ce25be2629287717de07b913c903800425291d0),
(0x6f3df04df56715bf247d67233f35a1268098e2c04d,0x87d080c03b90275036507d207cf051f01e6091e087b117a08ea0),
(0xd235bf59ba3d896a4730192df405068c,0x677015e0634103417ea10c2231013cb15e405ca16271),
(0x12bf7c137d59c56fc91f59c8cec67e6b424d,0x17505be287717b913c903800425292003880183087d11d43240038e007a191f026c20e4183a1104182c27d1262717ff166b08311208117a08ea08eb0),
(0x379ace00648b4,0x17505be287717b913c903800),
(0x6f3df013cd6702afabed6fc922f5b8cee70566e717,0x4a303af17e70565231010ca00c511f8221a27b90897018305da068606030572053f03413074083a0896167d266b08ea0),
(0xde7be09beace2b7f59c8cfcd68e2c68d,0x16b054501da154c0172243b35ed15b2062923b025ce25c107de07b9192213c9038001e6142527cf117a0),
(0x1bcf7c137dadf923eb3935a24622e4092471,0x43b018315ed1442351f13b9387d05b200ca10c205ce25c108ea0),
(0x1bcf37ead469c123deb735a2399230def7bf,0x27805b0120d226715cc0439225f280610ca067a006c3257043b14851112284e0),
(0x12bf7c0d3769c123eb38f1a,0x66200ca163408062677215e0310118309260034192505e405ca17d20924026c25ab138e092301171921017a06d5359a169516451627166b07e4191c01c7137d08311112249c15b8183207c7011e2654089317f817ff187b120818eb08ea0),
(0x1a4737e4f369bb4e0922f1b,0x13b08810759200610ca07b9084c16870627137d0654089317f818ea0),
(0x6f81a6ead469c56763c2f1e47a22e48ec24e,0x62e042d3183043915cc126722182567339e23d316771029013b15de148512ed066b08e80),
(0x6f3df034dd5a8d38247d6763c2d5a78f23d0494470,0x4550183153a262e186a26b778451929062610ca021a27b901122420066b08e80),
(0x4afdf034dda7048f,0x40c05cc048f254c136f25bf17e0188a02dc355e386415c717d213b020ca266515c1092a090fd83b009715b2080e081415bc0420033a02ed090b092716951928087b1627166b07e4191c05de1485149c15b8183207c7011e2654089317f817ff18e808ea0),
(0x379b4dd1aa48d,0x1c2083a17ce160327d217b918ea0),
(0x56c4df5e3cf209ad3d6e73d7bf,0x278020d234f35cc043b1),
(0x95e71678f56712b759f,0x677020f0537064f21e605ed06341),
(0x12bd67068e18b09b966e24d,0x3fd007a062f0240222707ff1),
(0x95fbe069bb4e0e2c471,0x3ca06771161138e05c5217d2117192f01bf21da1172292e011b0183092d05b01267117a04392097284e057a12d91334387d059a1695163410ca10c20687268025ce25c10650166b011221c715de1485149c15b8183207c7011e2654089317f814b01639092c062717ff15fe15ca15e407ce01c210dd192b08ea0),
(0x22e449631625cbd711f8b7d,0x334031001cb0),
(0x348ef815a8ad89bebefeb7e8b97adcd6849631625c9bdc8e6f1e,0x63201c304b4192d4385143b1183193105b014c4215e2267167714392634166b0831184e0),
(0x95fbe069bb4e0e2cf5b9ad2cdc04c316,0x3290645036810e42172226c04b4328c13cb066215e327ea0932067f038e0034117d2117192f02d9166b07e4191c0485111221c710a915e5049c15b8183207c7011e24b0163905ca17ce01c21930088b028d0654089317f810ca192c00dd192b062717ff18ea0),
(0x95fbe059c55f6b7e7163473d6d66e317,0x69505ab262b226c03cb19206388067f038e007a13f526410183087d11d437ff17ce08ea0),
(0x12bf7c0d3769c1c5ab3935a,0x92d05b01183126713103439221e215e225f226c27fd180615c0238e00341117192f093312d91934017a0627166b048511c718311112249c15b8183207c7011e2654089317f817ff14b0163905ca17ce01c210dd192b0930084e020818eb08ea0),
(0x95fbe069bb4e0d1cf1b,0x2001cb1368217d248602650183082807d810bf33cb02272928180f062b05e0066b07e4191c037d0831111220a915e5083207c7011e2654089317f817ff17ce08ea0),
(0x95fbe069bb4e0e2c026,0x3db0370362e02c9118300292455367f12b2290a190f017d20ca111220a915e5092c0627180e042005bc05b2049c15b8183207c7011e222722f2157a00971814190b069515de14851654089317f815fe17ff133a0935159a1936066b01c210dd192b08e808ea0),
(0x4afdf034dda70716,0x9290626109839370114157a00971814190b04200935159a1695193605ca15fe17ce01c2180e066b05de14851654089317f817ff10dd192b08e808ea0)]
private def learned29 : Array (Nat × Nat) := #[
(0x1a477c04f369bb4e0e2e491,0x923017a06d5359a16451928062711c7137d08311112249c15b8183207c7011e2654089317f8120812ed266b08eb08e808ea0),
(0x257ef81a6ed38,0x28c023e117a0569159a13ad25e0117d288b048633d11828093901a81117187f282c018302081104034132ed2074083a08961938049c15b8183207c70831137d01c7128d011e21122627166b07e4191c0654089317f817ff18eb08ea08e80),
(0x4afdf034dce2ef1a,0x1900095082f263013b6150024e8081b133b27e7056523e920ca01c80633068607e3004007ec0894085020a700eb13412106153f05da05ea137622a610bd159c159a169c064517e4191c0654089317f8193a067d289612ed266b07b90603083a062717ff18eb08ea08e80),
(0x48c78d9e7d1e824a,0x673081810ca04971),
(0x257ef81a6e717,0x28c031d284c03d1193c07f2085020eb152a00bf2912010617c8291900fe280f05ef093b07b9082c0603010402ed283a020a1896162715d8163e17ff166b091c093a08eb08ea08e808ec0),
(0x12bc926f1badfacdeaf824b,0x4b307e613e623cb2829225e0227182c231d10a7128c2040387b0265084c062715e0062b085020eb12cd209a17b815d8163e180f05ef07ff18ec08eb0),
(0x257ef81a6ef1b,0x12e051d10a715b208810537352a15e3100615c0193c20ca093e00bf29120106149c17c825b8191907b9015020fe2687007f180f082215ef062715d8163e166b07e4191c093a080e093d07ff18ea08e808ec0),
(0x4af38b356004f57c,0x66705c02447153700a700eb15c1162717ff18eb0),
(0x12bce2cb39013a2d5eb6ad7,0x1530667126c25c02447153705c1162717ff1),
(0xd22d5859cdefc04e8b5abebd6dab671a,0x4ee058118060098325f168d0385015312e3126c262714a10),
(0x1c5a33b19fce0ace6f7e491013a2d6afa71b,0x385081b115317e703de353f05ab0),
(0x12bce2cd58ce0ace6f7e491013a2d4e34472,0xdb01e6281409421385083b115313de353737ff194008e80),
(0x12bf37e7168cec67dab19c159cdefc494027,0x3d00d830ba2218039e23d31208226c35de1153034235cc03851248125f28061944094306261548094004a103e927b905c116271497180e07ff18eb08ea0),
(0x12bf37e7168cec67dab0939ce0ace6f7e24a,0x1390665138511d400a727cf15ce25c417d217b913f320ca2945062717ff18ea0),
(0x167224b7ac0c59af8471,0x1fa055e340c17db063b015323343665165017de1),
(0x37c0d3756a1c59e34f1c125845862cf1e6ae35f0dee68f025b5ef3c2491,0x67a0011029c146221da10e4190f180c0686266b064516951),
(0x4af38b2cdc04c272,0x31d082c038e2104067f162717ff1),
(0x37c0d3756a1c59e34b3978e092ce3411618b3c79ab8d7c37bb5ef3c268f,0x17c04a1294833b9387b10110462269c07de1),
(0x257ace449602647c3d6062c68e,0x31d05412227233422f2115307db17ce07ff1),
(0x6f81a6ead438b3c6a6f4f1c1259c6822c316347bc78deed7b,0x1b9094a17ba15e905b2049c183705cc010615ea1),
(0x95e24b47c3d6062cad9,0x334063b14070),
(0x1be069bab50e2cf1a9bd3c7049671a7ac1a3daf6f1e,0xa30947094c15cc05e9054801d400eb210615ea18ea08eb0),
(0x4afdf034dc04cf58,0x26c020811c310db26621814094e05de194d094b01d400eb2654089317f8183203bb1946010615ea15cf15b3069c069512bd20e4194907fa05e9059c193a093d0645193f066b05a615b9063e17ff18eb08e808ea08ec0),
(0x95f9bf78d67056737bf01309cdeb2490,0x1e6091540db2227181407ea038500a7231d10403541287b069c02bd20e4164515a615b9063e185027ff18e808ec0),
(0x257ef81a6e026,0x1bf040f01da134f264213f911b9206716680816105313b9287d0630009510c20190307d051f05e407db16a01447083c07cf064f20a70267138524102575266226322950084e0667083b194f00e4194906271654089310bd17f817ff17fa0946010615ea15e905cf15b3059c193a069c06951645193f093d066b08ea0),
(0x12bdab19c159cdefc04e490abea35ce34f59,0x59d07f512e3194241e610db2814004033850850283b17ff18e80),
(0x12bf7c0d37,0x980218094c35cc03fb28141472190b0208226c3114112911c310a3195205de1407328232bd21d40548049d11601940064a23d1080805c1195109460106183205ea15e905cf15b303bb159c169c06951645193f093d093a06540627189317f815a615b9063e17ff166b091c08eb08ea08ec0),
(0xd279bf239924491891b,0x84c00ca164505c000bd224a1),
(0x4af56a812633e71a125a4ef3c335b,0x1da00c202ba031b085e086c0226262717ff16432),
(0x337e49145c892d6f759d,0x6b3033a08e80),
(0x4afdf01c584977be,0x45009551191345e05fe1915218d2049063513e000c2086d231b034e186c022624d219560439242d162e018302fc062718680643268e181d15ca15e405e8169510e4164515e0195407d207fe17f8167f066b067716341662201c080e07ff1347081f07f909530),
(0x257ef80e2c24b,0x55f095520a42062169b14d21575284e0642157a146213f910111142120d25de118d294d03343804038515cc01d406d82957066226322868087015e4069512bd20e4164515e0195407d207fe101c080e07f8167f0347081f07f90953066b05a615b9063e17ff18ea08ec0)]
private def learned30 : Array (Nat × Nat) := #[
(0x12bf7c0716,0x183008335cc1094221820f8184501ba139e286a1626186d05de13d31420035a183d24d22297286c225f231b180615c110ca095800e4164515e0195405ca17d2067f001c07fe1347080e081f07f8162717ff166b07f9068e181d195308e80),
(0x95fbe0,0x86d034e181b13e0117627e7004914f8153f083c067602de256e14d007c2128625e8148820bd1565264510ca0460221a25cd0867081826330686084e031b17b9018302fc05da04d21906220816030341307402ed283a0896167d295906090870183f17f9095307e4191c066b07f8162717ff18eb08ea08e80),
(0x257809f37ead5,0x7405da181f18181347164505c0155c186c14d219062870131b1654189317f815c1162717ff131f195a08ea08e80),
(0x4af013e6fc49535b,0x14a04cc11f21581153735a115ad007415e6188c088105f425da1022255d295430061818160725e00497159a282e05d8163e195a07b905c1162717f9195b07e41196189317f817ff18ea08e908ec0),
(0x12bc04f9bf2799244e2cf1b,0x14a01f2158115a115ad04cc15e6188c0537388105f425da1022255d295430061818160725e007f815d8163e195a07b905c1162717ff18e908ec0),
(0x95e24cace092916ab3738b3560e34472,0xba003d058104ee24a101e611172537338e2),
(0x9c8e024c7ad892966ed5808d0c69ab624f,0x11704a13034203d22d6216b284510ba23e927b90),
(0xdf0809c8e024cace2b5049535a78d1c6823431a47b3c80f38ad6,0x13d06670457115314cc25e900f4359c1581113b295f03fa245611d727c421e6120813e927b9017a069c05cb18eb0),
(0x12bc04f9bf1251c59e3479c,0x3fa0456113b11d72845059c010d32d615e9144719414960095b01d3026c220815cb151a021e27fd195e055c0645169c017a095c03e927b905c1131f195a07d1062717ff18e808eb0),
(0x95e027cdf8928922716,0x400096107fd195e055c069c0645195d07d103e927b905c1162717e41196189317f817ff117a095c031f195a08e808ea0),
(0x4af013e6fc494491,0x74088c05da1022281816072645055c167d296205d8163e17ff195a08ea08ec0),
(0x257809f37e24a,0x349085a041b128925e002a805da06450074055c10eb226c0850080e17f214e80497282819630196162a189317f817ff1208131f195a095b08ea08eb08e80),
(0x257809f37ef1b,0x5da05e6288218fc08f52265207f15e0062717ff195a07d107f9195b064a280809640),
(0x4afcdf924023406b,0x44c026912ac365e27ff195a0),
(0x12bc04f9bf,0x4cc00f434572400121e27fd14ee05811098396602e311e61040319225cb126c2160151a055c069c064519650808064a29640208131f162717ff195a08eb08e80),
(0x12bc04e490,0x328031c2654180e1669237d14972828189317f817ff195a0761159c05ee075a096708e908ea08e70),
(0x257809eb7ed36,0x15805ac13cf1347031b11d917f9081f083002bc083204f6142d180e0328095a021a276117b905c1162717ff1601096708e708e90),
(0x1bcc04eb7b1250459ab424f,0x6b700ba2),
(0x12bc04f5bf,0x45600b334bb22a9121e27fd1029013b196a065409690291142d15bc08320626180e02bc04f611e50328089317f8195a0601059c05ee021a276117b905c1162717ff108515fc075a096708e908ea08e70),
(0x1a456f68b97aed674dee71c,0x2e903a823b42),
(0x95e02726ad675e38d37,0x53602e913af10cf20c515d608970213056525720029101507b7096c04ed037d051215b816540601021a275b059c07e41196189319680018196b03742217051e15a1195a07f81645175a03e9276117b905c1162717ff15ee096708ea08e708eb0),
(0x4af0139356b3af1c,0x4d004f824882592168505d60213081f1633056523471676001507b7040b23950643231c17f9096d07c212170141051e183005a1195a06010670021a23e927b905c116271645175b059c05ee075a07e4119617611967089317f817ff1968096b08ea08e70),
(0x257809cf7cad5,0x15807b713cf134705e8131b12512695181f042d180e0213175b059c05ee075a089317f8121a276117b905c1162717ff1601096708e708ea0),
(0x257809c9ab59d,0x7b7096c0029051217f9196f021315d61656296e095a0601021a276117b905c11627175b059c05ee075a0967089317f817ff19680018196b08ea08eb08e70),
(0x12bc04f59c,0x56e083c248822170565251e185215a113471656168505c015d6086c196f131b131c17f9059a036a047d095a05c1162715ee0645169c075a07e4119617611967089317f817ff1968096b08ea08e70),
(0x95e027,0x34096c14ed001515b815a1111711bc356501c718811654013b0879197019710018196b07e4121a2196159c075a0761160105ee096707b907d105c11627189317f817ff195a08eb08ea08e70),
(0x95ed3736a893409a68e,0x2d903fd187d062f0641222703f507ff18ea0),
(0x12bda6e470acebc72b7c073,0x87d080c03b9087b10dd01c229730275007a031d1034296c14e005ca14251015189600ca1972060104b01663038011c7159c05ee031f295a082201501654089317f817ff17b905a115bc001814ed05b818ea08eb08e80),
(0x4af69b91c2b3b1bf7aeacdc0e424d,0xdd087b01c2263319730275007a0034296c15ca14251295183a1104182c2627160104b01663038011c7159c05ee031f295a082201501654089317f817ff17b908ea08e80),
(0x95f59d45a893de38f5d59b92e4dee716,0x96c05ca18f8142517ff1601031f295a08e80),
(0x12bda6e470ace893de395be,0x20e02eb24c92571128c187f268611040213083a09760034131d217d2975097404ed0018162710ca1601075b088b028d0972038011c7159c05ee031f295a082201501654089317f817ff17b905a115b818ea08eb08e80),
(0xdf0b4dc8e024baceb4e2b7e491,0x4fa01b2067a20dd01c225fe0199057a22e9219d013d14571334363227b906010670031f232801e502d914b904b0166308e908e80)]
private def learned31 : Array (Nat × Nat) := #[
(0x12beb3a24f78e1c589204b9,0x3ac008a18f81601008515fc0822015017ff131f295a08e80),
(0x95ed37238567449ef1c,0x192045712f236152227017d197901c210dd187b097804b90328097700ca17b90972059c05ee031f295a0822015017ff18e908e80),
(0x257d6766b4b38128bc7492068e,0x4f9057120cc125002fd308a1221075c017d207a13cb022723f527ce09720601031f295a05fc0822015015ec061e063c27ff18e808eb0),
(0x4af69b892eb3af1d,0x5710250087f27e41104021308f1383a01c2097b00dd187b06021627159a175b01c7188b028d059c05ee031f295a082201501654089317f817ff197208ea08e80),
(0x95ed37125d6749aa717,0x20e02eb24c92571117d21fc187f282c00181686110402130328283a06271601075b088b028d059c05ee031f295a082201501654089317f817ff197208eb08ea08e908e80),
(0x4af69badeda704d538b1c711f4490,0x2f204b90227001821c2117d13a830dd108a21fc187b07ff195a097208e908eb0),
(0x257b4dc8e159d,0x5ca0425196c44ed00181978197e03ac25ac1029097d051212c9297a15b815a1197c0380108511c715fc059c0822060105ee0150131f295a0654089317f817ff10ca17b9097208eb08e808ea0),
(0x95ed372381c589aa491,0x15307db15e907cf059c11e600dd291541c225fe067a10ff21de11a3229c126e363b00eb21d30269126c2667147d25ab159a169516451632284c27ff195a00ca17b909720208197f0512167f002908ea08eb0),
(0x4af69b91c0e2c4d5,0x35b001818ef355d23290607262b082215ef069505ab2419126c010811fc198007e41029044e089317f8195a09720208197f080e07ff18eb08e908ea0),
(0x4af56a092ce2c24f2481bed23627a,0x82c08f9001308390486295a0),
(0x257b4dc49671612792411f6f1b,0x227031d12a2128c24cc116014ed004035ad05b8135b25e618ef3982088c00181022255d2607262b082215e005d8163e195a09720654089317f8187b058917ff18eb08e908ea08ec0),
(0x95ed372381c589208fb,0x8fb031d11e6128c2040326c255c017a047d259a1645198307ff195a00ca17b90208197f02c919810972087b08eb0),
(0x4af69b91c0e2c490,0x22702e3131d11e6128c20403615026c2269055c017a047d2160159a169c0645144c25ef1984087b07ff195a09720208197f08eb0),
(0x4af23856704e6f1a7904d691f424d,0x2cc04dc01b2017c07db091512e425fe019410ff21d721de17c4212511a3215d11e610a72447329c2240282c220813b1169c0663017a051a088901d3064510ad138a18652269147d2647095a07b908ea08eb0),
(0x257b4dc8e0716,0x15307db15e907cf059c11e600dd291541c225fe00ff21de11a3267a163b00eb229c16671034131d2986026e326c226911d3055c017a047d259a16451632284c2686298507ff195a00ca17b909720208197f08ea08eb0),
(0x1be138d92409728fa,0x55c06011645108a35ef1),
(0x1be169bd670e36f1a,0x47d055c259a16451),
(0x12bda6e470,0x7fa05e9042738f1148628ef0074088c00222607282215e009890988031d217d282c068617e21104083a067d2987097f00ca17b9062715d8163e195a09720654089317f817ff18ea08ec0),
(0x12bc8e359d4bdaded1ed5bf,0xad07de10d433b015ca05c7038a12e922dc2802019d0665145714b9097206470680262717ff195a08e90),
(0x12bda6e71b,0x63904b006b012d9287d080c04251275038017de13b013fd1469207a031d114a238e24cc14ed098b01c7159c053733de35bc060105f005ee05ab0241098920e439720654089317f8165015b8183a15c6164516951687229515a115f92603298a062717ff195a08ea0),
(0x4af69bd674496b37,0x3d7067500a4245c01b423942279335f314c013a25c5231d217d292f05fe12d911c214b0157530dd163902e9198b03b92334321c187d00c2042d14e005e405ca14251972065016802295180e083a160325bc07dc05f0060107c216700217051e15a115f9264513e4238017de11c7159c05ee031f295a0687298a06271654089317f817ff18ea08e80),
(0x257b4deb3a24b,0x334098b14b904ed298d065015b815f9298a062717ff15f00601031f295a08e908e80),
(0x25791c6b3b5bf,0x5270665198b14b907ff15f00601031f295a08e908e80),
(0x12bda6f59d,0x56a021c1629292213c9042524cc14ed098f07cf146907d213b020ca298e01c7159c05f005ee05bc031f295a09720654089317f8168725a115b815f9283a1603298a062717ff18e808ea0),
(0x12bda6e24a,0x1c7059c034025b3116620d23375116b21d7262927c4201401e6188a04dc342527cf186417d213f320ca29720654089317f8183a1603269c017a038a1865258925d311d306451269147d2990059a168726470680298a062717ff195a08ea0),
(0xdf0ab51e40d5848d23d9f386fa18b23e8496b39,0x59d054e2430245610f1105b282313b92374315314a107db14dc20ad17de138a186526470),
(0x95ed37,0x51f03b937c410dd01d711c2254f25fe016e30ff25a901de1480287401122485159c05e91992044829910589288905d3126911d3026c233e047d22081990098c0217051e159a169c0645183a15a116872680260325f9298a06540627189317f817ff195a08ea08eb0),
(0x4af125bc69b7cf9c,0x5fe045e243021de12ba30f115d31892085e018d231b02262884086c04d211d3055c088d031f10852868064327f901a328701993095a05fc064518e808ea0),
(0x95e24bcdf2b60e3431c9df67011b359c,0x2f901ea085e03941226242f347d087a164327f909930),
(0x4af5bd91c517359d,0x395031c1141098f0830064327f909930295160325a115f9262717ff195a0),
(0x95e8f5,0x328031c280e166927ff195a099308e90),
(0x257892de34f20,0x2e305fe01601995118d221c1635136a00c20996031b04bb215812911410342d13cf17c2167006010269299406470627183f1868068e181d129515ca15e407fe15e81217051e15a11602295a07f817ff164515ab1347081f083a1686201c099707f90993069518ea0)]
private def learned32 : Array (Nat × Nat) := #[
(0x95e24b,0x998084c2632201c099707f909930),
(0x4af,0x81f083a17fe060327d217b910ca299907f909930972062717ff18ea0),
(0xad2,0x87e099a0),
(0x48d,0x68a099a0),
(0xd19,0x7d608ec099b0),
(0xcf9,0x63d099d0),
(0xf7a,0x5a6099e0),
(0xf1a248ef84d2691b,0x65605a105d6051e22510217164516951),
(0x494f2078d12477c2691,0x40007fd158a14a5031c1890145720e6380212ac1226126c286505cb14d212081269151a055c031f167017c229a00654189317f810ca03f12502289212b02365164518eb08e808ea099a099c0),
(0x1266f851ea91a,0x31f04d226701654187207c222b902b0250228e8099a0),
(0x24a7903c68923be1,0xec03a50476183307c5266a131c05d61691188610cf0223201815a5013b1471217b059c0885168c15c3167005ee09a012cf132229a205d717f619a102b0226f1365164518eb08e9099a099c0),
(0x1263c6b7c069234d1a59e3cd7b,0x13b07c517c814d20106089115cc1223221827d905a505af017b02b0226f13bb16451137268c166b08e8099a0),
(0x24a78d12477c091b,0x27605a5082b029400eb1870045222fc15cd19a4025f280613de06a003ee02f602a605da11f80208184d13771137260d05d7168c17f800bd02cf10ca050223651645166b08e708eb08ea08e8099a099c0),
(0x92aafb7bf7adcd6cd2271a,0x4a50890180600e6325f168d0385063b2226126c20ca089212b023651627199a099c0),
(0x92a33a491ce0d5f6f7e71b,0x385081b163b27e703de353f05c010ca02b02365134108ea099a099c0),
(0x92b37f7bf9bd9c5822c71a78f23dce3c691,0xe600b0044012c2283403d314552208283d026c3114180e02b023f12365162610ca08eb099c099a0),
(0x9289239bf48d5efce34f1e,0x13c000d14f205a90561216c13d3183514d221c12126287205ba17f619a8002e280613de063b1385189212b025f6068e181d1341062615480870165412b90502236510ca099f099c08ea099a08e80),
(0x1253c81e34491,0x9a604d2120815d700db23de348a280607e7102e181b05db09a909a7034102fc187015df15cd165417c222b905f609a5066b09a300ca02b025022365164518eb08e808ea099a099c0),
(0x9291ea71a8f0a47c9e8916,0x12604a6268e113c381d1336024a2654168c00ca05022365180e23ee08e8099a099c0),
(0x932f7e917,0x27605a5082b029400eb187004522893250228e708eb08ea099a0),
(0x4948f538d478522c91f,0x819080609ab102e10ca03ee068c08e8099c0),
(0x4948f5cdf9c6a3c37bf,0x3d308061561181914f214a6113c300d15a9016c11c129ad08351626112624d22548068e18720870181d124a2654168c09ac00ca0502289212b0236515ba180e23ee099f08ea08e8099a099c0),
(0x24a78d23d77c071a,0x7c504d206a00891137712232712368c15a500bd017b07c2013b15cd063a15ea02fc010609ae01f51721180e23ee02b02502226f136516451695166b08ea08e8099a099c0),
(0x24a78d23d77c17be,0x847088e13f207c5259124d2082f0891137712232712368c17f805a500bd017b07c2013b15cd063a15ea02fc010602b02502226f1365166b05f512a619af064510ca08ea08e8099c099a0),
(0x1253c691ebbe0,0x4a6081901262341068e15652870181d17e410bd16541196168c09ac09b0049d05c019af066b00ca05022365164518ea099a099c0),
(0x93233fbe148da4755e6693,0x58c022315a105d607fc051e2251089318ea0),
(0x929e40f1a,0x591082f03f215f5184703e1013207c5247d131c0891188612232377147125a5068c17f809b2013b117b0844159c088c067005ee059e0217132229a209b1049729aa0695164510ca02b0226f136518ea08e9099a099c0),
(0x24a78d9a4b7c319d,0x41a087a17a602943344065700ca05022365168c184d160d07f808ea08e7099a099c0),
(0x9de366f34ceef86338d36,0x8900494336d167b069e01d5032a001914d2187a115028ea08e80),
(0x1253c6cd25be1,0x1cd061d0393164b010711d5032a0276247d25a50436165a229409b50208115029b400ca0502284d160d01f115e1085b07f804c2088c09ac1365168c18e708eb08e808ea099c08ed099a0),
(0x929e36692,0x223089106f7247b14d21883159133f2182f084705f512f402f615bd24d11843034c063a15ea013727b502fc0106066b09b604c2088c09ac1377168c17f800ca02b02502236518e808ea099a099c0),
(0x1253c6f7c099d,0x2fc00bf333c30fd304d228927e705f5128802f610ca02b0238715e0022317fc07e411961870114d047b17b5066b08831654189319b70502236518ea099a099c0)]
private def learned33 : Array (Nat × Nat) := #[
(0x929e37be0,0x7210362380f20bf02fc17cc09b802b025e008701654189319b70502236518ea099a099c0),
(0x1a6c4721286f853388f5,0x3280819231c24a617dd103e246a11a32870181d18e908ea0),
(0x929e3699c,0x45b089011f210e635a1157015e6131c15f425da155d281816072811049717f609ba001912cf289212b025c0124a15e0087a165415022365100617e41196189319b700ca09b908e908ea099c099a0),
(0x494f1b,0x17f042f33c2386e14a62538181903232213125135d6149727a60144061a28222818001905f5132a20ec12f619bb09b90006187a181d17e415c0165411961387124a189319b705e000ca0502236518e808ea099a099c0),
(0x92b7c2690,0x591082f03f215f5184703e1013207c5247d131c08911886147123771223268c15a509b2013b117b0844159c088c067005ee059e0322221719a207f610ca02b0226f13651645169519bc08e908ea099a099c0),
(0xdf09a45a6c8f5,0x31c03282669280e18e90),
(0x495be1,0x89004a520e6322614d2155c031f167017c229a0049719be07fd0654121e1893165e062717f819bd00ca0502289212b02365164519b319bc08e808ea099a099c0),
(0x24a,0x9a604d2183b10db263b281403de39a9034109a702fc187015df15cd17fd065417c2221e189319a5062717f8149717f609b1166b09bf09b3164519bc050222b0236510ca08e808ea099a099c0),
(0x4e9379ad81a88e471a,0x89000e634a522261),
(0x91a013cd6ce28072,0x8900583258533d139c00),
(0x337e691abec67404e9377adcd6c0d57bf,0x25f0385080611c329c1126c249d19c2081f0341062710bd17f8164a28ea09c00),
(0x6f80d2357d8ce809d26ef5b9ad92d496606a,0x49d0226018e007312b004fe07c215cd02fc09c300bd166b07f8199a0),
(0x6f82afa91a013cd6c966072,0x2fc05cd134137c2281f12b029c2118e28ea099a0),
(0x6f80d22d368ce809d26f59c,0x5cd07c222fc02b02385350921c32226126c249d19c5068d29c4014b085f028624d212081870160907f90843068e181d10bd166b07f8164a262f1608199a08eb09c00),
(0x37c069169b23d1e34027,0x49d0440058500e610b00834045522fc15cd17c223f122b02079207733c011141003168912de221f14392097165b0814128237cf081f090b042002ed09c60595185e12b2218b164a268e181d1359183f169515e810bd1645166b07f817f9099a09c008e80),
(0x6f809aa8f448d2ce004c71678f23dde72272,0x2fc05cd145537c22168219320c733e3230121572159181f099a0),
(0x37c069169b23d1e3559d,0x5cd02fc07c224553193216823e323ec35112297124129c804fa23cb02b222f2152713342689121f1097165b081417cf090b0420033a02ed08790359183f15c61695137420bd1645166b07f8168e181d160907f9015919c7099a09c008e80),
(0x348c67dab424d9ad92d409a694,0x1da035423b2069b1367164127ea162f08121073050907bf0),
(0x1be0348a3d233e91a6ad09366b75bf25a9c691737be,0x662086d118b034e185e022629ca04fe07c215cd018302fc09c0099a0),
(0x3489a304e2f1f,0x3cb053507ea06271),
(0x37c069169b23d1e3471a,0x16f063b05cc038519cc09cb05ca13ec07fe186c026c27bc08701695115919c7020813e01049183c0359183f185f028624d219c900bd1645166b07f8160907f9099a08eb0),
(0x157d14889c9e3d7bf,0x1c3030133851341068618ea09c00),
(0x1be0348b4d91e8f1a,0x1d001a81458118104fe07c215cd02fc09ce081411f51354285e1873018b13ec15f106861104049d00e402a619cd00c70384085f028624d219c9015919c7083c00bd16951645166b062717fc089317f81870160907f90359183f199a09c008ea0),
(0xde6ad578d89aa6b6271,0x66c03cb269f125e0),
(0xde6d360350934962027,0x852057217fe001b007717f9068e181d1),
(0x1355e388f478db5f404c27a,0x1f4032923e3234d27d404191108184c09c00),
(0x337e69b13535f44f6ad9,0x1a802f613cb07cc17ef15cd0),
(0x19bf379b4d9e388f478d9a6c0d426a9beb5f449a4b1,0x4a801a82511118103e314fe019319d309d209d1087902b2284c09d004d2115027b507f9099a08e809c00),
(0xcdf9bcda6cf1c47a3c6cd3606a1354df5afa24d,0x51103e314a8119311a829d309d2007723cb0840180719d4087902b2284c09d004d2115027b507f9099a08e809c00),
(0xdf01a45a6c8f4,0x5da028902f6133c07cc122312b029d502fc010600bf380f062b0811064029cf066b062717fc089317f818701832014d0883199a08ea0),
(0x6f80d22d36,0x2ed04d2280e182e19d6066b08e80),
(0x55f11ed5bf78dbe7849e27a,0x81e027c130b14b324f5383907d4099a0)]
private def learned34 : Array (Nat × Nat) := #[
(0x4d13809a9e36028,0x840080713cb21813),
(0x69102689349a8717abe1e7eb7ef1b,0x8070840001b307712c909d8136819d902cd209a180f081105ef05d8163e157208961104062717e2183a07b8185020eb18eb08ea08ec0),
(0xdf01a44e2f7bf,0x809036811b9259c133015f104f502c91181001b1666251b04e413f007e307ec030b035910bd169c064519da007d1204149c1850282b083700eb1831052a0341266b05d8163e150202841202220a15720633189612750402065409d7089317f81104062717e2183a099a08eb08ea099c08ec0),
(0x6f80d22717,0x2c90077283927e6007b049c01a810fe24f629d905ef05ec0832159c27c805ea00740106088c09db07e21104083a066b06271402050202841202265409d7089317f818e908ea099a0),
(0x56a01a84f4cfb,0x2c90077283927e605020284199a0),
(0xdf01a45e3627a,0x7707cf02c9027c19d814b322cd2850209a10eb17b810bf210617c8283204f6149c107b39dd05d8163e150202841202265409d7089317f819dc0811080f00fe25ef066b099a08eb08ea08e908ec0),
(0xdf01a45e36027,0x9a02cd37b814b315ad149c127c2359207b35e617cf17e611a82077160815d8163e1502065409d7089317f819dc0811080f00fe25ef066b09de099a08ea08ec0),
(0x38b56fdf3c68d,0x27c04b327cf17e6199a0),
(0xdf01a45e375bf,0x81e030b127c109235b2013815e31368225e13cb09e0019222cd2850209a10eb17b810bf210617c8283204f6162715d8163e120229dc05ef084c062b080f09de02c919df0284165409d7089317f8199a08eb08ea08e909c008ec0),
(0x6f80d22f1b,0x3cb01a807e605e6207b05b8249c09e109de00fe262b05ef066b09d70),
(0x348defc4d757d,0x63b02f2338511d4016f15cc07ea18ea099a0),
(0x1be034889a8e3557c,0x6300662209512040190307d06a014e4185023f000eb1502043d265409d7089317e307ec00bd1645166b07f817db17cf0359169c09e209dc09c008eb099a08ea0),
(0x1a4449a4d4ce0b568d197bf0149c6aafaf59,0x92044502c910db20772814068d053513850667062718e80),
(0xdf01a444d471a,0x10e000b037000a01060061407c2216f15cc081412c9190b00462077220824fa23342114126c3527115309e501d4054809e402bd25020284169515cf15e9083c00bd1645166b010615ea159c1202265409d7089317f817db13cb07cf0359169c09e209dc099a08eb09c008ea099f0),
(0x6f80d224d6,0x16f05cc07c218141614190b006014452695183c00bd1645166b0359169c010615ea159c19e20202265409d7089317f8199a08ea0),
(0x691bdf92400d757d,0x1c3038511143548068d28ea0),
(0x66fcd2224d26a1c5a33a68cbdfad609ae71b,0x51b082b03f000eb19e8001b307702c9037025720686149d00e4062718eb09c00),
(0x37c0691,0x1da08251641248e1348067906a001b9219003a41816109503f000eb163019e307ea162f09e619e909e707db17e3010617cf07ec05ea135910bd159c169c0695164519e209dc02022284143d25020402065409d7089317f8166b08eb099a08ea0),
(0x1be0abe135d33a09234d1b5c520ad4,0x3a401521836209203ed17561557051b03f00878012f12291402066b05e1085b084d160d082b084607e820eb148e167904760478120817c015d719ea099a08eb0),
(0x1be0abe01ac9af19d,0x2c900e920922878115223f012a5051b12ad113615a504f0129409eb07c5108e05d007e82476089502f303b112f4168c169c02f502cf10bd07b5166b084d1663060d0870080b1478120817c015d7149c18370831044b182b00eb15e1085b09ea08e708e908eb0),
(0x6785a6f5bf35881ade36ad5,0x46b03e204290294065428e908e70),
(0x1be0abe2b504d669b,0x6e906920263013d14982042260d0721182b080b10eb15d719ea049c1837083108e908eb0),
(0x1be0abe135d5a869a,0x9eb03b115d0081e12f3088f01e6068c1688138705a71663060d07c0180b10eb15d719ea049c1837083108e908ea08eb0),
(0x1be0abe09340d64d7,0x263022a349829ee146b29ef09ed064509ec05d717211870049c18370831044b182b00eb15e1085b09ea08eb0),
(0xdf055f049a06b,0x263022a349829ee146b24a70229156209ed0103227c269c181e030b19f005d71721184d160d0870049c18370831044b182b00eb15e1085b09ea099b099a08eb0),
(0xdf055f049aad4,0x30b069c09ef23e239ee0860080712c916a32284144b182b00eb15e1007729f1085b09ea099a08eb0),
(0x6f82af824d,0x920152230b02a5069c04f017e823e238172042186002c9106122ad15a502f304290377188f08932294065429f2007729f10721184d160d0870049c18370831044b182b00eb15e1085b09ea08e908ea08e708eb0),
(0x6f82f7f57c,0x65409ac050229f30870099a0),
(0x1be0bdfab5404e250,0x4f2056121c123d3102e2806181914a6166b05ba134104d2265418720126268e185511bd15b106451103184d160d07f61362168c045200bf072119ea0626154809f4099f08ea0),
(0x24def7e116349c7866fa06b,0x16c05a91336200d2),
(0xdf05efd5aa027,0x13c09f509f608351126268e185511bd15b106451103184d160d036211f510bf0721168c0452054809f407f017f619ea08ea0),
(0x6f82f7ead5,0x16c05a912722559222a015919f7083511262712168e14d228551654166b07f011d401f51872036217f611bd15b10645110310bf084d160d072119ea068c045209f4099a08e808ea0)]
private def learned35 : Array (Nat × Nat) := #[
(0xdf05efc4d64b1,0x1da00300167018116a311d4040209f8050311c125ba160d008f15a401a21272268c045201f510bf072119ea054809f4099f08ea099a0),
(0x6f82f7e26b,0x308020827b617c11371142319f901c12272266b05ba10a815d711f51362168c045200bf09f4072119ea08eb099f08ea0),
(0x37c17bf,0x7b60371130811c12208233627c11077042312c9022a386019fa0284150209f8036211f5168c00a810bf045209f4066b05ba185b05d7172119ea099f08eb099a08ea0),
(0xdf009a8960693,0x7d9014d01f418831329244e341913e322c92486207721a812f4069502f613871362203e0126004a14d6222307fc0893166b07f6185b072112fc05ea010609fb0215086019ea080718ea09c00),
(0xdf009a8960026,0x55201f4041917d90867014d05da04d2188312f610af35af236e33e322c9215915cd02fc08601807171235ea07f619ea066b062325c319fc010609fb08ea08ed099a08e80),
(0x11b15e60920139a6966f35b,0x36901361890057612d7167b08910),
(0xdf009a896024d,0x57603e21691059c283e113b20af24d209fe085f12f4114b1077036e35e1085b084308601807171237f619ea066b0623285105c319fc05ea010609fb09fd08ed08e80),
(0x6f804d44b0,0x5f07cd03f215da00a1384703e1088e17c524d2013b1891163a1223250229ff09fd0377168c19fc0712366b07f6188c05ea010609fb086019ea08ea099a08e80),
(0x12c55aad37,0x5a508932294065428ea08e70),
(0x6f804d4f1b,0x2f406f715bd247b134c07b5066b04d1184305ea010607cc12b022fc09fb08831a010502222a29ea0a0008e808ea099a0),
(0x37c026a,0xbd06aa16451a0207c202b0222a2a00066b09ea05cd02fc09fb099a0),
(0xdf012c4d26f1a,0x70a01e124d2237c22b004fe0a01027227c211262872020211f512e5259c069515fc05c6166b07f117f6172119ea05ea010605cd02fc09fb0a0308e8099a0),
(0x6f80962693,0x181069f04fe053a14d217cc203e2a01014026fd01502387107107b505e00a04066b07f6160d09ea010602fc09fb0a03099a08e80),
(0xdf012c5e36ad8,0x51103d013e313ed12b4155702b004fe084d160d0846085105d0064405ea05af05cd02fc0879069e04d21a0106fd07b509ea0137268c1140162325c31a05010609fb0a03066b099a08e80),
(0x6f80962f1b,0x3e302b4151124d1015105bd033c134c0a06069e014d04d2188318790a0106fd07b5084d160d09ea084305a51137268c1846085105ea05af0140162325c31a0501060a03066b05cd02fc09fb08ea08e80),
(0x37c04b1,0x152036705110356185f069e03e313ed12d724d2187902b4155703401a0102b004fe00e31202117b259c0a07081217bf035005af081725d0084601401137237716440851062325a5168c15c31a05066b07f017f615e1085b084d160d09ea05ea010605cd02fc09fb0a03099a08e808ea0),
(0x1be056a9abcd6af39,0x4d202d734f0385f1476038411401691003e0a03011b07123a0805ea010607f6166b05ca185b09ea018309fb08e80),
(0x6f81a70ad8,0x4d204f038911817237717fc14d61a090340105e10e315e1085b0a0307123a0805ea010609fb07f619ea066b020218ea099a08e80),
(0x6f81e34d36,0x9203e3115227e829fe32a504232445085f12ad110727042384157612de289105e214d2187905e1085b084d160d0807119f284e020817123a0807f619ea069c02f5064515af00b2114017cc166b064405c310ea17c20a0a059c05cd02fc06951a0305ea010609fb08eb08e80),
(0x37c0f1a,0x467084810a3138c182b1862044b26ff03ed12d5169a18871058013b041107c5165a2a0b05d0064400b216510476084605c3114012f500ea17cc17c20a0a0202159c06951645184d160d01f115e105cd02fc0a0308071208111b07123a0805ea010607f6166b05ca185b09ea018309fb099a08e808eb08ed0),
(0x6f81a6e6ae,0x3ed03b8069a18620058013b05d007c512f303e21476049c114017df0654263a17cc1229205e21f115e102fc0a03011b071235ea010607f6166b05ca185b09ea018309fb04361a0c08071a0808e908e808ed0),
(0x6f80d5e69a,0x30e0a0a14a730b2210605cd02fc09fb07b50a0c066b099b0),
(0x37c099c,0x4d607fc003e24c217f619ea088c010609fb0a0808ea0),
(0x1be0,0x4d208911a0d15762a0e13e211401a0f0a0c071238071a080a0305ea010609fb05e1085b07f619ea066b08e80),
(0x34d66fd22eaf3,0xaf031c02c9288611cd28621576239313b815bd03e2143610c901d505a7147121f115e1085b07f80893261d064b0645032212b918ed0a1008e808ea08e90),
(0x34d4df737e917,0x85f03ec3159108d269e09b5631c14d21a0106fd066f18070a1103d0184d158b1645060d07f1132217f8047122b91893231f10c905a7199a0a1008e908e808ea0),
(0xcdf8c68d2226b,0x47f08652647026910253615299a0a100),
(0x11f4f9c,0x6470632247f244c0865299a09c00a100),
(0x38d4d6d1e86f425a8954052f21,0xe602261159085e13ec218b136c165e0632162717f6099a09c00),
(0x1a6a6fb9bf,0xe601590350085e13ec2476018b12cc25f712ac126e2589147f1a14164702691a1503cb08900a13085f07f6067b069e0286287224d21654160907cf0202135911d3051a055c059c069c064515e01387268c0a12031f185705ea099a09c00a1008e808ea0),
(0x1361e3669048b824233a24e,0x41a087a17a6029433e307560344084d1650084c0807065708ea0a1008e7099a09c00),
(0x26c3c6cd2091948b82422ff19d,0x18104310402057d02942658187a041a316d28600a170807057303440657084d1650084c099a08e708ea0a1009c00)]
private def learned36 : Array (Nat × Nat) := #[
(0x1a6b37d19c,0x22905e1065a085b04a7187a047d06400010001931502645099b08ea08e80),
(0x34d4df4d20f1b,0x8460a182851068c15c315b5138705e005ea05af06700a190a16062d14e5284d160d08ec0),
(0x1a68d664b004914ddeba24f0279a704aa270,0x40808622423138c27e8184820891),
(0x34d4df4d20d37,0x57602ad269102a5153a215218492a1b056012d5116d169a1887186008330058013b01ab25d004f017c5164400181476084605c31147047124e2188f089327df0a0122940654247d159a16510a16084d160d01f115e1085b0202159c0a1a05ea0a1008eb08e908e808ea08e7099a08ed0),
(0x1a69af646c379b4e09aa0929ae8a48d384b0,0x15202a5051100b213e310e303692340257c185f12ad11361384180715af0576188607f4289006210),
(0xd34d7b2361bcde34d3826a9a481249bf9ae8a48e6e69c,0x3670152185f051102ea157c23e314df134012b4155700e312b004fe017b25a51a1d07f425af084605d00a10099a0),
(0x34d4df4d20917,0x77022303e306aa08601080016d0a1e081217bf088603500644031c147605c3141a047124e2188f089325af06700a1607f017f615e1085b084d160d059c0a1a05ea0879087a1a1c0a1008ea08e908e80),
(0xd2604d37a92c44d75bf,0x4bc068410a2308f318107da14b901e50a1008e90),
(0x1a6a6fa690,0x18103be080d07f3031c1a20022a04d6053a14fe012629a237c21387268c07fc0a1f0a1c060d07f615ea06700a16099a0a100),
(0x348813516a0288df9c7126f35d,0x21c0641254608121073036717bf085f0395140b251e17f81a100),
(0x5bd9a4409a8b569b22e6b3a26b,0x80202f2345714b9031c2a22047f114102951647083005a1161527e2061e262f0a1008e9099a0),
(0x4d83488934d184d50148458de88f7,0x3e30511207724fa211415271),
(0x16f64d83488934d1959d26a80a6b7e6f4,0x3e305112077236c165e0457019d12e91a24062715ca11e50a1008e90),
(0x1a6a6fb5bf,0x686029502b2015801282a2504f615af02b0087903cf15e8142d180e03cb0a23036a183c05ca1654189316090202159c05ea04fe07c2138727f8167006010a1607cf0359169c06401a21085709c00a1008e908ea099a0),
(0xe3a491,0x29505a1168626022a1009c00),
(0x3499bcc49a8b59ae9c74de91bf,0x3ec085f0104040b2295051e1a100),
(0x1a6a6fa71d,0x3e305112077214615ec05a10a28012812b22a2705af0627180e02b0087903cb0a23036a183c05ca160904fe07c21387267006010a1607cf0359169c0857031c1a2606541202159c064015ea089317f81a2108ea099a0),
(0x26c1a4449a68c26a80a4de8f1d,0x3e305112077214615ec06271),
(0xd3537d,0x509085f0395140b2141051e183005a11a2a01581a29031c1a2603cb0a23042d13cf1879036a15ca15e816541609083c07cf02b004fe0202135917c2159c069c03872893180e064017f81a2105af067006010a1605ea08570a10099a08ea0),
(0x26f8d36,0x1a3046a2870181d18ea0a100),
(0x1c58d228b569c8468052271,0x5890a1412cc38fa06271a100),
(0x348e6fc23406b,0xa14026912ac365e2a100),
(0xd34691,0x2c90077250200922a2d03cb0a130a2e07e82153126c2445020811d3051a055c031f15ee159c11681202256c1284165407db183c07cf0359169c064513872893164017f818570a2c0a2b099a08eb0a1008e808ea0),
(0x1a4049a92114d3d6da7691a,0x18100a20467122a040200a3142305e807c1080b05f605d7160d099a0),
(0xd359be,0x8460a182851068c15c315b5138705af0126059c246a0a19067005ee059e08350a2b07f6162d14e5284d160d0a2f08ec0),
(0xd34ad5,0xa11029406542a2c0a2b0a3108e70),
(0x69a,0x445045a3370335913992756144121810846088c0807088f04bd23e223d0107f168c15b516450387032214a735761a30022915020402087c11fb1a3207c514760788020811d500c900a5088d031f1a3105d814e5284d15e1060d085b0a2f0a2c08350a2b085705a7199a08ea0a10099b08eb08e808ec0),
(0x935338917,0x5a001c51303202c31810402022a02942807046e07bd15d8084d14bd186f160d0870088c15c315b517f804c238932a100a33099a08e708ec08ea0),
(0x1a4c09a4b147b89acde77bf,0x5d8046e2022118112e53071080b10eb11a318ec0a1008eb08ea0),
(0x337e69313581acdee271,0x259001814a2155d254902e535e0064501d3129c0208131f18eb0a1008e908e80),
(0x24dcdfab50962690,0x645051a15e014c1007131810a3600a31285288c0a35084d16a3122a060d05d7168c0a34032a14020a100a33099a0),
(0x49b9bf56a1a444e091a,0x6670092115312c9144507db1077283c07cf0a2e05e9026c23ee0359151a059c1989169c064515e01208131f17f91284120228e8099a0a1008eb0)]
private def learned37 : Array (Nat × Nat) := #[
(0x337ead4258bc6c0d4f9cadf55f51ec79d,0x587081a04f5335917561220260409dd07d402a80584032a199a0a100a330),
(0x49b9bf56a12c44e0f59,0x2c900922077258707cf081a035915ad0333107415e61a390850232a1284181108f4055d288c00222607264503221a3805d8163e1a37099a08ea0a1008ec08e90a330),
(0x24dcdfab50962270,0x587081a008133591392275612202557060409dd07d402a80584035b01c31a3a088c00181022255d28f406072811084c064503221a380a34032a140205d8163e1a37099a0a1008eb08e909c008ec0a330),
(0x19bf34889c5eb0f1b,0x35b08ef30181013155d21c312121607262b07b5084c05ef06271a1008eb08e909c00),
(0x19bf56a1a444e2f58,0x7db015327d3029c25e9026c235911d3059c1989169c06451a3c0208131f17f91202299a0a1008eb08e80),
(0x337ed3934889c4decf1a,0xa2d03cb07db17d30a13035911d3051a069c0645183a11041627199a0a1008ea0),
(0x126e6fd5a84b1,0x359022027cf17e6188c03cb2022225e08f40607262b0a3e06921a3d083a11041a3b05d8163e16271a370202299a0a1008ea08ec0),
(0x49b9bf56a1a45eb2f1b,0x58407d4133304f500921587081a035915ad025e12c9188c03cb00772022255d28401607262b081102841824032a15d817bd08071a3f062718502a10099a08e908ec0a330),
(0x24dcdfab50d22f59,0xa3e0a3816670322098916451a40031f17f912022a10099a08e80),
(0x126e6fd5a8691,0x607055d064500182322182707c124231a41032a1208131f1a3f0a1008e908eb08e80a330),
(0x66fd5e6af7,0x86b055d064500182322182707c1232a1208131f1a1008e908eb08e80a330),
(0x93737ead4,0x86b00220645088c13221285380b14232a4305d71a4205d817bd08071a3f032a1a1008ec0a330),
(0x126e6fdeb2f1b,0x58407d4157000c70509185f013e231c185e155d218b1607262b084c0609003e17e10a2c15d70285187016541a440a34032a1a1008e909c00a330),
(0x93737ef59,0xa1402691589236c32cc33cb03ec07fe185f0a13029717bc028621d3051a055c032206451a45062715d7028517e10609087014d2131f168e181d16541a440a34032a1a100a3308e80),
(0x93737f19d,0xa140269126e336c31c303cb03ec0a13026c262717fe185f07f6086c07bc0286287221d3055c03220208160904d216541a440a34032a131f1a460a1009c008e80a3308eb0),
(0x93737e691,0xc707d4085f0584013e235b031c1018155d260729be060906541a440a34032a11c3184c06450a470a460a1008eb08e909c00a330),
(0x49b9bf,0x2e5022a055d04d6031c203e27dd17f61a4805e006450a470a2c16541a44068c07fc0a34032a1a1008e90a330),
(0x126a46d1aa99c,0x87a06541019348b12cf224e3a340a4908ea099a0),
(0x126bc6cd2157f,0x68c041a157f116d222a0807065700190a4900ec1a4a059d184105e008ea0a100a330),
(0x126bc6cd2119d,0x18101190402022a0294280706570573084d1650084c0a4a059d184105e0087a0a4b0a33099a08e709c00),
(0xde699dbf0c67009a26b,0x1810807046e07bd162d04f32119040638ec0a330),
(0x935e36690,0x4f3062d111c37bd0077080712c9022a38601a4d02841402065a047d01502a4c0658187a0a4b0a4a059d185b08410a4905e0084d1650084c0a3308ec099a08e809c00),
(0x49af1b,0x2ee09dd15e624f313cb082005a1065817e6075b116910193085062d1893182218f4062b0811063e17f81a4e05ee0a4908ea0a1008ec0),
(0x1269a4409a68d,0x22b0458157115f1018100c70384085f085e1038218b131c1104063312130328283a085217cf27fe0359169c0609062717fc075b09be0654189317f81202159c0a4f05ee0a4902750a1008ea08e9099c099a0),
(0x137babf813405335d25a8a4526e715,0x22b0458157115f102130852181f1a1008ea0),
(0x24d348ce749b004d01489c26ba4b5,0x5a1001525ec218e007703e301572a510241185e1297018b12b22a27015800c703ec114b084305c6175b0879042d15ca1a50060109be0654189317f81202159c0a4f05ee0a490a10099a08ea0),
(0x49a6911351a326ba271,0x395014105091830085f036a140b283c051e124a2a2825a11241280d21463104160105c61359169c06090202159c0a4f05ee0a4907f8162715ca13cb0a10099a0),
(0x49a691014cd744e091c,0xa5204fe019313cf185f07c215e8140b22170670064516090202159c0a4f05ee0a49099a0),
(0x49a69134600a5e3a4d8,0x213081f15712157165c2241134d029703e31a2a15c6175b0879007725ec02b2260219be0654189317f81202159c0a4f05ee0a4908ea0a10099a09c00),
(0x24d3489a30052f1d,0x5710251025007c200d601932a55041911081077260215ec0670069519be0654189317f81202159c0a4f05ee0a490a10099a09c008ea0),
(0x49a691014a47049e272,0x328031c281f1a5421571104062718790654189317f81202159c0a4f05ee0a490a1008e9099a08ea0),
(0x49a6911351a3049e6f4,0x31c0a531a25151106010879065418931202159c05ee036a183c0359169c019317c21217051e15a11a5603cb07f816451a4f06700a49099a0a1008ea0)]
private def learned38 : Array (Nat × Nat) := #[
(0x24d34889a8d1824f,0x1580a5802951a57042d15ca160109be0654189313cf15e81217051e15a11a5603cb07f816451202159c0a4f05ee0a490a10099a08ea0),
(0x34892400d75bf,0x1920114345711e5065e2a1008e90),
(0x1269a444d468c,0xa540a53031c1a5a0077064a23e30a59019317c21217051e15a11a5603cb067006451654189317f81202159c0a4f05ee0a4909c0099a0a1008ea0),
(0x934d2268d,0x4fe0a5017ef06700a49099a0),
(0x49a691,0xa2304fe036a17c2183c057f2a5b15ca1a5c0654189317f81601067006451359169c06090202159c0a4f05ee0a49099a08ea0),
(0x9344d6ad8,0x31c080d1a20018114d6065417fc053a15c3041a13c228331826155624fe05982202159c05ee07f6160d0119016d20ec141517f11a5d008515fc0a4f0a4908ea099a0a100a330),
(0x49a26b,0x7c5087a081721ab041a33771833268c15c3157f17c20a5e016d26700645159c05ee00ec141517f11a5d008515fc0a4f0a4908ea0a100a330),
(0x49ad37,0x36e089320af06542202113b18601a5f0a5d059c0a4f05ee0a4908ea08ed099a0),
(0x49a692,0x55200d6041913e3204a107728860080031c141a0471268c1670085b00ec141517f1108515fc0a4f0a490860122a3a5f0a5d087a1a600a1008ea08e90a330),
(0x49a91b,0x25000d6041913e325a105711077251e2251008b021716700a49064516951a4f085b02150860104a17fc08931a61022a3a5f0a5d0a1008ea0),
(0x24d,0x1260a6204d627fc08931a61022a3a5f07f61a5d05ee0a4908ea0),
(0x26,0x159099a0a630),
(0xad8,0x2b0099a0a630),
(0xad4,0x502099a0a630),
(0x24f,0x26f099a0a630),
(0x28,0x6080a640),
(0x491,0x64a09c00a640),
(0x936,0x8920a650),
(0x471,0x6500a690),
(0x6f2,0x84d0a6b0),
(0x1a4daf6f1a,0x9b20217117b0695164517c20a100a630a650),
(0x349b5ec0d519d,0x17f042f33c2386e14a62538181903232213125135d61144061d113c37f617a603440822261a281d187a1654189315c0124a17c20a6d08e808ea0a100a640a6c0a650a660),
(0x19bf4ce13ccd22f1d,0x1e802a8047e05e62a6409c00a100),
(0xf1b4ce23d26ba07a,0x89002d3250631e836040a6409c00),
(0x34d88e4f1b03566fd338250,0x5f401f2058a045b189010e6357012a81a7005a11a6f031c155d260727f609ba061d1a640a100a6a08e90),
(0x8e4f1b03534db37e99c,0x5f401f2058a045b189010e635a1157015e612a81a70031c155d29be0607213c1a7108e90a6a0a100a640),
(0x1a4daf606a,0xa7209b530191a6e087a1654189315c0124a17c20a6d0a6c0a100a6408ea0a650a660),
(0xd26d7b,0x31c07dd19b5355d27f610f2352f38112a730a6d07c2065418931a6c0a100a6408e90a650a6608ea0),
(0xd26f1b,0x31c07dd155d27f6152f38112a7235c0107f15e006541893132a16701a740a1008e90a640a6c0a330a6608ea0),
(0x693,0x31c058a34572400121e289017fd10e639c111922a2e026c27f605cb122619a2151a055c032206451a7504d21208131f16701a74065418931a100a6c0a640a6a0a690a6308eb08e80a6608ea0),
(0x691,0x7f80a760),
(0x916,0x68c0a760)]
private def learned39 : Array (Nat × Nat) := #[
(0x95a,0x4e208e80a780),
(0x17bf,0x9ac0a630a780),
(0x15bf,0x4710a1008e90a780),
(0x157c,0x88c0a7a0),
(0x99c,0x4c20a7808ea0a7c0),
(0x19bf,0x32a0a330a100a7d0),
(0x69c,0xec0a330a7d0),
(0x79c,0x2f60a330a7d0),
(0x26b,0x1190a330a680a7d0),
(0x137a,0x5ee0a7e0),
(0xd7a,0x6700a7e0),
(0x47b,0x5f50a640a800),
(0xd39,0x8200a660a820),
(0x517,0x7cd08ea0a840),
(0x4d4,0x13b0a670a850),
(0xaf5,0x3f2005f284700a1313207c5247d131c089118861a850a860a770a760a640a790a870a7e0a7b0),
(0x4b0,0x2230a630a880),
(0xd37,0xa010a660a890),
(0xf1a,0x6aa0a760a770a810a830a890),
(0x157e,0x87a0a8a0),
(0x119c,0x9b50a640a8b0a7d0a100a6c0a8a0),
(0x9be,0x41a08ea0a780a8c0),
(0x0,0x7a60a770a100a7f0a8b0a640a8d0a8e0)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12,learned13,learned14,learned15,learned16,learned17,learned18,learned19,learned20,learned21,learned22,learned23,learned24,learned25,learned26,learned27,learned28,learned29,learned30,learned31,learned32,learned33,learned34,learned35,learned36,learned37,learned38,learned39]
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
      let idx := (w >>> 4) % 4096 - 1
      let slot := w % 16
      let loc := if slot = 15 then exceptional[idx]! else (idx,slot)
      (loc.1,lookupUnit loc.1 loc.2) :: unpackHints fuel (w >>> 16)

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
private theorem block1432 : checkWindow 1432 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1496 : checkWindow 1496 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1560 : checkWindow 1560 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1624 : checkWindow 1624 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1688 : checkWindow 1688 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1752 : checkWindow 1752 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1816 : checkWindow 1816 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1880 : checkWindow 1880 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1944 : checkWindow 1944 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2008 : checkWindow 2008 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2072 : checkWindow 2072 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2136 : checkWindow 2136 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2200 : checkWindow 2200 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2264 : checkWindow 2264 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2328 : checkWindow 2328 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2392 : checkWindow 2392 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2456 : checkWindow 2456 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2520 : checkWindow 2520 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2584 : checkWindow 2584 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2648 : checkWindow 2648 55 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h2072 : i < 2072
  ·
    by_cases h1752 : i < 1752
    ·
      by_cases h1560 : i < 1560
      ·
        by_cases h1496 : i < 1496
        ·
          exact window_sound block1432 (by omega) (by omega)
        ·
          exact window_sound block1496 (by omega) (by omega)
      ·
        by_cases h1624 : i < 1624
        ·
          exact window_sound block1560 (by omega) (by omega)
        ·
          by_cases h1688 : i < 1688
          ·
            exact window_sound block1624 (by omega) (by omega)
          ·
            exact window_sound block1688 (by omega) (by omega)
    ·
      by_cases h1880 : i < 1880
      ·
        by_cases h1816 : i < 1816
        ·
          exact window_sound block1752 (by omega) (by omega)
        ·
          exact window_sound block1816 (by omega) (by omega)
      ·
        by_cases h1944 : i < 1944
        ·
          exact window_sound block1880 (by omega) (by omega)
        ·
          by_cases h2008 : i < 2008
          ·
            exact window_sound block1944 (by omega) (by omega)
          ·
            exact window_sound block2008 (by omega) (by omega)
  ·
    by_cases h2392 : i < 2392
    ·
      by_cases h2200 : i < 2200
      ·
        by_cases h2136 : i < 2136
        ·
          exact window_sound block2072 (by omega) (by omega)
        ·
          exact window_sound block2136 (by omega) (by omega)
      ·
        by_cases h2264 : i < 2264
        ·
          exact window_sound block2200 (by omega) (by omega)
        ·
          by_cases h2328 : i < 2328
          ·
            exact window_sound block2264 (by omega) (by omega)
          ·
            exact window_sound block2328 (by omega) (by omega)
    ·
      by_cases h2520 : i < 2520
      ·
        by_cases h2456 : i < 2456
        ·
          exact window_sound block2392 (by omega) (by omega)
        ·
          exact window_sound block2456 (by omega) (by omega)
      ·
        by_cases h2584 : i < 2584
        ·
          exact window_sound block2520 (by omega) (by omega)
        ·
          by_cases h2648 : i < 2648
          ·
            exact window_sound block2584 (by omega) (by omega)
          ·
            exact window_sound block2648 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapBranch
open OMA.CupCapBranch in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro g hp hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9
  apply anchored hp
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> grind only
