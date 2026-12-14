import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean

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
  h 6 7 8 = false ∧ h 7 8 9 = false ∧ h 5 6 7 = true ∧ h 8 9 10 = true ∧ h 12 13 14 = true ∧ h 9 10 11 = true ∧ h 7 8 11 = true ∧ h 10 11 12 = false ∧ h 0 1 2 = false ∧ h 2 3 4 = false ∧ h 4 6 9 = false ∧ h 4 9 10 = false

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
  | 4 => [lit 12 13 14 true]
  | 17 => [lit 9 10 11 true]
  | 18 => [lit 7 8 11 true]
  | 19 => [lit 10 11 12 false]
  | 20 => [lit 0 1 2 false]
  | 21 => [lit 2 3 4 false]
  | 22 => [lit 4 6 9 false]
  | 23 => [lit 4 9 10 false]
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
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.2.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2.2.2.2.2.2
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

private def premiseCount : Nat := 974
private def finalIndex : Nat := 1777
private def premiseWords : Array Nat := #[
0x16ea20d018e642d152a98501fdb2a8e152cbe9016f2da6f191adcaf1d975f30018eca2d1f52c84e1d7b9f4f1b4ca84e001b842900000002001b530a0e26520f152a9a5010b4da4f1b529e7001fdb94d12a69850192ca84e1d952c8e130ec84e0a8658301fdb4a4e16ed5a90130ca40e130ca80e1b90ec8e01b70cad01b70e8d,
0x1f96e2d000eca861b970c8e12c6420e10c692501b52c64e0016ec6801970c4d1b94ca8e172dbc9001db530d1b52a80e001b5287197b3d0f12a6420e1b095c501b30ec8e01db952d1fb5284e01752cad1b2cbc901b2d5c9018f2da6f06284c0f01fd96ed1b92c80e018ec62d1fd4420e170b5a9001b70ead0ca4941014d2ba4f,
0x1fd950d01752ead017530ad17095a50064c8e2f0c8652301b96ec8e00130ec901b7286d0190a86d1f4a862e0ca8502f1b94420e01750e2d1914dcaf1b2c9c701fdb280e0ea8522f001b94a918b6da8f10ec9250150f9a900e68522f0eac522f150fbc90000a842a18ed5a901b0c9c500a648c10000000170e6c502f1b48420e,
0xeca42d10d4b68f192b5a501950c64e00152a090010ca4b0174c42d001fdb460c42941016b2986f197b5d0f150cba901f52840e10f47a4f018ea20d130ec80e00152c8b0197086d0eac906f18cb5a901950c84e001fb4870e973a4f19753d0f01fdb6ed1db53f0f001970c71486420e152a5a3000eca64d1db2c64e016ea64d,
0x12c6945001d90ead10cb565001fdb50d000000110a68502f016c842d0cb73a4f1d795ecf150a98500170ca6d16f53acf1714d8af17147a4f0018eca812c65a301d4dbe901b52ca8e0190c86d1fdb440e001db0e81db2c84e00000000016ea86d16cb589000170ea816f2d8af1b2a420e0a42921010f538cf1b753d0f00170e6a,
0x1b4c420e1db4a40e1fb52a8e01daa86d01fdb6cd01752a4d1fb9528e16b5386f000864290015242910c7565001dac86d01dae86d0170c42d0196c86d00ea862d000a620a17153acf1949bc5000130c85001752c81528ba501970dab00016e8681d53be901d7b9f0f15299a5016c9585014ca985016f538cf197dbf4f152a9a70,
0x1b70c84e0190c64d001db727016a620d1d9b7ecf1243561000ea642d0018ec880170ea4d016ec62d1fdb528e0ca294101287565010ca52300014c809062c8e0f1f52c80e1fdb740e0170642d12e69450150cb89001d70e2d18f71acf152e9a50001f5287000ea426190cba90150f38d016ed3a9001fb530d0197064d0010c86c,
0x172c42d1db49e700170620d00ec862d1b92c84e01d90cad00152ca71d9b5f0f1dac420e1472b84f01fdb90d10ec722f1b50c64e000ea8660170e60d001970c60ca6543016b0d88f01b7530d18f2ba6f01fd94cd001fdb8801fb70ed0e6a522f192dbc9001f970ed001da847190d5a901285561010e652301fb92c8e1db5284e,
0x16ea68001d70c9152c420e01d8c86d10e75a5018db1c8f00130ec70190a42d16f538af0a428c100a628c10042a8e0f00000004001730e91db5280e00eca62d10ecb24f191b5ccf130ca64e042a6e0f18b0da6f0190ca6d1db35e90016ea62d10ea927016ca9a5012ca94501fd52c8e01db94cd10e6925010cb5690196f3ad0,
0x1308691fda864e1db75e901b90ca8e1953be900014a429197dbf0f01db0c6d1b52c84e19153ccf10ecb26f0196ecad1b52840e0a684c2f0e6a320f1e86420e000842091db52a8e152c9a50152cba9012c8543018f2daaf018a842d10eb5a901da8420e01fd8ead01970e8d12c75a500e4a722f0170e62d10d4966f001db968,
0x12a429106cb22f0e28520f01970cad01750cad17153aaf000000161b92be90190e9a5016b0986f10ed589012a69a5006428a1001d90c6d171b5ccf1f52420e062a4e0f1fdb2c8e128734500174642d08624a1001f96e4d0015240912c95a500a86420e01750e4d01fd530d0170e86d1d95be90192f5ad0000eca2a0170ea2d,
0x170d5a9016f2daaf001d73081d70c84e018c842d190d3a5010625210170cba901fb4420e130e864e0010ea8b1529bc50130a864e10f4ba8f0cb4964f16b0d86f01752a6d016eca8d10a65230001b97470175304d16fb1ccf16f2b88f1db2840e14ca9a50000ca645018ea64d0170c86d0019530a1b935eb001db70ed1db52c8e,
0x1950ca8e1fb9280e0012c849001fdb480eb7188f0c86925016fb3ccf10ea925001970c6d10b69a4f01d96ead197b5f0f1fa8420e1b2ca64e171538cf01d9530d00ec620d1912daaf000000031b95284e12ca941016f5386f170bbc9010c9565010a8522f00174c66192c9a50152c840e042c6e0f10ea522f10ca925001d90a6d,
0x12864701db8cad0ea6320f001970e801752e4d016a642d01fdb8ad1fb9284e130e987012c95610001b484718c95a5014cb9a900170a42d12cb5690001db74701db950d000c864b000a862a06428c1000ec642d190d5a5014a8420e1d52c84e1d48420e18f0da6f1db75f301db2be9008435610001d9747128694501975bc90,
0x1db2c710875650000c862a1b2a9c5016f2d86f10f4ba4f01db96ad10b4d84f000eca88018ea62d1fd5284e001db0c8130ea84e1b88420e0628500f1fb5280e16f4b88f18a8420e0014ca09001952890014ca8b12c69a5001d6ecad1dad5e9018f53aaf1f52c64e17153ccf001b2c8910b4964f0000000112c6ba500c973a4f,
0x1b5269170b5a50016ec86d16c95a500015284712a694501db70c8e19753b0f1b952a8e1b972c8e00170e6814c69a501b70ca8e086254101b50c84e0a6c8e4f130e9a701950ec8e01b70e4d1952864e10ed5a501712daaf01fd50ed18f4daaf0016eca80196ea6d001d952618ec9a6f1db2864e130ea62e18b71a8f1528420e,
0x1310ea523010ec522f1fdb4a0e0172ca4d10f2ba8f00170e2a12c694101712ba4f1b50ca8e064292101b974c8e0ca69450001db94801db0a6d1b70c64e1db4be900196ca6d1b90c64e1d97bf5001970a2d130eb89001db0cad1b52bc9000ea842d152c9a700ca75a500842541016ed58900c649410000000150e2a720f,
0x130e9a501b52420e1068522f01fd90ed130ca84e17129a4f0eb7186f016eca6d010c842d1f88420e10c95a5016ec986f01752c4d153abc8f1f52ec8e000ec64a01970e6d001b952910ca927010c8b250152c9e7001970e4d19095a500170a62d0197042d01f96e6d12ca947001d70e6d18b09a6f1714daaf0170e20d0012ec85,
0x1fb52c8e0c4292101306420e1fdb484e0018e8681db53ecf01db8ead0192ca6d001b970516fb5ccf1db2c80e0a429410170a9a5010e95a50152ca64e1528640e1fdb748e001db48710c652300172e42d1fdaa40e01750a6d18f4ba8f01db2c6d1916daaf10f4984f1fc8420e001a86470170ea6d16ca98500842b4101aca9c50,
0x16c698501c86420e10f49a6f170c9a7000152ec7170d5c9001970e2d191b3caf0175264d0170ea0d01d6c86d01d70ead0010c849001aa42901fd6cad00eca86d1712ba8f12c6b450001db0c518ed3a9000000014196e9a701fdb74ae01d96e2d000eca6a016e642d016e620d001fd74501fd6ead001d70e81a86420e01f96ead,
0x10a64b01db90ed12ca9a5000ec842d16b0f86f152a420e01750ead001730cb001db705194c9a500a264c0f001b92891b50ec8e10ed5a900a6c8e2f01750e6d10a2521010ec92700170e64d0ea6522f0012c8690012ca8801db96ed153b9c8f042c8e0f0012e8690018ea6817075a501aa8420e064294100ca7565000130cab,
0x12ca6a10f49a4f0018ecac0e42921010ac722f01db0e6d12865430000ec86c16b2d86f1714ba8f1fdb4c8e016ea42d197d5ecf01fd96ad17193caf1fdb284e06284e0f001b9489106cb24f000eca660172c64d001b2ca71b92ca8e0172c62d0196e64d018eca6d0a684c0f1042b21001b70e6d001b528901f972ed18fb1ccf,
0x12ca9a70152dbe900a284c0f152d9a901b52ec8e0a264e0f001aca4701db92cd14c8420e001b52c7150c98701b753ccf01daca6d171b3ccf1b97442e1952ba900a865410001fb74516db1c8f152ca80e1db2ca8e18ecba6f0170c64d152c864e191b3ccf171b9ccf19529a701fda840e1b95280e17095c50042cae0f1fda420e,
0x16ecb86f01fd70ed10ec724f000000121fdb744e1fdb6c8e1d52ca8e1ca8420e00eca84d01d7086d001daca8152ca40e1b52be900ea8502f10b4984f018a642d01b70e2d18f53acf1b929e7001752c6d0012ca8b01fd8cad10ea924f197b5ecf1b52864e01752e6d001b28471b935e900ed73a8f150a9a500010ca8610f53acf,
0x18e842d16b2f86f001b94c900170eaa16cb9a900017530610f29a4f170dbc901d93be901930ea8e10ac724f190c9a7000ec860d150c9a7001fdb0ed1fdb4a8e0ca6420e001db287197d5f0f1f52ca8e001730eb19713ad016f4d8af001970ea194dbc901b90c84e1db35eb0001b70c700eca20d0ca6941017149a6f12cb5a90,
0x1fd930d0ca6925012c65430001db52716f93ccf01fdb96d06284a0f170d5a500010ec89152ca84e000ca869151b3caf15269a501b529c7001970a4d001b52c912d4984f0c87565016cb5a9012c8b450197b5ccf01d970ed1d795f0f0eb0d88f12c69850130ea64e0170a20d10e6b250000eca4a01d6ca6d18ca9a5001db0ead,
0x17149a4f01d8ecad018e620d1ea8420e192c9a701b753f0f0012c8091fd4864e1ac95c5010a692500174ca6d12d4966f10e8722f1d753f0f0012c84510ac522f1fb92a8e0175306d018ea86d130ec64e152a864e1b4ca40e000ea42a0197062d01970ead12865410001528091953bc90018e862d15265a30016a842d150e9850,
0x172c8b14cbbc9012d4ba4f19173acf10e8522f1db2420e001528691fb8420e08424a1001fd6e8d1b539e9016b4d86f00ea620d12d4b68f1f52864e0e6cb22f0170e42d1d9b7eef1d7b5ecf150f3ad00194ca6d01b72cad197b3ccf10d536af1d7b5f0f1714da4f00064209016ec42d01f7530d01fdb30d192d5a9001750c6d,
0x1fd94c8e01d7530d12ca864e0019526912c956501acb5c90172d5a900ea6925000170e4a0a973a4f042a900f130c864e152c820e0014ca4701db946d1d52864e01970a6d016eca2d01db96cd1fdb480e1f48420e0a26500f001b70ea1886420e1d953f0f001b73061d52c80e018ec86d01fdb8ed0190ca8d01972cad01752e2d,
0x18eca8d01970a8d10cb5a90000ca866104292100a6c4e2f12c854100c86b2501b952c8e1528620e12ca58300c68522f16ac986f17195ccf0190c62d19153acf01db930d0015284901970c8d152dbc90001d70c81d7b9ecf150e9a501b950ece000ea20a16f2986f152bbc901b4dde901b70bc9016f53aaf10875a50016ec64d,
0x197dbecf001b528b1db29e701b52c80e130e9850001db0c716f53ccf018ea42d1b53de9016eb589001db970d0170c62d01daecad0014c647]
private def learned0 : Array (Nat × Nat) := #[
(0x19f42ae,0xc00130),
(0x11a28b0,0x1f80130),
(0xd5c46c,0x3180130),
(0x11ac8d5,0x3800430),
(0x4d8492a04b,0x3a00430),
(0x95c24c,0x4000130),
(0x19f4afb,0x4900130),
(0x16726ba495,0x5300430),
(0x2702bc335f,0x5400430),
(0x12f26ba495,0x5580430),
(0x1ab2d36,0x56009c0),
(0x6706b3b35b,0x5d00430),
(0x166c4b4,0x5d809c0),
(0x34ea2b6f17,0x62808a0),
(0x26c2960,0x6400430),
(0x6f86b7f35d,0x6b00430),
(0x56fe6ba495,0x7080430),
(0x2af9136,0x77009c0),
(0xd5c26c,0x8880130),
(0x56fe6ba095,0x8900430),
(0x1e2ad14,0x8d008a0),
(0x2f7f79c,0x9081140),
(0x4d7492a04b,0x9a00430),
(0x1ef4cf8,0x9a80130),
(0x2702b4335b,0x9e00430),
(0x5622ae,0xa100130),
(0x14d8d2a46b,0xa700430),
(0x2569e368d1,0xab008a0),
(0x8d6,0x1e9015a0),
(0x56fe6bad37,0xb0815a0),
(0x226c514,0xb6009c0),
(0x19f08ae,0xb780130)]
private def learned1 : Array (Nat × Nat) := #[
(0x166c6b4,0xb8009c0),
(0x16fa6be495,0xba80430),
(0x34dc91e04b,0xc2815a0),
(0x56766b6495,0xc680430),
(0xb14,0x17804e018e0),
(0x157c,0x1f0018e0),
(0x514,0x1f6818e0),
(0x2b3d35a,0xc8818e0),
(0x1250d1e46b,0xcd815a0),
(0x92848f,0xcf015a0),
(0x1258d2a46b,0xd100430),
(0x4d7da6e48f,0xd4815a0),
(0x2b3915a,0xd801140),
(0x2f7f5be,0xd883f40),
(0x561a7208f,0xdb815a0),
(0x37c0b9c,0xdd01140),
(0x1e6c4f4,0xde009c0),
(0x1b38ada,0xdf81140),
(0xcf4,0x16404501c30),
(0xd14,0x1f181c30),
(0x914,0x2b40ad04020),
(0x1a7a8dc,0xe2815a0),
(0x1efccf8,0xe500130),
(0x116c8af,0xe603eb0),
(0x26b693a,0xe680430),
(0x57066ba095,0xe880430),
(0x2bcd16248d,0xea01c30),
(0x57866be495,0xeb00430),
(0x11a28ae,0xec00130),
(0x2f38b7a,0xed01140),
(0x1254496027,0xf080430),
(0x2bccd6226d,0xf181c30)]
private def learned2 : Array (Nat × Nat) := #[
(0x19f0af9,0xf400130),
(0x1571e3a4d1,0xf6008a0),
(0x4d6cd2a46b,0xf680430),
(0x456de2e8d1,0xf7808a0),
(0x1a7227a6f3,0xf801c30),
(0x5e766f6d39,0xfb815a0),
(0x4d72f3b17b,0xfc818e0),
(0xa6c495,0xfe00430),
(0x22fab7f35d,0x10480430),
(0x22ea2768f3,0x10581c30),
(0x2b7f59c,0x10981140),
(0x5e76af6d59,0x10a83eb0),
(0x135049c2f3,0x10f01c30),
(0x9515e62b1,0x10f81c30),
(0x8f4,0x884200815a0),
(0x12d11a648f,0x11684020),
(0x1a515a66af,0x11704020),
(0x4d85e6e8d1,0x11904010),
(0x2ef917935f,0x11980430),
(0x1a6c4d4,0x11a009c0),
(0x19f06ae,0x11c80130),
(0x2b4d15e48d,0x11e04020),
(0x127227a4f3,0x12001c30),
(0xd3a49c,0x12282020),
(0x950da626f,0x12704020),
(0x6f86f7e959,0x12803f40),
(0xd2a049,0x94402182020),
(0x4efda7a08f,0x12b015a0),
(0x1f38afa,0x12d01140),
(0x57066bad37,0x130015a0),
(0x1a74492027,0x13102020),
(0xd626ae,0x13400130)]
private def learned3 : Array (Nat × Nat) := #[
(0x6f86f7eb59,0x13503f40),
(0x115c68c,0x13880130),
(0xe6c474,0x13c009c0),
(0x1e6ed36,0x13e04010),
(0xd3e249,0x9fc101026c0),
(0x15a8ad3,0x14083f30),
(0x2588ee249,0x141826c0),
(0x22f491a24b,0x142026c0),
(0xd28691,0x143841d0),
(0x234011c251,0x144026c0),
(0x133935f,0xa2408a00430),
(0x2f38f7a,0x14501140),
(0x15a88ae,0x145815a0),
(0xd2868f,0x146015a0),
(0xd286d1,0xa3c0e1808a0),
(0x15056602d,0x14803f30),
(0x2571e3a8d1,0x149808a0),
(0x4575e2e8d1,0x14a008a0),
(0x1a72d18,0x14c84020),
(0x2cdc96a24d,0x14d826c0),
(0x2338f1a,0x14f81140),
(0x26ba93c,0x15180430),
(0x168253,0xa941fa826c0),
(0x19f46ae,0x15380130),
(0xda26b0,0x15680130),
(0x6f86b7ed5d,0x15b03eb0),
(0x958d2a26b,0x15d00430),
(0x1b504dc2b3,0x15e03f30),
(0x2509ea251,0x15e826c0),
(0x15f4adb,0x15f00130),
(0x6f84b7e25d,0x160826c0),
(0x15c251,0xb08009826c0)]
private def learned4 : Array (Nat × Nat) := #[
(0x56766b6095,0x16200430),
(0x36722fed19,0x16381140),
(0x1a6e68f,0xb240ad02020),
(0x22f2b3b35b,0x16880430),
(0x5e74ab2257,0x16902200),
(0x91e24b,0xb601f5826c0),
(0x2738d3a,0x16c81140),
(0x4d75e6e8d1,0x16e04010),
(0x26726bad37,0x16e815a0),
(0x27026c2d37,0x16f815a0),
(0x4d71a6cf1d,0x170808a0),
(0x1e6c6f4,0x173809c0),
(0x26ba695,0xba002182020),
(0x22d09184f3,0x17501c30),
(0x11688af,0x176015a0),
(0x1a6c6d4,0x176809c0),
(0x2302b8335d,0x17a00430),
(0x115c48c,0x17c00130),
(0x22fc91a24b,0x17c826c0),
(0x6f86f7e559,0x17e03f40),
(0x1139,0x44c0e182fd0),
(0x1b508dc4f3,0x17f01c30),
(0x2fc117e,0x17f82fd0),
(0x55c02c,0x18200130),
(0x26fab3ed5b,0x18403eb0),
(0x22f4f1b,0x18482fd0),
(0xf39,0xc3017e81c30),
(0x1abc8da249,0x188026c0),
(0x1b508dc4b3,0x18b03f30),
(0x44ed5e68b1,0x18b81c30),
(0x1159,0xc6c04e04630),
(0x15f2af2,0x18e82fd0)]
private def learned5 : Array (Nat × Nat) := #[
(0x9624ae,0x19200130),
(0x12d0de6471,0x19281c30),
(0x2bccd6246d,0x19381c30),
(0x2f3d17a,0x19582fd0),
(0x12d9a6e48f,0x196815a0),
(0x15611b268f,0x19782020),
(0x11a48d1,0x19c008a0),
(0x37c179c,0x19d81140),
(0x26fab3f35b,0x1a280430),
(0x12c095,0x1a300430),
(0x158d2a06b,0x1a380430),
(0x22f4af2,0x1a402fd0),
(0x2cdd16a68d,0x1a602020),
(0xda246f,0xd340e1808a0),
(0x714,0xd3c04e018e0),
(0x135049c2b3,0x1a883f30),
(0x9a8495,0x1a9015a0),
(0x4d82fc317f,0x1a9818e0),
(0x1a504d42f3,0x1aa01c30),
(0x1250d6646d,0x1ab83f30),
(0x57852be697,0x1ac82020),
(0x12808f,0x1ad015a0),
(0x4d82f8317d,0x1ad818e0),
(0x230491a24b,0x1ae826c0),
(0x1f3ccfa,0x1af80130),
(0x1a2c6d2,0x1b0846d0),
(0x257273ad3b,0x1b1015a0),
(0x1580,0xd9004e018e0),
(0x492028,0x1b3026c0),
(0x2cd9a32ad3,0x1b4809c0),
(0x34f22baf17,0x1b6808a0),
(0x9e4250,0x1b802fd0)]
private def learned6 : Array (Nat × Nat) := #[
(0x26c2695,0xdc802182020),
(0x2d6116cd39,0x1b9815a0),
(0x2682b8335d,0x1bb00430),
(0x13091a24b,0x1bc026c0),
(0x6704b3a25b,0x1bc826c0),
(0xd2c695,0x1bd00430),
(0x4efca7a255,0x1bd826c0),
(0x12504942f3,0x1be01c30),
(0x12728d8,0x1c0015a0),
(0x1e6c2f4,0x1c0809c0),
(0x37c0f9c,0x1c201140),
(0x4d7da6e08f,0x1c3015a0),
(0x4d833c319f,0x1c4018e0),
(0xd36249,0xe24101026c0),
(0x22f8f1d,0x1c502fd0),
(0x258492e24b,0x1c6026c0),
(0x2f38d7a,0x1c701140),
(0x19f02ae,0x1c780130),
(0x26be695,0xe4402182020),
(0x2b3875a,0x1c901140),
(0x34dc51e02b,0x1ca015a0),
(0x11a668f,0xe5420102020),
(0x22c8118253,0x1cb026c0),
(0x9f24f2,0x1cc02fd0),
(0x25726fad39,0x1cd015a0),
(0x1561a7248f,0x1ce015a0),
(0x2b5515e68d,0x1cf02020),
(0x157e,0xe7c04e018e0),
(0x6786b3ed5b,0x1d003eb0),
(0x157123a693,0x1d102020),
(0x2782b82d5d,0x1d283eb0),
(0x56762b6f17,0x1d4808a0)]
private def learned7 : Array (Nat × Nat) := #[
(0x26fa6bed37,0x1d6815a0),
(0x92c495,0x1d780430),
(0x273913a,0x1d801140),
(0x1a544d6029,0x1db80430),
(0x56766b6d37,0x1dc015a0),
(0x96868f,0xee40ad02020),
(0x159a6e08f,0x1dd015a0),
(0x128253,0xef01fa826c0),
(0x19f48ae,0x1e000130),
(0x1f7ccfc,0x1e100130),
(0x2f3917a,0x1e201140),
(0x2782b8335d,0x1e300430),
(0x126a2764f3,0x1e501c30),
(0x4d75a6e08f,0x1e5815a0),
(0x12ba93c,0x1e680430),
(0xdf01a51ef759e,0x42d01b40b8019f890106ac0d9481c0a5f28c02420611002d086c32584260a9a00a612cc229144f07e412b81fb00ec00c000340758c1a08ec09b00e1809c011411b411001140),
(0xdf03deeb3f35b,0x6c60b30e128c60125050d854e848e10b40404225836527fe097c8260bf808643088016847728a4513c1f9000a101a11d8136008a038602700ad01140),
(0x6948ae923811ccf8,0x266103448481030210299c54d0291035a51005d081fe1074308c207843c087a09b00e1846d0),
(0x2f3b7a07bdcd7e2bad37,0x13381ad22062ab0148820714d62ea8a130928281a523854e843800b41300257949a027010501510c5b082a439c53601c308da056817e84690),
(0x2f3b7a07bdcd6a6bf15d,0x4c000e200240ff08a3298210f022d841521ce22280e182fd0),
(0x9aebdee6b55bf,0x97c1b280a3284401305f603e207be09b004501c30),
(0x6f82f40f7b,0x1460984267444e84c3097e12f822d841521ce31d80c702fd0),
(0x3681ac22baad568c125115e248,0x42e02586440b3f207843684d60c020),
(0x6948ae9b55a30249,0x5501e88004083e057018992ca186020f4a16914834d8100823682020),
(0x6d01799ac22baad568c234c490494,0x75086c5220630003c298a32584d60c020),
(0x3471b404d715d68c09284a88ae,0x29800140c803d4184e0580244041e23e4425854e8bbd1860102c4b28c020),
(0x694025095115ed16,0x19d019007c2109c212041f0910057021e846d0),
(0x45ee6ba2f335845766b4d36,0xdd00149133278602580f900f4142e3324264023f17ca103460b0cc7035833180b2899228bc00b421e043d0902316c136009c0),
(0x26ba6b02471abc4de495,0x1ba002922664f942068a6c0),
(0x6f82f4115d69bab51a306d2,0x2da01f042a80f009b322000d8c571892e184a292c4941482192c332c06d09ad27860b2810d0040094c052c0840c6e04c2116c09c0331182a52bc89b0081044e045c90e0414054431d824d00691050331007588e714d811b417e818e022811a40e1815a0),
(0x3684575a2e6d3,0x42d03580c4c07a026c0),
(0x1be0bd04575a6ead4,0xb8c0d98a4b1154320856d10da11f046b48f00aac02000d8c503892e184a3098494140d247000f82660ccd02b8245ca1a021c08280a8861e84a602960420637026108b604e01988c1528ec126825790691050331007588e718da09b017e818e022805680e184690)]
private def learned8 : Array (Nat × Nat) := #[
(0xdf05e822bad37,0x436053a1180205888f099c04e0096841521ce31d80ad02fd0),
(0x6f82f4115d,0x13141858a16259850c41b18ac6184a30986300928286c325863b9452289e0fc8265082d099e003421e81a3105023ac50d0040094c052c0840c6e04c2131022d841521ce31d8136009c05fa070c11001140),
(0x37c17a0,0xccc2188c33142c636819f889603044f50442130b17b60b308978c6018b851844168496167a2fb01f103df082e4274668010818dc129810d026102960100262045b082a439c63b026c080402700e182fd0),
(0x9ae8252b82249,0x218800e142c64c4d3602020),
(0x6f815ab15c125cd7449d17b,0x10c00784bc48d60cd2008a4cfc5231096016632e8985899512740ff823b043d03804b3099e898227a822109ed812f18ba31806308c1727c40288268840d280409b011002020),
(0xdf02b5449735d56c11c0d60248,0x246048212e89e702e912d0683c9ab0acb167e407c86d0c99083411d82069128249e20d05ea088427b604bc62e8c6018c2305c9f100a209a209b011000430),
(0x37c0d7d69b457049735d,0x333086230cc50b1cd40210240c63d023009a6041c9ea088427b604bc62e8c601250497ca308a4f17c4105c81a08a209a200b421101c0281a49b00e182fd0086080804e02200),
(0xbcebdf5a6d35c,0x3e6037a2254a0a82fd0),
(0x179d36a9250da024a,0x3c3007840f853d11ac14704ed4a4b00b807f0100817e82020),
(0x6f82f7cd36,0x333086230cc50b1cd4020e4f50442110812062f6c14d0291025e2ea8a2e14d52250518466b848e189610f41278be207be105ca2d803419ac0ffc22f0432105a11d805104d100d002f013601c308da010c04e02200),
(0x34dc492ad5,0x3d102a86898566806538602520d3602020),
(0x1efad379df93cd5f2249,0x8c806b4c288c2a02fe33642198a6c0),
(0x1f3af7dae0cefc9e66f3179892d5f2b3737d91b55f6ad4,0x12304ad23ba07a44768a1433f6460c4d41117205610a80bf8910026c09b00e1815a0),
(0x9df892d5aad3d,0x46108c000b0166015a0),
(0x2b7f17d125a46496e48d,0x2b7017e46a8e49126c0),
(0xdf045f6f7c24b,0x1e7020f27366cb8a300cdd03506104d3780a0003613701658a5219b60a1886d081f235833681d181e710de2aa04840c3d0280040c4e0140d293201a005e00c326c620484de8a2b046009e823d041507d8336005104d108ec09b00e184030404088017e818e0),
(0xd37ae0cefc92a48c36a9b404da95d,0x190067c2ce88bc0969036c32f42580a6c0),
(0x45f5a6f5c18bd4efc49448c36a9b4123226d,0x178016e21740b7009b17200090a6f8416192c49e80bb0a08224c09b01f982fd0),
(0x22faf7d347570677eaf367c89292326b1,0x5d02f049d0624929d11fa03104f2106e121009b010101c30),
(0x45f5efad37ae0c5ea77e24a2461b548de919,0x4a405fc06d09e719c20f84670045108f40f980de88b808f8218890102fd0),
(0x8cec5f5efad7d69bd7062f53bf1251230daa46f,0x178089247f414e88fd0164231047889e4241c4500460906f09c411441f301bd14d8080820182fd0),
(0xf7d9dfb3e449446e,0x188079094e943d135e46b085c02020),
(0x233ad7d34757062f424e135923cdf0695,0x1e206ac859104213fa49984bc14b2089248c013602fd0),
(0x46762faf7d6beb4deb8317a9df892891893c,0x178016e21740b7009b17c209484bf80da13ce21bc484094009ca006c8459390053a20908620cbd18f402e020b091e18fe32588bb0a08224c077807a84e319c80f980de8a7a08a209b01f981c30806056817e82020),
(0xf7d69b9230da804a57c91b44e0d3c,0x1f0833a34a429980bf801b2),
(0x46762faf7d6beb4deb8317a9df892915e48c,0x998374126c00a4966088b09ce038c46d09e7192a0420573096903c8339807a84e3146011e805c049624f413901f301bd1386056810102fd0),
(0x233b17d7beb5f5a6f5c18bd4efc4948af,0x1160a744bf888927a02cdca048ce8066c114423d015a0),
(0x8beb4deb82f7a37994dc49c68d56a89ad6326f8,0x2f007fc05b887b11c60108533094c15ea0f506210470255003e853601c30),
(0x37c0d7d69b892049c68d56a89ac91e257,0xf5022102f518e0453000f8b5e03ca41089ac11ab179c03c405911fd22f0409487b049908a2030c918041507d82288268847601f425189fd126c031c0bf411001140),
(0x6f822fb7be,0x2980bd40c803d4167c24ec275801b09d40efc445947322e84a7447e843b1860102c674847c19c8047863f8c16192c42e026f03e604f408c00de8b63182a0048461945107d8336005e006801ec11d805104d102b408081f9826c05fa063811001140),
(0x123917e8ae,0x8c20a74230040b1),
(0x7ced70677e6b035792d449647057dacdc92c248,0x12304ad23ba07a44768a1433f6407c86d0a6c0)]
private def learned9 : Array (Nat × Nat) := #[
(0x6f822fad37,0x8c801444d69c3319dc06a0815812b13900f1c8cc8903181a48e00c189fa022e4574488013608680be867683a4021021bc63d027a046008ac1b18c150024230ca4d03fa07d831d824c80a209a20500250808219d809b00ad01c305fa063820182200),
(0x179d8beb4d95a535c,0x57405794150),
(0x6f822fb1bf125d7048e04af,0x10801b451e819f8b0b259602cc92090451792269c41e14dc003e46b0523125f267a334825d13e209e00608a3b04990144134421e84a1010433b0016842209de10348e1840204d802700c702200),
(0x15bf247570449b35d,0x17c0f6c62e888439da0f8820b926c0),
(0x6f822fb35c,0x107c22304f015de51d824c84a1010433b0277818e0),
(0xdf045f44966f2,0x1234269a2911460497c9f1042209b80cf467980a209a200b4277846d05fa0270110026c0),
(0x6f822fa494457b4f2b8117b,0x210131594d04c6091a0c2c4ca847609a210f4250808219d800b422f04ef038611b404e018e0),
(0x56fe6ba249,0x2188333142c70cc5f1026c0),
(0x6f822ff17d,0x20e1350d82890812ba31e827a84f123044f5044213db025e240c62e892829e813b403114d707f006b05ef84f6049e2cf45f10417206833cc22f002d09de10f42508082153033b023b00a209a2070c201026c008602700c702200),
(0x2b7f5c1125b6fd5bb35d,0x9041ea0a4629e432e8a2a0a6c0),
(0x1be08bf892d5aa248,0x92805f91aa392451801cd89a834de028001504dc06c62bbc0090cf805962f545e48b3f250c469c52e103c21b4207c8d60c990144134416788ea253025888bb880102062a9021e81081380503481184f704d8063820102fd0386080824502200),
(0xdf045fc496ad5,0x33f02cc11181ea82ef29ec3364a7c84990144134408409c0281a408c27b82fd0386080813602200),
(0x3e749e66b056a1abe77e249,0x464035a6144615012b12cc51a86198a6c0),
(0x6f822fe24b,0x4ee030626a088b902b085407200958a86203e53ec1b1881217d8244009b002d19f4042048189c0281a526405104d1004607b815202f0059e23a8a7b81c304d805680c7009c0404122817e82200),
(0x7ce8bcc4953bf357ab50d60afb,0xb4802906e809b407a8133253a4188445812b17aa32588d60c471170070c0ad02020),
(0x1be08bf9abd5a86b0,0x92a05ec071804216bc223899d117d17e204cc604828613ae0d3867e80f60932008c1520363102420b896788ea223c31fc64b14fc05e0000861a04f7066c10ec228802d1386027017e826c031c122802181140),
(0xdf045fcd5ead4,0x241814624f6128464a086e121013f80010c51086800b441184f7031c070c04e02fd0),
(0x3e762ff17c1255785232d18,0x1282c3016e215446983cf0194400820b0c9625e009b020102fd0),
(0x6f822fe6b1,0x6e08a209ec4e3050003c4120c49511462812128464a08f322100ff824c802302ee200427b84fc031c070c10102fd0),
(0x6f822fe6af,0x11c05f461e01331942075c0e30bd500042bbc9d8910e24a473fc07b0499005c525897802cf11d453dc06d0d01017013f0201020209140bf402181140),
(0x233a6f39df8939a36271,0x49502f6038c02109c30),
(0x1f3a6f31241a3966edbf24792debc224d,0x3ca0d6080f902528e004ec6210a6c0),
(0x9b55aad371358128098029,0x8600cdc4a61b3a1),
(0x6f822fe8d2,0x9419f0358005407945af11901a0a0bd41ea0d040a060518845947327f44fc407e823818ea023887b00b806c620486238d0107c2114407d093615480478577802e259e23a8a3f8c9629f80bc0137091f11941118681049905302588a7b826c031c056817e848a0086070c10101140),
(0x37c117f,0x1af00e31054525426f9b3a25cc25a4166140904da011820583d0053a45f428302ef0194111849b0be10a04111c6808363102420b8a4b14fc059e2bc0152002301d453dc24c81c3031c010c24502fd0),
(0xde73bf12400a127a6fa,0x125417308e302060d7840f89c30),
(0x37c0d3756a80a0d608d1,0x178036c2cf8050002a0a100b30936804608161264112807904ca3194683836310242fb045104d1035826406238c4614a4236866c8a6c031c088024502fd0),
(0x37c0d3756a92380506b0,0x12500bf23547248a30039b135069bc05003c9159620a812e11a7103e40f08818cdc081a4a742848252135823686238c99044a141c1b1881217d82288268817710020c4864e84ef19b229b020101c304040bf40c702200),
(0x1be069bab5491c028,0x448077c8189453104a42dc5798c1c20e42f540f1004622544a74a5e8c0d18120bc485809e423802fa48799471081c042028503fe08ec126413a826518ca341c1b1881217d82288268817710020c4864e84ef19b2280813601c305fa0638110048a0),
(0x37c0d3712400a51a246c,0x448077c8189453104a42dc5798c1c20e42a58a3e01e2004c2f541e7812a23bc29b4a068cb213c850a40e00be922100bc486d13fe08ec12641328c6518a20d8c4090bec114413441890c9d09de30241e802750a0e080813601c305fa0638110048a0),
(0x1be069bab540528d1,0xa00054010480f9496120625a4423026d067406b06230be1088e29486388d0c0598502420583d00932032c11282750a0e0d8c4090bec1144134426c8a6c0386063811002fd0),
(0xdf034dd5aa48e,0x24a017e46a8ca6046008600e6c4d41bc914de02800d38acb10540970929083c203e43684d60903121030f426e040d29644a7407e850d0a16126411282750a0e11441b1881217d82288268817710020c4864e84ef19b229b020101c304040bf40c702200)]
private def learned10 : Array (Nat × Nat) := #[
(0xdf034dd5aa24d,0x34e02d880f93c908a631c0282213b188431d8112826518ca341c1890c9d01f433644d78c7321940e148048d0e08a2126427789c30114080824502fd0),
(0xaf369bab5409426b3680130daa256,0x1f082521a0ac3684c80108167c312466c89c30),
(0xdf034dd5aa6fb,0x1a7079202d89ac1c53104a544001501e518ec09d41328c651a0e0c4864e83f101164d8c4090bec1144134407e847c135e23281c290091a1c114424c84ef15ea0f50687826c03860228101018e0440056824502fd0),
(0xdf034dd5aa8d2,0x3e10a0ac9485af00da1a0601b884710f6044a09d4283836310242fb045104d109b22fc407e800918a2047863f8bf81a1c0bd41ea0d0f0a2209b00e1808a031c088017e81140),
(0x6f81a6ead5,0xf84282b25216bc03684718908116e112462981890a24144417a83d41a1e032820b08fd070a4fe05f880091a1c136463b0499044a09d4283845109de270c04502fd0),
(0x8bf01284d653757d1230df4256,0xce81af01d701c6242045b8449144a09d40e182fd0),
(0xdf034dc91e6fa,0x19d035e03ae140c037108e2312514c68a00f608ec08940010c3409de2fc407e8009182c247863f8bf818120d38495908b26c620485f608a209a2126419b043b0a26114413a850705fa0638110015a04d8070c04501140),
(0x6f81a6e48f,0x114c0c4844920dc24201430515025643f4045900918ec126413a850708a20d8c4090bec114413440010c340a2613bc4e1815a0114063811002fd0),
(0xdf034dcdf66b0,0x4ee0306240c4d41117281a40ac21504fd539004ac67d82862932032c03c826518ca2d8c4090bec1144134409b02250a0e044028981ee09de270c136015a05fa0638110048a0),
(0xdf034dcd62256,0xe402c0686141c01fa42dc2248451081c11c41f49065125640aca418c94121009d41328c651a0e0d8c4090bec1144134424c8513031c08800ad048a05fa070c13602020),
(0x6f81a6e6b1,0x2f3006221c851208b013be5430a298825253a546009591e200564bc4895148310ca30346048494138023cca38840e02100ff823b049904ea09946328d0706c620485f608a209a205dc4008312193a13bc6898516040409b00ad01c305fa0638110048a0),
(0x37c0d37,0x3ae13f4099940d1206007c68b8cfb0a32145809b051306c627b80090cef17d8326405104d101960894283826c03860bf40c702200),
(0xdf02be84da495,0x8e8114c42680b71254416c2048385035c0d384048ca9026632dc22302d525de5028417140d182c2ff823b049904ea01e41328c651a0e00b426c0d1a02b402280e1804304d8027024502fd0),
(0x6f80d60afa,0x2ef09e411185e3833f23322fe028d816603ae126405104d104ea01e41328c651a0e00b428d01c30138122817e82200),
(0x6f80df535d,0x7c0818cf607be028826882250a0e070c17e82200),
(0xcfa34a89b0d1c02d,0x4c077863e0cb2152c22c01e784290),
(0x6f826b82b1,0x11201df2062514c41290b715e630709328c65162431641f492f120ca325063881e2025450240799177124c105423b040d1380242028e0bd505de526428d02750a0e0ff82798a0204d80bf40e1848a0),
(0x37c135c,0xd908ea0d10a520cb21a3c22c0039051f081c042028e097717aa0498177941508ec126413a85070a34070c10102fd0),
(0x1be0,0x24e8312060a4f2484b14f82304469c565890737a820f099f94d439e426b049410da192c240c5fc0108187a093c68e8cf607be116c01a0d20005a146803c826518ca29d411280cb0a0e02882688499080409b00e180430138122817e82200),
(0x4d75afb17a1259ab95af5c1,0x107832c220e45a0dea088427b602f862e1194290c21ac62f940800682f78515847214d80bf429080430),
(0x135d3583561a6c8d28bd092ebc246f,0x3a086062e1228190c32d804219a500a00f501640968139666509eb9137121e08f45069d2206ac2cfc86d083d188800b422f008e260a2594a1e045b02c42ff05ef0a2b08d011c8606952104d8088017e809c0),
(0x4d7449246d,0x3507de25500191c5d18602520d3602020),
(0x4d755aa26d014b46e2f4249,0x23d05906834c28140829082b80c8b03d11a4810b4a22046808e42880290826c0),
(0x2f4224b24b1ababc0ad76aea6f92b04af,0xdfc15a0460141e52484b91b4b0),
(0x69b5e849e779f237892c92c6aeaf02b5dabad3d,0x9302109492286c51705d30bdb110a4f5029301a1125067080e582ab105a11780a30d2104d808800c7009c0),
(0x135d3583561a6c8d28bd11b48de24b,0x8404300f5000e896818b848a04941486196c0c3c4d2805005a6349c0a9046504ca4d586918b3f2082503481a0c4402c42ff05ef082d02ca50f022d80e7245611c8536052109140bf404e00430),
(0x135d3583561a6c26d13580a51a517a,0x2980d2c21803d4102a29cc1ab0c4d03262fc09640137121e08f459d0a0d37ca0f60958902e392c54a00d608da1a4a11c8634027a07bc311021e802d011c50f022d85210440010c17e809c0),
(0x9ae9ac2f3ad3613689ac0528d2,0x74c18e024306462260a328bb337ce31dc4ca192837a8255404213ef07b607e041c135617a21170a300c8e122c70d8625848409ae1148a2783f2055621984c90b0b0a520c144b2943c087a116c0b10bfc17bc25b460d002d08bc0ffc2190a6c0138088017e85210),
(0x4aed675a6ccf9237892c49a8b58ae467ef3cd3d,0x1400a331f267e083593db132862148e582ab105a1178136009c0),
(0x135d3585e75a6c6ae8bdb4604968af,0x1ed8084317c302007c8828220254ac03b1953298aa4f4a2e883412da29604b10bfc17bc20b4211883c235834905e8843d08b60f500c10c0d212c29b0201009c05fa148411000430),
(0x9ae9ac2f3ad364699aba2f624b,0x2801f2654c83b18a338be231883a9c52090c50d8a30052c091020f0a06916d14b025885fe0bde184626b06920bd1087a116c01f0c0204d80bf429082200),
(0x135d579de75a6c26d13580a4d5d17b,0x1ea0160000a30788a6029d18600f406120c09167428fc5f2841619ae54b404b083e187a1178295010818b6100813601c30)]
private def learned11 : Array (Nat × Nat) := #[
(0x1b422f426b12a1a3491ed18,0x141ea094c02c0064020f1427075c06600ae84020),
(0x26ba6ae8bd34d892a8d2,0x44d07e042440c80937159014a4847143c087a0f842170c8114f4116c20d04b918bc0ac4a22023d141a60b8e390c680a42088002182fd0),
(0x9ae9ab9a6c24a24ac67d1a6d19,0x89a0fc0848813715900640485933a23e8302420583d0053a438021e845b02c42ff05ef0be1048830b862f02b128880f9429082fd0),
(0x135d35745e9a6c24a,0x14bc14e8c3007a030906048b3a1320109c0cc015d0a6214c011e8a0d347e2f940171c1619ae50f41f08244185c31a02390cb9190229e822d845e044009b002182fd0),
(0x22f424b24b1b54d5cd36237b5766bed3d,0x3d70328749cce580e7245611c85ab0c1a097229b011002fd0),
(0x135d8bd092dafa8af45aab48daa6ae,0x2101ea021802d028a049414b6003a2c3c42802c81a6604dc487823d13582834c479524121654881ab093617a2111021e845b02c42ff05ef0a3008d011c860d04b9108240d053605210440070c02182fd0),
(0x4d744933bf,0x2188200042c6f304280444026269b029082020),
(0x26bb17a24a1b54d5ead5,0x9a41020106823d259074d406f92e034fa20f4a1690da067e25885fe0bde18d011c84840c7a02ba307c62d822004d8070c17e85210),
(0x4d74daad37,0x10b40d60207007610f422d826c0),
(0x4d748ded362369ac22f424b,0xa6807d062e1460186c25e418289981a6c20f0a94240d22c42ff05ef082d07b23178115840204d80bf404e05210),
(0x4d748de26f69b11b4d6117a,0x23816410e0147a25745069993383e332cd58902e3a64735ca9c04b918e431a0222043c087a116c0b10bfc17bc20b422f02200a42010c04e02fd0),
(0xad5579892915f39c,0x20808d8002c25884550),
(0x1a6c6b03579255a2e68e9ad4d762f626f,0x5003e4c51987632a647f88f91b072012309c6659c4311066f784171a3f182c25944c9108a038609b002185210),
(0x1a6c6b02379abd5a44953474d6a6bb17b,0x2801f261d8c7d94cd241c428cde188d72a760648a23895c1886220cdef082e30861484045046d0),
(0x34d8d602483579a3a6b535d,0x16403b2247a2844506995d1a7291c869e016215624ff04171c4407bc26b0623890e267e064cc6d082d0106688017e85210086022804e04020),
(0x34d8d606af24a9a3a6b517a,0xb006984721bd3296440a40ef0374076404cc85b118918c4033c0b114f032ba32e44d60c47121c43684470bb12a7a02e02068c43110674841fa02fd0114080813604020),
(0x6b03578928d1ccf8,0x4cc004810903fc303c04501c30),
(0x1a6c6b03579254d1d35a,0x21d0415114674f829e80b80a7e103453602020),
(0xd363581abc92a68e,0x265806c078605945699465002c6ac481b087d13726a5460c8bfb080e0fc8aa0053a077a49104d60c47132660b40ae090e21b422e02068caa0a4206382368402040409b004e02fd0),
(0x69b2bcc4948d29ad3468d1979c,0x11210246078342114643bca1d040c0),
(0x57992bcd1edbe34605626f848d,0x5e82f6172e6264c6d985b01621024536015a0),
(0x69b1ac0d5e495,0x6a01b66c8042d80d9135c0bbc8eb842b16526820aa180b4134c233c0bb8962224c13c0e0a854209520e0c1d8908c1886296c8339459010671d42478c5b1822529061e0d41021c459c46d09ac117010344168244188e29b00ad052107e808080e182fd031c0228201009c0),
(0xd365691a588dd7bf,0x1be0ec4891144312ba220ce0a822f07bc05b461403fc07c8022829082200),
(0x34d89286af124b3e627935a,0x134820400f911f64c5481412ca198c60cccc915350a6c93c021d0c431146620cc16842d22c4351401e945e00ca707c4e0108a05fa0808136009c0),
(0x9266b759d,0x2188216358c313c216926c0),
(0x9ce89266b79c1,0x431073a0858d77099f0262701c13602020),
(0xd36358125273a6af,0x2d308ca14d400b18af1a900b2896b0bfb0a8e15180b10d4508262a385188ae0381e20f4a4e0c2d20ca657043090da083e2cfc416845e088e2700a5502fd04d80808236809c0),
(0x11b66b6249,0x419006c551c292118e0),
(0x34d88de4f3125cd7c49ad3d,0x24c08425248a1b145c174c2f6c49418852384072c155882d08bc1484136009c0),
(0x69b2b5c8df59c8bf93cc496d19,0x740108c5c20f432184421a5f234a01401698d4b07a802904e9943912a407185ec8c220208111001b0c191a4209b00c701140),
(0x34d8d5d35bace12522fef16,0x23001cf2340033004b09651a9812584a3805306ac2f6461e041117f6122041e11ac1a940f442238c2e14d811b420102020),
(0x34d95ae68e237d671a2f17f69da34049739d,0xb280cc1a98073ce470c6008700aa8013802d07f609b00ad009c0)]
private def learned12 : Array (Nat × Nat) := #[
(0x1a6c6ae9add67092917f,0x11800e791a00830425865881c62a9c10e40e99a9d065010481ee154d08bc0d585ec8c3c028a30dc2088bfb07f0122041e11ac1a940f442238c2e14d8100817e82020),
(0x45a8936b3b35b,0x3db010867e0627826c0),
(0x3583461a6c8af8bd892cd5d79d,0x20a852c8),
(0x1a6c46f68c45f915e24b,0x2a8843a114675401fd8bd40340660844b0b3f21b42660a44090810784700a06902d007a317813a840504c6317460101c3040409b017e809c0),
(0xda026d13592562f495c24622ccda6254,0x5801c8669846783d322c44ce8259102433200e40613816e2a420fd017e83f30),
(0x9284db17a48c957096717d,0x1360e4002e89ff2),
(0xd362378928d5c26bbcec5e89186d3,0x132036ccd308cf02c4555003d8839016c6b50629897824b642dc4a89d5307c21058461925d106c52c066b947c18bc05d8493019c041050ac1779d32488c2f504238a6c0a420fd017e818e0),
(0x34d88de8af1251abaf3b17a,0x11880b1109e060a46606aa83d4165c611c5078c2401e2242c52e8bb1206c54c90d703e1095200b42580c4311066fc84b68cd728f8317829082fd031c0228110009c0),
(0x1a6c46f4578928d5d79d,0x7c802822a641d8e138a173320332409e952e247e2f940171c5b07bc225860a91922aac110c4519883382c2fc866b916d18bc11f061189ae07c212a40168244185c29b002185210114088017e809c0),
(0x1abaf388af569a2c492ed37,0x48007584990991916b31104f149df1aaf04ba30640339036261a623ce118c3a093e10d04fa116217c834840c702fd0),
(0x24a3575e7115ead3,0x99208fc5f28036134050645fd83f22822228c6ac04b0182c26081ea0847141050902118c3a04d8063810104020),
(0x1ab915ed1969b4d6e6ba495,0x910320313419d13f0202a0b4c0e3095208ca0058cdc9d3a05624f941f9140d17c209106238c2e105a11781ab0bd9180e0f786220521095409b004e02fd0),
(0x6bda2d5ab06d556ba4ec49046f6ad9d6f38249a,0x10803dc0a6899f06a0261c5ea0455150042905941a6c0),
(0x6ae6bda2bdafad369adcd7492959c,0x32306dc524458e11b4346e674cead8016192c3194465854f0944041022e8c5e06ac2f6460381ac1a940f442238c2e14d812a817e81140),
(0x35722bda6cd5a125cd6f3804af6bedf85ef699c,0x19103001328499c9f39103175602605128323238c6c70a1c854a07a202588c1140d24d8070c17e84020),
(0x35722bda6cd5a125cd6f3815be257b5eefc2f7b,0x10304ce28941801152364445a0cca13e727560260591924323a655741ab0bd91a940f441828896230450348b10bfc13860bf413604020),
(0x115e24b257b5f5af6ad9,0x3a60c70121826c0),
(0x6ae457892da32ad8257c5eda6d5bece035688df7e1,0x396065098583e7287422606af0323241e51780c90a6c0),
(0x1ab915e24b24d34655b0d7d257c5ee2fad36,0x25005a023b9152076631942b001ac11486f68aae052417bc2d584c908af17b22f442238c2e181a483c93605210),
(0x1ab915e24b89d34deb3e4d74df2701a7135d,0xa203301680440047418c014b2410496b888f1068256813600430),
(0x1ab915e24b68c92bd5f24f389d45eda6f59f8bf935c49049d,0x31a0576242848192d3193c499c58099060600421803694890874093c20a88362ac4019ca2c0837232864a0e0694b112fc5140a9081c3031c056813604630),
(0x3571251a324af24e3dec490d3c4b046f89e717f,0x40c15d826716346c008850b2225a631408e185210),
(0xd5c8af24a35fe73af7b4ae09212c117e,0x3ab00da6b94d800ba714ce440c6328a250380470c17e82020),
(0x1ab915e24b68cb5fc95ed379ce9271ef695c,0x576040c8949a67122a2c00a4703222ac83140ab28067293c4c04d66830d320c136452c8c89048830b860691c304d8063829082fd0),
(0x1ab915e24b68cb5fc95f17b69bce755ae49c,0x3541d4015f044403f84638c1b02a04d284c309f61246045c92c913620f040884690106271a09742b3043a082a20d896b9168333230349220c2e172631f417e826c03860fac290818e0),
(0x6ae457892da324af69b9274de535d,0x1c9836c1ac6519c1fb0cb317f62d04e5d8c8e156a50e008b91d32978115c8cc8c0d248830b8518129110b851d418c8a252250728c4980a8e04d80bf423681c30),
(0x35722bc496d19257b4dc93aad4,0x2588164191232cc5278419006c55a012c9136225066380e1826c0),
(0xaf324a346637c08c4ae2581a786f2,0x123818d1115321424a45698abb144a49b029082fd0),
(0x125049135c04646fa73a6f94ae13ce2fa93c,0x2407203294a410a2801b430540840c3a16420e9cd8d1a3b252a07008e182020),
(0x24b68cb4dc49135c04646f9a746f94ae34f09e717f,0x87410544ee1a2826c04280a5b049e10a004282b5816215a62a608d60c3d03805034a5889641966306401b152105fa0638101026c0),
(0x115ead59b0346e33b7bf,0x37d0364669861405210),
(0x115ed3756a91bcdf295c2799ac9a36496,0x4a5045000905b011621ada0e4060a843a18862770d2398a0261a6b3415514b112c832cc5578419006c423cd7e818e0)]
private def learned13 : Array (Nat × Nat) := #[
(0x115ed3756ac5f4d5cd19125a5709e6960,0x11c820a836a38742428ab2a56b0ad8099c8818d6a09b22b34033930d355452c44b20cb3183200d88479a44185c30349809b23241e4cb89828d21038609b017e818e0),
(0x8af69bab562fa6ae569092d2b84f3,0x818267157615b955f9c9e1ade019c98699ac188e30b866c88962216520860693d1038609b0290818e0),
(0x457b4dd5ab17d3572b4849695c,0x4ce048063802bb078a51084949c3a0694045460a8c8e045655c015784d911f42b34033930d383200d88479999181a49106170a6c05fa070c0c705210),
(0x22bda6ead58be9ab95a424b,0x37e0492306c80e907824302d9c1140a7a082a10e84ee1a6722062aec0ed9c8e14aa710862704b607a8063063c00a0220c2e3412e8571081a517447d0867261a71201888c06155452c44b20cb3183200d884799ac188e30b866c8d2104d80bf40e1818e0),
(0x15c18be89b4d2424a58c12cca6f17a,0x16e05e04b70554272001bc53603f30),
(0x115ed3756ac5f4d5cad2,0xbc0339016e2108471826612402f14a1d04151ae6047863f8c161a0a0fe05f881b3157608e0412112933002abc12e8af5020c0f504bb0847141055c80608a11112c4cdc0619067261a706401b108f335c0f8419b0244135833644a28ab9188e30b8628826c0386148417e818e0),
(0x115ed3756ac5f4d5c24a,0xda829d123a300042308dc289810ac493919c30ba45e084d88b717200a84d971d5300484ef8d078a5d182c23c44830182027a46601ea097614b030540238a082ab24cdc01b10c3211e619ca428b0d388c26b81f08336028a2ae46238c2e18a207d0aba026c0a42100817e818e0),
(0x8af69bab562fa6ae,0x576076cc81948e14ce31380ee1255331822809c6825d08740ef820a8bd4027226608c1083c281a55d40fa15740358311c6170cd910ce4c34d888c06155452c44b20cb3183200d884799c304d81484201018e0),
(0x68e9b05674d2ad1868e35ed5f08d0,0x13b03ac114a520002a1264289245acd4e88fd03fc419ca0689c014d80808290818e0),
(0xd72b7b8ce924d23a55c,0x12b00ab822a2),
(0x8af3474d82b8359d35cab4cd2ad184ad347116379c,0xbc00b71af00b381390c8010aa234c13194431940101444d13ea140840242bb8088278a527c21d040c00ce4fa4a0689c014d8100817e808a03860808290818e0),
(0xad51255e766ba494,0x11e102c22f0a9d29ae6fe021e845b0),
(0x56a892a6bad37,0x29d081624e0047815a0),
(0xad31255e74d1d5c0,0x15301f2509c414119010ec6c1ca9714c842ca2a7447e81922816228ce9915573af608fc5f90c161af409106170c2317c206b052c0c1f087a03a862d83de159e430c61a08b802da29b017e85210914063811002020),
(0x24789551bb7bf,0xe080db334c233c0a89c1617f029b029083f40),
(0x69b234091f35c4571560ab868e,0x7a801ec22101ff12b605886be80b514b64544c1c852f3312707884708fd082c31f04d78bb12886220cddf8c150874228cdf70bf2183200d89fc097428600bf4290826c07e608080c7008a0),
(0x25ab464ab0ad3,0x7a8110804f0c8c2),
(0x1252340d1ed19,0x6d805b00d40d1019008d915de50ac59498f32a88442c2bf80b4134c3188067817712c44498057999237f02a746520cb41118219ca478c590762510c4419c1128b630f06288a6c02b414841fa020203860bf4045018e0),
(0x9291a068f,0x1f704a91146550861d0415175c56001d893210886219ca2c8083305a123c62d8c112948314461e098e0a42022804e02020),
(0xcf924ac5eda6d35c,0x28c1f90c3a0832105441b118e0),
(0xd1cd18247b3e44d7360ae0d675ef6d7b59b8130da668d,0x2400377275845accb51276246c61f8852917820a842dc6139190129831ec60f1165182c31f04d78867296225905f90bf814d8063829082020),
(0x1a39a3024a69bcd82b8379cacea5715a68af,0x6ec2bcbc1f24a408209df1d76084802e0157816217c830d057e82020),
(0x1a39a3024a46834def38ad3,0xe3057609984b999dc25a062dc19f108d02f028d809c89901b062530618058405ea0f5062100fa186827f898a00fd083c459460b0945157231f04d788c320ce405cc038c7324ba32c061d049f01f852c44b20bf2183200d889c1bf8153a270c290826c02b4063817e82020),
(0x4d6d3769d1b40490b7b35789580acad5,0xcf80c80ab803e626ec91302520),
(0x46834dda746d08df25716f6f7b12b0951162028,0x4a415d8a4411c64a48d3308dd13b84ae099f119012582bf40e1815a0),
(0x34734611a0d379ae123cd1979c,0x321021049f8c91890913e66344c8b158701122218ac304b5089222dc0468178146c082844b0585087410300b288fd018643f0a588964145e106420b0c7c135e22e022a0067202e69746580bf8106c470c17e852104d806380ad02020),
(0x34dc4d604a01491b495ead5,0xa0a0f8417a82521),
(0x247c4f15a937c,0x1188254116226d62e1c69082fd0),
(0xd3724780a5e3a056,0x48c13f10d133e672d407e800918a209746580bf8106c44e0d7e8521031c05680e1808a0),
(0x1a6e48f014bdeda32af2,0x11c04ce248c51a92b0336a494c4468d8b08a04c8453a93f10170115001b113830ce405cca28ab918f826bc62882fd0a4208080c7015a0),
(0xd3724780a55a979c,0xce808484090210363004488862b10d0e81f880fc296225905178419006c44e0e5910fd00122cd821d8451038602280ad018e0),
(0x48f02500a55a917d8bd24648da55c,0x28505402d2459901d233d641744a4995a0)]
private def learned14 : Array (Nat × Nat) := #[
(0x9aca6e95c014c5f62f4056,0x1a4830222f447ccca5047d0),
(0x69b923c052ad4,0xb1c023446d0d8f021021bc63d04150b1a05884d3158a002e6fc420b08b808a8004852e8cb017f020d889c1940096443f40048c510a42070c17e8403011406380ad02020),
(0x5317d2ae5e7eb7e26b3582465a6e48f,0x60c09c042b1c7b16d430c0059157643fa49485828ab701b4259487d0807117009d08a49d9008e6515021e04b220ba3484101015a0),
(0x8bec5eab7e6944ae34dc91cad5,0x4500d80a22824230f8087415b89aa353a11802058d7644a4236866c88fa121031e8037894004d8148420181c30),
(0x45f4ab917a6ae25715a86af9bd9a3049646d,0x47a0064c0d1bdd13925278a020057242807ac4120a23072032085031c6808e43034a90826c0),
(0x8bec5e92b8249,0x308181125e20ca69b023e82020),
(0x8bec5e88da95c34a1571a6e48e,0x8e02c98980166c05745c11259087610d02c90448006c529c1c39012191212c44b20a2f006845b465c8c3c031c088002185210),
(0x45f62f446d4ae1a50ab8d37,0x183027010ac71ec618057644a42da84f5815b01644cc84fe9554160a2adc1ba0965200e364653a114938e651502ca847218e231e801b10342878120453d005d10de2500290815a08060bf40c700430),
(0x22fb17a236a570d2855c,0x102c2ab9a9d281a20f013a041f0330059467808af2b2c017465c8834235836502238c7118f410f0037894004d8100820180430),
(0x8bec5e8da095c13589580ac6d3,0x190084e163cc5b8416107806b06ca04020),
(0x22fb17a35825704d691912b01580d6495,0x19b820814b230c04bb00f025a0409051182b70720201c4b7147326e828e06c798b7081a30584930448006c52242588964145e05b465c88af006846004cc0d98088e34841f9826c0086063811002fd0),
(0x117d8bd11b52b8694,0x4460850d2c8390140a76482410c9617f0166418a0475030022bc0cc0d98011a05e04378d97090230f00a0027a088e31c463d00c3289000d8a4484b112c828bc01a116d197229b02908403031c088002182fd0),
(0x22fb17a4ae09a88da68e,0x8703e112ba06b84c0133608ea302c07e94020),
(0x49468f,0x11d42c08ca41),
(0x117d8bd2570aba695,0x119821f00d314180574012118022ec31d45e800fd2b3808148a500b708920fe49f4912602f0230c84680362068500813602020a42063802182fd0),
(0x8bec5e92b8694,0x6d059a221031e82ca01c30),
(0xcf94ae092a37d7c048e3e755b48d1,0x175836f3236721c4be1046200c602404501c30),
(0x22f495c2ae092a37d7c0458a365a38918,0x37008e9127236a47f4d509a9d170a567c2000c4c085632b04ce186f07cc06f46ce02fd0),
(0x8bec5e92b846c,0x8e8142942b07162118e3303cf153a415493a005d1b400ef8c590a0c02ba03c4412118021ca45d843708f3277a43689e88c7a02ee24982218c680b2810a42ce8867290a323c6ce040d1380367813602020a4206380e182fd0),
(0x45f6f3ad3a12511bc4da8d1,0xaec155d52c89333816002404501c30),
(0x45f6f3ad3a12511bd15e6ae,0x15d82abaa591),
(0x8bec5e92b86af,0x2b98332018227ac9088a5222ba3510c8710c327d24524d4e8da206e832c82cd959c0358311c6388da108f4165024484b112c828bc01a116d197230344e00d9d1b3c10080ad026c0404063811000430),
(0x8bec5e92b8d19,0x15818302b704e02da843788b2218227f49088b0518e42524e3d88fa14b230c00038c732afcf68c6d204531892567454e8da206e832c82cd959c0358311c6388da108f4165024484b112c828bc0b68cb9181a27006cf0036206854840c7004304d80808110015a0),
(0x45f62f495c,0xf50221007b083c40e40b28da503fe2efc47d09742afcf0c02d18a591b480a746d1045316e826b062494b2088e366ca388da10b3810346ce89c01b3c12242588964145e165001a147a02da32e450103f304d8063802182200),
(0x117a4ae91bcd1cd18,0xd8017125d2af812c0606883c0330057425c898e0086148413604020),
(0x8bd2574d5c24a,0x5320af600d852e94b0192c49e809b0a30031c148417e81c30),
(0x45e88da6b056a892c8df35d,0x21b0460025a023c29c215a0),
(0x8bec5e8d5c46f,0x5785a70aec71806430a10006c56a41e8842e126c28c01fb8c0d2b501698290818e040409b017e81c30),
(0x45f62f46ae,0x813c061809540a4853648a419ac0b54111c49b0c2e17a208c025c8c0204d808080e182fd0),
(0x3579ac1a6ead5,0x36826c8a520),
(0x117dadf8258a32249,0x24c07f8c3512627484101026c0),
(0x45f62f55bf,0x3900446520850a18da1b5a08a065b010818f012c01fc8b8d04ba112023d05a60b56070c10105210)]
private def learned15 : Array (Nat × Nat) := #[
(0x125b4ddabe49d,0x28c0240e578994325066381f5826c0),
(0x9ae91b496a24b69bab5a33eb1b,0x1f78155202056bc13c8052129e4cc4690815a0),
(0x117d8bd11b4498494,0x9401a104a8071048c8db0047a2834e161214372034e10209482192c31a02390da6021031e80d60c6a0b5610f422d80361b5c060c53d026c04400bf40e1818e0),
(0x5e66af9ae9ac08de495,0x3d4265883b12701510ce1815a0),
(0x45f62f446d,0x4bc022e14e12d88c961b64059c4d60c6a04f416ac21e810818b600d86d7047a04d8070c0c702fd0),
(0x22fb17a,0x23201ad3a6e32f02a33413181a551c61690b811b416cc0840c5b006c36b82d5816d17cc12e463d0230045606f453602020386063811002fd0),
(0x22f66af124abe66bad37,0x1180142551c61d012417f620f8dff841228ea315861c148e028e310423202ac222c46b4e9b8cbc085a522c236826c0),
(0x1ac08d8d36,0x28e037028c4658803d2a9231782238bd11938303485c08da05fa070c13602020),
(0x45ecd6046c,0x12380869c64060626b4dc6835c104e1224a5889641614021858f05471874112020c8415106c56d46d605b6085a418486d03d114d814840ad018e0),
(0x36811b5a6e46e,0x26c0a3866c846a246226b00e182fd0),
(0x139d69b91bcd5c249,0x138259235a13640ad026c0),
(0x45f55e735c69b9ab8490ad4,0x3230aced57c094123e01fc25408110999155c12c00670b8d04ba093c58289f61246122484b113624b250ec21a049f082a36d02588964145e0db058f0448083200d8936047d0386148417e818e0),
(0x4d7115cd3b,0x1218108029d091243f02588964145e106401b140b18c014840ad018e0),
(0x56fd15c95d,0x29d07f01218258021004ba102c63005210),
(0x2f38d373572340494d18,0x161404b0c510),
(0x46d7bdce75a6e69056a89ad16804a17995704e024c,0x15205a8933107e2b12660c5ea09c30),
(0x22fa46d9ae34dcd2024856a9a340d626b247b464d2517e,0x756058ccda996a146a22a49339470088436f813b104223fa4ce4446885635a00adc17b8c65144a032c21d04151b6812c44b20a2f0832114423d88fa17e2001c6399036223c31fc5fc0b051a420bf4136018e0),
(0x236d6feb82f7b69b9a415aa68d03589ac91e55d,0x26601c63624c548abb07a827408b9993b016e0b40cbc088d028a2fc420b0bf810ce405cc27000718e650640e1826c0a4206380ad02fd0),
(0x8dad3756a89ac09424e2691be08e26f3,0xf502c48c4204cc11c082110fa1),
(0x117d236cd71a6e6902379ab95aa24a,0xc1802b1a1b12e60aec6e08267146a4b4c4da93391292770022815bf018228446de811e100e219ca3f8bf108e6405cdfc0a9d118650e820a8db4028a36e42588964145e106401b131401fa102c628847b186015d907d0d2102b409b00c702fd0),
(0x56fd1e6ad74ae092d16cf1d,0x48e057e513812119ce043a05cc53605210),
(0x117d3584d71a6e6ae,0x3804e14de07404ee00a924ce440c55d85c300ce4070e4311aa381a57082de05bb08c015d92dd05b906d8291061d0415163c11202588964145e106401b1145157231442dc05b70b68111c69081c3031c056813602fd0),
(0x11b6b7ef7b9ce9abd5a8af9,0x25d091248500430b0a063c112020c85210),
(0x117d9ae34dcd5ead437c09b48e26f3,0x178067202dc42108e304cc36406c43009123c24cc63f8c0d182c240c06194151b680cd81de945104d8070c045018e0),
(0x15e75bf69ba2c4de448f,0x9482bb14ba219ca58081737f034840c7015a0),
(0x8be9ac26b8d37,0x57604a4c33938d11a0634848b82b50332303489985c70b8c099c48481201112371419b0167177a56b023505c40b7011441220c471b6e10e820a8db4096225905178419006c4638290815a07d609b00e182fd0),
(0x45f4d6135c,0x2a485440846028cae404b112c828bc21d0419082a20d8ada018e0),
(0x35811b5a6c6af,0x67e1510016809c0),
(0x117dadf34d8d5c4947bdb5eeb3a24b,0xe985617872357c0e30b0518ca0258aaf098227a8354081c145c28c030d86da035617b231489ed148e1896113c0518c2317fe10c853604020),
(0x579d6f8daa2f556b9250da424a,0x5a01ea0ac5108e25480af040906320f0c91100cb27a008e09da9496053a4fe029082fd0),
(0x22fa6b069b1251ef759d,0xaa21180433049f186c372ca2915cc007846b06920c4716ac2f6464c043218bc0f786e482441146308c6e505b70b680bf429084020),
(0x34711bda6cd17125c56e2fcd18,0xe78460019815484b28a6c0)]
private def learned16 : Array (Nat × Nat) := #[
(0x117d35834d8928f7b,0x258841812b2473ce4314600ab8cc146e7001618ca327c2a783fb02da573420380a31878051461b845b084632206e6003c235834906238b561b9416dc2da03d9193010c862f03de1b92091053604aa04400bf429084020),
(0x8be9ac1a6c494,0x157c2b0446517a82eccea8103828ee3170a300c8e125070d862581cb07b45148a278305161601984c909652a5a65b461d0dcf0b9800f09220bde1878116c0d60d241b92111c62f03ff093010c85ab0dca0b6e16d01ec8a6c0440100829082fd0),
(0x45ecd1cd36357092ab8135a,0x2be0096187426488519c231),
(0x3681a38d5c24a12a5e722b6d18,0x14c000a06401ea0c2702c0122020f106c253a23f4218040b1ab222584b28c020),
(0x23cc92a59d49d9a344d79c1,0x418001072c424981b92),
(0x45f4d60d36,0x69605300c803d4112229cc22683f025a605480e30c65002c774c07e8430081635696e903fb02da4fc8a0385d1047e2ac49ec13d6205c703460b0dd006ac372822f03d9188e36dc2da03de188810f00a28c3708b6172429084aa044009b002182fd0),
(0x22f88f2,0x82fd0),
(0x46751a2f1b,0x1808a0),
(0x2b4d15e08d,0x204020),
(0x11a248f,0x240e1808a0),
(0x34deb3f35b,0x5015a0),
(0x26b913d,0x9018e0),
(0x5672fc39c0,0xb04aa0),
(0x34dc91f361,0xb815a0),
(0x34de6c28c0,0xe015a0),
(0x22f8af2,0x1182fd0),
(0x4e75a7608f,0x13815a0),
(0x1a6cad4,0x16809c0),
(0x4d7492b5c1,0x1700430),
(0x2b3935a,0x1781140),
(0x227a8d1,0xc00e1808a0),
(0x26ba95c,0x1a00430),
(0x2b7d35c,0x1b018e0),
(0x4dfd37cd39,0x1b815a0),
(0x11bc9286d3,0x1e04020),
(0x1b548de249,0x1e826c0),
(0x2574496497,0x20826c0),
(0x9284d1,0x1300e1808a0),
(0x1e2c2f2,0x29846d0),
(0x1e6caf4,0x2f809c0),
(0xd2e249,0x19413602020),
(0x26c11bf,0x19c290818e0)]
private def learned17 : Array (Nat × Nat) := #[
(0x45ee6bd79f,0x34818e0),
(0x11a208f,0x1c40e1808a0),
(0x135c12c24f,0x3c026c0),
(0x34da6b4f1b,0x41808a0),
(0x1632af2,0x4382fd0),
(0x56fcaba057,0x4685210),
(0x494249,0x5c02020),
(0x35749ae24f,0x60026c0),
(0x2b8135c,0x61818e0),
(0x22fc2f2,0x6582fd0),
(0x2b37bf,0x33c29083f40),
(0x34de6c208f,0x68015a0),
(0x12c08f,0x6903eb0),
(0x9515a62af,0x6984020),
(0x1a54ab0939,0x6a02020),
(0x2b7f35d,0x1ef05210),
(0x15e44b0,0x6c02fd0),
(0x9542b0539,0x6d826c0),
(0x4e77382d3b,0x71015a0),
(0x950de6271,0x7181c30),
(0x34ed37d39f,0x74015a0),
(0x2f8117c,0x7502fd0),
(0xde4070,0x7902fd0),
(0x1b505e626e,0x7a81c30),
(0x123e73ad3b,0x7e015a0),
(0x56fcd4075d,0x7f85210),
(0x1250de6471,0x8181c30),
(0x34debc335f,0x82815a0),
(0x2bccd286b1,0x8401c30),
(0x24f52c13bf,0x8505210),
(0x11b4d5ead3,0x8704020),
(0x2b509e64ae,0x8801c30)]
private def learned18 : Array (Nat × Nat) := #[
(0x23895e24d,0x8b826c0),
(0x34dc9aa24f,0x8f026c0),
(0xde4270,0x9182fd0),
(0x92d37e49d,0x94026c0),
(0x34dc4ac28f,0x96015a0),
(0x4d75a6e8bc,0x96815a0),
(0x49602a,0x98026c0),
(0xd42249,0x4c413602020),
(0x1ab8de6ad4,0x9b01c30),
(0x4d75a6e48f,0x9c015a0),
(0x5efd2c097d,0x9f05210),
(0x137e69d,0x4fc29082020),
(0x15e42b0,0xa082fd0),
(0x4e75ab8f3b,0xa184010),
(0x11e4690,0xa282fd0),
(0xd1a249,0x52013602020),
(0xa6c695,0x1f482020),
(0x277ed3d,0x53c290815a0),
(0x14dc4ab361,0xa8826c0),
(0x11b449208c,0xaa026c0),
(0x1a2cad2,0xae046d0),
(0x2f7d17c,0xb102fd0),
(0x26b513b,0xb2018e0),
(0x2f3b59c,0xb682200),
(0x1576b82257,0xbc026c0),
(0x26fd17f,0xbf04630),
(0x12515a64af,0xc104020),
(0x9305e64b4,0xc181c30),
(0x1b400dc251,0xc2026c0),
(0x12504942b3,0xc403f30),
(0x92d38249d,0xca026c0),
(0x2bcc9284b1,0xcc81c30)]
private def learned19 : Array (Nat × Nat) := #[
(0x92868f,0x1fb82020),
(0x92c695,0x1fc82020),
(0x92c2b0499,0xd2026c0),
(0x4df66c17bf,0xd305210),
(0x92d16e48d,0xd5026c0),
(0x11bc49208e,0xd6826c0),
(0x91e46e,0xd782020),
(0xd2a494,0xe002020),
(0x267449649b,0xe9826c0),
(0x92a24b,0x206826c0),
(0x26b6695,0x20882020),
(0x22f84f2,0xf702fd0),
(0xe326f2,0xfb02fd0),
(0x92c92e056,0x102826c0),
(0x5f22f2,0x10d02fd0),
(0x5e4030,0x11102fd0),
(0x22fc6f2,0x11282fd0),
(0x92d34249b,0x11b826c0),
(0x4d74a6e255,0x11f826c0),
(0x15e46b0,0x12202fd0),
(0x162c6b2,0x125846d0),
(0x9e8250,0x12684690),
(0x2f7e959,0x21405210),
(0x34da6c0dbf,0x12d85210),
(0x56fd2ba497,0x12e85210),
(0x135412824f,0x12f826c0),
(0xd3a249,0x216826c0),
(0x22fcf7f,0x13182fd0),
(0x2fc35e0,0x132848a0),
(0x2f7eb59,0x21785210),
(0x22fcaf2,0x13a82fd0),
(0x15e40b0,0x13b82fd0)]
private def learned20 : Array (Nat × Nat) := #[
(0xde4470,0x14702fd0),
(0x1e2c6f2,0x148846d0),
(0x1e2caf2,0x14d046d0),
(0x22f86f2,0x15202fd0),
(0x2b508e64ae,0x157047d0),
(0x2b7ed5d,0x22405210),
(0xb7e25d,0x22685210),
(0x26fc09649d,0x16285210),
(0x2f835c0,0x167848a0),
(0x22f82f2,0x17802fd0),
(0x35f51b37bf,0x17d85210),
(0x2f7e559,0x23105210),
(0x56fd2ba097,0x1c685210),
(0xd6135d23792555a8f16,0xc2e16c932805eb0),
(0x9ae9238094ad44699274dea6ae,0x19032a813211cc2b7898c83710c7e384430283ef112c585c5600c340),
(0x117b3584d75a6e495,0xc3402842f30918040221007140aa9221258f831e8df8154c532c49995b25cba0fc84ca9bfb18805048b2e049808b411584970238253a55ecdf2847f1c7006b06920db7088e386021615371),
(0x22f735d12434dc9286b2357ab4809024a,0x4ce062cb0483342cac1844659881112bc01289348bfb1314126022d0033382448a497104561bc638f831e8df81bd624cc91c129d292c18603100b311),
(0x9ae89209280481262be49386f517ade7a6b42f2,0xc12184453388e92316404059a1118002229a471f063d1),
(0x117b9ae8922b80d5d24a1ac809024c57cab589384d437a8bd6f3d35a,0x30203e48ec9ae333662250a55802822306040afb0e2a083639801fb0e431),
(0x11b66bad3758b893093517f24e5679632f16,0x60a03cc07a89590b3530186554df780102c5417ac3100b311),
(0x22f646d9aeb4dc9280481262be49ea4f324d2b5a2fe49c,0x3410cc406cc84b8bfb09665764730803339301168212892e1192549061612d71c402cc47218c821),
(0x1a6e6b257c9258934ad64df2702f3c4b3,0x18105e4726c0a208282614719c1fb0cb317f6225cf218c581),
(0x117b236cd75a6e49402409315f24f5279892d5ad17f,0x62a003c37ac1f78b4120184fec15904b323cc2fd82338894136659902f784af1c5a384873184821bd2179031b84572),
(0xad457cce76fc359c,0x860c0210e82ed86261),
(0x4d755f224b56b12d66b4f7b,0x309001008ce44601850bf61),
(0x1a6e6b257c892c92c49a56b5e7896649d,0x19903168e121),
(0x117b3584d75a6e6af,0x6610930116809708c92cd006cc44a14ab0050599c1fb0cb31ccc17bc305064b0c5411946fc0665096232ec50a1e370bd2197c2470e4416942ad4b07804412ce36b030685e4035834906238c2c25ae315ca5e062e0c84320872f05b70),
(0x26bad3d35709309ea49c,0x7480101c220fbc70b8ac018b40a7886493d41),
(0x4d75a6e49435712bc93aad4,0x116822b084a353a58442b4ae171876186004b16291),
(0x26bad3724a12c0d5c24c,0x2f481060af659ac335064416942f506f203311),
(0x4d75a6ead5,0x43608c015ec84786140),
(0x22fa6b0,0xce0c76394c70b8e6d0c1e39b0334862e0cbc12f02ea05241b9216dc3210db40)]
private def learned21 : Array (Nat × Nat) := #[
(0x6b19ae923892846d,0x8ac17b04f88b993),
(0x2bc892c4f34e04d82b3f9e1,0x13e091ce4d81441),
(0x22f6d379aeabc8d72f37,0x2b80c064acc1a00e700bde0fd862c0caf196638b47090bfb11920d04e5d8c8e1c8838dc2f48438053a11582f2061808ae52f029b8e511),
(0x1a6e6d45791ae492c49a4df2702f3c4f3,0x570180c95983401ce00fd86598bfb168272ec7288c581),
(0xda86b94df5e7a2759e0,0x570180c95983401),
(0x22f6d370471b515e46b9125925893449d,0x27c1f50c9b028839cc1fb0e2509662fec6091438291c19c82f78458195e38b47090e511),
(0x15c057946773c28d1,0x9f01f2575822016511),
(0x2b8008e579127233b9e1,0x13e03e48ac13aa391c30e033a86511),
(0x473c5c93915d,0x91c10e01d50c400),
(0x45f6b8008e5791272f3cb7a,0xcec0960559940c1),
(0x8beb4de6ba494,0x8701238209034117f612cc85c8e7800ec79dc19a16740c6e17a4027828d1bd819c40dd966f0b6817902ff0e180858515cb0d86511c6831ac4d98e0f08de17fc2f98e0b28b619b829b8cbc0),
(0x5700da8af224ba34493b79e89d567cd725be,0x221867527d439cc05710e62),
(0x45f5a6f35d,0x33a82581566503045c9b432caa19e80df08dd27ec389401493f218942fec6f60033364c3048a2b0de315bc44b8099929d27ca12c063f8e380cf20fa03288e4e0c3617cc7100e0b2a6e2cc4616161808b616d0217066e0),
(0x6af58c09288da494,0x45204cca410bf80),
(0x1abd5e424a35c25704de48e,0x7a617b8414832121ba10fc499929d2cf806ec6fa85f31),
(0xd62d37adfd7066fab7b5790929a746d4,0x6270820584c5dd8a92064223746f705901bb8176073e82a9094e191c70804b018fe39f012911bb157050b82f98df50),
(0x6b169bd7055e46d535c2b5049c48f,0x820189c9dd8b3e064223744c80dee08f836406ee06350),
(0x6b169bd6feb82f7b5790928daa6b8,0x247843d1bdc235c5909204287e39f454e967f055e191c70804b018fe39f012911bb185c10642f98df50),
(0x69b8920dab361,0x35810f40e3848f0),
(0x69b8920daa496,0x35810f40500e300),
(0x1ac5a6f35cbce2bc84946d5,0xc4e0cf80da819018a05630e3e0d886c6a0a7461f86471d040c846f7068107683a0019b03bd285c11442f28df7181810e83268df50),
(0x1ac5a6f35cbce4df55e424a,0x5b603345018b1f06ea06ec99305ec18d63208316004f336632c01148e0f0cb6191c09995df0912581cb3f0e830bea10b82fb8c0c063c18702588e25045e106432a05e51be6386c23785ff0),
(0xb7b6ad3ce95e449604b13508de6b9,0xcd05b637b0593004938fc17c41018bc1163e0dd42f98e1b0),
(0x358d6fd6f739d579092cda8d3b,0x782121be257b81dd84202bd828a40f88b99390426ec742863418d626184d98e120c1e196c323824f1bbe122498f04190c3819502f98c6f0bfe11506f506381),
(0x6b16ae2c6095e4942471ae08de096,0xf042437c4af703bb084057b051481f1173272084dd89b31c68383c2fd85ea0),
(0x1a6eaf214711bd2b8249,0x27e0642393c6f7005c3bf437c071a05ed1),
(0x6b169bd6fd5e44942470a38d7046f,0x17b02100b993bdc2c84a1f89f113763a2032d8e870ca817cc63785ff0),
(0x6b169bd6fe6fab7b9ceabc84966d4,0x5fb0c1e596c0d984a728d60ab0b4482b82d0c17cc63785ff0c7031506518e150),
(0x1a6f5bf5791b40daa46e,0x91c01ccb1584351432396c13f0b211bdc08b0f04064f1c2c37b451889ac0),
(0xd62d379ae5e726faaf2,0x334183009299fe252a37d061f8264164221dc64f163c0c8e32006f706891140071cf45868a087a128c71b0c541c2a18e0742046e1c9a314420604b11c4a08bc20c85e51),
(0x1a6f5c15bdbded5e66951362568d72ad836a9b415f048e,0x5e615e08100ace016029c871394b209002cf80ef064a1886235c2028bea1408426894e94510c7018d82f7048f1),
(0x1a6e68c9ae5e71a3048f,0x16202ec0c510)]
private def learned22 : Array (Nat × Nat) := #[
(0x22fad37,0x189c2bc00b715e63070967002014e42a58a400c7c0c943a34a218ca0080a2f149f50a0427a0026894e968e057002208dd918029120abc2f685ee0c70191c64a0c8f185218d83180e1f18e210380370e0b1d1812c4712822f093e10e82060387283210546ed05f71bca39ec19b03bd28a216d0217066e0),
(0xaf329b892ab8319d5bd9ae523a2b1,0x6270af002dc5798c1c2),
(0x22faaf3,0xef00d7096431f0458029610401a40167027211104268a400aaf0bb019284dd949f0818191c4ff0ca0081e10145f7059c088637b42f704151bee37946c126380be4178864a0c8f18b630a431b06391c60387c638840e0c1636d0337068f0),
(0x45f4d7335c,0x4160c42579c61391710742035c1d8943d0886323c2f905ee114648bc190943a0818106422c84151bca36d034786910),
(0x34a01284e0cf8,0x4cc00a4aec003a11ae07f861e043d0),
(0x22fa6b95bdbdede34495,0x19541f81014126e2ed80b88bdc20fa2fec1f910a31d2606b070105f50c820f941eb1638082c3780347865117d0186c21e8623183e316c349042e0cdc027cb48829c0),
(0x1ae56f646f6aed6749ae49c,0xdd414b91f52),
(0x8be9ae56f719f24a33e66b646f,0x19e026416304ca8c3013e718ee38b47090e9500f4392022783fb17b82ca0f1b8439121e04dc4b88de707b2308822f064d1ca231b86ff087718b61a48027861b0d2217b02190e8f0),
(0x22fa6b95bdbdede34cf9,0x2ca05ac2b4c9fd82e03a6a151c24e0e4913581a580518de00d1e193461e8623183e316c349042e0cdc027cb4886940),
(0x117d35cadedef6f1a,0x2670bd000e85d086970c121a5014e045e0d1e10f422d86920),
(0x117d9aeb3e449649b,0x4c80da0de41c91109670e43200e372d1e19347288c6e1d22187461b845b0),
(0x45f66ba93b78dc6748de24b,0x19e026416304ca8c3013e718ee38b47090958091c312c22783fb17b82ca0f4c845e07fe10c87268e5118dc3a442f90e8f03fc575861e045b0),
(0x117d9aecd6d1a024a,0x7e019544e3081412ca4ed80360bdc27f60fc89eb129d109e37802f604321d1e19347288be80c361a4421e0623183e316c217066e0),
(0x8becd766b646e,0x5940b5856993fb05c074d42a3849c1c9226b02f0068f0c9a3a4421e8623183e316c217066e0),
(0x117d9ae91bc49715b,0x1a6419401fe27b8504822f068f0ca23a4421e045b0),
(0x117d35cadede3624b,0x18023b8b183c5a384859e0e950650695c34c826416ca41e84539e4807b4513c1fd8e9d0bd41a68b1c0bd9184411783268c6e1d2217f843b8c5b0d3817c874786920),
(0x8be9ae56f6f1b,0x1fd841227e45a6c4278e9e0be437b02190e8f0c36194474886920),
(0x45f66baf7a,0x18b402783d728140c384241e1a153c0b8024695ef10ec09848cb15b4085c19b82f005ec08643a3c30d865118dc31bc2ff86910bfc387461b845b0),
(0x22f75be8cfadeab8115c,0xacc07c98763),
(0x22fb35d125c67d6f449d,0x2aa09622cf025d8a6416305238595186028960f9c63b8c4f080e028c71b81fe20961100350806b2c5a38486da05e007fe10c8747864d18dc37902ff0e1d186e0ef4a1e045b085c19b835004ae1c4c10307288e910),
(0x8be9ae4496f1a,0x81019207508b65091a240454f1ea208183a6084f95b40bc01088347865118de17fc34885fe1d401a482f506381),
(0x45f4d7224b,0x12c069a28183a70203869f1be43a8c34786920),
(0x45f4d72b7a,0x8801a840ff089f214657c81f90e26081836d03288dfe1878116c35005e1009e3a9030d86910bd810c874786920),
(0x22fa6b9,0x6980d3e1a9435006920),
(0x45f66bb35b,0x41207f61a6c5f91638067e06ec6f4069c085c19b82f0045e0d1e194474886a60),
(0x45f5ef735d,0x374014913327ca18e019f81bb1bd017601d080d703fc228cb53843d0878116c217066e0bc0117834786a60),
(0x22faf7b,0x6470cfa52c071c033f037637a02ec03a101ae07f861e843c091e028caf70a2f0642506422c85e51d5010b833705e008bc1a3c34886a60),
(0x117d,0x4150d4030e875485b40),
(0x17c0,0x30206aa0),
(0x17be,0x31206aa0),
(0x8f2,0x2ea86aa0),
(0xaf2,0x2ef06aa0)]
private def learned23 : Array (Nat × Nat) := #[
(0x4f2,0x31d06aa0),
(0x6f2,0x32906aa0),
(0x2f2,0x32c06aa0),
(0xf1d,0x24e86aa0),
(0x15c0,0x32b86ab0),
(0x179c,0x1f206ac0),
(0x159,0x2fc86ac0),
(0x15be,0x1fe06ac0),
(0x959,0x32286ac0),
(0xb59,0x32606ac0),
(0x559,0x32d06ac0),
(0x159c,0x31306b40),
(0x135d,0x2ff06b60),
(0x135b,0x8bc35d86ba0),
(0x113d,0x2ed06bb0),
(0x117b,0x105435a06bb0),
(0x113b,0x31286bc0),
(0xf1b,0x23406be0),
(0x139c,0x25886bf0),
(0x119c,0x22186c00),
(0x12515aa6af,0x2d605494c1618d876086ae0),
(0xad535734dda328af,0x42c2b69102261a7b0835606b70),
(0x12515aad37,0x6fa18c884715dd192001fca43163318c01b100cc0de70b7018bc24b0c3d0c6c2f4436186c20d581ae035f06b10),
(0x12511a68ae,0xcc05e700fe66b07198e1e08c010c024b0c3d0c6c3af835c06b10),
(0x928ad5,0xbce06b071109980bae0408f63008e12162ec4b6283d10d8618bc21e86361d7c1adc35d86c20),
(0x92846e,0x18c81b5922c36aa78586f68c64235810f431b0de01d8e1ab035b86af0),
(0x15a808f,0xdac31913fd1bf4378075606b50),
(0x929360,0x619093c465c4e2011914905964a4b8058142438c8af70631092c383c30702823c2e4e4064108da1c683b2436386c80c1618d875606b70d841af835706b00d721abc35a86b10),
(0x494,0x16024b88de0cb23880524098f12324710a4f0bdd0d940e405411c8211b4383c31a0ec90d90183830b96c70c16125871b0eac0d841adc35f06b90d5e1ac035706b10),
(0x536,0x20b06cb0),
(0x24b,0x31c06cb0),
(0x496,0x25806cb0)]
private def learned24 : Array (Nat × Nat) := #[
(0x249,0x2fa86cd0),
(0x68f,0x2ce06cd0),
(0x95d,0x191c35b06ce0),
(0x26c224d,0x11c0ec4a0f0ddc253a2f406048960208e588476806bb0d841b3435706cc0),
(0x1ac26c2d37,0x99861726e82c34414940b0c0c0a748e38ddc1358311c5e986cd0d601ac436586cf0),
(0x8db361,0xa5e0a7444f1c300816242c6ab9bb12b941b4c1ea0ed20902388464781ac188e31c475f06cd0d721ad035d86c20d621b3036786ae0),
(0x8dad36,0x14bc2be9189353a23f4218040b116a22386ab9e46076257280d60c4718e23b5035f06ac0d721b3436806b40d761b0836786ae0),
(0x11b55aa8d0,0x46c075431390b5216e35f461391901b126f504cc0442031270788470b7d29502fc414e88fd088e31c46f706322da803e876a86b30da01b3035606be0d721b0836686ae0),
(0x8da6ae,0x4c82d41c0007546a983be37a8266008589ae008e3b106b6933602ec302420583d00dac185c1f0844718e237b831916d40daa1ad436586d10d7c1b3436106ac0da01ab435706b00),
(0x46d,0x5203905d9037401ca4b9005b113324704a748ae8d8a3c1a16b036b86d50970023071915ee0da806b06238c711d961ad436886c20d721b3435f06bd0d641ab036786ae0),
(0x6b0,0x36836786d80),
(0x694,0x182c35706d90),
(0x26d,0x103835706d90),
(0x8d2,0xdc1ab836806d90),
(0x1361,0x24786da0),
(0x939,0x17f435c86da0),
(0x11bf,0x2f706dd0),
(0x137d,0x18c835606dd0),
(0xfbf,0x23035906df0),
(0xcfc,0x25c06e10),
(0x8d1,0x5c81b8036f06e20),
(0x6a,0xc5036806e30),
(0x26a,0x3f436806e30),
(0x48e,0xa7436686e30),
(0x56,0x11e436d06e40),
(0x29,0x12c836d06e50),
(0xd19,0x3121b7035c86e60),
(0x55d,0x17d035b06e70),
(0x2d,0x2c036d86e80),
(0xad2,0x57435f06e90),
(0xd1d,0x46c1b9836e06ea0),
(0x2ae,0x23306eb0)]
private def learned25 : Array (Nat × Nat) := #[
(0xdbf,0x75436f86ed0),
(0x254,0x17f037606ee0),
(0x8dc,0x2d436806ef0),
(0x0,0x57d0dcc1ab037886f00)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12,learned13,learned14,learned15,learned16,learned17,learned18,learned19,learned20,learned21,learned22,learned23,learned24,learned25]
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
private theorem block974 : checkWindow 974 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1038 : checkWindow 1038 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1102 : checkWindow 1102 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1166 : checkWindow 1166 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1230 : checkWindow 1230 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1294 : checkWindow 1294 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1358 : checkWindow 1358 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1422 : checkWindow 1422 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1486 : checkWindow 1486 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1550 : checkWindow 1550 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1614 : checkWindow 1614 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1678 : checkWindow 1678 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1742 : checkWindow 1742 36 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h1358 : i < 1358
  ·
    by_cases h1166 : i < 1166
    ·
      by_cases h1038 : i < 1038
      ·
        exact window_sound block974 (by omega) (by omega)
      ·
        by_cases h1102 : i < 1102
        ·
          exact window_sound block1038 (by omega) (by omega)
        ·
          exact window_sound block1102 (by omega) (by omega)
    ·
      by_cases h1230 : i < 1230
      ·
        exact window_sound block1166 (by omega) (by omega)
      ·
        by_cases h1294 : i < 1294
        ·
          exact window_sound block1230 (by omega) (by omega)
        ·
          exact window_sound block1294 (by omega) (by omega)
  ·
    by_cases h1550 : i < 1550
    ·
      by_cases h1422 : i < 1422
      ·
        exact window_sound block1358 (by omega) (by omega)
      ·
        by_cases h1486 : i < 1486
        ·
          exact window_sound block1422 (by omega) (by omega)
        ·
          exact window_sound block1486 (by omega) (by omega)
    ·
      by_cases h1678 : i < 1678
      ·
        by_cases h1614 : i < 1614
        ·
          exact window_sound block1550 (by omega) (by omega)
        ·
          exact window_sound block1614 (by omega) (by omega)
      ·
        by_cases h1742 : i < 1742
        ·
          exact window_sound block1678 (by omega) (by omega)
        ·
          exact window_sound block1742 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapBranch
open OMA.CupCapBranch in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro g hp hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9 hyp10 hyp11 hyp12 hyp13
  apply anchored hp
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> grind only
