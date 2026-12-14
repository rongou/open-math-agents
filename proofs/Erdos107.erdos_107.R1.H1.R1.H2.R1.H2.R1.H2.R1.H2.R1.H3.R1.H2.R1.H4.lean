import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
  h 6 7 8 = true ∧ h 7 8 9 = true ∧ h 5 7 8 = true ∧ h 1 2 3 = true ∧ h 4 5 6 = true ∧ h 9 10 11 = true ∧ h 2 7 8 = false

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
  | 2 => [lit 5 7 8 true]
  | 3 => [lit 1 2 3 true]
  | 4 => [lit 4 5 6 true]
  | 17 => [lit 9 10 11 true]
  | 18 => [lit 2 7 8 false]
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
  · simpa [holds_ofLiterals, lit] using ha.2.2.2.2.2.2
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

private def premiseCount : Nat := 2273
private def finalIndex : Nat := 4240
private def premiseWords : Array Nat := #[
0x1b75042e01b74ecd1b97020e10f6984f12d518af1b0f5c901f50e84e1894da6f01db970d17465a301db95f0f016c820d10b8fa8f1b951c90000ea82b12c95670018c842d1b4f9c500cb8fa4f1d95be901db4420e0192a42d082e720f0a6e922f01db52cd1fd8e42e1750a84e1f50640e1d94640e1974e84e16a518300870320f,
0x1b36fccf1f94e40e174f9a5001f9752d173158701f50420e1b970e4e194f1a5012d0f46f0ea6945019375b0f172b585014e77a5012a756500ca714501fb0640e1694fa4f086e320f001b75080130a86d01f972cd10e956500ea8420e001b94e91d759f101fdb508e15271a50016c862d1b36fcaf01d94a8d10d758af01752a6d,
0x19351aaf0a74f64f0010e427001b964912d718af175b9eef00190e49001db7281974a82e0172a40d1b971cf01cea864e1730faaf0010e20900152e451d7b9f4f1b4f7c501d7b9ecf1f88420e10cb56700172c80d1fdb942e001db7081b6ea64e16b4fa4f01fdb8cd001d93071973040e00175049001b90c612b4984f10e75850,
0x1d4e860e1b351caf10e498301b95242e01b70ead195afccf01b94ecd001950eb012ca42d1b319c70150f9c9017285a300012a84b150cf8b01b795cef10a9787001d70c8d01b950ad1d935f1010e578100197286d16d53aaf00150ca71fdb064e19751acf01d72a8d1d9b7f0f1db52e4e1b795ccf1f94640e1d4e620e19315a70,
0x1b90a64e001530491fd0a64e0012c86b01d92c8d12d6fcaf173d5f0f0630520f1fdb964e1d74640e1db95e901508420e1fdb642e1b94e42e1fdb860e01fdb2ad001730890012a8291b8f5c901290f46f16d93aaf1b50e64e1db4a84e01f9528d17591acf1b735d101f74e64e152e58301f70e64e01b6a86d1fdb970e001d7507,
0x1db8e42e062e920f172f5870150f56501b50420e0012a84910e658301750e64e001b50e710a9785001db70ad15389a6f16e75a5010e79c501d68420e0014e6291f4ea64e000a86490c97586f152518301694f86f0a43181001d94c8d1294ba6f1db9042e0874f64f17395f0f0c8e742f01fb928d0ea698501975064e001b8429,
0x18d4ba6f0e865630001730491fdb962e1b9d5f0f1d74e64e1db9442e194f7a501db0a64e0ec634101f50e42e0196a42d194fbc5001d90a6d01fdb6cd0a8e722f01fd950d18d0faaf001975060c72f64f01fd952d19315a5001db966d1b90a84e01fdb86d01d750ad174e9a500830520f1b739d1010c8543001fdb94d152f1a70,
0x1f750e4e001974e708437810172f5a9001b970ad01f9728d0ea756500130e82d0150642d01750a6d0c90762f01fd972d016c860d1970faaf10e59a3012d758af1b94a64e0c8e722f0a86340f1734fa8f1b315c9010a65830172f18900a864e101950facf1b74420e10e55610195dbeef1970e42e001b75051fb8420e175d9f0f,
0x148209000ca8681d8f5e90001db96b01db4c8d1db97f5019731af01b90fccf01d72c6d001084291d90e40e0e74562f0870f22f170f58901db9504e190f5a9001f8ca8d0ea65a30174fbe901738fcaf19735a7001db2a8d1974640e12e9147010e49810001fd90701fd92cd01fd72cd1daca64e1f50e82e14ea620e190fbc50,
0x1975bc9010b4966f1b0ca64e0130ec8d17291a700000000201b7528d0a824e1001db0ead001b9505018c860d001950091b74e64e1db0e42e0172a62d1274ba4f1952fab001d96c8d173d9f0f001973051fd6640e10e8420e1294f86f001b97491b94a42e12d0faaf19531ad01f974e4e1950ca6e1fdb864e10e25410001d9707,
0x1974c50c864e3010e99a70001750c60192a86d01fd926d1975df101b391caf01b750ad1db9704e001b92ca01db6c6d190e7a50001db6e71d395f0f197dbeef00172ec810e75c5001fb752d1734f8af0196ca8d1750e42e0016ca8808624e1001db6a8d1750f8af001750ca1db8e40e0a4314101b93064e018ca86d173b1ccf,
0x1b7486d1db0ca4e01db952d012e620d1fd9744e10e57a3001fdb72d01b92ecd1950ca4e00150a691db9500e0a864e300197528d1b8fde90016ca62d1b531cf001fdb66d1db75ecf1b92ca6e1750640e1690da6f01b72a6d10e49430150e785001b90a8d193afccf150a864e1950a84e1950e64e012a620d150e620e00153009,
0x12ca84d17291870193b7d0f1b951ccf001974490c94b66f001d90e51f70e42e19317a701d48420e1b97442e001b90e510e4583001db0a8d1db51e901db6ca4e001750e901d72ead001b752a1fb0e40e1d70a64e01b92a6d1d6f5e9001daca8d1970ca4e172e7a501b95286e00c8642d196cfab017291850172b5a901db4e64e,
0x1fdb671d6ea82e1f90e84e001db749170e620e1fa8420e17391caf01db92ad1529185000ca840d000e840910cb5870001d75080016e40912a9145012d0f6af152f9a9001b70a6d1f90420e1750e84e1daea64e01fdb0cd196f5a9001730ead1750f8cf1fdb930e08625010001f90e71931bc7012c756501d90ca4e1fd90e4e,
0x1b375d0f0843561001db6ead0175284d001d74e710e6563001d30ecd194e620e1b50a64e01d9726d16b0fa8f1b48420e197d5f0f1b97420e01db8c6d01b9728d197dbf4f10f4562f1950420e1b70e40e1db95f101d70e64e1b74620e12a758501db79f101d70e84e174ea86e1d7b9eef08642a0f001b72ca0172ca8d00150e67,
0x1290fa6f14d6faaf001b44291672b84f10cb7a7016e71a50018c820d0172e86d01b7286d001db4e70ea6582f12cb7870150f9a7001d92c6d001972ca1d97484e1b74fccf0ea6542f1fb90e4e0a90f26f01fdb96d1db96e4e01db96cd1db92e4e1db71ef00a70f22f001750e71fd9420e01fd2c8d01fdb28d1b95284e1db9742e,
0x1b96ca1fdb908e1b52a64e1934facf152878501fd6e64e01fd968d0cb4f66f0ea6965001d72c8d0018e647001f8e8510a95a5001b2a62d1672ba4f1f950e4e01b972cd01db8ead01750c6d001b50e5173518af086254101f50e40e0010ea4814a51a30001684291b90ca4e01fd928d174238100019752810c8583017251830,
0x1fb74e4e0ea656301b72e84e0ea6543016d91aaf1b70e84e01d50ead01970a8d1b759d101db7506e0c8716501b88420e1b4f9e901fdb946e12b6fa6f001b0e871695386f01b94a8d01d70a6d0c90f66f001db047000ca82a1972e84e01fb952d1b791ccf1db4640e10e658101b8ea64e1db7308e012e642d01972a6d1974e42e,
0x1fb9440e01fd752d01aca82d1530f8cf0130e64d1750a86e16d0b86f150f7a50001f96c8152f1a900018e4091b4f7e901b38fcaf1b751ccf01f950ad1b97308e1b95042e12d0f4af0130ecad0ea7785001b94c8d001b9467172f58901b319c9000150eac173518cf01b4ca8d01b6c80d152658301d0e420e019752cd10e95870,
0x194649150e420e001fd70512b4fa8f0c72b64f001b7449000a86250175282d001b74e90008642c00ca620d170a864e001752c8174fbc500010ea461730f88f001b90e901fdb26d1758fccf001b92c801752a8d1706583012a956501974a84e001975081b74640e1fd0e42e19375d0f012c620d0016eca712d6faaf1290f66f,
0xe6518100c8e562f1690f86f01b70c8d1f94e64e190f5c901db9064e10a756501b2f5c50001b96c51930fccf17255a30001b97471b315c501692f86f1690fa6f01b970cd012ca86d01974c8d0c98ba4f1528583001b96c8d001752ca174e98500a8e542f150e765019751af01db4e42e18d6faaf0128642d12a556300010a64b,
0xe864719371aaf016c842d0cb5366f0130a60d0168642d00174eac1b68420e1f68420e10c654301297586f1fd8e64e1fc8420e001b972a01b90a6d1b90640e194ea84e1d90a84e1daea86e1fdb748e0196842d15299a50152698500e62581001f952cd12e51410106256100010ca65174e620e12d0f66f016ca86d1b72a64e,
0x1b730710e49410197b5f0f10c8f4701fd0e40e1b93df101db75f0f1750facf00170e670008642a084314101d50e86e18d4faaf1db9620e1db9460e001d50e701f70ecd0017464b152b9a90152e785000190e6717319a501d9b5f2f150f7c501f0e640e1d4fbe90001d950512d0f8af001d970801db928d0a86f2501fb7440e,
0x12d4f6af12b6f86f1b971ccf14a518300086420d1b92fcb0016ca82d10a95670124314100a86542f0c94f66f1db9642e00174c8a1f50e64e0000001201b74c8d01fdb92d0168620d1b96fcd001fb728d001db0e71274b64f001950491b0e620e001b0e4910a79a500ca7785017351aaf1b96ca6e173b1caf01b2a86d1db0e86e,
0x1d52ca4e01fb968d1db4e84e12e75850190f5c501b95de9001970a6d01fb92cd01d70ecd00ca642d1b90420e1b4fde901f48420e1db0a84e1690d86f12d71aaf16cb9a701db74e4e1fb8e42e0a94f64f1fdb744e01b6a42d1fdb684e1f08420e19750e4e150f9a50012c860d17591caf001b0e69001db745001b75281748420e,
0x19728a10b8fa6f190ca64e12d4faaf1973bd1012971a6f0019750c12d75aaf00e6420d1950e40e1b94ca4e14e656301fd4420e12e91430190e640e1d74a64e1931bc5019531cb010e43610018ca82d001504291b90e64e0a86320f17065a301274b84f01d7528d17351acf0ea634101b97064e1974e64e0a87145001b6ca8d,
0x1fda420e196f5a501750420e1b952e4e0a624e1010e6945012b4f68f1b56fcaf1b70a64e1db39f101fd6e40e1b50e84e19751a901692b86f01b94ead10e47810192fbc5012b0f48f12a77a5017309a6f1972e82e15065a3001f72c8d0019304901b74a8d1538faaf10a8f4700e431810001db7270c8712501db6e64e0192862d,
0x19371acf1f74420e0000000418951a6f1fd7420e0c75364f1b94a84e1b95064e1fd96e4e1d950e4e1950fccf10e456301fd4e64e1d75bf1012b4964f1b759e9016d4faaf194f7c501fda640e001b97250c70f22f000ea4091cec864e012c820d1fdb906e1f94420e1d97504e0008620a190f7a500ea79a500ca71250152f1870,
0x1db9730e1892ba6f0a642e0f1b2f1c501db0e64e1fdb820e1db7420e1758fcaf01d96c6d016ca84d1694f84f15279a5001d94ead001484291734986f1d74e40e10f89a4f1db4a64e001974e519751a7012e914100174a62d14e77850001db5050c94f64f086e522f01fd0ead1074562f1b4f9c9001db968d1b731c50001b50eb,
0xcb6f86f17315890000ca86612cb567010ee964f1fd9484e10a85430001b950b001d50e9001950850014ea4b0ec854301b317c50190f5a501970a64e150e640e0a8e522f0128420d1db70e4e10f97a8f00130ea81db7064e1b74fcaf1b4ca64e01fd96cd018ca42d1fdb730e12dafcaf10a858301d70ca4e1fd8420e152cfab0,
0x1fb9442e1930facf1b52a84e12a694501d970e4e0ea8563008264e0f0a684e2f1db7440e1fdb882e170f9a500c6a922f001db905001f4e8500c8620d195afcaf17295a501d94e42e1b8ca64e1b7d5f0f01b96a8d172e5a30001970c601752c6d1f50ca4e1d52a64e17255830001fd9681db95eef01b2c82d17295850170f5a50,
0x10f7586f0ca64e301db9744e0ea85830104356100014ea6b1f50a84e1b972cae1b50fccf1db7508e000ea62b1fdb480e01db2a6d12a654301b571ccf01db90ad0a871650001b6a880196c82d1fdb750e1f74e40e0172e82d1295186f1f90e64e1b7d9ecf1b975d0f0014e64b1db97f0f1d52a84e000a8647172f18501b72ca6e,
0x1b72ead196ca64e10f4964f1b6f5c500012a8691d7b5f0f1b750e4e10e79a50001b7507001db7071fdae40e1276b84f194fbc9012b0f86f1fb7484e10e75a5001fd970d10e4741001db2ecd1d4f9e900174e42d1b3d5f0f10b4f66f1fdb8c4e0cb0f26f1970facf197b5cef1db95f2f01fb926d0cb6f84f1b97502e1b75df10,
0x1752cad0012ca681953bd101d90e42e14e716501fb0e64e0019300901f970cd194ea64e0c94562f15299a701b97de9010a654301fdb704e0190642d001746490c842e0f1db7442e10a956500a871250175b1ccf001b97071b96420e00130a6a10e438101d9b5eef1fd4640e01b7282d000e82091d94420e10f75a4f1fdb900e,
0x1fd7484e1fd4e42e1b957c900014a6470014ea6717295a700a70522f1fd9480e10a95850174438101738faaf10e5581000150a8700150e4910e6541001752ecd1d50640e1b70a84e1290d66f00c6420d001b90e71fdb464e1db79f500150420d001db50801fd90cd1b97506e1731bc5001d6ca8d01950c8d172f1a501fdb500e,
0x1f7528d0826520f001b4e85001d97451b97df100ea9567008264a0f1265141000152ca71750a64e190e5a301b975d1001d70a8d1db7484e170f5a901b70e42e001b74c70130e62d1fb4e40e01974ead001b96691fd50e4e174718501b70e64e1b50e42e0012a6490012e62a1db79e900c77384f00190e8700130eac1d4f7e90,
0x1fdb484e001b74e514e718500864320f001db9681db7504e172f585015259a300172a86d0192c82d196f1a50000ea84910c6583001fd966d001f72c81b56fccf150e9c501b50fcaf17395b0f173dbf0f1b97042e1fd4e40e1b97484e001d90e90a6e522f14d0f6af1db57e900e8254100c77584f01fb90cd0e50340f0ea95650,
0x12ca8a12e714501b7d9f4f1b4ea84e08435810018ca80d1d3b5f0f001d0e471968420e1b6ca64e001db46710f95a8f10e97850012ca80d1db0fecf0a98fa4f10e4541010d4f8af001975071daf5e9001dac86d190e9a500194ca8d14437810173b9d0f00150a8901b96ead1b731cf00cb6fa6f1b97304e1970e40e01974a8d,
0x1b50ead1730f8af001b95061b95040e10f95a4f1f74640e1fdb8e4e10e87450018ca84d194ca64e00174a871b4f7c9001fdb0ad0172c82d001db90714e658301fdb084e01d950ad01fb96cd1fdb708e1fd9442e10e85430001aeca71692fa6f01db728d1daf9e900c90f46f10a69450172d5ab001db92cd00174eaa19315a90,
0x150e583001fd728d0e863410172f5a701fd7464e14ca5830174ea64e0130620d1db9740e1758facf001b96e91d90420e172e58301db7042e10e77c5015271850001b0e6710d4f6af0cb7586f000ea86912a514301d90640e000a842700174e491db9084e1890da6f1fb9464e0014a84b10cb78500130ea8d000ea84b1b0e9c50,
0x1d08420e01b70a8d18ea864e00150e8701f94ead1b975cef0ea7585001d92a8d1b94420e0cb0f66f1950e42e001db94700190c4b10e77a501fdb0e4e17291a501b751cf0192cfab0001fdb8801b8ca8d150e9a501fdb040e000000001950a86e1b34fcaf1db9664e12d51aaf001930c514d6f8af012e420d1b0f5c501fb8e40e,
0x1fd74e4e000a842b01b2a42d10cb5a500192c80d1750ca4e00194409001b9047170f5c50172cfab001f752ad0a862e101b972e4e001752c61fdb742e10a8785001750c8d1fd0e64e1950e84e01b8c86d1974a42e0172642d1db9748e1fd94e4e16a91a50194f7a90174f185001db6c8d1952a84e12c758500c6e924f000e8426,
0x190a864e1b7d9eef00ca820d01db90cd1db8420e01d9728d12b49a4f1fd6e42e0010e4291fdb620e174e820e19175aef082e520f12b7584f1294b86f0130ec6d1b975c901db75f2f192f1a501fd7442e001fb08701fb972d1db9640e16d0b88f01b30ecd1b93040e10a75850170e640e00150e8901d90a8d01fdb70d0188620d,
0x1db94e4e1b975f0f01b9752d0015302901b9726d1f97442e0130e86d0014ea891f90e42e0130ca8d10d4986f001b90ca1f97464e1da8420e01db752d0017528a0c96b84f16cb58501fd8e40e1746583010e558301d50ca4e152cf8b01d70e42e1db59e90175b9d0f1890fa6f16a91850001b968a0c90f26f01b2ca8d0c70542f,
0xe842b0010ec461fb7464e173afcaf193d5f0f1f90e40e193b1caf1d90e84e1fb94e4e001b97051d97464e01fdb90d1b50a84e00170ca71db97f100016e647001975051d975f0f12a854301b175cef1f97484e000a620a1fdb940e012a642d01752a4d12e756500c90722f1b949c50194f7e900e62541010cb56501d74420e,
0x1fdb740e18d0ba8f1fdb504e19751ad01db50e4e1daea82e1750e40e01f972ad1530f88f1fdb020e001db0c8001b95081db9708e01db726d062e520f0a428e101db9464e12f95a6f0130a82d01b72a8d152f9a501db9746e0c90542f14d8faaf1fdb440e0174642d1b315c701f90ca4e00ca860d150f9c5017519a5012a55a30,
0x1fdb884e14e65a301b751c901f8ea64e01fb966d1b50e20e001d748710b6986f1f70e40e01d90ead19731a50001db7470172e42d1b3d9f0f1b97508e12e75a50172f1a9000ca862d12b6fa8f1fb8640e016ca80d01b92c8d0cb0f46f001b70c816d8faaf000e642a1953bcf001db972d0012e82a14ea864e0012e86a001730cc,
0x1730f8cf1b94e64e1db90e4e1db75e90000000030ca77a50086e520f01b950cd0012a86b001db70512b0f66f14a5163019531af00192a62d001950e701970ead01f92c8d193afcaf12951a6f10e258101f90640e1750e86e01db72cd17275850019750ad1295166f170ca64e001b974610e5783001fdb88d0ca756501fb9484e,
0x1d97442e197dbecf1972fab0174f9e90152c864e1fdb842e0a864e2f1b97df501fdae42e0012a64b0ea978700e8658301b0f7c500014eca7170e9850000ea42b19735b1010f69a4f01b50a6d1b97500e14e8620e12975a6f0a4316101f74e42e150f5c900126420d1d375f0f10d6faaf1db51ef0001b928a150fbc5000194e47,
0x1b95071b30fcaf1b9d5eef0a6314100ca79a5012b4f66f019752ad001752aa1d50a84e170e9a50001b0e471fb4e64e150f78501d4ca64e10e4581001db4ead193b1ccf17391acf1973bcf0001b70ca001fd9671d95242e01d952cd174fbc9018cb5a7001fb70ad193b5d0f1530faaf01d92a6d01b96a6d1692ba6f1d97304e,
0x18a84b1296f86f1db0640e1b50ca4e197b5d0f1d74a84e012ca20d00130eca01750a8d01fd94cd16d0ba8f17471a50001fdb47001b8e4701b752cd1b50e40e170fbc901fdb664e001b72c816d0ba6f1297186f174f9c9001970c8d1db6420e12b09a4f150658301db91ef01fdb840e01daa86d08642e0f152f18501db9020e,
0x1a84291b395d0f1d75020e150e96501fb50e4e01b952cd001484091b9d7f0f10d6f8af1d975f10001953071d74e42e001fdb681b0a864e0cb4f86f1fdb968e0a6e542f16d51aaf1db0e40e001db9671d9b5ecf1b952cae01d970ad00152e4901fdb52d01fd70cd1734f8cf00150eca1b52ca4e1d95bf1001b9686d1d50e42e,
0x192d5ab0001746471975bd1001b750cd1892fa6f012c862d0018e64b16951a6f0e431610192cba8f1b73042e172cf8b012b8fa6f10e454300197262d172d58b01974fad00ea854301290d86f01db94cd10a99a50001b974501b8c82d0e8654300a6e924f00170e491db75eef086312100a862e0f0a70924f0a86522f01b6842d,
0x1db9650c70522f001db3071d4ea64e1fdb904e1b317c70001b4e4712b4f88f1730facf0172a82d0196c86d1970a84e00150e471d7b9f0f1b0f9c501930faaf12d6f8af1b75de901fb4640e1db59f101695186f1b97306e1952e42e16d0faaf1db5064e0e6250100128620d001b50e9197b1ccf01db0a6d1b950e4e14657810,
0x10e7785001b74ead1b97440e17349a6f000a84261fdb4e4e194fbe9001b72c8d196fbc500c8e522f001750eb01b90c8d1db9484e0130a62d001944291db7500e0a74964f01db2c6d1934fcaf1fb0e84e1d8fbe90175b9f0f170fbc501fdb042e18d71aaf00174e4718ec864e17251a301f97440e1b951cf0001fd9471b58fcaf,
0x150e9e501b72e40e1fdb640e012c842d01db4a8d1db15e9001b92a8d1fdb420e001b70e90010e4091fdb482e1b391ccf01aca86d1d974e4e01d950cd01f6ca8d1d97440e0174a82d1b957d1000190a4b10e95a501b94e40e1d6ca64e01d8ca8d1d9b5f0f150ca64e12d516af001884291d96e42e016c620d0e65141001db686d,
0x188642d1970e84e001b70eb001d72c801974ecd174fde901db9750e1d94e64e10c85630000ca8481b74e40e01b7262d10cb9a500ea658301b371ccf0130ea6d000ea6490006420a1734faaf1fb0420e10f89a6f0c90742f1db9684e128cb66f1b95264e1872ba4f012ca82d1b30fccf12a79a50152a985001fdb4cd10ee944f,
0x172f5a500010e84812d91aaf001530a501db70cd106558101d50e64e1b4f1c5000150629150e7a501b90e84e15265a300e86542f1db0feaf152f9a700014e6471973064e1b6f5e9001db950d1d750e4e1d97be9012a99a50001d90c814e79a501db9420e001b970812d8faaf1d95284e00000001173b5d0f1950faaf0012ca88,
0x196f5e901fb0e42e16a51a300197282d0175286d0019746912c8f4701b90fcaf0c8e542f1fdb948e0018ca8808625810194fde900c92f66f1d50420e1b97504e001970c812e9145010a65a301934faaf1fd7440e17269a500c95366f1974fab016d4f8af12b0f46f1974a64e12d8fcaf1b731c700a90522f1db7304e1fdae64e,
0xa90f46f1db7306e18d0ba6f1b9d5f2f1d97bf1012b4f86f1734f88f1970e64e1936facf1fdb442e1276ba4f1d0fde901b371caf001d950800130e6801fb70cd01b90ecd001b96891974420e01b72c6d1b8e620e001b728a01752c8d1b72e64e019750cd1b935d101b975d2f150c864e01db0c8d00ca842d1fd70e4e0c74f64f,
0x1b795f0f175dbf0f1d50e84e193dbf0f012ca62d1fd6420e1db4ca4e1d94e40e0c8756501b97464e10b4f68f1db75f10152e985012a71450018c620d0ea85a300cb0f86f1db9306e18d51aaf01d750cd10d4faaf1fd0640e0012a4290e62561001d972cd150fbe9012d4f8af17391ccf0000001110a7785012b8fa8f00170e69,
0x1b6f1c50001db4470c87145019351caf000e8429150fbc900ca758501fd9440e0197486d10cb585001fdb2cd01b7506d1fdb746e0c94f84f1d795f0f10e9585010c65a300130642d1ad0fcaf1972fad0084e9e2f1b50640e10e556301db9304e18d4ba8f01970ecd1d88420e01db6a6d14ea820e1b93042e001950e900a6420d,
0x12b0fa6f17271a5001750ead17319a901db9040e0174a86d1936faaf16d0f8af00190e6910d8faaf1d50a64e0ea75a501db95ecf1d50e40e1b70e86e1b0e640e12a778501fd9464e12b0944f1fb8e64e00170ec80014ea87172f187001972c6d1fdb950e10cb7a5016b49a4f1d8ea64e16953a6f0a70542f001b97291fb0ca4e,
0x1950ead0166420d1294f66f190e620e0018eca7152f18901731bc701b94640e01fb72cd150e985016e718501290f86f001db96a1956facf01d90c8d19735d1010f4984f1b90e40e0017064b1db5040e0843121016b4f84f0130a80d001db0e9150cfab016d518af000a864510e65a30150f56901db4e40e190e420e1b4e620e,
0x1744291b34fccf0175262d1d90a64e001db948001fdb870196a86d1fd0420e10e6543001930ecd01d9752d0174ca8d001db9081750faaf1b52e64e17391aaf001970e916ea864e1952e64e170f9a901b952e8e1b4ea64e001f50e710caf4701972ca6e196ea86e01db2c8d1db8e64e01972c8d016ca42d19753acf10a65630,
0x18ca62d1fd8640e1971bc901db0420e148436101b90e42e1fdb880e16ec864e1db35f100014a64b001b530701d752cd00150eaa1f94e42e01972ecd1f0e420e197dbf0f10e434101b38fccf14d0faaf001fd747194cfab001f752cd150f9a901b52ca6e1b351ccf01fdb68d1b8f5e9001db50ad1b74a64e1974e40e1db9700e,
0x172e78501fdb460e196f5c901d0e640e1fdb700e0c96fa4f00196a881fdb6e4e1b70fcaf0a43121001b752ad1730986f001b93051db7502e01db50cd1294b66f1738facf0010ea6b1b2f9c5001530ecd1fdb960e1b974e4e1d70a84e1948420e1db57f10104358101db97e9010e756501950a64e1b6f5c9010ee9a4f12a65830,
0xca86a1530f8af174f9a901db6e42e01b96c6d170e420e0014ea69001952a712b6984f1d70e40e01b8c60d1b952e6e1db9440e1b795d2f01b50c8d01b50a8d0130ea2d174ca64e1fdb944e1b74e42e086256101b795d0f1b70ca4e1d90e64e012ca40d14caf87015065630001d74c71fb4420e001b74e71fb7442e0019752c,
0x8420a1db8640e12e5143000150e691062581010ee984f1b319c5000170e470ca71650001b94e710e85410172e9a500e43141017319a700cb8fa6f12cb56501b0e420e172718501fdb902e174e9c5014d0f8af0186420d0015308901db0ecd01fdb50d17395d0f0a72562f0ea97a7012b6f88f1aea864e1296fa6f1972e64e,
0x1972a8d10e55a3012f7584f1fd0e84e170f5850001974e910e7bc5010f7584f1263141001fdac6d0192ca8d0c94fa4f1f4ea84e1fb4e42e12f75a6f00190e471b7d9f0f0c773a4f0cb4f64f01fb2c8d12a5583012a958500010e64b1b95df10173158501fdb974e174f9c500e65161010e99a5019351ccf1b397d0f1d97bf50,
0x16b4984f106254101db0e84e018c862d0c90522f1b70fccf001b750601db926d001b970610e858101294fa6f1973042e0172a42d1b9d5ecf1b74a84e00ca420d16e758501d4ea84e10a87450001db5071d94ca4e01d970cd1d8ca64e1950640e001b94471974facf1db7464e106556100a842e0f19351acf00130ec6190e9c50,
0x1952a64e]
private def learned0 : Array (Nat × Nat) := #[
(0x3c6aaf6b59,0x28e013b0),
(0x2270f14,0x352013b0),
(0x3c61a72ad5,0x362013b0),
(0x9e64b0,0x412013b0),
(0x22bcf16,0x474013b0),
(0x162caf7,0x490013b0),
(0x3c59a6ead5,0x49e013b0),
(0x9e64b2,0x4e4013b0),
(0x3c69a76ad5,0x58a013b0),
(0x4b0,0x11ca02f20),
(0x4b2,0x11d202f20),
(0x16722baf17,0x60e02f20),
(0x55ee2b2f17,0x61002f20),
(0x157a33ef1b,0x63802f20),
(0xe1e32051,0x65c02f20),
(0x456de2e051,0x66e02f20),
(0x1e9e36051,0x6a202f20),
(0x15f233af1b,0x6c802f20),
(0xa004d,0x6d608eb0),
(0x961e32251,0x6ea02f20),
(0x567e2b6f17,0x6ee02f20),
(0x23c0f1e,0x70c013b0),
(0x2670934f1d,0x72002f20),
(0x15b048c,0x72e037e0),
(0x1e28b15,0x758013b0),
(0x5efe2faf19,0x75c02f20),
(0x157233af1b,0x76602f20),
(0x9ee4b6,0x76c08eb0),
(0x23e0920f19,0x77802f20),
(0xd5e68e,0x77c037e0),
(0x15722faf19,0x78202f20),
(0x16722faf19,0x7ac02f20)]
private def learned1 : Array (Nat × Nat) := #[
(0x5e7e2f6f19,0x7b802f20),
(0x1d9e2e051,0x81e02f20),
(0x55f62b2f17,0x83402f20),
(0x256092cf19,0x83c02f20),
(0x55f0ab0f1d,0x84402f20),
(0xe9e36051,0x85002f20),
(0x467de36251,0x87a02f20),
(0x1afcad8,0x888037e0),
(0x1e2e4f6,0x8a602f20),
(0x569e36051,0x8aa02f20),
(0x1628af5,0x8c4013b0),
(0x4575e2e251,0x8d002f20),
(0x57862bef17,0x8d602f20),
(0x45f5e32251,0x8e202f20),
(0x3c61ab2ad7,0x90e013b0),
(0x3c7ab7eb5d,0x91e013b0),
(0x127a2bef17,0x92002f20),
(0x45ede32051,0x94402f20),
(0x1ab4ad6,0x954037e0),
(0x127233af1b,0x95602f20),
(0x159e2e051,0x96002f20),
(0x15a808c,0x966037e0),
(0x1e3e51e,0x97202f20),
(0x15b408c,0x976037e0),
(0x15a88b5,0x980037e0),
(0x15b448c,0x9b0037e0),
(0x5670ab4f1d,0x9b802f20),
(0x3c6a6f6b39,0x9be013b0),
(0x22b8f16,0x9c0013b0),
(0x127a37ef1d,0x9c202f20),
(0x92048d,0x9c408eb0),
(0x1e288b0,0x9c6013b0)]
private def learned2 : Array (Nat × Nat) := #[
(0x157a37ef1d,0xa0402f20),
(0x12722baf17,0xa1802f20),
(0x1b38ada,0xa1a037e0),
(0x6f8637ef1d,0xa2402f20),
(0x456de2e251,0xa2c02f20),
(0x157a2fef19,0xa7002f20),
(0x2278f14,0xa90050a0),
(0x1e286d0,0xaa2050a0),
(0x4a4251,0xab002f20),
(0x51802a,0xabc037e0),
(0x1a78ad4,0xac4037e0),
(0x45fde32251,0xad202f20),
(0xd69e36251,0xad802f20),
(0x1a28ad2,0xaee037e0),
(0x4685e36251,0xaf002f20),
(0x4685e36051,0xb3602f20),
(0x4d2,0x167c0a1402f20),
(0x167a2bef17,0xb4602f20),
(0xd1806a,0xb48037e0),
(0x24049a027,0xb6208eb0),
(0x4565e2e051,0xb7402f20),
(0x56fe2baf17,0xb7802f20),
(0x15b008c,0xb98037e0),
(0xd1826a,0xb9e037e0),
(0x233cf1a,0xbae013b0),
(0x4605e32051,0xbb002f20),
(0xde9e36251,0xbc802f20),
(0x22f4f18,0xbe2013b0),
(0x66fe33af1b,0xbfc02f20),
(0x3c6a6f6d39,0xc00050a0),
(0x16fa2bef17,0xc0402f20),
(0x8e8026,0xc0e05fc0)]
private def learned3 : Array (Nat × Nat) := #[
(0x25f0930f1d,0xc1e02f20),
(0x126a2f6f19,0xc2402f20),
(0x15fa37ef1d,0xc2802f20),
(0x11c116228d,0xc3405fc0),
(0x3c726bab37,0xc4a013b0),
(0x169e36051,0xc6402f20),
(0x15ea2b6f17,0xc6802f20),
(0x1e3a51c,0xc6c02f20),
(0x12722faf19,0xc6e02f20),
(0x3c7a77eb3d,0xc7e013b0),
(0x4575e2e051,0xca202f20),
(0x1e28cf5,0xcb2050a0),
(0x457de2e251,0xcc202f20),
(0x1e2ccf7,0xcca050a0),
(0x46fde3a051,0xcdc02f20),
(0x57062baf17,0xcf802f20),
(0x12622b2f17,0xcfa02f20),
(0x11d116a28d,0xd0405fc0),
(0x1e324f8,0xd0e02f20),
(0x959e2e251,0xd2602f20),
(0x2b7273a93b,0xd2e037e0),
(0x56762b6f17,0xd4402f20),
(0x3c71afaad9,0xd52013b0),
(0x3c7273ab3b,0xd62013b0),
(0x167a37ef1d,0xd6402f20),
(0x1e2e516,0xd6802f20),
(0x3c726fad39,0xd70050a0),
(0x16fa2fef19,0xd9402f20),
(0x1b3cada,0xdd2037e0),
(0xa364ba,0xdda08ec0),
(0x1b00ad8,0xde2037e0),
(0x15b868c,0xde8037e0)]
private def learned4 : Array (Nat × Nat) := #[
(0xa4051,0xdee02f20),
(0x12822c2f17,0xe0002f20),
(0x23d8920f17,0xe0202f20),
(0x3c7a77ed3d,0xe0a050a0),
(0x15a828c,0xe0c037e0),
(0x52026,0xe1e05fc0),
(0x1e286b0,0xe22013b0),
(0x95e48c,0xe2e037e0),
(0xd3446a,0xe4005fc0),
(0x15a88d5,0xe42037e0),
(0x3c72b3ab5b,0xe44013b0),
(0x1138,0x11c607240),
(0x113e,0x7680a1407240),
(0xb15,0x11f407240),
(0x8b0,0x124207240),
(0x8d0,0x4f40a1407240),
(0xad0,0x9380a1407240),
(0x113c,0x125007240),
(0x6d0,0x125207240),
(0xcf5,0x129a07240),
(0x6b0,0x12d007240),
(0xaf5,0x1218096f0),
(0x55fe2b2f17,0xe5a02f20),
(0x4dece2a473,0xe60096d0),
(0x3c837c2bbf,0xe66013b0),
(0x11d91ee291,0xe6805fc0),
(0x11f22baf17,0xe6e02f20),
(0x11e4490,0xe7e02f20),
(0x5efe6fa515,0xe84096d0),
(0x15b48db,0xeac037e0),
(0x3c7b37eb9d,0xeb2013b0),
(0x4705e3a251,0xebe02f20)]
private def learned5 : Array (Nat × Nat) := #[
(0x5f862fef19,0xec402f20),
(0x91824a,0xec6037e0),
(0x2338f1a,0xee0050a0),
(0xe2a6f2,0xee407240),
(0x5efe6fa715,0xefe096d0),
(0xf36,0x114412ea07840),
(0x9715fa28d,0xf2209700),
(0x126a6b64f5,0xf2809870),
(0x8d8026,0xf4205fc0),
(0x2bdc51a02b,0xf4809700),
(0x22f4f18,0xf4e050a0),
(0xd61e32251,0xf5402f20),
(0x3c79b7eadd,0xf5c013b0),
(0xe28472,0xf5e05fc0),
(0x3e7d5f646d,0xf8a09760),
(0x15ee8f6,0xf9609700),
(0x1e30d19,0xf98050a0),
(0x457de2e051,0xfa602f20),
(0x15715fa46d,0xfaa09760),
(0x3c69af6ad9,0xfb2013b0),
(0x26726fa915,0xfba096d0),
(0x22b0f16,0xfbc013b0),
(0x3c6c4a2027,0xfc402f20),
(0x116408c,0xfd4096f0),
(0x4675e36051,0xfde02f20),
(0x256892cf1b,0xfe002f20),
(0x457af3f37b,0xfe2096d0),
(0x126a2b6f17,0xfee02f20),
(0x1efa6fe715,0xff4096d0),
(0x246a6b68f5,0xff609870),
(0x19f6afa,0xff809720),
(0x8f0026,0xffe05fc0)]
private def learned6 : Array (Nat × Nat) := #[
(0x22b4f16,0x1000013b0),
(0x3ded5f268d,0x100e09700),
(0x3d755ee46d,0x101609760),
(0x56766b68f5,0x101809870),
(0x4d6cdea471,0x101c09870),
(0x2be4d1a46b,0x101e09700),
(0x4d74dea471,0x102409870),
(0x3c72afab59,0x1026013b0),
(0x1ab0ad6,0x102a037e0),
(0x2f3d57a,0x102c07840),
(0x113a,0x205c0e48050a0),
(0xe6c274,0x103c07840),
(0x2b00d36,0x105407840),
(0x3c71abaad7,0x105a013b0),
(0xd9e2e051,0x105e02f20),
(0x3c844a2027,0x106202f20),
(0x26f4f38,0x106409750),
(0x1e2caf7,0x1068013b0),
(0x2afcd36,0x106a07840),
(0x45837c33bf,0x107009730),
(0x33e4d1e46b,0x107209710),
(0x4675e36251,0x107602f20),
(0x23f0920f1d,0x108402f20),
(0x1136,0x21340e48050a0),
(0xde66b2,0x109e09760),
(0x273b19c,0x10a809730),
(0x2af8b36,0x10ac07840),
(0x3c7af7eb7d,0x10b0013b0),
(0x26f535b,0x10c207840),
(0x2b0,0x21c00e48013b0),
(0x56766b66f5,0x10ea09870),
(0x45fde32051,0x10ee02f20)]
private def learned7 : Array (Nat × Nat) := #[
(0x15ee6b6,0x10f409760),
(0x3c644a2027,0x10f602f20),
(0x3c6a6b6b37,0x10fe013b0),
(0xd1e68c,0x1100037e0),
(0x2bf4d1a46b,0x110609700),
(0x1df15fa68d,0x110a09700),
(0x567a2b537f,0x110e096d0),
(0x237cf1c,0x1112050a0),
(0x122c915,0x111409b90),
(0x8f4026,0x111605fc0),
(0x3c69ab6ad7,0x1118013b0),
(0x3c744a2027,0x112002f20),
(0x1e726fa715,0x1126096d0),
(0x1e32518,0x113202f20),
(0x167a77e515,0x113409730),
(0x23e8920f1b,0x113602f20),
(0xc589ea251,0x113c09870),
(0x5e7a2f53bf,0x114409730),
(0x156a6f6515,0x1150096d0),
(0x8e4471,0x115402f20),
(0x1e3651a,0x116202f20),
(0x3d855ee48d,0x116809700),
(0x1a74ad4,0x116c037e0),
(0x55e8ab0f1b,0x117202f20),
(0x156a2f6f19,0x117802f20),
(0xd71e3a251,0x117e02f20),
(0x127a33ef1b,0x118202f20),
(0xd15,0x23080e4809750),
(0xad2,0x125e09dd0),
(0x94004c08d,0x118809700),
(0x3d7d5ee48d,0x119e09700),
(0x4deca2a253,0x11aa096d0)]
private def learned8 : Array (Nat × Nat) := #[
(0x3c7af7ed7d,0x11b6050a0),
(0x56766b7580,0x4e300a3c0506266b009800618135c0536024000df80bf807840),
(0x159d9adc6fc098d37,0x86800bf819ac024c09de0),
(0x1be0cf05675e3b59e,0x1ac018b8a0ac081049aa0220009d053c808f401760a5400738279f04f18265c4446295704e00195c01a000cc04bb017f00e4807840),
(0x159dbceb5eeb3f35b,0xe9007a00a880294218410d610c5c4ac6440823b50110013c8039c147a0088c52a009c002e3010f8080e297001bf025d80bf8072403c20261c1372050a0),
(0xbcecdedebb59f9aed681a6ead5,0x828096422b9986d8930601b702ca000b4538c218512b191470411628d101a5026904e202611005318948062e290d04919253011ec2828033200e8407f228e8230800df812de05fc0392025d8137e096d0),
(0xbcec6766f6f5dacfcd6a6bb5a0,0x23d8048e208d132e90a0c90d029c6047a013284656299a04a291eb4127e496601478070893ce008901540184013bc05fc04b9025c006fc096d0),
(0x37c179d9bdbd76b42ad4,0xe5033308ab8cc2644ca125e91eb4051e01a000e1125c012e4037e0),
(0xdf035ee2baf5d9aed6855aad37,0x1d2001ca480320d61a6904c2203171486820a00cc803a10474125d8137e05fc0),
(0x1be078eb4e15faad8,0x48d017611248855c69601151025b412e0037e0),
(0x6f82f3ad7b7aed685a70afd,0x3940e9021ac34d208c5c45c809eb02038a5d80bf8050a0),
(0x37c19be9bdb5eeb3f35d,0x7a0158c81d2239c14a8012340924494524b008be80544014a10c20a7b00ed409ea01fc8a7a413d0059501068901c4c2009e600f6003080e48097004b680df80f08050a0),
(0xdf0678337d79e,0x26500ab88f5a028f00e1123a003ee29370401019a053da09e501068901c4c2003a8007a8030803d8097204b800df80a14096d0),
(0x15a8f1d56ba4deb7f15d,0x6b806a603ce002348b94417511ce084cc12a008cd149b80a3c128a496604bb025c005e4037e0),
(0x2f3b17d56a3c75272b396bdab61a2f1bf,0x172037388d708b1226a602fb10984807427502435121a042ea28f401ce084cc12a0028f04a29259813bc097602fe00bc812e0037e0),
(0x26faad449cace6b7ed1727b8141e306f2,0xd4c017511ae08a140f38070e13738970ccb12228312fb10984851e097004bb027780bf8037e0),
(0xbcecdf62faad449cace5af75bf78bb45da3a050,0x17e000300b8603b503c60231c0302489d14f8800e84ea0453d043510da450d02139147a00a3c12d6094524b3024280bf8097004b88277805e4037e0),
(0x37c179dbdf2b515ae93959cb5ed5b15bf,0x104400184261017e00a0c8d1e05c303c601f8c839a49f200d5827c012140068048f027bc0a84028f04ae1070882f4094524b3015c40bf8097004ef00bc80f08037e0),
(0x179fabdbc762ba051,0x34f0265c52a0494c1),
(0xbcfd5ed5a8f1d56ba4dc0a0f16,0x35c03ce01a98011a45ca20ba88e704266069e04cb88a3c128a496604bb025c005e4037e0),
(0x37c179dbcfdefaaf6ad457e24e5672d7b,0xb900ea446b845891353017d884c2417510458a43413ea003a13a8121a890d028f404fa022200e0409f300c209508051e095c20e1105e8128a496604d501a404994457104bb017f012e002f204ef01e1012e4037e0),
(0x2f3b79f8bede815a8f1d56ba4e55b315d,0x6b8079c03530145c84c2403a121c885d450d4408b1486821a053ea08f404fa000f4451e094524b3015c412ec02f204b8027780f08037e0),
(0x6be9a3451af1d56cbc5eb7e6f3,0x3005f8068f02e180dc003024411044e8a5148bf809700),
(0xbcecdf62fb7a056a24e56735bf68b93dcde4050,0x21c821a88074486814f88a3d013bc02f20),
(0x6f82f3b79fbdf5e815a8afc,0x170c05062370013091f8c839a49f904fc02428064c0888148f027dc029829f602dc803ec135407ad23480932881a40542001e88a3c12cc095c20e1105e812e005fc017900df812e407840),
(0x37c179dbcfdefaf40ad4,0x27cc029849f834440822cc4c209aa001d085744872286a203c09844132e09cd12dc803ec0d3c22fc0141918b885d849c602dd9a7e8128a495c20a812598051e01c22069005e80a84003d11bf00bc813bc09bf02fe025c012ea07840),
(0x6f82f3b79f9bede815ab15c,0x18b80e3c138403e1026200c000de6202c0485018409110291e001e897f012da07840),
(0x137d56abd75eb0d39,0x31704d200f84060005fc0),
(0x941ebaaf7,0x2ea011f013b90c5c930609a4025e825c006fc05fc0),
(0x15ab15d78bc6fc8e66af,0x24ac07b440f904a281eac05c2208b00e0893b44810011f035289c9012e0037e0),
(0x12801426ba46d3792ce0d1c68d,0x4c8043c235c213608f4803da617514bb01e100e4809700),
(0x4575e2e9143572ce04d626c,0x49504c188d54022e057a105e09a0c029269670099089d812b6094c018b8a5c00e4805fc0)]
private def learned9 : Array (Nat × Nat) := #[
(0x8aebc5c0d6026,0xd54092a257a14b48190cd1a246110486825c00e4809bf0),
(0x6f82f3b79f9bede815aaf17,0x3dd825f44ae661b624c1806dc07bc0021122d182f054040a01024c0a4e412680a0002b191da80c3c23a12045886b08e20231714ff8263c05d8299c23558128c04a2033c00160a7f40cd006f3105c0a48c9298093724868256c0d4a290a001e8a7f006fc07840392025d80bf8096d0),
(0x48b11b496a492,0x2103e719a0cd39407840),
(0x5168df9ab84d6f1d02822d4926252,0x9d80292245a22bd0008411bc21b2324a8a60c422e009f039201e1012e009b90),
(0x1b3b79dbcfd5ee2ba51648b46fe6f668c,0x8de024a895e852d206433468920f4140a0a04024c0815c4c3c21ac2308823d005d8213304fa02524019e2317149c824d00284411f14b801c9012ec09bf0179004ec0bf8037e0),
(0x5e75afaf1c,0x14c02039256006fc050a0),
(0x37c19beacfb4da6f6d7b,0x200813da01ec0),
(0xf1d78b145a37e8d502809a9670b37,0xd70026403d203a39158c87382945235b806c89306227714bb01c9012e005fc0),
(0x37c0d9dbcede7ef7d7a0,0x3da049581978128a04f011ce007b404d80a09030f083e4055c4175117088bb0426609f402768a818005820f813b500a284d3c05d2022300d9811d029971501827f013f6003d10bd0281c01a40970039201e1005e405fc0),
(0x6f8337d79facfdef95ab37b,0xf681256065e01d8113c04738006500f6801ac44d80a09007c8187845c222ae20ba893b442982a06050401da80ba4036604740a65c526e098f0176084cc12a001d003558184006780203250380348141401ec00238261c0e48078404b800df805e4096d0),
(0xf1d8df91cd16a68d,0x1ed024ac0cbc0945007c813c0473802e110f6813b452e007240),
(0xf1d8dfc78404e8f3,0x4c180ad0492a0775046f0247c8fd229700),
(0x6cebc74dab5bf028145a37f1e135709ad16e027,0x3800f86608a23c9109d85306214912d0015e801f20a0d035f920f45292009f009981c9005e409b90),
(0x6cede75e3b57b36ad6fc0a05168dfc785f7e68c,0x2378092a257a14b48190cd1a24a0e03ed89d2443584317149c824d0023e26110099825c00e48097602fe00df8137e02f20),
(0x46a94504d4026,0x3d201a19259c45f845fc0),
(0xf1d46ac6fc4d4028,0x4a280e701256256301b288f4892e007240),
(0xf1d8df91cc5226f3,0xf681256065e04a2813c0473809700),
(0x6f81b3b79dbcfdef95aaf16,0x3d400e3c826c431712b191e00c8104a1201c588d70942200f903a488b84455c41751074893b4541e0133007c087dc42b4069e022300d9813e801d003b500f240484420d14740a65c523c2a070069028280bf8072404bb025c005e407840),
(0xd7d9bebc766f48d534746fe2b868d,0x656006c105988da622e501ae12300542200f420f6985d441d2218514a8004cc07382710118b8a3fc52de09760392025c00bf802f20),
(0x45f6f4255fadf809e2bc257,0x98c00ea124000668600c2),
(0x1b3b17dbd0cde8d5d1bf0280940abe6d5adfbd6116606b135ac5d66e8f2,0x1ea80d688f24222213bf10fcc8d12643421dd0a85404ec263830a48990c0626498312d0015e801f207240),
(0x6f81b3ad7d9bec5f5e3b7a19bd3c5d1aa68e8df9b562ff57b,0xae6065004a5124f405bc4315316a080dcc32e42b434688260c12d22495046f0151040360a16003581e3812720934015110508805a2a14041b124dc424a21d0048500c5c51fe2950048f924888c22013304bb025c006fc096f04dc826fc05e405fc0),
(0xa117f78c927404e48c,0x194012fa257330db1260c036e037e0),
(0x22fa6ae02845fd62f17aadfa2cc4d6027,0x9d80292243412bd00c68038e244f224a8a8600018290024a5124f40e4809700),
(0xdf03676fc0d7d9bec5f5e3b7a156acde9e2f15a8ac2354d1d1bf,0x46f012544af4296903219a34494320939049a000b45428066813f418e84c19c276802f400908142e066713e4817044a6e41ac230880bb042660950018b8a3fc52e0072404b7827780f0809dd04bb026fc05e405fc0),
(0x17e08be9a39e32026,0xaf4064330e38a4d00cce249510ba921a892d203d214689259c4c22090f0392025c013bc09bf0),
(0x22faad578b9aba2f4d3d013c5fcd195bf,0x506050caa4dc439a093d00168a4e412de02f20),
(0x1be08bede855aaf178ac1aba2f4d3d01392362fe68c,0x17a003b041d02444028700634044f201688c5c52de05fc0),
(0x1be08bede855aaf178ac1a3963b17a69e809c91b17f,0x1b4c0318235c211c88f480ce64175150e80614462e28ff148780734127a096f04bb025c005e405fc0),
(0x1be0bf04df62fb7a156abc5e2b068e58ec5e9a7a48d,0xb4138c244f129b8164c4b824667050f006145436093d04b78277813ba05fc0),
(0x6f81b3b7e06becdf62faf1dbd0ab566f4f178ad45611aa68e,0x6e01d52180011c80c5245c124be8a5908cce057330db12861130601b7050f8286c039a094a249e81ed8106046be226a02868062e28ff112f8a5d813ba037e0179025cc0bf807840),
(0xdf055fef4275d357ab6c092477,0xe8013b8444e60972)]
private def learned10 : Array (Nat × Nat) := #[
(0x1be06ced5fe6fb17dbd0bce5e2f1583799a4491af19,0xe8017a0926e478e14671a88407b405ae149580cb4862e44fd007c825140e20022323e9091a412de037e02fe01c9012e009760),
(0x6f81b3b57f6becdf62faf1dbd0bce5e2f15a8ac1bccd2248d,0x5108233807b4066f02d70a4ac065a42fa218b913f401f2094503880088c926e22e111ce00740106000ce249e8a88812de037e02fe01c9012e009760),
(0x37c0d9dbf035f66fb17d78ede855ab37a78bc56a2b08d5,0x5ae03e304c18288c09da256304e28288004be29b202fe025c00e4807840),
(0x6f8337d79fbf055f6f7cad5,0x47a00e713c600e78093e06d3015e003e8009263581358001700be0279d30d58054485d841ac318b8a43c007443e1029b8239090082a2404820a3d854260a0b023e8897c42f40542050380348141401ec0023825d813bc096f04d6017f005e407840),
(0x6f8091af17136957404eaf7,0x2220001860b8211e812f4d2ec09700),
(0x6f8273b7a169dbc5e2b0d16,0xe8024dc8ed048c31),
(0x6f8133b37d8bede855a8f1768bace4d5c256,0x4e700bf90adc9060054121320992886b822dd23f1806045110265d343511a6c40f0270e10ba89844047a69550147825ac128a49660485010fc4f3809de04bb025c0137e037e0),
(0x8d27b895eb7ef5d,0x4ef80030050a06ba1),
(0x56a3c5da2f15d,0xf00611032e82434137e09de0),
(0x1be08bebc76f435bf01392be2bc257,0x3560922129e9a855001849de0),
(0x37c099d9bec5f6f42ad478bb45d672256,0x6041012070e151409a3cd28a496604440a8a813bc09700),
(0x37c099d9bec5f5e3b7a156a3c5da2eb39,0x611003c02734545642fc01689170c13c0470e0514828b00340028f048b8242811102a2a04df817f012e0037e0),
(0x1be0cdf55f66fb17d78ede855a8f17,0x46001840945a0a2a05138241043d802f002f18246813b0296d0),
(0xbcede7d5a937b,0xab80994262e03d680a3c02a041c224b8025c812ea037e0),
(0x1be0bcfc5f5e3b7a134691c5e2cafd,0x11a046910ba024f40d3c4830217610a0c855c69c604cb89e100bf809700),
(0x1be0bcfc5f6f4268d238bc584db1be,0x3530023486b82175123488734121e0174049e81a789060499714bb025c005e407840),
(0x37c179d4cede7e2faf1dbd0ab51e2c6ae,0xf34001914d501584cd20236600e8005d0811a683d13531150484c8286814ef885d446b828f401ce084cc12a00a3103ce010fc5292091704cb893289460094524b300a3c0f08097004bb00bc812e4037e0),
(0xdf066f9afb7a156a3c58d5f1bf,0x12ac010421a09187c011a414c20ba012dc8b7a417f22c48a6a850d0274722e5185d451e8039c10998254005e00a0700f600a3c04d8291a04a29259806fc078404ef017f012e002f20),
(0x37c19bebcfdf82afb7be,0x1d1c08d22589249e804f8106041ab0519828c8145c094521360a59812340a2505050281c0a84017a00690011c03d805e302fe0277812e007840),
(0x1be0cdf5e7d5a8f168dfc5f5e317a1,0xc840a2e6a335519007b00bc6039c14a29259807be29d8117800df80a1409700),
(0xdf066faf3f57dbdfd6fd5a8f16,0x13de09aa02b881a4041f6003d151a81328855c48fb01760838c4712291e147308a3c145e01ec01ef8a76045e0078404b9025c00a14037e0),
(0x5efd5a8f1d59cb45d27317d,0xf38035c237389a980b12226122fb105d44738213304a80105c51f6028f04a29259812ec09de02fe025c005e4037e0),
(0x2f817bf56a3d61efb17c,0x582003c090bc4c22068f043e813bc12a80771003e0853852cc09de04df825c0027607840),
(0x6f8337d79fbe05efeb7ead4,0x28b805da20fb251b8a8e00ef02263223d9a318518603e611878a4dc52140a36046008f7c528a4a2f04ec0a5981234028f00f600bc0029c297204b80142806fc07840),
(0x5024fbc7c49915fbd09275eb048c,0x5680e38499714a781eec8eea697d115a195ccd1a201b624c1825a4436e037e0),
(0x1f7eafd,0x18b8047c435802ae04b8025d806fc05fc0),
(0x3676f3b79fabedefeb7ead578ec6fc8e737b,0x1412026c10ba8a830540c076a01fb8126c11d02997149b818784c20020324a8004cc147602ec13c2025c012da02f20),
(0x1b3b79dadfab55e3b1bf8af91cd1aa68d,0xe2c071e274913d4089088f0068e8149b81e384fac4136242010c5c4ac6440823698a84806b840f9050880b8442ea20e912768a54002660a3b017609e100bf8072404b7825d812e002f20),
(0x6cede76afb7bfadfab55e3b1bfbd09b54d18f16,0x15a050790908893608e814cb8a54005d827840),
(0xd9dbcede7ef817bfadfab55e3b17d,0xc54056868d102a20a60c12d22a16016a098e00e7a26bd216f09e3805a226d6249b8a8f8062e2939049a00508823e202d151e820100f92002c251e0263c130c0087030881fe05244491f20998254011c8293d120b8a3ec029c29b904bb017f006fc096f04b6826fc05e407840),
(0x78e925e37e8f3,0xcb8234413060969124a82378003606110099825c0137e02f20),
(0x55f6f7eb1947b9a4491a68c,0x85c042f1344824e4005a296f0)]
private def learned11 : Array (Nat × Nat) := #[
(0x2afb7bf78eac655ee47124bc579a751bf,0x59c02f810cd0cac6668f017e006148b5c05c3017c92904130625a002bd003e41480039c1491104cc132208c610f78a6b00e48097002fe025bc05e409bf0),
(0x55f6f7ef1958ca3dcd188f2,0x131a05a011cd0a60c09fc0a4112bd003e4126807240),
(0x157dbdfbc6563246d24bb4751e648c,0x65c1086039e043e823f885780605101588a6481f463d8133d0a60c036e095404bb025bc13bc037e0),
(0x37c0d9dbcece76f3f7c0bdfd6fd5aaf1d,0x105804fc04ec06d3111e890bc07b0042e05220290c1272002d12e188614402225f003ce986ac148406a02168911cc471e46bd301b81c40462e23bd14630a708132201ef118000c3c5214091e03fc0038c0c4e02e0203e0a8fc029c296f04bb025c00bf809ac04df825b4027607840),
(0x99d6bd2b6a77e51428b04591ab1e17ac2cf1e7046a,0x16200f266857318b88e9c043248ae239892250cba8039d140c9237007dc039f034e09d4cd2d422fc00c290530497e49452196805840f0805fc04dc825c006fc09870),
(0x79d56d2b6462cf5859e236566e4f6,0x272c0e0e402a027610040074e038824571246c12fe09700),
(0x179dabeab55e38f59,0x11d0024201c080a1884f027840),
(0x133b59fabedefd5aaf1c3468a35eb157a,0x2114127a05660067090bc52d428f613478170c11d0446d01210251492e007840),
(0x133b7c0bdfab55e3868d1469235e2eaf7,0x47201fe0108a608722b300b44885e296a14f011a3c0b86014e14a2925b412e007840),
(0x2f3a99dbe05efd5aaf1c3468a3491af17,0x3da08c0039d08150810e07f811801a9280c2046a524a292920029c2724009d825b40f0809700),
(0xf3ad7a56d4efdeb011618b47851aa6f2,0x27601c1c038829cb144a0a91c129602dc20ba803a411ba0136035b089b04ac641ed30a60850812fe02f204b801e100e48037e0),
(0x1be0cdf5e7efc17c0,0x9d8070700e20a72c512821750523809b051ba0136035b090b4c6864a4602528a52c0a5e4a4c03fc0827c0ed4030030ad0214c0da2049b04740a6cc132e2a4b052482920128a425823db0a5fc1236032d00a1004408298212730679101c948a0a3901818a8d0029c20470064007b005e005e3023e8897c52e0078404dc80df80276050a0),
(0x1e76f837bfabe91c677e6f359b91ec49b159,0xe0e094b0276114bc90a604010),
(0x1e76f3b7c1bdfd5f5e3868d238cefcde717d45a01ad5ec026,0x707028410a0886e848c011cd08f344c2049b0239d1a2744d4a49970527007105396226c1074825b412e007840),
(0x79dbcedf06f7f57d78e1a3491a8da238bd6277f57b379c5f516868e,0x22500710060d00080a65c4054227f3527805d40b8668dd009b01ad8430a240724b800bc80bf8050a0),
(0x5e7533b7c1bdfd5f5e38ada7ac4efd1aa6f345a1a3c04f159,0x1ce820648dae28dc00fd091e8912846e21398898ec11802793108d10e7c0d382a4614b50a52c0686252f225f9027c080206d1024d8101c92fe09452196809b0530e09b903c2025c006fc050a0),
(0xbe0d5f451af170242ce4d6a02b,0x5820033048b111e8427209700),
(0x17c1abeab691aa71779c8a3c4e6270,0x5820587046f803bc4d08091904a290cb412e0037e0),
(0x99dbe0defeb7f57d56d5e8677e71446a9bce2fa02778bbce4d3628f,0x69c014c1161c942a842f140c0294c0dae258600e089ce8d28a432d013f88bc812e0037e0),
(0x99dbe0defeb7f57d56d5e8677e71446a9bce2fa02778bbce567269b,0x1cf8142094a4298b20fd0295012fe03b101ba10f344e74694521968227452e0037e0),
(0xbcece7533b7c1bdfd6feafaf1c56d4efd1aa6f38bea2d0d1e027,0x14a6058600fd084e452c4054700b108d0c0a82096a052a82300536401751308109fc438226a524cb829440284097f012c10440880e4a4804ec00f7c828629d514a290cb412e009ac04b680bc806fc050a0),
(0x3cede7673a99dbe0defeb7f57d78e2b6a77f57b46a9bce2fa8b4,0x7a3049508d0c13be42fc252b0294002840919048d825fc128a432d05240276007be49ac02fe0142812e0037e0),
(0x9ceab6916a026,0xf46092a12168277c85f84142048c826b00bf8037e0),
(0x9cede7eafa8da379df06f7f5bf56d235404e515,0x5298161803f421c1140c084e4532e000c14d902588093620cb03109151c013e214314ea8a514865a097004d6025b41372037e0),
(0x4ced5f4de77c1bdfd6fd5b471446ac5f5eb0ad9bd0cefd16a0271299a6de7228f,0x115c089431d389b5c10ae439d12c401a705032416100d9192fc880206d103a91265c51cc2a54348d82514865a078404dc8261c12e0037e0),
(0x51a02745a93dc0a2116,0x1d800a9c912849870),
(0x5e7533b57d379df055b471446adefc04e69b45a894eaf717d6bd3d6277ef39,0x34e00a608b0e4a15416088ec046582916213f89ce8d2b6099703068a96c0272038800fd00fb854b409452196817544020202a148d825fc02982258208810bc812e0037e0),
(0xdf066faafa6f3be0ab691ab7bf01391a916ad37,0x3db02970549201273203901f08822684534d900030885e2610206d91638126e275a023c0a3a083d805e3025f00508028629d514a2925ac437a218524b509d0c14b205d514bf827b80a1c22f00196804ec0a14096d01bf017f0135809700),
(0x55f55b57bf013a2d5eb1be0cdf5f051aaf17,0x297000f847b614229870c5364080222178821c8c204836219609ce8d26e295b00f60178c028629d514a291d0c065a096a112110a2854ba042d152c8175452fe09ee028708bc003da0142009d825b413720784039200df812e009ac0),
(0x2afaadabdf809d16af58df066faf828d5,0xa46052e0252c0f6c252f20939901c880206d1007189d48947aa38914cb8a47851cc2a5e01211297412d4274302168a9641248297f02ea8a46843da014200f60178c13dc050e10a188bc013aa29452196804ec0a14078404b800df8135807240),
(0x55f451b7bf45a9bcef3a8d4,0x47202114d008242f130811638126e2478147411da8528a45d5148d0a5b40f0809700),
(0xabeab6af7e02745abd637c19be,0x523012945296042d13fc094bc813e030030ad01b44093609b304cb89ed844b04a4b05248049cc80e4a45052f8a98008fa29ee02f18143845e001ec00881246c12482945219681754437a291a10f6805081372013b028501c9006fc09700)]
private def learned12 : Array (Nat × Nat) := #[
(0x56d5efc04e8b57ac66fef80d38,0x31f014918b6cce3444bf22a7109b48e384752241e90aec91d4299714a781d0c085a2869239d117dc52fc00c4004380bf84ff025c1148d094bcd28a41ed00a100ec044862119149208cb41358098702fe025b413ba037e0179014280e4809700),
(0x55f451b7bf56abd6095ed39,0x42f034782244060009700),
(0x55f55b57bf013a2d5eb19bf,0x11d4026d049f01d9c8086473a30bf9265c0bee2401117f0a9884b822a6301d3898440486252f308c8a490528a432d048d087b4028409ac04ef02774137e02f2028501c9006fc09700),
(0x157d238defcde7be1,0x3ca801f085e6684534cb80c3007da013b0),
(0x2afaadabdf809d16af58,0x14c20a640532807b4028409452196825c006fc07240),
(0x157d56d5efc04e8b5,0x7600243133481440061e0a66019680bc8130e037e0),
(0x157d56d5efdeb39be,0x147a076a05240a3a0546c211d124e00508124829d514a290cb4071228e612ea88fb4d32e290a118781e1012e0037e0),
(0x56d46fd1aaf1d,0x9b003a44ac6495001ce0850812fe09452196825c00e48037e0),
(0x2b69e3e31628a2ce8ef668e,0x9d801fd00e20a6844486026c10ba810b4d1ba013600c28850812fe02f203c2025c00bf8037e0),
(0x28d5ac2b5c9ecf1f56a3c58a2c2506ad24e7382695,0x6d2047a23ac100c84498079c1454919c090ba052f342880234128a496b04d1095c40f0809700),
(0x471abedefdeb179dbd0bc7cd1f159,0x1da80ac668e812978a8d842b4071a338e1253c07da690402ea884744f0807240),
(0xada78e55f6f7ef58bce809de3ead5,0xfd023708272232c048b010bc05820845003e0a958cbc6076733db09ce8d4ca0a5902b1809b48ff0480404750a98c024e611d11380010c82fe43a71308804e09248295b002a1a3004c20493714cb829b011ba217511218850812fe0258220390440928a432d02ea8a99c12e0013b04d601c9012da037e028500bc813bc09bf0),
(0x3d61e3ead4cdfef80de4f1a2ac3c5e2b557a,0xe24092712c118cd080f021e3106e098440c0620a423b39090c4fea62d1217e00a0c927a09e023478170c019c246d00d000a3c1258296604c20a778137e09ac0179017f012e0037e0),
(0x5e75e3ead4cdfef80de4f1a2ac3c5eaf6af7,0x3890249c4b046334203c0878c4c32093d03088180c4148447513b39090c4fea62d1217e00a0c93c0468f02e180680051e092c14b302778137e09ac0179017f012e0037e0),
(0x5efef3aad4df01bc9e3455878bd5ec2b0cf668c09aa738f19,0x2dd01ba0a09c103e290e10f1898640c0620a423fa99a9886b8279c02f110c844b92229d00730a3ec5258294524b301a6c52d60589120991be85234097601bf00bc80bf809700),
(0x5efef3aad4cdfef80de4f1a2ac3c5e2b957b67b34604a139c,0x6b8079c0353017888fea414c1052001a08c32699302b59243888ea093d153801624482646fa148d013e002ea228f003c0984412ec037e04ef017f0137e09700),
(0x2f7f79d56a66ff7c06f278d1561e2f15cabdb3d9a30250,0xad607670461829c400f0261104ec0a778135809bf0),
(0x17bfadfbd62f3b59d78fab5337fbe03793c68ab0f17,0x8ea093d14a71263454e404ef3309929bc03c20a6e04ab8a4dc53bc09720),
(0x7ac5e7737ef16,0x38d01c70932e294f0),
(0x2f3a471cdfbc5cab06f3,0x4c6011d4508a673a3),
(0x5e74d1b9bf78c9a504db57b,0xd4c035c10ba88398531a04f800f0825d812e002f20),
(0xbdfbd62f3aad4cdfef81e34558,0x8da0a7602e198a0c4f38020023c8124f403c60924023a8a594423247e901dc129cdd4ea028f04960a51492cc03d4149d096d48f44430311f38a61043cc4a7404b8017f00a14037e0),
(0x5efdeb179d56a66ff7c0f1a,0x2c080bf00d1e05c3023680ff854ee03e714c208a3c12cc01e6253a017f012e0037e0),
(0x2f3aad4cdfd5e9eb1be0,0x400058d23701078c035622f510f0194f4d040258130061276451102a7804a2919b443cc468f04b300a0c817044bd30d0001e04c22027f117e0170c08da028f053a025cc13bc09bf0179017f006fc09700),
(0x179d56a66feaf4f58,0x270091c016d1046c46fe69d914c2012a4c398284c053c8202885f809d723478170c03cc446d053a00680051e0966009d817f012e0037e0),
(0x11c737eaf6df095e8ab20273478a3d1a6d17,0x6a4011b11c518dfcc5ba00c30),
(0x2af4f592bd3c6c0a025056d956ab3868d,0x1e7006b842e6235301624411a474723701251492cc08e804850980406a4217510e3105d00484063a04bb017f012e007840),
(0x337f57a7acef842f457a78d894004e257,0x60101a90a42809f448e8218b88a3c823e2a7c008d88dfcc952624204ec881b452480409128a0a75812ec05fc01bf024c805e407840),
(0x66fda6ef59df085e8af405024cc56404e68c,0x4e0002c48f802c21a11852c842b8307f186d8930601b70003001bc00f4211b130990400d29024fa247410c5c451e411f1016884ec06fc09720179025d80bf8096f0),
(0x2bd3c6e3380507ce1a344d4f5b9df2b5562e46d,0x1ae01b4c07a4078322b1905a0500c0346239318e288dc0424d33880a5d812de07240),
(0x69b85e8af4f1b8ce3e70d1a26aace3d6e77cad5,0x3508233807b405ae1495816bc128a0223237009020062e4a7f00378252051d0406d107c812d0892a2983113b8903852de097002fe01c9012ea02f20),
(0xcdfd5eb7c257a78d814004eaf603509aab38ad4,0x1e7006b842e6235301624411a474724a4017e454f606d501b489b8089c86306109c8a51490d0296b04b3005d00c74093e14ec8a3d012480409128a0a75812ec05fc04ef025c0126407840)]
private def learned13 : Array (Nat × Nat) := #[
(0x66feaf5be10bd15e9e36027346abd84d559c,0x14a40cfe2948148502a0051d04a8101a9089081036293e126d0816841d2206d14b980bc812e007840),
(0x2bd3c6e33805034689a9eb35812ad2c5d1aa46d,0x6d302a310d7082d023d201a31158c810c26e023880a5bc12ec07240),
(0x4e72af457a78dc6700a0adb34689a95ed5812ad3d6962ead5,0x136c119c03da02d70a4ac128a0041127701020062e4a8302e581e18c1f204b4224a8a60c44ee246d14b7825c00e4805fc0),
(0x337fbe1abd15e9e3605034689a95ed59d,0x16e80218460c294524b582598150806d503b4017a0095e6100248f0225c10dc011b009b8069c527c24da102d0a4900812251414eb003a448da297004ef00bc8126409ac0),
(0x4e70af4f7a78d8940d1a026,0x172c0ac666b0348b88f488dc049a724ef8259c467042fc20ba89c900bf809700),
(0x337fbe10bd55e8af4f1b34689a804eaf6,0x54102a1400da22f20),
(0x179dcdfef85e3668d,0xb5e011b13509936cc7b4092b04a28088c8dc0240002b1820180e4c640e130b1a6d40a0e280a20c2929e8c59e29d722e1826cc438c61ef154382a1801f204b4224a8a60c44ee217510d38a130013001eb14aa024f4010409d91453824f001ba04da102d0a5c00bf8072404ba826fc05e409ac0),
(0xaf4f1b135a3dc92e256,0x24a812d05306257a11c981a2492e007240),
(0x6f842f45598ac095eb38027,0x27002da248e00dfcc952613b0),
(0x57a78d89400d6026,0x92a04b414b4815e851a246433308825c00e4809bf0),
(0x66ff7c217a2bd3c6cab226b236bc5c04eaf7,0x11b054508dfcd51201e6201b8264409f469760),
(0x15e9e3719c02822ccd5c26b78b895962e497,0x10d004ec22b200a4882dccaf4098312a200e4c151247240),
(0xbcee6ff7c2f1b,0x138000b123e00b08684614b210d48457060fe30db11d5c530601b704cd91394151a00c7053f1150094fa046d154602a2c11fa09481485023a0862e2939049a00a3c823e202d1544024f0003a006d14ec8a4f84380266d14260026001ba067101210229c0276037e02fe025bc05e407840),
(0x66fefc357a8cec584499158,0x9dc0317227e082c003de246d01d3915004790080a148500f9c4ed0099702fe025d8137e09de0),
(0xbcee6fe2b2f58,0x3cc0a740),
(0x337fbe12bd46762b2f17,0x11b02da90400d29022f20),
(0x5e7737fbe1,0xbf8124825e633c819e7046b846a602c4882348e8e408414a2905d452cc028f047402a44151e061100cc824ec0398059204c20aa381304263a0121005d0127a00980453802080380266d14ef025d80bf8097001bf026fc05e407840),
(0x2f3b9bf49bbc588e37e12bd1a3cd5e46d,0x6d402ee014188530811a489832978855c04fc293d116812608023222fe149208b98cbcc697102fe00df80a1409de0),
(0x19bf8adabd851a8d478d5f84af40272361bceb7ef1f,0x930139820a5312308e2889224352110d91bb884c6478114c108da443b623db3168091e88f36227e042e813c80a5e694521bf025c812e0050a0),
(0xcdfc56d5ec28d46a5f84af425001391b0de6695adfa4f5ab4f19,0x3cd8014003b608d6105281d6047144369112600d4848f446ee22a282608528a49700),
(0x179dcdfc565e2d19dbf095e84a046c,0x20640e7205aa03ac08da451ac247a2022010f0914a22f100ab820841220293d154a8273043c60246117f8144092ca23f8202b0a3dc55280668137d0a51847be639c22fc09d1c0b12466d154902a400c7409a214d980a3c1234092c14b582760528a496602690a4f813be29170474009080e34237e0285017f00f0809700),
(0x23889b6b7f1e108c1bd8a2cf7a5ae24f527646a,0x33801ce44d30481922c889f0c0cbe08d6105480bf0050645fc0),
(0x56a2de8230f7a56da36c4a2027,0x182800f00570020191bf44d30602a10d0025ac12e0037e0),
(0x2f3b9bf78b5f844da6f35bd4e72b7ef18,0x17d4026201c414a08aa60003c2053102f085d40a6a04a1129689a6c060c032233df12a5c05e206030488089bc03c6024614920144092ca291101fc1015842324044021e114bc82ae0821013f0a4f445a0466d1549029d0c51e092c14b58251492cc08e8012101c68532e22f204b800df80a1407840),
(0xcdfef822ba68d69ea35233b5bf78cd671efc68e,0x8bc05fa61310320889bc064461c414a08814c408067ed14e18017846b2426324b1085d4134e4535007481a6c030a23060179025c812e005fc0),
(0x19bf8adbc6ab7ef19ace3df8d1e251,0x48c09cc024890930536c47be317500bf0815029c304950a61046fc05fc0),
(0x5e7737ef16bf095e84da6f3,0x1400ce028d610548078c12ca2911027919e6c8d4c49df10ba8aa6c1534038a21a90886c8ddc41db00de01e0453042a9903340a51847be60f321ce10f505308293a13701aa48123c29a214d9818e8051e091704960a5ac13b0294524b3023a00484071a14cb88fd852e0050a009d826fc0f08037e0),
(0x179dcdfc56efc2af846b0146b7ef19,0x2820091844982491237710d5883d6298214aa0098c86fc09720),
(0x179dcdfbc5afc226d34a23595b2250,0xfe005b84246213f0a44005a04a9d03340863848e0435c00c891a9800f021751308819b4552409a214d390a0c451e08e8012100a384e342997128500bc806fc078404bb025c0137e05fc0),
(0x17e16ac8946b7ef18,0x3f801331091884fc291001681142805e4037e0),
(0x179dcdfc56efc2af846b35644a35bf,0x504012308930492246ee22ac907ac53042954054f8098c86fc09720),
(0x5eff7c15be,0xc7019a00baa07840)]
private def learned14 : Array (Nat × Nat) := #[
(0x2f3b9bf78b5f851ac251,0x5f809c304d382a7c15408aa10549019b45344228f047400908051c271a14cb897f006fc07840),
(0x2f3b9bf78b5f844a0af9,0x15260a9603ce0a610553826e0304680bd4450643db04d3805d0128a4966034d885d4451e096b0474009080e34299712fe025c00f08037e0),
(0xbcee6fde2d7e11281abe33a57a,0x54b02a4c02e8094524b301a6c42ea228f04b5823a00484071a14cb89e1006fc09700),
(0x5e7737ef16bf0a358de6f19,0x9180a08449121260886c8ddc41eb13c08a60852a80aa10549019b45344294524b3023a00484071a14cb8898c95460aa201bf025c812e007840),
(0x2f3b9bf78b5f851ac6f3,0x3f802979091884fc2910016812a9415420a9203368a51492cc08e8012100a384e342997128500df812e007840),
(0x179dcdfbc5afc28d6,0x1f900918930425e632e51945c4f382a9e40a608bb846d4628312c4882348e8e4aa6034d885d455440aa10549019b442e8063a0147825ac11d00242038d0a65c46fc09de04b8817f012e007840),
(0x2f3b9bf78b5f84d1cf19,0x4c2024f05534a2d3137710d5891e0498214aa02a841524066d148f0a688525820e90183005d40d36096b0147823a00484071a14cb88df80f0809700),
(0x179dcdfbc5afc26f2,0xbea013100e20a5045530026f02968a49012ca2911002b0846484cc401e1410809f8527a22d025540014c41e6405e14a8085d40a6a00e9034d80c18094224c623c018a3c1258296b0474009080e34299714668aa841524066d148f0aa9c0a1402f2009d825c00f08037e0),
(0x2f3b9bf78b5f848daf18,0x44c01e7042ae0a99549e883cc87be69d810a60901c87384aa904a29259811d00242038d0a65c519a2aa10549019b4523c237e0285025c00f08013b0),
(0x2f3b9bf78b5f84d2826c,0xa9402a605499858c0f38217402fc10b605552070b01b4884e452c407ed03df02aa0555400af114780a0c52d60aa703540aa841524066d148f0a754528a49660474009080e34299714b801e100bf8037e0),
(0x179dcdfbc5afc2694,0x5ea01db054e10fd855560aaa005788a0c451e08e8012101c68532e2aa904df817f006fc07840),
(0x179dcdfbc5afc226d,0x5ea01db054c82a7087ec20f321ef98e709552094524b30233455420a9203368a47853b028e8012101c68532e29bf03c20142812e0013b0),
(0x8d146a350e2c8d737989600b0f19,0xe1603691153104e44d0801b300ed88b6052a809700),
(0x179dcdfbc5afc2f18,0x1ce41032475812d500da448f44698246b0a2944b2221e3017f8259440ac2044021e114bc9314058920ab8208404fc2aaa149e88b4094e8692c14b582a9c0df423df31ce12aa4128a496604668aa841524066d148f0a760523408e8012101c68532e2aac02fe014280f0809700),
(0x179dcdfbc5afc2258,0x2610154826e032a50aab851ea091704b581aa055420a9203368a47853aa294524b302a9c1552079c1556823a00484071a14cb8aabc0f0809700),
(0xbcee6fde2d7e1,0xa96054d82610552606e0317a8aac0043646ee23c08a608555e08ff03ce0aab415520aa10549019b45344217404a29259811d00242038d0a65c52e007840),
(0xbcee6fde2c6f31281a5451f59c,0x739040c91d604b5408d611260078c06ec49651297911f0045249be01d00aa841524092c123e884744cda20db153a1811002ae093d10e59020444be2ab104a29259813be29170474009080e342997128501e1012e0096d0),
(0x5e7737ef163798940d6a28f,0x48800a3852280758307411600156401cb2040897e0451e077b137d08f7cc73848cd155082a480cda291e14ec0a46801b6225f15588251492cc08e8012101c68532e2a743285025c00f08037e0),
(0x2f3b9bf78b1bcc4a046c,0xbfc00ac28a5342e991e806d20ab302c4925ac0df423df31ce1233455420a9203368a47853b0291a0410824f443964081112f8aac4128a49660474009080e34299712fe025c00f08050a0),
(0x37c15bf69e9ad8d2af1e,0xf1802a4d2ca29110),
(0xbcee6fd5a86f378e45ecd6c695,0x4b601548445220a4023e194bcd56a09be01d00aa841524066d14960a51492cc03df34ec0942812e0096d0),
(0x5e7737e471379bc722f6ad6,0x11f00452452f307418fe05228224624df00e8055420a9203368942806fc096d0),
(0xbceb4ec8e39e0379ce722f693a,0xa5e0296123e008144148450a0),
(0x5e7737ef163799adc9ec250,0x25080cc485106ab404b3023a00484071a14cb8897c556207840),
(0x2f3b9bf78b1bcde3e695,0x4a1019890c88d31422fc212182ae40b00012a155b08a3c01b62a7430220055c157003df31ce1233455420a92048f098b0823a266d14ec088a448f8652f349e8872c8102225f15588251492cc08e8012101c68532e29be01d0097f005e4096d04b801e100a14037e0),
(0x179dcdfbc58de6f1f,0x5f50194000784388294110298890c00bc2175029a812844d360306019119ef885062aba04b6008a44808047c32979a6f80740228f04b580f7cd3b0204400ab80a3812202ab7049e88e70919a2aa10549019b4523c21cb20408897c5562094524b3023a00484071a14cb88bc812e005fc03c20142806fc096d0),
(0x179dabd2b516f517b08c14591aed9c7bd2d70e7a46b,0xbea001e10988014c43882941102f0aa6002ea05350250894b44d360306019119ef8851e096b049200bc812e0037e0),
(0xbcee6fde2c6f3,0x15680698244c096444f38265f054bd0bf005064abc01378078c12ca2911002b0846491ee2abb055c00a3812202ab700220055c1042014c149e88f7cc1e6440720e590e70925829d814668aa841524091e1316104744cda2081106d8897c5562094524b3023a00484071a14cb8a9d0cbf8050a01bf004ec12e007840),
(0x2f3b9bf78b3c722f626a,0x47c011490b70c1d063f8148a089189220028e11ae01318cd4c069b14df00e8055420a9203368a5ac011a417403ce0145c80742abd00a60901c91d00242038d0a65c45e4050a01bf025d80f08096d0),
(0x179d9ad3c5aaf46f278e45ec4a2f1f,0x3c05f50029887104a6a0306026310a38122029140194003a092d802291202011f0d28222663121825ac09422780314780f7cd3b028e80121000e840bc2970028500bc80f08037e0),
(0x179dcdfbc59e3917b,0x28e055e2a44044de024614b28a44407f04056108c92afc02ea0abe00220055c1042003a14df00e8055420a92033688a3c125828e8012100a0c411a4abd00ba01c68532e20f321bf0142812e002f2009d817f00f08096d0),
(0xbcee6fde2cf1c,0x6ea043289e70451c235c226319a98060c217510748a4b41382093d056000530480e428f04b5823a004840081112f8aac4011a417402c489d1c957a063a038d0a65c52ec097001bf014280bf807840)]
private def learned15 : Array (Nat × Nat) := #[
(0x5e7737ef16,0x1ba80298279c117708d7086d46865135300c185354217510748a7bcc2660950056080a0c4b12208d23a392af404be2ab104668a5ac051e08e8031d0090802e8071a14cb8a47855420a92033688df812ec097104b800bc80bf807840),
(0x2b7ed5978c91b55b26af,0x260807e4225f21231219490de46ea32f319e1006fc09de0),
(0x37c15bf27bbc755ec051,0x78c00d581f8c92a049de0),
(0xcdfdeff7c028d257809def51be,0x3db033c019244aea07c70269006ac12e009de0),
(0x1be078bc572af4d3d347bc6451e6951398960dec8d3,0x1c4803c6298212f71897c90cc497823b409c60c5ba67840),
(0x337fbe078bc572af46f269e8a35eb24af347d5f22f8f7a1479a544e6258,0x19e40a8060a421f3880d8cfea653b349f00e8cd0e426d5214e8ab180cf0633521ed9a42808de06d614d60277812e007240),
(0x1e2f57a238bd64d5f57f,0x80903b40036c52f029de0),
(0x15aaf7a9ce34f04b08d4,0xf6c0d60022b02e588f0c12e0037e0),
(0xbcee6fda6e271346ab54d5cf7abf0ce722fcb3b37b4564afe26c,0xf12054a017f81f4004262774213a986144eb42ac903db09e6c50e2050634b3811dc84ec06d3149b8aa841524066d156100c5c4bf8096f0),
(0x37c15bf27bbc755ec57e,0x78c00d580140928829de0),
(0x2f3b9bf12834dcd1aad57bd15feafc259,0x172c0c3848ea11e912a18d2ce22fc23cd80bd442ea225f23b3117f00f0809700),
(0x2f3b9bf3462be563657b,0x4360176404ec06d3111f8952805ea0939038508860062e211f14b7825d80bf8037e0),
(0x179dcdf9a32fc225078dabe4afeb1b,0x23f03cd89b4c151607832566824d0062e211f14bb025bc0bf8037e0),
(0x46d5ac9ace77eb17,0x33100f0085dc48ee69730),
(0x179dcdf9a31a76b16,0x6b40af4249510a49a60c44ec0207011f88bd412904936000e09b9855840939010c01ac003d629540472107c80740228f218b8847c4e48097004bb017f006fc096d0),
(0x179dcdf9a31a766b3,0x783056681cf80f6c0acf1549024f851d440f101ff083e80d6001eb14aa0239083e403a0118b8847c451e4ad001bf017f012ec096d0),
(0x66feb7ef173463c6c9329592bd012c496d3d,0x33d026a900dcc164630124b212a2c036c40c000a281c98451e4934002d08934c62e211f14bb017f006fc02f20),
(0x179dcdf9a31a76250,0x2b3806de025f23c309768806e60b2318092a2c12140934033f89ed855a4098300db802dc49ac24a71568000b441e203fe107d00860062e211f1550819b455240948156680ac855a2093e147511ac003d629540472107c80740228f256101e1012ec037e04b6825cc0bf8096f0),
(0xbcee6fcd18d3b,0x4e100cc44f0c01e011e79052cd5a6067f13db0ab48130601b7005b8a520559a02b2156881358494e2ad0007880ff841f402180358007ac52a8093e1472123a883e403a0155082a480cda290a0561000b4451e4317108f8a5cc05e4037e04bb017f012de096d0),
(0xcdfde7f7c0f1769d1565e32251,0x242013080447133c918b08a9a61e013db08c6482ac276724969052cd2aa494e2282825cc135802f20),
(0xab2f19125809d2fd57f,0x48280e4c8bb405811),
(0x337ef17236926566e250bf0ce733833bfacfc5655ec24b,0x8c20508106e094f89308204224cd8117846a4418b11b790b24c7ba479b215c182c8c60248d103f2025a452c8497d124a81ef0840e290a030880bc812e009bf0),
(0x2f3b9bf3462be62b557e,0xd120423135c822ac031622e2122d181fc876822c933cd908fc04ec235e10a48990c0b30257a0037906b4400c449514c18ab5c09f449360548007800cfe27b6118c905584ecc425f24850256c005a2934049c808600c740ad5049e8033847fc20fa018b8847c55a80ac20549004744cda29730179025d80e48097003c2017f006fc096f0),
(0x1a30ab357a2bd3c66afe49124babdf382256,0x41607b803a6011804cf221c732bd0a61044ec06892544a08f4423e293904c881c9012ec037e0),
(0xcdf92dcd18d3a57cd5e8af4f1912855fd62e48d,0x67900e39a6104af42a8b332199534cb020ad9018c90ae80ece465b231c19394492a2934007d00c5c423e24a7101689c901358097004b7817f006fc09760),
(0x179dcdf9a315f257a,0x15ac00b234688260c12d22ada02f4025e055b00611056a824f4019c2948108e899b4552408fd048502b0815a8021801ff083e8062e211f14df817f006fc09760),
(0x5e7da34491ce0a3ce2fd7e0,0x59904c20111c4cf2462c2),
(0x337f79f78b89ac8dad3a2acd5e80b06b3014924492f57f,0x10581ee00e980460156e0071ccaf4214930d980c6492a80767249e81f58c4d025e804bc094140e4809ac0),
(0xbcee6fcd18af9,0xaf4014932970a3c415b02add0272892545306227603698881c047e254a017a82b6c07fc20fa010c004744cda28fd048502b0812720317108f8ab500e48097004b7825d80bf8037e0),
(0x1a32738b379dfc5f9ef45593599a444da258,0x88401710862c4ee843f3206f9a004d04009390),
(0x179dcdf9a32afc48d,0x3448108c4d7208ab00c588b8846de445a303f919fc476822c934a409e6c85ea2adf013b08d784292264302bd01838035a2006224a8a42812b6002d108f8a4d0127209bc04c10897c83d62954003e0a368437a09371550819b4429600bd049b007800f6c215613b312b5015240ac204b980bc80e48097003c2004ec06fc096f0),
(0xbcee6fcd1957e,0x25200cfe02f5156b9881c53060ae0027d1254882960a9000f001ed84632415614de01d9884be41bd03368aa4815840317108f8ab5012e60976017901e100bf8037e0)]
private def learned16 : Array (Nat × Nat) := #[
(0x2f3b9bf3465f8449624c013a3e4924497,0x77c09f0087802a9894f84316202423419862881d8255012c090c50c32e6393118b8847c55bc07b610ab09d9c921c282c157082b0815a80a9204b9826b00bf8037e0),
(0x2f3b9bf236bd61e32496,0x52a023692414806e69760),
(0x2f3b9bf3465f8491957b,0x45c15c423fc247f123440f78461104c6813e003c209cf0571824f408ea290e14160950052140ac2057080c5c423e296914c1826fc0bf8037e0),
(0x2f3b9bf3465f84918027,0x47f02b888f784611004a909fc55c6093d023a8a43850582540148500c5c423e2983022a097a015c80978157082b08005a29bf0179025bc0bf8037e0),
(0x179dcdf9a32fc248c,0x1ae037c043b0263489086503122692b94117c471c0572015344726298300bc889b44ece4ad40571824f408ea290e14160950052140ac2057080c5c423e297402fe00df8135809750),
(0x179dcdf9a32fc2251,0x43b0035c4908671c01be00784489a4ad524c6909fc023a266d1549015005214026d13b392b50127a047514870a0b055c20ac204ba017f005e409ac0),
(0x52028d,0x2409bf0),
(0x25e9e36498,0x3a02f20),
(0x166c6b4,0x4207840),
(0x55e96b0d1b,0x4409de0),
(0x1234496027,0x5409700),
(0x116468c,0x5a096f0),
(0x4562af939d,0x6c09ac0),
(0x11b55ee496,0x6e09760),
(0x5e75e3317b,0x7402f20),
(0x4dece2a75a,0x78096d0),
(0x2f4157a,0x7a07840),
(0x14540a737b,0x8a096d0),
(0x273f19e,0x8c09ac0),
(0x11b55f2f7d,0x9209760),
(0x1abceb0d19,0x9a09de0),
(0xa6c4f7,0xa409870),
(0x2ce5e3937d,0xa8013b0),
(0x1a348d6aff,0xaa09700),
(0x1e364fa,0xb402f20),
(0x5e4251,0xbc02f20),
(0x4e74e2a75c,0xc209ac0),
(0x56fc9eb35d,0xca09870),
(0x1a2eb16,0xd409de0),
(0x45833c339f,0xdc09ac0),
(0x456da2eafa,0xe609de0),
(0x4efce2a79e,0xee09730)]
private def learned17 : Array (Nat × Nat) := #[
(0x22f8f18,0xf8013b0),
(0x945e3629a,0xfc02f20),
(0x4d6c4b42f5,0x10a09870),
(0x5efe2bd37d,0x10e096d0),
(0x1230915,0x120096d0),
(0x457abc1381,0x134096d0),
(0xa2c515,0x13e09b90),
(0x11b4934afb,0x14609760),
(0x456ab41381,0x14c096d0),
(0x11b5ec2af7,0x16009760),
(0x4d74dea71c,0x18209870),
(0x5efe33d37d,0x188096d0),
(0x157273a515,0x19609ac0),
(0x2b6de38d9d,0x19e013b0),
(0x3c5c4a3161,0x1ac02f20),
(0xa30515,0x1bc096d0),
(0x945e3317b,0x1c802f20),
(0x3c640a2158,0x1cc02f20),
(0x3c72b3ad5b,0x1d0050a0),
(0x1a340a006b,0x1d209700),
(0x945e3a39c,0x1e402f20),
(0x5e75e38b7b,0x1e6013b0),
(0xe2c472,0x1f005fc0),
(0x11e4290,0x1f207240),
(0x11b55f2558,0x1f409760),
(0x3c5e2b3581,0x20002f20),
(0x3c6e33e5be,0x20202f20),
(0x2bdc4da029,0x20409760),
(0x3c6c0a209a,0x21002f20),
(0x1a44e2c8f5,0x21209870),
(0x9b55fa25c,0x21e09760),
(0x1b40ada,0x220037e0)]
private def learned18 : Array (Nat × Nat) := #[
(0x9acd2a2f2,0x22807240),
(0x3c6c0a319f,0x22c02f20),
(0x66fdb3af1e,0x232050a0),
(0xd5e68c,0x23e037e0),
(0x1abe2b6d17,0x24809de0),
(0x2b55e38d3d,0x24e013b0),
(0x26f717a,0x25a09ac0),
(0x678233d381,0x25c096d0),
(0x46fc4a2f1d,0x26602f20),
(0x237cf1c,0x270013b0),
(0xa340a002b,0x27209700),
(0x2af8936,0x27407840),
(0x11b4d5ed1d,0x27c09de0),
(0x15b468c,0x284037e0),
(0x11ce73a715,0x28609ac0),
(0x15b08d9,0x294037e0),
(0x3c5e2b2251,0x29602f20),
(0x1af4ad8,0x298037e0),
(0x2f8157c,0x29c07840),
(0x456ab413e1,0x2a4096e0),
(0x3c6e33a47c,0x2a802f20),
(0x940d1e26b,0x2be09710),
(0x22c115,0x2c209b90),
(0x3c5e2b647a,0x2d202f20),
(0x3c5c4a2296,0x2d402f20),
(0x56fde3d35d,0x2e209870),
(0x2af4936,0x2e807840),
(0x940d1a26b,0x2ea09700),
(0x456da2e4af,0x2f009de0),
(0x2738f3a,0x2f209750),
(0x945e3a37c,0x2f602f20),
(0x46fc95ed1d,0x2fe09de0)]
private def learned19 : Array (Nat × Nat) := #[
(0xd1c46a,0x30a05fc0),
(0x12be2f6d19,0x31009de0),
(0x1b7cadc,0x312037e0),
(0x3c740a31c1,0x31a02f20),
(0x26fcf38,0x31e09770),
(0x945e3625a,0x32802f20),
(0x4e74ef8715,0x33009ac0),
(0x3c644a3181,0x33202f20),
(0x4e7ef7d17c,0x33c09ac0),
(0x15a848c,0x340037e0),
(0x3c6f3c319f,0x34202f20),
(0x12be33ed1b,0x34409de0),
(0x4e7ce2a7be,0x34809ac0),
(0x66fe73bbe1,0x34e09ac0),
(0x55ede34d59,0x350050a0),
(0x26726ba8f5,0x36009870),
(0x1abceb4d1b,0x36a09de0),
(0x91804a,0x36e037e0),
(0x2be5efe28d,0x37e09700),
(0x1a70ad4,0x384037e0),
(0x1a35eb2af7,0x38c09700),
(0x1462faf19,0x39a02f20),
(0x126c494,0x3ba07840),
(0x55fa77f158,0x3c009730),
(0x9b4d6a2f2,0x3ce07240),
(0x1bc8d1a8b5,0x3da07240),
(0x6705e3719d,0x3dc02f20),
(0x8ecaf7,0x7bc137e05fc0),
(0x8f4afb,0x7d8137e05fc0),
(0x1abcef8d1d,0x3f809de0),
(0x2af537b,0x40607840),
(0x12be33ad1b,0x40c09de0)]
private def learned20 : Array (Nat × Nat) := #[
(0x3c5c0a3161,0x41402f20),
(0x3c5e2b75a1,0x42202f20),
(0x11b55f2498,0x43009760),
(0xde8470,0x44605fc0),
(0x5efe6fa915,0x448096d0),
(0x11b5f3aafb,0x44a09760),
(0x51e28c,0x456037e0),
(0x2bdc4da256,0x47a09760),
(0x2be44b026d,0x47e09760),
(0x2af4d36,0x48407840),
(0x945e3e027,0x48602f20),
(0x1ab8ad6,0x48c037e0),
(0x4efd33c915,0x49209730),
(0x5e766f6915,0x4a2096d0),
(0x4d752388f5,0x4ae09870),
(0x3c5caf915d,0x4b202f20),
(0xde4470,0x4b807240),
(0x34dde3535b,0x4ba050a0),
(0x15b828c,0x4bc037e0),
(0x2fc157e,0x4be07840),
(0x19f2af8,0x4c609720),
(0x55fa2b139f,0x4ca09ac0),
(0x945e3f1e1,0x4cc02f20),
(0x166c8b4,0x4d807840),
(0x1ab2d36,0x4e807840),
(0x4d424b,0x4ee05fc0),
(0x126c294,0x4f207840),
(0x3c5c04e251,0x4fe02f20),
(0x8e446d,0x50208ec0),
(0xd2846a,0x50605fc0),
(0x3c5e2b2478,0x50e02f20),
(0x1a72d36,0x51407840)]
private def learned21 : Array (Nat × Nat) := #[
(0x15a868c,0x51e037e0),
(0x4efcabc515,0x52609730),
(0x34ede3d39f,0x52c050a0),
(0x15b068c,0x544037e0),
(0xda46b3,0x54a09de0),
(0x13d40a2116,0x54e09870),
(0x12355eef5b,0x56009700),
(0xd3046a,0x57605fc0),
(0xd6406c,0x578096f0),
(0x1abd5b2736,0x57a07840),
(0x3c5cafd15f,0x59202f20),
(0x14566fa59c,0x596096d0),
(0x13d66b647a,0x59a09870),
(0x2300f18,0x5a0050a0),
(0x8d424b,0x5ae05fc0),
(0x3c71ab357d,0x5b2050a0),
(0x478273b9c1,0x5b609ac0),
(0x145e3f1e1,0x5b802f20),
(0x3c5c0a2096,0x5be02f20),
(0x26fb17c,0x5c0096d0),
(0x1e3a4fc,0x5d002f20),
(0xa3516e476,0x5ee05fc0),
(0x15b028c,0x5f4037e0),
(0x8d4026,0x5f805fc0),
(0x2af937d,0x60407840),
(0xd5c46c,0x62e05fc0),
(0x22fcf18,0x630050a0),
(0x1af8ad8,0x642037e0),
(0x2bdc0da036,0x64a09760),
(0x2afc936,0x64e07840),
(0x15b428c,0x65a037e0),
(0x4e7ca2a5be,0x66009ac0)]
private def learned22 : Array (Nat × Nat) := #[
(0xa4462c8f5,0x66609870),
(0x8e0026,0x67005fc0),
(0x5e7e37d37b,0x678096d0),
(0x1abc8dad1b,0x67c09de0),
(0xa34515,0x69209ac0),
(0x6f863413bf,0x6ae09730),
(0x1404da029,0x6b809760),
(0x56749eb35b,0x6ba09870),
(0x4d6cdea71a,0x6c209870),
(0x11b55fa59c,0x6c609760),
(0x1b545e426f,0x6d807240),
(0x567de3cd5b,0x6ec050a0),
(0x11bcdb2536,0x6f607840),
(0x4591ea091,0x71809870),
(0x9400da026,0x73c09760),
(0x5e7737f37b,0x740096d0),
(0x12bda3317f,0x74609de0),
(0x5eff7c337d,0x74c096d0),
(0x9599ee28f,0x76a09710),
(0x256a6f6915,0x77e096d0),
(0x345c95f161,0x79009de0),
(0x1a6c6d4,0x79207840),
(0x9284da490,0x7b209760),
(0x2be451a258,0x7b609700),
(0x34ede3939d,0x7be050a0),
(0x4e026d,0x7ec09bf0),
(0x56fdabaf1e,0x7f0050a0),
(0xdee6b6,0x7f609760),
(0x9695f628d,0x7fa09700),
(0x9404da6af,0x7fe09720),
(0x5e75e38d7b,0x80e050a0),
(0x1bc95aa6af,0x81007240)]
private def learned23 : Array (Nat × Nat) := #[
(0x457a7835e0,0x81609730),
(0x277cf3c,0x81c09750),
(0x26f8f38,0x84009770),
(0xd6a6b2,0x852096f0),
(0x94004c08f,0x86009710),
(0xe34472,0x86405fc0),
(0x11b55eef5b,0x87009760),
(0x234115,0x87409ac0),
(0x1a6cad4,0x88007840),
(0x4dfca2a5be,0x88a096d0),
(0x8dc026,0x89a05fc0),
(0x15ee6f6,0x8b809760),
(0xde4270,0x8de07240),
(0x1a34eb0af9,0x8f609700),
(0x2b00936,0x90007840),
(0x2be491a558,0x90209700),
(0x6f8237d381,0x91a096d0),
(0x456a6fb59c,0x91c096d0),
(0x92048d,0x92a09700),
(0x5e74a2b37b,0x946096d0),
(0x66fa33937f,0x950096d0),
(0x3d695ecd1b,0x95e09de0),
(0x6f85e40dbf,0x964050a0),
(0x4572b813e1,0x974096e0),
(0x11c4a2c6f5,0x97e09870),
(0x4e752b8915,0x98209ac0),
(0x19faafc,0x99409720),
(0x15e9a364af,0x9c809de0),
(0xd2068d,0x9da09700),
(0x3d615ecd19,0x9de09de0),
(0x11b5eb2af7,0x9f409760),
(0x1a74d1b,0xa0a09ac0)]
private def learned24 : Array (Nat × Nat) := #[
(0x11b4ab4afb,0xa3409760),
(0x1a348d6afb,0xa3c09700),
(0xe70474,0xa5605fc0),
(0x1ab2d38,0xa6607840),
(0x1a3406006b,0xa6a09700),
(0x4565a2e4af,0xa7609de0),
(0x347495e55c,0xa7a09de0),
(0x14e73a515,0xa8e09ac0),
(0x6f86b013bf,0xa9e07840),
(0x1bc91aa68f,0xac607240),
(0x345c95f15f,0xad609de0),
(0x1272936,0xae207840),
(0x2f7d57c,0xae407840),
(0x15ee8b6,0xaf209700),
(0x11e4690,0xaf407240),
(0x62c315,0xafa09b90),
(0x2f3957a,0xafc07840),
(0x1561a324af,0xb0409de0),
(0x166c4b4,0xb1007840),
(0xd6846c,0xb1205fc0),
(0x1a32b18,0xb2609de0),
(0x346c95f1a1,0xb4a09de0),
(0x4efce2a75e,0xb4c09730),
(0xeb0476,0xb4e05fc0),
(0x4d749ea59c,0xb5809870),
(0x116428c,0xb5c096f0),
(0x1a70d19,0xb8209dd0),
(0x1a355ee46b,0xb8609700),
(0x8e0251,0xb8e05fc0),
(0x678233d3c1,0xba609730),
(0x11b5f42afb,0xbba09760),
(0x1abc8dad19,0xbcc09de0)]
private def learned25 : Array (Nat × Nat) := #[
(0x5675e3935b,0xbe809870),
(0x2be1a3af7c,0xc0a09de0),
(0x4562b013e1,0xc0c096e0),
(0x5e762b937b,0xc20096d0),
(0x4a024d,0xc2209bf0),
(0x19eeaf6,0xc2609720),
(0x1a34ef4afb,0xc2c09700),
(0x8e028d,0x128a09700),
(0x5e7ca2b37b,0xc42096d0),
(0x457273f5be,0xc4c09ac0),
(0x1672b36,0xc7207840),
(0x2af4b36,0xc7407840),
(0x13d4a3535b,0xc8409870),
(0x2af8d36,0xca407840),
(0x4575a2e4af,0xcba09de0),
(0x9ec4f5,0xcd209870),
(0x26b715a,0xcec09b90),
(0x3de95f0d1b,0xcf009de0),
(0x4efe2b559e,0xcfe09730),
(0xa011a270,0xd0809700),
(0x2bdc51a256,0xd1e09700),
(0x94ca2b37d,0xd2c096d0),
(0x9466b64f5,0xd5409870),
(0x5e74e2b37b,0xd56096d0),
(0x4efce2a77e,0xd7609730),
(0x11b55eef5f,0xd7a09760),
(0x277f1be,0xd7c09730),
(0x1a3c8d6cfb,0xd8c09710),
(0xd6426c,0xda6096f0),
(0x1abc8dad17,0xdce09de0),
(0x8e046d,0xe2009760),
(0x9b55f625a,0xe2609760)]
private def learned26 : Array (Nat × Nat) := #[
(0x347495e59c,0xe2809de0),
(0x45726ff5be,0xe46096d0),
(0x1bd4f3935d,0xe6409870),
(0x166cb17,0xe7a09b90),
(0x1a3d1b2736,0xe9407840),
(0x1244a2c8f5,0xe9e09870),
(0x126c694,0xeb807840),
(0x66feafd39d,0xecc07840),
(0x66fe73b15e,0xece09ac0),
(0x1a6c8d4,0xed407840),
(0x3d715ecd1d,0xf1809de0),
(0x66fe73a715,0xf1e09ac0),
(0x6f8237d3a1,0xf3a09ac0),
(0x94e73a515,0xf4609ac0),
(0x66fca2b39d,0xf5209ac0),
(0x12bcab4d1b,0xf6e09de0),
(0x4705a3a4af,0xf8209de0),
(0x347495e57c,0xf8e09de0),
(0x2be9a3af9c,0xfae09de0),
(0x4575a2eafc,0xfd009de0),
(0x1abcdecd17,0x101209de0),
(0x26bb15c,0x106c09b90),
(0x12be2fad19,0x10d409de0),
(0x1a32afe57abf0e705e32497248d5e95ee559,0x15b2054d0),
(0xd1957facf95eafc2f589ce6705e333bf24b92344a157a,0x12200316027614559908c8d12060c01710940c17e00774245f100ac885c6c3904c8811b415da2b25149c82cfc13042bd41),
(0xbcebc5da7539f78cd5ecab00271369accabf39c,0x18b03de92d68486861cf219a0a4384c3203192),
(0x5e7737e68cbf03c66af6491,0x4d4022210ae09168c57e4c30161d8249c8cce21af05fb089d847f8442e30a48990c13062bf003de000ac97620ac205768ac94526809390083098b0823a2ad404e7823ec4cda23fe04c680784162624f80),
(0x2f3b9bf3465f81e3357b,0x927019a119e401b8231924c20b0a84536460830cb98e4c51a2098304b48a5f457a80c3c060302414531a052a00f082b08088e262c208e899b457c20ad40),
(0xbcee6fcd18f19ce0809c920496,0x4c2015fc95d2271b321a88ad0c164488d02ed0ab8c920a490a05cd82c9452f02ae104b212b0813060bd40),
(0x179dcdf9a3233ef19ce0809cabe490,0x6e01820d308229b219a1865cc7262c3e04c1825f457a80ac20),
(0x2f3b9bf346467de3357ace0894004f17f,0x261001b849d9019a196048868027610d7805245094463835f80260c438e27bc061f8249c93820aed15928a4e411f6266d12f4025e055c20ac20),
(0x179dcdf9a30af57e078ce7044a0027,0x4c1813940f780a8d061f81604564628ef24ec8a6100cf24c40047e8242815da2b25149c8111c4c58411d13368af8415a805e8061e825e055c20ac20)]
private def learned27 : Array (Nat × Nat) := #[
(0xbcee6fcd1857abf03c67382250,0x4900071c0cf2096905f80a61051a2464335459b104180c09340),
(0x5e7737e68c2bd5f81e339c1,0x26100cf24908149693108088e262c208e899b457c20ad40),
(0x2f3b9bf34615eafc0f19,0x46d060d88c3c45a22aee161500c6458860c3d03368a42817360b25156a025e055c20ac20),
(0x78b81ae2be026,0x49001e7812d20bf014689190cd80c094e0),
(0x26f4f17236c57d2b0914ae0ce7404e490,0x580dc88e9a4222118a91a0cc32e42b4304a918200a3a298304b2125f457a80912260d88b44580c094e0),
(0xbcee6fcd18f18,0x444026a322d1857044ec206020a4898e097e0098313cf09ef0188c0752162280c644c3262de158882c18129c09930487114a807fc002c20ab816d008ea00ce24720a4f457620937155082a4812b60aed15c10a4d012720b9b05928ab5011ec247d1570804744cda2ac20),
(0xbcee6fcd1857a,0x66801cf05c18ad6808b4216b013b08ff084d46149132180b8857e007742589880ac885c64f801ff030e80f6c231920ab0b0a857a8290e15718260855ce0ae604160950058882a92048502b0815da2934049c82e6c164a2ad4023e8ab84023a29cf05ca8a3ec588e066d1),
(0xbcee6fcd1939c01392344db57b,0xcd0039e0b8315ad0116842d6026a317109dd0930423fc221719864187a44f801ff02bb4539e0b95147d8b11c0cda231923db0855855a80a920),
(0x4b025079d89b6af46b5,0x820045f00fcc09102c0d0),
(0xbcf93dd166d1aabfc5f338248d136d5e962e256,0xabc088e22b21316119e48a80684a3236886bc56d244342),
(0x5e7737e68c9ce009c91a691,0xc4003ba0a4e8485c69d904101312c05c4488420c58b1280bd00c49013b0837cc292211d148502bb4564a293905f0825e055c20ac2047d899b443d628f5017a806cc0a940c4804aa0311c167e031923db0855855a80a920),
(0x2f3b9bf3464e7004e491,0x9d81896620b13dc017a00e98046012c088ff855b8002b00e39afc0589804e514c189ef0023a28fd048502bb4564a293905f0825e055c20ac2047d899b451ea02f506240311c06324ad40),
(0x179dcdf9a32738027,0x19e413082c4004ec8111c50404c3d031610e4c55cc2983061f02f50189a011d13368af8411ea02f506240311c06324ad40),
(0xbcee6fcd18026,0xee80bd0092b141000ff85140202b03de02f5052d20bf014689190cd5da293404bc0ab8415840c06047a80bd418900c470),
(0x5e7737e68c,0x11b4187a0c1b141610c3c45a2290e25770b0a8189c2c4f0623825e055c20b9b0592899b452140ac20),
(0x19bf9bd3c5cd1a26a9ce95611aa46d,0xbe602fb15d40abe4006643d205a10230057d60b5b039d0b08053260c2a0),
(0xbcee6fc4d539d,0x49580f6898120450053aa070457824b9b162882010060063fe053c191b4861e2b1904f00abb8531e02d511688a5e0527c0c2d0615030a453760bb103368aa4812140ac205ef0b14013062b7b0),
(0x179dcdf89aaaf715f,0x93e053c0120c4f0c4bd7018c827804c3262d1148712a4813062b7b062901bcc423a266d12c008a5052140ac20),
(0xbcee6fc4d557b469bd7ebc2ad4,0x301804a8c3c60a76241399e7005ba621921ba09a6c5812296b04b3024b055240c50062901bcc423a266d12c008a5052140ac2059980f28582601eb14aa024f417a243fe04c18adec08ea2c530),
(0x179dcdf89aaaf6f5faf0a35677e46d,0x68c051f003f80a64c4264c1e15d4080cc87a408c015f582d6c06e82a7506100aec415840c5001ff023ec4cda2b13149e811d458a604f80),
(0x5e7737e26aabdabd9ebf5e1,0x5fc0263c484c48c521ed024ac181202d8153aa2f0497362c5503db0870c50080300362a02ec41524036d0629013e017f205ab058c800ac927a03fe05ea0a60c56f6064a05ef81bcc52140ac2008e899b448ea2c530),
(0xbcee6fe738f587ad34695ed9c0,0x29e0127c0786224188c640cda2a920),
(0x4e5587bd2b6637f5e159e9bc95b66af,0x49100cd08fc0211505fa88f000bc42bce0),
(0x2f3b9bf013d5ed5ecad4,0x334049110e140400264c027c8a9d89750079c062c02490130a260300218a9d403c60091049f0b024503e6a7804b3024b0562624f8059980f28580e21ab13168af7c11f62a92062b0986418ae0c1300f58a550127a0475162982f4487fc098315bd81600452826f31485004744cda2c52059e82df415840c500),
(0x5e7737e26aabda35567846d,0x4260ba8101990f4811802beb05ad829d418402bb105610314007fc0b13149e811d458a604f80),
(0x179dcdf809eaf6af6,0x2fe0131e2426246290f6812560c09016c0a9d517824b9b162d014208f6c21c3140200c00d8b20c56130c8315c17620a9201b68314809f006f3108e899b44b002294148502fe40b560b19001592f50582601eb14aa024f408ea2c5305e890ff813062b7b059e82df415840c500),
(0xbceef8091b39cabd95602b047778cc5f1ef4470,0x42605fc018640f6c298f118c90c44d18a46b0321718f6812cc2bfb149580b6058120b7215e892c6400564bd41),
(0xbcee6fc04f57b,0x3c6071231001a49c52440334230c8120c97e62ac5049f0b05800f02a7804b3024b04d6045cb15f58a9d418b80b7f15a10aff418b60c1300f58a3ec52a8093d023a8b14c17f20bd12379893e00b5603fe008e899b45524090a06030260c56f60c52059e82df415840c500),
(0x179dcdfd5e9a76558,0x11d40a7a34ec81b1c92140ac20),
(0xbcee6fc91a55978ead655f2f58,0xc3400d5830200a36458d32838996cc59e2bef05ae8930815240c500),
(0x179dcdf809d5aaf7a57cbd64afe28d,0xacc00ee12ee416a82c5005be82b0816d60c5d0),
(0x179dcdf809da7aad5,0x1678141c119c007105fd8b18015960b56062f81ac003d6273e04aa024f851c840f1047511418164e2937155082a480cda290a04c18adec0386036d062f0055818a40b3d05be82b0818a00c5d0)]
private def learned28 : Array (Nat × Nat) := #[
(0x179dcdf809e77caf9,0x4c200f9c8dc060b93100025100f364b75117a8877096fe2bb905aa0a69c18a001e306048ab1403d624e9153d0317412140078160302df415840966063081ed81524066d1),
(0x19bf78b89a9276ad4257c579e35159,0x3ce01e40975029240353006748fea4be7105c8a4d8181229660),
(0x337ef1713555e9276ad47ac92be2bcf1a,0x175006a603ce004a895902391006d88f9c58c6007924c20a428181229660),
(0x3c5eaf4f592389a3d1a757f,0x16e81da001b629781),
(0xbcee6fd27a559146a350d1e4f978e3c6d1a6d17,0x1b482cb0018621b304100152805ea06e0010002dfc4eca0c091),
(0x2f3b9bf013cef9e38f1b,0x1e240a9403c0017301e7057502bf5035301f8084004bce005c8a4d80ed02c66049201b540086293e10488078c18bc01560629030244d36296b059e8314016820ac504b3019b440f02c0605be8304c18c401eb12748a9e818c207b605490317412140ac20),
(0x337ef178ae009c4d557a49dab51eb2f1a,0x249005fc4672338c19e704f362982115212ea056ea26a6063280da44fea4bce043902cb00e742bec25c60a64c18c82079203c0b01816fa0c0914b301a6c52d606d61),
(0x179dcdf89a95a8f7a0282b6c4e2694,0xf12054a01e000b980f382ba8105789a9816fe0c500),
(0xbcee6fc04f3be,0x15281290478902fc893e40b004ac710950997c18d200c3319a920800f36236915ba8a614579c0b2c06328249007382ac4056581b5400862c67149f0b1a018260c6205a082b1403d628fb15ab013a4461e46d6134d8b02440f02a7a04b58259818c20c5e00ab0180c0f6c01e3049b8aa841524066d14850301818a40b3d05be82b0818a00c5d0),
(0x3c5e2b8027abd4efd5a8f5902809c4afe029,0xe30071203cd8a60850e40b75161b02b200f3822a425d40a4b0581226d611b48acb012cc096b0),
(0xbcee6fc04ead434a8140de457f,0x29018c8a679349f02ec817d806d5214e89da018ca297815ba82f744f3662f51563813e458d60937155082a4818a40c6a0496081e0580c0c09134d8acf416fa0c500187923ec4dac266d10f5893a454f40c5d048502b0806d22b2c04b3025ac179c09851),
(0xf179ce55ea77ed3d7ac92bc8e268f57b45f0d2a57e,0xcf200a4236a92ec802546bd7014e88dbc98ca20db12a01b05016b24b3e25f39209c1718090a0),
(0xf179dfbd648e26f3,0x5ac8036cc172689d1),
(0x78bcefdeb2051,0x5ac80e44d26c490a0),
(0xf178ae009e77ed3d257bc6451f57e,0xf360b8c138c0209c50e4071205f38a60856b20b751),
(0xbcee6fc04ead4,0xc6c063681a989750079c05640b1c006d22b2c0637831b811f62b56036b09a6c58122078153d025ac12cc092c149b8aa841524066d160303148167a0b7d05610314018ba0c6a0),
(0x2738ad569e3de9efe8d4,0xb5405b401ac0078605cb1),
(0x1e2e26a9ce55ea77ead57acc5f1ef557f12b67811aa28d,0x168033c9207483186c1e15d408f48088e231925cd82fac182606b0328f8ab2058dc0b5421dd1302458de05403485007704bd009781),
(0x179f78b9a3404f39cabd4efd5aad3c7acc5f1ef557f,0x71c15b82b1911ed1825c09dc031925cd883c4d5d60c20032d9036c119c04a711a302fec52560ba01639831c80c5845e800ee09500cb02297815ea0a60c56f60b3d05be81b584d8e290a0),
(0x3c5e77f7e18ac8a44056470,0x4c78306842da212c20e088f6816e42b800),
(0x179dcdf809deb228c,0x78902a500bfc0fa0021313ba109d4d6840b9b037d0afac17820b5b05e7031b818ea036501e1889e817f6292b05b40a60856ea2b1902f58ad6418e801eb12748a42811f626d616308b1c418ba0c52059e82df4023a266d163502b0817bc2c500),
(0x179dcdf809deb2029,0xf12054a017f81f400426207f25c6011dc95942c1e115212ea056d60c6f05ac8260856ea2c7400f5893a4521408fb16308b174023a266d136b0af380df42b5b062902cf416fa0c5005cd82f0418dc0c09163b031a815840c710),
(0xbcee6fc04ef59,0xc1404a408dbccf3642f513c30ab244b962beb11e9131dc18dc0c09163b02dd458e801eb147d8ad5809d226d6108e899b452140c52059e82df415840c50062e831a818c22c710),
(0x4a0f3babd33deafe477347b6711ab7e1,0x1534117c0bb4236b89a28015c64fc1),
(0x138941e7757a67bd5fd1aa28f,0x2c0822f8176846d71),
(0x1e339c1379df8233e471,0x4c2019e490d241cb3),
(0x5e7737e027,0xe382b70563223da363d824ac182c2581104b81a7c415c068a163d0111c4c584c7905f590c648b96026d10789abac1684265b249e82ff417de0b5d11340ad648e38046d00f3131e018e20c6a062e82cfc18a40bd414c18adec167a0b7d008e899b455840c500),
(0xbcee6fd1ab57b,0x11d4127a294e24c68acf487a42beb053a8078407fc0ac2062802e8c52ce2c7c0),
(0x5e7737e8d5,0x56a81ac0d67a41eb11e9093a44d8e26d6130e091b456d60c7d04b5884744cda2a92048502b0812ce2bfd14d392e6458f80c500),
(0xbcee6fda76f59,0x162a08f0018300b4c0eca293c236a8261007ce478d033a9acc853be4917060981ac083d624e9136b0a428158409a725cc8b1f018a00c7e0),
(0x5e7737ef58,0x26300856098d149f0a77c94f0091700f080c0088da466d154902ff457322c7c06280201058fc0bb10),
(0x2f3b9bf,0x2cf418a42ad502e5931fc4d8e26d61640031f818a0090a056102a48023a266d1)]
private def learned29 : Array (Nat × Nat) := #[
(0x26762b915938a09a84b0028,0x1be821988a8244f91),
(0xd9d8ae4564d5c26c,0x78e023b92100983c2b9b0),
(0x1be04ced6fc04e4f78ae4564e286f2bf0abd805026a,0xacb03cd91598590425412),
(0x2507acb4ea73bbe06cea676f7e8d4,0x3c700018965e2aed159e8b21017500c8305f002e6c17820b75105c8a4d812f04b30057712754461e46dc26048a4dc52140bc615b4023a08a78049706158b01813b00aa10),
(0x4a0f59df03676b7e8d578bc56405046d,0x1e6c040e28d104c1825a4400c0acb03c702c3c565e2aed159e88f4857d600b915f003080580c090a049b8a54896ea29782),
(0x4a0f5956aef81b3b5bf46abc5e2b2028,0x92b060480d9441720b3d05e092c9417362c860),
(0x2507acab5673bbe06cedefd1aaf17,0x3c70001897f62ba014c18b02416f600b9059e82f04964a0c8315d40b21c126c0aee2187924dc52140aa10),
(0x25078cbd65a7539ddf0367533b7bf,0x6078038c91d0291e16440321411f629d80),
(0x337c25078cbd65a75be0,0xa34033a0afb8191209ee02f181438408e04c31),
(0x45e95aaf16,0x5b5812b891d029971),
(0x931e32f5969d6f849ef7be8ac56fafc179f,0x165017f6298314c401a0006c028d10608030d41816476802f401bcc92944b4a0083098b084e60b750),
(0xacebd65e2f79f57b456093a050cf0809c4ac48c,0x29380e504572600d25748266c9274058f208719cb052c8439320dd986d893060b530),
(0x12845e9eb319d69bd5f6f8005068be7851aa8b2,0x2a18019881404358360f0aea0573603d2061b11d6842682c09159e808e457f60aed0),
(0x941e32f598ce9566afb7c058be78516628d,0x12740066239b108ecd7e02643349a00d1841ce0134129090ee818122ae81),
(0x930518026,0x4ea04b48228091a2492b0),
(0x8ce814162e256248ac68d1919e,0x149013b02fc0086827361069824e8164a29390),
(0x3c6633b7c00282c5e2fd9e1459895891a68c,0x276021a08524445c0bf00227908ec40cc0c91049c82c9457a820c92),
(0x4a0f198bd5675eb2d3a8ceef86af557d,0x24e800cc4736211d9ac6447b46267027702e6c5840013401a303248119c0bd416468039c5920092b05d00b23c191c009c008312ddc13042540264609da00bd00716006300900cdb6490414ff0216484f028631603025500d8e290a06458276013562b6b0),
(0x1264e777c298057b2cf492cf5c,0x55a0005892184e9a46312),
(0x931eb2d3a9cec6777c2f17bdfc565166b17,0x20c06e8360588954cdb64c94049d08c0487e828f305b881f90178a209414b2125f448ee2be0015c1881c51a201b625cd8260c12d22b5305928801804b6090a04a9124d817d40b1b0),
(0x59bbdf04e26ae02c095967a6b5,0x3c4809d8046403f31),
(0x1a7539d69bbdf00a025837b1a44d68029,0x125c0eb44b6815a10aee4534e07da049c897cc82924ba81),
(0x941a7539d69bacddef80509df1bc84b005812b1bd8d22b3d,0x2e70057041be6b3d11e90afac100c07da21311ada884ec2c97064b02f38178209d80),
(0x2507acb4ea73bbe178bb4dd66f7bf8acbdf0de457d,0x2920276049c80fcc56b623f400858326017e001ad15ea0a60c440e0335241001bf8012806c7148502548926c0bea058d82f38178209d80),
(0x273bbe178bacde2b22522369abab7eb3c,0x58701ddc48b423f3013b0852457e001ad15ea0a60c422e068305ed81280527203dd05ad88fd00216093605f502c6c01722c201),
(0x93273bbe178bc5655ec0277ae2cf44da8f3,0x3250060242b835dc11f90035a09522),
(0x4a0f5969d4e777c2f1769bacdef7f1597be2c5804e46d,0xb0e03a189ddc5256268902ab02fc016320c9b013e80570567a23d215d4017cc069c4c9a05f581b6c500c082422831818096e20c9905e0802e458402c0604ec02428126c0bea058d8239c06bc295b0),
(0xad578bc5648e66af,0xf6812560b190604805b40bd620b900e08af7857824b250),
(0x4a0d3a78bc564de4026,0xc86093405f802cf4435a23d215ea0afac12d2053c146892f1812ce2c060),
(0x179d1283c65eb2d3a,0xdb6033d16058201841384beb11e912ea0167a0c1e0576811dc592a2c9c25f00327816e20c99005c8b08057360c9d04c782d200c9e2bea05c0024d816360859157712fb859260c0d05b58212c92140c8b064501574498629d805f08301812a8017e14df02ca055e00c810),
(0xbce8941a7739d8acc56af7ead5,0xb6a032489ac0176004f6060f02e2802a6047715cd828ec51e6401c00b70143c11d449bb0),
(0x5e744a0f1969dce762b2f17,0xc92071805b88910c11862be711b48acb013be207814b582598122e0ca001c0023ec57dc293604821255c580c017e14df02ca055e00c810)]
private def learned30 : Array (Nat × Nat) := #[
(0x1e32f1d49bacdde2cad41352b66f7ef7d,0x1e7017502ac3035302fd413542950004691d1c93de68cd13c082a840684285934aa02478581229660),
(0x3c65a7739d49bacdde2cad4135009d5b37bf,0xa26008d032492dfc577209b605bb01de019440bba16048a5980d36296b0),
(0x2f3a25078cb4ee73b159,0x96e079c12380aea0451c26a605fa81318c11a474722348ad5c88302bee065182ccc07942b61034d8b02453be2b3d003c0a5ac12cc091705c1023a019420c0d059e012b8980c0b8100f902ca055e009bb0),
(0x9422f4f598ced5f6f7c559be00141a2ead4,0x34700814056e4b4a213209a9880cc6c3815d401fc88c94279c021f88b74986c413410738ad840d362c0914ef8acf400f0296b04b30245c17040c060),
(0x179d1283c65eb339d,0xd8016400bb0060f02e280db0015110bb81ac050462af515cd828ec42dc050f0078832940ed005e804d58abc84e2c0240336388c3cd0964863148502bb8532e0ca404dd8255015e00c9f0),
(0x4a04f97acb4ef7c293b78bc56aaf4b1756ad5f404e46d,0x2e0738115b00fa80d4c4b3d05768129c11a42983127c89a001750036014c28b0780db0089d00bb81ac042682823157a8b080535620f10431883180e2c090a0),
(0x941eb2b1768bad66afa6af,0x94e08d215fd8a60c58120b7b009a02cf4186c2b250),
(0x25027cbd65a77be149dbc5e2b557a58bb45d5ab57d,0x5c502ec042ee0ca714118ae6c195000f10),
(0x2b3af5969def85e2eb1756adefd5f26ae,0x93900a490d1844ec0bfb15f802da817722544004a0149c4bfe26eb006c80c284f0c2b6405f0030805736090a0),
(0x2f3a25078cbd662b0ad5,0x17f608ce260480b3c0bfe0983132781e1856f6046c15ab02cf4186c21f50592832a80d6004f6042c8afb85952095400bf0a6f816502c9f017810b0c194c0c81019d0abc00d8e25e803b40212c921409970),
(0x167647135abc7633a57c,0x104c11e605132),
(0x337c4f9acebd677c2b3b8ac345c51a8d457b5efcef86af,0xda4165800c310d9820800dfc00940656015744ec80b2b05eb80b688bfe408635fa8ad7c186c2c1f13638a428132e0c091),
(0x27cef8527655968b8a344d57bf7bd1b504da57d,0x1a38056e46a621320aea0182601b305dc920800dfc00940),
(0x3d677c293b8ac345c4d468f136bd69a386f6,0x3ec05d410b684d4c0764209510b74921409970),
(0x5e75e32f59df0aced27715856a12bc4d57bf,0xa2607f5059581a9885b442a400431b2bc11e6055d15ee8b0cc81b2405d065702eec4f38043f1656813d80c9e285914aa005f8537c0b281578032040d8e2768042592428132e0b5605c101a6c52d607ee14ea8b02452cc09cf0),
(0x179d1283c65eb3158,0x5c06c02738115b00fa80db004f913531304c97500af513ce02e6c130a255d061b12274194ae134138b00900d0c62bee06580302453be2b3d003c0a598122e0b82065581da0135626c71425924280674299706030255015e002f020dc80b0c194c0c810),
(0x1e329378ac91c4d2b57d,0x23480234083029040),
(0xf19acea4ed26f15913880a0d2a258,0xfa810cc4957127c88234530a21db2),
(0x179d78cef8527715925789a95ec02723889c49ee028,0x848048f08210c172463123fa800d0d1e6012a02ae8836497ba26492215132cc17dc2cb20353105f8537c0c8105f680d0016502af00),
(0x2f3af197acef8527715934692bc4d40272389a3c4da4f7,0x91403f9907fc936c49a7208e0a16456fe084825f708234923c24c6349d91c58d26c21bc25d4132d012a8017e14df0320417da034005940abc016ac0bbb1),
(0xf19aceef8526e68d34789b5e2c029,0x48a007fc8fe6485914db1269c97dc211c15bf8038c9090408d22631ad5c527641bc25d4125501776291e1),
(0x2f3a25078cbd655a826d,0x25b00a26664925f709548411a0cb3065901a98996c067034850b2d41776217e14df00bc097da034001618329819020b281578032c400f02c0604ef8a45c18122966034d8a5ac167a0b820),
(0x2f3a25078cbd655a8028,0x9af008e0a45010904b1400421944cce8e091e132492fb84eb0690a1659832c806d22cb4135310d94582a016320bf0a6f805e04bed01a000b0c194c0c8105940b034095c4cb10578025ac00f02c06059e82d58170409df148b8302452cc0cb70),
(0x4a159d146a350d5e0488add6f89ecf1c,0x137400640962123d0acb046d20758208e026bc52280b140),
(0xf19aceef855a97bf379d6f8e2c57d,0x122801ff23f99047056ec2aae45dc91bf80128091704b3025ac10b229540),
(0x1283c66b3bbe149dc5655a8af63579a56f7e6f3,0x1b2012a165c880d08a266cba031888de4509049a2148f08210ca8a00b924b582754581229660),
(0x2f3a25078cbd655a8695,0xd9037f084a852140789015210234579c0cbb032f813d810b22bee16590255002fc29be017812fb4068002c306530320416502af0065882d5817040c0914b301e70596e0cb80),
(0x56777c315935791b4de4dbf,0x16f058d821bccb942914058a024940b6c4b2e0),
(0x27cef84d5e029138ab74afb7bf,0x3c4812900dfc08591),
(0x4f9aceef862b26af01491b5af86f2,0x135405ca32380241017dc0cbe02fd82d10197a0bce0),
(0x179d1283c65eb2ad4,0xb2c01b480fb0014a416f108e021bcd35e2b44165c8a4500bf66034228999fcc99740631142c88de45090473c24d10a4784378208432a2811a4c1724cbf025b9accc0ea02c0104db102bc56fe0cbc065c01e70596e09d5134d8b02456ac0b3d04b5825981704095400bf0a6f816502af001781329819020cb10),
(0xbce8941e32f59,0x655007d44d60046c027b0193c50b22bee100e02e0012084957164583300196202f026530327c12a8017e14df02ca055e00c810)]
private def learned31 : Array (Nat × Nat) := #[
(0x1be13575efcef4af94bd2c6de3a6f3,0x1272086c2038889d817f62b6a05dc89bf8012805d90289826e818402b9b0),
(0xbceef84d5d7bf3bd2be563626c,0x71049c8afec50d84bb9137f010a840ba296702ec81e0c04ec0c1e13b780c2856c80b9b0),
(0xbce8941e33be156a9abaf7ed3b,0xf202fac474a63d224e38acf415da0c040343111609306237f328c10c0451a20bdd002e8025056d20b6a158e8330c19840b2b026b0a0504aba03f1007881dbc0aaa6129018508c3055de0bef05b202c68060006b00475107c8180c017e14df02ca0590201e6264582bc0198204f6042c8a55008d8064f13f70adf8573609cf0),
(0x9bd3d637c2ad578b91b5a788d4,0x10140b0b14da90c00100c48041),
(0xa3337adf0defcab015824b92d44da8b548bcef8a28027,0x13920942037d917f44c90231430ef982549306026a11fa0888848b463fc2),
(0x25078c95600d6026,0xac17a82bf014b48190cd1a24c060),
(0x78cef8673a558adf89b44a46b5,0x77705871073c08b42b5a0),
(0x4a0f199bd6f85e2f7bf9ce9562b7e15824bace8d1c26d,0x7a607ac14050a58c936a4cc6258701f384b502314308b916808cf4298305a9809a844442aea166400ff0998e015c149a02cf447a42ba804e782c4c40162c060),
(0x5e744a0f19df0ab54d5d7bf,0xbf0001590524d7a8293904c18ad6c422e05ad01fe11a0c0066696702f9889d819920beb066282f6c094027da21311a41456262b1a1156829944b8005d5118602bb849862cc4042c8aecc1902095404e782ca043cc4c8b05780330418402b9b0),
(0x78cbd608da0272ac5e7e2fa8f3,0x50008da49052577895ccc3aa498305ea011c80056294a2),
(0x3d637c31582369acc0526f269d1574d1b57a,0x4e0302c57d625a825a10960c03b06bfd05e6817a008da0bce0),
(0x1be12369acc0526f269d1574d1aaf7,0x27018162beb12d412d084b0601d835fe82f3411ce2bce0),
(0x66f9e3317a7ac6f855aa46dbdf09b0052558,0x4181142659a34a8919ccc0c02b4201a31afac0fc2480403a688c00d99a0ccc02f9900cc91802b5b049c8852497e00ccb04928ad5c920044c3138f082d84cd4405c311c82f3803bc2299342292c68565021e6264583080583c29670),
(0x26f4f581361bca37d39f45991acdec68d,0xbe6063b22cd123004ce66b5b0),
(0x2f3af197ac6f855aa46dbdf09b0052af6,0x500120a4573333d1260c16a60bd4011d82fc04292693906678160cd684023905e700418524a2beb01ac111a45294417c348b01c7843e42804039e0a32c8dbc01de11801af7c08da44c215940b22c18402c1e14b38333815e00c810),
(0x3c662f5be156a91b4d660292aeabdc92317d,0x1272014926668afc000b8623b11ac111a456ae4c201),
(0x22f557d01495651ee4978be678633a26b,0x10581ee00582041210be081984588493a139b12fc04c184bd414c188e4c01ce29670),
(0x337d17adf091b48ef57d35980a4ab2af78be2c6673cd3a,0x1981274259e319590be4199a8939166901574420c4be10610089ec53220aef05fd8b05841ce29670),
(0x179d78cbd637c2ad535711def7c26c,0x82c1272013f017c892284dbc079710788b34c169440b6066882f5053062bfb11c98208c982c2aef04e10334001ce227b16670259c04ec0c1e164082bc017360bee0),
(0xf197ac5ef84da029,0x73c05ef82d5c563a4ba82),
(0x2f3a25078cef855aa46d68cac662b8d3912bad600a2d3b,0x35408fe20ea99ef09306042e15768aff49684001110f201d14cadc40f525ec81018d7c4086433bb9146086be08d1060992fcc1634255d00cb09e5c53344afa00788a3a8980c095400bf0a6f816502af00640820dc51fa040c1577827f857be2cc10),
(0xbce8941e33be156a9aba2f8051,0x72f047f10c50cf784983010a0abb450c84bfd246881a8c43bc2b4205f980a64963420111160896784dd02066149d0a6684aba209c008312f8419ac091626408301819160af00025082d8169440e302f502e5455de0b69066a020dc51fa040c14119270817be273c066082fb819940b9b0),
(0x941e3246dbdf45f092e050cf0c674d18558,0xcc093a13979844491fc497d118a18754c36c498305a980778598e042e158d082d815da29340),
(0x941e3246dbdf45f092e257028678633a68c,0xe6c0bd4149d02fc052d2006623219a34490c460e7066c024d0180c0bee0),
(0x66f84a0f19236def805117c57b895c0a0d3a,0x4228039c97d64b9901e912ff4167a0cd902ae88270020c4be106100afb816944aef0),
(0x5e744a0f19df0ab54d5d17c,0x35408fe20ea986d893060b5302170abb457fa4b420008887900e8a6427207a92f64080c6be2043219ddc8a30435f046881ac057e60b1a10cb09e5c41e22cda066b8208c96d209fe15778270817be25ea0071802d80e780b9516030255002fc29be05940abc019020bee066a83350106e2b9b047e8103059940cc10),
(0x5e744a0f1956a91b62faaf712bad62b7cd3b,0x239025f443aa61b624c182d4c085c2aed15fe92d08002221e403a29909c81ea4bd902031a190cd602bb0058d0ae28032c279711ac083c440b801f205940a0dc51fa040c16608240096ae4b6700ca8965c4df02aef005c127f859160af00),
(0x941e3317a8be925c4af15ccf0a2cc0d6558,0x239025f443aa61b624c182d4c089e066a045092764927406e824321b31c12004b572),
(0x5e744a0f19df0ab54d5caf7,0x8ec17a82bf014b48190cd1a240e7066e824d015da2bfd25a102fac01380106266e0302c4eee40b8241192da413fc2aef04e10301819160af005f70335019940837147e810305982090022348b36c18402b9b0),
(0x26f44f7df0bc5c4da55d9be81ac0ad39f58b009d1ed15c,0x2f01e5881b002442360107692d680f7e26db11110302c05ca49b20),
(0x9bd6f85e2e26d9be81ac4ad39f148809e2ba6b5,0x6c003a900bcc11e23cb149588d8048480b7905d08176c07e6645a15ad026c80658095b0),
(0x4a0f198bd3d637c2f17136c5f66fa26b12b015a73e24a,0x1b0025008e9c07bd12cd0057086b4422216700337c0d126643021a1afc01632031a011d8913c9770098315940903052004925137c0abb452680b3d1)]
private def learned32 : Array (Nat × Nat) := #[
(0x179d1283c677c2f17136c5f6af779f69d4df44d6559,0x5000ae66905264800e4c8a7e4ce10083085f0cdbc0196060302bc01982094a2),
(0x3c666f4f58df0bc5c4db1be1359a30ab00273489ace73e256,0x1b0025008e9c07bd12cd0057086b4422215ad090d0cd1261cf2),
(0x78ccde9eb1be178b89b4abb1be1359a30ab00273489234d6739f,0x13500570444427bd222d1a50057422594205e08d80981641fe13bb9338c12b60aed1),
(0x2f3a25078cef855aa6ae,0x222017292d68486861cf24320a54451420106267200c68085c698312d002fc016320ccb06638338812680aed159e88f4857d605ea10f90a0101196430035ef811b499bc092512348a4008df02cdb066a833501994083716100ae6c165028fd02060b30419160af00),
(0x79cef855aa6af38cce76afa55837a8126b82477,0x5c00462817a8931e04fd357e08ef4cd5c469f2),
(0x78ccde9eb04f7df0ab55e2e6af246ce74ab15c1,0x61c0aa8236e13ae812d841da44fd05ab91b6c4bd420b6141210c00cf68497b14671ad7417f22ce604a88a6c805b02aee10f312d9447b4092b058c800ac97a8242e35fd8b024108a2bc12),
(0x1eb06afabeab6c09357a,0x13382d7449dc046d0),
(0x37c2f1738b812673f15d,0xb4e04c788db88f56297c2),
(0x137a7ac6f855aaf179ce8a440560499cfd6fdeb8715,0x1d740aa860ed20c3897a8460067b42481825ec56ba0bf911b70a17c08960b4e057e026c815dc21e62),
(0x3c662f4f5827bef855aa6af246b4ea73a558,0x30e055411b709d74096c20ed227e817a8460069911242996a016ae4900205b09700918a098f067501b6c58160ce900830a284d9d00ce70335110b8c7b40bfb149582e8056320c0905b2880ac908a29b2059408b6043822bc125ea0abb843cc4c8b0),
(0xbcec5e9eb04f7df0ab54d5ed3a2ac8a44056049,0x2aa0061c4eba036e1076912d84db62c0b06748041849fa017c32f5099a88600679634c889214d22c06de067402fec57402c0905b288ec453640b2810e08af0486184aee12618b20403cc4c8b0),
(0xf1927b9abcde6d3a8ced5f6f7c471,0xb3c0066108312bd852742b4a239e00cac88d263e61),
(0x5e762f4f5827bef855aa6af69d15648e0291,0x1ed033b012560c090),
(0x179d78cbd609efbe156a9abc91ad3a,0x59e00330841895ec293a15a511cf00e6c423b326c82c6459dc0ced0186133ac15dc255d12618af84190201e6264582bc017824bd41),
(0x179d1283c677c2ad5,0x234817dc00f10327910c44f2e4bef05ae891b0477a030000fa807c819de098315bd82cf4164a0ce505940abc008182cc10),
(0x5e75eb028d01391deafa759,0xc160073891b40d3e27972),
(0x250df0a2d051a027abe9abef3ead92ae9bc9a34af7,0x88e08a1358e0a76488262bf5128c8978846c04c0b14321839c83fc2777205c1305813fc29b31),
(0x6f855a8027bcf9574de4d1aabdbc5cd6a257,0x28a8181648a3028c9104cd638444714a00a284c6c0486430ff09ddc923409d81),
(0x117adf0ab5004f7be357a34ef3ead92ae9bc8deed1a147abdaaf6558,0x8141146664c34a008e14c6c048a1327c8977c0c6a67e101b809494418664373679817e057ea25e215c1027605812296605e702614532e04ae0),
(0x8bd6f851680278be9bcb3c119f35a9a544e739e,0xd8006520b1c03260104c440a05191),
(0x5e744a0f19df0d5f6f7c6af,0x5df01b00b0b09280463004518b3d409f226a620b19111c4b0620c330be19b7801ce2cf404cb812b808da4cf201b48a614579c0b2c05b0824944432046915ab9165c520046f8159981cf051964750132502bd8177e2af0048d025ac13b02078160302cf417040cf101f30b024481829df148b8259819e00cc10),
(0xdf0b4ec04e26f8ac4e7da3ad16,0x6c0094023d80228c441c09970),
(0x45eb7c2ad4257809ef7d1be1378a3e2b139f,0x3bb8302c01860a2a067b8192818700be805a5018c013b029970),
(0x56777c24af013d5f6f7c273cf03c6ce32257,0x360058e00ca4088e273c161882fcc4a3040e72),
(0x45eab3af58df092bc04e471abedef84da6959cf1bc84e79e0,0x1b002c7006520447139e0af5c17be0b69267c817fc8ffc064c03fa88d00040a0b281),
(0x66fa2f4f5869d89b4d2a28fabd89cf3c2256,0x58608c333261a544470a68a100be0030cd196464a05ef82da4932e04ae0),
(0x19be78cc5e9eb1be169d92bc04e471abedef84da695147d5ee73c6f2,0x2190120048a1039e0a32c97e620e7267d833e809f2298510bf0a6f816502cd50),
(0xcdf3c662f4f58df0ab5095e027abedef84db1be34a89bc51f57b,0x39c10300845067e033e0132e04ae04ec0b02452cc0bbb1),
(0x2f3a25078cef86afb7be,0x21900dd02900249d09cf053b20bf311029039c81704cf805b4827f853662cb2315b191b416780cfd01b4889904d4c4365166a824944f38043f138f0b3d803bc2c810578025ac00f02c06059e82f3c19e203e616048903053be291704b30330417040cf00),
(0xad41351bc8ab005059da4ed5b2f1a,0x1e70175025e2235302fd40fea44132),
(0x179d1283c677c357d,0x1750079c0353012908cbe4b44008a996d84eee0925147e109c059fe0b3302ae89d40458601b9060982c4c57e62bce03bc1b00c49ec05c002ea88c3014ca2859167f02dd8579e0cf106408255015e009d8103c0b018167a0b8204ef8a45c07cc2c0914b3033c008182cc10),
(0xbce8941e33be1,0x4e48144cc5b4409411bf9a0804fea069f12aa90ad80aba22c3061882bb80a304b7f10f31305817fa09b3136f804a417dc2d0001f30b02453be207814b30245c17040cf00603005f8537c0b2815780320408182cc10)]
private def learned33 : Array (Nat × Nat) := #[
(0x78cbd6273a28d69d92beafb7bf,0x85e0c1605f992f7c470008fb1),
(0xbce8941e32ad4,0x28d00ce82d0205770b29000f029d814b303018198202f004f70143859020d010),
(0xcdf6f82afb7be,0x51a019d053dc050e1),
(0x94091b17f0281a388dab19,0xf48167a0ba80576830781094218c1),
(0x941e3337a7ac36755ab57dbdfdf8095e28d,0x11ba0b3d04bf82cbc0d904d0505cd82fac178201cb14e08199c50080bfc05318302451f629690),
(0x4a0f199bd3d61b3aad5abedefefc04af,0x9f8082cc4ec0c1e149c82bd896d222f9116a0199c085e03d8046308c789094642e046701e580f1c06c805fd8ae805a0c047312728af5052d208fd02060975441c608fb1),
(0x3c65eb1be09ceab55e2f7bf013bc75632d19,0x416013f013b03078544c63d8010a010b814880a43049c82bb457fa4b420008897c0185c04d400d5829080d4042d1223988e3c98360aef06100ae6c15ec48c614e10264416ba2bdf15fe0975455dc21e62),
(0x3c65eb157dbdfdf0404ef1d58cc5fe37e68c,0xd5e0905215a1a90093060a43042501e5815da291f2),
(0x19be1283c666f4f58df02b55e2f7e0,0x2d105211306c0600080415f58b41497360bc100e58b02457f6084a12728a60c56f60b3d06848270403562667131688e009a1006c805878a344074e4d0705268301811fa040c1023827b80a1c28fb168202bb843cc42f00),
(0x4de9eb0d9d56ad6fd5b6b198df89584d428d,0x60f02ea048144a1100c08a01005a82300360b1302452a00b0f1),
(0x4a137a7ac36755ab57dadfab6d632b17be0c6fc4ac68d,0x2cf0233805f20bfb16858260c56f60b3d0),
(0x4a0f199bd3d637c139d6ceab55e2f7bfaf0ab6ef82027,0x2b403578260c120a4bd40520123781486079605768b4300668291f2491106ac4c5a2d0802ea8ac3c4d90078e0071823ec55dc21e62),
(0xbce8941e32adb,0x10bc0774029904cc8ae28592029df05d80a6285a1a0a4543c701b20161e2c060023827b80a1c25d51071823ec50582d0a0594086f45a080aee10f31322c1a060af0066080bc01a020c810),
(0x5e744a0f19,0x1fa046e12cb006580916021780f60108a0a5905f591fe0900808dd14ef8a98c18122b3d01d38a5fc12320ba0059783438172a25d5147d8b41015dc21e624ad8322c1a0609ee028708bc01a020cc105940abc019020c060),
(0x5e762faada347ef82f7f57d45a2b55a7137a,0x295c0f6c27f8252482c9c15f00a6905f59201011802b2f05d000bc0019005e305508105c54d0247d10de8a7b80a1c2c810),
(0x179d78c2b6804e68fdf05efeafaad5,0x3430523030ac0da2049b04a5823dc51d0299715368846857800344149b828f0cf842bd516028b44011c8292414ea8b024574005e304f7014385542041715810a9a059020a670),
(0x179d78c2b6895e26a013ef82f7f57d,0x56e04e70132095049750079c019a0b07c879a2bf505f600a8c8bec48c304a8024889424093714600aee8546c0a3935178276056aa2d11053382ba051ba297f04ea8b024574002f002f1827b80a1c2c81055082d04082e2b021),
(0xbcebc615b44af135009f7c17bf,0x146a08e800c802bc855dc4129060783448082e2b021178027b80a1c2c810),
(0x5e75e30ada25789a804fbe0,0x28d00ce82bee0689827b80a1c2c810),
(0x4689aaafa93babd22dc4b8028,0xb80ad801dc26a62),
(0xa3404fbe1acf9bcdf7cd5b,0x262006c02bdc045d001ec175a2c091),
(0x11c6afa28f6ac09c19ed57a,0x52804d0451c071c1),
(0x179d6beb3d95ecf5c,0x2ccc118e43702),
(0xf181355f81a731be3790970da6028,0x50409fe27b03130989904d4c42a32),
(0x1e3179f8df1bc88da6af,0x35202ccc565c05173),
(0xbcebc60d1a68fdf0de7eb3ef1d6be9bc84da029,0x7b048a0af70522009c621470adfc098c608d259e0253053e8665c00fb93460180e2416258e92ea0927a2b960),
(0x1e3179f8df1bc8d2b159,0x59e00234cd3c41900),
(0xbcebc60d1a68fdf0de7eb3ead48df00a5afa6f2,0xd1a03ce0afd41a3625f624600a468145e0b2b0),
(0x2f3ef1dabe9a35f7d9e012991ac8eab5a0288934630f16,0x56c0650616732fa92760494228e801911adac004029f434cb8a47857b829c62),
(0x2f3b79f78e89477c37be346c5ed672f17,0x12d60306211690c00962a052502f5026c008224d18338719be40eee26db132e0a43492aa46d6248502ff853b64c0715fe8ae64539a0af01),
(0xbcede7e37c251df0def8d1b17b,0x1e068f0814c43882be6158a88c1812d608e803df10a3816d60020134f1265c5a3e0910148a0230040f643d12216983305622077c32460abc0537c0ba4057d8a4a853024941130c12e5817dc0bdc14e312e64539a0b2b0),
(0x5e76f3f1be128ef86f7c68d,0x10da090a05ef9265c0e7804180487924f41a400bfd15cc8a73416560bee0)]
private def learned34 : Array (Nat × Nat) := #[
(0x66f84a246fabeab562f82579cf34e56b157a,0xcc093a14311a6dc4346055d10f98041895d600f13),
(0x5e744a246f236def95ab17a,0x2e2805324b9e10cb0874c1a44082324e102f7c4bd4086d25a5102d80e780b9514aa92428131a490f2645824f419020bee0),
(0x179f8df09477c206b8bdcdf4daaf17,0x4fe05f8003b40dd8406c1291017e8c1fa29b003a009bd84df20777136d89970521a4b3a04aa9242813640ba404ed92f30539a0b2b0),
(0x2f3b79f8df09477c37be,0x16d6069e24740a65c5a4807c902f50a39055e02d23049a02e085a420ba405e60a628539a0b2b0),
(0x337c251bdfde7cd18f16,0x2c3c008e0b2a01f699a78181e2b6b14740a65c565e2b821),
(0xcdf0946f7eadb56ac5822b11bf,0x4c6814c816040aee13ca8930c408e48ea1587809c010280b2a0),
(0x179d128defcd19be1,0x5a9802dc507823f1026b0abbc136e40f103c3023a8894e24c3002e8056015dc0129004a094c84aae0aed15cd82c944126472e14931242816800b2b04c6923d496040417069382cc856200d26008e8ae08565e2c810),
(0xbce8946f7e68c,0x1634042f114202bb8408e02f00694021f492a80b02020b8349c16642b1004aa9349817360b8215978ac945902011d1),
(0x4a37bfbcf9a355abbe09ce9e75b3b158,0x45f028408f344e0e2b02114112634473429b020e20ac54426c034323fc11b640f6c297f046008c00c67a62d422169aff4560a099c04e58ae64450a430f14a712df452140aee14cb82a84185e092a1),
(0x17bf9ced5f55b48b5,0x14ce0a580),
(0x179d128defd5abbe0,0x27601c1c038829cb144a0a91c026c06b611a192918094a27f8152bdade45a56094b052602de042b4025824bf82c844f6c2b33058792c9c1780028612010183416042b2a06158303c57022b6b157808940471228e816459268851cc2b322695030bc154205e300610011c019002f00640824a8423a2d290),
(0x128deff7c357d,0x1e5416042b1004c68a65c0a6403ed0),
(0xbce8946f7ead5,0x1e1809860bfd157702e6441264b3215be8a42811d04c0f0696805f8537c07c205d9834b019020d290),
(0x4a37bf346a3537c3158,0x58a823c0060c055703b28ad000ec80b2b016d11824d80626df143e9269c97fa295405cc8ac0816fa290a034e800b8532e0d2d0),
(0x4a37bf346a3537c251601312ddab8f19,0x13920b4012db9155c4410005314781071057cc2b15118301ef88df8211c042412d2415f6291e1599134bc06446b991),
(0x2f3a251bdfef8404cf18,0xf017d400a621c415f308c180f7c42f101940244051b2091405dd02c5012d80b2a020b8a4f456042afb14ec0a5044942232235cc8894053442b322697825ac1a52017e14df028bc1a5c011d1640824a842520d2d0),
(0x179d128deff7c2026,0x23c00aae0b1515a000c1812d847be2194084701a6041ff346c824500ef067f32424121f496920954069882dd8534e494115cc8a760523c225014d10acc89a5e096b0694805f8537c0a2f0697004745902092a1),
(0xbce8946f7fbe1,0x7be05bf812b00cbe42f1042d9964492202698327b00b0c1228085c037e887a057b00bba058a02c0855d829b124e69270c9a64025014d10acc89a5e0d2d04950aff85a520b4b04b58276042fc29be0517834b8023a2c810),
(0x5e744a37bf,0x87d060182550134e4b0205cc886ac082e09cd059512ee845e00d3304ec0b4b81a520c810),
(0x128def95ed17c,0x242810da291e05ef9038c0e780bee0),
(0x5e744a268d57b3c5d672f1d,0x60c0b150116910449360012f03bb89be4118e463124b5822cc91c806e813c4003d49a3f09db25ff0b41097dc0c8106038a4f4521e293a14db8965c5a6a0d34048502554980a090d2),
(0x179d1288098d1af17,0x3af016dc482a0053146c8071057cc2bba01830276052d608e4011b117a80a4a0af805038ac5c16562d3604600b014121a4afb168212fb81902094112169ac44029023f032460a4f4521e2d3505fe8a4a857322d340),
(0x179d1288098d1af1c,0xebc05b7120a8120811b201c4158a8aee8060c09d814b5823900bd40af8046008468819a276104e908a184804023622509149402aa09a905038ac5c16562d04264082f305282242d35888052047e0648c149e8a43c5a6a0bfd119118080532e2d3704950afb81a680b991),
(0x159d0131a35e3515b28b4702f3cad4,0x30600e211ef8825000aa001188bac0cc641d7007a924fc52d60b5514a088c88d73228e204e60a6a816a009ab0),
(0xbce894404c68d,0x1c4007a013b0566201fd02f7906104926010611d40198cc686462a2615823a051d42d390201026ac1a4a861824c092ca8972c0d3800100a688532e2d3704e20ade4485a6b1102460a4f4536e290f12cb8b4d417fa29c6249509a2c5a084bee069a03204173229a11),
(0xbce894404cf1d,0xf1001d0585026dc264809274cf14007d03150998c91d029a21486889f0175c091d060288e60075047881692a26049654468b168212fb81902093404720abc0532a29b712158b48c17042d3404c50af30570a2d3a0),
(0x179d1288099270316,0xb6e06c500008127440d80464008d1033453a42bf1068212fb8126805ea14720abc05a46098a15e60ae085656215505038b4d003a40b0f069d82cbc5a740c810),
(0x2f3a25145a923462f159,0x30340364640220100a4a857dc0d340),
(0x37c2026035cdf4a386db49c3c5eb7f37a,0xdf209b0214a817e8093a244210360119013640bcc1),
(0xbce894404c48d,0x180a0d3e022412434932e0d3d069e0144480e8293403648acac5a084bee049508748161e0b2f16408126044f8015505038abe09a7605ea14720abc05a46098a15e60ae085a740d340),
(0xbce894404cf17,0x6d813600522037c803f4452a06f61232026c80d9e04482602826d4121a4b3a05880341097dc0b2b159380748161e0b2f164082d4c0f1428d114b48b4fc04f8015505038abe09a7605ea14720abc05a46098a15e60ae085a740d340),
(0x5e744a2026,0x2db812080d8a01b6123201488023445d010668934053a42a04020102edc0ba4071c24740a65c529e0d4003c50a34452d22b53069f809f00ec201d200aa82be094900b0f05038acac5a7605ea14720abc05a460b8215978b4e813142bcc168212fb81a680c810)]
private def learned35 : Array (Nat × Nat) := #[
(0xbce89466f537d,0x344004ac930605d010eb00c3489a027a5140d09a0c00be62c225cd82d08043242f6239892728112865d2030682dac549008e811110230016aa0442157c1257017fc299715be92c5c0d922b2b168212fb81902092a159982f000a4a0a0714e6935041a6809b20),
(0xbce894491f57b,0x22500710060d01430a65c56fa452505038a7349a820d340),
(0x5e744a2ad4,0x2b6032a92dfc572e032212508350c058606fd15dd02bb053b0296b04b302e08169609a903a91239856fa46c915958a7349a820d0425f7034d01902092a1),
(0x6f85e38f205bd1451a6cf5827b11ad2fa24a,0x200c08494610180ade44558242d342d0a068061a69831),
(0x2f3a251,0x402dc08c0844d010240a81001aa200b149a8aebc03f222c0209590758103427e62576135140f4a26e1102f9829cd7360b42010c91d4c8e62411a144a1a5641a8425d203068130c4bd42b6b14750a92011c828e816a202f6816100525059981d48940e2b1705e002cac532e28e614d892660939a49c325be935041a084bee069a02ff852542c810),
(0x2f3a02778e092eafaf16,0xd100aea05b8025180010219223e309e944da06354118499340540802d632e90183407da471c24740a65c529e0b2b106a8ac5c0f784b9b05928acf456f6204725878246c4016295902618a3a844e0059715810b43c19020c0606a30292016962aec2),
(0x2f3a02778e092de2f37d,0x13b016c889104692044a89d2c9728257321fa820f817b62b0613418888815f0493d102392c3c1236261710058a564098628ea11380165c56042c81060302e6c164a2b3d15bd8912096562095228e8a5f44f7849b203c4130140d4a48e415a58abb09a1e0d460),
(0x179d013bc7049757d,0x31401b900f4c42d6268333d60ac18101429632156813340f2a05ea26a4002548a3a2d4702d0125f44f7848e415cd82c94567a2b7b102392c3c1236200b14ac8130c51d42b4b1576109c00b2e2b02168783204180c0d460),
(0xbce809de3824b,0x64011d04aee260783524098628ea15a58abb09902027002cb8ac085a1e0d460),
(0x128009e37f59d28b3d6cd6e26d,0x41e800e40f8606701),
(0x278dfd67451a8d428b235deb64f7,0x6d205aa2596020f44dd600390),
(0xbce809de3957c,0x119007a0514a62c8323d00da40eb04d4c05fa880c84f382d4b0085895480254296515bf894bc898c07be1178809f848784044016181a6c522021c0142e010cc17740c09159e82450146b09d814b5825981258291a05c10007c5628096c04740253c02fc26a505790adcc023a202e046d004a4181e0bee164082e3c5656227002cb8ac085a1e0d460),
(0x179d78e2d6051a4f6,0x4a1014310a20c8184d460),
(0x5e7404f1bf238a4ed1b28d77be9458d2a28f,0x197c092c41fb241e916a8053e2d460),
(0x2f3a02778e2b522b2516,0x3ce000c88c7a447a11b280da41a9e06e21306811b48268412a06a60adfc4f7c2b2b13458a6a8181222c306a70259805e80b9110cd81494140e269b159e82e0812d601de115d0a6cc03200d0f06a3026a407da42f025dd0276059020d4d0),
(0x179d013bc715a9159,0x8b00caa0360215b034544d4c46a7168b90da4565809620250813740ea24d500116814941344294f01f6906401a1e0b2b150389a2c57222917034d8acf417040d4604b580bc085860bba04ec0b20407cc2d4e04d483534181229660),
(0x5e748e293b27cbdf4d2a55c,0x197c06be40b42),
(0x2377c2f17adf9bcc4e655d,0x182a08df140c096a00eee01c11),
(0xbced5f411a471347ef85276f17adfabe051e8d9,0x2dfc0f302d52113d8354c03bc2a65207b00a7c445a032414ea8a4f45a1e0d460),
(0x45f5e34ad9abeab504d5be159da4ede2f7bf,0x2d8819fe8795018602994581229660),
(0xbce809de38ad4,0x3ce01788977606de10b10a45888f42365059608da407620d541116814941aaa0bcf022410e344d4a426824cb8354400d222c300dc80bc093aa269b15dd03024567a09d814b582598122e0b820640824f456562a0711380165c56042d0f06a302ccc17800d4d0),
(0x3c72afad3824a91c77c2f179bd24e52b86f3,0x1b740d24220b3233085f412720818120e016a00eee08c0009e08f400ed22af822f50a99480d229d5122411a94965629b20),
(0x3c70922495df0bc5e6f493948a1bc8d5d37d,0xd24034d205f98698c4ec0009244b0932c57e0268922680a4e40d060b5b12d401ddc0a1602220460008f841da03d0028882be087024448235292cac53640b9b0),
(0x94091ab3a3574df0ab05140280948d2226b,0x5ac08b4626a313b0857042922b3d1),
(0x5e7404ef1c238a4ef7c2f17,0x5f305d4097e08d4c093916ac82fc00076201a15b10ac440f2a04330186017a89ab007f525e08355c17b604a011a001120980a06a524ad82cac57a828e412728a3f408182a4806a6801d04016295902618a3a85aac027002cb8ac085a1e0c8106030351813062d4a0),
(0x4a011647a09ac052f38,0xa482e1c43f205d41),
(0xbcebc7092a93bdf0845a6fa51447a24704d6029,0x1a48069a409930d31942c0a220340008d1356c1a8c0b2b1),
(0x2f3a02778e24ef7c37be08b2458a2c26b,0x22180bac27a504d9094a0c884483d22440916804ec2d5c02680aba8140801b235cd8057050342b25159e8acac562e007410058a564098628ea11380165c56042c810603017a851c82d0f017c12bdc48182a4806ab035341a8c0b08061382f5053062d4a0),
(0x179d78e236527671c9be9bd04d4028,0x680011a209e11d4c4d4c43d22),
(0x127671c9beace0d1b37a,0x20e004f0518003400),
(0x5e7404ef1c238a365277be1,0x3c982de44be6242d35cd82ea0568408ff15c389d4c8ba8211a16af8357812722d5d057c12f68161005ea13a8817480c1a03ed238e1265c529e0d5a00348acac51c82a4806a682564098628ea16ab009c00b2e2b02168783518190209d51),
(0xbce809de39be0,0x167a0d1421d38acbc161e40470640830181a1e0d460)]
private def learned36 : Array (Nat × Nat) := #[
(0x179d013bc704d737b,0x110c07a502eb094a0d07a445a013b0aba81ab621b2361380be08ea2060d04cb8aecc8d4a011a13e10af54580a2b6015958af5053062d4a057b8903054900d4d06b082c9450342b1700ae0acf452b204c314750b55804e0059715810b43c1a8c0c810),
(0x4a002778e6f844d737abcfcdf51e826d,0x6c0017983b48244268932d402fc00c6244cb21c09265c06cc2c0d15b490fccd61023cb10ff0116846c0283d111609d000884048815ad0002416562934059e8a6c804440af82),
(0x1e38491abeb4e273a49724aef848e26ae9bd4df5272f17,0x35601aae0bdb0250091208d4a4b2b1),
(0xbcebd60a2ef16,0x3a881c70932e294f0),
(0x9404d6f399bea3d0052695,0x37f80524070e25c20),
(0x2f3a02778e11c44d737d,0x69a0692126808264d4080b0802e901c70834c6d6514cb8a53c0a160d640288801b05acc027606b1808f856562bd412728a3f408182a4806a6801d04016295902618a3a844e0059715810b204180c098316a50358417360b25159e8a6c80f104d6204720b5581a1e0d460),
(0x179d013bc708e226b,0x6ac800ec57e0095b000d0ad885622099703ca810cc061803ed02f51359c164a2b3d15ea0a60c5a940d4d04720a564098628ea16ab009c00b2e2b0216878351819020d610),
(0x179dabeb4e1675be123889a91b337c,0xbe605f625d40a30047a40b6215ad808b4932e0795053288fb40f8405ea25810b43c1a8c09391),
(0x37c337d78bd6fde7229537a1bcc0a002b,0x5a803a0011480aa8200a0),
(0x4a1be19bebc5eb7ef3945a9bd0de628d,0x77703a002060076020d10),
(0xbcebc737c24711354df5270f17,0x3ef81a484a16246614b1085885ad4247f11b2824ac1ad603b105ad91da44eba08c004d901120980a06a526a302cac52722af82),
(0x46ff7c226a9be8458a2937a14a9cdc09002b,0x1f7c0d24250b145c1031408fe23650),
(0x4a00278dfbd637c247113523666fab3849c0458a2937a,0x20f40884074301d80a4ac5ada06e2117b030981684242d13ae82300136409391),
(0x179d013bc708e28d9,0xf2605f315bc8aea0485a6b9b01e902d0811fe2b8713a99175042342d6e05ed02c200c1a071c26b28a65c529e0d6c009e12be09ad2034116b00a39054900d4d04ac8130c51d42d5601380165c56042d0f06a30320400d22d6104ea8acac52722d680),
(0xbce809de38471,0x2fac0db20a6515d981ad80a4a4d6f05e00281c5a9a08e416ab0343c1a8c0d610),
(0x45f492357d9ceef848e17bf,0x504c780f6815f82b1902258870440342bf904cb81e540f6805d511f682dc852560c090),
(0x5e75e38491df091c26faf17,0x15500eba0187107690db852f623da058c8240c09b244b6142f8112c09fa09b20224130140d4a438125958ad9452560c090),
(0x5e7404ef1c,0x11e417c803da008608fac136424fd22258afe40010438d1586101a456300c270223018340e384d6514740a65c529e0d7202f50b5c41716092b05cd8b02418400b6516b80358409862a4804750a3905aac0d4d05ea0a60c5a940b33013802f0016562c8102cb8ac085a1e0d460),
(0x5e75e3b1be56a91c26b5159,0xb1901ed19b3440620663058c00ea0888c069e331512dac51d029a210c80343c09e02b72149580b9097302c0905ea0a60c56f60b3d059282e6c58400d460),
(0xbcecdf77c2d3837a9245e2e8f3,0x112c0cb824fd03c4126c8180a0355326c824f45a1e0d460),
(0x137ddf080ade2e291024cde8ebb5bf,0x55403ae8061c41da436e1481825ec496c285f022581b6c521409b20),
(0x117b9beef8637c6f5015b4e9e2f57b38b8a4409379f,0x10604509b3a452a2465c06bb013f413640ba40),
(0x2f3af1d9beef85a70470,0x131e07ab160c8b0144f102d7701ed02c641aea01c111341265c1ae80bd414c18adec167a016e2592824ac173629c016048308016e42b65149e8b43c1a8c036d13458ae68524a2b550),
(0x9eb3af1714892366b937b348d67ef3d15d48a1bc8d5c02b,0x689028c09ae41156062415ad0a80412720b5b1165114a44d6e23a8210611f9ccb2845db15fd8ae6048482b2c24850255c529809512),
(0x22b448d9bdc57516868c,0x1060165089304aed1),
(0x179d013ef849ef37bacfabd851ab39,0x360006a02620829a261e0),
(0x2f3a027df09c509ef15aacfde7a2ba0503570a344d4f5b,0x6ac01a590bbc89f22ba800b90061053102360110d00ea001a805293),
(0xbcf01415ec6ae1353d68ded9e0,0x2ea005de0172005611d20843403a80),
(0x135cbcf0142b806f257b1ab916826a59c3d69a746f6,0xba8009900f480ef64beb028c8827005944d7d0),
(0xbce809e6fbbe169c3c5c5226f5,0x14f00868163842ca357a0027097d62360217790f488bbe07e106bf01e18daf80d7b059e835e80e86692b16bc82f04179c09fe005e0822c52a240b814a602f5456de0c0515d21272097e009b215a30b5d40ed249a824928ad54166009d516bc035cc06da290a04ad8255c4d162b9a12909260c4b400d460),
(0x2f3c0507ae9bc95ec6ae1353d68b7d9e0,0x2ef014f11f8416384d7d122388868179c0bd70),
(0x179d56ade7ab806f257b3d6b3c268f,0x664040188b280e90409c2615884bc57d6222d36030343c1a8c07863)]
private def learned37 : Array (Nat × Nat) := #[
(0x250bcf0141ebb5c03791ab916868d59c3d69a7468e,0x6bf01f849400a3d204ff02f3817360b3d0),
(0xbce809f7c2ad538a13de2b537b0283d76b806f2146a2d0d1b59f,0x6c005df06c00b5f45b022d8203c31b5f01af60ba424928b5cc180a29fe05e702f04167a0d460),
(0x5e7404fbe169c1c509ef15a246cdec0a0f5dae01bc84a428d,0xb4204e302fac186a02170379027201b060d7a03a19ad54180a2bd51),
(0x2f3a027aceef85a7047138a3c5c52337b,0x22d0280415d4093901ef128000d6e2d7991061133c97d6059422698afec52560b6816c202e6c17820bf0005e0822c52a24355105c0a53017aa2b6f06028ae90924a2d7305aa8242812b6095712909260c4b400d460),
(0x13d5f5eb048d34889ad6728b5,0x3448039c46b4026a0),
(0x13d5f77c31be78bbd6091b37a0282c585e46913571ace73e68c,0x1b001d381280459a03de885709b0c022215ad089d8429229390),
(0x94004f57ddf0c6f95aa4718ac55edeb0491246cdeaf3e8d569d0a3006315d,0x3f08333c46ca027a059e8361c16840106107b82fac17820bce04509afc00bb6259420458a54486aa20b814a60265c12560bfb1),
(0x26fb37a46abd70d1a6f2,0xe1c0bfd14600ad0816b60beb0),
(0x3c766fbbe1238bc5c5226f49bd00aeb7e6f3,0xeba00ed26b521214d22c05a80208826c80db6290a0),
(0x2509beef85e2ef39018d6fc4d6695,0x5a8009101d00164403871),
(0xbce809e6fbbe169c456052228c,0x677008310fe8cb3460600005901d0842863d012d40921401da006c16c5824e41b122d8a036d899705b10042415fd8a4ac180c092515aa809a0927a290a036b1343c0a42498312d0035181afe09b203c41201003e42d8504cb82cc013aa236d16bc035cc0d162b9a1),
(0x4a00279beef85e2f37a1469a32b7e8b5,0x2f06c5981b000ea43cb11b009efc4e8003b010478a6c8126809390),
(0xbce809e6fbbe178b92366f579f69d0a34d195bf,0x59a008308850ccee677711fd1b05805ca070e00ae123005b1a08cd036d8a4f45a1e0d4604928b5cc12140aed1),
(0x27df0c6f9e2eb16359ce7c4dab3b,0x36003a7025008b3407bd1),
(0x5e7404f37ddf0c56052337abcfb4e851a68c,0x3fc036016702ae840444074316c3085705b1e027610830852441ee08a135f801ae84b2840bc14a890d544170294c032e036381272093405928abb45734292516b9809a0927a290a04ad81b58932e0d0f02909260c4b400d460),
(0x26faad5238bc5e6f48d534689a967515d,0x17cc05422ba8146008f4817360b5b05f582f040116294c0),
(0x1283c766fbbe1238bc5cde937a46a8a34d1b5bf,0xe1c0c16246009ddc1ad6641106c481b6c521409b20),
(0x5e7404f37ddf0b4e22b0291,0x1d8032c0b0784ce64ba812cd00f4816840b9b00830afac178208a136c88822c52a2494c032e03648167a0d9006c6007c85008078826c2835fc0d162b9a14928ad54166009d516bc035cc06da29970134124f45a1e0d460),
(0x6f862b002756acde852337d,0x11c80d0f06c990acc96fa09970),
(0x8df2b566f8f18,0x2f50105c91c82b021),
(0x1be1013de73382f19246bc75166257,0x5b02404489440e221b399b4853b440fc12171a4188edc4bf20),
(0x1be127b809d5ab79ccdfb4e7382b17246c6f8d2268c,0x18540c360014034601a8c4868427610a48a0880600299113449b65812720b2515768afc811c84b2b026d0abe8127403d40),
(0xdf0b4e55ab57bcdf9a44dee47778e80ac0b4759,0x6000991119191214c7b42b1900af114e80246219c114009a7c4214075b1),
(0x1be169cab56f399bf346a2cc8eef1d14700ac05205a,0x2c182f380a74046914ed1308041f8231111e192e6c05f2601121de8b66011c84bde11a302d0842cc06e604770afc811d04b810),
(0x15aa68d4599bdd6b068f14700a62f86f2,0x17c807288622033911e1902c457d62bce0),
(0x1be1013b4e55ab9bfce09a35166f1d,0xef402144b9b11ed0308008322d9a058c822909202264516cc80d9412560b6811dd0b65817a823460467009a4894e298315bd82cf4168421660373023b857e40d0f24e18a39091d04b810),
(0xdf0809da72ad5cdfe704d1a8b3,0x7b4092b058c80ee84ef2071f13b708f940d3e2574308502fac80220806059382cac5b360b4214da80598119c03fa3373023b857e40d0f247412e0417a8298315bd82cf4138628e42),
(0x56abc722fb57c,0x352823a091b40c0f0),
(0xabe9bdaf397be34cbc7ab3bbe0,0xac0361895901a0868260),
(0xcdf9a3404f59d46c123c9ec68e,0x1ecc0a5a26c315920adb0567a40250),
(0x471cdfacdc91a8d9abecdeef7f59d3479bcde3915d,0xa5e04a5045481d4c4b5a44ce20d912f68123a0995124d824f813442997109b89a9419022b311),
(0x51ab379bdbd6a6f8256,0xa6816b4582c458e2)]
private def learned38 : Array (Nat × Nat) := #[
(0x146e6fd66e027246a366afad36bdfd676b4268f,0x16b4123a03b030209926846ce4da105e202c140b00273a35be82428123c0da001ce1105c5604277925f5930245856021011480aff017022c811),
(0x9be3c6e3382572ad3c622bdbe0013923567a68c,0x47780cd082b223cd13db09fe08e7c68e4122c1ae0855da2b021),
(0x28d9bdcdf1e3719c57b895cab44b457d457b7c0027,0x1bd411de2c31019a101e0525823cd10f189a5445da476b136c88984d7d62b7f15a10aff41b46053e236e130181330204126048ac0853b40b280),
(0x146e6fd66f7bfacecdee6f88b4,0x1c1160225413fc11ed851c82b27017112e0852104b2a05fe9140c57322da403ca9a02885a24be205858b06c17ea041712fb12c08406a204124ed0126841b42da100a6816005214091e009b824f855f4091d22d68b02456500bc40),
(0x19bfacecded16a8f42ac0944daab39,0x1b604d801488123c072805e6084dc16a6092e24cc024f844d4291d2),
(0x337f59d9bdcdf0ab425124881ade2ef1b,0x1f803bd117e8c9fc69b005f801ca00f62492e224d0af100b00290a0),
(0x9bdcdf116a4f424881aca34050,0x176018315a9887e0436c05fa3),
(0xa3737f59d59bcdee6f88b5df01461670026,0x18301d7907e04a7e049d33c500f184e5029b026d4022bc116e098e15bc0841c44f803a8243e002a0532a2984149d0b69c1338294e24cb8011092c2293403c981488085a498a15e60ae645902234c157408ec009342bc403a1827500eda0b9d03270a39053b400da12c702ca01234216b0),
(0xa3737f7bfaceacde6f737c,0x8640e624b9b144a19e4c4da2075222880a65c51cc2b6c15be936a402d60da605ce81db40c9c24f316968a3905604274301d80276813a8049a106d090bc4b1c091a11a60b69417880ae816048979419022b280),
(0x51b79cacecdf516a25147a2ce2f7eb37,0x7e4058044a5109592de0579808a9013e121f0099c44ec25c80a6544db80983047c886c8469e090815868a6884936085304cb8a538560a25e50),
(0x146e6feb3a251bdf845896a027,0x79807eb318698c2c4db8451014de81b0c50ae489435b60979419022b380),
(0x28dcdfd6766fa8b527a23d16717bf,0x94a0b7810668a2a410f804ce24ca8ae14485a4bcc15cc8b6b017e80dab036882688532e290814a70ac34560a25e506408b05c525423b00),
(0xcdfd6744a3be1,0x73013082b1004970a688009607c80),
(0x337f59d45a8946f7cf17,0x2be80180299522e40ae1457c4042d206d0a6285732295525be8888001a40c81160b885e81b5c092a1),
(0x11c737f59d45a93d04a37be,0x3988367991286b6c15cc82e2445842b8504ac02ca802ec038914d10a3985b5e00d2028a8979419022dae0),
(0x51b9bfacea2d49e8f16,0xc180ebc83f0253f024e99e28040228af03208a2dc0904098e16d402584526807610291010b48a20287c05e60ae6456f0299516d601004173a0bf403fc119385b544dad548e8084057440b0800540a4f8176e0b81142981b440936013714740a65c523c2ae812f2832045234292a16d7036c007600c091),
(0xa3737f59d45a93d0a7319d,0xc180ebc83f0253f024e99e28078c272814d8136a00a440bf401a60b6a88eda021014720ac484150272705740b2045234292a15e60af10160a094e26d803024526802c225cc8adf45b6203b00),
(0x5239bfaceab544a2f179be01ade36b36,0x2910369cc698221015db81b98c8f04c2504770afc819022bcc15be8836852aa4bc40),
(0x28dcdfd6755aa251bdfbc5c0d6f1b,0x13a606e434ed0a55011c8421006d50b6cc0f6c2726306012be815d02dae05828253897c400da12530ac68485e295522f28262856fa2c811),
(0x28dcdfd67516a4f4,0x8380ea096f0099c14c710840516e28e414579ac485b64272704ca8a61052742db404b08a4d0170a22c2258282f305732294e25be8b6c41b600dae01d8030245902291a1),
(0x51b9bfacea2d6f7e251,0x6da026101268072715fe92768460008e4210801268d78800da158282e6452aa494e25be8a65c10a629d222f2824685176058016088b6d417e40c811),
(0x51b9bfacea2d6f7ed39,0x7e0290cd6b629da10159211481b4242f160b02644060008e4260489794123428bb02c00b0445b6a0bf20640894849b6c0ae81),
(0xa3516b7bf9bd9a304ac0563488969270f17,0x5e04f41091087e017880b5a04bf089d84e86214911960245812b60b25149a024e415d4058e3),
(0x146e6feb3a8b5bdf9a30ab6691,0x188c0aca6886304188e08537a0bc4148c08f8884ec2819227a905244e8602f825c38ac20115206d1024d80b185344299714730b6e00ef4455c13449990c0bca0af7136e130181b6c021016db82c945268093904640a1d0072844ce23a41b05881b4058016088b6d4170a2c811),
(0xa3737f59d45adefcd1855b,0x7c400a810fc91d0c184e0b08024d804dc532e291e12659afc05b7200da02f2836d40a424db60574088405b6e0c811),
(0xcdfd674a6f7bf128124491a68c79c094f382516,0x2b28188c4106288634de80e0852302276140c90be09ab620a81321822a40da2013710fc82688532e291e16138256c4bca0c8115928a4d012720bc41),
(0x51b9bfacea2d6f7e68c,0x6228265c0ea4004426dd813cc572a04ce23a41a39c0c704b0513a182f1053a8049a26dd024d0170a2aed157b8960058222db5029092ba04db84c0606db008405b6e0c811),
(0x51b9bfacea2d6f7e55a,0x3d20292118c88c7c1152652f34f112e74532a028b13a99af6813442752239d12e6417122b4215828a3a8485a274305e208104d3a8049a26048a4685b6a021016db8320456b64dbc0),
(0x51b9bfacea2d6f7ef16,0x7a405242319118f822a4ca5e69e225ce8a6540516275331f112e24568420a8121689d0c17b40b0804349126c026e22c614d10a65c523c28e616048979404202db706408ad6c9b78039423c31b05881b40dbd048d0960058222db50),
(0x28dcdfd67516b7bf,0x2f8178800d11582820604e746dbe006d036f416b64dbc01080b6dc190225b011f30b0445b6a0c091),
(0x146e6feb3a8b59bd9a35e2e6f4,0x53003342264883704f6c2826018c9055843986b9904750a610485a204134ea00bbc81b42162040c0034412342db501799acf41b5e4dbf061509ce8d6b64c091),
(0xa3737f59d45acdecd1af17,0x8df02c303054802a2c2b049c02cc41658047821b81245810302c1622c71834810e800da043718c741b800b3f00c0930a84382289d139d1945452342dbf04bc8a75458122b5b2)]
private def learned39 : Array (Nat × Nat) := #[
(0x51b9bfacea2d66f668d,0x22a41032631921ce807a48992229215cc82e244f6c2564021689d0c164e082605ed02c201418878633e418448071229b304d10a3985b8209d516048b2044a2a291a12c00b0445b6a0dbf0),
(0x337f59d7ad5ef95b2f16,0x88001a4074833e41a6cc13442c811),
(0x51b9bfacea2d4d18d7d,0x458011e00368527c258e04ca901ac04400c81157e8145455da26dc2603036bc9b860b8512c00b0445b6a0dbf0),
(0x1ac4a055a0ad12444a6f1b,0x64305f80211c4f6249d60),
(0x28dcdfd67516a68c,0x32182fc00076001a10e6026105b8a074304ea0084051c829da007e090b8cdb8419c0290930180b14086e06d79256c01a44dc306e2024d0170a2aed15740afc81902291a12c00b0445b6a0dbf0),
(0x146e6feb3a8b5,0x67010dc084500bd123908566221006e10ad6c9b8c0dbf048d0b02457e40c811),
(0x471cdf9a377c255a3ac3c5e6f4ad5,0xe4c04da16628abe817d6298405f102d084e4e2b9b05fe82768508a43bd1180023908d8e490a00ce02fc804200c811),
(0xcdf95682b4ad401491b5a38f1b,0x1ee80f38292405d40810c5216093e1),
(0x337e68ddf095682b4f171354579eb893959cab5095e6f2,0x1e401248079c10ce92ea0576c4b6210e6026105b920c2c05fe8afd40d4c0b7f02fb1098493b4029015f98867017e40c811),
(0x8e39bfdf09569e2e6f3,0xe60261045e660413),
(0x337e8b4346ef84ab415a78b89aa2bcf5c3792b5095f37a,0x6e50230043a20c811),
(0x337e8b4346ef84ab415a78b89304d515e7ae1bcaf7cad4,0x1b9405ad1264018bcd27c293f26e6030c400f02b551),
(0x19bfdf08569e2e26a246bd68de4ad557d1ad26faf1b,0x4050275c936a478604031172c57d623d225d4004c80e4c6456226d0a42c15f40b4f1),
(0x238e6fd16868ddf095682b475878b89304d515e246bd69eb97be,0x1e902ea017d60b6210990172c0398091d04750a6105b9c05ea14720872497c409da05cd82ca017820dc816e681be8569e2dcb0),
(0x28dcdfd674d1bbe1,0x3c037305b900daa15d98373c1b9606db12c009b70921c290a059e830181344075b06d7096280f90086e01198195058122bf206408945456f22dc70),
(0x28dcdfd674d1aad427b89a8de515e68d3c61afb7bf,0x91600dc10f80aea08daa4c0713ce01d9497fa2c1f235302dfc17ea026122fb1152c83a205ad16d50894c160a0c8115bc8b71c0d36296b0),
(0xa3737f59d34695695a84f71351bca2bc4af,0x93e049f918bc4566017a06e882e744ade428b11169a76805202c3105f98b74003380bf206408ad544d36296b0),
(0x5588af5efcd5e46d,0x5ce8094c8bc46c1f0),
(0x2389bcef7f5e17af009c51ed7d,0x33405da1053c03e009e22),
(0x471bce6f80ab4ad4379d785ebc4af0138940d6a28f,0x48808c8d2ca241d20a798cd0886e029f1145815bcd73a0dd404960a340894c2bd125a58067017e4017a11598a4fc40826b551),
(0x28dbce6f80ab4ad478b9bcc95e029,0x6d2047a26ea82fd45ba6079c15dd82df402c4296700ce02fc812d603b100bd08acc46e840dc12a5924fc56aa2984102099ce8d13a2c091),
(0x238deff7c06f378bd7840500272468a3cab4ad4,0x2340110404a6120e92f44853e219c00f180a2c17e4096516b99053cc82263342006120600d4c4c15059e824b0522e0b82055082df4132a204135ce8375006e8489d1),
(0xa34de66f70138941a72ad5,0xc16018001db846464bf206879211411c84c091),
(0x238deff7c06f38ad009c4ae55b,0x76e042282fc816040c81143590308484665183),
(0x28dbdfef80de715eaf080a004e8d4,0xda41bae436516ec82060182a0b3d048b82e081bb006d9158280590d812289d136e1301816fa08e60),
(0x146deff7c06f38af5784050027,0xb5a03b0348e8126840826423240c005f45102221016b990e7098280c1c03db0870c5bb0296b16ed02df402c86c09144e8a39817880b050),
(0x2389bcda30f19,0x68783518052047793),
(0x471379b4e37c337c,0xd9d0492829951b2a65ea25aa82c085bb80bfc0),
(0x128124404c8d5df0cdf637e516,0x190c03f20934022112cf44d922a1012248b09c161005032),
(0x11c4de6ad51285e7451a02646aef866faf1c,0x35ac0ed228c004d901120980a008b36b28377814900af825958948495d02b9a1),
(0x2389bcda7179ddf09574050f17,0x81803bb805f44cb8276913c4126c8180a008b349e8b77017f80ddd0),
(0x2389bcda70250bceef85e3a026,0x3a8033199a78cc544b6b14740a688532e2de004ca8aea41270250324ef8259c56aa068d14e608cac8b2e2b0216ee02ff013540be51640824944822043b3)]
private def learned40 : Array (Nat × Nat) := #[
(0x1283c69a7559d8e0456da6d79e37a00a0b7c4f5,0x59e80bbc570a029224ca80d40843403a800830998ccc544ba90),
(0x12800a051cad8,0x365059e80054170a0b310),
(0x12800a09e8b36,0xb3d01b292c941256027621d81122096f20aea0),
(0x47022b779e69b2b6566ef1a,0x663031510ea0938829951),
(0x2389bccb3a0278acd6044e2f1b,0x7101b2c4174032b3),
(0x471379ef85e3a02778b00a2f3cad5,0xde506f1837900dae4de2034688f50939828ea149d0b79806c047e500be8a6a05354000814d70b0ac16f428e8121d99064139a299714d108e2491cc29251),
(0x50f1a59bab648e31c0acede75e2d79e,0x1d6010960369117b08d944d3625ff159e80e5052d60b82017a0198c91d00b50009780ea09bca69ab04ca8b518134429b30),
(0x78e80a1e34b3756c91c4de6f16,0x1a8012a13ac08814051c0b8404880a2e8d228036021b48b4580fca06a621b28a77c582a0b3d04ec0a5ac12cc091705c1004d051d000cc138e0adac0ef8669e26f40265c529e043b30bf0a710527a2741268212fb8082e4b0216878351803d4299511ea10e70d27423041),
(0x3c74050f1a59bab648e26f3,0x75006e8332e1a190c018681804ef8b054122e08e406f02822cdbd20d0425f70105c927a2b0216878351803d423d421ce19044127429951),
(0xf1d2389c51e2f59dacfe7844da06b69c4dec96b79d,0x189015fe0042300689e1cc3aa41bb323f0aee093704355058c89168db0a20bc15010248c8170250e25ea8b0145902095b0),
(0x3c75e34b376bd11c4e28f17bcf09ac4da250,0xb580fcc960a033410690b2401244492526e399348444021ea26f58126051a8291d03c40a39052680b82159e8b0180b6a4984140800b10121c26c211d411dcc8f44493a1),
(0xf17cdfacd804c28d,0xc860bf0049a014b856b6252120b20a49800de2dc715740ade4184a0ba31),
(0xf17cdfacd9e36026,0x1ca000de412014971249896740c061648124ac1bda0c250),
(0x2c595ab57c,0x5f903304d66401901477123a0803e269d160782bf8580e28e70),
(0x1369ad4a2e25b8ade78677e027,0x22d02740039c23a22),
(0x46c1288a3516b35a,0xe6200ac044a180a408820604100410098c460038300f61371c8cf64b89105782c9417362bfe16a30a6c4923c283d25958a7349254295324740a46856fa498a0),
(0x236094737fbe1,0x216044902d10068a664615ec0108417362bfe14d8926105330498a0),
(0x236094451a8b5,0x167607c413810a0981be409e215ce8ae2c4d1a44f12601137c412a64b89105782c9417362b6c127a924e8525429cc14d78a6a816a0099825f903518539a498a0),
(0x46c128ef82b3828d,0x8d40b97030580d200a2047fe10f1805e843a2096514ae0a4fc52582b551474019ec13882b7916f9817e0564a0b9b15fa8adb0539a48e205f903518493c435214d982df497fc24f5249d0a6609314092a1),
(0x23609477c159c,0x288003485bde0638210c8a56052cc2bfb15cc0b7d0093c435214c18ae40015e0b2505cd8aff856d829cd24730a6cc16fa44f5249d0a6609314092a1),
(0x11b04a39bf,0x1cc41128667200bb01b0c5bea092406f902c9057362bfe15b60a68856fa498a0),
(0x8d8251,0x731005602250c0520441030208020928c2b7914740b7cc16aa0b98049f826540d1a238302e2807b083d40df604e60a6a816a0091e15f902734933049b125be9351857fc298a05c4882bc164a0b9b1),
(0xd33be1238c6fd2f628f9cea3549ea516,0xa9c06c911490a37017b40b080),
(0x2366f848e31bf4bd9c50de608d147ce766b8d36,0xa9c029213648974491b80bc30587026d41aa602f3348f016f85bf006d712c30002098560b89105782c9417362df70),
(0x46cdf091c637e97b38a1bcc11aad5147b4f273af17,0x54e036488a4851b805d125870354c0dae2586040302f0c136a044821799a7fd171220af059282e6c5bee09d51),
(0x11b337dbe137b91c4054f1c,0x1b0008b04bbe054e0318883bc05242afd24d409b5c5bf22c2b04740a6cc1bf404c31593823a8402a2b55049c02cc4053c0979149f8265404e0038302e2807a810280d7325958a628171220af059282e6c5bee09d51),
(0xdf091c5e3b79e56ac5744e246c,0x1bce008b217482f0493140b9b1),
(0x9437c247178eb5eef3cad58ce89c5e2c6f3,0x127009df04ca8379d065642e90),
(0x69b3c6daf719d8df1a44de4029,0x58c08e613151255c02604b4c002880f14820a42e3350010020519a43b913f3899ccc2cc67f412a480610d6f220a024e312d6c02e44c1e1012924e45750214925c08a6d0527c49b705ae1266817360bc105e502d0817d60c2b0),
(0x34d9e36d7b8cec6f84b86f2,0x163023984c544957009812d3000a203c5208290b8cc93043de10040a334877227e7121a19d38cfe8225a00c218324970a2aed15750acf456402b5a137190f4844ec2dfe05f582f0417022bca0615826d0527c49b705ae107f811f84bac023b0aedc17e0073615ea0a60c4d0009152),
(0x1a6cf1b6bdc6777c225c,0x4ab823980fce22c60467198a88ff229c015a600144078a410524cf0abc4131e236e215889fd04b8a03da01721afec52560b9815cd8b02418400b65116608cac1bfe0b19039b0af505306268005c08a6d0527c4b5c259b02454924a22701),
(0x46abc6e33a026,0x190c12680bf0059e89cd847a4252125f582ba046562c9014b38ae8c580c09b70)]
private def learned41 : Array (Nat × Nat) := #[
(0x4a425cace94526b628d,0x5bc804c04e8669881),
(0x1a6cf1b8ceef84de425c,0x87905fa08de880e846ef10f100c1496f820c922aa1afec52560e0205d4898a8458c4b4c01d412c2011cc269e33a8823b81b262b1906ca89cd85a1e068d15ea087a842c0098316ffa1a0016d62b8115e5026d0527c49b704cd02454862c2e01061582758124a22701),
(0xabfc67633c8b3acead6cd1848d,0x3ed80c1486f420c92),
(0x34d9e3719d235abea33d35d459d6766b6b37,0x8d40e0602ce046a09260421a410511b9995308d98423114e8925f4437661b624c182d4c1c0809c6143c884c0170229b411380a668122a4e01061583018136e00e114cb8a55c182409ae1),
(0x1a6cf1b8ce91b48d719e9ae8a32b3b35b,0x260c0f7800bb034402de415d40e0500f102df04aa869a505d48a6dc13340b6700ca889c052560bfb1),
(0x34d9e3719ddf09bc851959d,0x500837ad52720934046a0af7816de014d212089e20563227cf14509364c020c41ea13c319d20c1a843e614a892410521408e60163018a89c0c0b6b149f1301816e4098515cd82f0417940b4205f582bd0563825ea12ea9303c570229fe01068b0dc001027bf21b01380c1c020c2b047e109c0536e0b981),
(0x4f15d8ada3cc496f17,0x8d41052099d2),
(0x26bb37d236924916a99c,0x34182ba8132c02ce2),
(0x9400a00279aecdf66b646d346092c924b38,0x2d9026b41bc842aa24c481c0c846a4e09030b8a35049302c060),
(0x158178dc67404f19e9aecdf66b715b9bf91b4d188f3,0x6cc0086883845c1409971704006ecc22e498304e892f500e6c09b704cd02454862c29d6061b82d9c032a22701),
(0x2b02f1b8ce809e33d35d9bea2ce6b715b9bf9450d5c68c,0xf7809302aea10dd11168c192427614c1885244b400bf0058c8382c127209b704cd00c5853ac0b9b0),
(0x34d9e3719d2df22ceb3868e,0xf481bfc0b3d05ef0b83006562c2015cd823fc535c29b70700830ac0458494901380ac70401025ea12ea91efc91f84c0f10bf01cb802c0268d049f12dac5796210510289a6d056b84b811),
(0x1a6cf1b8ce96f851959c,0x2678131e236e215888f681632073615ea0a60c4598232b05c802fac86862e0d05e58841440a26b811615826d056b84b360682117548f7e48fc26078a4f892560bfb1),
(0xd3678dc674b7c28c,0x90a047300350458c07481315107a813802d7855b288cac1c0e4e0e05cc0ac705a08493e22f509754981e2b8114ff00834586e000813df923f084e029b70),
(0x1a6d9be128014004e5be8cf4d74523be19be9bc95ed59f,0x2e140e904a0000f5005349b26cd94206a12410521408e6016302e04581e2beb061582e6c17820bca0),
(0xd368ced675e365be,0x15da09c61702984c016f223b035d4898a85c200b6705a102e6c13fc0beb05e08083446562c3702f50b41098122ae81004097549c1e0b1c13df92e0457940c0f149f126dc04e0299a047e111305c020c2b0),
(0x1a6d19d78d96fcde5be1,0x70180d805c020c2b0),
(0x1a6cf1dbdfb676f3a2568dfde8451a68c,0x1e38126e23ba351f02bb4576e0bca02ea8b03c54d26c2b0),
(0x69b0941e3a0502389a388db7bf6cede744ac28d,0x5bf01a3103608f1c0c1e149b8aea051cc08dd21e9028f4d67a0e1300c088b50582c4a693615800b09478041715810b43c13aa2bca02ea8b03c423a2b811),
(0x37911adb3b5bf56da2cd16e68d,0x49b81e384f0021663),
(0xd368cebc6cb7e6f2,0x18a80ad0c5a8298305778af500a882a40246f02858184a22de13c703221d26e2a3e049c824d01c2a06ef15fd8b8500e92202c251d828f005d82922248f929a4c82e293d1581080305a1e011d12ea887b0008e02f0068202d08173609d5170902fac17820b7205b58ae04576e0bca06078a4f8936e027014cd023f09c020c2b0),
(0x157dcdf2b6d16648d0249c5ce2bbe0,0x1e38119c693711138a65c15f8023712ea8811c05e00d040),
(0x69b4676b3af1b,0xd9506bc1b43c03d42e0031b00a4945c2e098f158c08ac447b40b19039b0af5053062b90005782c9417f6292b05d00ae6c58120c20016608cac1c2c0e110700809c0536e093e25c08af28181e2c2b0),
(0xd3678d3c762b79e108a09ad1e4029,0x3150198c8b706b450614085240d0a6bf00),
(0x34dab3a25001394762b79e128a2cd8d5c028,0x331818a88e1a6ba9022d0379044ec2aea0),
(0x34dab3af1a45b894004ef1d248bc5b3c251408a125566c6f2,0xc54066320f111b34d8502e1913429b8681272078025e082f28129209a21),
(0x69b5675e35be11465e7491b159,0x11fc0e100b7c04d68878848cc262a11748998c9bce47d1021d9b86c07bc40bb135b88020523a0389259c02f68161003a823c40a68851cc260d03a881a78d1dc092b03778a38816d6299515cc0b5e01b2a2925168782f2817022d730648030181a8c0bd41),
(0x28c9bebd70d2868d,0x6b703871107097fa2b7f0),
(0x9becde80ac95c47a02404d6029,0x36e81a48441660bf3),
(0x34dab3af1adf08a32f3a48d,0xe1c022215b490024c4ec2e1e049c8387411fe209d022d89d744b882896111f092804896277702d401b6c536400082602830dc49ca2355337600f9851fa0b1914850364c132e0e1c05ea0aedc1af00d9514928b43c17940b8116b983240180c0d460),
(0x37c2250013cdf44975bf9bd3d704da55d,0x9100895111101a008e1c436015b491efc4eee09b20),
(0xd3adf089422f60279be892d1fb5bf78bcdeaf3e26d,0x15c02f790418430424ad233b98754c628680a257782c2c4e1c0222124419d0053282e20059e8ae6c11fe2b3715bd8a6c80db6290a0)]
private def learned42 : Array (Nat × Nat) := #[
(0x34eb7c317b013cdf44968fd236c571e2f79f7ae09b15f8b39,0x10602f7999dcc95a480a218a1ac2c498a05f3238700b9405422c1e1),
(0x1a75be19cec5ec04f37d125a3f48db5bf8ae3c5e6f579f24909b005255c,0xd2405b233a592e504ae643f5041f02f6c560c26831233888881c44074014ca0a6c80db6290a0),
(0x1a70d3adf0ce76f3a0279be812c4975bf,0x3a581a484c2e25b230058a2544e9a4680257788d804cf4491603df896a01c4602760710802548db6278824d90147452140c0504730233407120c06049e8b43c124a297d14dc11ef09ae60b9b047f8acdc56f62d460),
(0xd3669d09322f60278df092c92046d8aeabd892d37a,0x2c06e446ce211108b1c8d0661d4158301eecc280283e1083095ccc37668a1304a9248c92a2451d14b21265c0d3c202c23c412dac5702297d1),
(0xd38acec67ef3af1d2389c504d715d9bdace33c2f17,0x6f581dcc94020957147f8acdc52680b3d15b782350580c0d460),
(0x1a6d59d78d6f845199be,0x26940d10262a15750198c9bca270d308b8a8100ba409a214cb8b89811a823a8248e82e909c4a01d5223f0a7f8041a2c3700040b890173608ff14dc12cdc4f784b7b14c182d4c1c3e0b3004ea8b5e01b2a292514a4835cc1920093d16030343c1a8c01ea12618adac5702293a14750af28132a2b981),
(0x9412b539c48a009c942f6125a89488da24b,0x2100c50831623d3134199eb0422e45a02),
(0x1be1cdfc5844a055a4ad1451228f17013a2d496a6ae,0x27600a48916897e0018b000d0a2acd7a829831714024e416b62dcb06100ae6c169e2b6214b1920284076295b0),
(0xd368ced6777c228c,0x6816322bd411ed1a60c400a0b7b017980704567a0bc12592838a411a826b716480247413440bc705da82750180c021013e400da00eae086e06d70873019022e27049582e0457940e180),
(0x56aef8451a6afcdf4e75e2e55c,0xdfb023d10d88561c0411344e88ec418122bc12),
(0xd36acebc6b7c228d9bd9abc04ef17,0x5416580586248b0354c4b500e2b049c02cc400104995061b887a801166d8595c08b0ac15d0297914ea8b024578244c316e81ac9411d42bca0),
(0x34d9e35be12389abf37c0278afc5740555bf,0x37e00dae20151598826541712238300f5037dc06862d7320190ac20124a05be01c48b0ac13540b7a147f8130c51d42bca0),
(0xd36df091c4d5f39d013c57e2ba97bbcf0a3c4e2514,0xdf8059589b5c4ea44b8916fe2b7dc11b8034311b10af28185608ff0),
(0xd368ced6777c337b357809c05579c,0x19501cd456f2023004a302ea405de4dfd736b8acf406c026a7149502f2c15e62c2f2717003bc0e3a4015149c024245662099503fa08e0c03d40b81161582f04898628ea15e5026a040102e2d048f0a3985c580dd035928386018122e2a0),
(0x69b4676b3bbe19bd9abc04e02a,0xde505988ade4402a40d13077937f05748443b349288d885ae60bd51717826a040102e2d06158302457824bca06e81ac9411cc291e14d10b8b01c540e180),
(0x34da33b59ddf0cdecd5e027,0x56000a40dc46604122080020928c2b7911d8195384524238302858b5cc965622c833e89ae2448f40df701a1880c857b40be9026e8a58856582e3004d10a4785c580c2b04d502de8581228ff05e09130c5ba06b250715023a85c300bca0),
(0x1a6d19daceef866f66af,0x24e0132a09df00f5024a817aa4c2f21a182e645c6204c316e81a3fc164a0c2b04750b86017940e2a0),
(0x157f69d6f848f339d3bdabf04a2b3712680ceb3ef16,0x83017bcccc6661824c092e5812b241fd1276119f8534429971),
(0x34d9e35be19bd809b37d79c,0x3fa05a123a69042c4df22a2904da8308c13604955258802808d2140e3303151014c538821c415f30ac5456f220f4021698d0c93c2292a157d8a77c8e3a4bfd14e3124e012122b85059882654019401ea05c08b0ac13682b9914d08930c51d42bca0),
(0xd36148cdec04d79d,0x184e0d6510fc8a8088c86693404258acf44a682c1115080940c8a424bd516028b51816d62c2b0),
(0x159ddf08a356719bf,0x12601b8e0dd01),
(0x34d9e35be1148cdef37c026,0x1c680e350),
(0x1a6d19ddf091c48db39d6bda5eef3c27159b8940d1f15d,0x1712035321a189e4c961005be00041251852b20dfd704592f2817d64c2b0),
(0x69b4676b3bbe19bdde7166e250,0x2a701b2445242b2b146e01744882269d4036b8af0c0eee251821779378c536a081800b100bccd846091e071c02fac804a2b3d061583024573604c314750af281c6e0ae811c181fd056620b85038e9242457022bbb10b90265403d40e36048e838a81c300e320),
(0x34da33b59ddf0cdeef38b37,0x9580343245a9ae24112863532302091040f26400821750251852b20bd804d10a47853c2231624e6926c496fa492a171c830ac17360e3202618a3a857940383015f0abb051f20e3705740acc4132a01ea071b024741c540e180),
(0x34dab3bbe1238cdec04e97b346a2d48ea251,0x5601cc48052089433020910400104026311802e244d92242d160102cac523c29e114e6926c496fa492a1),
(0x1be1238ce7404e97b34689b4d6a8b527ac57637e514,0x1490153897b406c9105e12e2448b4042d1),
(0x34da33bbe1238cdee73a0276bda5eef3c68d04689b66fe6b545a89426b515d,0x39a808c0065422ef200408d804d4e25be25e582bcc56102e3c05958b7f5c1164bca05dd8ad6c967a04881),
(0x1a6d19daceef866f779c,0x15380d9222921595891680ba2441134ea02f0c0eee25182177926d41030016201799b08c123c0e3d05d481220567a0e3b05ad9119c56f20aea071d02eec4e3a4172049c02424570a099503fa08e0c03d40b8116048ae6c1c6404c314750af281c6e0e36048e82ba05c540e180),
(0x1a6d19daceef866f68b5,0xa0005f582e141bfa099501d40198ccc54470d35c38aea40e8603b0106882f2818560b9b07190351817aa29a214a48183417484bda03a88265c56d6200811c4924945ae608e616c2938f812f229d516048ae045c6e0e36048e82ba05c540e180),
(0x34da33bbe12388941e2cf1dbcf09a84e2ad8,0x2fac004a2dfd059882ccc57940c2b0),
(0xd368ced6777c337b,0x280017d6043b15a28b7959c800bbb109902cf40f26449805bc8b8fc0010238925d211d44124a29a214cb8a3985ae60d8526a3038f81c6e0e3605cd838c8123a097915b58ae0458560e1805740a75458122e2a0)]
private def learned43 : Array (Nat × Nat) := #[
(0x1a6dbe114891c66f4f1d,0x77702658197057e02a0233219a4d0167a23d215f581d001bc2c50324b38b651132e069e16ca8a49456d62bca0615826c80f10493d16878351804204b811),
(0x34e37c229179cde7e2fb17b78e13d51e6f17,0x3a0017a84eee2795232e0840cc99606a52),
(0x69b6f86f3a4918df8099eb0f16,0x5ea06ef10fb49aca299715c08b03c58560d460),
(0x69b4676b3bbe1,0x6ef82fac9ad203d2259e824d04c864bf007218b910048a250325e30259c52b20a4805038b5cc56562e42049e8ac084a4244c3168783518190207882108126c81c820c0915740b8a817022c0f1615823a85c300bca0),
(0x34dab3af1adf00941e38026,0xa10059e825f809300daa048e82de444202dc7064088348408e29581587824e0523229df06480ae0458560c060),
(0xf1a59c11c516915fce080a48daf17,0xefa06fa21e399decc264206225d40af3805a2290e24c981ce840f24b791),
(0xd36acebc6b7c025078e4df451ad7c,0x12940ba84b9315c392ea082640793245481b44093609a214cb8b91c173603d2047f8b688051604ce25828a65441a42b9d060788aa098040c09136e1301816f22b3d024c0371c03d8291d01080b5cc9c8c0b811),
(0x69b5675a7425078e5e7337f37d146b5f4d1f7bf,0x5408f446d723c9887a406a60959014908c7c06322bda04549926c1344299715c48a1740a5e673a21a18a788960a297e06078b02456f22dc705988256017d64c2b0),
(0x2afb59ddf05e708e26f3bdf0458d32049,0x36780dc4685d3),
(0x2356b3ad3a1284efc04f9bf8adbcf5e7628f,0x8a9040c98c64873a01e9246e01b5c561001120),
(0x69b5675a75be01283c7004e28d46c1a3ef7d15b,0x8a9029798c6492964959131108d4c4f26447a100a8392c1c94029212648ae2446862bda0584005d802240c0f13db0ac9c17940c0915bc8b71c03d82beb261581590104c0d732),
(0x567677f9bf146a5f5e2e04859dbd78d3202b,0xe4821d04c4409162284111e85658298b2),
(0x567737e08d379bc5c4e655b,0x182a08df140c0a1d001b401c11),
(0x2356b3a2509df809f37f37b146a36011a6f34bebc5ebc2699,0x19a00a60065824c9146e00c7493a80e4e036b89618002a2e4d04bc8a75452b603b1059f81be85854273a36e380dd0913a2c091),
(0x69b5675e35be01283c726fa28d,0x1502c312cb01c9c296204ea12bcc46860b89072782c1c4e7469a20726020981c920beb22491009452c029380598825601c900b3d04bc8926013aa2dc706048b0ac11d427b6159382f2803d8291d01080b5cc9c8c0b811),
(0x2b8af91cde2e6f3,0x5aa0bde158c8ac9407b46b9b1228030800382273a0),
(0x159d01392d73829148afbc5c8da8f3,0x18b00211ae4846362775334198ad0c32e411724c182f500c10079e01dc0a4488ea4295b0),
(0x15ab59d78d094004e4b5015a2d738291428a457c8e6f17,0xefa03e430c592ba848b46276135c9a60c4292208022d002fc016320e52049c824d017360b5b15e0839440ea422d114871264c00f2495b0),
(0x2509bedefc22d1e147a1a4405226b,0x25282e4c5ab601490),
(0x9bea2d51b37bf8f091c4de868d,0x12940ea6252f25a10ad6c885a297e0),
(0x8ced6744a0027cdfcdef3837bf28a1458d5c68c248923566c028,0xdbb01f112bdc462c4c11122d0379044ec2aea0),
(0x119dace894004f9bf9bdcdf516b9c1bdf945862c1168f09ab8d18291,0x8bd025282fc05ab60e54272b006c8d3062ba202d00148492fc09390),
(0x278f0924d1e6f1f,0x1306011705ea02064517a09180),
(0x34da33b59d1283c726fa46d,0xc4606d034701977840262520316b1a60c17a80c2721f588c2c494a29bd072c02c645cae0e5505ed0281000644c2014d502de843d8228b024d80fdc10a606d104cb8b03c515209a217298263c130c0b0514bf02d9801a42958135b8a4ac11a8291d01080ae04580c0bca02671265457302e5006b9939181c8a0e180),
(0x26fb7bf08b4784e6e049,0xe880be413c5911e4931e09860),
(0x9bea2d51b37bf28b4784d1a471,0x1caa0bda0),
(0x1a6d19dace8941e3937d,0xfac0f9443da35b28b96c1cb40b1f05ef0ae2c164a0b9b172c822a40da2049b03540a688532e291e172980a68531e0b0514bf02d98130c00d211458133892b02995135b8a4ac17302e5005e50303c4e0429af14d502de843d828d4148e808405ae64e46072282e045c300c060),
(0x2afb19dace894337f37b79cdefd1e6470,0x490013645306299705bd808dc567a0b181592816c005340b9b105f01f2818400b651),
(0x9426f737c45a8a40e3468d,0x45405c425ea090941306219f25bd81070567a0bc40),
(0x8ced6756b19bf9bd92d66f86b51481ab84d648d,0x2688022428963584082fc0132271501c911b50441664e513ee021d008ba218301e100e2c44ec04251004917104454207415ea0af1016322b9b0),
(0x157d8ced6756b0250acf809f37f37b25acdf2f7e6b545ab5eb382290,0x1164172803a822d9026705bc847150489092684bd2499702c288fdc456843dd350218c6c0bc204e80125003a80d1027bc24c18397c0c2e2b9b049c82c945cbc029a14ea8b97416322bc40),
(0x4a137b9be12544d655a,0x1f801c398f0889342bc40)]
private def learned44 : Array (Nat × Nat) := #[
(0xf1a9bdcdf052203113589580acf17,0x1f80591089c4824444cb2),
(0x55f633b59d78d094004f9bf9bdcdf2f7f9c1148c784d5c68c,0x117a06c3013881de843f02685372b02ce003646b0803688126c132e2e6202429a1d001b40e61049c814848848292b06e3996b400e8298312d002350523a0c060),
(0x2afb19dcdfcdee6f97bf015a2dd1b247534680a452b159,0x1c541170488f261301f70568420c501910ac200da2049b0),
(0xabec676b3af1a128009f37f37b9be5efd16f9c146c8a463c26ae,0x5e9038a8a1d048cc245200b10a65c1cc8000a02128067c84ec041c15ad909e81cc60881114d0985c58402b7e15cd82350580c0bc404958371ccb5a091d0),
(0x2b3b37b79c80af3822913798a55e2e056,0xb9a024b11ed02180017c088102aa08028522c04521),
(0x567737f37b9be00af38229137980a452af17,0x17a408fe271511d88119856ca00be11690a40c8aa8049a143a0b99802c42bc40),
(0x2afb19dacee6fe6f737cbdf80ad16f9c146c8a463c268d3479bcc052295,0xbd80a2026e2329792d940f94229a123f82c601cc886d1011b8265c5cce0bc40),
(0x1a6d19dace8941e391e1,0x4ea839740534027100cf810945cd00365020e0acf4178248ff05928399417940bc4049581bbc5b8e628b073001338932a2b9d0327096b402d605ea272e02350523a0c0601080ae0443d82d732723039140c544c0204710386016d62c0f1),
(0xd368ced6744a0f1c,0x3e203ee09550418a0425013891e7853260c0a14ce10ea0532e010722008b9a40a424e600267124ac132a2dc735ce816b402d607f82327097a897880e5c046a0a474042021ec16b9939180c544c0205c08b03c527428e2070c02dac5c8a0c060),
(0x34da33b59d1284df26f6295,0xbc1073283998c20e29a201d41044858144b0810628b98010e807dc03151126807c40ba902aa0af28181e293a15e2017a892a00c1c03db0870c5cd408d410b5813388516099515ce819385702292b03778a38816d62c9006e3996b4123a0e1800f609f089c8a0c060),
(0x1a6d19dace89426f937b,0x1cc009e502908841c91bc0a0d2138810945cd60c9006e39933883d825ad00b5823504f84491d06078a4e851c40b6b1603039a80bd4499515ce819385c300c1c03db0870c57022e450),
(0x55f5e3b7c1adfc6fd5b77a16cec5ec04e8f3,0xb50062a4aef116f08ad0d7360964249b8a60c164a299705ea02f7808022a40246f00b84141a491f2),
(0x1b544a15bf8df957c0a137abd0b6762fa8f27ac2c5cd5c68c,0xa16049c824d015da2c251),
(0x34d84a0f1dbdfc6fe6f4d9d013a3c9e2e6ae,0xe1405fd8285402cc4a3d373702d0817d60a1206100adf857360bb705e50248892a0002c25810ac640dac4d0f010812e044f1c093712ea8b03c54d26c2b0),
(0x1a6dbe01283c76f7f1bf9bd009d1e4f17,0x1c2e03da05fd8a4ac1812098f11ce0284883822bc1273782f28181e2a6936158011c1902021025c08a60c4b400b190),
(0x69b3c76f7f1bfbcede85b3af16,0x58c01118147a4a3e14cb8a39856d62bb705e5030ac0baa2c0f1),
(0xd36df00941e3b7bfbe0c6fe6f4027,0x1ce00e6d02ea8b03c54d26c2b049e8b43c1ce200470640800b084204b811),
(0xd368ced6744a137c,0x11bc0e6e429092cf455d023ce15088b24053142967173901e38126e26d6273882c08408e0d0f0640800b084204e6c04a80248894d26c1c03db09754438627f822f512e04576e0c0f161583914180c0e6a0),
(0x1a6dbe01283c766fb37a,0x622824d01ce40a3d04c7839c4148a841715828a618008e0d0400e800db45902002c23c41084096d62b8115e50303c58560b950),
(0xd36acec67f7c025078ecded670026,0x59e8126014222dc701ea087b05c6a0ae816480a59c58560c060),
(0xad5acebc69e3ab388dfe6fc05228d,0x1c8e04ce2615026544df4417225cd81d1c48266bc105bc88e705b8e0c091640884c8575029500),
(0x1a6d59d78d6f804a0f1d9bec6ff37e68d,0x4c300348531e22201506126544d6e2b98173b02844167a0bca0615824741ce80c811),
(0xd36acebc6b7c025078ecdf637f9bf,0x14080a0511fb8126c132e2e5305828a5f816cc00d214958133884402b7e16e39a65457360498149c82e14564a2e7706408af28181e28d4160302540107a2e75048e839d0127429490),
(0x69b5675e35be01283c766fb1bf,0xa3c04c7827b8130c05d510f601438408e0d04073c02f28181e2e740),
(0x69b4676b3a250,0x1a0804172269139e4172a0e7307350303c5c300e450),
(0xd368cfb4e84a39bfbcf2360d1ad9d,0x29819f817cc2a6a407a0265c4926034324a70841c97322959061502de016d8026d258792c90185609b4157d8a78444202d4615c08a4a8565403d41),
(0xd36aceb4e84a2f1c9df9df51b068d59b9dede2c026,0x11520b78018c9252c92b2221210fe893b08cfc205310e20af9841e8034324d08ae64585609b4157d8a78444202d4615c08a4a8532e29a21),
(0x34dab3ad3a128e6fde393bf3bea5f51b068d246acdcef6f16,0xd0c17120d9f031110af85296089435760adb05cf8079320bb000805344299716078b0ac1bee29e111080b5185702292a1),
(0x69b5675a74251cdfbc7277f79e3bea5f51b068d246a2d27039e0,0xd9c045f237d0aff4560e2c2a15cc8a53896fa290a073e8124c020c2b791),
(0x2356b3a251cdf9450efa8d8346a2d1678f17,0xe5008ac04d810710562a20f4037d0884806864c2a14d08ae64529c4b7d1),
(0x1df4d1ab3759e01ac62c026,0x27600848038829a11),
(0x34dab3b19f69d6f804a37be,0xf6602be144a1abb05d00067e10298af984a5a20f401a192e240c44479320bb0008053442997173f8252c0d862b7810838b9f81cf60b7912491371c12c028f905cc02e14166209580413005c001a406c006078b0ac13682afb16fb8a78444202b81149509ed8564e0b2a01ea087b05a8c2bca0)]
private def learned45 : Array (Nat × Nat) := #[
(0x2356b3ad3a128e6fca28f1cbdfc56c62cad8,0x4ec00fe8071052b200f402ee00c64468648a934d08ae6456f22b7805b60371c13c44b9805c282cc4173a2d461),
(0x11b4a30b7c01391ac93068d,0x68101f78abb047e067e61),
(0x69b5675e34251cdfdefca3137d,0x958260c069e01b2124c0ba0c058021f905d78afd0526a4857318581fac872c462313310817cc14e689435a102f300ea640cd236189440494a29bd05bc0a2a410f8028b0267126545d040b3804e90af680da20853024d82688532e294e15828b03c585608ea15e502ff85bee291d04f0888405a8c2b8114950aca807a8293a1),
(0x55f6b3a251cdfdefcd6a027,0x7eb01858988c50ae405f35fa02250d6700793336881d488d86251014de8265c51cc2b6c15be924a85a8c2df71),
(0x2afb19dace894737f37bbdfbce4d6a02b25a89b44aa539,0x2740281001d403f700048a65c48484b3a2029804808c820728010080f1815f62df71),
(0x34da33b59d,0x94e04ce1265c07502401108392de0131c48b714579ba180f142276113e0324092ce2bcc1742821f012560b7414ca8b71cd73a05ad00b581fe08c9c2bc40742013cc5d02036224f08a47411b0021010f60b7dc5a8c292a173d0391411d4293a170c02e0457940c0f1),
(0x157d8cede726b737bbdfb56862c51408a094492224d,0x12080ec20da802880929496f02107132b919040c5660ad00668aeb810f80995149a02e14485a4bcc15cc89e2850ae293a15bc82fd01388093e060c002a05254249c2),
(0x46766b737bcdf8c5822c2511264df0db2f580358144dba46f,0xc2800dc11274c1762201136e1190459202482044a0a2bc0ec20b7904e2024f80150292a1),
(0xd368cedefc4a337c,0x5b805ac084accfd86983018692250d7980e89045b826385b50008314b08a4d0085a4b42061311440537a087c014582de0532a240105ce81fe08c9c23ed35bc8306009e240a814950919c5d10068804cf813a0540803f705fa02ba813880df7159c01b441610049b04298265c526e05d5126f02730527c049c24d502de844202b81133d89a2c9d0e0c0f1),
(0xabede726b77bf78d145822c47112892466fa027,0x2dc02d60425667ec34c180c3481062e5b114582654573a051014de8278811ee289435b60ade413880b380),
(0x69b4676f7e251,0xc8200ad000081274575c0c28043e006e0932a20bb149a02e144db8442d26480af3057322e8b074503a200d10099f02740a81001502df7149508840570229cc14d502de847ee0aea05bc82fd01388093e05840126c17e20853059c01b4416ca0baa114d0ac60046e0997149b8175449bc049c23459303c4cf62e870),
(0x119dbce4d6ef7ed5a28b04588e22509bea3d092251b,0x72a009d803f209390592892945cb628bd20838995c8e4a65b805be08a2c018a6995149582e604e86445a23ee002a012742aea0584002ec530627bc05bc82710127c049c2),
(0x9addefe33ed5a28b22d48e22509be94691b268d,0x8fe0b7c027889c9441762c26032b8a60c50ba0b42108392dec16b6442d172d92cf4161004a502ea124ac07604c0e2),
(0x4676f3935bbdfb568a2c91623889426fa51a,0xf7809830344001d0133e01b812740b0a05408038735cd824e4164a2e8e014582654573023b02607124e855d40b7905fa02710127c049c2),
(0x8cede726b77bf6ad145922c11623889426fa46d,0x3a340d10099f02740a81015d40bf404e2024f809384e8f0),
(0x4676f3935bbdfb568a2c71648b04584a137d,0x4900260c5d1a2b7b058f82cf417bc2b2505cd8ba401d1e0b6505d508a685630049c2),
(0x36ac6766f79bf48b1ad516a4b528a1c6a6f851b,0x42a81c5449d02099350200698c4ec0b9b049c823fc4838009d00cf89094418a692b03a1911688fb800a80),
(0x233b35bcdfa458a281141282364a3446d,0x30a003704685305d8a4e41306242d23de02d080d100c2624cf813c489d02467150202ba816f20bf406f2130389388093e0),
(0x34da33b7bf,0x51002979086457824b9b1749812789d24028b04ca89004173a07f823270ba441d180b6505d508a6856700b18058402fd016f20aea036880fdc046e049b003d0a7101398299714a7824f8126e049c22ea8aedc179409aa05bd093780cf62210134593a1c181e2b811),
(0xad59ad8940a359bfdf084688e26af,0x22480c8c22a03164191fc16f801b8205d8a60c56f604f1159e82e2c17824b2505ba0ae60525603b025bc8271013ac2c0e2),
(0xd368ce8940a2851a,0x342830a0127201b82216902ec56840983161311ef009e2468802338ae6c1d2a0b6504cf82f241754221f021080da001a4428b01100a654573023b025bc82ba80d1a4de424e202730581c49d615e5026a816f4268b2607899ec5d0e0e940),
(0x8cede726b77be28a146cd5d9bf,0x2e40995022d1088015d400d204e201af0c150093e0),
(0xd368ce8940a286ae,0xf481bfc0b3d05ef0abb41c1a4e1615f5824944656227014e611a3403d40d04274b8308057360c2b04d502de84d164c0f133d8ba1c1d280e960),
(0xd368ce9bcc04f9be,0x383c06c04c09070000cac1398468d00f50341093540b7a134593a1c181e2e940),
(0x69b46744a0514,0x1730099503a19088016f200d204e201af0d27c0e99018b0a62806c42bc1274c03a581794068b2607899ec5d0e0e940),
(0x56bc676f3935bbdf0940a3659d0291bcc4d59bf,0xf880244257e80ca845de470213538a6bc41a2055c11ce1269853be23b016048a4e017300995011002de4104c00d204e201af0d27c04d21),
(0x69b46744a0026,0x1a40220135e1a6544d1a493814e60a77c1c024c2b04d502de84d164e8706078ba50174c2e9a0),
(0x27a895f37cd3879cd5f6b7f7be,0x3bb81d001a0845ea1),
(0x2304a04f5248b4ea2b88f312bc5822b179d,0x2c3c008e08de23ca9905c5d3a065c157709e20936408e4149e8ac0849862c05068783204122e29191),
(0x1302304a051a,0x48e80840493048e416e3808ec83d448d8074f006b4c20664cb05f80a808cc86693402da92cf44f444a101474114f05d38699514750a61053ac2ba6048b8a4e0578c0503229092ba059202c060),
(0x1302304a179d,0xe9e00819932c17e02a0233219a4d0167a23d210c81187051d048ea174e1b8048098259714720ac085a1e0b9914b38a45c578c0503229092ba059202c060),
(0x260460941a70f1a,0x12601b8e0b3d12da90f484f44461c1474107a89d38691d04ca8a61057322967148b8a4e059202c0600260af1804202ea00)]
private def learned46 : Array (Nat × Nat) := #[
(0x34e233917f2ad895e2b59be,0x6b301f0184148e5c2bd60),
(0x1489245a70f1b8ce3c61e2e8f3,0x99808b0143589fe08bd44bd3106d13a880a5c64cb02cc99ec416042b9c1),
(0x4c08c12834e1e30f17,0x2c140b5a40d216e3837400418406f239d18590d7d6423c31f890f4882cc6560359e824d04c864bf0075182e6457462967149c0a6644a424ae816480b01804202ea007008ba8400982bc60),
(0x13d62bad36cdfc6804b7be1,0x402fe88d5a461b1),
(0x2b64923159ac0a3cef7dbe0,0x46f025608f3e00d20),
(0x995b225024dbc6e2bb15969b4d6f37e8f3,0x64302e1024d018500b5b11461023c56f20347205d12ef856a200081752893684bc026ad2753008e0c37c659932819148495d02c90160302be8181e29ae10be8a698574629671),
(0x260460941a70f16,0xc3600d2205d0168809366beb2584088f0c7a44a1022b01acf41268264325f803a9c02fa29a612b3899ec53682c0f109b923a0532e291e15cc8ae8c52ce2917149c0a6644cc0295f074f81b7099202c0607008ba8400982bc60),
(0x1302304a0d38,0x934059e8990c87a42bf005f581c7c4ef22ea4175400a4040982bfc05d18a59c578c052125740b240580c0ea00),
(0x12444b77a0479c5eb37fbe1,0x4e482290c7ca461b1),
(0x98118250,0x19c8298d8f6c017a175502e54403049d30001908ecce3e654415f80990ccaf6662033690a4d000b043ba00b30929c4dcc08ee10ce0a3a0912208e425c083aa417e40ea0029092ba051a24c90160302e64522e29991),
(0x8dead9128b4e1e2f9be,0x2918046009860bd607511a6ec536e499520f502e705624229015fe0351852aa49262),
(0x260464dee2bd1608ae55f737ef1a,0x22bc1d0c08b703c50a6385920492b05ba085ac1b54cbc405bc0ac14020e20d2123c089f00750487c011008730dd0e44de248e826545308293a15e60a4e05a8c227611b11278452542eab04c50a45c52ce299c1),
(0xd3878c23cde2e29712bc56b37ef1b8ce46786b6491,0x1e504580a1ac424027f822f5124ac17a62ae8006d13a8dcf620b021),
(0x236895e2b59bf7ce1a3051b37d,0x8ac049825f10371c01b42bd30),
(0x2669c4dec4af15acdfbe7092028d,0xa44034c13b682f101d5e0ae815e609f9897a8098a1),
(0x2604634e11e6f17,0x3ca08b0143589fe08bd44bd313941048052560eb0075700300925c490824db92be81d5a0eac046d12498921a4955259d02c40129c4bcc149c0884056042b1211480aff01a8c2eab0),
(0x4d79c9bdc565a6d9be,0x1c020e3452b3807b0985609b41),
(0x260464dede2cf1a,0xdc001d0585026dc224e9b2405268078a0161102b456f2088e04e203038975c00d2233d889f010f80220174a03a1c0150291d04ca8a61057322bcc149c0a4a85d6408e8148b8a65c5a8c2eab0),
(0x4d9bf78d8a34923be19ae92d4a6e494,0x39b048391264036c278a15a9814fc40e803af1),
(0x4cad9479c5762b2d36cdfbc6e34025bbdf13d051a491,0x1cd81264120e449d12fd030a005564eb4049a02eb80584415505fa02de412b029460452180204c3626ad275302e64579829ae1),
(0x260464ded1e715d8acb4d9e3628d,0x16a2000812f00a3348f3e2b0915951172012b04155106698d308a442eb505740af305314293815db826b852604b47006012be81d640d46111c1a420981e2c18033d884dc936e4eab0),
(0x8dead9479c5762b2d36cdfbc6e34025bbdf0934096491,0x24c82eb80f14215505fa02560528c039b145218020520e461b1356906d85d4c09ae1),
(0x4575a6d9bf8d00a6d1ebbe1,0x5a88002047ae26ad2),
(0x130231a708f3,0x9580595003480f3e0eb802910badc16a604ea24501324092560eb6011c1ad1c16060930248413acc1d6409ae16078aedc11d02997148f0bac417982917149c088405a8c2eab0),
(0x23789466ffbe19aeabf0db24b4,0xc300b9602ce8a51884f82bf41),
(0x46b28a3e726ba68d,0x5bc80d1c885a6be30),
(0x130944922f1bcdfcdfc9e828ddf0cd740d66d9,0xe6c09320907224e897e8185002ab275a03ae8175c0bcc15d58986c568e098a1),
(0x4c08c69c3c5851bbe1,0x2ab003a0b0a056a6205712fd186d811e8090702ce90e6c0c304b1605cb0256082aa2ebc049a03aec17562008130d89ab49732298a149c0a7845254297d075c82d1c01804afa0759008e0d2104c0f1082880a0d26049b414cb8b0600cf6213724db93acc04202d46148f0a3a0522e2eab0),
(0x15b22518acd606f7dbe0,0x4ac02ca801a4079f0),
(0x130231a70f16,0x12640f142bae013e0055415f04958158b08e6c520e41b615a9813a891404c902495800205d7a26ad275f017a844706930248413ac8135c2c0f1759823a0532e291e15e60a45c5270221016a30baac12fa0eb90),
(0x4a2d388ad66feafbbe1,0x5e9817a85b5c4d2d2),
(0x995b2d3812bc56b37ef9cdf03d7051b7be,0x2ff406e00eaf2069017a85732298a1)]
private def learned47 : Array (Nat × Nat) := #[
(0x130231a7028d,0x4fe049a0264403ca016611a9022c040de03cf23fc136a8d0d62b05076082e6453322bf0075c825549210492e26f71030095f40ead0588025388420228524440bb0011b44b02158908a4057f80d461756024e0579829262486924281d7e0eab0),
(0x98118d38,0x3ca08b0143589fe08bd44bd313941048052560ec20497124209d5a08da275602498921a4b3a0588025389d7e0b02158908a4044202bfc05e60a4e05a8c2eab0),
(0x8da2518be0d6737eb1947babdc0d77be,0x19e816a6045715ea00a6411482b8a15f80ae7849fc420411cd82c580c362b2b02a11012857e40b4704c2023605a8c2aef0),
(0x8dead5128b4e51ee06b24bad62f7fbe1,0x92004520ad4c57e0267a027f1115c4408239b058b02cac07ca457b30d181b3c0672661b15d3834b417e4098d24aa923a0970200182589024c0968e0984046c0a43c91c84d461),
(0x56ad5ee2f42575ac5eff7c0559,0x7b604e980ce4cc40642f2),
(0x4c08c,0x274c0f6c26e431311929856342ec60762821f49d88074625778270812680bdf13cb009d4444240fc000c10a4012aa490a04c692c48121e495404741239097020ec305f9035185d560999148b8ae645798298a1),
(0x94737fbe127a3c6e6ff35d248abf00d6f1d,0x155801d058502b53102b897e8c36c08f404838167487360618258b02e580c362b470),
(0x99a719bfbdf3c5b7c2f1b,0x90700db08e6c16a60499027511e2851404c90249583af1175c027c00aa82be092b02ec8049a02e145d760bab129100020420a261b175c09ab4805060c025a382c0c12604afa05cc8af30531429e111080b518525425ea148f0a65c576e09b4160c019ec4f9029a214740ad5413be4ec70),
(0x4cd38cdfdef9e2dbe1,0x1b8003a0b0a04db84c90124e99e28015a2bae043e0265452680b85116112fd016f2088e00540a71013082ec9060c019ec4f902b9915e60a4a85a8c29df27638268851d02b550),
(0x2518acd605f3ef1b,0x708001cd2104afa0),
(0x2669c66fef7cf16,0xcf60e8704e20a6105d9602541740199f840a62b7915f309ed8485a6be3007a02c9c170a0b31059503af942e0079f076500d0c936829ae1615823a0532e2b99157d8ad5413c2221016a30a4a853be4ec70),
(0x995ab9bf78bd675afaf1b,0x172c17d62786307a0aff4562a0b850598826c00b904728006010104925c4afa05cc8ae8c5854294e22c00a42817c400da14aa9277c9d8e098a1),
(0x1334e337f7be,0x45f02840aff441b827b6173f8acc40930031920ab0972c132a091d04750a6105d9a022006d7985c001a40bd30760030a8524c494e248503b300bd42bee05cc8ad5413c2221016a30a4a853be4ec70),
(0x25156adefeafaf16,0x13080908174a088e011d029971),
(0x1334e337ef1b,0x49a013f857fa499105f800d481d460eb016d51aba05256212000f2822c041804dee249712420936e4afa05cc888405674095523fc12c14129c43cf24358a49892140ecf06ce82ca8082e2b02158908a4057f80d46176702d5413be4ec70),
(0x99a719bf,0x22bc1d0c08b703c50a63856f02c90249582dd0420e227c06e398ea090f805ad00b581378932a291d04c20a4e85da00b9d03270af10160a099c1486925389d9e0d2d16ce82ca8082e2ece05e60ac085624229015fe009d846c449e111080b518525429df27638262856aa09671),
(0x99a70f16,0xeb204740a65c56aa021016a30a77c9d8e0ed10),
(0x4cd38,0xdf205a104d810710562a20f401a19201803fa033d33a691b6c49862c23008589e18ce3a442d35fe8824c92122b85059882f4c136a0eac4493124349620090a0769017a84194049c10f613b4413c2221015aa82e64579829a114950b51853be4ec70),
(0x4d9bf78b5efb7c2f1b,0x82005d605b714d482cac562c239b10298a41c83882be6158a88c180f7c411c02d49a6a80b6606fc127b92140cd5a40c0249812be812822afb148f0a5ac13402be301911808057dc092a14ef93b1c132e2b9915c1023a017020ed30),
(0x26cdfbc5af7dbe1,0x30600e211ef885fa224c0175827304af809aa0447024fc51c40b5004c20bb50045e2dae24a08afc81a8c296b01911808057dc092a14ef93b1c132e2b9915c1023a017020ed30),
(0x1366fd9f537d,0xafa049f903004566085016a30a77c9d8e0ed30),
(0x1366fde2d7be,0x2f40ed5076b0268057c60b82047402e041da60b991),
(0x2518bedefd16dbe1,0x23881260234810e4034b417e40d461),
(0x9a2b268d69ea352f7ef1b,0x18301ef8838842f1029602a7cc2620b75113780e64d05c66c12003922c046902b34111c1242095f4094114d00af8c15420ed801911811009e6292a15cc8ac08562424ae15f90351853be4ec70),
(0x1366fde2c06b,0x4de077634b28a6f416f028a9011790bf4c004464110298871057cc2afb14d108f3047e06ed801911811009e6292a15cc8ac08562424ae14c20952c85d6057c049f8a50451c40ed9076b825ac12582b82047402e041da6099715f90351853be4ec70),
(0x9b37ef16,0x9e205bc0ae7451520995012610a2c4f7c623631830bb681398254b24d5024fc56a00ed90022013cc5dae0b0215890a5ac12582b8202570a3a01344299715cc8a4a857e40d4614ef93b1c17020ed30),
(0x1366fef7c68c,0x1d8800b604c882634921e43000472124d01704298a17698088492140edb05f90351853be4ec70),
(0x1366fcd1bbe1,0xb15048380c1807360765158b01d901656001624199b0d046a420c0257d026100bf201cc16d712c40124c4be304b580c0097fa2b9917698088492140edb05f90351853be4ec70),
(0x9b37f7be,0x5e81dac0edd04d00af8c1db80b991),
(0x9b37fbe1,0x746076292bbc13840991049a02e084dbe0edd169682f3053142ed30110924281db60bf206a30a77c9d8e0ede0),
(0x9b37ead5,0x4e981b3c8dc8626232530868c96342ec603a3121f493840b1204aa00c0011c84bcc14c50bb4c12aa4221248503b6c17e40d4614ef93b1c1dbc0edf0),
(0x9b37ef1b,0x3cc00c1845160b1503a41a6c0173a01e50223908a0925c490824b5810bc4dbe495525eb80f3c90d62b02158908a4057be022125f9035185dbc0926248503b6c13be4ec705fe8ae081dc00b991)]
private def learned48 : Array (Nat × Nat) := #[
(0x4d9bf,0x19040004005310e20af98460c0798214581d20ceec0b9d0137807c0903e63aa222f9037053082ee102a591998c79823cf21f81a1ac49e62b021589090bc452026df25ef8301c57fa296b04960ae081dc00edf076f00884924c495524a7124281db60b9914a08abec52542bf206a30a77c9d8e0ed30),
(0x26,0x1cb80126692624850265c0ace4b75035998c38c41e214d15f182ff440ce291a05c102f5811c80b9c14db92be81624293f200c017141dc40ed306a30a77c9d8e0b991),
(0xcdfdef84a268c,0x2d600b7047ec30959a60c09624688057500d14d792099f03220a7100842021f03230a5e80cf620d227438256051d02b8515c10b7dc56fa49b124e69261053304ee30),
(0x179c236bc68a3468d08a12b89e935b,0x516099516130a00c968424f1242b90b0848ce2bf405bc82ba813880ee30),
(0xcdf8944d1bbe1,0x1ef816fe04ac042890a34c8ba41d1005598510cdfa293f103c025ac16aa28e8033d83b941822000e244a18d14c26a0bc905a2009300842064615ec036b89362498414710268853000b6c127a924e84ea448e615be924a8539829aa05a802fc819022998257609f985bee2ee30),
(0x66fef7c251,0x1f10171224f121610919c56f20aea04e2030600cf62e8704740ad541676095c03810a09802f40ee60772026bc535404f525a802610527429cd25b60adf493304df714950afc819022ee30),
(0x337e250236ef85e364b535aa4de6ba051,0x130607bc003a01a2005562b5103228a0e8528e4b1e0),
(0x66fc4a068cdf0cd6de364b535a93d005335d,0x1d54016a064502f008e54055409ad12d91bba00c2e2b9b05928b0a0470e69390),
(0x19bf1281a337c2f1678d92d566c4f4,0x37c0bd415f80a60c429261170498806b8540806ad0013800209dd20de4249c82e6c164a291e133d8a3a0570427c814d10a75815d40ee30),
(0x1e366b547a016805626d,0x2f68109056b400090),
(0x4d6f1b4ce4d740b4029,0x17e08d714d682fc0416a414933aa9ad4404ac0afa0),
(0x19bf3466f866b6f1b45a9ad49eb35d,0x146030a0411e202f3495897b45dd62b5a013b0bbb016080645030d82d4417f40b25149a024e40bc029892),
(0x8dbbe18aeb4da6b651b78e22d496ab37,0x22e01ae150201ab4004e0983000411490128c2ee30),
(0xcdf8940d19be178b4df5e36f1c,0xbf000df08524d7a8227604c189168822e093100d70ac200d0606ad02df02658001045e01776826249dd40aea07770235049302af82603024e417360b25148f099ec51d02b8213e40a68853ac0ee30),
(0xcdf8940d19be178b3c6e6bab36,0x1dda0eea05fa02de415d4067b14740ae084f9029a21),
(0xcdf91b77c2f1b27ecdfd672051,0xbab02ce81914482c49472),
(0x3466f85e3a49b9bface40a059c,0x131c1370404e30db1260c16a6059d13460aeac55da2b9b059288b8c124a2ee30),
(0x66fc4a068cdf0bc5a6faf1b,0x2760776030848c8a061b077903bc4093041051167080a0cbc021a525848b000468e0ef0000408e24924a2b9607778136855f4093905cd82c9451cc299715c08a6d051d02b821),
(0x19bfbdf1a337c2f16,0x174c06bc074d026105de605ea15c08a3a05dce0b821),
(0xcdf9a337c2f179be9ad405315b,0x4c18025457a80683029701474532c0bf012f008524d33a48f1049c82e6c164a2ee30),
(0x337fbe178bbc6e6fa051,0x2c502f4c121648f12),
(0x66fcd19be178bcdf4d6b15b,0x1570171a0500022d0ad6804ec2ef510e70ac9452b60ee30),
(0xcdf9a337c2f1778dcdee6fa6b5,0x1ec417a82bf014c188524c22e0276034181168976a084724ea01d5c0b14086e05e983bdc12720b9b05928a7581dec0ee30),
(0x66ff7c2f177ce2cdc4db35d,0x61b0610823b4868e0c370),
(0x4a068cdf0bc5de3737d0281ad2b7f35b,0x7ac010a8258c834a29b525d388fd08ab4684921db8918c4ad0297d102719680836c498305a98149011a82498138712f20533a45f216090301817360b25157509b6c52140ee30),
(0x19bf1281a337c2f1778dcdee6fb59d,0x139206fb247c01920412c23f4118a1845c897869b504c1838a6915628d4124c09158976a099b14239275017c4075702c5021b8180c0b9b05928a75809b42afa00c58bbe0169e2ee30),
(0x337f7be3466f85e36d36,0x1dd80645013b023b49df22c370004097805df4299d233d8af4c9df60aea177c03bd80bd4221015c08b2045dce0b25149c83bd009b42afa0),
(0x66fc4a068cdf0bc5de36d379beb4e04db35b,0x12c802341027186d88836298305a98041482ca0b9c16118a090120208ed12ae118c458420efa12b502bb457042b95077b03be0133a4bc812f90af4c9df602b306408ae6c164a2ee30),
(0x8b378bc5f40a115b69c56f9eba59c,0x4b2008d0409c61b6220d8a60c16a6010520b282e70584628240480823b4533a4ee30),
(0x3463c5df3937d8ad89b567a25a,0x18540f040bf0024c094b848ac4bb8061089b941272099d2),
(0x8b378bc5f40a115b57b34e0b395be,0x1dfc06311),
(0x337e2503466f85e2ef1b69bcdf5a7026d,0x42480edc4ab4046312b40a5f4409c61b624c182d4c0e5628d4124c09c388db62f0002ae13bfc07e82405277e8301815da290a026d0abe8172a0ef6077c02d8c133a4bc812f90af4c9df602b306408ae6c164a2ee30)]
private def learned49 : Array (Nat × Nat) := #[
(0x3463c5e6fa05035a456d33826c,0x20a417e022e510a49a11082644276060f0a4e417360b251),
(0xcdf8940d19be178bbc6da6f37d,0x61b0610824048d2a08e427808bc080bc0299d25e993bec1df00ef6015982e5419022b821),
(0x4d659c47bbc7492e256,0x11480bd415f80a60c4d1243930),
(0x337f7be3466f85e36051,0x4b504be8a124cf78498306cb1bc1015de0b2b03cb0152c8600064512c50812841f80b2814111251c92164b57148992fc819022aed149c82e6c164a290a0472117a81e060efc077a03b9c17042ee30),
(0x337f7be3466f85e3659c,0x12f00b1408f8125a8825852fa23143424986d893060b53021709db89e080aef03cb02cac060000b60025080f892022bf206408afb815da293905cd82c94521408e422f503c0c1df80ef4077382e085e0a0ee30),
(0xbce5ef8d19be178c9237382257,0x3bc071e258d0b6588edc4bf205768ae6c164a2ee30),
(0xbce5ef84d6f1778dbc640a005a4ce1244d66029,0xbce03861160c9656040a029d0000c809420fc03d8815104476671f35f809d54c2926bf20),
(0x66fef7c68cdf0bc6c93626d,0x6cb82fc0124a2544038f0a1f850c6230015b493c1c0a96469536108afb8121408e42373017a81e060efc0773823b85de80bf206408ae084bc0298313728186c1e0c0ee30),
(0x337f7be3466f85e3649b,0x1e100276060f0bc2417a8298313728178059022b25149c823908bd40f03077e03bd01dce0b8217828186c0c8a0f060),
(0x19bfbdf1a337c2f1b,0x272411f0004a104b0b375cedc431431c9882e095de09fe11800260c05124943133003c2811c845ea078183bf012be09d605f9032045dce0aed15c10a4d017360b25140d8a4281de80ee30),
(0xcdfdef8d19be1,0x38a411a82498148e82ed4042028e415d301d5c10dc081000e601af00b6a42c403d11261052742f0b077a032044d800c06077382c9457042ee30),
(0xad9236b5f5e37159ac0e705e3e59f24f814093648c,0x99000cd0972001c2017321d11a744856866e510db1260c16a60ee30),
(0x17be4599ab95b226bdf02c6d67715936ad6066b648d,0xf540dc62524132692ba841d64841213b08e90429223a215f8003845d4c431321579af5052b4495003cf8256081a40ee30),
(0x2f7c8b33572b555b226bdf03c6e338f16,0xb90017324e892c24056861b627868a60c16a60f0e04a80247c92b447e9136589e7c0cf629ae15db804dc91d02997148f0ae6c12b0423c0046026ec41a40ee30),
(0x66fd5b246d9beb5f5e2e051,0x2f8810e825c805e98051491e24916257d0265484400c811),
(0x19bf56c91b77c137d6bebc5c93648c,0xbe40bd325e40232086e00be211c2117201110265324149957092c8497d13d3188d4cdca21b624c182d4c15f409952110032045e200ee30),
(0x337e8b33572b644d6d7d78b814091b15b,0x3ac04ec255c10a48a3b497e0066f107b814b842ca423c049f0a654844008ee15f90320457a82ee30),
(0x337e8b33572b644d7be09beb5f5e2e48d,0x1ab02ba8a378caec6bf011059ae184d124276060f0a64416d22748036a0946050e8058015e983c4809ca245805ea0a5608478093e14ca90880190228fd048503c4017360ee30),
(0x66fef7c68c,0x5778065c8e90008e02c00972057a609d1258482674436c4f1114c182d4c1e260f10048503c3c127c299521100034802f40f0c05cd824e4170a2b8215928abb459022ee30),
(0x250346bc6df3879c2ce56f8a28d36,0xe54135a247f12330a4ac0ffa23b026f212de4128c0b7c020c98cc8086c4beb25b282dfc56842bfa161213aed00102c2b0),
(0x6f85f38f1678c4680b38d392389a3da3937d,0x2805cf893fc811a626135bf88504d83a241924928a14012b849971),
(0x2afa2502ce56f8a2c68f37b24e44daf1c,0xf80ce027fe142882dfc4f7c211c04d78a6a813520b911),
(0x157d346be71e2cf18adf1a3d2726f2,0x9aa027b916a4983a0be305bf8047044c244c63),
(0x337f7bedf0bc6de2c051,0x758001f08da44c76247a25fa88470006429af13ce0a6a81e2e2b91120c98cc81e3005ad126403c580e524c22234d8b02440f0296b04b30246816aa28e8078a82c200c6225a21356919144124293124a3923c892262bee060302cf41e280ee7026d0abe8123c29b302570a65c57e40c811),
(0x55f44a068ddf0bc6df3915d8ac8141a6d37d2369e7167059c,0x4c81750279321e902de457d60b5b01f489ab41e2a4b8d22d10acf418560c201),
(0x1353c6e2b205069b11c4b3a26d,0x5f580f489bcccba805dd8b0ac135c2ee30),
(0xcdfdefb7c2f1b78b34d88dab38,0x5be00028c86c492b0004083448d5a422616f308fa4d6b64b7902fc0a38482642f1b032283c6817dc0b3d078a03b9c09b4291e14cb8bc64135c25ea15c08a6984c5422c624730ad3010362123134d0b08055f40ee30),
(0x66fef7dbe178dbc59a6c46d,0x281256022615df019140c360b7c020c810d897d6400815bf8ad08519a4be314928915815f02f1c00918a6984d342c20178a0136855f4091e1615818a8458c48e615a60206c4bd42b811),
(0x4a005078e1254b3935d,0x4958155087604b7c05bc82fe8455649460),
(0x337e491df0bc6c0a135b9be9bcc92b1a1,0x2df00aa8621c25c71048c139c498f12f608f6812560b190604806f847d202cc1),
(0x337fbe127dcd6cd2b35d45a89c00e0471,0x502df01256043620689048c534c269a1),
(0x66fef7dbe178dbc595aaf1c,0x16f80554310e12e388246092b06120b02416ca2f200113082e84c8a061b05bc83c78528c0008135693c7c00e828d4157c1301817a8298315bd82cf41dce0afa048f0bc640c5422c624730ad30103625ea15c08af04973625f815fa8bc7411d02f140)]
private def learned50 : Array (Nat × Nat) := #[
(0x337f7bedf0bc6c0a0d36379bc76b7c59c,0x7401558a35056f8245622aa1ad7812560123060483c5517f4241915c69301813062b7b059e83c501dce04da157d017a8570220081),
(0x337fbe127dcd6cd2b35d12d09c00e0471,0x49580028977c0b7c01a3810d896f2212317901a6984d3424da1),
(0x337f7bedf0bc6de2cad5,0x438007415be0a3504aa8645625c712d780246092b06120b02416ca2f230113082e84c8a061b079100020519a49251790817e057824bf515cd8bc740bd4262a15c08a3a0580c098315bd82cf41e280ee7026d0abe8123c22c624730ad3010362f190),
(0x6f86338f9c78b34e495e4713479671e3137d,0x5fb83c598c5e0c222),
(0x2afa2501356f85e3715d57b01408e268f2ce145927226d,0x1ca41e2e6631135691064c7d26261035312ea0120200e31),
(0xabe8940d1bbe178dbc588e228f2ce24e4d5ef1c,0xf80ffc27581394904700c6225f8135692fd447d2603212e5026bc53540b91148f0a6cc0b4429971),
(0x5ef84a068ddf0bc6e338f9c78b01415a859c,0x1e3008cd220c924945e4e079c1793013201e4a090102d10a65c536600e3148f0afb816aa20781603030244d362b3d01b48acb012cc096b0),
(0x9a9e36f16028096926e26d,0x8d0353102e897500bbb1),
(0x19bfbdf6f85e36f16,0x3858227082380c152356902e847d262cc12e501e705e520bed02d49932013540850327b92680577c2645030d83ca00144236914ea8acb01812296b04b30245c16aa2f24078c8265c523c2bf206408afb8167a0f140773824f849b42afa0),
(0x337f7bedf0bc6d5aa051,0xf202cd4074a6bab11b3990589736091c15cb02fac57820b2b060b02d085bb0a04a15fd82ff4179a090116ce00c0011c8422922f5019144b142c12141113bd8528e490b247892fc819022ee7078a024281e540ee30),
(0x13501408dab383792cdeb3cd36,0x2ea0026403d204708afac0c542c2b0),
(0x6f85e36ad5236d681a6f3bf,0xc0002b500694480a0ba71),
(0x19bfbdf6f85e36ad59be91b5e386f2,0x2ea0026403d203f012fac02162806079683cb016c608f625e9937408d6e0b7915ad82cf41e280ee7079503cac164e0af82),
(0x337fbe178bcdf48e26f3,0x43702f4c1b9641643),
(0xcdfdefb7c2f1756a81422b937d69c11b677c26d,0x1b6c067a2c2305e40a018442e45f215f58af4c87a44dd025d4009e8567a0f140773824281e5e0c201),
(0xcdfdefb7c2f1b56a96726fa46d,0x2f4c10dc2844322c0064c05ca08110173984c8983c2f3003821042c5838292517970ad6c1e5e0c2014c18adec167a0f140773824f85e5608ed17950239052020b950),
(0xcdf92477c2f179be9c5c8e115b,0x1192098f01ed027381632012312970ace412560c090),
(0x66fef7dbe178dab54b3937d,0x39d80f68131e0b19057889ec48466058a043702f4c1e64092b060483cbc459821c115e092e6c5e6202b306408af5053062b7b059e83c501dce0f2a0),
(0x19bf346ef85f38ad52ce34e677caf77ad4569e3a46d,0x3a500f208f10966a0367360b02fec1b38022924370af884e4c080615f58906497562c2015a10aff418242ee30),
(0x337f7bedf0bc6d5aa59c,0x6ce02fec4a964dd864041af0497362f340595817c880942b8805e682404460008e4202c897a81e66003e26408afb813062b7b059e83c501dce04da157d024281e540ee30),
(0x4d4f9c56a81400b537d3794ef967aafa,0xd28013211549aea047a40beb0403011588e4c6bce0),
(0x66fef7dbe178dab566fa6ae,0x9a60d99b5f5889d817f6292b05b40ad0858424bbe05f18bcd802162c1c14928bcb856b60f2f041b8b08057360c81159e83c501dce04da157d023f412140f2a07958186c0c8a0f350),
(0x337f7bedf0bc6d5ab37d,0x1cec07b4098f058c82bc44f62423302c5021b817a6092b0799030241e5e22cc10e08af049e6e02b306408af5053062b7b059e83c501dce0f2a0),
(0x5ef9e32f1c,0x1280df04b2b1),
(0x19bfbdf6f85f38ad502809680b53be58bbc74de428d,0xcfc183c22a935d408f4803262beb01dd120180da40726348e0aef85ba04b3d078a03b9c124a2bce0),
(0xcdfdefb7c2ad502d34e48ee28c,0x366406ca0bfb149582da059022b3d078a03b9c1e7208e42),
(0x337f7bedf0bc6d5aa28d,0xdd8044e8bce85dce04da157d03cac0c360645079a801644dcc08ee179502fc819022f390472117a81e700ee30),
(0x19bfbdf6f85e36ad5,0x119c0f3b15fd8bcf00dcc05ea079c019141e6a098315bd82cf41e280ee704770bca817e40c811),
(0xcdfbe71e2ed3914692beb3937d,0x8ed02ae10c98577c4b3e14d002f4c90a00ee30),
(0x1be178bc6fdeb6051,0xb000fcd1e2490a0),
(0xbdf1a344d5be178bab52b3893959e9bc8b38f1c,0x16c607d412fc8ad10583e04d7331e19e7057502f3f01a90aff44d4c0b7f013092fd413540f3913f012e4456562bee0),
(0x157d14692bdeb0d19,0xe7060b02fcc97be2ee30)]
private def learned51 : Array (Nat × Nat) := #[
(0xbdf1a344d5be178bab5095f59c49cacf4de459c,0x79c031e12ea0415e28f102fc89d94cd4c0b7f0130924040e782f4105a2016d84ec8092517a003088807c4bee0485025980d36296b0),
(0x2f7c26adf0be71e2ead4ace24e567a6f202d01415aef1c,0x5b181f504bf22b44160f8135cd124679c15d408aa4cd4c026125fa83ce44fc04bce0),
(0x9aa2b093938a096a2b6028,0x3238179c09f226a62),
(0x19bfbdf6f85e366f2,0x79c044912ea045526f4402fc8830cd68806d202db09d901238292517a1826a806d224f72596030d05340225605df099140c360f4204c28af3817dc0b3d04770afc81902296b02640042c40b22f3e06e813c5000f02c0607738259816aa2f2a026d0abe812340f3d0),
(0xcdfef85e36f17146d670de6051,0xc1601a900d9c5e7e2016159589064cc8a294726e590590d8122ee30),
(0x28dace1bdcab75a1,0x6a40c16214e10d9c58122ee30),
(0xcdfdefb7c2f1b,0x1d9001864c34136902ef84c3604190595800589e8e0369159603d180bf2016436e5922745e8a0dd026048a5ac12cc0f3d07950136855f40f140),
(0xcdfdefb7c2ad5,0x1ed000141e5e21c115ad924ac0d6e2dd0448e82c640b6a45ea1108080684f4448e414741320457a8298315bd82cf41e2801cc040800b10127426c005e380da01d346ba6035e03b9c13082f480),
(0x66fef7dbe1,0xd280646115018b20c8f40bf5101909e7046d2067023ac114984ffc2851024f12dfc40f427be14a78131805d406a50085889300b6a04de002c887440d362dd026048a570527e296b04b30246816aa2f4904e60a49413540421035e00f5051c40b5004c20a4e85e900bf206408acf41e280ee70),
(0x34689a9afaad58ce235637e6f2,0x360183c265615d40958092a0023c04ac12cc4404a43d205a102e6c17d60bc10),
(0x25078da354de79e156c4efde7a271,0x21380dae23a226f1882e80ffa0ee30),
(0x2504beab55e368d53798a34de99e156c4efcd1e514,0x47a01b10805402e420ef25dd83d3009922b8911a188cc818122b310),
(0x9404d5be09beb5f52fb37b56abc6e2b28d5ac0cd6cde628d,0xa803bc96580de614b102e3415e62f4d001289ed856620b2704ac003844738486934d30b0244f3e0ee30),
(0x17be1281a377c137b56abc6e338f16,0x2e68273887b4098f129880e7014244b19011e025609d4c4bfb149582e605e9c0f4b036589e7c0cf629ae1615804dc91d02997148f0af5053062b7b059e805e801a408260),
(0x337f7be56abc6cde4f1c,0x89705e981e18428a48f125fe8aea08b9622ef05c4805c81e96429124ac02cac567a00d2041302be813762f4f049f08acc02f40c8117a503c501dce0bc10),
(0x66fef7cad578b91b5e3a051,0x49205e90239052c0295024898bc4141a40b280159805e81e940c811),
(0x2b548daf1f69bce06b3d9e0,0x99000cd095a8165220cc0),
(0x9a92fa7148ae456c4b4028,0x32381a6409f222ef2),
(0x4d4d7d4beab55e2e7143570141e3e59f69bce062b915b,0x19bc10884172260f0aea05ea603a217a9023d897360ee30),
(0x66fef7cad578d9bc851b1bf,0x2c1c066862d1260b027808f0c058015e983d50126e266811a510e84ca6e4a3b02e58b0ac45d8292224ad11fa45e96498315bd82cf401a4082604dd8a428130a2f5107a802e6c17820f4f049f08acc02f40c8117a503c501dce0ee30),
(0x34689aa2b046d0282c762b668e,0x2110183c265815d4099cc87a40b420),
(0x19bfbdf2b5451ad39,0x1570177c4901234a823908a8402b300bd03d2819022ee30),
(0x337f7be56abc6cde428d,0x2c001e1857a60bfd17ab0ad0817d6034a07ab805580f6c0bd2026a030705eaa0b3d04dd8a42811dc2bf207a883d4017360bc107a7824f84566017a06408bd281e280ee70),
(0x19bfbdf2b55e366f2,0x37a05e98129c5088669103730134c97d62b42160f095800478027a05fd8ae6056d02f5805cd82f0413062b7b059e8034811dc2f4f049f08acc02f40f4a078a03b9c17e40c811),
(0x19bfbdf2b55e36f1c,0xb0c001512e582cb00f0c6916060b1393850e80367114e13d1cd2f22b0a10b21810413aa249226048a58052700b9805988256012b800d204dd8a2745eb20f4f049f08acc02f40c8117a503c501dce0ee30),
(0x66fef7d19c24b9bcde3b1bf,0x89f029880f680478031005fd8a4ac17302b9b158c8302418400a4001ce0260c56f60b3d078a03b9c01a40f4a0),
(0x19bfbdf2b55e3628d,0x13f0096004440924841166f5706048834817a40f5b07ad03d6409ca28fd048503d3c0566017a06408a60c56f60b3d078a03b9c127c2f4a0),
(0x19bfbdf3c6de2e6f356c80acab646d,0x485058c8264404824748043a016c04b002bd300b21a0dc58402bde178a005e8044000d207a50320451fa090a0),
(0x922f1737980ac09115b,0x58c80f68ca5c21640),
(0xcdfdef95aaf1b,0x119c05b0000e02f4c1ebc089f05a908c4017362f5d02988116017f6292b05cc0bd700e7c015602ba81ed803560c1c17ad83d681eb204e5147e824281e9e09bb149f0af5053062b7b059e83c501dce00d20159805e81e940c811),
(0xcdfdef95aa6f2,0x9930615023a0975045cb261588bbc02e40beb114f12f040ac808260475080945662099507af8088001a40f4a06408acf41e280ee70),
(0xcdfdef95aad36,0x74d82e3415e62ba6133d8ba681d0e0b3d078a03b9c0566017a07a50261053540b5007af82fc819022f600)]
private def learned52 : Array (Nat × Nat) := #[
(0x66fef7cad5,0x5c4818701c9e05cb05838b0a84b6a473a33d1123a09ec207b6159380e709ec0049226048809452c0293805cc02cc407a828ea14ca824fc1308293a17af82cf41e280ee7041300acc02f40220006903d2819022ee30),
(0x4d497d257bc75a366f278b1b504db1bf,0x7080e88d7a0249400b600234c4c822ef235312ea012b4495005a082d34532e2ee30),
(0xcdfdef8de4f16,0x28a0c3407949aef84ab82c2205e8006ac0f3e6f6303ce02e9497ea0747201c1265c567a0f14041302f2852cc0078160303b9c12b84b79148d02be80c5e093e149f90acc1902217a07a502d545ec40ee30),
(0xcdfdef9e2e59c,0x1e7c08c823299259815f40c311317824f8527e42b30640885e81e940b55103c0bd88180c0ee70),
(0x66fef7cf17,0x298008089600236915e992cb00b00414505eb92140582c49a0136902ef84ab82f6504770a42817e4096604b582be81862262f049f0a4fc85660c8110bd03d2816aa207817b1030181dce0ee30),
(0x337f7be,0xbbe061a1157043560805220c80e70cfb02f6417b30302452b8493f24b302d545ec402b300bd03d2819022ee30),
(0x4a068e02822d0d68b38,0x3d205d402cf4026404980),
(0x8e246d8acb4da3382508cf923567337d,0x3c6c167a0c1e05768194c503a22af122b0a04416462afa04c808668491229840),
(0x6f2236bc59a6d19c128467ca2828d,0x167a0aed01e908abc575002b2160f00278465e04be020081fe09ed20f6803a392de44e8666dc25b90265c57022c0f15f5830ac180c0b4c1591899ec426e491e127a8a75813080ee30),
(0x357145a33e91678d8930d18b38,0x13b0052448b44bf005750166443646bd414c18845c140808d4124c0ae6c16100b23127a8a75812720ee30),
(0x471236c565a6d19c128467e6fab39,0x17304e890ad0c36c498305a983da488ac26cb14d70ac8c53b8499010cd0922453080ee30),
(0x6f2357145a33e91678d8930518b38,0x2d6c1ed626b71),
(0xbdf9bc95aaf16,0x77504be88ad0c36c498305a980abc0564209e1197812f8080207f827b60b0301eda0bfb17b5019ec53b84b2312448ad3056100c06009b9261007ee0238024d83b3d1d282c0f15c08a3a0532e291e15b902e6c17820ee30),
(0x26fb15f8ae123516868c,0x172818e089304aed1),
(0x19bf3792b5633937d02822d04d4d36,0x19ec0b0048e133bd8bda05022481d260f08188975023d205f5830ac179c0b9b05e08242816fa0b0d11688ac145edc0f6705bc89be853762ee30),
(0x337e6f256ac6726fb9e002809495f428d,0xef6006227b408f4817d605cb00a691e18cb002bd3047b083304ad46f70059e83dbc0df42743336e12f3812140c0605be826ec52fc02b306408a4dc4baa2b9a160d88b44560a2f6e07b382e6c17820ee30),
(0xf178af814093648c,0x1d812fa27a630db1260c16a60ee30),
(0x1ab9e2ef1b9bec67ca2915f8ae1a31a6d59c,0x4ec045a20a48aba817e0052422cc8bdbc57a82f7204ce919ec57a64b23127a8a75812720ee30),
(0x19bf3573c5e33891428a457e6f60501290a30d1959d,0x22d0062c04ec26b930a48820097e00e52035b8a3504906414d25eb8160052140c0605be826ec583622d115cd824d012720ee30),
(0xcdfab54d5cf1778dcdf451868c,0x87302b51a3d89ee62bd327ba024f856cc097e058288acc19022b23127a8a758126e25d515cd0a6404334248915868bd9c17360ee30),
(0x19bf3792b55e3737d,0x40881adc8ac06b5b07ba82d0817d604d315fd8ada05ee2099010cd0a39049ea2b2312448ad3051f60b0d15ca82e6c17820f6e07b382758127c2ee30),
(0x51b37cbdfe6fe6f759d,0x2de41b8e0daa2),
(0x337ead523693dc4a0f1b9be0a34d180518b0457a2b559c,0x1d01b488e6125f100d480846479921080a1ac4f2a68e415810a44c41f8242e33b710ee800de0bf206408bd9c127c26dc260302bb452720ee30),
(0x19bf56a91b5e2ef1b9be0a34d18051,0x913007e0a390885c621001ec0bddc4bca0f7804789264c922c4b6206408bd9c121406dc260302df415da2ee30),
(0x1e2f15bcf0cefc4da6b5,0x50006f822d6812b60ee30),
(0x5efd5aa6ae78bc561e3737c1469a300a115b,0xe8801d6093320ac801fc45c44d8600b58ad301ef407b6125f089d84894630f10e189fe082922def0373183dc17e0016522970ad8c11ec490a036e130180a424ae815be82bb452720ee30),
(0xcdf923516715ace0895da7855b,0x4e483658802c4b0203db121ac9828436732119b2045ece0ee30),
(0xcdf91b49ee25078dcdf051a8b3135c56ab38d38,0x3ca836905604207421a9027681cc2460125f103df00386221017b3824f844524c12131c18fe8c1f8242e33b710ee800de0bf2036e1301819022ee30),
(0xcdfab548da4f71283c6e6f828d45989ae2b559c,0x3df0062269da247d8a3909efa00fc121719db887740229203782fc819022f67036e1301818242ee30),
(0xcdfab54d5cf1778dcdf051a68c,0xfc04ed090b8c1b4276e21dd01b9811c8421007bb8bdf81ef60f79049c82bb45ece0b9b0485023b857e40c81136e1301816fa0ee30),
(0x19bf37913de6f868d028c56ab38d38,0x79901a90a1ac57fa2b0215a10244c57d60290136c82ff019022f670),
(0x233c4f98bd2351ef6d3c,0x37805ff9274c915a48062)]
private def learned53 : Array (Nat × Nat) := #[
(0x19bf3792b566f828d346814633d59c,0x211801c85238226215938be04094c2b1a15f589db896842c1605c402ff4122649540180023909f000b9b05e081b70980c0b7d04789208892140f6e07b382fc819022ee30),
(0x337e6f256abc6c51a051,0x17d60b4217c092ff412264954025309c98c60008e425e782f88042008c6143a0bddc4bca0f820411105149646091625f903204573603e6148502dc815f40f7f07bb03db81ece0bc10),
(0x17bf236bc5e2b0f1b346ace6f82d3c23589b0ded15b,0x426015925a601ed84c764560325f09128c61e2658034e9211096002b63047b1242817c60c1e1),
(0x66fcde4ad578d8a36b38d38,0x52904580a1ac503a651f20b40859880de0f8401d910764983c235215d40aff447a40b4205f580a404db201c313fc12ff0179c0b9b0485023b857e40c81149f0acf416fa05ad15ad83dfc1edc0f6705e083dd81f060ee30),
(0x13de2b0f5946a096e33cd3c,0xe88114c0bff25ac922b4900c4ee30),
(0x2f7ead527b93e55ecaf8be0896df3cd3d,0x780e889542055f142c98988467a2ee30),
(0x66fcde4ad578d8a35a7315b,0x19a02448be185f0e099025800191c0f6a069d059a09d6889f223d2218790c8c5750030014d18b0781710238e1422097c856e4098515cd824280db84c06059e83dfc1eec0bc105be83e0c170206e604770bdb81ece0bf206408a55011c84ee30),
(0x19bf138ab548da4f727d9a344d405069cac5da7868e,0x2a9032280cfc05ce019311f2913684f6c49d301d918494cde66c1e128f88c005750216625fe88f4816840bf206408a3ec51c84f670),
(0xcdf9bc95aa4fb1469a340a159c69cc56a33cd3c,0x9da07c09908c894c2c1605e780d480eb6052913e78affc982808ad240312fac5f120bce05cd82f0407cc290a05b902cf416fa06e604770bdb81ece0bf206408a55011c84ee30),
(0x2b548dad39bcf5f05efb9e0,0x4c801a540abe00f50),
(0x337e71456a91b49ef15834689a80a159c69cc569a7aaf6,0x182c03c6056d260a10e884a524f8b039c09a9889f22ba800078307815420177042c99d1844c4233903da82cd0534626f33187903fc467a235211800afc819022f6703730255011c84ee30),
(0x66fce28ad523693de2b028d2469a344d4050ace34e62b4d3d,0x4c40072258d0908ccedc4c1605c403e3012382b2715f9032045ece0ee30),
(0x337e6f256abc6c51b59c,0xbc2019a18b44982c09e0218001bcc41ea269534c808668515a48ef22448ad3057d62f8a17c483e341f1006e607c282f38130a2b9b0485023b857e40c81157d01b70980c0b3d07bf83dd817820b7d07b703d9c1f060ee30),
(0x78d895def64f98af23522f4d3c,0x66808ef25e103e05515a4ee30),
(0x19bf3792b55e3628d,0x334031f090740e4c226217c78276857c40beb106d08b449684295402530b05813c04bfd047212f3c0600054b210802318461e2f7712f283e381efe06dc26408ae6c178203e6148502dc8180c0b7d07b703d9c1eec0ee30),
(0x5efc8daf1778dcdf0d1937bbe0b4f22f6051,0x34401ef082d60983001a902ec0a7c22e2112a1398497c4024a13db09ee44adc445913ca9a2c050d62b0214898ac8c11e2491625ca02d88180c0b7d057d02f1012720ee30),
(0x5efc8da24c9be34e2b40af68af268133c49247bc57092d17d,0x2d603723341994f856dc050823db0903486e2244a31e68a3688ff041c31),
(0x19bf236bc5de3737c69c01422b648c,0x4b801d68250856560465116d11ed896b2264b330e9807c46e24905258103e48109243b714149918c52c8497d108b91e98c46a604e30db13dc8d3060b5307b3823b857e40c81160302df40ff041c315b182674839c295b06038af204be42ee30),
(0x337ead53573c5de3737c4599a31a7115b,0x3ac02b20b4c01d10a4cc80fe22e226c3005ac5ef4027613db08524497c244a31878afc01bde00f702970859497a82f9305b1823d8921408ee15f9024e41f22029015fe0070c4ff0421016408ae6c1ece0ee30),
(0x5efc9ef7c18ad3d6e33d17d,0x14a41160286b1),
(0x337f158be0b4f22f6cf6125a3cd1eef19,0x4b801d68250856560465116d11ed896b2264b330e9807c46e24905242491e98c09c611304a1932045ece0ee30),
(0x66fde2ef1bbe0b4f22f60508ad33d9eb648c,0x56809dc23aa03e544f402b0217cb0259092fa21b624c182d4c1ece090a04770afc819022ee30),
(0x6ae135c5ec0a0b17248ac604ad17c,0x52404ec0bf0021a09c7c435e0b020),
(0x19bf3573c5de368b3135df05a7917b028456ab38af6,0x4ec043410a488ac817e002af22cc8be545f300f7c235a92f505f2e060111a90b01c5ece090a049f081bc04524c121),
(0xbdf91b4498f1b9be4deef82d3c8bd81422b491724bc58233c48c,0x53e012a100d457c4011e23db0908c916027953435885ac56042683308992ed413a2497d118a18e4c5092609520db1260c16a60ee30),
(0x66fc4a0f1b9be22ccd1937b69e456b38315e246bc637c0257,0x171002ec9b462e6127be024f852720ee30),
(0x66fc4e26ae1283c6e6f88b33464deef82d3c8ad67055ef15e8b0467891af18,0x7b903d88160c17e02276034492da45f3608b013ca9a1ac56042f67049c82f3413220bd41),
(0xcdf89c4d5c25078dcdf116668c9bddf05a7917b028456962f9c157bc57a2c119e,0x1ef80f9814ed123ec5f3806b525ea0be681ece0c06049c8115055de0b9b0),
(0xf1b028125e33e48c,0xa6c12fa219730db1260c16a60ee30),
(0x337e2713573c5de3737c4599a326f77c169e45ee2b559c,0x27681f364f7c034482fc00b322bd417cf0206c96982f9d040510b4496162c1b0577826441f320229203782df412720f9105cd83d9c18242ee30),
(0x337e46d1284df26f6050acee704d6a48c,0xe2a05b236f2117a489342585115a10f74c63605e1012501a20436c498305a982f1008ce2ee30),
(0x1e2e02b35aa3d00ac26d,0x910109056b400090)]
private def learned54 : Array (Nat × Nat) := #[
(0x66fcd5cf178ce4df005626b9bd8142b3aaf6,0xbf038a8225847244bf0110598524c4ec0fa10130039840da8222a105d8939457a82fa002d6805ac0906414d25eb82e6c16fa08fd05e20160052140ee30),
(0x5efc8da24c78dcdf26f77c169e45ec0a115a24ba45e2c048c,0x1f340f9e1),
(0x337e27135756755ee55b,0x9d816d22583128c0a1d0179a0ee30),
(0x66fc4e2ad53573c5de3737c015a2ccd18d38,0x1b460689029f11e54d7e00074258109ec49cc249da07d202f505f46080a21689115056162c1b05778264411ce2fa207cf83e501f22029010e189fe084202bfc06408bd9c17360c0605be824f852720ee30),
(0x66fd5aa46d78ba2cda7315b,0x16c804b827c3a0eb413204b27158003e598d3a0b3414b2125f4461e46e510db10c00580e298305a982f2042ca099d2478817c84b202f67048501b9811dc2bf206408a55011c84ee30),
(0x19bf2368941e32d3c0adc5e892e24b,0x9c9025a98f948b1427b624e981d80d0bc64a6158d09db891fc497d118a1865cc726284933de12fc819022ee30),
(0x337ead5236bc5de368b3135b4e5a78051,0x11480b2b032288f948f6c4bf014e981a248de066c433b7090b817a8298317d382bbc132200fc01800244c9044494724859245897e40c81148502df411c84ee30),
(0x337e05024def85e3a48c,0x25c02508475a046514be88138c36c498305a9832045ece0ee30),
(0x337ead53573c5de368b334634e5a78af6,0x2a202fc040062d9715ea0bea4165603e523db1274c04524f99459a09600824a66f3314480c3c9176230017b3824280dcc08ee15f90320458242fa607d4024e417360ee30),
(0xcdf91b44a0f1969e014092e48c,0x11f00b2b004b08f948f6c49d303b01a178c97864a617d39ac684226676e247f125f45092631430cb98e4c436c498305a982fc819022ee30),
(0x19bf1389ab916626b78cac5e2b4d3c0282bdc91b17b,0x1ef8022927cc0be908d6a49da247d8bd9c18242bd41),
(0x337e27156a9ab9e2ef1b4599a31a72d3c,0x45202cac0c8a23e523db1274c0de066c4329d0960c17e02276034492da44338276e1217003f01f580bd417d582bbc13220bcd07d503ea016fa0939047211b9811dc2bf206408be9817360ee30),
(0x66fc4e2ad53573c5c9f68b334634e5a7a051,0x4c182124485c24b501ec0a90c0672274627d212bbc13840be213cb00c000e4c082220a29245897e40c8115cd82428164e2311047d8a3909ece0ee30),
(0xcdfab55e2ed3945bb4f40a0af6,0x1c202590954207a630db13ea493060b53013480ce40512030f219e88c0057e40c8117b382428164e2ee30),
(0x2f7e46d78cbc75632497abea3cd2f648c,0x94202fe886ac8970431435221260c14802ee30),
(0x337e27156a9ab9e2ef1b9be00ad16668c,0x4ec0583151318c30c7b006ec021702f505f6003ad052180ce44e8c4aef04e102644179a0faf07d700c44164e2fad02538a3ec4dcc08e427d283d9c173608ee15f90320455f40ee30),
(0x19bf3792b55e36d38,0x7c2007648418214d10b31aff456840beb036c8070c4ff0421015cd823b857e40c81113d00d94167a0b7d035b92d6c1f620bfb149583dd81edc0f6705e082f381f200ee30),
(0xcdf9bc95aaf1b,0xd9a013492d08494e234600b3023ec4dcc08e427d900d940fcc2b3d07d882fec52560b6817c803dd8179c0b9b05e082df411dc2f6e07b382fc819022ee30),
(0xbdf91b5e2f59d25ae7051e737d,0x72902c1456cc0ee30),
(0xcdf91b5e2f19d5ac567eb3b37b59c22d5af424b,0xe6000b583ed012fa25a023de13d9c005c48d804770afc811a82c0605be8133899022ee30),
(0x5efc8e6ad578bbc6896a8b5ce080ad22937d,0x72982c1452fc0b7d02da91e8893082ee30),
(0x66fc8e6ad53573c5de3468c,0x7be0070c5cc4442411300397cdcc2016b07db02ed40da8207412728a60c5f6a092b02671371cd32a2498149c82e1455da2b9b047e8242811c40bf203b9924e84b6a47a2246a0a474042028e4147d8236013082f6706408b01816fa0ee30),
(0x5e70de4ad578bbc69a6ef1813522d22bf9c1,0x40180c800e90477d01458972c845a6beb11e91391c96e40c0605be823a840f2491d01080a390521c4c1b11688ae6c17820ee30),
(0x66fcde4ad5,0x175002ef00b900a788e90431f026703ee0183622d114c982c144b5a4b5b059e83edc123a021014720a3ec1d2848d8003c926105f660b7d07b702e6c17820c8117b38275456e40ee30),
(0x17bf69cc67095f37d,0x2d340c5e0b0d1),
(0x5efcde4f1b347bc5a2f6051,0x4fc0b7515c9809b8d7780c1d05b68adfc1542056e248800234839068b011788acb416682b8f1581088e092262b23049892be8132e24c63),
(0xbdfbc6e3384af9be4565ab6936,0x135408cc1044112f8169a0b4c1176908e017da2b2d1),
(0xcdf9bc9e36f16,0x7d008ca35a60acd05248022810441810c573a29aa15d282cb8083e45ca33ce0aea04d4c008d27de03eec02c0224c15fa812b8426e44c633a39265c523c2bf206408ade45234069b159e82e0812d60fba003c0b0181330293e15aa8bee41ece0ee30),
(0x19bf3793c6c0a2af6,0xdd105ce8af5c06a4474823cc90a2c50d6222d35810a44c45202bdf07b3825980d362b3d04cc0ae0812d60fb904c9923c49044490a07de82fc819022ee30),
(0xcdf9bc9e36051,0x1bd4186201e3121191dac4f2a686b11309ac085226229015f989db896fe2c1605fe83ef8164608f125b102fc819022b8204960a5981f740078160302660527c2b5517dc83d9c1f7a0ee30),
(0x5efda7af1b257bc5e2b026fabea4f2f8315b,0x7440933224a0209c4dea01e315a600838089464be159f0ad8c11ec4ee30),
(0x337e6f278d9ab99ecf18,0x6d5016e92d340e322f951123821ac5f800666117691dac43a2202e21309ac0856e4092c134d8a5ac1f7400781603024f856aa2f670485023b85f7a0bf2064089a98967a099815c10099057500fbf03ce010fc5f720ee30)]
private def learned55 : Array (Nat × Nat) := #[
(0x337e6f278d9aba2f915b,0x1d1025689e88420013b5806ac5f80444a325f098b44ee2469d25a182cf856c608f622c80a61452582fba003c0b018127c2b5517b3823b85f7a0bf2064089a98967a099815c10099057500fbf03ce010fc5f720ee30),
(0x19bf3791a3cd2aaf68ad234da3959c,0x80012b401e300d589128c74440d0260a11b7c89a2029c338c98c8c85ba05f9003d0afc819022f6705b902f38180e2ee30),
(0xcdf9bc9e3602857b3c662b517b,0x78c067666f5313592d300ab820f525eb823205eee2dd002c00bf0c0c5a229d0481127689686092c14b301a6c52d60fba003c0b018127c2b55148503ef409f22985135312cf413302b8207dc823ec5ece0ee30),
(0x5efc9f317abd02be11a5be1,0x3b20300c47ca48591),
(0x19bf3793c6cd5caf6,0x744000f02b6823584c1601e3055083f1413a60410216e9268c4e702125337998c3c864620ff12f382f7c828c01d1014802ca05f880fc2047d8a5501f820c0717b382dc80d36296b0485023b85f7a0bf20640893e4530a26a625d403efc0f380b3d04cc0ae081f720ee30),
(0x19bf3793c6cd5cf18,0x1b48003515f10108c83a22795343588984d6042c8112d68bee800f02c06049f0ad545ece091a035312ea01f7e079c059e8266057040c1604b303ee40be44bc801689306c10144b0b17e302e6c1f7a0ee30),
(0x17bf8ad1562b41be1,0x48302cac089420162),
(0xcdf9bc9e366ae,0x80012b401e300d58bf20074440d0260a11b4846ce642333168a76891f62fc701480afcc4edc45f2260b02f201f8c06a625d401e7017360bf206408bd9c12cc0b3d05c1001e0580c099817dc83ef41f7e0ee30),
(0xcdf9bc9e36f18,0x2c0019c840de4062247b09f5885a2206414920094c49ae6043160f826a81682016305fa82e7442ba241712fb1145cd3240b0215e7016b45f7400781603024f856aa2f67048d03ee4121408ee17de82fc819022c1e15df8bf2413302ee30),
(0xcdf9bc9e3715b,0x42c0fc0682734ad024cc47444163226880764043201ab15ce81128c97c230f131689dc48b92269d25a182c9816c608f622f909640579c091a0496081e0580c0fb90485023b85f7a0bf206408aefc5f920998147d8bf281ece0ee30),
(0x4e26af8ad33d805359c,0x61b007648bf2007a1),
(0x19bf3793c6d5ed17b,0xb060672043a016005f9809240021898b45f8889da25a182f38127c20781603026605f72090a07de83f2411f62fca07b383f2c180e2ee30),
(0xcdf9bc9e36af6,0x191830d857be4146014803f3416e408ee17de82fc819022fc90),
(0x66fcde4f1b,0x12b407e010d58842c5f9003a220681305086ce66d212119a7688c5a229015fa8afcc5ba602d123b712780982c0fce07e5823ec5f940fc907de801e0580c099815f9032045ece0b4b048d025981f720ee30),
(0xcdf9bc9e2c251,0x1458265447106b9d02880a78811286b6c137e8a5ac15d82b4b036880d208f006b8207dc823881f9e0bf206408bd9c132e2ee30),
(0xcdf9bc84db15b,0x9e205c98ae7451520995012610a2c575044c6311699a980d362b3d07e801e881704096b02a59273053540b5005f90098483a2093f15aa8bee411f608d804c20bf3c19022f670),
(0x66fcde426d,0xdd201300a64c922c4ba82353001e0567a0c0605be824280b6a49a207e882e0812cc054b213090744127e2b5517dc823ec11b0098417e7832045ece0ee30),
(0x337e6f2,0x2438033a28d31492098ccd83e05ca13c819e705fa40bf502fb123ec1180254b24d502360127e2b5004c20bf3c12340b5517dc82fc819022f670),
(0xcdfbc6cd5cf16,0x11ac000f20f1819c052ca2ab5205998e888d4c40ba03fe82a8417762b3d00e419e7012582b8201918a2c056042def100f8acd04ef24238225709f58932e294f04730afc819022f6704dd0266050d263e936100ae6c1fa60ee30),
(0x9be4dedeb46f402b01c052202b,0x21281de8801464853),
(0x19bf78d9ab95aaf18,0x1e8e0f7704958bf541632024125ef0a4e444164392038a8914848cc217d03dc81f3c47762818145809e805102271926ec89fe08420286b10e41a39056042c81102080fa4d7880b0d04349bd9c113a235b00b21bf4c07cc290a07ea0308057360ee30),
(0x55ec92e55901489aeaf97a1,0x105806000d88058c1),
(0x19bf238925e2f4559014926c4d7be1,0x64503aa810640e180b2b01f293f5c061825e015f9032045ece0fd30),
(0x66fc92e55958c80a44d757d,0x82c027e03d802398bd9c13740fd30),
(0x337e47124bad615ab17a2ac80a493626b,0x105806000de001f114e991ed846726fd907ec02fc801f80c811),
(0xcdfbc6cd5cad5,0x3db0274c06726596346313671c5f2093917ed0198044ec0bfb14c18ada45bb0c39302a592f7c57f8276e107e02ca05bb8284503bc9bf581ece099814af8275806b603e6148500c8c9840274625de822745fa80fd305cd82fc819022ee30),
(0x66fde366ae,0x1f90036736eca9db890300bbb13ce03f6c02c86fd400208308057360bf206408bd9c1fa60ee30),
(0xcdfbc6e2b357d,0x3da049582c64181204eb02cc8a1a416300238011b83d9c05982fd305ea0a60c56f60b3d059283f7013302ee30),
(0x6f378d89aaaf808d69ea3508e26f678c6f82b7e028,0xeb0000f117882358522021e305b682594577820b331d110da441740365135313054133028b014349acd056042ee30),
(0x66fcd5f15d146a35233c6f6acf56fc4e046d,0x5960258806d207ed0052900c80154091400b00107cd73a022825d282fc819022f670),
(0xcdfbc6de2cf18,0x9a0013702ef856ea03a2113f102cc0a5e6bbc05b68a44005e220a531b4891e89fbe07fd17ef02a84056a41c834580ae3c56042f6703ec0acf4164a0fdc04cc0a4785668291704960a5ac066403e931918807c529e0bf2064088b1890d26c0914b3023a0181e0fdd04cb8bf4c11cc2ee30),
(0x66fde36f16,0x3bc83f801812296604740303c1fba04ae14cb8afc819022fd30)]
private def learned56 : Array (Nat × Nat) := #[
(0x19bf78dc5f5a70028,0x79a07f826ed92c3414ca073a34349b0245256236517b383f4c167a0b2507ee02660405c48ee17f082fc819022ee30),
(0x19bf78dc5f5a70471,0x3d1c1eee092b17ea82c6408a4224123dc81f3c516027a0144089c648ff04bc404358ac3407cc21643020821a4dece0bde159283f701214089d17f083f4c04202c811),
(0x19bf78dc5f5a71be1,0xf9e00be026792d8c57f20bc401fd111280f680bb3040d89e541ece098315bd82cf4164a0fdc04cc080b891dc2fe105f90084059022b6515fd8b0241fc60ee30),
(0x19bf78dd5f55aad38015a2cf7c115b,0x25f020fccff04b0104e709ed8531e2506344f923244a124f5e159c823d897a8298315bd82cf4164a0fdc04cc087045fa6093712ea8bd9c1fc20ee30),
(0x19bf78dab566f602937a80aeb3f9e1,0xef4042514bd8b99c46324b1901a911e18c9b24b5d03e7802f817880b0d02948ad301ece0fd304dd8a4f857a8298315bd82cf4164a0fdc04cc0a4281fc20ee30),
(0xcdfbc5c05737d,0x1ca2098f05828a6181ece0fd30),
(0xcdfbc6de30ad5,0x42503bd1399c4b002319203790070d2f628ce300208f68163205991458002f80ff04bc407f383f9810d62fe507f202fec52560c0905b28bf8c1fc4021014720bd9c1fa609bb149f0af5053062b7b059e82c941fb809981485000b8960428ee17f082fc819022ee30),
(0x66fde36f18,0xf6014580da44e906b2c05ce824580450487407270af5c06a44c16238c9376450d623ab153280590c082086934ea8b02452d60966048b83fa0005c4b0217b3823b857e40c81144e8bf841fa60ee30),
(0xcdfbc6d5aa471,0xf6c0d9c74e980ce4c4d24bfb12cb1a31897de0dd862a592bd857be2bfc15940b77047cc232323bc9afc819022f6704c18adec167a0b2507ee026605214089d17f083f4c1fd20ee30),
(0x19bf78dab577c357d,0x63005f00f6804202b1901de9afe40056444a03da00c3019022bd414c18adec167a0b2507ee0266057880b95147d8bfa41ece0b651495830241fd40ee30),
(0xcdfbc6d5abbe1,0xb19038f88f68c520210a05fe022c81b38abc30114926d4182423fa346702c984bca2158034e83fac17a8298315bd82cf4164a0fdc04cc0a3b85fc20bf206408bfa416ca292b05fd8b0241fd40ee30),
(0x19bf78dab56afb15b,0xdcc0fe5428492c941fb808ee17f082fc81902292b05fd8b0241fd40fec0),
(0x19bf78dab562b4d38,0x119c07e7000208ea007b40fe6058c830500e3e290223db082f8052021c311080aff019022bd414c18adec17880b95147d8bfa41ece0b6515cc0afec46ca092b060483fa8167a0b2507ee026605fd80ee30),
(0xcdfbc6d5ab57d,0x8c6046700ef40dcc0fee07f683d9c13062b7b059e82c941fb8099814770bf8417e40c8115fd8b0241fd40ee30),
(0x66fde36ad5,0x3e78305001ea47b612cb19d6c467263bd0404189a49fdc04a7146702c9842b0069d07f783fb017f62c0907f50260c56f60b3d059283f70133028ee17f082fc819022ee30),
(0x337ef1b,0x60b02f7c4edc2ddc142280c8c9812296607f803fa4113a2fe105f9032045fa60ee30),
(0x66fd5aa471,0x2128399c433e4365020e0acf4164a0e6500838b9800750428b04ca89bbc52560b9d00b5816b41eeea64e118c92670560a0c2a114d09ce8d3aa2fd3049d0a38811d4202e24770afc80b6a486b13d112350523a021014720a3ec11b00c81160302df411d04e9424c20bfc41ece0ee30),
(0x337ead5,0x109404e24e67172e88d9417880e60026712cf41fce0995159281adc52560b9815fa8ae6c58120c2007f902350523a086b12da900b8980c021013d1123b856fa08e4147413f4c11c40bf2074a123ec11b0098417f8832045ece0ee30),
(0x19bfabebc5851f59e,0x2cf40d360894217b10e20093c428b0288093d4932a252f22d502e74020e239410550019081984fd3049d0adcc1d28498414e60a6a816a00bf206408bfc417040c0914b301bf452d60aec15a583fcc1366049b03688265c5ece0ee30),
(0x337f57d78b0a3c0511e1,0x88203fb11f008d4c4819227a90a7c567a05aa044a10bd00710028b04ca8878c173a096512880a7880a5e493a15a802e08125826fd14b582bb056960a6507e98302452cc0ff3024d81b44132e2f67025308ae8536608e207f882fc819022ee30),
(0x19bfabebc5851e028,0x7fe035311bcc4e322758159e803d440f4224c05b61041c915248f707fa824e8539829aa05a802fc817040c0914b3007440a96493f15aa8bfcc1fe20c8114a7826885fe80ee30),
(0x19bfabe8458decf1e,0x59e81a6c112842f621c400a2c132a2b9d02880a78819022f6707f882e080dfa296b05760ad2c1fe60ee30),
(0xcdfd5f5e2c6b6,0xf7c024c034d8a2a4967a052f35b613fdc16fe085125de8bf4c11c409cc14d502d4017e40b8204b58302452cc01d102a5924fc56aa2ff307f8832045344249b03688265c5ece0ee30),
(0xcdfd5f422c251,0x39883fdc51286b6c16048a5981fe60ee30),
(0xcdfd5f5e2c028,0xda406ca2ff614b582cf41ff206d104cb8bd9c17040ff30),
(0xcdfd5f5e2c6f6,0x53580c3c1fee063b14710273052cc08c0148d007440a96493f15aa8bfe40bf02bf5101909e704c7a4ffa07fc01b4413540b5007f882fc81902249b04cb8bd9c17040ff30),
(0xcdfd5f5e2c28f,0x11901f008fec4819227a916a8053e22f401458265441220b9d04b28a7880a5e48a901a911c649fe8093a14960952c927e2b55153283f4c1812296604d109298457429b3047103fe417ea203213ce098f49ff40ff8036883fcc13540b5007f882fc81902249b04cb8bd9c1ff60ee30),
(0x66feafaf16,0xda408f44ffc03710bfec0064279c131e93fe81ff006d1024d8265c5ece09aa05a803fc417e40c8114b58302452cc0ff30),
(0x337f57d,0xa2c132a20f635ce80da443e04b2c06038a458182c4e4e143a014605baca37426ed881e041b825b5260301ce8cf44489d15be83ff414ca0fd3048b825ac0a96493f15aa88eac53aa2c0914b303fcc11b0098417f8832045ece0ee30),
(0x337e251,0x60b05bf8878c08d4432214b2893d48ea44ee605b60a4a85704092c15cb80d2011c40bf2047309a9411b40ffe046c026105902239c26048a5981fe603d4149d0bfc41fa60ee30),
(0x337e28f,0xf18182cd2ca256d229791a9881dc210713538957041ea47dc035e194e44de6652603ac08294122e092c149f8ad5445e20b5001a4023880646201f14a781a9411b408d804c208e7087a8293a17f883f4c1ffc0c0914b302fc819022b3d07ff82e081fe60ee30),
(0x19bf,0x1658082201b480a2060000fff000f8a53c0d4a0348046d03ff807384c0914b5825981fe608d801ea0a3881308293a17f883f4c17e40c811)]
private def learned57 : Array (Nat × Nat) := #[
(0x15aaf16,0x5e5804145d340051370b0a66056b849cc234683a1c1d32456704d5026d057022b7a14740a65c5dc610010),
(0xf1b1369accb3b9c1,0x1d603f100710ad7020020ee30),
(0x15ab15878d9bcaf7c48d136abd8d1915b,0x38341c2c256a25b38113057ac210510289c00c1e0020b613731831c81ee081c10bf01ad482ca4957247880ce8a0040b9b05e082bb4538a30010),
(0x4f778dabdab3b9c1,0xbd702ae8166056b810010),
(0x13dc51aaf6459ab662b4d7b,0x28c018044774074813f381cb85dc610010),
(0x15ab158bdf6f8452379d,0x364c0bd428e4168782df420040ee30),
(0x157d56abc6cde57be14680a15ed15b,0x38a009b15ba8879044e66c0401b01016cc14220e2301f00c00442e2bd600ca92ef896ce256a06158afac470223d223188acf41346281c10bf00e386008295722f90a428173606dc260302df417e4100705740b41092083002013b0af041dc610010),
(0x9ee28d6bdabda2b468c,0x4018170a2aed1),
(0xabeab55e366f2bdf0a340506f6,0x360006a00d2c13904c23210b91a5496ce06db244b880a4415826ac05f588bbc87a44b3d080481cb860100bcd148502df417360bc100f5017140706100705740b41092083002027c8a6145dc610010),
(0xabeab55e366f2bdf0a3405115b,0x5c4040204be426dc260302df420040ee30),
(0x4f778d8a3491ad7b8bdc569a7068c,0x828106cd846286430061a3f087e22b9c122c1a7680a304594360b01f9c20124b85157689cb85dc610010),
(0xad578d89c77c26f77ad2351a7aaf6,0x58e00d8095e805df004e10cf44f0c6ee30),
(0xabeab548e2f1b3795ef851a028,0xc230006182e0982c09fe18068201858382925147e109c057ac221725f588f48967a100c0348903c08bfe472e180582ef42014090a05e702e6c178206dc260302df403d405c5000c0401c15d02d0424820c0081dc610010),
(0x2b55e366f2ace1a3516668e,0xe0d070b08fc44ad4456035f182d0802fc10010),
(0x2b562b0f1b379124405315b,0x22602d9c57ac256a010b930ac57d6300f0373199601272284420a49307842fc0bf005d40a55c8a5c28f1080102e6c178210010),
(0x56abc6c51ad7b9bdc5ee2b468c,0x37a034882fbc20183009248501b70980c0b7d080101cb860020ee30),
(0x27b91b77c228d6bdc5ec05315a57b6701a708d9,0x4140d666c23123a10280c3b063b2260f09b6c97502549101489bac0fce100633a40acc44e5c30010),
(0x9eef1b3791abaf7dbe1146b5ee2f60298ad09a95ecd38,0x308c0db641d831b809f9c02e44c1e15d40a66817ac221725f5880944a4a301205cd840140e5c30010),
(0x56abc6cde57bedf08a35af737b8bd80a62b4af6,0x44b82d9c4ccc269508098301c52140b9b05e081cb8567a101105be840081dc610010),
(0x55f55aa47178d9bcaf7c28d,0x30184608fc210b90fc457d6254633489307856842518205c10de8963a2bfd060b027f857de1014080881cb86020100e000c0171403d41007029091b7095d02904160302df420040b9b05e0834109dc610010),
(0x2afaad5bdf456d5ec48c,0x1738080d220d91cf0420a4bdf01801b08c4468687e27042259092fa22353027186d893060b530478826748c62281c14ab940081dc610010),
(0x55f55aaf1b3795ef805715b,0x4010167a227611b29404057a8301605e4097c856fa0904180102e6c17820ee30),
(0x15ab15878ddefb7c315a136abd9a70d7a,0x1ec80db4610521ca0a720001a43a8209092c705336436020ea906eccd002bb8239b0151042220915258c8a4f45738259718038b43c099c2b7d080281cb852141002039e0aff01dc610010),
(0x116717d8bd8140d6517e,0x203412fa223530db1260c16a6044f04a1908b857380ee30),
(0xce034e22ff19c,0x8281accd7ac10010),
(0x27bef8516715a58bbd6c93b37f,0x3400260c06c02594006a0308c939046db201489cb85dc610010),
(0x1e2ef5b0281276b4248c,0x1b6812c841bb30db1260c16a60ee30),
(0x56ac561e377bedf0ab6516715a1369a315ecd38,0x1e282d304cb86c9102ca1832497a8301c03d908414a0360915280d0406408684518136d91804405226eb03a409f9c0ea05018039e0aff0200a072e1485040081dc610010),
(0x56ac561e3646dbdf6f855b28b38ad09b4d18af6,0x2d9c112e2695045d8971417e40d0f21800a390a03a0b7d080101cb860020ee30),
(0x941e362578ae34e22fb79d,0x65c000619e2091f8493d16028165c5a1e0ee30),
(0x78da2cc92e55a7ceb4e22ff19c,0x82504e890c50c36c498305a98140408b0301a31f882be81dc610010),
(0x4a0f1bbdf22cc92e2578ae1569f3ad38,0x4141846241b30061a190d1f8502005ce0a7680030101f039e0aff01dc610010)]
private def learned58 : Array (Nat × Nat) := #[
(0x2b562b0f1b3575efb7c2ad9015a2ce2b4028,0x2e28343c8d2268e428108083c57c40518205c103c096d20aef04ff0a708203c0b3d113b08d9496fa100205cd81cb860020ee30),
(0x15ab15878d91b6f7dbe114645695ec26d,0x80f009e897302bfb1),
(0x56a91b516715a014abdb3806b369c45f48d719c,0x24800e3e098315f808e4c029264c5028c0a4e40dd6001c05ce000600a8c056015eb9130c2034259721f8815741376290a080101cb85dc610010),
(0x2b55e3646d8ad09b233a8f3,0x106000699ef4c99e401c32f991eecc98a63dd24cd915ccc37661d524c182f5002220736080103078522a4478174391cb85dc610010),
(0x15ab15878d9bcaf7dbe11472b6516715a014abd84d8d38,0xb301f9c127221ea00a49401c17e00b1908128266820480b4205f581cf049a62bfc05cd82f04200a072e148504008183c30010),
(0xad58ac3c6cde57bedf08a322b4af6,0xd2200f022e2805dc5a1e46e6047214098183c302305be8400817360b6813970c08817f6292b05cc0af0420020ee30),
(0xad578d9bcaf7c28e8ad00a55eed38,0xe3e0bd415ce0260c603423930130194604030054602cb90fc4204a2bf01306124e417fa4b4205f581cf049a62bfc03970a64415de0b9b05e08160c179a0bce060f0ac745dc610010),
(0x2afaad5238bc6cde57be,0x2e28343c8d2268e42814003c093841027081101cb8602e0bfb149582e6056d03015068212df41208300205cd82f0420020ee30),
(0x157d56a91c5e366f2,0x60f00360575025bf146e90f4802cc4b3d0737039b4148a878e05a10011c09862beb05349a48892a0092520f909f241008002c220b8b01411c8293d15810a4dc5ae60d0f018789754423a249c081482e6c1782090a05be840081dc610010),
(0x11c48eef1b379925eb3b7be13823dc056d38,0xbde01208a4e45632220b2242915d804c005e112730c068c2fa0b9c13b48b7700bd42bfc002082e185374055d05a302f58065670010),
(0xabeab548e2f1b,0x5c5068791a44d1c8502b049580de8982c299105f78260c4f0c0393040c097fc94ca44c3028c09cb84b2a49bb102080590c6b6089d11959c0a816fa03e614850400820020ee30),
(0x56ac561e357bedf09bc95ec28d,0x67a0806136d8a6d418160b6204a61027097504beb117780094567a0172059880a78a012099501c1807a8200e0ae8148502df411d427a2280102f0420020ee30),
(0x1e2ed3a59bef848daaf6bced5ed1eed389bede7ebc248c,0x580dc88d9c4222108308500458e43dd2450995ccc37661d524a89248c88fc265c03188a6e09c4807bc24c182d4c180c04c3149e8b43c16fa0ba404928b5cc1dc610010),
(0x1e2fbe157b0a422f737d136de7e6f4491,0xe1c0222136d88024ccb8223e11aa9a428163229b20),
(0x3c5c8e2f1a69d2cdf7c26ae57b00adaf4290abdb4e26fa028,0x1474092324891264c0770265c00ea03890205c2b5305dc12f50205e002c25d2037b0c4ec2365260302cc0098629d515cd824f44dac4d0f05be824945ae601ea12a20ac645dc610010),
(0x3c5c8e2f1a69d2cdf7c246d57b0a3052157b69c4df405226d,0x102e05ea01950605e065c1602837b0d298493905d4109e8966004c314ea8b5cc127a2d0f00f50a65457302b7d02a20ac645dc610010),
(0x1e2ef1a69d2cdf7c246d57b5e751e757b69c4df44d848c,0x1d403dd9c0b84ae6602c23c41248c923a2824109911314c7ba41d5223f098c453704e2403de1260c16a604c316b9824f45a1e0b7d02a20b0785dc610010),
(0x1e2e47178d34e966f7bedf09bc8d5caf61460a42af6d38,0x49c838785b12289612d401b6c4940265c111f09e2093640c05037600d54c9ca2bd41819040c4206005ea147e824281736092b024b8ada05ae6093d1687807a8532a2b9815be82c645dc610010),
(0x56ac5608e2f1abdf6f84de4af6,0x8e40819809a0927a30071687807a8532a2b98181682df411d42478174391cb84f44500204c20af0420020ee30),
(0x78d1bc95ef79c,0x5fe82e24170a029e24ca80e0c03d410010),
(0xd3adf0abdef3a8f369c4df6b7e26d,0x389016a60bb825ea01bb04eee2b6902618b5cc1dc610010),
(0x34eaf7dbe11389ab95ef15cbcec5ed1e6d38,0x1c48098305a982f500dd825a812c1809d8206c065c13c4117a849862bcd06b9830141dc610010),
(0x2b562b047178d5efb7c26f2,0x472040dc1632293d18038b43c206a00b824ff0c0d017820bce05be8400811d42ee30),
(0x3c5c8e339ddf09bcd2f6ad8adfa354d32028,0x41e8153816562292146e01044cba24b0e036b8b54c1bc624f915be82cc013aa2bc304da80bccd2700ee30),
(0x56a91c5e35be1379abd9a7179c,0x59600054122c058622d40354c5c56017215dd8058860720b89130e02018067a66db1611800944e3a4b3d049c0242457300b85059882654070601ea048502df4166004c314750a7545d0e472e13d112610411669b501799c00820020ee30),
(0x56ac5608e2f1abdf6f85eb0af6,0xe1d022d8a4e44eba2e1e12e20a25841fa25a802258928043ee065c16f009d048f1049b2058c8aba00822030416028401c5ae6103a049e8b7700bd42bdf018018f985214035b00459c0e020040ee30),
(0x56a91c5e35be1379abdda7179c,0x40e4100c0b1d0593805c808226e2b40061308c1712271d260b02ff412122b9805c282654070601ea02618a3a8411669b501799c00820020ee30),
(0x56ac5608e2f1abdf6f855eed38,0x387408b6293913ae8b8784b882896107e896a0089624a0132e0b7804f1049b2058c8aba008220c0508038b5cc2078093d16ee017a857f803e6148500d6c0116703804ff0adf420040ee30),
(0x2b55e34d39,0x2e28343c927e28e425be8400820020ee30),
(0xabeab548e37be,0x6d6081d891a4a07a3038039e0b4109208300205fe040f8205810010),
(0x55f55aa471,0x183c00d815d4096fc51ba4a1100b312cf41cdc0e6d0522a1e3817360b42002382f0417d60a69349112540124a439c13e482010005844171602824f45604293716b98343c061e25d5108e89270207e103e02618a3a86058090a05be840081dc610010),
(0x3c5e2b06f356c80ad16648ddf0b4e1af715d,0x10500289a678531e25cd31b711eac5ebc2957259c81f9c418e459420fa025f083822bd41)]
private def learned59 : Array (Nat × Nat) := #[
(0x9ee470246bc6d5ecd389bdc5722ff5be,0x1632073611ed1c0680ff21005005f01cb8568c08ce05930b08c5048085205b28ae6c5840092b05fd8b02417a830010),
(0x27bef85eb75bf,0x1481b6c503810010),
(0x78bc5608e0f1bdf0abd9a7179c,0x3da058c81fe40e3e20be03970ae70168c08ce05930c1085846282404290410c20820748100c0171403d4090a05b28adc85730292b05fd8b02417a8298315bd82cf4164a0b9b161002df420020ee30),
(0x78bc5608e0f1bbdf6f855ecd38,0xd7806b9841100bd42ee30),
(0x2b54d5ed39,0x2e28343c901068e425be8400820020ee30),
(0x11c0922d3878dabde2fe75b,0xb19039b08f68e03407f902731a4ac16ba272e12849a39c564a0b9b161002fec581210010),
(0x2383c6e6f675a,0x3da015882c640aba298f012092d4815e2292b060482f78564a0b9b161000b3056e430010),
(0x11c0922d3878dabde2fa75b,0x23b058c8ae7007b4704713fc824ac16ba272e12849a39c564a0b9b161002fec581210010),
(0xabeab55e377be,0xd94058c8412044825049039e0c1144bd42d0424820af7857a8298315bd82cf4164a0b7d080102ff0208c0b9b1610041001dc610010),
(0x55f55ab7bf,0x6ae046700f680f1c0628058c8011c05bc22e11492900b0882e2c05049e8ac08526e2d7306878175449380ba0149582fec58120bde14c18adec167a0b2505be84008208c0b9b16100410020020ee30),
(0x2afaad5,0x6bc035cc03d4299518250b4108bd4304b082302e6057362c0906100410020020ee30),
(0x1e36f1c,0x40a009c0965630010),
(0x34e77c2f1b13512bde2c97b78c1bcab38028,0x58e00d808f0a2d19227f88c4800a26b6105ae1159c173e2261304699a9885de492518268265c5dc610010),
(0xd1af1b78b45fcde4051,0xbe3010782dfc0a02408d23598ae7c16ea256734cd12be8132e30010),
(0x34e77c2f1b137b468da737f,0x1b002c700f60078510a082494609a0ee30),
(0x56a6f85e36f16bce1ab9e306f2,0x19b002a8535402c6221612d30186423c521b9813fca0a0031205b082e7c4c80226130469c13844c826a6217792ea0209e04c635aa881e0580c069b159e826605704096b04928c13411cc299714d108e0c0fe8279c021f8ae7060020ee30),
(0x2b537c2f1b78b5e70d5cf18,0x1acc16ea300302b399064065669ba082882e705812296608268265c4f3810010),
(0x2b537c2f1b78b45f6f386ae,0x414009fe231204c112d840102256705f68ae7c411a6264135310bbc97500b5722348c148087e279c05aa8b02452cc0b3d05c1001e0580c099814cb88e0c20020ee30),
(0x59bbc6e37cf16bcf1abde306f2,0x25780e5423ce25a60013c078a4b7515ae110b0caba2b2e05d282fd4121229aa13a39145ccb9470010),
(0x2b51e371be78b5e78d5ef18,0x5df0083c01c427cd23598add44ace641903ec08cace0a80b9c15bc8a4681812296608268265c60020ee30),
(0x15a9be178dbc5a2fb79c,0x12bc072a11e712d30009e03c525ba8ad708858690912ae8acb8083e4ba505fa826a84e8e45ca32348c15420a607f410f502de452340c0914b302494609a10010),
(0xad4df0bc6de2d79dace9bc9a34695,0x2de830c853542373019b093fc81542785316312c7046c0498825ee01eb40ab62b9f159e0b47104c2608d35aa8a59800f02c0604928c13411cc2997168781318cd362b3d04cc0ae0812d60ee30),
(0xabeef85e36f16,0x20aa0d1a43ce0aea04d4c105705fa81d1c96c2032b14cd0165c4d162d0f082b0038c523c2b79148d0302452cc0b3d05c1001e0580c0998182602494609a0ee30),
(0x2b51e2f15868d8a3f38315d,0x404053000710a8a851da4ee30),
(0xad4bdf3c6de2f15878c1bca338028,0xc16028c0c0148e5c2b3e2193041640d6624ff226408984c6d226a621b28ad5452cc096b059e82e0812140b9c15eb030c44aba00781603026605dc610010),
(0xad4bdf3c6de2f15878c09b4de519c,0xe5c06eb347892f5c97504b1d282d01574121410010),
(0x15a97bedf0bc6de2f158bce3c60d5c6f2,0x836086435150030c048e07f204ab8ad3000a203c5227f9414004c26312013209a9885de436915d402cb016c208fc25ae1266820b60b5514b3025ac167a0b82003c0b018133025c501c181fd043684b9c13ce010fc5dc610010),
(0xad4bdf6f85e36f178ac5e71e306ae,0x28c01cb85030004100b21c1701776279c06048a5981dc610010),
(0x8b478c1abcde519c,0x2fd40bec4ba510338957417ac10010),
(0x56a6f85e36f181361bc9a34028,0xce105002fb1899042c6491a05c30b07845464b551),
(0xad4df0bc6de2f37b56bbc60d5e6f2,0x338308c4bec65a825fa8960c183e2c3615150091c12ae268d143399db0a0be0b6102260a3f0a0bc0bce05aa8a46800f02c0605df8a66060020ee30),
(0x146bc6de2e6f3,0xbd7060b117fc8a30255d03970810406566164344e8b0245dc610010)]
private def learned60 : Array (Nat × Nat) := #[
(0x56a5efb7c2f1b78bc562f38f18,0x20c0105d0830825980b8a09aa00ae8ad0c003000781603026605dc610010),
(0x2b537c24af78bc561a30f192ce8a3da3759c,0x25740cce236020289828460b22202042909e348a600b3e140e09cb81dc610010),
(0x15a9be1257bc5e2b137b68c3c64b3a55b1479a544df19c,0x13fc1304444e303810adc81864247028c0a55c60c6055d05eb02d545dc610010),
(0x6f8495f15868c3c644e66958cee7026fd59c,0x1a580d804bce095d227f8199c40a2678d259f093780b6a0ee30),
(0xad4df0bc6de2f1589bda5eda30f192ce8140ab66ae,0xadc048e051814ab8c19420a0031205b082d70a0c80264135310bbc89f22ba8021f89e7016aa2b3d05c1001e0580c099814bc8a7545812236915960259812d60ee30),
(0xad4df092bde2f1589bdb461e3259d2ad8a3cd5ed1b,0x2ff82f5c986c2c1621238146052ae306305aa8b02452cc0ee30),
(0xad4df0c5604e2d1878c9674d5e26c8cee701f3b59c,0x1420360127d825748cb4266712c588144ced8078d243382c980d1a05b504d5005745dc610010),
(0x2b52f7dbe178dbc5e2b179c,0x2ff81998586c2bb411238146052ae306802260ad708aba306705df8c19806d22b2c04ed12d5c92025062039e0ad0c0030038302e282d5452d60c09103c0b01813302bce0830825981dc610010),
(0xad478bde762b537b,0x5150091c180a2b551),
(0x56a5efb7c2f1b78bc5626f4028,0x1b6c0cb8270e15150305899ee01fe031800d80440a2b1c05a6084844680255b226408984c4c826a624ec0acf417040925182682428127a22a325aa8c18412cc08fc22cb8ac085a1e099818348230052340ee30),
(0x55f6f7cf1b,0xe540b4c04af083d4879c4d1a43ce0afd4175025f628358230060d4029715b0826680a4a259714ab888b4d604268b1687841a420c20904182c02494609a069b103c0acf4180c099815c10246812cc096b0826034109dc610010),
(0x137a8df4564de4695,0x156c1a3882613687835180b8a30010),
(0x78d4deab3a4af8ada35a38179e,0xcd8015429aa033192d4001ea49ab0),
(0x346defb7c2f1a9bd4d69e3a4af347bc584da6f2,0xcc03be1b46d60dc0b4505d411a9820da0525111699318c2fc2b3d049e8b43c1a8c05c514928a65c534430010),
(0x15a97bedf0bc69e2c6ae,0xef8020521a00956c97080709345d1b7a88d4c4360217481f940876706f05dd89e7013b02b79148d0302452cc0b7305e50b558527a2d0f003c0b0180d362b3d06a301714527e2b5515c1025ac1dc610010),
(0x2cdde34f188df3c58d5e6f2,0x26ac16a04d1a44d50afd40b9467472),
(0x238bc6a6f4b39ace92be2b6af68e01ad451f79e,0x31d817fc5096239413ac0998ca0dc40f524d5835180b8a30010),
(0xabedef9e2c028,0x14701d60d22020d4148a01dec5a2c0134106609c704ef8669e283901464570808ba31b010da44fca016321b28b054122e096b04ec0a30042fc2b7305e50acf41704093d103c0b018129e099714d10a6cc177e243b33a090c1060e2107004928b43c1a8c0b79148d035584b8a293f183602d545a084c0914b3041301dc610010),
(0x15a8f1a8acc56d5ec6af02447004e179e,0x6d200a5223d117fc4064239414d50198c8ea20b500837103d49356096b06048a59802fc2b7305e5081e0580c0d4602e28a4fc56aa30010),
(0x55f6f7cf16,0x137400640962123d0acb046d20d1744880a4501a2c00cc13be19a78a0e802e9183981d04887667d101820c1c420e009b304d10a65c529e096b05bc8a4681812296600bf0adcc1794293d168783518124a2d5612e28a4fc60d80b551826034109dc610010),
(0x69dc5ec95ef17abdce76f3f9e1,0x8c304a88aed8914206770),
(0x56a5efb7c2f1a78bc560de4028,0x30580e1c000c136d8997054540cf705f4018c0040a307602ad913204586226133fa989904d4c496604ec0a30052340b3d05c1024945aac207816030242804d0493d11519343c1a8c05c5149f8ad545dc610010),
(0x119f78be785eba051,0x374011b8d298490a0),
(0x2b52f7dbe178d3c5e2b06f2,0x9510336081a052bc23a9360f81e40cf382ba8183c0231c580e2bfd15bf80984825e20f522ad83475a0ee052515fa808b4cbec48c0148d024945aac269b159e82e0812d6077323d1124e85354015d14c90343c1a8c05c5149f8ad5460020ee30),
(0x2b537c319f9bd3c5cde779e,0xda4165800f6248b004bc0b500d531463918c4980e2c16231a921904dd020f5248b825ac0648293d16878351813aa289d1045990441aac25c516048a5981dc610010),
(0x2afb7be,0x1aa802c3029280da4443a6d1835960301c522c0c1622d4000304db6265c183d010440116707905e7833c407cc26d624820a42820ea069b149e8acf41aac2d0f06a301714527e293a18360341096aa2b82048b825ac13b02c0914b30413020020ee30),
(0x157d,0x334015b8139c079a226412a092fb0175008c303ce024dc479c2bf5051b03451147265e3002380bc0054645f625a08248892a0092521ce0905c40f028c015810acf4180c0a2f06ab0b43c1a8c05d5108e8927020f60c0914ec0a59812340b8205aa8c1301dc610010),
(0x17be,0x17dc107c0),
(0x137d,0x1734107c0),
(0xd36,0x181e107c0),
(0x179c,0x12702002107d0),
(0x179e,0x4742100107d0)]
private def learned61 : Array (Nat × Nat) := #[
(0x137b,0x1f082100107e0),
(0x251,0x1a8c10800),
(0xf19,0x343c210610800),
(0xf1c,0x35cc1dc610800),
(0x157b,0x4a420f810800),
(0x135b,0x137c10820),
(0x117c,0x160410840),
(0x117a,0x127a10840),
(0x17a0,0x15e410860),
(0x115a,0x338211210860),
(0x159c,0x5f8200210870),
(0x11be,0x105c20fa10880),
(0xf17,0x255c2118108b0),
(0x1be1,0x2494210a108d0),
(0xad5,0x23a020fe108e0),
(0x0,0x146a1081084504004211a108408440423c2120108e0)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12,learned13,learned14,learned15,learned16,learned17,learned18,learned19,learned20,learned21,learned22,learned23,learned24,learned25,learned26,learned27,learned28,learned29,learned30,learned31,learned32,learned33,learned34,learned35,learned36,learned37,learned38,learned39,learned40,learned41,learned42,learned43,learned44,learned45,learned46,learned47,learned48,learned49,learned50,learned51,learned52,learned53,learned54,learned55,learned56,learned57,learned58,learned59,learned60,learned61]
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
      let idx := (w >>> 4) % 8192 - 1
      let slot := w % 16
      let loc := if slot = 15 then exceptional[idx]! else (idx,slot)
      (loc.1,lookupUnit loc.1 loc.2) :: unpackHints fuel (w >>> 17)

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
private theorem block2273 : checkWindow 2273 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2337 : checkWindow 2337 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2401 : checkWindow 2401 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2465 : checkWindow 2465 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2529 : checkWindow 2529 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2593 : checkWindow 2593 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2657 : checkWindow 2657 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2721 : checkWindow 2721 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2785 : checkWindow 2785 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2849 : checkWindow 2849 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2913 : checkWindow 2913 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2977 : checkWindow 2977 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3041 : checkWindow 3041 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3105 : checkWindow 3105 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3169 : checkWindow 3169 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3233 : checkWindow 3233 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3297 : checkWindow 3297 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3361 : checkWindow 3361 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3425 : checkWindow 3425 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3489 : checkWindow 3489 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3553 : checkWindow 3553 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3617 : checkWindow 3617 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3681 : checkWindow 3681 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3745 : checkWindow 3745 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3809 : checkWindow 3809 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3873 : checkWindow 3873 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3937 : checkWindow 3937 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4001 : checkWindow 4001 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4065 : checkWindow 4065 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4129 : checkWindow 4129 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4193 : checkWindow 4193 48 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h3233 : i < 3233
  ·
    by_cases h2721 : i < 2721
    ·
      by_cases h2465 : i < 2465
      ·
        by_cases h2337 : i < 2337
        ·
          exact window_sound block2273 (by omega) (by omega)
        ·
          by_cases h2401 : i < 2401
          ·
            exact window_sound block2337 (by omega) (by omega)
          ·
            exact window_sound block2401 (by omega) (by omega)
      ·
        by_cases h2593 : i < 2593
        ·
          by_cases h2529 : i < 2529
          ·
            exact window_sound block2465 (by omega) (by omega)
          ·
            exact window_sound block2529 (by omega) (by omega)
        ·
          by_cases h2657 : i < 2657
          ·
            exact window_sound block2593 (by omega) (by omega)
          ·
            exact window_sound block2657 (by omega) (by omega)
    ·
      by_cases h2977 : i < 2977
      ·
        by_cases h2849 : i < 2849
        ·
          by_cases h2785 : i < 2785
          ·
            exact window_sound block2721 (by omega) (by omega)
          ·
            exact window_sound block2785 (by omega) (by omega)
        ·
          by_cases h2913 : i < 2913
          ·
            exact window_sound block2849 (by omega) (by omega)
          ·
            exact window_sound block2913 (by omega) (by omega)
      ·
        by_cases h3105 : i < 3105
        ·
          by_cases h3041 : i < 3041
          ·
            exact window_sound block2977 (by omega) (by omega)
          ·
            exact window_sound block3041 (by omega) (by omega)
        ·
          by_cases h3169 : i < 3169
          ·
            exact window_sound block3105 (by omega) (by omega)
          ·
            exact window_sound block3169 (by omega) (by omega)
  ·
    by_cases h3745 : i < 3745
    ·
      by_cases h3489 : i < 3489
      ·
        by_cases h3361 : i < 3361
        ·
          by_cases h3297 : i < 3297
          ·
            exact window_sound block3233 (by omega) (by omega)
          ·
            exact window_sound block3297 (by omega) (by omega)
        ·
          by_cases h3425 : i < 3425
          ·
            exact window_sound block3361 (by omega) (by omega)
          ·
            exact window_sound block3425 (by omega) (by omega)
      ·
        by_cases h3617 : i < 3617
        ·
          by_cases h3553 : i < 3553
          ·
            exact window_sound block3489 (by omega) (by omega)
          ·
            exact window_sound block3553 (by omega) (by omega)
        ·
          by_cases h3681 : i < 3681
          ·
            exact window_sound block3617 (by omega) (by omega)
          ·
            exact window_sound block3681 (by omega) (by omega)
    ·
      by_cases h4001 : i < 4001
      ·
        by_cases h3873 : i < 3873
        ·
          by_cases h3809 : i < 3809
          ·
            exact window_sound block3745 (by omega) (by omega)
          ·
            exact window_sound block3809 (by omega) (by omega)
        ·
          by_cases h3937 : i < 3937
          ·
            exact window_sound block3873 (by omega) (by omega)
          ·
            exact window_sound block3937 (by omega) (by omega)
      ·
        by_cases h4129 : i < 4129
        ·
          by_cases h4065 : i < 4065
          ·
            exact window_sound block4001 (by omega) (by omega)
          ·
            exact window_sound block4065 (by omega) (by omega)
        ·
          by_cases h4193 : i < 4193
          ·
            exact window_sound block4129 (by omega) (by omega)
          ·
            exact window_sound block4193 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapBranch
open OMA.CupCapBranch in
theorem oma_aux_982557879b : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro g hp hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9
  apply anchored hp
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> grind only

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4]
  intros
  have aux2 := oma_aux_982557879b
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2] at aux2
  apply aux2
  all_goals assumption
