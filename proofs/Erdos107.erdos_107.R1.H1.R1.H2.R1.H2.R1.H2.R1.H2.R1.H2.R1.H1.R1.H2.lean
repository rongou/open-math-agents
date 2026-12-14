import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  h 6 7 8 = true ∧ h 7 8 9 = true ∧ h 4 5 6 = false ∧ h 1 2 3 = true ∧ h 11 12 13 = true ∧ h 2 7 8 = true ∧ h 9 10 11 = true ∧ h 6 8 10 = false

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
  | 3 => [lit 1 2 3 true]
  | 4 => [lit 11 12 13 true]
  | 17 => [lit 2 7 8 true]
  | 18 => [lit 9 10 11 true]
  | 19 => [lit 6 8 10 false]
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

private def premiseCount : Nat := 1264
private def finalIndex : Nat := 2268
private def premiseWords : Array Nat := #[
0x1fdb480e151cfecf0000000416b4d88f1294f84f01b6a42d00c8642d1fdb94ee10a4f4300130e40d1f50e80e1f94e80e152af8501970ea8e1fdb0e8e001b94e71b751caf14eca86e1fae420e1b95def019715cf000170c4914c59a3001b74c8d00130ea801db6ecd10d8fa8f1fd94e0e1b2cfc9012b5168f1b14fccf00150e29,
0x1db9471aeca86e1eec864e0130e20d173b9f0f0010ca8712b4f88f01db70ad14e59a301b6cfc9000130ca8196f5c901fb9420e12b4d84f01fdb6cd1b88420e1ceca64e1b94e82e0ca62e1010d95a8f0130ec4d152afa901b499c50150d9c500a98fa4f01fdb2cd12b8fa8f1db91ecf1728f8701d95bef001db086d0128642d,
0x1b7086d190afa50016a842d01db4ecd1d94fed001752a6d171b5cef01b2842d14c4f8301294f66f01750a6d1d3b9f0f0c86f050194fde900015064916b5186f001db94918ec420e001fdb89001b96ca1db9484e1086fa501db95eef1714f8cf0eca420e0172ca6d12b4fa8f000ca64912b5166f190cfc90124294101270fa4f,
0x1d8e420e0ca6f45010b4fa8f10c75a501db4842e194eca8e1b70fccf1db95eaf01db2cad12d6fc8f001fd4e701db0ecd1da8420e190f5a901276da4f000e864501fb8e8d10a8f65016e4983000150a4901fb728d1db95f2f1db6ea8e1f4eca8e1d4cfe900016e84700130e8800c6420d001b90e701db968d01fd752d0a70f24f,
0x12d4f86f00150ca91b94fe90001db3070c96fa4f1fd4864e01fb8ecd001974491db9480e1270d64f150cfe901074964f1b915ef017099a5012b8fa4f1db59ef0172758501db4e40e1d50ca8e01fd96ad1fd974ee170af8500130ea6d12b4f84f0126420d0014e84501d6ca6d01b9726d00130e6610b8da4f18cb5c9014e43810,
0x16ca6816b91a8f001746471b18fccf1909bc50172d58901dae420e10d89a4f12b4f64f1fceca8e0c86f650001fd0e700150e891506fa501084f43010b4f64f150c9a5012d4f68f01b2a86d1fd4e80e01b94cad01b9706d0014c6451506f85012d97a8f001750a8174f9c9012d4f88f1aeca64e00194e4912b71a8f001db968,
0x172cf870190f5e9001fd972d1b9d5f0f01db96cd1db35f101695186f001fd9071b94842e1b94420e00150c871974c42e1b94820e1db8e64e0a94f64f1718facf01b950ad001950eb12d4f84f16b0d88f1f50c42e1f8e864e01b9708d08642c0f1f974e8e01fb6a6d0130ca6d0e48340f1db90e8e01db286d1d4e864e1974e40e,
0x130c84d1486f850001950e701d94ecd1fd9480e0e8638101b095c501fb4420e01fb4ecd001d6ec812cb5a90001970eb01f72a6d001730a5001b728a1b94fccf1fdb840e1b795d0f1276fa4f196e864e14ec420e00130caa173b1ccf190cfa9010c8f4701fd8840e001886471f94e40e1db74e0e0016a8680130c62d0012ca48,
0xa74f64f0e879c5001fdaecd1974fcd001daa86d01db2a8d0130e84d0eca98701db950ce1508f850001b50c90130a86d0e8634101042f410173d5f0f10cb569001b92a6d01b94ead001d90c81758facf0172a42d12d4f64f00174ec800190e8916b4986f10a8f850150cf850001b70eb001d96a701b7286d01db972d01d8ca6d,
0x130e461270964f1b759c9014e49830001b75080014e20b1086f45001db8ecd001748471b735d1017391a8f1274f64f1087565001b72a8d1b4eca8e0eca864e1704f830173b5f0f10b6fa8f00194e4a1d4e420e0c42f4101b3d9f0f1d974e8e0130c86d1db94e2e1d7b5eef01fb70ad10d4fa8f0cb75a8f12b8fa6f1296da6f,
0x1b74fc9001b96cad1950ca8e1b3d7f0f0842f81014c79a500172a62d001b0cac1eeca64e012ca42d1d4f9e900e43581001b92a8d01fb92ad0c682e0f0018c64701b96c8d16b8fa8f0175286d1705583001fdb0cd01d30ecd173b9d0f1670f84f1fae842e170d58901db70e2e1f8e420e0008642a012c420d14879a500010ca8b,
0x1d88420e001530c510caf45019730a8e01b6a86d126c964f001daca801b96a6d01fdacad19750c8e19695c5017351aaf19715ef001b9752d01b90cad1b759cf000ca642d01b90a6d1fd4ea8e0a94f84f001b94891db15ef0001b2ca80015084901d70ecd0014e4071b90ca8e1b38fccf1fdb4e2e001fb9681db79f501734f8cf,
0xca8f4701b4e420e108c542f01b90c6d1d915ef01b94e40e00170cac00130e4a01b6c42d000e840a1b6cfc501974864e00130ca601d70c6d0c428e1001fd92ad17391aaf0012a8681d50fed00016e64718cb5a9001db0c6d12b8da6f1b7d9f0f1970c42e173518af00194e8901f72a8d01b7242d1fd9442e152afc50000e842a,
0x1294f64f1db8864e172d9a9001930e4d01f72cad16c8f8501cec420e1734f88f12b6fa6f01fb96ad01fd950d0012ca891b9d5eef14e8420e0018e4290018e4091d50e80e1fdb8e0e1db74e8e1b74fccf0000000210c9585012b4d68f1db4fe9001fdb52d16b8da8f173b5d0f12d75a6f0086420d12b4966f1b90fed0012a862d,
0x1ceca86e001b90eb0c86f85016cb58900130e86d001b93051b391caf16d0f84f170d9c900010e6471db0fe900130c82d1298da4f01b94ecd1fdb930e0000001310d4f88f01b74ecd1fdb820e1fd4420e0014eca700194c87000ca84b1508fa500a94fa4f1674f84f16c5583001b9504d001b72aa18eca86e1b0cfc501fdb940e,
0x170e891d50c84e01fb966d12975a6f01b90ecd0130ecad001db0c801fb90ad1db9442e10c694500172a86d1b70fc501b08fc501670d84f12b4f68f1db75ef001fdb6ad1db79ef000174ecc16c758500a74964f0ca68e501744f8300cb8fa8f01fb506d12b0f66f1970e80e1d94e40e17499a5012b6da8f1f4e420e001974c9,
0x12d8fa6f10caf4701b74dcaf172b58900e879a5014c6f8501f88420e1d8eca8e0a864c2f001974891d974e0e1fb94e8e001b90c900196e490c86f45010f95a8f12cb589001fd94ad01b9728d1d7b9ecf1b0cfc9016d4f86f16b4da8f1974420e12775a4f01f72c6d0a94d64f01b92c6d12b69a6f190d5c9010c55a3016b0986f,
0x12dafc8f1db7440e001d97470ec8620e1504f83001fb90cd10c494301734facf170f9a901974ea8e14eca84e0168642d01fb72cd0c70f24f10875a501b915cf01fdb90ee1ad91c8f10b4984f1b791caf16eca64e001d884701d90a6d10c8f850196cfc9001fb972d01db2a6d001fd94818c95a5010d4f6af1974fed0001b9706,
0x12cb56901504fa301aec420e0a90f24f196e420e000000010a70562f12b4984f1738fa8f01db50ad1db4fed01fd4e40e10b4f68f19735d101974fccf001974e51d96ea8e174498301fdb420e1db8fecf16751a4f0130e42d012a820d01fd970d1fdb442e00a8642d1b397d0f16b0fa6f001b726a1b695c5001db72ad1f48420e,
0x195cfecf1734d88f12b75a8f1294da6f1db4fecf12b0f68f00150e09012a620d1298fa4f001b4e490012c86601ac842d1d4eca8e1b739d1000152c4701b92cad1726f8500174c84d001db8e701b9484d01b72c6d1d7b9eef0cb0f26f01b72cad01fdb28d195afecf174a98501b395d0f10c95a5001db726d1b68fc501db94e8e,
0x1274d64f1db8fe900014e86910d4f84f108758501fb9480e0cb4f84f10cb589001d72c6d01db70cd01752a8d1b0f9c90150af8900010ec861290b66f12b6fa8f1b9d5eaf1d8f5e900014e84701fd8ecd1730f8cf012a842d1b3d5f0f001948091b78fccf01daca6d001975051b50ca8e01db966d01d7086d0172c86d16b0d86f,
0x1b97261738facf17395b0f18ec864e01b2c42d00170ea91db95f0f1b391ccf1748f850016a642d01fd726d001d96c70c98fa4f1b90fcd001fd70ad0ea69850001b73070012ca8b1974fc901fdb948e0430f20f1694f86f10b8fa4f1fdb942e1d90ca8e01d6c86d0175086d0842f41010a756501db74e2e1b90ea8e0014e809,
0x150afa901fdb8e8e1fc8420e01db2c6d174cf8501f97480e1675184f16c9585010a8f45001b70c6d1b7d5f0f01fb726d001b8ca810c6f45012d6fa8f173afccf0017084901d72a8d12b4da4f12b0fa4f1b391c8f1fce420e1b099c500014e40900194e091b94e80e16d0f86f001db96a0130c60d1734daaf1518facf0130a42d,
0x1708f85001b9508d1d48420e1cec864e1274964f01b70e4d1fce864e1b795f0f1b50c42e0018e809001db9450e87585001fb94ed1b50fcd01b791ccf1510fccf1b7d9ecf001fd9471db95ef0012c842d1fdae40e001db4e7012a420d1b8f5c9001b70a6d1295166f001504291686f8501fd8e20e0014e42901b972cd0174a86d,
0x194fbc9016b4f86f14eca64e01730ecd01b30e4d10a6fa5001b70a8d1aec864e1fb8842e16b5188f01fd2cad00150c4901db90cd1270f64f00150c891db70e8e1b715cf01b94fc901fb8864e190afa901dae864e1950fad00ca8f45016db1c8f1738faaf1b9d1ecf01fdb50d10a6f85012b49a4f16c4f8300c42f8101db75f0f,
0x1d94e716951a6f0012a8480130ea4d001530ea1b4f9c9001db0a6d001b2c880018e647150cf89001db4cad12b4da8f150cfc50001974e91b4f9e9001b970cd1eec420e10c7585001b2c86d1b375d0f10d4f64f1730d8af17195aef001d94e91d3b7f0f001b94e9001b6ec812b8da8f1fdb4e0e1670fa4f1d8e864e10b8fa8f,
0x10eb589012caf49010eb9a900130ec8d170cf8901d7b9f4f001b70c61975def01db94e0e12ae966f01fdb68d194e864e01fd4ecd1528f8500a75164f1275164f01fdb0ad01fb72ad000eca8b12b75a6f1950fcd0000a642a1074f64f0ecaf4901d94fe901db39f100012ca4612d4f8af0ecb569016d4f88f193afccf001ce847,
0x10b6fa4f0130a62d1974842e190f5c901b935f10173b1c8f01b2ca6d01b972ad012c642d1fd8e40e12b4fa4f0cb95a8f10b8da8f01db72cd1ae8420e16ac986f1950e80e001b972a150cfa901fda420e1fd8420e001f90e71db75f101d94c42e10c95650170a985000150ec8190cfa5001b72a6d1270b64f10c4f4301b34fccf,
0x172af8501734d8af001db70801b70cad10a6f4501fdb882e01db96ad1098fa4f1758fccf001d90e7175b9cef150d9a900ecafc901b397f0f18eca64e1974fecf18a8fc50001d50e700194e87016c642d12b0f88f12d8fa4f1db97f0f0014e84b0cb0f28f1b58fccf0cb71a6f1084f41000174cac152afc90001b6ca810cb5c90,
0x17395d0f001b50e71b72fcd0001b96aa150af8501096fa4f1d0f5e9014ec864e0018e84710cb9a900166420d001b70891290d66f1974c64e012a860d01fb950d10d6fa4f01b7506d01fdb72d00130ec81fd4842e00a6420d16b4f84f01fdb96d1fb4842e001fb94800172ca80eca94501fd94e8e0014e6471b6f5c9012b0f84f,
0x174f9a90170f58901928fc5001b7508d0c90f24f01b9506d1b795cef14a8f850196f5e9012d95a8f1d735f101974e20e1db8e80e1908fc5010d4f68f18e8420e01b8a86d194fbe900172a82d000000031fb8420e01dac86d1974e80e01b74cad12d8fa8f170af8900870f24f01b2a42d01b9086d01fb2cad1db0ea8e1ce8420e,
0x1d90ea8e001b74e90a90f64f1d94ea8e1750f8d01b8f5e901b70fcd0001fb4e70172c42d01db728d0014ec471734f84f190c9c5010c59a3010d8fa4f001fd9681d94842e01fb908d1b93df10174f9e900c70f64f172af8901fdb880e12b4fa6f0130842d1690da6f1b70fc9016b0f86f10a6f65001fd72cd01b6ca6d10b4d68f,
0x12b4f66f001b8e4912b8da4f1f94ea8e01b970ad1db7482e0130a82d000e642a0130c42d0ecb565000150ea9012a642d01db952d18c95c500ec6945001d92a6d12b95a8f152afa501fa8420e0a684c2f16b4f88f01db752d0130ca4d01b94e8d172af870000c642a001fdb8500a8420d1db97ecf00194849150c9850001950cb,
0x150ca86e1d7b5f0f1b951eaf1fdae20e1fdb6e8e1b759ef0194cfa901064f4101d7b9f0f1db95f10106e944f1908fa501970ca8e0012ca661950fed00130860d1db8e42e001ae42908264c0f12b49a6f001950c91b9d5f2f0eca820e196cfc50190afc901d97480e1b8e420e01fdb2ad0ca6f05012d4fa4f1fdb74ee1948420e,
0x1b94c8d1970fcd00010e847172cf89001db0cad1294fa4f10cb5a901d795f0f1d94e80e171afccf0172842d1d90fed001fdb66d1974fe901294d66f10c8f450173d9f0f12795a4f01fd506d1b94fcd00e4294100130420d1670da4f001972c51b94fed01290f66f1b94fc5001b94e4d001b95081758fecf1950c84e001b9506,
0x174ca810d4faaf016c842d01d750ad170958500ea6945014a8fc5001d72a6d0a90f26f0e70f24f12d0f66f1fdb4e8e01b6c86d00150ca70e429810001f94e70130a60d01fd72ad150cfc901d395f0f1b74fcd012d4f6af1b7d9f4f1f94864e001b944901db94ad1972ca8e0a642c0f0ec8420e00000012001b966a1fb94e0e,
0x1f50e7194e420e000c842a170758500a428e10191afccf152af89001d72cad01fd6cad1974ca8e174cf89001fd728d1d759ef00ca8f6501528fc50001b974619095a50001948471db8fed010d8faaf173dbf0f0172a60d1728f850001930c51b7d9eef1b4e842e000000001fdb8e2e0000001116d0b86f0eca947001b96c6d,
0x12b0d68f00194e4b1eeca86e10c55830173b1caf0cb8fa4f01b8ca6d1746f8500a98da4f170cf8501d50c42e190afc501974e82e1b48420e01fb752d1b8e864e1b94ea8e0130642d01b9286d1746985001fdb26d01fb968d1690d86f0130820d01d70a6d01db950d01b96a8d0130ec6d16b09a6f106eb44f01fb92cd1fb8e40e,
0x10caf49012771a4f12b0966f12db5c8f17391acf001b752c1b0f5c901098da4f00172c8812d75aaf16b4984f1270da4f150ca84e001b90c8194cfe901b195cef1d975ef01274da4f001486471950c42e1d94420e01b96ecd06284c0f1f94842e1ee8420e001b50eb01fd952d0018ea871f50ca8e12b4d88f1db0fed012d4faaf,
0xecb58900019730712b4d66f10e958101fd8820e01b750ad1db7480e1734984f12b97a8f1b935d10194cfc900ca756501086f8501f974e0e1914facf1f4e864e]
private def learned0 : Array (Nat × Nat) := #[
(0x1afad7a,0x4d001e0),
(0x337c97a,0x63001e0),
(0x26f4738,0x85001e0),
(0x337d7bf,0xa1001e0),
(0x25e9a7a8d5,0xa8001e0),
(0x22f4718,0xab001e0),
(0x22f4918,0xca001e0),
(0x337cd7a,0xdc001e0),
(0x337d37a,0x102001e0),
(0x1af48d8,0x150001e0),
(0x1af4ad8,0x15f001e0),
(0x33817c1,0x163001e0),
(0x2af5358,0x173001e0),
(0x16f46b8,0x179001e0),
(0x15aa8b4,0x1b501ac0),
(0x3380b7a,0x1b7001e0),
(0x33ed5a268d,0x1c301ac0),
(0x2569af6ad9,0x1dd01ac0),
(0x33fd5a268d,0x1e001ac0),
(0x3e711f4add,0x1e901ac0),
(0x1258da646f,0x1f701d10),
(0x338077a,0x1fe001e0),
(0x457d1a648f,0x1ff01d10),
(0x26f4938,0x20e001e0),
(0x2569a76ad5,0x21001ac0),
(0x11b849028d,0x21801ac0),
(0x3e7d9f6ad1,0x21901ac0),
(0x1bd95a66af,0x21f01d10),
(0x233b17c,0x221001e0),
(0x338137a,0x227001e0),
(0x33dd5a248d,0x23601ac0),
(0xa589a624f,0x23a01d10)]
private def learned1 : Array (Nat × Nat) := #[
(0x13c916a48d,0x25d025b0),
(0x2561a72ad5,0x26001ac0),
(0x1bc95aa6af,0x26a025b0),
(0x3d7d9eead1,0x27401ac0),
(0x337c77a,0x284001e0),
(0x22baad3,0x28501d101ac0),
(0x2569a36ad3,0x29901ac0),
(0x467da36ad3,0x2a801ac0),
(0x3c84aa027,0x2ac025b0),
(0x11aa8b4,0x2af01ac0),
(0x273b37c,0x2c0001e0),
(0x3e719f515d,0x2c201d10),
(0x337d79f,0x2c5001e0),
(0x13d8da646f,0x2d301d10),
(0x26f4d38,0x2e2001e0),
(0x3c799e515f,0x2f101d10),
(0x33fab7f15d,0x2f301d10),
(0x45749a624f,0x2f801d10),
(0x13d95ae48d,0x30a01ac0),
(0x33f2b3b15b,0x30b01d10),
(0x11ac8d3,0x31201d10),
(0x9ac4d3,0x31501d10),
(0x22784f2,0x31c025b0),
(0x2270cf2,0x31d025b0),
(0x22f4d18,0x331001e0),
(0x13fa2be4d3,0x33401d10),
(0x23ea2b68d3,0x33701d10),
(0x226cf17,0x33c025b0),
(0x15e44b0,0x33d025b0),
(0x25619f2ad1,0x34401ac0),
(0x23d99eead1,0x34901ac0),
(0x33fab3f15b,0x34c01d10)]
private def learned2 : Array (Nat × Nat) := #[
(0x11a28b0,0x34e01ac0),
(0x19e48d0,0x35d025b0),
(0x23d9a6ead5,0x35f01ac0),
(0xbd89a624f,0x36201d10),
(0x1e2ccf2,0x36601d10),
(0x23f22ba8d3,0x36e01d10),
(0x26fb37a,0x36f001e0),
(0x56712b4add,0x37501ac0),
(0x26f4b38,0x379001e0),
(0x2579a3ead3,0x38101ac0),
(0x11e4ad5,0x388025b01ac0),
(0x23f99fead1,0x39401ac0),
(0x26722ba8d3,0x39501d10),
(0x337cb7a,0x39a001e0),
(0x37c19be,0x3a9001e0),
(0x1a2acf2,0x3ad025b0),
(0x2671a3aad3,0x3b701ac0),
(0x16fab7a,0x3bd001e0),
(0x13c8d2a46b,0x3c6025b0),
(0x13c91aa48f,0x3dc025b0),
(0x33eaaf7159,0x3fc01d10),
(0x1ab6d1a,0x40101d10),
(0x126a2b64d3,0x40201d10),
(0x8dc24f,0x40703cd0),
(0xd6846c,0x41503cd0),
(0x8e0251,0x41903cd0),
(0x22f4b18,0x41c001e0),
(0x2b4451a02b,0x42a01ac0),
(0x22b6d1a,0x42c01d10),
(0x3402b4315b,0x43201d10),
(0x45eda32ad3,0x43401ac0),
(0x15a668d,0x44001d101ac0)]
private def learned3 : Array (Nat × Nat) := #[
(0x456d1a648f,0x44201d10),
(0x13d91a648f,0x45101d10),
(0x2571a3aad3,0x45a01ac0),
(0xefa77a,0x462001e0),
(0x157a,0x4fd04630),
(0x4deda72ad5,0x46601ac0),
(0x23fa2be8d3,0x46e01d10),
(0x162cad3,0x47301d10),
(0x13c8dea471,0x477025b0),
(0x1bc916a68d,0x478025b0),
(0x1af46d8,0x481001e0),
(0x50,0x17025b04840),
(0x4f5,0x199025b04840),
(0x113a,0x1bd025b04840),
(0x250,0x24b025b04840),
(0x113c,0x52704840),
(0x515,0x140025b055d0),
(0x470,0x54a055f0),
(0x6f3,0x1d7048405620),
(0x6f5,0x559048405620),
(0x715,0x84025b05640),
(0x4d0,0x2c025b04860),
(0x113e,0x14b025b04860),
(0xad0,0x1fb025b04860),
(0x1138,0x52804860),
(0x8d0,0x53204860),
(0xf16,0x53504860),
(0xd15,0x54004860),
(0x8b0,0x531056a0),
(0x1136,0x52c056b0),
(0xd36,0x17f01d1056e0),
(0x1a74d1b,0x489055e0)]
private def learned4 : Array (Nat × Nat) := #[
(0x6f8237d381,0x48c05690),
(0x2b3b57c,0x491001e0),
(0x13e15b248d,0x49301ac0),
(0x23e9ab28d7,0x49605550),
(0x1ab2ad7,0x497055501ac0),
(0x3d6c9ee027,0x49f055f0),
(0x22c2f60,0x4a0056b0),
(0x6705f3a4fb,0x4a1055c0),
(0x6d0,0x4a5025b04860),
(0x16f48b8,0x4a6001e0),
(0x338097a,0x4ab001e0),
(0x1268eb2477,0x4ad05550),
(0x472,0x4af056503cd0),
(0x5675eb6af7,0x4b0056d0),
(0x2f8157c,0x4b204630),
(0x3d651ee291,0x4b405550),
(0x457c9a624f,0x4b601d10),
(0x13e8eb2477,0x4b905550),
(0x1a0268d,0x4be056801ac0),
(0x22c2ad3,0x4c401d101ac0),
(0x15f68fa,0x4c5056d0),
(0x1ebaf1c,0x4c7056b0),
(0x1ef4cf8,0x4cb001e0),
(0x456c9a624f,0x4cd01d10),
(0x15a648d,0x4d401d101ac0),
(0x26f935d,0x4db04630),
(0x11ecad3,0x4e001d101ac0),
(0x5e85eb20f7,0x4e305550),
(0x457b37f39d,0x4e7055e0),
(0x25e967a8b5,0x4e8001e0),
(0x26f717a,0x4ef05690),
(0x12b4cfb,0x4f0056801ac0)]
private def learned5 : Array (Nat × Nat) := #[
(0x66fe2bacfb,0x53d012811bf22bd12471501011900c60516056c056a03cd05680),
(0x8adac50d5e4af8ac13e963646d,0x1a40048013102c1011503bc1294105613b8230521eb03cd056801ac0),
(0x66ff38115b58a1abc95f1587cec57e70119c,0x11702a613e814e4246412471100055a052b0066118503d411b010443192054913ab059203ef01f900a9241801061430156a03cd056c0563025b056b056601d1055f057d0),
(0x1abc49ecff,0x3ab01ba003003cd056605680),
(0xdf06702bc15be,0x593003c32b32594044e141800a921061430109a15450591040a00c60036154d051603b103060040053f0569056c057d01d1055f05550),
(0x4ded67624f37d35681ec46c,0x10c00332408212b354913ab034b13cd0),
(0x66fe6f75bfae04e01676ad21279beab3acf6,0x39f00f4107f306135960358008f116110f811bc10eb144d159400c60484025b055c056c0),
(0x1abc49ecf7,0x3ab00ec031e03cd056605680),
(0x19bf9bdd6feb8138059dab4849f59d,0xd3001115972161159800c601bc10eb1562056c0),
(0x66ff3815bfae046715a424f,0x3ab004f0392009a043020a903b1059901e805210594050e003c315301db20c603cd05660568055f057d056c056005690),
(0x19bfce04df6b7f5c0357b4e49a759c,0x436033b13d1218032ed055101be112811bf22bd11e803ab02471591139205010119009a0070043020f815472106007b23b102f4057d056c056a03cd0568055f01d101ac0),
(0x337f9c0257b4e6b3af9c,0x4c03a505901161009a0011050e05680),
(0x337f37b68dbc6cd5e4af69cd675f3acf7,0x10902e9111a12fe31b322ed0229112810bb13b913ab004c1247131e03a5000f052f2430125b056c056a03cd056801ac055f0),
(0x19bf9bdb46e700b3bace93e8df44f607b235092e46c,0x4c3044d121232fd32471128055a0229218502ed140822a5254913ab056a03cd056c05630),
(0x66fe6f7380357d6749ec46d,0x39f044d10f4107f3030306135680484025b0),
(0x66ff38137dadfd702338ad2,0x169031703e8105e23c11511030f0185022e140822c1159e154913ab034b159f045d13b8211a006610b403580261008f116110f8159d00d31430159c0118159b0418159a01bc140a00eb10c600361500050e01f9023b01fc103c315301db248403cd025b056b055c0562055f01d1056c0560056904860),
(0x137b9c03d68d2c6af,0x16101bc14823513156805630),
(0x137b7ad1258d68d39,0x378041214331161055603cd05790),
(0x337f9c09bed6feb8119c,0x44c006503a3123320a0020705a20061317015a104ce2098004c0261124713b11517258b1550015e35a004a2003c323b01db250e055f03cd05620484025b01ac01d1056905600),
(0x19bf6bdc674d686d5,0xc402c6153b138d24332233256303cd0484025b0),
(0xcdfb5eebc15bfae04675a7046d,0x3000c60521208e112f0112020725a400613568056c01ac01d105690484025b0),
(0x19bf5bdb5eebc15bfae046762b4d38,0xba00b3026e112f006411bc23e51051051313ab02b7217025a5055f057d0569056303cd0),
(0x337eb7b8cebefcda446c,0x41801ba136512b300ba228113ab02b7256c0566055f03cd0),
(0xcdfe701af75e0adfd70233b59d,0x521012f0030359f45a700c6051e158b03781261008f10e0116110f810d3126e151410641231028c15a601181500050e05690568056c03cd055c0562048601d10),
(0x6701af75e0adfe6feb8119d,0x10604181430159410c600641521215e10cf144103b102f405a8056b01ac055f056c01d10),
(0x66ff38137d6bdd782b7f5c0,0x5a905a30),
(0x337eb7b8cebefd9fe46c,0x43503e8120113c1113a211a0066112c20c4023100ba23e513ab02b7253c20d6112812fd12471503025b055f056303cd01d1056c056a05680),
(0xcdfe701af75e0acec675f7ecff,0x51402310161028c120712611112358b108e30c615a40030106135ab0500050e05680486056901ac01d1056c0484025b0),
(0x66fe6f6d7baf0567633a6ae,0x51402310161028c120715a4026111123061358b108e317010c61568048605690484025b01ac01d103cd056c0),
(0x7af9244d228f7,0x12c01a4028e10c2055f03cd0),
(0xef66af68d01b62be026,0x58101f3046513b623cd0),
(0x248c57c04e24b,0x1000557046423c1356c056a0)]
private def learned6 : Array (Nat × Nat) := #[
(0x6702bc06af68d3d7c92246d,0x511005e11f610cd213115521235140d14aa25b0051e112c25af0112048b015a00f4232b20451424306135000506050e057b048401ac056803cd055f0569025b0),
(0x337f9c0af0456a33a6af7df9be9a34f1b,0x2010435213a23e8131705b000e322471112055a01bc23ce10e0250a0378251e012c20ba232b25a713ab02b7258b05b105ae01dc011a006610c402310500050e051313cd05690563055f025b0),
(0x66ff380d7baf0567633af9d,0x5b1038f11eb011202b711bc23e5228c25b202b315ac00d3126e15000118151315ad050e056b0568056903cd05630486056201d10),
(0x337f9c06bdd782b3b19d,0x2b7039203e5209a006405b305ad0500050e03cd056805630),
(0x66ff3815e0aceac6da36f1b9c02cecd5e46c,0x3c1030f03e8022e1169059e1317045d10e323b82066155a043600b4018503580261012c24082161135410d31430159d059c02c111571051054913ab034b12b72500050e0118119411bc1513125b0563057d056b055f056203cd056c01d10),
(0x337f9c0af05675636d1b78dce016766af,0x1e50161159f131e35b501bc1513150e0050155c056805630),
(0xdf06702f7d5e0,0x44c03a3106500a00233220705a20098004c026110613517258b117010c615b604a20153003c31fc123b01f901db25b403a705aa0595053f050e03ae04f10032055f056203cd0484025b056c0569048605600),
(0xcdfe700d5d19c,0x44c03a3106500a00233220705a20098004c0517203c323b050e006131701261158b13b1115e34a2058d008e30c6155f056203cd0484025b056901d101ac056c0),
(0x19bf9bdbd6a33ad39,0x51402310161028c156804860),
(0x66ff3806ae,0x3f800ce2192244c33b6014922a100c41098053b1509204715b905b804a2026113b1158d058b115e308e30c61506050e0566055f03cd048401ac01d1056c0),
(0x19bfce05785670f1a,0x3a1010c11530048158d040a018e2424315832b713b603e521492500050605ba04840568056c01d103cd05630),
(0x337f9c0af0ace09ecf5a,0x110058d0089318e210c11583061304812b713b6031f21c725000506040a050c13a325ba01d105680484025b03cd056c05620),
(0x97b357b4e09ecd1a6ad2cec49446d,0x4c301f61212313112820235154414aa240d151e115a0045106133a6151311ac056803cd0484025b05630),
(0x337f9c08cec569a704f648a3efda34d5a07b009d2b4b3b,0x13a03170247105e255a051103ce150a051e020105a712b725bd043523e812a522590500057b00ba210c1048140a050c13a323a6151315ba03cd056304840568056c0562055f0),
(0x66ff3815e18ced675a70027,0x4180330152a018e058d215315be030f134122cb21181066111a00c4026e106412b3144d10b72076135805bc0255123105bb03a6151315ba056c056601d1055f0563055c056801ac025b0),
(0x337f9c0af0c676b3ad38,0x4650534048b01f3006133b623ab25bf012705bc02b310b722551076123105bb03a61506051315ba0484025b03cd01ac0568055c05630),
(0xef66af17b34680da026,0x53401f3046513b623cd0),
(0x19bfce0578633b59d,0x259010c12a5304815c1040d05520128121224c30153030f11f6158d02fa2131118e248b015a02351158306134aa25a7051e132b2378144d12b3140a00e010b7258b00d3126e11dc0076135802610127019b106410c4023105b9228c15c005000506050e057b05ba0568056c01ac01d103cd0484025b0562055c04860),
(0xce05786b3f59c,0xb700761530232913b102f401ac05680),
(0x66ff38159d68dbc6da72cf7,0x59d059c0157134b131e050e051315ba03cd056805630),
(0xcdfe7833815e1,0x22e059e130f145d134123b822c112cb211a03ab034b107610b400d31430159f0329135802610011119b116115c401bc1153003c31fc123b01f901db25c215c30225050e0194151315ba055f025b03cd056b0562055c056904860560056c05630),
(0x337f9c0af05675e36d1b,0x5b60153003c31f901db25b404491570150e05ba056905600),
(0x337f9c0af056feb3af5b,0x5b2017225c6058b00d312eb1261001110cf132715ba01181562056b01d10),
(0x66ff3815e0bdfd675eb519d,0x19a008e10f3013703a6123414fb05b905b434fc050e051315ba01ac01d1056905630),
(0x33815e0bdfe6feb3af5a,0x5c601fc123b05c804860),
(0x337f9c0af056fef7f59d,0x5c905c70),
(0x6f833c19c0,0x420054911711392050b209a043021060418134f059a05aa45a9044913a32570108f154d015e10f8107b23b103a712f405ca05b7159505c505ba057f050e04fc053f0568055f01d1056c0562055c01ac0),
(0x2f7f37b59cd5f4dec46c,0x800338117104080420154913ab055f056203cd0),
(0xbdfac526f6b39be01ce62b64f667f3e7cd22026,0x97053413fa10c9112513b2012803c723eb152b011512a303222131113511a42088258f057f056c01ac056803cd0),
(0x6782bc17bf5694ded6737c049c9ce62b64f6,0x3d902e1128b113115b0002113eb144e102413b820a92338208025cd01dc020f0480128d145e2530146c107f339231eb003035cc03a3203610c6057f01ac056803cd057d0562055f025b0484056c0),
(0x6782bc0f5fbdfab4a6f6b39be024e4e7315b,0x588009700c913fa112803b20125152b01f22254332220c221dc028d145e2115139231eb0030313113ab21a42088212c00c125ce003610c6056c025b0484056801ac03cd055f055c05550),
(0x1abce7359f6ad81b5ab0026,0x36902a00465108823cd0)]
private def learned7 : Array (Nat × Nat) := #[
(0x5694ded67293939cd67df3e4916adac6c0dad58,0x26f04e6146423c1328b010711151131102113eb102413b82338208025d0003610c6056a01ac056803cd0562055f056c0),
(0x6782b38f5baf05efe338ad29bdace66f97c0,0x46c05d10470016f10ac139c207f31eb003035cc03a321e5134010d001b615cf02d5006c057f0354107b203610c605680562055c056c01ac0),
(0xad28bdbe7d632027,0x8b02c1108020481036140a055f0568056c0),
(0x56945edf3eb19,0x45e01dc11eb032213ab23c70115113111a425d3003610c60484025b056803cd01ac056c0),
(0x9bdace5f3e46c,0x33804080080254913ab0562055f03cd0),
(0xad258dc67dfc2027,0x4b502c112cb20481036140a055f0568056c0),
(0x19e0ace3d6e338ad29bdace6f8315a,0x428011512fa213111a425d6028012f9118901dc02e8216f10ac145e239c207f31eb003035d505d401e5134010d001b6103610c6058f01ac056803cd025b0484055c056c0),
(0x19e0569456cd64026,0x2940322205611dc028d1545045e2115139231eb013113ab21a4203610c6025b05550484056801ac03cd056c0),
(0x2b4a6f6b398adac6c04ef9f,0x5920545008025d5050b103610c6040a0555055f0568056c0),
(0x19e07adc6715a537b59cdf062b66b2,0xa60436118033d1240d004405510177212813c7006210e612bd12e811cf13f11549111512471189246a223e23920501011903972340228d05d905d8037f016f107b20cf103610c6058f057d01d10555056c0463056a03cd0568056b01ac0),
(0x4ef5924dd5fce2e490,0xa6018034361181057d055f0),
(0x19e07adab4a6f6b39be0c56c04ef9e,0x2ed02d223d1106725db00440551017723eb01281062118f20e612bd13c311cf13f115491247112a346a223e239205010119048823972340228d007b20cf10c600eb125c225111d10555056c0463056a03cd05600568055f056b01ac0),
(0x19e07adab4a6f6b39be0c56cd66027,0x46a04eb2530139c3030354505d5050b15dc057610c605680555056c0),
(0xcf05671eb719c5694ded6737c1,0x294032224eb01dc046a228d1545045e25301115139231eb0030313113ab21a425dd05da05d7003610c6025b05550484056801ac03cd056c0),
(0x19e0ace3d6ebc17bf8ce2b4a6f6b39,0x5d50030039713be027305d215de03a620cf10c600eb15680569056c056b0),
(0xcf05efcd5eb389bec56df3e46c,0x353014e1456154314d812471544155a049e229605b00014211a04c601b0153013be11920594041801061080210c13ab034b11370463048403cd0563025b056b0566056c01d1055f05690),
(0x95eb387cfacde6b6027,0x14010c10802048155f05680),
(0x6782b38f1bbdfab4967137d,0x49a01f61322213111a425e101dc04c6045e2530105b11eb0030306135e0039712be027300c6040a01ac056803cd025b048404630569056c0),
(0x19e0be093ea2b159e,0x3af00a9246a21b6057d0),
(0x35793eab3f15b,0x594041805302106156c01d10),
(0x4deda7202727d123a2be491,0x45d02ed23b825b00),
(0x1eb75e068dab4a6f77c169c809c8d64fa8ad1c5e33ecff,0x5302de3436118105e502f912d6039d222913f404b72128141812fd159410c6058f057d055f056c056a0),
(0x3d6da36ad28bddf0404e4faacf9c5e33e490,0x5302f912de339d23f404b72418119224580436118105e400c6056c0566057d055f0),
(0xd1b013c67c92224b,0x43010013c13464256c056a0),
(0x2b38f5baf0346d5a537bbe0b4e404e46b27d567d23719f,0x4600212328022f9112802cb3060222923d3030022ed13e815e8045d106613b8245e25e705e6058f03db013a22ff05e400c60576156c055f025b04840),
(0x19e0ace3d6ebc0d1b8ce2b4a6f77c169c809c8d6f9f,0x100035c146423b823e8011a006611e611920418030014b71060139d12fb118925e903c4113a22ff05e405e305450080250b10c6058f0576156c056a025b056604840555055f05680),
(0x19e0ace3d6ebc17bf68dc6715a537b,0x2d202ed2067218015db01d803af02b2106215510177239d13c311cf13f1112810e61189212a346a223e21b602bd1119048823972340228d05ea025c224713ab055a0061213302691364034f25e200f305df0251107b20cf10c600eb146301d10555056c0560056a0568055f03cd05630484025b0569056b01ac0),
(0x5670dec4fa1251a5da7a48e,0xff001a13d700e812ed210013cd01d1056c0),
(0x2f3eb3927b1ad4d1e46b,0x1aa011d118f221232fd31311555056a01ac05680),
(0x2b38b14bcface49ec4fa58b9ad449468d,0x50a041a021b12d824ee028b111d10ac155a150321a033a323cd05550563056801ac05620),
(0x6782b38d1b8ce2c515a979f59c93d804e4fa58ba45cd6a24a,0x2cb035903d30393112a03c325ec12291300312814de13c415ed113a224715ee01a302b8216913e8106610b40129042013a3255f05550560056c03cd025b056b05620),
(0x6782b38d1b8ce2c515a979f59c93d804e4fa58b9c5d22e6b5,0x1a304ce22ae12a533c1314425ef043602160129042013a3255503cd057d05620)]
private def learned8 : Array (Nat × Nat) := #[
(0x11b49ed59f013892eb386af,0x4e600ac13c1307f31eb0525110014642568056c056a0),
(0x13dab3ef5b69cde7c04ead3,0x157046b249c21291458017e158b152d041603fd155501d1056b056d0),
(0x23693dab3ef5b9bd678004e24b,0xdd016f2068339c221e1010001b24d624fe122e31ec32a532ae109e135805b023c134c835f115251100146424f913ae1406250e153711eb007f30c602c11048140a05f200de151f0008141603fd1555056c056a025b056b056d05680),
(0x13c561272d5836903d89b0695,0x12b041800aa100b0052145203b412e7056c057d0),
(0x9e2b046d07b09b4a306b9,0x113025a03520),
(0x9ec027357bd6e2b137acf01ad049559d,0x18e0290101013d0217c2390201d210414fe15f501f5139d2279145f147a32d8323d054b128b11a103e131aa22e1111512123131102115f401280552147e12281429134122cb244d1358000d050c13a32194151314f91508053903ae1406250e1537115831eb051e104514fb13841480111d103030de107f354901d1056a01ac056803cd056c055f0555056305620),
(0x27b567c04e6af7adcdeb3c06b4,0x1aa028b221232d81128011515521131140d1021137f0452239c221b20d000ac15f6011d15f3007f304510303549019415131545050b15e4008023401508053900de156c01ac056803cd0555055f05630),
(0x9deb759c35aace4e2f79f,0x5f0017212ff00d0044415e400802340123e108c350c1194151311702061242013a32576155f05550562056c056303cd025b04840),
(0x9eb399e1acf83d892224b,0x348026d14c832a53),
(0x27ace4deab3ccfe45a3401ab671735a91bc5264fa,0x1510302318a01af048e13ae246c319e034d112212dc111b14ee12ff0265321b258210a9333824f915371539005215550560057d05620),
(0x3e71f4046fbdf1a559f48d42ce2b59eba939,0x91033623ae215b32bf345204d8210d240b14630),
(0x1f38f9e7d011bef7c69534cb3e95a88d42ce2b58da4f59,0xbd03e715711356009131a611bc249922bf206c15fb043b33ff140b151c056904630),
(0x1f3d7be2351b4a703be0,0xbd03e715711356023525012247256803cd0),
(0x9f6f9c7cf3e808df7be2350931eb04f6,0x11b03763347209115fd010c11a613a611bc249922bf236b23f710cf1057351e112d23a32021255a151c050120eb1550124725600569056b0562056c03cd056805630),
(0x4e4fb237def88d44f7,0x64017223a1132f310c15fd23a611bc22bf23ae015411c134cc258d01d320fd238f2576212c32e310803155000f355a11392501242630eb1048140a055012472484056b055f0568056c03cd056301ac0),
(0x2727d91bef7c46a,0x5fc05fe1523151e15ff004813cc228b151a140a00eb109a255a15501501214412472235202121b21426308031453568056c056303cd055f0),
(0x2727ddef8d18cfa27b2b51eb28b4,0x33a02ba2321352b110013d13464211a028b00b402d8139c23e0125703ea109123ae22bf33a6254901f6218f14720139251c04263471212d21453115119413ff140b156c056a025b056b0463055f0),
(0x1393eeafb9bfad03d64497be1,0x45c02ba2006352b13d1311a058b00b403e013ea1426347201001464225b056b056c056a055f0),
(0x1393eef7ccfa7adab51eb224b,0x547041810e71192229503700197011a157113d121bc252b22bf22be03ae060201001464228d208031392011242634712145358603ff140b156c0566056b055c025b0569056a0463055f0),
(0x7ce3e7af7c46b67d16789ed59c56a0929173be0,0x6102b7115a14a4240d213a255100d6112812ca22122571120a03a611bc238722bf22be030611f003ae051c03e81066145e20c6058b028e21812484025b03cd01d1056c0569055f0),
(0x1393eef7c46b67d13d95a8f59,0x31604dd33283142309331a304de1549139c137f12ed240d2552012811e422122169113a21aa0003024202bf349911a632570091260400c603e8158b0066128e245e205e2181260305110601043b33ff114531311545051c010d240b136c228d208033cc209a21b21011212d242631941567056c0569025b0484055f04630555056801ac0),
(0x7d04571eb024adf0b4f51a64f6,0x91042311a613f8149920af32ed249e1552028e253b045e218125690484055f0),
(0x4efa0bdf4570b38f581256f86b388d3,0x3160240346d304a2469302d02ed245c13681111239e1297032a321c327b128b22471242029e150f000f02be340901d300fe2209257622e3160601e4216910d6140b11dc03e8106610781347236b21fc1441153b045e2181256701ac03cd05680569056b0555055f01d1048405600486025b04630),
(0xd1ecf7,0x24703b9000f03cd056a01ac05680),
(0xad423513ed2717be,0x3a603ce22bf250a03f716002501255a1247242631a403cd055f056305680),
(0x23488d44f627dc67ab40f58,0x16a016523c5226810b820f21133127321623609005731cf20eb1608012800212501255a12472048140a003b23a3208031a4056903cd055f05620568056c01ac05630),
(0xb1434ab3e89ec48d7cf6f81ab957c,0x27d03b31268050a232d341a039832d823c914eb05450523155503cd05600),
(0x11a446a27b13edeb3be0,0x2bf04d823ae06091171360b03872306103610eb103b254411000021228b155a11441080351c042631a405012247256803cd055f05630484056c01ac0),
(0x2c508d44f627dbd677c37be,0x2d80257041a1091250a03ff1600240b128b155a11441145351c042631a40501224723cd04630568055f05630),
(0x4693d6c8d44fb,0x33a03e42301231a1549044332d821b8238033c914eb013c11ef1162160d011b1347260c060a036b247123972145308030cf1545050122c11048140a0036103b218d225c22511523128b155a12472144157611a40560055f03cd056305620555056c01ac0568056b0),
(0x2745a34009ec4f88ac1234966d5b27d3d677c37bf,0x30201af008302aa133a13e42549038a234d2418008b311b1526031a12653582105c22dc122232d820a93052140613c914eb03af013c148e104e142214f41523156c05600555057d0),
(0x11a559c34a809d9f4cfe45a34009ec48d27d6f86f7cb17,0x38a033a208b308332921302339c21af019e0549010d12dc122235fa34521024305c24a9121b23f7048e1406154c050a22be32ff03db04a723b1241a03bc32d82066129312c11048140a0036103b20ac15231338240b1555056803cd056904630562056c01ac025b04860)]
private def learned9 : Array (Nat × Nat) := #[
(0x4aface11ab7c224f7cebe7d67ab38,0x302041e01af048e1414210c15e11583104811a40296155a12472463056303cd05680),
(0x15a559c013b3f1a00d1bdf0ac58d6757f49c4df5f3eb39,0xba031b02d114bc0495135b31a234c22190111615d925d5017513a620eb10d01508155f01d1056c0),
(0x15a559c235346c9f5be158b4df567af9f,0x920611310c1612003f3583104811a4040a0056047d22e730a925450501224720212418010610d0156c01d103cd05550568057d01ac0),
(0x159c013b40166e4fadf0893d67a4b5,0x302041e01af048e1414209210143),
(0xad2ace11a9a364fadf0ac5a6fab3d,0xba031b02d114bc0495135b31a23190130530bd354901161044217513a6210c2614061300eb103f3583104811a4040a0296155a1056047d22e730a925450501224720212418010610d0155f01d1056c03cd05550568057d0463056301ac0),
(0x46956708d44f627c13e9eb3be1,0x14006b03c5111b261503f712e7354e10a920d01610060f00212503258315450501229612c1104811a4040a0036103b254600ac1523128b155a12472144157d03cd0563056c01ac0568046305550),
(0x2b3869927d6f822b97be,0xa9033f02be035603ae057d05690),
(0x2b49eb759c2354672f7f37d,0x5eb0455318e3537027301370583154600ac1523128b155a12472144157611a401d1056903cd05630),
(0x5693d6eb3846a27d6f8277e4b5,0x5f005f700de105c326512ff00d000a932e7050803a0313316180617052101a8140f303610c600eb10212235258315450501229612b3253f054600ac1523128b155a11441576150320ba211e103f324721a40560057d03cd055f056801ac056304630555056c0),
(0xad27add670d2a0276804561ab64fa8ce4efd67337a,0x5f005f700de105c326512ff00d000a932e70508003610c600eb157615460560057d056c0),
(0x15a4027680356e77eb3959ebe7e6f79e1,0x5d901da02650455205c254605600),
(0x2b49eb759c23513eb7c13bf,0x5d9019002be006c15de061b0024261a0165116a23c5210c261900eb102125831048140a05450501233822b3253f054600ac1523128b155a1144157611a4050322472569056803cd056305620555056c0),
(0x2b49eb759c23513eb7c137b,0x592054901900408110c240f11a805211617161812be00f22024203610c6002122352048140a054505012296133822b3253f054600ac1523128b155a11441576150320ba211e103f324721a40268061c056903cd055f056801ac0563056204630555056c0),
(0x15a4f5bace11a89f5be0,0x21b050a2452041a046c12d821fd10d0058210a9305213ae12e705371508061d0268061c0036102125032545050120ac1523128b155a12472144157611a403cd057d056305550568056c0),
(0x11a559c34a809d9f4cfe45a34009ec48d27d6f8563115a,0xef031a205c261012d8240610d003b120ac15231),
(0x4693d6eb3846a,0x14006b03c5111b261503f71162254e13bc261f005730b131cf2616161e060e054600ac152313a322c1128b1296125c257610481583155a1503250121a40144124720212036140a003b26080128025115620463055f0568056303cd0555056c01ac0),
(0xad4ace34019f8d1b359d5ff7c246d39c2c6a6fab39,0x2ec031b02d114bc02b614c2235b321411a2319013a6255c0),
(0x68033f89f4d1b127ef8404e24a9bea46927b9bf,0x30201af01d4027814561136248e12b32),
(0x11a959c235b4019f8d1babfef8404eb38349cdf5234939,0xba004b02d1137b046f14c2235b321411a2313614d8255f0),
(0x8d4ace11ada00cfe67e13e9a375a0abf893f7c37be0138928d26b38,0xc30622106b24142353345616230242114e154314e4346304840),
(0x46956708d64fa68dc56f7c2027,0x30201af04b80028111c148e1079246723d9328b1003262402a6011723e8146415441100006612fd3319347d2418010612e110a7129423b8211a029311151036103b2131116223af20a9254502bd354e103e3128056a056c0555057d056801ac025b048601d104840),
(0xcfe67d346e2b64d2df0defa2fa475129ac696739bf,0x485023c00d1135100971263019032b3254505550),
(0x15a959c68033f99f8cfa27d346e2b66b3abfef862fa475236894d634b39,0x6210263127024f906260106116223af20a92545054e1555057d01d10),
(0x234ab3846b27d346e2b7be1,0x3250226148e106b2414249a31f61627005b15921061344b13ab208826250039116220c600eb140a02fd331931de354e103e33c7228613af20a92056047d229423b8211a0293111511311036103b254502bd312804630484025b056103cd0555056c056a01ac05680486057d0),
(0x6af34634019fccfa47d346e2b64d2df023f004cb38,0x2e400bd123c044a124c045402733521045521a814c62571102e002b349a30f4248b01f61364253013b6244b105b106133ab256905680463025b048403cd05610),
(0xd008ac13d9a3715babeef808ea25358d4df167b9e1,0x3d02e40001023c02a3017103510135124404ac01da345523ae125b056b0),
(0x15a4f5bace1a31a00cfe67d13e91f48d68adef811f8026,0x5eb022510de062a00ae21aa246c13ae119036290592144b13ab2088203610c6040a00a3010613af20a92545023e253012b3253f05460460156103cd0555057d01d1056c0),
(0x2b48d18d0067f45609f44f668dc56d16fbe0013892922cb39,0x12b00e4020600d2117c122d246c145523ae120f219033d93592128b154900032044203610c6040a053013af20a92418010612b3253f056c01d1057d0),
(0x1a51a004fa68dd67aafbbe0125246967137c,0x2cc04552059246a148a1425134f210311c415391),
(0x8d27add6709f515b,0x45505e26273062d01f010bf305e251101f6162c04e432a6011723e81464162b030c22b3211e153f062802e110a713af2294253010a92100006611dc00cf1543103e32fd3319311511311036103b254502bd33b8211a029315460460121230a30128062005690484056a057d056c025b0486055501ac0568056b0),
(0x68033f89f4d5b8ad4df0d2491bdf0009c926b38,0x2cb03d30280118902f9105c3060226513002425154b134f21c410f3055f056005690),
(0x8d223593e91acd5b8ad245e6f848c349246f7c0027,0x24604251300327e3060146c211d33fa21aa14c0162f02b82169128b23e81464110000661293103e32fd312803ae15600555056a056c025b04860)]
private def learned10 : Array (Nat × Nat) := #[
(0x15a4f5bace23d9a008b327b356e2b57bf23a9ac9672f58,0x5c05de70ef12d524f312e821353254344412be35690),
(0x5693d6eb38d0067f4561ab715abdf80980db17d,0x5de02d524f315d0505c346c10ef113c20c604441364106133ab22be3569025b048403cd056c0),
(0x8d27add6709f5be0,0x2e4038711ea04cf120804ac02463249246c22dc111d33c733e112e81632002e047002e6139c244b13ab2088263001a813ae10c6003e32fd354502bd33b8211a029314601212312801c502d810d0011511311036103b258a02be33c4113a22ff00a306200444162e055505600568056103cd0569056c01ac025b0486056a0),
(0x34011668fa46b6f8637eb19,0x38a022233c733e115550),
(0x15a4d0045993d91f48da46b456962f37cdf0b672b3c026,0x1803d513630135126300ef32e8263402ea133e102e0325233a24700226139c206133ab2088203610c602d813743265355505680484025b03cd0560056c0),
(0x23499f44fa46b456b37f37c3496f85b3959e013a2d4d6b17d,0x302041804d9052601af03b512dc10d114de11aa14c0124200ef33e81464110000661293156c0555025b0486056a0),
(0x4693d6eb384fa,0x30201af041804d903991526002212dc163413e1154b03003060163602260325328b23e8146416350265305c248e14061633013a22d812be32ff00d004a723b1262e0460121231de33b820a301000066111a0293103e32bd31280115113116200036103b256c0555056a0560056901ac0568025b04860),
(0x4693d6eb39be18be13da2b4027,0xb10605003901ef23bb102212ba247122c113e81145325c204814641100003610eb140a003b20661293125112bd31280637013a22ff0620055f0568056a056c0555025b048601ac0),
(0x8d27add6737c28d68be13d91f515a,0x63402e8133a239c23ab26380321357810d003b1203e31280115113116200036103b263703cd056c01ac0568056a0),
(0x4693d6eb39be146b45f09ec8fa,0x162003924eb23c72294254e12861639003e311511311036103b254502bd362001280555056c056a01ac05680),
(0x11a4f7b235ef851ad17c27b3e82b40b18,0x3bb03e81022125c2464130123ab0443339c113a200914eb03dd01ef1162103922e8010000661293154502bd3128055f056a03cd0555056c025b04860),
(0x2349eb759cdf0a35a2f84f6,0x3bb03e8125c246413ab039c133a012e3022113a21ef130124eb03dd040b2443310d33e1163b047120cb34b1363a0100006610ed225111dc0293111511311036103b254502bd36200128055f056a03cd04630555056c01ac0568025b04860),
(0x11a4f5bace6f851ad17c,0x390162225431cf20e530c1263c06080128035521dc02931115113116200036103b255c0555056c01ac0568025b04860),
(0x2349e3646b47b6f862fa4f701300eeb408fb,0x2ba045c258823f33097026302bf30c913a623b201f6204622261038334721ce136b20d1213920cb34b130eb103b21dc0293113110882162213c254502bd3128006133ab255f0560025b048403cd0555056c056a056801ac04860),
(0x68f346009af7cafa8adbe71a308b4,0x970588126300c9130833b201f6208823cd0),
(0xd1f59c34634019f48b327def862fa4f701356811f51bf,0x6b0226249a3026363f00d1257813a720f8208f22572294211622ba04c216080162213c2545005b106133ab2585155c01d10463025b048403cd05550),
(0x1a3c8d7be18be80980777be47d347567af9c,0x9703f3226300c9130833b201f621ce102620d12139213112bd3088258513cd056a056801ac0),
(0x11a4f5bace6f862fa4f7,0x9702b6045722d132b2152210c913a6235b325713b201f6247d22eb20f8149a129422ec23a7141404a7041f1578243036410226145c109d2640063e005b1061316223ab2088225430e53081057600c120eb160800cf135521dc0293103e3319311511311036103b2637013c254502bd36200128055c055f056004630484025b03cd0555056c056a01ac05680486056b0),
(0x11a559c34633f22b04fbdf0a3e804cf9d,0x9702b6045722d132b2152210c913a6235b325713b201f6247d23c722eb20f8149a1294258f02ec23a7141404a704f9041f1578243030eb1608012801151036103b2088205b106133ab255c055f0463025b048403cd056c01ac0),
(0x1a3eb3868c27b5ef91f40267ce2c71a311be,0xd0039c363f333a00262226109d2585106133ab2560025b048403cd0),
(0x8d2ace1a319f8cfa27def862fa4f6bdf56811f4026,0x6b0226249a3026363f02ba064400d123213643005b106133ab212801151036103b2545058514630484025b03cd0555056c01ac0),
(0x5671167be127b23e8494f9c7d0457127b37d,0x91045b125724561294225822be05690),
(0x11a4f1bace1a30d28cfc67d13ef7c317d27b5efab408fa,0x91025721c812d8328b14c022420646011c10c3117a1347224d236b20d12504051c0145342634641645010001151036103b2560055f056a056c01ac0),
(0x4691a311eccfa27b5ef9f38d186df24f4494f5c,0x28b04c021c82242011c12bf317a14d821591456207e345b2544110001151036103b256c01ac04840),
(0x11a468c47b33eb7c28d627b5ef9f38fa068c356127a24a,0x24201aa32bf328b249912d811a632570091264800eb11151036103b251c024d2569056c01ac0),
(0x34623db7c2fa08ae1ad167ab38,0x9101a61046147921f615690),
(0x4693c6eb3846b47b13ef7c28d68be93daf7d5a0,0x2ba045c258823f331ce109700c910fb026303b202bf34c023a6264a0226106133ab20882464064900c31347236b210d20d1251c013920cb34b13647010000eb103b21dc0293113115431319313c254502bd31280484025b03cd056a05600555056c056801ac04860),
(0x11a4f5bace6f851ad7be,0x3d505342465102e00970135147000d12263039c264303ab208822be30d000cb2145054e0471164b003610c6003b20cf1131135521dc0293103e3319354502bd3620012806370642063d0555056803cd0569055f056c056a025b048601ac056b0),
(0x8d27add6737c28d6,0x5c00ef1406154e004e116204f4164c013c263d0460103e354502bd362001280555056c056a0),
(0x4693d6eb39be1,0x390162225431cf264210e530c12212064d06080128035521dc02931115113116200036103b255c0555056c01ac0568025b04860),
(0x8d27add6722f84f7,0x4d504ac0188116530c9116a23b200ae20bd21f223772364146a135010613125254b107e33ab2088225431cf208f21e5357600c120eb1608035521dc02931115113110361306151c0430253f063702bd36200128064e02b0239d103b255c0484025b03cd055501ac0569056c056a055f056804860),
(0x11a468c67d6f826f84f67ac3e789188b4,0x244013534ac008821653464016a228b00ae210000eb103b23cd056a056c01ac0)]
private def learned11 : Array (Nat × Nat) := #[
(0x4691a319f5be0adfcdf09ec8d66ac3d60928f9e,0x590464133913ab0165206124251364033531aa365000d2217c1382138722882544110003ae119a13e131151036103b256a03cd0484025b01ac056c0),
(0xad27add6709f719c9be5f06f3cf9f,0x36405de106130de03ab237730800484025b03cd055c055f0),
(0x8d27add6722f957d,0x1c0065111711652045f3125254b13e1310d22fd311511311036106420cf1306151c0430253f063702bd339d103b2103154313ae12b0264e0212364f01280620056c0569048401ac056a055f056b05680),
(0x4693d6eb3917c,0xd504cf00c910882464028b033524ac0425032d3387239836520431011d32d8113a200914eb03dd057f16530212364f02b021000066129312fd311511311036103b2545006420cf1306151c0430253f063702bd36200128064e055503cd056a05600569056c055f056b01ac0568025b04860),
(0x4691a319f5be0adfd5f5ab04f646b4df1272f9e,0x1c00651117113ae1),
(0x5693d6eb3919c9be6781672738,0x5de02d524f31),
(0x8d27add6709ed37c,0x53402a300970135165600c913b204c02364106133ab208823773080065503ae1103103b21311543106420cf1306151c00d1210d213c2654054502bd3430253f064e06370212312806200484025b03cd055c055f056c056a0555056b056801ac0),
(0xd2246b27dd67916af9f,0x5b049a206134c603ab23222377308004630484025b03cd055c055f0),
(0x4693d6eb384f6,0x5880465144a048b03b62061346402b7105e00e3120a245401f0027330bd238723972658051101f6157113a611bc253012bf22be06570212310000c600eb103b21dc029310cf113112fd3306151c0430253f063702bd36200128064e03cd0484025b056a0569056c055f056801ac056b04860),
(0x1abeb39be00134679a38b38,0x44a058814540465127332be048b036423b6206133ab2569025b048403cd0),
(0x4693c6eb3868c67d6f81f3917d013567a37ef9e,0x4d504ac0588116530ef00c9116a23ae13b200ae22bf34c023a6265a00bd2397212800c600eb103b20d1208823cd056c01ac0),
(0x2349eb759c,0x63f05eb458510de01b60225165813222377365b0350107e323e208f21e53576065900d1265403061172151c00642430253f064e0637011512bd33552131162001280036103b21dc029310cf155c0555055f056a01ac0568056b025b0486056c0),
(0x6af01333f91acad6df00bd9ab57be,0x1db02b3211025c124c3348b01f6139f25540537045403ae013111a4206133ab253f0560025b048403cd056801ac0),
(0x348bd6eb3a46b6802358d699bf6ad35eef7e8b5,0x38302fa242b000d05b4418e31db11370110236424c331aa305b11e101d105600569055504630),
(0x8d27adbe7c04dbe0,0x4df04ac013021da345522e41305317210de22e8050d145f33fa2097153414f300c9139f33b200ae21f6265e065d054b14fa13e1303d00b631e100010213044d11270430153f01dc0293125110111088244b103e32fd321231280061307f33ab219b165c00c60115113111a42036103b225b0555056b055f056c01ac056803cd055c0484056a056104860),
(0x13d88eab1858b8934062739,0x1803d51363013515550),
(0x49168033f116715abcf356da379c0359092e2ff7e1,0x30d0148222a126714552459143803f12),
(0x11a4f5b0136f856308b4,0x2e0030c21a602d112b61661025622c312631660002e02ea14a82470033e128b039c22d81448332b1187039f13a621f620eb111a01dc02931088203e307f33ab219b10c6011511311036103b2524031931a4212804f404f9051d0019265c05690568056c056a03cd01ac055c025b04860),
(0x357bd7404dbe13bdcdfc0dad1a,0x1a60522216421f305c133b62465156903cd0),
(0x4693d6df3e026,0x4c3005c141114501342349b343d225f01a6025623351226109d24c2221415701663002e014a03c0148b00f4247923eb266205d402da058f051504f90019265f05240061321234b12319303e344b13b623ab21a4212800c6003b21dc029313271011119b165c0569056005680484025b056a056103cd055c0486056c01ac0),
(0x15a937f67e346f3c0fbe,0x1bc045032d1249b35690),
(0x56a3d6eb3a4939bfa2e48d6d0067e2359a37be1,0x20a00c71256120121a6143521c932ec166504fc013a205c31a23317001d114a053e0019219b13c015240569055c0),
(0x15a8f5bace809c4944939bdcdfd16ad0067f33f11acd1b,0x191045533de327302cb21f0100d04ae154215001456110321db24c3301d327f22b3244d153f0666005e251105431247155a0569055f0560048403cd05630),
(0x11a4f5b013cdee6fe8b5,0x3de019114ae12ef242b218e3492313702cb21f01230300d045611032542153e150014c3327f20cd31722546166703c01524014e1212331932fd303e35431247105e255a0511012800eb103b20cf119b165c03e8146411000066129311d10569055f0463056a048403cd0563025b0486056c055c056b01ac0),
(0x8d2013cdec91ad1a07b13fb3c08b9,0x52a02530418108d112b20cd320601e105461569056c05550),
(0x4e4b5680356b3820f627f4d78d6915f,0x33012b31101418042b252a018e356c01d10),
(0x9c96b37d6801a64da4d5acdfe7077c00f68df93fa6bc6b4,0x418012b21c2103303e711101356058d0137366a056c05690),
(0x11a4f5b013ace26fed1a,0x18e02ef1137066911f0157a054215a74061266b018232cb2571100d026e13580230357b14f214aa3172254610cf1011110c1048140a003b229611852133228b14641100058312352131051e150a23ce019b13c01524003f31f606680539165c01d105690484025b055f056801ac055c03cd056a056c0463056b0),
(0x7add67404e4b545a4e066facfe34c9b49a379bf,0x35603e7313731c2252a1418112b22cb2033000d0154103c11db257112b3244d135800193569056c055f05600),
(0xad47ad809e6fecfcacfb46f7c24fd,0x230665100e32ec255f055c0),
(0x8d27ad809d67137f,0x12b032402ce025611a6141800b33365166e011b109d24c2221410da014a053f14f2066d066c03c0151e12352524050a258315032131003f313323ce018521f6066800eb1327119b165c0539110c1048140a003b2569056c057d056003cd056801ac055c0),
(0x159d27b009c926918bf09ae517246b68033f11acb7b,0xe0267143504591438020112832448313a201d13170524055f0)]
private def learned12 : Array (Nat × Nat) := #[
(0x4693d6c04eb38,0x10303be227f21f0101934481542153e150016700212331932fd303e35431247105e22b7255a0511006122cf046f24790499166f0300254b153910f3012800eb103b219b14262011165c03e81464110000661293156a048403cd0563025b05690486056c055f055c01ac0),
(0x8d27adbe7f37e68c,0x39d01f524b725f5141814fe012b201d3206017c1010218e22cb22ef100d03ae15f7150e1175339f3279154902d83523123d018f128b11a1054b11aa23e131e10521044d121232fd303e311512471128003610c6003b219b1545050b1464110004262011167106640019304010501358065c056c01d1055f056a055503cd0568055c01ac0),
(0x16284f8df01a5491b7bf27f15689a717a,0x12101ed2268050a2246341a01962429306f200b154b052904fb157313cd05600),
(0x4693d6df3f9bf,0x24a042e250a051e03b404b7267304181446112b22cb20aa1439105213ae100d045202e70537150e150801e1039f328b144d102121a0355a1503213106720358001931d50036103b23a3219b1545050b14641100025c225114262011165c0671066403cd056c055f057d055501ac05630568056a0562055c0),
(0x1392cda36cfc6804569ab79c035945fd27159e,0xe005f0267122a145914380455249521b623c0355f05690),
(0x2349eb6f9f,0xb3066e01a6049513f1105c3675025622c313f710da002422352021213104a82115039c22d824483187039f1524028b107f315830a435d4032b13eb15d5058f053f151d04f904f404f20674067103b8233822c114262048146416640100003610c600eb140a003b211a02931011119b165c057d056903cd01ac05680562055f056a055c025b0486056c0),
(0x2349eb6027,0x2400212675113104a82115039c22d824483187039f1524007f315830a4328b1549008b232b13eb140813b8233822c116710426204814641100003610c6040a003b211a02931011119b158f04f9005023402676065c03cd01ac05680562055f056a055c025b0486056c0),
(0x11a4f5b,0x3eb0479166203c033c725240115106134b12319313113ab21a42677058f053f14f90050234026760011165c01280036103b21dc029315690484025b056a01ac056803cd0486056c0),
(0x11a59bf78d934c49fbe1,0x4bd017212a90230103b21d3267806080128056c01ac0),
(0x4690099672d18,0x4bd0172103410dd213b1255303d0310014603ae1679058120c913b2009704c0239d21d3213111a424f9150e15371167113500f5131314f3016133a620eb103b2088258711ee110a1333067806080128055c025b056c055503cd048401ac05680),
(0x33d88eb37c7af4ef89b1be0,0x7201ad24ac03ae1),
(0x234804cb39,0x33a0321338a22ee167b01c6224630341391325230c9111404e135ae343102a422540134254b04f70049367a04fb14e532f5309901f812e311350537150e14f914f3016133a620c600eb1066111a01dc0293133301d3267806080128008823ab2115113111a42036103b25600555055f056c01ac056803cd025b04860),
(0x8d20136f8567a8f7,0x45c0202316b21f301df14e22149114a051502ee202612f53468024e1248113b105d22e31167148734e1328e111a01dc029311d326780608012803b62479202e0465148b006133ab20c6003b2405151101f6167c013111a424840569055f055c056801ac03cd056c025b04860),
(0x469009b7c2b3d,0x34202ec25701277166301c7051501d2211024112046103a367d00c6003b267803b62319312801f6113111a42479248b067c006133ab255c055e025b048403cd056801ac056c056a0),
(0x234804dbe1,0x1f30214051501db11d22110203a34e120cc157704c210db009d1226267e01dc0293167803b6203e312801f6113111a42465148b067c006133ab20c6003b2560055e01d1056c01ac025b048403cd0568056a04860),
(0x234804d39d,0x2fa001f1383037c042b05b1638f118e32b3158d21db10c6003b211a01dc0293103e32fd3128005b106133ab21f6167c013111a4253f067f01d1055e056b0560056801ac03cd0463025b0484056c056a04860),
(0x11a4026,0x44a04bd24540034103c11721137313b10022231238f216715ae328e103a038c111016800571153f067f0465102e048b00f4236421f6167c0061313113b623ab21a420c6003b211a01dc029311d32678060801280569056b055c05680484025b01ac03cd056c04860),
(0x1a3f37e8b9235b6711f4b7d,0x1de043011a7014f155f0),
(0x8d2cdfa2d77c28f7,0x220134238a24f7004934c01539016134d82456227820c3139930db220922ee1391357712e314e1328e1544111a01dc03e81464110000661293154314fa10b63247155a025c258711ee110a1333015531c101d3267806080128068105600555055f056c03cd05630484025b0486056a0),
(0x8d2cdfa2d5277be1,0xc3027830db22ee157711e2301c045611b9253911f23683015531c1033301d326780608012804641681010005431247155a0560055f048403cd0563056a056c05550),
(0x8d245aef822bc8f6,0x137026921f0116125421539140c31f230eb103b2608012803330678005e25110464168101000569056a056c0484055501ac0),
(0x8d2cdfa2d77c0f5e,0x4904c0124605390425116131e3326911ad213721f0168202f530d722e3128e168500f12252338f20eb103b211a01dc029311d3205e25110464110004fa10b63247155a025c2681058711ee110a133306780608012805600569055f056b056c055503cd0563056a0484025b048601ac0),
(0x46966fda368b5,0x1b90539145621f2301c25ae012c2686068404ae11db22b322fd35431247155a0128011a01dc029313330678046416810100055f0560056a048403cd0563056c0555025b04860),
(0x8d2cdfb46f7c0b38,0x35603e73137332f2002238f20d7212c32e31089015411db22b32235250a257115032131013323ce0185210c11f601d326780608012800481681040a003b26870569056b055f056003cd056801ac056c0),
(0x8d2246defdebc68c,0x39d00492310254b13fe106f317c11151036103b238211ad2573125c2681058711ee110a13330678060801280484056c0555055f01ac0),
(0x2349a3648d49ce706f7e4f6,0x47a02cb2290001f118e343e101012d832e113d02115101b213113aa233035940021157a14801418005720d23523116d329d23a3203610c6010a133306780608012800481681040a003b255f01d101ac0568056603cd056c056205550),
(0x46966fda37be0,0x1ed050a2121041a0268006f2246354b0049339d1310244710212131068901ad225230d7212c32e3168a03ae1537150e1508016133a62688003610eb103b21d324fb1573128b168704641100025c2681058711ee110a133306780608012803cd0560056301ac0568055f056c0555056a0),
(0x11a59bf68dbd78d2b7bf,0x54902a41122233a011b138a254b02aa30db204932ee13913577123f139d11e232c91310268a0447150801613269113720eb11cf22c11048140a0036103b24fb1573128b168704641100025c258711ee110a1333004e1338215531c1068b01d32678060801280681038f2560055f055c05630569056b0562056c0555056a01ac05680),
(0x11a59bf68d9a55efa939,0x49054b13b412a4332f2549037811222220233a011b107812aa309d22ee1209216b24bf21e232e3110513a31447105700eb133302c11048140a0036103b26870338215531c1068b01d3267806080128068103cd05600555055f05620563056c01ac05680),
(0x46966fda364b5,0x11b009230db22ee157711e23089015411d21687015531c1068b01d326780608012806810560055f056c055e0),
(0x8d2cdfb46debc695,0x7068d168c01ee110a13330508016133a6210c268e00481681040a00eb103b260801280678056c01ac056805550),
(0x67b66fc91bbe127d1a315b8f60,0x11c0028317a12ee127c2)]
private def learned13 : Array (Nat × Nat) := #[
(0x46966fda36f5e,0x3d002d4116d329a31e2269001591374311511de31311021168f00f12036140a003b228b168704641100015531c1068b01d32678060801280681055f01ac056803cd056c056a0),
(0x234b37ed1b,0x2d403d0248e11311330302114180057216d329a329d23a3212c26910508016133a6210c268e068b028b168700eb16080128033306780464110000481681040a003b21ac0568056603cd056c0562055f056a05550),
(0x46966fc8d7be1,0x3d002d4116d329a328b11e22684257704ae148e143701d2140a067804641681010001722692003b21311543103e3128055f055e056c056a0484056801ac0),
(0x8d26ad1a31a00cfe8ae6f809ec48d,0x47a029002cb218e301f1010143e13ae150e12e11175317c239f348013d021f622d830d23523116d3511110a1333067806080128068101151036103b255f01d10484056c01ac05550),
(0x8d268d1a30d28d0067f45737c04f6,0x2cb0492001f142b037c04ae201c345611b92500118e353910cd368511f2305e228b2694028e211a0293133306780464168101000546114e155f01d1055e0463056a056c0555025b04860),
(0x234b37e46b,0x23903ae03a6268921f6228b1686212c308f26950693052102fd303e3543113110eb103b246416810100004011d32678060801280692055f055c056a048401ac0568056c0),
(0x234b37ef5e,0x32b010c250813a12447315410f5058d0231138f258711ee110a133306780608012800481681040a01722692003b2021255a1247269604840563056b03cd01ac0568056c05550),
(0x11a59bf,0x18202cb242b001f118e337c058d211020893061310c12b7132b231f257b1508157a12ab305730d233a3212c2697028b12961583155a150322472235202126960692033306780464110000481681040a003b255f01d1055e0484025b03cd0562046305630568056c01ac056a05550),
(0x11a44f6,0x1f605111131105e1235140c22ab228e23a3211a029314641681010004f2053e03a6116124f9069806080128067800eb103b248401ac056803cd0562056c056a025b04860),
(0x8d2,0x7d045c14aa016b223522cd150a2131011b13ce01f60511105e10db20cd2248157714e2205d21e2319f32e31699010c114a03a614992161253f153e04f904f2069800481464168106780608040a00eb11280100003b23cd048401ac05680560055f0569056a056c0),
(0x916,0xd601d1069a0),
(0x1159,0x177055501d1069a0),
(0x8b2,0x14101ac069a0),
(0x8d6,0x525069a0),
(0x8b47b012d637fbe1,0x2cd011b116b10db2577148405600),
(0x13dd168b38,0x15403a1358d0231153f069f045c2172226431ab30f920d720f821d3210c150721e2312c319f3576204812ed140a01a4014415501131000f31f602e3151a1484069a055f0568056c03cd01ac0),
(0x5ec2f3,0x1056b0),
(0x3e711f4d1d,0x6069a0),
(0x162aaf2,0x8025b0),
(0x9df824fd,0xe055f0),
(0x45ede32af3,0x13056d0),
(0x23cc123161,0x16056b0),
(0xd1c46a,0x1a03cd0),
(0x33fa2c2fe0,0x1f01d10),
(0xd2846a,0x2103cd0),
(0x457c9a659e,0x2901d10),
(0x56712b4d1d,0x2d069a0),
(0x1abc06006d,0x2e05680),
(0x1abc8dacff,0x3005680),
(0x13ddeba39c,0x38055f0),
(0x4e063399c0,0x3c05690),
(0x5e4030,0x3d025b0)]
private def learned14 : Array (Nat × Nat) := #[
(0x3c70e7a475,0x4104840),
(0x346d1fd19f,0x43069a0),
(0x2ce4d6a716,0x44069c0),
(0x12bc04e24d,0x4805680),
(0xe2e476,0x52057d0),
(0x8d668f,0x540484069a0),
(0x46733813e1,0x5505670),
(0xd6a46d,0x61025b04840),
(0x2fc157e,0x6204630),
(0x8dc026,0x6503cd0),
(0x122a8f2,0x66025b0),
(0x5785200d5f,0x68069e0),
(0x1ec2cf7,0x69056801ac0),
(0x3df6f7eaf9,0x6a056d0),
(0x3dec5344f9,0x6e055f0),
(0xd22490,0x7105620),
(0x237cf1c,0x7504860),
(0x35f6f7ef1e,0x7a04860),
(0x1eb6cf7,0x7b056801ac0),
(0x9df3e4fb,0x80055f0),
(0x13ddeb603a,0x81055c0),
(0x2579b3eadb,0x8201ac0),
(0x8e8026,0x8803cd0),
(0x15e46b0,0x8a025b0),
(0x3d673c379f,0x8c05550),
(0x22bead3,0x8e01d101ac0),
(0x13deb7ef5d,0x8f055c0),
(0x2560e32496,0x95057d0),
(0x1201161,0x96069a01d10),
(0xab4559,0x9905550),
(0x277f1be,0x9d05600),
(0x15acad3,0x9f01d10)]
private def learned15 : Array (Nat × Nat) := #[
(0x1abc8dacfd,0xa405680),
(0x134e2ba49c,0xb001d10),
(0x92c5ec493,0xb2069b0),
(0x11ec8f3,0xb4056b0),
(0x1eb24f7,0xc10555055c0),
(0x13dc054296,0xc5055c0),
(0x15a46ae,0xc6056c0),
(0x3d651ef7a1,0xc805550),
(0x458449e4d3,0xcc01d10),
(0x1eb6f1a,0xcf056b0),
(0x93c9aed59,0xd505550),
(0x45837c33bf,0xdb05600),
(0xda426e,0xe2056c0),
(0x13ddeb75a1,0xe5055c0),
(0xdec68f,0xe8069a01d10),
(0x346d1f919d,0xe9069a0),
(0x15aaad2,0xeb056c0),
(0x9d9ee24f,0xec05660),
(0x1670b19,0xf305690),
(0x2b552b8d3d,0xf601ac0),
(0x22b6f5a,0xfe056b0),
(0x13ea2b64d3,0x10601d10),
(0x25615a6d19,0x11101ac0),
(0x4e062bd5e0,0x11205690),
(0x124c9f515b,0x117069b0),
(0x1abcd34cfb,0x11905680),
(0x11e4490,0x11a025b0),
(0x55f12b0add,0x12301ac0),
(0x3d711ecd1d,0x124069a0),
(0x3d66f3e8f7,0x12905550),
(0x467a7839e0,0x12a05600),
(0x13dc04ef5f,0x12c055f0)]
private def learned16 : Array (Nat × Nat) := #[
(0x23e1ef8b1d,0x12e069d0),
(0xd1a46b,0x131056801ac0),
(0x1ebacf7,0x132056801ac0),
(0x4df62bd7bf,0x13705690),
(0x13d88d6693,0x13a069b0),
(0x2af917d,0x13c069c0),
(0x13ddeb629a,0x13d055f0),
(0x8d424b,0x14403cd0),
(0x9c9f6fa1,0x145055f0),
(0x45eda3295a,0x147069a0),
(0x1dede34479,0x14904840),
(0x4dff37d19c,0x14a05690),
(0xa80de290,0x15205790),
(0x9c9f615a,0x155055f0),
(0x1abc8dad01,0x15805680),
(0x4f06fc117e,0x15d05600),
(0x22b6ad3,0x15e01d101ac0),
(0x2b4da3719d,0x16601ac0),
(0x9ee0f6,0x167055c0),
(0x22fcf18,0x16804860),
(0x926496,0x169069b0),
(0x3d7ebc2af7,0x16e056d0),
(0xd5c46c,0x17003cd0),
(0x26f6b15,0x17d069d05690),
(0x13d95a64af,0x17e01d10),
(0x92024a,0x181055f0),
(0x2571b3aadb,0x18c01ac0),
(0xdf24f8,0x18d05620),
(0x9c49e090,0x19205660),
(0x162aad4,0x194056c0),
(0x11acd2e959,0x19505550),
(0x92004a,0x197055c0)]
private def learned17 : Array (Nat × Nat) := #[
(0x13ddeb759d,0x19b055c0),
(0x13dc04ef5d,0x19f055f0),
(0x8d4026,0x1a403cd0),
(0x4dfeb7d15c,0x1a605690),
(0x123da3655a,0x1ab069a0),
(0x2451e715f,0x1b0056b0),
(0x9f605a,0x1b1055c0),
(0x9f625a,0x1b2055f0),
(0x12b4d5b,0x1cb069e0),
(0x19eeaf6,0x1cc05680),
(0x3d69a368f6,0x1d0069a0),
(0x66ff7c339d,0x1d2055e0),
(0x45fda3299e,0x1d8069a0),
(0x35ede344d9,0x1d904840),
(0x11e4690,0x1dc025b0),
(0x1ab4d59,0x1e105550),
(0x13dc04ef61,0x1e2055f0),
(0x13ddeb759f,0x1e5055c0),
(0x2ce5e306b5,0x1e705630),
(0x1abc8da490,0x1eb05680),
(0x2338f1a,0x1fc04860),
(0x91f15f,0x507069a0),
(0x346e33e95e,0x203069a0),
(0x95c04e559,0x20905550),
(0x46fda3a8fe,0x20c069a0),
(0x3d66f3e0f7,0x21605550),
(0x12b4959,0x21705550),
(0x1abc8dacf9,0x22c05680),
(0xdaa46f,0x233025b04840),
(0x19ee48d,0x50f05680),
(0x1eb2af7,0x2370555056d0),
(0x2f3f59e,0x23e05550)]
private def learned18 : Array (Nat × Nat) := #[
(0x2df5e386b9,0x24505630),
(0x5e7a2f53bf,0x24605600),
(0xd1846a,0x24703cd0),
(0x95cab229a,0x24f05550),
(0x3deef3eaf9,0x250056d0),
(0x1ef4f5b,0x25105550),
(0x4deef3f15e,0x25305690),
(0x13debc2f5f,0x255055c0),
(0x9def64f9,0x25c055f0),
(0x116a48d,0x51104840),
(0x9c49ecfd,0x25e05660),
(0x123cab8d1d,0x264069a0),
(0x567a2b53bf,0x26505600),
(0x12dc934b59,0x26605550),
(0x15aa6af,0x51305630),
(0xa6c4d5,0x272056f0),
(0x4df633d7bf,0x27305690),
(0x1ec0f3,0x27a056b0),
(0x457abc13c1,0x28a05600),
(0x34e66f6f1a,0x28c04860),
(0x4675e36af3,0x2a2056d0),
(0x5e7d1fc959,0x2ae05550),
(0x26fb17c,0x2b005690),
(0xd7046c,0x2b703cd0),
(0x13e892e959,0x2b805550),
(0x4df6b3915a,0x2be05690),
(0xda406e,0x2c4056c0),
(0x35ede346d9,0x2c605630),
(0x9ee056,0x2c9055c0),
(0x9dfc24ff,0x2cb055f0),
(0x25ef42959,0x2db05550),
(0x9ee256,0x2e3055f0)]
private def learned19 : Array (Nat × Nat) := #[
(0x6f85f7e4fd,0x2ec055c0),
(0x1e3d15f,0x52004860),
(0x22f8f18,0x2fb04840),
(0x46ff7c3580,0x301069c0),
(0x3c60e72475,0x31304840),
(0x1abd9ee46d,0x31e05680),
(0x1df5e38479,0x32304840),
(0x45f2f813e1,0x32805670),
(0x277f57e,0x32d069c05600),
(0x1eb4f59,0x33305550),
(0x22b68fa,0x52b069a0),
(0xdf64fa,0x33805620),
(0x12b0cf9,0x52e05680),
(0x6f863413bf,0x34705600),
(0x11eccf7,0x52f05680),
(0x3d609ec719,0x34a057d0),
(0x8d824d,0x34b03cd0),
(0x1ce48ea516,0x351069c0),
(0x3d65fc17a1,0x35905550),
(0x45ed1f4d19,0x35c069a0),
(0x3c75338af3,0x35e056d0),
(0x11ecad5,0x533056f0),
(0x2569e36af3,0x360056d0),
(0x156091ed19,0x368069a0),
(0x22ba8fc,0x536069a0),
(0x456c1228f3,0x370056b0),
(0xda846e,0x37803cd0),
(0x458338339d,0x37c055e0),
(0x92c92e959,0x37e05550),
(0x124c1ec04b,0x385069b0),
(0xdb046e,0x38d03cd0),
(0x22bef5e,0x38f056b0)]
private def learned20 : Array (Nat × Nat) := #[
(0x1abc8dacfb,0x39205680),
(0x22ba99c,0x53d069a0),
(0xdee4f6,0x3a305620),
(0x12bd9ee496,0x3a505680),
(0x8d8026,0x3ab03cd0),
(0x2af8716,0x3af069c0),
(0x8f0026,0x3b603cd0),
(0x22baf5c,0x3bf056b0),
(0x4dfeb3d15a,0x3c005690),
(0x46fde3aaf3,0x3c2056d0),
(0xd2a46b,0x54304840),
(0x23ea2f6b19,0x3c7069d0),
(0x3d641228f7,0x3ca05550),
(0x3d611ecd19,0x3d2069a0),
(0xc5eb22f7,0x3d505550),
(0x4dfe2c17e1,0x3d605690),
(0x11aa48f,0x54404840),
(0x2dede346b9,0x3e505630),
(0x11bcdb2f18,0x3ec04840),
(0x670673b1e0,0x3ee055e0),
(0x19ee4f6,0x3f605660),
(0x3d6eb3eaf7,0x3fd056d0),
(0x467de36af3,0x400056d0),
(0x15a44ae,0x40a056c0),
(0x2f7d57c,0x40b04630),
(0x33dc8de496,0x41205790),
(0x15ecaf3,0x416056b0),
(0x12bcab0cf9,0x41705680),
(0x9a424e,0x418056c0),
(0x3d6eb42af7,0x41d056d0),
(0x11b4d5ead3,0x42404840),
(0x9df3a4fb,0x426055f0)]
private def learned21 : Array (Nat × Nat) := #[
(0x25ef3e959,0x42705550),
(0x9fa25c,0x42f055f0),
(0x66fdf3a4fb,0x430055f0),
(0x12411ec717,0x436057d0),
(0x5675ab68fc,0x43a069e0),
(0x22b648f,0x551069a0),
(0x1a55272f18,0x44705630),
(0x4a4026,0x44b05610),
(0x13dc04e096,0x44c055f0),
(0x4e0633d9e0,0x45005690),
(0x9ec48f,0x552069a0),
(0x2402f42959,0x45305550),
(0x11e6491,0x45e04840),
(0x456ab413e1,0x46d05670),
(0x11fd15f,0x557069a0),
(0x9c9f609a,0x472055f0),
(0x34e5e306d5,0x47605630),
(0x116a68d,0x55a05630),
(0x1abd9ee696,0x48205680),
(0x11f4d59,0x574069e0),
(0x45ecab4719,0x49d057d0),
(0x1c5d5ec4b0,0x4a3057d0),
(0x356eb42900,0x4d2069e0),
(0x2af8b16,0x4eb069c0),
(0x277d05efa2b859c7ac092b7c359c,0x607069a0),
(0xad27add6711ecd0027b5efdeb115a23aace5ab66b2,0x631069d0),
(0x248b4019f915abcf5f85a379c08bf892cd64d5b,0x661069d0),
(0x8b40139abd1ee24b,0x549018f172416f211b326f81),
(0x95d1699bf013bd68d5ed1b,0x1f801d32715072e12ed128b17ac071b051a1),
(0x95d168b39cdf809deb4f5e8ae4581ef6ad2,0x7ac02ed034302d9147414fb11ad24e5375616b6054906a90723079720f503ae10d725371508023114373441232b317227ad06d7051a17280),
(0x1a739bf013bd6812ef5c7af3d8095ead335711bd1e6cf6,0x4bb028716fe12ee127c21c103ae21ad33e22502055b178313df252916e7072b0098123931d32),
(0x337e0277b012bcd5c8f34b0346ab3bbe1,0x25028720df34bb372506fe12ee143711c105771)]
private def learned22 : Array (Nat × Nat) := #[
(0x34e4d5c8f3ce0a5812bcd1e6bdb5f5a357bf,0x6c602b514ba10de130720d9274413ba337d26c202f21),
(0xd39cdfbd69a3537d,0x5b904dc15370),
(0x1a739bf013bd69ec04af35723cd2b49604af3479af6d1a,0x25028720df3538072507b0143713ae27b207b1057715ba13e225020),
(0x95d168b39cdf809deb40977ae3d79ec04af,0x51707b3055b178313df2529153a16e702fe32413421376d077407af06eb176b07ac21b32433128b018f158b1589055007ae0587178c03a624ff1728077815771),
(0x66fc04ef5a04b892c8de95b,0x78a01d3042120982),
(0xcdfbd7a2c046f68d4df1afa496,0x43703ae219d21ad3505178a2),
(0x27ba2d337e027,0x1c1053824ed0287149c0025252d00df37670725043713ae27b1053a12fe324137b603e22502055b178313df252917b206e70517172b07b506eb176b05ba11b32433178f128b018f1761158b158905500157078817b40577172106f0071207990576275003a626a004ff1),
(0x4af9bf23a91adeb537c24bab4cd5c24b4ad3d837c37be,0x28701fa1504055312f5307c216b271f01f81040110513df132a1755226302971007175d052916e7076d02ee1),
(0x4af9bf23a91ada34f5a9be125d5a66ae125a569ec1be1,0x1f802f50538250412871404271f0502117433df13e2175302f2236a17b8019c2725040612ee1437158415ba152916e7076d0),
(0x11d5a7ad1a69d9ab9ef717b4ad3d837c17bf68e3d78a30f19,0xde019c344922b9150214ac13e214df335a100c331020f51),
(0x34e737e46f23ab4f5a34f5a24bc578d5c24b4ad3d837c0f18,0x2f0019c36c614ba12b913ac24d313e224ac12d6174405b91502024412d524f3155b17551783175317b20),
(0x95c8ea25369eb469eb4d3b3576705ef717b4ad3d837c17bf68e3c6406ef5e,0x4d1018326b1244f04ac02b9319c20de24492502103423e2114d035a17ba100c3310214c10f51),
(0x4aed39cdf91bc8ea46b12981ada7ad1a7ad34ec92ead3357092d2b4f60,0x5ae07bc0114071f06eb03df17bb0553107c23ae130617b907b206ca1516158b15ba1587175d052916e7076d0),
(0x25769ce6fc8de475235894c0d6d3d68d3d69a764975699ab849695a,0x75503df24f3071f116134e116bd07bd058b152916e7076d0),
(0x4758ad4df2b3cf18,0x26300ef375517531),
(0x4568d5c958ad03472f7fbe1,0x28701fa16ec02ba21621),
(0x25745a34e737e46f23a91ac8da25368d3d6892ead3,0x4d106b1214c14ac07c00297232a37bf05411318273d040314c933f030d837be06e7076d05ba128b078f158903b206f2132e26b6051a154d1271151b17b204ff1),
(0x27bace737e475236b469eb4ad2,0x726017b00dd0343273815ae04fb123104e530f516ce071f075521f81587179d150e14f30444272c0724032b317226d70750054d1),
(0x4f745a66fda34f5a,0xf500c415871755219d26eb11ee14f305051389078a25a247c117c2075003a626a004ff16ba16c71713179816b8177517b7072005461),
(0x27ba2d337ed1a,0x29506b1214c14ac07c0029720e72238354117100318279d06e70403171f176d038e1355128b0505278f158b1589019d017207bf044413b1274a21b6273d071106de072207c3054d16ba16c71713177517b70),
(0x4758ad1abab4049b4ac4efb3c299c68c3c65a388f3,0x29506b1214c14ac07c000e7229727100238379d0),
(0x45a66fc8ea46b236b46c92ead3,0x4d106b1214c14ac07c00297232a3355371f07c5054117bf06e7031821b6273d074a276d040314c933f030d835ba128b0517278f158b158907011),
(0x27be6fc8d6ad267b1a462b559c,0x6ed06ae145c11ce12ba23ae20ef339d277e035526de072206c501d3174a26d51),
(0x66fc8ead1b56933d9eb48fa7af3d80e7337c9df35ec49e35a,0x45c06a2038a22ee1049367b009711c624bd23913),
(0x4f745a66fd5a559d,0x34050e17c801431346133e14fb136131ca04e5353714f304e135ae311402f5371526ce0161371b01f81711175003a626a004ff16c713b206f2132e26b60713151a17c407880756171f079d172406d7077517b70),
(0x27ba2d337ead2,0x4ac0162324412632097358811431346133e116532bf31ca0322377e07931796075b035526de00a317c711d317c9071f01cf279d177107561724078806d706d513a626a004ff16c71775132e26b6071317b7051a1),
(0x157d9be568277c738,0x4ac0162324412632),
(0x9ef57d14de7852b37bf,0x6d604ec041b013e0),
(0x4f7cdf91d55a649636955f66f8f5b,0x18b054112ba239b13ae27cc02fc17cb01b6273d06de072206f707011),
(0x13dda739bf23a91b55a695b24b33d8da537c,0xee06bf04ac07cc373200de273516be22bb16c8147b2223004932d7131122fc175523ae14f302ad316131d327cd01cf26d516eb1389058711ee157516d01),
(0x13dd1699bf,0x7110161174a153707ce0505178a27c61517270117ca07c40775171316c716ba17b703a626a004ff1),
(0x27bb4e66faf5b,0x4b1071f02bf179d1771072406d7075b0701074a07751713171105760)]
private def learned23 : Array (Nat × Nat) := #[
(0x34e6f3cf1b7b01ab9a34d7fce046f8e7095c,0x101010e170b019c220d03f122b620ea355316d71),
(0x5e79e36f607ae092c92e6ae68d35ff3817e1,0x101070b010e13a8219c2126120d03f120f7275d076d0),
(0x25769ccdeef3dbe1acebd81eb846b3573469f3ad7f8cedf808ea95c,0x5a02b21248277c046814b120900755271f07d11073158f0094316b21df17440),
(0x12bb4e66f779edf0d675ec0f5c235892c92e6ae7ceb5fe33a475,0x77c04b122b2071f005a33df175522b60714207c37d3058f077817d20094351716d710d827440),
(0x9ee8b424b892d2b86ae,0x1b306eb06c7007317d403141086213916f316bd151715020590016100d8271114a7158b170116d7175004f8051d053f174404f907cf03a626a004ff16f81),
(0x27ba2d08d66af,0x75b04a704b12711071f01391161179d17710756172403a626a004ff14f907cf0549018f16f21),
(0x27ba2d092e24b,0x7d403141086213916f316bd151715020590016100d8271116c714a714b3070117d516d717d606f8175003a626a004ff14f804f9051d053f17cf0),
(0x13dd16824a,0x71104a711611796172e12ed128b151a13a626a004ff14f907cf0),
(0x9ee8b4,0x4a70711070115a236d7118f17d606f217d716f817d804f907cf03a626a004ff1),
(0x13dc92115b,0x7750724157606d706e507010),
(0xd3924b1a5a6f6f5a,0x70706b807a325a211610),
(0x27bb4e492cf5b,0x6d707ce5724250514a7277516c716ba138e17d01711057606c306d416eb17da03890),
(0x337e09b579c5eaf41be1,0x6c10765238a23ea1),
(0x27bb4e492d59c,0x1a504ea202703ae17dd0732074f179116a5251226c8143320be2289147b26b81728079907a1170706ba076b17a3278a16b5010f01d303db026d175007da038904f9153717db17dc04ce273307a207d90),
(0x27bb4e492c95b,0x6d707ce57242505178a277516c716ba17991098038904f9153717db17dc04ce273307a207d907de0),
(0x13dda72496,0x3e207b615020517155b16d715771783176b0724272106f003df2433154906c704f611a322fc26cc1512072b07df0539053714f914f307db17dc06eb138904ce273307a207d90),
(0x8b569c925f37e95a357009dec0490,0x49c04ed152d01c10767041017250226143716dc03ae27b103e22157050207b3855b153a178312fe324133df270a06eb15ba158417b20517138e258b152916e706d7176b043316b817070512072b0),
(0x9eed39cdfa568d5c027,0x3ae031032ee30a21026147c22f531f81410122612b9319c20de200c33e8138c127b171f06bb11b3179d17e1072106f00750073307a207e0037a2512052916e7072b0110158d06ca121d336416b8170707b20517138e258b16d717d90),
(0x4f769ce6fd2b46ae,0x134023f10a2027e122612b93310219c23ae10de27b9000c34e135ae3431171f06eb06bb10f513df17be97552405179816c717e204f3021d376b027113641433152917b2038e258d06b816e70517158b16ca137a270706d7174d0750073a073307a207d907e005120587175d072b0),
(0x116b9bf35a3d811f5be1,0x226002636dc02ee15771),
(0x13df37e95a58a1abc04d37c,0x1c600341465111404700431067b12a421342732054b04f70049339d131023ae17e4025234fb14e532f536ce01f811d3250e14e135ae338e227b121d31f2036416d51750073307a207d906c716b81756178f06bb171f079d172407751),
(0x4f769ce6fd2b4026,0x16107d0053707e507561775170e1512072b07e30),
(0x34e737e95a357bd69eb937d,0x788059d45170744074a123902bf17b21537059006e51),
(0x9ee49767d009de3719c46a23dda30697bdfacf2f82ad2,0x10906eb128f124131b3218912ed072711651715209b242514cc22d6136a30ef139d2172175006e51576277016f005771721032e26b6073307a207d90),
(0x13dc04ef1b46a35ed1ef7c12ad67811b68fa,0x6a2035a01b422d621cd341302f0047422d922ed11b316eb0109075006b6073307a207d9077016f004fc1),
(0x4f724bb3e804ef1b46a5e79af68f7be09ae5a353bf,0x2fe037d070a06eb13b807e90371108d019c36c404cc22b91165173d2750072106e51576232e26b6073307a207d90),
(0x4f769ce6fd2b537b,0x24d03cb26f9009c31bb02ed11b316eb047413df1326175301f1136a142527ea051717e80748134f21c41242275607a306fa11b904491737121d20bb15b911610744058f06b607e0059007390587175d057717210271158d077016f00512072b010317e70712057627e607e3077b173307a207d90),
(0x4f7cdfb3e804e4f8125123f7c24fb,0x9c01f113cb17a961c1124d20f016fe06f9071706d516b6073307a207d90721077817120),
(0x13df37ecfa67c009c92224a78c923daf7be1,0x16b010511fa232623cb26a2047422b433b821bb27ec02ee16b6073307a207d90721073905871),
(0x13df37e95a249c5ee2f8b3d,0x47c01f810a20410175007d90),
(0x13df37e95a7af4df1e3249369eb46233dbe0,0x2b905171425139d07ee031023ae15291),
(0x4f7cdfa56804f37c9bd3c6c9228d4,0x3cb040422b437ed17ec02ee17ef019c20de2174300c3529176802ed132e26b6073307a2059006f007210728075007390587175d072b027b13e811b311f2053906d517d906bb179d1)]
private def learned24 : Array (Nat × Nat) := #[
(0x27be6fd2b4ad47b01a451abbe1,0x1f802f503d713c8007816dc02ee1750073307a207d905771),
(0x13df37e95a2ac124cd677bf8be1a60abcb3d,0x549020422a41243254b02d017ee20a207d90),
(0x4934bd957a77f17a,0x17602d0173224f70),
(0x9ef9bf4ad009e6f937a78d9a45e3249346a9acf7c0d3d,0x19c00de27ef100c36fa17f3042517f201cd22e521b4179303c812f531f814f523d7173307a207d9072107280750050e131023ae16f00),
(0x46b357bd79ec137a78dbc649268dddf045f0ab517b,0x22f029c3178119c2060038630de247c27a5000c3),
(0x9ef9bf4ad2b50d5e0279be4de9e36491,0x72706ef217214d036e71732252907f5009b24cc2743173d23c3202717f4031023ae17f1037f140d2275278107f0029e13e8127b171f06bb11b3179d1750073307a20587175d072b070e172106e51576277011f2053906d517d9023126f00),
(0x1be26f895e35aa3e677dbe0,0x1b803a2242503ae1),
(0x9ee497cdfa5695a86af013cdf26f4f1b,0x78d070d13f224ed16fe11c10211145c16c1038a27f706e71732052903df303533d83723135713fb254912fe324131091724170a06eb16c017f6070c17390587175d072b050e15390),
(0x27bb4e737e95a,0x7240549079d0723027b00f507f8053907eb07e70712057627e607e305871512075d072b07d907e00),
(0x116af5aacf4df11f1be0,0x29103da242503ae173d06e51),
(0x27bb4e737e027,0x3cb009c31fa12ed13b0324021f112ba204a27a967fa0316179e0469321c329e10ed2739071f0587178d179d1512075d03cc26e2074a270a1138277812f421d3040906e516f904cc3421172807210712057626d5175006b6073307a207d9004c271804bf148f17f907e00),
(0x22d6b3849b23a91b4496958acf56826f8f5a,0xed07fa171f016237c50297254116e7027e16d7132a32261318275627bf01b6273d02f421d306e5173307a206b81587175d0),
(0x9ef59c24d91d48da24b4ac567ab4137c,0x7c5054116e7031826d717bf01b6273d03b1272427da079d071f135517fc01f2036416d5173307a207d906b81),
(0x13dda739bf,0x6e5074a07d007fd04c933f0376d0405177516c717fb0403104c27f9073a07d907e00),
(0x27bb4e404d37d,0x7d403141086213915171502059006d710d8275626f316bd174a116106e517d00750073307a207e004f804f9051d053f17fe06c717751405173a07d90),
(0x13dda72026,0x7fd04c933f030d83403121d036417ff076d06b81405177516c7173a07d907e004f907fe0),
(0x24be6f9e3602747ba56967024b,0x438046f270413fb36fc23df2109107336eb14b3324131b3258f04f9013915900),
(0x95da73be18ae46f891f37f,0x73c024810ea07141),
(0x9eed39,0x224037110f927481126120d06b8046f2479080200f7209432a7231412d9271512ed1801016b21df1139121d20bb1590048f20d7275d075f14a711382778116106e5172807210712057628000744053f153e04f904f807fe07e0075006b6073307a207d90),
(0x34e167137e,0x70706b8073f047904990),
(0x26fecf623c9349eb99be,0x4e201f316fc05150),
(0x13de6fecf656a11e4d688f226923da2bcf5c,0x75b00cb2779036b1722038c10a511101271158d0805075e14542226244a304636ed028216b6073307a207d9071f06f4026928030),
(0x13dd671161,0x71b071111f314a71515075b126e24b1230c351c2769071406cb1806079f02fa24e126d9071f0465179d148b06a8072406b8177106ad0777177516e116d7072116bd05840577073307a207d9080408030),
(0x27bace337cf5d,0x75b077904b12722071f00a51487279d15701724066306d70064148b051606fb16b8171404051777177516cb1712173a028216b6073307a207d90515053f16fc080408030),
(0x27bcdff37cf5c01301b51ee8f2,0x24e0202013b1805245c146516ac178f0756116b204704e1353b071f0703073307a207d90803053f17141778177511df106416fc06fb177715150),
(0x27bace337c026,0x4c1047b3047107c17242073079d080906c8004607450226148b02dd16fb16b8172d14051777177516ba173a07d9051506fc06dc053f1807071417781808080408030),
(0x4f759c66f91e46b4,0x1b30046040d0226115a0781028216b6073307a207d906dc053f18070808080a06eb0047053b08030),
(0x27bace337cf1b,0x20102322490230903e8147e2801040c00e3274816b8080b0389116b26eb06bb11df10731781028216b6073307a207d9053e02481750071117210139159004981502016c00201799080a0714153f14412778180806fc04f807800807080408030),
(0x13dd6719be,0x7240047079d06e4280b12dd16b8172d1748076f0782074c080c00201799080a07141778180806dc053f153e04f80804080308070),
(0x69c2ce22c19bf013bd8273846dacedef92b48f3,0x49c052d010c0767009224ed16fe1725022611c102ee143716dc003224f1150210c0276f172d0205050910471724279d06b81),
(0x27bace004e46d,0x40d004701b3153b06eb080e0098103a06f4074a11101364215a06b817810282180306b6073307a207d908070799072106e51576258d077016f0080d0),
(0x13df37e0272ad1ae55a88f2,0xbf029c323124a4078210fa2542057111f003e817f101b3171f06eb06bb172100e326f400a50271158d028216b6073307a207d90098174a126926e51576279901cd26e801bc2803077016f007500)]
private def learned25 : Array (Nat × Nat) := #[
(0x2359ae67037beaf0a5691e7be0,0x9b04da010807311542057111f00),
(0x13dd670027,0x4ed0725070d043713f8038b26fe107811c102ee16dc08110810009816e806f4074a11bc2269273f17481707180f04cc2779177016e5172106f0079905762750073307a207d9080408030807080d0),
(0x13dd670490,0x77a075716c815711454047b22ad304c03450509220516f4076c06ca1722104715ba16d7174a1779172427da08040807080d07751777126c2207272d16ba181208030),
(0x13dd67095b,0x6dc0226265a404636ed06cb0714151c03972793135526da065804bf11d313f0348f104c273307a208040807080d0405173a07d906b81389171f077107561047053b079d18130803077518120),
(0x13dd671be1,0x711071b241014e12172122617f1343716dc028216b6073307a207d90807080d06b8171f078f0047053b079d181308030775181208140),
(0x116b9bf23c9ad26fb38147933d95a424f01bef82b3af5e,0x4bd0034117216af0231244a038c1454011016f4058d0002277015711),
(0x13dd67159d,0x76c027125b160a5371b173815ae08160711128216b6073307a207d90807080d0777126c2207272d16ba171f0756178f0465113b16ac1047053b079d18130803048b06b817751812070308150),
(0x9eeb38,0x322039716da075b065a21d3174a06ab08170815081407561047053b071f079d1813026c272d177516ba1812073307a207d908030),
(0x9ef59c,0xfc00ef11891753178726a516c8147b210f04212799057626ba072d072503732234226c0444174a258f021d051f17d9070116e10707073f070a079d053b13a6081808030),
(0x9efbe0,0x77a06c81757147b24540345057116f402051207226c272d177716ba17991098058d053f06ca16e10707073f071110d81819070a079d053b13a6021d0818051f180307d90),
(0x9ee026,0x47b06c804c1074506cb06fc071412dd129826fb172d177716ba15161707073f00d8170a079d053b16dc058416e103a6051502ad281a0819021d0818051f180307d90),
(0x4f7,0x4380704174526a5174c16c8176f147b278a171a03e3205d07142020229b37120799081b04f802ad281a016c10d81819070a079d07070516153b173f06e1021d03a60818058f051f180307d90),
(0x6f7,0x773081c0),
(0xcf7,0x785081c0),
(0x48f,0x79b081c0),
(0x68f,0x6df081d0),
(0x46a,0x6a708200),
(0x68d,0x6f208210),
(0x695,0x77b08210),
(0x693,0x6f5081c08210),
(0x36cc5695ef9be,0x57e020b14a714f8081d0),
(0x13c578a6f9bface94e1af895b,0x18406f420422032109802ad3),
(0xd6802769c1b555e759d,0x32043736f4072513642767121d282604f1120b33f52261151f151a0282176616ca1584174013f815480825078b170116e10433276f172d081d081c08200),
(0x6b4013b4e0daaaf3,0x2f9078e12342445174a2827075316a5178b158f051f170116e10433281c0),
(0x9d6288f78af4568962f5bbe0defd63717d,0x4b5074e02c111890076149c23a43329101500ef12d612f91),
(0xad557b267a77dbe0,0x4c1033b202703061766151616e10),
(0x9da70ad535912c55ed59c,0x33a038032ba243c182a07591471218035db26f9036700b1108b02c1149c220011e602e817530829016f13732234244513db0444174a258f0708051f153b16ca1701170a028e07661739058711ee157516d016e1081c081e0),
(0x4ed3836ca3ce2c04b1aceef8567af5c,0x49c010c04ed1725021d21c1043712ad04f8120b33270376251f151a0282181d081c08200),
(0x35a009da706d947ba3ce2b916035912c6b3bbe1,0x6a4005f03f91438043f14a8208b22c1149c279002c7021530111483120b14f803e3204027142475282c022616dc058f0708051f181d0),
(0x236809da706d5,0x364021d26f42826003214f1120b33f52261153f082d082b047b352d06c80828039c2740108705841558151616ca13f8153b176616e10548076f1433272d06b8151f151a0282181d081c08200),
(0x1b511eead58af56755ed9bf,0x34502051261158d0),
(0x36a23dd5ab15e8b05676b7eaf6,0x4c102dd147516dc053f182f0)]
private def learned26 : Array (Nat × Nat) := #[
(0x13b4e0da88f756ac582b7fbe1,0x70d02a103f80020042326e412dd147516dc081c0),
(0x236809da708f7,0x2a1070d009803f8050920ce2205158d053f0831057e18300714174a15841516170116ca104716d71724228e026c2298282e081c0),
(0x35a009d16a8f612592d6b3b9bf,0x35802a5003a12590110130f158d05b023c136eb06d40),
(0x11b404ed38,0x2a5032403040046122611a916dc053f1833074a1714175b176916cd03d1337234c8310c140d06b4015a078803a6104706eb058b076606d408320298226c282e051a028216b8181f08200),
(0x1ad004ed392489a459f4ad61266f86b3b9be,0x2a50304032401a91714110c14792226139f26dc0795176916cd037234c832ed045d132714b12161113914f9081f0821081e0),
(0x35a009da728f667d2b5b7c359d,0x6cd04c83437028b0172203a271b11101019071c083506eb071f06d406b401ca0788058b081f0),
(0x8da02747b6f8737e24b,0x78d00b92302215c308301af033a16a2239c245c10d002ba275b17a7129f13d134c836eb06d402c116b40788070e176600ac18360771083406b8107f348e16ff06d7058b081c0),
(0x46d013a3db7c224a,0x60506e9142220d017a8139c337f10af13e8140d22ed26bb16d4070e17660836007f377106d7058b083406b81821081c081f0),
(0x236809d1edbe1,0x4a7075b183713d13838083606b8183406eb06d40771007f36d7058b081c0),
(0x46d013a3dab3824b,0x4f6076426cc139d116010ef23ae13c9274a27a4075b142125f143d133c136eb06d40839071910ac107f36d7058b081c0),
(0x46d69ca3db7c024a,0xe403ae176e117537a814ca039c3279037f115a20af13e8140d22ed26bb170e16dd051e176b0433176606b81769130c211e16d106d7058b071f06d4081f081c08210),
(0x236a568972496,0x4fe01ec34d6372b0),
(0x46d013a3daf7eb7c,0x4fe040c3120335810e412a5083c001b117c16b40788058b0572030f183a13c1383b083406eb06d4053f0839081c08220),
(0x236809d1ed7bf,0x71b017215f730dd22ef26bc221e183d050e139f336416f426b8107f35b024c836eb06d40050144d183a183b0834053f083906ad06d7058b081c0),
(0x11b404e8f6,0x833010c11f6139f253703ae083e044d183a183b053f083906b4007f36ad078806d7058b06b818340822081c0),
(0x4ed3947bc56895d37d,0x52d049c378b02c7057e015701611556074a1537081e0),
(0x2747bbd6c49b59d,0x52d049c378b02c7057e0),
(0x4f15adf0bd6c49a6d2cdf9c5df38090,0x7a003ea03f20765118b16c102ba278e17a6152d178d149c370d1),
(0x1ad004ed3947bab4f7c337b,0x541018b13ea12ba22f71015384202df13db04a72841051e176b01570433110911611556074406eb128e07011709081c081e0),
(0x13a3dd5a7be1cdfd67049a6d2,0x541018b13ea12ba22f71015384202df110917250437158416eb128e044513db0701181c0),
(0x47bbc649a6091,0x529032c31e6377d26eb128e081c0),
(0x13b4e51eead3df0e6feb3824d,0x76004f6072f16a527a6152d149c3845078d17a11548076b151e084403db0701181c0),
(0x46d013ab55e32f58,0x6c806a5047b24f6146b076008340087083f081c0),
(0x46d013def8498f19,0x2aa02c117a016a313ea078b03e0072f0847033a10122105139c25581789000711ee157516d012df110917250437158416eb14f9184303ae28400701183406b81157270906d71724228e083f081c081e0),
(0x46d013def8da4f59,0x18b048d301222b136c805860031278b03ff13e0072f070a078902df110917250437158416eb14f9184303ae28400709070116d71724228e083f083406b8181c0),
(0x236809ef7d59c,0x78d070d13f222f707a013ea0765118b16c102ba26c8178e147b246b0849051e176b07a10848015728460445108702df110917250437158416eb14f9184303ae28400709070116d71724228e083f083406b8181c0),
(0x11b404f7be,0x49c0157052d051204ed1767072b01c102ad084a0725043714f9184303ae26b816eb158418400709070116d71724228e083f0834081c0),
(0x13b4e51eead3cdf92c77c224d,0x4ed01c1049c084616eb128e072504371584181c0),
(0x4ed3947bab4cd657bf58a12c55edbe1,0x6f90471108b02ba138a033a26d8075a1380346b12c11157284c043c120012e81753036a16eb128e0701158417090739058711ee157516d014f4181e081c0),
(0x9da728f78ad2c5c95d7bf58a2bdb7c024c,0x73e018024d7082a2027073d03a420de26ee11ae275a106d146b155622c11157270a028e081c0),
(0x11b404eaf2,0xad01ad10dd13e2219d2502051717b50458255b10ef1783151e1753176b01e6243314f6146b276002a1177d249c084e084d047b352d06c806a316b81834008706eb170a06ca17011709039c255816d715ba14f4184b0724228e083f081e081c0),
(0x13a3dcd5d7bf237bd69af6091,0xad01ad10dd13e2219d2502051717b502a1170a028e06ca16d715ba14f4151e181e081c0)]
private def learned27 : Array (Nat × Nat) := #[
(0x8da027,0x1ad01982706271e00dd10c4119d229d378d170d1850055b1783151e1786276b00ef17a1075316a514f61760072f178b184f05ba14f4184b070116ca16d7172426eb128e083f0834081c081e0),
(0x236a3de6f8af7,0x78607bf116116a514f314f616c811353760047b272f16c71087070116d71724228e026c172d16ba1851081e081c0),
(0x995a737c57b467b3c0f58,0x18902d522d72135322336c7151e16ba181c0),
(0x991eead3bdfabda33d9e0,0x54f02d7124906f606ee11ae2853051e16ba16f426ca181c0),
(0x8ea8f7569abd84af9e19df55f0057be0,0x14c047f3295333b24ec273406b1220804ac030616eb128e0516181c0),
(0x236a3def7ef5b,0x2b10318148d0541218b138a22df185506fd258006d801ae254f222312d710ef273d03a42854051822e6119d11c500c42261218616da06c71798174b051e16ba185106eb170a070115ba14f416c8078b085206f426ca16d71724228e081c0),
(0x11b51ef7bf,0x4f301353161375a0856026c16f426c7172d16ba185106ca16d71724228e081c081e0),
(0x263575ef8e70f5a,0x50902ad02051454276c055415151506104711c731612777172d16ba158414f3174a1263170116d7181c081e0),
(0x2647b9abaf7cf58,0x1f30510170211431438010b22b6229810d4171426fd2475253f1515002f032712153261338e18580193274a154f126314f61135376006c71777172d174b051e16ba1701151616d7181c0),
(0x1323dd5a77be7adbd74056738,0x51001f30143170210e11438055602b6229817142475253f1515019320d412153261354f174a158f026314f31777172d151e16ba170115161709038e181c0),
(0x995a695b0159ce5a739be,0x5100143109700e1154f10d41556058f04a714f906c717011709081c0),
(0x11b51ef9bf,0x48d018b12df101223ae22b1374a2318126125ba151e16ba16eb170a070116d713e00186175a158603ff178906c8078b072f085908570724228e0851081c0),
(0x8da8f7,0x71402982475285b153f185c085a06fd238e13ff1580075a185907890857051616d71724228e072d174b051e16ba1851081c0),
(0x11b4e72d38,0x4b100d1176410971534177f06ac1465148b0747058f03a6126c251f16b8172d16ba1766071f06d4077106d7058b085d013516c718510821081c0),
(0x11b4e7337d,0x66006ac12ea1470033e139c23eb1187047912d13751177c075b153f141f14b127932270058f02bf153706b816c71851071f06d4070e1766077106d106d701ca0788058b085d085e081c0821081f0),
(0x46d39ca3e963137b,0x66006ac12ea1470033e139c23eb118706c71851070e176606d701ca0788058b085d0364185f06b8175b181c081f0),
(0x8daf5bdf0be749af9bf,0x4700465239c205810d000ac148500191851070e1766007f36d7058b075b14b1271f06d4085d081c08210),
(0x46d7ad9ce77c2f9d,0x77c0860158f04f9086102a007a404b126c71851071f06d4085d08210),
(0x11b5ebbbe1cdfc5709ae8fb,0x4700465239c200a1257033611ce109120fb00cb3851071f070e1766043106bb16d4007f36d7058b085d081c082108240),
(0x236def9eb6739,0x77f0534209706ac146510d12470039e039c245c20d006a2075b186302a00011210d251c0139286203ae285f03ff113516c71851070e1766077106d7058b085d0789081c0),
(0x46dbdf3d6eb3b9bf,0x2fa0729000d044a16af053412b3246515c1248b0554039f25711454059f444d1127001936b817771851071f06d406ad007f36d7058b085d04f318640821081c0),
(0x8daf5b8ad66f9a3737f,0x2306651148330c36e0177916fc076606eb071f06d406d106d7040511ca0788058b085d08510821081f0),
(0x236bd6ce7115aacec5ff37cd1b,0x7ab039c24483187039f12b62479186606b816eb06d406d106ff007f36d7040511ca0788058b085d085104f3151d081c081f0),
(0x236def9eb68fa,0x663048b0479232b2867053f1515086503271193274a1764075b16b8151e16ba185106d7058b085d0263158f04f31864081c0),
(0x8dafa08ae4681671be1,0x226064a175e06b8185d08220),
(0x11b6f7cf5b,0xbd065a1571186903a612072397236b2011251c02bf232230cb34b138680263186406da072d16ba18510766071f06d4077106d7058b085d08210),
(0x8db7be,0x110003a371c01f61454239f24f3155415151546113531c7371b175a086a06b816c717771851007f36d7058b085d0822081c0),
(0x8dab38,0xd074a103a175b11101322276c028d15cb00d9236a30b526a812fa379f175216f417411747036421f616b8171f06d4077106ad06d7058b085d086b082108220),
(0x46ddf03d6d1f537a7cf80c523359d,0x30304651072047004ac02a42732054b076422e4139d10de203723e6222836ce02fa21f8100d071f06d4070e176604f4186b050e117b14fb1384148017a4007f36d7058b085d02e6176204f306c7179818510821081c081f0),
(0x46ddf03d6d16a8fa,0x2e401b6205805d044651470039c20d000ac186d013f16b006d306a102a002a3017104f303c923eb37a4075b16c7170e1766007f36d7040511ca0788058b0851086b01f2185d086c081c081f0),
(0x236ef81eb68b5,0x4cf06db14ac0465175914700398339c23c917a8038721712322386e01f216c71851071f06d4070e1771007f31a8158a03be23a6286c0766086b06ad06d7058b085d081c08210),
(0x236ef81168f9e,0x3c9017126db013514cf024404ac0165338726c71771007f31a8158a03be23a6286c086b06ad06d7032e251a11431346133e11ca0788058b0766085d0851081c081f08200)]
private def learned28 : Array (Nat × Nat) := #[
(0x49ef9f8ad00c49aed5b,0x2e401b6205803693),
(0x46ddf03d6c5ecd5a,0x13f04f3086d139f30ac26c7107f36d7086c03222870086f071f06d406d3040511ca0788058b085d085106b006a1081f0821081c0),
(0x236ef81eb62f6,0x73d04ac105c2244165622a032b32871144d2546087206b006a106c716ff04f413be23a6286c086b06ad06d701431346133e11ca0788058b07660851075b17a403222870086f071f06d4085d0821081f0),
(0x11b77c0f5b,0x39c07aa00d000ac12a31127287303c927a4075b13222870086f06c71851071f06d406ff007f36d7058b085d04f4186b086c081c08210),
(0x8daf5a,0x4f301353161375a06c7185103a6286c0766085d081c081e0),
(0x8daf58,0xef054e039d2162077e01cf205c2406104e10ac1019187414f4186b0875007f36ff06d7058b085d081e081c0),
(0x46d,0x33a075426f1044331ef10cb37a4139c23c917a80422187608741875086b00ed2587107f3771072c06d7071f058b06d4085d0821081c0),
(0x6ae,0x70708770),
(0x6b8,0x74808770),
(0x24d,0x76108770),
(0x26,0x77508770),
(0x6b4,0x54908770),
(0xad5,0x73f08780),
(0xad3,0x50c081d08780),
(0x8b4,0x18f0822087c0),
(0xb15,0x70e087d0),
(0x4b2,0x2c1087a08800),
(0x6f86f7e491348a3e1a7a8fb,0x2d201ef12ed20cb33d1181f0821087b0),
(0x1be17ade6fc92291447d2ce49aed1d,0x12b078d00b9229f115c34c833e80705174911a312c800ff21af079006a226ab1019187b087c08210),
(0x49138cde841ec24b,0x6cc079c02a534c8387b0),
(0x37c2f598ad5efd1ecd3d,0x74901a3170505ec23e8188406f9158c0471138a12ba145c288300aa14ee06e3154b04f6076427a40882001914f4139d16f606b506bb171f06d4006727942776042217390736175a187c081f081d087b087e0),
(0x1be17acc56af7e8f6,0xcb0764136b1732175e10782885071f06d406da075a139d16f6042216c90406104e14f41821087d087e0),
(0xdf0bd662b57bf,0x6f904b70471138a02ba145c23b0343c178d1200170d16eb16d8077d128e0886039d175306f6042217390736175a187b087e081c0),
(0xf5dadf134cdf537b5bde701a3115c,0x6a4036503f91438043f11932281151e176b00e0146f280427142408287b0879081c087c0),
(0xdf0bd662b48f7,0x51e0193076b045920e0146f2804277923cf3320340e307436d2088804b722153408258f04a7153e04f902df23f2175c160366ea045c10e6278d10122031270d170a06eb1475218613e0077d128e075a158603ff17890887081c087b087c087d0878087e08210),
(0x3d6c922d1827d567737cd39,0x4ce010802a5309e14610438146f26fc26e001932281137234c8351e12ed076b045d10e0175c153e03eb24f903b828210879087b081c081f087f0),
(0x6f85eba491aceadee6fe24b,0x10804ce216c02a531a9132407141769137234c838790821087b0),
(0x1be17adc569eba914248b4609f559d,0x79a00bc3023336d26a41792043503e8188b077916fc01bc2499288a0201153e0019287b087d082408790),
(0x1be17adc56af7cf5d48a1244d228fb,0x14201a304dd01e4231610f01242079e04a7274a2705009124712011271703e812ed20cb34b133b813d117890821087c087d081f087b0),
(0xdf0bd662b559c,0x763074e138a11f4030033e814c816f911d6047113b512ba139e045c288300aa14ee04de16b5024203db04a7274a27a4088d071f06eb06bb16d4088903ff17890887075a187b087e087c08240),
(0x6f85eb315a,0x764058f088c24f9079000192011188e088d071f06eb06bb16d4088903ff17890887075a187b0),
(0x3d6e2b759d,0x6e6078d1790073b10111524287b0)]
private def learned29 : Array (Nat × Nat) := #[
(0x22b64fa,0x76a070d06eb178d03b806e6075b087b0),
(0x22b624f,0x6eb076a03d1270d049e075b087b081f0),
(0x6f85eb2490,0x3b001ef145c1789175423e033ed3031321a36d4170a06eb17390736175a16f908910547278d1892088f087e087b0),
(0x235492757dbe056f967259c,0x4dd03161142375801a3009331e4270504de187d0821087c08240),
(0x6f85eb259d,0x26b007716b91316139636b700f023cc3717071800642790189106da006727390736175a12ed23d11893075b088f087d087b081f0),
(0x37c2f59,0x438030e328321be0093246f249910391714224216e307691894121c3895009126ea143b33ff16053789088253e812ed271f06bb13d11067279d18930078175e036b206426f907901891075b088f073906da0736175a18210824087d0878081c087b081f0),
(0xdf0924eb7e8d4,0x242036a223936cd016414c836d312ed0282242036eb06d4039d277e008727050896081e087b081f0820087e081c081d087c0),
(0xdf0924eb7e24b,0x437053e1172231f371b1327074a16cd0164175b14c836d313d136eb06d4026920af3897008727050896087e081d0879087b087d081c0),
(0x37c26919bebd6c9aaf5c,0x36b00cb375e175b0078274a0423332726da0821087d081c0),
(0x6f849275bf,0x74a088c06e906f91091089903f81343149e147e2898026920af389704fb119a10b1377e089606bb16eb071f06d400872705087b081f087d081c087e08810),
(0xaceef85eba914248b4622b4f5b,0x7900011188c187b0),
(0xdf0924e6fb15a,0x89b031f153e0040274a177e089606bb16eb06d400872705005d189a081d0879081e081c0),
(0x6f8492715b,0x3ea077206fc1714049920af306422ed27a004b133d116da0891075b06e5089606eb071f06d400872705089a087d081f087b0821081c0),
(0x37c2493,0x2f600ef14f41242289c189d089a039d277e0087270504203896087e081c081d087c0),
(0xdf0c56ab7d37c,0x70d078d0015032c277e139d10ef22f60161116204f41269124221cf253914203896087b081c087e081e087d081d087c0),
(0xf588ad56fab3a8f7,0x51e0193076b045920e0146f2499177923cf3320340e307436d20888032c378d170d170a02c70215328e05391420305d175c17900011131f153e0040281c087d087b0879081d081e087c0),
(0x6f862b55be,0x89b06bb1794277e06d408a00051031f153e0040274a189f005d18960879081d081e0),
(0x1be18ad56751ecf5b,0x89b0327177e089606bb16eb06d40),
(0xdf0c56ab3a8f6,0x437053e1172231f371b18a206cd04c833e806eb06bb16d4089e087e081d0879087b0),
(0x6f862b537d,0x725043714ed36a6070d03f800ce227111c1071c053e131f3327023926eb1475128e08a3074a18a1087b081c087d081d0879081e0),
(0x3d622b57bfad0bd6f3c28f7,0x32c039d178d10ef270d13a42015081c087e087b0),
(0x37c315a,0x505f920ef12ed039d279420af277e08a503db00191406116114fc116204f41269134f224228a401cf253914203896087b081f087e081e087d081d087c0),
(0x37c28f2,0x3d103e806eb06bb189e075b08a6087b0),
(0x37c2f5d,0x46f043f371423323091242036f9089106d4121a3772170412382031370a079d054728a7039d232c378d189208a60896087e081c087b081d087c0),
(0x1be1,0x3f80423223928a800781242175e0162236b247126f906da0892089106e508a6042031cf2896081c081e087d087b087c081d0),
(0x19be,0x53f08a90),
(0x2484df637f15b,0x731029521f00180374105472397278d16c416da0892089106e506eb170a087908a9087b0),
(0x479cdf5a70f5a,0x78400b52271274e10ce352a23f8178d170d1716275216f411f015421500131f387d087b081c08a9081d08790),
(0x23de6fad38,0x26108ac074a18ab057111bc26eb128e08aa08a9087d081c0),
(0x11ef37d,0x33b030611803591154722bf078d179018920891074a02612239116118ad0537070a028e08a9087b08aa081e081c0),
(0x23ddeb715b,0x2d606aa2156336c2361146a139d22bc234f232c310b242031cf20a62759042513e9333b221a318035472340278d16c4171808920891070a028e026911a8158a08ae087b081e087e081c087c081d08a9087d0),
(0x8f77ad934eb3eb38,0x39d018924b725e7154b134f26e308ae017210c426da06eb128e03db08af026123a436c40340187e087b08aa081c0)]
private def learned30 : Array (Nat × Nat) := #[
(0x47bbd6c9a759f,0xde05d535f808b0034013a433db08af02612877087c087b08aa0),
(0x23ddeb64d3,0x57c034d018021ae233b032c13e9139d142500ef273d08b1070a028e03ae11a8158a08ae06b503db08af0261287c087b081c081d087e08a908aa0),
(0x11eef5b,0x42501c4173d04203458377d270d078d08b208af08ae08a9087c081d087b0),
(0x8f7,0x53904203161375a08b3026918ae087c081d081e087d0),
(0x8f3,0x6d408b40),
(0x915,0x6bb08b50),
(0x490,0x6eb08b50),
(0x690,0x71f08b50),
(0xf5a,0x5b0047e06f41343226924fb116121f0119a1539154210b13420331f375a08b7087b081f08b4087d081e08a9087e0881081c087c081d08790),
(0xf7a,0x73608b90),
(0xf1a,0x6da08b90),
(0x4f9,0x739087b08ba0),
(0x6f9,0x70c08bc0),
(0x456849737d,0x4ce010802a53542030f135801f0074a16f405b023c138210879087b08aa08b908a908b70),
(0x2cf62b424f,0xe4034d112b058210aa16b504ee06b3042011c403ae18be0790002617a403d1349e087c087b081d08a9087f08b7081f0),
(0x59eace6f7e24b,0x2a506cc00e4016014f6034d17642582139d179003e6202613c133d1342014de16b506b3087b087c087e087f08b70824081d0),
(0x9df2ce6f7f57d,0xd074e15ec626201a30204174902e5250e16c405cc41710078158e2420170502d013e818c0042504de18b9087b081f081d087c08210877082408b608a9087f087d0),
(0x4ef967337c,0x36c002a0488142d16c41718070f1582227e034d057f18c1070503e818c001a813ae158a01b8142506b506b3087b087c0821087f08b608a908bd0),
(0x4efa2b4b39,0x340005015d5174a153708c208b908aa08770),
(0x2b3afe0,0x5c7000d307620401329105018b908aa0),
(0x277d15a,0x1f004a436f401f4252a174e08c4057111bc245d24b123e812ed201118be174a11c4253918c3078d18bf042508a908240879087b087d082108b808b6081f08b90),
(0x23ee6fad39,0x6ea01bf12bf01be04b132ed23d11878082108aa081f08b7087b08b80),
(0x22b737d,0x36c02ca079a057111bc28c604a411f007410718089103e813d113972322375b087b08a9087d0824087908bb08b8082108b608b70),
(0x13be,0x8c201c408c708c5042508a90),
(0x11be,0x6cf08c80),
(0x157e,0x75908c80),
(0x8d524ddf81a3259e,0x70003c3271d2004222b211f387d08c808b808210),
(0x26f915b,0x5eb00de0225136c38cb039d16f604943171273010af15472340206422ed278d1718032234b130cb33d1189208910890075b054d03ae1269187e08b9087b08ca08b408bb081f082108b808b7087d08a90),
(0x4df33c08d5,0x6b2017216ef250d13c323e6200422fa28c405f846b304de10de1539045d33ae126913222340173d28cc087e087d08c8082108b8087c08b9087b082408a90),
(0x23e8496d19,0x6cc02a53746072a073224f60764277e23c1387b08c808b408b70),
(0x26f99e0,0x28105e8408d01890737134f253914de33e6139d28ce051e13c135b0276b02ed027618cd03ae13222340173d28cc087908b7087b0824087c087e081c081f082308b8082108b908c808a90),
(0x26f824b,0x53901a334e9372b04ce234812a534c8318415191742000508cf073d28cc087c0821087b08b708b908c80)]
private def learned31 : Array (Nat × Nat) := #[
(0x137c,0x30004de1732153906c9045d30af13e812ed28d008cf032226c40340173d28cc02691824087c08c808b408b6081f082108b8087b08b9087d0),
(0x115b,0x8c708d10),
(0x159c,0x74a08d108d20),
(0x24b,0x8be08d108d20),
(0xfe0,0x8c408d30),
(0x492,0x3e808b608d40),
(0x4ff,0x74e087b08d50),
(0x8ff,0x2fa08b8082108d50),
(0x91d,0x1f408d708c908d60),
(0x115f,0x79f08d80),
(0xb7d,0x4a40879082408d90),
(0x17bf,0x6f408d108da0),
(0x0,0x1f008a908dc08db0)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12,learned13,learned14,learned15,learned16,learned17,learned18,learned19,learned20,learned21,learned22,learned23,learned24,learned25,learned26,learned27,learned28,learned29,learned30,learned31]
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
private theorem block1264 : checkWindow 1264 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1328 : checkWindow 1328 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1392 : checkWindow 1392 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1456 : checkWindow 1456 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1520 : checkWindow 1520 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1584 : checkWindow 1584 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1648 : checkWindow 1648 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1712 : checkWindow 1712 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1776 : checkWindow 1776 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1840 : checkWindow 1840 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1904 : checkWindow 1904 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1968 : checkWindow 1968 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2032 : checkWindow 2032 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2096 : checkWindow 2096 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2160 : checkWindow 2160 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2224 : checkWindow 2224 45 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h1776 : i < 1776
  ·
    by_cases h1520 : i < 1520
    ·
      by_cases h1392 : i < 1392
      ·
        by_cases h1328 : i < 1328
        ·
          exact window_sound block1264 (by omega) (by omega)
        ·
          exact window_sound block1328 (by omega) (by omega)
      ·
        by_cases h1456 : i < 1456
        ·
          exact window_sound block1392 (by omega) (by omega)
        ·
          exact window_sound block1456 (by omega) (by omega)
    ·
      by_cases h1648 : i < 1648
      ·
        by_cases h1584 : i < 1584
        ·
          exact window_sound block1520 (by omega) (by omega)
        ·
          exact window_sound block1584 (by omega) (by omega)
      ·
        by_cases h1712 : i < 1712
        ·
          exact window_sound block1648 (by omega) (by omega)
        ·
          exact window_sound block1712 (by omega) (by omega)
  ·
    by_cases h2032 : i < 2032
    ·
      by_cases h1904 : i < 1904
      ·
        by_cases h1840 : i < 1840
        ·
          exact window_sound block1776 (by omega) (by omega)
        ·
          exact window_sound block1840 (by omega) (by omega)
      ·
        by_cases h1968 : i < 1968
        ·
          exact window_sound block1904 (by omega) (by omega)
        ·
          exact window_sound block1968 (by omega) (by omega)
    ·
      by_cases h2160 : i < 2160
      ·
        by_cases h2096 : i < 2096
        ·
          exact window_sound block2032 (by omega) (by omega)
        ·
          exact window_sound block2096 (by omega) (by omega)
      ·
        by_cases h2224 : i < 2224
        ·
          exact window_sound block2160 (by omega) (by omega)
        ·
          exact window_sound block2224 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapBranch
open OMA.CupCapBranch in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro g hp hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  apply anchored hp
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> grind only
