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
  h 6 7 8 = true ∧ h 7 8 9 = true ∧ h 4 5 6 = false ∧ h 2 3 4 = true ∧ h 9 10 11 = true ∧ h 1 2 3 = false ∧ h 4 7 8 = false ∧ h 11 12 13 = false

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
  | 4 => [lit 9 10 11 true]
  | 17 => [lit 1 2 3 false]
  | 18 => [lit 4 7 8 false]
  | 19 => [lit 11 12 13 false]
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

private def premiseCount : Nat := 1458
private def finalIndex : Nat := 2515
private def premiseWords : Array Nat := #[
0x12b0744f0194ea4d0cb0724f196f1a70195afccf01db92ad01f9724d10e95c701fd4642e1d95bf100172ea4d1b2f7c901b93082e01b8c84d12b4f68f0019728a001d748919507a50000c8648174e9a7019517a90000ec64b012a864d0e847030194fbc901b97506e001b97471b950e8e01972c4d175dbf0f17487a300cb7588f,
0x175029001975280174864d1956facf000000001506420e174f1a901db9748e14d0784f1d50ca8e18b53a8f01b6864d0010ea8b01f72cad0019752c01db4ecd1db5062e1b36dc8f18b4fa8f12d0b44f10e87a300192ca2d1fdb460e01f92cad18e91c7001d70ecd0ec474301f50ea8e0a284e0f14e77a300a48340f0014e809,
0x1db9750e18cb1a901b74e62e1b975d2f001b52cc01db8cad00150ea70ca82e1018b2da8f1b97de7001d92a8d1fd6a60e10ca94700194c42d1748620e0174e64d012e864d042e920f0197442d12b4f84f1b517c9012e9567018ae9a4f1db9706e1b4f1c7010eb7a901db4862e0c4e942f1db9662e192f1a901f750e6e1fda620e,
0x1487783012ce944f001b73070175284d150e76501fd6620e0010e84517287a4f1b72e86e016e864d0e50742f01db6a8d12d6f8af1530facf0150a64d194f7a90018e864d1936facf197dbf0f01fb0ecd172f5a901fdb702e1b317c9001d90c4d172f1a9001fb8cad0150864d174f1a7014d6984f1f0e862e1db7df100eca642e,
0x1b49de701f68620e1db9686e018a840d0ea8764f194f1a9001f96cad1db4642e1d70e62e14c97a7017487a500192a40d17447a3001950ecd1b0e862e12e914701930facf192fbc9014e696301db96e8e1ae91c7017307a4f0196a64d1db57e901b6ca86e0a96f86f0e64f0301fdb620e001b96e917291a70001db48714eb1690,
0x12c6f430150e862e12b4f88f1db75e9012f6784f1b971cf0197b5d0f0ec8764f14e716101d46420e1fb6860e1b96642e01b2e42d01db6cad001b92ca14d69a4f16d0faaf018a842d14863610001b8ca80ecb569000192c481fdb686e1b97480e1b74620e0eca765017471a301b97df1000153029197dbf2f018a864d1b74ea8e,
0x12c6460130a40d0010ec8810e956701f70862e1db50a8e01db928d001d4867192f7a901b72ea8e128714100192a84d1fdb708e1b50fccf0172e64d01d92ecd1fdb060e150e860e12ceb44f16b2d84f12d6784f1b952e8e1fdb0e8e1b0e9c701d50e86e00192caa0ec47a30170e862e001da86701d96cad01b94c4d1db75f0f,
0x16eca86e16d0fa4f12b4fa8f001fb7070010e8471fd4620e128514301d95be900019750818b75a8f14c71630012c864d01970c4d0196e64d1fd9750e1db5086e1db7086e1db9682e08631610001fb74701fdb8ad1db0862e0130ec0d12a914701db51e7001fd92ad001752ca1b975c901fdb960e1b70ea8e12e71430170e860e,
0x1b2c64d1b972e6e0e6290100194c64d001708691969bc7012ae744f1694fa6f0130c42d0c85143018cb7a901b56fccf10a8744f01974c4d193dbf0f192f5a9010e87a501b517c7016eb1a901db7506e1fdb682e001b68671fd0e86e0c428e1001f96ecd01fdb28d019750cd1f66420e001fb96b1d68420e1b315c9000150e69,
0x1b531cf0001db96701b752cd001062090ca46e3012a514301fdb740e16d4fa6f01b92ecd1fb7420e14cb16901d90e86e108756101f74e86e14ca96700a486e0f0000000219709a701fc8620e0130ecad01db90cd01974a2d00170e6712851a301b97086e17491a7000190eca10eb569010f4764f1fb4860e1db6862e001db745,
0x1fd50e8e1d08620e0ca9127014d07a4f01974cad0a48740f1db75e7012ae944f1db97f1016d07a4f153afccf0e65163012b6d88f108474101930fccf1b2f1c701fdb974e0012ca871d0e642e0430720f1f70e86e01fdb2ad012ca42d01fdb72d01b4864d1da6420e1f0e642e0197464d1750ea8e0192a20d01fb6ecd08631410,
0xe6314101d750e8e018ca20d1fdb4e6e0e85143000a8640d1fc8420e084274100196c84d0ca62e0f1b957c90016ca42d12c71430000000111951bc9001fd70cd1730fccf150ca86e18b2fa8f001b064919715a701b6fde9001b8864d172b1a9001fd90cd01fb752d1b974a8e1fdb680e0eca74500cb6f88f1b08420e0192e64d,
0x1b0e642e001d74871b93086e0ca5143010d4964f1b70fccf0012ca891d0e842e10e874301b0e420e0cb0744f0a629610193b5d0f1f50860e042a740f12f07a4f1d97bf1019509a70064314101b957c70170e9a700010e6291db97e701db71ef00196864d016c420d0196c42d12d6f86f01db0c4d1b95060e0194e84d0170a64d,
0x12eca601db4cad1750f8cf1fd9686e001fd487012e420d16d47a4f1db9660e0170864d1fdb486e0012ea480172e84d12d0f4af1b751ef00eca420e1db0620e1f48620e01752cad1b97508e1950facf01fdb2cd10ea94700ca8f4701f74860e0ca8f67001fdb52d0016e62901d950cd19751a9000175089108476300010e209,
0x1fb952d16cb5a9001b4c84d18b29a4f17349a4f12b4f66f0ca91470150e620e001730cc001db50710f67a4f1b735d100c482e0f1db9308e1f0e620e1b9d7f2f1d70e86e1fd4860e1b90e86e1b491c700428720f01fd0ecd10f6984f0017508501fb92cd17497e701db9708e1fdb420e0192ea4d01db50cd0a62941010cb5690,
0x1300150e871746420e01b950cd000a864a00ca620d12f7588f1b571ccf19315a90000000031b36dcaf0174c84d108636100016ec8b01fb6cad14d67a4f1b95062e1b975d101508420e0172e42d001fd5071b50860e01b92c2d1db15e70001b72ca1b90e62e1d06420e1db51ef00172ca4d01b74ecd18db5c8f1894da4f,
0x130e64d1fd9746e0194ca4d0192c64d16c91a700192a64d1f74862e12e756300eca7a50150fbe700196e84d1975bc7012d0764f0e87161001b2c84d0130a42d12c8744f001b750801fd952d1db57e70001930c512c514300ca512301b06420e1fdae86e12f7188f01972a4d0a4e722f1062961001fdb70d01db4c4d001b0e89,
0x1fdb742e1750862e01f72ecd0010e8290014e6090a486e2f10ea743010f47a4f00a8620d0196ca4d001d750700174eca1734faaf0e82701016e75a3012d7584f0cae924f1b75bd10000e864a1294f66f018ca40d1750ca8e0190864d19751af010ca542f012ca40d000eca8b0192a42d12b4da8f1fd4862e10e8764f10e87650,
0xc50762f01750ecd0e64301001fdb90d0a426e10000c842a001b50891734facf1b74642e0ca26e1000196ecc14c97870012c420d01530ecd1b972e8e000ca8690c6516301b975c700ec4340f001b50ca1b97df501974facf0192c84d12b6fa6f150e96701f08620e1b97460e012ea64d19517cb0150e7a501db0ea8e1b975d0f,
0x1975bd1001b92c4d0c426e1001d94c4d00c8620d174c7a501b50e62e0197242d00150e6710e97c70001b6caa001db508170e9c701aeca86e00130ec80a96fa6f16e71a301b94e86e019752ad0a486c2f12d4964f1ae95c7018d4fa4f1750fccf1d70ea8e0197526d1f50e86e1b97020e01db72ad18b6da8f001db70712d516af,
0x12e842d014ea42d0010e8691fd0862e001daca801b92a4d0ea690300174ea4d1b52ca8e01974a4d1b917c70150ea86e001746490cb0964f01f752cd001972ca0ea8704f12d4f68f01d94ecd18d0fa4f00196caa0016e8090eca842e1fb7486e1fb0e86e01f972cd01fd972d1b95086e0c462e0f12cb149010e97a701db6e86e,
0xcb0764f1fb4620e0c4e742f12e7141001fd52ad12cb56901f74620e1f70ea8e1317588f19517a7001b90ecd150f7a9000170e891db0e86e01974ead0130e42d10e896701db94e6e1fdb706e170e7a5001fdb8cd10e778301db0860e1fd6862e01b90cad16c71a3000174caa10e9bc7012ae964f01b2a42d150e842e1b0e7c50,
0x1b97de9010e8947012d7588f001d68670ca84e2f170f5a9001fd8cad19351acf001b4869197dbf4f1b74c86e18d6fa8f0a462e0f0192c40d0cae542f10c8764f0cb0924f0174c42d10eb78901f50862e0014e62910e474300192ca4d1b70ca8e0ea474301d68620e1750860e001b974514eb78900e871410018a420d174e7a50,
0x1db9742e0ea690101b97486e0c85123010827410042e720f01fd752d001286480a92f66f001fdb680012ca4a12b4764f152b189001fdb6ed19735b100192420d10ca9a70194fbc70108474301db9740e0174e84d01db2cad1d74862e00174e670015086917487a4f0a4e922f1730f8cf1d70fecf0a62901014e476300eca862e,
0x12eb56901d97bf500012a84800153069001db68718b4fa4f1b94e62e12cb7a9012ce964f0e84701012b6f88f001b970501b4c42d1db9700e00170eca1fd0860e01b4ca4d1936fa8f1b50862e1b974e8e0170842d14e91a7014eca86e1db57f101d91be7016ae984f0c486e2f000ec8490196a84d01d972cd04286e0f0a48742f,
0xca8724f0000000410cb78901fda862e10e696301d50860e174b1a9010e77a301b94ca8e1db70e8e0130c40d1d50862e00174e850852f62f0a428e101fdb6a8e170e420e1b095c700c642e101b0e842e1973bd1001752c4d1b957d1014c9167014e97a700017306916eb5a901fdb970e14e876500c846e301d49de701db75f10,
0x1db7482e1b96ca8e0010e64912d758af1951de7001b4e84d001972cc1db37f10001952aa197b5f0f18b2da4f172f5a700130ea4d1730facf1f46420e1f0e842e01db684d16d4fa8f0194e64d14851a300c286e0f00192ec81b97308e0015086b0016e8671b68420e1d48620e106294100192e42d0ca8744f01db72cd12cb1690,
0x1b968900174629197b5d2f0014ea4a1b74862e14cb7a900870340f016ca40d0000001200170ea714ea96701db7486e01aca42d1d66420e0e84301010e876301b66420e1b2f5c9001db92cd0010e809126514301fda820e170e9c5001b30ecd12a8744f0196e42d000ca4290130ec2d1d0e860e10e6420e10ca967010e67630,
0x10cb7a9017487c5012ae542f001f0e671db94e8e001fd7070010ec861b48620e1b750e6e1750fecf084270101b46420e0e4270101b971c70196d1a90170e642e10e876101b75086e001b74871fdb966e0130ea2d01db6ecd01d94cad16f47a4f01b750cd0cae724f1f06420e0012ca4817347a4f01db0ecd12c956701fdb062e,
0x1d92c4d12e31410170ea86e1294da4f0014642701db0cad1d74e86e1d9b5f0f01fdb92d10e6943001f9752d01fd96ad1f94e20e19317a9000197487001b95281db92e8e01d96ecd0a48702f01d972ad10ea765001730ecd10e95a701db4ea8e00174c4a1fdb700e195b1ccf196f1a9019715a900e6316101b970e8e1b74ca8e,
0x1fdb0cd1fb0860e1b70e86e00e8620d16d4faaf1fa8620e0014ca8900150ecc0863561018d51aaf1b375d0f01fd92cd19731af01d97be9000170e871971bc9000196ca812cb78900eb0744f0ea8744f1d97be7010d69a4f1db0fecf1934facf1fa6420e12b0964f1fdb662e10a69430170e842e1fdb462e001fdb6714e71630,
0xe8516301da8620e1db4860e0014e84c19375b0f1971bc7012d6f88f1287143001aca40d1296fa6f1b97502e0130ec6d001752aa06431610014a864d18db3c8f1db9620e12b0764f1b75080e1db6820e1b0ea86e14d0764f001b50e9001b086917469a300172c84d1db97e900cae944f0130ca2d1d74620e1fda860e1db74e8e,
0x1b0e871b970a8e10863410001b0eca1fdb086e0197524d1db74e6e1fdb750e1b0e860e1fdb748e12b6f86f10e978700ca86e4f1b751cf01b4f7c700c8516300130864d0130ca4d001f972801b74cad1530984f1fda642e1b930a8e172b5a900a94f66f1db7502e0c90764f1b97462e16cb1a900428700f1750e86e1975de90,
0x1b4c64d0012ca46000e864c0cb2f68f1b917c901db96a8e1b509c70152f1a700a28540f148778101db31ef00015086701d90ecd1b4f1c901db4e62e0197284d1fdb660e01b4ea4d12b0944f1b951cf018b0fa4f12d67a4f10e874500150842d16b4fa6f1fd6860e1fb0862e0a46340f001fdb88001db7490006420901d9752d,
0x193b7d0f1b90ea8e10c8420e0197484d001b70ca12b4d88f000a842a10e756301db7508e1fdb962e10d6984f1b96860e0a842c0f1b90fccf10c8744f001086290130ca0d1b50ca8e01b6a64d1970facf0017506914cb789001b70ecd12ca9470170e620e1975df101db7500e172f1a701fd9708e1b08620e0018ca480ec8744f,
0x8427610018c864d001b72aa001748691750facf1931bc9012d4f6af18b4da8f01db952d0196ea4d0c50942f1b09de701db0642e1db50e8e12eb1490016a864d0a482e0f0ca690300cb5368f1b97500e0c50922f0130ec4d01db70cd0192a80d16e95a700ec476301db71e900e6514300014e8671db75f2f1d0e620e014e864d,
0x10a6961000150eca12f4784f1d9b7f0f1d50ea8e0a50722f001b74890c4a742f1b2f5c7019731a90001d50671975bc900174a64d12f0744f0192ca0d18d0faaf0010e8670175242d10a6963000150e89001b5085197d5f0f12b7588f01db2ecd15291a700ca95670000eca4b01d952ad01fdb50d01fdb6cd0194864d10e87410,
0x150eab1d50642e012a840d1950fccf1db5060e1fc6420e01930ecd01db6c4d01b9284d0010e609064356101b96862e1d95be701b95020e1db4620e1db9746e01fdaecd00192ca801db2a8d012ca64d1db71e701b74860e0cb7388f012a842d1fd9086e0019752a0c4e722f1508620e10e8744f0e8716301750e62e06437810,
0x196f5a901b97482e1b971c90152e642e0c50962f042a6e0f150e642e001d0e670c50722f10e8620e10f6784f1db72e8e04286a0f1db7462e0174ca4d0014ca871530784f1b291c7001b94cad1b4f7c900194c84d1b70e62e01fdb88d1db9702e0130c20d01fd96cd14e778301db6642e1708620e150f78901b68620e01b92cad,
0x174f1c701485163001db284d01d92cad00a8420d124e742f1b6eca8e01b8a84d10e8420e001b686901b50ecd18b49a4f0c50742f1b9d7f0f001b48670cb4764f000ea86916e47a301fdb968e012ea42d000c864c0130a64d19751a70172e9a70001fd96510e69410001b752a16d49a4f0192c20d10f87a4f196fbc9001fd8ecd,
0x188420d12c914700192864d1fdb020e0e863010001b50870e90744f000a8648194e9a701b4e7c5014e916700cae744f1b97082e01b4e64d1892da4f16d09a4f018c420d0a886e4f012ca20d1fd7486e10ea967014d6784f1fd6e86e1b49be7001d952cd1974fa8f01d50ecd012a420d1fd0620e016a420d1b0e620e1b50e86e,
0x1db4e86e1294d84f01752a4d00130eca001975071b95286e01972cad01db752d1d935f1001970ecd0196c64d1db17e7014eb7a9014d0984f174f1e7001db8ecd1b96e86e0196a80d10ea74500ca42e0f12d0744f12d4764f0c96f86f0128420d108476101d70862e1b974e6e08462c0f14c516301b75df10001b0e671fd0642e,
0x10c47430001b086718f71a8f018ca42d0a462c0f12c8542f150e9a700863781012b6f84f1d751ef001b2864d173dbf0f000ca86717095e701fb4862e0016ca481b74e86e1d0e862e1b972c8e1fb4e86e000ec42916e91a701b94c86e1087563017309a4f01b752ad1d9b7f2f0014864a1b72ca8e1b94ea8e1b9d5f0f0174e42d,
0x17295a700172864d1706420e001db74719309a7001daa84d0014e86b0017486701fdb94d0eca542f014ea64d1fdb746e174a9a70001b74e90192c42d1f0e860e14e978700e87143012f4764f16d2fa6f1b30fccf18d4faaf0c4e922f12d0542f0172c42d0010864c194f1a70000000010c4eb22f019752cd1b50ea8e0197528d,
0x1975bf101db9680e1fd6a62e12eb789001fb72cd1db0e62e1db97f501b92ca8e000ec86b0cb95a8f01752ecd1530f8cf001fb70800ca420d1fdb6e8e0cb0944f04286c0f01b94ecd001db087174a7a501db9508e001f95281b93080e0ca86e501fd7062e1db0842e0c4a6e2f001530c501b2a64d12f0764f1d74860e01b2c42d,
0x196f5a7012b4fa4f0cb4f68f0c4e762f001b7507001b974910a694101b731cf01082761010ca745001974ecd01972ecd10ea9a701296d86f0c4e962f0ca42e101b935d1018cb5a90]
private def learned0 : Array (Nat × Nat) := #[
(0x2380f1c,0x6d003c0),
(0x3c726bad37,0x73003c0),
(0x3c7273ad3b,0x90003c0),
(0x22b4f16,0x93003c0),
(0x3c7ab7ed5d,0xd3003c0),
(0x11e68d0,0xde003c0),
(0x1e280d0,0xea003c0),
(0x1e34cfb,0x126003c0),
(0x1e28ad0,0x12d003c0),
(0x2461ab2ad7,0x13601300),
(0x15aa8d4,0x14f01300),
(0x3c7a73ed3b,0x152003c0),
(0x1c515aa68d,0x15e01300),
(0x3de91f0adb,0x16301300),
(0x345d5a668d,0x16f01300),
(0x3c7a6fed39,0x170003c0),
(0x4588ee027,0x18e01730),
(0x15aa8b4,0x19a01300),
(0x3c7af7ed7d,0x19b003c0),
(0x3c74de6471,0x1a001730),
(0x1be15b268d,0x1a801300),
(0x1bd95ae68d,0x1aa01300),
(0x3c72b3ad5b,0x1ad003c0),
(0x3c6aaf6d59,0x1be003c0),
(0x2561a32ad3,0x1c101300),
(0x23c0f1e,0x1cb003c0),
(0x1c595ae68d,0x1da01300),
(0x2571afaad9,0x1df01300),
(0x1c7c8e6027,0x1e601730),
(0xd1846d,0x1fc01f70),
(0x1d648ee027,0x1fe01730),
(0x1c748e6027,0x20901730)]
private def learned1 : Array (Nat × Nat) := #[
(0x1a59a6e4d5,0x21001f70),
(0x1a61e324f3,0x22201f70),
(0x11a28b0,0x22601300),
(0x3c72af6f59,0x22902000),
(0x1234692,0x22a01f70),
(0x4565a2ead3,0x22b01300),
(0xd20471,0x22e01f70),
(0x55eceb2077,0x24602000),
(0x3d719ecd7b,0x24b02000),
(0x578338357b,0x24c02000),
(0x1d7b37e77b,0x24f02000),
(0xc60db246f,0x25001730),
(0xd1c68d,0x25101300),
(0x4dede728f5,0x25202000),
(0x226cf14,0x253003c0),
(0x55f4eb2477,0x25801730),
(0x22b0f16,0x25f003c0),
(0x45ec632033,0x26502000),
(0x3c7aafed59,0x269003c0),
(0x1e28d15,0x272003c0),
(0x33f55a268d,0x27301300),
(0x2459a6ead5,0x28301300),
(0x2b4491a24b,0x28a01300),
(0x1a495e64b1,0x29001f70),
(0x4d75a6ead5,0x29801300),
(0x2338f1a,0x2b6003c0),
(0x2561a72ad5,0x2bb01300),
(0x2b3957d,0x2c502000),
(0x45f5a32ad3,0x2c901300),
(0x1a61a324d3,0x2d101f70),
(0x278338297b,0x2e002000),
(0x2b44d1a26b,0x2e101300)]
private def learned2 : Array (Nat × Nat) := #[
(0x3c82fc2d7f,0x2e4003c0),
(0x3c6a6f6d39,0x2e5003c0),
(0x1a72afa559,0x2e701f70),
(0x66feaf6159,0x2ed02000),
(0x45726f7139,0x2f202000),
(0xd28495,0x2f901f70),
(0x55ed2b2697,0x2fe02000),
(0x66feaf6359,0x30002000),
(0x33dd5a268d,0x30a01300),
(0x55edeb28f7,0x30d02000),
(0x1e30cf9,0x312003c0),
(0x66fe2f6119,0x31302000),
(0x233917d,0x31502000),
(0x25f1a7aad5,0x31901300),
(0x6f8737f17b,0x32502000),
(0x5675ab6ad7,0x33801300),
(0x25e9a36ad3,0x33e01300),
(0x1a515aa4af,0x34001f70),
(0x2461a72ad5,0x34101300),
(0x1a595ae4af,0x34301f70),
(0x4dee272915,0x34a02000),
(0x1d848ee027,0x35201730),
(0x3c726fad39,0x353003c0),
(0x1af6ad9,0x35f020001300),
(0x1bcc8e2027,0x36301730),
(0x1e282d0,0x365003c0),
(0x1a5966e4b5,0x36801f70),
(0x2278f14,0x369003c0),
(0xc58e6e475,0x36c01730),
(0x1df48f2027,0x37001730),
(0x1dfc8f2027,0x37301730),
(0x8d0,0x5b803780)]
private def learned3 : Array (Nat × Nat) := #[
(0x8b0,0x5d506120),
(0x8b2,0x34037806130),
(0x25f1abaad7,0x37b01300),
(0x12f897b,0x38002000),
(0x237cf1c,0x383003c0),
(0x1c848e6027,0x38601730),
(0x6f8737e77b,0x38d02000),
(0x1e1e32091,0x39003780),
(0x3c64de6471,0x39101730),
(0x2471af68d9,0x39202000),
(0x1c7b37e77b,0x39302000),
(0x1d748ee027,0x39501730),
(0x3c82b02d59,0x397003c0),
(0x8d2,0x39a003c03780),
(0x25f1a3aad3,0x3a001300),
(0x55f5ab2ad7,0x3a101300),
(0x22f6f19,0x3a2020003780),
(0x25722f6919,0x3a402000),
(0x2471ef68f9,0x3a502000),
(0x56fdebaaf7,0x3a906130),
(0x1d71e3a691,0x3aa03780),
(0x2270f14,0x3ab003c0),
(0x2f4157a,0x3b6033f0),
(0x8ee276,0x3bc01730),
(0x3c655e668d,0x3be06130),
(0x3c6492224b,0x3c403780),
(0x1f048fa027,0x3c801730),
(0x3c837c2dbf,0x3ca003c0),
(0x1a595ee4b1,0x3cd01f70),
(0x25e9a76ad5,0x3cf01300),
(0x1e32918,0x3d203780),
(0x3c726f6f39,0x3d402000)]
private def learned4 : Array (Nat × Nat) := #[
(0x1a2ccf7,0x3d9003c0),
(0x15ae8b6,0x3da01300),
(0x45f5e32691,0x3de03780),
(0x3c755e668d,0x3ec06130),
(0x66fc6f6039,0x3f002000),
(0x116c68c,0x3f201f70),
(0x4608f2027,0x3f301730),
(0x1672b36,0x3f4033f0),
(0x1e286d0,0x3f5003c0),
(0x55ee2b2317,0x3f602000),
(0x4565e2e691,0x40203780),
(0x2471afaad9,0x40401300),
(0x55eceb2277,0x40502000),
(0x4e76276b15,0x40a06140),
(0x6f84f7e47d,0x40b01730),
(0x1228692,0x41001f70),
(0x1a415a24af,0x41401f70),
(0x1de9e36691,0x41503780),
(0x3c74d2206b,0x41803780),
(0x2af4536,0x41b033f0),
(0x1e38cfd,0x41d003c0),
(0x22f6b19,0x41f020006140),
(0x1e3a91c,0x42003780),
(0x2f3d57a,0x421033f0),
(0x50027,0x42201730),
(0x11d9e2e491,0x42a03780),
(0x233cf1a,0x434003c0),
(0x66fd6f68b9,0x43b02000),
(0x3ce11e8ad9,0x43d01300),
(0x920471,0x43e01f70),
(0x1a599ee4d1,0x44101f70),
(0x22f8f18,0x44a003c0)]
private def learned5 : Array (Nat × Nat) := #[
(0x25e9ab6ad7,0x44b01300),
(0x1e38d7b,0x44d003c02000),
(0x4575a2ead3,0x44f01300),
(0x1a59a2e4d3,0x45201f70),
(0x3c7b37ed9d,0x453003c0),
(0x93804c08d,0x45401300),
(0x25ecd3206b,0x45502000),
(0x6f8737e37b,0x45702000),
(0x123c496027,0x45e06200),
(0x4675e36af3,0x45f06130),
(0x11ec690,0x46101f70),
(0x56037c33bf,0x463033f0),
(0xc58dee471,0x46501730),
(0x1e284d0,0x46b003c0),
(0x55ee2b2117,0x46d02000),
(0x126cad9,0x46e033f01300),
(0x117068c,0x47101f70),
(0x2459e6eaf5,0x47206130),
(0x56fe2baf17,0x47303780),
(0x46fce3a473,0x47401730),
(0x3c72afad59,0x47c003c0),
(0x11b468e,0x47f01f70),
(0x1d9e2e091,0x48103780),
(0x12b4696,0x48201f70),
(0x1d615b268d,0x48701300),
(0x1e2e8f6,0x48d03780),
(0xa6c254,0x48f033f0),
(0xde4691,0x49003780),
(0x24726f6939,0x49702000),
(0x457de2eaf3,0x49c06130),
(0x1e2ccf7,0x49f003c0),
(0x5e88f6027,0x4a101730)]
private def learned6 : Array (Nat × Nat) := #[
(0x1a59e2e4f3,0x4a401f70),
(0x2af535b,0x4a7033f0),
(0x4de9270adb,0x4aa01300),
(0x66feaf6759,0x4b102000),
(0x25ecd3226b,0x4b502000),
(0x5608f2027,0x4b601730),
(0x2274f14,0x4ba003c0),
(0x1f848fe027,0x4bb01730),
(0x3c7ab3ed5b,0x4bd003c0),
(0x457ce2e473,0x4bf01730),
(0x25ea2b6f17,0x4c303780),
(0x5efcefa479,0x4c501730),
(0x66fe2f6319,0x4c902000),
(0x15ae8d6,0x4d101300),
(0x1a444d6029,0x4d703780),
(0x3c5cde6471,0x4da01730),
(0x3cdcdea471,0x4dd01730),
(0x247b37e97b,0x4de02000),
(0x55ed2b2297,0x4df02000),
(0x2571ef68f9,0x4e002000),
(0x2af935d,0x4e6033f0),
(0x1c72af6759,0x4ea02000),
(0x91c46f,0x4ec01f70),
(0x6f8737e97b,0x4ee02000),
(0xd2068d,0x4f006130),
(0x22b8f16,0x4f6003c0),
(0x1244496027,0x4f803780),
(0x3df59f2ad1,0x4fa01300),
(0x4575e2e691,0x50103780),
(0x22bcf16,0x506003c0),
(0x3d711ec97b,0x50702000),
(0xd2048d,0x50f01f706130)]
private def learned7 : Array (Nat × Nat) := #[
(0x45ed232293,0x51402000),
(0xd1848d,0x51901f70),
(0xc8d2206b,0x51c03780),
(0x1274694,0x51e01f70),
(0x4784e3e473,0x52101730),
(0x55edeb26f7,0x52602000),
(0x3ded1f2691,0x53002000),
(0x25f1ebaaf7,0x53406130),
(0x22f4f18,0x537003c0),
(0x2f7d57c,0x539033f0),
(0x1e28cf5,0x53d003c0),
(0x166c4b4,0x53e033f0),
(0x5675eb6af7,0x54306130),
(0x4df5a72ad5,0x54401300),
(0xd2c477,0x54501f70),
(0x2af8b36,0x547033f0),
(0x4deda728d5,0x54e02000),
(0x3c7cd2226b,0x54f03780),
(0xd5c68d,0x55401300),
(0x1278694,0x55601f70),
(0x2af4936,0x561033f0),
(0x4575e2eaf3,0x56206130),
(0x2af4d36,0x563033f0),
(0xd0,0x5b905650),
(0xad0,0x5bb05650),
(0x1136,0x5e105650),
(0xd15,0x5e605650),
(0x2d0,0x60c05650),
(0x113c,0x60e05650),
(0x1138,0x62805650),
(0x6d0,0x63b05650),
(0x4d0,0x66005650)]
private def learned8 : Array (Nat × Nat) := #[
(0x113a,0x67905650),
(0xcf5,0x69d05650),
(0x924473,0x56701f70),
(0x3c7a77ed3d,0x56c003c0),
(0x3c84d2206b,0x57103780),
(0x12d8498cf7,0x57706ae0),
(0x1a7273a715,0x57c06b30),
(0x1c648e6027,0x57e01730),
(0x1270694,0x57f01f70),
(0x1a6cd17,0x58506ac0),
(0x1ac04d824f,0x58606b20),
(0x8e048d,0x58906ab01300),
(0x4e7522a093,0x58a06b30),
(0x3c6a6b6d37,0x595003c0),
(0xf36,0x596033f06b40),
(0x56712b4add,0x59701300),
(0xd2068f,0x59806b10),
(0x4e75a76ad5,0x59901300),
(0x25e9e76af5,0x59d06130),
(0x66fd2f6099,0x59f02000),
(0x2571b3aadb,0x5a101300),
(0x457b37f39d,0x5a206b30),
(0xc095e04d,0x5a306ab0),
(0x26f4f38,0x5a706b40),
(0x2af957b,0x5ad02000),
(0x3d611ecad9,0x5b001300),
(0x1d71ef66f9,0x5b202000),
(0xdf04deeb031be,0x50068f05e005e3023e1003255535f721f706b406b00),
(0x56c3c74d271bf,0x175023b2354064300eb024212b30649056506ab061303780),
(0xdf0678337d79e,0x5e80285103305b615f4068f11ce205015e00292023e16ce155536cf06420654160a060705f724c70286025d0578037801f7033f06b406b00),
(0xbd04dee37e691,0x64f0091209a00070632065405e312b3268f162905f726c10200037806b00),
(0x78eab50d3b1bf,0x3ff023b02d4059b014a022702201354064305d9058e124212b30649056506ab061303780)]
private def learned9 : Array (Nat × Nat) := #[
(0x6f80d3ad1d78b9a412ba9bf0268934d5e4b1,0x5403fe124d0484127a32d413ff023b0131022015d9040f164306ad06ab05650),
(0x37c179f9bebdede72ad434eb475e2e690,0x254030624d4204603fe048416a821ab035416d3024514ad114a0227038515d004e2006c0643068b0077205020d716b2056506ab01f706130),
(0x37c179f9bede81ef737a,0x26025414b214d42238014a05fb016413182259064c054020991484109200cf0627268f269916d4066c05e3028013e006d2007916a00609201a06ca0287062906b206ab0173037801f70),
(0xabdc575e704b0,0x5e301ae16a8166423541016120006c105650),
(0xdf05e7ef7d7a0,0x5e300071243249312b111ed114723023593023b26d6066600c410eb02aa055f13e914e2062525e0164300772050264206d10607032c05f726d5010816290149068e12f3020006c10565017306ab01f706b00),
(0x6f82f42690013a4762b2f38,0x49301ed16660302355f13df0642000705a00607003f255506ca123e26c1020006b0033f06b40),
(0x6f82f3f7be34809322b357b,0x51703dc154113ce367a13023666047502aa055f106611ae0007028005fc15a002d7065d14ed10d716d8063e217524830593064306d7014901f70200061306ab0),
(0x6f82f3f57dbdf1a40498f16,0x5ea038f01b405e826a906d904ed10d716d805e3114906d7014a2593063e217526430483061306ab0),
(0x37c17a1569bc5e2b115d,0x2d70106266526551),
(0x1be06ceac52f3f57fabedef8d2024c,0x67a00a002a10357106e069b12ad249112b11147252e230230c4109914ed13fe02d814f210d7111416ca008213d705f7148416db017f26da05ce22111593055d217521490203048306d7040f164305650173061301f706b0037806ad06ab0),
(0x6f82aff7a134609340524b08bda5749e6f17,0x1bb01b612cb132024d422bf16ca05f913fe04f2135715f7148410f8267323ea217f2242206e0354161306b0037805650),
(0xd9d47b92c04e5159adf936c4a357b,0x26a062610763299100705fc12000),
(0x157d25813559ed57a,0xa100ce15a816a906130),
(0x37c19beabfd5f62fad7dbd09a4049a26a,0x2d706de31bb151024d422aa0066149321ae000706df067105e316dd01b1115716b5058710ff063e25ce25721186123715b506540242206e069b10e32354123b330623dd03b802ac065d168b0643045a069201f706c102000613056506b206ab0),
(0x1be08bede85e3aaf3,0x6e069b124230e326130),
(0x6f822fb7a147a9bcd5a759f8bf89ae2b604d357bcec9631be,0x17203ff306622d4052714cb0207069b02f0006e23e001f70),
(0x37c157d9bec5f6f428f52571bcc8d959f8bf89ade2d5be,0x4fb0279000d1079259b06d216e2035406e1034b24ad122702ca25b425eb05a816a90646003f12d721a7040f15b6167101f7056506b4033f06ad0),
(0x4e76afb37d2571bcd1aa26b8acb3da37ed3b,0xd04fb15a8164601ae22790066207926a320eb16d211e4259b064906c405b5220001f70),
(0x35f4d2091c,0x237063e061c164301f31077261201f706ab0),
(0xdf04e76afb37d8bede851ea4ae37991b11ab59f8bf89ad23af16,0x5d3000406a9060721ae26421066204610eb148c16a012ca16e401d716e3068c167105e316b0020001f70),
(0x2571bcc4d64b18dfa7844e0ad8,0x12e00c902d40654137902372),
(0x1b3ab142574570d2c04c,0x11403d700df122c21f70),
(0x2afad7dbd092b8de626b37ba6fd2b2af257b013637e270,0xc900b0112e26e7040102b2200d23ff22d4035405650),
(0x2afa6f378ba5655ec271,0x2b20685205e23b701011),
(0x6f833c19bebf055f6f7c690,0x69b018c206e23ff26e912d406ea06e8062f135401ab203e208210461245106c00d716ca05f7148416db0101117f26e606e506e006dc017115ef120e10f5240f15d0022010cb26c30643068b05d9005022ac0578064003b802fa11490203048306d706d0056501f7061306b0037806ad06c106ab033f06b30),
(0x1be05cede844d6f1e8aca45895ead5,0x3603f93140263c02d706a915e8160420a225f216c101f706ab0),
(0xdf02e75afb7a1348c6fda7026b,0x3f906bb063c0036066f003f25b4153a21af16ec0237063e025a068c15e310a220eb20bf36a425f2129e165402b3233f01f7037806ab0),
(0x173a6f38f08c5a77e69549b8930918471,0x1dd00fa24cf22c224fc1697160b035e1),
(0x5ce9bcda7026a257c784e2c31647a34de77ef3869e1a5526e8bb,0x25b05680009152c25041697015100d216ee0694027c026d25df000e151f1058016e11b5037801f70),
(0x31679c22e891e470,0x32300e210af00d216be061206c10),
(0x133a6f369d2de8e2c31669bbce1a788ba,0x512020b2520265825e9052f030402f83683160b06f0024a051f25df10a216ab06c101f70),
(0x1be0cdf5e84de6f1c69c09a895e91c5bd4784e2c31678f23d26b8ad4,0x6ef003606f106bb06b6066f063200a3053a21af10ec04ca05b503b8033f0)]
private def learned10 : Array (Nat × Nat) := #[
(0xdf066faf4269178e34e04d44af78b24716f557b,0x387015116ee0036016e11ac169400a22697105c15bf020a101e05e8160426f2014025b700a40091231d010a263c0007044702d700ec066e15e3128515b61578029e11f706c106ac037802000),
(0x34e122d57a,0x5e8053a06a9003f133f0),
(0x37c19bebd09a4637ed3813512bde2cd37,0x2c2027e12bd1356256800d2126d252c235e051f16660058055f16f106f323d0164f06b6063200a3053a25e800ec04ca066e165405b502b323b80661063c010a24470091200706f4028515b61578029e15e316b206c1020003780),
(0x1be0cdf5e84d231bf69c09a895ef16,0x387015116ee0036016e169400a2269711ac15bf020a101e0604205c11af06f5014025b700a40091231d010a263c0007044702d706f4028515e315b610ec0578029e166e11f7033f06c106ac037802000),
(0xdf066fa6fb7a1348c6fc4d44af,0x990355064c238712300078153a06ca05f714841682068f26f6066e160902b3217306b003780),
(0x1be0abfcdf5afb7a1348c5ecd1895d57980a4ebef17,0xff018616dd14ed056a252e119810781320201810fb100406ca05f9148b15f710f822df00c8368f217f2654060902b3206e03780613017306b00),
(0x37c19e0cdf5f82afb7be,0x6de01bb151024d424ed03ce23dc054024d826cc1493231d032b05d6000702d705e816f40664028515e315b616f8066601b112aa032f055f123800b0063e25ce208802ca123716f706ed060905b5065402b3206e069b1635129e16eb06d704830203014903b800ec02ac057806d002fa16c106ac033f0200013003780),
(0x1be0cdf5efc4d537d348d5ed1e97a1,0x5ab064f210a2237144706f705e310c821d5065402b32262107e137806b00),
(0xdf066faafb7bf13534e26fa691,0x6d1028716fa009126f4010d028515e315b610c8229e157801d50262107e16c1037806b00),
(0x6f8337d7c0bdfd6fc4d4d38,0x1ed04932302366602aa055f105f010d0593055d25e3123b2642066506d6060705f7203f26ca14d51643005026fb0262107e159c12ac016716c1013006b0033f06ab01f70),
(0x139d1351a4237ead4,0x3540242123b35b5214a02ca26430565061306ab0),
(0x273b57dbdfb4e449cad5,0x5d30375057215ed26c410e6033f0),
(0xdf04e76afb7bfadf89a9a72690,0x5403fe124d04d4011101d703e00254034b26fd14ad114a038512ca26fe040f15d003062643068b005026b406ad06b206ab01f70),
(0xbe05efcd231be,0xac01420375128122df02b415e30652022f12620167113006ab0378033f0),
(0x26a69cb4e895ef17abd9bdc91824d,0x382024a163f130502cc12a2113c045a026d1612037806ab0),
(0xb9d13534e4d22d3a7df81aabc224c12789dceb0490,0x4a026b22c220fb2590227c0382124a130506120),
(0xbe05efeb7e691257bc5ebc2491,0x1f205c502c0316c1019303b2099201824fc064c22a2069b1337159405b312b32700027816be0682066e1200037801730),
(0xb9d13534e4d22d3a7dfd5ec0d55e1126124049e277,0x702063f1),
(0xb9d13534e4d22f1c69d3efde2f57baf0893092024f,0x5da066923820109059012c2042c22cb2704054c10cf024a130506b2061203780),
(0x2e76f817bfadf89a9a7269169d3efef43158,0x572031827050703070106be048b168200c8310110f825e3066e169b12ca060500f0129e1281114215fd0337159405b312b3270003780),
(0x5ced5f6f7e69108b09309204d41279a3a77ef1e,0x59002c202c3135622ec16b604131),
(0x6f8173b57dbdfb4e4d22d3a9be23e2f4315967b093096a490,0x3e1015915a8126e0447210a3707014b151f147e1572024a12a43318230500e60446010d033f037806120),
(0xabedefda7271618b124449e8d5,0x28f0413117c3199325b000e151f10e6037801f7033f0),
(0x5f02f7f1bf6ac12bc22c71618b33d8922f1e,0x5c304f104fc06880694066615cd051a017c12a606cc15a821f2041315c50167133f0),
(0x6f8173b7c0bdfb4e4d22d3abd0c5659ec24c,0x41a011a15a8126e0447214e110a370a07080225166e1667060912ca04af160500f0129e1281114215fd0337159405b312b327000446010d04070167133f017303780),
(0x37c19beabfdf02f7e26a,0x5c5010a21f2144702a6115c219d370b06710407017f1706040e202922ca060500f014b0159405b50667064705b312b3270005f411ce229e16ff06fc025d03b800ec016711211378033f0),
(0xbe05efc4d6691,0x56f06cc140701f205e3141315c500bf36a421671378033f0),
(0x4e76afb7bf359bd61a72ad5,0x6bd03c511ab1354126105e3062f04581360037506fe15e825ed247a00e60565033f0),
(0x9ced5f6f7f5bf135a3d495cad4,0x66045800eb15e311d7166502d91054304611110649034b25b524ad12ca25d005f2140f11f706b406ad06ab0),
(0x4e75b3b1bf08b0c58d26af4abd92b8d2026b,0x2d4014110e2103e116111c4022c01a41043205f20eb205025d906c101f7020001300),
(0x4e75b3aaf42571a404d491c,0x23b01c4055d0043205f2050213001f70),
(0x2bd095c69013501a89e8f3a,0x5930302223b234401c40)]
private def learned11 : Array (Nat × Nat) := #[
(0x3676b7e7167ac12b8d2026a3f081a88e44b1,0x5170541167a1302356b1593055d23ce323b2),
(0x9ceb676b7f1598df8458e2c3168e09a4d5e8f58abd92b8d18690,0x6de01bb151024d424ed0713049321b1166603df0475055f1711030622380710065d16c106b20),
(0x6ced6fe2b2af4abd9a311ee06a13913d049c4b0,0x6de01bb151024d424ed0),
(0x3676b7f1598df9c595e957b2571a309aa8f70353d7005271d,0x51004d42442155d056b23ce371504d8249321b11666031d06c106ac0),
(0x6f8337d5bf8acc6fc22d1e138b0c5922d1c17ac55eda704ae,0x151050424a614d8051014d42442155d005f255f271601802238054022c3156f146411ac16cc105c1237116e15b706540091210a22b32714032b00a225e815bf01e413b800ec02ac031d00661664013006c10378033f01f706ac0),
(0x6f8337d7a1adfc565e2d1bf08b4784e2c31648b4705eb0d38,0x6bb066f03f9253a203600a226ec014020eb25f2110a26f62643271700ec006615a8267101f706c106ab03780),
(0x18b3d61a7269169d12311ae26b,0x117024a04fc128f264b056f36810),
(0x173b5bf8f09c5862cf5869c9a45a74fbf25782bcd18026,0x504008c0076004a131b02c2217c2540226d228f051f124a1117252d14fc10e602380719047900a225b7010a269406ab037801f7033f0),
(0x237e716abdb4e48ec4d5,0x6880666152b152c00e6033f0),
(0x6f8173b7bfadfd5f637e1168f09c5862cf58abdb4e4d22d3a257ace815e68c,0x7070709251f105806b6014b147e12f535da123c127e0572071b0225105115c311b2160b171a00a220e6066e110a260914b0164702b326b206ab01f70378033f0),
(0x6f8173a716379bc7a6f8b3a346a35091e027,0x14b047e16b6163a105810e930af20d516be065b160b1),
(0xdf02e7462cf5878f4df1ab88d42479ad404c8bb,0x1db065f147e06be114b04fc26b61117105814790),
(0xe2c3167ac2ce8d1ab39,0x6be00d5065f00e921db063a021b106116a516ab01730),
(0x8b0c59eb0d3769d123d174470,0x180052503230174109d00af021d105116be000b061206b20),
(0x6f8337d7bfadfd5f637e1168f09c5862cf58abdb4e55a8691,0x512020b2520265825e9052f03040408365f172006b6014b147e171f071e071d03d0121b124a02a61061151f25cd16a515df171c049204af12ca05b7060915b5065405ca010a22b321ce266e125d03b800ec04ca00e606ab01730378033f0),
(0x6f8337d7a1bdfd6feafb15978b4786382f58,0x71006ff264307210605071805a823b802ac022f0446010d04070671066400f01066145805ae16ab01f706c10),
(0x337d7a1bdfd6feafb15978b6f823c31c1,0x65d010a03e10413072203780),
(0x6f8337d57fbe0defeafb159,0x72300fd152305ae117f11041121137802000),
(0xdf04e76f7f5bfabebd60d20d39,0x70f070e06ff2050264304eb15d0068b064006b306ab01f70),
(0x9ce9c5c9aa26b4df825849e029,0x6b904d813ff23452),
(0x139d78b9c5cd664d5135a6fcd2c04d14b02584e024f,0x6bd03c511ab105a135412d4372605650),
(0x46fcde626b026a7844e0f1d,0x2d4012e035400c90242156506130),
(0x367495c6920483c7004e4b1,0x55d0491233225ea1),
(0x139d6cede7ef437bfadfd5f5e2f1bf8bdd5ec95c6f335993544d6692,0x4db05ac11ab105a135417290510028d2728072703b712b1040100a9036006e80673003e236d004616bf03d10624264211b82640066512781565020001f7037806b30),
(0xd9d58a56feb82f178df9a404d44b1,0x49102a1252e22b11099167a130234f210a003fe011413d706c722111593055d223b266516430565017301f706ab0),
(0x37c19beabfdf06b7f57d78bc5ecd2002912712c1e38697,0x510028d24d426dd13fe011101c424ed0320228913b802ac010416ca05f716651050268b061301f706b002000),
(0xdf066faaff7c1adfd5f5e2f1bf8bdd5ecd2026a,0x4db051005ac128d22b100a901ab1673003e272c0242205a1354172b0306223802ac00ed14eb15d0068b064003b80565020001f7061306b206b30),
(0x1be0cdf5e7eaff7c1bdfd5f62fa690,0x1370219041e02d4113101c40161122c03202043205f228910eb22e814a5072a072d0004072504eb15d002201643068b05d9005022ac064003b8010411ff13e1166c06ca05f7166515e30121126210f8269b1337172406130130056506ab01f7037806b0020006b30),
(0x173af1c48a34e9e2e48c13b12bc498026,0x52d049202cb12d0342c02ee22c224fc11ff16ab03780),
(0x69d4de92b0076248009c9aaad4,0x17902dc026c002b053a16ab0),
(0x245c4ec0762480ac55b4493,0x17e002422dc215312ee16ab0),
(0x173af1c48a34e9e2f37a4ac12304ec07624809c09244af,0x57201092730172f02d0313c166906b206ab0)]
private def learned12 : Array (Nat × Nat) := #[
(0x6ce92c573b57d78e2451a74f1737bcde92b048cbdfd5ed230759,0x46c02fc200405101470025c16051442122c055d02ca173207310491238c023c019812cc052e264c05da04d305e201ff156503780),
(0x1e2e693013bce5a74af4cdf9a42af717b,0x3b001c8171205dc1583233b0160304901ef003b243514a5164b11ff105026430378020006ab01f701730),
(0x1e2e6930138931e72d3869d1d6337e690,0xbc013810b416c8036f25dd049620d920b7312402b1130231341631069b0734067811ac15f60150300111e8155d24d52643005024351320257922e811ff113f16b4017305650200013006ab01f7061303780),
(0x6930138931e72d3869d3c5ceb19bf,0x69b01ef10dd30c83735037802000),
(0x245d228ad57ac1d648ec2762480ac55b44af,0x5da073145a822d0016436ab0),
(0xf1748a009da30ad5cdf1a46afaf19,0x5da02b2266922c83332055d07370491238c035402b3212522ac064c03e01375157534d305e2045c146a20dd063522e8164201ff1550266c0565037806130),
(0x1e2e02703555edeb824d,0x5da0669266b23320237135405db029525fb24d411b22565061306ab0),
(0x3489d655b79beabeabca2fb7bf,0x49102b322ac0262157533780),
(0x1e2e6911261d6495d57b,0x6f902f711b731dc12791179304f32a000781342173a065217380194119e13d5136e121f352e2291130324ed166905ed15cb132025da05f916cb1676229e12df06ca05f7168f240f114a255d264c05d1159306b3061306ad06b003780),
(0xd2317ccdf4e7af80d3a,0x64d01ce249d212c13d5220c037806b30),
(0x11ee69134b89315aa027abd25662f97be,0x147058d011b035d0630273c06b825a8028935502460369c013f264a147d117306b302000),
(0xad534cdefe7399be,0x61600aa163023b8236e0),
(0x348c60337fbe1,0x5ec0644115816190),
(0xf173488930eb24ae,0x13505ec016814f324e8250d33d611ac173f00b211c826301603109e173e03fc3375273d01d0314c3635247d169b000100f81629173b0593055d214a240f166c063d22df037806af020006b3013006ad0),
(0x23dcd2226a3ac92beaf557f,0x3e30238062a05fb016405a803ba26ab0),
(0x931eb8b3d13c3d6415e026,0x2e205b1052d150526ab0),
(0x11ee69113545622b915e1261d6495f9bf,0x456011814803109274202dc045003e402a815a815a92164361a0221129401b900b510440644214b05ec03d63241274105402484173f009e114c32b0069b010601ef167616ad06b206ab03780200017306af0),
(0x12f80780483474496027,0x3cb01181480310926ad06b20),
(0x8f7348c560498759257bd6af7ed1778cef85676f59,0x2e2004d052d1505274402dc03bb145003e405a922211294061a067e043003c60282061700c1213330aa12b006ab06ad03780),
(0x23dcd2226a8ac0930eb24afcdf3d6af7f57a,0x61700c1228232ba367e1238062a029415fb016405a80745001b03b823fc3423069b0741010600f8137806ab06b30),
(0x958df034ea2f91be,0x5ed01d82029045c011233e006ad06b30),
(0xf1734892bd2b027603b12415e4d9d5ceb4e9228f1c,0x7310732149121ff15f7168f26be0682066e12cc0464166c038c056506b003780),
(0xf173488930eb37bf,0x747026202b33748019e13c9254020ec03b802ac052e2164364c057d157535e205da063f05f916cb1746029e12df0486126f24781743074000c8363d20bf003215f7168f266c037806b306ab033f06b006b20),
(0x66faf7dbe0,0x6f902f71424169c0),
(0x122f37a1261d6495f7be7ac12405629147ae34e9230ada,0x3c702640225125934af153a17310737863f05da05a8216435e2069c06ab0),
(0x1a45e724afbdf12412b0ad5,0x780342123015ed1),
(0x3c5cd2224c3ace781228d3a,0x128069b174b163515402460019410c713d511ff129e138c052e2486174c05f915a821643550266c02df064c05e2069c0749074006ca05f7168f220006b306b0037806ab056506b20),
(0x12b0076057892da32250,0x19c01793118152d054c06ad06ab06b20),
(0x1e2e6911261d673c139d,0x19c0118117931092505055824ef274e046a0699263522b41041169b00e7017702dc00ba2194345003e4017d25a923c912d9074d019e129e164c05f912df038b123512cc063f0464166905da074a074300c8363d20bf0215028615f7168f25a8216435e207400550269c0749066c06ad06b2037806ab06b306b00),
(0x6911265ef892095803b3df44e0090df09efd67717c,0x19c0118117931092505055824ef2041174e017702dc045003e4069925cb02b4146a065206ad06b206ab03780),
(0x122e4afbdf09d80ec9184ae009c9b224b,0xb304e53293317932ee2),
(0x245c9202b103b2b5123024a,0x24050e015312dc230c16ab0)]
private def learned13 : Array (Nat × Nat) := #[
(0xf173488930eb39e0,0x18607511109250503c722ee27520264025935db01b7154020ba1128169b16351750001b074f0215028611ff129e138c052e2486138b123512cc063f0464166905da074a074300c8363d20bf053a174c05f915a821643550266c02df064c05e2069c0749074006ca05f7168f26b2020006b0037806ab05650),
(0x78b9a44498759,0x5db00c3154d229333b912ee264d175201ce212815ff169b165212b4269913af121f2753074c05da063f05f9138c023515a8252e2164364c05e20550269c07490486174001ff166c029e12df06ca05f7168f23780200056506ab06b206b00),
(0x11ee6918ae3c637c2f5d,0x28603b930ba354d317d246415f7169b164d11ce25ff1652137806b00),
(0x122e69134bcde8498758bdf6f85eb849003b02404ec4af,0x18607511109250502f5226401b7125935db0031253a1164374c05792128169b10dd329e12a0004b26ca062a16b206ab020003780),
(0x8ae1a5c49895847a45eef7dbe112581d81204ae,0x1b701dc10ba1279134213032179304f35ed1593014a25f716b00),
(0x3489a5ce2e24c8bddefb7c2f7d248092c0ec09025789dda735bf,0x4e500b3118612c031793109203b250502a42264060916540468216c162713c311b716b2017302000),
(0x1e2e6911265ef8920076,0x2bf03b912380627228625fb061700ba303102751758053a1756174c0757066900bf0435129e11ff164d11ce25ff1652138b10ac357922df0755074a01ef369b10c830dd366c02a0004b275406ca05f7168f26ab06b00378020001300),
(0x34889aa2b824c8bdc67deb95be,0x164062a114a12bf160503b9123806272303028625fb061700ba3031027515f71128129e16ab0200037806b00),
(0x6910354de84987584ac5efb7c2f5c2481d708ec4af,0xd004b7121c027e05901505018602a421ba226400b31259353a14f13164374c066e16ca0468238b10ac3617117816540627130506b206ab061201300),
(0x122e06a9bd09312b17be1259d712384ae,0x27901cc35482580134211ee267515ed1593055d214a2),
(0xf173488932f7c490,0x18605903511221c10b311e912c0360821ee203b250502a422640609153a175b174c075c0178141c165406171468216c1627102a175902a0030500cf0435129e11ff104b26ca05f7138b10ac357922df075a0755074a01ef30c8366c064d11ce25ff1652169b10dd3754068f20bf017302000612037806ab013006b00),
(0x1aa6f424cbdf009d16a47278e1c60e384af,0x154021c2225259013ef218602640157260910b3153a12c0301e3654032706b00),
(0x78b9a444997be,0x27901cc308b25801342167515ed155d214a275e01e91617116c16271608203b209924a924fc064c22a2075d075a0755074a066c00bf00cf0435129e11ff15f7168f26be0682066e157922df01ef369b10c8364d11ce25ff165210dd375402000173037806b00),
(0x3c5cd2e4b1adfbc71b3aadb,0x99052e04f2149106c721730),
(0x78b9a44498476,0x5720705052b253a1230364c004b20f820ec05b503b804b01647048b1104170c242310bf055d176002ac0321326631ef369b10c832b32262157d175f020f265210dd363d24ed13202579275406ca05f7168f22df037806b0061302000),
(0xf173488931a72490,0x214003b257212c20705004a2435129e11ff10f820ec05b503b8016c1099257d126b20182761048b1104170c2423120f263d20bf01ef369b10c834b0164702b322621321375f065210dd375402663173037802000),
(0x78b9a44498d39,0x25b0572040622142263003b20af24fc02a207620435129e11ff16be0682066e10ec05b503b802b32262116c1099257d15c5001930182761048b1104170c2423120f263d23213652126630bf01ef369b10dd375400c8375f0173037802000),
(0x3c5cd2224c,0x4fc003b02a2001e0230053a07630327016c10992761055d176002ac02b3257d13213262175f01ef320f24ed169b16521320204b20dd35792754063d20c8326632df0435129e11ff16be0682066e16ca05f7168f2173037806b0020006130),
(0x115e69c135404d9be45d9d784e08f42572571af9be0,0x49804a611ac151011e8144211d5216e16c7048310ec02ac06b00),
(0x3c5cd22ad569c00984ee718,0x20502060355140923421321276505ce12371654062714f2213c204b24b221d910fb263f123800a2248b10ba10f821ef35bf069b16521327012a266e10bf063d20c8326632df06ca076405c403032004028725f7168f26ab01f7020006b003780),
(0xf17348ab55a704af,0x241073e02a822b003fc35c1169b04d32741010600f81342263f22382078304b02cc11d90230113c00bf063d2464166c06ca02a2145a076406be0682066e120c029115f7168f237806b306ab06b00),
(0x1a444d515856aab4ceb26998c05efda78277,0x3d601ac13e3373f0238073e05c103fc310604d3263f26af06b30),
(0x348c560d2e4ae0131d649a7180bf0b4f04ed9bf,0x10442250d151023d6156011ac1106073f0676113006af0),
(0x3c5cd22ad569c0098eb317a,0x46c02fc25da0510147002b22442122c02c8376002b3235402ac0747012525753375157d155023fc119e136e17690198176801e81171246a207e21d0314c363522b000f4069b01ff166c029e10bf063d22df076401d81004029115f7168f240f176703780565061306b306b006ad0),
(0x1e2e69169c0098eb39beabda4622fb7bf,0x28d051022cb256421bb123a11b613541733e0ec02ac02b32321326212663464166c06be0682066e100406cb163f019e136e1291129e132025f912df06ca05f7168f2565037806b0061306b30),
(0x1e2e69156ab4e004c759,0x20602e63409207811b71342174a076b0198163f065210ba112810f8262301ef376a029e163d20c832df06ca076405c4030325f7168f2378020006b00),
(0x1a5d16ad38cdf56fd6737be,0x40901b71342174a0),
(0x3c5cd228b569c0098eb0276,0x28d02ac02b323213262176d02cb2206151021bb12e6356a256e2198162a126632df07640004004b26ca065211ef30c830ba169b10dd330325f7168f237806b002000),
(0xf17348ab55a70026,0x23705db066b15fb223824b2016c0766076e054020ba169b10dd376c066c00bf05c4030325f7168f276706ab0200037806b00),
(0x78b9a455aad38,0x7390540210621c325c124d4176f040f1767066c063d268f20cf076406ad03780),
(0x350935a2e027,0x5c1040f14d411b226ad06ab0),
(0xd2226a8ac2b54d327598c02b4c052277,0x630009e10b2073e076813fc369c10a8320006b30)]
private def learned14 : Array (Nat × Nat) := #[
(0xd2315834bab552b26998c045f95a77bf,0x13505ec016814f324e8250d33d611ac10b211c826301603173f009e173e03fc3375262915f9237806af020006b30),
(0x34ba566b7f7be,0x1b7049a174a069c013f22000),
(0x23dcd2226a8ac1a5d5aa95934cc6022fd7bf,0x20c02a816301241209e1741073e040f03fc3773137525f9257916b3020006ad0),
(0x3c5cd22ad5,0x23102542094202610411772011b040f12380630224e116415fb073c05a805e2028935502460374a069c013f2775077101d0314c36352106064a169b057915f92128211c15ed26052770066c029e10bf063d22df00cf076406b206ad06aa06ab06b3020003780),
(0x4d515834b81a849aad4569d5f5eb0959,0x2600a812541238038515c105a9177105e205a80106057915f926b20),
(0xf17348def9efaf5cabda46095c759,0x470047702fc169924dc05a414b9032625ce11b71237103125db0026319815da063f01ff12df074a013f22270254138517760739476400cf061306b2037802000),
(0xf17348def9efaf5c48c12b849e276,0x2fc0470002a04770468069924dc05a414b9032625ce11b71237103125db0026319811ff12df074a013f22270776061306b2037802000),
(0x1e2e691bdf3df5eb84ae1279d604eecf6,0x6cd05af11d9121624b90238046825ce166b03c311b71237103125db00bf02df02a2145a076406be0682066e174a013f220003780),
(0x3489242f7cf7d257093c4e075c,0x4b905af363e16cd0237141c12162654061714682627129e174a013f220003780),
(0x78b9a46f7cf7d8bdbd7233e4ae,0x28603b930ba32bf33c3277b01d9123805fb077a077907780254138510bf05f7168f22a2145a06be0682066e1776074a013f2128129e173940f8263d276400cf06ab0378020006b00),
(0x78b9a455a77be,0x61703812627121c03c3117810b3103125db066b15fb263f123822cc11d9018b126d113c077c00f8264d1755069b11ce263515ff146a138b15cb10ac37770550274a069c013f20bf063d268f22df00cf0464166c030502a2145a076406be0682066e177606ab03780130020006120),
(0x78b9a455a64af,0x3b801ef3321369b165213c930dd3701654024d3110621c3238825c125fb223822cc11d9013c00bf063d20c832663464166c06be0682066e1764053a177605f7168f277d0200037806ab06b00),
(0x45615a77bf25709ddeb868d,0x66b04d31237138825db05c125fb26ab0),
(0x47b9a444d51588ae45795a77bf25734ec4efbe0,0x5ec06441241204413e3337f10dd069b01ef13b815b5162714b22238077f05402484120003780),
(0x47b9a444d51588ae457a2c0ad3bdf92b9a76277,0xc102ba36171238028235c103c61106037f163f20dd06520321178003780),
(0x11ee6918ac45815a77bf13b1d6449fbe1,0x184062110c120aa1133356022b001e313880652057513211026337806b20),
(0x47b9a462b115c8af45815a77bf69d89d8eb224f,0x135006925ec06031241209e13ba356022b005a81106069b067611ef13b813c935402484178200263378020006b20),
(0x3c5cd22027,0x7390540210621c32771166c063d268f20cf076403780),
(0x1a462b115c8af45815a77bf69da3dc4ec24f,0x5b503b802b321ef33213262169b165210dd3783120003780),
(0x3c5cd22ad3,0x78502541781038512ca277e077d066c00bf063d268f20c832663776078403780),
(0xd2315e8b05efda76f18,0x5b503b802b321ef33213262169b1652137802000),
(0x6918ac09e6afd9bf,0x5ec06441241204412000),
(0x47b9a444d51588af458095e27167c33daf7ed3b,0x617028230c123c613b82788013335a81741006f363f2281236100dd02b41787066e12cc146413780),
(0x3c5cd22d3a,0x55005a813fc170134c1263d2464166c06be0682053a177605f7168f25fb223821d9013c040f07860764066e10bf06b306ab037806ad06b00),
(0x1e2e691,0x61703812627121c03c31178103125db00b31755066b10dd363f15a82550274a069c013f2789178a05fb2100323822cc11d9018b126d113c040f0786030502a2145a076406be06820464126630c8368f263d20bf066e166c0378020006ab013006ad06120),
(0x3c5c49d57b579b4dcd66696,0x5ac04db02b1025400a901ab167305d3003e205a1565020001f70),
(0x47c92c1efa95c,0x4770686132626130),
(0xf1712755ef7c224d579b4e52baf18,0x3b90123328620ba34d401b72254038515ed05f9178c064d1181165c164805ff169b1652164305d0068b078b05f716a820e6033f06b006ab0),
(0x346093aaf77be126abcda6ef19,0x4d40659025405f025d3046a03b215f900e331250118161306ad0),
(0x1e2e26aabddef9a7624d,0x78d038b178e15fd078f00e6029105f716a82354123b3077268b0306278b074a013f233f06b00565020006b201f70),
(0xf1713555eef7cd3b,0xe3069b046a164815f011812659178c1302035412b1062f067305f905ed247a00e6035a060a163025930175214a2790064305d0068b01181306278b05fc166c06130565033f06ad06b206ab0),
(0x23e6af77be56a92c22b8697,0x1b700ba178d069b1303238b112535ed10ac35f9174a013f235415f71613013006ab06b0056502000)]
private def learned15 : Array (Nat × Nat) := #[
(0x1e2f57bbdf2b549aa4b0,0xd70342124520e611ab15d3179206ca05f716a82354107725d0068b078b0613033f06b0056501f70),
(0x690abdb4e804e697bcfa576b7d15c,0x30202b101230124231f021f069b03d520ba2194361e14f2156506b30),
(0x55ec04f17dbcf91d9e324f3,0x2150147312412ad01730),
(0x917abdef85a74697bcfa5762ba06b,0x3d5047b331f364213e2212331eb12d816b30),
(0x1e2e26aabddef8d2f37a,0x8f03d51712031f3583250933fb10c4269b162d21473795124302b1130237960794061e11b724f212d8106c0320230326ca01ff1050274a013f203b2593023b2793057213062278122015d9034215ed12ca1791046a15cb15f9140f1643078b01730565061306ad06ab06b2020001f703780),
(0xf1713555eef7c697,0xd1049e353824b41217362d224302b111ed14c72302361e132c31eb01a524f210ca26420655151b13ea15e0160705f7279701ff1050222015d9040f10052006174a013f2593060a1175223b27930572130622ca17910643078b06b406b3056506b0037806ab06b2020006ad01f70),
(0x78b89aaaf77be,0x2fb027904e9107923e21495030326ca03020607234214e712b1064210e610a90673034905d3103e27980593023b2793057212ca1791074a013f26430278122015d90306278b01f706b00565033f020006b206ab0),
(0x1e2e26aabd809c4a2696,0x4db05ac11ab105a1354172b04eb10ed164003e0170c23b802ac024d1417303930a90656103e25d0068b01181306278b04231665157d179906cb156506b3020001f706ad06b20),
(0xd2026a4ae2bd37c19be,0x23b01c4055d011126c703b802ac0050264306ab01f70),
(0x1e2f57b9bd4df004e06b34bef8337e24c,0x5dc01cf31c8210201d3264211ac173681e8129115ed114a2643078b06ca05f9167606af06b306ab0),
(0x1e2e26aabd809c4a3be0,0x69b01ef112536702354123b379c079b04d5205023fe2302078b032025f9179a06ca05f71665157d179906cb12000613056506b001f70),
(0xf17bdfa5637c2af3,0x65203211125302536130),
(0xf1713555ec04e251,0x55e032111343193364201f81531136e12561291160a15ed1175214a223b2354079e013a0150279d00ac33fe25f9179a030201ff10702643078b05f71665157d179906cb16b305650200013006ab06b001f703780),
(0xf1713555ec04fbe1,0x19101e914891617135921d63553315a155e060822ae156e05831642034411f811112531136e12561291160a15ed1175214a223b23540678179e01b7113a0150257500502070264306ca05f71665157d179906cb103b2278122015d9078b00ac35f9167322b1179f06b406af06b30565020006ab0130017306b001f70),
(0x78b89aab7fbe0258d70637f9be,0x640072b73b802ac078b06b30),
(0x1e2e26aabd809c96317c,0xd9010200b7364211240736867607a107470652029110ed159c21ac11e815ed114a223b264305f9167322b1179f04d526ca05f71665157d16cb17990050278b07a006af017301f706b0056506ab0),
(0x1e2e26aabd809ef3e4b1,0x1b801c607368676069b172e733717a2059c229115ed114a223b2643042314d526ca05f71665157d16cb17990050278b05f9167322b1179f07a001f702000378056506b006ab0),
(0x78b89aab7e02734ba5637c04b0,0x79b01ef33fe269b14d40125367024ed0354168b078b032026ca05f7166512000613056506b00),
(0x78b89aaaf6027,0x5ed0303014a27a3123b27a407a005f9167322b1179f0643078b05f71665157d179906cb156506b006ab0),
(0x690abedefe6f4ad5579c57b7c0958,0x1ef072e769b1652159c2303212535ed142314d526ca00502200061301f70),
(0x78b934eaf77bf26dab555e7be0,0x24203e0128d124d12ac06561673003935f907a6078b05f71665157d16cb16702613020006b00),
(0x3c5c4d557b,0x79e041707a703541385223b35102254259317a5079906cb164301181306278b056506ad06b206ab0),
(0x34809aaaf4958,0x23b01c4055d0320200131fa3050264306ca003f16130130033f06ab01f70),
(0xbcfc570d2e95d27991e33c27c0,0x64d04d633b923cc15093),
(0xbcfb4dde3315c34ba56404f57d01713ce73cd3a,0x1ca064d0347249d255b02ad3096162d17aa01bd13d524e41289349a1610110b138e147d1),
(0x690abd345de326974acef8449957d,0x147011b058d0630235d07ab0228119432b114c811b72302334c249a14ab064a16a90655240f147d114a25930643017306b3056506ad06ae06ab0),
(0x37c2027cdfbc6de3a4f3,0x18a010534e314d60619067210e4017302000),
(0xd2e959df0ab7737e06b,0x6c2059a143731a930e402000),
(0x1a422b157a34ba5677c224c,0xc101c73617110537ad14d602b1130237ae05ec02412619050d273e03c213fc369c17ac05930374214a26430106069b00f8147d1173056506b306ab0),
(0x22b06974acef855e606b,0x47061700b620c1216721a934ab347d1613033f0),
(0x29abd1a677c24d556ad5f44aed3b,0x410094011b02310630264a1),
(0xa6af46974acef8496117c01313555ab7be,0x64d065c149d212c13d5220c07b1024e16df12893460369c013f247d135416b306aa020005650)]
private def learned16 : Array (Nat × Nat) := #[
(0x6908ac09aaaf5be1,0x5ec024122ce373e0616050d23fc30aa13c2137527b20385225424d427b000e33354123b37af068b064303dd069b00f8147d17a90656210601181306261306b3056506ad06b206ab0),
(0x6908ac09a9e326974acce7337e026,0x50d024114f315ec11c822ce3268363013541385223b3254259316430306209e147d16130565020006b206ab0),
(0x34dde3315e34ba56404f9c116ad5fc9e719d,0x55b039f117a167a11bc1322036a054214f3050d30101),
(0x1a422b0d3778cc578d2e959df04e7004ed3a,0x39f055b167a1103105701ca04d615ec07b5061112b112dd1302319f158203d611ac11ea00b211c8209e13b8147d1200056506af0),
(0x3c5e2b026a,0x5ec024122ce3582335414d4023b314a063007b607b4009e13b813fc33752774048417b3047d17a9065620373655269b010600f816a907a801181306268b040f1643078b06130565020006b3013006ad06b206ab0),
(0xf178ac009cd2d57a,0x74009c34e2235403ff34c0000d00a1169c016523b8267716c626161630227f16bf228b136d1109026104ad211800041054165605d305a8110606a9064a107725d0068b040f16430101122015d9078b0607264214a5264b17b701ff165111f705650613037806b206ad06b006ab0),
(0x3c5cd2d57b12745f5a6eaf3,0x648069b118120e3278c15d0068b078b06130),
(0x78b809e6f495934b55eda3139c,0x14a047a2332262f135407b900e6046a12910417236e03b82643078b06cb15fc10393109202100a9066c0565033f06b2020006ab0),
(0x3c5c04e696abd824273ad37,0x14a033226c403540572278c35d30643010924eb164005d0068b078b056506b306b206ab0),
(0x279bd01c0d3937d,0x27902fb307924e916ca01f70),
(0x78bc56004e959,0x4db05ac150c105a1354172900c9265203e012ac072e14231417359c234227bc024d155a312e23ff240104950287230320e617bb04eb164007ba05f0165611181109267714e71021003933b210a906cb17b802b106730052266c0643022015d905d0068b078b0607264214a5264b17b701ff1565033f06b306ad06b2020006b0037806ab0),
(0x26f557b9be4e7277cd38,0x15001ac236e21e8129112000),
(0x26b014d5ec1339bf,0x18803d836c615f601f70),
(0x3c5e2b0027,0x3d80035113a00bd13b827bf028b1332014a05ed07be046a235402db3125269b0102362411f8306c36cb134631b0339932b815cb103e17bd06ca0607264211b824a5264b11ff10502077240f1643078b07b701f705650378061306af06b306b006ad06ab0),
(0x48b89acd2ed18abee6f922a029,0x3d80035113a00bd146a22db369b03b8262411f831b821b0339934a521f7037806b30),
(0x3c5d2b157d0146f8409b7bf,0x1b8019310d4032106521459313102d413540240079e01ff122015d9078b01f7056503780),
(0x78bb3e0051be1026c5f5efa95c,0x41e01c501b8123200ba1624013102d4169b178d22db23af20f31686151b21ff107725d9078b01f703780),
(0x26f55beae0467e2f715c,0x28603b930ba3),
(0x78b80a009b15d,0x35402d436a8027a022015d9078b05650),
(0x2562af737a9ced70273cad5,0x31f03d5230326c415ed1),
(0x25626f55c08ae56fa33aaf3,0x7c4064d169b165c112536130),
(0xde695868c55f66f4028ae001362b95be,0x7c4069b164d14cb21e722d4135407c705ff146a157d25650),
(0x78b89ad2b157dcdf2456b8004d,0x46a07c3259223b821f8304627c807c50077222015d9060727c105cb140f1643078b003e11ff114210ed20ac36b306ab0130037801f706ad06b005650),
(0x3c5c4d6958abde6f922b5c0,0x33d047b02d8174a07c6106c04d5336e159c129115ed122727c900ed20502643078b003e16cb16ca060726b306b001f706ab0),
(0x1e2e26b4ac55ef37c915,0x7c3038b146a17c2022705ed0291036e03b821f8355227ca07c1060721ff103e10ac35cb140f1643078b06cb16b306b006ad06ab013001f703780),
(0x3c5d2b157d014257009bbe1,0x7c3038b146a17c200ac35cb140f1643078b06ad06ab01300),
(0xf174ac55f737c69301445712b804d,0x137041e0219013102d411c40161159c2111272503b80149148417cc01ff15d9033420772320206c3050278b06ca05f716b001f7061303780),
(0x3c5c4d6958abee6f8d2695c,0x55e05493531132112400256134222ac260a15ed16c713792227222c27cd006c305020702643078b00ac34a502cd36ca05f7130e31ff16b0037806ab013001f70),
(0xf17135a562af79be,0x36e029117c635ed122727c821943552304637ce05f7130e34a5064207cb01ff122015d9003e15cb140f1643078b06cb16b306b006ad06ab01f7056503780),
(0x26b34be6fc2b0029,0x18800e513d8334631f702000),
(0x48b89af37f17b,0x1b8033511c601ef01f702000),
(0x78b89ad2b157b,0x22305dc210201c827be129115ed122721d322d4264213540549212524591631069b07d107d004d526ca05f71665157d15f605fa013f17cf06cb11ff10502643022015d9078b003e16af06b30565061306b0020001f706ab03780)]
private def learned17 : Array (Nat × Nat) := #[
(0x3c5e2b0958,0x7ce004623fc16c81194113820d126420037365521fa32b8210607d2003e1050240f1643078b07b706b306b4013001f706ad06ab0),
(0xd21158135a56737c697,0x8500ae0339013102d4135400472617022700c1273e43b8212223fc369c121a347d1052037c3643022015d90565061306b306ab0),
(0x348456337cf19127813d5ab57c,0x6bd050c119523541284009c233c1074010c0165044e1084003523311592173e336e03b823fc369c1077222015d905d00663168b056506b201f7020006b30),
(0x78bc56337d57a,0x74009c34e223c01354033d2460374a04c004c22284000d03e130a1138e105e07d5026105ef24ad233600f41254100415a81054165605d3069b010600f816a9064a103f166c007725d0068b040f16430101122015d907c0065117d407d307b7078b01f7056506b306b2061306ad033f06ab0),
(0x1bdf37caf669c56fd6737be,0x234017d1342174a0),
(0x1e2f158cdf00a4962d38,0x728049116e803e012ac041737d70206124d11c3249b3442255a36b9051023ff2726164006bc04010495036e15d312872303229110040101159317c0064306cb13b7168506072642134520a907d6062f15ea134907d407d307b70278122015d9078b06b30565020006b006ab0),
(0x1a404d6959cdf55f55a97bf,0x3b8070f757d14173050264306ab01f70),
(0x3c5c4d669601489c95ec24fbdf6f862fb5bf,0x26004b9012f13dc369b1237118c25db03ff217d108216430101122015d9078b01482651120006b201f7056506ab0),
(0xf178ac66f80524b1,0x286049530f9333d23db355a01c317da046a174a07d901a523623054325414ad15d3047a20e607d8062f15d0068b040f164307c0066a16cb15fc166c00052006167713b216072642134907d407b7034520a907d607d30278122015d9078b033f0565020006b0037806ad06ab0),
(0x78bc56337c029,0x41707a7079335102254211811c006bd024521ab135417db01c227c007d407b706cb10a907d30494116617d6063815d0068b078b06ad06b4056502000),
(0xf178ac66f95ab7bf,0x7a705102354172702d4300404eb16e807250640066512ac03b8031c157d1417364305d0068b07c005fc166c00a9038e16cb16072642134907d407b702781336128427dc03b7168507d607d3022015d9078b056506b306ad06b206b0020006ab0),
(0x2562af4adb,0x101300),
(0x2b3957b,0x602000),
(0x1c5eaf7159,0x702000),
(0x9c8496491,0x903780),
(0x116868c,0xa01f70),
(0x8e046f,0xb06b20),
(0xd1c48f,0xe01f70),
(0x245673a293,0x1406b30),
(0x1be4e38f7b,0x1d02000),
(0x22fcf18,0x27003c0),
(0x3c744f8291,0x2c03780),
(0x26f535b,0x32033f0),
(0x12f8698,0x3501f70),
(0x2b4e2bed17,0x3701300),
(0x2566af79bf,0x3902000),
(0x1c5c04e473,0x3b01730),
(0x12b0696,0x3e01f70),
(0x2af537b,0x3f033f0),
(0x66fc4f277b,0x4402000),
(0x25f1e3aaf3,0x4706130),
(0x66fce3317b,0x4902000)]
private def learned18 : Array (Nat × Nat) := #[
(0x11e8690,0x5001f70),
(0x6008d,0x5906ab01300),
(0x66feafd39d,0x5d033f0),
(0x66fe2b357b,0x6002000),
(0xd5e46d,0x6106ab01730),
(0x1a444d6f21,0x6303780),
(0x122c692,0x6601f70),
(0x245677e97e,0x6a06af0),
(0x11f0690,0x7701f70),
(0x9e4493,0x7a03780),
(0x126c494,0x7d033f0),
(0x3d65230af7,0x8106130),
(0x1ef8f7b,0x8402000),
(0x1bcc5e4471,0x8601730),
(0x23e737ef7b,0x8d02000),
(0x1a44e2c8f5,0x9106c10),
(0x1a444d6f1d,0x9203780),
(0x1a60962af9,0x9c01f70),
(0x66fd2f6699,0x9e02000),
(0x3d655ef57d,0xa106130),
(0x117468c,0xa201f70),
(0x62c315,0xa406ac0),
(0x45ef3831e0,0xa502000),
(0x12bc8f0cf9,0xa706ab0),
(0xef6479,0xb5020001730),
(0xd30cf9,0xb906b201f70),
(0x66fde3cf7b,0xbb02000),
(0x1a444d6f19,0xc503780),
(0x93c4f8cfd,0xc606b20),
(0x6f85e3b1bf,0xca03780),
(0x23d6b3b35b,0xcb06c10),
(0x2c5eb7f15d,0xdb06140)]
private def learned19 : Array (Nat × Nat) := #[
(0x1acd22f19,0xe103780),
(0x9c4dea316,0xe206c10),
(0x45f55e6f19,0xe306130),
(0x6f8737e17b,0xe402000),
(0x1a72d36,0xe6033f0),
(0x66fd2f6299,0xef02000),
(0x11a868e,0xf501f70),
(0x9e4491,0xfc03780),
(0x19f268d,0x10006ab01300),
(0x2f837a0,0x10402000),
(0x9cf02479,0x10501730),
(0x9c49e090,0x10906b20),
(0x1a463c2f1f,0x10a03780),
(0x3df55f291c,0x10e06130),
(0x3c7492247c,0x11003780),
(0x25f15b6d9d,0x11601300),
(0x9a424e,0x11806ad0),
(0x1bd66f6f39,0x11f02000),
(0x1a4e2f6919,0x12802000),
(0x2738f3a,0x13806b40),
(0x9344e04af,0x13c06ab0),
(0x2af8d36,0x13e033f0),
(0x337f7be,0x13f02000),
(0x3c5d5e7159,0x14406130),
(0x1bcde42471,0x14601730),
(0x9cf7e47d,0x14701730),
(0x12b8696,0x14801f70),
(0x1a45e33181,0x14c03780),
(0x1bcde3e471,0x14e01730),
(0x11c46306f9,0x15501730),
(0x2f8157c,0x167033f0),
(0x133869a,0x16a01f70)]
private def learned20 : Array (Nat × Nat) := #[
(0x9c00500af,0x17706ab0),
(0xd18048,0x17b01f70),
(0x3c5eaff159,0x17f03780),
(0x12f4698,0x18801f70),
(0x92de3e491,0x19903780),
(0x2566af691c,0x1a402000),
(0x245eaf7159,0x1ae02000),
(0x1a6cad4,0x1af033f0),
(0x93404e4af,0x1b206ab0),
(0x1230692,0x1b801f70),
(0x66fc0f277b,0x1b902000),
(0x15eaad4,0x1c006b40),
(0x66fd23317b,0x1c602000),
(0x1a4633af1b,0x1ce03780),
(0x1a462fef19,0x1d003780),
(0x66fd22b39d,0x1d306b30),
(0xa4009e02a,0x1d406b20),
(0x1e2e916,0x1ff03780),
(0x1e3a8fc,0x20103780),
(0x12bc8f8cfd,0x21806ab0),
(0xde4470,0x22005650),
(0x3c648f0491,0x22103780),
(0xa44056072,0x23303780),
(0x524291,0x23d03780),
(0x2bce37ef1d,0x24206130),
(0x1c055e02d,0x25706ab0),
(0x2af4736,0x267033f0),
(0x2bcde3317f,0x26806130),
(0x2af4b36,0x26e033f0),
(0x19fa68d,0x5e706ab0),
(0x1a44efcf1f,0x27703780),
(0x9c49e070,0x27e06b20)]
private def learned21 : Array (Nat × Nat) := #[
(0x1a45e3a77c,0x28203780),
(0x9c009e028,0x28406b20),
(0x1a46382f1d,0x28803780),
(0x91a24b,0x5e906ab0),
(0x2b00d36,0x292033f0),
(0xd24691,0x29e03780),
(0x1a44f7cf1f,0x2a503780),
(0x1a44d30f19,0x2b003780),
(0x9e4250,0x2b105650),
(0x1a4637ef1d,0x2b303780),
(0x1e328f8,0x2b403780),
(0x3c5e2ba97c,0x2b503780),
(0x2bcde33181,0x2b906130),
(0x1bd40e2116,0x2bd06c10),
(0x25e95eef5b,0x2c406130),
(0x25e95e6f1b,0x2ce06130),
(0x124055e24a,0x2dc06ab0),
(0xd1a26b,0x5f206ab0),
(0x2fc157e,0x2fa033f0),
(0x92048f,0x30506120),
(0x1a404d424f,0x30606b20),
(0x1244096072,0x31703780),
(0xe2c715,0x31d06ac0),
(0x92c4e048f,0x32306120),
(0x1a6c4d4,0x32b033f0),
(0x3c74496491,0x32d03780),
(0x12406046f,0x32e06b10),
(0x9a404e,0x33606ad0),
(0x26f6915,0x60706b00),
(0x1e74d3b,0x34b06b40),
(0x1a4005e06a,0x34c06ae0),
(0x92c922f21,0x35103780)]
private def learned22 : Array (Nat × Nat) := #[
(0x15e44b0,0x35405650),
(0x1a440d6f1f,0x36403780),
(0x124091,0x36d03780),
(0x3c644f0291,0x37103780),
(0x124406404b,0x37203780),
(0x15e42b0,0x38c05650),
(0x245673a97c,0x3b306b30),
(0x4580622f5,0x3bf06c10),
(0x4562afd3bf,0x3d606af0),
(0x15a44ae,0x40f06ad0),
(0xd204af,0x64306ab0),
(0x1bd4e3935d,0x43906c10),
(0x93c4f0cf9,0x46706b20),
(0x122caf5,0x66406c10),
(0x277cf3c,0x48906b40),
(0x1c588e44f5,0x49306c10),
(0xdea471,0x68306c10),
(0x9815e250,0x52d06ab0),
(0x4a024f,0x54c06b20),
(0xf170131a5aaf629656adefa2fa4b0,0x18103c5264806bd169b1254181501ab105a1793187315d0068b078b0),
(0x78bc56337cad5,0x20607d7120531c324e9155a333d149503421303247a362f1886046a174a07dd0101159317c0087d05fc166c06ca086f164213490278165617d405f0186e185417dc03b71685084715d9078b067713b217d607d307b70),
(0x3c5e2b19be,0x87301ab22d432451227083e188707dc03b7168507d607d4087d084715d905d0068b078b07b707d30),
(0xd21158135a56737ead4,0x63700ae02ab013102d41873086215ec06772241247d105202ea305404ad1227084715d905d0068b087c187d010607ec1),
(0x1a422b026b4ace6fc962697,0x3f806c202d4208032ab165a059a11ac260015ec01222241287b021a347d105202ea387d084715d9082908890),
(0xd21158135a56737e4b1,0x804067710740630227f15d3088a080107fb16a906c807eb110607ec187c187d08890),
(0x3c5e2b0696,0x854033c1195181806c6063026bd186e027f125411ab165605d3084715d907c0008a164e166315d0068b06a9069b07d1084406c807eb110607ec187c187d08890873188b088807d307b7078b0),
(0x1e2f158,0x86205ec06772241247d12ea388c0873188b088807d307b7078b0),
(0x78bef80d2e26b,0x600022721ac02d427fa16421052012222a9223f187d024804a208651835169c1398384715d9078b0873082a11c911a31844088d0),
(0x3c5c04e97f,0x7c085b1611130232dd14270248084715d9078b08651835188d0),
(0x3c5f37e24c,0x18d0611249e107c00b4185b130232c60642001527fa288f01ac10b215d116301593014a284407f312e915a8163307e012781101182607f50835159a31fd267d1805124805d8187c187d0042388d084715d9078b0),
(0x1e2f9bf,0x66a0176188e12a9223b0890059a31fd267d180510423248084715d905d8187c187d078b086518351873082a188d0),
(0x1e2e26b,0x89082d109f305222d40227073e43b821c32879185e16421122223f124804a205d8187c187d069c1398384715d9078b0873082a11c911a31844088d08910)]
private def learned23 : Array (Nat × Nat) := #[
(0x1e2fbe1,0x61702393535220d181d1191107c0344185b130232c6064201c3288100d82879285e165e00aa184407f31042373e114a22480891069c139837ed05d11593023b28920873082a12e915a8163305d8187c187d07e0188d02781101184715d9078b0),
(0xf17,0x7c085b167e0302310b13fe082226c722ac01a7189305d3257216c4173e1593055d214a223b2867089208910873069c16870857082a139832480042388d0847187d05d9078b0),
(0x115a,0x5b608940),
(0x1158,0x5e308940),
(0xcf7,0x67108940),
(0x115c,0x68c08940),
(0x115e,0x69008940),
(0x6f80d26917,0x1a7068700f1338f389808960),
(0x37c17be,0x74a08291),
(0x37c15be,0x687057d01a7089b0),
(0x690df01a655a939d,0x12200d806fd37f3189b01d7189c087012ca287d08980),
(0x1a42f7e699be089349a897d,0x25404d4286700b60122068b0),
(0xd26f59cdfa5e95e6af7,0x84e032a069b058f2825186107fe189508970),
(0x1a42b7e699349bd666b424d26a66fd2f826a,0x69b084e180924f301e024273311307134cd0433001f242f289f05ec186204d408731254023b3867065d168b08051),
(0x11ef5bf34c9a4deb335acdfa5f04d64b0,0x69b084e180924f301e022a9329d307134cd0433001f242f25ec189f0862087318051),
(0x1a42b7e699349bd6409b9bf13592c738317b,0x51303c1243322d4129d20ee1809067f05fe05d9065d1),
(0x34856fcd326937accd6809af3bcdf89ac96359c,0x86502a9323624cd0527351324c622d4163714c401f4020708a2058f11e027f315d9065d1131089608970),
(0x690df01a64d2757c,0x2d403c110ee167f05fe0207134e1527239c132a08a308a108a0089e03b8189d08701385122702ca214a067405e801e316cb0828083117f315d9065d187d089b089c089a089508970),
(0x3486f80d32693,0x70c0710072432ac03b807f625a823e114070446042318a40880089a065d187d089b01d7189c0896089708980),
(0x3486f80d339be,0xf0569182c0403359303ae202d04e41572187110c4186706c410b604f71122089d100c03b80478187d0812267406a908391082151b189c0831145827f918a5089b0895089608980),
(0x2571a495e824c,0x5ea01b404ed114a26a9083917f9189408960),
(0xd206994bfb4dd2f59c178cabd849a26a,0x42704f315ec14d4084e08620254087310ce223b3867068b0),
(0x1a437c0699,0x2d4087302270098084e26300236127f186505d302a932c7004618a808a706c508611826069b058f11e02842083f058c280518a606a90674004c051b18391642183c17f918a5087d084715d9089c08960897089508980),
(0xd21be034909349639bf,0x1320310111311f924f43274343a12042254112e22d40332112a15f1233c128b069b01e0281806c6083f058c27fb184715d9089c0836167405d3047d01c9183c123b0227036234ad11b425ea16a9083917f915d0068b08a9087c187d08980895089408960),
(0x690df01a4849a4b1,0x16b0728259b006f15b523b808aa022702ca21b425ea123b07fb187d084715d901d7189c080c08a906a908391831145827f9189b0894089608980),
(0x690df01a489606b1,0x4fb0518111e23ff21fb02f1181e2867144910ab157202ca187505b506bf029a13b804781693083f269b150c301f2376287d084715d9031c17ea189b06421646067405a815d3047d01c9183c18a906a9083917f9184b087311d7189c0898089608970),
(0x2f7e6b34bea455eb24d478e1ac0def39d,0x8e085423ed12e3184306bd12d30572084a05b507e506bf0),
(0x3486f80d244b0,0x25406bd04db248e14a0185b037715d4069b081806c6083f03b818ad05131626157628ac084b087315d9089b01d710721812289c05d0068b07ea1836164215a815d3047d01c9183c18a906a9083917f91896089708980),
(0x1a437c0692,0x14a01b428ab15ea18ae06a9083917f9187d089408960),
(0x1a437c024c,0x70c0710072432ac036e17f6240704460423135a16a91828160a160515e81175214a287d089b01d7189c011c28a90880089a08af089608980),
(0x23df7c091638b4706f42d36,0x718044707f623e11407044606a918281817189b01d7189c0894089608980),
(0x1a437c04b1,0x39c034e21e013c1280912d4129d315f05a8167f068427f607e903b816a325b511e4222702ca25e808b1010825b316251649103010eb2451123b07fb15d9065d187d081916c301d7189c0836180c089a069b1631111c28af08a908b00897089608980)]
private def learned24 : Array (Nat × Nat) := #[
(0x1a437c0ad4,0x25404d428670311029d080901e0239c201f27fe05a8168427f603b815b5138512ca265d168b087d0836169b1631111c28a908b0084b087311d7189c07e905e0201628b20880089a08af07f31897089608980),
(0xd21be0,0x8b1010d02872828160515e818b305b315e0284b0016287318b20880089a011c28af08a901d7189c089b07f3165d189608980),
(0x3481a4da6cf1c,0xe8037e1389187e0367161825d2230235c3188215930712123b20d613f916bb066f004320d216ca147703af236e1662106828201625135a1237141c1654061717f317fb15d9087d07f627e02661063c0880038f13421817138b123515fc16a9165d1419282818b4089608970),
(0x3481a4da6c24c,0x30203df01ed0017088204c725d2160a15930175287d07e02508281105ee182816490522184715d905e013031280381008b508b406a9181717f3189508960),
(0x1a40d26d36,0x60a04c70379201732d424263443023b08b60814201600d215e0130312803810064908b5050828800811063c038f15ee16a91828181717f315d9087d08b4089508960),
(0x1a41a6f37b,0x5e801e4183926a317ef187d081916c308960),
(0xdf09a4da6ead5,0x7f1061700aa169c141c211c138f325a11a311b405e82896089808940),
(0x23de6b44b08e026faafb57a,0x8001f220e1806119035a8164a169b181505ae1873189708960),
(0x3481a4c4d491d,0x69f028e101722862299128035fc18ba0478169c0829131c27f123e2261703df33e912aa365d17e908b80873123b34d4025408670385168b014a08b908b708b4087d0897089508960),
(0x3482471ef957d,0x235038b003a2419265d18b4089708960),
(0x6f855e79bf,0x158085f05ec169b08620601068a0),
(0x1a40d2626a,0x3090031285f069a169b00aa1825137607fe101f109b247818bd01e3169c18bc08202477162518bb0873123b37fb165d17e908b8014a087d0245183e18b908b708b405d0068b089808970),
(0x69035892c2b3af19,0x1f069a007120aa1031169c130925ae285f050c0815265d18b408731897089808960),
(0x3481a4c9617bf,0x1f009b27fe041c11e312621419165d1652152727e718bf047818bd087317e908b80245183e18b908b708b405d0068b08be089708960),
(0x47c92c1efa91c,0x477082016251),
(0x1a40d264b0,0x28e0017269f12862299128035fc18ba033d242633e910eb38c1038b169c08c005fd08bf047818bd087317fb165d17e908b80245183e18b908b708b405d0068b08be0897089508960),
(0x11c26f557d8df47004e2f5a,0x280028615a82017305e228e234e1896089708950),
(0x3481a4ef7c91d,0x64a019025fc220e20512008331a18c3069b14cb22d4133d2426344303e910eb365d184715d9022708b908b4087d08be08c20478182917e908b808b705ae169c08960),
(0x1a40d277be,0x270051d12d4137a014117ee0838263c066105a820f3161718bc103a2625164918c4069c07fb15d9065d18be013108c2022708b908b708b4087d089608970),
(0x3481a4c4e39bf,0x15805ec10dc32ab3207065a060107f3184715d9087012ca28b908b708b4087d08be0),
(0x3481a4d238271,0x2300311085130921f400dc36310652006b13c1034e109b247818c605d9065d17e908b808be013108c2022708b908b7087d01e3141918c508b40897089808960),
(0x1be134989aef7e029,0xee03a707ea065214661631124734c43),
(0xd20693,0x1f406310085065203390262061700eb38c712d418c808c5013108c208be022708b908b7087d084715d908b40),
(0x34809ac4e37bf,0x5ec02ab343c265a047822a9200c37ea010c133c065200d413c2184715d908b4083c15d71674083917f918c9089508960),
(0xd2157d0141d6449e2924dfd67cd384b1,0x3a60810021e266726220113149935741297142533e8136b12f0346f147004ad122701b425ea15d0068b087c187d08b406a9083917f918c9084a089408960),
(0x1a404d6271,0x499011305741667029715a6329a137d187318cb033d120e13d10444369302541145164b069b157615d306a1011e14cb2806137c13ee05ae169c08ca084715d905d0068b08b401c9183c164a167406a905a8183917f918c9089608970),
(0x34809aef7c4b0,0x2be0254111301922667004e057415a6351815f5033d13d10297169b12ff101f237d18bf087318b4064a18cc04781829167403ee05d3037c11c9183c16a905761806169c05a8183917f918c905d0068b089708960),
(0x34809aef7cf1c,0xd02be133d1113058e1667061718b4025a15a818cc02541332114a01b425ea187d087503ee08cd05d3037c169c01c9183c16a9083917f918c908960894089708980),
(0x1a404e157d357893e37c69c,0x3a6021e220e162204443113169b12be32f0318c200d184715d9087c187d083c164a167405a8183917f918c905ae189608970),
(0x1a404d77be,0x20e03d3317233db333d28cf081008ce083614c2225412d4033214ad1227014a01b425ea18cd05d30875037c138e13ee069c087d05d0068b08b401c9183c164a167406a9083917f918c908cc0895089408960),
(0x34809ad2faad4,0x4f40204225412d40332111308bf2132324514ad1227014a083e15d0068b08cc012a165200d4184715d9028b016505d3047d01c9183c16a9018f133d131c121e103d2478168a18361674083917f918c9080c0122159218d007fb18b4087d089608950),
(0x11b2fc26b904c2c66b3e06d,0x2440072205524a028950)]
private def learned25 : Array (Nat × Nat) := #[
(0x1a404d697d,0x2440072259e248e26bd125414db28d2028e269f1576250c137711b408d10478185b05d3068a15d4047d0836110c0165012211c9167406a9083917f913c2144e1331166315d0068b065200d418d0083c18c908b408950897089408960),
(0xd2026b,0x83203e61559309f32d4022701b4287308bd18160478200c37ea08d308cc087d08b4067406a9083917f918c90894089508960),
(0xd2097c,0x23b08a7087306c508bd182604782879100c3616087d08b406421674083917f918c908d4089508960),
(0xd20af2,0x14a023b21b42873087d06a9083917f918c908d4089408960),
(0xd2024c,0x8d204db085b0377150c15d40652044e10aa016500d413c21331128e269c169f1806029f2593087d05d00663168b083c15a818d505ea047818bd08d608b40674083917f918c9089708960),
(0x1a40d30f19,0x8d2028e244e14db069f11650331185b05762171246a25d408bf3377184e081525d00663168b08d505ea047818bd08d608b4067405f01823125405d3047d01c9183c16a9083917f918c9086708d4089708960),
(0xd20698,0x19202ff104e057615f50574180613ee03e2169c03d100d4269b165218d804d402971254030135d3047d05d0068b08b401c9183c164a16a905a8183917f918c9086708d408d608d7089608970),
(0x690,0x3e203d104d4069b1254081506df25ae169c04f710aa28d908d705ea08d608d5086708d4064a1839183c17f918c908b4068b089708960),
(0x692,0x85808da0),
(0x6f2,0x66e08da0),
(0x4f57d126bd6496c68c,0x33a029713df25d615b3164524d4063818db08da0),
(0x15e6027abe8935eb2696,0x66704d2263625cd18dd030133492681164b183b08db08da0),
(0x579ef8404f57d57b0935eb268d,0x25c037d04b702970183033a25cd2634015c041c15d616670617163625ee18dc089508db0),
(0x2bcf7c2027abeabd849af59,0x2ca05b508b9001b16a9048a35d614ab264524d407e218df08de08bd083b08db08da0),
(0x6f8404e68f8dfb5e9afa24b,0x18605112852139634b700d0021c0178165b241c18dc08db0),
(0xbdf3d6116a49178e0939a6e472,0x264060910123568251a352c27e025a8289608970),
(0x37c2027bdf3d6116a49178e09395b0ad4,0x26406091012353a130b237e203110e8261825d228e205b4183a10c321ba10b31186165405c3166105a828da089708960),
(0x37c202748c5ef9eb08b5248bc7049cad8,0x37e06ca10e8287e0445261825d22342101e0387160518e301ba10c3223700b3160b186907e025c3166105a8218616540896089708dc0),
(0x1be1013a462f7c24c7ac1245e38ad9,0x27901cc3384208313421675160510e8155d214a203124f1230b3688061825d22632151a02c3164f26cc180207e025c3166105a8289708da08960),
(0x1be1013a462f7c24c7ac22d4494f1c,0x26402f536091225153a16321154338730d225da121c20d01860223c17e413940852025b288518e4123700b318e5065406171051160b15c31661081a12a0180207e025a828da0896089708dc0),
(0xdf0809de317be1263d6116a24a,0x52c0568183a15f4001e33ad1175101236cc051a3885028035d21197185c152218e6081a12a01825069b184005ff16521869080207e025a8289608da08dc089708db0),
(0x2778d0932af648e24801aab3ef1d,0x5900568051f152c283a1230317513e7160a05f404c702860017328035d21855185c1522180207e02895089608da08dc0),
(0x6f8404f7be1261bdeaf624b03546fdaf424f,0x8b9014a286b14f120b304a635da18e11860223c159018520180264b15c3166108db08960),
(0x6f8404e6f723b23dc0d51bf9bd4df5272071,0x3840279102a11cc30312083130b30d0123c14b7189708da08dc0),
(0x37c202723b23dde7337a9be81c00ee71c,0x3840279102a12fb30312445130b389708da0),
(0x9ce2824b9bd24726fa072,0x2790548214d33963),
(0xdf0809d2317be1261bdd2b071423b092d1eef3903546fe6f4ad5,0x1dc027911b7117932fb303128eb1445130b30d018ec08ea0675155d2342174c4605157a168d241c189708da08db0),
(0xdf0809ef7c24cabda5609208f79bd136495e71c,0x618015700e800b3175b203124f1330b368805c312c3166108da089708960),
(0xdf0e6f804f17babe8931eb2f1c,0x48a0096201b043815b5150e002b22d222c1164103fb044c13942868119614a920d00666068d106507fc13e505151591012b014a133a28b9063406a9064a115c041c15d61667061716be060b11a308250550189608db08da08dc0),
(0x8bdc7008e424e3df12be6b557a,0x3eb015c10531196367b044c020e13fb1190364a1859089608da0),
(0x11c1e3024c7acc6fa3804721271ef8f80ad4,0x38038a13081017228625f4156822cf152c2515328035ca07e0269808f006c0114a183a169b164d184005ff16521895089608da0),
(0x9de3159d1263d6637c06a8e011c849c47d,0x66d01cc34d0253b05081308101724c72662160a1175201e2869028037e026a915e818f1062d282c160b11a30825069b164d184005ff16521895089608da08db08dc0)]
private def learned26 : Array (Nat × Nat) := #[
(0xdf0809de3157d1263d65e3a24a,0x53027b101c215c184603e5314a120e18b9019036a9064a17e01811080212a0282118f20885019717fc130c1825069b15ee1550185c164508551208284505d2152218db089608da08dc0),
(0x27abe81a9f7c48e257b566b3e47c,0x2d6059014cc1053001c227b18460),
(0x9de3157d1263d6637c06a8e03ef88e448e257cd695ad57a,0x4cc02d6167b0590185908f2182c18f4020e1190315c164a169b15ee18da0),
(0x9de3157d1263d65e3afbe2471240924ad4,0x2cf05903533254a04a8138a120e21f518e815ca08f5059136c0114a183a11a30825069b164d184005ff165215ee185c1645085515d2152218db08dc08da08960),
(0x95d35adf0defcd1af18,0x21e05c905cd1478144c085c060112ae0262169b1652189608da0),
(0x4e24d9ad6f86f7e68d,0x5cd0183121e14b7103d225c04781873073f1281262b182e085d08f7081b183b089508dc08da0),
(0x27126cd6b7c37bf,0x216021337ff03a70189165216b7281304d408f8068d245a06be060b18da08dc0),
(0x27126d5eb7c206b,0x4ab0301148a08dd17e215cd029b115c05b5166706452681164b12ca22f618b906a9083b018314b7125c087308e0680615a8169c0478182918f9067408da089508dc089708db0),
(0x138936af5be1,0x20e001c319032082855184505c9221e25cd185014d418fa018314b7125c0873069b18e06635180615ae1478169c082918f9083b064a167405a818da089508dc089608970),
(0x4ae9ad56fd9f0ad6,0x8650236250a3841185d069b0809281f11e0211515b725c91310221e285c01d7189608da08980),
(0x138936af468d,0x873062b125c369b04b707f204bc044c15cd28fc081b167403b815b5185c01d7189c02ca25e8089a06a9083b08fb08dc0898089608db08da0),
(0x9c49b57a,0x21305fe0216169b180d0813087404d408fd03b815b512ca285c05e801d7189a089c08fb06a9083b068d245a06be060b18da089808db08dc0),
(0x4e24d,0x2ec05d602c3364524d405cd04d215ca084005ff15ae166107e026cb18fe068d283b045a06be060b18da089608dc0),
(0x55ed5b206b,0x6cc05d602c33645266108da08960),
(0x27abda2d495cf1c,0x8e708ed641925f918b1557a128726cc1051163215d6061715b3160b16cb1623086905c3166105e818392605114a2825053c164f280207e02900017528ff089608da08db08dc0),
(0x13d5ed16a4ae,0x162040c08f3066d16cc21cc326f153b028e150814a8101724c7228030031855185c16490901090008571662160a15e81175214a28ff07df18392623053c164d184005ff15ae16cb18da089708db089508960),
(0x27abdbc755a8f59,0x8f60162268d265b28f308ff06cb1623053c16490208289c11d7285c184508da089808960),
(0x27abda2d40d4f1d,0x26f028e12ec18e8168d265b28e70903089c101e326221d725d2185c152218ff07df1623053c186907e0284005ff15ae16cb190208da0897089808dc08960),
(0x9eaf64af03546fdaf46f7125a3de6f5be1,0xb3051132a61396319630d0066608ee018618e9041c141928ff07e025ca084005ff15ae16cb15f9157a168d28db089608da0),
(0x9aaaf7be0,0x724070c2423189b06cb17f628960),
(0x27abda2d449606a,0x90502ec1051163215d6065406171904060b19060681164b190201b5268d280207e028da089608dc0),
(0x13d5ed16a24b,0x2ec05d602c336452907068d266108da08960),
(0x9eaf68b5,0x8f305d628e7290808ff0623053c141929060681164b16cb189608da0),
(0x9eaf6f1d,0x8e8064508ff068d238a254a21f5165b24a906be060b15ca084005ff15ae16cb15df17df15cd17e2090907e028da089608dc0),
(0x4f57b,0x8e106540617190a00b312a615cd15df14a907e209090419290605ca084005ff15ae17e026cb1681164b16be060b189608da08dc0),
(0x6f8404ef1c1263d66afb9be,0x635069b05ae18ef489608da0),
(0x13bc737c37be,0x90c069c082918ff05a8190b08970),
(0x346d5f11ae718,0x40d05cd1329344c05df18960),
(0x13892cd1fbe1bdfb569e32d5d,0x5300b1281e1480361a0430009704cc165b20aa185a18da0),
(0x37c39bf,0x69b082e1601073f28da0),
(0x9c49668fcdfbc65ab8d5b,0x3140064281e1480361a083d12550805185a11de165b28da0),
(0x4ef1c12592bf37f59d,0x3eb005315cf159034d918741329142d015c118223e5351627f2169b14cc184105c9032a05a8190b065b268d28dc08da089508970)]
private def learned27 : Array (Nat × Nat) := #[
(0x4e24bdf066feb3917b,0x61d05cf250b13eb031415903213132911de1216115c14ce15b7080d03e5381f05162639180907f215fe05a8165b268d289c014a15e8089a06a908ff01e02674090b08da08db08970),
(0x13c6744979bf4bd11c9ab64d7,0x50b083d061114800296006400381),
(0x13ef81efcd5d,0x611080a1851111505b7289c014a15e8089a06a9090b08ff08da08db0),
(0x9e33a24bcdfbc65ab8d5b,0x59003140911491408132805185a16ba112a18dc08da0),
(0x4ef1c8ce892f7c19bf,0x39604bc0591019614ce09160915050a26ba14f3112a1841185d069b091301e029120674089c014a15e8089a06a9090b08ff089808da08dc08db0),
(0x2778e4674497be0,0x20018316ba13960516042e0159122514af15b503b80578091705e8089a08ff084f06a905a8190b068d289508da08db08970),
(0x278df892f7c37bf6ad11c9e32d5d,0x1f10430181d0480053500b1015d10531590390f581320aa185a18da0),
(0x9c4964af48b56748e4ad7,0x39601830591019618950),
(0x272486f86f7ed5a46b91c9ab35bf,0x6b7059001e50053035b23eb2329151622ae0652182e130905a8190b08da089808970),
(0x2778e092f7c2472,0x2d50189121336b72590005b10530668128c13eb232912c033a702ae0652191911bf191b015c191a0654068d290d014a18b906a908ff025a041c161714cc15c9047819100674090b065b28da089808db0),
(0x13bc7233a24b,0x5900053021311f12216132911bf163917ff015c11e523a7018913e5335b265214ac139d2516212a261826ba291c04cc15c90478114a1910090d08b90918068d265b28ff067406a905a8190b08da08dc08db08970),
(0x4ef1c12535688e6d5d,0x225045b311a232920b827e41852025b2053011311f1263914ac13a7090d089c15b718ff084f05a8190b04a926be060b161824d925cf2652112a26ba28dc08970),
(0x4ef1c45ad674e3872047b45f5ab95be,0x572042b25b502eb101b165e00be38521532356620b8163914ac151513a70910090d01bf089c160b15a8114a15e8028516a9090b08ff08db0895089708dc0),
(0x4ef1c45ad674e3872047b45f6b7fbe1,0x572042b25b502eb101b165e00be38521532356620b81513163914ac11e513a70910090d060b15a815e8028516a9090b039d28dc08db089508970),
(0x3d651768b556a1c791ed5bfdf009388f06f7,0xcc058114c116b607f5061d014b10ec10fe302e3500304824d928dc0),
(0x9de3959d78f6f8049c6f6,0x5b5057223b8043f142d311a234e260b184f05e8028516a9090b08db089508dc0),
(0x4ef1c12556748e624e,0x5fe00ec1639202e39211048292200af25e8028516a904d925cf269b1920091f091e05c90652112a251626ba25a8190b061825d224a926be060b18dc089708da08db08950),
(0x2778e22ed5a871e47b56ff7c19be,0x11a0225104814af102e15b500ec03b8060b18ff084f090b08dc0),
(0x2778e092ab3a473,0xb8034e15fe042d1924085209230920091f091e069b16521516212a24d9261826ba25cf25d225a810af24a926be060b15c905e8028516a9090b08da08dc08db089508970),
(0x4e8b5ace91c8def9bf,0x22500be30202516244c07f2169b184102af132a08ff084f05a8190b08da0896089508970),
(0x9de3824aaced6ff7c19be,0x39e05171143102e184c0324239424b70611167a14bc010f035c00201863258b2225102b002924af15b500ec03b808ff084f067405a810af26be060b15e806a9090b07fc14291285192508dc0898089508db08970),
(0x9daf424aaceb5688e59bf,0x25b04062053015403eb27f21225215c169b111a251538410926132a084f04a926be060b114a15e8028516a9090b08ff08da089508db08dc0),
(0x9daf424a6ad12bc8e4718,0x25b0053040623eb2154015c122521963020244c08ff084f090b04a926be060b189608dc0),
(0x13c6fc494ad424992c48e5be1bdfbc649aed5d,0x240528150e04300878086311f113ac2848081d0535015d16310),
(0x2778e092ab3bbe1,0x24050e0878086313ac28480528167e043002b7019611bf092a0053188503092330182e0631065202ae190d061714ed188007fc142919290925014a15e8028516a9090b08ff05c906540895089808da08db0),
(0x13bc7049559d,0x927089c092b0928092505c906540),
(0x4ed7a12556708e4d5a,0x528083d10240570050e087803e5186313ac284806310611169b010f07f20196192904ce058f189c042914ed1880014a15e8089a09101478267406a9090b08ff08da089808db08970),
(0x19bf25791c9ab6ad7,0x69b085a07f20805044c1653219618da08960),
(0x13b5e84959c1cdf91c9ab317b,0x406025b21540314022525b70020281f03eb244c080907f218ff084f090b04a926be060b189c091018da089608dc0),
(0x4ed7a8ce892ab38472,0x240528150e083d18780863150b13ac284806111296003813141915050a288504f3133018411631085d069b092f015c192e092d01e024ed1880014a15e806a908ff07fc1429189a091014782674090b08da08db0),
(0x4e24a3bd3570230d5b,0x2a30224311a225520b827e41852025b2314050b28ff084f05a8190b04a926be060b163918dc08970),
(0x9de3919d,0x852092120b8151514ce0931063915fe069b15b70516212a261d04d926ba25cf2930014a15e8089a089c09101478292c04a920af291d06be060b18ff067406a905a8190b065408da08dc08db08970)]
private def learned28 : Array (Nat × Nat) := #[
(0x233807848b2b5056224a,0x240528150e0429186316310848080b064425ec065205ff08da0),
(0x9e33959c,0x4ce00643591348031a229330314114a1878081e15e80862161a0915089a0805183d17f01910147828ff067406a9090b064425ec0631085a150a286512362841185d065205ff08db08da08960),
(0x4ef1c,0x25d091c132a392c193406ba112a1841165205ff093208da08dc08950),
(0x9c496f19,0x5300b1281e103d2480361a00aa12812430069c15ae2635285a185d080a0610185301bf191a0285147819100674014a18b9089c16a9090b08ff05d2152211d7285c193508da0896089808dc08db08950),
(0x4e24b,0x69c026228f6865219360162268d265b28ff05a8164908b906a9090b0208289c11d7285c1845093508da089808db08970),
(0x4ef18,0x69c026228f3465218ff05a8190b089c11d7285c19350937089808da08970),
(0x27,0x52800240430050e069c1878086315ae23ac284806352631093804291937028514ed1478183e191008b9089c161011d72853085c193506a90674090b08ff089608da089508db08980),
(0x1255efeaf9be1,0x5240254153f00e010da018525b514af221b2249260f04ae18300040003d27ff0478165e006b018919100529281b15c627f706a516c0183a15bf1869084005ff1652161b20e926a2084d06cb061f140d15cd167c135e1694182b16be14fc2939089608dc089908da0),
(0x246a2d37c0319,0x46904af17f405b501a103b805e4067f280015c6269b161b25bf1869067c135e16be1694189908dc0),
(0x24a45a55fb7c04d6,0x5605be141634c11584180d07f501f624ca110711e133bd3529252027f706a515bf1869067c135e15f30865182b15b7089c082f15c71830093b06be169414fc293908dc08990),
(0x92af7f57c,0x80d03b8118515b514af246920e0265802542524193c060f08300040093b093a05e5184d00e9240d16cb06a2082f15c625cd15bf1869067c135e16be169414fc29390896089908dc0),
(0x4957bf,0x906015c24193667093d086405c625cd167c135e16be169414fc28960939089908dc0),
(0x24a,0x4af071f25b5026400da160910111004137e220b21e526582428152f0075122d3408308a165f10c323d015d6063c02a6115c2667074a069c0829193e05b4183a15bf15cd1869067c165407f7035e15c6282b16a515f816be1694152924fc29390896089908dc0),
(0x48d,0x856093f0),
(0x37c2f1c257845862cf586bea2e4e388b4,0x51d02a70877152515361866118017e301780827165f021c2505140805df131e14be07e206171654093909400),
(0x5ef9e3871618b3d61afa8b956a1c7116a68d,0x63200d2253a28141609086a12641178063a165f021c20e9340805df1654093f0),
(0x37c2f1c18b35f6f3e8f49ae1bdd1b337b,0x34f017c317d11b5037e1632093f0),
(0x17be78e12bc22c3167ac35f6f3e8f456a1c700526f7,0x2a4017c2264028f0609153a19430819121c11781505286a08272180274a0829165405b4183a154b238b15fd063515ae169c093f093908da08960),
(0x17be78e12bce2c11618b3d61afb79f45c89a95a871c,0x3330350087a0119386d183605360691013921e5137e1632053a260902641012382b1464205109440238083409420941074a08291654080205b4183a193f08dc08da0),
(0xbdf3c7095e71608b0c59eb0d7dbcfa2e44d4ad4,0x2640609163a153a10203632150521b5282727e1018b038106660945074a0829161718020939093f08dc08da0),
(0x6f85afad9f9be9c71e4093836c8c711b737a,0x43603f1156d11293445143106ca093f0),
(0xbdf3c7095e71608b0c59eb0d7dbcfa2e5b3e26a,0x3f104362129356d17fd087e2488237e094701e52668151d134f121c1536113d11781689008327e1217c387206661238034212fd26042230001e05bf060515bd0946074a08291825069b163515ae169c06171654086908020808093f08da08db08960),
(0x1be178e35f6f3ed9f79023d809271c9bd9254db268e,0x12903f1051d1436225e056d10d2087e237e01e5234f1178166817e4061716540632093f08dc0),
(0x1be178e0c59afb79f6cfbc811ec04938e4dec92a6d9,0x1e50139137e165f15b410d2083a181415bd186a12fd3178021c2949065408080632093f0),
(0x17be78e045862cd7dbcfb67c4d737b,0x8360119269101e5137e15b41350183a133335bd187a02fd365f186d168917e31536094a07fd03f936bb066f06320654041c180807f8056f38340864138114511617174a0829193f08db08da0),
(0xbdf3561e38ad6,0x6680947121c1536151d11781689025e008322fd2387060425bd0445153a06ca094b0609026413811012383407e21451156f37f80864194802da10f23304180800c323d0128c10b315d6063c066107e024d202a6115c274a08291617165408dc093f08db08da089609400),
(0xdf0bc71afa4af9bd2560db2f206cf8c591aa8db02489ad2ba471,0x604053a03f9228f37fd15d60129245d23f1034d2436251d156d125e08831617156f393f08dc08da0),
(0x5ef9e38ad756c4de8e386d9790367c62c26b,0x3870445153a0264128f301230652515194d01e201e5234f156f374a082916ca0127269c0606231e2505219d123708191668183405df021c117811172680065400b318da093f094009390),
(0xbdf3c715aead84ac3c81b3e31646d89a80528f6,0x94805d60661045d234d251d11e2013d11f011e527e1234f13e5074a082915ee169c061710b3123700c3230413d011781117268006540896093f089509400),
(0x2f7cf1c56bab626f471c36cbc81b3e316,0x946066107e0274c05a8217c2550294f027c094e0668121c11781117268000b310c3230413d016ca0127269c060622370654089608da0897093f09400),
(0x157d56b92bce38317,0x834025e15c80515006515a814b3063c25ee18dc0897089508960),
(0xbdf3c715aead89bd1c70db2f20,0x54604fd260911b338b902de36f425a816a900f212da2950174a0829138f128c10c3212726062819121c1178111729510237069c0680065400b318db08970896093f0)]
private def learned29 : Array (Nat × Nat) := #[
(0xbdf3c7095f37a47c256096a490,0x6090264153a12a4374c06ca08da0),
(0x2f7cf1c56bab626f471c,0x95205361872068909530505219d111729510127254b238b15fd063515ae169c0680060622370654093f093908da08960),
(0x17be8dfab5c95e71d,0x55005a813e517e017e1019613810666069c074a082918da08970896093f0),
(0xbdf3c715aead8,0x948094b12da10f235d6066107e027ef195419510955030410c323d0128c123700b3169c06171654089609400),
(0x3c715b337b,0x802064f17e0263207ef18da08960),
(0x2f7c4d99bd23d11ee69745a92404e071c,0x5930205220602302445176d153a03421318325425af27e620312216230b354b2829138b15fd063515ae169c06ca0939089708da08960),
(0x17be78e2b5c9af57b,0x342016938171206152c349b3254259314f4295513810666095801802238017c2464156f17e217ee06cc15cd08020869083825d6063c066107e024b9063e141c1617174a0829195709560939093f08da089608db0),
(0x37c31bf26bb4dce2c71d,0x25404f4252c2381066609390),
(0x5ef9e38ad7abd1c58e384af,0x1e202da16681546351f14fd224a15b5034d301b151d11e521b3348a345d07de025e0117287201272515095103e506062617168008b906a9074a082915501573160916f4238f17e2183405cd0065169c05a8193f08dc089708db089608da0),
(0x17be78e2b5c9ae716,0xa6051d1425169526810145115b030106a10127148a001b05b5122702ca2593195b095a07e215cd0297033a2634041c1617169c08b906a90959074a082918da093908db0),
(0x5ef9ab0f1c,0x22000218491041145d104502d403fd1254122702c1107f23e5264107e1018b03fb018301f0044c195c037d055017fe08b9029705a816a9064a195903a804b9063e1956033a2634094c041c1617174a082915ee1825069b163515ae169c0939093f08dc0895089608da08db08970),
(0x5ef9ab0717,0x873063612d43238204107e8104502541227007f23e5255018b9018b03fb0113015c05a816a9064a11f0044c17e0174a082915ee169b163515ae169c0803186c095d093908da08db08dc089708950896093f0),
(0x5ef9ab157a,0x4102ef07e812be1045050212541238007f2182220e15cd055011903113015c05a816a90674064a174a0829169b163515ae169c08031855186c095d095e08dc093908da0897093f08960),
(0x92157b69b935c4e0f59,0x25402be207f269805fc09390),
(0x17be6ac34dc9aead7,0x69705cc10280859030716411503216d1827219601e405f403b504e112860017328e226f22ec19600502123805cd05ee15ba084005ff15ae169c052218031855186c095e0280395f085c195d08b9074a082918da09390895089708dc08db0896093f0),
(0xe2cd3726b80a4e3f1e1,0x25404f4252c2504169709390),
(0x17be6ac34dc9ae029,0x2bc015630203846016d0641085911ec25cc09620028030713b504e11017328e226f2505250322ec18272960050215ee15ba084005ff15ae169c05221855186c02082845074a0829195e0280395f085c195d04d2096108da089908950897093908dc0896093f0),
(0xbdf3561a6e4d7,0x286001735f4138a23e7254a251f227c2963096105ee184005ff15ae169c0803185511f51866086c095e0280395f085c195d089508da0896093f0),
(0x157d135470091c8d738b5e79a6e028,0x286001735f4138a23e7254a251f25cd127c223825ee184005ff15ae189508da08960),
(0xdf0bef9a6f35acf012bda76b36,0x156084602bc164101ec2859181f15be20e71358189908da0),
(0xbdf3561a6f9e0,0x85905cc06411697216d10200966002800cd130715052503282721e405f403b504e1128605ba05221208284506c0184005ff15ae18b9074a0829120b22cf0964063c050219650280395f085c195e01f51866086c08551803169c095d08da093908dc093f089608db0),
(0x5ef9ab0d37,0x505026d24d20159254a0602026f127d1485028e10172967096406c015ee184005ff15ae169c0803185511f51866086c095d093908da08970895093f08960),
(0x2f7cd58,0x2f4050814a8101724c7260a15512187269e14a622053502159312380824223025bf05c40303186b083a081719680280395f01b528020869095e086c08551803185c195d064d184005ff15ae169c08db0895093908dc089608da093f0),
(0x2f7cd5b,0x4102380859180f1850067b201c080312082845074a0829120e1190364a169b1635185516740254107f255015a816a905ca184005ff15ae186c06672969069c08da0939093f089608970),
(0x17be,0x26d02d6021e04cc196a0505115928660550186c080315a8184f066725ca15bc09690825069b1840063515ff15ae169c093908da093f089708db08960),
(0x529168f01dfc96bbe1,0x1a20631042e0652007b16a2006213c21419193f096b08960),
(0x4af13500a522cf1f,0x63101a237e7007b139b086513ba342e015915a8184f0906196c05052827246218370851181f193f08da0897093908dc0),
(0x37c0f5925dc5ec9ec8f7,0xec031b37f225402516089c08da0),
(0x117757c25d8c612b8b9d,0x4ff00f704f5093f0),
(0x149a304a2d5aacebc7b7c0b3749bbd65ab2ad425a92ede30278,0x5de05a5012006a6018526b6002f21a6214b1411386a122434cc0329281903fa24b814c1180d07f500ec196f00fa240031cd24b315e415881504213d15f307e128720159096e02e227e2180715cc15b704132654085c01d7189c086515e5160d27e7169b193f089508da0898096b0),
(0x14a2d5ab559d78f6f8126ef596acab522f79bf,0x5de05a5012006a6018526b6002f23a3314b1411386a122434cc0329281903fa25f304b81400387200fa21820040051624c1142d167f05fe07f2180d07f505b70654085c01d7189c086515e5193f089608da08980),
(0xa4d182516ad5675e3dbe059ba4ddeb2d5956a12d4976f18,0x13d05e407e1296f204a00ec0971008c21cd26971020010f107b2970069b17e2180715cc1413286515e514b01647085c01d7189c060d293f08da0898096b0)]
private def learned30 : Array (Nat × Nat) := #[
(0x5268c128b56ab3af1edf02cdd26ef596acab5096a4bb,0x697008c0020004a110f10ec007b232a31a2062c18411631097205cc186515e514b01647085c01d7189c042e028518da08980895093f08db0),
(0x95e0293460945ab559d78f6f8166e9377acb5655a84b5,0x13d018b14b30827113b02c2197308dc089509390),
(0x25789a805268c128ab59ab5be0,0x47900ec032929710588169b17e71448318b126d182715051974086515e515e8015c15a816a906a7084f05b70906189c07e21807196d028514ce28dc0939089708db08950),
(0x4af13500a516ad5aaceef85ab224d,0x30f0696101b13f72348245b34fe13a3332920fa265e03a7058814b31189161f165217e7113d11d23448318b126d1827191003c216a706cb041918da093f096b089508dc08960),
(0x528b5df0b564928271,0x30f001b1696131633f7234824fe13a337ff065e03a70189161f165211d23448391008da096b08dc0),
(0x37c2d5925a89cd1aef18,0x5b05c002d537ff0189140038720668115903291516206b0588165217e7191003c216a201e31419196b093f08da089708960),
(0xdf092d4926f19,0x328003113c61159130921a2062c182e063106a2041918da0897096b0898093f08960),
(0x12bc4d402934609455acd5a,0x4cc086a0978197707e120fa215900400516206b02ae06521979042e0505297606a7040d11e316cb06a204191975028514ce27e2193f089608da096b09390897089508db0),
(0x917,0x47809100674089a2285383918db089508960),
(0x4af014924f7c2f19,0x505082729792448193908dc0),
(0x4af014a2d55afbe1,0x51f024a166805b502d5201b105b131635c007ff018914003872011723e500400516244c085c006b02ae02621652197c01e318280419191006800591096b093f089608da0897097b0),
(0x4af78f22d55afbe069b9c58e3c31847b3de91b668f,0xfe0048214b051516b618302212252a051f289c011720400680093f08960),
(0x95e02978f1a315aed377accdfa2f6491,0x55701d117f514c123fa3819197e0067201315c00657080d00ec196f02c2217c3117219d1400304001cd25e41504213d103017e1287205cc180716800606289c097d07e215e804132939093f08960898096b097b0),
(0x25780a5e3c68c127ab5eaf4f18,0x2e2096e107b12c2210f082724f4118b05880865151603ba33e5197f011305bc10f0169b165217e71885189c097d07e216a905a815c216f42939089808dc08da096b08db097b08970),
(0x95e26a014b568d1824f,0x570058f161d032a20ec104a308c26971196010f107b22c2286513e51827223621a2062c144818411631098004b01647085c01d71906189c097d0591097a188515cc196d07e218da08970895089809390896093f08dc097b0),
(0x977be024823dce3271e,0x32a0841158f269b057037f2061d00ec104a308c24b01647085c01d7189c089508da089708980),
(0x25780a63c24d725def81a6ef59249ab5c4a2490,0x69b0631196e21a232e2207b110f096259820865151603ba33e5189c093f089808da0),
(0x12bc052f1e34655e95ae491,0x69b097f162c26a905a815c216f4293f097b08970),
(0x95e02978f1a309ae4bbdf055e8926ad7,0x631069b01a237f2007b13b8110f05b519625492298208651884151603ba398313e5198405cc15a8185c01d7189c05e806a9093f0898093908da097b08970),
(0x22d5ab559d78f6f8126ef596ac80a55a99bf,0x841069b032a0971189508da0),
(0x95e26a014b568d19be0,0x98603b815b514922884115c14ce297a298505e8042e085c05a816a906a7084f01d71906189c096d07e2105312c22505236609810939097b08da089708980),
(0x4af13500a5ab468c,0x978045b07e1201b015905b51516285c02ae026216521492297c0884142e08b9015c197a21e316cb06a20828097d14191910098705052366098107e2193f08da096b0939097b08db089708960),
(0x95e26a014b56b7c28b5,0x42e097915052652097602ae115c144c197d10e9098806a20478167406cb04191910097b0939096b08960),
(0x4af13500a5ab5be1,0x29c057b2276127135c713a333a70189162e065211d2344838271505131e198905c5096d09880940096b08dc0939097b0),
(0x12bc052f1e346ef815a88b4,0xad04f925c00087334823a335fe069b1657080d044833b8182715b5150514af231e10d5285c01d7189c094008da08dc093908980),
(0x257d67c4d4029,0x492088415b502e213b8096e17f2269b163111a2307b186513ba3159142e050522c2282727e1018b010f0030044c10e9098b05e8085c05a816a9084f01d71906189c098a0988067b096d0939093f08da097b08dc0898089608970),
(0x95e028df02cdd5a8717,0x570058f17f0032a21a208411631069b07f203b81159142e05b5150524922827283307e1018b0030044c185c01d7189c08da08970895093f097b093908dc089808960),
(0xacf9a35eb2ad66ac89c737ef1e,0x4f9008730ad183005c0034e040033c12182067f0516269b15881841032a042d1657080d086515e514ce267b018b1940093f08da089508dc0),
(0x346cd69e399bfabe478091d17b,0x4cc05c9090e11e017f218091),
(0x257d67c4d5be0,0x1de01152255250a24ce186517f0032a223623610841185d069b098f08660837081f1667198e03b8182715b5150514af231e10d5215c10e925cd198d05e8085c05a816a90674084f01d71906189c027c281b1238298c08da0895089608dc093f09390940097b089708980),
(0x68d347ef85e32271,0x1bf009735cd13c611f01361018b1309282e04cc103d2281285d0478167406cb04191910081b1866062c196b089508dc093f089608da08980),
(0x4af3469a3f7c2f19,0x979042e05052827299106a20419197b09390896096b0)]
private def learned31 : Array (Nat × Nat) := #[
(0x12beb3e26a,0x29c057b2276127135c7183007e3111d0189162e00f628720525186614be015c14cc00e925cd15c5067b090e144c081f006b02ae039b165217e7199206cb06a203c214191990027c2238298c08da0896093f096b09400),
(0x4d7be1,0x30f001b1696131633f926a704a3304007ff06cb006b01891419191007f807e218641652180e08da0896096b0),
(0x45ab56b7c0d5c18c24f5afc8d6,0x2f0411314b14cc0224393f0),
(0x12bc4d757a18c235efc39bf,0x40d097e932936971819002003fa229b04c11013131637f50657080d07e2186415cc1030189c0994084f05e806a9041326a424a3356f31172040055727f805a81588145117e7180e08da08db08970896093f096b097b08980),
(0x95e26babd0c608dd9be,0x96f004622c2260d213b1095155c2174121d14af15b500ec03b80681080308071864189c0994084f05e806a9041325a816a420400939089608da096b0897097b0),
(0x4af135d5e86308d7,0x5be04c110e711d124e82067231635c009961657080d09970689011727e21864181c070d35e806a905c216f426a4204004a3393f08da0896097b096b0),
(0x257d67eaf4318,0x86505e515f3115c19951680199806a613f9204007f807e21864167b05b7089c099406a4299306a7089608da0),
(0x4af135d5f12b357f,0x606040d02ea15e506a428da0),
(0x12beb3f57a,0x3b400c006c9255c1095034e211a2432102e151625881865199a0833258b221d1492002924af10f705b507e300ec03b8025e267f25e40999041325e805a816a90674084f068106a42803045118071834086417e7169b180e089c0994099308da08dc096b097b089708db0),
(0x95f59f,0x72307f626cb199b089c099405b315cc181c080306a4270d399308da096b089608940),
(0x3d6c4d757d,0x42d072395ee181c070d35cc16a425b31803089c099408940896096b08da0),
(0x95e26b,0x2f0411314b16a611de022433f92998004005f3067f04e81424020e26a706c016cb0828099d084005b705ff189c069b1652181c07e21994080e07f806a4270d3864128e199c093f089608da096b08970),
(0x26a78f2cdf7c0f7a69d8c6127611838b2359afc8b5,0x5de05a5012006a60185202f26b603a3314b1238022430e91654085c01d7186a141131de05b7089c093f08da08980),
(0x12bde3d57cdf00c622f68d6,0x44007e300f6283025251087098b54be07e2099f04f910ad15c005f3040038720866115c11de0680199e06a204e8181c083115b7089c080d065704c115e8082804b810fa204006a703b1142d228e15fe044c07f21424020e267406cb099c0940093f08960897097b0),
(0x257bc7aaf99bf18c45ed1ae491,0x819032913fa215c1400397f51e315c216f4280d04c113b1142d228e199c067406cb05e808280238090e37f2199e093f097b08970),
(0x95ef1eabe6f8063117b,0x82703a3250510f31159265009a10238090e39a0051625fe07f2199e06a201e3180d0424020e267406cb099c093908da08970),
(0xf5b59be6fde324b5,0x7f0057001a20159142e0631062c18da093f097b0),
(0x4af78f55f37c0318,0x25507f004ce1361019d326d1827150519a301de1866062c169b09a20040099e06a205b7089c042d2424020e267406cb028e199c08dc0939093f089608970),
(0x257bc7aaf9be0,0x4ce025535cd17f00238203013610448018b126d182711de1505186609a3062c169b067f19a4042d25b70424089c028e199e06a2020e267406cb099c089808dc0939093f08970),
(0x4af59bef851ecf19,0x23809923448026d182715051159262c199e08dc0939093f0),
(0x12bde3d57c,0x23805cd098a238a05c9044c085c02ae0262165219a6026f1478191009a5067406cb06a2028e199c099e089608da096b08970),
(0x95ef1e,0x5a809061413141939a7099e0897096b08960),
(0x95f57d,0x5c9038a185c05cd122f010d05ee199c0238296d29a8099e08da0896096b097b0),
(0x4af,0x36107f018271255050514ce11de19a3032a25cd11152424098d089c050a2992185d07e7039b04e8120e267405e8081c06cb06a20828083119a9081b127c22382866096d2837081f19a8099e028e199c08dc0939089508da097b093f08970),
(0x24c,0x593093909aa0),
(0x55f2b3868d,0x83d05aa05700470004518760476007b10c202d408651653187302362805162b1841185a1631069b018b07f2010f0030090e05cd268008fc081b12270254138515e80828058f189c09101478267406cb08da097b089608dc089809aa089709390),
(0x2b51eb79bf34625649ae717,0x5aa0470083d142f0570054020451876007b1865123628611841163102380805169b0451047d17f2010f00300349144c1227089c091014760254138518da089608db0898093909aa097b0),
(0x9af5bcdf8a4de328f7,0x47005aa1876083d17f0142f05700540289c0910163108611805185a18da0),
(0x15a8f5bcdf9a309aef19,0x7b087614120045035b29ae02be1448186512380236262c180e18411227089c091014760254138518dc0896093f08da093909aa097b0),
(0x55f2b384d7,0x4802be196213a32238035b24a3140023481316080d0516281f067f05fe07f21809069b19af09ad01e31254138511e0258f189c09101478248a07e219ac029b13b1167406cb02f615e8082808da093f09aa097b089709390),
(0x19bf357b565ab6ad7,0x805065321320),
(0x2af959c,0x865007b323802362851180e184115b7287f15fd131028fc19b100c2111319b004ad15d009ac089c09101478267406cb0254138515e80828089608da09aa0939097b0)]
private def learned32 : Array (Nat × Nat) := #[
(0x2af99bf,0x462023802be06a402af042d00be17e21113090e329b151625bc168005b517f210f018fc085c069b165215fd01d71841089c032a091011e3167406cb02ca22f61254138515e8082809b208dc08da096b08db09aa089808950939097b08970),
(0x55f09aef18,0x31607ff0348218913a331d232be0566195a00be1516244c023807e213a702ae099418f7101b03b825b5185c0262165211e3167406cb02ca2254138515e8082809b209b308da096b08dc089609aa0939097b08970),
(0x157c26b9bdf7c2f5b,0x95a061712b7185313c6187610450566026f1254138515e8082809b209b4089508da096b093909aa097b0),
(0xabe135cdefbe1,0x47005aa1876043003c603280182101f09b5069a0031130920aa122704760254138515e808280631085a182e062c19b4096b08da08970898093f093909aa097b0),
(0x2af9be0,0x85c05b521d713b8089c02ca25e8082809b308da089809aa097b0),
(0x2af84d7,0x991027c2238244802be09b6180e19b40254138515e8082809b708dc08da093909aa097b0),
(0x2af8f19,0x3c6087f1853003d05c9221e26150202130920aa1281282e085a185d0254138515e8082809b209b709b8096b08da09aa08980939097b0),
(0x157c,0x21e05c905bc085c00f01262165219b9011319b809b206cb09aa08da096b08db0),
(0x159c,0x5ee09ba0),
(0x317,0x4070896096b09ba0),
(0x717,0x10d096b089609ba0),
(0x1be1,0x4190896096b09ba0),
(0x157e,0x423096b09ba0),
(0x11be,0x22f096b089609ba0),
(0xf1d,0x85c08da09c00),
(0xd5b,0x5c909bb09c10),
(0xd59,0x66709ba09c10),
(0xad6,0x21e09aa09c20),
(0x68d,0x5cd09bd09c40),
(0x157b,0x70d0724390627f6296b08da089609be09bf09ba0),
(0xb36,0x84f09c60),
(0xd36,0x6a909c60),
(0xf58,0x5a8089709c60),
(0x4d6,0x11309c309c60),
(0x4b5,0x13b09ab09bc09c70),
(0xad5,0x5e8097b09c80),
(0xf1e,0x41309ba096b09c90),
(0x6f7,0x41a096b09ba09c90),
(0x4d5,0x43f09cc09cb0),
(0x26b,0x6a408da09cd0),
(0x24e,0x254093909cf0),
(0x28,0x23809c509d00)]
private def learned33 : Array (Nat × Nat) := #[
(0x270,0x2be09ca09ce09d10),
(0x0,0x46208dc09cd09d209d30)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12,learned13,learned14,learned15,learned16,learned17,learned18,learned19,learned20,learned21,learned22,learned23,learned24,learned25,learned26,learned27,learned28,learned29,learned30,learned31,learned32,learned33]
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
private theorem block1458 : checkWindow 1458 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1522 : checkWindow 1522 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1586 : checkWindow 1586 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1650 : checkWindow 1650 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1714 : checkWindow 1714 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1778 : checkWindow 1778 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1842 : checkWindow 1842 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1906 : checkWindow 1906 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block1970 : checkWindow 1970 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2034 : checkWindow 2034 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2098 : checkWindow 2098 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2162 : checkWindow 2162 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2226 : checkWindow 2226 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2290 : checkWindow 2290 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2354 : checkWindow 2354 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2418 : checkWindow 2418 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block2482 : checkWindow 2482 34 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h1970 : i < 1970
  ·
    by_cases h1714 : i < 1714
    ·
      by_cases h1586 : i < 1586
      ·
        by_cases h1522 : i < 1522
        ·
          exact window_sound block1458 (by omega) (by omega)
        ·
          exact window_sound block1522 (by omega) (by omega)
      ·
        by_cases h1650 : i < 1650
        ·
          exact window_sound block1586 (by omega) (by omega)
        ·
          exact window_sound block1650 (by omega) (by omega)
    ·
      by_cases h1842 : i < 1842
      ·
        by_cases h1778 : i < 1778
        ·
          exact window_sound block1714 (by omega) (by omega)
        ·
          exact window_sound block1778 (by omega) (by omega)
      ·
        by_cases h1906 : i < 1906
        ·
          exact window_sound block1842 (by omega) (by omega)
        ·
          exact window_sound block1906 (by omega) (by omega)
  ·
    by_cases h2226 : i < 2226
    ·
      by_cases h2098 : i < 2098
      ·
        by_cases h2034 : i < 2034
        ·
          exact window_sound block1970 (by omega) (by omega)
        ·
          exact window_sound block2034 (by omega) (by omega)
      ·
        by_cases h2162 : i < 2162
        ·
          exact window_sound block2098 (by omega) (by omega)
        ·
          exact window_sound block2162 (by omega) (by omega)
    ·
      by_cases h2354 : i < 2354
      ·
        by_cases h2290 : i < 2290
        ·
          exact window_sound block2226 (by omega) (by omega)
        ·
          exact window_sound block2290 (by omega) (by omega)
      ·
        by_cases h2418 : i < 2418
        ·
          exact window_sound block2354 (by omega) (by omega)
        ·
          by_cases h2482 : i < 2482
          ·
            exact window_sound block2418 (by omega) (by omega)
          ·
            exact window_sound block2482 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)

end OMA.CupCapBranch
open OMA.CupCapBranch in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro g hp hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8 hyp9 hyp10
  apply anchored hp
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;> grind only
