import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1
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
  h 6 7 8 = true ∧ h 7 8 9 = false ∧ h 6 7 9 = false ∧ h 6 8 9 = false ∧ h 4 5 6 = true ∧ h 8 10 11 = false ∧ h 11 12 13 = false ∧ h 0 1 2 = false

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
  | 1 => [lit 7 8 9 false]
  | 2 => [lit 6 7 9 false]
  | 3 => [lit 6 8 9 false]
  | 4 => [lit 4 5 6 true]
  | 17 => [lit 8 10 11 false]
  | 18 => [lit 11 12 13 false]
  | 19 => [lit 0 1 2 false]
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

private def premiseCount : Nat := 3806
private def finalIndex : Nat := 7447
private def premiseWords : Array Nat := #[
0x1b4b7c5010eb7a5001db50cd0ecb3a7010f2984f1fb96a0e192d7ab010f69a4f1fdb284e001b2a690010ec8a10a93650001b90c810a9785010fb5caf1d2ea86e1973deb001b0ec4d01d4e42d150a764f1db9264e12a65610001b90a810eb785000172a6714d0f8af19537a70172ec62e016ea42d01fb72ed0196e42d01b94a6d,
0x14d2986f064a8c2f0e96d84f018c864d1b0e9c5018f73aaf0e94b84f1b513cf01d2e420e150f36700195084d01d9486d1b72ca0e01daa86d0017308a001b950c01fd752d000c842b0012a62918eb3a50001db5081f2ea60e1b96ea4e1aeb7c50042a900f1b970cae01b0ec2d01fb930d195b7f2f1fdb6a6e1f30a86e010ca84d,
0x1728bc50001d2a87001d4ec81490f86f196b3a90010ca42d1fa8420e1750facf1d9b1ecf001b2e6710d4b88f130cba9016a93a5001b8ec4d001db94a001972691b96a60e1909bc501f72420e1db29e7014d2764f1db9726e1b593d0f0c98ba4f16a8640e00190ea900174ea91db0a64e0195284d00172a4501b50c8d1fd7286e,
0x1b93061b097c5000175306197d3f0f0194e62d14d0764f1fd972ae14d2b88f10f2b46f0826540f1fd9728e191b5eaf1b917cb01b6ec64e106eb64f172cbc5014eb7a90000ca8461b2ec84e0012a4290c864e2f172bbc701db9680e01d0c42d12877a5010d53a8f1d72640e001972e6086a4e2f0150e62d01b70a8d1b92a64e,
0x1ae8bc501971bcf00012ec690194ec4d000864280eb89a4f000c620a001b2a891951bcb014d2964f196f3a7012ecbc7001b5084d1db73ecf1b96ea6e01d52e8d14d0b68f0012ca491750a64e10ea966f10ceb88f0150c62d10eb385010e9365001d5064d151b9cef0014a84919517ab01db6be9010cb3a700c48722f01fdb0cd,
0x152ecb00172a851daea84e14c656301b571caf001b97251fb2a80e16eb3c700ec6420e12ed7eb01db75ecf18d09a6f1516f88f170ebc901f74ea6e12ec420e1b68420e001750c5001b96c915197cef10f47a4f10f2ba8f1db9284e13173aef1512964f001daea80010ec2a15297a701db52a6e001b70a700130e650010e868,
0x12a77a5017093a7001db4e6d001b2a471fdb70ee1b72be701d93be7010d53a6f1752640e0012ea65151dbeef10f2966f1fdb6cae1db37e701fd7264e0c8e562f0150ec6d16e6ba50194f3a7001b2a86d01d972ed1b9d5f0f0eca724f130c96701fb9720e1db4ea4e14f6ba6f01b4ea6d191b7caf14eb7a701db2a60e10d2b84f,
0x19750b14ec563001b0e84d00ca820d1b72a64e1b73de90172b7e901fdb96ae170e7c501752864e12ecba501fdb6eae170e7a5001fdb72d130ea40e0012ea8901d974cd001b72c901db6a6d0e96b84f1d597f0f1b9d3f0f10ce966f0a8252101d92a84e1b66420e0ed2b48f172ec86e152b78100150e82d0a433610001b50c5,
0x151738af010e864d0016ea8b1516784f1308b650001728471b2ea40e14f8ba8f1092b64f001950e71b973cef12ed367014ed7cb0148cb86f0c42b6101b729c7001950c4d18d0ba8f1b713cf01496ba4f1b92864e0ed2744f001fdb2816cb3a700016a8690150ea4d151b9eef0ed87a4f1d2a864e10d95aaf0197042d0018c868,
0x128642d190b3a50152b7a9001972c4d001b72a71d72a84e000ca866150e9a4f0eb2744f10e9367010ca986f1752fa6f1b6eca6e00172cab18d6fa8f1497386f10f6ba8f17287a50001b30a7001f74a71d30a84e001db2e801b0ea8d1b9d7f4f18eb7c9014e736500194a62d1db13e7001950a4d001db72b08264c0f1d91beb0,
0x12a978700170a86d18d0ba6f16cb3a50130cb6901fd6a60e10db7caf0108642d001242071750ca6e001fd9471db6be7014ec9650001b6a89196dbcb014d8fcaf001d6a671db7240e01b4e64d001d970800152ec9194f3a5012eca64e1db96a4e190f7a9012ed7ab01aeb3c501daea80e0a86502f150e964f16a8620e0862ac10,
0x1fdb90d001fb527150f78b01db6864e0194e84d01f50ecd150e96700150a64d01fd0ecd1750864e174b3a701d9b7f4f174eba9014d6986f1d73beb00010a849172a640e000e8647172a840e0010842a197dbf2f00194ec801fdb2ad018ca84d14f2b64f14b69a4f0e72b44f1db7260e1b6c420e0150e42d01fdb28d1096d84f,
0x1fd74cd1296da4f01db0ecd0012e6290ed89a4f1092764f174cba90130e420e195b7caf0842b61014e77a5001db286d001b94c81512966f001f2ea7195b7cef01fd708d01fdb74d16ed3ab00012e6471b917cf01512f88f018ca64d1aecbc50001950c5170e9c700150ec4d17265a3010eb789001b9486d01d4842d010c620d,
0x1db7284e0150c82d1072964f014ea62d1fb6a84e016ea86d18f71aaf00152e8a1d72ecae0e92b44f0e8a522f195b7d0f082a4c0f0150c42d1f28420e062a4c0f1b975d2f19729a500194ca8d000a864601d50c8d1092b46f188eba6f001d75270e42b210001952e80cb6fa4f1750ea0e0c6a4e2f1fdaa64e14e8b650001db727,
0x10d93caf1f72a60e0148620d0150ec8d0172642d0190ea8d10a936701b94e84e10d2966f14e936700150ec0d10e97a701fdaa80e086c502f191b7cef00190ea810d2b66f1b96a64e1db13e90001750a71e86420e1fb2420e19537eb014f7388f000ca84801952c4d10f6b84f001d2e87000a42091fd30cae1d2ec86e14d27a4f,
0x1956faaf01b8ec6d1b537e900ea97a7000152e8814e978701b96a86e10d2984f1d597eef01db8c8d0ed738af18e97c501daf3e700194e64d1b74ecae0019730800192a4718d29a6f062cb00f062a8c0f10ca764f000c642818ecba701f2a864e0196642d1db2640e0012ea491f2ec64e001b92a9001d50e714a9bc5008264e0f,
0x1712ba8f00130e450a8656301b6f3c7014f6b88f1b9750ae01db70cd001daec8001b95050c95384f01fdb88d0194c82d0ea978500196ec2d1b94c86e12ed7a7001d9748d001b308701d8ca8d0190e42d12ea862e1750e64e01b52c8d1d9b5f0f1b973d10000e842a000ea8690196e64d0012ec6501950a8d1496d84f1730ea4e,
0x150e64d1b6a860e0016a84714f2ba8f14f93a6f1686420e1d5b7f2f130a820e1b56dc8f0196a86d00172e471517386f194d7ab010c736501092b44f0019752b1b974c6e0ec292100a8778101b1d9eef0196ea4d1d72a64e04286c0f001d2e67196bbc501094d86f1509365010f2ba6f0ec692500012a4091516ba8f12ca420e,
0x1b6ec84e001b96e91b195cef1712ba4f0c6a8e4f14f93caf191b5eef1fb96a4e0019530c0012e4291fb72a0e12ed56b00006420900196ea814f0b68f0e94ba4f010e820d170cba501ca6420e000a642a0cb73a4f14c736501506562f1b0d7cb001970c6d16ec7c5000170e690012a6470012a84b1b750cae14f738af0ea93670,
0x1750a51fd2a60e0ea8521010d4faaf197b3f0f01fdb70d19513a701fb7286e130a620e1916fa8f0010ea4901db2e8d01d94ecd1d2a420e001972c8001fdb6701b90ecd0c6e904f12ec5a300190c42d01b5086d12ecf6b001db0c2d1d2a640e1db72a0e1b297c5010d8faaf1fdb686e1db94a6e1d750cae18ecba501db94cae,
0x1750e86e19173aef1b52dc8f1728ba70001b94e61db0ea6e14d2ba6f01b4a86d12e6b65010eb3a501d5b3eef15129a4f0194e42d001fdb87001b7287001b72661fb2a84e086eb04f00190eca1f2ea40e10d27a4f0a70944f19513a90001b96c5001fdb2915173aef01b5062d1db73f0f10ceb64f1d30e84e001daa871fdb280e,
0x152eab1308420e001b94c51aeb3c9015197eef00172645000c64290cb7384f018ea84d10f53a8f01b52e8d1fdb260e042cb00f1b96ea8e1d28420e14d7388f0196e82d1308b47017507a4f0e4292100010ca881966420e12a778501d9b7f2f01aea42d1daf3e90000ec849014c620d0ed2b68f16a65a301b70a84e00175308,
0xeb2966f010c864d042a700f172a9c501730a86e010ec64d12ec9c5010a73a5010d6784f18d51caf1286ba501d70ea4e0014eca70ea736100012ec89130d78b016d0faaf00ca862d12e656301b973c700017264910d6faaf0eca522f0197086d01f974ed1b74c86e0150ec2d0150ea6d0c90f86f01fdb6cd1072d64f1497186f,
0x1fdb680e1db57e900012a84c014ca62d01aca42d0c70944f14f73aaf01f90c8d1d5b9eaf172ea40e001b4ec81b937c7000194ea80010e86a0c951a6f00150c681d6ec64e01972e8d0a625210010ea60d0c95386f170f3c501fd6864e00e8642d1f2a860e14f2764f1d97be9014ec76501db74eae1f2ea80e1db17eb01b28420e,
0x1db93eef014c842d16a85a30195dbf2f014e820d1492764f16f2ba6f19173acf17513ab0001d8ec81b97086e01fdb6ed1b2a9c701db93f1014d0b66f19513af01b9d7f2f1d72be700ea692501aed7cb010d2784f1db2420e1b97280e10d29a4f1f2ec84e1fdb72ae1b90e84e10f93aaf1db6ecae195b1ccf01db6c8d12eca20e,
0x18d53aaf00130a6500150c6619713a90001b0e8901fb90cd1db9720e10cb3a50151b3cef1b5d7f2f0c26520f1086522f1db95eef1fd7260e00c8620d014c864d174c420e1b2a640e000ca64a00194eaa0ec4b2100016ea8c1d72be9001d4c62d0012ec6701f974cd16a93a70001950cc0ed2b44f001f30e70ed93aaf14eb7890,
0x18ea88001d2a670ea536101db53f0f1b52fc8f001b0eca19537e7012ed36b001b0e42d170f3ab00016ea69170e9a501512b84f0a4272100012c6451b30a64e1b973d0f150cb6501b0f7cb000150e86172bbe900e42721018971a6f001db96b01b92c8d0ed4b84f1b2a820e0a864e2f17593d0f0cb53a6f10ce764f010e842d,
0x150ecc108eb86f01970c2d1492b64f0152e84d130c9c70130c864e0ec978501f72a80e18f2ba8f191dbeaf1d6a420e10cb3670152bbc501750a84e01db706d14d738af1b30a84e130a860e01db948d01b9264d10cb365018ed7cb001b5082d195b7eef1512b68f0ec8724f1b97284e0eca922f192b7a70001b6a471db4a84e,
0x1db928d0e433610172eca6e14a936501b26420e001b52a912e8620e1728be70001952e601f9508d1b0f3c7001952a8d172c864e0017530b1d917eb010d2ba8f0643361010d93aaf14fb7caf192bbc900ec6b25012a93650150eb68f00ea642d0c6a542f10ce946f010ec62d01b50c6d0ec6320f000ea849174c620e,
0x16f27a4f12ec76501092d64f01d8a86d0a42761012ea864e1daa420e190f3a501ad71caf1728420e1fb2640e01f90ecd14873650001b0ea80ed6984f1516984f01d8ec8d16a7bc5001b9506d14d0966f17513cf00010ca680ec97870010c642d1fd72a6e172b7a701b4f3cb01b173cef000a864c16d0fa8f16e93a701b96a80e,
0xea8523001b6a86d1d6d3eb0000c842814f93aaf0010ea8a17269a50010ec86d172a9e7010ea927001d8ea6d0152a42d001db908001b6c8c14ea967001b0ea6d014ca64d1fd2a80e10c9387010e8b25014f2964f01fdb8cd14f69a6f1ad8fcaf10f2964f0a94f84f16ed3cb01fdb972e130a420e01fd948d1d953f101b90e64e,
0x14ceb86f0010e866170cba901d5b9ecf1b92a86e12ecb6901752420e10a93a500190c62d010ea84d10e8523012ecb6701f26420e018c642d1d2eca0e1496b84f172ec84e194d3ab018fb7caf150e9650014ca86d19773b0f01b4e82d0cb53a4f0150a82d01d94c6d10f6984f00194e880010c86618d0faaf148cb66f1d1b9eef,
0x1aea64d01fd508d0ecb36701f2ea86e1d6f3eb0001d3087016ca84d001d53080ec8522f1d6a840e01974a6d190d3ab001fb308d1fd7280e018e842d1fdb6a4e0c8a522f0c8eb06f1750c64e1b2ea84e0190ea6d0ec2521010c8b2701b96ecae12a57810001b6429001d52e8130c76500010e42a1db950ae16eb3c501d97beb0,
0x172a86d0c90744f12ec9a70172bbc5014ed78b0001b94a90e63361012e8ba7001b70ecd18d0fa6f1db6ea4e150d36b01750faaf10f2986f0c90b44f01b0ea4d01db6ecd12a656300197084d174ea86e130d7ab0001d72870014ecab12ec945014eb7a500010c42a0a8652300196ea6d18eb3a9001d952ed0195042d00130ecc,
0x842ae101b972ece19537e901fd72a4e14ea9650001950c8014ca84d1d713ef01db53eef0012a847084272101b96842e130cba701fdb960e1967bc5001f950cd1db9686e00196ea71b96fccf01b4e84d001b96a9001b90ab14ca986f001b95271fd96a6e001b70e7000a8647196b3a5001db94cd1951bcf01512d68f0150820d,
0x1b508a10ca926f19693a50010eca8d10c6522f0a8e502f000ca42c0c86502f0ec6b210190e9a5012ed78700e625210197b1ccf0ed49a4f10e6925001db086d00190ecc1092b66f014ea84d150cb6701092d86f00173067190f7ab010f6784f01952c2d01b6ec6d10d7388f1956fa8f1d2ea80e12ecba700197486d148ed86f,
0x1d2ea64e00ca620d01fd96cd001fdb88000ca84a195afc8f1db2a80e150cb68f001b4eca0190a84d01db6ead0150ca8d1d2ea84e001b97470e6a922f01950ecd0c90b64f1b56fc8f064296101b2d7cb010d2b46f1b970e6e0ea9365012a8640e1094b86f18a9bc501d2e864e0ea47210196eba901fdb2a0e17127a4f0016a429,
0x1748ba7010e73a50174a864e01fb92ed001db72614cb36700014eca90eca924f1d51beb0001b730c0e6a924f14f2784f1b72bc9010d6f8af1fb72a6e001b94a61f2a640e014ea42d10d6b84f196b3a701b90ea8e1fb30cae1d6eca6e1f72a64e001b950810a97a501c86420e1db9286e001db707195d7eef10fb7caf01fdb08d,
0xec7365000172a4b0195264d001684291712ba6f1b537c9010f538af01b6ea8d172cbc9006428a1001b70a4d150d36900188642d0150ea8d1db0ea8e001b74880012e64b1fb2ecae1db96a8e1d30ea6e195dbf0f0010c86a001972a7150f38b001950a6d172cbc701fd2a84e172dbeb001b52c4d10d2b44f1b972a4e16ecba50,
0x10a6925014f2b88f18951a6f1b0b7c900196ec6d1fdb720e18eb7a9000150866010e860d0196a84d001973060e86b650001d94e70eb93a4f174e864e1b9d3ecf0018ca88194f7cb010ca924f16d0986f1b97242e01972e4d17529a6f1b573cef001b90cc000eca8510e77a5018db1caf194eba901db9724e01d8ea8d0ec93a50,
0x19748a1b16fc8f0c90f44f0c90b46f0ed2784f1970ba90000ea86b1d2ec64e14d718af1092ba6f14d2b86f1fb7240e01b52a4d01b50a8d1b8ea64e1750c84e10b6784f1306420e1b973e9001b7284d0872b44f1b97260e0148642d00152a49170eba901b6b3c5018d2ba8f0016ea4a1fd2a40e018ca86d001972891512b88f,
0x1db57f30001aa8471fb72cae16e93a5001b8ea6d001730e7001b928a12a6965001fdaa8d16ecbc701fd6a84e174a840e12ec965012ed789001d92e6d1b72a80e151d3eef1db53ef0174e620e0ec652301b97df3016eb3a501890ba6f108a562f1f6a420e01d4c42d14cb3870001fd74801db6c6d0010ea860642b2101d74ea8e,
0xca642d01d0ec8d0ea97870124378101d6eca4e10f4784f1ea6420e01db0c4d1daeca4e01fdb52d10a73650042c900f0017264b0016a647148eb86f018ea42d172a9a7001b9086d1496da4f001b9669001974e61730a84e18a97c50001d8ea81da6420e0016eca7001f2e670019730c16d2ba8f150cf6b01fd7240e001daea7,
0x130a891daa864e01fb948d0a8656100012c64710f2944f1fdaa84e0010a82a1db6ea6e1730c86e18fb3c8f0014a8471d6ec84e0012eca91d72a60e0150862d1752a80e01b0842d1b957d301975bd30130e620e10f4984f14eb36501fda864e0196e84d0a8256100190e64d0190ca8d15277a50001db0c800192ec910f6b88f,
0x1b748a14d29a6f150d7ab01fdb724e01d0ec6d001fd9480ea93a701d913ef01fb7280e10e652301b30e84e16ebbc700eca725014db7caf0014ea6a00172a681b571ccf19517af0001728491b0f3e701db92a6e0cb0f46f1916da8f174b3a501b573d0f130c9a7010c9787014e69650001b952b1b96a40e000a842b0eb2764f,
0x10e97870001d97291b74e84e1d8eca4e1db96eae18a93a501b6a420e1b2a620e1b70ca6e00150ec800172a6516f2ba8f01fd0c8d0197462d0c70964f1fb9726e1516da4f00ca842d130c7a5001f94c8d01972c6d1db13eb001db4a8d16a6420e1fdb966e0012e6491b70e84e172dbcb0001952a91516b88f10f95aaf130ea84e,
0x1d4ea81752ba6f0012a8690a72562f12a69a50197abc8f00150ea70017286700174ea7001d9308197dbf0f172a420e14d2b68f1b2ea60e1490f66f014c642d1fb72a4e192b7a5012ea420e1b2e864e174d3ab01d537e701092562f00190ec81db95f0f01b8ec8d1db93ef01fdb2a4e151b7cef1952da8f1db2be901b2bde70,
0x1b750eae1956ba8f000e862a10d5388f1d70e84e130e864e01b52c6d1b973e701f30ea6e1d2a840e1492ba4f1512ba4f01b5286d1db37eb019573aaf1750ea4e001950ca001db30601d50a8d1fdb2a6e0e92d44f1d2eca4e10d2ba6f190f3a900188620d01f74ecd152d7eb0130a864e14ecb67012ea820e1b74ea8e001b2a65,
0x195b7d2f14c936501492f86f001d2a471b6f3c9001fb50cd0150a84d0c6e502f000c642a1b957cb00e8a724f14f6984f0197264d000842070010a86c1d973eb000172e8714ca9a6f001b2ec912eca40e1527785000130ca514f0b66f000ea84b1db0a84e0010e84812ea640e1b937e70148ed66f1fd2640e1b973cb0001b9308,
0x1970ca01db6e8d16eb3a701fdaa40e14c9787010c93a7000170ea91b537e70001b72ea172ea64e014ea86d00172eab1b537eb01fd2a64e1973be7010f29a4f0010864b174ea84e172a864e0a625610016e842d1db972ae14d6b86f10a736100842ac10001faa87000ca62a18c93a500170ea6d10eb36701750ea6e001fb727,
0x195d3eef14d6f8af1096da4f14b6784f018c842d01fb70cd0012ea6701b0e62d062a540f1087365010a93a7010f89a4f1752a60e1db53f10150eb64f0190e62d1b972a0e1b16fccf1b74ea4e1b153cef1d6a640e1b96864e0e86522f14b6f86f0c86523016a93c5001d8c86d10f2b48f1d195eaf01b8c86d00172a87001b6ea7,
0x12a8967019733ab0014e864d1db6a84e01db4e8d001f2a671512d64f195b3cef1b96bc70195d7f2f106eb62f196eba5001fd8e8d1094f86f00152a47001b726714f69a4f00150cab1b0f3c500e86b2501508b670150736501b73de7000172ca701b4ea4d001750870190a86d1752ecae01aea86d0014a86b0194c86d0eb4784f,
0x12ed7c901d74ecae1f66420e14f27a4f1b537c70001750e71b72620e01b72e6d18a97a501752ba4f001750a90ed538af01fdb4ed1b5d7eaf10f2b64f0a953a4f010ec20d1516fa8f00152a69150f3ab01096b84f12ec9e700e87365016ecba7000150c8a0010c8681b16fcaf1b517cb00a8e542f00150a881fb2a40e18d75aaf,
0x1fd7284e001f726714fb7c8f0014e86c1db97f5001b4ec6d1516d88f10a85230196d3ab00010c6480ec8722f10d4f88f172ea86e0c70b44f0012a649170e9a700ed5388f014e642d01b9482d1f750eae001f30a70014ec6a1b513c900c90fa6f1b6a620e10a53610152b78901b73bcb000172ec917529a4f01d970ad01db52ed,
0x1b74ea6e0a973a4f1d73be900c28720f190f3ab0151d9eef1ae97c5016d0b86f197b3cef086e502f12ecbe9014e97a501db73eb0190eba901fd6ecae151b9eaf12ecb4501b72be900010ea6810c93a501b973ccf1fd72a8e01b90c8d1b52ecae00172a890190ec4d19513a50001b94ca001db74816d07a4f1750ca4e001b2e88,
0x1b70eb1b195caf1b513c7000194ecc01daca8d195b1caf18d71a6f1097386f17285a3010f49a4f00172e671fb6a80e172ddeb014b0f66f000a642c1d937e90130ea60e0010ea48001b72a81db2a40e1f72ecae0010864701db748d1b513c5010c85230000eca65000ea86a10ea925010d6984f14eb7c70000ea8480010e86c,
0x1aa6420e195dbecf001db9471d93beb017093a50001fd9671950facf1296d84f195b7f0f19153cef12a978501b5d9eef06437810086252101b70ea4e1db92a8e18d2ba6f0012ec4701b6ea4d000ca82a0428700f010c842d000ea867001f72a71d93be901b513cb001b90a8d1fdb240e014e842d10ca562f000a86451916faaf,
0x1950e9000a8625197dbecf0012eca7001b926901b4c42d000c864b150b367014f6784f01fdb50d196d3a501b96420e152b7c7014e876500006420700174c8501f5086d01952a6d152d7ab00010ec4a172ea80e10f2b66f14d2b66f172ec64e192d7eb01b973f0f0010ea4515297a50000ea6461b193caf1fb972ae01f50c8d,
0x14f2966f0015264701db72ed10c936501b6f3e90001db527001db3080010a6471fb2a86e150eb67000170e67001b72ab10f73aaf00166429001b2a851952ecae1aeb7c7016a73a501d957f3001b9082d1746420e1fdb8eae1b72a60e151dbeaf01d94e6d1db952ae191b5cef0010ec6810d2562f01fdb94d172a7c5014d2ba8f,
0x1973beb0000ec86b1b953cef01b9286d1512ba8f14f6ba8f18eb3a7001fdaecd001b50e71d2ea40e1ae93c5012a8420e18d6ba8f1b92a84e1db7280e0012e867018c820d18d6faaf001d95271fdb6a0e12e6420e18dafcaf1b972a6e16edbcb00000001214a978501b0f3eb01b0b7c7010d73aaf18e97a501db97e90196f3a50,
0x1db8ea4e0014ec8c174eca0e170f3a50170f3a701750bc900014ec8a0c684e2f1b72ecae00ca864d172e864e10f2946f00172ec70628500f1b713ef0174a860e1b952a6e0010ea66174ec86e08433610172a860e01d96ecd0010ec6a1db2a64e01d74ecd150c96701b974e8e001752a90010a42a19513cf000196a471b937eb0,
0x14eb3670106c562f0e6a542f151d9eaf17493a7001fb8ecd0019752a130cbc900e8a542f1512d66f1fd8ea4e0012864500170ca5150d36500ed2b84f1db0ea4e10f6b86f18eb7a7010d2b64f001d2ea714d2966f1d9b7eef192bbc500016c6471db96a6e130ea86e016c842d0153086d1db97eb01b97de90001db26701fd8ecd,
0xa642b0008420917493a501086523001ae842d01974c8d14d0b88f1f6a840e10e97a500108620d001730ab1fd9726e0c6eb04f001b9689018ca42d14f29a4f1db30cae0010c84814d6ba4f1b28620e01d94c8d0010ea8c0ed8ba4f188eda6f12c6420e001aa429001b0ec80196a64d01952c8d001b2a8701970a6d1b92a80e,
0x10d2764f001b0ecc10d2946f0ec9367014f97caf062a500f01b0e86d000e8649000ea6451d9b3f0f014ea64d12ea620e1b973cf0150a964f0196c86d18eb7a50172bde901b953d1001b3042d1094ba6f0150a42d1496d86f001750651529787001952a4d172eca2e01970ecd12ec9c701492b86f12ed7c7001fdb2ed1fb2a60e,
0x194fbcb014ceba8f0012a86701fd72ed01d4e86d1b0e9c700012ea4504286e0f0170ec4d1db6a40e0c92744f00150c6a10d67a4f0a65361001f94ecd1d9b7ecf15197eaf12ec862e10a872501f2e864e12ed7cb0192bbc7001b92a4d18ebbc5000150e88190d7ab014f6986f0e84b2101b2b7c901aa93c50130a840e19737ab0,
0x197064d001b0e690150c84d1db57eb00010ec661db72a6e001b95251fdb664e01b0a84d14d0b64f1fdb728e14eb785010db3caf19153aef1512764f01d94a8d1b08bc5014b7388f190e9a7001952e8d01db2a4d19573cef1314f88f001970a710f67a4f0c6e562f10f69a6f1db52a4e170d3a701d6a864e0015084a16ecbc90,
0x16ebbc9014e77850000c8426170f3eb01db6a80e001d30e701b50ecd174f3a500150a86d1508b650001974a80190e84d14dafcaf10d53aaf0e6a522f1752a40e01b72a8d150f7ab001b0a86d0010a64b14d0964f1d973f1014fb3c8f0016ea4718ceba8f001b2a6701fb74cd1b70e86e0008642a00130a691d750eae01970c4d,
0x152b7c50014a642d191afc8f1db9684e12a97a70191d5eef10eb78701b74864e130e640e001286471529785001b8ea8d00150eca1062521014ed36701db2a84e0197286d1d72ca0e1f30ea8e0190e82d1d74ea6e10ca966f1fdb2a8e1d9b3eef0016a867042a8c0f01fdb30d14c938701b2a864e1fb96cae001975271f750cae,
0x1b937e9018d0fa8f1512984f086a4c2f01b4ec2d152a765018f4ba8f15197caf14e97c5010c652300152a82d0016ec870ed2b66f1b4f3c501fb7284e000e864b001b70ca175dbf2f0c96b84f150f36900194ec2d10ce964f1fd6a80e010e862d0ec6522f01d92e8d01974c6d001974ca12ea840e0014ea491d973ef0042a740f,
0xe64b2100c8e542f150fbcb014d71aaf1f2ea84e196fdeb010ca522f152d78b001b9530d0ed47a4f14d7386f042a940f01b8ca8d001db6a7001b72491f6a860e1972ba700170a84d0008620a01d90ecd086eb44f1b6f3eb00010c86c01d8e86d19537cb01b2a840e130ebe9010d2b68f001950a819571acf1b56fccf00190e88,
0x1f2e870c68522f0a8e704f12e85a300c973a4f1516facf0a8536101b2b7c5014d6b88f0014ec861d26420e1d6f3e7001d90c8d0c86b6500194ea4d191afcaf0016e64719713a70130a640e1912da8f001aa647172a820e1a86420e192b7c701f2eca6e10f53aaf130cb4901db6420e1d70e86e1b9750ce1db750ee10eb3690,
0x1d9708d001b94e90016a86b1fb6a40e0e98ba4f10d69a4f01fd70cd10eb36500018a64701974a8d108eb46f1b9d7eaf010ec80d195dbeaf14f2984f0170ca8d174ea80e01b2842d01fb8c8d01b92e8d001b952908624a101b9d7ecf18d53a8f170eba7014ce964f14f0764f1092b86f00150ea51fdb264e12eca60e18d71a8f,
0x1fd974d01b52a8d0014c82a001b97271750e84e174ec64e1d6f3e90001f974815193aaf14b7386f1b937c901b537cb001b92a8d0012ea851b2e420e18ce9a6f000ec86501b72e8d10d4986f1b97240e1d72420e12ec620e01b74ecd10f6986f01b94c6d170f3c7001db8ecd0130842d152b7870172ea60e16ecba90001db705,
0x1fd908d0a65781017073a501972ba5017473a5000192647174a640e150f3650014ea82d1b9d7eef0150e84d1b6a840e001953080194862d0194c42d1db72a8e0194ec8d0194c62d010e620d01b94c8d01fdac8d15193cef000eca47086a502f1d97bf3000174a651b28bc5001db2e6d16c93c501b957f300190a42d1d72a80e,
0x10eb3a701fb6ecae1b974c8e12ec9a50064cb02f12e6b45010ceb46f1f2eca0e001930e701f96ecd12ec7450000ec6251db93f0f001d9748192b7c50001b97290019508a1fd6420e12e8b670150e966f150f56b0000ea8471973be90010ea42d1db69e701b97deb000150e660c6a502f1d537e9010a936100010ec860e873a50,
0x12ec871f74ecae0c96ba4f0ea65210001b6a6701db74ad1fca864e001b8ea7108ed46f001d6a8710eb7a7010e6b25001b52c2d001b72891d66420e000ea6470012a8491b90ea6e001950e5001b952818e93a5014c8b6701aed3cb01daea64e01d90c6d001b908a1fb6a60e1db37e900a8736101fb9728e0a90f46f1db9664e,
0x15169a4f16d09a4f00130c6701d9308d14ce986f001750c701db6a8d1b970a4e19537ab0001b72691db9728e000ec84716ec9a5014ceb68f00150a8610b93a6f001752e6170f3a9001b5064d18d73aaf001d6ea70c8736501b30ea4e0012ca651db0e84e0c42b21001fd4ecd1d6a620e000864260ec8b25001b4a84d1b5d9f0f,
0x1b8c82d1748420e00170ecc1516faaf1d9b7f0f174f3a701516f8cf01b0ec6d001b94e5106ed62f1da8420e106e962f195afcaf1b72a84e172c620e14d0f6af0014e868001b72a9016ca86d12e65a3010ea964f0012ea091b753d10000ea42a001b74a7000a864b0e8a722f14d8faaf0190ea4d01db950d14d6f88f0194e86d,
0x197082d1d90e64e00130c4500150ea91b2a9c50001264291b0f3c900190ec6d12a97a501b96a84e130cba501096ba4f0ea8725014a856301730ea8e14d6fa8f0872562f0194ea8d01d9706d01db752d00000002001db9271b96a42e0ec7785010953a6f0ec272101d30ea8e10e872500ec936501730864e001486470cb5384f,
0x16f29a4f14f0966f0a70542f150d78b001b92e6d1db73e901b8eca6e1728620e16eb3a9014ceb66f01d9086d1fdb968e16ec7a500eca722f196f3ab01fb7260e14e97a70062c500f17509a4f0a87365018ca9a6f00195289064292100012a6451b974eae01d950cd0016a609001b30670196ec8d001d7267191d5eaf1b729e70,
0x170e8516e8bc501b913cb001fd4c8d001f6a871b950e6e0012a64b148eb66f0197464d170b3a501750ea2e086cb02f151738ef12ec820e1d70e64e00108649001b92a8150ed68f104292100ec87250001b752710d538af1b97de701b9d3eef001b0ea91f2a420e1db2a86e1971bcb01b92ecae1730e84e1750ba6f00174ca5,
0x16c93a501b6eca4e01fb908d1b950eae1b972a8e192a9a500eca721014c93670152d7cb0018ea64d01952e6d01952c6d19153aaf1492d66f010ec82d172c420e12ed7e900c95186f0016a64b1b713cb00017260914d93a8f1b6ea64e1f750e8e0ea97a5010d2b48f1d5b9f0f01b9502d1db9df701929bc5000150868000ca80a,
0x152842d1db9750e0012a64c000ca86a1d72a40e108eb44f1b6f3e701db57e700152a64d01b4e62d19713cf000172647130ea64e18f53aaf0193086d000c862a08437810086e542f086ed04f1db90eae1db2ecae1726420e001db7081712da4f130c7c50170e7a4f1fdb0a4e0152a86d18e8ba501973bcb01db97e7001950c8d,
0xec2b21001db90ad001d2ca7174ea40e1b73deb01b973eb0000c86491308b45001950c2d1db9660e14d2784f148eba6f12ecd6b001db930d001750e5150d36701b0a9c500196ca8d000ec869001db6e7197dbeaf14f93c8f0150c86d01972c8d01fd90cd01f5042d0190a64d010ec84d0192e86d19517a9001fdb26d000a8429,
0x1b517cf01b96bc901072562f12edbe7010d5386f188cba6f1b975f2f18ecba901492b84f000ea62a12e8563017129a6f0642b6101492b66f00194eca1b70e64e18d51a8f14ec967019753b1012ecba9016d0b88f001b50eb01fb4ecd000ec64b1db2be70016c642d01f50c6d10a938500ecb78100197482d1f2eca4e1973bc90,
0xea84a1b72a86e16e9bc5018cb3a501b4d7cb0000c820a0cb6f84f1b193cef00190ea71b97264e1faa420e001b948a0152a84d10d2b88f18ed7ab018d4faaf12ed567001b0e64d1752a84e12c8420e01dae86d1fdb640e0a86420e001b74ca18ea7a50010c862d15127a4f16ea7a5001db708d0194a42d1db73f1001b0ec8d,
0x1faa864e001d74a71072b64f01972a6d174a420e001fdb6801fb52ed016ea64d195b3d0f1b0b3c701d952a4e1294f86f1fd2ecae10f2b88f1f74ea4e00172a4614e9365016e65a300c8e502f12a87650001b6e6910b6984f01b4ec4d1fd92cae01b4ec8d1aa97c50151b9caf16a87a50150b365001fb508d194cba9001974ecd,
0x1b30e7018c620d086a2c0f0c90f46f01b0a62d001b96e5190f7cb001b952ed00150a8c0190ec8d010c820d1b0ebc901d973f0f150b36900194ea6d1db75eaf1fdb92ae1916ba8f1db7264e1b6d3cb001d50c6d0a96fa4f001f6a670150e86d10e9785001db952d01b4ca8d062a4e0f0ed2b46f000a6426174ea64e01fdb92d,
0x1b8e86d1936fa8f10ceb48f0150c20d10c6b2500c86b25001db0c8d1286b4501b969c7016ceba8f194f3ab0086cb04f0cae764f0170ec8d01b5042d010ca62d1b973caf01b6ec8d18d4ba8f01d50ecd0cb93a4f0190c82d000eca29001724290195062d12a77810001db728108e764f0a6e904f1095386f1fd72cae1d195eef,
0x1b950cae082a6c0f19317af00ecb365014f93a8f1db94a4e10b2966f1b937cb01b730cae1b2eca4e001d50c80ed6784f0196ea8d1286b6500172a64d0194842d1fb6420e010e642d0014ca8812ec563014d0b86f001972e8152b7c9014db3caf192a7a50084a6c2f01fd730d019752ed18ec9a50001d30a71092b84f001db2a7,
0x1d70ea6e17129a4f195b3eef1acb3c50191b5caf001f3087001530e7001750891512b66f01fd950d1750ca0e010ca86d10ca762f014ca82d12e8b47010f2b86f1db97f300ed4784f0012ea87000a42071b8f7cb019573aef151b7ccf10e73650001b94a701950c6d01fd92ed1b6ea84e1b6a864e1b72420e1956facf0e86b210,
0x111496f86f001b90e519713ab001d70ecd170f3e70172e420e1d92ecae01dac86d1fdb684e12ecbc901fdb94ee001b97051b970eae00c8642d15193caf1287785012ec7c5001db486d19537c900a85781014eb36900010ea4701db74cd1892fa6f0016a849000ea6490012ec4501d8ec6d0150842d001b2ec71db70a4e,
0x10ca82d1b8ec64e1b97508e1752a86e1f72a40e001970a60ed53aaf195afccf1f68420e14d6b84f010ea64d12a65a3012ecfab006284c0f12ea860e001752eb01b52a6d01b6c86d15167a4f1b4f7cb0001aa867000eca6912ecb4701d97be7019729a701b1d9eaf0010a84714f2b66f1db73e700ed6b84f0c8e704f001b52e8,
0xeca671b6a640e001b97071db4ecae1706ba501d5b3f0f1d2eca6e1065361010f2784f0197062d01b0e82d0c97186f0642ac10001b90e7196b7a701b0f3cb0172eca4e0014e62a196a7a5000128429175d9f0f01d50c2d12edbc90172b7a9010d4f8af1b72bc7010cb385000172a69001b9745042eb00f01b950cd0ea87210,
0x1b94ecd14f0964f0016ecab01b4c86d000000040826500f172eca0e1512784f1aeb3c701d975f2f000a64291db92a4e1d30a86e108a522f01d0a86d194b3a501b56fcaf0ed2964f0010c82a01db730d01f9748d14ed36b014f0b88f001db96900196ec80e92b84f0018a84714d0f88f10ca964f0ec8b210001b90a61d72620e,
0xa8778500195086d1fb6a64e1b30ea8e1286420e12e8b65014d0fa8f01fdb4cd1aea9c501db6a64e001b6ea901fd8c8d14ea966f12ec842e1b593cef130c9e700a86522f0014a6470c94ba4f01b8a86d10ea926f1db950ee001db4a710f8ba8f10f27a4f01db92ed1d70ea8e0190862d1db96a0e1894fa6f1b0ebc701d573f0f,
0x1092d84f000eca0914ea986f10f2744f0195082d001b6a8714ecb6500ecb78701b2eca6e1d68420e10d2964f1ea8420e16873a5010d738af174ec84e001b7507170f3cb00196c82d1b72a40e00170eca1516d84f12ed7e70000ec84b10ceb66f12ecb610000eca451b2ea80e1973bc701d1b9eaf01fdb8ed1fdaecae1b2bde90,
0x1b0ca8d1b2ea86e1f74ea8e0010a869150a966f16a8420e1b971caf1b2d7eb01b913cf00cb73a6f14ceb88f001db94801fd50cd1aeb7c90151afccf10e8b27018d71aaf001b6ec714d29a4f01db50ad126578101f2ec86e01b4ea8d150eb6900c8eb04f0014ec6b1fdb2cae1496b86f1092ba4f194f7ab01b0a7c50001972a9,
0xc94f86f00196eca01daec6d1d937eb01f2ea64e1042721016cb3c5014d7188f01db4ecd01b90c2d0a90744f001faa67190b3a9019537c7018fb3caf1b973eef18ceba6f001b752b1750ea8e1b973c90001972a801f9746d14e6b65010f2764f001730a71b2a9e701db13ef014a77850150f7cb00ed4ba4f01d94e8d0196c42d,
0x1b953cf00ecb361008264a0f195d3f0f00172a8a1db8ecae0014ea8c1b30ea6e018ca82d1db72cae1b957c700012a86c001d508810f738af1b952a4e15093670001724091d973eef0c86522f108c562f014c820d14a77a500172a42d12a87a501752ba8f14d6faaf010ca64d0ed6b86f0014ea681db75f2f0ea736501d9b5eef,
0x10a642d130ea20e00150c8812ec640e174b3a90172bbc901b90ea4e0eb53a4f0a6336100150860d01daec8d196eba70014e620d001752a50195064d01b94e8d170f3c901fa6420e0ea6523014b6984f0014e86a0194a86d0194a84d001b526901d4ca8d001b50ca17513ef0191b3caf0010e6451b70ea6e1fd96a4e01b9504d,
0x1fdaa86e1f30a84e0012ca690a4296101fb2a64e12b6986f001b9289001970c819513ab001db70ad1db970ae10c692501fd9724e16f07a4f1752a64e0194e82d172a620e106a562f1fb7264e10d8ba6f172bbe700174e42d170d3ab0130c9a500eca52300010e62a0016a4091b2ec64e01b9508d042a6e0f0014ea8a000ca42a,
0x170fbcb01b94ecae14f67a4f174eca4e150cb69001b90c6d192b7e701f72a86e0010ca8c18c93a70001970e70ed2764f174f3ab0001d6e871ca8420e10a6523001fb0c8d152b7a50010ec42d14f2b68f1b9d5eef1db71ecf000ea64c0842b210018c862d10d2ba4f152b7e7006284e0f001b964901d4c82d172ea84e00170e89,
0x1b8ea84e14ed7ab0010ca40d0ec8320f12e8ba500150642d195dbeef001db6a919537a9001b6a84d1d6a860e1b90e86e1750c86e01d5042d1b093c50150e764f1b90a84e1fdb964e1b195eaf000c842a12edbc70014ca42d1fd2420e0eca521014cb3650018ea86d192d7cb01d2ea60e1516f8af16ec9c501db72a4e1512b64f,
0xe8252100016ea49000c4209191dbeef14f2b84f0012ca090c97386f1b0e7c501db8a84e0e8652301492d64f12ecbe7001d50c4d14d93aaf00172a090150620d1b9750ee190eba70150e76500c6eb42f01db94ed130c9c5010e93a7018eb7c50000ea86c1d2ec84e00170ec80010ca8a00170ea50012a8090196e86d1b8eca4e,
0x14ce764f195d7f0f10f87a4f14d0f68f00174a851b2a860e01db4c6d001972ea172a7a5001d0ec4d016e864d1512562f174a620e01daea8d01f972ed192b7a90197b3d0f12a6420e0ea936101d5b9f2f1b6f3cb014d0faaf10d2944f174eca6e01d0ec2d10e93a501708ba501d2a860e1b72640e1b972cae1516ba4f1b2a7c50,
0x12edbeb01b96e84e1750ba901b930cae0c6a522f001fb96700168647001daa6710ca946f1d95bf30150eb88f14e656301d74ea4e1f2e420e01b4842d1daf3eb00194ec6d00150ea81086b25014e85630014e862d10db5caf0150a62d1516b84f151b7caf1726ba501db92cae1316da4f17513af001972a4d042c700f10f7388f,
0x1db508d0197242d0ed2946f0193042d152b785001b94e6d0ec8b2700014c8680014e82a12a8620e172e862e010ea86d042a8e0f00130eca10e77850001db9070ec852301d2d7eb0197b3caf10f2b68f010ea82d152a9670016ea84d12ed7a901db0e64e01db0a8d10d6b88f1512d88f108eb64f00172a47001952a81b92420e,
0xea64b1914faaf0196a42d1db7286e14e8b6701db9640e1fd9286e0870b44f01fd94cd1928ba501314d84f106e562f150ed66f14ecb6901972ba900190e86d0c97384f14ea765001d970cd15193aef0ea73a501b975caf1750ba5019573d0f190f3a7014ce966f001db725108e762f0cb67a4f1b96e64e0012ea691d537eb0,
0x1970facf196a9a501b2ea64e0ea2521001fdb48d000ca64c001972a50012a80701970a8d01db0c6d19173cef1db94eae01db908d001d96e81490b66f1fd72a0e1d9b7eaf194b7a5017513cb001972a8d10c8562f0016a84b18d75a8f130ea80e1fc6420e0a96f84f01fdb6ad150a562f190fbcb01f74e84e0ed6b88f10c8522f,
0x1b953d0f1fb9724e1b30a86e10eb3a9000175085001b5308172a9c7001d4ec8d1092d46f1fda420e0197442d1db96cae194d7cb01b973ef00a90f44f12ec967001fb0ecd01d4a86d152b7e90001db7291d72a86e1916facf001b950710d6ba4f12ecb65001d9508d001b90ca001b26470192842d150eb6501b6ea80e14a97a50,
0x1b2eca0e1b2c420e190bbc70001db9671fd6a64e01d4ea6d1fdb286e197d3eef01b90a6d108e562f18cb3a701082521001b94a8d106e964f1d937e701af93caf12ec7a50196bbc701db6e84e14d2984f0a43781018f53caf1b97286e192ec86e0014ea881b72864e14e9785010433610000864291fb72a8e1d8eca6e14fb3caf,
0x1f72640e00172a4a1486b65010c8725010ca724f151536ef01fb94cd1490fa6f0e6536101b94ea4e01b0c42d01fb950d01972e6d01d4ea8d10ea7250001b70e919713af0000c84290a42921000174ea50a95384f1b30c64e042ed00f0cb6784f0012e84900172a6b170ebc700010eca61890fa6f14ca966f01db4c8d01b92a6d,
0x1b195eef001950881b6d3eb01d73be70014c862d0c8eb64f001fb287001b94e71d729e7000170ea71db70eae001728090019530616f29a6f0010ec881fdb726e14f7386f1db0e86e170cba700c90764f1db6a60e1b2b7c7010f4b88f19297a50010ea62d1f72a84e000000130197484d1094fa6f19573b0f001b8ec80c6e542f,
0x1b4a42d01b50a6d01b4e86d10c93670106336101b30864e01daea6d0152e86d1f2a840e0196e62d1b2ec86e0ea7785017527a4f10f5388f16ea9a5012ed78b008426a10196f3a900190ec2d12edbcb0174e420e0190842d1750ba8f00172a491b92a40e1b2a420e1fdaa60e1b97084e0150c64d170b3a7001d5086d0196ec4d,
0x196e7a50172ec20e001b930c1af93c8f170e9c501b957c900015064a172bde700a993a4f0192a86d042a6c0f01db90cd12e8bc501512f68f1728bc70001b0ea70eb87a4f1512da4f01db4a6d1db73ef01d5b9eef151b3caf0862561016e73a50130c420e1b971ccf000eca49151b3eef1497384f00130e851aea7c501b9d7f0f,
0x1fc8420e1f30ea4e14f6b86f1fdb0eae1f6a864e1973bc500014e42a001f3067152b7a7014eb78700a97384f0c96f86f0012e86901db2a8d196b7a9012ed3ab00c8eb46f01b7528d10d2744f0197284d16e8ba5001b4e42d195b7ccf14b67a4f19493a70191afccf190bbc90001b92e80010ea880c8a502f1fd6a40e10f7386f,
0xc8a6e4f1aa8420e0ecb78501f6a640e150eb66f001d72a7084276101db970ee0150864d00150ea6001b50e9150c765010d2b86f1b0b3c901b0b3c5001b950ad1fdb6a8e000ec6451fdb660e12ecb49010d8ba8f150f36b014eb7c901fca420e01db94ad12a9781017193caf000ca86801b4a64d1308ba5012ec864e1730ea6e,
0x12ec49000c864710f6ba6f00130c65192b7e901950ba900c8a4e2f12e8420e1db73eef0cb7386f1b70ea8e1b6eca0e0ed4984f01fd970d0c264e0f191b3cef10fb3caf001750e900196ea612e8b45010f93caf001b950a1daf7eb001970c8d18ed3ab00ed2944f0eca926f150f785001b0c62d00170e47]
private def learned0 : Array (Nat × Nat) := #[
(0x2340f1a,0x76a03a00),
(0x11a068e,0x7b203a00),
(0x1a28cf5,0x84203a00),
(0x22f8f18,0x87003a00),
(0x1a34cfb,0x8e003a00),
(0x15a08ae,0x8fa03a00),
(0x22b4f16,0x92203a00),
(0x1e3c8d0,0xabe03a00),
(0x1e3c6d0,0xb3803a00),
(0x1e2cd17,0xb6e03a00),
(0x1e34d1b,0xb9203a00),
(0x5a002e,0xd2003a00),
(0x1e344d0,0xd8e03a00),
(0x3c72b3ad5b,0xe3403a00),
(0x9a64d0,0xe5a03a00),
(0xde66d0,0xe8a03a00),
(0x4ded6726b5,0xed407680),
(0x55edeb28f7,0xf0c07680),
(0xda66d0,0xf1403a00),
(0x278338297b,0xf4607680),
(0x66fd6f66b9,0xf5007680),
(0x1e38d1d,0xf8c03a00),
(0x12f897b,0xfa607680),
(0x22f4f18,0xfcc03a00),
(0x3cfb37ef7b,0xfe807680),
(0x1a38cfd,0xffe03a00),
(0x2df26f6b39,0x100207680),
(0x1e304d0,0x103003a00),
(0xde66d2,0x107803a00),
(0x22b8f16,0x10b403a00),
(0x6705af6ad9,0x10c607680),
(0x1e2ccf7,0x10e803a00)]
private def learned1 : Array (Nat × Nat) := #[
(0x66fd2f6499,0x10fa07680),
(0x233cf1a,0x115a03a00),
(0x1af26f6739,0x116007680),
(0x55ee2b2d17,0x118607680),
(0x1cf22f6719,0x119e07680),
(0x11a008e,0x11e803a00),
(0x4deca72055,0x121a07680),
(0x273937b,0x123a07680),
(0x12f26f6539,0x127a07680),
(0x11e68d2,0x128403a00),
(0x2f83382b7b,0x128e07680),
(0x26f937b,0x12a207680),
(0x55edab28d7,0x12bc07680),
(0x66fcef6479,0x12c207680),
(0x67066f6939,0x12c607680),
(0x66fe6f6939,0x132c07680),
(0x45ed6324b3,0x133207680),
(0x1e386d0,0x137203a00),
(0x1a30cf9,0x137c03a00),
(0x2dec97224d,0x139407680),
(0xd14,0x1dc209cc0),
(0x12f227a4d3,0x13ac0f130),
(0x2ded17248d,0x13ae07680),
(0x1e346d0,0x13b203a00),
(0xa284d5,0x13bc0f130),
(0x55edeb2af7,0x13d007680),
(0x2cf1ef6af9,0x13e407680),
(0x1ad04d82d1,0x13e609cc0),
(0x6f8737e97b,0x13ea07680),
(0x4e75e76ad1,0x140809cc0),
(0x1f8338277b,0x141407680),
(0x11d11a248f,0x141a09cc0)]
private def learned2 : Array (Nat × Nat) := #[
(0x234451e02b,0x142609cc0),
(0x5f837c39bf,0x144807680),
(0x2601e828d1,0x146009cc0),
(0x11a028e,0x146403a00),
(0x1d15a20af,0x147409cc0),
(0x4ded6728b5,0x147807680),
(0x11fa27e4d3,0x14900f130),
(0x4efde7aad1,0x149809cc0),
(0x1340d2646b,0x149c03a00),
(0x66feaf7159,0x14be07680),
(0x11a048e,0x14ca03a00),
(0x2b61e72ad1,0x14e809cc0),
(0x66fcef6079,0x14ee07680),
(0x2d03382b7b,0x14f607680),
(0x2d05a202f,0x150009cc0),
(0x3d055a24af,0x150409cc0),
(0x22f1e7a8d1,0x151a09cc0),
(0x44f2af7159,0x151c07680),
(0x1f01e826d1,0x153a09cc0),
(0x22fb37e97b,0x153e07680),
(0x1e388d0,0x154203a00),
(0x1d61e726d1,0x156009cc0),
(0x4dece72475,0x156e07680),
(0x4f85e7ead1,0x15a809cc0),
(0x1e348d0,0x15ee03a00),
(0x1f38f7d,0x15f607680),
(0x22bcf16,0x161a03a00),
(0x1e308d0,0x162603a00),
(0x1a7b37e77b,0x163007680),
(0x12d0da646f,0x16380f130),
(0x961e722d1,0x165a09cc0),
(0x3cf55a24af,0x166e09cc0)]
private def learned3 : Array (Nat × Nat) := #[
(0x4df6272ad3,0x16700f130),
(0x1e7ad3c,0x16c409cc0),
(0x9e84d5,0x16ca09cc0),
(0x11f9e7e4d1,0x16de09cc0),
(0x45ede32af3,0x16e607680),
(0x233917d,0x16e807680),
(0x22f9e7e8d1,0x16ec09cc0),
(0x4e7de76ad1,0x16f209cc0),
(0x22fcf18,0x16f803a00),
(0x2cf22f6b19,0x16fa07680),
(0x1a726f6739,0x171007680),
(0x1ad9e6e6d1,0x171409cc0),
(0x2bf1e7aad1,0x172809cc0),
(0x2af6917,0x2e780ed00b800),
(0x2b3957d,0x174807680),
(0x26f9e7e8d1,0x175409cc0),
(0x678233d581,0x17580b800),
(0x11f16f64b9,0x175c07680),
(0x3ce55a24af,0x176009cc0),
(0x1df16f66b9,0x176407680),
(0x3cfd5a26af,0x177409cc0),
(0x233917b,0x177c07680),
(0x2d11a208f,0x178609cc0),
(0x337f79e,0x179207680),
(0x3ce55a20af,0x17b409cc0),
(0xad0,0x1dc80bdc0),
(0xad4,0x15cc13980f580),
(0xaf4,0x1cf413980f580),
(0xb14,0x182c1e260f590),
(0x15f2ad8,0x17bc0f580),
(0x66fd6f60b9,0x17c807680),
(0x1a822826d3,0x17e20f130)]
private def learned4 : Array (Nat × Nat) := #[
(0x234491e24b,0x17e609cc0),
(0x6f85f7ecfd,0x18040f580),
(0x3cf516208d,0x180c0f5a0),
(0x9a04b1,0x180e0f580),
(0x2e1e720d1,0x181009cc0),
(0x1e01e826d1,0x181609cc0),
(0x1e30cf9,0x181a03a00),
(0x2afb17c,0x18220b800),
(0x1e7a6af,0x306013980f580),
(0x1de99f66af,0x18320f580),
(0x1600af,0x183e0f580),
(0x6f8677ed3d,0x184c0f590),
(0x22e1e2e8f3,0x18520b800),
(0x3d051a268f,0x185609cc0),
(0x2e02782d3d,0x18720f590),
(0x22e0d18717,0x18780b800),
(0x3cf516268d,0x187e0f5a0),
(0x1a38ad2,0x18800bdc0),
(0x2272b38,0x18900f5b0),
(0x24fb37e97b,0x189a07680),
(0x3c5d5e68b1,0x189c0b800),
(0x3d04d6246d,0x18b80f5a0),
(0x1ce122e693,0x18e20b800),
(0x5efe6fad39,0x18ee0f590),
(0x15b428c,0x18f00bdc0),
(0x66fdf3acfb,0x18f60f580),
(0x4e19f20af,0x18fe0f580),
(0x3d02b02f17,0x190c0b800),
(0x1abcad6,0x19100bdc0),
(0x950d6226d,0x191c0f5a0),
(0x1af1ef66f9,0x192a07680),
(0x1b448de049,0x193a09cc0)]
private def learned5 : Array (Nat × Nat) := #[
(0x3cf4da246f,0x194a09cc0),
(0x4a82af,0x32a013980f580),
(0x127227a4d3,0x19520f130),
(0x1250da646f,0x196a0f130),
(0x66fe2f6b19,0x196c07680),
(0xd686af,0x197c0f590),
(0x450516648d,0x197e0f5b0),
(0x3ce516248d,0x19840f5a0),
(0xaf857b,0x198807680),
(0x9a024e,0x199c03a00),
(0x950d6626d,0x19a20f5b0),
(0x11a48b3,0x19b00bdc0),
(0x22e1a2e8d3,0x19b80b800),
(0x3d659ee4af,0x19ba0f580),
(0x5675eb6cf7,0x19be0f580),
(0x2ce0968517,0x19c20b800),
(0x3cfcd6206d,0x19ca0f5a0),
(0x2dfa73ed3b,0x19cc0f590),
(0xa80af,0x33a413980f580),
(0x1ef9e7e6d1,0x19d809cc0),
(0x6f8737e57b,0x19de07680),
(0x1be08e0517,0x19e20b800),
(0x345d1a668f,0x19e80b800),
(0xa500540d1,0x19fa09cc0),
(0x2df1ebacf7,0x19fe0f580),
(0x3e759f64af,0x1a020f580),
(0x15a48b3,0x1a0a0bdc0),
(0x1e30d19,0x1a0c03a00),
(0x3cfd1a248f,0x1a0e09cc0),
(0x127a27e4d3,0x1a160f130),
(0x11e1e2e4f3,0x1a1c0b800),
(0x2af6f17,0x34400ed00b800)]
private def learned6 : Array (Nat × Nat) := #[
(0x1b01e826d1,0x1a2a09cc0),
(0x1680af,0x1a360f590),
(0x26f6d39,0x348c0ed00f590),
(0x1e3c2d0,0x1a5003a00),
(0x3d659ee6af,0x1a520f580),
(0x14e04a8317,0x1a6a0b800),
(0x1e3c4d0,0x1a6e03a00),
(0x3cf2afaf17,0x1a880b800),
(0x66fe73ad3b,0x1a8c0f590),
(0x33837c0,0x1ab607680),
(0x4e76276ad3,0x1aba0f130),
(0x22f2afa917,0x1abc0b800),
(0x3ded1f2491,0x1abe07680),
(0x1780f41,0x358013980f580),
(0x25f1e7a8d1,0x1ad209cc0),
(0x2e027c2d3f,0x1ade0f590),
(0x9511a228f,0x1ae009cc0),
(0xf14,0x35cc139803a00),
(0x1ad11a268f,0x1af409cc0),
(0xd686b1,0x1b040f5a0),
(0x3decdf2471,0x1b0607680),
(0x12f2afa517,0x1b140b800),
(0x22f26f6939,0x1b2407680),
(0x33e0da0717,0x1b280b800),
(0x66fcaf6059,0x1b3607680),
(0x12504942d3,0x1b420f130),
(0x12e0498317,0x1b4a0b800),
(0x2bcd16208d,0x1b520fb00),
(0x2cfaafeb17,0x1b5c0b800),
(0x15056202d,0x1b7a0f5a0),
(0x3cf4d6246d,0x1b7c0f5a0),
(0x12716f64b9,0x1b7e07680)]
private def learned7 : Array (Nat × Nat) := #[
(0x1e38d7b,0x3700074007680),
(0x12e1e2e4f3,0x1b860b800),
(0x12e1e724d1,0x1b9009cc0),
(0x2380f1c,0x1ba003a00),
(0x1a61e726d1,0x1ba209cc0),
(0x3d03382f7b,0x1ba607680),
(0x66fdaf6ad9,0x1baa07680),
(0x12b0919,0x1bb80b800),
(0x44f516668d,0x1bbc0f5b0),
(0x67066f6539,0x1bbe07680),
(0x3e7d9f66af,0x1bc40f580),
(0x3ced1a268f,0x1bd209cc0),
(0x4ded272695,0x1bd407680),
(0x11f1e7a4d1,0x1be009cc0),
(0x337f7be,0x1bfa07680),
(0x1e7a0af,0x380013980f580),
(0x15e6ad2,0x1c0a03a00),
(0x3404a6027,0x1c1403a00),
(0x44f4da646f,0x1c160f130),
(0x3cf22f6f19,0x1c2007680),
(0x11d15e64b1,0x1c240fb00),
(0x4d61e6cf17,0x1c360b800),
(0x1ad08d84d3,0x1c380f130),
(0x11d11a648f,0x1c3a0f130),
(0x11e68d0,0x1c6403a00),
(0x45ed232493,0x1c8a07680),
(0x2cf496a24d,0x1c8e0e260),
(0x3d649ee251,0x1c980e260),
(0x177cf3f,0x393413980f580),
(0x1e342d0,0x1c9c03a00),
(0x24f1ef68f9,0x1c9e07680),
(0x1b091a24b,0x1ca00e260)]
private def learned8 : Array (Nat × Nat) := #[
(0x16f4f3b,0x394413980f580),
(0x3cf51a268f,0x1cac09cc0),
(0x12288f5,0x1cc60fb00),
(0x9604af,0x1ccc0f580),
(0x9a624f,0x39a01e260e260),
(0x3ce11e8917,0x1ce60b800),
(0x1ab80d824f,0x1cec0e260),
(0x3ce45a202f,0x1cfe09cc0),
(0x11f1ef64f9,0x1d0007680),
(0x1678f3d,0x3a4413980f580),
(0x25f16f68b9,0x1d2407680),
(0x45055e64b1,0x1d3e0fb00),
(0x278493e24b,0x1d400e260),
(0x44e55e66b1,0x1d420fb00),
(0x2344d1e46b,0x1d4409cc0),
(0xd5e68c,0x1d4a0bdc0),
(0x2f8497e24d,0x1d520e260),
(0x2ce1e2eaf3,0x1d560b800),
(0x22d9e6e8d1,0x1d5a09cc0),
(0x11e1a2e4d3,0x1d6a0b800),
(0x66fe2f6f19,0x1d7207680),
(0x1e093224b,0x1d740e260),
(0x2be0d60717,0x1d780b800),
(0x15e99f64af,0x1d7c0f580),
(0x22f491a24b,0x1d7e0e260),
(0x22d0d186d1,0x1d8809cc0),
(0x2cf1f3acfb,0x1d8c0f580),
(0x1e30f17,0x1d9a0b800),
(0x3df59f20af,0x1da60f580),
(0x23d492224b,0x1dae0e260),
(0xe286d5,0x1db60f130),
(0x9a84d1,0x1dbc09cc0)]
private def learned9 : Array (Nat × Nat) := #[
(0x2af6d59,0x2328066205d10785808c0087c0fe000ee83dfc16002f30206803e781c4c076801d003ec0170009cc0),
(0x89ebc595ec249,0x269831e45ede27f613cb89c809194443e023182c0041a00fb005ee03898074009cc0),
(0x6f826b357b,0x7fb81c1008dc059605fe82ba4458a25cd17de8adc84ac03000078c03bc00bce288f34c00bf801ece0f2f27931077407002b0017cf03c081e604fb004e603d6007400b800),
(0xbcfcdedab293d24e91d4dae24b,0xf5807b5254088b84936c6e260),
(0x37c179f9bdb5648d6b3d8b0a35d164bbe,0x86402ea02160148627492),
(0x37c117dbcfde826f6d59235892227af16,0x3c5410200e03142c115fc600602a212d78c00806242d7922e8922205e5e4fed14ae83dfc058c01dd00c30034002f6412e10b103c9886a2256017b382c0057b809cc01d003d6c1f600f580),
(0x5e7e6f6d5967b11ad67af3d49eabc88e26d7,0xba80a431432115fcdaea040d1797916bc5af24f291801029e88e74495d02d38bdfc1d5e2328135583d6817b809cc0),
(0xdf055f6f3f37b235acf55fa4ae78b9b4917a68d,0x2c5404860730054308d9c81ac6a4312a0921908afe6b800),
(0x2afaf3d9f03c5cda468c,0x9b604ae83d389f1025300433996bc150c4f6102068090c5dc02d7515aa929744c000e2604e602f701eb40b800),
(0xd2cf3d57909bcd1e24c,0xd8807780234089d24a48bcf81eb40f580),
(0x1be0abec5f626d79fbd04dedab2cf62359a5849113d,0xf4a0ea3214798ee88b9c500805b1898a09e520ee007d5014e05e5e1006180380e141fa22f7f12e88c014165e278f13000401006a2256010b1004285f9c0f67079f03d2c9e4c4b0010970b8981eb403a005c003d6c1eb00fb00),
(0x2afad59235cefc8daaf2,0x2e600fb08f1243bb17d90934c058a0fa607930af701eb40f580),
(0x55f66f6d591244efc8da68c,0x1120174445c2472a22d781e2450e20f2413e1897301ff043ec206803e981e4c29cc071302f7007400f580),
(0x55f5ab246b1244efcd1ab3d,0xa5a02a511858a3ac41ba26ed01c5817445c780d7910cd095fc964220d007f6887741f4c0f2614e60389807400f580),
(0xdf055f62fb136bcfde826f6d594acb3d88d6248,0x36680c2c81020426018f8aec4dc78077510821acb858d005cc180601c086016100a02b0084e854d42fed1774007741f4c0f2614330c02400b22879171302f7007400f580),
(0x2afa24934f1a3167b3bf,0x4d7024d003281ff04186006803e9806282f2617130273007400f580),
(0x55f62fb136bcfde826f6d594acef819ec46b,0x16d82ed0c87c2fce03f1040380b9803ec255519298d194700d05ee027301c4c03a00),
(0x179f9bdb5648d424979ea2c88e8f16,0x1dec0a05262498240580a2d5920b188cc48a90691217f003f308e1e21dd00c30118c05b62bb437e703898139803a00),
(0xdf055f6f3f37b6ac91a84933be,0x14ce083222981b0145f24240412a41a4485f98470f17c40bf940ba60b9617ce818002020072020739118c042202db15da18e6c9f8e2fce07b38298810cc07e2008509e5c57000e2604e603d6807400bdc0),
(0xabecdedab2bbf45a0b4491a8d7,0x2ca01dd093080a7e25d410cd027301c4c07680),
(0x2cf677ed16246a358d1e48e,0x1840fde220500c7c107c2f130),
(0xdf055f6f3f37b6ac91a967a249,0xe6c108e2f1e27d89404c06623012025c83ba0058c01dd00c303e98140c2b2117930c0440f2e2e2604e600e801eb00bdc0),
(0x37c159d9ad9a3567a68f46b1cf491e8d1,0xc6c07d7831f88616289600f38281841ba278903c809f885e3c498307d893f809c4c09cc0),
(0x2afb7a04693c5d5f224c,0x15e01c848054424314a48816c8c000f3e07d311da017000f580),
(0x6f82b3b57dbcfde826f735b6aca5648d4b3d,0x2a4c1486224521dd1bf64602c0a1914660bef44ac02f6707d310774802c3015018f89ef0098002c714220942896e4501403cb8b89807400bdc0),
(0x157d4accefde2c8d6146abe08ea697,0x52a031f849a62c6c01f013ebc061621e706e28a8640f7801dd07d803d681c4c03a00),
(0xdf05676afb17d7bebce2f3f7a0,0x102039530419890047a028d631cd99db09a5e450a080c012545e3c431f13ba8bc641dd001dd05a982cb848b40957109a83e980bbe0c6802e6086389fd0016a180b8403c00b221f2162582f30064e02c801188b4c847241001003f114ec9c4c0bdc01d003d6017000fb00),
(0x4689a588d8248,0x13a07f6895808a142bdc0),
(0x1be06cec5f6f428b53588924de646b,0x175810366ef611f189ac487ae450322531a328d7f8648923990bec017b80e260),
(0x22faf1657c11d0d22f19,0x5af07fe02750526c04d30422898e8130021dd05ee03d68139803a00),
(0x1e2c6b123a1a4637ef1d,0x5af07fe02750526c04d3071788a6c530021dd05ee03d68139803a00),
(0x55f6af471559e2ce08da249,0x73d0286016b045df2287934bcd7000e260)]
private def learned10 : Array (Nat × Nat) := #[
(0x6f80d1957d59e25662f68f2,0x9ec040192bfc94d80387211b9162440a848f716751369807960086203e8a6a8c41067de12e70a16c861647f812d789218c7320d170684122445ff80ae9049b00b3c0f2e098017700a97442d42fa607f400c9c910c05cc21f61400405424b5a20a610e0044862b55271302e000ed00f5a07d802f70139803a00),
(0x6f80d1957d458c6fd1e6491,0x16800b0c0b4249aa32d788a0cd3104ffc04d7126005dc02a5d17d802e0017b809cc0),
(0xdf01a322fa8b578b5e84d2d1bf479892ef7caf2,0x9002036276c280d00c38456449da016808b140f2e09ae27700a974465020d0016180f2c1f9a2e2607ad0273007400bdc0),
(0x3461a595e66b1,0x20340bfc152a00f5c0f2e0ee0152e8b8981f600bdc0),
(0x56751626d78ad892c924d9d7df9ac0490495,0x1f98314085f642bd214508ac8c5c26e260),
(0x6f80d1957d59e1a5a2f77be,0x10dc07e6447221120c08c0d5e301e03fb031906044077911ad89348a04203cb07e68bd345ecc09af05060833441a00ee517d303fa0133c2815044300afc8b5e038208100407c08c425d601939173087d84636166a0ab04600202a125ad105308700224315aa93f8453002ee0152e8bec0139803a005ee0389817000f130),
(0x37c068cabeacf0d2d17b,0xc380ac022c5015911298538c241b11bd826a8204805af01c104080203e05d603cb83fb85fc2298017700a9745f4c0fe8031b0b35055822327240a822180b9843ec22310c00405424b5a20a610e0044862b5527ad038981f600f1305c002f70139803a00),
(0x6f80d18696479a4f167957d,0x77b0263ca04a0f660),
(0x2b4cd6246d12aace1ef8d1d,0xb43063101d9045960e260),
(0x346092c498938cdfa5e96b6b5c,0x19d01e34105e2c8d014c8b9804ed00e260),
(0xdf01a30496af278b11b6f7ef19,0x15960df8160b9398499a6291a32ab12f4041781028070d1197cc0022c6231459a4308d54258813f793dc817f223cb169598f8cd3b44081181383f744c384c90366088fb08a064b55215f93f845dca2efc149b0bff053002ee0152e89fb04b9c210706a7894ec8c6e685b22501aeb445c261b2315919908876e630e0162803c45aea2e2607ad03ec013980bdc0),
(0x6f80d1824b5791a59e2c46d,0x1f180f2c13b4420832520bbd85dc4302900c78c0980f1242b231709a16c8fc4230e02501bef48a06493617fe0a6005dc02a5d17d908b140ed00e2607d803d6813980bdc0),
(0x4926b40469ac2af959d9becefcd18f16,0x1f3058b12e148c6c4531224d11db09f74290a17fc10ca0458a2efe006803898139803a00),
(0x4937bf9be9a31e2eaf3,0x5b60bb437fc03da4126201a507f810e801c4c0b800),
(0x24935a0234d617bfabe56766fa46b,0xa1e099e16490391056b04435201f994c48bc620f116ba8c0b00622502b03ef8ad549bc82aaa3793086845c4c0f1305c002f701eb40f580),
(0x24935a0aba2b4b38,0x168e099e021a9143cd2b82c9205ac13c4c17000e260),
(0x24935a013455d7bfacecdf4e70f17,0x4401dda2a7123878350843506478120200b6c5f800422041912ed0ca446fa0040b889a00278302e018893c9843422b8004e60389807400f580),
(0x24935a1afaf7f57cacecdf48d48bc8ae93d5eb28db379e6f89aeb39,0x227c17c44c312040899f841c204e4155488a50809862e721e5806a08a446307313402e9c5f600e260),
(0x24935a1af0d7c08d3601ac009a2aebdfd5f2b3b37d,0x44f80f2c17c44aa232520b0c49dc4267e13959b334a0600932156111fbcc480203d219890c8c90b6476c24850bec40162270f17cf88254c6502efe077e0bb9443ba01860068040bc1718481e23cb8c0b4174e2fb007130273007400bdc0),
(0x35c56766f8f16,0x29d8388c07ea6ee5106803ec0139803a00),
(0x17bfacecde9e2f15b,0xd480304150a0163c13980f580),
(0x924d70f39,0x5da00b6c1eae03f5171300e801eb009cc0),
(0x124bd65eb46d0,0x1e7817680d50116d83d601c4c03a00),
(0x2493603ce2b3b37a59cc56a2b8f1dabf4672b00d16,0x522030a036c4061e23a5104089af0c2522e75219d9321c4be02e260),
(0x24904689356726d12689a39a2f37f,0xb7c1f160aaa211f112e41ff0237524908baec5c4c09cc0),
(0x24935c1a39a2e68d,0xf8b016f921a095544e260),
(0x93e1249ad0d786be0469b00d7024d3585efeaf959d,0x150003004c5822b718318ca2844da142e10de0cae04d7525fa0bfe0a0701037081b03ec41ef42930004e83e7c4bc85035014f98eb0d1e02aaf22b31071483e628d213b612640921e0b4b234c80a1ce0660757134d8c0c80baa4add1785040c40b9c4b4d11808871060680b800713027301eb00f5a0),
(0x24935a0234d7159c9bd45712f468c,0xea707008914c16a02737227498538900c437834909af805ff045e4216d8aed0d6ac023b35aa91e5c15ba276c270a029c85dec01f1129d92e8813464a14377e040d00ed003a0071302e0017b80fb00),
(0x35c3ce22b99bf4681b45ebb37e,0x3e418ca273722e3893a4c22c47680),
(0x4926c09bd2ce66ff7e1,0x522030a036c4061e2e260),
(0x1249af8d806b89bd2ce62b99c1cdfa3419f26d1,0x7c402cd4930e4a94368903d7418ca25c7149b940f0027a04c7281d82b208a6e65e4204f0a9c85dec01f1129d940d00cf02e2604e601da017000fb00),
(0x127c24935a1af811a6c035c56726f515c,0x8a60a84039b907fc49d26116235d921bccf3c45ac15da01f20c5b6103d05078bec46070503a07b90268c9c2a4ca405d102850ddf80add15390bbd803e2253b281a01da01eb00f59071300e8017000fb00)]
private def learned11 : Array (Nat × Nat) := #[
(0x24935c2ce49eaf16379e6fcef4f1b,0xb1811a483504a94368903d740f602e260),
(0x924d7c08d3601ae2b3937a59cbc58d1d9bf,0x1ce402b101b308cc495544e1a07fc0b984e078092111a8089c0a07e0678127580340030c0e06312009db09c280ef600f8894eca06809cc071300e800ed00fb00),
(0x924d806b8bdfcde9672f163476f85ab668d,0x2c6082820d41067855286d12014291db40730644c11588236046cc2331243412aa88a7644eb081a0061802aa2e2601d001da013980fb00),
(0x127c24935a1af811a6c035c5efeb3937a,0xcf00a149db86378342e13fe0811a3041022201d0ca0800fb101200877401a00a142764840f81dec076c20f88b85015ba253b281a00e801c4c0fb00),
(0x924d686c0bdfef85670f16,0xee203959aa884480232323b613e7c465020d007d803898139803a00),
(0x924d6808d36012c2f7fbe159c04e1ab26d1,0xcc40ba84aaa240f135d41a5c4fb103870ac3c1cda289437cf8bfc020860e260),
(0xd6808d36012c2f7fbe159c0924270d59,0x119c1cda2f7914ac9aed005b6104401d0038981eb009cc0),
(0x24935a0234d804b0bdfd6726fb9be,0x8228221409f60307022201d0c892607680),
(0x124e6fc2706d0,0x9f80ef707bc88fc8d76802db04e603d601c4c03a00),
(0x49f0924d686bc35f0234d806b81269ac2f7f57c,0xba80aa9019892aa8903c4bf906ba800e4dfe00063239593ec408744d2e277b0263893c802051212888204a1e4ef7042d91db09ffa2894304a98ca0413c304705ac118ac067403c5382303c2860841039012a097389c4c076807d80273017000f5a0),
(0x924d686bc35f0234d806b8126a4f8d617bf,0x12a00d0042d8a3081354104805c003ec0074009cc0),
(0x35f5ef8de717bbd0a3651e5be0,0x5f100e8c4bac02c30),
(0x4926b435e1af811a6c0bdf1b46afaf7a,0x100f0083504522324182a2060940c31233f085d057184aaa27fc09268463427f21698088145790295723c591c3c430c0fb100ee82b045dfc0f30158013bd848602f650474109005f4c046333b610ca05ecc0e2607d802730170003a00),
(0x1249ad0d80472abd55f62b64f57acc5ef7c33bf,0x37581d342e5420d411488c90605df150c0a3989cf42f03013d0aa205e9a2e260),
(0x1249ad0d7808d368d5f5ef73be,0x66806624b8c255513fe0417427f71112883c01240419e136c19d685e602b0027d8807741e002d0f21200be9808c6676c21940bd105ecc0e2601d00273017000fb00),
(0x4926bcabebd64d2068d,0x174033f12e3095544e260),
(0x924d686bc35f0234d806b079c5ef8da357d,0x66a012688c6c4ff82827030c4609427f217df82f888bac10190490092746098304d0825810c05eca0ef6147413ee855822fb1038788900458a2efe077288774030c0fa607b303d345f9a276c21940943c9ffa209e17980ac0088c66fb004e600e8017000e260),
(0x6b42383df55f2b3c,0x81406344f191),
(0x35a1af011a6b023844f0d188b57bec5f633af16,0x49001fdcda6060ba324d1c1401e002ef610dd9343c91d04fba112008b145e602b800),
(0x1ad0d7808d3585efa6fa6d123711c08e468c,0x9b80840124d13f4846702ffa1828839d444342eb430ec1b910486020882185090d491286b58256e91f048a624d0317fc131d456aa4fcd105d8ac0088c6676805c002f701f6009cc0),
(0x6b4bdf4df5e784726aca2d08d4b3c,0x84007e9093709e742aa417d8891bcc6622eb812ea10d9c935e0b800),
(0x924d686c079e11cb7c2b3d8bd45f5e2eb38,0x204048225d199488d3560483054408ce041104ff005ac138981eb40b800),
(0x2493601b477c2b3d8bd45f49e53bf,0x3bb41082070f0412106a0da84240400810120888f02522324182a2053980e260),
(0xd704f28af02d00dc253,0x1dda0d140387811b483506d4212020273017000e260),
(0x4926b435e1ae0da357c346df019f0f17279457a33c0b4,0x14d0017532f80a79ca0702fb1050a1a7901e022f7d14190be5099e63056023c09488e068076c21940ae0013980e260),
(0x24935a1af0d806b825c1b46af9be1346acf62f517d,0x14d0017532f80a79ca0702fb104f202850d6562650282b83b3cc6707055082a03f000acc4240234491e48d1d02447181a0118cdf3e276c21940943c9ffa209e177b01da01c4c09cc0),
(0x157c8cf5f022b4d16,0x534005d4cbe029e72),
(0x24935a1af0d7137d368d5f0d1acf67aecef9e2e0b5,0x2d5c0f566679334498ec0926049e417d88c0e0a0b201ea24dc0b85454286b2b17d40994084ac70340767995988eae276c21940ad604110233832319943c9ffa209e13b402e001c4c09cc0),
(0x4926b435e1b00d7137d25c1b46af868d67b3d7677cf17,0x2d5c0f56667931d8124c09f6221ea281c126e04d127059070a8c15d5f502a14306d9bc0450642cf3182b011e04a44705a07679959886706fc003ab8c0d008c6676c21940ae0013980e260),
(0x1af0d819be9bec5f0de759e49c234d1ae739,0xf0004de1343c9b304e75115899198c1b66f011),
(0x24935a1af0d806b8cdf4df49706d1abe1a359ecf5d78cc5f1a333be,0x26f01b304f0011589ba04cca0425632910200020b80331216f90a748366272b156c1bec406cc20b111200bba01dca21dd00c30416c0ed8432815801118cd554476807130273007400fb00),
(0x9a4f16,0x6cc01622ee800c303898139803a00)]
private def learned12 : Array (Nat × Nat) := #[
(0x5a1a4449e68e,0x16820980111503b8053980e260),
(0xd686bc35c5ef8da2d59246acf677e0b42491348d22d16,0x2d8c0c504a0f280983ec452d6505f03449171003660d1427d0041781c4c0b800),
(0x24935a1af0d806b8bdf12e0da357c34692359ed17a,0x283c16c646892314117101e520cf327d88b508e070446d18300047c5ed6105e0419120008336447812911be80132e048305440c17404340aa4082c03bd81f9a218f24341414c1554481e25b48143c9ffa209e123199d7860680c5813620ae001c4c09cc0),
(0x1249ad0d81138bdf3cf37c2d5945a11a917917b,0x2a2007802d30100109e2c89084d3620d411488d8622650069e817504662443017d881c3c5eca0f3a077d03f4803e24b0023b4038981f6009cc0),
(0x2368926f7c6d1,0x179014e43061177b0418817184aaa23810a078a0a40b6900c79413c0a1e476c27fe8918cc1704328104f0b4bcce40624e326b81568cc0c4732129d91d78606805ba2077096a4d7ac2b800713027301f600f5a0),
(0x924d682aebdf4df4da046a,0x257019543053424189b6049f84ffb131f8a40095482a2002379bae046ce481e23cb8a1045fc622ba17e90bfe8431e4b6907d30bf3841a0465012d6100d08f906fa015da00b6c17000bdc03b40389807400f590),
(0x24f88da249,0xbc607df16ba8b7905554706400d28bda45768003f016d80340a0c6075e1824840d0060221c4130312f584b52655a326b80938ce406d2f33990bd681c4c0b8005ee00e801eb009cc0),
(0x2483685ef8d68ad304692c26fa8b1,0xdc400e46caa36e1102e88b880e65157612a1899f62248121a92d609fa4253127b0903c45de22ffa106812e001eb403a00),
(0x6d0468823449af38579ef8567af3c239bdf4e32d16,0x17260d1104028b654868221a8233a8b3249e8224fc20df03dac0584090227da80e845f4201d411dd1120c02fc0a14145f00ce0568e4aec217888e141de2298014c1897549fe040d0271301da0139803a00),
(0x6d05bea34491c4737be9c65a2e8bc,0x37cc1ff824841385813f09f16090220a9826004ed009cc0),
(0x1b408e2b7d468823449af38579ef8567a8b479e11cdefa719,0x1f16070b211f13fdc096c0925059090750a0d0106702dd1260c4baa4ff02068127301c4c03a00),
(0x25c1239a2e24a,0xf8b011f11c2c8b5e2bdc0),
(0x6d0468bce967317adf0bcf1efb17dbcf892d1a448d,0x40816be455536649bd540b842650036c0819489f84902260a9bfdc9c4c07680),
(0x1b408e28d179d2ce62f5be159ea2d1e78f7d8bede7c4968d2,0x2040555352493d54130e648307b503e20124a44b9225b1c1ac1c4c09cc0),
(0x11c411a4b879c2ce51688b9,0x1c2804b63265108f8074247680),
(0x6d0238a344970f3a59cc5eb7c2b3d45a1239170f3c7bec5f6f3ed17,0x41b01f16106a0),
(0x36811c6f7cb7d347023449af38579bcf08e6f7d,0x1d401ff022f814d42aec28370273886e23069078e082ec431e460034d7889205e864ffa17788a60c4baa4ee01836814c44ebc2ff02068116e89c4c03a004e602e001eb007680),
(0x23882377c2b3d45a3cf04968bd,0x925025b1ac849fee21d42),
(0x238bce09688b42399c6517848c,0xfb500df0b85085fc24b63),
(0x167247338c892d17937b,0x37c0cc937da819401c4c07680),
(0x36811c6f7cb7d3471a5011a24d79c2bcde78473,0xb64054c91eac93702b5724d189b3cd4286870183903054e0e21070083500dc415d82191322391710e0de0ef117fd0bf34431e49af106f09b104c006c4a24c1897549aa04d932836814c44ebc2ff022dd11a6c41a04ee0171302e00074009cc0),
(0x2483685ef8d68b7d346023449af38,0x7aa815540ca00cf3070a11fcc896c6ff717c5841a815d828be30ea13cbca0e62cfb17b7041b41306253112ea9063c9fe0460036ba941980ebc20d027788acbc5ddc2b55263a8bb8054ba25ce22dd138980ed00b8004e603d6817b803a00),
(0x1241b42f7c6b45be9a3011a24d,0x31002d5c546c42a93332914c8939a017e37ef81800cdea63a126ba90fec0530472c13cc1c1d00b7440d025978bbb85dc02a5d14e603d601700076807ad0389817b803a00),
(0x2f7d57c12615f5e7515a59dcdf04e39e0,0x6eb81ea8080e28521167028d80c404b5715a30863c8cca49cd03af038981eb009cc0),
(0x17beabe0930afa6d0468df01e7515a59bacec09537c,0x429031c80a6404231154905d4a0ec092e15c990fc00ebc066524e680e141ddc29a317e68a73007400f580),
(0x4b012609c005e028,0x77700690d25c409a2),
(0x5206b412411b809046a,0x91009401e440c3127d888ba496e44fb00),
(0x2df44984b48ad1ad0d228f5,0x70a038b23130c1e48d502bbf0336041e018382159242912f4c8cda21b623b88bf845dd40b8b031100b188594494920f302f5801940f8816508823c074009cc05c003d641eb00f5a0),
(0x5beace66b715a236a3d273e6b9,0x5ab80aa4cc40679831778932897ee6bfe30e7927301eb007680),
(0x16fa4ae8ad09aa73e6b813792e66f959e,0xd8823f40fae02a913360ad5c9b8e0b800),
(0x5be893096935b8ad66f84d48f49cf9ae04deb7a,0x31d079310e5896d0266c2429197a08fae492e110b006c48822681703100c1f00f3062ef16cf09328811e0c6a23ab88b1885944f5805c00273007400f590),
(0x2df44984b49add6751e8f39,0x31d079310e5896d0266c2429188580bd047d7249709044c362462012c1841f01f82479833ab8c1f4070a038b21d4891b454f028ba25eb041ec0194079007c40b284411e0c6a24439019094c80f1c122489d1cc7aa4a3d24a490798058c42ca27ac02e000ed009cc01d003d681eb20f130)]
private def learned13 : Array (Nat × Nat) := #[
(0x16fa24c25a4d6eb3a8f4,0x69e081714f7886c40bd00b6827930885803422307342919ba8994e0a333584024cc465827b7271f899401f420fe4048790bbca0fc0d5c31c280e2c8752246d13ab8c1ec00c848872532031a88c006747353c0a8f4929241e6016310b2891744f1c12248af580194079001ea93e205942208f05c003d601398076801d003d641e260f5a0),
(0x34811ac4de26a,0xf0801bd1222494a24f130),
(0x5be893096935968b89bc4d6029,0x24d41f164b9303859260c5dc021413530812e40ae021ed01ea93e205942208f07b480694058c42ca24a49079813980bdc05c003d6807400f590),
(0x24c25a345c91d37b,0x70b07c5829841e2a24b902650bc9018d44f8816508823c13980f590),
(0x16fa24c25a4d6eb3a6b8,0x20ee01bc349a819f4cb5e20b011b10b06c4a680fc121fd81e60dc28308204c18a148ddc0292e144e9c2042100038501c590ea448da2757130019ee81f3c25a4153c0a2e89e38244911748c1e860fe0a3d24a490798058c42ca25eb003280f2003d527c40b284411e0bdc0713027301eb003a005c003d641eb40f130),
(0x24c25a456917248d468cdf0de8b7d,0xe77083b92d1046c421bc349a819f4c7aa4600316310b28929241e6022b908f85fbe0f15219402dc857ac00ca006b83e205942208f07ca81c2c93062a61053c0a2e89e2609cc07ac83d68170003a00),
(0x2b0157e9cec67277f358,0x60003606c633),
(0x12612d22b48b9246a345e726f4,0x14d806202b39070a9268c93306a3623329421415662cdb1492911a8c28e708407788a7f0865003d527ee09ab4d08462c621651252483cc045727ef83c548e1649831530806e0cf3069cc07ac03d68170003a00),
(0x66fe73a24c68d80a49a2d1745c923516848e,0x7fc0208c470a2b7215c99af58082e00ca059c8163015662f95038592984074009cc0),
(0x5be3cdb37f39d1262cde6f4029268c56917248d35c91b88d4b3b,0x310070a906e0d33062ef141692698e0f2abd60326026144a6c60ca059c8163013980f580),
(0x2df1e6d9bf9ceabedeb224c25a00a4d6115a45c923491e46e,0x38803260a5c842440150112800b94169801b624980971c905a01a713d919690a110073a01ea93be458d44f8816508823c1e440fd714340a9741dc00983271302f7013980f590),
(0x16f8f36cdfce755f6f5912612d1a36029358456917248d,0x1ff03d91ad3096722985331300e140716508904340a9741dc0098328438115c9f102ca11047817c0171603a004e602f701eb00f590),
(0x1359cdfcefe73af5925a0b4166e24e68d80a4d6048c,0xbd40245240210ea487102c17311d88550151e038b144608e145c2c41a710f6983048b48479702b801c44573a04b912d7819949f102e2604e600e8017b80f580),
(0xcdf8930968f364792340da2b3a,0xe200c98297210910054044a002e502f202d30036c493012e3920b4034e27b232d210f548aa24f8816508823c0d362622016310b28929241e6079100e2c5c4c09cc05c003d6807400f590),
(0x66fe73a24c25a45691706d1,0xc401c2a41b834cc18bbc505a49a6383caafdc8c980dfc34c2891b407524bd6006502ce40b18108c004d01ce80348438b17e680f548c562eea0332906c01084694920f303dac058c42ca24c191c2c54c204b90364031a89f102ca1104783e2c14f028ba24e603d6017000f1307ac80e801eb407680),
(0xcdfce744984b48ad22e16ff35b,0x62001b8374118bbc4362066d33eb805645bb048b920a48bee4944a0ca4070a91d1c87aa462b14448a2749dc0098323858a984097206c8063513e2059422f8b053c0a2e8811e0f6b05da10b6c1ed201a5016310b28929241e606ae18e14211a09cc07ac03d640ed003a005c003d681c4c0f130),
(0x66fe73a24c25a4569170b7f,0x3670130a4cb1183c006d890a4482d051b0069c611c0eea034d899948360084234448a2749dc0098323858a984097206c8063513e2059422f8b053c0a2e8811e0f6b031300e14211a0b8b031100b188594494920f303d6017000f5a01d0027301eb20f130),
(0x337f39d12612d22b48b8,0x1ff03d91ad309672308f08468154483cc0f8816508823c1eb20f5a0),
(0x19bf12612d1172b3a,0xcfa108ad845841e010a44a360332906c01396280a22d213f3407aa4ca11047815449dd4069b131102108d8ae2a4d27ee0a2e882fc64ce14a490798058c42ca24e603d6007400f5a03b403c4c17000f590),
(0x19bf12612d117339d,0x38540620674720dc1a8d89c282852383c142290a6c667d225c819948e220b3900d803f3407aa455123158b1a89dd40f8816508823c0d36262204211b15c549a4fdc145d105f8c99c294920f300b188594509104e603d6007400f5a03b403c4c17000f590),
(0x12d0d5c8b9014adfc09426f,0xa5d0770021a01306498525c98989817b809cc0),
(0x19bf12612d052135b5bf9b448d4f39,0x41e40c9803f505eb0032812082f0c11df80f549f102ca1104780e2c53980f590),
(0x25a1ac0520b7f2371ae48d4248,0x83c81930048a43881),
(0x19bf12612d117335b5bf9b44d7268d,0xb81044e1029085ca40ca14b910938a12a07371739009c4903a2536384a00d984972082305ce8bf3407aa4f8816508823c0d362622005f8b1a88062217e3163129349fb822ca24a490798036c48ed084903f7c099c275123dd03ca04716215014e60389817000f5803b403d6807400f590),
(0x4984b468bcd648dc698,0x5eb00ea40194078716b588f549f102ca110478273017000f590),
(0x66fc4984b445ccd6d6fe6d1,0x84b021a05ff026a612280c25c071623d5253c085f8c99c294920f300b18859448ba23dd03ca04ed009cc05c003c4c07400f5a0),
(0x337e24c25a22e66b6b7f,0x972041712b80c24c43da0385084c00f549f102ca1104782e2c0c4402c624a4941e010a449fc084903f7c099c2eea0165107980f740f2814e602f7007400b8007ad01da01eb00f590),
(0x4984b436866fe6b68b9,0x17da07a415b619f64d72609831770092e40284414132b80c20008a601ed033691cdca0f00159148a9a1489bb045fa2652027f011da0d8d345c905f8dfbe10990849013385dd40f8816508823c176842db07b480694129241e606ae18e140f740f9e116310b288e8e43d524e601da017b80f5901d002e001eb40e260),
(0x4984b436866fe6b715a,0x19b421006159144e9376091da0ee0045c93f7c1306414913858bee49f160a2506520424114f028ba25da10b6c1ed201a5016310b28929241e606ae18e140e8e43d52530812e40d90109a063513e205942208f07ac827300ed003a005c003d681c4c0f130),
(0x15e6f17268e6fe6f515b,0x14907e0905f8142807680),
(0x24c25a1b4337e8b8,0x1138098442b24af923368ad48da68438123a68a22460f00bd3244e921489fc22ee004fe023b41b26309047b5833ac9dd4028013eb082bc46fc2f4327fd0a2e8976842db07b4806940c4c0b8b0311029349fb82fdf00a48b06801802a35184d8c2700c562c6a24a4907981ab8638507c40b284411e069b116310b288ed00b8001d0027301eb20f5a07ac038981e260f5b0),
(0xad71244d691ea91b36b1ad96f846a,0x4680af921138ad48c2b242e92)]
private def learned14 : Array (Nat × Nat) := #[
(0x268ad66afd9bf24ca2e7382cfb0469a3009759d,0xe7b07690b05cd37e45af029a8b22c4c2e288a20948b4f05c4c0bdc0),
(0x12612d0da19bf,0x16bc0a6a29bf17f8910a415f2109f05c98260c5dc0214220a09c2000cda509e042e134d0870241ed03a68c1e017a641ff142913f845d0a29fc0476812f4a1240d3c184e83f7c02922154060d00300546a309b184e029348c562fcd067593ba81fb82f8816508823c050027d6163511a6c508460af11bf0bd0c9ff428ba25da10b6c1ed201a5031302e2c0c4402c621651252483cc0d5c31c282f701c4c09cc03b400e801eb00b8007ad03c4c1eb60f590),
(0xad3268e6f917339c,0x16005af029a03fa49e2a0d39016882f9c14e60f06071302f7013980f130),
(0x24c25a09bd2b224b,0x11540d4c0534051b1385050a4707820f6915c01e484fd4225c890a4d4c249bf20f3031a887aa42c6277500b289f102ca1104781da013980bdc071303d6407400f5a0),
(0x24c25a56751e935b,0x41fc133003d52),
(0x24c25a1b51172f3a246d675e72028,0x11b012800f90057d1a22897ae603023329a8d86146077123eb917f89442089d278203b80210c453224291c1e0811e0eea07ee09ab4d084617e378a9252483cc02c62165127301eb00bdc01d003d6817000f590),
(0x569abcde364d1ac055f8de99be9ac5efc91a8b9,0x8428249488d46147333e9428413980f580),
(0x579bc6eb0157e37a4d6273ab7c,0x210a092522351851cd3980f580),
(0x24c25a09bf37ccf79ae5efc4d4b7d,0x6aa82f8c0bd0507825de906c48aae221604628a05c0822636210f303ba818340f8816508823c0d3622c6216513d601c4c0b8001d0027301eb20f5a0),
(0xad3579bc6eb0157e37a66fa6b0b7c,0x14e602d13853091301e2607680),
(0x12612d26b46f4,0xd930852296bc5dc02f1c126e82274c3624ae104628c29c502e041131b10c2a0139a4154060d02b9c572226c933329853061400385051b08ca00408005b27ee0be205942208f034d89800cd5a6842316310b28929241e605ee03d601c4c09cc01d003d6817000f590),
(0x4ae7ac9ac0052cf725c91e6f7eb7d,0x2fdc0bc8038811c289d4c036268c5140b80d8847400e260),
(0x4b45ac9ac1e6e47779c8a411686d1,0x3fc41e5224be239d141e41274024521c409d305ff02f3427a510e2c5c4c09cc0),
(0x24c25a4d69e6f39d,0x29a82e4c1fe24983177008504e1000b52184f034d087024626081a98e142156045722d78a6fc436c4667113a82540210a2db4071a08e5c43606fa9178e0b3ac80b6428013eb0b1a88d5a684235c583da4034a00af11bf0bd0c9ff428ba2214825581722214732351c2a8139a4665330018b9418340f8816508853060f00852285483ba80c44069b11631023c129241e607ee08b28939803a005ee0389817000f5807ad03d641e260f5b0),
(0x12612d26b4f37,0x9bf02d7834f048ae06c81855886d8a14028ed05f393f7c2158044c08550273485ca0c1a05c88a5580cca642900a60be205942208f014009f5858d4469b130019888058c4949283c02148a1520eea0165107981c4c0bdc03b4027301eb00f5a05c000e801eb60f590),
(0x12d05a4b3778d9344d60f369acd6762744994ac91b8d3248c,0x29cc1a626e7b375a08914921c23a921c40b15c5384423b141999e5c027c6b9d060b982c0d37e44b912d78389817b809cc0),
(0x9684d15acbd659ee6b912522d0d1ad1b9dfad69a3a8d1,0x1c5600ca14b9196a496e404be002b00e404e16478e04c188b9413980e260),
(0x4984b49ad1b46738b7e,0x122002b2493a25eb003280ca82122059f8094014f40fd7179103b80215e026a130b88d38c04c428013eb0b1a8971601b622f2029841ff02457285702a3c07162fc614f00bd0c9ff4215404460869c4d362fd4231103e205942208f07ee08f5498ae28ba23a68af4c9fc2282d043309af0d4e64af9235698b188594494920f3039f84c022258149a0ad68a15a09cc07d803d68170003a0078983d641eb00f5b0),
(0x24c25a4d68da339c,0x25c80ac0015016fe042c00252202524211ae2c0c44094920f302be484b0293415ad10b941f102ca11047817900d3622c624460869c615a02ca271302730170003a007ac83ec01eb00f5a0),
(0x9686b0148345c8f246e35c8928d1ab7f,0x7c581c2c9046473a284a8a5c842a02e260),
(0x4984b49ad1b44da646b,0x2aac0afa0564036e80cd848d0072e23508a0f4887620f7154e038a85ca60c5710c0122248944246a374e181202124814215a21b64c1e5224be239d119b49f44228013eb0b1a8a0f00852285483ba81ff02457285702a3c07162fc614f00af4c9fc2282d07a193fe842a8088c10d389a6c44b0293415ad12be49fa850ad031100b18929241e607c40b284411e0fdc116510f54917450b107ac83c4c13980b8007ad00e801f600f5b0),
(0x24c25a4d68da2248,0x20f40d42443b10c011cb8c9102b3933e209d345d68241032351a3505e440ebd349d141e988144fb1183c8856485d24b7228598091487524388114009f5858d450b1057d1c2c81ff024572530842b8151e0fc614f00af4c9fc22f4327fd0855004b02af927ea10f548bc8038b117282230434e2f8816508823c0d362a78149a0ad68917441b62416842b40c4402c624a4907981fb822ca27ac83c4c13980f5a05c000e801f600f5b0),
(0x12612d26b46d1,0x260c1e44270b159f9aacc84a00c571569911a8cca8036324be1032841ce65a9285a042c408ae4a61085702a3c0bc8038b145d10f549fb82b8b031103f5095f241b6212c0a4d056b44154017282230434e2f8816508823c0d362fc614f00af4c9fc2282d085683d0c9ff422c621651252483cc09cc071303d6807400b8007ac83ec01eb00f130),
(0x4b4579bc6d6b2f59014bcd99ee26fcdf34dc91a8d1,0x83d0350906008532472e3235185088a6a47d9349a9a9441726078e06c98260c5eb209cc0),
(0x93096935a,0xe9a109e4235199b460f4c889144e93f5c5dc010b602d78a8d45a684245285100e049ab866260197040d4e1400385016d842d41f8c29e015e9922305fc2293410d38a0b416b450ad083c02148a1520ceb204783ba81fb8228013eb0b1a88d362b8b0311002bc46fc2f4327fd08b188594494920f3022e897b803a007d802e001e260f5a04e603d601eb60f590),
(0x166eaf378bcd6f37cb7c,0x9a300bf1a660c89807680),
(0x24c25a1b40d2315a,0x10a3083d0268c448a432e016d82e2c0c4410b80850042dc058c42ca24a49079807aa4f5a01d0027301eb00b800),
(0x4b478b8920da86918ad9ae12b28f5,0x1f420a33150a09428929c666d1),
(0x24c25a1b411a0697,0x6eb808a0159e00ad12e20107c5a5a6f1c230f099b090a467d7283c106c48b060259320893f0496fe0a14020493e844c082a33177503e20594230b801ea91d0c812250ba029000db4147a70a007cf0873c42fc032e05c5818882172088917eb8a2749dc0008f06ae18e14176842db07b480694129241e6016310b288ea250b7071303d601700076804e600e801eb40f590),
(0x12612d0da08d0,0x176e09ef35de1093c4c7a2a4305520a40080642a1116a718cb04ae22307232803f90121e42ef229d93f044b0621b100ef0142861760743285d01480039e236d00bf028f4e1720889144e93f5c5dc00c6a27c40b284411e0f9e11bf0bd0c9ff428ba285000cb81716062205da10b6c1ed201a5016310b28929241e606ae18e141398076807d800e8017000f5a071303d601e260f590),
(0x12612d0da137b,0x26dc1a22290221b882e4c8b8803fe340288c1c8af4234113a1922f81ed61083157613c54439e27b72841113284ca00fa107850b1a886fc28ba26ae1c2e0214010b701ea926004b5e270b285103f18459228aa17d880914865c02db05c5818881de22f4327fd08b188594494920f300e14130630bc03b402e00139803a007ad03d6017b80f130),
(0x12612d0da0f38,0x20f010810429129e05c280a14345d13ba80f740f9e185c04280216e03d5252883ec421780245219700b6c17160622016310b28929241e601c2842f407400f5805c003d6813980f130)]
private def learned15 : Array (Nat × Nat) := #[
(0x9309686d0,0x83b805f8dfbe093500de199f4de2a436211fd83f048f3070be02d78c2881f8c22c914550bec4217810b8012290cb821400ef111c280b6c1f102ca1104781800de864ffa15c581888058c42ca24a4907980b4830b701ea927301eb00bdc01d002e001eb40f590),
(0x12612d16faf39,0xf8b034392d108efe107907fc0c1e8436c445728518c2b813462a78137503f3445a2617e35df82fdcc39e424521d490e2041ce297c17e190fd4077e0534045d10f5480b64fdc17c40b284411e060033110252483cc075123dd042dc1f3c22c6216510e2c617e0f1303b403898139803a007ac02e001eb40f590),
(0x4984b45bec5691ea6b4,0x3fe0168826a617c59192c8d0e43a9217489dfc17ac107a106500f549f102ca110478425c14f028ba23dd042dc1f3c22c6216510e2c617e076804e600e801e260f590),
(0x25a0b4166e4d13574d6e2b46b5,0x1702089c205210b948e6e22ab22d41bb2453464560048201e40c48a069b116311d449c4c076807ac02730170003a00),
(0x12612d16fb15a,0x32901fc810a328608c30807aa4f8816508823c17160622016310b28929241e6085b843001eb00b8007ad00e8013980f590),
(0x46e79c01205248f4,0x2440441079103f90130009cc0),
(0x930968b7d,0x20f2066d10db143101b0e0d8527d58bdf415480213271719a24834625c4045f02300575643411597891b49ed6075712e890ea4860e4f1515308073c57ac0743225c803280c566f24032803bbc1e142a1410bf028f4e18610c0063513e205942208f005788df85e864ffa11631252483cc08ba219408e2c52aa10bf016512e000ed009cc078983d6807400f590),
(0x66fcd1ad1d235a34d701be1,0x75603000cf482f930),
(0xb37017cd6c8dd15ccdfb4d9a2e6b41241de8d1a24a1482df9a3a048,0xc180fb7119b095f40dba07e914ba0019c01b20915239b8c3181d386f8b238591ce8a0f203a92),
(0x12612d05215bf,0x12016e42d9307d883c884820420a044e0a454971a44af234d8c31c04d4234e3013142c808da03a92530812e41ff026a612280c25c0f740f9e17860a8b85b3c2bd60065043081716062207c40b284411e0a7810bf1a2e89172444c085c0a13ce18a094920f300b18871630bf085b83ba8059443d524e600e801eb40f5903b403c4c1eb00b800),
(0x930968290,0x195a093f33d20914c0e6e50c8075e9c31c04d4234e3859000989dd4084f345c93c30545c2d9e17fc091b407524bd6006504308171606220530812e40d4c2450184b829e042fc644c045d11ee81f3c238b185f842e0618a02c621651252483cc03d5285b83e205942208f03b403d6413980f5a01d003c4c17000f580),
(0x4984b4,0x8480424851da41b63864805f8dfbe10b8122604314216e02c624a490f54859441e603b400e8013980f5a0),
(0x4b559ba3d337eaf3,0x105a05a4233292f54436008ed27ef805245c922ff0242118774930009cc07ac01da0170003a00),
(0x1262cdd1e99bf,0x416816908cca4bd510d8023b49fbe014916aa1b47c529230cb0865001184d3621dd24c000b0053980f5803b403d68170003a00),
(0x1e36f595ac92c4098f37bf089a9674f5c4cebefc0926b4,0x4a78355400520be300d5097a0925c21b121c283d2812744b51206503ec81ec42f8c00a60b898074009cc0),
(0xf1b7acad6496204c79bdf844d4b3a7ae2675f7e049,0xe9805600493885c0574a30cd04ab03d8857960fa300a60b89813980f580),
(0x16b2f371681bc84da6d1,0x497034d012aa0f4a2),
(0x57ba3d337caf2258bcdd5a626a9ceace85a0b7c,0x129e0d55001482f8c035425e82497086c4870a10cf071401e3c55c4208e12b009cc8a19c0d1d017c90858100e4c633842909d49f2e2147300b0bcdc51c825d815691a9f41f180fa300a6080c08cca6d54334d8877493000e2601d002e0013980f580),
(0x2bddeb2b17cdf2bc8962cf79ae5efc4d4b7d,0x2f8c1aaa45e824970c2a94f1e2ae21047095804ea600c724628955c442c036212089b47c408c2d8f07c603e8c17000e260),
(0x15ee8f4cdf2bc8962f3756989aa73ab3a,0x70a072910d898fcc4bd00c5020d512b884ac02732201494338129e4f3d28680976054fa0b9117c603e8c00604f97110b00f2c1a3a02f92403942149aa86016179b8b18cc4ea41473868827348c9c66c930a60a3904cca6ad2334d88774930003a004e60389817000f580),
(0x15eef1757911e4098f371353d7133a258,0x5f1835548bd0492e10d890e14219e0e2803c78ab88411c2560179e81d4c11c825d815c88be301f46014c134d88e80170009cc0),
(0x498af747a66f95e4f37,0xb9e10d2046292b8421a602160631989d49f2e214738688227480b649cd27c601b24ccca614c186503b8011c8264e35691b63c14fa0949134d8877493000e2604e603d60170003a00),
(0x1262cdd1e8af2,0x1a5a0f1c220f918784b88666c216712b3cc4b267d724970adfc184a21b1280428e1407ea22a3271401b384822489d27de8851c0ac02f5101ce809d44ea602ef12e29375c4e6a236d03a1913088734237306be031c8cf0a22b62048920b49fa850d4053e8363c00544d1f14a48c3281dc00046134d88774930002c0186603d601700076801d0027301c4c0f5a0),
(0x1262cdd1e8f36,0x83e0d2d32e21bc70959e661e15bf819b0859c41de23eb941e08362438501fa8873c5dd40560112c9bcf40ea6017e06eb890448e6a236d03a19268c06e610b806be031c8d0a20091241693f50a1980b8b031103924513a4ee001df83e2059422fe202f8810248d4822ef126113fc0a1aa01dd24c0043281eb00b8001d0027300ed00e260),
(0x1263d6737c4b035812e44d4f3967bcd72f7eb7d,0x83c035545dd40be3079e82ef48bd048c512ab888582154a362120898efc1f102ca117f103d601c4c09cc0),
(0x93166e8f4,0x8ed0842989d49fbe046a30a39913021ae09cd236499994c29830d601778a27489844e4917f103fc0908466ad331101800cbe210d5086601a6c5e6e2ee000ee92600219409cc07ac01da0170003a00),
(0x23d44d4af367bcd608ef57e3575600af8b7ccdf4e7567468f,0x4728038082b2456013a60bb38124e308516da025380f2c046a34448bcdc5dcc2f0813c70be544700469b14a603bf84a76207e071303ec0170003a00),
(0x26a79b91dd6b268e,0x1d3016e40f34225f00e145fe24a51177008b3c4a76207e03329b89807400fb005c003d6013980bdc0),
(0x12d51ea26a579b3de6b0477abf1abab0057c5be3ce8d1f9be,0x43640b9e4be71),
(0x25a8a451ea26a56993455e6f37,0xa2e08d92155112840fc42305035e186c0a1b605a211a71b114dbf8415922b009d30524e2b5204a701e5811122f33178409e385f2a30da00a39bf7c06c4478224a7923148e6a4a960724880c0939a453b14a601a6c486a086130ab8098cc486607e077f08e0092ac066530a60b89813980f5803b403ec0170003a00),
(0x59b89a895d3590261ab99f657a59e347523a248,0x70a09c920d898ea44fae05ea228b932c84ac023a00),
(0x38ac5e88ee249,0xfd4084013a61943c97000e260)]
private def learned16 : Array (Nat × Nat) := #[
(0x47aabccd22f1dbf0cdf88db1bf,0x6fe02538069c03a50),
(0x13512b809848f67d95e8490692,0xe14139241b1339d09f5c02b223a00),
(0x1260a4566e26a2572bcdeb2cf77ae234891ef1d8ce33ecaf4b5adf05f8677e248,0x83c034d01aaa24880712043801dd400ff14a78a36421ba6967025082c6861be09a606590958050a20c93144488fd887f4267217d1817c41dfc245d23c288a8496b450dc07c40b28440b650d808650389817000fb00),
(0x24c148acdc4d44ae579e6fde78cf77ae234891ef1d8ce67059f657a,0x2d3c18ec30de14b91c3840fc42129135e1acec55f24d7c32848a26c01442771144488fd887f42672134f9a5fcd4e42ef607c189f584f0a22a125ad143701f102ca1102d9436021940e2605c003d6c1f600f580),
(0x931eb2f5c25801604b002f136a47522e693,0x20f0062d16aa899b01c480b800),
(0x930522b3713512b95e79bf79e33ddeb88d08ae234a33939c,0x70a091b10d899ce84fae0159187181200094203a5322e9269802522cb2164893ba80ac02a9636a6903fc4ea6073517db83e4ca1c405c717428809490a2089b07ef80b44c8786149172489a7cdf460a72177b03e0c4fac2785115092d68a1b80f8816508816ca1b010ca02f883bf85e520f3311d0038980ed00b8007ad83ec01eb00f130),
(0x33dc95c24802609a891e692,0x70a091b10d899ce84fae0159134d8bbf847400b800),
(0x9615e6b397acbc6c8db9bf148d6744d88f5,0x13680adc2cb221159a640934c2a963),
(0x24c9bd66feb3a8f4,0x56e00dc18e5085de30d81489827301eb00f5a0),
(0x96b57e59ce6fe2b519cace9a4cd68b36,0x4a4147c445d34a8095b80356672f2),
(0x12c09337c0af367be6fc098291,0x8ba03a5109489284547c496714729af5461c810e8021794398552c70e70872830484e162064264891ad493420d4d2131997c4004c44dd00aa015804ea602e500ab810f0d8ae20a617930a1985cfc22d130a48b924577a473710188a9349fb820ff134d8c27009844435086503e20594226c201c013f3c1dfc2f5805c000e800ed00f130),
(0xcf7257013052048f,0x6d004a00f2207840b0484a222380234d8bbf8570003a00),
(0x12d6afc48dcdfacdcd1939d,0x73b82ab857aa21b00),
(0x24c25712c005e04c1461a30dea8b4,0x362107801c2812489ff003a00),
(0x96049957eabd12b9eb24b05ac8b4091b9bf79d013277e28c1369ad166e68c,0x3850867808948362707801670a640164a087125571c3b013f810eb0865000989dd403a00),
(0x25812633deafc4ae59c92c16b39bf0264efc51826d,0x1aaa0d7b0497095b88362413b31c2801e0912c2ae42397943b44e7e442f278110e0081fe25af126e805501f102ca1134d8bbf85fbe043c30a48b924619403a007ac01da017b80b800),
(0xaf624cdf02bcd9ef9bf,0x8b90863d22e041020b3b23c489424469c6e2a1463182ac4c8a28233317112f88090088921678b9a8951e091b027908e1456e4249f031309e3821dc0567255d8364c0e16485e17948c3a8196230e90433080c45cfc2ca6021e18b44d49a509c07db83c304292226332f8825301c9224c2221a84328004c4eea07ee083fc49ba015402b009d4c05ca0f88165089b080d362efe139a8855c07004fcf07ac83c4c17b803a007ac01da017000e260),
(0x57b1266f815e6cf7,0x63a0f26241690e5896d026c9233612a588bd050d723eb943a8513a42ce279483b8020f04d9315fb8c2a94cfa2817051e90a7c08d4021603a18060021de056012d789d4c09ba02e500aa03f705dd40f881671103fc5c922ca110c7898880be2069b121a81b0802ae0243377f08e008e6a30ca07e783d6013980b8005ee00e800ed00e260),
(0x9319ec4b00141ad11a4f5a,0xd0e018127d88069092600d500),
(0x1266f819ecd1759c92c26f84d10141ad11a28b8,0x126e045d30ff913a44ae86da2335d93ed8829221a4338588eb81c2a4180139b8860454c20b4b314f9a850c50e66871878812e41b2243fb37c581b201ed60ee8172489308a194006431990bec40ed009cc0),
(0x3ce44de6d1,0xa09cc0),
(0x145c8d86b8,0x1a0b800),
(0x1e384d0,0x1e03a00),
(0x1a35e7e8b1,0x220f5a0),
(0x11a68d0,0x2c03a00),
(0x2df273ad3b,0x340f590),
(0x2dec1739c1,0x3607680),
(0x1cf0d5ecfd,0x3a0f580),
(0x15a448c,0x420bdc0),
(0x1a362828b3,0x440f5b0),
(0x1e382d0,0x4c03a00),
(0x2b4e2f6d19,0x4e07680)]
private def learned17 : Array (Nat × Nat) := #[
(0x22c8118253,0x500e260),
(0x2be4962f7b,0x5407680),
(0x1ac40daf41,0x560f5a0),
(0x4df415ed39,0x680f590),
(0x3c5ce706f3,0x6e0b800),
(0x13d5e7e251,0x700e260),
(0x11bc518249,0x7e0bdc0),
(0x66fe6f6739,0x9607680),
(0x14e6702255,0x9c0e260),
(0x2decd7206d,0xa007680),
(0x234d17913d,0xaa0f130),
(0x55f5e38d59,0xb203a00),
(0x92c93a9c1,0xb40e260),
(0x22e56f693c,0xb807680),
(0x66fc13297b,0xd407680),
(0x234491ef3d,0xdc09cc0),
(0x95e48e,0xde0bdc0),
(0x26b1138,0xfc0b800),
(0x2c5c8da6b3,0x11c0b800),
(0x9684af,0x11e0f590),
(0x2be4d62f7b,0x12407680),
(0x1b44d7cf3f,0x12a09cc0),
(0x1cf0df2f7b,0x12c07680),
(0xda86d1,0x13c09cc0),
(0xe286f5,0x1440fb00),
(0x5a62d0,0x14c03a00),
(0x145d270494,0x1500b800),
(0x4df1e7113d,0x1520fb00),
(0x1af8d7b,0x15c07680),
(0x1ab0d19,0x15e0b800),
(0x92c93297d,0x1600e260),
(0x9a224f,0x2c413980e260)]
private def learned18 : Array (Nat × Nat) := #[
(0x1700f41,0x2dc1eb009cc0),
(0x11bcda2249,0x1700e260),
(0x273937d,0x17607680),
(0x1a6ecf6,0x18009cc0),
(0x4def382139,0x19007680),
(0x44e4da6698,0x1920f130),
(0x13448d86b4,0x19409cc0),
(0x1e2c6d0,0x1a003a00),
(0xde86b5,0x1ae0f5a0),
(0x12e449a138,0x1c40e260),
(0x2345e7268f,0x1ca09cc0),
(0x11e449277d,0x1ce0e260),
(0x11688b1,0x1e20f5a0),
(0x2bcc96204d,0x1e40fb00),
(0x1345e7a4bc,0x1ec09cc0),
(0x66fd6f7be1,0x1f207680),
(0x51802a,0x1fa0bdc0),
(0x22f715a,0x2000b800),
(0x93c1704d9,0x2240e260),
(0x33dd6fcf5f,0x2280f580),
(0x1b45e72738,0x22a09cc0),
(0x12c5e7a04d,0x2340f5a0),
(0x123627e8b3,0x2580f5b0),
(0x227ab3c,0x25c0f5b0),
(0x1672ad8,0x2660f590),
(0x33e5efa6af,0x2680f580),
(0xd5e68e,0x2740bdc0),
(0x145d1f0490,0x2860b800),
(0x16f8f3d,0x51c1eb009cc0),
(0x12e737eb7b,0x29207680),
(0xd5e46d,0x52813980f580),
(0x1e6ecf6,0x29809cc0)]
private def learned19 : Array (Nat × Nat) := #[
(0x2b4da2e6af,0x2ae0b800),
(0x4aa054,0x2b00e260),
(0x22e22728d3,0x2b80f130),
(0x93dafa4d9,0x2c80e260),
(0x15b448c,0x2d20bdc0),
(0x1a4c8d6917,0x2ee0b800),
(0x23c0f1e,0x2f003a00),
(0x3c5cd306f3,0x2f40b800),
(0x22c0f16,0x2f603a00),
(0x1e2c4d0,0x30c03a00),
(0x33e5efab3c,0x31c0f580),
(0x1e82b40,0x3240f5a0),
(0x1c5d270694,0x3260b800),
(0x92c9320b8,0x32e0e260),
(0x9e6251,0x6641f600e260),
(0x237cf1c,0x33c03a00),
(0x2bcde2e0b1,0x34a0b800),
(0x13d4168251,0x3500e260),
(0x1ab4ad6,0x35c0bdc0),
(0x14e66f649c,0x35e07680),
(0x1254496941,0x3640e260),
(0x26fef39,0x6e01eb009cc0),
(0x2344d1ef3f,0x38409cc0),
(0x2b4e27f3e1,0x3860f130),
(0x49a02c,0x3880e260),
(0x95e48c,0x3900bdc0),
(0x14f6782255,0x3960e260),
(0x9248d66a1,0x3980e260),
(0x16b0b17,0x39a0b800),
(0x11b56f66b9,0x39e07680),
(0x1e2c0d0,0x3ac03a00),
(0x1e2c8d0,0x3ba03a00)]
private def learned20 : Array (Nat × Nat) := #[
(0x1b448def41,0x3ca09cc0),
(0x9684b1,0x3cc0f5a0),
(0x9bc05208c,0x3da0bdc0),
(0x33ddeb357d,0x3e40f580),
(0x2ce26f4cfb,0x3ec0f580),
(0x1a35172b7b,0x3f407680),
(0x2bce2724b1,0x4020fb00),
(0x66fe27d17b,0x41007680),
(0x3c5cde6471,0x4160b800),
(0x1a3516226b,0x4180f5a0),
(0x1b3cada,0x41c0bdc0),
(0x1b45e7a77c,0x42209cc0),
(0x2af6b17,0x86c0ed00b800),
(0xa284f5,0x43e0fb00),
(0x95e24d,0x8841eb20e260),
(0x1b4492846f,0x44809cc0),
(0x245ca70493,0x44c0b800),
(0x93c0d468e,0x4540e260),
(0xb4405e094,0x45e09cc0),
(0xa340568b3,0x4720f5b0),
(0x924d3246b,0x4760e260),
(0x2b4eafad17,0x4860b800),
(0x92062e478,0x4940b800),
(0x924d7e46d,0x49c0e260),
(0x492028,0x4a80e260),
(0x16b0f39,0x9541eb009cc0),
(0x12e56f79c1,0x4b207680),
(0x1ef8f7b,0x4be07680),
(0x2b4eafed17,0x4c60b800),
(0x15f0f39,0x9ac1eb009cc0),
(0xb45e7a25c,0x4dc09cc0),
(0x2338f1a,0x4e003a00)]
private def learned21 : Array (Nat × Nat) := #[
(0x93567e4b5,0x4e60e260),
(0xa44da6b3,0x4f00f5b0),
(0x235162054,0x4fc0f5a0),
(0x16b0b19,0x5000b800),
(0x44fd1e6491,0x5060fb00),
(0x1b38d7d,0x51207680),
(0x12c409af41,0x51a0f5a0),
(0x1e34cfb,0x51c03a00),
(0x3c5cd228f3,0x5400b800),
(0x26b1136,0x5420b800),
(0x11e4ef6249,0x5560e260),
(0x15a48d3,0x5580bdc0),
(0x13d4128251,0x55a0e260),
(0x24fc496495,0x5640e260),
(0x2be5162f7b,0x56607680),
(0x2b95a4253,0x5680e260),
(0x2454496493,0x57e0e260),
(0x166eaf6,0x5800f5a0),
(0x1e2c2d0,0x58c03a00),
(0x66fce7c77b,0x59a07680),
(0xd1826a,0x59e0bdc0),
(0x2b4d6f513b,0x5a20f130),
(0x11a88d1,0x5a409cc0),
(0x19eeaf6,0x5a80f580),
(0x1345e7e49e,0x5b409cc0),
(0xda046e,0x5b603a00),
(0x1a362728b3,0x5b80f5b0),
(0x1ac80d8253,0x5bc0e260),
(0x92d27a495,0x5c20e260),
(0x235162f41,0x5c60f5a0),
(0x12c409af39,0x5ee0f5a0),
(0x55e02d,0xc0413980f580)]
private def learned22 : Array (Nat × Nat) := #[
(0x5efd9f2f7d,0x6080f580),
(0x234491ef41,0x61009cc0),
(0x4ded272095,0x61407680),
(0x4efca7a255,0x6160e260),
(0x2df9f7ecfd,0x61a0f580),
(0x11b4d62494,0x61c0f5a0),
(0x1a4e2f6919,0x62c07680),
(0x2c5eafab3c,0x6300b800),
(0x4e71674cfd,0x6440f580),
(0x2282f40,0x6460fb00),
(0xde86d1,0x65009cc0),
(0x134416804f,0x65809cc0),
(0x356449e4d7,0x6600e260),
(0x66fe6f6139,0x67407680),
(0x45ed278919,0x67a07680),
(0xe286b5,0x67e0f5b0),
(0x44ea73d57f,0x6880b800),
(0x2f7f79e,0x69207680),
(0x13d40e8251,0x6960e260),
(0x345c9704d3,0x69e0b800),
(0x11b627a6b3,0x6a20f5b0),
(0x93496a074,0x6a60e260),
(0x1670f39,0xd641eb009cc0),
(0x1e38cfd,0x6b603a00),
(0xa311682d1,0x6c809cc0),
(0x12566f6939,0x6ca07680),
(0x13448d4694,0x6cc09cc0),
(0x22d1670917,0x6ce0b800),
(0x2df99f6f9f,0x6d40f580),
(0x1a340d68b3,0x6dc0f5b0),
(0x123627a8b3,0x6de0f5b0),
(0x2c5c91a8b3,0x6e40b800)]
private def learned23 : Array (Nat × Nat) := #[
(0x12e449ab7f,0x6ea0e260),
(0x1a3c8d68d3,0x6f40f130),
(0x1b4e27e69e,0x6f60f130),
(0x1a2ccf7,0x70003a00),
(0xa01a2274,0x70609cc0),
(0xda026e,0x70a03a00),
(0x22c122eaf8,0x7120b800),
(0x12d0da246f,0x71609cc0),
(0x11e4492138,0x71e0e260),
(0x2271137,0x7240b800),
(0x924e7a475,0x7360e260),
(0x1e726af,0xe741eb009cc0),
(0x13e44a2138,0x73c0e260),
(0x235172b7b,0x74207680),
(0x3c5de7d57f,0x7580b800),
(0x24e4496495,0x76e0e260),
(0x93577e4bd,0x7740e260),
(0x1a348d68b1,0x7760f5a0),
(0x12e449a078,0x7780e260),
(0x1345e72478,0x77e09cc0),
(0x96624d,0xf101eb60e260),
(0x66fe6f7be1,0x78a07680),
(0x33e567cf7f,0x78c0f580),
(0x12d11e6491,0x79a0fb00),
(0x2bccd286b1,0x7ae0fb00),
(0x95116228d,0x7c00f5a0),
(0x44e26f917b,0x7d607680),
(0x15ac68c,0x7d80bdc0),
(0x3c5c9304f3,0x7da0b800),
(0x234491ef39,0x7e009cc0),
(0x1e7e0af,0xfc81eb009cc0),
(0x9248ea741,0x7e80e260)]
private def learned24 : Array (Nat × Nat) := #[
(0x1b45e726b8,0x7ea09cc0),
(0x9505228f3,0x7ec0fb00),
(0x4d64a6e255,0x7f40e260),
(0x2345170f39,0x7f609cc0),
(0x44e49a6478,0x80a0f130),
(0x1ef6cf9,0x10240ed00f580),
(0x1ad0d1e8d3,0x8140f130),
(0x1505a202f,0x81609cc0),
(0x22c491af3d,0x81a0f5a0),
(0x345c8de6d3,0x81c0b800),
(0x9285a2494,0x83009cc0),
(0x15b048c,0x8340bdc0),
(0x1a35e828b1,0x83a0f5a0),
(0x33e4d5e738,0x83c0f580),
(0x134492cf37,0x85209cc0),
(0x15eead6,0x8540f580),
(0x2b4d6f913d,0x8580f130),
(0x2b4d670d17,0x86a0b800),
(0x33dd6f4f5b,0x8780f580),
(0x1b45e7a69c,0x87c09cc0),
(0x245da708d4,0x8840b800),
(0x12e56f653c,0x88a07680),
(0x16f8b7b,0x89807680),
(0x66fcd3297b,0x8a007680),
(0x66ff7c217b,0x8a607680),
(0x1b4e27a6bc,0x8a80f130),
(0x92c93297b,0x8aa07680),
(0x1d0496495,0x8ac0e260),
(0x15ac48c,0x8b40bdc0),
(0x26f6f39,0x117c0ed009cc0),
(0x2c0496491,0x8c00e260),
(0x1b45e7a6bc,0x8c609cc0)]
private def learned25 : Array (Nat × Nat) := #[
(0x235162f3f,0x8c80f5a0),
(0x345cd706d3,0x8da0b800),
(0x12508e26f3,0x8e40fb00),
(0x1b44ef4f3b,0x8ec09cc0),
(0x1b4416806f,0x8f009cc0),
(0x9205a6474,0x8f80f130),
(0x12652f653c,0x8fc07680),
(0x1a311686d3,0x8fe0f130),
(0x12c409a074,0x90a0f5a0),
(0x3c64de717b,0x91607680),
(0x4efd6fcd3d,0x91a0f590),
(0x11e4492098,0x91c0e260),
(0x2b3957b,0x92607680),
(0x22c491af3f,0x9280f5a0),
(0x1a2cad2,0x92a0bdc0),
(0x15b0917,0x126417b80b800),
(0x91e48c,0x9380bdc0),
(0x11b4d62f3f,0x9400f5a0),
(0x9248d669f,0x94c0e260),
(0x33e4d5ef7f,0x9540f580),
(0x2b4e27b3c1,0x9560f130),
(0x2decd7273c,0x95a07680),
(0x134516848c,0x97209cc0),
(0x19eead6,0x9740f580),
(0x12d567337b,0x98407680),
(0x34e5781381,0x98a0f590),
(0x2bce27e6b1,0x99a0fb00),
(0x22e737eb7b,0x99c07680),
(0x2782f3d,0x133c1eb009cc0),
(0x345d1a6938,0x9aa0b800),
(0x92411846d,0x9ae0e260),
(0x66fe6f6539,0x9c607680)]
private def learned26 : Array (Nat × Nat) := #[
(0x11a08b1,0x9ce0f580),
(0x14e66f6255,0x9d807680),
(0x22d09a648c,0x9dc0f130),
(0x15b48db,0x9e00bdc0),
(0x12508da6b3,0xa000f5b0),
(0x15b468c,0xa060bdc0),
(0x4dece72075,0xa1607680),
(0x670528097b,0xa1c07680),
(0x1c54492473,0xa1e0e260),
(0x345c91e8d3,0xa220b800),
(0x1b448def3f,0xa3209cc0),
(0x22f22f6919,0xa3607680),
(0x2d0492475,0xa440e260),
(0x12e449ab81,0xa500e260),
(0x4def3833e0,0xa5807680),
(0x950da226f,0xa5a09cc0),
(0x2345e7697a,0xa6609cc0),
(0x1345e72498,0xa6809cc0),
(0x2272f38,0xa760fb00),
(0x4df5a737c1,0xa7c0f590),
(0x2b4d5f0d17,0xa860b800),
(0x19f2af8,0xa8e0f580),
(0x9248fa7bf,0xa900e260),
(0x12362728b3,0xa960f5b0),
(0xef877b,0xa9a07680),
(0x234811c253,0xaaa0e260),
(0x12bdf7ecfd,0xab00f580),
(0x9248da6c1,0xab40e260),
(0x33e5efe4af,0xab80f580),
(0x14ec2f4255,0xaba0e260),
(0x1e76cfa,0xac409cc0),
(0x1a34ad2,0xaca0bdc0)]
private def learned27 : Array (Nat × Nat) := #[
(0xa4de6271,0xad80fb00),
(0x1a3e2728d3,0xaee0f130),
(0x11688b3,0xb000f5b0),
(0x12e56f604d,0xb0607680),
(0x1b4e27a69c,0xb0e0f130),
(0x8e84af,0x16501eb009cc0),
(0x23cc92313d,0xb2c0fb00),
(0x950de6271,0xb2e0fb00),
(0x2bcd16248d,0xb420fb00),
(0x4dfda72bbe,0xb4a0f590),
(0x66ff7c277b,0xb5007680),
(0x924d7246d,0xb520e260),
(0x134e27a47c,0xb5c0f130),
(0x91824a,0xb5e0bdc0),
(0x1ce66f79c1,0xb6207680),
(0x2df497224d,0xb740e260),
(0x2be737ef7b,0xb7807680),
(0x3e7d9f64af,0xb7a0f580),
(0x96224d,0x17381eb40e260),
(0x3cf4d6206d,0xba60f5a0),
(0x2ce449a4b5,0xbaa0e260),
(0x22c451a02b,0xbc60f5a0),
(0x11acd1a8b3,0xbca0f5b0),
(0x2e01a6f361,0xbcc0f590),
(0x1e7e4af,0x17ac1eb009cc0),
(0x2bcde2e4b1,0xbe20b800),
(0x2bccd63141,0xbf00fb00),
(0x6704e8077b,0xbf207680),
(0x11ad1e6691,0xbf60fb00),
(0x2bcde2f57d,0xc000b800),
(0x66fd6f6b3e,0xc0407680),
(0x1248da6b1,0xc0c0f5a0)]
private def learned28 : Array (Nat × Nat) := #[
(0x95e04d,0x183413980f580),
(0x1e7acfc,0xc1c09cc0),
(0x49604a,0xc260e260),
(0x2bcde2e6b1,0xc440b800),
(0x2b891e24b,0xc500e260),
(0x66fd67337b,0xc5607680),
(0x1672af8,0xc6a0f5a0),
(0x3ce48da6b1,0xc6e0f5a0),
(0x11acd3297b,0xc9607680),
(0x2ce416b37b,0xca007680),
(0x12c15f0517,0xca40b800),
(0xde86b1,0xcb40f5a0),
(0x26b2f37,0x19941eb009cc0),
(0x12b0917,0xcce0b800),
(0x1a72b38,0xcd20f590),
(0x11cca70717,0xcd60b800),
(0x1a4cd70917,0xcd80b800),
(0x3dec9784f9,0xcea07680),
(0x34e0a2e4d4,0xcf40b800),
(0x2ce66f6b3c,0xcfe07680),
(0x1b44d40f41,0xd1609cc0),
(0x2cda6b4cfb,0xd2a0f580),
(0x1630b17,0xd2c0b800),
(0x1eb0f17,0xd360b800),
(0x11e4492781,0xd3c0e260),
(0x33ddeb357f,0xd3e0f580),
(0x23452fcf3f,0xd4009cc0),
(0x1e72cf8,0xd4809cc0),
(0x2282b40,0xd580f5b0),
(0x2bcde2f581,0xd5a0b800),
(0x1a35e728b1,0xd680f5a0),
(0x9a85a2694,0xd6c09cc0)]
private def learned29 : Array (Nat × Nat) := #[
(0x2b65678d7b,0xd7007680),
(0x95051a8b3,0xd720f5b0),
(0x2b4da2e4af,0xd840b800),
(0x26baf37,0x1b241eb009cc0),
(0x134496cf37,0xda009cc0),
(0x33e6fc2f7f,0xda40f580),
(0x2345180f41,0xdac09cc0),
(0x2bcc962494,0xdca0fb00),
(0xda06b1,0xdce0f580),
(0x9511a628f,0xdd00f130),
(0x2702f39,0x1bb01eb009cc0),
(0x2bccd6206d,0xde00fb00),
(0x34e57c1381,0xde80f590),
(0x1b7cadc,0xdf80bdc0),
(0x1a480d4253,0xe180e260),
(0x51e28c,0xe1a0bdc0),
(0x9e84d1,0xe1e09cc0),
(0x9242f447b,0xe280e260),
(0x9248da6bd,0xe400e260),
(0x2ce66f79c1,0xe4407680),
(0x2e01a773a1,0xe500f590),
(0x1b448def39,0xe5209cc0),
(0x235162f39,0xe580f5a0),
(0x2df26bad37,0xe5c0f590),
(0x492048,0xe640e260),
(0xaf6259,0x1cd40ed00e260),
(0x14f1af64d9,0xe6c07680),
(0x2c5ce706b3,0xe720b800),
(0x26b6f37,0x1d441eb009cc0),
(0x3c5cd706f3,0xeae0b800),
(0x3deca784f9,0xec207680),
(0x33e577cf7f,0xed20f580)]
private def learned30 : Array (Nat × Nat) := #[
(0x1bd4492471,0xed80e260),
(0x22d491a24b,0xeea0e260),
(0x12c5e7e04d,0xeee0f5a0),
(0x345cda6698,0xf0e0b800),
(0x92c932138,0xf1a0e260),
(0x1e72d38,0xf2809cc0),
(0xd1846a,0xf2e0bdc0),
(0x26faf39,0x1e601eb009cc0),
(0x55fd17c917,0xf360b800),
(0x33ddeb20af,0xf3c0f580),
(0x2bccd1a8b1,0xf4e0fb00),
(0x1e7eb3e,0xf5a0f5a0),
(0x345ca704d3,0xf660b800),
(0x234e27e8be,0xf720f130),
(0x1b548de249,0xf900e260),
(0x2b4e77f13d,0xfa00f130),
(0x1672b18,0xfac0f5b0),
(0x49602a,0xfbe0e260),
(0x1b44efcf3f,0xfc609cc0),
(0x1b44d3cf3f,0xfca09cc0),
(0x1e722af,0x1f9c1eb009cc0),
(0x22e0a2e48c,0xfe60b800),
(0xa4d6226d,0xfea0f5a0),
(0x12340968b3,0x10040f5b0),
(0x16fcf3f,0x20301eb009cc0),
(0x12348e88b3,0x101c0f5b0),
(0x2344d1e26b,0x101e09cc0),
(0x1a400d4251,0x10320e260),
(0x9e84b5,0x10340f5a0),
(0x145ce70474,0x10640b800),
(0x2bcde2f57f,0x10840b800),
(0xd686b3,0x10860f5b0)]
private def learned31 : Array (Nat × Nat) := #[
(0x12e122e493,0x10ae0b800),
(0x227ef3e,0x10b60fb00),
(0x2b4da2f581,0x10c20b800),
(0x11824f,0x219c17b80e260),
(0x2bcd163141,0x10dc0fb00),
(0x2be6fed39,0x10de0f590),
(0x1248e26f3,0x10f00fb00),
(0x1ad80d8257,0x11020e260),
(0x22c409648d,0x11080f5a0),
(0x9205a2474,0x111009cc0),
(0x3c5d2708f3,0x111a0b800),
(0x9504de6d3,0x112e0f130),
(0x23cd181141,0x114c0fb00),
(0x1b38ada,0x11680bdc0),
(0x23116c257,0x116a0e260),
(0x2dea6b6d37,0x11720f590),
(0x22c491af41,0x11780f5a0),
(0x5efde2f57d,0x11840b800),
(0x5efcafa259,0x118a0e260),
(0x234e26e8b6,0x118c0f130),
(0x1e826af,0x23201eb009cc0),
(0x9248d669d,0x11940e260),
(0x1248da6b3,0x119c0f5b0),
(0x9248ea73f,0x11ac0e260),
(0xd5e06d,0x238813980f580),
(0x1a30ad2,0x11e20bdc0),
(0x3ce4d6206d,0x12060f5a0),
(0xa4da226f,0x121609cc0),
(0x14e66fe255,0x12180e260),
(0x13d5e7a251,0x12240e260),
(0x11e88b5,0x12260f5a0),
(0x3c5c9228f3,0x12380b800)]
private def learned32 : Array (Nat × Nat) := #[
(0x9a04af,0x12540f580),
(0x3c5ca704f3,0x12720b800),
(0x2bcde2eb58,0x12980b800),
(0x1a40e2e8f8,0x129a0b800),
(0x5f844b257f,0x129e0e260),
(0x13448ecf37,0x12ac09cc0),
(0x2276f3a,0x12b00fb00),
(0x1e820af,0x25641eb009cc0),
(0x1345e7a49c,0x12ba09cc0),
(0x33e5efb7c1,0x12be0f580),
(0x33f5f7eb3e,0x12d40f580),
(0x11e449277f,0x12e40e260),
(0x12d08e26f3,0x12ea0fb00),
(0x1ac40a806d,0x12fa0f5a0),
(0x33ddeb3581,0x12fe0f580),
(0x11e88d1,0x130009cc0),
(0x12d11a248f,0x130609cc0),
(0x93c1684d5,0x130e0e260),
(0xda86b5,0x13120f590),
(0x2bce27a4b1,0x13140fb00),
(0x1ab0d17,0x13360b800),
(0xe286d3,0x133c0f130),
(0x5efe27d57d,0x13540b800),
(0x1680b1,0x13560f5a0),
(0x15b068c,0x135c0bdc0),
(0x92c93a9bf,0x136c0e260),
(0x256492e24b,0x137e0e260),
(0x11d09228f3,0x138a0fb00),
(0x2bce27e8b1,0x138c0fb00),
(0xb4405e074,0x138e09cc0),
(0x2bce2728b1,0x13a40fb00),
(0x22c48e848d,0x13a80f5a0)]
private def learned33 : Array (Nat × Nat) := #[
(0x250492475,0x13d40e260),
(0x3e74d5ecfb,0x13f40f580),
(0x44e49228f3,0x14060fb00),
(0x273af3b,0x1e380f580),
(0x93496ab41,0x140e0e260),
(0x14544a6094,0x141c0e260),
(0x23419f0917,0x141e0b800),
(0x2bcde2e2b1,0x142c0b800),
(0x3c5eb028f3,0x14520b800),
(0x34e449e4d5,0x14620e260),
(0x2dfa6bed37,0x14700f590),
(0xe80af,0x1e460f580),
(0x33e5efa4af,0x147e0f580),
(0x1ce4492475,0x14960e260),
(0x277ef3d,0x1e4c0f580),
(0x92c2f449b,0x14a00e260),
(0x2bcc8da6b1,0x14a80fb00),
(0xd1e68c,0x14ba0bdc0),
(0x337f57b,0x1e500b800),
(0x1af4ad8,0x14de0bdc0),
(0x345ce706d3,0x14e20b800),
(0x1eb0f19,0x14e40b800),
(0x15b0f39,0x1e540f580),
(0x1a7eb3e,0x14fc0f590),
(0x1e824af,0x1e5c0f580),
(0x2bd9f617a,0x15080f580),
(0x227957b,0x1e600b800),
(0x1a3449246b,0x15540e260),
(0x235491e24b,0x155a0e260),
(0x2df1f3acfb,0x15640f580),
(0x93497abc1,0x156c0e260),
(0x2c5ca704b3,0x15880b800)]
private def learned34 : Array (Nat × Nat) := #[
(0x4e7f3c2d3b,0x15920f590),
(0x27c2f3f,0x1e6c0f580),
(0x2d6449a4b7,0x15b80e260),
(0x1ab8ad6,0x15cc0bdc0),
(0x2c5d2708b3,0x15e60b800),
(0x227af3c,0x16000fb00),
(0x5f85a7337f,0x16040f590),
(0x5602af,0x16140f580),
(0x227eb3e,0x16460f5b0),
(0x15ac8d7,0x165c0bdc0),
(0x5f04afa259,0x16600e260),
(0x1e7a4af,0x1e7c0f580),
(0x33e4a704af,0x167a0f580),
(0x3df273b13b,0x167c0fb00),
(0x14e66fa255,0x16860e260),
(0x49a04c,0x169a0e260),
(0x11e88b1,0x169c0f5a0),
(0x15ac28c,0x16a60bdc0),
(0x15a468c,0x16aa0bdc0),
(0x2b4c15ed17,0x16ac0b800),
(0x1ad1670717,0x16b00b800),
(0x1230917,0x16b20b800),
(0x226ef36,0x16b40fb00),
(0x273ef3b,0x1e8c0f580),
(0x13d5e72251,0x16f40e260),
(0xd606af,0x17160f580),
(0x1a3516206b,0x17240f5a0),
(0x92c932981,0x17300e260),
(0x33f566d35c,0x17340f580),
(0x15a428c,0x17400bdc0),
(0x235162074,0x17420f5a0),
(0x2bc8160253,0x17460e260)]
private def learned35 : Array (Nat × Nat) := #[
(0x1e724af,0x1ea20f580),
(0x2b849246f,0x17680e260),
(0x1e7e6af,0x1ea60f580),
(0x33deb7ef5d,0x177a0f580),
(0xda06af,0x17800f580),
(0x33ddeb2b38,0x17960f580),
(0x1a3627e8b3,0x17a80f5b0),
(0x1e720af,0x1eae0f580),
(0x1a311686f3,0x17d80fb00),
(0x1a5449246b,0x17f80e260),
(0x2bce27a8b1,0x17fa0fb00),
(0x92c91a8c1,0x182a0e260),
(0x25fc93224b,0x182e0e260),
(0x1ad11e6691,0x18620fb00),
(0x22e449648d,0x18760e260),
(0x14544a6074,0x18b60e260),
(0x2bce27a6b1,0x18f20fb00),
(0x9248fa7c1,0x191e0e260),
(0x2bcc05a2b1,0x193e0fb00),
(0x1ac00d8251,0x19460e260),
(0x12e449a098,0x197a0e260),
(0x2d0496495,0x19920e260),
(0x92c91a8bf,0x19a40e260),
(0x14fe7c2255,0x19d40e260),
(0x49e02e,0x1a3c0e260),
(0x1ad449246d,0x1a5e0e260),
(0x1b480dc253,0x1a840e260),
(0x13d5e82251,0x1aa60e260),
(0x4e744aa53b,0x1ac20e260),
(0x22c0118251,0x1ae80e260),
(0x9248fe7e1,0x1b500e260),
(0x6f84b7e25d,0x1bae0e260)]
private def learned36 : Array (Nat × Nat) := #[
(0x94c270519,0x1bca0e260),
(0x9342f44bb,0x1bd80e260),
(0x34f449e4d5,0x1bfe0e260),
(0x1a0253,0x1fa00e260),
(0x9341284b5,0x1c1c0e260),
(0x2ce44b026e68b9ab966c028,0x246010bc8302449f1),
(0x16726b5adf934496a249ce091e19ec8d0,0xb8e0c51259a9b9e4de3a135d03a1013a4559051d21),
(0x166c4d1126345c91c8b4,0x38582984144e52150),
(0x26fc68d24656fd6fcf5d,0x237049f4171a24e90),
(0x134737ef5934a92526b6cf7,0x3f483c305d8a22e50),
(0x24e68be6fe2b935b2483d6cd1a8b52461ae4928479,0x257401fb17458113466ce0737147912d40c94a238e170b134a882a0416033f494ba81e1825de12b001c08227e0cd936e619e3023e030fb1),
(0x337f15c2483d6cd1a8b5569ce026fc06a23c3ce1a3a77a,0x257401fb17458113449d2473715a818e3842c067382),
(0x9a2d17cdf945e2b824b9adbd6cd1a8b5,0x3a2c0c2a51b1027493fd05458073717958492466d40e1627f90474866d211f608e7000204f180dcc366c98420417e30f408f80cad08e0410fb19500a078651e2ffc19770bca45c1e511e0),
(0x49737f4602ce66f57e1,0x74684d5006542db10),
(0x19bfce09c5c49737f45c22f91a4b3925a1ad2fc08d1,0x3e20076452f028a60b4481eba0da210ff8a4dc90426fb628e308ea46634213d034388b7c09b04fb108ca8bdb85e6412640),
(0x68be6ff38291738b892e6fe48d,0x29a42588131b293193ca426da136c02b90c99014b831ba17c584cb825404fde29aa84d28269a4a611),
(0x45a02b88e068c,0x1340059784660268e0ff80),
(0xcdfcdfc9188b4,0x7c580b7c99ec444609b7845c05f6205721088092d89fca2a14370a03da426700ebb19320453c24c4078517c40452047ee5221155a14854a256111019188c5501e52320f1),
(0x24b458bdecd1a2498bd4efc8e1be158d9465278d18,0x1f404688c7780b346482015a8a9a063f4488235af8291c5b1c4640110d0b9b4a2f431eb1),
(0x123116a8b88adbc5c4a468d,0xad4267a063b09610c5c00ab221b305e214dc41bf42c4620810ae6c0e86529f019c0bf4846226ef718938a11026720f6f28f58c3d84bbc281e1223013dc907c31f0087d8bfe841fc4f6b067994ad04ad0411e21fb8bfc00d904ffc19770bca4641e324c0),
(0x22e1a2d15b78b894851915f7bd9a30e2a249,0x281097f92a544904021a10268b9b48e86410214200bbdc46702fd211889a1ace564127308f90b9106330321108ad04b5026905105291383fe862f432a50),
(0x24622d5170f1738c6f84da53bf,0x119c073684b0846e241b306551af1084902fd214350cc3423e010fb17fd0c5e84ad0411e21fb8bfc00d904ffc19770bca4641e324c0),
(0x9188b545c3c5de3715f346092337d59c,0x8cd81f0c43f2096813840966492404fac052b1bd384c4e4248297c0442c178872e700d98be2065840f61079793fa0467013740137997445c064885022201d0ca3e010fb17cf0bfe85ed6092b1981044844ddc4cf726f99b3ec5edc0ffc19770bca4641e324c008f10fdc5fe006c82),
(0x24822e1e2e28c7bdb458d18494269a7004a515b8afbd0273f79e,0xba21373013794bd052d001f9370191c204b3240f0049013e7850aa4f6b0),
(0x48c45c3c5d162f3d,0x17441c0653730442809bca5e82d980124024a0d4ac5376049589e0cdf580cf3221113d384c4e4404197c0442c25b80bc4397384a3c43662f8818cd84b080f862f61079793dbc1fd0321b195a0be785ed609ac27fd0c95065600568208f13ff065dc2f2919078c93023e010fb1626113dca6041121137711b20a2562cf72),
(0x9188b878be6f916315a,0x37d00fcc9be6722714c703db80072533925fc88f2c251a2e6d33c913dd416d24aa914231489451ce735a18d88c410651e2932113794bd048080fe307768116c568e04220088000d8631e0fe1195a0bdac13584ffa18f8043ec589846c82895893dca2f42568208f13ff065dc2f2919078c9301f4c33770),
(0x1231170f17cdf22c4e2b17d28ac57e77e253,0x152a084019a41489c26ea52a5099c94a3441be22b511408cd382608085527b583ff06256242e17e90bfe8631e0fe119770bca4641e324c03a190c44e6f013770),
(0x24622e1e2f9be458def8e2a4d3,0x26e6137529b904de40db02b3628b6088685b1c452729478af10dfc60eed042a93dac24a832b002b4147c00d90512b187d8bf485ff428e72442811100622737809bb83e785ff832ee17948c83c6498011e2),
(0x1231170f17cdf22c6f7c6d3,0x1cba117009128cce4267a086b09610a1044366137a097a0b13089ee483e18f801b20a25630fb19078bf4866ee0ffa1),
(0x9188b878be6f91626d2,0x4dd40e04510506dd82bb09c881158142a93dac1ff832ee17948c83c64a832b00926047c00d90512b187d88c44e6f013770),
(0x48c45c3c5f37c8b1,0x174422b44e032952847aca4e62e6d09bd889bc9de2137c0442811100e86431139bc04ddc22f42568208f13ff065dc2f2919078c9301f3c2f6b0),
(0x51a24839e13c95a71be02409411ac46c,0x159c0b1a06360820cd8fc45602)]
private def learned37 : Array (Nat × Nat) := #[
(0x5792be4a7068e235a2e027115a28b92ca2bab7c,0x58401fece4dc033201af0a8445252494915ff844a044444d220),
(0x15e5be157cdefc96ab7d,0x94909819347c0da804110),
(0x7aca2c15e5be157c94e1e80d1634711ade7013812966faf7f15a,0x1c9612a008b7846e884d8228f32b50b0a84a5e201e29bf8abbca7000f8e118380a7c663c0e751101897c0484421db21fb80f6c53da6d750),
(0x15e4af978e924cd244b57a05efc971be1,0x4ea811c467000c462),
(0x5792be51a159c2499a4896ab3e79f3d02f7e4b8,0x2a781a30d870525d13a18ce081e662f371),
(0x3c5e6f957d,0x227c0b2508b11283024ec2f9e1),
(0x79cbcf51eab7f4791a3449846b,0x3b80113a71e224448208c8b9a333f0),
(0x1eb2f7d79cef85e7a8f557badfd5e424a,0xa8c26bc0e2801d7828a84ac0312a14be0a538023e338506c782524649c0bfb01a08b5d41d0831e729260c7280c82317c1),
(0xf597bebce77c2f3d47aabdd6feaf2,0x25840f88094a948c087ee311d120b8beb4a3c42f2919318c984270c13460),
(0x1efaf39df0bcf577e24b,0x3e20246052c2088e887501f5a490207948c98c64f413460),
(0x79cef85e7ab7d79b4d7d9eebbf45a123c92335a,0x9af0237406e610ea1865018f4249c0cfc05fd80e50505a133f0),
(0x1e73be179eadf56febbf4791244d1a8f5,0x1580225421a304be090e4129c11d2008f8be20670a0ca1192702fec2394133f0),
(0xf177bebce77c379f347aded2b624c,0x2b3c16fe092e10ef106c4a388129c08ef945700ac02753094c04d7823a407821114049081f102e49144e93284619411b518e504cfc23c8327a0),
(0x1e2f7be7becdf1e7b79f9afb3dd6febbf,0xb7f02851033c9e4e0b2f13d284a702068411c28840ad8c5fca20b427c403a309f8211cf09270ce2c06da09a308f88be34988421b919c501880e712131001a08bca41dc00f6b07978054c0132057a19260ce201f9a20f325e6847280c82317c18f20c52424f4075e099a8c9ac139a13840),
(0xf17bdf457e6f8cf7,0x7a50793884708a142b63130f1062c85305302059788e7c606846ce138c9c42064a4314207f28be201f82124e19c580db4134611f117c6929805884326303101bca41dc001fc1416906e465dc138730a9122f86718113218cb049d85f9a20f325e684c5463941346019c02c184c82317c161789710015a31e4193d01d78266a2406293582734270801e31),
(0x11397bd44d89704d0125456cd2246b,0x16c6011c105a11e9449ea6f271),
(0xf7d56cbdeaf3e24d36c11c4d2e95b,0x11cf00a90033c0fd62b7f0),
(0x78be6fa2bf37cbe04d76b3c95a,0x125613020154920e84786436d1),
(0xf1712692e08e0248,0x94e0154c965e424d2),
(0x12491b2afbbe079c5e849a2f17,0x9cf033013dbc48a24f9219528c5d0142866e0191a84b5058cc416c20850ae585f9851f207b384c3464b84fa6293b0c6604574511e0),
(0x249df04dfef424d135abc5a6b6f3d,0x90800d6481218000c8d4063a616c243303f30a61a2efe0),
(0x49357ddf036756fb57abd091c9e2c6f339e2de8d62af2,0xe54086832d6047b8cbf858ac64f7019314a946036112b1269809e85e9a2ee512eb03bd84f384f660),
(0x49357d239456eaf46b103635f5160fbf46b89296b273c,0x4b5817b00e54058b8b7584f4c52c6021f905d844f42f4d1),
(0x249abeef808e4f16bd0abd8d62af3,0x1d181e98a5f40f1e08e484e540e0828f717ef01f6c0ef22ca216f4091b8221411b6095480a6c858612a512eb04bd4a6900ef6190c8c75c5906528a07b3045781dca300108c40ccd4627c2efe0),
(0x22fbbe078b5e84d62af257c1a45b3a474,0x101d02eb00f8c5dec27d2280e0491024a201070),
(0x124d5f77c047278b1bcef426b15792be0d7268d,0x9ca04850a392339701e5836980fde72f529600c3d84a342f4d17b303b9460021188199a8c4f85dfc04d30),
(0x49357ddf0456cde66d3bd09ac516a46b,0x1fbc079631c1180dbc8441e9a2f660),
(0x7be89248d957ddf011c9e2c6f336991f2f42af6,0x2eb03bd8472a679c296b04724672e043411e5821580fde67c529600ce6061ec251a19528ce6422562aa522698041c272c07f617a68bd981dca300108c40ccd4627c2efe0),
(0xf7d12491b2afbbe0268bc588f97a1,0xe8c25f40d1923820cd74599a47a622e083bbc5fbc027c12eb007c4a42a0ef61503083d0a54a216319088c72426a402c3018a0211c41840ec021721b3500dc0139a07b30489c235c315e01200ca7c224e312500458cb68233022ba288f045dc1e7e2a0c190683ba01582300108c40ccd4627c2efe09258c1784fc42fcc1),
(0x6f82af579e,0x127412404f561),
(0x3df449246cabeef809a2f16,0x1397096b0c138472a12a516ac810d067320a6c042b044ac672844d3031f14e580fec25d6066a0bbd8508e479c23d101f886726081d11e58369815b627ef397a94b005f24323509cd8c06427380ac11953040041418293428c40ccd4627c208b11200bbf81dd00ee517a68bd98253e11271913846b8624a12da08cc08ae8a23c11770),
(0x1efa24923655f77c04d1,0x1392080c84a982738138417cf0ce741e9a2f660)]
private def learned38 : Array (Nat × Nat) := #[
(0x11b2afa4d0,0x92903f94572c2f67092e13e989f1011481),
(0x1281ac5e707c03df11d1a2c4f2abf22c1eb715a,0x1654132624a300d0038f4e578221514158ab388844245b14f391144948204041),
(0x1ad77c2f1779eabc8f7c47479d134c4a48b01254deeb3d79f,0xfd904a48115c5012335e103c830d862fa031f236d844601fac0a6721bf03b1c101652bc24001ad185b300c0514941827c9ff4321b17f40bd8064c003f70),
(0x13448e0f173589f008e8f3a269894916024a3795e7a33c738,0x23501704630c318f883685326492b1889933cc8f1632bc266a9a48081e00f9e1),
(0xabe89248d8f17,0x99308899330c43f00ace259b0b0d08358092b306d101444c6473a202cc903c0124053a102219a86c142833a007ef0384c939e43f707b789010441a51cd00d98ca945f3a0f9217988c5d02604125203700cb50625451c9091a84d4018cc4f6019cf0ca9822422b9618f9045a800ae32dc07e613d9c24c0044719c20c9709f4c4ffa17cf0c9d85e9a2f6609478c6604574511e094f8449c624a139f0),
(0x1249b45162f3d,0x95284b505ede11f20),
(0x24978b2bc8d1957d,0x6eb039509d3432ff08c580a0409d425b3147312ebc5e0609bb10268b4c0673c20f022180a6c4deca0ef6135894bd49ecc128f18a40489c1ffa3116191f82d980d9c0240194f846a45582331909920ce9009a60efe08ed0cd20a5a8115a08e08c844254a008b177404b68224c11770),
(0x4926f3abd1a50d40f388a055f08e84f3df0ce05eb6d58,0x8bf00c4c48d26444293b92d2ccd7e2836162488354646e0ee204a40aa8856d248851),
(0x124bc595e468c39e11d04a1be1,0x117e0189891a4e46e0444293b90a4456966370335f8a65c9e92204c19d300a508d3a43d8262c08a144ca64efc177f03ec84d9c0240194f846a46632132419d20134c269052d407e18c490a2e62f5e18ad04a9401162ee8096d0449822ee13a508a709cec5a566be830b18c768623c11480),
(0x925e2caf23461cf08e8250,0x22fc0e6122349b868a5d44370371c1a78c5e1c2c4910c3983545bb44ef602c40bcec22cc07ef25fc88f2c674e0d2b31f19afa0c2c62ee5177e0bec84d9c0240194f846a463b4322419a4145682248517318e08c844254a008b177404b68224c11770),
(0x22b66f35792b5cd2869834e1a80d3d13804aef82f7e739,0xe61071c1b86886a0200738bf0a424e21a018733a18b8d45dec0e233438087c442224f491),
(0x15e4ad78a055f37c2f18,0x5b482a8893626ee21),
(0x2b4cde6ad734e45f12739be9bed679670095,0xf0004de120b89b304e7511b81b04ccb3071a12),
(0x492f1635a9a31e337be,0x1e0009bc2417136609cea237036099a784de922800197f84eac0aa041b5310d01d785f9a2ee5182f0c8341dd011da18ad03f0c62e626b1396a003544480329f08d48c498269052a50),
(0x492f165791a337c2094,0x48280600082804130c5380eb4204d29d41058c65fe118b09478c520264833a40269845cc529033ac09d504e941ebc208b177404b6822ee11da17d909b380480329f08d48c49822b412a50),
(0x24978b2bc8d19be1,0x44401899001ce2fc2909377a80c005c6a33ad07119a0d8675800d519d503b945f6426ce01200ca7c235231da19a414490a2e62f5e18ad04a9401162ee8096d0449822ee13a50),
(0x8ad9bcd5ae69434f44e2f7e095df01ce1670f19,0x413073088d4062fc2e1a23a188dc0dd026e2338d091dc8830e60d51),
(0x492f163465efc12aaf2,0x203603cb01939459893626ef617710cebc00104fb219d484eb80d9c0ee511200ca7c235231da19030cd20a2b4112428b98c7046422131909218cb50254a008b177404b68224c11770),
(0x924d3c6b09dfd675eb66b5,0x58b01fd8862853580),
(0x925e2c68c04a9ac37c117b,0x25ea102b58318c874566413b100f991d808e8611a117920c598a3b221f1294f846a4640c33482892145cc6382321105608cc641dfc086619218cb50254a008b177404b68224c11770),
(0x492f163460254d61be0,0x121d07ea8a4841bb42370070d03984c826635018bf0a424e21a074317119b8d463424772213d8861cc1aa26b1377b04ec81dca305e11200ca7c235231da19030cd20a5a812110892145cc654a008b177404b68224c11770),
(0x1be1cdfbc5c49e6d168e9a348d4690,0xf480eac1458988b8ded642df28b80847c8efe11f70),
(0x6f8737e8f4,0x2d40251228ed21778c7505fbe112e1),
(0x492af3df0e6fcd28f39,0x2ac84ed0dd3a4f8807768c52061ea31b929528c5cc1f86519819a004d181d2813b50),
(0x9255e7be1cdf9a51e2e68d,0xab213b4374e93e201dda30f518dc94c681d2813b508cc0cd001ed2114f0),
(0x2bcf7c39bf59ca2d5e3a08d,0xb50018288de0dd4e71f70),
(0x492af3df0e6fcd28f17,0x16a0030511ec1b2ecd4b0321d09dc02abca28c06a628ad045cc5ff052a509db8466066800af917b481af05fe0514f093e03c6c17221314177b013d86328112e17e784a7c0d3213b6041b0a1c063a82fcd0),
(0x249579ef8737e694,0xc4c22fc2f5e14849c56822e6208b18dc8cb6804802ee808a4044982772129f034c84ed8106c287018bb83f3423a82f1b0),
(0x493be1cdf9a35e2c698,0x23500f9f1189848e822fc27c504849a3f8a25c2f1b01200ca7c235231260),
(0x492af3df0e6fde2d19d,0x17c00242371198ea05c622a5813fb10d404c28323a19188c7785f3e528902d2049645d3231a805a802bc00626008028ea0bc809dfc0e3427728c650225c2fcf07fe8c458624c132417d688994677612a519a404ee81f9a115e0),
(0x2493bd3c59e36f41,0x2348058c64ee535a07b214498251e31480),
(0x493be1cdfc4e9e3647457b9ad5eba4f3,0x12a80cda38a708f701a7c62f525210cba824ee046905dc0c924252011f70)]
private def learned39 : Array (Nat × Nat) := #[
(0x249579ef8737ef16,0x16a0080a20ef9ac1ce4a6135214d48058c277c0c581329946a0677a112503fb14c3024940e8103d80002458e6087a18bf04ef00480329f08d48bbf81df8314808930475063ee124907c984650225c2fcf0),
(0x6f8737eb39ace01b48d939d,0x14b001df12d2025b416a00af00),
(0x579ef8737e46a78b9b444a246c,0x7f882be40f2240e438b80c17cdf6213b407948956464c62e9d210383e2021ea2616252c13f54224a4b0724050cf0023ee0e0d131d0cc505dec04f618ea0c650225c2fcf09da84a944d78327c07b48453c26a432620929826a424b00ff02),
(0x9256f468d68b9b45f3846d,0xb8e0fb116329c0e0a6b0524a1),
(0x579ef8737e46a78b9b448d86b4,0xf480eac1458988b8e2e022df26d103ec41e52326311a084d3067680559174e9014c5f1010f5130b13f54224a51f709da84a945ed2114f03a58811c62fc04a810bf1c4b84d78327c0),
(0xaf3df0e6fd6726aeace11b0d6a4d0,0xe38160e73c002ac8bf945d3a4f8807768c3d45f9e11f70),
(0x124ef85e2f15a12811d26b6f1c,0x49dc06b40f9d260e8972046b0314e1),
(0x124ef8737ef9c57e9ae49a28d0,0x3258020a6ec825210aba8a4ee0b3502e38c924252011f70),
(0x17a3bd1a35a2e6b5268acd891cb3b,0xe160fde090a8289c960e21602),
(0x124abcf7c39bf,0x7ef01c2c242a0a27266c8cf0096a0030519e383b00a78c13c5048212be465c813c409e184c300b6c33c113e289080a78410de17fe89d2c622c204718cc0c5f8268004a815d103da40d78333800bf1bfc0a29e127c093104efc254a334809dd013d86328124908fb84750625c2fcf0),
(0x9255e715b268cde8d72f17,0x112a08e903d489428017e0),
(0x249df0cd6dab64d135a9dea6f46b978b1ac091cb7b,0x562012f218f92980646a2fde03f4937bc135811b903af08330a2c8331a00b18c7486758535208951008ca2100f5228fa8bbd809ec32e51901046604574511e0),
(0x493be16ad9ad673ab3957b92396f44783bebd7e73e24a,0x1d5c11d101c68c328558a6b28191a888f8501608d8003c8ab34863e524c1),
(0x493be16ad9344d6a77a9ceace5e2c6b057b92396f447827b1df4d1a06c,0xc83fd0629c0265175700a148ebc4cd9355f9c8545fbc33cb02eb93c0048d2600e20b18cd4825ca320208cc08ae8a23c11d218f19417851fc2ba51),
(0x37c26b559cbce0efa06d,0xeae03af127984e946ba51),
(0x124ef85ab64d135a9dea73ab3978b1ac15ee48e5bd11e09ec77d,0x252022b413ac095284f30679a0ef6027b0bbbca5ca320208cc08ae8a23c11d21),
(0x9277c24f535a9b45672f1623c1df2f7e68c,0x462c1c6a01630180020a0904c314e014290f60cc84315a08b98bfe0a54a0240194f8449c63c6505e1),
(0xb3923c1df1e3468d4583c744a28b5,0x10aa01d525600cae8959a278c0),
(0x1eb6d5b59cbc591ea48e23c1df1674f1a34691a9160f1d,0x126c0ffc10ea90c7c0cfc2079227f94f4002c608282),
(0x249579ef86b384d135a9de96726b057ba3d491c478,0x63e0fde003c9485419b221df01428c53867a212a9098d04f3c053e475e21b190e9ce79c0e75139c10b60e3c651d2168604a3c57ce320208cc08ae8a23c105e19e504f2413460ba517779111015ce13c80),
(0x1eb6d5b78b23d491c77c59d3c748d48b4,0x24d81ff821d5218f819f840f244ff2),
(0x9277c2f5b6adace48e84b078b1bcd5ee8f52471e00ef938059d25f1161138,0x2b00126c045700ea9494c257449a900b182fa081a62de1143e19e3027a612a518b982098229c0986114292f84ddfc0f391),
(0x37c39be268ce748e8afb5c013cd63673c,0x225825e445c4290618a709470d7d0673c0),
(0x124abcf7c359c268ce748e8f1657babed1a67803be2e01675139,0x51301814cdb864b5178002618801c2c8536f09834ca7aa07da143e1c66400f212a510b188cc4a2e6133709201449024620d0c022204f20251e2efe079c8822c5dd012da08cc08ae8a23c11770),
(0x492af3df091b2b384d13bd2ce4d608d1,0x13d4003808c00579a53d601b190e9cd5d446bf2905044a824ee13d2041f0bb00a5dc2d0c022202f9c64041198115d144781fa6130c00040bba00480329f08938b1605dfc13c905d28bbbca24a09a3061a8cf200fec4a372),
(0x124abcf7c246cace1344ef4b39,0x2f1425f4031f23820bf781bd0246e095484a946690087a374b94a2823ae33d7178f045782792130c00040ae945dde49a3068601110279011250),
(0xd5b03635651604b02471ce5670af6,0x23681225022b88dc04ba81328118f93f7808dc04af0),
(0x49357a39ccdee73e47d,0x12400c05306d1c8d426a000511),
(0x24978b356eaf473957bcdeef7c8d759d123449919c,0x2360158a4f5019ed0096c471a070314c308868144c6f44077f03ce4649a0b1d197e0c89423220ee80),
(0x24978b1ac5ab6af323a1ce55ef37bbdf235d16a48d,0x86819066703377b03d401e9028d816349ab14a7b400c402eb93c0052de53db08da102404fb42457195c022142632134f17d48c834163a32fc1912846441dd003fc27830ca94669011d71),
(0x9a313c34aef85ef4938bdf13cc9f2494,0x6fd028005a60243013c593bd8579e63c83),
(0x4924d178b1ac5ab6af3df091d0e72b38,0x2ea04f70463e524c18fd0cf740004216318d8838c4a44a0fcb188980be84484204619ec84a3c42d6528a05608a2142632134f195484a94669011d7162c0994c9df83259077f03f4c1e3c115e0)]
private def learned40 : Array (Nat × Nat) := #[
(0x26f59be358abce2f959e12524e2f8048e,0x3c001378496f26cc139d445626466318f920f85dd012621),
(0xe7337a9bee6f8d62af3acf0929270b39,0x780026f092de4d98273a88ac4c8cc6c6c25e713ebc0882332d063f129545a480f1e29ef846dc957e24b237d90b20cddec01f119188ca9822bc119100d694930661e234d10e4909d05dfc12621),
(0xe7337a9bee6f8d62af3acf01d0494938,0xac41b300c6c24de1b1f89f5e0cae369204cb41fa648f902578a4e01e0031b42121131ccda8613e009878b20cddec01f119188ca9822bc0274177f04988648e324c1),
(0x137a9beabcc8d917c39cd679eb68b0be0095051cb38,0x31b026500c7e21b8134901b300fd324de192bc52700f0010368090898e66d430),
(0x9be91b0e728d11250a3851a8d6,0xd24063f03c7898d8031f1),
(0x9bede7c8d8739068ef848d4939146a35dab6475,0x4d780df0045207cb118f018fc4b7221660b490239249971),
(0x9bede7cd62af339cef848d493923ea2d11aed5b,0x43d03c00171225d715a31202ce46a1350096414f9000f232e51981044845f64330f18ae846dca32212621),
(0x4dea6fa6b1579def8494939,0x780025bc93784e7516cc1062027ca13e308db92afc67c40faf0996804bc04f2611b10661475c4c46115e07e68863c9ecc227410da9bb9459066ef600f88c8c4654c0efe08f48464424c429a700d694c3c648e324c1),
(0x26f537d358abcef7c24a,0xfaf09f194cb405624a5516cc03c78937873df049c03c0053e2624226399cf84a7c013e609238c930661e262308af03f3444e821b537728b20cddec01f119188ca981dfc12621),
(0x4df4d62af346b1ce451c28d,0x3a184418997073de309008d18d196661a290a8cb209fbc2d2419f19c5c818fc130f19450452022bc119107728c98858d802152),
(0x358abcce72d5b56ba2d449737b,0x7de0a0623a182198654a33de343b84b20a3f40f350912844189e48334f18eb8c520232212621),
(0x9be9a5516ab39,0x6f384a940c842abf0),
(0x26fa6b1579a358e7228e,0x63e0f1e09f48bcd406e033ea08db8ccc067d0021528eb8c578232212621),
(0x137d358abcd1ac739,0x14aa132d278f13ebc90bc53eb08af04478229012621),
(0x1ac55e6d5939c123dab6ad7,0x6c301810849455444c4113a1938b4df7e114e11f79bc0c12c0684728ef0489c23922560025d8bec8622e326a19878c964223c114807710c5989dec2623390c8bc78a2bc12621),
(0x1ac55e717b247ef86f7c249,0x1b0c06042c4110928b8b4df7e114e178182580e3bc122708e48c45c64d4311e08a403c78a2bc12621),
(0x358abcc51e6afbdf3df44a073c,0xd1018104a74021271a2198901d6896684fbf08a7098f892c0734f17d794578248e320f042f14478229012621),
(0xd62af339c0a3cd5fbe1,0x24800fee6d3038ac8a38c9b8a33ef08a682da8495e224d19f7010c05544530f192c81f0095822efe098c84d3c5dec2f6507800a5bc9e882ee213119bebc9e3c485e288f0452022bc12621),
(0xd62af36ac9ce051ed5b,0x12c00dc52776146884e86086619f800f4067da134f19878c5989dec2623390c8bebc9e3c485e288f0452022bc12621),
(0x6b1579b564e7028f,0x3d83c0c244e11c912b0012ec5264315109f883c7890bc511719350cc3c62bc111e08a4049885dec26233),
(0x1ac59f88b039f66f91b7be0,0x5ec021204ef223cb0),
(0xd62af339e2364492475,0x258c0dd600bb08ab896d22125155114fcc00f66932161b19de8920c265c218f946181c5a496f2781845989e882fde047b8bbd85dc4246e063d0988ccf8041d7296b047782618528a092c84864623c114805608bbf824c4331909a78c538636c096039138445c64d432a9028d0ca94669011d71),
(0x1ac55e673c4581a448e917b,0x258c0dd600bb0b95096d22aa221e59227ce5f40090332e10c7c8e0832b807ef023dc48dc0c7a13e01075c9dc4299707a4045989fa411d917f614a2824b2121915608bbf82632134f102b949a8508e4fb214b01bc7822bc12621),
(0x6b15799cf11b2249,0x8da0350c066603a8173088d405c34444425e29cbe8063e470417ef045f8495e046e00fd921e8dd2e523705f008a445c466f0a04cb9188c16c06ef609fa83c781fa613f4028d0caa4254a334807d90bfb0a3ae328a08af03b945dfc12621),
(0x1ac55e673c23a9a3d1aef19,0xd2073088d405c34444428bf098f0d0f4723701488b88cd32e462305b01bfb09dca32621),
(0xd62af31471cf15af17b,0x66b81dc087960c7e25511cb1496d246af10bb1833851ee244414e7924e018f42526325d99f0083ae473c07710bcd44100516627e9007c49ea82fec292c8486455822efe098c84d3c40ae526a143f94b202322077f189c84a1c65520fee02c581580a7ec0c0f17df82580e61e32621),
(0x6b15798a38e78ad7,0x22fc0601143d19cf0a46e0526014888854932e53f7131183bd827f012c808c884b945f94513902b014fd8181e2fbf04b01cc3c62bc12621),
(0x1ac55e673c23ad670092739,0x117e01a8121e8ce863237014298a445c40606634cb93fb0a29c29603),
(0x358abcc51c73c,0x18f816682430188a82a889628274329628c5988de60ef617710c7b08c4673fa05008b1f818d80eec144284cc02650115116758cfe425520fee0964021fc8ac0424d19fb0303c66240fbf04b01cc3c64b21219198c84d3c632212621),
(0x227873d23ac5ee33e049,0x12400d3033fb9879cc76c73190),
(0x6b15798a388ea738,0x113e029b28f000f2c0bac11a204719b4c0464e40f0251c98c704ee04c6c263f14ff01e00296f28b313d105dec2ee2149c0188ccf8041d7290c8ab045dfc1262198c84d3c5b8a277f189c84a1c65520fee02b014724a7f6130f1),
(0x227115b23a9a3ce7317c8bf235e33bbe0,0x38681cc2663c30691bc3046a0274317119abb884f622cc1)]
private def learned41 : Array (Nat × Nat) := #[
(0xd62af379c092a6f57be,0x27ce075e1),
(0x1ac55e673d23a91e6f7fbe1,0x229c097633ad0a0e451c6534f1),
(0x358abcc51c475,0x31f812700c6c09ff145f85d2e41e7043d1bc304e8628661a0002f805c466aee29ff82d80d9066ef600f888b305e6a53fd04220caa41fda0fee08e50c4e40ac051c929a78bfb0a61e315e07728bbf824c433fb0),
(0xd62af31249ce77c0479,0x35003a18c5f85c46687a34f1919c4a31232ea089503fb09dca32621),
(0x1ac40d8474258123916069139ccdeab38f5b8bf3c6a6fe77a,0x11b406a180ccc07502e61170d12f14e5f40704118f93f78095e046e00fd93a5c9f64317e1),
(0xd6a47425822c2b38f198bf3c6a6fe07427989291aeaf6,0x39841c3443a835e299a4865f411b41382092bc1bd0317e1),
(0x6b523a12c091c68d4584deab38f197adc5f9e3537f59d01d09e624a,0xe1a0730981e4c7506dcc112105010063e517e1),
(0x6b157991d0e7337aace3c6737ef1a,0x9081b98446e290a8bf78680a016318d8828b01e56140302c608d404100517e17d90cd3c5fd8528a09478c5201fa60f1e08af04aa40a3432a519a404b20a32211d715f00bbf824c42b603),
(0x1ad6b38f3acdfa35d1699c0,0x3c816305c3404bd1),
(0xd62af323a1ce77c137c,0x2fe40e826588369091d08e6ba2f1d2a0382b34863e524c186503fd023a223e600e30058c63620a2c0795831cc10f4140607798c7d80e862ef6069c8b88ce3b20f0a07f613b945df8328f178f0457811fc2e0717d90ca94669011d714330cd3c63a43402096414644229012621),
(0xd62af323a1ce56719bf,0x140606399bbd8220c316603f7948645dca32621),
(0xf16df04efeb3a4b51262bdd63a47e,0x4cc06111a0488fd82b16265c0b4849dca2efe0),
(0x1ac55e647439cef82f7ef19,0x2c58140c481212ea01c60d08c066a39ae85028021e32b8032e14930495e51fa18da10f200d240c8337728bbf81fa60f1e08af04a94669012c828c882198669e33ec197a848645b3a31d710b18c6c402ca128f18a4049884e8603cb0a04820ec68100fb21),
(0x8e868d9dfa35d67007449c45ec9aed59,0x95c0024024982f4808fd0a818812e05d40),
(0x1eb291523a1a351613bf12856762f68b3,0xa5017be4b1628c7811b8a49811a5050314ae0987a32411),
(0x363d648e848e6cebc71164b18,0x227c25f4065c23820bf7804a448af0),
(0xd62af323a1ce77c17bf,0x4be8113e0704132e13f78242a0ccd25030bd20a81c140d014d912905dec2ee21a0580f2c0e86140908d88059410762fb2194504a3c62900ac1177f04c641fc232ee178f04578255212a519a404b20a322126218eb8a198669e34080),
(0x6b157991d0e73be0,0x139e018a8063c281e130f18a404b20a32212621),
(0xd62af323a1ce51af57d,0x69702f68b7585a602e9a1078105a09a7a71b418d884be8244a0eef1382087c49fbc0ef61257811b81bd02c8323700bd981f642fec294504a3c62900ac1177f04c64269e2fd3095484a94669012c828c88498863ae34100),
(0xd62af31471ce6f7d3bf,0x6cc01f54c36a614d26419bc005dec096f29f3ad0309cea31fa14990862027ba13de50010858c535e097308d8817b45bf422b507d90cd3c5dca328f188f0452027f613c80a080444c13262b690a0884fb0579a2fec295484a94669012c82a008464424c431d71),
(0x1ac55e647439cdefa77cb3c,0x244a13e758da03f78095e046e058b0911067bca82c04d784a2822900fd3095484a94669011d719e4050402590519105e68bfb084e82ad837728cd3c5dfc12621),
(0x358abcc8e8739bdf567967a24a,0x1e00096f23fb939d445206d9820c40175027bcaeef19f3ac9305f64334f18a403b946790141009641464424c42b690a0884fb0579a2fec2),
(0x6b15798a38e737be,0x4b824c85f96319b09ef289084f8633ea0237148545fbc34140a09809d055b0741205b48504427d82bcd19a78bfb0a5140ee5177f04478229012a909528cd202590519109310c75c682014010),
(0x1ad449248ebcfade9ab739d59c9dec0f024a,0x5a30202cd712723509a802ca0219411d1111f081e451b00acd218f949305fbe11892),
(0x358abcc51c739,0x50a114e166c98064e42a2ff417ef0d05802c631b1051603ab8246e33d819ef029cc4888054518fa8388ce3b2026510118b8c46360141509e40504011fc2e0717d90bfb0a61e328a07728ca3c62900f1e08af04a94669012c82a008464424c431d71),
(0x1ad628157a27a9cf49ec24d8beb56277fbe1,0xdd6074d09a5ca36831b105b4897b4456a0aa22),
(0x1ac55e628e,0x227c053643cb02eb050601a6023272078134f4e5f40704132e10c7ca2cc4fde077b0bb88495e046e01739188ccf8041d72a0b81468655212a519a403c781fa612c82a0084fec1f6431d71945049642432315e08c884a3c62900ac1177f049886632134f1),
(0x358abcca78738,0x8bf00a58c5340888251e08b3122144fb60ef614e794fc88c4667c0290c8ab045dfc131909a78c91c641e085e2a0c84478229012621),
(0x1ac55e7be0,0x117e043d18d40a46e0743196d88a445c466a5514cb950681b8a51a214330cd3c5fd84ee517d793c7890bc5419088f0452022bc12621),
(0x1ac55e6739,0x114e04bb18a149072310719ff80b3054aa2f3527f613ebc805e0f1e28ee02178a832111e08a40457824c4341b0),
(0xd62af3,0x9f702a888ac00ef617710cfc04c46741c0a0d82178a832111e08a40498864b2130f1),
(0x5796f862b6f182479cf08e4ad7,0x21f809e84fb60f4d14d89cea8a35031a0098c84c90621c0f3a0)]
private def learned42 : Array (Nat × Nat) := #[
(0x1ac77c37be8bdbc6091e249,0x920002c191d0cb1a6c4627df8c5a466242df620849020cc7a0341e08c208c085c5a624017818477820c67227094f84724650e311719350d07422600ffa096c03e681e3c51a0098c84c90621c0f3a0),
(0x8cebc604ab13c2389a5de3b79e,0x7f708ac8bc00497e03c122e900840124053190),
(0x22f6f1812ac4f08e269735bb471ab31be,0xde60a01125f94c482344247426980d080229c0f541),
(0xdf0def851f17b78c11c48e66af34b9adce78d5b,0x453401a20c84118104a740de6010935bf8a5ec06da13120734944289dd82fbf08d10b1184eb45421044283f345f5e443017b28468026321324188702178a23c0efa079d0020ce5b00f9a0),
(0xaf239c6f8451f17b78c11ccd5ead7,0x42c822fc6344314d06980b2104fb600f022c5812ece7544faf28d40c6801582331909920c43810bc511e077d03ce81dfc0ffa0),
(0x15e4738df0def851f17b78c09208e646c,0x142008a7034c0ceb428e32a110c5446846087f280d115809ea82faf278f14c90621c085e288f03be800d82f3a0),
(0x57945ede3025589e09208e33be,0x11d008ed01428536254202078045381a60675a17aa0934c1ff413190),
(0x2bcaf7c28f8cebc608e247335714f0d2f79e,0x6880c08229a02d036420ca7407c425d20a1009e2c44200f6507d794c642648310e042f144781df40f3a0),
(0x15e57be147bc608e653c37c356cd2ef1c,0x453401a20c84194e80c080ba40b7f116819ba806da1312088513bb05f7e0fcd144284c642648310e042f144781df40f3a0),
(0x15e5be1bdf0a3e2f6f1812411ccd5cad6,0xa4003c302e918c0cc97e4c462a138212ce84c050a219c9c74059d631da08a88bd5065b00f9a026984944020e0ffa08d40c68026320e6928d10d0942648310e042f144781df40faf22180bd9400d82f3a0),
(0x1ac4e71be1bdf0a3e2f6f18,0x8a681478117e07db042c8a6c4e754542808d10d094227a3424067d8a518424e406c1a0f82b04663211a819920c680221c132d242f13bf81f5e511e07fd03ce81df4141d05e6891aca22e326a1),
(0xd62738df0def851f17b,0xb32092029d10bcc45f3c240419a804b700acc4240262493f30a51e21b319d20ca7c2392002f07c40c7c0013e656007f2831989ec02fbd09290015c5ece126007e91482068521287100413ec86604112115e6891aca22e326a1),
(0x1ac4e702493573459a32f3d,0x6cc10004fe508e48494800ae326a1),
(0x2bc8e717be9be8a3de3224923811b15ae4f3,0x187c0f980b69032f986d4decc311503ce1891844826240126983b94435a52e029260a178a65a4582088f0276c6392325107b10b1240dde128e0),
(0x6b139c5ef851ef19124ab5ce78f16,0x7cc032f99478c36a7115042f11e70c48c2241388f04eb0848024d307728c5201f64342c08319ca1c653e0bcd12359445c64d4341d0),
(0xd637be8bd0924d5cd1639e3c5cde448f,0x44540cbe2b05122202a900c7c4b6311889a090cb880c9e152093b1c43584b82359393f34653e12b508bb80f40a0c66e44189014a1c40ae526a1),
(0x51e48e,0x95803c7c07ba0f291),
(0x3589ce2f7c28f8bd0924d5c73c,0xa170440c285a0ef60a1780f40a3e00c6628319ca1c40104fb21),
(0x1ac4e71be1bdf0a3c4926ae,0x19540aa412f68866cc6702b631a15832785d8e21ac28af0bf585e3c31c90a18047c0164e4c66200413ec86854142f08319ca1c656a11770),
(0x6b539c6f86f7d17a2478924d5e73d,0x204025d28c7046d0661402b502f689b6055482900202d8066cc6e84b6317638a790a60a0fd6178f0c91023920f6718f613f7825ae120f0),
(0x6f86f7d17a12491c00d8cf81251cf19f88d0,0x1f408ef0291c4904010218cd0390c55482b0536dc0c45456c62f8a064b12790a60a10f71),
(0x39c6f86f7d17a24789248e046c3579cf0a7117d,0x45a410224df6208498af866240b5724d18af205374711507ca133cc57326c3230fa1291c4204315118cd048345c04261f225d9390c46e846c415b4836e05d8e33a3346f1ae08c480479233ce0bf345dec12d318ef03c78a86610fa07ef0483c23d852d70),
(0xdf0e6f88e06af67c3df4e787406aeb45dab6f7a,0x408845a456ae4df625cc98424c57c21f429890268c54b46acc15e40a6e8c40a30fa0),
(0xd62738df0def851e249,0x10909070ad2816c64cf3258293e50222a343502138caac22a2320d17010987c8976437423620ada404340aa407b30d0d023bc132d288f03c789f5e49951a19843e82864043017ef047b0a5ae143108319ca7c250e2fb217e68af3448d6511719350d0a8241e142f0),
(0x6b139c6f86f7c28f3579cf0df0ad2,0x60408ea322e03828468825324c6d16c28110466242c7e208492a901efc0b4a019c0b90cc75225ee26dc0cc4c1dd02f9909068c9a8650e328e0a1503d9c65344ca027ba88564934e120f0a17844781ec4294911268c4f4286c141d0),
(0x3589ce37c37be1479abce78f7b,0xfa605b48962c59d0715103e90ba289bec43c3147708b04d76a693e20849c688665a4882336c0cc482510447916c71086859722ec701ba1d0dc048c111517e20af3448d6511719350bbd82854113909698bd9c449a2663143f944f4286c0fee0),
(0x738bdf1abcde4ad7,0xfa605b48962c49766f671),
(0x1ac4e71be1bdf0a3cd5e73c,0xba0ecf21e1829a05250715918d1139a409666917132484834106229ba21ce1371c54022e8a34428454468720b4920849ccb4a624034518ec12f204f164b340a1c018f8979a246b288b8c9a8651c0ef60a15010c063d84663143f93fb82632132417b38bdd442b249a7089e8483c285e14360),
(0x39c4e7451ef3c67c1adcd2e53d9df12bdab359e8ad94e0de4f7a,0x5d076790f0c14d02928348b8a0c447384ba638ac8cd6c1402320d07d794c48137449e405e409e2ca41e142f0),
(0xe7117a357ac5a77d79e,0x1dd003382906897b886e841da26c701a881ece2fee0),
(0x7389ce8a3de32f3c67c1adcd2e53d9df3de88e24af6acd67a2b6538,0x1692143b1),
(0xd62738df0def851e6af,0x287a0dc7133c9a21402d64ceb18a88d0e41692532d20360bebc93c806d82a1e0238c9b8a343a07ba8cc6402b24663194d14c90449a29a7043f93280a3d84fee07b38c4f422422bcd12359445c64d42872298a0bbd8285412871907850bc03b834360)]
private def learned43 : Array (Nat × Nat) := #[
(0x3cf2f3e4af29c4f019f59e1,0x1169018b88ae4d0d249281),
(0x3589ce26faf1935711b4a7b3be7bd5e7cd1aad6,0x2e83b3c87860a681a1f82e98e41a09ba26e38bdd443bc47d728b40317c5668132b26311ad24a2b2335b0996919e4def852b520b5933ac45fa115118908a1c8a628328717de92d9864a209711),
(0x17be79e1bc8d1ed58,0x1f4c0afd15b489f6c263213241),
(0xd62b38bdf4df451ef1912411b4a7b3be7bd1a355ae538,0x5ae0bf5198f105d4dd06233837d30a9041dca0c60356c12d78a3e007cc22d691f4880b6461f26740d1040c424b7228ac8c74063b0465f359a0049c98c46b49294704c50685e0b6619920bef4a4a209711),
(0x1ac567028f3573cf277c254,0xd6047c006706b1128af0ca205ef80faf1),
(0x3589ce2f7c28f78c8920d5c53d9df3deaf3e68d,0xa2105100265a544307de9158040104fb215e6891aca22e326a1),
(0x1ac4e717be147bc644906ae29ecef9ef579f,0xef40a922e963434924a05b304ad837728be9816d2261f33310997ce62031da1a2204c9062b22d00259a0483c285e0f38124b0b188e65a544307de900209f642bcd12359445c64d425601),
(0xd62738bdf0a3de3224835714f677cf7a,0xf161445091a0b188e65a544307de900209f642bcd12359445c64d425601),
(0x2ce227824c29c4f015f4d597cf23491acad7,0x6b0177651f0050e9016c82a26ce81),
(0xd62738df0def851e73d,0x338020f8bba05eea320d114b18564974c405e28e80b3ac5ef631da0a238235049c4061f23ae921a481e00d8e00a68bb448db065122a2303ce0492c2c6238ac8cd6c265a544304719371440104fb218908af3448d6511719350a1c8a6282ef60a1504a1c685e01dc1928825c46632132417de91580687c14360),
(0x3589ce19ec6ae79e0930a7b9e168c94e15f4ad6,0x7ba81f5c883e1168019c193881dd022963434948346344515911b593df0a56a405e267588bf41ef631da0),
(0x3589ce37c37be14794f6f3c538,0xda01104044605ca23828468816522a1d15131b2784358441538f80016c99d03449028913f105e70278b146a092586468261f23ae93188c0104872298a0bbd8250e342f04f4887705ee8525104b88a11ca8900fb21768905345b1c09000a15003c02632132417de91580687c14360),
(0x1ac4e71be1bdf0a3ca7b79e,0x3614222a2441105683278435851f0023a92cfc9622449f08af0cbb025102f7c07d78bc14265a144a0480003304dec400827d90af3448d6511719350d0a8287c14480),
(0x1ac5671be1bdf0a3e2f46ae236acf0a7a254,0x7d982cd09b0a2a2a222089710167e4aa4064f086b0a5d80caa38f8011d48e0a0ec715889127c22bc344319440bdf023b02faf19350ca381f7a4b661),
(0xd62738df0def851e53d,0x1b60288c11a22a260512c00104ef60a1503ef48ac0343e0a1b0211ca8900fb21),
(0x66f84906ae79e14e123359e78bc5795b4916,0x44c06da050a21889995c5b8e2e420),
(0x7381242be0d1a917,0xac847405eea11c52),
(0x337c2483573cf0a78538ce02466b3c4af78bb57d22d15e,0x55e80ff4289c241f2),
(0x6b139c5ef84906ae29e6700e329196aca566b3cad2,0x34440f7e44f9194c80f88a624215d25a505140289e0f7b167414ad49dd0205b158884cc4241a2fcd17de94944223c0f6214b88b188d1640bcd12359445c64d425601),
(0x1ac4e717be147c5e84906ae59e14f338179e,0x22c046652da00910a2b80882052928fa130944e9e450a22c98195c543a236d02b88a898c430489d26759327843584a6a002111054c6d631f00a28823504c3e475d24a98884001e0090006c702738029a3287100413ec85f9a342f092f1494412e2331909920bef48ac028b205e6891aca22e326a1),
(0xd62738bdf0a3c4906ae29e670122d59e4adb565abe919,0x45808cca5b401221457011040a5251f42612894288cae274f22b88964c113a4ceb253500dac63e0075d2a288086806e2071c3943880209f64342f092f122c8179a246b288b8c9a856c625820928825c4651c0520098c84c905f7a45601),
(0x28f8bd092049853c6ada56e2fa8d3,0x24aa11da0285094609b7002c1250b924f89d0624791),
(0x6b139c5ef851f17a1241ab967853c7bdc57d22d59e,0x3e200ef10574a56a4b4a04949016c5622120d150b8b2a85b702ec717c505150154822c90a29828744c3e4520044280f0c1b30059b1a178494412e2331909920bef491640bcd12359445c64d428823a2903f105ee845601),
(0x2f7d17a357093167853c8afc5f4d2e8d2,0x3e2037500574a34c2b4a03f61016c641a2a1716550b6e05d8e2f8a0),
(0x17be247bcf09e4d58,0x1f4c051e15b489f6c263213241),
(0x28f8bd09208da24c29e14e237d9e0acfc5f5ab28d3,0xbf502729aed4cfa44662067408b64e2a207c201819285c927c46cd3741891e44c3e542f0),
(0xd637be147c5e84906ae59e14f0a711becf0457eb3e918,0x1de095a924a496220a1716550b6e068ac2ec717c50516028ae079d155208b241dec142f07de9494412e225601),
(0x6b139c5ef851f17a1241ab967853c8df3dee2be916,0x4c482532215d202d8b1b4569411f0260e029044eba41b5210d01c70e8b2145505b1880209f64342f088f03d884b04125104b88ca3811640bcd12359445c64d428823a2903f105ee845601),
(0x39c2ce051e24812614e15f0917,0x3a0c193c131e08f802160a66221712a278c5bc241e142f0),
(0x17be147c5e849046d12614f0a711becf0567dab28d3,0x10d051608eba742f0),
(0x1ac4e717be147c5e84906ae59e14f237cf7b,0x2ba0e8a01f10c54452662ce820e99016c655611f020d60d1701c7e2783237502da40b360fa6120f939081e72145a14411d1481f882fbd27ba14840223c0f621a2d83188d1640bcd12359445c64d4325104b88958040104fb21),
(0x5ef8a7853856cb566b3e4af,0x7450454442ba6ce82)]
private def learned44 : Array (Nat × Nat) := #[
(0x16717be1262cf0a7853856ca349a3359f,0x6d414824caa38f80016ca8bc111c1),
(0x59c5efa2f448f1262cf0a7853857c2459ef48d2,0x6d60ceb19068197c937447cc16e38d17c0c3e511c17638cc48179032341),
(0x19be147c5e849024c29e2be1ef48d38bedf011ad59e,0x204422d2215d355e90af84786436d16758cc8868a8465f23e60cc48179032341),
(0x6b139c6f86f7c28f,0x173002ea0ceb2a2e1d17828c2061f2a2b81e744f24621a13ae9d18026240bc81a2e8516c188c4700124b0c8d058c468b20a268211ca890125107ba125c45f7a45601a1f050d8285e0ef60a15000209f642fcd15e6891aca22e326a1),
(0x11ea53c29c567d6b246d34646f91e46b3,0xe701916324c137d93ff005b26b040),
(0xe71be1bdf3cf1ab2d16abe235ce7915a58c91b049274004a9be5e36af8,0x129a05330880c51a241da22cd1ca9466900e3301408bb3c43e8505935660a968d32604961),
(0x6b139c6f86f7c24c79e567dab2d1635755f1ab4af639e456963246c,0x269007ac0952816604482305924e780748c322463e3a32024bc4acc4d4013130cbfca3bc129f057189580179a246b288b8c9a8442a34620026024c8623c0f6214a48d07422060ee50),
(0x1a328b525a24e5a2cb38,0x1a0612c218d0806cc1a8647ae2),
(0x8b179d56752f8cf69aea600d60937,0xe00af2154508e5c43fc6cf82),
(0x8b167b4d752fc6dbcdf1ac2700f5c,0x30cc18a0277911e581500d8b044981),
(0x1162d169aebcf09286b078ba5f9e7d9be7ad89227015bf,0x628030cc87e64cfa07c101144870803cb0188900e48a806c350),
(0x22c5a2cf3c57d1250d60f174c025fb37cf5b124094a2ba46e,0x30cc18a02cfa01e582594c52a267912110914493ce4311222209000c7e645d12),
(0x1162d169aebcf15f48f224a1240d609804bf3d01e7d9be68d3d6c490f39,0x184836dc52ca2c4623a190c44c6702b472576109bce8d4001e1a3481010666e128f11368be20658412952944883f8926c46071),
(0x3c6e33a8b168b25f1e784942481a50d609804bf04e5e80f3e8be3469eb6248,0x3e0807e62b47037d10c4487960743027d98dc4837c6cfb18a590a48053e346b04198c4f8638404fa25d98a4d882902c383),
(0x46b78dc6748da6b0abe66f96f8249,0x4118205a429f1928883b8a068123a090e8af58649433582),
(0x68c78dc675162d16236a5f0928499,0x94480a7c28d0229221f9901c0d6d6116e05790b54028d8346d04039028c9836537d361c1c9e41e4232a309a594ce826622833189f0ab046632132418e1025c022562877295280d041f4c2936270404bb8429027c217e909890a34824ac17d68bb80662032230),
(0x233a8b179e2be89286b03593c5c9e468c12411c737d17c9bea4e0e306d1,0x1c041cda2d2e39ad0c3fc4ccc4404099181088099024fb018890f2c888826fa320018fcc8ba2418d18b7046a4623243712),
(0x233a8b168b25f15f44943581ac9e2e4f23461a522f4248238bcfb37d37d,0xc6707368b4b8e33804fb09610b4e84e8641b3001c98c44d82c438425a3909204d562ef11a3780dc4837c6cfb18a590a4823840fad190f8c7ec41464c1b29be9a5c0225627c21),
(0x22c4930f39,0x7c404b08246052952),
(0x119d458a5f15f44943581ac9e2e4f23462c666fa2482389c60da39be,0xa3060d951bd26fa6fad190f8a5c0225622920),
(0x78dc67516246d4be12526fa08c,0xc4408444e1a12020c8b462081320161c051c8080065d127c103bc4049001be360b1ca3c59f62b2f10d98be20643a52c2027d12ecc526c4607170404cbc42902702236709f085fa4262428d2092b05f5a321f19118452c90ee43a4074694464852411f005d4943ec52e0112b1),
(0x3c6e33a8b1236a5f092937d,0xa3802cbc68da0c1b29be9b0e0e3fe147308f802ea489f44bb319118181c61f6270223670be98526c4e0809978852050ee43a404b8044ac5fa4262428d2092b05f5a321f1),
(0x1e3719d45891b52f8494,0x53403184ce8c6f971a33a136cc3fc68331254147b41a5429fd31368be20500e546e49a594ce825840c1b27660d1c4652a51e2103288a7c1e141474097c8bf1845922fd2130908f588c484702287d88d04244611a414b8038202256332f12560beb449f44bb310a40c8bc5dea121f1),
(0x22c492af39,0x124c08e70be180c20332f1),
(0x468ab5c496490358b4591e45386ada565a32248,0x445806cc5fba111e032f8c66c5d5e2c6238d202cbc603420a111da105bc908852871),
(0x4589231a2d37b6adb464d1a495,0x88b07ee806cc4cbe317021209b974644a319b18fd147ec5ff8324c09978a0f8641e33390),
(0x4589231a2d7be24a456f7c24d2,0x220a0cfb072204b8841d4416f2952806f8a672437108b80b2a8dcba284118d08bf740906228119128bf4846702a141116137089b722d03199e83d84a52a0f6202e204b08623c2ffa168a106cc20bc112b187d8bff0665e3254195804930107c320f1),
(0x497be19bda4f496a71978b9b422bf1617be89cc9f2f3c,0x4688153c129d18a9113f0a2163149271d097145cca23381),
(0x92da2d7be24a55eb7c24d149cbcea6f608c25a9c65e2e46f,0x49002a04ce1072f8088584b9c28f40d9516888c584525625c405431022c05e22aec28b713e084a04297317850c62c2342128f1),
(0xac929be16accdede2e46e79ec57d2728b5,0x8c6802b413ee31a41540997448ac0256929d21ca941ad82ff002ef00d185e482f6707f40c7c823302fcb0),
(0x12337c2f17368a2f62be8b4,0x8be066010fdc9ff0312b0),
(0x48c68b5ef892915bdf0b565a3337b78b91b9e7b15f,0x51e4182c4d6c17f8051f0468c2f241a3e84ac02498119817f40bcbc9e52320f1)]
private def learned45 : Array (Nat × Nat) := #[
(0x48c68b5ef892915bdf0bd65ab2d199bdbc5c8dcf3d,0x463403f00c0916fd9469048b8456014a48ce90e6c6494a36b60bfc028cc710b08d080d185e4832e7060b0c8849dda0d14061a151f8223a2fad27f40bd9c1e52320f19580493023302e441),
(0x137b04a11aca2e249,0x95e03d2425fe12d40),
(0x92959e6adcdede2e46e79e45792728b5,0x22a4074418858c5641c74202d073600a5848002dfb28d2095806900045c24a48cd8ca8cc632916798b6380c325304103b1462c22d8259b29478c76c18684bab059b0b9105f10311d18f804a942584124c087d8bfc00bbc0d0304b803c9064ec2fd217fd0c6841e1a4292189c89dfc1d2806c104b98bc285f9611981),
(0x26f6f1749c9a3092048d,0xf1507b5936e846824e7727fb825c0a3704fb52),
(0x137b34612311728b4,0x258411cc27c4036e8642a4e772),
(0x137babd24e4496b3836b92d48dab3b,0x2528064e510b03951a8ec00c22f061),
(0x26fa939cdf092eaf86d736d92c4d60af8,0x5fc031405fd623cb007d820d8d4da284625b4945e853ee64252),
(0x4df52739be78b91b4d6046e6ac26fc9204b1,0xbf806280bfac59f403cb007d820d8c8a2484625b490c449f4c2af2297389170a5f0311d11f99493017ac0609092883d8845243276197981110510a2f9e1),
(0x137b04a3c5c8da6d14dfd67449a48c,0x21104c104622516c1973886345f103391190e94b081f1c0e1f168183c905ff052f8138114930235233630),
(0x4ded272f172369b45ab0af2,0x34107420bfdc0704548704a4846841f6a444414428d2181c1012ee13cd01f6c238412f30540803c09f3c316e08d20c6e09e1c4f0a1),
(0x26f693978b91b4da2d58,0xff7091083ee05e48084101bf03fc09e865488088e046e09f6a4ffa1),
(0x9bda4e5e2e48d,0x459009942f6b266688d048e0854822704007f014c04ff704b8149ac2220323118fe046e09f6a52761),
(0x137b49cbc5c8da8b4,0x24700f8b021102d1c462247430986820d8c342307559a00bd541f400ca109610c9a063300d6b17c404ad047be4440290303fe0156852152a418c440646231fc0787145605e52320f138113568a23a324c01490bc284748148a0),
(0x137b49cbc5e73e49d,0x920054099c20e5f0110b02810be786498148a0),
(0x137b49cbc5d16a6d0,0x195403711a3d921a8506c546633a1909204670231137e90cb9c6918092b15a392bb09de2319807850cc081e0c31b8278713e785ff4324c08f803c9061f6348a07c40cb081a0611a10),
(0x9bda4e5e2e8b579e12722be46d,0xfeb05fc003ec19f40368122893140462243cb03a1820d8cb882af227291917092923363212289ca813ee23f322e895224243a51a41787149d8623a324c01490bc285a0611a107f8047c01e4830fb1a45045b8291a11b82),
(0x4ded272f17268bcf093915f,0x24100868409a283623a190c44d000642227a48520065fe115a096a01580291c033817850bc38a2722a6e074a04bb85e52320f18dc8bf2c036631f007920c85461f6348a088f004085fa42ffa19820c5b0651e31a10),
(0x4ded272f1745abcf22bd59c,0x5204088800521787145b8291a11b82),
(0x26f693978b9345e7849c,0x5fc031405fd62cfa01e5803ec106c636810c88914493ce43112a4802bc89ca47485022e14690529223f322b00cd8c8652348007c70acd859e6348f0787149d862722a6e074a04bb85e52320f18dc8bf2c2608316c17f8018649c88316e0a46846e0a3e00f24190a8c3ec6316128f18d08476c223a324c0a4500a485e142fa61),
(0x137b49cbc5c9a2f3c,0x62209e71a4801db89256748c1a4884c081e0c223118880c8c463f811f007920c85461f6348a0),
(0x9bda4e5e2e4d1,0x7888255c28fe918d04f38ce7093ee348908d209db89502694a32e891580691832f8088580684a74872e709868d2481aea316e08f803fc0291a05de07920c8545e14223118880c8c463f811b8293b0be7861f6324c089c8a9b81d2812ee17e583ca4641e348a0),
(0x4ded272f17,0x47c088c0f6b07fc0c730633024ca119709e1469162ab4268194b085f101493089c8a9b81d2812ee17948c83c6914111019188c7f023420fcb0),
(0x1ad4d4113c67c467d5f379e,0x188e0f1923fb89e2c524053190),
(0x9bea4e737c2502461ad44924743501a7a278cf88bdbd6e33e8b0,0x7800430100108134506c4f1913a190c50a7624d301a4a850745ad443f72),
(0x4df52739be78b0940d6a24923a1a80d3c7387ada2c677eaf9,0x3c0021808134506c474329d895074420e200212c09463419aa71480),
(0x337cf16235ab5d16a68c124d5e9e306b1,0x406c0796032729d7026c4e83a0240194f846a4624c0ee21),
(0x4ded27246c,0xd300a4b8d25415b254980a4b03c00505c429427a208b9c9dec2ee215608b354d892731907a48490c4480321108ad04b5025fe129f02b0044941e142f0e277f046a45c882ee800b18c62c251e31a1089c8a9e8a2dc112608fd8c854488c4ff718f49464423704fb528dc8c52029280fcb0),
(0x273a93b125ace08da6b289e3d65e306f7,0x1240070836981c42c1d4c278932ee001849e904b8503050cc641dec2f471),
(0x4e7527624b59c11b4d646d757cd5e9e3179e,0x708088583a984bb80061278c90c484e54078b1078024809e8e2f650),
(0x137d49c825337c24b27991b4d646d736d92c1eb317d8bd9bc89386b5,0x21b800f087960feb12520a0d8c1f60b69242313350c62464af27a404d8c8bb862451),
(0x137d49c825337c25059c1b6c96157a7ac9ad1ab0b3c,0x37581d34269720b414d8c095e0cd415b48a0d8879647103),
(0x137b49cabe6278f18,0x1e010dc5fd625d601e58300410d4749d013e08c9c8e54749c097c0b4c05502149b090081abc69340ef617710bc185e14250217871058c6316128f17920c88c0ba243f3290e9340c242a2ff718f4946441f6a514808d0845b8224c128611628c690693211b825608cc641dfc14940)]
private def learned46 : Array (Nat × Nat) := #[
(0x137b49cc4f1e326b4,0xfb07f59196c93b80355356c0cbe05b302a81003b1d2741b1c4516339518740de142f0e27728b9105dd003f329430ab045dfc0f4321628c6906908069200b18c62c251e25d1290e952641a0611a108b7044981e48321517fb8bed4a29011e928c885250237053190),
(0x4ded27313c59d2bdcd6ab3d,0x1c201240425b15409a61865f0110b05dd9977019786502177f03ce463d251910a4a046e0a93213190),
(0x26f693989e2ce95ee49d,0x96c0e104986149012eecd5026e3a297c0442c0a04297317850bbf81e7231e928c885250237053190),
(0x3380cf68af8b4c9e717a1262bdc93979e,0x98603fe1a898df7c247733818bc001b1c014d1),
(0x22b646d36babde2f99e07afade8a797be,0x62a03a793660071a01b53),
(0x137d49ce6fa2b6cf61259ac8db624c57bacf22f9be0,0x7f5829c001f604cc038c09fb05024415e165c0ac58879607430),
(0x456c8da6d757bacf22f99e0bdf09556f4f5f,0x528c23442de11),
(0x9bda4e55f313c,0x98602cd8d2941f7c2744038188868036a68362a52001d8e94411522a5080d5ce940149f02579521026c64f4323490527826320f0a178693c389dca2efe079c8ac7462e22ee800b18c62c251e2f2419118174487e6521d2681848545fee31e928c883ed4a29011a108b704498250c22c518d20d264292811b82),
(0x137b49cc4f496af19,0x4b6070824c30d2101da240ec378c13d0ca6282502177f03ce45e4825d1290e9340c242a314808d0845b8224c046e29a480b146348349907fb8bed49294710b05409cbe01f02505e18f494644292811b82),
(0x44e9276cf63461ac8db29c04df2bdef3d57b,0x3a180db22f4f124f01c20e35e278822f3921605e30316b0),
(0x4ded272af9,0x529c0d24149b1a5402a04c8dc52f8088584d241f0254a609728cc081e0c2502177f0417842c6318b094789118a3722fcb07920c88c058a31a412e892a1ca43a54990681848545fee31e928c883ed4a29011a108b704498292811b82),
(0x26f6939,0xf0086e25d601e583fac6402086a360081abc5a60227c1a4e82e1481e04327256088914a6321363077b0cd24400809f7331d106ec6952128611f991744858a321d28d20d2641a060f2412231485442c62ff718c5847a4a372328f18b703bf8232211480893052501e1c4fcb07da9468423704f0a1),
(0x45ed162af3bd09bc8db7be0,0x9a4043712eb00f2c22cc52fb1),
(0xf18abd3d656708b5458abcdab02489dfad648e24b4,0x1408462c59380e9a09668b7580d2e4b6914350aa88a95603f32975805a0a38c0ee2177b0ca3c5df4112607fd03ee8258603272),
(0x24b24955e9162af35acef86afa93c,0x39c115304f709a8c1bac32cd08a70b2705bba6fba0),
(0x1e3024babd23011684f69dfb5612b3be1,0x37581d3426a328a804d5009060c6815b48970855444ee219478bbe82596093617fe0cbb85e740ffa0),
(0x24e22f66d712591acd24d59,0x119b043b8c6b44f5803ad1),
(0x78c3d65ab1be1aceacf09ecaf7,0x23500aa209ad0ada485280cd4358b13b88651e2efa0),
(0x11b5e2c8b53466f80d60249,0x340c2766521d1),
(0x1e2c24b45ac6fe7824f657bd675e3a250,0x18020feb258b000f0052841631),
(0x78c092d16b7a18dfcf049ecaf34582bdeb3af1d,0x1f4079e72c019ae0c41069640bb1077b0bfe8251e2efa0),
(0x78c092d16b7a1df04f049ecaf336d9bc95ef59d,0x1104014a04b001b6a316611e5890dce966128f177d017582956aef61),
(0x137b78c356b7c159c,0x8ab048b422cc2e1a23a18bbd865b00f9a0),
(0x46d125bd656708b59df8920de6b3d,0x240206af18cd82e148f8627891),
(0x8daf18125bd656708b5bd0ef8277f59d57b8920db64f6,0x4a30182899f64759264201c98229a2294058b13d20296c14b4213e0cab825b00f9a077b08b1455c42ffa0),
(0x127117b1259249eb24f7,0x8d68466c57be23cc0),
(0x49c11b5e3024b7acace09197a1df04efeb3aaf7,0x14b701f990970a9620b6b15710c4981ff414b808c783f8465dc2f3a077b0c8545df407022),
(0x1270f18479d5e89699be3469250d208bc45f3d6d1afbe0,0x86e0af52975817580d5e23f3219394c68412e667e04d80a4c849c82ac221e581d0c1dec311e077d04718224c0ffa0),
(0x9acab4ef3f57b,0x4ab80ada13191),
(0x137b236bc61eb26d71256f85278b39,0x382005d063ac0b69157488eb4ccda4d4e25b90c18c9f6207520183903f064e4121727850c4981ff40fe119770bce8235a0ef61),
(0x45f6af5be145a2bcd1ecd58ace92d5678690,0x12bc26064fea093d82a8816d24c68358b0918853424c8c1),
(0x26fa8d17ac89315ee28f,0x2b504cb49db02faf2)]
private def learned47 : Array (Nat × Nat) := #[
(0x46d78b6f85670249,0x104308318c8e826b051260),
(0x11a248d12422d55ecf41,0x3d20b72131b03db0259e514a0),
(0x6f8516a68e34689b677e53d,0x66402ee121309c142344081e1),
(0x116424a46c92c9ab2b18,0xc7c012044902),
(0xb388a06f855e79bf,0x8bf031ccc62631d41),
(0xb4012509377c295d9bed6751f17bf,0x8682cc462504465227d81b505cda314a1),
(0x8d668d6ad22d77c2af28ad0936f7c691,0x25042982087e07678c164e0d4261f13310bfb45aa2530524559afd86292463f1345187a4c3b646f2298d0c71416d20fa61269947401fd008643725945bc17fe228f39288ca80249c299a14f69ccb48ebc31b50317181b448ae24461),
(0xd5a59e092892315a12abde9ab253825c1a41eb6f7d,0x8350187c53ce0662133c99dfc234444fc029e845249fd00d021),
(0x46b346b56916bbe1579456849b7be,0xc3e106a23e60279c032274c604d095314249c299a14f69ab40a65a4b6903af0c6d40c5c727617d30934c9fd0034117420ca8000da245712230bc64638a0bff11479c94463a008643),
(0x2359a35ab48b5df0bc5eb3a24dbdfa45d2b2538,0x86844a096dc24fb029792d2c55904930295c919880c3e470b188e0b5988c800e7505779a4cc16622e4b22ff945bc076849ed395001118636a1344293b098b8dfa42ffa17f402190cd784f7a18a50c7d40da821e93),
(0x2359a35ab48b5df0abcab3a24d,0x20f417dc2c5825bc08be8dfda270b15790a4c001184e750049948b01696403b214f9c41c49be332d1a6403f1857fe22c911479a5c4a98e006d199084944534e32a0022b8911864da31b500ed946085b702fd217fd0c95406224fe804321a4184d784f7a18a5087a4cdfa3344293b0934ca3a0062e3),
(0x8d668d45aef855e559d7ce92c6f7e539,0x64c834cc4a802ed628838c784484c0c58255380be8dfda29cf1498002309cea0b4b201d90a7ccb3a31b508880bdc443b65344293b098b8cd784f7a126994740229421e93),
(0x11ad16024a7a03ce37c2af2acec56af7e53849c094827068e,0x2d080cc449c4330f91c2c643832f319c0c3b8064ec26bc27bd0934c89b22e6d1),
(0x46b346a2d77c2af2ace8932f7e538,0x2d84cac23e049e415208bfb4881e74cb027d82d2c539e478412b514c7818c4411b24d38ca8012e0244618da818b8e4ec2203118893fa010c864d3292a8252462f404d917368c52843d271d00),
(0x2359a3516bbe157956744997bf,0x22c60906078505328cb3a34cc031719af09ef424d328e80452843d269491),
(0x23591b4d6ab3c59c6f855e4cf68bd456af7ccfa29c89a9ef48d0,0x177014540fae07ab18a212d5c9b8e0191371404524689943b024f20a4c09e44113d1996822c84ebc31b50),
(0x45811b4d6aaf2abe456af7d37d29c80a5a2cf7c,0x177038a00a2a0ae2182c9273c43a4619120ed949d849a649e72),
(0x8d668d45aef855e515abdf33e8a72f7a,0x3b3c298230593714022acd45434cf090e10cc8154e4fed1a6702cd0534e2446140f087a4c3b64fa619a2149d85fa42ffa1269947401fd0086436f39177851642426199681d78636a062e3),
(0x2359a3516bbe15795674498539,0x50c8513292662c6c171f883a4532651c517828440080ca54d002130a2c8665a113d14d3891185ad803112981029cc4d784f7a18a5087a4ca8a2fd217fd0bdc45292275e18da82da40dd40ff904dc0b1604d8834cd07d30bfa0268852761269947400c5c68643),
(0x11ad1606b559e6f851e515a258def927053834b3d6c4da26a,0x487013ce0aa7233c9bfb44e0a49e4029583c64629251c5031f88bb81c7e068a30ef024cc91122fe80),
(0xb381253cf37c315a12624e19f45387ad8955ef453d,0x1e2c287ea9c431d80016c4e16286928f81487056ae49e7033c9c5644e0a51400),
(0x2ce22b424cbdf14e1eb6f7c,0x23e0005b24f384cac032264300),
(0x115a12612c8d2c916,0x499824a49c7e2bff0),
(0x11acd1a8b5df0abcab3a24c,0x84c14d20a69938a00a560c62278c8c71429aa14d404e790ed08ad4531e0a6883fe413702c5816f391ba80d88275e1a6682524534e25de140f0ca80088c31b507420be986688527613171880c46224fe804321934ca3a012550),
(0x46b59e456849a2557adcdf59f448f237bde917053d,0x35b8111c278b23230bfb449c0631711d802d9010d2524e15ab926684cf261a128ac8c6889fd0132d2),
(0x46b5a06f862b4d5b48babe491ed7a29e236af7ccf8,0x81105ab92900d732664623f90b54489c26fed14559afd8660a44301),
(0x11ad678b40df0c569ab6f5b48babe4a70cfa24794f11b57be,0xe3e018109eac53166b5721d813b80032269c428a48d36024fe120e1),
(0x8d668d45aef855e559d,0x10d05988c4a08bfe44fb036a0d3640c4a54d704f69adb85e3222be11d489c2c5ff2132d2456194bca38a132214ad12c789c722b4b158b0a3fc57fe23ef122d805ac851e69712a64a81b464a234d6018894c68534e32a0022b891185fd0086438a5087a4e36a1344293b0934ca3a0062e3),
(0x235893737eb387a0095491fbe1,0xb7800249824c96205107196d8b6400c862fed19b00171c1c44316308fb8171863a8326d1),
(0x49b9c14582ce16f42557ad923eb7e8db,0x4e9096d8b0a89b2002422891944a0111c11b50),
(0x66fd160b3812abd6eb7e539,0x185404e9212114b6c643c31b50),
(0x11af38291757cb5e967cb4012a923d1b4f7f,0x249026ac48ea02788990c8fe42fed198291070e3aa53161)]
private def learned48 : Array (Nat × Nat) := #[
(0x11ac91f5bf29c2359efc8d1,0x45102f7493886fed1),
(0x49b9bf5bd14e12b6497,0x894046b007e20e641),
(0x8d759c126c568d1a8b5,0x46fc01da11bb227a0ac804b8e2b57149b91c6c87bc668a211c0923c1aa454e004c59bb8029be14de00c18987c876854dd0a6e01cdc69b6070b11a08af8063140e8410368cd10a3e04ff008a50c97448ae32a00317187a4c2086ec9170a949d85dca12f315d103d5824d22c8109288c9b05f8a320e16520268ca3a004461),
(0x235e704a715bf4aea3eafc0f7e,0x59001a28926e448f0),
(0x19c179d4deafc08f4,0x1880455051da42ef1),
(0x11aca715bfce0a575e744b81269245ef48fa9bd12d1a737e0,0x25160fef26288a87c16404d0215fd999b4a9c614e20),
(0x46bace14e2b7e24a8ad25756f44b8,0x396417f6468a22748123c264a12840a72029a456366ee0035d913f065de31c6192984a48637420ed3927853840682326917b70bdac24a2306a211f13678186a524c11d7032041c2a4ca401d48cc4c17440fdf089f0c7c49af6212725978c40c0576517505128379024ec2ee50),
(0x11aeb38538adf892a2b4b38,0x245a0d9019ab0d378480408a219910ccac99d0405b14a48d13ca9c2670b10f498410e662118a08dd147c09fe00ee5070a94bcc57440fa4115d945d4144a0de407e28c83859480c352),
(0x235d672f3f15a9bd12d1ef4cf924892faafcf7f,0x133603b70d38cd5f2266d393582d5c5a040030038d9287ca5082e152),
(0x8d759c29c56fc49515a,0x113107c4000f81ffc14e220388cc9489d22bfb372c8c4f866844e5e23451123c29ce12a724bd13fbc5e124f5d0a728b54894d22b1b356813b80068232ef17b70bdac09f8306a211f1471861942e6429278010c1ac6129219328539807522183198980ed09f8a22bb29360c83862ea12761652028941c2a43ae05d103b94186a51b0036213d3424982de40),
(0x8d759c29c092a2b737a6bd22e1eb2917,0x8d8072423d2034d08c88285097c031e206c993b80531646ba0),
(0x235d670a7024a9bd12d1e32f16,0x3820022443924ae9108d919b497c031e909770bbf82322115e0),
(0x11aeb38538adf892b382b39,0x99a81e94a27c211c29a1116200ef0226c27938bf0422a82a140a7502d8c69d21314177b008f89f062fc510218358c252432af089b830d4a49834e80),
(0x235d670a715bf12567066f424d,0x41c02478b9845aa4517e1732131ccc3062c103083888b05b32730308bf8c94463a62b2b16a1804808d146ae9004491c104392411b24b80b6b424982be0177f03bd803e22f71150a153a0236a14eb0),
(0x11aeb38538adf892b38337a,0x32384d5891ea00eb122c9af08987423f9300a9afb4846e285818e81134c11f244af1a7604b00490c6ae90044953002344270411211361843924be012c40846c9dfc0efc18af03bd812e02a14217783a58dafe0c4c1090107c45b5a06c427a6830d4a4982de40a74046d41ee234eb0),
(0x11aca719c19bd9235e2cf197bd5f816f44b1,0x472c1b4e016305f688bac51ea48fa132399ed0a6ac4015368b808dc50b032f718c982ba423a0408926a78934c0c1228f929168448c25dc315e0),
(0x11aca701381253c59eb6f191262de8960b16,0x19902b9480c84063057482d248112489113820887093da66a7142c01fb05fda315e000a938dc5292524c1),
(0x8d6538ce0ace26f624a78b3d6de335bf7bd0932fc0b7a,0x19902b949a2e2063057484d580e564d6d230e894100c6624c61383853bc29dc122d08918269c64982efc19770bfb462bc10ca0),
(0x16713e124691b5e2c68e78ce6fc96ab7b,0x19902b949a2e2063057484d580e564d6d268f818744a08063312630894c2278525d09770c5781dee13200),
(0x11ae6f61381254576fc2b7a57c92d51f0d5a2592cf9ab959c,0xd52024790fc4883841831981844a09b3267ec03838afe463a804442),
(0x11ae6f65389f084e278224a78b5f856f44b057cac6496a8f848b45f04e226a,0x49983664c8ca4cb81a7902744da584aa42341114108d4e4657357282360cae22332071e13b945df82fed18af00cac5296524c1),
(0x235cdf627c24a78b23e228024d59e2d01ef959d,0x2db82988865321e5904c8ccb8443223310b664d68447ef365c0bb945df82fed144a9457823a6263f2),
(0x9bd9a399f024d59f123defd9bf,0x111c0643189414974489c51ac0),
(0x1e2e53979c3d6f37c255,0x9a305a59a850e65a32201),
(0x347a349e2e53934889ade78f387addefd6719be,0x23e00a1515208affc0622474302ce9a43ca3e64d1733241be0029ec126d1),
(0x1a3d1a08d229c9a444d6f3c79c3d6ef7eb38,0x22c12db12e39109822c60dad090f0d3dc2620115e1),
(0x66fd1a0f5d79c12be2b937e,0x1fec0f9302e389cdc822c44e93),
(0xbcfa341eb715a257bdfb3837e0,0x24a004f412e38ad5c526e471b2),
(0x53913566fd1a0f5b67b3ce22b44af,0x2ee03eb80bf41eea11ec11b812b7401a4245d12a1053e829f20ca4070a924b440622c80261c148ec64ae324418890bd581e6e2ac823cd0a7905656321e1),
(0x19bf4683ce26ff15a7adace049b37a,0x4d6002b20c6607ba847b0466629371a70ab2901c2a4c8028ea84aa84b8e51b408bf8a79062c60add06a1836b4165633100770047c0948230f71),
(0x19bf4684dfe2b4b3829c6f80e7159c,0x4d6018cc015908f60d3a15eea130519b714ccc8e6e2ca4070a90eb81d92320f0794847c0948230f71),
(0xcdfa341e704ae9bfc569eb6b38,0x7c70108862fe118e095504774190014fd088304750243c14fc002d847c0948230f71)]
private def learned49 : Array (Nat × Nat) := #[
(0x66fd1a0f388ad2ce6b3a73825a013449af5b,0x6d00a7c31cb13fbc83566e7400ac90d0456363263053484774205f0f7603a383200169621a7277003ca41fae2b91093b0c57845de126408cf82790649e126507e680020233c31570),
(0x17bf59ccde849f37d,0x978004f404d00f760),
(0x2ce5eb337c79c23d449f15a8ce23408d44919bfdf8097159d,0x564206a726f22f20954c8c2c095002b90a8f81fca212937d1849e012602b4b2),
(0x337eb3967cc5716f48d0ce08924da26b8,0x103d08bb0c8e80f8a12640),
(0x19f28d0bf03e7f3826af,0x2e3824dc9f9232120),
(0x66fd67337c69c13411a137f,0x46602a0432ad10ac849bc8aa6461602b90bf946a060ca4070a954040ce820ed338d946fc9b626ebb17ab04c505dec0f831957816b005de0e41192784994050e6a1438a408a7cddd632a417ae8b44865e0213d058d8bb8024a60ca107c404b7c0682331b0794829a424c80fd71),
(0x346b45c9a0f9c5bd11b4de46d1,0x2cbc2784ceaf0),
(0x34792d1e7539c5c06f851f846b,0xc8025260aac21a4099b4963668ed0),
(0x11a115ccdfcdf99f60af,0x73702749c7dc55905318095414d1864ec315e1),
(0x159c248bce896d35a,0x47683b2c92da2af90),
(0x11a4b7a8ad945815d15c,0x8c7027f4562400421),
(0x1382368930df2251,0x46803680639649a92),
(0x19bf29c11b5e7cf16ce0256cd2e4b1,0xcec187044b3302e8b188d69242c506d00a3e49dee0ef608b304b00641a0ee80),
(0x337f37b23511b5e7cf16ce0256d67e8d6,0x3182d24887441e11457031b01db0550b05bf81428a2fe40e309ac089a4048a213727d8929b865720331190f0441823580ef7077b045982580315e0),
(0xe70b3823511b5ab28d7,0x26b0081e15b901750147232a51),
(0x53809c3c65e2c26a37c8a4409002b,0x6305a4910e883c228ae0),
(0xcdfcdec8da95b79f3c5a7c224834b9a3c0548d6,0xdbc02c81b864dcba7322133711b280966665f20408b0e098c47027002e88b1405d66e6935a4923e4a6ac51a210360bb605f5e4c6c14968c87823a8110604e58bc185dec116608af01fbc9dca32c0190683ba002c6350a08940954c584a125d131992a4c24c82520098882dfc1dee11ac0),
(0x19bf9bd91b52b646a79f3c5a7c2248,0x15581a08251d011609c1c5b404bf915a48aaa455fa0a393a878543810262c25092e8838c0c664137254982dfc05d2409c15b911428a43c11d40883046b024c82520098883bdc25ea0fcd077b0459825802efc1),
(0xb38236bc65e2c249,0x480072b294f84d60a35231260),
(0x66fe6f646d4ad91a9e7cf16,0x1db00c6c18940d4380aa6264c061282d3024ba25521a860a5c490ca47bb1a858386801c60c5f1916884dc8ffa6b7f00060d44045d2409c15b91142883b8351103f793b9462bc0f06190f0441823581264177b83bd822cc12c01),
(0x66fe6f6f17347924ce7515b25abcfa3393e0,0x24ba068c18bf8c4a080b6132b08f8126e80e4223ce219d828f80a60722d190f046b024c82ef70),
(0x337f37b236a56de2e69712667011a4cf9,0x106039091e80a3e00552102d93188a6561234090f025245fe012641),
(0x538df011b5e2e6973479cea7c2f7a258b4591a2d1b,0x29d4028c4dbc09ab100e4df5e40d6063110108837e0721225980f38a640120d0),
(0xe70b3823691aaaf959c7bd0a395f0d5d,0x92a04cc018d8065f2a8681b1415520b340),
(0x337ef174692be1e7d15b,0x25981b28641a0c3824dd11d0064682ef70),
(0x66fe6f646d346bc5d1a46b1,0x11510674105ac40b62c8018f813290948235170a278494426b0321006311a5c45f64321e088304d10a4ec3264188e0bb1c5fe62ffa1),
(0x66fe6f646d2353c5d1a4af8,0x2228104708bb094281432452002bf00c44e9fc522d18aa9495c26402ef7257911094808c131108fe016fc5eac11ac09320cc3413962f06193b08b7c6a3012a51),
(0x19bf236bcfc270249,0x4450208e11761),
(0x19bf236bc5d1a4f7a79fcded2b646a,0x8bf809146a286a9302851279062aa42df195504990645a3320129004c442a3411ac0),
(0x45e967eb3857911ac92624d,0x2c9008c18a3ce2fe12511),
(0x45e9ef4d7a79fc56ca70b3857911acd2c68f,0x6c4254201de04a48a274aa380b6318e201ae889c049e419318262cd4f42fed276e8c77424ae12aa0),
(0xcdf91b5e2e8d257cbcfe2b737b,0x1355087d81c2c23e04f4527cd829a89dc0351d01da1546c0a40057e07f8048b464c8321e098883fcc5ff4324f07e28bd7026402beb2)]
private def learned50 : Array (Nat × Nat) := #[
(0x46b4ad8928922b7a79cd6fdefc4b8,0x13d4091e0a6406a912fec87e24fdf0),
(0x8d0ce09bd1e7535a,0xa9a0976849ac52602a3611cb8c9d862bc29fc2),
(0x929e36f7c25c1a496f48f87bf5672b7dbe0,0x1a3016c6254f1347906308e6e07431),
(0x26f446b12512451a08b8ce0bce4970b7a,0x2a781a30ce4e4b6319c74168c934613b51a908547c83063335149194a6c2a401284027a9d38c54c80fdf079b8ca2465d02fa8014c1224457f64e1e27e308b245e4e2fc1066b1479064f40f3a1),
(0x4e015b2f7a6bd12e09a04d812523d2b38f36235a362f7fbe1,0x32f011c456c62285235d14e3a134600d419da8ccd45cb20f271),
(0x26fcf7a7be35e89704d026c092ab3913634891af37f15d,0x54f00b098d4096c6338e834793b241e4e24f53),
(0x4dea6fccf99c02b65ef8d7a25c12d09a04d825f1a3c49449147a56726b646b,0x29ce048f135d19cdc44d8352403a18d48c1aa4420220c18b878a3600fc6131f90b2449ea68d337938b358a3c82f65199a8b964253601a923dd03ffc62382f111),
(0x3382f3925c2deeb3935b,0x3b704cd8478634e3338d94a1055400b1226de0ced49eac0c0c255a88db4994827eb39378142882b2552508fe0c550651232e8193d03ea01dfa331517f78bc24a1942e4908da8bb8026c40f6303d491860a068510817f28c728226210f915fd90d0464c60f2908f114d181ed611cc19610be2022902fc10),
(0x19c179c92e16f759c,0x101035484306248f270f113d4c2b2326f29360b29018186b12155012c8025080f7812ab880c0a4f013b5291e84a0864d6313e057390e5c15f2152606488c0d0a2102fe518e504d881ec601a2298a0bd9464f40bfb201f18d0464c60f2908f114d181ed611cc19610c520626210f917c403f041dfa33151),
(0x3382f3925c56748d624a,0x8ef036089c64a61a077d14330ced496325131073f0980454e64e8f087c8a0a8e604326b1a9102fec83445520151b08d0445304f6b09c88a654847c490526f2033b4a49831fc177e8cc5466282f66122393d94664210ca1724846d462f02f8d18910071c52463289198403e20254812bf05ff8bc9c4b1e514817e084ba064f40fa80),
(0x135aabf3ceb37e6f4,0xd8049ac53f84a361),
(0x79cbd688d6249,0x1f86103508b98cc505eca327a0),
(0x19c179c92e2b3a46b,0x54d049ac53f84a36114c14e446a540fdf08e6047885e5232631a9404d1821942e4908da8c520658432ed098a0bd9464f40f8d18910071c52463289198403e201f8212a40),
(0x1e724b8ace9bd11a08f4249a4e95af9c1,0x132403f714c341b2c536200b10a6745ec6026119da90470a1f2239f229d0c4401fbe333619810c9ac6a402a3614918ca2463560f8807e0844705e22327a0),
(0xdec69b67bcd7337dbe0,0x5f184d08042c05571),
(0x1e7224f89d35f227a0b8,0xd4506be8cd8822620f630),
(0x1e724b837b1a6d1e849367ba4ea33af37,0x3b6844ec6a5c0414190d889d458c640d41a9684cb0073e218c39420467c0238403024e6944402504326b198a8bbac5f10138408a40bf04254c3278097684c505eca327a0),
(0xf39127a4591ed15a67bcd76f7fbe1,0x42202d814d8822620f6303b683e5c9b00267c106a09500a51233151),
(0x1e724b8ace91c48d4f5a,0xb68098680858063a15300310095b8c56c4a362a97828f86a58121601cb12b54cce6674824980a5b8a2a832a617758be201f820c4a226a10500a2524b7223b890a609b3842e9298a0bd9464f40b631937805649088303422a9933281a3e117c1),
(0x79cbc5eb3a6f434da45a6b7be0,0xc74261a239625b40c0cc042c00f318fe0ca984adc71541),
(0x1e7224f8aec569af80b8,0x42202d814d8822620f630),
(0x1e724b8aceef862bb7bf,0x231c042202cf0b4888eda3533053c08350606611fc198a8cd182290311817f30cd5c1f100fc10),
(0xf3925c56748e246a,0x12e801548963c07864dc713101d4d01b0025402a9901878d10e5302041d0871c9702513e18910a3fc5f1a153103b8949bc05d2450a226a10564a4f4128919530c52066100f8807e084a900530503422a9933281a3e117c1),
(0xf3925c56748e37be,0x12e80154898fc56ae44f530c59b96417f64341129912d8ca4c61302008e0bca40c40644913d28c7889ed60a36299a8ad10a4d6107520770af34139a127a09a3043286708114819530cb085f1002982757909149c9211b5181a1154c99940d1f08be0bc9c6a6a0fc10),
(0x12e049f7bfdf0b5f12ba497,0x89881db40a9c010d1),
(0x3ce497159d238bcd892c8b8,0x4f5072c8119417f64b3121a08c98c1e5211e227b584d1822902fc10a9a8467c2a6c127a0),
(0x1e724b8ace91c77c335b,0xd50061193e5c08dc4eb0111f054e02a6e0b6e106f0950091d8329b09448ca5465842f88062514c505d5e4e1e27e308b245e4e2fc1066b147905eca327a0a9a803506a6c13151),
(0xf3925c56748e3be1,0x163e0a73127a9a0a8d34201a2248290d045b88526300cf93ca4226211e227b581db41d60113b10ca8a494563246bc263193a3c1f1a32ed09358c488146c21c71a9c80350662a3346098a0bd94664210ca1724846d462f0338409530cc201f1012a4014c1467c24f412bf05ff8c0cc2a6c11fc18a40bc9c6a6a0fc10),
(0x1e724b8ace91c51719bf,0x12820a8c360527806da8c9ac62441190051b0871c4fd0256e18aa0b924236a330807c404a900530552b448294afc17fe30330a9b047f05e4e353500d110d0464c60f2908f114d181ed6114817e084c505eca327a0),
(0xf3925c56748e28b8,0x13d414c8027709810060015c2153b05fd9392c868232630794847889ed6134608cf849e8257e0bff1819854d823f8314817938d4d41f82153a0),
(0x79c92e2b3a471,0xa94815b84300246a38bd8bf7c07ee50fb142e14730047c153c0a9d029e060661536014c147f062a8314817758ca546584311817f30cd5c1f100fc10),
(0x1e724b8aceb3df37e8b9,0x32280c2e2791267b1c5c04f1c0f291907888f822f0331417b28c9e81f1012a518b983f0ca330334009a304e442a7a10ca1724846d462902fc10)]
private def learned51 : Array (Nat × Nat) := #[
(0xf3925c56759ef9bf,0x49ac0360082d147692fec868232630794847889ed6153e02b70c550668c0fdf088414af4172c4553081a0ce442a7a10ca1724846d465b22fe517c40472822902fc10),
(0x3ce497158079e3d737c2491,0x93580ad858c60540113a919f097f641a229448cc505eca327a0),
(0x24f35811b092024a,0x7eb83b00c6824ced2),
(0x79c92e2b3ab7c,0x4a580d4221c7141e9266093044ff1155a122c4cf22478c211f045c063c4278e07948c98c6a82154000c0154fc1f2e209d12351b08ca2761178198a0bd9464f40eeb198404a900fec527c05cb1154c206832d917f28be20239412a518b983f0ca330334009a304e442a7a10ca1724846d462902fc10),
(0xf391279a356fa8d1,0x11f845c063c431290),
(0x3ce497159d,0xb57031018aa4d05a488725fd90d0464c60fd717948550c24d609cd04b31b8b0ea8412a518b9828f49f864b9627ef846604aa6110829a0040d06722153d09a3043285c9211b519c204520654c32d917f28be201f8211ca0),
(0x12e1e2e06d35856716fa6b9,0x268c02fc6fcd15cb138b0caa611082),
(0x56c893eb38b7d9ce5efc92b9be,0x1c642262111b03b680350473e07432),
(0x2b6449e46f34baded2b79bf,0x7a9089881fac1eba0fc51),
(0x3ce49708d05be9a5ef7f39c,0xfe02980a536154615738551c0afc152747ef8a7f0662a2bfb21a08c98c1e52134607eb8986085305391181a155142a8812d917f28be20239410ca1724846d462902fc10),
(0x3ce49708d037a1a5e2b6f3a,0xa8482a809a92528406de0ced4aa4e34e3155a88db48afc461e38fe0c9e822902fc10aa2043dc57f64341193183ca4268c0fd71),
(0xf3925c23416fa46a,0x1ea42284138f361789710015a241f169698244a4d6057e04e68549d2a902fdf19810d5241948326f028510564a62a31e4193d04e10254c2bfb21a08c98c1e52134607eb8986085305391181a155142a8812d917f28be20239410ca1724846d462902fc10),
(0x4b878bd67049469267de702272916,0x129b057384cd41ef047a52083004708e604b631),
(0xf3925c23416fb39c,0x94d8396495ce04f527e2902d00d74354b02a2800941c2a152747ef8c8f413f83315166b147905eca327a05fd90d0464c60f2909a303f5c45305391181a155142a8812d917f28be20239410ca1724846d462902f2717e08234cea940ee00),
(0x1e724b84682df6f7fbe1,0xa91844c42236076d006a0ca24662a31e4193d03e201f820bfb21a08c98c1e52134607eb8a34cea940ee0094d825b42a9815440),
(0xf3925c23416fb15b,0x3d742a42b1311a923bf144e86354d08cf84a100b106bcd2593109b0a71d018b28aa0ca98662a31e4193d03bac5f100f2717e0813d4d4c8130205fd90d0464c60f2909a303f5c6a941335194d825b42a9815440),
(0x79c92e11a0b7d,0x2a4e1522070a955382a9411fc1aa2008f8a41e0341193183ca4268c0fd71),
(0x79c92e11a046b,0x1428548408e2528402c41a754d64c426c25b18ce3a03164e15027a9d488de4e31fc18aa0ca2463c82eeb17e0808f8a41e064128be0a9901fbe0bfb299a8c4f863e251f50aa78324443444341193183ca4268c0fd7198a0bd9464f415440),
(0x79c92e11a19c0,0xa140c25281a1154c972c017e12bf03854229032d917f28be201f8211ca0aa2047d42a9e15500),
(0x79c92e11a115b,0x1549014c11428a722303422a992e5802fc30ca1724846d4629032d917f28be201f8211ca07ef847d42a9e15500),
(0x6ae25c11a922e248,0x9378154c82b245601),
(0x3ce49708d0,0x171a07f620ad9154c20683553039b8ced49d922ca404d19554829c635510aa802b20a3e24fdf08fa8553c19222bfb20d110d0464c60fd71794847f0668c131417b28c9e825b22fe517c403f04239415440),
(0x3ce497046a,0x4c409670245495f2273717f88aad0a790279123c6133d8d6e412a518bc0c6d4661012a408b80c4a413464ec910bf18fdc847c129518a40c73023c4355409610be201f8215440),
(0x3ce48d6249,0xfc308cc0c5cc668013460),
(0x1e724b8,0x5c681aec9114473718f890c4056a06d7b14fe13abc9894429829c88d5582aaa0e1527648a68c82fc6fdf023710fdca398023e08f10d5502a88129519610be20229030ca17e08392422a831b519448cc505eca327a0),
(0x3ce48e2f3acdfadfb382cf737b92513006f4,0x32841f10125317629059813d605a404500ace46a5289fc28da8ccfc15be51781),
(0x3c76b395bf579b3dd2f449624a25f916a4d1,0x118e06a6226d92be45d8a31ed0),
(0x1e72f1d238a346b38f3acdfd6fd6fcaf3ce0b3dcdee48c,0x2b802c9442cc295b392984c84194212c217c405564096c355809a594ce8239c12f91926046d4667e0fff188e0bc444c2032ee169e0c78862f02eff12c284c505eca327a0),
(0xb59137d6716f448d12513466b8494,0x57c84a0c259c332102fd0c32851be62442),
(0x4b9df02bcd9ee57b,0x120421e072980),
(0xf392359b411a35bf579e7059ee6f724695e916cb36,0x4012e306aa81ef84620292e11828ae4c85325253138b185b80c5c2166007304550636a331417b28c9e823880f1015978bbb86aac11dc1),
(0x1e7246b3682346b38b7adf056fd6fcaf3,0x43b0556c00ce09152aae82be45fe227672aae03e204e164ced19a68d5681af611f1035d88204171a4e1521a71968813ba217e38bc0d55c224c31c407880acbc5ddc355608ee0c7885fbe07431)]
private def learned52 : Array (Nat × Nat) := #[
(0xf3978ea344d2159cdf02df95e4f5a2bd2cde6b848d,0x408019cc4bc687624541abe45fe22e0813c890d0449f0070b26ba83a10669a2f8618bc0cbb863b831e21),
(0xf3978ea344d2159cdf056fd6fcaf27ad25e8af4b37,0x47b41f102af9096101a98e52a512b197c88fdc6498155f048a934f063c431781),
(0x79c91acda08d1df056fd5e4cf77ad1bdd9f6b36,0x102025e34299adb4c9b6534b27628c9301f1034761317832845aea33311929898b842cc00e6093a0c6d4667e0f1018cb0161426282f65193d02cbc5ddc35560),
(0x1e7246b3682346b38b7adf056fd6fccf7,0x6c4125c0ca606aa8bedc253015601ab083bfc43fe2585014e0b5ec1f2e31f1099f84c505eca327a0aab847101e202b2f17770d55812200743167c803cc654c355e0),
(0x3ce5272b7aadfb45d6fcaf29cfb56c93248c,0x37b40e7626f1196102d5ca52a533a08e703750d57849fd31fb8c93023f630fb1),
(0xf39468b45d5ec48d,0xe160b1e29a68be1863b831e21),
(0x1e7246b3682346b38b7adf056fda2eb7e,0x28e2156311fb8d59012102bf215c689aac4d7655620aaf0184065dc2fdf0),
(0xf392359b411a359c5bd6f82b7ed17,0x56b04d9955f220e8193580c1416ae2b46101800c408e364d75229b1be186498334b0918038549f10317b14fe9b2846194133118df8a5dc5046356508aa0ccfc2aae0f1018ee0c7885fbe139c07ff8c4705e22327a0),
(0x79c91acda08d1ace2deb7c15bf,0x9a58493028e2320c16ba8a08c59a6298c101c82a8002fc238425d10d59822f8312617788c788512a327a0),
(0xf39235a2e55e4b7f,0x4d2c2498147117c3035d452ee28231),
(0x1e729395bd66fe2b739d579346c93248c,0x6cc03f252c2048b0ca54a69651ce04fe90fdc649810fb1),
(0x3ce48d68d15792ce9a3648d,0xab3031711c2c9aea134d17c30c6d463b831e21),
(0x3ce48d66d0468d6716f5be0,0x28e2156911fb8d5a819b62c38259c8cadc2ad0017e16c68bb240e6e156703a18c4985de22f1618f10984065dc2fdf0),
(0x79cbc5de3a471ace2deb7c2498,0x25b027f027704b5014d1905f8e58423f727c4051c4a4604dab08da8ca246aae0fdf0),
(0x1e726d0238d6716f5be12461a317008b0,0x96103e202770019c225b0cc3813f8076218fb82d4058bc29a32764105f8ccc843f728da8ca245fbe133a0926055b01e2031261),
(0x4e00da0f3adf0ab4c49698068ea2d49a39bf,0xc5e019010670ddb4730e01c701d8863ee0b501),
(0x3ce48d66d0468d6716f448c,0x965018488ce043662aec24fe9268c2adc0f88196104a54a256356d06db8b11894384f2117d68cce8223a11ce02231493021f6328917788c7884c2032ee17ef855b02ad60b2f17770d5581e2031261),
(0x1e7246b36822e56f5be1458235d5a715b,0x33802f9944ec0e822d3a15501ad10dd38662e24c61205455d8438426ba855a013fa417e18be0c6d4624c2ef11),
(0x11acda08b9df0a34f37e68d,0x31181b6e511f086323a70dde22f101),
(0x973be1246e6fcd1824d,0x17da0bc623d20cd80245811f70),
(0x1e7246b3682346b38b7a,0xa2706be11c58a19403050ab902be45fe2276722d1035d4aae20f9305a80a68c9744157008c508c7c8e16534d17c30d5bc2ad612891aab83c4063b831e21),
(0x3ce5172b7b,0x918044745f10324c096103c541fd251cc2),
(0x6d0ace9230d1849624a13452f89805be2e037c28b0,0x13e03508936805fe4cf822398bb1458bc2d5017641308c8cc8446e21fb93c58642a31ed0),
(0x4e00da159d56992509a297c4c03cf1ab44d7df0b475a36b36,0x4b2830b84cf22d3a11f391aac5aa04ec532a0133e050a62a0b1),
(0x13802369b42b3a48c34612589284d14be2601e78b7c7a02e009afbe1,0x473062f08bfc48b046a126e7184f8eaec0cdb1a3aa55d41b6e2c4627788bc405e2c30fb190a8c7b4046851fb1),
(0x9a293d49b8935eb28f4,0x1834124e189f044ec43f846c12),
(0x1251344d6a494,0x1b1820e445ca0be710c01223044c8605616e3009a8434e2af922ba94a0c08d464a211a71c308a6420fdf0927146fc2272268e10bf1cb841e2a423e13bf82b4c4c8a252327b59461c4e1643412605038202af0127618e20c90421942fdc17d10c64461fa28df2530123bc9f7009702122147a4649832f11),
(0x13451e8f37,0x4c8421b05178148f8ae4465063282196e849d862bc32ee0),
(0x49c8d059b4de8968f7e7a05efd678d1a,0xe860c4638199ac689482418c36639930ccd94426d187b8c5785e662f371),
(0x49c8f456badf8efc4749cec5722b559c,0x73b055e129d88e6e22f519da924b45346479f10dc8d5e81f1032ee0),
(0x49c46c47a093566cf39,0x1c107010834c4a5e41802499095b8c468557c04fe99678c36640c124039d5ec03c80e2b225e123b484ea4ac8288f83f7c2276098c21921cc3025d41277091603c48a49c51bf01e813198a4a606f618e90555c239411b518be0c55063f831271892820b48f3e21b91abd03e2065dc024d0),
(0x1271ad51a0b3813666fce704b4,0x26820b11177b947c093c841b3266a99eb893d20f8817638bfcc5e7430f71)]
private def learned53 : Array (Nat × Nat) := #[
(0x49c46c46809366f79bf,0x6cc095c525d18f803198a3d826ca14f20b0e09dee12aa18bf8d5f8225051ac0883043dc5e6e32b505cb0bfc01dde312507c40c57862ee024d0),
(0x9a26f546809266f737d9cf9ac77c2f3d,0x144809ed1868480ae2fcc29868bc881f3c315e1),
(0x938d6a8d09be924d67026cdf0c5e96784b4,0x19aa0b0f1718839b4554852d3112e9ac44420431f02213886cc8f5c411834f483e205d8e30f71),
(0x12711b11e824d9bdcdf4927be1,0x8f803198836651ec16e4944a0961e2b1a136a093ec1cda2c462a1b14528644a330308da056040bda227527e90d600224e30f7179103ccc5e742887298103c18656a0b9617f803bbc624a0f8818af0cbb822ee024d0),
(0x24e59c4569a324b4,0x213810880f5c4f8e0),
(0x49424e23623d049af38,0x9348444c884429e428cd047b0a534122518da0560c25ae0b1118f81290444062ec7118893f48661a01a110c789d0c2b04157f095a82e585fe00eef15b18a43c85de4fe4089283e20648212dd087b8bce864a2317709d19893422bc32ee0),
(0x24a12711b11e824d,0xe6812ea0abe8c7482b08024d089280244aaf40f881),
(0x24e4682b4d5ae77e23a2df16fcf3e9ced671ab7be0,0x59e039b806cc9578630c239d91b2854ec4c38217a89d0c61ee2f371),
(0x9391e8ad356b9e00efc4747a02df16f4b7e79f4e7677f59c,0x1b304fe90a30963429a300698b118a76a358604968c3dc5e66279f10dc8d5e81f1032ee0),
(0x12711b11e8f39,0xe08380841a6252f20c011054c4da4ac824990ba3882166a41111a100184adc70330ac3838ac960c4275247694ac402a04f5214be145a85ec8320208cc0cc3025d4112a093b8462447a04c66219709580174a26f618e904728254c31b518aa0c7f0624e3125087b8c578505a479f10dc8d5e81f1032ee0),
(0x1bd51a19bf39c09248f04d3,0x36500b60d8705192011494b5810000f3717638bfcc5e7430f71),
(0x46866fce706af,0x4f203bdc23d853411),
(0x12711b11e99bf,0xd98562423e011c72633115802b1411ac08830449c65dc0eef117795620224a0f881),
(0x2689ad51e937b9be9ac4963be15699ce4526249,0x1bee0aa407f3832a8d66845ed17638aa9484ea4fd219ed05600224e332f079d0be78510e530207830c6c4244a128f12e2038c4a2bc21ac28f803bbc61ee32ee0),
(0x13448d88f489c245a6f737d258ef855a6739,0x16e015482ec710190c820066a6b2f22b015630088221b429038969c24880e31291283cd4224e30f7179103ce8572c2ff007778c49422bc32ee0),
(0x49c46c47a12c77c2ad3,0x58d02050d88c4b8412a31471ca3bc0560040000dd05d8e2fd21986813ec034234621ac6806cc63e01127187b8bc881e662f3a19188bf90121e4b9617f803bbc45de5588089283e2062bc32ee0),
(0x24e23623d0499be1,0x161e0e6d18f6151885e6a324419698816c5622358e079102b8c572c294917f803bbc45de5588089283e2062bc32ee0),
(0x3c5de7137b9beef82b3b15b,0xc784065496e41a120b61a198261a231102c7848c467380f9e1),
(0x12509388d88f4,0x7ca04454484431c9194f84668194009e4294d047b09e6a3244196b8016c562231f025208880c6b2007430ac78562c1dde290f21779562015c6358508af0c3dc648212ee096e8449c624a0f881),
(0x938d6b59cdf02b4de748d056b9df88e8b7c5bf3cf966c4b4,0x5f902324ce6e280a16c69d618d25a279a156410c90df10315e1),
(0x1271ad6b39be0569bce91a0ad73bf11d16f8b7e79f2cdab7ed1d,0x1c702324ab0c6bf214968ab20902c610b334e0a14c5f102f290),
(0x24e35ad6737c0ad35bd23415ae7803bf11d16f8b7e79f4d6d66cd17,0x2d5c1be46c53355c88c305d1c2b1a270b0d64c0e6e29fd32cf1bf7c1e6626ca161c13cdc4e8630f71),
(0x12711b2b39be0569ace51a0f39,0x2b0c0d8d119290108ab28090423650abe4587052e409588054092f8519819860437865d4112a093b8462447a0432e12b004748239411ae10040be0c655e0fdf07798ae94624a0f8813a18c3dc62bc2f371),
(0x49c6b5ace6f815a66b94684d6d5ae24936891d0968479,0x56482562015024be12410a5d4112a08c48bf7c1de627431),
(0x938d6b59cdf02b4d6728d079c0924da224d,0x135d073c8091c18a2293702e392e0ce37e43a8375d893a4559042e52acb0494c1f102ef315d28a790649e1265057c8ae4426282ef607c18cabc1c2a473711439a0ec831e2f4d03378bac41428726403a18c578661800081),
(0x49c6b5ace6f815a66b94684d6da2ead71249b448e8479,0x56502562015024be12410a5d4112a093b846245de627431),
(0x9388d959cdf02b4d6728d0,0x9b280b94ab3010ca0acb84c302330256006dd8c4fc2502066f139b8b85494822eb1057c88a1cd4286b910aca8457861ee326405d2880205076418f17a6844941f103314177b03e0c655e07431),
(0x1346b399bf5699df88e8b3659d56fc9eed1d,0x2f80096a610b317a89a70471c28531),
(0x123449c68d23656737c0ad359cbce51a6d17,0x50740840212a16f892ae49be4436c12c212d5c8d384c53374709de441022e16177c056681d162b8d239b88580d3fa659e3513855905fbe0ef317c30ccdc251e3277033e947886b32018f17a684c3000102150297502e9452084af91972043785f0632af03a18c6b8624a118918e903e204ac011ca0),
(0x35aade91602503bf15e9e7d15b25a46feb7ef17,0x6a808c925890aae44808212a201c93b0c42fc2fdf0),
(0x91a46c35aef816f513a4580940efc8d72bd2df9e7cb3c269c56deb64b4,0x3a2c171a4d1c23fb12324a83a204a12698bbf06b380bf9104089d04d98e64572),
(0x2366f8337eb7a9bf22c04a077a12c9e00efc47479f3cd9a2d15b7ad8932b7ef17,0x1a120875197181c541d0a233716f918bd497024ab915ec8b0a881022b12174b9321c4c36440414a4884a8972c20392761885f85fbe12981)]
private def learned54 : Array (Nat × Nat) := #[
(0x46cdf066fd6f513a9bf22c04a077a12c9e00efc4745bf3cf9e6cd168adbd6c4995bf,0xafa08bf026040c022df2317a912d455144e8b15c691fd8a83a204a12698bbf06b3c11c20),
(0x48d12711a88d959cdf02b4d672f39,0x1d40172c20d600bf0a99c8808216325ec92ee085ea317e0689881d082c067da13a08207c4d8a0bf90acf8494c6b3a0be015d1086cc6384159b071591f88657012e4095880540a2d4329818cc0cc3021bc22df219894ba82254127703a98c62447a0432e12b0044a4266e11d207c30c72822a8328f19528c6b840102f831957846501de62ba5189283e204e8635990),
(0x4d1ace66fd5a75bf23a2bdcefcb367ae2ce8498d1d,0x13520138274581a706b3428531),
(0x2468938d1a46cace6f815a6b3979c345d1a6479,0x6f8837c88840436c1a0e8961096ae412a134e1314cc74a4e8e13bc882045c2c2ef80ad08494c42c0645715c69289c13c64150248214ba824ee1189157c8ae4426282ef607c18cabc13fa6ef315d289d0c4e6e228737740a0ec831e2f4d058f0cbf8a6180560089f80020624a0f881),
(0x49424e34691b2b39be0569ace5e70d17,0x47441e5610ca14820226c544e2acd2ad1041a8ce164f1e098601580227e124c10040c4941f10359904c812be457221314177b03e0c655e07431),
(0x2469a34d6bbe0cdface62713bf78b09251ae479,0x5dc0058c45ea29a916898c94c42c0645713a082fe422fc058831a8138ac93c652ea08c48bbf05fa604d3197f14c30001033281),
(0x1ad5672b7a78cc4e1e2c249358670449b37f,0x135d007c039e41cc2072718bf08718c2c6335208df915c807506ebb1),
(0x2469ad6b39be059cc4e277ef16124a35c8f024d,0x8d20f2b10b18c74426a4023e1061023600e8226c505fc845f80b1063502ad283bd81f0632af077e0d07449a632fe298600020680e0acd27ef83bcc574a27431),
(0x1ad567313823c67049e67e0,0x117e0393911a4dcf26f1d0),
(0x928d1a6b5ace6f816728d189c4efde2c249,0x2fe40e826588369091d08e6ba35a700b18a6a4619415a60a0382b34ab480fd3018f9134c5e3c12fe29860493040102fdf07798ae944e862efc1),
(0x12509388d446cace6f815a6b39,0x129805848b5c8068a31d8270c84cc0074a49a520408afe41b78117e013319620c6a0411626e619578e2562f0c1269829544598341d096400e20a03455a8077e0c64414284ba21ad181f884c7032311ad00566410764008193204930654a312507c409d0c431e2f4d0),
(0x46cace2b4d67137a39c45fa33b7e0,0x6e003d0270d00dd05cc268fa0),
(0x1234d1a46cace6f815a6b3812491c08e537a,0x67580ae498ce52cc05fc8113897a068d52ad503a90a5b6491721a80b7d06468317e162b18874920e62413740988d4a5ac11de04ed8cc30a5fc325102698041c283a0240177b008144fec2a1420f88acac4484474310c78bd34236a0f7115d10af80638411f00),
(0x8d8b3e27b56fc0d86b0,0x74580e98a6a407f62),
(0x2469a348d959ccdfab4c8e047229c1ce02704783a01cf9e7cb3e27b56fc498f16,0x1c07a04e1a01ba0b984d1f408d535e809228c9a6141d0ad6030e04e0c462910ed102f01cc0465d26fa09440d8ac67ec10bc8a41ccdfc270711200bbf063240205177b83bd822cc12c01),
(0x2469a348d959ccdfab4e2b647023914e0e7013823c1d00e7cf3e59f13dab7e24c,0x28801e108e0c2b12046f1b0e08072510303a00d6b4023a51920),
(0x23604e167c4f6adf92c1632f16,0x18a42b5821791a0e89c1c420e2efc1),
(0x2469a348d959ccdfab4e2b647023914e0e7013823c1d00e7cf3e59f13da2f95bf,0x4668253402d312898ac48172c203920bf0d6bc045824d615c31494463a635ae077b84974423a51920),
(0x66fd5a653823c1dea2fc4af,0x9660399c9c12636b3),
(0x1251a348d99bf29c1ce08f08d159f1de9ef517a6adbc5895c24c,0x117e050f111a4cfb42163118f926a45d8048f91a0e8934c43b44241228c0197c19d64ef60),
(0x24a34691b337ead323814e0e7013823c2344e7cb3e7bd45e9ab6f16,0x18f83b0091b0541d111f1041c625052511ad9056c4120e624019260c64824ba2ef60),
(0x928d1a46c35ad6737c0ad3269c56deb624929c1ce0270475,0x904103e065f05ec14ca04ef2231f277c02e089b8c26ca05cb0b0e0a206017e13a00d6cc0d8a0bf90ad8004389dec1166039c10b60e4ba2ef709600c64806be4229296b047782498218f17a684a7c244e11ae1ac4ac71c8e8631271),
(0x2b39be09bda2c91aef18,0x240110a0f830a5a93bd8641607431),
(0x49446c35ad6737c137b23a13d91aef16,0x56bc04fe4bf9191681b145c344c5930cd9ad8c501032fa010394d4842c60e3717e98507449a631ac097f13fcc589255b5095c04930620c07431),
(0x2b399bf9bda2c11aeaf8,0x91683868a6402885177b9264cd668520b0),
(0x73845914580d915c,0x94d046688a262b120),
(0x49468d2361ad6b39be0569ace09a6249,0x3905fc8d6e02640122d03628b86891b0623e2894112bc1de622d312c090d586b6e07c025cb0bfc02b6c031f278f00b9ca57852b8097f156d02b12b1c728d604418243c15ab091384a7c2498312718d709d0c57442ac1190582f80638411f00),
(0x1a36b399bf7ad8920d5e6b778b1ce1a3137a,0xa1204b10399c4d5e2df409660b8c0922e6ed5377b04598258033411),
(0x159c1241abde3315d45891d452337b09c1ceab7e470,0x603037f048b419f64e1a25dc91498c3c21330189781d58468a4b2f2),
(0x68dace66fc4906af35b9a5de2c8b168c0a466f75bf,0xc38002e88cec4afc122d19ab08bac02c631cb14680c7608b202649099804c885be8258b34b11ad24ab760ef7077b03bf04c80316609600cd04643c11ac00060bc18659011910),
(0x68dace6f815a6f5b1241abcd6e697348bc59162738,0x4d58245a066e019d9058c587051cb102e8b86451a02b4921a28c760a66004bb25bf82aa4156a0bf906de056f02358121e0add0020441c608901320084dc86e86ef7008713bd822cc12c013a18cd04431e2f4d0),
(0xdf044e22b6691347bc662f847539c9de91ae8f3,0x8bf04ff84b8068c43)]
private def learned55 : Array (Nat × Nat) := #[
(0x159cdf02ce22b66af3489a3de2c8b123a9ce5a3537f,0x13fe08bf0a848d3be41e11071856f8125a058b01b81ccc0625e0a6818ec01c6ca5b6006600691ce7024160f71108713bd822cc12c019a08863c5e9a0f35252a8bc30459827431),
(0x68dace6f815a6b381241abcd6e6973489a3d5e4f16,0x4a601ae40b0911a28c760a6600d2b270c82fe41b78117e01d291620c6a055bf004089d90d8266a55157713cd4ab7a12c8026983bf06322074310c78bd34236a0f7115d10af80638411f00),
(0x49068f7bd04e11a64716ce22cc526472,0x386017b60e95089782700428844792),
(0x4d468f8bd04e09e48d36ce22cc4e6250,0x3970115c0bb508978270048f64ace2),
(0x34689ab7c02483578930d1ef7a8bd55f8a7073809c13c962c91646991c5b3915c,0xd001164c97663b8167590bf0957451cb2ae1024b045e4628609370570403b46369028984b4c5dec12cc0),
(0x92849c46a23656737c0ad3,0x31b0159c4c7e28e58ccc01c3028d0125d928e496fe0aa9055a82fe41b7800393ae180050565e264017638440c1eea329a21ba1cb8023581106090f030e0a39a0a1413a00d70022cc0ef709600d07426822b7221749142882b243882650121fc849a25602adc82e88436631f008da856a4254a2984189283e205e9a07431),
(0x957382ad969f5f8095ed9d,0x9ab0316809e228ea0),
(0x6b5ace6f815a46af2479ac4492738,0x8e3846b01c1202b919660571400b63251011602354c17252db2451093a4662c273711af9496805ec5312070a93b2465ac11de04ed8cc88579029ba378f112eca3d8558a39798c7285f46327617740c834440a329f08938bbdc268227431),
(0xcdfbce1eb737a8ad12b91a0b38,0x8b0171ca9fc71630),
(0x4d135ad6737c0ad2357923cd62249,0xf420b833a8191c6ca37e43a8375d893a455904ef31ae381cdc53c8205b070a93b245e3c3244050a1cc301c0e31061ae304e70241611ca177b84d044e862be017d18c9d85dd0320d1),
(0x1a2e8b2357bde8d66738,0x101826e8e53451ec2),
(0x11b11a428d79c09208ea739468abdab7e470,0x19809d22c7e061512bd8068a606c2),
(0x1be078ebce1eb669329cd6fc8e2255,0x7120217c8942129811d2993a4961232db1),
(0x49424e23511b2b39be0,0xcc04e9163f030a895ec11d817d78572c2b940737174b953ed450e6f0c150a1abb894aa22cc18830d7242488205b10ac93280849a35c805f00be8c5dee127619a08c728572c2ef413858bba058cc2fcf17cc83dc06678118a09068d710031e274314c20c4941f102f4d0),
(0x2361ad6b39be11249b4737e738,0x2e8823e00a143633109009daa4e812966045f81c44231312e30ba648a8c51de08b1818500010513318d70ca7c224e31d41),
(0x49446cdf0e6fc8e8ad2,0x5c702e30bc785ed032d313858b198631412490),
(0x1346b39be1124e6fe6b6b3623a22c1672f5a,0x1a660e70319a125245484235a39298c9dc02162324017282f802790529008fb84c505dec04f619728bf7c225c31d41),
(0x1be19bf3d766bb5bf,0x4a240a8004e90),
(0x9a3be1124e6fcd727394584df91a0f38,0x6bf076b0c9dc1a664b3509e31971c422c52490),
(0x1251344d6b59cdf0892737e6b93589ce55a6d17,0x320069993368e78c638e07428c9dc16a031d209448d7441634202c178f0d7400e162b81258f130a89d2e55cf01d411678e3e02f2020118bf3412084af919720437849ec32e517ef844b863a831ae192484bf8a618124c1),
(0x12513448d959cdf08924da39bf,0xf015009b1a6b8125a80b0a8a5122e97250a02f80574431c20ae90573809a652fe29860573425c810de127b0cb94572c27c517ef847506790524908970c930635c31250),
(0x1251ad77c22498adb45d1a428d3579ac62f4738,0x5b183558960a49e0192a11de8a22a2bce157b050c828c40e6d279c0c5e8537431ec294f8449c4e1632d31),
(0x92849c46cdf089262b6ad2,0x17b42b02233815b18b3cca3740f8e022b946d040b60f1e192204d38661812250aea03bbc5e142a14195a83f485ece31ca15cb09c2c5f342ee816330bf3c6678118a096c0c8346498316c19478c4941f1031770),
(0x8d9be112491c1ab715b5699ce1e7113859c11d55e537a,0x238e04fb06c2030dc5708328c010d1332c99d6237433ce1adece4a203d0177b00900420e037020f88a850a39231de0),
(0x12511c1ab2ad339c1bca2f46af,0x1704031f1763828e486e871390),
(0x495be1124b4589a6475358cdf5e2e6f28bd46f8d5c8d2,0x11c7040a013ec1708342e858d09c2c639231de0),
(0x1250938d1bbe1238356dab27382699cf0e80f408bd2b5d2328b1,0x523807d04204285410b68949c84342b0521a11b5009cda511518bd0997c4b3462413),
(0x24a1271a348d9be1124e6f9ab6d595699ce1eba475358abda6f6f17,0x2cd4238e525a0891839b058684087348301de8d86c2e132aec83164063e4b822aec00f40abae0c4627e90c40c15162ffa194f806cc63e00008202b947244a8c51de08938c4941f102f0a1),
(0x1be1124b5655a67383a04500d6337d4589bcc4986af,0x25180ccb26c21adece38e4ee2027d82e105544346216360c95019d63330051c912ec86e871390),
(0x92849c68d2366f844939be6adc56dab27387acbd748ea6b1,0x222a0246132f8a6c447a055db092880904c48021070269857681e1435d603e015074253e11271aea844cc633022ba223590020a3922e9928ef046b8624a0f881),
(0x8d9be1124b3d89a6b3c579abde6fb37b8afc5f1636479,0x6dc051303c00130c40c431c69a5f083d8221a0891893eca25411c70),
(0x37c27383a02d022be47813613cd6f8b17,0x4538105065ab25c20abf09a90329a0)]
private def learned56 : Array (Nat × Nat) := #[
(0x6f84e70cf63a02cf1680af357bc57d63647812609b09e6b7c,0x36e028981e000986206218e34d708525a291b894404fd835de0),
(0xd1a46cdf0b56c9a673c5a0235e2f8b7d,0x3d81214110d023604da843262),
(0x1be10149ce19ec74059e2d015e6af72583c596364785be1ae4972138,0x2c615df14d48c4a059304f391),
(0x1234d1a46cdf08925ab673867b134ce7874059e2d015f2af357b92c1e2d37d9bd9bcd1aef19,0x6dc051303c00130c40c431c69c48c49f655e1011f0a3600f8a31f50af0057740fb421da268209e70e2ee0f391),
(0x92849c68d2366f844939be7adb56e2b6d5939c3d65eba475,0x92832cc629c2002173894ae80cac71bc11d10824008602f48055113d941dec2ee21af102688063e4ec021200c578048422fa17f80bc644e4827f625cb12b64abb80e99233d9211ca3bc11c919260ca7c224e322708d70c708036631f00004144941f1035d50),
(0x1344debbe112491d1a3137b78cce7cd6248f,0x1fa41580076393c785fac2f0a1),
(0x9289a246cdf0892737cd5b6ac9ce1eb247468c357e2bef17,0x59480ad49fb251b40257816048ef4045714c98b0d84ba81328118f957900f804b961043824ac5fe00ffa189388020a24a12fe29260cc081e0c26142),
(0x24a27ab56ce70f5923a3c58de6f19,0xd3415a0522025b19081c84ae219b20b18316418925208030a10c7c9e3c115e0),
(0x24a1271a348d957adf0892737cf5b6adc56eb7c738,0x5dc03c0001b42121249012814d8aa4163166014d40040e2017104c8b1a425f42f48269e83bd86bcc025b11fe11f68412025d403fb10c7ca83a2f1e01200934c62bc15e5059b101788a4e4f06102611850900072b8097f1578c18b02ac110d98c70823e0000829260ca3c653e1127189283e20510a15d50),
(0x2689ad449315b5699ae5e2ed17,0x474822544a1407a913bbc93fa11f01),
(0x1344d6b57adf089255a673978bb4589a6b389bdcdf4d6248f,0x11041bee41b425520481c5954694917f3817b4636849e4219c09eb813e855800af22cf680b88092b164f086b0837e0f1e17eb0c49c6488130c07fd0bfc01c62530207830c6c4244a128f1),
(0x157a124e6f8e72f179bdabec96315f,0x155013da0043824ac66040f061),
(0x9289a246cabd6f844939be6adc56d5a673978b934e2bab38,0x4d400c640aa800fc0b9b0186855ea07099363c929231b428898115c53262c3612ea00c7cabd2112a23388c934244a0b9611438a8505fe011b5044284bf8a618124c193b0d7a01c0e31250),
(0x1be123a3c5da2c4d33c03cf237c8d2,0xd3014608ce0563421ac2),
(0x24a12711b2af5be1124e6f9eb6d5b8add6f8e72f17,0x73601814d868451c10439a4180f5e6c36118f93f582bd80c46270992f9c62d42f64174b948082254127708c48ae5863a413c9550a03bbcabd60eb6100f086cc6bd01198115d157541c0e312507c40cbf8a618124c1),
(0x1236af42496ad9ce51af37bbdf44e897319f,0x8d807a80ab14a7b400c402eb91f686570130c0),
(0x2af424939cb3da2beaf79bdacea2f447d,0x130c00ec312d998c8e7b433500),
(0x1236af42496ad9ce59ed15f579a35d5ee8b59bddefa274b3a8ce93cc5a6f19,0xaf703c004e0626dc210d031a4c1e875ef07a1946d088ae32250),
(0x12349ea68dabd6f84492f5b6adab4ce72f167aea35d5eeb38,0x9ed031a41d4c2f4827a38bbd86be00b1d10b18cf6c25f831b101fe13ea46368522507189448448ae2242117d0975023220ee8077f03ce449a632fe20480a2142570130c0),
(0x1ad449277b79d5e7d67647d,0xb4604059ae24e46a13500),
(0x92849c68d23656737c2249,0x282c11f507570008c4ebc412f3af902f9c40f220cc269c8ab34a3a43189291b88ac427b02eef2af881fd8863e541d162c0bc7809a62efe08af057b425fc530c07038d79c2baa0c3514d1811101a1815d308cc08ae8a498328f1abc844941f10320b0),
(0x2366f8449068f39c457451ad17,0x15ec0c7e2a3103df81cda43a9146d8be546626038829698cd0c63d845602),
(0xdf09ac5e8073878bcded1ac28d257a34d5ba8b1,0x8e58069809f60e6d15670518865c00c6c19101495023b04f0a1),
(0x11b2b39be11241a3ce70f17,0x137e070c0c72c4c9212e000d3045e80b3a04fb0736888689c866db811ed8d7d425180563131d9a38c5d8e033811ba1acd8a41a15f40623133ac5ef63330075b0a8e489764c2d1442830d448880ea808ea13c28565e2fd2150a0c40c1ff4320b01268a1fca39432d317b389580a83a038820ee0bac465344ca02),
(0x68dace6f844906af35b9ce1e2d9bf,0x56e823a82be0177f00dd0e41a0ee80),
(0x34691b2b39be11241a5cd1e738,0x16301dc8c72c40ba28d015a49192423442ee208bd013ec03422aa217368b9d468c42ba636360cd6c2440525401a28c76099d63330051c912ec9e142885048b8af9c46da04440754057dc241a0fca226983ba022bc15f609058093450fe541d01c4146a065a625602),
(0x6f84d679bf29c91d563a255,0x1322093b25a80c8f0a20e31f70),
(0x24a23656737c22483479ce5e2f9bf,0x99105a80b0b0dc406c7e057b03ebc2bf20d67162313bd06b9c2f70199e03e54627e51be05d103ac40b8e02bb150a1bda043d025c618ea0c7dc2492124c16501472865a625602),
(0x9288d86b547ad6737c22483489a3ce72f17,0x6fc114a41b435f81c4fc46fc225006b60016ca408264a297f14910240e2f35091283bbc542829a30afd03f48630e0ffa19260c7285ece256024a48d0740710424d1),
(0x1be11241ce51624757aee6fc522470,0x23c05a80b0b0dc4061e1089780d148d5e51f70),
(0xd1bbe11241abc49869139cbc591639bf,0x94602c30c4322b50176b148f0a20e31d826758ccc00b166d722afe0038c1df005c021331c5f80abc631312e30be4c23ee124908e50c8341dd00a5519640464418b02653277e0c6a065a62efe0),
(0xdf08920d2ef38458ab4e6f4539cdf356d2b6b38,0x4e608a700174050a5329114f9000ca20e2b09199688d1463b05330073a88dc0982672311)]
private def learned57 : Array (Nat × Nat) := #[
(0x24a12711a88d959c,0x53e005d173a89398974c732919ad82c24468a31d826758ccc010a84a1d131e107f4e46e114e041c8af84c50a4ed6200191d7899b269b33aff029cc46da04440afe8295445982f3529728c4ac641a12c807e51134c1e722ee808c8845782bf615f809188d07423942b722174914288710424d12b0157cc2b98124c19528c4941f1035910),
(0x2361ce15aead2,0x25d84bcc58cc320d1),
(0x68d2361bd6b3bbe01249ce337ef1767b2bd963a475,0x33b00949aea0d1aa6686104088b2cec00021d21209c544040a29cf00b58b0e0a39a0ef70640088a4a5ac11de07e681598a206129f0),
(0x2469a348d86f5aceef804926d139c2ce337ef17,0x1f1e119a164001088139e52bc297f1580415f8529a03e014ad404062b96146f1a1c897d62ff00881849d862ee129f0),
(0x12349ea68d2361ad6b3bbe01249b44e719bf,0x36d40fec42942a0e88b9c89a632d618820483086be32c0099382b044fde0efe07728d808224e200828008444048d651ae1),
(0x49c46c2381ce233b7bf8ad1cf8a70ad2,0x1f28021d12110b72c484e31ec295583198647c320d1),
(0x1234d1a47039c4676f7f15a58d9cf89648b1,0x7ca01088443a278413808c9440482694b1),
(0x49424e34691b37c024939c66f8de57bf358abda2b4475,0x67d04ba4539e53f35b0281970970444512520847c02c08131e01af94cb4a5ac09db100410a7c4acc418008998c66045744a66294d0080c51bc729f08938c4941f10324c1),
(0x24a1271a348d959ddf00924e70f17,0xcb80fd6047093b1c021c419b34001c41042da4427220201088189252bc2b0303f484622530d00d089f00853e2b9610c7895989fe013a3388183fe864ec329f08938c4cc4010418001e58580c233022ba289284a3c5f10324c1),
(0x49446cace91c8e7157a6ce9c595f0f7c,0xfb6043f325d999704314322208a881dbc968452341),
(0x1251344d1a46caceef804927386cebc588eaaf2,0x162807d2198900f8c9f7e039522520bb88448c421d10c78ce78ac10125101209841c09a6122708008444048d651ae11200ca7c224e3125096b009e863922ee51),
(0x9289a268d23656777c024939c3675e2c475,0x239805282f0304d48bbd863a60d0425c308768c21e0ad72266020488cb84b16276011c904fec4ad92a0e8d82402f22cb8142394b582392324c194f8449c644e115e07728ab045dfc10010888091aca35c31250),
(0x1236b3ab38abd235e77ed5b,0x87102ea00fbc110a13281),
(0x24a35a8925670d9d78b3d651b66b09dfcf0637eb3d,0x89f068c947585a42216313820cd7466a40ccd22e0803080520324c1),
(0x92849c46caceef804927386cebc588e97bf,0x1ccc25d4420723b280f9405280179158b132e06c1800811070818845552284620261a4c86c160b31218d936a805c841a1100413bf05c462ee5117392b045dfc10010888091aca35c312507c408c7c821e265c278f04578257007f62a0e8934c65fc524c1),
(0x4d12366f804937be,0x4e78062a018f0),
(0x1250938d1a46caceef80492738,0xb0685828079616070b0184930651e312508cc08ae8ac1c0f881),
(0x4d1ace8926f7e7394583d6737f15a5793df167137d,0x4d740cd40f4221b40b20008a249cf28f80363c80b6494918da144a882ca0671192204c301a8611061),
(0x24a268d6777c0249bdf9ce5eb39bf8ad1ac5ef8b38,0x25241b1e31b4297510ccc13c623a51094882044676476436099c6284e164f1e04361a4c0139e229f35a5958401a86134428da8441843b6412a2a0e84bf8a618124c1),
(0x159dcdfbcda6f8f5b,0x8aa015b8169601a72),
(0x49446c23a3d65eb4ad2,0x12600f1e17d189c2c58cc318a0),
(0x4d135ad6744926d123a3d6737e47678dbd695a648f,0xe68077e15058171c8d942b4f361c131d8656200062975044a8021622e504980bc785fac32e40),
(0xace89248e88b07ace6fc8ecf36358abdd9ec4b1,0x1df810ea45cb23309a61898ec26e33975049dc02702d8f0),
(0x1ad6b3bbe01249b44e739bf79b1ac5e3aaf7469b3d9168479,0x4081934c72065cb226f0b8ac930c456e13f109b8cd3c6516a1975044a824ee130c0),
(0x9a26b5aceef81eb2f1b78e924567337c7ad55f91a6478,0x74a03a82040884a45b8c233b235a98a7cce6651d21),
(0x48d35ad6777c02493689ce5eb39bf23b3cd8d62b3957ba34c8f2cf6,0x1253022b8a5242c2c361500951507425fc530c0),
(0x8b0cdfbcd91a67807af4670e6eafa,0x199805cb319d91df8411868752),
(0x24a26891b2b3bbe01249b44e72f59cdfc5688ec6b1,0x19340102273431c818c9048ae525304a481984ac321618026f0b8ac8adc2c3823f10b1d84dc669e32958845a865d4112a093b8585c0e1656140b09821b0d39e3612041d958440682212a27420876c8af0541d0b0704b901668206517ef83bcc5c0e312508830cbf8a618124c1),
(0x13448d959d1249b448e8f59cdf91d8d6048f,0x79b85850dd807125063314ce01b6a27f62),
(0x91a6b5aceef80e739bf23b3cda6b26b0579a34de3677e,0x64d01ac1020466a40390339a19950155c24da02ad915b85c564c7614f1921985cfc2a4d29728bf7c1de62e071),
(0x1251344d6b59ddf03c5e6b24b059cd5f9eb537c469bc6c8f024c,0xd042c2ec64521ac1226c935230ca093b0ab34a4982f9d0),
(0x35ad675e2f9bf78da2d116c8f3,0x13201a385c5426451)]
private def learned58 : Array (Nat × Nat) := #[
(0x9289a26b5aceef8049273978be6fcd60af37ad4df11a6f1b,0x3f4015b84ca8457239a908d602c2ee3411b0f015d4a4a613210b0e83e74159a52ea2b0e049d862b6220315f58cae02618124c15928cb9021bc2ff317fd0c6b85f3c2724194f8449c5fe052bd0),
(0xace8924e726b978be6fd5e6afb8cecd7d9f4479,0x658172ccf7644de15a613110cadc215024f194ba824ee130c0),
(0x35abc5f37e6b059cbc689a6478,0x15c826a4235011068478c9f3a117e1),
(0x24a12711b2b3bbe01249ce5e2f9bf,0xb10046182c42026d16f00bba422fc361f03859586c10764db517f8128dc8fec4b962b0d04cd465c810de17f98afac635c3198115d158381c0e312507c40cc3024ec2ffa1),
(0x49451535ad6777c0249bdf9ce5e2f57c6ce9ac5eb737d,0x15e0132623680423019a8e6ba0e62042408c7c8cb84cfa07eb01144948211f0002d9252463684f8e121108c44a61a134e10d08859410763244097f14c302498341d0),
(0x49424e23656777c024939cbc5cd62f5b,0x21200ea0465c267d03f5808a24a410747189b4500e400614be14ba822540c6628e9047282066029f07850588c072e516c19478d8381c0e312507c40ce8cc30003cb098102b842c4401db2a0e84bf8a618124c1),
(0x9ea6b5124defce72f595793d695ef37d,0x2368016804a480a505b1e31b10895105940ce2283b1),
(0x24a12711b2b3bbe01249ce5e2e6b1,0x21200ea0465c23bc8c77049302930008599a704d2820c33975044a823a4029f0b12820cc65c810de166b1273c4a98362400ed95074251e31ae1892858381f1032fe29860493064ec2f9e17fd08600079616220),
(0x1346b3a24935cabde6f8f5b,0x112a08e9025f056960c230),
(0x24a3469ad77c02493689ae48e8f178ceb675f3aaf357d92c26b2479,0x3074041a269c14d48a94c64a62b9d222b894180cb84f1e079b81cdc5c56446a242799f8852f8516a1975044a824982ff02),
(0x1250938d1a46caceef80492f17,0xa0c00c2232e14d485e3c07e21106824c0053e463817ce82b3485ca51d21b140589c164a32e4086f0a0ec9e864ff023920a8dc8fec4b962b130300c079601800b1103fe85f3c327619260c6b8653e112718cc08ae8ac1c0e07189283e206618160f0),
(0x56744937bf39cc56d9ec4d3579abde2759bf,0xcd4071817118b8d8a462335d077b0455010244f25227b095b81b6a27ef08830a4d0a66a313e1),
(0x9289a26b5aceef804937bf35cbc58d608db46babddb3af5b,0x810b06083840c422aa9142311750d0e221a1141d8d89c562c124c177e08b909582300108c40ccd4627c2efe0),
(0x4f53469ad492b59ddf00926f7e73978b2bcd1aeaf758ebd689af37d,0x3bd81c6c340c238c021180cd4735d0a05046d082d0029418d8805940380283b198600b909582300108c408c7410244934299a8c4f85dfc0ee51),
(0x92849c68d23656777c0249,0xbc802144eca21bc297504504a3c600241711858b0099809321409105ac6c56010f11e5858a81f522449149a11fd8a66a231f238591970a83a313e190683c7809a6305e177f03ba01dca315e0b1484ae025fc530c07038d83c2c1c124c19478d5e4224a0f881),
(0x1a344d5be01241abc49868f39c2c5922cf17469c5fa2b99bf,0xae184b802358121e076a8cb301cce4ef708e684d045fa42ffa17b38acbc62060e5d3),
(0xd1a26aaceef804906af1261a6cd2268f39c2c5922cf17,0x49b825b6414418ec13ddc074a2c30227f03810479602160b17000e488b24bf910d0122f4c976608118a88224051464e5d33e580768df14210e21018063c46224fa618e68461c22060ffa18e50cb4c66822f671),
(0xace89208ea8b17ad8a46782470,0x3c203b6089780338068a46af2),
(0x56777c02483579a455e473878b3d6ef7ef19,0x1eee11d801f194cb41ad04b490b180162c0102262118a8822404cb648a3207180438826e41dc12698388c646231ca11e581fbcddca32c019a088dd0e41a0ee80),
(0xd1a6b7abd3c59e306f2,0x23dc12c466f33),
(0x56744906915794efc8eaf166cebd6e37e470,0x38c1c5e21e131f18879c1eee312f006700d148d5e44d30),
(0x49559d357abca77e73878b3675eb6f1c,0x8a6814780cb828bf00a589dc0634427db092a0476089766f7709110454407c64eec098c84c905ece24d30),
(0x68daceef804906af35b9a455e473878b3d6de3b7bf,0xb19835a00948363207710d8c40fc4331909920bd9c43b823cb03f79bb94658033411),
(0x1abcd233bf39c11d5e2c8b1bdf35f62fef19,0x2848287221e119980c4bc23b011a200f383714421213120071832e4426e4fd217b388dd0e41a0ee80),
(0x1251a36b3bbe01241abcd6e6915791ce1e2cf5b,0x58cc1ad005d60b1903bd86c6c08fa180c80b0c15b62315013d8063c2c6a163408e509f886738131909920bd9c43b824d301e581fbcddca32c019a088dd0e41a0ee80),
(0xd1a73858b36762f828c,0xed030c007d02f771),
(0x1241abe77e475458b674522470,0x3ce0df600f083ddc625e03452),
(0x9288d559ddf00920d5e24c35b9acd5e4738,0x2fe41a56689335f188a50424e514d09ab14b6c8a3c11d8232e0bddc244403e326b4158e40fb6058b025d9b1f44998115106588204882d6363700eb90f2c042c0123156089fbcdc4624d3077f03b946c5e0f75194d10770654a298410ac9135085d24b7229188c7286580334113f10cc6426482f671),
(0x346c4e26f88b556db46b37ed9d,0x6e600d40531a00142),
(0x5675e7c73947955f88ea470015b46b37f37f,0x30e010da433b10f0984a4c0cc00d23),
(0xd1b59d347bce1e7c73947955f88eb37c45a91c051c02b56db46a37f9bf,0x36005d801e105db00e948adc363c04e00d8ec222032311),
(0x346d6777c02483579a3ce728f2abf11d66f915c468a2c55ec470,0x86d0b1c88a7c879601800b1e80204590e2ba8389f8bddc6678312f01a2901b0a68227e217b38ad2ca394312b1)]
private def learned59 : Array (Nat × Nat) := #[
(0x246bce0a7337c67d22c737ed9d,0x7bb84760131a52db009d904585c44512b1),
(0x159ddf00930d2668f79c11d4a72afa37966fd5b6255,0x92c01e499aa4d8de43a524a01128445f84db634b38a704a2fc0b0332b708d408ebe5107196d8c784622032311),
(0x12344d559ddf01abc4986933479ce5e2e475458abd8de59bf,0xd201d2884a441022659219d9321c4a5c2c3825d41c4fc515c0c6001620ccf0625e09c018ec03ebc2c8012cc0b1f8473426822a5511439aa4852600fa3193b08cb456964aee20c78be985ece31ca1),
(0x2469a344d559ddf00920d5e24c3499a6cd1e73978ba3c88ea8b1,0x1eee11d804c694b6c027643a510408b21c627e323e077483810453e43cb010b006002c8211671b1f010b4a25631cd09a08a954450e693005a592bb8831e2fa617b38c7285f4632761),
(0x2363ce096273923ab3e916028d8ce66fc51cd9d,0x63f02bd800cc008c23d00845840280e222),
(0x46cace92c4e7357e23ab3e916028d8ce66fc51d37f,0x8c03d00abd8867607bb163f104a4c0cc00d23),
(0x23656777c068f79c12c4e7357e23ac5719f48b078e8a3633828e,0x2bd81f2a2c7e264380360010202ec01d2995b86c8809c01b2184440646221801),
(0x91a68d13511b2b3bbe01241a4cd3668f39cbc5d1e4475,0x967025082c0cc74a656e13af94b6c63c22faf2b2280600453e6d6c00951076cac840930054908a1cd6964aee252a8a524683a038821268c440646231ca18e684d045f46327610c78be985ece25602),
(0x48d34689a88d959ddf00920d2669b3489a3ce72f17,0x44fc14f0205b29020c9102c8c031128c3809345ece25602),
(0x24a12711a88d9be0,0x2a442c72058b007184cc0508a31d8077b009ec265a04f611e582bb8d4aa2f35297289fbcdc4632c807e51134c1dca319108af0591c2c7407e219600c8c4683a0f6719a08c72856e442e9226a1056487104ca0243f909344ac0562d09260ca94530835ff0),
(0x6f84e7157c3589a3c0557be,0x51c831b096d214620),
(0x2b3bbe11249d01e8024c57c4df56bb7bf,0x3a24154631c72100113ec1cda2b841),
(0xdf09ce0de557c3589abd1637be,0x1254099805924687211390),
(0xd1a46caceef84e706f2abe1ac5e819be58d9abdef48b1,0x9661600073a845440e026b4227368d92c048271ec2),
(0xd1a46caceef84e70b3879c09248e0f1739e0954e80f408ad1ac84986af,0x1e089f8ae38ec0011c728a8813ec17082b422a6a198f8ca5e54f645a58acd0585449cf2b26044541f28442218cd047b0a5ae110309d199f00972c2ff0093b09af09ef42a662),
(0x39c6f86b3e24c79e3569a2c6b158cd5f08d8af68ad1cf0d5d7be,0x16d214659),
(0x1a348d959ddf09ce1670f3812491c1e2e73c12a9d01e78b3c7a02c5d63224c,0x11c705c7013ec1708364e021109e10403c331e029794cb49b3e229f173a8a79c8be023ef28f800f4098cc564d09d199598a20607c025cb0bfc024ec2311235e13de854cc529a0),
(0x8d959ddf09ce04926b139e1d022b46b22584df6b7c6af,0xf044fc571c760008e39454409f60b8415a1110c08c7c726912110c66823d852d70),
(0x6f844926b13a03d022b46b22584df62bb7bf,0x42208cd02e3885a631c72387093ec1cda2b841),
(0x49468d2361ad6b3bbe139c0925e2e475,0x4c9818f896d201910b2880c7c9850401e14f39290423e00c662b28014bc9696266824691252ca4a2364f094d036e044062fd2118891518908e405728ef0276c639226f627fd0ce8cd1bc7103094f8449c649827c025cb0bfc0001052761),
(0x2b3a73878ba2c8a2c6af,0x466825340422010188c449ece32d70),
(0x4f5aceef85e2e5162794df5efb7bf,0x108806224404198684d6803422e6d0),
(0x4944f5aceef84e70f17abe1ac48e8af8,0xc7c1e3c099327910ada428c41654026c94bf8a49832bc262493fe85e1426142),
(0x2b3bbe139c3c5d1646b128b4df55f37bf,0x8cd04a680844020311698963c89f605782),
(0x24a1271a348d959ddf09ce0492f17,0x15e7022d924c8809846c415b4859582caa11f006331594c23a84f0a14e791850a57852fe2b2901f00972c28de37f804e8ce2060f9e193b0c930651e2008294f8449c624a0f881),
(0x6f84e70249379ab4e6fa73c3a04502af4b591362bc8d628b157e0932f7c6af,0x4da0366043e8484b341f884989dec243410bb09e7096d220f02442888686bb743743),
(0x6f848e115b3799cf0e811408cfabcaf7cf7d56bb5689af57c,0x6cc026f0c36a6a5a33ce1b50067540b690),
(0x49c68d23656777c2738124bc595a673c3a02d656baaf2,0x6cc026d0d09661f4277b083c0907e212623ce117308868217617b3059641264200731e8159600860364a091a0c9440b34624130838134c172c2e231235915189d32531904f2946b85e002d8826e508900653e112718c0085e459702847289283e205dca31770),
(0xdf089266fa7408a01acdf3af5d3582bedeb57bf,0x29409a9033788c5231c720dd02e1049f60aa21),
(0x123449c68d23656777c2738124bc595a6475,0x1dec0f0311ab901ec436a0b690b2d824c844e843ef258b13350c7a04a3723fb14ce0283a365a02d50b16051ee290610bc8ab0446264653262b1c61819703319074c909e85b10484724f29477823923227077e0bbf80480329f08938b7285c462ee51235946b8624a0f881),
(0x48d12711b2b3bbe139c456d9ecad323a2bcd1af7bf,0x18a41c6e33521a5838a50009861791173924c8562c4cb815608d82c0bda34bb00d0893ec2360000828880b88c48d651ae189283e204fec541d1),
(0x24a1271a348d9be139c0925e2c474abd2c6677c250,0xcc008848a8141a6000f020261a4c85dec35e7362498a5082c62ee518ea118508e164f1e08af00b9c95822efe03ad9376c9df831c80235946b8624a0f881)]
private def learned60 : Array (Nat × Nat) := #[
(0x24a1271a348d959ddf09ce0492b17,0x4940366081e055e732ea189d048ae4ad837ec89f84e64829a909a90cb706cbc075b22f6932e024ea316b1947880209dfc0ddb277e0c72008d651ae189283e2063a84614218f93c7822bc141d17e98134c65fc565c0aea83b946cae124c1),
(0x24967b134e274474459235d5ee6b31283561eb6d5b,0x3d3c1bfc60da325a8c6bc646a1350065589e208bce524b078c0cc644fb428852),
(0x1a377c2ad39bda34d5ef17b7adcef9ab579f,0x20801b302cc024941c42464260d300),
(0x3469ad6b3bbe1124b3d89a6ad389d11d116537b469a35d5ee6b312845edab0f5b,0x1b300820306d192d4635e2cc029a8032ac4f105109192583c60663220f01b30859800bda4b160),
(0x3469ad6b3bbe139c09262b6cf6269ab4c8e88b2579a3651a68d757bac58d6624c,0xa8c06ff11278246a0d5739258484c29763319156090b9cde002294113a125b82cc4009037878bbd85892672614d489fb06220293428e403ea462422e231235946b84c284fd30),
(0x4f5124b3d89a713a23a22c91aeaf7359bd6dab0d5b,0x1324096e0cc646cc068852),
(0x49424e34691b37c2738124bc588e8f5b59eb561ab557a,0x12500d9823f0999e4e6a432dc1b2f036e06cc280f029478d7541dca32b8030a11c2c9e3c115e03fb1507449a632fe2926097b4a24a0f881),
(0x24a1271a348d959ddf09ce0492f5b,0xb3104b701b1c33240a5d8cc646cca166402ea1915c9fb22b16094788020a2202fa918908b88c48d651ae130a12000ecc601791b2f81fd8a83a231f238591e989e3c115e02698cbf8a570165c09260d75420bc2efe07728d95c224a0f881),
(0x13d4d6bbe139c456c8e8af77ad567eafaf59,0x4c9015b012dc12f690a5019a802e72),
(0x1250938d1a46caceef84e70249,0x15180dfe224f048d41aae724b0909852ec66322ac12b3382da4409869321780089d082d6296e0b33005e46cbe165d03fb15074463e47a622698bc78257012fe2b2e024d0abaa105e177f03b9462bc165709260ca3c622031c80235946b8624a0f881),
(0x920d1f15a238e6f91662937bd04e0a70d9c,0x126e05178570403ee0f8a1),
(0x68daceef84e709381241abc4986b1347ac5922cf17,0x698239647d2123d837d8ac70166909700238c4b3a01a1127d830dc651800b6225d9c5e822a2010e27368916c6c960f9523e583e2858380203035e12cbc46224f7a196483e9862060ffa10ee0cb4c66822f671),
(0x159ddf09ce0d5e6b1347a2c5a30d59,0x518818d82aa2292a0228c66601151151c912eca35032d31),
(0x159ddf089208eb1409be9bcdeb77bf,0x35780338569228e317710167403422aa21),
(0x2b3bbe139c0920d2313c78b22c5ab579f379bd6e2faf19,0xd9804941b8c055b0763013579238c81c60a9103ce0211443b82ee51),
(0x22c5eb357d9dfa2dc4a028d,0x42c846884d0831d82),
(0x13523d77c357a379d5f677e6f614b812052202b,0x2d982ebc52784705191f801dc5a4008ae0),
(0x4d48f5aceef84e7024835b9a5cd2314089e3c5916337d68c3560de6f5b,0x2cdc114d08978b2106cde0d78096292a0c11ee06af167d89ef082ec49bb113d0a38c5a602ef61b3682da44434366c00ee0bb9443ae4ac1177f0221441e053190),
(0x1be1124450116337d3798a448e77bf,0x3c2112f05dc88d148eac2b4917710167409f60aa21),
(0x24a12711a88d8738,0x9230468800f8085904dd8ada46ce2029418a68321059f6227a14718ab60596202742b3802bf40fb6166b00eb90dd0d582320d07118934c1dfc0ee807728d9a82632132418d40bdd4683a129a27b38cb4c43b82b7221749142882b243882650121fc849a25602b340176488d652a514c20c6e4235c312507c40d6442bfe16480),
(0x1be123a3d6de795be3c035689ae8d6,0xd3033c887044f984e021),
(0x91a24e23656777c273978b8925eb77bf,0x1a60aa6133c8807853ce556423cd059cc08442404160e924c8400c22342895049dc07a055d0099b8474823941154118892d2c1846313b07188808c651e2e07189283e2066180b81247f8869ca27c2f8d0),
(0x24e35a9ce48e86b17addefa2b537d23c1abd9f448f,0x8da0350c13e204b213d589f5456ae4191389c0b6cc93c8311309348908864a22427102d83fc8227e43b025208bc785fac32440),
(0x49424e35ad6777c27391249ac5ab2f5bbdf456a6fa6af,0x11b402578115c554a25d4091a8ac58535e07a2115a817b44322067914f39264c5f2a431f2385959d426000f67189c84bf8a618124c171c8a65c625446711),
(0x9a26b5124bd6e2b4f3823c234167247d,0x59a80ec057122c6f25ab920acc0d66cac391a84d4001984eef2),
(0x4d135aef84d7224923a1ac5eb715a9be91e15a648f,0x7600b8333d591120649c2b572865099e4da7029f437e60d9dc13c825ed20661444c0964613c14d78bbbca46631f015208bc785fac32a60),
(0xace9ce44928b0358bd6ef7d15a79c234d5f24b1,0x25181654dc7a723509a802a940322082b12289279c963c6e171),
(0x48d35aef85ab337d39ea35c49b3bf,0x8ae05d408da0a6bc056a05ed1),
(0x1344d6a739abd0925eb735b79c093677d59f,0x1a86006b29ed148d41fb22fcc27f4099e41056276e1),
(0x92849c68d23656777c2739abd0924d62d597addefa2b537d,0xabf0513847c053ce167b0b3d025242cf20993118f91c2cacf00c662b3b044a8932e267119530381c65fc530c09260d0740f2021a7289f0be34224a0f881),
(0x49424e34691b2b3bbe139cd5e84926b16acbd6ef7d15a,0x7cc011a11e6852f85564389500f4093ce11d208e50589c8c40675e0b3e049305c0e312507c40869ca27c2f8d0),
(0x1250938d1a46caceef84e72f171249ac5ab2f5b,0xe1707098a52443f04fd9061a1115c415a65d40889818c8d80a6eef14c98a8504f9811d212219c8d426a0112a27b00bf30a2d40fe81930057a02bda95d50188859f40d88367405ba9381c624a0f8817cf0ce8ce33022ba297f14c302498341d0)]
private def learned61 : Array (Nat × Nat) := #[
(0x4d135aef855a64764681e01a3b35c,0x64b01160916e6cc6352c8a14c0d4252e40),
(0x4944d135aef85eb224923a1b455e4f5a569adf1ab48d6,0x17c8282cc4b46e98231c9d9fc16342c4621ad13d906254127707cb8842c45ca0930178f0bf584b5a431f1095143786260296e20ed94bf8a49831ae1),
(0x1e3715a569e6fa6f86af,0xe7502f808a7ce27e31ca1),
(0x49424e35aef848e86b156991db37d39d39b9e00ef873c,0x3c780e16367f3046138588f5e430c24830b9d40a386833339e0322483b6541d097f1493065c80f881),
(0x24a2689ad77c247456991d8f0077c9ad46fa33c8d2,0x3a602cfe0a0b078f0a3505634270b1),
(0x12355a735959d4d691a6d1b,0x2ab815660a0b0),
(0x1250938d6b59ddf0bd64492474358ab4d5ee4769acce75e784b1,0x18c204e2231c99ebc906629061534139d45dc616840b4183b3cc1a6568206231001886c640c337b20c4a824ee013816c784660457441db20951507425fc524c135e102c8e5c80f881),
(0x49424e35aef85eb224923a1ac5eb4ad3cdf235e77e48f,0x168200698c4a824ee02e504980a0585e3c2a73112c0ccd465c810de18980c6b85f10296e20ed9507425fc524c1),
(0x92849c6b5aceef84e72249358ab4d5ee476cdf4e7677e479,0x54004760b16089bc410b3b411830cc1a626bf2895049dc1f10330c0),
(0x24a1271ad6b3bbe139cbd644926b17ad2b4ef7f3bf,0x73a81ad4c53e673328e90da1c0e16568601a08ba1054e62258199a8cb9021bc313018d70a5b883b646bc20591d894251e3680011a147b8139e32fe29260808c5c0e341d08cc08ae8a6180f881),
(0x4944d135ad6777c247456991d91af19e8df1e00ef88d2,0x3020586d06670b1),
(0x9a359d23a4ef9eb8736,0x75b04760b16089bc410b3),
(0x9289a26b5aceef84492474358ab4d5ee476cdf4d6673a8d79df467a37c479,0x18c204e2231c99ebc906629061534139d45dc61684000315a282d12036320619c4a824ee01db2a0e84bf8a49832e40),
(0x24a1271ad6b3bbe139cbd644926b17ad2b4e6b37bf,0x1c2c0d6a4f1e073a824c0053e67332172947486d16075a17679da202d0011ef011a144ec0046362509478b81c633022ba21a08ba1063dc0a73112c0ccd465c810de18980c6b85f10296e20ed950740d7840b234e78cbf8a618124c1),
(0x49424e35ad6777c27397ac8924d62d597ad2b4e6b33bf,0xf1e018f8a4c02cf4494901729265c6d0a1687058304c3414e62258199a8cb9021bc313018d70be2052dc41db2a0e81af0816469cf197f14c302498368c0),
(0x1251344d6b59ddf09ae5eb224923a1b44d62f5a569cd6677c479,0x5a2c2d00023427679b11892f8516a17b20c4a824ee012a28f7029cc44b03335197204378626031ae14b71076ca83a06bc20591a73c65fc524c1),
(0x1ad4e729599be893492f7c1,0x8da00df413e204b21),
(0x92849c68d23656777c273978b8924d62d59,0x1ac06fa323507ec8bf309fd02db6176784164ed1e0ff2113689ad4ce164b31178f0252407ca293003af0b63c4e6642e528e90da382d1a06ea0b4603f50a5c810de18980a73c6c26096e2b3f046b85c0e312507c40c9d867467198115d1076c86822e841a0e84bf8a618124c1),
(0x49424e34691b2b3bbe139cbc5c4926b1,0x592844f86d18367418e104b6016d252f3088e05a402498312507c40c9d85f3c33a33),
(0x4d135a9ae4492b398ad3de9eb737d5becef88f08d0,0x3b005c199eac8890324e15ab943284cf269f4369c0bf3053c83677025918330a54c0eef2),
(0x4944d13469ad6b3bbe139c89255eeb398ad3cd9ef4f5b,0x797833004cf2082004f39289cce164f1e0b49044a88f2025ed255f899c4434e4c23058b0589c5c0e330c0),
(0x4944d12366f84d604763c03ef9ab88d6,0x116e0c96152c8bb00dc04431f1),
(0x24a26891b2b3bbe123a1ac08ec7803be2df91ae48f,0x1683057d1ba74800c4f3717998a0585fac2ec0389282e5898cc53380),
(0x2469346b3bbe123a12c15a6b399acbd6967477c9c01cf11a6d1b,0x14a01a7493522c5819298842cca80445710030a3b0556616842),
(0xd6bbe178b91d15f71363c01cf1f3a4f3,0x331806ba2a5308a70b22497d06c1d1),
(0x12509388d959ddf09ce5e2e2493583d6a77e479,0xf0150089866a5319298195093521352110685a5c0db84e7511368da580e1656950b4a024184a38673c00e09bb2082a040d3157511afca5d4112a093b849305c0e330c0210128dc8e48329f08938b1989fe04fd423469879014e62258199a8cb9021bc2f4327fd0c6b8547a53c805cb124c847de45ed189283e2047a053380),
(0x92849c46caceef84e72f171249ac1eb53bf,0x529815004ca841df39a908834003c46dc27f90b9d45c2c2ab331c819c2c9e3c0906149802a48559a4f9d017295a6003c8068d32f68c93064ec330c051b93fc09fa84a73112c0ccd465c810de17a193fe8635c312507c40a8f4a7900b962),
(0x4944d123656777c247435811d9eb47803be2dfa37c48f,0x305a0cc2162afa34980bcdc5fac2ec0389282e5898cc53380),
(0x48d1271a36b3a474569c56a6b33be3be2ce91a6d1b,0x34820d0dd1c487c30030aacc2d0845f00),
(0x9a268d35aef85e2e47457d92c08ed3be3c01df22b8f1d24733e9e3424c,0x62901e8450f8620939b3018e4dd30401e03508a96481582c1d11068a6a465c80f001),
(0x4d1aceef848e93be7a045709a6736,0xf014bc9d1c768a1),
(0x49424e34691b2b3bbe135cbc5c4924743583d6a77c479,0x2b014b2220d135094d481d30665403f408018ad3a12530b4e011a89cea226d177185a6c0e16569a08a701d68509e732410a810d8c92f8516a17b20cba82254127709260c66045744a3723920ca7c224e2c66299c03fc09fa84a73112c0ccd465c810de17a193fe8635c312507c40a8f4a7900b962)]
private def learned62 : Array (Nat × Nat) := #[
(0x48d1271a34d6b59d39c91d15a79be8ad4d6673b3be79c234de3677c,0xe750b4d80a7cc6c646712),
(0x49424edf0ab4e6b247845a1238efad17,0x3ab802b431d10927143285136206925138bfc820d4670b2),
(0x24a1271a34d6b59ddf09ce48e957c579ab4d6739be8ad4d6673b3be23c35691a2f1b,0xcc00797936901d9e1059325918a7c5cea23251b5005a7c23a42f881566949304e164f1e0),
(0x24a1271a348d959ddf09ce5e2e249,0x61b00bf9294c450e67e1332a11d28dfe433521136888341dd216a104830ba4c52600a9210b58ab349f3a02e528e90da782d32169300328cc0814e6225817ea14cd465c810de177793d0c947a53c807f813198946e47f625cb14ce02d2213a3398604930635c2e07189283e2064ec2ffa1),
(0x8d959ddf09ce5e2e6af1261a3c8eaf5b,0x1eac261623b024f20bebc55ec2c7e202d8ccf01f2a313f24f382d5c8cf268e326571b490132e33000a7b02d2c5c72231127b389af09ef432d3152a8acac5e6a51ca1),
(0x159ddf08920d26cf69ac91d4a737bf146a46cdee8b1,0x2a00316091d8219635818cb444ebe4b0918838c78463b043451),
(0x11b2b3bbe1349bce26b24b123aa3451a428d48da2c2b7f380,0x2bd818fc4faf006c0478416060c990476034cc4a802ed62),
(0x46caceef84e72248349b3da6b39be23abd6a77ead2,0xaf607d7831f8a20e0e200b5283160818669cf1b52019cc1b68029f37748ccf02314123e18e5095809292341d01c41093454aa293001488ac18932e48e31),
(0x1ce5e2e6af347e6f88ea73c78d22c4523381,0xb1003ee116716fb187845eee312f08ec0441c1c400a551),
(0x11b2b3bbe139cbc5c490693347a3c88eb3bf,0x2c400fb8459c5bec61e117bb8c4bc23b011e103af883600686128c010c895005dac56a704368076c003c5681589f8da98050e70fa04cb9238c5f46341d01c412640a3943276118893d9c4d784f7a19698da8c049a25602),
(0x159ddf08920d26f3867b4d6737c47529cbd695a48b1,0x2d48067306da00a7ccebc532d18ec14cf01dd2323e1),
(0x8d87397ac89308ea8d14690a355ef37d,0x57b031f8a97c0d240),
(0x11b2b3bbe139cbd64490693cdf11d5eb4ad2,0x15ec0faf063f1441c1c4016a5062c1030cdb680839114f99d78ad5409cf1b5483ba46678118a091f0a640a39429491a0e80e20849a22cc152a8a4c01f4625602),
(0x739357d5f22b59be23acef95a6f1b,0x20b20cae37679da045ece313f1),
(0x26a37a9ce5e2e47578d22c452337d,0x1944033a1167134d08784515c112f08ec04cb41a480a551),
(0x68d13511b0deb59ddf09ce5e2e2483499a3d1e4475,0x2c400fb8459c556261e117bb8c4bc23b011e103af883600686128c02b1893a48eb60c87100f10a1ced5a042d24368076c2d5800d22292930d0a27e36ab02f788ce0ed5016a301268d0740710499028e50c9d8658031cd09a08be9846224f67135e13de865a625602),
(0x24a12711a88d8f17,0x44fc14f0205b29020c9102d5c031128c383d9c56e442e920ac909344ac056a209528a610624e312507c40d7fc2c9016720),
(0x2469ce59ed15f124a35d5eef5b59ecefaaf4b386ad4f01674f3c,0x6348175027b400f0012d89f54930c2d9825dd999e4e64822421),
(0x2469a34e72cf68afce744928d757bbd6d67b3beabd2ce1ab4f3c,0x16b0014818ff08ba800f003ea936608cf262421),
(0x48d2689a377c273978b4e744928d757bbd6debab3d9df0932af4b38,0xfd80f0f05b8957bc47f845d4004808c9c0c6473da19a803f30ad6215f171210ca3c5dfc0f39190683ba02570130c0),
(0x3469ad5e74249579a34e6fa6bd78d92d4ef6b39,0xa6806d21aaccdab255f215c49c8d426a000cc269c02afc5dde52a60),
(0x91a4d134691b2b3bbe139cbc584928d346bbd6de3624c,0x1b1c1662288e005e469762fff08b585ac8448436b302348858c535230ca082f0c62066040fa912248a4d0a66a313e177f03b94641a0ee8095c03f4c11fe201712f692c58225446711b1389fd8a83a24d3197f14c301c0e31250),
(0x12349ea68ddf09ce5e2c24946babddeb6f5d45a55eab3cb38,0x3ea8366081e055f172ea18908641a0ee80),
(0x2469344d1a6b524aef84e72f16124a35d5eef5b7aecdf677cf1b12692e116957a,0x562012f26cc048d448906def00e30858c66a400cc23a503bbcad6a167b09478b81c52685335189f0bbf81dca341d12698cbf8a61812a60),
(0x9ea68d2361ad6b3bbe167b134d5a713a12491d11648d346babddeb757b,0x2cc412dc06c70c47002f233240a5d8a1885ffe116b098c8c620666a313e1),
(0x48d2689a348d959ddf09ce5e2c249469a35deb624c,0x1b30007934101abd0d0164d5926561c8d426a005d7269c02afc5e0036b20b5a0c32811fe2f3f1b138b81c402e25ed258b05adc0fec541d12698cbf8a570130c07d48912452685335189f0bb94641a0ee8082f0bbf8224a128f1),
(0x6b5124c4e16737c08cfbc649e79e1,0x13500656003d015e829bc0),
(0x48d2689a348d8495aceef84e72f16124a34d1aef5b,0x57c82794c12f003c8a36045620d980b5c8058c5dec13520066113d85e00274a02591bbbcad6c96b5011f1115cacf6124e17ec8dae02d6e05ed279f8ca9818460b160b138a3fc651e2e0718928417866040fa912248a4d0a66a313e177f03b94641a0ee8095c03c7822bc07f62a0e8934c65fc530c0),
(0xd1bbe139cc56c8e8af346bd67c9af3bf49e2cf2af937d,0x1dec140c21ab90ad416d201b504d7825cc132e2e312),
(0x13d4d1a6b524ad6777c27398adb3d89a6ad39ae89255e68d757bbd689af3bf,0x14a04cdc0d3a4c58106989500a4ee128918f1848c41c4616bb066a1ab04663212ae02f688060661802742),
(0x24a1271a348d959ddf09ce5e2c249,0x4f6077b0b01499c0449e169f82a30dc7a6dfe26c4885e463c64098189513300a46a135006ab9c5a82212324b090984c9015b016bc04990bc005024427420b58a5b82d7407f62a0e88c7c8e1647a622698bc78257012fe298604930651e3579089283e20624c115e082f0b76c9df82fa912248a4d0a66a313e177f03b94641a0ee80),
(0x3c5a33a69102400acde6f1b,0xf08038c07820cf51)]
private def learned63 : Array (Nat × Nat) := #[
(0x12509388d446c,0x3c200e305488211453780f001b5f0366086e0658b09980c4bc15b071d80471926cca65a0cae36920265c5dec112b1711893d849a6132419188a9545e6a541d07b38c728659002e921c411580ad7a0fa912248a4d0a66a313e1906837285dfc0ee807728c6442d5e16720b24057fc249832a51),
(0x8d46b4368bcf88e4f17df03de9ef8b38,0x4e880cc497f20a2007d8800e4c8de69e404c713ae05128733308dd02078a54a2ffa1),
(0x11a84926b835a1b45e7d7bf78bd6737c0475,0x2a0409e417d88c0e09c2a4ba201439bd745428626826890c9902d80021d291594b58254a3034091383ff4622c2205177b81d0c653e11a91),
(0x4d123511b44926d139c3c5eb39be0,0xbf90554880e4ea1a298e219894ccc1f62126414f20185099aa76c1077b81d0c64943358297a8418c6580311408bb0c89c1ffa31161),
(0x2490469ad0d804b0bdfd6737c337d,0x8ea02b74a08c03070),
(0x26891a88da2493689ce1e2f59c,0x225c13c2508b1268c9744103c150a1a1405e1416c301388db08243a323a09288af586068124a140f14d60a54a30631),
(0x13448d446d1249b44e70f17,0x1f6210382498040d810a0229f31439ad2c9e140311281885b100acc4aaf2439147341ef43103093b0c87464bc12970997040d02494281e29ac14a945f3e323a08ff0ca44233c315705eb0ca7c235232f508318cb00622811761),
(0x8da24989f3c5ab399bf,0x820049902a228ef608b3048746494323a08bb0bec422bc13582),
(0x2368926f7f13e49c3c591af59c,0x1e1402b11823091102d8c121d19ac148e824a22bd61),
(0x9a246a2368924da2738,0x1032081885b1c06624fb108af05b140bb251b9090e8c92866b0523a094884978252e132e08cf0c55c17ac32f508318cb00622811761),
(0x3468924d706b43601af8da2b399bd456a2b959c,0x103d04f20bec460704e1524d192e88165630340),
(0x1a344926b835a1b00d7c6d159ccdea6f8f17,0x7d8840e09260103605a595b24053e6566255790a1cd42871cd07bd0ca701f3e3114094f846a44bc85314177b007c4646230340),
(0x12711a88da249,0x82081d0c888816c607d8840c8a2bc16ca05d393c044b2256c809600c18c622811981948845d864741358292508ae89f1032a51),
(0x13511b4d1ef17ace6f80a7013879f3d02b3c24c469b67162cd5a,0x17e02ae8877051cb24960d70805e4628600310116480724556338d8afe44a3a0d9823628a4b427380f9e17f98cb801dee0743108713fe8431e2f4d0966049b8109a27ec1),
(0x46a13511b4d2e68f78bd670e7115b59c6f80a7013839d23467c224c,0x8e582b381574151626758cc884cbe56cc067213188e598040f000a09b282a2a094917a683fc025c00f6c23c19b0e08e8029ba277b845540e8627fd3),
(0x9388d426a236bc5eb387382499ad77c08d1,0x6ca0207992b8cff0512829288db3424ba21b31319926e8aa260c38277b845540ffa650a25b912cbc6206074011228bfc00010521e08d6000304e8621dc17830a8504dec512716520bdd442b256cb0),
(0x46d34bbc5d671be029c04e11a46b079f4f8495c6b9,0x53a805189b7800d6001c99c84808451f0002d9252466ac512812ee8154c5c500ff00),
(0x49c46a13511b5e2f59c39c124cd6bbe0,0x16c225029fd16a4801086a12403926de0aad4584a76cf092e8bde42656063324f20d44c1870524f0a8f154602a3210f71b67000306358121e03a18ca944a144b7220ee09d00448a200827830a8504dec512716520bdd442b256cb0),
(0x1351ab8d1f57c39c456f7c315d4689ac56f4d17,0x8ae0b248cad49cda4b11046d8a7f44ffa6f6c2),
(0x8da73859c6f851a2f408df1ac5a2c8d2,0x39b4204e346217d792c68437e120d0),
(0x11a88da69778bd670e70b389beef852b6d5d7a01ac51a77bf,0xace0a850545896fe0c623970045e80b3a04fb07368bd3424a209711),
(0x46a13511b4d26697347bc5eb3873823aace26fbbe14adc5751acd5d468c6f8d626b9,0x37d40e0a09e003a78037c8b2608e3117e90ce0656a0b3624570330c843436491a3105b4c1cba76d20b6884570627a2f4d06520bdd45ed84fe119770bf485fc04ffa1),
(0x23509a88da69334b9a3de2f59c39c11d567137ddf0a56e2ba8d66aea34637c6b1,0x24f80e0a2bdb16fa8278001be48e3110d08ce05cba6b362b69047c0162252b504570330cac9234620736945e844a64c2511ab15b5024bc513d17a683db09fc232ee116083f485fc04ffa1),
(0x25aabc95f2f7b,0x4a483f6422002f192),
(0x24e23509a88daf17ace1ce096ab389beef8737c8d1,0x372422505380027d825240b88202d17349c68846702faf2483086b0837e01b3162f8a6e896fe16d6058d09548481e6a191b6a831189ed84fe023fe9942896e441dc16520acbc62060ff0029000db41b002f7510ac95b2c15162c5819a2149d85c04350d0442811101f3c2c351),
(0x11b4e7137ddf0a2c051e6b1,0x18c404d912ce839b468c42f742),
(0x2689a5c96aaf29beef852b6af967cab488df7bf,0x1706112822308816c23ea04e0299584e000b3a04fb0),
(0x34bbc5d22c6b59bda56debe26d67c9b4af7c4af,0x46107cc0c8b85cd80181120f90bb84b886fc82782848802616332b1),
(0x137b4683d7d5f77be126acf2bc24b9,0x39b01ff223b011f71c48c649c51280),
(0x4944d11241a5de2e73848b3d6cd6a4b59bdef852b68d057c89b55f6d17,0xe6c07960bfe447e224611b6d80608483e4c74127011710e9ec914910368cc0c1fb2405b0b6d05b64075231f0298981bd8a24e2f0a18ea13764a688527614f20db581fe000082),
(0x2369a5c96aaf29beef852b6af9136abedf3b7bf,0x16825246344312812ee8154c584a11f509c00167409f601a11),
(0x92849c46a78bd670e706b5,0x20240db6094919af0a4a0dfb20b95065e1c5240b8816dd00568821c0e4241ac2b6e027906dac05521714028646db00f22090f843dc6dae052001b684750ada00f0a150a0bfc00dec400821228c49c5f102984128513e7856c62ca417ba88564992221d7293b08ba4ad9616bf0)]
private def learned64 : Array (Nat × Nat) := #[
(0x11a88da69778bd6722b66b4468234b7c0b38,0x24ba050426a48be385624312828c7033f800b611f020210bde4265600392916827905b78257e2927816804a40351e2a8c846b0243c0a93356e93e785e9a07431),
(0x23511b4d2e69178bd670e7115b35a23411a5be0,0xd500f02325309160016c13fa350920210aa80a50814e314fe13f7c22780dbc14a711bd82aae1346099f82ad44afc49e4150a004c4e49e05b60932049942dbe07431),
(0xd2f57aace1ad37c2b38,0x36d02900c75095266add2),
(0x697348bc5eb387388adef84d7137a,0x13b504a710db4942801313),
(0x134567337b7afb3edef55e1,0x98e809880f000e6c00fc0ca48219432172),
(0x9a269778ba45967337b4ada565ebe6d0,0x11cf052180988015a2087020f8db8c23c8246113020c990a19432172),
(0x268bc5d1a0b399bdc57defaf7a,0x473c148604c100568a790619432172),
(0x78c91d51a5be159edef849a2503698a4def73bf,0x37dc1548127007171bb1c639e05e107e90ac8451c6330d0),
(0x49424e2353c5eb38738,0x290c03464920138e9cc74225a11fe019c05b982dca05c40495886b088823313209110ea4a38c16e406ec923005834461e092709ba822a0036d086508c1ca604126816108c9c81df25264290b93c285e0c36e202db05b842dc00f2208f283ec46dbc0b2f16520c40c1eea21dc19478be2042b2450a217492dc8ad9616bf093b0be785ff42f4d0),
(0x46d349bc5eb3937a29cef826f8b38,0x572c1ef84ef415b30ac441ee028f608f8109088e6e2ca405d102f80450e6a1439a2146d4227a32761),
(0x69329cef82b7ef387ad91c5162ad2,0x15cb077a0c7609ee0333c0),
(0x68d2369a4cd1ef5929cef80ef537e126345eb7e6b279c3d6df3c6b1,0x354824b0074a43c9304088bf084fa72810b7481578d854078f157112d98683a04e92),
(0x1ab8d6ab391263d6d5eead2,0x2530083502178252456220fcf1),
(0x1ad567224c7ad9ac15eeaf2,0x12980217820d41c5009491),
(0x1a344d446d3499a44d1ef17ace1ad4a73be03bd2ce62b48d1,0x217c14ae2fb7154b8b1c0596021e11690022b815ec0ed8292c05bb011ec36ea063790fa816ae41fb2274920acd7c0312913c714bb864ec27431115992a4c2e0125311228b2900e6e2ec9188883ac41f2a2ba20),
(0x8daf599bf56fd1606b1,0x615013a495c452662),
(0x2369a4cd6b9bf59cd6fcd60af7bf0a4756b6af2,0x7ed001013114a5c60fb712178002c11062e2801768252464a622451),
(0x3d644995bfbf0a3dd6ba291,0x971800801a9a07b81),
(0x9a88da6937aca3cab386b525cadeb7c0b39adfa3415eef38,0x62608e2032c0523628ae0091089402de007ed1622955702dde010306488016ca3e20f8c025080204159023a5327492074a27a274310b80494c448a2f2207998dbb8243e022b3),
(0x8da6934791ad4d7337a59ca45f3835bf4682bdde72cf6,0x554129811ee02a5829c6031021280b7f0c2444b8d094a0ab2092f00fdf08ae088acc2e00f220),
(0x2b3937ece0a349e3aad3abf3d696757e0,0x33b8390055f22cd0293580e38c06003102),
(0x8da693ace1ad77c0b39adf9ac15eead35795f856fcd1d,0x16ef02508040c049267431),
(0x11b4d2759c35a9ae77c0b39ce0d6fd1a4f1d3582bdd5a7580abf3d699f6af2,0x24d60af905eb81d38445a2ab9112f0b340810236f408dd837f0ade602aa37db8802c05da0fdf08ae09d0c445664a93),
(0x34689a88da6933489a3de2f59c35a9ae66f4539df01de967315a,0x11c404d90ca50915c0122112805bc00fda24a101a71b7f0ade602aa3622955700b4416f502e388a7059220f9718f885bc822f632c1002d94cfc254816f1047b0dbb81e662f22090f85bb41f2a2737170a9329017440ec9193b0c61c25e2255318ae0afdc831e2f4d0115985c024a622451),
(0x34bbc5eb399bf35812c62c39c0,0x3d001548420c057e0),
(0x34689a88da69334b9a44d1ef17ace1ce4d6bbe0,0xa7506de000a4954072e3094200c406dee00d606c689c84808449fd2217843dc40b64e2804a48c9982252533f093d005f8542816f60929888acedd00aee27860863c4e862f4d01228bcd485982a5513590bf7c22b82e071),
(0x2369a4de2f59c9bd14e77c2b38,0x128c05861824c96a0205b191e1441c64a20f7c24b88ac4411ec11f708f81090893464ca405d102f805428734428da849b4627a32761),
(0x3571a4cd1ef59ace1ad77c2b399c0093122e8d20bd4e716748d1,0x24780f7c2586023d800b636eb158880e38a5180b1a110c88a149dac523115f00c4a44f1c51a70),
(0x8da693347bd66b386b535cef8567315a,0xe9c0af9112f0c9ac16344c630b7618e38d5a468f6102d925245caa412b27fb00c1490ea2c9622e38bccc643e16fa089d8469c1d0a22aa35fb92d405f2611f701498bf341f2a29a3265202e88227a2fdf08ae092a4e4a622451),
(0x1a344d446d3499a5cd2268f78bd670e726b5,0x20240db6135e11549901c665247f102a90821c06da0b5024958b6344e4241ac26c0090bc193c29fd2ae802e049c5010f7102d92b20a53609491933044a4a67e11f1271a105f8542801171b7d8494c495260fc31159dbe42df012e517ef8457054aa2f35270389ac8448a32761),
(0x7acd6711a0b375bd12d66b8f38,0x1a9a0c9108750c7c41f18129805640b5f010a20b81157c8a64097220f290),
(0x23426b8cf6,0x2e041590513e1)]
private def learned65 : Array (Nat × Nat) := #[
(0x46d348d670d68f1ddf02cdde744b547aab4eafc259,0x1572008114a91840ce5c60c4530181380456a4126b14b68abe41af872981),
(0x8da693348bd66b386b44682d677c0d17adf92e566e24c,0x3114055e0fb718c40329850a26df418751274c952c36ff0b7f045ec40b6533f0b7e83f84504a50d8086503ca41e66328e079103f7c227807431),
(0x8d446d1243d6492359c35a2d677c115a,0x9c802508183084bc6c6e18f8808282dfc08a8396704a60522a550802408c6fc2642170007ef844f003563553339b8b29017440ec9189e8856485d24f2207998bec456e447431),
(0x69778bd670d688d2df033e62b6af29bf12b96f424c,0x1b780aa0355a8ca100fc8631015ea8dbdc1b1a27212021127f480b64949186503ec80e862fdf0),
(0x1a4de2e6b445a6f8337f15b79d4d756fc917,0xe6e0d8d348a9ace4835625011),
(0x697469456c15cb7a7ae92d1700b7eacf2458da115c,0x1184237623c3038a83174c6a82bf21a8492b0c9b004fdf0),
(0x34bbc5eb386b4df03ce96fd15d,0x55a81f90db780b39101c9b6344e8632b70),
(0x9a246a2368921e2e491ace1ce4d69be0,0xea4091851c6048a8dc1040842d802b8285c0c0f0672b708df848b024a617020b7f0ab20a3e24fdf089e0555c268c133f08aa0c271542801171b8082790649e110613a1885648a14481e29528bec463ca0b7227068c9940b2252761),
(0x2369a45eb359c4693c7566e8f5cf095e9e7424c,0x16340103355c9816c988a6bd7297683e3016a4126b189f02be41af870ca0),
(0x13448d446d1243d6492359c35a2d677c315a,0xb7f00e68a3e245f3119a004ac992c47ca30e519e906a101360091604c842e0e113b07ef82fdc9f2611f701498c4b8676a0fcd00d58c9bc6aa669a32652044f442b242e928f283ccc5f622b722),
(0x3c5d1a5be18adce015a79bf,0x840d8d34fe93f7c16a0312e1),
(0x8da693469456d5a6917,0x8ae027f424de2c9e2),
(0x34bbc5cd608d2df0c56c96aad3cdf256d676b7a,0xa8c2276335e019c01ea80b8a492b10f2086b09c500be71612827f482fc2fdf0),
(0x2369a4cd2e691347bc5eb386b459cef862b624c,0x9c581710015a241f16969cc084c3c22ce2497086c4a3880091294c0477c929c529c0208949080f04317908ae047d46e16170a03f20ca6c06da0ae70b848016ca3c8333f09448c9e81428121707248c3281f6411e50),
(0x6ae1241a4de2e8d04696f862b79bf,0x4a5012f003a916c000eac5b1a75d00b848ad406dfc2ac829448c55063e24fdf050a044b863a821171),
(0x46a2368921e2e8d259cc56c49a917,0x129404bc02850075231f1226510eac5e24570a1aa99c4f442b241171),
(0x13d4490f1739cace449b37b,0x272204d0092113cd40994332e0),
(0x24a12711a9e2f59c,0x11c601d4891840918531c06c08b9b00358241f219c197cc880c478130f20b76497ce313b08f893f7c2458124e27891555c1428170f0b8701f9046da170d09418494c2642170c008b8dc202e0c0e0d193281644a3ca0fb11b7e05b9c251e2f8819528a610627a2159228512dc8a4ec234118c380ba4ad9616bf0),
(0xb3879c456852624c468ab5e37e8d2,0x4b6c074a2ce8077a0816c5ee02faf28f814bcc579c0a411),
(0xf19cdfbd02afcad768c4de895e538,0x8b20e6710d014b3059d062b93),
(0x3469ce05268d18be22c51b4254,0x7681860057927bb8a700a3b00faf0),
(0x693347d6748ebbe03793ce1a7024ccdfabe84aa539,0x96601b30ac8032db1),
(0x8da248347bc66b3bbe08ad0931e8157e8be45711a68da29c2b6d5ba28f,0x129022c9a3b887702c3032ab1a4b0499002f2398f149b81d0624791),
(0x34691b4490693347bc66b3a475df01ce0de4f3869c45684999bf468d5fa2b8d5a469a2c55f537a,0x45900d01399c547269c0210a8dc5405f847d22b890dc502e260d1a360e03dd45ed8410e28aa83f3422a20e5d3),
(0xf19cdfbd02afcf7a56ba34da3053809c13c91b44af,0x11cb056702ae8138012cc07339116483404ce83),
(0x34691b4490693347bc5eb3a475df01ce1670f388ad093337e8d1,0x22c806809cce2a3934e0108546e2a02fc23e915c5c18c061272970046b0243c171601968a73c15c4440f072e9dc44094231510240085ac40724c80108713bdc239a0f6c28aa83fe8565e310309368bfc026885276160e03dd45f9a071e1),
(0x1a348da2483499a3de2f59d23aef80e70b3879c45684999bf,0x29fc125704158b2001260571809a2149d85b8e4f751),
(0x1be059c33da2b55a1149c6755ba8d179f5efc95e8d2,0x135605ae819804e3e016b28a88b3a0829e231918a0048f85f5e51f029798af381482326d1),
(0x2368920d1ef17df02b751a24af4699ac55af3e19bd2369ef4538,0x937011e445e40770101c924b024a80bf915ae9bddc15522b3409ab10ae4d9d06c6236bf845541f4c2fe02),
(0x11b449068f78bef80e70f38149e6f95ba8d1257a34cd62ad77adcdf67c337a,0x77006fa8bebc029e14f60b8d82cac5a346fe119770863c5f4c2fe02),
(0x49069b78bef8122c293cdf3cfaaf84af46981215ae538,0x3b8011e497b6526e2548113f800724bf915548b3a0c42c03cb0),
(0x8da248347bc5eb3bbe039c3ce2b42293cdf2b751a24af4699ac4a72f5b,0x212023b0277028978b7d45f5e0f050a7b05c700cc02b4b11e583f8465dc31510451925a48ef22ef804480b974c21c418f17d30bf809ff431550)]
private def learned66 : Array (Nat × Nat) := #[
(0x68d2368920d3668f78bd6777c073848b23d9670f388ad66f91a24af,0x34801e0a112f068d0c7602e2629cf065884b6c2e3c171d01d28820462a2125e2571122405146440f072e9dc681fe01344293b08e5898380180054d8c4f45c082216088184bb8421c418f17d30bf809ff431550),
(0x69b347bc5f7c073848b0a4c49899d6cebcfaaf8d5a469ac5c090538,0x5ed81dc024dc4a90227f000e497f22aa9151c988545d06531e0),
(0x1b3a8d1146abf0054254,0x3b802120a3b02faf0),
(0x34691b449069b347bc5eb3a6b5df01ce122c8f68ad093337c8d1,0x25b6172106fa8853c2e40096923bc8bbe024bc489012bc8080c481e0e5d30ed13734548203ef26180263463e00ceb23e91016cae3e010e23c49063c4fc42fa617f08c5541fc052ee17fd09bd8a24e2ff0000413070042c03cb0),
(0xdf0456ab42add46835644da4af59e4f84e32538,0x58403fd4153c4f7c19ab02d740e3e0f1908a88a79099d0532b2),
(0xd1a46d1241a4cd3668f78bd674d6bbe039c23da2b424c,0x60405dc322e00a784b6c2e46034a00871063c4f92066017d30c8e424ae278929868016c5622031d08f814c4c19f401a723ed8b6d8453e2a41149811e7c5e6e30f71b91025005536249d110b006002e32113d17cf0bfe84d643344200412e440dec5127193b08e5892a02f751),
(0x68faceef80e70cf648d2d00d60f1b79f55f9a3b9bf,0x32781ff4c83844a110948a4c0084a2967151f132005dee0c382),
(0x12509388d4f1735aef80e7115a,0x974833e80f9229302270127109b960d2c293489088484e32ab099690a7c442c01800b9283dc0647c23a918f814c4c1482270b10c78903cdf7632aa18d30a6908ff0412410368cc0c22fe2fd929288c74c6e48095011cb14a9449a84b722b88009145eea215920eb90ba48dec512715978c40c2d9616bf07f804d10801052761),
(0x1e70f17df056766fb15b,0x142815904),
(0x92849c46a78b9ad77c0738,0xb938388c6e4c046b237b15c40224e31ae1),
(0x2369a4cd1ef59ace91d77c053979c66fdeb424c69c1bc84da6b1,0xb8a00cb45ef84ae22),
(0x5674a73359cdfb4e095e255,0x259809c13366115b865b631e11),
(0xd5c693ace94e62f515a9ace6fe6f88d136889316708d2,0x244034d08e9a218105e70c8b81f5e172a018c9816c562203ab191f0c60863e04db815208be2824da25f22),
(0x48d2369a4cd1ef17ace91d77c07398bd4569e719bf4689b44498b38,0xd201d2884a44cb2433b22970b0e098c002c414e00bebc2c7e1714124f8273c065a20811b948ab888ec865863207846286e56116716d00a5245fe0126d189e8a9545320527615a592bb89f9a03aa378608b30639a11550),
(0x135959b2344498b399ad46715b68d2,0x1f5e11e1057b0a7041196005b199e0282c8d9423940),
(0x12348da693347bc5eb3a6b5df01ce62b4f38cdfa344da224c,0x630014b89380249f07d783df00cb2164001d290cb441022ae226438903c1f2a572d08b38b680529224da2966045f81c442350208b115b84456772c089e8a95449ec32e517ef845705c0e2f3529188b2c89320527611439ad2c95dc4fcd01d51bc30459826b21),
(0x1234d26f17ace92d48ebbe029cbce337e24d,0x12ce04a1058198e94c6a0456e13af904a8a5b631e117f80252c80da325329288c8c4532052761),
(0x48d2369a4cd1ef17ace9ad77c07398ad3ce337ecf6,0x2e5c093006a802d2c95dc4fcd0b97829544d6422451),
(0x24691b4d2668f78bd674d6bbe039cc569e719bf,0x171c24e8011622b7088accf1c33440b98032c8932052761),
(0x1be029cbce233ad9d59c2bc9e3b37c,0x1d284b6c410231d823b21bddc247c01db04c690c64853e526d1),
(0x8da69b347bc5c8ebbe039cc569e7119d4ceb67567024c,0x520847c0081e605b27de8cca81f4c418f05771dcc81c08316716d00a52454aa2ff00),
(0x46d34d9a3de2e6b5df01ce62b4f388cea675b3ab38,0x2e64132d1218901b464a2373307f80091454aa26b21),
(0x236bc5e2b4d9d1263c69eb88d2,0xae2020602ac424b047d2276c0ca0416160a41193b0bcdc247c0ee90),
(0x1250920d3668f78b91d77c0f384ceb6766fc0484688a451a653c,0x1dc003c2406c28b383810074a408113669997059ae4dc52),
(0x49446d1241a4cd3668f78ba3cab3a6b5df01ce62b4f38,0x1e103b80459c113e4e0401d293ebc010231a206438dcd81f2a57350274921b41e6e07e2139b88a7c8c7022873929885c001f8622b3b9a00f2c042c01800b9884930448a26b21),
(0x8dbbe035ca3415a7580abf66fd675358,0x5eb808b4557231bb0668102044b8e238e37428b7f08360403027ef8457061ee2f331),
(0x11b4d6b37e67cab4d1a4f1bcdfcd69eb9359,0x66e1284112d0a0cc431802f923651282cd964526b0),
(0x11b6b3a6b5df01ae66fcb3967ca340d60ad35be5602afd9bf,0x2ed00058c3c05f6e02aa0b9c0dce41f2e293011cb895b85fbe115c19298891461ee2f371),
(0x24a2368920d2669b347bc5d1e559d35aef80e7315a,0x8f600638ab0c04b4033734198c9ac006012e32014810bc1a3a0e2804a488be48354246a120a908580300173a039b89e248b3c717b196082198548231ef05fb93cdc61ee205b20798c94c64cc1129299f84a9864f411b518aa0dcdc048a2e071),
(0x49424e2353c5cd6bbe0,0x7984a9860668a140b9d83cd4ae500159226a12dc8a30e02e92b6585c400d6436bf0),
(0xd1ef17aceef859ed9bf,0xf6c049803de896ea06bc0),
(0x928d5c24834bbd6496bbe139c24e1670af28ad567c52719d12623459f06d179e3d02af88d2,0x29a616d60a2f2abc8943223e21a3121ba8173e4e6d2a5f0ccb497662dcb118c8bba440b6323e11d48bebca3e0531309798af381482326d1)]
private def learned67 : Array (Nat × Nat) := #[
(0xd1a46d1241a3de2fbe139c66fa2b42938ce8931e806b156bcdf495f7bf,0x58e008f6566901018472c663c41a604910ca300e0240b626311b3a0e5c0117a027d816741cda20dc17fd0acbc62060f7a1),
(0x46a236ef84e70b38abe1ac5ab57be,0x10a8543428c40b690),
(0x68d2368920d1ef17df09ce337d15a149c674498f40358ab5ef7f37d,0x80c263c5669549109dbcce0247d226311dcfc49f6059d05978c40c22f40e6d1),
(0x37c358056bcdf095e538,0x946002d884986ce83),
(0x9288d446d1243c5eb3a4b5df09ce1270b3879c45684988d1,0x1f484a300a80209328838dd080fa431e113b790904ee2601f714e7800789a346b4b21439bc282e820e6d106e0dd0022a20ae2222d8903c1f2a573e07bd0be985ed84fe0248809ff4e54a313d128510ba49ff4326d17f8026409b8e4c1c06da0dcf42688527615b9125405eea21592),
(0x37c319d9beb46c95f7bf,0x132b06e5816741cda33171),
(0x12511a88da24878bd674d6bbe139c24e22b424c,0x4f205b5822924a1910c881ba82e8807e125af0be98665422ed002d8c8f86db011f0214f8a90452604f3717910487c21ee37430285109144dec512717f80371c872c4db41b9e84d108010527615b9125405eea21592),
(0x1a3f7c2738acfa46a33ab4012abc6de7957c247b46d5f28d1,0x138423442e8707678a50042ea6d5124559afd85b9627fd3),
(0x92849c46a78b9ad4e7115a,0xd22089411b5049f6019116c00c5244a5e49e41564124c0ae8c16d6093489088484e323e1955847c0a65a4a41138588a7c481e714a18d30bfa0134849712092081b466060fd929288c74c6e8a0db414a80b71c848a25d928dc83e205eea2159237b1449c5fe0173d09a210020a4ec373c0b8802dc8ad9616bf0),
(0x34bbc5cd6159e25896fa2c39e0,0x404815484db603c30),
(0x49424e2353c5cd6a738,0x143211002108002b4125057480390906b0a6bc2b4015ca8016c9292244337140103cdfb20f6017de8bfa066541260090d8a8504622174707f801bd88010450a25b915b2c1f3c37100893889146d7e173c0),
(0x46d1241a4de2f59d23aef84a72f3867b66f95a46b1,0x16a904e7853d89ef84ae224c8149d85622113d1),
(0x26a349bd64e7315a59c3e744988d146909d4d6091b,0x45702bd80d3414be001d8a3d846fe29500),
(0x13511b449069378bd674d6bbe139cc5696719be1262344da28d2,0xc0848b80d34132d018c8b6d06e96174a00170ac440756323e18f812904627a2a5519368c6d42688527614830c58c1e6a46b21),
(0x1353c5d1e46f523aef84e7315a79e34595ed37d,0x21b42d5a29cf0767919e4a0b268e326571a65c5f4c29e72),
(0x9a88da2483499a44d1ef17ace9ad77c27398ad2ce04988d1,0x1f484a300a80209328838c78463b047d217bb82ac483ee252f11621a73c003c429f25a590a1cee9a0e7515711304cc81e0f9528c50dd301ed84fe024880c61c224e2f35252a89ac864da299028da85cf42688527618b38b68052922ff00),
(0x4d446d1241a4cd2268f78bd674d6bbe139cc56967024c,0x1b8e0679347b1cca851c6574a002d8a65c63e0424225a58a904526050f71ba703cd494aa26b218da85cf4268852761),
(0x26a2368920d26691347bc5eb3a6b5df09ce62b4b38,0xdb401bf98a7cc076532d14d2125c480da32511ba7824186e7a116309a213fc0236a127611228bcd494aa26b21),
(0x68f78bd6777c39bf,0x97685cf44d7812761),
(0x34691b4490693347bc5eb3a475df094e66f93801263ce0ef88d268b9ac99ec6b1,0xbf5016219dacd5e8629f23e9123508d9441fd394082ea0d39e078f1ba50ab88a83a12761ba8848c456964ed62),
(0x35aace44997bf7ce9ac15f6af2,0x12d1021781fc41c5009491),
(0x693348bc5cd6bbe129cace670004812623d6f7ef5a59b1df11a48d167b3e74d6091b,0x555831c0432c0d2000f08abd81db052580ba9832c413e04c5812a01294c4ce6037f1),
(0x1a348da2483499a44d1ef17ace9ad77c253959cbce11ea77c469345cd648d1,0x1db0125805858076c5dd2029f26da0dd500e145752048308ea8cf1c46b21ba8812a4c2e01253112289d78969640fc365912640a4ec32370),
(0x2369a4eb3a6b5df0ace6f7e8d278fabdcd6091b569d6fb380af2,0x31ac09100d4b06d7916d0555623e130058220c6ea662ed04a48c94c448a237f1),
(0xf59479012049828f67b9b5d1ee4b6,0x1236012218e208940070e47b82),
(0x11b4d2759d48dad7496e57c,0x12201b5e4c6b2),
(0x1251a348da2483499a44d1ef17ace9ad77c253925cc569672f3847aadf0ef88d2,0x875032981a9a2aab096885d602eae00120bab0248cccf80a0b11138150080b6423426da0235055c4333b07cb8be30242c029f36db1a73c592c2930179b8bc881dcc321f0baa8444404062a4113858be28230e17510115985c024a6224513af12d2c81f86ed622549b2c8932052761),
(0x49468d2368920d26691347bc5eb3a6b5df09ae66f447929cc569672f38,0x11e101f4847608fa42f770558907dc4588716715711368043b6040c04d204a30118e429f22b1893a48a802e751643880788b0c6f952bac848dc229c083915fb932c8850a475e214398bbc13205231193b0954c6ea2022b307e192a4e4a622451),
(0x46dace9ae567515a9be23415eecf6,0x2d5c0552662035ff1afdcc4b62c2300d3937649260513e1),
(0x273aad34693c7eafd5808ce3e71679358,0x5b4041a18f84e10a2a9a3),
(0x2369a4eb3a6b5df0ce756726b0569a349e3f57eac04671236d1b68eabdd5e57bf,0xbab015009246685315058b2c8aeb800e035558dd4cc9527253112288dfc401602ed0),
(0xb3a9be2b4d1a4f1f7ad4d6f3c37c0,0x5b400f01ac04c55240243)]
private def learned68 : Array (Nat × Nat) := #[
(0x8da693ace9ad77c26b99cec56967357c4681ac15a719c48db46da3aaf2,0x1f0816d0a638215a35ff15d78076027b625ab91880d2466a0b1659127342eba094912549c94c448a2ee618bd8cb04148230f711bf8c7c42eb608f614a8003f0c0c2515c1),
(0x11b4d26f5947956777c24b99c00120498f3978f8a3c91e91b68db4759eeaf3bdfbd70daeb36,0x87503298152c2aab096885d602eae01b9033e000480a80529b04298a82c40b6533f0),
(0x4d113511b4d2668f7acd5e91e559d35aef84d739be9c00120498f39abf5601236d1b68eb3dd5e77bf,0x65302aac21d450d9586e34b90564a10d806591dd80044e0f97111a12fdca27a224512a98818497ce2fdf08ae0816c99d6533f07730bc881e5211292),
(0x9a226a2369a4cd1ef59abd23cab3a6b5df09ae737d15a59cd5f1e7319c,0x31002d5c541622a9365912ff8d39a04a20bb083b286ebe175b047b0ac6852a003d4173a836d000c24be717ef8457041f864a930b8049981dcc317b19608290461ee3129202d94cfc24a622451),
(0x46d3499ad77c26b959c9ac15a68d278db45e33b7bf,0x10a011ec274606c0015009066326b05558b18c00160ecf11768252451a8446a140391678e2760bf722549c94c448a32c10),
(0x2369a4eb3a6b959d456a6f88d03585ef9e6ccf6,0x1b8e0620347b1869caeb629302),
(0x46d35cacea2b537c569a349e3f19dbdf2cd9eb4d1b,0x16ae175e13101aff8d41628070),
(0x9289a268d13511b44906933489a3de2f59d35aef84e7315a,0x105a138733101369062642b5710d1921ec05526017111d1cba01fd0271710e903b3c0bae42f9246a15d9423e211960bb2032c8a4d609cd05830dd8c2ec40a41179b8bb9861ee205b2933044a4a67e127a0bad04e1024a620fc3ba8049d85f3c318701228bcd485982a5513590cb9440c24be71ba883f7c22b82e071),
(0x24a12711a9e2e6b5,0xaa42e90092b19af09c84835842a305a00a5245c50040f302d9493817fc662039530bef46654113b171a140cd1428031102648dd9800c24be71ba884b945fbe115c12a98bcd49c0e37490b9e01ac85f1032a514c2085648a1442e925b915b2c2d7e17100),
(0x68d2368920d2668f78bd674d69be0cdfbce0498b38,0x171902c88afac543430ca0),
(0x349bd66b3a6b478eef8337eb5979c12d567357e5ad09b4de491b,0xa2e04a1046c90e94e5c6045d26aa804a4525c24bd269a02f548910067304728b4e4642e0b4b23f1098e059c44fcd0),
(0x159d78eef81e704b559cc672afc91a,0x74a045d2250884a452ce2a3e2),
(0x68d13511b4490693347bc5eb3a6b4df066fde7024c,0x43900d9c4bd52bb48a3946ed409a608750acec50a20509187404d0824f00f8c049808a7cd696463811439c39c19c452170bb4043281f6411e5079483ccc5e6e2fb117e681c7862b624c815f58caf8132052761),
(0xf5935a2342f3f9bf8ad3ce095cb38,0x14fe0498116fc66884add2),
(0x1344490f59acea34337f15a79c093567337d,0x498053fc18344d4726370c938639e0a69009e09a941eec0f2207e684cb824a612640),
(0x4d134689a88da2483499a3de2f59d35a6f8337ef38,0xb8e0347308b1185c5d7651bf060d024c05696576d0bb604c8422da376b093b0bec467380f9e18ad8932057d632be0),
(0x349d674d68f1ddf066fde7557e25acefc4b2b3b,0x4a1028b9aae4d1b249523971804a4497a4bd52),
(0x2369a4eb3a6b44686f8337eb3779d55fab004b55699ae6338259,0x4400193465c604a110948c9ac12ce2a3e2b9c02394eede0f3313f10c4ec17ee4fcd0),
(0x46d3499a44d68f1ddf03ce566f57e12623d677e04d,0x94210df028b980c0929246ed24289c674a2a830ca0),
(0x2369a4cd2359d35a23437c19bf79cd5fab0024c,0x49ac106617380bb80ddbc152c10ea1bb881f8862760bf724a70209480b650e7086503ca41e662f3717e681c7863f8333f03978a4c0472e2fdf089e0555c0adc31541),
(0x4d134689a88da2483499a44d1ef17ace9ad37c19bf,0x6c0833304efc25c7251f10d1cc9106833348a944c80c2e2bef2941846fc245813210bb904bb424f0093011cb8bf7c0e5e313c02b70d55c22a8376e08ad8932057d6271e193b0caf81e6e2fb11),
(0xd3669778b9ad37c099d9beb45c49957c,0x1c8495c5b78205b12d0093f863e04a93399983388431e30ca0),
(0x69778b9ad37c099d9be9a6da2e24c,0x5b0995045d09f4c57740),
(0x49c69b34b9ad37c099d8ad346449ab38,0x6de016804e0e71a618bf8bf6489fc358305499cccc099032be0),
(0x9a269b78ba3437c099d79c4df6b3e24d59cd6848def5b,0x467c06d009e4153e1a2ec9fde418900c789f245f4c31c6198680c7419f40a5c14158869c9722127619970499412324f9e1),
(0x9388d446d78bd674d69be08cea6773c0f38,0x49803068aeee03a9190000e588aa655531927084f06eec177507638ad5c548231301b9380a7c5f10313d126a11428a4ec31e5079b8bec456e456cb0),
(0x49069334dbc5eb3a6b44686f8233a99d79cb45c498cf6,0x9490235080a446c452e3096888b38125c21b127410468c8f9231c4094a119dc59f403a91a9920e58891841ab303c131c8434e4930289f0bcdc43542fb208aa0ccfc2aae103300798ca9863f830ca0),
(0x3499a6de2f59d35a2349e37be08ceabf5e72ad367b9bc8962b36,0x2f9068e9a01c80526362297184b44459c092e10d8919dc6388153241cb12b908356672f28aa0ccfc2aae103300798ca9863f8319d1),
(0x46d3499a6cd22f17ace9ad11a448f78def8233aafd79c89319eeaf2,0x12e30018100a424d62d1d041980be4999e680729688afdc952c094e086c05de821d4319d14a489b385f6410ca08bd8816ca67e0a411819803cc654c31fc1),
(0x13511b449069334d9a45e2f59d35a23411a5be0cdf3ce48f224c,0x54c8059c482d24970a538a538126f096884a082154abf711b10c35c88d412580bbd85de424ec2f29079b886000354221607d904cfc2aae0a411819803cc654c31fc1),
(0x2483499a6eb3a6b0df02675e7315a68badf16fcf5b,0x7c908d184a5099f403a911cb1256891ec6c231),
(0x12711a84d446d78bd674d69be0,0xd28091537cb88c905260377d04198ca0c237e124e292984c842ef80a411819803cc63a4155709530c6d462f031fc1bbc01274442c01800bb983e20654a2159226a10ba49f6411e5079b8bec456e456cb0)]
private def learned69 : Array (Nat × Nat) := #[
(0x37c224c68bcdf633b7bf,0x2e88005b191f0c7c099c430ca0),
(0xd2ef1735823437c24b57add67ef7c4af,0x14320f1902e289ba813c8467917d30cc2ca65421910),
(0xd2669778ba3cab3a6b44686f8737cf381264569a2ef5b,0x46e809404cf2135e0177806d08b8a443d090b82970135e31f0102d95e002efe0db414158a5405b8e41ab36390869c96962fb2079102e4424ec30ca0),
(0x6937acd6777c2d5967bab5c97291b35c95f44db7bf,0x17a009a27750089c0c5a20ff111a12aac25a204111),
(0x1a4deb359d35a123f7c2f3825ac569ab339d67bab5c97291b,0xf540b4619af085d4c54605d0309e09d786f0409a60211943a858e445cf0724006ac64de28e514a802e442604116207c600bbc242e13440),
(0x693ace9ad1e37be179b12d6af891a5bedf004da917,0x1280071730ba98dccc846535e163910a8c0356326f1),
(0x1344d2669778ba3cab3a6b44682349161be1cdf3ce049915a,0x9af02374087a0ecf06db0a50042ea6dc72bc20269821d425c522e81b038027829af114f8b6d06f0602ef090b8306826880f8c08b1047b8126029cf1bc0829cc65e6225815208bca41e6e2b91093b0c720246230ca0),
(0x9a269334bbc5d1e559d35a23411a48b0df0e6f9e7024c,0xf0c1250652011081110cd5266f60190b8c98024362a14118885e1421940f9e1),
(0x11a8d5c24845a09366fa917,0x9e04938a37435533),
(0x938d2ef1735a6f8737cf38126c569a2ef5b7aecdf522c4b5,0x691010886250442716c009b5049f612ab029791ba8a9ec914a18d30aa4cc0da330307ec9494c899032be0),
(0x2688935eb75a19bface5efacf9,0x9460172394f04c74239e24c10),
(0x49c46a236bc5eb3a6b4df0bce22b4cf6,0x239e0fb4252181ba840ca460434f215e24238c242211d48909c640011b202a9949384322013c11839560cef10082b14a990e589b8e578705a58ab209260513d17cf0a078af0c070a27d904a945f62318701749142882b24f8815208bb1c626031e50981029cc44b031c809188dd4416e456cb0),
(0x24e23511b5e2f59d35a6f85e7115a,0x31b80f880564194b01a84507a4c431581832585b681329176b10a7cc00649982384904f086482481191604938a4a60c1a09a205e282642115b12640caf81e440f3715c8849d86f0c1751038513ec8254a31e507d88adc8a30e02e9228510564ad960f881),
(0x157a9bdcf02b3c958,0x1e1824a0ca4022102),
(0x12711a88daf17ace9ad37c2f38,0x3020471863c803a910fc04800083e41ac149599c749240478035219b0845526378c02219954ca6040dd9298e8473c5fb22f6019270de1c1e0c2f8d089683fa064c0121b189d8b88c54282117118885e2c2f0c123117c40c4f442b2450a27cf0c61c05d2481e27d88c7940e144fb209528dd4416e456cb0),
(0x693ace9ad11a1be19c04df09724b5569c569a2ecf6,0x208816780c402d8016e3906acd8e4254020d395bf85260513e1),
(0x8da6937acd674d6848fdf0e6f9e7357c12645699ee91b,0x5d4168c442323d51c9ac26bc29cd09949101c6f040a9604d3043a84b9e0e4805f38bf7c21b00c7228ae086ac64de28e514a80555c22382f11193d0432819d6533f0),
(0x11a4f1bdf092d55a758067bc67566eb7c,0x1066126b04129318c0e8c2ecf146a1201c9f2e313b0),
(0x46d349d674d688d2247bc6f7c24ae25cd5f049958067ba46a33a917,0x134c10ea1bc20a14424d609cd05ff19044af2010d800d58c9bc6194005b2),
(0x35a2349e37be19c012d55a6d1767bc67522cb7c,0xa800b9026c015e404b3c72c10),
(0x46d3499a45e2f59d35a23411a5be1cdf3ce449915a,0x38b825004474417535ff1a53821b0126b020f91cbc539a138d231011044af240dc72bc8836d06f1e178e09608290464ec2f29079b8ca246aae138409530c32800b6533f0),
(0x11b4d266973489a3de2f59d35a6f85e7224c,0x5c2c271647e419c80110cc15a36fe17b0086b0a5d00f8d093002d004b1e0117118885e4c00b650ca07d903ec463ca175109530ccfc23c8327a0),
(0x1271a4eb3a6b04686f84968b7c5c04569a2ecf6,0x2fa817cc4844267912138b71c89864d80147b1c6404a5e4c231564124c0a276111f0),
(0x1241a4eb3a28fdf0adf170025979b1ada6b491b,0x63701f100ac8329603508cb44507a4198121d8ac0c091024232),
(0x12509388d4f17,0x940063099d18c760463432a014c7010662b7e16da0de5813304f9711920de5414822311289d82fbca5060481191604938a4a613210bca0555c251231b518bc0de342ea2177e079b8bccc5e4411e507d88bec82ece171007c40a61042b2450a217492dc8ad9616bf0),
(0x46d78b3de9e3224c68c92c5ab6538,0x6310197c058a0ceb247c90dac641a0ee80),
(0x24a2368920d2ef1679c6f8277f59c7bd45e84988d2,0x266004083954c74a6a75070c880a49ae44dbc08bf04b8c2530258831a810458903a4b09196d8de600ef224e138d10a4b45db0206c17d793b1c4d1021bf03858c5781df8320d0774048c44e862ef60),
(0x11a88da68f78b6f82b38d18ce092bc9f337b,0x5d6059019ab14c885f5e4ce8248f01f6c42c62afd36de0c72c56924ab51357048b42358121e0a891cc6426482fe0277b045980e8632c018aa845781b402fe21),
(0x23511b4d1ef16df056726fa73868c6705b384af,0x7d784cb4138002b9068d1de6815740ef703a18c55422bc12cc0),
(0x46d347bc5ab38f7a78cab5ca706b1,0x125a0afd332f9ad2498c46b661),
(0x11a88da68f78b6f82b3824c469e7055af37b,0x51d048f115589db04e37147c8903c6f38070716de098cc956a26ae0916848782a246efc17d893bdc1dec116603a18cb0062aa115e0),
(0x23511b4d1ef16df056704988d39be9ce1a3519c,0x125a0afd31b81ba04af3a0ceb2bcd800504676517e007e13ec4a2bc0e5d3)]
private def learned70 : Array (Nat × Nat) := #[
(0x46a2369a3de2dbe0ace4df4e70d188ce92bd5e59c1,0x571423b04459398b0d8e01cce26332bcd883ac654a2fb127b6104389dec116609600863c5e9a131205e409ff4ddee074318aa845781a9e24d30),
(0x23511b4d2ef1679f66fce7095b,0x26215125),
(0x23511b4d1ef16df056726fa73868c46773824af,0xb541cce379f1bcd8bf885dec116603a18cb0062aa115e0),
(0x46a2368921e2dbe0ace09311a737d,0x265a0faf25a48270015fa06af10ca0a4b41a346e3021b81de7419d657a102bf15e802f3c03ce372e9803055dc20fc2890894289f6252c808c882f805dfc018f17a683bd822cc074319600c55422bc0b722),
(0xd1ef1623ade7eb3937a78d91c4e7253968d22c567137f,0x125a0afd31b81a77c66602a6818ec01c6ca5b600d23),
(0x1a5e2baf38df03c6c8e25398dfabc916337e,0x58484760a530133006b9034ac9c320bf906de00e948b1072311),
(0x11b4d2e68f78b11d77c159c9bd3c6c8e273929cb46a37eaf2,0xbd1808acaf4804d3077e0bec4a252339c098c84c905fc0515e0),
(0x46d34b9a44d1ef1623aef82b388d39bd467095ed19,0x31b017f44d2017d782fe418e00b0902c41bedc2530022b300481ec498e617a500408b71841c6058632e013c304598275d072e83bf065dc2fb129188c4a462bc074318bf0443c1b402fe21),
(0x68d3499a5cd1ef16df045f26f519c238c6fca72738,0x25b617a40b898134c0e9a0c73268d19be4c0104efc17d8944a462bc117e0),
(0xd1a46d3499a5cd2268f78b11d77c159c469cdea3384af,0x63602fe89a402faf05fc831c01612058837db84a600456600903d8931cc2f4a17a70071817009e182554115c84b30010220141448099006f4c0da017f10bbf065dc2fb129188c4a4421c4ef608b301d0c6580218f17a68455422bc117e0),
(0x8da697347bc588ebbe0ace09326f4f1b39cb46a37eb38,0x6d005e95495e2c73212112f805dfc0a551),
(0x11a39bf29c8a451ac57b,0x636034805f5e0c70058483edc253012ee1),
(0x46d1241a5cd2268f78b6f82b3824c469cdea338739,0x31b003c2406c26b90dea817f44e1905fc836f0074a458830b8008acef52008116e30838c0b0c65c027860a95445982efc17d894b202322123118948c5780e86317e0),
(0xd1a46d1241a4cd2e691347bc5b7c159c126234e6f519c,0x92d057e98dc0dd0240082bd5833acaf50117e07d894578259011910),
(0x1e819bf78ccde95b24af68c6705a7c538,0x8b215c527338cb3045726d7f0),
(0x46a2369a5cd1ef16ace66fd1a737a8ce9de895e738,0x63c00ca0247893804faf096d85eb4262c2633207589ab80afc4d1a3bd003974ded84ef608b304b0062aa131201390c9b44456435019188c4a45f62515e0),
(0x48d3571a3de2d59ccdfcdf233ab3823894e6fc0af2,0x73082848dc3442c401b81a70045fa563f07be0134c058a0ef608b304b005e141186061c0c5541f5e12db01a80c8c46252315e0),
(0x48d1351ab8d1ef1623ad67337f37c8ceace08e2739,0xbc10457000b858d801bd07481d0746f5e0faf096d80348d4aa2fb121a80c8c46252315e012113c2817c02efe0),
(0x12511a88da24878b6f82b3824c,0x169212db257e83ebc925a09c001b81a634d9d647d22bd70b468ef600f0c16d00a8b8495e2d9e112113130445643501bd603c282f44179909260ca945308313d10ac9142885d24fb12964046442462312913f10bf8097c02efe077b83bd822cc074319600c55422bc0b722),
(0x269e6fc49ab38579ade91a519c,0x225011ac0257031cc4d94317e0),
(0x93b37e24d59c2de9ab6d5c,0x225011ac05cb80dc04e7633220),
(0x12711a88daf16df0567049a8d2,0x41c04510b9845b78257e270c9de80169244e0352a94b6c86a037b302e88acb097624a1e16b88dec8125a206c1344086fc0a1451260774041786590119109188c4a464a65303003689d64a3a6222c177b849745820610719288c5fc448a2fb1277b045980e8632c018aa8457816e456cb0),
(0x12711a88daf16df0567049b37b,0x125a17b3128e996408e0e2dbc155a8b974ea247106077e0c94c8eb251d3192e8b040c20e325118bf889145f624ef608b301d0c6580315508af02dc8ad9617b40),
(0x24a12711ab7c159c,0xdbc070c99640d692475d396d95ecc06a026af149688c7c62fc2c6417481b1ccc48457b505d8902044c7677b406e293040e344325d10838a5c480da317f1929949446f620ef608b301d0c57c0250a277f04b202322024517d894b0062aa1231189489f885fc0515e0bcb82dc8ad9616bf0),
(0x8da69b8adab4e27dbe059e56751648d612a94e0498d19,0x75904d5889980c7d12d6914a847de45562675936e046d630fe110b01fbccfd82cb81),
(0x1a5e27d57adf056755ba255238b564a78538acfc5ede304af,0x12f50a2f31344a62403d3239f124b016ba7356203e8af308e6205d2325f93bb0a2a22ce82),
(0x11b4d36697468c56de78ad389f6f8167959d4690a3d1ac47129c3efeb3e24c,0x14609ab106a858fa341d12d6926c407de4ceb2bdc03f481d8e57b7076c0aa6c442c07ef389e8be280fb6331909920c6885f5e47e21),
(0x34dc56c9a6ad3df02cf2b3a99d46b11c4a70cf82582cf95e6d19,0x16b409986b4225d89b4b09c08227b15a490a1059546f9a1),
(0x24a12711ab7c08d2,0x2ec40bac0eec25e6124c89b64683727a403b1caf74010713ac945fc64a231d31bdc80f0c4ef22e8824e219384db8a532d28d109f6c40d82faf2344086fc0e1624d422851417865901191090683ba0048a3319099209e248fc42fe027d89388c64623129110b012744fde77b607728cb0062aa115e0bcb82dc8ad9616bf0),
(0x79f2cf2b3a24c29c3461ab253cacfbc655b2d5b,0x145e00871b3ac514623ef1),
(0x3cf967959d12614e1a30d5929e567dab717a,0x98905ef059722ef60),
(0x24834bb3d9e78f3edf02cf2b3aadd12614e1a30d5912a9cf2b3ed5b,0x17b807e905ef40d5e2ceb106708fbc42d652c0198c84c90634427e21)]
private def learned71 : Array (Nat × Nat) := #[
(0x2368920d36697468c56d9ecf3c79f11d77c0b3cacea34c49853868c235891e255,0x10e04d88b0c0683a055630d5014a8028c4eb229ab1063c4fa44c7d176c09730d9d025ad210a845442f7c03c3104089de45d1046cd32709b714a34427e211e5812745536221603f79cb00627a27ec165c09f6c663213241),
(0x12511b449069b34bbc59e78f3edf02cf2b3a8d312614e1a308d6,0x3bd81e9028f936d90934c5f1231d8125788bf426600b1611f7885ac95062215248f0bebc2f7e031f189e8c5781dca2efe096404644263213241),
(0x8da47329c1bcd630f19,0xda0003902d245a0807561),
(0x8da69b347bc5b7c099d6ce94e11ae25046d14f9e384b1,0x117e077014498c95017f22f77069598f8c89a6141d05f18ba40024e456a26d00ab046632132417f0145781dfc13281),
(0x4d446d34d9a3de2c475df056751a624c29c23d91ae255,0x3e0049ca47e01e11457032c40ee00b16276c112bcaf84066e29ab102044c766cd726e29468855822efe010b00f2c0fde72d528a68321040fa2ef61be081558ca3a0afd042689fb05970278923f10bec49dca2327251c9a954a632132417f014b0062aa115e0),
(0x46d347bc59b3a53846b895237e4b1,0x7bb8476007c644d30a0e83a401ad0456a26d00ab046632132417f0145781dfc0afd0),
(0x49426a2368920d366973489a3de2dbe0acea34c498538,0x77000f09227c824e31e0003e0b2c4162c4bb1225792524af88124607d7817582f860633203e8bbd86f820556396a90c9c8a3a0a39357e85f001cba61d7252a94b2023220ac1198c84c905dfc03cb03f79cb0062aa084d13f60b2e04f1247e217f013ec4a2bc0ee51),
(0x1351ab8d2ef1635ad5eb7c0b3cacecdf4a728d6,0x357077b009ec1e90214f36d90934c45dc0f8918ec08bf4266003ef145702a0c442a4c6c048f0bebc265a115e0),
(0x34791d55a7be059e4df51a6d19,0x13d82bb8d9546e5d0),
(0xd1a46d47aef826fab166ceb460a7228e3599ce052317c,0x43c0ee040452690082046500014f04480d8e004f6332d0),
(0x8daf1659e1bcde3317d,0x6d00041c152203571),
(0x1a348da69178b11d77c0b3c9beac59b3ad1829c9bccd66f19,0x1c617c8109b92bb844f637c909770bebc265a115e0),
(0xf166ce8951e38af2,0x7bb8476007c644d30),
(0x11b5e2d59d6ce8950de626c02a23da37e4b1,0xee0089f26900c78019620e1720de950746f960d6826d00cbb85f5e115e0),
(0x49468d13511b449069b34b9a44d1ef16df056751a624c,0x770044f9348063c00cb1058b12ec4895e49492be6018cc8bac007d1193928e4c3ae4f05079a887c49dec37ca07c48147415fa17c607d784cb42f8a113d19770ab0466321324177f032e0479607ef39600c5542f8e0e2317728c8c46252278923f10bf809f62515e090683ba0259011910),
(0x12509388d5be0,0x1dec0b4937a4081b0506e221504990b8101dd80bb12040898eccfb62dc5228e9ccb4a344210713ac901b462fe325118e98df342f760216065c0b88c4fde77b603c491f88654a2984126a1142885d24ee5196404644048a2fb129600c55424623129198c84c905fc0515e0bcb82dc8ad9616bf0),
(0x8daf167a06f851a4d5b12614e0e7117a,0x7368518862f422c50bcc323e49d8e2ef6076c0c578037e0ee80),
(0x46d34bbc59e78f4023ac4fb7c359c469123c498538,0x69801e2c8e0a51000295828644860342a529002a8886da0ee218b313f482f9e09c4352a946a066321324149689a2062800faf276c0c578037e0ee80),
(0x24691b4d2ef1635abcf1e80f3823ac4fb7c359c469123c8e224c,0xe7505d318a7cd9d6205d142a10db41450735b05a81134c071c201f227310aa8d43a2b1a18a704b4465302be1314293b588ebc4b0918838ccb46fa00ed8179c8c8342462268817d7906fc1dd0115e0),
(0x134f7c224d5a04df5a3b7bf,0x6e4844a08da824fb0),
(0xd2e8d126991d77c28d224791c40aa24d59e2d015e79be4adabe5e32538,0xd6e025709c14a49c2e690320890c06fa40b1a11ea0b9d40db86f0a102e89e2c82622b4924e21a95496fe0f191),
(0x24a2368920d2ef1635abcf1e80f3889f6f86b388d2,0x2c68050a476438838ccb46fa60ef607a40b6c85432252001b68530c020e297123ac94c0c1fb2525329288c74c6fa2114000360bebc837e070b19260c57820bc32c808c8848341dd0024518d40c8c4663213241),
(0x2369a3de2dbe1ace0930a719bf,0xceb015c95e70a59802c5077b0388862c614c318b3017185dee11d419600c55423502f6c26b1909145f62515e0),
(0x2369a5de2cf40df089312b737d8ce8955e377bf,0x1630a8500ee456fe11a218bd013ec03422e6d1),
(0x23511b4490f16df0d67049853868c45e84aa4b1,0x705036c0a4f82a2c621a1a3105f5819f62c62302e8a518458a0b492093923e49b402ac1177f03d341e14213117010d434110a0444098c84c905fc04a552964046441ac6424517d89194c9df831a817b6145781dec02c1028510db41b1c4e7513200df5416e451400),
(0x2368920d6bbe17aeb4626faf19148abcc056470,0x18c0813336a093ec043443573197992c0c3c206af2),
(0x26a2368920d2ef1635aef85eba24c29c34612b68d678cc6745224b0,0xb7206dc054b8017440c60b492bec022b818d80ed824b892524a2bc0f0a10988a954a59011910),
(0x27a91a84d446d1243c5b7c359c12614e1a3117a,0x705036c08ee408ea0d110a8b1858c58c4605d103182518553c4faf012b80b14169241272beb8a3e49b4037d90071839d4426e4d8e232008b041dec050a2174946a4624c0ac1162c0bbf81e9a036d07010d434110a04440bea84c6426482fe0252a94b2023220d6321228bec48ca64efc18d40bdb0a2bc0b722),
(0x1a5d1a313cdf08930e70cf84adc5eef7c28f,0x34c00f1647052880000b41432255218a0051891db02faf229004c641e7024301),
(0x2369a5de2cf5912614e1ab69598bd9bcc0524b1,0x283a000700de88bf4a3002db2078789fb05d6e23c122b513680627a2f541),
(0x11b4d22f1635ac4f22f66f3015b57d5af3be,0x1e0016be03fb90cbc197869202594834c0e6320f541),
(0x13d48d426a2368921e2dbe1ace234c498538,0xe0a0e6906900078465aa42b006d902dfc07444f48078c8a38c4bda37dd0675900109fc417dc04570330c98d817db02180aa888ba40ee217e905f682a1a0520044280db4088817d5072e99ff4d4aa4d63228510ba4a5dc32c808c8809145f6251a817b612b046632132417f01457816e44efe0)]
private def learned72 : Array (Nat × Nat) := #[
(0xf40569ef844ab3808df2be895f9bf,0x9460158c56186266391e12d404b8c31f70),
(0x24691b4490697347bc5b7c359c4698930a7228f,0x29f002e8b9d446da17df06758a15094506e55350e8934c058a0afd32c31807c89cc523708a7020e465a2329815f098a149dac475e25848c41c665a2ed810360bebc9e722f6c290683ba02462312918af01550659011910),
(0x11b4d1ef16df08a389639bf,0x1330092a0a69498d80e02172a9abf4c9a602c506b910024a2fc031312e30be4c0ca64efc18d40bdb0a2bc0da01),
(0x34b9a45e2c53978ca56c056738,0x34801e0a00e30098884dca5dc315e0),
(0x34691b449069778b1ad5e71be129ce6f9ab695b6af80a66f4af2,0x3fa0854041c8bb588ebc44a9307e18bf4abfc12b5026980b14227a320d077401550659011910),
(0x1e71be129c92c55e6255,0x1f08a704b44450a475e25848c41c665a32311),
(0x34bbc58d6a95b014cde95e66f2,0x19600c73054b8017440c6141d1),
(0x2369a44d1ef16df094e48f24b1cdf00ad5f77bf,0x71807549a40514e063800a14955604a933f8800ec120c23aa391b820e44b3a32ee17d8948c46252315e0),
(0x68d13511b44906973489a3de2dbe17ad94e451cf19258b56d2b68d6,0x37a002e012111a6841f8475e1bf301548683a37e3079a95f88115c0cc3263603ec4a252315e02aa0cb20232217e10),
(0xd1a26a2368920d2e691347bc5b7c359c29c8a39e324b1,0xfc03af08dc010724f35291b8a8e40c7813281bf38221406da04440bf083ec4a252331909920bf80a2bc0be0177f01550659011910),
(0x2369ad6281be17aeabcd5ef9bf,0x16a003dc125498aa8e9868f930),
(0x13511b4d2e69178b1ad5e70475df094e5e32af356bb56d2b602b,0x2aac09cc0c7010f08b48001c601d528a7020e4450a475e20b8012a4c1f877e501b803cd4afc408ae09770c578246225541),
(0xd1a26a2368920d2e691347bc5b7c359c12614e451cf19,0x1f8075e11b8020e49e6a5237151c818f018d857ea044280db4088817e90675912bc92924fe20bf403ec4a252331909920bf8098b02653277e0c6a05ed8515e077f01550659011910),
(0x12349ea46a13511b4490f16df0d6711a624c,0x15800e889e322a191471897b4683a37dd09d528bf485dc4d2024570330c98d8150d02e903c141e6a2eef15b481ba8086021f1255113d941dec2ee21bf585f802fbc12a5189e8942885d252ee17d894b202322132417f0146a05ed8523118948c57816e44f4d0),
(0x12513d48d446d1243c5b7c359c,0x17d806360038c00d8408923ae9ad24665a405d001d88a984db84906118f8b9d45dc60ef6043290f38de90293b26d90cd6c0aa4252005f388db4088814c300838a5c48eb2406d17ec9494ca4a231d31bf605f50249829841285144a45f9452c808c8809145f6252c018aa84c6426482fe0262c0994c9df831a817b61457816e44efe0),
(0x46d78b3d037c359d59c1ce11a4af2,0x1151069593bb0188c36d23162845781c04268817740194c9df831a81),
(0x69789e46744aa471258abcde30f1d,0x11a2069808a5c28400ef61),
(0x46d1241a5de2cf4089e6f86b3ab3812614e19f08d2,0x52b050c8c6884dd4075a2885145386fde0430155113b8851f2741d1bf701f6c5db0206c17d791a20437e115e0774046a066320dca17728a954a59011910),
(0x11b449068f78b6f86b3a53814791cc522af2,0x6338380862a20afd35a1159c4dcda346216311934c058a0653277e0c6a05ed84e2317728c8c4625227fd352a94b202322115e0),
(0x11b4490697347bc5b7c359d12614e11ec28f,0x14ac143231a2137501d688860310a28a70aa888fb637ef07710ba40d1f2741d1bf880c70697c2ed8178f811e440d82faf28d40ab0466320efe06e50dfc00ffa6a5529640464401f84e2317728c8c462522fb129920bf809ed8515e0),
(0x346bcf0e7028e5792c591628d6,0x28c03f4843b469b111f40ccc064a82c6c010a91f6c663213241),
(0x68d13511b4d2e68f78b11d77c224c29c23d851caf2,0x10d0097e68f718ac959b8a3b0512f1b37835e0150607bc24718b4c044f8314d09d513bd841e0432726420ad24d4726afd09940dfcc109a212723f60c97896cc24d306a788b1425dc31a817b612b046632132417f0145781dfc0a552),
(0x11b449069178b1ad77c2f5d9be94e1a30af3015c5f4052f19,0x5a48018c6fb00a971071816e4426e4357052a94b202322141d1),
(0x4d446d1241a5cd22f1635ac4f37c2f5dacecdf449853868c0a395e68d6,0x7890bee82c5819d644af27f105f700ba40ef61bfa822b8150628a310b59330c98d8091e110a92b0466320efe0),
(0x46d8ad9ad627959d59c356af3eb17,0x366012506ad8365e19e24c2402cb80),
(0x34689a88da24834b9a44d1ef16df0d674498538,0x19a80cbc25b4889f055444ef610dd0df040aac684d128e81fb06fee055122b5083c0864e4e90151c9884895fa17f60a0e8dfd02fe40e5d3bf801ff4c3ae4a552964046441582331909920bf8093702c58132993bf063502f6c277f003f09c462ee519188c4a45f62515e0),
(0x23511b4d2e691347bc588ebbe1ace94e55e4738,0x541835e04f784d2024718bc141a6021f1277b083c0ae806a91251c9884895fa021a1bf983974c3ae52a519770ab046632132417f013bf801f84fb122ce906fc5f5e0ee806a78ad98458a112f08ec0134c265a0e2317728c8c46252315e0),
(0x11a88da6973489a3de2c475df0d674a72af2,0x4de03c005b3043c125489ab60c0c62ef604719067406e061f116571a65c4d342f352bfc80bf4893e0f7c05b308b14227a31a9189304c905fc04dca107e13ec4a65a0e2317728c8c46252315e0),
(0x1a45e2cb3812614e55e67388be80adeb6f19,0xf0501210b480095e40e30389004dca5dc315e0),
(0x26a2369a5cd22f1635a91d6279138df0d6744985395799ce22fa8d6,0x11c617dd068500bf481c622ee269013c1403e245d2077b0dfec115c0a831776105ac99864c6c048f08854a27a2efe09770cc6401f84faf09968388c5dca315e0),
(0x26a2369a5cd2268f78b11d77c359d12614e55e6738,0xcb401210b66084e82ad833c49b35016d220f027480a8e4c42457fc010d0b974d582331909920bf809dfc00fc27d891674837e2faf09968388c5dca323118948c5781dd0141d1),
(0x23509a88da24878b6f86b3a24c,0x115c069a0636000b85d2061bd0121109d055b068e324cb8bcd4affa141d1bfd03ebc265a17f809528942885d24efe09640464426482fe0207e1388c5dca323118948bec4a2bc0b722)]
private def learned73 : Array (Nat × Nat) := #[
(0x8adef8568119f57ca56a2f8f7d,0x3c304de186d4d15660f52),
(0x24edf0d6766fa24d5a035759f0f7c,0x1f3822504932136a093ec168444302),
(0x1271a5d1a313c8a06f86b3a4b259e2d00d64af302ab56491f17b,0x5cc81384daa243c313828a82050966d301776114804420493226d91a0dc9e9013190),
(0x92849c46a,0xc52047191e844aa42e8804de1dffc91566357331d0bbd83002180003fe9b808463e27db152a93c004a3a732d27fc81b709970222310838a5c48eb2406d198183f64a65c125118e98dff813702e2316e50dfb418b026532be704c64246231a81992089146590112917b613f809f624efe077e0bb946322115e0bcb82dc88a1456cb0b5f82610651e2f881),
(0x1be0ace3c5d1a08d229c3ce0962958,0x27f419fc532b06410810846bc2d1f14f208f0c80725517277b81e0ce64011230916828505b78257e2652096804a40326c07a681d0c6738120b0),
(0x23792c4052f3f,0x11c400d89c8a4a54212570),
(0x19bf46811bd1605386ad8930962029,0x6bc11ac00d880dc063880ceb227014cac166829e4177b860101ac650ca0),
(0xcdfa340a704af,0x4f203bdc265652571),
(0x235ef82b38f1734794e1e7024c,0x778076858050c01825245fe00d63244e9432814f431d00988024b44c3e511c17638c7001fe62ffa176e8e0181fda47431),
(0x49446bdf05670a7115a,0x1cdc29d04ec91),
(0x49559ccdfdefde2e8d046922e049b15b25c2bc8d244b5,0xb6309c1b968caa2e514a192e8caa86606117f1),
(0x24a235d67337f7bf78b9a3d17024d8adace0970af2,0xb6308dd0046088ae5809016488a3ce4982ff317fd0bfb4a38012511),
(0x235d67337f7bf78b9a3d17024d8ad89296704b8,0x1fe0180a0),
(0x92849dbe0ace3c5cd1e538,0xc05844a0a3581264150a0e020300e09ed311b14a3c5f10380203a18863c5e9a13100),
(0x66fdeb268d46822c0a7224c8ad345eb7eb38,0x84c14fb7a6e9816c526051f026d684d10a36a121e1),
(0x11b737e8d023794e496aaf28ad6706b7eb3913500a5eb6f38,0x24dc0b8e42f036329a614a3882e2800d89bec808ba6a5c075d888ac49d234fb04f2081945fbe121e1564147c4a27804df1),
(0x11ac8db59ccdfbd651a046f29c92d55e44b18ad56fd67226a,0x36211c408ce8ca50a67e180e0648893c88fae088917eb8b854a2884ca40),
(0x8d646ddf05671eb268f29c89315e515a,0x8ba14f90a7d02b209260523b17c60ccfc513a380f0c0681cdc5c2a4ba207648ce7024160a7a18e804c4013c8206517ef844f009be30ca090f09d0c5fda49491),
(0x46ddf05671e2e68f46909316f4cf9579456e6fcb3925709b4d22697,0x1f5c2df8ecb000040dc0a6620089d2),
(0x46b236ef82b38f1734794e4498af2,0x1b100ef06044111231c4071402274a33a3294293304cfc236a3154150a060401292327618e0029e85fae29e410328bf7c227804df1865048784e862fed2),
(0x11b51a046f9bd12d56f4b392576706b7e02947b3d756fef38,0x171c18ca693724c290bc0d34c11c4118e086c4c368445d352e008ac49d222ef07910279040ca2fdf0),
(0x23591b77c159c78b9a3ca7224c,0x741006c429c631c403cb14a50b0260b8d0564147c4992224f223eb8222462884737144e9385499480ec917f1005f8d3ba2ff0292c060481fbe113c026f8c32824ec2a7a17eb8bfb4a43c27431),
(0x49446bace0935e6c917ce0d6fc9688f4,0x54c0060c5aa42781128618d7091da4915195b83f7c237e122c07891555c056c4fe42),
(0x23589366b6959adf92d11a8697,0x828122a52ce08df83c488a182e1e0),
(0x1eb28d0adfb4e5e700af,0x27482b20a58832a82),
(0x4d146809366b75bf59ca351e704b9,0x6480ac8148a893a484144ebb2967046fc1e2452530),
(0x1345eb28d0126cd6f3835bf59ca351a72f38,0x2e382e0cd8a24f09094583fbc80e204e9156413068b0300ffe1),
(0x92849dbe0ace3d64d1f37a126cd6d2b315a,0xfae014f0a8245aa445c7254c11ec8cf02234827c802fc855904324348a88828a56e12ce07ef846fc24580f122aab860640306381605348ac6ce4a60dad139b8d3841c2a4ec917c40cc401fda58020),
(0x11ad1e46928ad92d1e7426a,0xc5819b4cae248891),
(0x78b9a4a2b68d45bf3ce9ebb5bf,0x1aca0f9001360afc8407252b70),
(0x92849dbe0ace3c5cd1e692,0x16c60b2226b292ce45f4e0d8d139b860700a9e2c38256414adc23e24fdf08df83c48872652530aab84a90236a2a14008b8e0681f8c22c9193b0bcdc5fda521e157c8ca0c264218140c060269c6498318216dc0c9542620180207f98bfe84e862f881),
(0x49424edf05671e2e68f,0x21380ca411478c510303a12511c0a0487870180f8814d38e008249827431)]
private def learned74 : Array (Nat × Nat) := #[
(0x24a235d67337ef1734714e22b737b47912c6b7e26a,0x286093701feccc60331e05b18b97c4168455621af080e49dee0db81adb81218cd14725508e8038f08664088918c98a69c64982ff317fd0cbb85dc031ac0),
(0x24691af37e5388adabc96f4917,0x19c80ef702451c8301aea285824f6905c48b46116f0),
(0x91a46bcdfa3d44985382791bc9e3739d09c09ae2b8693,0xa05f694954550a6da73289830e09dee135b08e594c78890c67dd036b824a44dc20fe11),
(0x12348d79bf47a8930a704f28ad9bc9e36af29ce84e04d715c,0x1dee120c0672086ec42082d1f22898c974227841712c100940422de026c1c108252457aa30ca0),
(0x12511aeb388d19bdace95ecf3f,0x1e402084e1a031b00c7ca45a320c27cd84aa82640324c1),
(0x49446bdf05671e2e68e12614e26f715c,0x607c3044273719770bb8065c01103052a92868534e27401c0404b240236424419260bc186358074314a48bfc01ac650ca0),
(0x11acd1c5384793de9ab626a,0x4d101a28dc7848891),
(0x49446bcdfc5e8d1c538279456c2704b17bd356c4d668d,0x3ae829a8449029ba230c9a710c54a231f16bc8a360a39628eb189e0212446bc2d1f159a0a7b4e3a00ee01),
(0x92849dbe0ace3c5c498538,0x48a032f835d463b438260c1281b1417f200393c1203bdc3046056a25ea8a52463580f06196483fc01428211b26b19602025c0023629478be207004127617f98bfe84e862ee01c0f009106194124c1),
(0x11ac8db59ccdfbd64d1cd1757912c51e426a,0x18b41f6e0e28041a82b8850d02c91158f0be2c89e451d0055390cc8111231931),
(0x46bace66fdeb253968bd6fc4d6b38,0x14dd02130474026620be018f8136b42688521e1),
(0x11aeb38f5947a94e6b7e4b1135bce1160691,0x83506150ca6049d24b09196d8b2445a2e04f22),
(0x26891ad1a224c29cade9a2f9c1adf89ad672f7c79c1a34d60af6,0x93702ba187fc88ce322e10c08b688d1d62823296d81174d4b80ebb12748cd985854495a28c80c32823a0062e2),
(0x2b38f59468ade91ee8b8,0x2f8004386d932),
(0x4d1235d671eb28d112614e56f4d17ce0d6fc96226b59cbdf1e7068d,0x1cc0be006be120d4e530221e0c1603978418e582b028d160a80c5c51d009770c32815f22b910),
(0x48d26891af7c159c7aca3444985398ad2bc84d6f38,0x40809f4c74a64e9209d98ecc8c5e512b1427135d46662382d089e0137c61940e1528df03ac4086c52650c1481cdc5d922ba203a18863c5e9a09491),
(0x125093b7c159c78b89322b4af2,0x5580106a6a27194c098b88e16421e0ab4004a89aea0d761ab20c77063c42f861c17060a43050052314a48be20534e3802093b0cbb85dc0381e077f8b6ac49be3827086501d0c5744073717648c6f81d62124c1),
(0x23591b77c159c78b9a38498d17adfad655e626a,0xf1a044e018b4a1e00fb706be032c8571a4af917ea121a050466ff115138be2c8c5c44be255390cc82326274317700c3281fe049dd1),
(0x26891ac8dbbe04688931a2f5bf2582ce55ef37c1359a35e70f5d,0x10f204758a08c94b8022b15c6813a4668450ca0),
(0x268d671eb28d11262de9a2e26b346a2d26b68f7,0x1bcc0be0115308398e6cc2d7c294c08878305810ca0),
(0x9a246b236ef82b38f5946889316f4d17adfad64960b3957bcdf04d668d,0x47881046583115c683978b0640af917f8898b8897c40643),
(0x24692d6b7eb393463ce1e6cf5d,0xa45009d8a09449d22b812),
(0xd5d59ccdf893097297a68b92c167226b7ae124566ccf6,0x14ae080625729b9a8d94c136407db84a6003484de6035d82f805cbc20643),
(0x48d1241abb7c159c7aca3444984b968bd6fd5e64b059c89acd18f382489bc96b68b5,0x20097181ef85aaa092e15c994710123623a916ac10a648ece4d7b0aae047c418241835040e905b8027666a6289e03bfc5b562743157c8e0d0172210ca0),
(0xdf012d4972af33464d6deb88b4,0x155c06be01aec548a4ff80),
(0x49446bdf05671eb28d112612e5a2f5bf3492bcc960b391359a31e708f2,0x1688306c27fa21ff88d045bc8113d14d388190f06e183409260abe4572210ca0),
(0x248cdfbc5c92a97a135a4e66b6f5c0251241eb6029,0x165e0795242f8a1d89f6e2e6a04030295c598a69f92),
(0x48d1241abab399bf78b89312f4d1757989acd18b1d49cbce1eb8b369bf0128920cf6,0x8a701bfccb446767394c0b56066c8a1812c1c80690905666bb05f0089106194125807f812be4572212761),
(0x9ad27204a24733dd26c029,0x8e2035f8972669f92),
(0x2469abab38d17adfabcd67268c58ecd6d66d380bf095e805026e,0x2e1c0e9c654a337f8afb45f84314e125889688c6c2476739718356066c8a1812),
(0x12511af7c159c78ba3444984b968bd6fcd24af31359a3163af38,0x400299297181d9c8f7c2d5502d1024b85e202eee13cc9e0f03076087626bd8557023e2183a09140cb785e101838040e905b802766e273353160dc30680af915c883790227a29a7193b0891061940eff16d58c93064b000bf111b8c4f00e862ff02),
(0x48d79d6706b7eaf745ccdf916af5d,0x62003dc129b183a0971a0bf21)]
private def learned75 : Array (Nat × Nat) := #[
(0x37c024c579bce5eb857b,0x44e03cf421e012980),
(0x246d6715ee8b99bf567eb42cf6,0xa6c0677127782be457c0313e1),
(0x91a6aeace12552f4d17adfabcd67226b3462c7527337e9c012384dc8b52bd56859ef35b,0x3078183b033b8a1d88d4c416e0),
(0x92849dbe0ace3c5c49915a,0xa940b87097182f5cc060526b157c8610430800cee179e91bfc4e462fc2187e845384b446767338b1e0fc307c0bed125888d849ab023a927fc143cc6528357338ee0ca2462a8383d005f8a138846e38330c1801740a57a127c04ee8bfc0a4b0182f07d404510a37c115b139b8b85499480ba2075883b245f102de4089e8a69c7004127617700e07804882eff16d58c9305fbe113c026f8e09c219407431),
(0x78b92d5e7515b9bf1a49e7cd1645a0965ebb5bf,0x12e304a900cdc4a02261b21360afc84072491f26be14a605c6852e51),
(0x49424edf05671e2e24c,0xf20bd513628363457f207370c21830a8906a5298110f022240c5c49fd295b80bcc463e4e8416ba8016c9292356803cb0c77063c42f86199f846d462a8309c550a0045c70840fdf089e0137c643c38270865049305f10380203a18cbb85dc0381e0),
(0x91a46bace66fdeb268e126abcab7e26a,0x6080174434dd092e8c7c000da317f1929932444cda04f228c5095c491122aa729770bb805296428f39288948c570c51d31),
(0x12511af7c159c7aca34449b35b57956fc4d715a,0x20404bc606736f31a1d89cbc329814541a454971a448118df8289c563c306a3385919b4a5de12530c14853a0e9c20ba203a1890c49aea094b29288b8204682252315c31474c649832ee1),
(0x92b37e8d18ad94e0970d17,0x9ba077b82710df36506a2),
(0x91a46bcdfbc5d5e4692adfc56ca70b3e,0x26c0c10000e4a4ba32aa1),
(0x24a235e6fde2e24d57956fe2b6b38,0x46e816c641042a8e0e120243c0a1418da83fcc5ff4228f36ba8252ca4a2324c1),
(0x49446bdf05671e2e68e126bcd95e55bf,0x1f5038a84b8c16402c5d319b8ad3097e42b8122808b5585cbc461b21360b79893fa4039294c0bf7c231432b702408c8b01e24470b2ab4047886aae1154133694bbc1428062e292984990309201171c23061140e86327619770bb8055f2228f36ba8252ca4a2234112918ae18a3a6324c1),
(0x49446bcdf9a3849aaf28adb56dab337b,0x24ba0104346c09750063e4c2825350e11c225049ed38d60487824c82ee016ba8252ca4a2324c1),
(0x24a235ef82b38f173470935e6caf2,0x363416724fdf003c88c7c9e24462e2ab40477063c4355708da8a85030960aa9036283b2417f207370c25035d41e9a074317700a52ca4a2324c1),
(0x1256f826b6af35bf4d70af42d54798120da6f1d,0x33607750183063d220d9043b08204056e034e3),
(0x9288d7be078b9a3a6b6af325a22e56fd35c2bd0b5673c26a,0x73e82dc0cef2327e08db043f4309a03a923ee1471825bc31c410240222494a2319316f2019b4a5dc2ee01),
(0x92b7c08f59adabccd208d35bf4d70af48f2,0x19c0102087621a71b8204ff443411),
(0x24a235ef826b735c2bd4e791faf1c,0x5b8017d01cfa087623bc8c7a4236c10fd0),
(0x24a1276f82b38f17,0xa103fe0413411c417750237ca3d22876115b861400fb852de1c278613818ba4b5724ba017e8253032ce045419690522a448118df848b01e244f8b25138c1a8ce6e270b25d103b244cda52ef022b9427024a6126407f81613015f232830990846084f84275928e98e11025dc2ee01c0f03fcc5ff42f8814d38e008249827431),
(0x24a235d67337ef1657956fd6f4691,0x27f826be4416076088e70dba402991374882f0a6ac445928d6048b429dc54ed070d1197cc02a6c62396d9127c5a2e0399089e8c82c25dc315e008383dd09dee119308ed0a16063a044d306a78bbd822cc12c01908016206462326621628269c64982efc1),
(0x3c5892a26b9bfa5e8a7317e9bd6704052058,0x8bf03984921266c030318a1c048ea471337351b1c0235231260),
(0x12511aeb399bf78b2bcab7e4b9,0x21c00e2666c012a10398462fc2ae837db8e14c093e0e1a27be00dc0e5b6121e12fe1822415d23852077f8c4f01b56313d18f4846440704319308ed0c74089a60ef608b304b006420022b22c40c8c464cc4efc14d38c9305f6422c50),
(0x12612c5ef44b8,0x94c1b3c4d1f2),
(0x9288d7be0ace3c58498af2,0x4848018c5cd46475224f831c0085e2fb7094c03954134a0116211598dc0243c201500038a2f40d8a0bf9077f8e1505b563855008713bd822cc085818ed0c64c1dee12c018e81484024cc4fb210838134c1a9e22c5089e8a69c6498274310c78bd34235231260),
(0x3c595e602902611c5e32538,0x5728018c11f22b492),
(0x9288d7be0ace3c584995bf1352de9670538,0x53cc00c614f0147c8ad249c6e210e23108d6dc235815b507850bf10245a14ed07d401a28c90c680d34488b8689a982704146c1968c843849ed33a18863c5e9a0ee519770af805dfc10ca09238e15824982e3c27f68c57824aa11931),
(0x49446bdf05671e2c24cadf89a96f4b38,0x15081cc222ee0608186f40208717e170d13bd804844dad056e831ccc6e061f1190f0e1600b102f7113a18bbf057c02efe0a0e8e1582326233209940b8f09fda315e0),
(0x23589208db59ccdfbc5896b5bf1352de967257b,0xa12073081abc62fc2e1a274f11ec0d1b06985241193c6848ba6ebb11158818c4b10247529188b1c01e7a2fb7094c046441df831a9189302f805dfc11931199038f09fda315e06b18bbd81f0632af0),
(0x15e6f192bd5f833824b1,0x8bf03984801262d53),
(0x24a235d671e2c4b5579d6fc4d4b7a59cbc64af48f2,0x1cc2117e15091b5c8c0c62ae53c2d8386891b06823222e9a9701d762588191889e58d1222ae901a08bbf065dc31931199038f09fda315e0),
(0x24a235ef82b38f1612656fc4d4b7a,0x15c41386268312c401a145d7648233c1603530a4b6185c0c2d03bd81f0632af0c2c83790134e324c13a18bbf055822efe090583f8465dc315e08650615824aa11931),
(0x12511af7c159c78b0932b7e26a,0x245a0e1a2a78c22146b6a05d43626104109c92525d089e1617424aa0e3c28c98a69c6498320b03a18bfb462bc10ca0)]
private def learned76 : Array (Nat × Nat) := #[
(0x3c58498af31359245e32538,0x3202ba411f220892),
(0xcdfbd6d1615bf135ace0d1a539,0x213036b429ba721e1),
(0x235e6fde2c24c57989aca70491,0xae902430c60c65801166177b0e17c65dc315e0),
(0x12511af37ef167ad89315e75bf135ade967068d,0x8700e0849ed3c3086180248e324c1),
(0x9288d759ccdfbc584995bf5bd2ce0d1937b7bd1240960f19,0xc60cc535a490a940d5e244a260f134604da20e1a0a78594d8cd0a14ef06f20451c5df82be0177f0487811b431ac011b8c9304f3251260),
(0x125093b7c159c12656fd6f4b38,0x44d422cc35b5277b0e18c063e4c0a02b50e184243c124f0121086ec8c6c586207c409d0c57c02ac1177f0482c248e385609260e17830a218020),
(0x235bc58923139,0x15d207961980848c425dc315e0),
(0x11aeb38f1625ad6fc4d6b7a59cbc64d1a491,0xe1a07309a360e2fc2d7922fe19584c54a4ae919170345c91d62823296d81174d4b80ebb12c40e194224c0efc19770bfb462bc0d631),
(0x9288d759c78b0932b7e26b5bd2ce5e3268d,0x66e0a8a297192e349d764952010f0208cc9fe382c025791c108c12586603171493062bc0be015608c82c1bb65335189f0bbf82194004a18ca048341dd00efc1),
(0x92849dbe0ace0932b7eb7a,0x68c011284da20e1a0188194d8d230268502e892160a5283236091881620027660e8211b8bfe0b0ce0ef607c18cabc30c8004a18ca049305bc8074318a38c4981df8320d07740617830a218020),
(0x49424edf056704995bf,0x3bd8011a716600318cb00598a72290152817445c064885070d048b4498c65f700820b3340f3247042626161841c9244df292e83c54627858680c2f049305bc80743189302b045dfc120b08650615830a218020),
(0x11af37ed5b6ac9a351aeb38,0x46c027b4e4ba321e008218dc04ba813281),
(0x24691af7c19bfbdf8b44d1c4b56aeb56dab226a,0x3c680c5a478917db81f8856e0113b0515821a04cfa4bd5246c001e44e82313c03171392470d4127e071e10cc8232629a71),
(0x9288d79bf78b09315e6d5b6ac89ad67068d,0x12db01a80909822fc2dad06399c87870c222a6118f8e1a862bc0f711),
(0x91a4d112466fe2c2f5b6ae89acd1937b4bd2c5d77e470,0x122d03688cd5850060d1824e80183c583c280602e891abc9512121e0),
(0x125093b7c159c1262ce16f4f19,0x122d03688cd5850060d1822ee8183c4894262a015293314952e006305a4961b40e9214ef07c40b790228e2be01a0e895a84c6c524715608bbf8241607992c3084878224c0eff16d58b67851b431ac01b80c768446e386c0c35843281fda315e08c88063c55520f4d036282fe430d218560c2881d0c7004124c1),
(0x91bbe0ace4ded1aef18,0x113508b30d6d49dec27431),
(0x49424edf05670498b38,0xcc5003180a940bee008d2701949741e2a386e1c3780c7c8f324c0a0c308487806e0244018ed0e1b01f1031260c2b061ac155206c505fc861a421940fed18af0464430a2018f17a681d0c7004124c1),
(0x8d79bf78b09315e626b59c9a349228b9,0x2ba400c86ae820048c5f806a05298175d90878104678650),
(0x19bf368abcc4d6539346c4e0dac4b1,0x12117e094c08d40961232db191710a9451d6312c0),
(0x8d79bf78b09315e6d5b135ace4d1a491,0x35008bf0a970cac268eb057488a9400c861a42c39035e451b058710c32844981fda315e06b18c4f01c9230ca0),
(0x9288d7be0ace3c58498f5d6ad89ad67268d,0x8f509719046451b20c0033f10ca60627604bd210f0208cccfa4bd52c16008f449fe27042c39818b8a498218f17a68457817c02ac1177f0482c30ac0fdf089e03924619407431),
(0x3c584d697a78d81600a8029,0xc60909223a939a8e35231260),
(0x46b35766fde2cd5d135ace4a7297a479cdf9678491,0xa68085e42a5224f8e1d4245c0c70058483edc25300ae808bf00d40b0ca11260),
(0xcdfbc584d65394bd4df805257b,0x117e01a8161d4e4622c70079e8bedc253011910),
(0x48d12466fde2c4957aeb56c4d65394bd2bdd16a04a9bf24e4920029,0x48c406a0129408bf0974448666040205508f704e2c787700318a7e4998a71260),
(0x91bbe0cdfc5855e668c9bf22f44b3138,0x10b0001323a492ae0558e717e097180d40964c52981),
(0x24a1276f82b3824c,0x97180c40558e06d113a482160a46c187901ee09c58e530242f068c10a680c1e244a11529127c70f007992c3b021c48fc4313b033e919084276616e0574888dc5ff046e6131b161d01dfe313c06d58b9245ac638700c3582aa40d8a0bf9034a061a4248e3856086503790227a29a7192609d0c431e2f4d08a38c4981fda315e0c01047a4232218510),
(0x11aeaf59bf346a35d670d5b,0x30d408850),
(0x12511aeb399bfbdfbc5849a26a59c56fc9224b5,0xa798064080c6068a33108995cd6924c10371b13530645a11ac0785095c45b702ef6059a0ab40a9da068318b303bdc29ba0707192e8cc9c6554206d18bf8bbf057c02ac1177f02e18a3a6294b29260841c64a22fa8070d161ec1c784fed18af0464c641608911),
(0x91a46b48a89a96704b4,0x2b8846e81a9c44572),
(0x12511af7c159c78b09344d4b38,0xc16027b4ce0854dd092e8e1f040da317f1c3e82fe44d8a387b03a18863c5e9a0be015608bbf824160fe119770a52ca4a2324c18c98b8f09fda315e0)]
private def learned77 : Array (Nat × Nat) := #[
(0x9288d7be0ace3c5849a26a,0x5b8028ac17f21298159c91a14c90231bf0599807240a02268326a6115c48cda4d4e23171494c24c8187e093f038f0a326274318c883b945df82fed15f00bbf81fc232ee18af02e18a3a6324c1),
(0x4959bf4689a391a624d579d6fca708d6,0x3bd81820516602c80cb0062fe275d37cd94bbc863e2bdd2),
(0x24a235d67337ef16126ace2b7e53845c6705e324b5,0x2a78195c9cc24190020e1923c4d146d522574853800112468c30c189c1056c62d993c160968c982067071a7884c0c22fe29a717728bbf055822efe09058474c6b6e188000838a9a85dd00fed18af0252ca4a2324c1916844a0a35814ed0),
(0x24a235ef82b38f16126ace0d1b5bf,0x574835b48cda44572c40856d429da0e1a2c3d8620013da7860090581d0c65dc2a6a177403fb462bc0be0177f02e18a3a6294b29260841c64a2387f0),
(0x19bf4689a391a624d247abe62fc538,0x53d41b20241c23218a3e89cce475d34e21c5fc660612ef2),
(0x19bf4689a391a624d4582bcd67048f,0x117e01a8131cce5b6321e1c4183040ddec0b3418b303bdc2580206d18bf8be6ca5de4f711),
(0x12511af7c159c78b093567068d,0x36282fe430f61882090580c7cb108010714a59494464982a6a177403fb462bc07431),
(0x9288d7be0ace3c5849ab38,0x23e011b8c4a0a4ba31ac08bf8890848ae263622200e2140e862be0177f0252ca4a2324c1),
(0x235e6fe2bacf65799a355eeb3b58dd6fe73e8b9,0xafa04c0845f815144c5d303a12e349d3868233),
(0x235d67337e8d18aeb3d892a8d3126abccd1a6d747babdd272b3b58dbce9ab75bf,0x25e802a89e12204017f792ccc80c0113c22c40e0b0a282388700250ab04641612e51),
(0x8d79bf24a89acd1a8d736ba3dd676f3a9dfbd75aba8b9,0x12e30133823d44b3e211915b813000d45604bd294c0ace4843c08233),
(0x46bdf056711a315d67b12551a624d57989acd1a8d736ba3dd5ee93959dac6de74d5b,0xf09025e93fbc8154492600200967c5666513c2c161622417f206940c4401f885f5a217d20b98063c5e9a0ac1190583bfc4b1c27431),
(0x125093b7c159c,0x3fbc00c00f0922c40e0b0a282388700250afe44d8a2e1a2c4504b9464040bca127f887241bd04f0c13821155063ac14ea52e892ba4463e4ff8177b047180cda52ef022b93e0c64a6126409578621830fe010714a592e18a4a231d31c3d02b0457c02a6a1964047a41fda32ee177f03bf05dd0119108af0449830a207431905849305bc818020),
(0x11ac8dbbe0acee6fde2e8b059c12c44d48d1,0xa8402ee01d28ab7402522081190f0b8a006764dc612b502b884d6a69cf161c13200639a0aa7219901218dfda32ee18da8076c825444f224448ba105fe012761),
(0x2b3b9bf8ad2ce19ec8d0,0xa7f0495c09d22c800564124c08e3c31b50),
(0x11aeb3b9bf8ad1a34498b38248a3d44d6f5b,0x237414d5008214c781918248619550618003b22c80038f0c740040632550),
(0x48d235ef82b3b9bf78b9a34498b38,0x3b20020400b643a53b950ccb465b6242606d6848784ad409cf1c470623065dc388d0304884a89292299029a213fc0236a126d14d38c9d857d631d00),
(0x1be0ace92d5672f1d79c4672afcd1a,0x8ba03a510948820446764dc61),
(0x24a235ef82b3af178ad22c0498b399be23d44d4af2,0x43941f18093017f692a9c4e1626b52c480451092a00a7d0bb50273c639a029f35a591218cf2c64f224448ba104254494910ed9379024ec30ca0),
(0x567737e4b559cabcc96157e0149bc9a3537f,0x29340676265120949ab94c8ba6a5c0),
(0x11af7c159dcdfbc5c96ab3945a23d44d4af3014a34e6b2491,0xae5032c821443120839411a8115b871241231135a99e58c9e4488918b38cb7811223276192c04af41b6a29dd1),
(0x49446bdf0567737ef1734689304d48d1,0x32c1b0267bb26f00c61822fc2e2a35a613110cc2e2e9c3411999145ed643412c4983f50a66a2aa7219903fc45fda24be28ad8880c64aa062e22a894960312210e7093203388a1940fcd0c478493063a00beb1),
(0x24a235ef82b3b9bf78b9a3449826a,0x15b809b42a5c342894394e28849500bb5026408f2c68891526924c05fae2f3717998bca431280db517f104af413ba32580c488379024ec2beb18e803388a1940fcd087384990311e124c1),
(0x11af7c159d7ac9a3496ab399be2de95e48d17ad55f805137f,0x181091701a1c5aa00d6626c9962401046429f396d83aec62a80d6310ed904a8a3a00fed1),
(0x1253d651a268e7ad00a04a88d2,0x245c0d5000c08b0488d0e270b1),
(0x49446bdf0567737ef1734689315e48d1,0x88003268cb8c02522081116700cec9b8c3890302b1e25c106671e10412919c8546c039412b70e258125c2b3b14758a20c5aa86a7d04e78d8481fa84ff117f689c7864ec24be28ad8b3889f9a062e289e03924711e10ca0c4a8076c9292212a28e801e3c62220203192a82fac534e324c1),
(0x2b3b9bf7ac89304d68d0,0x12600c8017c60c95c513a2ee00),
(0x49559dcdfbd64d1a24c59c89acd1caf39acbd689608d2,0x2b70136854b8685124758060403484d500609136448d0e270b17840c328313200643),
(0x235ef82b3b9bf78b9a3496ab395799a411a737f,0x526862408ff44d9126b31bdac10464ebb18aa044f01c9232bd0),
(0x11af7c159dcdf9a3516c4b559ca3455e757e3482d69a34f1b,0x82308f108d383120608113fd137185c544a4d2),
(0x12511af7c159dcdfbc5cd1a24c,0x6581eec9b026b4c26221ba70d0466f6b26f00b64462fc389c077180158d676250911ca095b87136189a003219544a57a12580b0903f50a66a389817f88bfb471321895031713388b11e10ca09260bf3424ec24be28ad8880c64aa0beb1),
(0x24aacee6fda7068e12a94d91ae8d2,0x643010b99b308adc32db130f84bcc54d4470b1)]
private def learned78 : Array (Nat × Nat) := #[
(0x24a235ef82b3b9bf78b9a366b2b38,0x28f81a28cade49a108b782b40a5b6441c21d2884a44102233b2643897c063e0118a1c4f0198842d62c3826400c7845f7627072955081b443d26104322b8c6e8a38a0fed11a08affc711a0e841147990c483b6534427f8046d424da324c138f0c9d863a00203192a82fac64a2389d0),
(0x9288d759dcdfc568d1a24d79b2ce51a2f5b,0xda014f86e8c322891c1052f471cf058f1b7a05e8a4fdb16da85848590011d0038594bbc1a04266d29770c94c249e12650),
(0x49559dcdfbd65160b5945b0935e6c4b4348234d1eeaf2,0x333011306d81397181df842522b20219d90158c0746c38256f9185c656e048118df848b0034401b711a08ba1043b653210),
(0x49424eacee6fde2e68d25b22d15e68f3,0x360401962de018bf09eec9c54634735a613110cc2e2360274e1a08cc824464517b594b7863a004be28ad8880c64aa0beb1c0104cd465060f881),
(0x24a127567737ef1734689356728d1,0x740b20130b8ad30a37e004710d103644868238a20c50826847140070b233694bbc25dc327618e8012f8a506132108ad8880c64aa0beb17c40c94c0c5c58020),
(0x49424edf066fde2e68d,0x77e02e394c24468e67c4130b89d1c637e0324160d024c06c240f7615348ac6cddc018a3092984990313e0fd4294184c84313a115b11018c9541f10380207e6849d857d6388b0),
(0x48d235e6fde2f15a3460930de557e8ae22dde36538,0x182105ff846b01e0c316f274b085c457da220306c59456c073872e008c984bb85dc033101),
(0x48dacee6fcd18b389acdf84a72255,0x2fb41c186b1022b709508a3c231400),
(0x91a46bacee6fde2e68c1262ce237ef1b,0x10e00713336009508074a249f03fd13df01a2e58a6090f0e2940252233b261c144f4632612ee17700cc40448830ca04c8146d40be031f009988afac62ce2da014d38cb780c12294918e6800e48e3c2af2064588bd05900320c0317935d45fe012761),
(0x48d235ef82b3b9bf78b9a30498b38,0x1e382fb45fb42d8b210680e70e5c012db268b80d405b22117e1c538322c410222f416438b200407251cd096f018bca418060916ba8a52463e00ff007b889c7864ec319309988cbb85dc033101),
(0xacee6fe6f8f5b,0x44f82c244f8d0),
(0x48ddf0567737ef173460931672af2,0xe0c08f08afb45a2e0bc213fd00ecc7120835022b70aea0e39a09902918884ece5bc062f290603e18a256260916ba8a52464ec319309988cbb85dc033101c5483388a1940fcd0),
(0x246d67737e68c25aace6afd37f,0x4bd05ea904a4dcee445d309d8bf7c22780e491),
(0x91b59dcdf9a3096ab5979d4efeafc4ae37aacdcde5359,0x13a612e31249004a4525c24bd20d89236417aa51c40066939dc9ff0085105570b22c567625091),
(0x48dacee6fcd184b55acbcea77f57e2571bd566f359,0x4d1c31582aae1),
(0x1235eb268c579d60163b358bf0ce719eeb3a,0x2a502e1c25c60bd7307f81c8c57da2fc2187e84538542023053),
(0x91bbe0cdfbd64d184b525cabceb0157e2572c74deb358,0x2ce04970cb8c436248d9037684710019a534707fc01c58b15c155c089f006c080604990059284c440fc4313b033e908dc62780fcd0),
(0x24691af7c159dcdfbc5cd1824c,0xcdc00ea253631b0901d014682c8b176f8c5f85ac424da3c568e2bc2a52056e1c5581998909c51be07f101768657a127c092c062a80fc4313b033e908dc5fbe113c07068b92464ca18a8086503f340e3c32761),
(0x24a1276f8337ef17,0x30681aa031bf27fc0185c08ae4c8b2929815d49b6a2ff02990818d89aea515b14a59049064a231d31c580629017d6327619260be207004188b0),
(0x125093b7c19bf,0xe36077b01c601f062812253e1894849c84ccd13821388c63061141108210b1455d2257f2411925e8d0b0121012430bf6c656e32ac089a84b00264e0ac115350900c0fde0fed19770bbf81dd00ee518af062c41f9a131104d38e0082498388b0),
(0x46b236ef81b3a8b05794df62b4b171263d6d5ec6b5abe1a44d1c26a,0x11c5021b0d3540264331e01da11a28c29e22ee0714025a459f40451258f1a1205b540aa7266410cc81292218f1),
(0x9288d79be8cebc5cd1af388ad0930962f5b45adefcd2226b,0x4ee0e4b221b145bc238a0bff14949cc780d1474f6421304740040632550),
(0x9208dbbe0acebc5cd1b37d8ad2c5c4988f635adefce7026a34789b4098af8,0x1fec263c0b0800a78bfd405dc12b512f405c9257fe144f0),
(0x24a235ef82b3b9be78b9a3567024c7ada2d4e70691,0x172402f411f5c85dc214f09958a790620018b5092f8016c562211f025208c7001fda58b31c5a03790227a29a7192608f2c1c2e294910ec88d045d08281e10c78c69850c862031b9380a7c43b64ff008e800600236a12550),
(0x12511af7c159dcdf3c5cd1ab3823a8931eb68b5,0x4cac1b96005b191f0c7c088a2066039ab0941c15de2e4b221b1347c53da716f08e2853d917fe242601798a224316c0aee10c78caa8634c210434321ba1044063727014f8876ca3a0018008da8495412922ff00),
(0x8d646ddf03675160b385794df62b4b171263d6d5ec691abe09a8d2e68e,0x6d502a4cd99058b34),
(0x1be04cebc5d67137d8ad2c5c4997bf1351a5da2e6b4,0xa783e44663c21ee03fd897a01610177529998497c00b631f02),
(0x23589208dbbe0acea675b3af17346ace26fa24c7ada3d92b469339c1a46af826a,0x9958053c53c822ee0880017a0316a17249c5c8497c00b62b1108f81290463800fed2c5c024cc627a31d001018dc9c236a1255070b8a5245fe0018f1),
(0x9288d7be0acee6f9e2e68d59c11d4498f5b,0x53e01dc010f719770345ce65a131e14948e2e8031e2fa6198681b84063a0f3515ff838fc472c4dad28dd062dc03b221a726f20269c6498221601e582e4424ec3167144888d045d0822031b9380a7c43b64ff008e800600236a12550),
(0x8d6d9d7acace1eb557c13689500a8691,0xa9306d500bb8d9904332049988f945a2e24f229770bfb4526013442),
(0x49446bdf0567737cf17346ace08ea24c,0x199a042634d08a2243178014f00c78ccb41c50064e32b502b88539e38bb04a48a69c649823cb093b0ba10453e21db27f804740030011b50),
(0x92a33ab3829c3df0d1c8d2,0x48f81b9651f024e21a9a88e162ee01)]
private def learned79 : Array (Nat × Nat) := #[
(0x49424edf03c5cd1ab38,0x1dd81222335621f99198059f407d4222892d1c163c78be058b0a6849316468a22c5009dc1c964aed2696145bc15a0418f199694aa8634c206d10821a190c8ae31ba28e28483857fe228f39288e2f4040624d01b9382244453e234110ed93a105fe011b509260ca3c5f102de40c4580600079618b2093b0c74024aa18020),
(0x11af7c0f1759c92d4d2337d,0x3e980b9a618f017783388e54c12170),
(0x12511af7c159dcdf3c5d67224c47912c5eb6691,0xb9d800206ef8e5e823eb906c4a3881294244e929e85dc010f71977046744f2c533f081982d2c01e638c006f20485c0aa82d63150d0c328134e324c1),
(0x6f82b3af1759c89326b737d,0x8ba0114400b6431d399504c345f4c418f06711dc9c254c10ca0),
(0x9288d7be0acee6f9e2e68d59c89315e4f5b,0x971800a40cee2cfa0424091448cb8421e0ab21477063c42ee0144e9ccfc22a8303305a5803cc718408890c6080e5c9c2e324c11e584c0815c21217086503a1063a009491),
(0x49446bdf0567737cf1759c89311e4f5a8ad0131e72691,0xb9d800206ef8e5e820d89471021ca1294244e929e852602f290770043dc65dc079626f2015505ac62a1a18650269c6498333f0),
(0x49446bdf0567737cf17346ace4498af2,0x677040914b8c81cc6394246c8333c8fc4250619688c4ec0cb8421e033e920cc63b831e217f88bb80513a68890c6204cfc22a8229f06711063c4c9c6a7d04e78a5b8b186094910ed93a106498218001e5847400c5c44be27068c99424ec30ca0),
(0x8d6248236ef82b3b9be78b9a3567224c57b92baf7ef5b,0x177c02f411f5c911221b1244e947101dc010f718ef92e9423c44645240b82fdc56884c7215a58308c072e53020570818b89c92255416b18a86859c450ca0),
(0x235c675b3af179be09a91e4f38,0xa9008a20332097ca2fed14508bcdc050e629f2),
(0x9288d7be0acee6f9e2eb391262bcdeb4691,0x1e6e046a29770205c8f2c58c42c638496c40c8418001e58392464b00a3d26711063c64b810ca0),
(0x92849dbe078b9a34498f38,0x10f049f8a5c620f7140e9236411d20ebb21bb89970904a48233209130280c8a2f6b296f0a1984e6e2d9117ee04468050e629f24c813e20430003cb0601849d84c5c4ce2286506320318c018f192e03f8824b009dd14d38c9305bc818c50c5f862c8311618020),
(0x24691af7c119d6cebc5d1688b625aabccd2026a,0x3dc11d2127e041293f700e6e246a24279c6205990467d29690c7008c8a2f6b278402224831e325c0),
(0x49424edf03c5cd1a24c,0x2b680d266ccf39719191451b20d9113f109418561c32d11235144ec0cb8421e0411999f4a3b831e217f88bb80513a78ca0c6486320318c018f17f10277464b812580c62843281bc809a719260e22c030003cb0c59018b8897c4e0d1932862fc24ec38020),
(0x6f82b3b19d78ba3d0d24f38,0x17fe172707f200a7c5e6e32ee0),
(0x92b7c159d8cebc5c49a4b447a4d6d1a8692,0x725808c8919a520903f10affc5330313b0819846fc249c40f31aab84a9863f838cc0),
(0x49424edf03c5cd1a8f4,0x4f782c200bd011aa093705ddf24d02f07049810a7c45de41d328e783068aaae31b204598c938472c4a4115ab8863c48d40a3d292e00a3c542231440c6682c6cd4f42f371770043dc505a52ee0c010622c03000216024e8e2c824a23253094184c8431960e0d1932862fc24ec2f881),
(0x9288d7be06ced5e967224d3482bc892337d8ad245deb77bf,0x1bdc036806810a9f0d1764fef20500244447e64cfa048c91f5088a24b4708350cbbc1dc02b1b28f983dd81bc8126509288c94c249c213c1),
(0x12511af7c159d8ceb6773c0f3a78b9a3567224d3481a495e4f38,0x97783b8060d44b1b2228829a42490231d30b6115fce61a2faa280c83e98862a027b00c78633c1056239724d090688a49c2bff15ab884f06e4e029f193b0ce701f3c325300ed90d045d0831d00),
(0x49446bdf0567633ad9d2581a415e449179cadf04b315a7bf245da78f5b,0x1b68122232e301f99128c59f407d4222892d1c2ac84ee011c98a3341c964a5b26118c9305bc812a40),
(0x12511af7c159d8ceb6773c0f3a78b9a3567224d79b1a40d24af2,0x694048a99b54c36e29a11c68848240fc42bff19688a630a276103302408c6fc249c40f31aab84a9863f838d0041988d0443b64e8418e80499424a232530),
(0x24a235ef81b3af17346ace449a6908ad5efd22f37d,0x6f700da01a042a7c345d93fbc8140091111f9933e812324f3c022892d1c20d429a12977806889dc02341158d93dac23e6124e15a213dd802782de4093b0be7864ca12530),
(0x24a235ef8233ad9d78b9a3567224d34845f26f8f38,0xf78099c963252e3047482074922a4ebb22408a08cc47c265c21f9919145ed651e90977847180e6e2d9117ee03cdc1e2c0287314f92198496e323119260b7900c5c532107068c99424ec32530),
(0x24a1276f81e2e68d,0x26700f78cb8c16324693147482b68961c2915232e10fcc8c8a31e908ee0ca505b222fdc079b83c580e6e27e212351213ce276048118df84938aaae18d40c69838d897fe218f151e9497031a40d4e233693f84719c1283092984c84319604be2706898b8a4ca18bf07c40b7903004188b00c000f2c093a33020570862c824ec2ffa1),
(0x12348dbbe06ce9a326fb15a369d685e7caf61262d65632691,0x4f60200c95fe535624a291980663c08f3017a113205916455621ce14cb49a2e039908c984bb85dc033101),
(0x1ab9b3a6d357e4dec4e2539,0x1ef80c50024f8abfc88ea32ca17828488023522ef10),
(0x48d3573675e7515a369812892224c3792d64d209177dfcf855f88f8,0x4d581ef8477606280244455fe4945224f8cc780f26499228b780e70b1ae0ca7058400194a5c42d022),
(0xd5cd9d57e09504dc028,0x62803df055fe449f1),
(0x91a6aedf03675e7468c9bea2c62b46d3ad09bcaf7eb5949c1a4122ef5b,0x2c202296487323899e3642594214f0996812280ede0dee2c6c002f88cc02cfa08c984890658e2382190604bd064a2094b1),
(0x48d236ef82b3ad9d79d3c5cd18b38,0x713024f80b801ef8076f00a784cb41bdc4ad006810a68455e4054c1c6d02ffc45e638d60618004388380268100c78c59c65bc0fa616d00c9440c5e520c01c10c79c1296245125a385c9c12e02d7518f80263448802ff008da844f464ec2f9e17fd0c64c244833311),
(0x48d235ef81b3af173462ce496a691,0xc1a01cdc55622b9101439ab889aec78c006841269c64ec319309120cbb85dc033101),
(0x12377c0f173462ce496b37d,0x24b80d7520c7844ac19c469b31),
(0x91b19d78b9a426f88b1,0xd91096f00a7c87042f862)]
private def learned80 : Array (Nat × Nat) := #[
(0x11ade2e26b78d56fd2724900255f866ba029,0x136c05d4479518a309944598a69f92),
(0x91a46bdf04675b3af173462ce4498f38,0x25c60ac70217827b04e200aff224f8e37c0680281d2557104ecc2dc0871296f0cb245ff041a421bb021984e6e2d91178b03b7c62340287314f92640a27a29a7193b0c64c244832580333146f80bb42d752c6f0637431b810ca0),
(0x91a46b1246f8233ad9d78b9a3167224c,0x6ac00d844c360075019b98d00555c4030097192b1c13d823f321fc0bcf49ff0529410d210dd81fb80f16076f89cdc500e446a2427999f4a3c431541c7001998a37c05da195e849601aea58de00798e37431b810ca09120ccc45dc033101),
(0x125093b7c0f17,0x124e0835191a8168e2f16151e948181ff00d7529778115c9296525309288e38431b60ee019880e3541bc809a71c01049307116018001e584c0815c218b20),
(0x1b3a68e579cdf51e44b1bdf9ad44da26a,0xf470480823e4cf62614f144f88bb8199043320),
(0xaceb675e2c68eabd2bce6fa24c34892451e53bf258defcd6af5b,0x3884110c0aff169e984044cc4289f27760617c429622973996946885a2e03990c71806f41c2e32ee18af05074629a0b6a1),
(0xdf05675b3af163471a3516137d1261a449228f29df92c6f7e8b5,0x3320113e442613d894cb40998056a04091273c71c8081e17728ab0460021188199a8c4f85dfc04d31),
(0x1b3a68e579ace11e4916258defcd6826a,0x12900f6268e1144f891bcd99045711),
(0x49559d6cebc58d1d57a579ace0498691248a3c922d3bf258defd168f5b,0x110c0e21330f9998855fe265c177601c408a0c414b114b98374a65a51a2168b80e6431cc18e419770c5781c462f7117728c328229a0b6a1),
(0x1be06cec56d9ec8f534722c15e737d348a3c8962f5a,0x1990089f268b89ec4a65a04cc02b502048939e2ac1180084620666a313e1),
(0x24adf05675b3af163471a35160b381261a449228f248b4efc9637bf,0x31ce18e5080084620666a313e1c740388c5ee224d319770c5781dfc0ee51),
(0x1256f82b3ad9d78b1a38d1a8b059c0930d22491479245a77e4b1,0x7f201d193efc0f6245d6077b09c48a03202c3018a809ec031e18e909ce0400423103335189f0bbf809a631b50),
(0x235ef82b3ad9d8adb3d8d1aaf357ba36de3ab3c,0x9980bb1340910410d62c45060),
(0x49446bdf05675b3af16346ace0498691,0x5d6077b0b5a0ce566063119392b94cba86789137682190b1d6089f166410cc81c7840642257963a80fc4234d12e699fe464b624f220b78a69c64982ee519770bfb462bc0ac1180084620666a313e177f0134c63a010ca0),
(0x1be0aceb675e2c68e4592bce6fa24c258924627d7bf7ad89ac050255,0xa30314066ac4aff203e8b884864e488600481ad844cc42779177b0bb885dd811b60c2f8852c452e732d28d10c00423103335189f0bbf8283a227614330cbc8629a0b6a1),
(0x6f82b3ad9d78b1a38d1a8b2579ace04986902589246f7ef5b,0x3d881290486e2ee2157f935b4e48c322e02131e3b4192828eb16a60319043b22e171893050745c462f7117728c4b023064ae91),
(0x46b236ef82b3ad9d78b1a3567024c34812c49237bf,0x4506a50843c45dc4cc82199032e0484c281e14321853c265a04cc0666815a8102449a114e78e3b81fda315e05608c00423103335189f0bbf824aa04d318e80388c5ee22ee51),
(0x12348d7be0aceb675e2c68d59c0930d204b1,0x86e0aff29230c8b826ac0eb203d8939285928207d12eb0118851d62ef616460a6c05a980712280c816f8462a027b00c7863bc23064276189601824534e312609ce02b0460021188199a8c4f85dfc125502698c740236a0ae91),
(0x8d646ddf05675b3b15b67b1a38d1ab383485efc92226a,0x6a50011445dc4cb812660053c103c286434091043c55a00ccd00ec9332086640d4c25608c00423103335189f0c9541c462f711),
(0x11aeb3ad9d346ace096a690479abdc4dd7bf9df92444d6f5b,0x21b82620a48c24a4157f932505dc428eb18d1035b4cdda00dd1432126c0562c01d91),
(0x46b236ef82b3ad9d8adb3d8d1c68d59c12d4d208f357b89baf7e491,0x4cb4084c0ad006668268471e418f105608c00423103335189f086845c462f711),
(0x92849dbe0346ace04997bf,0xa78195c05dc05711199010985a94135600228b1f45d6408e108a70a0488fd82683151694c9c71d62b16265c0a07842086864308788948599a065c23821302831e60f8814d38bfb462bc0ac1180084620666a313e177f0495409a631d007118bdc45dca30ca0574892bc834858f00c7600f2c3164188b0c0104930624c18e20),
(0x49424edf01a3567024c,0x86e1246157f9325051d6298828d101bb40bac09b016a601c1042d80ef61666936b49ada60dd14321406419a80315013d8063c31e801a42257963c015d238ec0865049307004188b01e5862c8224c139c05608c00423103335189f0bbf831c411b50),
(0x24a6ce9a395e64b04792cf9efb7bf,0x1c76065c13f90a27c9f7e0bb122520bb884c744d2c1),
(0x9288d7be0aceb675e2caf379c4df449a691,0x1fc807464fbf05d8917581dec2357280c80b0c04f6018f0c7b053d04d14732d29600c6a040da330308bf8bf64890c680d33368496c65dc2fed18af04e7020021188199a8c4f85dfc12511),
(0x928491be0aceb6762b668eabd22ca6fa24d34823cef7e491,0x3bb0244466ac43f3203e89acc864e48860a6109fc84ef22a2d17df846d81dec2ee2169398224e344332d265c081b462fe2fd928c194758a3a621a11),
(0x49424edf01a356717bf,0x19e41356205a8b1f456c623f3232b92048a29c2683199691acc91c21327158b163ac5970206d14978a8b482086864322b8d82c04a42ccd06f410c7c8cb8479923821302831f001a119260be205bc8112607f68c5781582300108c40ccd4627c2efe092a8474c55d238f70c7a8388c5ee22ee518da8134c63a003cb0c590622c300418e20),
(0x1be06ced5e9eb268d1268ac0d208f3abec5f6f42491,0x2bfc12224d0d23bb122180ef22d770885046d826ac4c680693981f448c431a2166a0bbd859182d4c0433081b45fb245a622df0c914230651d62),
(0x24a1276f80d1ab38,0x10c80cd40666837a08e0858fa080c80c5404f6018f0c7c82ba471ee135108ab863d41c462f7118da8622c079618b207728ce701582300108c40ccd4627c2efe02698c740300418e20),
(0x46bdf05675e2caf359c92d5e32691,0x2b9400c60332054889c481a2e227b09968303819c46e231c3281fe442de2ee519770bfb462bc0d631),
(0x24a236ef82b3af9d78b4d6d5e6b3945a09311e77bf,0x19dc25c64812246c8308c86ee27e21257910489e7a5154189d845942602323105fb9388c20646ce228c883b945dfc10ca0),
(0x49446bdf05675f3b13a78b1a3567224c,0x20480438631d353612c848afe67042699114200b4c12a603aa8ad1084f600f306d3063f415d238fc077b013d8642e10ca04d38c9305dfc0e3427728934c63a0062e2)]
private def learned81 : Array (Nat × Nat) := #[
(0x9288d7be0acec4ea2b6cf6346abcd67224d48ea3def7f37d,0x71b03bd80e3004f6153e180409fde483002660246490244b63127213b644afe46a5080084620666a313e1),
(0x9288d7be0acec4e9e2c68d59c893523b7bf,0x12e3003f819dc49980b6314091298c62a82c2320be9120464620bf7247f0954c5c4610323c7f8269c64982efe071a13b9449a62de823821475815d2266d29770c57824a611d00),
(0x125093b7c068d,0x1024021c318e9a9b09642501902bf9ca9802e80b44218a809ec01e6018f06d3064000e0840b518eb0141847e64ae9132e147181a9c466d29778494c31fc062e2c7d837903004188b01e58300c224c0e3427728cb9466040ae10c5903f8465dc315e09ce02b0460021188199a8c4f85dfc18e20),
(0x48d235ef82b3ad9d47ad5e8d1824c9bedefd166691,0x100609ec15f50cd5895fe4bf9103e88e1c955223272443026c4ddec2bd1108708a6499164c3011ce10054e344332d2a0e8345c0732048636841464c23b421a1134084bd4226a32241),
(0x48d3576f81b3af16135ab6e6fb7bf49c35691e6af2,0xe26014f03d60127c125e2089088e0bdf0245c0ee204480468809480081069382620c70423e3126980b14224c01a11),
(0x1e2c26b49c0151e32029,0xc600d5223a91c4ce35231260),
(0xd5cd9d58e09504dc028,0xaf03e2455fe449f1),
(0x1ab9b3a6d17ac89ae6fb7bf49c3d69638539,0x7c03b0111d48e26790509170053c265a11a91),
(0x2469344490d9d48abd64d193e15df94e12306f7,0x80304f60cd5887e647dd0544827fc024e31930),
(0x48d26891ac491be0aceb675e2c49534609326fb7bf,0x200c26ac49ec1c8292bfc998a407c0c8383f605dec2d0420d212b40402a656a1c83015044ef231b607389182098fa24cc040912684562c41bb2332118d8a48e390305748e408256c2171189a8a16047de4cb81438906844380313d14d38bb945fc232ee18af02b0460021188199a8c4f85dfc119308ed0c8905ff051260),
(0x48d235ef81b3af9d47ad5e8d1824c5bed5f6f42691,0x9ec040192bfca6ac438726fc8962454d80ecc242b008dc910c00542805246884fc425122a0e8345c0732048632e69b420934e31930),
(0x48ddf05675eb268c45ad5f62fad7dbd09a411e6491,0x5a0124724c4118d84bac0b16143893bd85342486612d3116f8648a12f71),
(0x91a4d123589237c159d6cebe75e2c4959ad9a30498b38,0x40900908c63a616c24389b3500c6c43822c8502ba472121019016180c5404f6018f06d306420131a31b509770c57827380ac1180084620666a313e177f048905ff051260),
(0x12377c159d8ad9a3116ab39,0x42c00214646c067d2711803cc536666c81),
(0x92849dbe0,0x216019702b8627ec9474c7216390c022b8bfe0b2020e3428f483b94632211260c7104b9466040ae1060180f2c3164188b09260be205bc818020),
(0x8d7be1346b6756719bf,0x45280b8c01e93711136b422c611d41),
(0x23594e0d2cf7a46b01308de26a,0x8e2006c4c9c0532b04f20bfb483bc0e3c1),
(0x46b8adbde91a4cf8,0x53503fb4537449e40),
(0x24a1271a35b3ad5b6acc56ef7e53809c13c8d2d17a12612c4d228b5,0x77002274d12a132b0c8801d748490261931528b5dc321e024b28e589ce846bc2849132e0a36089b2317a03ba147d41cda26d41406987a4e5ba390d08e8027b4cd1478020),
(0x46bdf0a2c22b77bf29c04e09e517a258923c4de6d1,0x30c809202396275d34248e44049b2317a07368c57c09c0673a1),
(0x6f86f7e5381261a444d66d0,0x119c1cda332b298b8a2745dc009102),
(0x11af7c268d8addefca7013827945e84984b1348923cdac26b,0x6bc08eb026c88a941cda391218af8644c23a0073a1),
(0x37c37bf29c11bd1a06d1,0x73682c3ca2be04e03),
(0x8d68b029c04e0d2c4b146b11bc4d4f7c,0x1af0643c89b2317a0),
(0x24a1271a35b3ad5b6acc56ef7e53809c13c8d2d17a12612c5674691,0x6c4230a33170736864582388191507f6907781c783914012591ce8463e20792c888643423a018020),
(0x92849c68d6ceb5662b77bf29c04e09e517a12612c44d68b5,0x77002274d388532b02338e448054a224b239d099704ee84e6d136a0c5285aee01e93c868474013da78020),
(0x8d7be1346c56ef7e53809c13ca2f44b1135923cdac6d1,0x35e047581364454a0e6d1c890c57c23a0073a1),
(0x167053812609ad168cf9,0x44e83b80265602a42),
(0x49424e346b675ab6d5959c2bca2b739dbdf94e02713bf2791a5a2f424c,0x3b80113a71a0298b839b408ce591a0c8c8092c8e74231f103c964601112191700f201714529230ca0c8683a1063a018020),
(0x37c2b385793c76f7e24d25c1a49232493,0x22941382398183590423012511),
(0x49424e346bc5db3ad5b59c456d2b37bf,0x270011f5122b8968c637451c505b1964700592228f38941494472360fd2198680ed093da72e000d0893ec0b3a124c1c8683fe8510a0f9e109513fc023a0180207830bc28542831b50),
(0x49c46bbdf14e0a7891624789ccd1d17c,0x52001fc8569412991721129a88f7e265723ae90dc41548021a0)]
private def learned82 : Array (Nat × Nat) := #[
(0x9322f4b1913594f092717d,0x49480b24142e271c2),
(0x92849c68d6ac9ce2f7c24c25894e0d2d17a7be89ac05053c,0x2ba131201810ca645316689d13df8e47846e2191f068888c7c49f22b6314c99513c0a564de408e8036e064aa18020),
(0x8b08ad92c51f0917,0x4400016831c50),
(0x92849c68d6ac9ce2f7c24c25894e0d2c8b58bd3df677e26b,0xc90046885aee04260),
(0x1250938d1ad5b6acabc8e717be12614e0d2c8b58bd3df522d3bf,0x1fec176e0a17149f11c1464be02ee002d8b8a01954346247638bc8823800fed271e0b1649548265730ef015c47244190d04a48a190d03c2db8192a818c056c638020),
(0x49424e346bc5dab6af28ad9ce2f7c24c29c1a5916a8f8,0x1fda09e4071e09b6098b2490024949195ce63c0e4202f708ce0f246192108a4918fc63a01255044283e7852922fd217f402190f0040ffa1),
(0x24a1271a35e2ed598ad9ce2f7c24c25894e0d2c8b525c89acd253bf,0x5a307210c7d04b8871a21c91127b4dfa42fe804321e0081ff424260),
(0x1250938d1af176adace22b77be12614e0d2c8b5,0x11f0002d930d02656029633c5845645adc71f402d18b90846707925021300bcc51121855034513eacb2480fe804321a2141f3c2f35150a0c6d409a0289111a08ba10651e2f8814f69b84c8ad4494917f8049d863a018020),
(0x49424e346b564e717be12612c4a704f234b22d0e2d3bf8bd3df44d6028,0x44002c911b889b5cd53c625708d1064801a22328f17c4097146194190d0),
(0x24a1271a35ab2738bdf09309625382791a591687169dfc5e8d2226b,0x1dc0089d39770497c473268eb0c93818fc4d1478020),
(0x11ce2f4b19014c5f409853c,0x3fd82edc142e293e2),
(0x8d66aedf0def849853834b24591ac4739dfc5e963226a,0x5db8137083dc62ee37c881c143252125f002d8ac4419542ec715520c7000cae6e3c10ef015c44b8a30ca0),
(0x1250938d1af196acace11e4738bdf09309625382791a591693bf,0x535047c0114a489d302d9086824be2220347580b24724e02f312180e4a07234192a06dc0bf484b8a330d089e8a69c6498390d092a843280ba844f913180ad8c637418020),
(0x116424c29c24584d715e,0x49484c781c8405ee1),
(0x4593c5c49853848b123e77c26b,0x1dc0089d388714ca80670192c0),
(0x46b78b92d4a706967afa4591ac46f9df2cf44d4f3c,0x1a08321e4296136c1107c9200433837e90bfe84cae65711),
(0x92849c68d78bb56d67115b4acdef8498538,0x8e2040209efe392e071e0e4b41d26392b039d08c7c4ba851ba0c930384c8ad443b429700495424ec2ffa144283e785e6a2a1418da813405122234117420c7403004128f17c40c32812922ff00),
(0x236ef85160f176adace337d37d39c670005426c,0x30d01cd8608732891b0d858d84e132b6c0ab88a3e00e281588944f464ec2ff00),
(0x49424e78bbd6d2b737b39c5ef896ab3c35a89b4d2eafb57ca459ef468f,0x45240b8809e410d615b7023800fed27c40b7903004190d0),
(0x24a1271a35e2ed5b59c3d6f37c95b9bddef896a4b112a01533808b5,0x199064c422001144050c895484fae41de21770bdf0726000e912130a07850c869a719260e4341ad8052007cf0bc285e6a24d0144888d045d082ff008e806008251e2f881),
(0x78bdef896205415722d122cb3c8bd09cd1a0692,0x110004f2119d862924fbc11b88171015fc022037211325c05922ee00),
(0xf1789c5ef896225402a22d122c26b59e45e84e68d0,0xaa40655180c8542a27dd3c9983b1c61ee2f800),
(0x78bace2f7c4b112a01511688d6135acf22f4273,0x1b880880d36a62c91690116d48fba4c6c02180bf845f5e02a439770e4d01ee231ba0),
(0x92849cf1759c3d6cde495b9bd9ce2f7c4b525889500a88b446b09ac0513bf,0xee00977064c41a2e710002a909b8426664ff5227c828881a22593507e909714661a190d07fd0c6e81ef8249f189e8a69c7004124c1),
(0x1e2e25448b09ae77cf3c,0x7dd072103f84467062750),
(0x92849c68d78bace1eb695b9bddef849825402a22d11ac26b,0x3b80113a710e2995064dc326c08eb18b38bcd449a0289111a08ba1063a0180209478be2052922ff00111843282374031f1),
(0xb38bdf0150d2626d59e45e9a32029,0x5db807b8c9b84caa1552091bcc5dc6f910),
(0x1250939e2eb387ada56e6f6738bdf12d496205448b09a8d1f3bf,0x19310880028644fc8055210ef164e41d8e21e407e909714661a0ffa129003e785e0c257118e0038a028c48f2207f696008321a0ff00),
(0x236bc5d67159e9bd94e522c6937afcef967af3c,0x8de0900065e0b2d0852c259b220f90ce0dfa42ffa1),
(0x24a1271a35e2ed5b59c3d6f37d15b4add67af7c24c,0x1d3600ad19af0c400172a0a191549806b0a010b1f008e20016c9efe332a0c9d83a4c72740e280a31237649e4411c007f6938f04ae23938039d08c7c4ba851ba0c9903f209e0a132d0c9782524619409a719260e434110a1344293b094801f3c2f0a179a8a850636a04d0144888d045d082ff008e806008251e2f881),
(0x24a235bc5dab6af2248c56ef7c4b025aacf0a78916,0x18f830a093445910129e94524adac05c406b20b90896c622c917e90bfa01ff4228f3),
(0x12511ad160f176adabca2b77be25814e11704b825aacf168053c,0x1338096c22e8939b00fa84c342576041a8538825c43218020709dc0253d33451262c816806ba07960db5824fe05a318e284838727a0de4056810d045d0832761)]
private def learned83 : Array (Nat × Nat) := #[
(0x92849c68d78bb56d5e515bbdf0934a708b5,0x1868106a114b1a71050384ee013451262c8f1600b4035d035b8edac127f02d18c714241c2e42119c1c5644e0a593e07f40088c40da21e934321915c6498390d099700a3ce4a22ad021a08ba1063a0127619270a66853da78020),
(0x9288d6f176adace092315bbdf093522d3bf,0x11a20c9e881b45fb2411801648bf48661a0ffa11479c9445fe00b631),
(0x92849cf176adace1e364918addef849a8b4,0x591027d84e3a2599249012958df580fdb016494c74239e2118389683f6446700e931ca0024ac5c844b6318dd03e205f3c2ffa198103c18542831b501479c94470040ff00),
(0x92849c68d78bb676b38b38,0x996801b4727e24571ca0864f0323a0f0a12900285040a4236d04d18643806822be010ed93a1066884ff008da84930721a11d00c01049d85f3c21940),
(0x8d6f171262df1e7204c68b66f92b648f,0x8c2131c00ef1021c0362489d20d6147101dc010f7194a147708e74333f0),
(0x9288d668d78bd671ab68b4bdf89316f8f394790131a2d9be,0x10f04b44111205cf03cb081e463c432ee118f93ca472860be711b6843281fbe11f50),
(0x37c28b425a94e737e255,0x122801f025a80c8f0a20e31f70),
(0xf591264dfa2b99bf47a89511a026b,0xa7c81aec9f18333f13bf922745a2e4ee00),
(0x268d6711688b6126345caf448e,0x15f20d7c37f88cd995e5230ca0),
(0x1250938d1af17bdfa2d449915b,0x1dc0089d34e214cac08ce39190c878092c8e74231f11da123608a40088501af0a7b4e5c0036d0222013ec0b3a11d427850a8505f3c31b507a40a190c0c420dc17fd0c95429b411f5036a0c5e809b22e6d18a5087a4f21a11d004a48bfc00c5c78020),
(0x92849c68d78bdefd16a24c,0x58604a3016a02093291e1441c484c182807f68971c05721163002d8971863ee11d418f81268c9744194804a48a69c6498327619368c52843d26e8418e804b30328454da07f8064340c5c78020),
(0x49424e346bc5ef7e8b5,0x32380b6318941168c89f609ed378508b2464404a141147981b469c252511ca4847d4025454da036a0bd205fe011b500f49a190c8ae262e39260c74000c420dc1c8683fe864aa18020),
(0x8d7be1346defd16824c8adace09624f28bd123cdac26b,0x3b80113a71a0298b839b408ce59190c8d0167409f608502),
(0x24a1271a35e2f7bf126456eb38b38,0x1b108e204614662e1915073683fb483bc1916071e0e52c0496473a118f88ed08ba84fd2129002214261a12e001b681110034224fb02ce847509292285026d693fc0321a11d00c0103e785ff4394a0),
(0x49446b346bc5ef7e8b412656716f8f3947934580999be,0x328804440),
(0x1250938d1af17bdf89322b759c,0x15d0000f1247c9cbc4d8d36f3135f08f2c2b5017c984ed4329a119d11a08a7f492922e8411cb9016c82fc2fdf099f84a2463ea0a14020889174a42e0e491ca604740300402711c8686528219401171),
(0x78bdefe2b759d,0x1a109868bc28462210332),
(0x938d1af17bdf892849915b,0x329e194e0),
(0x37c28b425ae6fd67204d,0x91405a809020d73871f70),
(0x68d7ac89322b99bf47a95ea6fc48f12a1b4809826b,0x917007fc022c418111bc9c77011d639461),
(0x57a2378130052cfb,0x8e2006c4d3924ff60),
(0x13448d7be1346bc5efc28b645a09322b559c,0xfed02e382a9c72a6011623cb19f5c111239520ca884b7823d01228060509ce8728a1947022e9358c5f2613b508dd0c51093464ca405d103b2464ec30ca0),
(0x49424e4583c5ef7e8b4126456962eb38,0x136406bc6e6d13fd82034c66412ee18e0143dc14820b08049495dfce4dc131e06da09b840c6024fb02ce8475092a02bff05b189e3c5292285026d6946e81fe0190d08888269c7004124c1),
(0x235c56a6f99be78d9bc91ea916,0x53e079636da09b8412a02bff0),
(0x37c37bf45a12d4a724b1468cd655ee255,0xa800c58248f90398c850667229688c784620e2b091),
(0x495be1346a2c1eb37bf45b22d096b59d9be14e56f59be135bc6c9628d13474d64050f38,0x968808781b5e0d66002b0e25c32ae088314e78b9d41696429f3),
(0x24a1271a36f7e8b425ac569e799be9ce89ad5e44b1468bcd922ef39,0x19e40b8a49cf23be090a0803c29e7262c0a89cc1cc65402667920cc5cea356a12e794b44443c070b28f10c7706512324c1c868076ca3a018020),
(0x49424e346bc5ef7e24ccdf09ad5e48d1,0x29f411d609cf1cac0ad2cb2b2195607ea13fc45fda32ee193b0e550097c51821031083705ff4227117c408c1c5ac6313b05f38bf7c23ea041117248e554329410ca0c868076ca3a0094913c78c44404063950092a8269c7004124c1),
(0x1eb224cacecdf04d68d0,0x12600b4b27c60ccfc513a2ee00),
(0x92b7c2f17bdfa2d096a539468cd651ee255,0x62c01b54ca804341148f9191481cc667229688c784620e2b091),
(0x68dbdfa2d096ab7a9ce89ad1a6d1b,0x12d1010f0173c1acc0ab31),
(0x24a1271a35e2f7bf12666f84d6d1a,0xd420ccf341e94b445134221e074e190488c8a2f6b296f0b64448d44906173a8bb8c08222e49186503fc440c872580cad0e56c060e395501018c74032a819500ca5012f8a3042062106e0bfe864aa02711c86860081f1032761)]
private def learned84 : Array (Nat × Nat) := #[
(0x1250938d1af17bdf893337c26b,0x540062c1247c8ef6685125ce18508d1d60c122c4b91c2c72ba395e0cae026845846406434ee8c9601fa8595a17f88bfb472b612761caa012f8a3042062106e0bfe844e22f8811838b58c57ce2fdf08fa810445c92395501018c95432a0194a08e8060082194190d0),
(0x46b4583d66b3b37ccdf09a91a2af2,0x73a81ad4c53e6b4b23cb193c8911221db27420cbb8554e4fed1),
(0x46b78badf337c8d3579bd684e0691,0x235019449cea3167135a99fe449e452761),
(0x46bdf09a36f7e8b645a12d6b3ab7c9ce89a9e6d359479a2e66b4f1b,0x23401b74e52c0eea0350895f464fc283d2555803dc487625cf0729838a855a62e9c3),
(0x24a1271a35e2f7bf12666f91a28f3,0x41e81a8491342ccf34830aaac4c5a0f1a17ee0461832c40cb21639121a05d38641223228bdaca5bc29a719260e55004e22f8815f38bf7c23ea041117248e554040639500ca5047402194033207f68e57c1fa84ff1125f1460840c420dc1c8683fe864aa18020),
(0x1250938d1af17bdf893337c8d1,0x3c054025139a47c90a24b9c3572865845112396306119213cd3ba32580cb003f5086640aa727f88bfb464ec3954025f1460840c420dc17fd089c45f10230712088b92472aa0203192a86540329411d00c0104328321a195f0),
(0x11af7c224cacecdf16f826a468345c962f5b,0x228807d726c0006c48b3c71c4002d91500a528519d199f84a246dfc2b4b08f8947d414f42ee00),
(0x4d123589237c28b07ac89322b559d9be4de96f99be1352340de44b1,0x25120540017788ad8aaf4195618a2019f0a1ca0f9717c6029f4126029cf1cb283ca41e6e2a41187b893c891122fd71),
(0x92849c68d78bdefc4999be,0xb25086e02144e1b00b9012a00ae70d9604626087299f5c2388067c28a21246c5f2e29500658824c05b680c2322351816c895e494927f10659822ce24f225448a22454f42fd7179b8bca41dc019640caf83790227a29a719260c9d85f3c3954025f1460840c420dc17fd089c45f102307190b810445c92395501018c95432a0194a08e8060082194190d0),
(0x49424e346bc5ef7e24c,0x15a4094914e78c9f096ea06bc0cb38655032a00f8818e8049d844e224be28c10818841b8390d07fd0c9543004194a0),
(0x49424e346bc5ef7f59c6acabc91a2b38,0x4e081c7631a0097792e3c6250431f18c2013ec16c625d42ca112140a374190d0ca5004a8a3a0028f39288e5a01fda38020),
(0x24a1271a35e2f7bface66f95e48d1,0x3b1839b013382c34240e1174486706de628e3017cca530313b0ab99aaac4f0261e414fe942840902322c092713c488afa007918c50c7886aae04f8018f91c2c9428066d297783c2824a603071cb484bb85f102de40c868652832d00d0c04d18221408880f9e11a08ba1063a018020),
(0x495be178cdefd16824d5793c74d24b38,0x5920fd21c8e0cc34225041a1127d82d8c50a051ba0),
(0x1250938d1af17bdfd67337caf2,0x17cc06702c24172112d8c5aca4471187c0311897ce311f089d83f7c2458124e27891555c14280b1b37850494c060e396b0770065a8051e612a2c868474030040ffa1ca50494472d009a30),
(0x92849c68d78bdefeb399be,0x28502aae2f0a078908c1c42fc0ff02cb60268c321a19680),
(0xdf0bc5de6d9bf34812455a715b,0x780a804d8d35c092d405cbc528916f3127f49428011718ea0be4c1fbe112e1),
(0x46b1246f84d1af1745a3cdab399bf25d12d09228d3,0x6f300cd0070c2aac21d4923f0e38c01ca33d20d5c55d386f8b25138ae8832dc118a157c8be4c0cda53b50),
(0x235ef8449b9bf25a1244d1ef39,0x23f00f483506191602d406aae128917ef844b866c011f70),
(0x92849c68d78bdefeb38491,0x8fc03d20d41864580af0107682f1c564021162cb804c9414d22b1b377004bbc4e16396f06f2009c46506132108c10818841b82ffa192a83e205fbe112e19b0047dc0cda525306d68c7507294196809da865b4321a18020),
(0x49424e346bc5ef7f59c,0x229c0be932e411e90613801ca374e1ba108c8a2f6b21a0965c418006f9308ea0e5b415f231d00ca504a0c2642196808c10818841b8390d07fd0c95430040f881),
(0x12377c28b4126d6762b49179be3ce91a2f5b,0x2f981df04cf2201e14f3955909846313b0916049388a80555709448a3b0569603972),
(0xf3678d924737c8d1348234d66eb809ad15f1eb95be,0x8a9063091d8c94d0490612fe99ac0ce4a463433a319a845c1032ee1),
(0x1250939eb37bf45b22d049af36acec569e3649159ca45f37c8d1,0x1581cea043b04199a0f44a803974036a9cb444e12499822408c8b0249c41a200db8a68472e6070b233694bbc25dc324c1c0100c1c721a12530981029cc44b033351),
(0x1256f86b3a4b446a2e012bb3bf,0xb3102fb1170c8be62f6a0),
(0x49424e25856762b44b44682df1700f5b,0xf6d02e18a1a4406a2b57233c9e5d816dc23b024561cc700a5e4c23171c8a3fc721a0b1b3770060082276111f0),
(0x24a127093496d59d8ad12d11a04b9,0xc43064b0a0f448b046a1292b04a584f88299821920a4c072ee122c09271643424a2328307c40ac6cddc018020),
(0x49424e7ac893496d59d8ad4df09688d0,0x1aa00b4b260d1555c72f011c6153d0bb801f1038020),
(0x49424e346bc5ef7eaf2,0x32ea18a35cbc8494c060e2bff1cb580d04451e61db2742084a8a3a01276125f1652824a232830990865a023042062106e0e4341ff432550c0103e20729e39720),
(0x49424e7acdefd16c8b4126bcdab3b15a59ce6f91a28f2,0x32ea0d9121a0899b497fe2d4e27f08cbb864a618020),
(0x92849c8b679b56749699be479adf17000489ad25f0af8f1b,0x2a700752456428e300cd863882eea046f947a4546a046803928ca580d42283d273a810ec5ca6014837150b7903004190d0),
(0x24a1271a35e2f7bf,0xaec07a1103418824cffc0725231a180780d4225f3241e90ea486ee289a18f484718120c2fdc078b03c00630c197c09688a13cd6ee248114cc101201d386b4435b3888f84824464517b594b7872f61979035e1494c060e327c07f8165e8329e3972094184c8432d0194a025f1460840c420dc19260be205bc8190d092a8600824ec2ffa1),
(0x92849c68d78b92d51e44b17adb56e2b6f3645a3ce55a68d1,0x10181c26423a241a930d0a6525298119c1973c043c113b04fe901e451120b44385083c54863e479618f10c77065dc324c17c40c74030040fcd1953092f062a8397d0)]
private def learned85 : Array (Nat × Nat) := #[
(0x92849c68d78b89315e559c,0x16fc0b86204c40fae41de20d89471011123294244e929e85dc0197e002d94674667e0a14090b818b8b278f29b002908db413460444068602b9c134e324c1c8683f3472fa10ca07420c740300409491),
(0x1256f85e2f59d45a2ce11a315b,0x12500d982078122144ba86443318f93d80621c3260090d88c441f3c2dad2),
(0x24a1273c5ef7c6f2acea2d16708d1,0x5d403310ada408b62fa617c589734c99646e105ff866001fda32ee1c010643418f831ba0),
(0x1250938d1af171262bc967115b,0xcb4005688f0cadac193c350c88ed00358578c01f38c02163e0044333558c71000b64f6017bf8cca824c0121b118883e785f9a30f7149814d10a4ec2a7a177005b601e44198108b38b6805292397d079a8b6b4943430ca08e802140a9b4797f0c868269c7004124c1),
(0x92849c68d78b89315e4b38,0x7c004880142a131e149985354af01205b18f8129045b8e4e3f15ff8080c730416d8049813c8821ee3981079a8a1409b5a51ba09a21474024aa12761cbe828686194116716d00a524534e324c1a6d1e5fc321a18020),
(0x11acd1af17acecde91a315b,0xb4408f10c4ec542803110),
(0x46b47a9a3a2b4f5b12a4ef9170691,0x1f1609e70553919e4da2e25cd3),
(0x4944b97bd2344d1d15a7addf004a979f9df22e00508d2,0xb6403d593688c4c06c82127e0ad5ca45c267930c08c4380d0e270b1),
(0x92849c68d25aa3c9672f7a468c569eb737d,0x135e021e845f40cf2082b188c0279c94f00f8b1cc3023ac5112198505a2117148198532d02e8184f0535e2c0e0953064341ac62e49190b84bb85fda38020),
(0x49424e346def896a8f2258d675672f7a468c569e74f5b,0x4f3855908c40675e0cc38385c472e524c1),
(0x46b78dcde91a337d12a4efb3c0691,0x8cc0a6805539379c9d9e6d17174a09734e5dc2fed1),
(0x92849c68d7ac92d51e4f1b3792ce51a315a7ad55f009937d,0x9af010f4135a0db6176784164df16389704970a3ac5112198900ba989d09b264b4422e293850265a05d0309e0a6bc654c190d06b18c85c1fda38020),
(0x12d6b3a8b479b45691a759e,0x513831c853ce04231),
(0x49424e346bc5c96aaf2258d6756728d1,0x2ea132925341333c00ac639410cc11880b3160ecf389d82d10ce16421e08f10c77072c04b0613af066280d4226c4153e81938d39e39880981029cc44b03984099a8bfc45f9a397d07420876ca3a0116716d00a69c649834da3c868485c2dac04be27068c99424ec38020),
(0x236ef85e2e24c57923cab3b37a46833e48df15b,0x26bc174825ca80aa4ef28692b13eb91c84835853020804286c491122b4012219a0e863880e28044e9016c9ec036fe19530cba01efe313407de8bfa06654126007c6828500b1e0311008b8a52461ee2ee00),
(0x23419f246f7cedf033c26d1,0x3d580ec080e66b9f2),
(0x11a0cf97cedf033c24af,0x3d580ec0a6162f981),
(0x46b12623419f315a7ce8132f8159e,0x1f5c0362489d2cc784710331c114426e382d5c94f42ee00),
(0x235ef86f7c24c4792ce51a0cf98ad3d6df3b37d,0x444822748b9a330b033c80644332005c5217781740d35e2c0e09530485c21940ee00),
(0x46bdf0bd66f7c24c47912c6b3ab3946833e62b4f5b,0xfae01b128a2147101b8e129428ce8ccfc0c40795b13af06644034e513e171c8be3414f42ee00),
(0x9a246ddf0a2c1e2f9be12623cab3ab394681a4cd2f37d,0xbc3003f0654c10f71),
(0x49424e346bc5c498af2,0x82d0cab09880b3260c4220ef1451009e441b128728222464d611c4044e9273412362f8c053e81938d26029cf1cc90663414f429e4179483b80331816d6090b849943306197f08b38b680529221db27420be205bc809a719260e43423a01802093b0bf3472fa10ca0),
(0x24691b77c2f17cdf09315e759c,0xb8601f5c83bc488910d892274a3880ee008ef92e9423c44f6b0921045701e2a2a1400bf0268c1fc4125807248c85c1fe050ca0),
(0x24a1271a36f7c4b559cabdeb3b15a7bd23451e4f5b,0x23c4075e05a21661c184618020),
(0x49424e346bd644984b059cd5f22b48d14791bc9eb537d,0x6640ae52032119441b22198a8607043281fda38020),
(0x92849c68d78b89311a28f2,0x2b039d40330446a3cc5836449688670b23cb0c78863b8275e0ccb8665822ce289111a08c9d864b009dd1317112f8a5c20a3d20328cc081074399507e68e434134e3802092609a8464d609cd03620c97032fa121707f816650219412ee1),
(0x46b346bc5ef7c4b5579abeeb3a8f3,0x20903d093c00630c0e2a31f718660909e6634374e1ad10f316064517b593c200c5c4ff0225f14b840d42326b04e681b1064b80a3d2),
(0x8d7be1bdf09316724ae79b4569e748f24682df5f3af5b,0x47e806c4055227d708e20221ca288529423cb1371c16ae475e03101e644034e4e4914f208194642e10ca053d0a224513a4ee00),
(0x26889208dbbe14583c5f37c24c59c92bab3a8f246833dcd2f37d,0x439433264c0e086503ca4113a4ee00),
(0x24a1271a35e2e24c,0x82d03cb118808ebc199b04998b10887ca29301ccd026e04cf824f2244489288113a4ee617700666073321302041d0a8f4b32a06a11935827340d88255127f1049701fe052580cca043281f102de404d38c930721a11d00c01049d85f9a397d0),
(0x92849c68d78babcab38b38,0xda132d0c9f8915c4ebc394108da84930733801db21a08ba1063a0180202220268c1f9a397d0),
(0x126924567337b7afbde91f75e1,0x263a0a4403c0039b003f032920)]
private def learned86 : Array (Nat × Nat) := #[
(0x1e2f9be126924567337b68b3d7def48fb,0x473c14860a4400568821c1868399e0),
(0x1243c5ef7c24d248b56d6726909bdb459ebef7a,0xb880e8c35761473c1e782a4302e88b6cc933848a92ccf834085f9a32530),
(0x46b346bc6449ab39468acee6f62507bdce7c4e79e1,0x9ce06ca9bf4864e00f2f198e8ab808e3a007a2),
(0x4f523589237c268d78bdef849a4916adc56dab2b39468a34d67737d,0xff806e2224816ca9bf4864e00f2f18e783300548609201cd08344452562b9325761022c1e7825d116c394b885f5639a0040e1201462a001a227c58c9a0649c2b44250a0cc08027832a608908c9d85f3c2ffa1977819b4a4a612ee1),
(0x1250938d1af17248bd6dab715b6acbcd96728d1,0x994808e84ec6040627360207098684de6245488ce0e530278131f71c4ec13fa50a102408c8b0249c4f1228f10d55c160c275e0cd1001e4586c318a118f91c2c8cda52ef09770ca3c5f102de40c86847401f9a397d03171600824a6199c0),
(0x3c5ef7c24d3692cf44a115f139bdec9a6f3c,0x6e20d9531279c9c0239e0b21112408ce05fa42ffa1),
(0x2af424d59ccdee73e4bd,0x1240071d35219cc74239e2c211),
(0x92849cf17bdf09351e46928adace51a137d,0x1a4c037111648b654dfa4327008968e6942dca0d1114958971002822a22172112d8c62a00fa008f9949a05f42181b050a0cc08254c112119478be205f3c2ffa158d9bb8024a618020),
(0x49424e346bc5d5e559c,0x1aca0e42187c00ce0d7ce313b07ef849389e245557058309d78334c0b1b37700668c24a6199d094d82da413460444068602b9c1e9a0fcd1cbe80a3ce4a2399c01a08ba1063a018020),
(0x1250939e2f7be126bc6cd246f2248d675168b38,0x44307b009f30a4c01941718882ffc8f3431ba0cc084d10b21a12761),
(0x49424e346bc5d5e515b,0xfab00fc0361c586843e7040e141a87346a66d2977803c0110e092b3cd309e00d48679a515a58a85048867557198104c74239e2f60192709124625a1260089d8876452684311008b8be7864a61335194184c841c1a32650cd405368f21a19a701a08ba104f1e275928e98a69c6498228f39288876ca3a018020cbe849d873380f881),
(0x5ef89226907be945cdae4bc,0x6c382da41d184fb41),
(0x92849c68d78babc91a337d,0x2af81a0424a30032885c8e6bc39a5298e81f1c7354076e12e891088434e4f3c04158864402da29a1222892d1c13ce52bf00d113e2c649c2b44209e0ca981bc80f9e15ff8cc0814e622581cd484cd46506132107068c99424ec2f8817e6899b4a5dc270b29778494c335014da3c868669c06822e8413c789d64a3a629a7192608a3ce4a221db28e80600832fa199c0),
(0x49424e346bc5d5e48d1,0x99481b5402ea2c610534122a480ac603a30cc1108c9d9e663434cc144ec036e24811916049388d4229a11aab81b1072e60b0613af04e103356070b233694bbc25dc3253025f12ffc66040a73112c0e6a4266a328309908383464ca19a80a6d1e434334e0341174209e3c4eb251d314d38c930451e725110ed94740300412761cce03e205f9a397d0),
(0x13451a04b879c34e73c2bc0,0xec017066c6f22008c86001984fa11),
(0x134449a49146812e1e70d39be03e751f39e1,0xf5603b0274618988a63a39ad0),
(0x24a1271a35e2eaf2,0x239e12480260820ac43220b571cd7034085370266d2919024c095904fe418f98c790583452a6058d9cc1472f019792770066b017fe39a909908383464a612650cd405368f34e034113c788a3cc3b64e8417c40e43423a012761cbe849444eb251d31cce0269c7004124c1),
(0x24a1271a35e2f15b,0x5db827bcd778424f15520e69403bc003214ce91b5c9a9c6a1117638c540235419a6487b8c9a04a8a39a303af0a85064622341170f13f002aae2f6b022203c485e2a2a3d30bf0045c6498328f17c40e0081f3c2fcd17a193fe864a60ff02cce02da40dd4126b04e684970335e197d0),
(0x9288d668d78bdef849aaf725a45691a2b7d,0x473c3354082000c88174493424422179e0068882da2b4704f390d04657e0f8b17b58493856884de4093b099b48e1652ef05ff8b5389fc232ee1),
(0x24a1271a35e2e8d1,0xd8007dc441223d08cb7844126d911780091a89cea205631a3986608846463434cc1289c403c0e9c34279a6683362070b233694bbc25dc2f8818e8027744c5c525307f8112f8b00413210970866700d42326b04e681b1064b819af04d18e6c01f9a397d0),
(0x13d567315a79c13c8d2c8f4,0x49981b5ca2a00e3f15ff849a05fc802ef2),
(0x1250938d1af17,0x11cf0896820800cf20b5717b50e6b81a0420ef19190479063e6330515ff8b5388cda4fe11cd9838e452604e1e27e003068a54c0c0a158d9e5e032f24f290770066c8134639b0099081ba824a609dd1970849701fe059af0cce03f3472fa127619478be207004190d0),
(0x24a1271a3449959cbdface0a708f2,0xc2f860941dc4044408bd02a8869860e6d18d40a034d5d203411c868134c63a012ee17f68c578336818020),
(0x24a1271a3449959cbdface0a70491,0x31f02ea1468043d2488508d4049ec08880aa20c30b3b885a98008935681643422bc04d318e802b0464160efe0cda0496c336a18020),
(0x1250938d1a24cace5efd670538,0x1b5023ea21e9310e0b3340e0859b604f69e008321a0be015608c82c1dfc19b40),
(0x92849c68d1265672f7eb38,0xfb40e3c2222004fc884c34c30a6085f900eb4527b18bf09fb0437a04af18a7087a4d8e66120212111d50e2340850078501674736e11b50c86849541dca2fed18af0507449a631d00c0102f805dfc19b40),
(0xdf0abcd1ea24c29c9a45e7026b,0x5f901a2e00641),
(0x46ddf09a351ea4b5ace5efd168b7a148a35c0539be,0x18b4155609a604340973c00c228d8003c8af9c48880fdf0),
(0x11ac8dbbe1346bc5849959cbdface49228f2,0xc60ae536b91002462fc03502ca883e4c33740332071e166e40f2c60e305748134c63a012ee17f68c5780c5c4d63122e909c463ea041117248c328112238650),
(0xd1a68ebdfade89226906ad89adf3a6d7,0x25a2021e03b18236013382d792),
(0x1a34da24b559c89acdad381,0x54a122e04758c41c17380d631),
(0xdf09a34da268e46992d6f7eb3945a12462708f334866f9ab626b,0x968808780fb0013008a700a14b37a19bc04830bb8c32ba0be717ef847d408222e491)]
private def learned87 : Array (Nat × Nat) := #[
(0x8dbbe13469b445a268e46992d6b397bf59ca2d09231387aea3ccd219be,0xc5a0f1a1555821a040c226d5046c001e45a984332071e166f817ce244407ef847d408222e491),
(0x8d646ddf09a35e2c24cace5efd672491,0x22fc0ae831a813e4c337e125b0cdd831604b1078650893046441df82efe05350bba01fda315e031711174a19402711),
(0x8dbbe13468b44d1c4b5bdfa2e567739d,0x332031688878555612d1078d0973c00c228681),
(0x49424e3468932b397bf,0x2fa4180067a417c984284b382114e03ad09714847a2c5812a011c249d3864ff110e01c10926c39c008f7847d408222e491317166e01f1029a719260e43423220fed18af06008241a0ee806ed94cd4627c2efc186502f805dfc19b40),
(0xdf09a3516068e89e22d496226d8bdb3e1efaf7a,0x14c10698094ac0f164b341),
(0x5799a3af7c4b124789bdef653c,0xa40029209fc8504e6fbf094e80a5ce29a0b6a1),
(0x24a1271a3449959c79c23c916a26b,0x49001fdccdb071591a608e710338602a517800b5e4463e263f10451b4f49eca0ef613451cd6c093e28f93cdc9b45c07320064189e8a69c6498390d02698c7401fda320b05b483d342242275e1ce104c904b9a6ae90c0104bb862bc19b40),
(0x1250938d1a24cace3ce11e48b5,0x6b302d10a2b8238d05aa0a618563a21bd25131c79805dc4fc82782808681cea182541ab99b70de322d3d15e288ac453262332071e16714103c286434d38c93063220efe079c8a9a85dd00fed1a0e8934c63a00b6907a6811101f9a2de7274a0aba425dc315e0cda01d78738418020),
(0x45844f19f0f7d25889562f6f7a,0x11a20698094ac0f164b341),
(0x92849c68d12656716708f2,0x124007f7336c1c564634459c40ce383bd85e0022a51389132689a2e039900320bd105c780d79118f88868486025d4245298a90f38c132412e69aba409a631d009770a9a85dd00fed18af066d03004120b05b4867081e9a11b50),
(0x12522c11646d15799a3849957abdf35651e6b3c12a80a0a70491,0x24800fee66d838ac8c688b38819c700d208a945af2231f178008240860c443017a403d105eca0ef6177108224e26c2fe80),
(0x49446b3469b45a2ccf68afabccd1c24cabd3d6ef7cd599bea3cd16a26b,0x130c0bbb36f09c564634451f403818886806ae6ef6058e8bd204134221c1129092bc8f32470423049672413da732d26bb81098249831d0092a82b04626c28643),
(0x8d646d3468b45a2ccf68afabcef7cd5b59e1ad51ae0299bdabdda32539,0xa26036e1a6189e00038d30621ad10d1b0115c15aa0ac7463cc02ee27e413c140fb432550),
(0x24a2359a35e2c24cabd3d6ef7cd596adcdf51e68b5,0x234411f4073589c0c4e880683258e895c49da048d8132b92d2453da79cb010d00d5cd8b20ef607a40818c5bd042b11048097f85a984332071e167281bce481e12448177850c869a719260c954224c1191077403bf81e7224d318e803fb462bc125b0),
(0x24adf0a2c11646d15799a3849957abdf3565e708f367c124491e6d68bdbcf233e028,0x24800fee66d838ac89714b38819c94ce385f90e45c41a411528c328086032450),
(0x69045a3df55f2b3c,0x34081e3225b52),
(0x49424e3468932b38b38,0x92003fb9b4c0cd0465c52ce700010a25828eb0ce683c00460c510e07a20c9141dec2d79118f888685a98070412180b5b4cba848a5366690a90f398125b0ce401d78636a190d092a8449809a631d005350bba01fda315e0c010432817c02ac1190583bf833680b6907a6811101f9a39c20),
(0x235ef84d1a6d10689a3896b7be6adace44d6f38,0x4d7804500185046c0a2d81af242a528e1848b8168848eb1996804f0581c00cc23af0b58c5c9232170),
(0x49424e3468932b38f39,0x11d02618a652438d32e7812bc80f23165085082d10c63e4bcd079e9478863b832a617c40c578232204d318e8048341dd00419299a8c4f85dfc0f391cda0432808880fcd1ce1018b8b39e18020),
(0x24a1271a3449959c,0xde70158849f81c7859d013af0e744242e19cf022203f347384190d08930457423220fed18af066d0300410ca0),
(0x1250938d1a24cbdf94e04d68f2,0x154411a817710a034f0be2ae901a08e43409a631d00c0104bb862bc19b40),
(0x495be178b2bcc4997bf29c22e04d6b40,0x1c100ef6585f262c0bb880ca64aa2136a0c9ec5df82efe0),
(0x92849c68d1265efd67026b,0x5d40a5ea19885dc42eec06b6982acd99a41e92cea0496c33a604d318e803fb462bc0ac11a5d846c0241a0ee808c40ccd4627c2efe04f699674300405c510d08b88c5ee239d207728e6d02194190d0),
(0x24a1271a36f7e53809c12cc0528f2,0xd4e185730310bb88154431a814069a24455d203411c868495409a631d00c0104bb862bc19b40),
(0x49424e3468932f7eb38,0x28801dc4062c25b092b4044a42d4c292d867580cae65711199067540fd82cb8114509714403021a1127d816741c462f711c86849541dca2fed18af0600823d21191086506748158234bb08d8048341dd01188199a8c4f85dfc19b40),
(0x24a1271a344997bf,0x171415b02377113a1241849fe71860ce089c108824446a28f784504b0ca256e32088b88c08ba4e491183898b8b3ae027114d38c930721a119102698c740241a0a6a177403fb462bc1802049a1432810742ddb299a8c4f85dfc0efc16e50e7481dca39b40),
(0x25589e45ee33e53d,0x124007f736981c564634453190),
(0x92849c68d1263ce04d68f2,0xe4a05230ada45a7a646213310a93cddd8114e10a588a5cf3b2054c0ce383c00629a0ef6198c8326896d42276144a918fc70be3324168b801904d1479b932e69aba40682390d092a8134c63a012ee17f68c57830040dca1ce903b94736819d80),
(0x49424e34689326fa26b4799244a708b5,0x4538148c42973725092bc4fd839d905b48ac58597024260ce522190f21a1255089303ba01e722fed18af067601e00230626e50e7481dca2ef61c2f8934c63a009a12568111884d7a212725608bbf833680891192d86008263212450),
(0x24adf09a351608b2368a3455e668e1265676f7cb38135a3cc92319f8bdb3e1168d5b,0xfee06823490123ac1a6079cd0887017149af2231f1055897509dd848850865046d4263212450),
(0x1250938d1a24c59c09ac922538,0x5c506980d2f441e045d433310e77033b60f65077b0bb8855a0585f1c8684954224c04d318e803fb462bc10ca03af0e76024b61802078008c189b9439d207728ab04663212450ced046d41dfc19b40),
(0x92849c68d1262ce04d6491,0xb8a0d301a5e883c08ba866621cee03bd844342d6d34529b3348548642639968677415822f00198c80c18a48a190d092a844981dfc04d318e8029a85dd00fed18af043281b9439d207728e6d00ebc39d8092d86768236a18020)]
private def learned88 : Array (Nat × Nat) := #[
(0x12511acd1b15b67b0932b3b7be135a3dd5ee8b5,0x323e0f0f28d108948436a0ad815b18ab0444e8468313f60cc64162c4cb8189b0909810c872550),
(0x49424e346893167026b,0x93c04ed31e11813c84e84f00127f9ab4ce35027aa27d604d78550e4ae038be83f4422122e5b1992052ec663231af156091e2096c62ccd38dd0677c011624af23cc91c108c1259de0ced049305bc8190d0893046441dca2a6a17f68e0081fc232ee18af0462061940fa9141d0e7481bb65335189f0bbf81df8320d0774066d033b011b50),
(0x6f84d1aaf33470932f7c26a47944f1eb2b5945aacf0966f18,0x140405b3152309960e29c2589114b9d3042300112c00de812bc59a82d3015b4883c09a7a6ef61a0e8b8f0866413190),
(0x46bdf09a362b6cf65799a3849959dbdf2ce04d48f2349c4f16b28b5,0x1939028a806f413782b16132b8366084e82aa400da9886806ae6f432cf083c004fd823ef236e132e050c8741d16e509d78636a033209940b8f0958233190),
(0x1be178b2bcc96a029238c4f26f717d6ad5e7ca70f19,0x6cc024a0d5b0668232e29615cc6ae0ee51),
(0x37c2af3014d5e96b357d25992c4d6453c,0x501016cc548c265838a709624452e712c0),
(0x6f85e2caf3126567405247189e2d666f717d6ad5e7eafa538,0xb660baf12ef911d485dc67050cf204600037a04af13f60b350597025c516980bbd873c6012727728c6a4624c141d186502b0466320efe0),
(0x235ef84d1af1623a8932b3b7be59c09a88e28f2,0x2ef80bb8cb6621bd05d78b350537625c514718ab6048ea4d981782832d0f3ca0b69107812214443425d434529b6b4b3c408f715608cc6426482571157c09734d0102ae9092a83b945dfc11a9189304bb854d42ee80a0e8934c63a010ca071e10cc81fda315e0),
(0x11af7c268d78b11d449959dbdf2ce04d4491,0x3bd80b4c4f481432186d404a42ccd013a12b0443b2531906a61491424b619e604488c9541dca2efe0),
(0x8b28adb3d95e759dbdf23dd5eeb3c,0x1dec0f4811ab90948436a0ac1113a14c64162c51361),
(0x24a1271a34498b38,0x26320e5b3560915c4599a71ba0432167a0095e470423049679c33c0124c1c86849541dca2efe02698c7402590119106f2060081fc232ee18af066d033a419d80),
(0x49424e34689304d6491,0x6cc026f0de002ad832d318c18a48a05c52ced06740cba069af19530388c70ca190d0893045741fda315e0c01037285dca39d8077b013d8642e19e9086503ea4507439d206ed94cd4627c2efe077e0c8341dd019b40),
(0x11af7c268d36883451a2cf625ad676f7cb39135a3dd5ef59e,0x6cc03208c19859d0310e0c78816884c23013a0bfb45c9232170),
(0x24a1271a3449826b,0x43d09af0b62462fa0f3f19920188015b019eb02e2967a0095e47042304967a82498390d092a8449822ba115e08c88134c63a01802090683ba012685335189f0bbf81dca39b408650674833b019e90),
(0x3c595e719d01491c4098f1b,0x3182b94c7822c9a0),
(0x3c595e6f1901491c409917d,0x3182b94d52227120),
(0x11ade2caf325ad676f7cb3946b80a4d2a491,0x3660137861b53cf703c0073da02b136f391740d81c0e231c32822445b942ee5177b013d8642e0fa9141d0b76ca66a313e177f03bf0641a0ee80),
(0x8d668d468d676f7d37a34aa3dd5eef5b,0x23c4075e05a21379cd84601c90),
(0x1250938d1a24c,0x130068320d1915c4a3f00e5b156c009d0b3e005c52cf4012bc8e0846092cf78022c64fc033205288b8f0b3d812170cf48676033a410ca04d38c930721a125508c883b945dd00efe02698c7401fda380207f08cbb862bc19b40),
(0x1250938d1b7bf5be356e30137d,0x2de01996497e33ae98c7c51b0512824f6993ec0b3a190d05350bba01fda315e0cda0600833e211f50),
(0x92849c68dace5efd6704b5,0xb78066592370ceba7107218f88a146650114e11b811d50de1419f2042e9bb8808880aa21a6181b5064f6206d19818643409a631d005350bba01fda315e0cda0600833e20f711),
(0x49424e346d672f7eb38,0x1c1023ac0ccd2574899b488ae59f309260e00825dc315e05608c82c1dfc19b40),
(0x11acd1a8d18aeb3d95e759c59ca3dde74b3c,0x621c0094382c062c12f9ca3ea023d30f211d549582320b06f41474017943255027f8af804c5c52e51),
(0x46bdf09a3492a24d7ad9b5d1ee93979d2cf5ab73bf,0x19740be710200c4b89666421c191613a708be600181),
(0x11af7c2495126de7cdae93979d356f3c2b7b,0x200365ca63a2b3325f3890041e24312e2),
(0x11af7c268d468b3da2beaf324a8936b3826bbdf9b5d1ee93959db56debb9e1,0x130c0a6b35131b8a48f026be713d21046448d46c00378004b4465302c5d21c8908781d386b443c16067dc1582320b08d802f2857c0325509178bbd416ee258e1),
(0x235925449af5bbdf9b5d1ee9396adbd7673a8b8,0x6cb80100639e0b3324598bc484ef6221c1),
(0x235ef84d1a8d18adb3da2beaf324acd7449b59c135defcdae8f749caced67ad5b,0x2128130c206832cd8ab60c0800e2929688887833f20be71149867e018b0275b2cfb02f80645e2ef509920beb456ee258e1),
(0x49424e346d6704d77bf,0x62c00464ca8047a4138493a70d800782c07c9844b8488859fa0cfa848bc5dea0b7712c7093fc4392070428eb02ba44ba2466d28e303c2824a603071317167d01bc8190d089303b945e7224d318e80600825dc315e08f4846441bb65335189f0bbf073e20be015608c82c1dfc19b40),
(0x1250938d1b7be6adacf0a7091647c09cca7917c,0x4d103c64463e463a1c8f1bb8809a631d007f68c578336818020),
(0x49424e346d5eaf7cd596adacf168053848b23c84e653c,0x920002c191d0cc8c462523b31ba74a3082fbf15c791fc88d9a74c2318f8bd201a7a4ef611ab967f0321a125502698c74014d42ee807f68c57823a639f103451aba4336818020),
(0x24a579a34ef7cd5b59e14e11f117c,0x2688063e4f1913ae898e844340ee20)]
private def learned89 : Array (Nat × Nat) := #[
(0x92849c68dabd09aef7cd596adacf168025529c2458e2c8f2,0x33b20f00177b09b7086ae4f441cff067f41a22268a31cc82ba409a631d009770a9a85dd00fed18af066d0300411361),
(0x92849c68dabd09aef7cd596adcdf49224b5,0x1a4e0fbf1cec81fc89e0034c2336e13d201e882ef6177108224f3fe094611a68849c95a0532d289b081b466060fd9292a8134c63a00fed18af0474c73e20ac1177f066d0112238020),
(0x49046d368b5656704b4,0x2e881ca8a38c02452),
(0x8afabceb3cb3c5a02dee2f55e1,0x3c00029a26dc2308928980b364f2c1),
(0x49424e346d6704d6b38,0x2e60c1429028d3041bc226be04c30e8081b58221a01ab9ac745dec009a115293d205aee021c11290b3341bd049ed33cc91c10a65a5a0010368cc0c1fb25a0103af0c6d4134e324c1c8684954224c0ee8079c8934c63a00fed18af01bc8b3e20de40c0102f805582320b077f066d016d20f4d0222001485f9a39fb0),
(0xf16bdf56796728f347bc5ea6f697c,0x3c00029a2148203d128980b364986235f1bbf81e7232920),
(0x8d6d5b36b92652fa53c,0x5cc182852051),
(0x24a235bc5849b59cbdf2ce673af1968cc4f22f4538,0x2d60cd28212814d6298615dd9c56463445a050d02036b04e880b1d179680430a4d027ac0a751846c9dd00efe079c8c7a42322120b05b483d340888005217e689744a38c112606f201c10a3ac0ae9133694bb862bc12530),
(0x46b67b457c49b57a6acace4dae8f79cec5e8a7337b,0x130c00ec353599e00c21859a5198e81eb01e0e54aa0),
(0x11af7c249523a8935ab66d746bcdf56f737a,0x1446135e15a3081004f8e39f716f38b51c056208b6006614a98260411211),
(0x12511ade2c24dace5ef967337d78cc5e8a7117c,0x6818096e221a08908bcfc641a0ee80),
(0x9288d668d78b0936b397be59ccdf66f6f19,0x130c00ec353599e00f34a2ae0316b01420131e1a090d038bd0c9dfc0f3912698c7402416070428eb02ba44cda52ee18af004308f5814aa05b483d340ba251c60929844981bc811211),
(0x49424e346d6704d737d,0x130c04b8353599a0cb34a2ae035b190b5824544fd80a5e0bbd87414010c23d6052a83410021c15a2104f0624229a719260e43424aa0f3918f484b2023220be015608c82c1dfc044407e688c7ca5de03ad12e894718224c0de405b4867ec1e9a0d4e27f089c10a3ac0ae9133694bb862bc18020cda0494c340619f10),
(0x24a1271a36b3826b,0x289808d46986278001e04c71a60c43850848b0249c51e21aab81d7834160de8238214758165825161574897448cda51c601229494c3406044407e68e7ec1f102de4089303bf81e7224d318e804bb862bc120d0774066d00eb251d31cf88269c7004124c1),
(0x24a1271a36b397bf,0x1e00046a21c8928980b36498623c09a128d678206835b81b16065a232981342993bccbe6448118df848b0249c4b3303be09a0c839204ff15e50b7a08ae24d4c26a7119b49e1412530183898b8b3e8190d092a83bf05e7224d318e8060081fc232ee18af067c417c02efe093f06830232219b40),
(0x24a1271a36b38b38,0x36b0340a4b1d1a6083b408d7c0e6b12e892d24530c268321198818c74040571210d017f85a9848d8132b90d5ccd1449ed362c83bd81344132d27a40bc644912006d198183f648ebc25d40d00846d4134e324c1c868449823220efe079c8934c4de459f106f20022c54a22ee80222001485f9a299318e80024056d21a0d07a6838f0b4180fed18af066d024aa18020),
(0x1250938d1b59c,0x4c3029acc97079a5157018b58245454bc177b08430b41411211d0401d7851b031e205a2135200d0643ad12b8935308ba24d4e23369471824a61a0e022202da41f9a3a0d093f038f0b4180ac117a68482c134e324c1c8684954224c0efe079c8bfb463d212c808c88379030040fe119770c578336819f10),
(0x49424e346defe6fa4b5,0x43416622b6e12ff9194c9b3266d4193d8b2e066060fd927728bbf0736811d31d07827b4cb3a18020894113ec321a19f10),
(0x24a1271a36f7eb38,0x70408eb0333495d2266d222b968401c462f7119260e0081dca32ee18af0683c158234bb08d8048341dd01188199a8c4f85dfc19b40),
(0x1250938d1b7bf,0xad802f9909d086ee2c2324830b7a08adc718603821104881a4446a28f7848b030ca25b615fb9154c5c4610323183898b8b422027114d38c930721a04d318e804b2023220de40c01048341dd00934299a8c4f85dfc19f106e50e83c1dca39b40),
(0x1250938d1b37d24892d44d6d5b,0x6800110a1a12098c844d85fb259f10),
(0x11ade2caf3bdf1245678b4029c467dab4f19,0x22ac0c7e29bc13451b66095d201b5304490d5ccc742ee51),
(0x24a1271a34922b3c5a00954a70d5a,0x941024d82ba41aa24d2725040c538166245ab26cc09f785c94284b35b4883c0906e79d907a403bd8742809321c86849543424127b178009b709b9424d318e8011885b326cb81d0783b94736811d31cf886008263211361),
(0x49424e346cdf49224b5,0x38f026501a1311f78e854265a406d198183f649fda315e0cda0600833e21a0f0),
(0x24a1271a366fa491,0x574847584cda5a160c0104bb862bc19b40),
(0x1a4892758136cde78b7d9e0,0x27813b45e9e249e0),
(0x1250938d1ab38,0x274068e18f088e3a3a1808d40beb026bc331d08be83c50a64814bb198c8c6bc550e4cab156091e208bce4b6316a714718199a71ba07ec8a190b3d00de823821081c742e075e18da83790321a12550893046441dca305e12698c74030040fe119770c578231039f107d48a0e8741e0ddb299a8c4f85dfc0efc190683ba033681a120),
(0x11ad9ed15f579893673ab39369a3dd5ef37b25ede7af40f19,0x29ac0218498610ec0669441d86d8e078c13d0ca62834aa0),
(0x24a235a2c99ed15f126ce7567269236ba3ddab737b5e012f62f757a,0x25c026188d064a6b35b1904309fb007ac01d68e694510a14aa0),
(0x24a1271a366fad5b,0x1c74235e3a1803c41179c96c62f1817a60686c1dec3a1a09af09f1c4f006a43329f8ab80cafe7a080561023604a2c390d092a83ce449a631e90964046441f52283a1d078376ca66a313e177f03bf0641a0ee801229269c64982d4e27f088ea4950e45d128e3044981bc8031f2977837a08e0851d60574899b4a5dc315e0cda0494c33e211d005a2104f0743218020),
(0x46b67b457d5e624d9ceace4da68f757bbc666f64bd,0x1a1a03c01a90ce63a11cf1),
(0x8adb3dab3b7be479a3dde328bc,0x13a006d4c9c845083)]
private def learned90 : Array (Nat × Nat) := #[
(0x456d9ecb3989c2f022fcf5a,0x172069f8b624502442742),
(0x24691acd1b15b67b457d5e624dacece76f7cb39369a3cd1eef3889c22e1ab4f19,0x1b300401341018870743e00cc2d0e8b380ca7e2ae032bf9e8781bd051d00),
(0x9288d68b267b457c49b39d59c9a48dae8f78bdcdec97b57a,0x25c026188d064a6b35b1904309fb007ac01d6883c0334a34aa098e82814e39e32af0),
(0x24a1271a366fa4bd,0xe3a11af1d0c01e208bce4b63178c0bd3034420a0539af0cc74239e27c71c86849541f5232af06a713f84550e45d126f41308443e24ef61d10068701688413c195301c10a3ac0ae9133694bb862bc03a928e30494c224c0de40d09020e85bb65335189f0bbf0741e19f102698c7401e722efe07728e00824982f3f190683ba033681a190),
(0x1250938d1b37d,0x2e80b69156088eb4e632122a078a094fcb4440ef61d100687016884f3f109e0ca9824982ee5179c8c17849a631d0090683ba010743a0f06ed94cd4627c2efe077e0e8481a9c4fe111d491744a38c112606f201c10a3ac0ae9133694bb862bc18020cda0494c343219f10),
(0x92849c68d,0x308c249c42741aab81880cebc1a2306f411c10a3ac0ae913369494c34321a120d07867c412685335189f0cbb85dfc0ee518af066d023a018020),
(0x246ef84d18b38ace5efca70f17,0x45e80cbe2e6d122201228e59e11d426ba8a8505fe011da18da82e8863e013311),
(0x48d236ef84d1959cbdf94e1e2caf2,0x5f683a58d87451d412221197cc8b2517a09d500054dcda31a8142c0b188dee84d4f1162847685e9a02711),
(0x91a46ddf09a3167024c248cdf6b397bf,0x57c1f0a2f48055103bd85dc4385f1d13068940b8a21a112ce8464c08ae24401),
(0x2b4da2c24cbdf45ea782b3c38b2decda26d2,0x23e80caf18ac9344446e2122e296d132a8c11602481),
(0x9ae2f493c38ac5f4052054,0x54a82edc4e2668732),
(0xdf09a31a2c24cbdf012a2f4b199dfa4f16784b236b11cd1706d1,0x176e0793349f1647c4e0a3a29015280868528a486b3d1403ff4622c3193099888a20467c22372),
(0xdf09a31a2c24cbdf012a2f4b199dfa4f16785382591b588e68b8,0x47d022b24caf154f034445726437103ae8b2a8c4902ef118e2068a8046e533115350cc404510233e1),
(0x2b4da2d7be8bd2cf0a704ae38b09500986d2,0x2a781a22237100d8932a8c11602481),
(0x1234491be13462ce04997be02545e96333bf29c12b96fa6d6,0x3452021a1152808ccd28a52f41d160088c0e0a11a2002a068ac19f6233e12e88c64c23e01331100c0a5c04b8a245712200cc7810b040152),
(0x48d1246f84d18b381265ef9ab2d5b78bc57d1f0538,0x11a2068b816ec1b0e044a1d1682b181a900858200a933a0632612ee17700cc405f9a32c7128c03f485ff431da119c0c79c1aea2ff00),
(0x15a6d16bdf45e96788f80461c585206d2,0x26d41a22237108b08b2a8c11602481),
(0x48d1246f84d18b3812612466fb7be6acb56de2f15f,0xd1480a94043432ca10751cbd0745e0d2029710b61ca25e1181268b947601e0a132d0d1703eac4cbe25c5100c0ad14867025c408c984bb85dc0331018f804cc448ae2970122008dc063b42fd218f3835d45fe00ffa1),
(0x91af381263d6f37cf1758cc578da626f,0x17b8002a531e2a7b22514645c4ef10),
(0x1234d184915acb565ab68b157b5784dae538,0x115902dd8345c05f00d87014b0bf105f5625e0232f8b73c8914639c28c98476865dc2ee019880c79c259e044a1),
(0x91a2483576f84d18b3812623d892337d7adbd66f7cb596acb56eb3cf17,0x7ac0db3168013df05f564e6c024f8b61c50384713168b932d09f904f050996868c80f5803291d188166c98684aec059b0e8c00a300fd213179479c1aea2ff007fd0c64c25dc2ee019880c6d423e0133117e68d2a806e031da1),
(0x2469a3049849178b3c65632538,0xd4f042c1617d002a51930),
(0x91a6aedf09a3116a8f69bedef9ab2d5b9bdbc59e32539,0x26bc0e9b015181ff0471a09382923898a801d242c5178a90c701ef82e0318f00927c454a481c25748e410245c0d17278284cb4232612ee17700cc40695411260),
(0x12348dbbe134622d44988f6248cdf6f7cd596adcdede2cf19,0x1fa40fbd228c08b143468385f4d1a844f4632611da1),
(0x123516b57a8bdc4f233eb3d,0x92003fb9b4c0c52068713),
(0x9acdeaf7d7bd24f00a8029,0x72b838cc88ea47133),
(0x92849cb3812623da6fb59c,0x54a122e0d1c00eb48fba470508d1014f41a042018178c8b784746e0f0011831491410384ae910dd918d89a1032471a0e890c05fb02f4414d883d941dec2ee21d1b02d8c6352234d1893068cc06e02052122202da412f60fcd1d1382b0457c02f4d090583790227a29a71c0106434232611da17f08cbb85dc0331014b809100649831c208f804cc4744807041),
(0x91bbe13462ce2b3b7bf29c04e1a34f17,0x36b8472c57fe0aeb08b7900cc42e22af1233308e70ce024c8b173a888008d784e6d17bd09228e59e0d7519700653c5fe011930),
(0x48d3576f84d18b38248cdf6b3b7bf,0x9fe09af910581d82239c36e90322c4d8c220028ac9127c5cda2d1701cc84b3c15d20ce716820022483744ee204830aa884fde601537c2944d450b02cb817728e8e8064a26fd11f791714451034bb00d0893ec0b3a11b008c98476865dc2ee019880c4405ee2245712200c70823e013311),
(0x12344906aedf09a3167024cbdf22c55ed15a8bd2d65ab2538,0x49f03898bdf00e0a11a2002a027dc0f580e031d16819e464ea2198017a1229019164ce811ce11228c236519308ed0a5c0488031e709638a79ca3e013311),
(0x2468920d5dbe13462ce04988f6248cdf6b3af17,0x127c1ef81a3804fb83eac8e0a001815a29361c4cf2219104978a684a45c0d1724590ccb4347811a9177882da412f60b4704f39116c5fa42fa61188918bca3ce0d7517f803fe864ec319309770bb80662031f009988a5c048803a3b0),
(0x1234d1957b,0x42c046f422d613191)]
private def learned91 : Array (Nat × Nat) := #[
(0x48d236ef84d18b3812623d892337dbdf3c59e32d5b,0x346c088501b80c768747c04401),
(0x236ef84d1915b5ac94e11e46b389e46f80ab59f,0xe0a1463856c0cbb85dc033101),
(0x1234d18b9dbe022e73c253c,0x1de836c08b7640543),
(0x12348dbbe1346093092359dbdf3c59e32d5a7cead662f4538,0xef40a922e963434924a062b23a4106cc16900046e2b9b18a0031188f246e111678146f45a2e051227ba13ef4969027c20351132dc42be2ae901628322cb46820892c2fa0e70a32612ee17700cc405b942ee51),
(0x91a46ddf09a3167024c47b12466fb59d78b3c656b317a,0x3df0058a049f1923964100c6c251504490890893782cb410a6936609e0021b5318311698d3424ae9168b94cb43484119309770bb806620297012200b7285dca2906137e8e8fc238411f009988bf347476113d1),
(0x236bc59e3317b,0x16283ef45e860fd22),
(0x24691b77c268c59c09311ec4919bed675e2cf19,0x3bd02a48ba58d0d2492816cc12b60e2b231a229969345c15d2079d028913ef48b4c31bd16e9016480d444cb7142c0a3dc0bb0041608c10456c34863a44048309bf4747e119309770bb8066202ac11d1f0470823e0133117e68e8ec227a2ee51),
(0x2469a3116a491acebc59e30d5b,0x3c00346e2306292282ba45a10341d14d88221407de11da1d1f037285dca2ef61),
(0x12348d668c45aa3d892359d8cebc611aed59,0x346e0b1607800a6848c6c430629228496c248e2d3d04d884768747c0ef61),
(0x1be134655f55e4f4049e567d638b59,0x6fb06231322c88682c9c1),
(0x12377c268c7acbc5aafaaf27a024f2b3e53c,0x149e046203ef14534010c2dd2047b8692007f2685918c9868f810b02d4f1),
(0x24691b77c268c59c3c5a2f6d5abcfd5f4decaf2,0xb660baf1275111d48e26649f07be046880e0a1a4906cc0806050966d3018d40cc905ee84fbd2162844f46326097012200ab04747c11c208f804cc4635231260),
(0x91a68c45aa3d892359d78b45eef3eaf3,0x1a600871392282c5813424ae9131b13420648e341d1),
(0x49424e59c09311ed37d,0x132d068b8049c13601a4a1d2582da441e05a4703310e9181dec3a4506e50bb94747a1a3b0d1c83790227a29a71c868464c25dc2ee019880910055823a3e09260c70823e013311d12022444e0838020),
(0x91bbe13463ce2f7e8b1adf8954a6c539,0x33005389a44d4506ed622a00cb44620e2b091),
(0x12377c268c59c23da6f8f17,0x15e2003321ce19b7cf49a11e1168b8322c5cbc0f7a12f9114bc659e0ba2200f135d45428628737f80464c25dc2ee019880c7c02662311017b88bc280ebc51b50),
(0x24a1272ce04988f6,0x33073c1829c54506b50176b14b44620e2b09191e1345c15d20ae828bf06898862634c3131b0be149f2611f701211216048884be010901388cddca3a4e01b819d789e141a4c03820a69c7004124c1c868464c23b432ee17700cc40636a0f7118e1047c026623a240),
(0x12344906aedf09a3167024c9bebc5ca7359c,0x1cd80d0036fd910005ef8249f138989eb006523a31061a12bb0166c2fc82782852a80a301a30050a0911017c02ba218c984768636a0382131792b04747c11c208f804cc45fa42ffa199683f3456d2059d27d30c79c1aea2ff00),
(0x1be113592566fa53d6ac80a4daf3bf,0x7ac03899a5cc0e0a00181),
(0x12344906aedf09a3167024c47b9a426faf17,0xe2607ac028a8224860b24ecf3d28824bc493e122e07be0354002d62af2018890764b4a00b6906c8922c8665a059d296f02b401f4c262f21c10c79c1aea2ff008c9825c048802ac11d1f0470823e013311),
(0x49424e45a8931e2d7bf29c04e15e604b,0x67501cb068da39260e43423261a240),
(0x48d1241a31e2c53824809b8094f5bcdf356ca78f19,0x18c16924cc5335788a94183c444a22dd92b1810b04015271b8bce45aea43822),
(0x91bbe13465efd678f18,0x2be0f8517a402a881dec2ee21),
(0x12344906aedf09a31670f1629c24e277e4901370129e3359c,0x1e2a062a170189774c54a449f1c8201c1423441a5414428111023a8424215f00c64c347c11c208f804cc44c6c43822),
(0x49424e59c09326fb7bf,0x32e034ac0858200a938dc74aa1a5306ba91e64870445c5156808684506c04fb02ce8115c4880312607728e94809e42ac11d1f0470823e013311d2786890321a113d14d38b7903004124c1),
(0x6ae135ab5de2c2546aca4e00a8af2,0x49f0c8203df0136222c50),
(0x1be18afdef8a7337b136ade8d72b17,0x135e074d80a8c11322d480),
(0x2469abb7c268c67b3c591e77be24894e44a86d36adcded5eef19,0x4d781d3602a303fe08e34130c2a2636781a16074b2062a05960bc549f12286b11529127c4434190402d31c64c1e72322e0893052a81e0a0fc82),
(0x48d3576f84d18b3878b23cef7c49129c8951ab2d5b,0x2a501d6968e01fb0201810b88b4c042be278b27a403c64746e0f001183110c05e882f65077b0bb8874b401bb231b1491c74b00f050a5500dc063b43a3e04b809100638411a9192281f749fc232ee17700cc406326008b19170449823e013311),
(0x1234d5dbe13462ce11ef37d78b23cef7c491,0x1dec11ad22d310060436a0ad8113a10eb443b2492f12220e96c245c07dd25b484cb4248a05be35680464c1fc232ee17700cc4052e0244015608e8f8238411f009988c4981dca2fcd1),
(0x1243c5892026e29c3c640946d6,0x18c16924cc5335788a94184e51260),
(0x2468920d5dbe134622d5e2c490137356dab337b29c3c656fab3d,0x90e135e13de80a8c1250649f144c898a80f9a0f1523d60380c48943a5d03e18a29c0520719308a38bce469540858200a938dc5aea43822)]
private def learned92 : Array (Nat × Nat) := #[
(0x48d1241abb7c268c59c3c5af7c4901375670a70f19,0x24d410d63a56210d039ac46ae7a5e06a402160802a4e3712200bce45aea408b122203f3456d20f4d0a550090857c031c208f804cc44c6c43822),
(0x123449068c7ac92404dcd597bebde809453c,0x395c198a6e69215281abc5c064bf4202a11904437643822),
(0x48d1246f84d18b3837a92411f226e6acc5edefb3bf,0xa94075a5a3803ee91c1423441a60095b0857c5e900fdd18d6817144030319307f08cbb85dc03310122b8a5c048802ac11d1f0470823e013311),
(0x48d1242b5eaf48b578b12404dc6d38bdc67677c6d6,0x7820063178003314f46e28a7059483f448d5e2329215281744584e51260),
(0x24689237c268c59c3c5af7c49047c89b9ab2f18,0x11bd06980057c4f164829022793c549c063a620d30810c05e882f65077b0bb8863b43a3e02200c6a4624c01bb21c11022c63e013311),
(0x48d1241abb7c268c59c4df5e2d7be24823e44dd59c,0x135e074d80a8c0ff8238d04c30a898d9e068581d2c818a81e2a4b2c17018be24454a449f1c8203f209e0a132d0d2f8e98c2954024215b48111017c02f4d08c98470823e01331179c8bf344c6c43822),
(0x2468920d5dbe134622d5e2c4901373c64a70b3d9bdadf6b3cd59,0x226412504f1526cc1380c74bccf39142c100549c6e2d7521c110a40f4ba08a70),
(0x12344906aedf09a316708f778b5ef892026eacebc6577c538,0x24a01b3040f024428e9940520609836a40048073d00858200a968f8088031c208f804cc45dca2f39131b138dc5aea43822),
(0x91a6aedf09a31670f16bdf09ba33af1929c8951ab2d5b,0x1a59042c118a819e02f1525960b80c5f1222a5224f8e4101e0a14aa01b80c64c23b42f391),
(0x2ce1e2cbbe29cb5696f4b17,0x32d01b304899104c184805dca2f391),
(0x48d3576f84d18b3878b5ef84dcaf357bc675e3317a5df14e44a8d59,0x14d065a109085e002d98213a0aae0836a6cf021511a16074d00f1527018a4bc74ce11c208f804cc45dca2e371),
(0x91a248236ef84d18b3847bcdf5e2c8f3bdf09bab3af19,0xd98065a18260c240285821510886841e04885188e069a4265a1a6602bd138dc743c1a440d1f0470823e0133117728b5d48c6c43822d2e044f444302efc1),
(0x24a1272ce049937d,0x237a015f16980281450e2657a266a005d016d220f02d318bbd874d41a64031b11e648c5843822d2e0695c15d231260d2903790227a29a71c868110049e43a4f0c0102b04747c124c18e1047c026623a240),
(0x246ef84d18b3847b9a426f8f17,0x6bc073a9368cf1bc838215d1135d454286ff008da82b04747c11c208f80304cde1413311),
(0x125093967024c,0xc120de612578be4c0484444425f00b88cddca3a6c01b81bc2834d604f21d2786008321a11da17b88ab04747c124c18e1047c026623a240),
(0x92849cb38,0x1ef82368cda824fb0d2a2e9910f32408913828911017c0332d27358b2e0cea82d0215748bce45dca3126077b045381e3234c307f80bd204b5641bb23730b5d482be484e242c149ec4446294b25c3101b466060fd929970494463a63a6d08e10115c63e0044016f2044f4534e380209260e43426623a240),
(0x24a1273c5e6fa24c,0x9af01ea8063c0b46124903e2c82ea789704970ad1c48464397170a04cb403624a3d26391485c1ac625d0342886654219409a71c0103b806620213c198104484572209902953049d85f9a23072c8682914a40c1347073b947101ff0125c07f1049601aea512b04d98c93074dc1a240),
(0x1250939e2f37d,0x6690225a39a00cd281110125621e3150a0a8f4da222341157612d1c83662f6e07b58458466b8106a111f14bbc20ea324e17ec8e9bc238806e616ba948181ff0112b07e68cc08027829af107e0a6cc460e52a608908be205bc809a71c01064341dc033101d1f0689024983a6e0),
(0x91a46bdf09a31e2f37a29cd672f7e691,0x198029c5cf0723c25141ad4063ee0ed629688a68ca20e2b09150a1b45c0f2c66e628c984bb85dc033101),
(0x12377c268c78bcdf04985399bf1a41e3a8f6adf09bc8de6d1,0x9981b6e221431c3117186530201e06ba8d3d8561223a531439c960a2be122e287990690666229a12),
(0x91a46bdf09a31672f179bd12d6b3937e5bd3c766b66d0,0x18282d404e2c6e2736ba9291444284d7c2133004589f260db714d190e94d428757357788ccc45dc033101),
(0x1234491be13463c5e6f824c29ccdf8d20f1d47b56f8da226f,0x34e401eb2),
(0x48ddf0ab4de2f37cace1a411ed5be45ace004dcf38,0xe380e2c6ec225a80be4c070c49a3200f02850c50e6f0a0),
(0x12348d6248df09a31672f179be0932b38b7c9bf1a41e3a8f6,0xf00e18d09e63a926ba94a505f0c3a750d3a0389cdff05a730ae802e04a5360397272f12684a6622f0a06b18c3281fbe11f50),
(0x48d235ef84d18b3978bcde896b59c9bf2de9e3a6d0,0x2be417221a731ab9abb80662032761),
(0x246ef85e2f37a248d6711ee8b1,0xde607c982f8053465196150a198bc9f0c52761),
(0x24691ac491be13462ce5e2f37c1261246b397bf,0xc140e2c6b5017c986654daea5a7807139bfe0b4ee1a7603fd169c423ea045d2208889c4534e2f0a06b18b924619412de0),
(0x12348d6248df09a31672f179be093092359c,0x35d41f0c399513af03f3474f209a71),
(0x12348d7be13463c5e6f824c29cd676f7e691,0x33300744637c029f2616839d4749a66bc25d41c7845ef42b4b21439a64095c44d170cdcb2034cf2c66e626841269c6326133119770bb80662032761),
(0x91a68c9be56756f8f5b,0x31b03e1858462b4b0),
(0x1234d18f179be0931e36f5acdf09bc8de6d1,0xc5e0ba806ba8b9d424b0429f30d20ca50266232761),
(0x48ddf09a31672f591261bcab3b7bf78e89bde3e48e7ae2bce6b28b5,0x322c1b824daf296889ef85aaa0012006f01500925c28c715c992ab89c4e616e0)]
private def learned93 : Array (Nat × Nat) := #[
(0x48ddf09a31672f599be09311e46f2acedefde3a8f79ce89bde3e4ae2473d715e6f38,0x159c04a0049206a68a4b8555612d100d89173c10a20e772522969f80d32099021ef890445c9230ca0),
(0x24693477c268c59cbd644986f2acedefde3af1bac009bde3e48e7ae2bcde728b5,0x4b4413b002ce0767024b8610a30a555c9969f842dc0adf229b109c4630432af085081af0a66223df1235190445c9230ca0),
(0x91a4d11246f84d18b3978bcdf04988f23795676f7ef1d78da3deb0026f,0xb38125c29250968806c48b8a45cf0724003349cee5a800d3f835d48c5e2f97160903e3015e42d50194383b9c74fa01eb27700cc4064ec313b0d3e042840d78533111ef890445c9230ca0),
(0x246ab4de2f37c3483d6b37c8b1,0xe7505d41e3790c5e52761),
(0xd5dbe1135ace4a72491bdfa5f1eb48f7137345d66cf5d,0xf2800f82e6a323a931c026c80aab096881b54235231c41),
(0x12344906aedf09a31672f5929c9246b3b7bf4be24e5e3af1b7ad23dc4dcaf358fb46da2eb36,0x451400246c0436e099a60e5a2213616ac0cd914752583b048d8304818b01a8304919b3e04a8044da14638c64c1dc0331010b70389cdff051c41),
(0x246a2d55e6b1fce04ef917657c,0x114506021bb38cd3069d83),
(0x24693448d6248df09a31672f179be09309237bf,0x92e073508b38555612d10d42804d847524fc3294a0c2145534699005571ea100be00e7505e9111a8cf962d752d4103fe0a35231c41d40842840d784da334d08e9f01b2247fa2d3d82b7c8a6c40bf11ef8e53c56ee241111388c4f4534e319309988c608655e127616b18b6ac5c9230ca096f0459c51223a7a0),
(0x91a68c9be12d6b3b7be3484e762b48f6,0x12d81dcc85524b572522886f0cc406c72161180e5c903849a1231b13e185fbe0f1528f109d781dc033101),
(0x246ab4e6f97be9acabcd1a715a78fdf01a36b3a,0xb57031018aa4ed084eca1),
(0x48ddf09a326f957c12612e6f7c8d39cebc6e2b46d0,0x522841dccee63a8804b40b690caf44153149a806f0c6c424a207788bb9c666229cd06ba93e185fbe0f1528f109d781dc033101),
(0x2469a31eb337cbdf3c6cda735bce033dd16eb7c,0x644001219d9ce6525298134c004d841fe0c04073a83e88228a246a32511bf345aea4f8613af02f48a46c0bcd0),
(0x24a1273c5c498491,0x25300767007f819101f441145176518aa4804861bc3d450356053ce0b57213a0248ccc4064da11d492ab88ee6529417fc16a2403b25a8700bf1af489b2250a1078a91c2c9aea523603cb0c78863b82f8619448a734179a075e07e68ea1834f412de09260be205bc818020c8684cc465dc2ee019880e89024ec33840d380392461941a6e0),
(0x91bbe13462ce44984b0579d60163b13cace66fda2e6d1,0x3a702be44dfe326b03b39b18c1ab0275a27610c538471c630535a809c58dc4e61a427fc14cc445262f930),
(0x91a46bdf09a31672f179bd0930960af3ac02deaf7f59c,0x1a7707880ea301744199534d3885f8d09c51be02ed0917484e231ef02088b924619413311),
(0x248df089adeb2490bdfa5f1eb46d1137012ab7c6d2,0x73502aac07940196003e0b160598a691b25978860407522efb1),
(0xd5dbe1135ace6f7e26e59b345cd3257d,0x73504d90155612d10),
(0x48d23589237c268c59cbd6492a490479ac7d6377bf4be4572b3b9be7ad1b444dcf38,0x1a601808013614919b9d409b425e937800451440d06b5c300919ff81b8267252d478356065441a8e000f01500918e314e055710a1493205231189e8a69c63260d7521c1105b81c4e6ff82),
(0x24691af7c268c59c92551e6af358fac6ef7f15cacee6f84dd38034c9b4d66d35d,0xd300c04009b0a48cdcea04da12f49bc00228a206835ae18048cffc0dc1339293560751e001e02a0144f4534e31930),
(0x24691af7c268c59c92551e6af357dac7d6377bf8ae567737c26e9c01a64da6b36,0x906093a0294cd1d81a910),
(0x1be113589309617bf37abce4d3257d,0x41e01dd40e6a11670bcf4155612d10),
(0x12348d6248df09a31672f5912612411e758058fac6ef7f15cacebd6a73a6d1,0x5201cea2f00009b1b214f50a29d83d498318c95346aae3d4900ea49f8652941d480389cc3484ff828d48c64c0488260926ba9339c87044b7716d58b924619406bc2),
(0x12349a3be13462ce5eb224c2472bceb017bface89bde3e6f278ebc6deb88b5,0x264035003a7e1),
(0x48d26891ac491be13462ce5e2f37c12612411e77bf,0xabb02b38bba8092400ff14970a494155612d100d8917148b9e0e480066939dcb52a0f9716a80bc585e202eee17738c710352810a10d3e01af0b51a084f389d81044666232761785039246194060928878d0bc58141307178a93dac97a4466628df017685aea43822),
(0x91a68c78bcdf15e77beaceacd8da6b7c,0x6a2804e809233310193685ab02f00000f069f00188684f393b09998a37c05da13620ce102512275e0),
(0x91a68c9be55f15e715a58fdef9674b36369df0177cf1b,0x94c01d9c1e7a464407d1045145d9462a926ac0ad5ca0b2002433101b690c9b4275e0),
(0x48d1246f84d18f179be12e55e6afb45cdefa73a6d1,0x3c409e20645888e8dac42deb131014d784f422b57120388aa4de7a45d727ee03c005dbe31860d4c015e882a621bc31b10ea5c07524aae23b994a505ff0519409988af488ccc51be02ed09d78139a138404d18bf3442fc6f152),
(0x1250939e2e24c,0xd4483c58753210a107e68ea5802fc6f1527b59339c9aea470b21a090e0898141a8b07248c32824982f8816f206008321a13311d12069b827081a700),
(0x49424e78b9246f7eb7c,0x32ea09a31ab9109b0447c217e342798f7c63ea190d093b0b5389fc232ee17700cc407004128307c4095d4a64211821957835d492965251178b0bfe008ae52530d4d069b824983a240),
(0x494f179bd1238da44b8,0x5a382850e0d435571),
(0x92849cf17,0x8df051a81c94652c0e53035088d04a17052d1141e96a6c8944357222408c8b0249c5a9c078b0bb9c638802992903029149ff00d7522ba94a0c25de045724a594c8424a612511d4d03c2834e0124c17c40e4341dc033101d1204608655e1a6e0),
(0x2469abb7c226b56bace5e2c5399be5efeb3897a5793ce11679be,0x93e18750638010bc5556129807c38804c14fe029f3003891101f6422c50)]
private def learned94 : Array (Nat × Nat) := #[
(0x12348dbbe13462ce5e2c491bdfd6712f4af2,0x3300538b9e0c9e6723c268b82ba415d0517e05a808c4c5f2611f70d4f046a05dac485817ba14998820e0d4f1162844f4632611da19770bb8066202e2731c5026ccdff051260),
(0x1ab9672258137356d674028,0x28b010bc854a449f1),
(0x9ade2c97c78e81600a8029,0xc60826223a939a8e35231260),
(0x12349a26ae569ace516b59c12c09b80519be,0x7730d500c284088806c81),
(0x48d26891af7c268c59cbc58932491,0x22fc0ae831a813e4c35441aa10917031c016120aab096881f6015d22d081a0e8ea7c1dea114e05bb8b88cc50a4bcd2c32844f4534e319309988bb945c4e613b31c5026ccdff051260),
(0x12349a26aedf089ad5a6b3978b22d44dd7bf4be66fab3857d,0x8a700a14b5427231163806a885e7a2aab0968846441c4e638a0),
(0x2468920d18f1602512404dd9be7adb56caf8f1d,0x18c09cc4cc5335788a94183c444a234c12b1810b044a727388bce45aea43822),
(0x91a4d11241abb7c268c59cbc5892026ebdfa5f337d59c,0xd30044a15630174490b05294191b048c4050a114e1d5286a9008880be018c984cc45dfc0f3910b70389cdff051260),
(0x91a68c8adcdf16f959d,0x91b021605c4600851),
(0x12377c28b59c03d755ef9bf,0x1ee01c58d6a02f930),
(0x24693444906aedf09a31672f1624c92404dd7bf,0xd5386a980cfa4b77177289b2053667aa8031b10e0898b0254026ed94cd4627c2efc177f0389cdff051260),
(0x49424e,0x2250121c8f7a0d9809af08aa4c80e21bc34ec035201cd60b71142c11744a46c0f3d294a09880d60c2bcd03af06aa40ee650a10d54018d88f3243822d51831604a804ddb249a14cd44b1c29b333210b89ccd90313e18f483fe09e722efe077e0bb946322112608a38ea7434dc13311d1206434227a29a716f2060081f10324c1),
(0x127deff7c207567cabe4d6337b,0x1fca02d318f6093ec244a2f0a1),
(0x92af7eb38df0e6f8da28b5,0x8f6038c418cc2b4b18f81268c42202a143d5582e5866b0061803870ac3c722a4e6d1a7b2452840da31b409818207848ae324c17f18bd88194212df098803b80132a4ced28da83fc0013a5344293b0c520623c3aaa0),
(0x93ef7fbe19be8926b3846d,0x2d86123a09ac14b085ec4111e1),
(0x11617bfdf084e0d6206d,0x26c839b445a671010),
(0x8d0bdfef84e706af,0x587839b463d852d31),
(0x4957bf59c6f8737c6d1,0x10310d568ca4422ec323a09ac12e58355c2fe51d5781860322a4e31027d8167410a05aac09610a65499da494b27b104930665c119e18ab8328425be12d007f804520623c3aaa0),
(0x4957bf5796f8737c4b512412e0d7159c,0x1e4e138252850ad8c584a45a321b68268c21ea31f5036a09c385cda314a19818328425be0f62088f0eaa8047c524c1),
(0x92af7eb38df0e6f916a138,0x42208c703488a3e04d8010880d54c729e34da5d588154c9ef2112827f18bfc026861358140f0cc401dc00dbb08cc06ac00da8252f256514d10a4ec314815878b9b462943303022b8c930594212df04ca933b4a23c3aaa0),
(0xf1779c3d6f37d37c,0x4d182850d6966f0a0),
(0x4957bf59c6f8737d59c,0xb70809148a145ab14d5693e784aa6512826dd8466035600f270cb58eac849f61ab3004e94d10a4ec31b5077d0b28425be0ff008a40c3d4623c3aaa0),
(0x2342f7ef5ddf084e09709168ad2b496f8f40,0x211046381a444f7906c00ac3c4a5e4e6d1),
(0x24d59c45695a4f41,0x1f1c042219818c638229412e60),
(0x24abdface37c39be,0x8440f8e08c704e005ef2070e15878ead45cda3ab608f810440729e3ab408dd06ac8625044fb0d5983f8c5ec4099526769328425be11b507f80027495945344293b0c520623c3aaa0),
(0x1255efd671be1,0x2b8e0a1438ea0eadc25be09952676946d4013a5344293b0c520623c3aaa0),
(0x92af7f19d8ad2cf8a7046b,0x58a072592bb4a2de120e15ff8a62cde4e2ee004ca933b4a23c3aaa0),
(0x4d07adef8133b15a59f1ce08d4248,0x33e825d2239623e48bdd449a84159275792cbc620611481),
(0x24abdface337c8b5,0x5b5824d22e412b298c7b098cc33580d5d06ae429ec816510368c6d022fe281e122b8c9305ec40ca1096f83e2821ee331007700265499da4ff000c0008583566009d29a2149d8636a11f020880e53c4e861ab808a40c4785fc63aaa0),
(0x127d5f1671be04cecdf62b4f3c235125df7e248,0xe422082dbc1202013f84b402422099980df4df1c024528bf86ae8da8e418d12d38c73c165e254113670ada003542971226a10934994212df03778bfc01ec4009d29a2149d86290311e1),
(0x92af7eaf2acecdf4d5e4b5,0x16d609348b904aca631ec20b28c6d022902f62065084b7c1f1410f714ca933b4a23c3aaa0),
(0x1255efd6719be,0x4c28231c522502110594d1f1c1abd06330cd60205c7abc067d02cc45e4e0396271f8affc1b5a51ba0d5d847c0a61a011010d08e53c7566021603a183f8c5f1410f714ca933b4a33c3157065084b7c25a011b507f800274a688527618a40c47875541ab80)]
private def learned95 : Array (Nat × Nat) := #[
(0x24a5796f8337f59c8adcdec8d4248,0x6de000e4d56a350906129b5249ef2125d14f20c5fc6a3c56d604f48954cadc07519028510770449a5148187b8c418225051ac065084b7c023e2fd714ca933b4a23c3aaa0),
(0x9296719bf9bd91a849246d,0x9e4044a1c93c26b0551908a40c3dc532a4ced288f0eaa8208e11ac0),
(0x24abdface2b3915b,0xa8b83e3c85a66b961d6006afc30176fe5111f156282250510608d60285064982ca1096f843dc5dc009952676946d41fe01148188f0eaa835701abe0),
(0x24abcface337f15a,0x5bf0ae3a53f8e5be09952676946d4013a5344293b0c520623c3aaa0),
(0x92af7eb38,0xd6082facb5841abe08a40c478755411b00),
(0x12512d37c315b5c03cf1a7446b,0xbe6033816120b90896c62d6522388ac6cde4e314817700265499da4c46288f843d4623c3aaa0),
(0x49f9be4adbce48d4248,0x16fc131c16da0918448d8650a20ac915f0a5284618287a8cc20254810f805f38bf7c1e24524e2aab8328425be111e1),
(0x1255eff37d59c,0x249410341d6286b1021f00be715cb044ec02fc2fdf096c8c8b0249c4f1227f28d55c23941ab3318388db41a1809a303a19452064a61ac3065084b7c223c3aaa0),
(0x9296739bedf0cdf08d6f38,0x944107a2aac135091160a52c32560916049388bd821a204d0899b4921e1ab325c880d045fae332107068c99424ec31481984029a456366ee004ca933b4a4a60ca1096f844785e141aaa0),
(0x24a25a56762b5be1235adf1700f5b,0x7b68170c50d2203515ab919e4f2ec0b6e11d8122b0e638052f26118b8e451fe2f62058d9bb80132a4ced288f0eaa82276111f0),
(0x24892d2b3bbe19c02df1eb935b,0x67c00db99500933028ec1),
(0x1be179e56026b46f4,0x9358318c146c29252),
(0x1252ce737d59d8ad6f866f846b,0x944107a2aac133691a8488b0482d04ad9eb28252c325600e38eb241f2e209d1d64004b4a276122c09271555c25123ac70984029a456366891177000d045fae299526769494c26420e0d1932849d862902ca1096f8447875540f0a0),
(0x147d6777c246a79b246d6f8b8012ccd68d6c248,0x2b21796a),
(0x92967359ddf091a9e6d3597ad23d52364b9,0x2f2040d424943acc05f7918580ca827e81d6481c249f2e24811916049389e44034117eb8a65499da525309908383464ca0ca1096f83f945f46009d193b0c520623c3aaa0),
(0x24abdfe6fb7c2f38,0x3940d648195083be6f97130b0808c4aa605e4081a8554c359a0fe514a803e8c1b68009d114f9a43c3566499025c883bac64ec234117eb8a65499da445729298328425be124c1d6580c1c729e3148188f0eaa8358c1ac30),
(0x115a68b82b89a8b7c5c03d6eb7c916,0x4220737946381eda059e15af0b600472c513b0),
(0x56762b4d17df091a9e724d45be2e00d60f5b,0x492820682159047b16b3c0fec052f26118a3fc668c111f0),
(0x49e4b6cdf345c8d44d469d1bd66b8248,0x4198256cdb682b2f12361bbec4af851e800ac918609dd6311e1),
(0x9224b6df0bcf2b00f37,0x13a8318c9d96526b1),
(0x1255eff37dbe1,0x6b34105a0fd42d69036d008d46b962925040d075a2129610e38eb2835920f97104e8eb4021f00be71096944ec1fbe12d91916049389e244fe519840555c239412a409448eb3835960307177588d045fae299526769494c26420e0d193286b0c24ec2ca1096f80440729e3ac608a40c4785fc63aaa0),
(0x1255eff37d37d,0x2da0031a44d429c88cd005e4e119805ff8480ca57e315029ac885b4880812000211038b064e22fc007f28cc3425e00fa0040b8be100342226807bb004f05076132e065084b7c358601101ca78eb182290311e17f18eaa8042c1ad30),
(0x494b39acec56a33b13a26a2df1a7846b,0x41984a5864d601c718c40a66094f2623217258a33494a42bff158d9bc9c5dd62ee004ca933b4a4a6132107068c99424ec3148165084b7c223c3aaa0),
(0x24f59ce6fab3b15adf03ce48d4248,0xb30266057c601c727cb8ca58013a3ad11bbe82da0165e2159226a1494c26420e0d1932849d86290211017f188858261012a408df844ec21f00ae10367091a8649c5557065084b7c1dd6311e10c004b645fca31ca0),
(0x92af7f9be,0x124a081a0eb5835aa120905cb01f8848d4313b096c8c6fc249c4fe519840555c239412a4014f86b5025ca330205708060035a6194f1d63045205dd62ca1096f8447875541ac30),
(0x24abdfef85e7046b,0x47e01e906a0c322c0578083b4178e2b20108b14c9414d2266d258d9bb8006822fd714ca933b4a4a612640d61809c4676a0fdf08970cd8023ee1ad7065084b7c223c3aaa0),
(0x24abdfef85e704b9,0x12f002be083905bb001ab10ac94d0063301505077d8b2b491f04616058393f946a0e0f6804050814c4ab22b5012e30b1189d7647a413849447c237e122c087a8cc4024a6124909b0047dc259c0af917659ced426420e0d1932849d8594212df01a08bf5c625c22873a80004405fc62ca4050a1c990358617512d6b845205dc0099526769447875541ad80),
(0x24d48b91a8970248,0x44f42aa6824d2),
(0x24abdfef85e7046d,0x2a0e005319a010458a330103c1a810c8e80aa649e419278499404e2312e11439d4001c2a5ada0d6c86b6019480a14393206b0c2ea25ad708a40bb80132a4ced265084b7c223c3aaa0),
(0x1255eff7c2f38,0x71c13c00583995645fca23a5389f80ea0ab9c0616152f0eb6c02202a1437f18c3d446822fd719298328425be12640d61809c4676a11f70ba896b5c22902ee004ca933b4a23c3aaa0),
(0x92af7fbe1,0x37600af84159230c149289b00061602a012c1c929c04c424050b634c23e2fe5198402d4072e0f1ca095204a2475b812ce057c8bf7c1d96775128fb844b8676a0ee001a08bf5c532a4ced292984c841c1a32650d61849d862902ca1096f8447875541ad70),
(0x1252ce5e715bf9ad9a409a84b9,0x397809d245ec375d94b38237e0f12265084b7c06822fd714ca933b4a23c3aaa0)]
private def learned96 : Array (Nat × Nat) := #[
(0x929e719c169ca3e6fc0f9d,0xfef050f84a2c526e0c51165084b7c06822fd714ca933b4a23c3aaa0),
(0x24abdfbce2b3846b,0x89883d74007c00ed15900eb7c264a44e9172f10688b5bc130806810a9a44cda4b1b377000d045fae299526769494c194212df07e28c4dc249e1265017781cdc450e75000d6e82be457221276170a92850e290311e1d550499035ae1ac30),
(0x24abdfbce2b384b9,0x124a0b80b9858120821b716ce0324423e20aca127493aec9e5631bf08e883c4886823253065084b7c1c1a3265050a18bbc0e6e22873a800499035ae1ac30d6e82be45722127618a40847c75c00fd714ca933b4a23c3aaa0),
(0x49537a79c56fc49246f,0xb581817295694d00932a4ced293b0c520623c3aaa0),
(0x4682ce737f15cce08924da246d,0x81e845d86474124a193202790649e12650),
(0x1255efde7159c,0x19d02a06471b27f290ea0cae404e91565147c481da6ef3187a0185875c611981d710324475b401a22d7086b801c2a4c810652049d8594212df01a08bf5c636009e4192784994132a4ced250a18bbc0e6e228738a40c4786a0012640d6b86aa835861add0),
(0x1255efde7046b,0x590000e8cefc461719848c6fc0bd821a209840268454d2266d258d9bb8006822fd714ca933b4a4a6132107068c994194212df01778584835c81500093206b5c35860b91093b0c520623c3aaa0),
(0x1255efde704b9,0x13c2081a8056409104bef230b0259c0ca824a103f408e94cadc2116230b8baeca37e0f12287a8cc401dc0034117eb8a65499da525309908383464ca0ca1096f86b741320429f377588bbc02202a1437f18bf945f46009d1b0906b902a0012640d6b86b0c1722127618a40c47875541ae50),
(0x1255efde70916,0x13250a8218e94425224a1151f1120052a030f514ca933b4b5ba0a14314f9bbac450e7278004e8d84835c81500093206b5c35860b91093b0c520623c3aaa0),
(0x92af7ef38,0x39402b7099508ae4661612a981790206a15530d7386b9835ca0fe517d1802746c241ae40177826409722127618a408d045fae299526769115ca4a60ca1096f8447864983500093206b5c35541ac30),
(0x24abdfbd748d715b,0x5b1830809aca4fa706c689cdc303811481d6e84c2025480fdf078912c6cddc0099526769494c3586054f17938b0e0a56e11bf0aab86ba0194212df07758c47875541ad70),
(0x1255efeb3846b,0x7d700a7854122d52259012a60978e6b3911a41060c5f20066d2c0b02fc8702a0737170a932901d923ae907e308b2456366f2717700494c1fe63ad7077d0eb74245812b708df84a6c159451f12648897b0e59c150809908383464ca1ac3093b0c5205fbe1308095200d045fae2995267693c48aaae1ae8065084b7c223c3aaa0),
(0x24abdfd6722b6248,0x5c142e0811c6128515c380c3050f71d6e84d1824580aca28f8932444bd872ce0a8404c841c1a3265093b0bf7c261012a401a08bf5c532a4ced2d7501e0ce56e11bf012292e5802fc314817891555c25b22fe518e506ba024a61ac3065084b7c223c3aaa0),
(0x1255efeb3915b,0x925040d075d60b9600bf0c5205e245557065084b7c223c32d917f28c72835541ae80),
(0x92af7f59c,0x249410341b80b89148fec0b8d139b8bb2475d81aea0565147c4992225ec39670542006822fd714ca933b4a4a6132107068c9943586127618a40eb74261012a408df84b645fca31ca07ef83c48aaae1ae8065084b7c223c3aaa0),
(0x49125a12db37f35a37aa3ea6bc46b,0x1640066d23bf120b412b668911),
(0x49e4b425b6f82338b5a37acd788d4248,0x3268256cc9422b2f14b38bbb8491071c615f7905648c30424d287a8b28425be111e1),
(0x92af7e8f5,0x19501fa8461617659bf94639407e81925040d075de1aee001d18d045fae2995267694c24438e33080952054a40adc3154156f93f7c1e2446171d76830e0a56e11bf0aab86ba01dd63ad70d6e84c841c1a3265093b0c52064a61ac3065084b7c223c3aaa0),
(0x4957bf,0x2f5c24d6288720488ebc00ce851bb00298ad30946e524a081a0ebbc35dc1309101d1871c6a52061712b70ebb418704adf295b804b49fbe12d918df848b01e244fe519840555c239412a408aa0eba035ba1ad709908383464a612650d6183bac64ec3148165084b7c06822fd714ca933b4a23c3aaa0),
(0x494f5b235bce16704b9,0x9ed0a7b2266800da324e270f84520594212df098803b80132a4ced288f0eaa81f9a3af10),
(0x92ab3846b57912e0a704b5,0x127f035d0c8385c84233838d1164f81fd0006d198183f64a2902ca1096f8252c9ec409a3022203f3475e20f27111f1493051a66ee004ca933b4a23c3aaa0),
(0x24aace11ade70b38,0x4c741d460fac13fb8166413ec4c20398f82480813e736107b00bd0024c0121b116490ce01256211837211650016c631ba022b96bcc15a23af207f8049305dd62efa17cf0c520594212df01a08bf5c532a4ced23a19268c1a18044403d28bc9c623c3aaa099a8ca6c15ce0fcd1981044844ebc3af10),
(0x12556708d6f38,0x9f6061019fdca63e092026981cc3464362ea337e9166940592492b11df1b90896c631f3297802c6ce4d032530d7a04c081f421121150a09d785df42f9e18a40b28425be0ee004ca933b4934607a517938c47875541335194d82b9c1f9a3af10),
(0x92ab3846b,0x87c06b1057ce313b07ef848b0249c4f1229298555c236a3af5065084b7c223c3aaa03a19268c1f9a3af10),
(0x12556726f6f5f59e1ac08da4b9,0x16db020f9154851ec650a20ac91710e494438d2320903b80a0a524e28a40bd88132a4ced265084b7c223c3aaa01b683f3475e21af60),
(0x1255671ebeb3c5a012e0d70248,0x20f839b0c10e6ff9179609184584a2eaf2d6d19428a7223148165084b7c223c3aaa01b683f3475e21af60),
(0x24aace3ce16704b5,0x106409ac1418c35f005532d7b82e5828c4922518da04c0c1fb24f2208cf0c55c194212df03a196bd80ebc2a1414d183f3475e20ff006ec94d10a4ec314814ca933b4a23c3aaa0),
(0x93eb39be12352ce0968248,0x16e1012291428849a4f9e18a40b28425be111e1),
(0x49446a9be92d049246d,0x20c8106301229467862ae0ca1096f8447875541af10),
(0x127ef8496915f8be9ad40e84d5,0x12e817b44204233817e90bd00669c3361278b8c5205df4311e1),
(0x127ef862bf17d35a82b89a8f3c,0x118e0081032a8549245ed17b50210446702fd217f18c5205df4311e1),
(0x1255671e70b38,0x1fca125207b386bf435f8130a091285188d72c2b321d7d86be815482118363a12d8c430451ba01be9115cb5f20ff009260bc88132a4ced23a191ba81e9a1af603af0a8506290311e1d550268c1f9a3af10)]
private def learned97 : Array (Nat × Nat) := #[
(0x49e95923534e09a8248,0x519815f08a1446182),
(0x92ab38f38,0x292402042f6a09ac80ce05c5c31fe17230aa90517c03be363a12d8c50822fe407a19480c0c2c6b9628320ebec35fe0182268b13f9465e00fb207c2049a05dde12530d7f03e841428275e17f18c5205df4234117eb8a65499da519e18ab8328425be111e1d5501d0c93460fcd137503d3435e21af60),
(0x49559c,0xb960925005f865b23034178913f94758a155708e506c0035ec036d04d184520594212df088f0eaa81f9a3af10),
(0x12511ad670f3c,0x11ba0a6d1affc431e431127d30cc401dc00995267696bc436020f2717f804520623c3aaa0),
(0x12511ade70b38,0x98e83a8c1f5827f702cc827d89840731f04901027cdec022c924958dc9cc2306e4225ff92d8c63740fd9143214d841fd02f4009300486c76040eeb177d0be7862902ca1096f84c401dc00995267696c040f4a31c809188bc9c623c3aaa0981044844ebc3af10),
(0x928d24f3859ca3537c315b,0xc2004fb0cc7c0fee492027519827cf34a02c9249588ef8dc844b6318f994d841ec02fa107a00498024362a14118883be85f3c3148165084b7c223c3aaa0d8081e94639012311981044844ebc3af10),
(0x494f3869ca3e73c2f9f,0x98e83a30243027ab06378b28425be034117eb8a65499da511e1d55048c80ebc3af10),
(0x494ad926c5e7df3a8fb,0x8e7805481488003e165084b7c06822fd714ca933b4a23c3aaa0),
(0x12511ade7115a,0x11cf092403a301056219105ab8ec1451525b06071c8833093424d0217d0899b4a3c831f317f20cc1457fe3b0107938c4dc1636725300d110d045fae327618a40c508060428d33927084f07606075e165084b7c1dc0099526769447875e21aaa0),
(0x9288d6f38,0x360817273d8382c6ce4a61b0303af0c520594212df07700265499da5af10d8083c9c623c3aaa0),
(0x49446b,0x311089d86b2ce49c40f32aab84a98636a3b0808a40b28425be111e1d5503f3475e21b010),
(0x1252ce096a916,0xa190a3125b58532e0e41215a8c5248cf2219104998b71c9c7e2f2204ca933b493083b0907f801d78636a009d29a2149d8636803112d808063c8dd40fa617f403f64994212df08a40c47875541af10),
(0x9296704b5,0x26b0015905cb03dd428c489f113d58ad5c83227149140f0cc1463745b0a00c790ec086224fa617fc83fa023680fd9265084b7c1e44131007700265499da5b0907f801d78636a1af1071c88274a688527618a40c47875541b010),
(0x1252ce37c315b,0x6bec35fe0b960bc60494848866fe519b083d805ece0f4009300486c46220f9e1d8086c2424da2ff008a40c4787554075e18da86bc41a865b0b0),
(0x92967115a,0x7d301ba85f9c237d38c712cc463e04e3f1211004405fc63148188f0eaa835e20f8e08dd0115cb616124c1),
(0x494b38,0x361817273d8681d78636a1148188f0eaa835e21b010),
(0x92b7c315b,0xd7d86bfc1f420b960bc6028504ebc325212219d55c5fca336107b00c9385ece0f4009300486c62762a3d018883e7862903af10d8086c2424a61b0e065084b7c223c3aaa0),
(0x495be19bebcf122c0b5,0x25001d9e6175324190958ddd629af1d8703e986290311e1d55025405b8e5b0f0),
(0x78def866faf3cabe246ab3ed39,0x1d9e094017b5085d4c1de32320),
(0x24adf0cdf5e78916,0x68b06c4425e01b1005988b71c92a02e3f17758ec3c0dd40fa618a40c47875541af10),
(0x1256f85e70f3c,0xb5703d598644c760409d2980044e05f462fe5225919d280c2c3afb0d6d03f90660a3b1204dc099f04d882fa61d8086c2424a61b0f00d1149384278275e1d7886c38194212df01a08bf5c532a4ced293b0c520623c3aaa0),
(0x24a8ad135092ed38,0x267c125c297b010880dd4326819388b458c27a5148188f0eaa835e21b0e0),
(0x9a0f38be0246ab3f37e,0x116200ba802745280482b26db1bbac64ec31481),
(0x1256f85e70916,0x9240068c8c2c1b15021c80bbc1f423b1405988b71c92a02e3f11a08847c76120fd714ca933b4a23c3b0f03109486c66c20f4003a50bf945ece1b130d5501d7875e21b0e0),
(0x92b7c2f38,0xd7d8185835b40fe41d8b01d285fca2f670d89849384278275e11a08bf5c532a4ced2d7886c2424a61b0e065084b7c223c3aaa0),
(0x495be1,0x6b241f2e21c7204e8ca5835a006a1193584b644d8829cd0916049389fca338409840555c239412a6195204a24762e01101d8783f8c6290234117eb8a65499da5af10d8086c2424a61b0e065084b7c223c3aaa0),
(0x24a,0x396018e9eb68c34e572709868ebec413a513e195303e98a73e51622927083cc031e0da60d8c0494c361c1b090d8086bc419421276196f84520623c3aaa0),
(0x4a,0x24c21b190),
(0x2a,0x25601b190),
(0x49046a,0x10881b190),
(0x11a228f,0x1e3e1b1b0),
(0x116228d,0x24a81b1b0)]
private def learned98 : Array (Nat × Nat) := #[
(0x116628d,0x22e41b1b0),
(0x11624958ad924ab3ad9d3580920daefbf,0x20461b190),
(0x122a493,0x231e1b190),
(0xa356728b5,0x11961b1b0),
(0xd1728bc570d1a4d19ade6fdeb68b5,0x26d61b190),
(0x116a48d,0x25401b190),
(0x11a248f,0x1ebe1b190),
(0x15c48f,0x24c61b190),
(0x11ea491,0x1ff81b190),
(0x51e24e,0x5e1b190),
(0x91e24e,0x1c1e1b190),
(0x137a59cdf866fe8c0,0x26d81b190),
(0x12b2497,0x25f21b190),
(0x2f449b,0x261c1b190),
(0x91e8d5,0x26361b190),
(0x1272495,0x239c1b190),
(0x117e48d,0x26aa1b190),
(0x137b59c9c648e68bc,0x20e41b190),
(0x4f64acd5e9169be19dfbc61ab08c0,0x295c1b190),
(0x49ce6fa2b6cf63592bdc499be059e45f26fa6db,0x29481b190),
(0x93e9e1,0x1fd61b190),
(0x127e495,0x23181b190),
(0x92a941,0x22a61b190),
(0x93a9c1,0x22161b190),
(0x93a9bf,0x25f01b190),
(0x12fa499,0x223a1b190),
(0x93297b,0x23f21b190),
(0x932078,0x1fe81b190),
(0x932981,0x26741b190),
(0x93297f,0x26961b190),
(0x4b0499,0x9ba1b190),
(0x9320b8,0x22981b190)]
private def learned99 : Array (Nat × Nat) := #[
(0x932138,0x25461b190),
(0x160491,0x23fa1b190),
(0x1234e2f9bf48bb45f38337f,0x26dc1b190),
(0x12415aed1947934584906b14aca344a70d5b,0x28ee1b190),
(0x49848d,0x14c21b190),
(0x15e446d78b6f80d2c68c,0x20541b190),
(0x579d5e96b357d49e6f849248b1,0x295a1b190),
(0x1ab84d848f,0x164e1b190),
(0x91a8b1,0x258e1b1a0),
(0x4a8495,0x175a1b190),
(0x91a06c,0x1fbc1b190),
(0x11b5e317a17acace15ef59ddf04efc918938,0x29721b190),
(0x91a8bd,0x1fee1b190),
(0x91a8c1,0x26941b190),
(0x117248d,0x269a1b190),
(0x92a074,0x23f41b190),
(0x127a495,0x23361b190),
(0x168495,0x26a81b190),
(0x9388bdbd649244f7,0x29701b190),
(0x12706d76ac91ae2f6692,0x295e1b190),
(0x27006d079d26015a79bfdf0934516ad1d,0x2adc1b190),
(0x11ae2f49386ac934c490494,0x1f0405d1112401eb0982c68772),
(0x1be1bdf91ad1eaf1d8bd24e11e4d5b24c35649a6248,0x26f02e88b6dc02e648fb377a8311893f628e02d9a86d50364e0d5a2),
(0x6f86f7eb38235893a2baaf278ec5e92708f26ad9261ab224c,0x736826f464e602e036a512ce8a3302b9613f014568269042ba25eb16d540366251808f8033ac80b6510f1d948cbb85e443b281),
(0xb38468c575ef8d17,0x1b240152043ec11b611f02),
(0xdf0defe2b6f3859c11ade7824e8ae92d6b38f17,0x243a0b96069708b809aea3348298d16d5403663b5703870b9b46294330309288ed58110a1b3f122204b2409f611d42a5503f48450e2eb617f8028505ff4331909920cbb85e443b281),
(0x6f86f7e46b78b4df49182486adb5655e717a,0x5cc1dea05d124fd88970b66a08c11daa03bd8224c105e141b03568b67e24fb0),
(0x37c37bf235bcf0d246d149c0921ab317b,0x46a022be0aa202e88bb8876a48fd20),
(0x1be1bdf91ade7869278b23ce6fa48c56b89208dad5b,0x65f06311bf74458a1b4f16608ed6476a80ef60dad02214263213241893041784b3a08360),
(0x1be148aa3cd2719bf,0x2d6c06261b3508bf0ba341a8271d41),
(0x37c37bf235bcf049cf169beb56c498248,0xdad8158062722edd237596c841fc229361d9384bb85e443b281da1833aca21e3b291),
(0x6f86f7e46b1273c59270249,0xee2006a9aa8844802f5e135b94a7c22b41348215d14178635231260)]
private def learned100 : Array (Nat × Nat) := #[
(0x1be1bdface08d6f3c1275671e2d37d,0xdac86c90020e2d6d09288bbd836ba3b5a0daf0221408881b5c041b04c64264826eb2d9083f84624c09361d9384bb85e443b281),
(0x1be159c22c737eaf3,0x258614c33),
(0x6f86f7f15b79c2ce08d6f3c127457496b59c,0x56008d214eb9058a1b600d9706d70488843703223147ec48dc3b240121121401e141b5f05f00a4d85dfc1b58089c8bb74b6522fe11d9384bb85e443b281),
(0x37c37bf8aed674a704982369ad84986b1,0xb382a8c5cdc22002329927ec5cda31a81d9a83188dee851a40),
(0x1be1bdfa4562bb59d67b24e0930b3c2462bcc9e6f19,0x62c019c0cca6429414fd8ad6c962c5b35023710f201182314d0),
(0x1be1bdf91ade789158aed675e2c53849c1260490b3c236ac58d6c24c,0x4af0a5803fa836b43b51055103bd85dc43b63039308b1476c407ec1da181bacb642112605608bbf8263213241),
(0x37c37bf8adbce167046b79e093922c4b5,0x4d7002c609431db189868764808c116b6813585dc40aa2193d8841c6606125118e98ed9005166cb812b00971476bc1b3f10d08a0d809f6059d049b0bbf81c46394f3db0848c462722edd2d948ec9c01285b2107f08cbb85e443b281),
(0x37c37bf59c23462bad17,0x250a1b4c0736843ec36ae31f02),
(0xdf0defd67046b79e093a2bb37d49c66f9a3159c,0x4874172c0d2e11701319c1cda2d3a193981eb09aea31da1778845682690531a212406d541fa42885096483ad85fe00ffa161a8911036be331909920cbb8767e24fb00d98ed981e443b281),
(0x1be159c55e92b33bf27b23cdab048d,0xd98835b4f6483b4c0),
(0x16704b409c3c59166f19,0x26b8016304a189a489c6e28c11a550350c820e31600),
(0x1be1bdfc56de70b38235bcf049c916,0x46e0a58052b1f6d20858165c0a1a8556824462db401abc482c2b852d0090a2cd3d24560196406d78020e293618c884498329e7b6703d7186cc76cc016820d0893ec158231d42a5503c2846486d4328b006d941c4a2822104a11e1422203231198c84c905f103139176e96ca4764e1b2107f08cbb85e443b281),
(0x1be1bdfc56de70b38235bcf049cf17,0x3d706d9c76c2201e161a8c750a9540f0a150a0e53c036631f0087d8ec9023745b6a0),
(0x1be1bdfc56de70b38235bcf049d59c,0x1a860f0a0db08ed7c1df83b6b0),
(0xdf0defe2b6f3859c11ade7824e,0x25860aa202370bb88458a2b1611e41c6904528416312b00c62c0798486a1daf00a04369e01a1141b00a281c463b6c0db582b04638411f0087d8ec9023745b6a089c8bb74a51e3b2917c40c8c4663213241),
(0xb382680234270f7c,0x2a407948ec90764c03f707bc834b89c82270e18bd03d881fe011481),
(0x37c37bf8adbce167024f,0x94286d301e5223f70d930467065cc0e6d0db7013ec1e142ff0050a0c5206584311e1),
(0x5efde70f3d,0x6840c70530d1),
(0x1be1bdf84e0d6248d,0x6ab8368e1b490),
(0x6f86f7f15b59c1a3449246c3689ad66faf17,0x45e80cbe2e6d11209c7ac47ee31fb1db881110172c35cd17f80653c09f60e310),
(0x1be1bdf9a3427073878b23ceaf8af2,0x9d5047ec426e70fc1db8814684a4602c50),
(0x1be1bdface11e648d,0x1dc40aa216b69cb2c36483b4c0),
(0xdf0defc4926b539c11e1e2c48c2583c6562e24c,0x2bbc067b27580c77813582c4900b18a6a44fc04f391),
(0x37c37bf3468924d6a13839c3c591e648c57992c096af19,0x58c003252ba01328a5904210314e067b896ac8da833030dba81868907041da209b8b8dc767e31c72),
(0x37c37bf346acf0918f18,0x115e10fc07a402a881dec2ee21),
(0x37c37bf59c13d4d1a2492361ad48e013839c4efde2c8f3cdf22d51af59c,0xcf70af000ba0d2c862b5195d0c6c442c606922dbb09c90683a3b73022203d3420bc20dc109b8eddc36e805ed1),
(0x1be1bdfc56d670b3627aa45492046a2361b44d6b37d,0x7681c6e261a1db9832e05ecc3b78046b819f8826e20dc1dbb82ad076e81b5c049b0bbf836e405ed10d08a0d81c6204fb09528ca7c23523b1c1),
(0x1be1bdfc56de70b38,0x117e02e0194684626324903fb091108484437035f00c3f063f62936177f0186876480a1420901388cd0a00f0a0dbc84494233036cb115d16c70654a3b6d2d9383f8465dc2f2219478eca05f103b6f03c28444064623b700),
(0xdf0a3cc91b9bf,0x45f80ac2631318970ed3465961b4c0),
(0x37c37bf59cd670da28f32359a3849048d,0x76d0d9f047d45ab428d810b98111036f60d7922e8947181dea125300420ed0c76981b4d1),
(0x179face3ce916a6d725a9a60d699be,0x168c038c31731ecdc366c0a3b028b085cc48880be71),
(0x37c379f89c2ce6b38f3a23591b516b37e36b92d49e6498,0x45f807cc6350278d86df40a724d5a2)]
private def learned101 : Array (Nat × Nat) := #[
(0x5671e748b536ba5f0d699be,0x28b034c488880be71),
(0xdf0defe270b39ace3c59e7446b236a2d4dae4b5,0x6550d9601d8863ee1b7f00701378412ca463114c30c53817c26285207d1cb4476761b3d1d9c0edf802c629a912579494c63600efe079c89b2c84e2328611628c690765c06421),
(0x6f86f7f59c79d11b516ab7a36b8934d699be,0x26a605531180018a836fe44440),
(0x37c2b3945a92d337e08d,0xb50040510de0dd4e71f70),
(0x6f86f7f13859cd671e2cf3a47991acd1c248,0x114e032a98a148ec427092d9d848b007cc01c600b18cd703704018418bf06cb006a04f1b08fb86e0413d250ca1dc000b144ba251a418b7047d4365c0eb0132109b2c8d9032151dbe04b200ac02271189304520232211391),
(0x6f86f7f13859cd670deaf1679d23cc91c46b,0x114e014293b70c6f0724a190e8cf611d603237036408900529033ae27fc14a7c22b4131a2dc183b74a24c11480),
(0x6f86270b394799ad56f848d,0x50a114e10ef984c0f6921b4d1),
(0x1e2c4f539ca5f1e3a078,0x16308d88006494581b3a1),
(0xdf0defe2b6f38,0x2c5028d14f6183aa323707570ee18229c0285266c9c854770a026510118a3f8574a2008189285b2c763832a51dc2044781814093618a406c9c09d60d39150a11a64121e0e23378500c1c76f412311),
(0xdf0defe2b6f17,0x18680e6c30439a280c9f4604012000911016a04d8d100f0d74017024dfb206291744a4cc129412b008c8490ee55733aab06cec36721b381952851c464fa43f710bf0e53c022e315419448c728365c061019770a7f4a1f63b4d08f10bca4764c1346094d838d0a5ca2fdf08fa810446aae1b870),
(0xdf0b3da2be9802bd15f1ebb14034a11b4dae6b2579d6715ee6b5,0x36e028981e00098626429b784d2ca48a0365d0acb04080244401ee0dfa401c062aa3),
(0x1be1bdfc56c8d759c,0x12a8114e176d19954c7b81b2c03b10ad4063ee1b7f0dc4811b8a5fa1b8488da8bce4526c3b2708d48c85444ca2fc3294c0cb445e7a519100b18ccdc251e2c5812a01376c9df83335194d838d0a5ca2fdf09448c70813fa50fb1da68478863ea04111aab846a05e423b3b09180452010ee45d1294a0c49824461b2e03080cbb85e523b2609a300b1464cc05601aab04728370e1b880),
(0x1be18adc4f0928cf61282601ebaf5a,0x96503e88ab60452822742),
(0xdf0defe2b646b,0x25fa02c5131b0c99818462e2302b00ee28088c555609530c72837160c5812a01376c9df83335194d838d0a5ca2fdf09448ecec2460133709478c520371011c204fe943ec769a11e218fa86cb80c2032ee17948ec98268c1324189d810446aae1b870),
(0x6f86f7f15b,0x2c4e13d8323710fdca4fa03a41d8e0ca9477181b8b062c0c8dc0a8048391d9d84cdc1bb651d2091804a3c63be0efc18a4044983710133518e104a6c13fa4e34287d8ecb825ca3b4d03080cc905fbe11e219770c4ec23ea0f2912088ec982aae134609530ca24636a3b870),
(0x37c315a2359235e7159c,0x364c0f29098c1368883fe31c611d488458a634325301f20ed041edc314428dd0be2c23ee112e170a90eb819480ba204d196d3476483b431),
(0x8ad11ac91ab38,0x5ff80a3ce3740ff0077286c9064a23b431),
(0x6f85e2e8b846012d2b3af5a34946704908d1,0xf8b019280f909cea03a9235e147181ef4216b16a804a141b2652761),
(0x3d65eb48d0,0x95406c9852602f290),
(0x37c315a23592366f8f38,0x1ff0131a26a806e405b265b91014f9b64485e6266d25a59243c371c12761da606c905ed61b4d17728494c371e1b431),
(0xdf0defc8d648d,0xf290d9304788a68c1b9201838ee3c369a3b8d0),
(0x6f86f7e8f568b4df5eba517,0x3c09a03297927ec51c05b35088c820d8367e24fb0),
(0x1be1bdfa3d5a2c8b19bea2c963719d,0x34b80e0210ff1b2a0908837280d9f15d114a3c5dda0110027d84b800b3a0b6b241b049d85dca1b8d0),
(0x37c2f1747ad6752719bf,0x11c01b3507bd13a340d7811d41),
(0x37c37bf2462ce26fa8b2,0xdca8125c87ee2ff0073a8ee58106c0ba229770bca4641e2ee502f80c7c021f63b8d0),
(0x1be1bdf91ad67137d,0x6490452ca44e134822b002c10899013232dcb84b24106c0ee507f709118b64e12ee17948c83c65e82b4708f8043ec77261b8d0),
(0xf17458bd688db581,0xaf207ba0b0f85ef452761),
(0x37c2f173483ce15e48b168d56766f846d,0x365c11a40964890301b22229f273a89af0b7320b4b2),
(0xdf0defc8d6b38,0xe75035e10a7cdef42566293984518253e115a08b98958037341b9808d48bbc4174445f015a380fdc63e00ff008da83b94371a10fb17f70911882de5b2709770bca4641e3b930),
(0xdf0ace737ef382369ac15e46b5,0x4d825244ec42e5a19298ecec1dac4245129c812a4f65811f70),
(0x1be1569ace737e8b568e9b419f64d1,0x6d4c01f47b3b01d903c6c1fbe112e1),
(0xdf0df84918b39cdfb45c928f389ad89208daaf2,0x6e0824a612c214a483e201ec41b9d00ff8c5b89b6e23a9124616e70022c43a5335311b2ca25623d121fb8c3ec5e3611a41)]
private def learned102 : Array (Nat × Nat) := #[
(0x6f856739bf236abcde3a6b5,0x30505a808aa8c9526f930),
(0x6f856739bf89c11b55e66b5,0x8a700a14b73e24a93),
(0xdf092316739bf68bcd6c490af34583e70d688b5,0x1f101b9d0961036dc67700e9d20ff8bc4044b863a9124611a98a1f62f1b0),
(0x48c34602b8dea8b4,0x26de04b62),
(0x37c37bf235d671e70248,0x1ba10dd003dcc373c056017f70ecb8017e2f6e21d7048c455f22b91093b0bb94022c46cb2dd101a64060e333215d1043ec488c5b9301388ee6c13465b8d0),
(0x37c2b39cdfa2d449246d,0xdc10494c243a2bd61),
(0x1be1bdf91aeb38f38,0xb5001c708f60d9766a581dd203b08a5b4119819510c414a2b4117318bb86e8c0d4c5b222dd102be44d320b91093b0bb94088c43071dcd83c6c1346533215d106e3421f63b930),
(0xdf0defc8d759c,0x39680668409b3b761a524460a525318a700aa8c48a25c8224601178cd4c4af913b10c7b4367607fe14ad0be205ab423a9230c0c6905ff04fc3294a0958056a035733aab04a24774a08772d97002fc76580f6e27c983c6c23ee112e11d702e8813464fee122316cac24d820361d9083f8465dc2f2919078ee4c371a1b9b0),
(0xdf0ace66b246dadfbe755f66b5,0x52981500596444a93),
(0x37c2f1724b3ce2b7e8b578d22c0d69380,0x5fe1b3b037b8c76c441a335c02b802e40629c05401142948c4532052761),
(0x37c315a2462ce66f8f387ad11b737cd16,0x476c041a3b3b19ae003e806f01ba80dd380ae09ee6040c18d20ecb8053e464214830b9d464424a92100f117c0422011c20d95849b0406c3b2107f08cbb85e52320f14c8149d8450e6ee50),
(0xdf0ab4d67359d9ac91b4928af7458b46c9a26b5,0x31600a804ec53476081c0d9f02a0b1d9c0b2c88a7204a93),
(0x3d655a759d7ad0921a2e49468d9344d68b36,0xcf80d9c0bb1442a80d5018b710ea449184a0b1),
(0x37c2f5924b3cd9eb48b5268acddf7c6d0,0x6a1009f18bfcb6761b3812398855018bc2d501),
(0xdf0defe73ad1745ab46cd686d3,0x698809945d6832a20),
(0x6f86f7e46b79c092337caf2,0x3e836760ed610aa06eb05aa0316e21d48eeb437561baa07c40cb08373468f001fb885bcb64e1b2b0936080d876420fe119770bca4641e2b9104c8149d85dca0be7169c8bc2815e431a41d9701908774413321dd486e3421f6269902b00bfb8488c5b9305a596e98060e3b9b0),
(0x6f86f7e46b79c092337c6b5,0xc5204b291e844c62220931068bc0049b4727400ff1b3e08ffc23a928b7055d71f1020e034638a6a459422a1c29688c53824a63b3b0d9e8ece0450a42451659114e4095271581d95849b0406c3b2107f08cbb85e52320f19188a640a4ec2287375809b2050ee5b2e03210ee8826643ba902b00bfb856965ba6087d89a64060e24462dcd8496005704f730dd703b94371a1b930),
(0xdf0bd655a6496acebcd9eb424868ba2d49286b47df1b41a364d1,0x37581bab0),
(0x37c2f59246125967337cacebce04919be68ba2d56f88b01571ad270046f,0x1bc054020b31ae40a4a60570223d04b085f101bb0073a83e5c453e6b2f16a80bc585df6225c38f4043ec5722099025a596cb80c842ed62),
(0x6f86f7e46b79c092337d380,0x375006a1214f904f8dcea22651dd691230654403a92dd886cac24d820361d9083f8465dc2f2919078ae4424ec2be7169c8bc281d6026c81dd104cc87752056017f70ad2cb74c10fb134c80c1c488c5b930dcd83dcc264c13060dd703b94371a1baf0),
(0x37c37bf235bce04919be,0x22dc03a916a804a8842a84d5a27c40ecec658400fa01bc06ec8365c06421dd104cc877521276177286e3421f6269905a596e98060e3b9b02b00bfb8488c5b930),
(0x1be1bdf91ade70248,0xfdc3732727c235e06ecc0ac02ee50dc683fb8488c5b9305a596e98060e3b9b0),
(0x1be159ccd64492cf637ba2d56f846d,0xa800c58228a10318cae04378392984928643a2bd61),
(0xdf0defc8d6f38,0x294066f1462c24144e35018000f2858b0254024638b5ac87b0712505cb16ed407a42ba8073a83ac04d78429f35fa0bde8413a056627fc107cc555e527304a40aa3ca28c0870181a84a7c22b4117319a416ed0169644eb034c82640a4ec2ee50dc6843ec488c5b93078500c1c77361ba60),
(0x12308da49435846752f8af2,0x51d4081843f71),
(0x6f862b448c59cbce56f846d6ad66f916ad16,0xd74229c2dce337b9ae4045fe25401dd380834403c42b822351213cdee61bb70d9d86ce0666e123009478a4185fa85335173a8bbb40dfa313e12f80844023840ee50d95849b0406c3b2107f08ca24765c061019770bca4641e32660),
(0x37c37bf235e6f916aaf2,0x1baa0dd68a5684752529417ea155df9cea11ed050e13c84776e493217c40ecec367032c20a388ca5487ee2ee5087d8ecac24d820361d9083f8465123b2e03080cbb86276126605f38bf7c2ae811e217948c83c777002342dd3047ec4ac0355607f709118882235570ddb06e6c37261b8d0),
(0x37c37bf235e6f916a6b5,0xc5204b291e844c62220938a7007f8c0582a531dd3988345e002906126d1c9d019f047fe11d4932c8a5282fd42abae47b41f1020e036508ccdc143852d119298caec76761b3d1d9c089144a7211581d95849b0406c3b2107f08c78850ee5b2e03080cbb85e52320f12cf1eee004685ba608fd895806aac0fee122316e6c21f624111aab86ed805704f730ddc83b94371a1b930),
(0x37c37bf235e6f916a4d1,0x1bdc229c02ff110688d748d42446a26e7184f8dcea248c1dd690ea4a5283575c50e14cd476761b38199b847b42460128f1d95849b0406c3b2107f08ecb80c2032ee15f38bf7c2ae811e217948c83c777002342dd3047ec4ac0355607f709118882235570ddb06e6c37260f730ddc83b94371a1bba0),
(0x6f867006b47ae12d08e2b36,0x6f0150082cc6b902),
(0x1be1bdf91af37c8b5,0x256c214c6b2502b81eef0165e2b51292984c840f824f97123d04b08413a2f8807758eeec37740c2324ee8eee42582117b1ddc03e7861f62e0d193286e6c24ec2ee50dc684a24656605601aab03fb8488c423422088d55c374c11fb15f38bf7c2ae811e217948c83c77261bb60),
(0xdf0defc8d79be,0x1aca093e042e087ee5ba2155a144ac377a0ee50dc681118b7261346089d810446aae1bb60)]
private def learned103 : Array (Nat × Nat) := #[
(0x6f86f7e46b,0xfdc3732727c25ba81af0377c05601aab06ed8374c0fee122316e4c1dca1b8d0),
(0xdf0defc91ab38,0x2e5836e23358027d840b8d0a04ff0077286e3436383bbf0d920c67862ae1b431),
(0x1be1bdfbce337c48d,0x123e0540132a1077cd8b0512503bd9c9280046209d06ce0364c82f83b910d9386acc921e03071de00047c5ed61b490d920ed3476383bbf04c8149d85dca1b8d0),
(0x1be1bdfbce337cb38,0x187a0f750dcb838c4053e285528c3839d4440c25f011fb8c7c01fe00ee509528eefc21f63b27001b0ec841fc232ee17948c83c77821b8d0),
(0x78b9a35e719be56992426f88b1,0x29f073a8a1549750718702169081864ec3ab32),
(0x6f84d1aad37ad23dd16a06a24a3d75a3e77c,0x3e8837e845282834195d021f0d3e025de1),
(0x6f86f7ef38cdf22d49a2936,0x528067029a906ce8679a0eae0de2001a498b02d2a2762985f07566541d13c60207844ca26800d9701908403c054024638c538050a523111fb96f0c364e12ee17948c83c61f63bc105ce92640a4ec2cd939528eefc050e63071de103b94371a111e0),
(0x37c37bf79c66f916a4d1,0x1fe4026d18951282cc14a0cf82de284478363829a312ef089944d00001e02a01231c629c0285291888fdcb7861b2709770bca4641e30fb1de082e7493205276166c9ca94777e028731838ef081dca1b8d0),
(0x1be1bdfbce337c8b5,0x78e08b8002745f101bc603c6049d8654a3bbf07948c83c77821ab321838ef081dca1b8d0),
(0xdf0defde719be,0x8200e380294652c06a1141e90110530450b823c890bf85d5c28b130a10bac062e0325304f3097901b26078e023d03f94413a2f88055a14854b78e1326099c04c18283a23f72de186acc992623071de106c9c233032ee16dd8bca44748320f18ac0c3ec778212a518bb86c70777e0b9104c8149d85dca1b8d0),
(0xdf0deff37eb38,0xd780f7a15d1147ac63e003f7187d8ef005dca1b8d09528cf20b6383bbf0),
(0x1be18ad66fd180d16,0x3de8250a06bc087b82e8894820ee50),
(0x37c246a9ace6fd67206d68bb476b384d1,0x9e381950871c112509e003198ad962c0a088f04a947638324908fb86c9c276a12d71),
(0xdf0defde7048d,0xd9303ca426304da220298ef2c2ea24b1a116f8be2c3794011621d2984a8b6543b470da486d30369a227114c8149d85dca1b8d08ea0c4b863ee13c82d8e0eefc37921bc80),
(0x6f86f7ef38,0x3bb436468af9164082e880ab20be0135e08a1484cc719612e30bde859b2655e3216947ac625623f7187d8ef30050e63071de484f20a4921bc805c8848c464ec2ee50dc684a9476383bbf0),
(0x6f86f7ed16,0xa5305ce924185fa84540191092a48627c201e208804708251222b824279bb94184649a319e400fdcb6383b8d023716d3423c42f291d9304d1824fa12a51ddf810446aae1bcd0),
(0xdf0defd16acf6,0xd21bc4169513160414a454025298a41855243289163314928206831ca0d97018404570417c16119268c679003f72d8e091b8b69a127d02088d55c364e12ee1de701778507231d205ce93f50a3da0f8818b811e30236a31290d95834f063c42f291d9304d1822f03bcd077286e34254a3bbf0),
(0x6f86f7e8b5,0x241814a6727400529b3e09d8a3bcf05ce93f50907231ed08e903e2062e0478c02ef0bb94236a2265147f0c0d062521b2e03080cbb845705b2b069e0c5e0534633c801fb96d3423c42f291d9304d1824fa1bcd09528ec70777e1b8d0),
(0x37c37bf,0x350820f4a52c2ff114c11071c4f22522c0984045c048f4099827c402ad0a42a5bd004d18cf2007ee5b4d08f10c4a41e5224111d93049f42aae1346095984a9022f03bcd0d8e0ca94777e1b8d0),
(0x246ace1e2ed1646b11ac49024e,0xfa805d1112403f485af228a537978bb74837e2f221d948eca076961b2419288ed0c5ff42ff00),
(0x91ab3878cb4589a48d1,0x42082294dfa4283e17978ec9436961b241),
(0xdf09234d1ab3878bb45aaf846b,0x6e2007231101bc64090622c9172090ce05fa42ffb17e70be80764c2f290de983f8c623c3bd202e2033ec5c8444f911479cc685c3c525119270a668769a3b4318dd03fe85fe006ea02ea12da437a21b241),
(0xbdf1235670f1768b23588d424e,0x8800184442e1d908086846702fd217f08acd8914a6f2f19770acc8598641bf17910db2c76503b4b0d920ed241ff43b1c1),
(0xdf0cdf491a68d59c3c5da2d57c,0x8320418c26b04b96095a8ed185e521bd307f18ef5422ee1b1c1dea0175096d21bd10d920cb5c7692119e18ab86d0c5ff42ff00),
(0x1178f3d,0x79486c981e5e0fce0),
(0xdf0a2d15e517a48ccefd27917d,0x40816be533e0da804bd8090602201),
(0x6f8491a68d59c3c5da2e46b,0x26e8229256d607ec901c855bc03710dec01708467025c4067d88b245c8444f911479cc685c3c5b8f3da604944649c299a1da68ed0c63741b2417f803f485ff426ea07d30ef5c36961bd10),
(0x37c337d2469a35670f17,0x1064083184d60b6383bd90633047c0b7ac2fa61de884b5c7692119e18ab86d0c77ae1b4b0),
(0x5ef891ab383688a389248f32368920d24d59,0x607815109f7e05241055996c8dfb245d11d0080eb4b686322a077b0b5b4f6483b4b0),
(0x6f8491ab38479a5649ecd58,0x1a601b68407814c6426483bd70da583bd85ada7b241),
(0x2f7c48d346ace0da228e24923cdab246b,0xded81baca63429a71),
(0x8b42483df55f2b3c,0x15a01e3225b52)]
private def learned104 : Array (Nat × Nat) := #[
(0x1be19be9234d1ab38,0x49001fdcda6067e13809aef7815b2534c2a5fa0cc44cfc3b1c1dee81750b7b80f001da881b4c9dec2e2517a20b5b4d044221a149b0ec84114a6ccd22180ec9c1fc2341d13e792b0445487b1d0d9284bb849a6305e177f03ba022bc11260ded052a81b5a51ba0de886c9076921b47098c84c9077ae1b4b0),
(0x167317a6ac89209a737b,0x1b500daa049a069541b1c0),
(0x1be19bebcf167357c68b3c6e2b40b5,0xecf082c9920c84ac69af1),
(0xdf0bce091ab3978bb459e3737a,0x3b3c20b265c223679a5cc5d1a3b500df082850cebc3bd10da603e9877ae1b4b0),
(0xdf0bce091ab3978b8921a2c8d1,0x5840cfb11b88452c87fc72f0043b9210443661b500df00c9a069540fa10df102154907c3b270d9284bb85ed61b4d17e90bfe856d20fa61deb86d2c37a21b1c0),
(0x3ce091ab3978bef84490d16,0x49a01f403be20d930bcdc5e521be30),
(0x17be79c1235672f177ae9b411a337a,0x3a3436a006cf112b01eac56c84b57254c90644d370290234d1893f054286b2b17e689d7876961b4c06a81364ca4ec3b4d1),
(0x6f85e7048d59cbc5c4908d1,0xb840b5f119c0840859e6523801b88ecc099f6314b243b944649eaa1b5009340d2a837ca1b4c07e90bfe8763800de162514e4464ec26c417d30ef5c36960f8b08e308ea464001be402a99158065ae3b4909270a668769a2c0e13af0ef44265c1b431),
(0x37c2f38246ace5e2e248,0x29a424d0110207d00ec9856366f29077006f9836380c0e13af0ef44265c1b431),
(0x1be179c1234d1af17,0x37c4126807c58c17cc5be4fb107948ec981ed20f8807758c53c224a4b9628319847c60c8331a0df383dac369a319e18ab86d0c5f64074a1def86d240ebc3bd10),
(0x23cd1af17cacf4deaf80938,0x9bc07800b6609a8262b13),
(0x66fa6fa48d8ad934c8ea6d79bd5e7c93119c,0x239e0d4702ed8a2d80dc82444073a83728b6961b431),
(0x66fa6fa48d8ad934c8d647536ba3cd1af17cacf4deaf3f7c0,0x8e78351c0bb628b600b98b66013786f00136996fa81ab45b3801490efa436961b431),
(0xbdf3ce091ab398ad934c49047536ba3cd1af17a,0xe8d0da801b3c44ac1beb006616f8016d201b537b309420ddec0fcd13af0ed2c36981b1c0),
(0xdf0bce091a68d,0xd98834c05c4a20f0241108eb4d7be5334091503f4837d80d79249b0b538b64205d1296406c70364e0fe1183192b045f6212ee18928c71820bc2efe07728c64422bc1148089306fa00e942c0e1def81d7877a21b4c0d920ed24265c1b43198c84c9077ae1b4b0),
(0x6f85e7048d,0x7b484d00b7ce114f08cc044985aea4ff8022016fb4368e1b241),
(0x5ef8918d164589a35ab337b127356d632b7c,0xa3c0025c0434052710519164ce3f634aa0),
(0x37c248c68b22c4d1b17a9bdb56ce7a495,0xcbe06d821209b638856a52251a3c16d3823f62f6f2),
(0x37c248c68b3c5d16268d34acdec9a6d5b,0x8104d3856be42b506fd08ce0566c4527210d0825c982c7bf0019306fbc0a3011fb19be9bf345fa42f6f27fd0ada4274667020d8e0c74077a214aa07f1845b0651e2eed0),
(0x5ef89208b1346b5666f64d7,0x3a208e4892584098024139128ed38012e08e711030ec7063a034aa0),
(0x1be12463459e2e8b13469a566f64d3,0x12641bf107f186fc816d213a3338106c7063a03b2709770bca4641e3bd10),
(0xdf09231a2cf174589a34d2b37b,0xa3c0111028f2631130881210477e60fcd1de883f485ede4ffa1),
(0x1be19beb459e7957c78dc5680ea739,0xecf082c98ad493e269971),
(0x2f7c8b1346cde91f2738,0x1d104724492c2614012098818763831d01),
(0x1be179c2ce1e2e68d,0xecf082c9b7e884f2697317468ed3877ea3bf602b40a850d6563bf4042a9461c27467b1c17b7908184bbc270208e809d7877a21b2709770bca4641e31f0087d8aad04f0a1110191888fdc5fe01bee0),
(0x5ef8918d1678ba2c449137b4a024f0a709596ad934cda2d19,0x7641b3f19130448c1cd829060212190004ba24c34227009710c86009f8332f837ec9fba3b4244458bf3463f63b2709770bca4641e2b6b293b0cb2429540eed0),
(0x2f7c49012411b51e4b7a8bd356ca78d18,0x62a02e891d3c84de40a31124008684f842b043),
(0x2f7c48c68b3c5d1622489bda5012785384acb56c9a6d19,0x5c404fc1abb08cbe0ef117ee8efe0511631fb1d9384bb85e52320f1),
(0x17be24622c449046d47924f04aab7a79e45e9ab6d18,0x65f036c127e0a34444301dfc8b6389e2211fb1d9384bb85e52320f1),
(0xbdf1231a2c8b578ba2c449046d9bd91c62b6495,0xcfb003913ed813f05149275793d880b88111e168a106cc06e21bfa16551efec088806ea01889bf485f4c2fe80910144304f865b481da78ecd421f62ffa19be9bf34659214aa0),
(0xbdf3c5c8d624849c12509a6f3c,0x1b5405b483f485f4c2ffa1),
(0x92157a78c91ac49093847912509a6fbe4e03d0273ed59,0xfc825a04e10259921379a4808ba2209f33d616d5150aa48772)]
private def learned105 : Array (Nat × Nat) := #[
(0x6f85e70b3878b89226f715b,0x92806cc103c0910a3bfe04958beb019e64627222199010766c0f60196e04b9c1e5e5260090d8eff4251e2eed0a3c84464b7f81302089089d7877a211f0087d8aad04f0a111019188be785ff423f717f8015805fdc2607159788284659214aa00b794a9437ee1b2709770bca4641e3bee0),
(0x2f7c46d57b567ca70f7c,0x57903188832244960),
(0x1be147ab45916a8b1236cded5ecf1b8ad2c5d636495,0x1538234442722d8c32110c6884f082ecf192884164c458042503ae1a7e0b8000fdd14738ada4003c331e08d30bfa00a5e522023e192380b6903b4f1d9a86c9c13ce4932122d8bf8c02200d9f173a897c05f9a3bd10),
(0x37c2f3859c3c5c49137b,0x80812dc021106ff422325c01024b94a3c66460eed02640844037fe0b04342a9181c65920b6b2a5506f44364e12ee17948c83c63e010fb155a09e1422203231193b08fdc5fe01bee0952815805fdc3bf70),
(0x37c2f3859c3c5c490495,0x2a70468884e45b18642218d109e105d9e3251000f0925ca0b2622c021281b10663c132303ae1a7e09f4c24c81e0003fa016086855299691f0ca5920b6b2da40ed3c766a1b2e13af0ef441568278508880c8c464ec23f717f8015805fdc3bf702b40acac764e12ee17948c83c53ce4a143e01047c021f63bee0),
(0xbdf4df5a2cf59579456896a9393581262af8f7c,0x12921363222e0966015e4305920c890748d3ce440c2),
(0x6f855e44b549eabe5efb3bf,0x394812923b3619b1938e8450202881),
(0xdf0cdf5a2cf17579456896a9393582be4930f3c,0x9b1825240b30045c182c92bc85d9e66792e02870101f4c3bd1093b0a79c92e6240c2),
(0x1be179c2ce1e2e248,0x6de02518a0ac55e4445c24301a524766e1b3607ec84b9c1fd03c060d9c01094776e31a417468f00c1dda0e7512289279c82200d4306099a850d6563c0202b00bf344ebc3bd108f8043ec64ec23f717f806fb81fdc3bf70),
(0x6f85e708b578b8924d286a036991b1e7915b,0x2040482287f84bfc1a061323002688a0402f24a95119c0ace884342088228c00760e29644440a5500c44d4282fcd1de8847ec77dc0840191384bd05fa42ffa1),
(0x137d1249a812737c1,0x12ff030a0166013c234aa1),
(0xdf0bce1670f17,0x201e014bfc2316004d1140807481d9e30593e0482cac52e634aa19478c52c5dda0c921088070200acc522709d19ca7c25e833a408319c6a45c88319818a304414a2b4117319a41701c254a1bf70d8f00fdc5fe0075e1de8847c021f62ab413c28444064623bee0),
(0x5ef8918f164a024f15f0f19,0x1e0005e924de139d45b3044b3332f986d4ceb86fdd14c79b3045f9a30fb18fd8bb94526c3b2709770bca4641e24961),
(0x6f84918f169bd8922278af2,0x9b401539322886782c9c121a090585b30228b36c61a12ce66811a2107812214635a142509d5126c4ddec3c0b06311c880a3503b481da78ecd41ee84b6618d200b1437a211fb1d9083f84526c3b2709770bca4641e256017f709118b63813190),
(0x2f7ccf68af934e6f668c24aabdd636b7c,0xdc81b3f19130448c144c2e75062a1a160530c4d4821c69bf34766a1b4f1),
(0xbdf12319ec6d18adc57c9a68f39bd8922278af36ac92556788b0,0x130c0bbb36f09c5646344474f0e06818a816582444058b189d0436a655624c79b8dc5dec110c1da90b80c4ba2425c223713f34695406eb2d9083f8465dc2f291907895805fdc24462d8e06d3c64405b481),
(0xdf0923116acf6368c56e2be4d3479893a6f624889e2bcdab2495,0x14900b64699f32e888738635a1b5248a70bbd85bba68c13e070310464fe07c32da78ecd437a211ea1a5501bacb6381b2107f08cbb85e52320f1),
(0x6f849188b567b1b462b715f269a3cc49d37b12444f15e6d59,0x17440f58516e043b9703c29541b1c0),
(0xdf0924916b15b34611b6af4f59579d5f6b3a93c,0x6d14082c263611459b350451427c32),
(0xdf0923116af169bdc4f1eb2d5abcfd5f49288b0,0x26b80163005d00f2092500ef606cc134c095b0686a266a011b89dca34aa0),
(0xdf092316708b578b4dec49113c,0x13630a5600a04082c2d301257816485dec2b6b24609f0480d5e276029430a1dcb69e1c1102220ada441e048851e080507478180ac1198c83f3477a21b2107f08c70823e010fb189303b945e72305e149b0ec9c25dc2f2919078c478229014aa02b00bfb8488c5b1c0),
(0x26b313a569b3d8d186b24e026f8dae6d934a35615eed5b,0xa54052ec408028852),
(0x137b9e00940928bbe6ac2bddab4f59,0x6cc024a0d04060f0214a13c60879854aa0),
(0x1be179c2ce26f6248,0x1b64093c0e8621e11bc0044e8401c34791d2a250b034bb18b5832ac55825c150e0a046a048dc47ac37d604d2410ee46272543917448346416311628ed3c366e1b3607bf847f825b80fbd18848c6cc041e2f81290984c903826056017f709118b63812e51981044844ebc3bd107f08cbb85e522ab413c284440646231c2041f0c7c021f6320f1df7044981dca305e19478c520381414aa0),
(0x1be12463c5849313c03a9ce2280af2,0x416021a1198c9a1467bc115a8b4c05c4a20f024110cea893626ef617ba884dcd87a251a19d70948c058a11fb1d9083f84526c3b2709770bca4641e33190),
(0x17be2463c592787385799a34e78f19,0xc981a900bc4130d1086803b4498f371b8bce460bc29361d9384bb85e52320f1),
(0x6f84918f16124a4f0e70b3c579bde8d1a73c,0x49423bc0cb311e00453840042e71295d01958e37823a21457890c05e900f65077b0f06037a2122707fe8c458624c05681d9384bb85e52320f1),
(0x1be156b893849207539c2cf1ab273d,0x527059498130856a51c90),
(0x6f849188b578b4dec49246c35ac4f1eb2495,0x43007199bd94269053ac19528706478340b6901028b350de3227f6256c95074782e07c325ad94894769e3b350da706f4423f62fe119770bca4641e311e08a404a7c235231260),
(0x37c248c45abc5a6f624989e12509ecaf2,0x1c1709128c6c45d340dd60351937e85a6020f029d5126c4ddec284522ef0c3f04a3433ae129180b1423f629361d9384bb85e52320f19478c5202632021a160b1d2a820bc3bd10),
(0xdf0923116af169bd8926278494579abe4d1a93c,0x383202b519128c6c45a60200203c593bd85e32298f250011f0c926c3b2709770bca4641e328f110d0b058e0bc243015e79c52029541bd10),
(0x3c591e693824a45f40d4f19,0x95d0058c108a03c82)]
private def learned106 : Array (Nat × Nat) := #[
(0x15ae8b567b3c591e693889e12522faaf7346acea77cd5f,0x58c2574001c267a83c001b3427f72490134c0ddec3c1e03ac1b4ec04b62b29002f14c641e8825de1),
(0x37c248c45abc5a6f713c7ac9251160d58,0x382400f024428ada477a213190),
(0x37c2f3859c4dee27868d,0x6fd0707c783a03fc22ef0c4844ebc31fb149b0ec9c25dc2f29190788868582c705e1de882b648a4e40972e1002dac4fec541d1e0e00f30a9541c1b05608cc64238411f0087d8acc8697e9c16055a09e14222032311df70447822901c0a0),
(0x1be179c2ce26f713c,0x7800002197f8462c05020e3311028bc64409a286a16980d2541e00282e277b0c56825a8134829d60ca9438420ad92a0e8f0701e882430110d08f30979e6c163e0d82b0466321bd1055a09e142220323118e1047c021f63bee082f0ca3c629014aa05990d2fd0480329f0e0b046a4624c1c0a0),
(0xdf0bce167137b,0x3c000038612126cd0a480a2d62ea6150299868892e48af27a38bbd85f8e23fc21e41c6e4254a2d59262a9058c65a83b4f091a84d4025b811f809218083c649613240e110391062405c160a55044844ebc3bd107f08cbb85e52320f18f8043ec5568278508880c8c477dc1126082f0ca3c62901c0a0),
(0x17be9be9231670f169bd3c648da495,0x237009089bba22c5113a0c53818c441b535250ccb4b816298f3da40ed3c766a11c208f8043ec5dca29361d9384bb85e52320f1),
(0x6f856708b567b456e6f4f1949eabcc9613bf,0x48402741257906d4e6c643573140821a877a20d430),
(0x4df5670cf69bd3569e3268c49cabcc96159e,0x2cc026f066c62ed43257818d844844d98213a0b50c1e002c733),
(0xdf0bce1670248,0x10240d3f341013380cdbc646e20d196cd8269211f807c09362455b01c260e1284a18475242c514b98c5b823482e8d1e1204068538444462d8e01d7877a20ab413c284440638411f0087d8c4981dca305e1e0500dc0e3f62ef60d9583f18485c21f11e11848c476420fe119770bca4641e3bee0),
(0x2f7d37d8ada3ce6f4f19459a35cd1a495,0x9f100ed06fa4436a6cb704c79ed3c769c1b2e1),
(0x6f85e70b38,0xf0004de133d4908a62061237089089b304274156c1b7e884f2697317468f0a01f8e45de19d61709c042a261a173a8bbd806e06add00901304cc3e23c23049b0bb94781411c2055a0c7c00f0a0fcd13af0ef4422203231187d8c7ec685e3b2709770bca4641e3bee0),
(0x17be2462ce56fb37b,0x2680107578cc03fe0088c411f082f94b0865920f8808a40c328642a4fa007d88485c9e4812681777852a81e52320f1),
(0x2f3e498268be773c2cfb,0x17306cd807642b240),
(0x37c2f3878b8921e36f3c,0xd9b026501c7427ab04348ad90b8560b57233c993f07761316e24b408ea4654430590767984ac5f4c326b087d8acac41985b2e04b98b78cdf1032c20298826e041bc275b2435112d85c2809af16278c4404b0a4b2f18a303568a6282ef60d9c00a4850e02c75107e0c06853845b2b07e3090b843e232311d9083f8465dc2f29190789118b63809a3150a1f0a80278275e1e1486fb81f9a3bd10),
(0xf387acc568d617c0458cdfa33cd16,0xaf202f10a0aca0b289e72),
(0x1be179c3c5c490af2,0x16c80c6f2e1582d5c90567bb097bf8a5a0475232a21e16836d8d936634c3d9b86cd81ec032e70930070b0081843f71935843ec41984fb20d970378cdf1032c20298826e041bc275b2435112d85c2809af16278c4404b0a4b2f18a303568a6282ef60d9c00a4850e02c75107e0c06853845b2b07e3090b843e232311d9083f8465dc2f29190789118b63809a3150a1f0a80278275e1e1486fb81f9a3bd10),
(0xdf0bce1e2e248,0x2d9018de5c2b05ab920acf7612f7f14b408ea46544305906d21b26cc504434c3d9b86cd81ec032e70930070b0041a535c07b984970385c09b8106f0be204eb652c2004c8a1a89bc6653102c2912d8565e314608ed83568b67002921d97021c058ea20fc180d0a708888c5b1c06278c9ac222030fb14d7883309c281314177b06cac1f8c242e10f88c8c476420fe119770bca4641e29a3150a1f0a80278275e1e1486fb81f9a3bd10),
(0x9be9231672495,0x6b184cb485fc5b481),
(0x9beace44928b5,0x112502a80be2065a8121d096104a940a620abf0),
(0x6f85e70f17,0x11f83e2ca2e022df27d8811180e943ba237f28ccc8627e011017c404884642a5c310e1782850e1f62f2919078b8503854013c13af0f0a437dc1bd10),
(0x3c6527b7c089e13ce33f9e1,0x1b3601aa838e8537807f71),
(0x137d9bd3c6527a8b5be011d4dae6b489e56789e719f,0x6cdc071803da028b0a2d81b301c3302eb94b94660411211),
(0x19be9becdea2b647536b93cde3649c,0x444045b1b72887b444773),
(0x19be9becdeaf3ef1949e92622b68b5369df008ea6d735a44f2b3c4f3,0xeb401c6129a0168c22e63d9b86cd8386a03e61780070d0260411211),
(0x66fa6fb37abcf93d5e3293d24c3c5916a6d30465f0277c47536b9ad15e713c,0x780012b093784dca16cc11110516c6a55299693b50c4ae335c20b1870d815b06ee51),
(0x113889d22d4dae6b44df4e02b3d19f,0x51606cc00e3095e865d72),
(0x37c2f38,0xeb401c6129a0168c22e631f30bc0038700d89364d98d30c2c63b370d9b04b701f0253240e1b80b14634820fc12b009744a5900fee1e188a1a89bc66531055f83910642a316e082f0bba01dca319108a40449838641b3801490a5cc5d1a3c30077b007c449d600cc2e15004f0535e3c290df704b946604112113af0c8c45f9a3bd10),
(0x1be178b91b516b15b,0x3f8810005cd80949199488ca451407253111d09864880c41f91060830d095d80444099b83b0c5bf64593373a80ce0c622728f194c081c098364d312a3aa3eb45dda1b3b0d9e8ece068f21471162c08fdc63e2417e14fe91d00422e31b5125e0c550765c061019770c3ec63f63b4d05f38bf7c2ae811e217948ec98268c0fcd13620c9ac139a138409530ef4424cc1c390),
(0x1be178b91b516a4d1,0xf42020931f71bc004aa244da392c06edc1cea327405059c94c43fc6cf822cf1930c1a543bb80034888d082b4613e260d96cec36703230088f046d4765c061019770c3ec63f63b4d08f10bca4764c1346035089b1064d609cd09c204a9864cc1c3904d18f0e81f9a3bd10),
(0x37c24d0,0x4a201fb94938a52a2ca109610be945f101bd1099f8555c369a11e217948ec98268c1c390),
(0x37c2f17,0x213c003c23f726951c9f4014a51b909528c4a82aac25600e1d91a8464d606c414e684e10254c31ca0d970184065dc31d2090a881a442b46c1b2d9c0c8c037a210fb1da6847885e523b2609a3070e4223c1c3c0),
(0x1be1,0x2652023a1dc4d2618b6fe238d3611991b8a5fa02c51911849982034287728b992708a54a1199230d089d046522d48220c9316055b06fc3287989b10666a2f39177f03b94624c09a828f6870f42350259339920bc8465302c1b27d68ecec367a3b38190a8c8c038781b2b07ef847ec765c0d3c1aba06d340c2031e219770bca4764c0bcd025e0cd18254c317818aa0f0e41f9a3bd10)]
private def learned107 : Array (Nat × Nat) := #[
(0x1e2e48d1242ce2b3824e,0xc3501b1415521bd235fc826e880726ef701521bd145e443b281d978be9877ae1b4b022006e3cc4d851ba0d9208a3cdfe01b1c09288ed0c4e863c3e0),
(0x117cf3f,0x79486c981e8a11dd0),
(0xf3878b9234490b38,0x233e1b6e07208cb08623c2ef708d6070fc0e8637272dc79b6b490a05b2410c78be9877ae1b4b0e2006cbc76381c3e0),
(0xf38abf2ce416b15c8ad3c76338d16,0xdb1009488e944676408112f80ae88990e3c3e0),
(0xf387ac92344904b49be456ab7e917cdfb45d1a448e,0x6d041c2a43ae02748ad2ccd764d5028e308ea44d0e2d93276e93ca4769a3b1c0),
(0xf3878b9234490495,0x14d218172d9686c98764a3c43090e0f1080300229f304a0a15481fc5b21039b8ec9c1fc22a1431439a43c24d002682da80ecb864ec2f6b0da68863c5f4c3bd70da58473438801b2f19298710436863c3e0),
(0x1e2e48d1242ce492937d,0xb4707c5889bce47043f3121103d540df4594f17948ecc0879607430d9306d0019f6326427d004bd8229651192746909a009682f6b0da688438b8801b2f17fd0863c5f4c3bd70da5821dcb6381c3e0),
(0xf3846055fa2b89398ad3c76338d16,0x32a009488e944676408112f80ae88990e3c3e0),
(0x79c3c5c91a248,0x29a4302e5b2d0d930ec9478860f8b0e2300600453e6094142a903f8b64207371d9383f845428650d11439a43c1e141c450e220494c388212761da606d0c5ed61b4d18e687100365e3c3e0),
(0xf3878b923567046c,0xb4c0cbe0ef708d601b140e862bf90b93900e4c06c40942d9083f8465dc2f291da304ad4172c23d0296b8ed2438801b2f18bb8711c10a04ff008dd036b4b6483c3e0),
(0x79c3c5c91ab38,0x11280e41182383bdc2358074318188c47852e25176191d04a44243a36cb39ac1712026340dad222002140b648325119970467862ae1b4310c78be9877ae1b4b0e2006cbc788e1c3e0),
(0x1e6cf1745f22d00da8f2bdf892567337d,0x4a3424de4b411211000d8423e394f198d06c840e860ff817f08c990a330237c174694464a6801b4007160ed401f4012f6009e089a009683c3e0),
(0x3ce1eb28b845a01b6afc24959cc5722b449078ec6708d4495,0x60b00adc444d11ca113a48ca8457237d893ca4764c02df19990c8705eba2c662e210344860ca3b501d9a0ecb862203231196b89cdc43003c3e0),
(0xf5945c23deb38b7a,0x6e440438782c3),
(0x79c3d6491b15a24856fd22e717cdf9a45a2f59c,0x1c4c088413670089a24e92da083854b69a3b490),
(0x3ce1e2e48d,0x39402b7099508ae46fb12dc885848389a02df17c5871181d1a3c4b008f8cc681edc218014c708a7cc1283227042a903f8b6420737188b8ec9c1fc22a14314399a64121e0f0a0e2507124388e11cd0e200063c5f4c3bd707b586d2436483b4c0da586cbc769a326b08880c8c464ec3c3e0),
(0x458a4e0d6515b09c3de8a2d15c,0x1a5c10ff167204c8c16240e5f1),
(0x79c3c5c490b389be92566f715b,0xdc80cdb10d9889bce58405d11697085cc98ce06c505fc800e4f89e061c21d8935688ad03b3f17b9030e09dee11ac03a18dc9ca3f631f0087d88fdc5fe001c52d9a0a154960872c90d97095805fdc24462d8e06c9c25dc2f2919078f138031e2fa6198680588769e3c3e0),
(0x22c527caf6ad09b6db3a6b0,0x2bd067d0314055e45c3e0),
(0x24611b516293e57b14e2f7f15aad092c8db6d9d,0x22740422130e09e104ede325106311a5c478a211431d9384bb85e52320f1),
(0x48c124345916293849f25011e4af629c55faf7f15a,0x3430246898c46129157900cec8ad0208116400b0e09dee04e811e58f14807e64838213794c782646045122f80ae88968e04c810e2921549608656017f709118b6381b2709770bca4641e3c3e0),
(0x1e70f171242ce26fa495,0x714014283c5300c78be98661a11cd099690588438a4b6b296486d20769e3b350d9a0ecb864ec32ee17948c83c63e010fb11fb8bfc0389c1c3e0),
(0xf1712434591624943591ac127115babe66fc270f3e,0x6d50155201b315fc84b0800726d2e1e27810945dee1b1c088c93fcc5ff43c3e0),
(0x3ce1e2e24859c4df66f715b,0xdaa0221403662e1a0961048b463fe53201e2a846b01fe6274317a685c9ca002111019188bfe863e010fb11fb8bfc0244611a41e2a015805fdc24462d8e0713829541c3e0),
(0x1e70f171242ce26fb37b,0x7960c50364018514a3fe03f3287f8b3e81f04132302110114497444b4702640f15815e44b6b288c952a824ec31f0087d88fdc5fe0122308d20f1500ac02fee122316c70389c1c3e0),
(0x1eb2af29be9ac096a93957cd6855fb7bf,0x36660bf8007d833e806d02af2221b111709292336323b906ce005243c3e0),
(0x1e6cf174589ac2b4357d,0xd380c7495e4530d12f10be98a4ec3c3e0),
(0xf3878b892167137d,0xd998465c01f60c8001b40abc888b843cb11540afd898a073632e2c09dc8031e3c5901f996ce01f040eed01490914497444b4700880109450e02a1436a182cac78ae11a4143b9715024d6111019188c9d84ac02fee122316c7023e010fb11fb8bfc0389c1c3e0),
(0xf3878b8921670495,0x12db0e2998e94639a00fe20e292daca5921b481d9a86cd0765c32761d9384bb85e52320f18f800fdc5fe000f3150a1bc28010227643e2d043ec789c1c3e0),
(0x79c3c5c490b38,0x252426c6445c120986cf04252242b119d91484c74a229f357908f44881851a412868f16c2c240ba221e58820454286d4306099a634cec86f0a0e2d00fdc63e00ff009358444064623276187d8c50c4ac02fee122316c70389c1c3e0),
(0x9ac9231672495,0x19c8156851e1132100bf8b6903b2e1),
(0x79c3c5d67315b,0xe861727293213c2854283c3e0)]
private def learned108 : Array (Nat × Nat) := #[
(0x48c59c92522b537b,0x90e048e08220242209108bd5422324f2409340d2a81e52320f1),
(0x1e6cf172461ac22b557d,0x38b2045121fb8c5d024b850fb1),
(0x48c59ccdeaf7f37d,0x90a83e20526215001),
(0x9acbc5c8da4949dfd70516a6db6cebe755f64f3,0xcb203880294c100841fe2d9e06cec0af631db1),
(0xf3878b8921a2d9be,0x48a07100929812689352135c11068718805704f73092c01030453e4c0301e5806000fc43b70030d90a1cf8c2018f1e30046904ac02fee122316c7024d61c5f09109044007e64f8205a38717838ba1c5c0e270444064623c3e0),
(0x1e70f171243459160f1b,0xe7b0d9e015ac63b6235819ae015c009b4056e11d291b2c8252233b214f9ecac24d820361d9083f8465dc2f2919078ae888be03221208800204590e22873e308063c78c011a412b00bfb8488c5b1c09358717c38bc1c5d08880c8c478b81c63095e80fdcb89c1c3e0),
(0xf3878b8921a2c8b0,0x23b6020d1d9e0cd700856292101a80c5f878c808701e2f821dcb8ba111019188ec70244241100e2f07170389c1c630),
(0x79c3c5c490d16,0x129036598cec874a229f31e8910308a426f731e3282bc841022b4b29109321c4be02ba22088049d8450e7c6100c78f1802348256017f709118b638126b0e2f8717838ba111019188f170389c1c3e0),
(0x79c3c5c4919be,0x19640a5303880136c90085b3c06ad0ca881a5422b821f990ea484da2f7308b70447808182f16077583ba4053e4c0301e5806000fc43b70039b88a1cf8c2018f1e30046904ac02fee193586e8826643c66087d89118b6380e140e2f8717838ba111019188f170389c1c3e0),
(0x12b8490b3924a125ab7e8b55bd2bceb3897a4bf2cd9eb86d0,0x494c1942016607c4035ec2ab211f1059789aec5e202eee1),
(0xf3825709208dab3924a456892c939adfb45d16ab7a579abf6b38499,0xdf103bc89bc4a6764b5721551936c96da69eb124601ff84752516e0e34013a4885646a6294c0ecf036761b390d9e8a1dcb6380af919358444064623c3e0),
(0x79c2ce516b9c124c1b409a29e0,0x1ff01d91b1449de407f03),
(0xf3878b892116159c,0x2e0c03fe31bf249b9432859c662dd1d998f1a81f1032c203659a484171a04e9135d947c49f6c4d7b112e1961487522b2f19510c5181ab45c69070a90eb824ec31581d95849b0406c3b2107f08cbb85e52320f14380a1dc8e6e22873e308063c78c011a412b00bfb864d6121a0e3381b20774413321e33043ec5c281c5f0e2f07174222032311e2e00fdc88dc4664222316c70389c1c3e0),
(0x1e70248236925092c9399dfa2d737e8b0579d675e3697e,0xea40bd4516e0040807fc074a6ed231ac13e2066b812c20659095c009b4056b22b70845890084e7b12159444064623c3e0),
(0xf3878b8921160f1b,0x56e026d0a484cae052c217c4005505aa0225c31d48ca885ab45b3c1e36049d87656126c101b0ec841fc232ee17948c83c50e0287723f10edc0374413321e33043ec5c281c6701fb92d2cb8d61c6100c78f1802348256017f709118b638126b0e2f8717838ba111019188f170389c1c3e0),
(0x79c3c5c4908b0,0x23b6020d1d9e0cd700856292101a80c5f878da0870143b96e8826643c66087d89118b6380e140e2f8717838ba111019188f170389c1c670),
(0xf3878b8922b38499,0x3b141f1024db196102f8010a628f0019098204018a23a53274910ac8d4c5b3c0d9c849d850e02877239b88a1cf8c2018f1e3006e8826643c66087d8b85038be1c5e01e893dcc78dc11a41e2e871700ac02fee122316c70389c0af919358444064623c3e0),
(0x79c3c5c49159c,0x5c1807fc637e493728650b38cc5ba3b331e3503e2065840ebb13659a48409d226bb227e0c5b8a3e243a916bd8ca884b0a4d5a2e3783854a4ec2b2b139b88a1cf8c2018f1e300469064d6121a0e3381b20774413321e33043ec5c281c5f0e2f02cbc4f1e2f731e370488c38ba1c5c08880c8c44ac02fee122316c70389c1c3e0),
(0x3ce049049424b24e737ef1d8ce56749a297e,0x752090e28b70371803fe0081076918e94c22c4e7b121592708b6381c3e0),
(0x3ce1e2e248,0x116e01d48b5402544215426ad16cf078e20f881961023c015e42b4b2e3800a7cc7a2440c27b98f1b838ce1c660e308063c78c008701e2f86cac24d820361e2f0469050ee5c5d0e2e015805fdc24462d8e049ac22203231193b0ec841fc232ee17948c83c789c1c3e0),
(0xf3878bace092b9be,0x44e80c38242213b78ca340482733909528cd201eea114b00b28b248406c229f1ca788f2c0300074308a18ec841fc23227097a0b91063e010fb10c78be9867481198188296c7807ee2ff00e3906cd0769c0855296486cb8764e12ee17948c83c789c1c3e0),
(0x3c5c91824923924e1e7cf7a7be456ce70af8,0x4a9426900c3d08a583dd4131c2094101c92fe44c342c673672147ec76420fe119770bca4641e3c3e0),
(0xf3878bace092b15b,0x4a94269002411170071d0244a2a14191384bd05c8831f0087d8ed380fec2b6b2d970c9d860ca261c22b40bbdc38e601c52d9384bb85e52320f10c78be9867481198188296c7807ee2ff00e27071c836683c3e0),
(0x79c3c5d670495,0x75c0666211f11d28cd200102212910be0c52c1b8c233b26400b2484be02ba22e3a830e0b8e611cd042a903f8838a52c90da706cd0765c32761d9384bb85e52320f191384bd05c8831052d8f00fdc5fe011f0087d8f13838e41c3e0),
(0x1e2ead7124abc916247249c567027046b,0x4874172c0d2e11701197c0d8a0bf9001c9a6389dee114b295904d20a4221198188296c780e863c3e0),
(0x3c5c91824959c24e26f759c,0x128003927ba8afe4587a26c5130d0997cd9c84ef701209c3d8654a3c770883046b01744274318fd8ec841fc232ee17948c83c644e12f417220c414b63c03f717f8047c021f63c3e0),
(0x1e2e48c124ace0928938,0x128d07ba84ce402ca32a518d88a1dc251e240408a583bb408440c921088000d8729e3c7801e4144649d1a450d27fd0ec841fc232ee17948c83c644e12f417220c7c021f6218f17d30ce90233031052d8f00fdc5fe01c3e0),
(0x249bdfa4e49a337d,0x88848440c2831b9197f836740ee414aa1),
(0x79c3c5d67046b,0x614097f838e048260129119d90e94587051cd055791598a564114609088456822e6329f08d48b04cd744408113b218f2c531a7c7a077680440142874aa18f8043ec78f21c7600c78be9867481198188296c7807ee2ff00e390450c789c1c3e0),
(0x3ce1e2eb38,0x252033b202098a7cc74a2855207f14734230e10f611030c6e4254a3c7b004089d90f8f40eed05d11044014286c133a550f1e438ec018f17d30ce90233031052d8f00fdc63e00ff0087d8ec9c25dc2f2919078f13838e41c3e0),
(0x24959c9a7916b37f,0x224a0f88190e84b081bb429210),
(0x79c3c5eb3846b,0x3a2c0e70518b0905138d4221a280610a7093a4b8fa0be0179d82a3cb744121108b989118a4ec24eb07468ca7c1c281c5f0e2e8444064622743139b8bb246330334009990ae8838bc1c7c087d8f13838e41c3e0)]
private def learned109 : Array (Nat × Nat) := #[
(0x48c59ce6fcd1b37f,0x26e00dcc1),
(0x1eb2494ace345e2b85179ad9a3516a4d1,0x17c01b2319b401d0c4bbc3c3e0),
(0x7aca345672494ace345e2b85179ad9a35eb88b5,0xf1c117005650be203900078c0),
(0x3ce1e2f59c,0x2080fd224c4003383cac522a42df24f30a2288102078e07f28cb08474a6aca17c4043d4556852152e40813a4903a5c7f043408508654a3c7e09670486825684737189f82be459020ec915d101d0c64d61276187d8bca4641e31770e3907174389c111019188f17838f81c3e0),
(0x79b3c5c918b398ad4de8d3937d,0x38c00fb200c78154078c23c3e0),
(0x3ce1e2e46b,0x892848741ad62570050583718010203a532b70827438fa0a8f27fc10600606a029f35a59720c155e456628a30484425a811731223149ac24ec30fb194f8385038be1c5e0e2e8444064623c7c0e27071c839041c3e0),
(0x3ce1e2f9be,0xa50895015ec5f3a420d11a00cae8173a478c08c38c6e4242a2855177580a7c8796018008a18ec9c25dc2f2919078ca9478c2018f19d198e9079081c720e2f8717838ba111019188f1f0389c1c3e0),
(0x3ce1e2eb36,0x461c01fc22061c4820fdc4fd00a0b326d143ec764e12ee17948c83c4352511012b70f20822fc03502e3f84a9479081c7c0e270721424623c3e0),
(0x1e70f17,0x32280f22461718b80a2289b26078e09610ab285f10121525ce8f21809d2481d2e3f872140e6e22873e308063c674663a419528f21039041c5f0e2f0717419263c7c0e3903ca4641e3c4e093b0c44064623c3e0),
(0x1e7117d8bdc5feb3b1be,0x2032031500c781758d202539c08008444064623c3e0),
(0x468a2d049a8f66cebc708dc248,0x1fb212eb2283090dc020243f323578a6c05dba416f2d8e06c94364e12ee1),
(0x3ce167048d,0x2c58018447f625990db2c66341c89017d922180ba86215177602bd4b91003cb03a184598a83a217c27a38bbd85dc427e212698c6e8199a444006b69ef5c25583b470da486d0c76483b4b0d978c47822901b1d041f0bba0364a0ac1177f04004222032311d9083f84526c3b2709770c578390e1c3e0),
(0x1e2cb382460922b38495,0x4d7012862e8b030d08e988e0e2bf91362885ccdab446152d9f8c6b00ba24242112e111b891822e371da22a708b6560fc612170bbd822cc0f72002f9106cb6683b2e189303bf076420fe119770c578242a314802b00bfb8488c5b1c03a18af805dfc1c3e0),
(0x79c1232b3849434a1b5d5e737b,0x38381868879e494329ae0858c245a08c111e4138dc57f22e1a2a5a9aaa4510a27ac38d6052a82002111019188bbf0642a31480e4383d340e863c3e0),
(0x79c2ce049159c,0x104c1cc2336312748af98d7f2317e1257803148c6c2ef6070d11b1458e662422746887c446e06d430e4604a18458a25d128d20a1dca2dc1c8b05f00c8c4624c0efe0e43847ec4ac02fee122316c7039141c3e0),
(0x1e70b38124367492a8b0,0x155802bc0e37175996d2a49980919240910fcc962c425c22371449815822efe080084440765c3b3410b10ccb4b6902e23191889868597027c3290a8c5203688a9c2241108a28769e3c8d07728ec841fc232ee18af0721c0ac02fee122316c7039141c3e0),
(0xf3859c0921b3a495,0x44306c805098677918d6846d81dec2ddd34609f238283a3b4454e1124c8504423ef214509f0cb69e3b2e18008444064622ee5188f06c841fc232ee18af047ec642a31480e43815805fdc24462d8e07228391a1c3e0),
(0x1e70b381243675160938,0x26b8049a00b180d5c079046fa1da5485b0037c6327267d89eb0e2964e8d25608bbf82002111019188c85462901c8d043b9174487e6516e089300b1463483c8f02b00bfb8488c5b1c0e43811b8b9141c3e0),
(0xf3859c092337c8b0,0x26c607720d992863c46ae6cd433c490c7410244ef60121187c455ba0d430a550f24008dc493428e402b045dfc100108880b88c791a123117728c88c07e6516e089300b1463483c8f01e5815805fdc24462d8e07228390e1c3e0),
(0x1e7024824a2bcd162938,0x14ab090083bd8464e46af146099eb0cec04ac1177f0400422203231143b96c700ba243f328b704498390e1c3e0),
(0x79c2ce04919be,0x1b32025794d8c8ee4027b11ab9bbd80f1241f1156e8350c29543c9204330cd2479221286116288fcca348322308b70723c07961126077f015805fdc24462d8e072281c463c8d09188bb94790e1c3e0),
(0x3ce1670248,0x71b03bd80e3001f1107d9d2a8479822941409136d448dc52fb01628eccc3668110409080be70883632c003f783f3439260e231e46815805fdc24462d8e03b9460bc328f18a402b045dfc100108880c8c45fc232ee18af0721c39141c3e0),
(0xf3859c567492a8b0,0x6d4405282ef6195d03410a37821da39528cd200ec001d710f9885f0562c446e26b512b045dfc100108880ec9c36420fe119770c578253e11a9189306cb842ca360e08328ecd079281b4e07118c8c44c342cb813e196d3c642a314807728f21c39141c3e0),
(0x79c2ce337c495,0x4d20254a059f0b1c283844948008104ed18f8c683a0a37121217254363e061a149788594597023ef2b0701f0ca0ca3b4f1da706cd05df829361d9384bb862bc114318fd8c85479141148096d045dc3928112601e58300c1c46274309188bb94790e1c3e0),
(0xf3859c5674d6046b,0x1f303b014ec478f447e21b0702cc863e434b169a41484425a8044625608bbf820021110190a8f2282290129f0e4a046a4624c0e2319188bb94790e1c3e0),
(0x79c2ce337c8b0,0x1d700b28cae8a36231bc114a005f04c342b16265c0a818879841a116ce8d838237203a419528f25c283a246e21fb94a3c55822efe080084440764e12ee18af04854791411480e4a0388c4e86123117728f21c392c1c3e0),
(0x79c2ce337c46b,0x1c7a09d6003545f6434981e4b8cd20888c500108880c7ec642a3c8a08a400900653e1c9408d48c4981c46274309188bb94790e1c3e0),
(0x3ce16719be,0x112004a4004084074582c63e313da836746c1c020613850caa4a37203a419528f26439301c96071188f2c0e86123118a403b9460bc3c8708a18f22839281c3e0),
(0x79c2ce2b3846b,0x11a422fc12ea27309278c5c70661410b18cbfc231613b012c40d07417f227f6170d11b14448443703a550861cc1aa2ef60b632c5981e7611c119a41484422b4044629188bbf0651e314808fd8f2281c883120277400900653e1c9408d48c4981f9a1c9a05f00bbf8390e1c3e0),
(0x78b2ce09199bf7ad9a3527c8b0,0x7cc117e00b18a878a5740497209b8876892c83b3f1883046b004842d041237135a8926c3b2707b903bd822cc041b27f08cbb862bc04f7192e8817ca42a31480),
(0xf3859c5671270495,0xccc1cc2235018bf0b8689a8263703883084dc040c3c9c06481bbd822cc041b2da706cd064622fe1149b0ec9c25dc315e08fd8f22839340be0177f0721c254a3c9b0),
(0x9188b5cdf9a3427006b,0x27b8497452c86d253)]
private def learned110 : Array (Nat × Nat) := #[
(0x1e2c93824a1ce00d4f19,0x95d0058c026e23c8249b0ec9c25dc315e0),
(0x24666fcd1b17b,0x45784d141f0611661),
(0x79c2ce2b38495,0x393a1b2e1),
(0x1e2c48ccdf9a34928938,0x1c9f0e4f0441823580e8d290a8c5201dec1ca00),
(0x3ce167159c,0xa2c08d88bcac02c605c001f3145f81cc25b3c1020990ac5188658818fb0081857f228fe12370b8688d8a2e07112110dc0cbb234aa1e51072841dec1ca0040f0c6e4254a3c9b05f00c8c45df82efe09478a4d8764e12ee18af047ec642a3c8a08a40721c39341c3e0),
(0x1e70b38,0x12a509a2948444c3431c1020181fbc39461c9a07220c480b9281c8a089303b945dd01c870),
(0xf389be92344900b5,0xf886fb024d0026839188bb9460bc29361d9384bb86590119106bc91744a38c12530da18c4981f62074a1da48729022bc1c870),
(0xf38cdf1234490938,0x52e8052843c831e612b045dfc100108880ecbc76960ff81d920cd30126c3b2709770b5e48ba251c6092986d0c624c0fb103a50ed243948115e0da80058c62a01ca5071189d0c24622ee519478c520390e1c3e0),
(0x79c66f891a248,0x1bec00f8892d0e9543ca606bc91744a5901191082f0a4d8764e12ee1d978c71824a61b43189303ec40e943b490e520388c4e86123117728c578390e1c3e0),
(0x3ce337c48d,0x5b2c26341ca707ea89d285ff03b490d920c49820bc311e08a4072901c46274309188bb94790e1c3e0),
(0x1e719be,0xb180d5466b81b37176a0326c3688a81d12b00a7089dec1b2b056d889ec1fdc3b1c00f88b4f052626531055f870c45e4846c8190a8f2a01c46274308a403b94790e0c931e520444064623c3e0),
(0x79c12351ae938,0xd950398446a02e1a28bf08ac4da827231193206d30016669361d9384bb85dec0f831957872900fde52ac1d978a0f85dd01b2508af072a41dca3c870),
(0xf38246a4e49e6d5a,0x117e01f31b984b678232a32158962057f22e1a23628c8c45df83b4c0799002ccd26c3b2709770bbd81f0632af0e5201fbca5583b2f141f0bba0364a115e0e5483b94790e1c3e0),
(0x337e48d2359b5d1aed5b,0xd9f035685eba0173046c0ed345e641b2f1),
(0x3ce091a46b,0xac2117e07ae8b9849a24232a38a80962042c60bf91e558b8688d8a3cac0e55035e48ba24edd298d0c8c45df8328f18a406d34769800b3349b0ec9c25dc2ef607c18cabc1ff03b2413f794ab0765e283e177406c9422bc1ca907728c71824a61b431e5204498390e1c3e0),
(0x1e7048d,0x22fc056131a813bcc4ae46ba5189285b2c76383cad0da486d346462311e08a4024d8764e12ee18af0721c39481ca90),
(0x79c1b5cd699c0,0x51603888b868097a2d39190a8c5201c467c610e5703f3424c81ca90e52048c45dca3c870),
(0xf38279cdff382f1b,0xb7421941b3318df8bbc8838c03e6190d01b2079520ebb1d9e090ac4c8432151e5704520390e1ca40),
(0xf3836b91b49e737f,0xd99839f00fe00e6103938c5f879601caf011589b2ce4622ef607c18f2a4255e1ca4090a8f2b822901c870),
(0x2ce48da4b07aea4ef3826b5,0x7b802aa325792280a53032531d9d86cf4448a25390),
(0x1e706d723692c09e79c1,0x277021941b3319a98bbc8a21a23e61d9e0a01005343cb203f10edc01f9a069405fc81620ddf821c6090d01b20642a31480e438007062fc03502e58872a438ba1cae0e520444064623c3e0),
(0xf3836b91b49604f3,0x36780539048b072bc497a3cb3000e0c5f806a05cb1069c8c99039521c5d0e5707290222032311),
(0x79c1b5cd6808d,0xbf9014d19620c934492139188bbf0794807e21db803f34395212151e5704520390e1c3e0),
(0x3ce08d6248,0xd960e6111a80c5f857cc618439ae172d4395e09e928868494c1c6a29a908c58858c396812861da2295804ba252c808c884a3c5dec0642190a8c52022dc1c5d08880c8c4624c09c22d9583f18485c2f831e5484abc39481b2107f08cbb862bc1c8707f709118b95c1c3e0),
(0x1e7046b,0x58c08d2518b0905138d4221a290918bf00d409e761c7d01200c84422e6329f0e5b048c46352312609478f2a40c8432151e5704520390e1ca40),
(0x1e704f3,0x16007958b44c367404a521f30007063f63c5d08880c6e423ec068008bf00d40b9520bf902c41b730e54a3cb70e5204854795c1148077e0f21c24623c3e0),
(0xf38,0x79581700145832ba28d88858c3970117e01a8117644f180dcc38dc84a94796e0642190a8f2b839521ca4049b0ec9c25dc328f18af04520390e12311),
(0x137f,0x22a81cb90),
(0xb58,0x22f01cb90),
(0xaf8,0x22f81cb90),
(0xb38,0x236a1cb90),
(0xcf8,0x24f41cb90)]
private def learned111 : Array (Nat × Nat) := #[
(0xd38,0x25481cb90),
(0x137d,0x254c1cb90),
(0x6af,0x23941cb90),
(0x4af,0x267e1cb90),
(0xaf,0x268c1cb90),
(0x4b8,0x2aae1cb90),
(0xd18,0x1e221cbe0),
(0xf18,0x1eca1cbe0),
(0x48f,0x364c1cc30),
(0xd58,0x22381cc50),
(0xf58,0x26281cc60),
(0x8d0,0x1e521cc70),
(0x157b,0x1ffe1cc80),
(0x8f4,0x25dc1cca0),
(0x68f,0x44a439721cca0),
(0x8b8,0x478839721cca0),
(0x938,0x184039721ccc0),
(0x48d,0x369a1cce0),
(0xb7b,0x55d039721cce0),
(0x958,0x34f039761cce0),
(0x495,0x365c1ccf0),
(0xad2,0x21f61cd00),
(0xada,0x22861cd00),
(0xad6,0x23f61cd00),
(0xf3b,0x1fbe1cd10),
(0x113b,0x465039a81cd10),
(0x497,0x36561cd20),
(0x11b633aaf2,0xd9c051c4776e23f71933072e439a61cd00),
(0xb7d,0x24600f881d9c032845836324e0e5c87308399c1cc40),
(0xf3d,0x22761cdb0),
(0x113d,0x47bc39a81cdb0),
(0x13be,0x1f88387c1cdc0)]
private def learned112 : Array (Nat × Nat) := #[
(0xaf34bf13ce6baf17,0x136c0e6e257b14279f0f839a61cdb0),
(0x4919be,0x27e813300c34281220428bbf81dca3cdf0611912bca4a6234011228b2c88e20015e14021083447e64b251d9e04cdc2528321518f6848c0251e2f160775811a8a50c3cda01e5806000e86122302b00f0f839a01cdb0e5e8735439bc1ccb0e5c8736439a61cc10),
(0x921e3aaf259d1b5e2b8d5b,0xe2a00c5230d90c84aac6c6f1312f02ae44102238e30941a4589ba8640010200a1dca4cc05601e70055a036381b390d9d86cf028e223f7139b8f34039a21ccf0e5c8735c387c1cd40e6b0733839821cd30),
(0xd2959c9ad9b4ca2e93a,0x7fe05d1027ac113c7cd30),
(0x490f1d8ce22c566d59d,0x94014f04f422ccc20ab12510cc9a2081175518cec9b8c2af2193a0282cc84640441b09015b864cc05601e7006cec3678147118f683e20658412952e1f0735039a61cc00e5d0736439721cc10),
(0x490f175795670daf15d,0x6c500201afe4122c2aa036c68a1dcb9c0098c2ab406c703678147111fb8f0f839ae1cb90e68072f0399c1cd30),
(0x921e2ef1d12946715e46b5,0x35f80dfa0b6d13d0836604de26ab91094182044a78238e37428a458b9c41ce105890f390054a418128798d5ccd5f23ce301551b2c0196448772d8e073801c50126602b00ecec367812981d9e8d1c4564a31ed07c40cb08252a43f71e6b870f839a81cb90e6507344397a1ccb0e6c8734039821cd30),
(0x1243c5de3a25245aabc8d6959c,0x94010004e2a0d9803789f38815722783306292c484102261b25d108c84b9c805ea32461af804ba243a925721ca504d4c5573357c8a1dca4cc0560195b855a036381b390d9d82010b678147118f683e206584129521fb8f35c387c1cb90e650734439b21cd00e6f0733839821cd30),
(0x921e2ef1d129467116aaf2,0xea40bd452941040807fc0c9a677e25951bb48f9c62e7b1e730739423da080427c40ecf025841471194a90fdc79c01cb90e1f0736439bc1cd00),
(0x49025078ec67116aaf357bd5fab7e6b5,0xbe00aacb15b8941628f2365913718122c21b0074588204060a2f8815c690d38c554730814bb94a6046a43b3c0d9c86cf44d64253909788958079c01cd90e69872e839a81c3e0e5f87338397a1cc10),
(0x24845ac568d6959c,0xaf903531c7b409182f88193380ea48c302fc3294a0ae882ae67b1c0e6c872e439941cd10),
(0x490f1d45aabccd686d1,0x2040bd4634e3402125dcb6780d5a11d493f0ca5283b1c0e1f07378399c1cb90),
(0x8b537aacdc8e224f,0x95b059284c840ae06ca109610f32c39761cc20),
(0x490f1712813ca3388b5,0xff83b48d6984e7b14bb96cf024600f881e7582cbc5ddc3cea026d054a40adc3ce90e7401cdc408e284f395e8277442fc7ce70e700083486b044041e6c8733839721cd70e5d070f839b61cd10),
(0x921e2e8b4,0x2a52056e195e855cc47ee5ba217fc044ac088c5b1c0e700735c39741cca0e68872e439a01cc30),
(0x1243c5c4a04f2,0x5268736839d8220d22b00f38039da1cc10),
(0x24845a93cd26e97c4bf15ea2b4af2,0x4bc0081141a9a14cc18a2b6d332a12e0455f22b251e748936ca3da0e7b239b8bd884ad6203111e891bbc08185bb72176849980ac03ce00e1f0735039961cd90e698734039721cc10),
(0x92116a250279a4dd30097e2bd456aafcaf357babf6b7f19c,0x16ae06f135b69b7c455f2277918f6846d821ea02aa3e743f3a45cf6401c12b58c5f80ac03ce00e1f0736439a61cc10),
(0x921e2e250,0x4a2037804196333513dd949ac1dc601b0040390200b9e00b4c239b8999085704c4434279a7745ee61cef08e683b0cd2ee5279094c0ecf036761b3d1d9c095ec63b63cee022316c7039c01ced0e6d8735039ba1c3e0e680733839941cd30),
(0x490f17,0x152900c6915b8565e3573111292b7ca528449a28df81860a584224528650be2021ea32bb094784cdcb9e21ced0d8e0158079c01cd70e5d0732839a21cb90e5d8737839881cc10),
(0x78b24ee33cf5c,0x6f104c08812855144694177e0bbf83676123008a407360387c1cb90),
(0x490f1b,0xa6817f21cb205c69f3cc097a446e248b1061055f4601c1e7004a187688a56014e111744a528326707e19058c666e128f14bb92010b678123008a403fe0a24c1cf2022316c70387c1cbd0e6b8734039a61cde0e5c8733839b21cc10),
(0x248,0x171a0bf9174591b1448dc48f225961cbf4122c207411a800200a2fc3cf405f00a5dc8adc5b3c099b817449c68523009478ca507688aefe07728c520224c1cf20e700488c1384444622b00ec70387c1cd00e69872e839ba1cce0e5c8736039b21cc10),
(0x46b,0x555839721cf50),
(0x6b8,0x40d039721cf50),
(0x68c,0x254a1cf60),
(0x738,0x16d8397a1cf70),
(0x8b1,0x49f439721cf80),
(0xaf2,0xfdc39a01cfa0),
(0x4b1,0x1b8839a01cfa0),
(0xaf6,0x11b839a01cfa0),
(0xafa,0xae039a01cfa0)]
private def learned113 : Array (Nat × Nat) := #[
(0x115c78dbc74a2e8b5,0x190e1c8062b71020409b4234e35ce925dc964a3b3c08f6848c01f10317023c60060048d47cf80e698732439741c3e0e7d8733839961cd90e5c87334397a1cdb0),
(0x3c5c9e4250,0xaf909670985c89882ff11645124548f2251bf08b80cc2019420f88055a14854b9fe01801211091a8c80823582106905f8ce6e284f3e688732839a01cbb0e7c07310399a1cbf0e61070f839b61cfb0),
(0x2b7e251,0x96702be449882617248a93fc4591440e613c891e3083002aca18b8091a8e6ce0f8807758c6fc1e82128f04d484cdcb9a21cca0e68072ec39f01cbd0e1f0733439b61cfb0e5d0731039f81cb90),
(0x26b99be,0xb9d05928c85463da0eeb01a0011a8879601800e7c0732c39a01cd90e6a8736c39f61c3e0),
(0x1e2e8b5,0x37802c40517e193a01368d73a4af925928ccd463da0f8818b811fa4cf1805de18c48be74ba0404db22bd8ecf023b63d001e8081cdc509e7cf90e7a873f839f61cf70e7c0732c39b21ccd0e5e870f839b61cd30),
(0xf17,0x15f20ff1196709e4489882e7b28b80cc200ad62f8807758c854ba061d02026d96cf00af631db1e800f4040e6e284f3e650734439761cf80e66872fc39b21cd00e69870f839f61cdb0),
(0x4d0,0x22901d040),
(0x115a,0x1dca1d040),
(0x4f4,0x251e1d050),
(0x498,0x48c039721d050),
(0x478,0x474839721d050),
(0x8b4,0x485439a01d050),
(0x251,0x4cdc39721d070),
(0x97f,0x36781d080),
(0x77b,0x462439ea1d090),
(0xb3b,0xb0073e03a1a1d0a0),
(0x4f2,0x58c3a081d0b0),
(0xb7f,0x25dc399c1d0c0),
(0x159d,0x61a08cc802145c461cd00e7c0741839b61cc00),
(0x19be,0x1d0c387c1d110),
(0xf1b,0x7b81cf3048b12be8c0383d0e0e7e874103a181d120e88073ec3a1e1cd30),
(0x119c,0x22fc1d130),
(0x1138,0x1a80744839741d140),
(0xb1b,0x3a074483a201d140),
(0x8b3,0x466439f01d150),
(0x0,0x24b873403a2e1d160)]
private def learned : Array (Array (Nat × Nat)) := #[learned0,learned1,learned2,learned3,learned4,learned5,learned6,learned7,learned8,learned9,learned10,learned11,learned12,learned13,learned14,learned15,learned16,learned17,learned18,learned19,learned20,learned21,learned22,learned23,learned24,learned25,learned26,learned27,learned28,learned29,learned30,learned31,learned32,learned33,learned34,learned35,learned36,learned37,learned38,learned39,learned40,learned41,learned42,learned43,learned44,learned45,learned46,learned47,learned48,learned49,learned50,learned51,learned52,learned53,learned54,learned55,learned56,learned57,learned58,learned59,learned60,learned61,learned62,learned63,learned64,learned65,learned66,learned67,learned68,learned69,learned70,learned71,learned72,learned73,learned74,learned75,learned76,learned77,learned78,learned79,learned80,learned81,learned82,learned83,learned84,learned85,learned86,learned87,learned88,learned89,learned90,learned91,learned92,learned93,learned94,learned95,learned96,learned97,learned98,learned99,learned100,learned101,learned102,learned103,learned104,learned105,learned106,learned107,learned108,learned109,learned110,learned111,learned112,learned113]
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
private theorem block3806 : checkWindow 3806 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3870 : checkWindow 3870 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3934 : checkWindow 3934 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block3998 : checkWindow 3998 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4062 : checkWindow 4062 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4126 : checkWindow 4126 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4190 : checkWindow 4190 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4254 : checkWindow 4254 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4318 : checkWindow 4318 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4382 : checkWindow 4382 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4446 : checkWindow 4446 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4510 : checkWindow 4510 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4574 : checkWindow 4574 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4638 : checkWindow 4638 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4702 : checkWindow 4702 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4766 : checkWindow 4766 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4830 : checkWindow 4830 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4894 : checkWindow 4894 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block4958 : checkWindow 4958 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5022 : checkWindow 5022 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5086 : checkWindow 5086 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5150 : checkWindow 5150 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5214 : checkWindow 5214 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5278 : checkWindow 5278 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5342 : checkWindow 5342 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5406 : checkWindow 5406 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5470 : checkWindow 5470 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5534 : checkWindow 5534 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5598 : checkWindow 5598 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5662 : checkWindow 5662 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5726 : checkWindow 5726 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5790 : checkWindow 5790 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5854 : checkWindow 5854 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5918 : checkWindow 5918 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block5982 : checkWindow 5982 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6046 : checkWindow 6046 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6110 : checkWindow 6110 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6174 : checkWindow 6174 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6238 : checkWindow 6238 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6302 : checkWindow 6302 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6366 : checkWindow 6366 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6430 : checkWindow 6430 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6494 : checkWindow 6494 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6558 : checkWindow 6558 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6622 : checkWindow 6622 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6686 : checkWindow 6686 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6750 : checkWindow 6750 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6814 : checkWindow 6814 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6878 : checkWindow 6878 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block6942 : checkWindow 6942 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block7006 : checkWindow 7006 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block7070 : checkWindow 7070 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block7134 : checkWindow 7134 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block7198 : checkWindow 7198 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block7262 : checkWindow 7262 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block7326 : checkWindow 7326 64 = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem block7390 : checkWindow 7390 58 = true := by decide +kernel
private theorem allChecked (i : Nat) (lo : premiseCount ≤ i) (hi : i ≤ finalIndex) : checkStep i = true := by
  unfold premiseCount at lo
  unfold finalIndex at hi
  by_cases h5598 : i < 5598
  ·
    by_cases h4702 : i < 4702
    ·
      by_cases h4254 : i < 4254
      ·
        by_cases h3998 : i < 3998
        ·
          by_cases h3870 : i < 3870
          ·
            exact window_sound block3806 (by omega) (by omega)
          ·
            by_cases h3934 : i < 3934
            ·
              exact window_sound block3870 (by omega) (by omega)
            ·
              exact window_sound block3934 (by omega) (by omega)
        ·
          by_cases h4126 : i < 4126
          ·
            by_cases h4062 : i < 4062
            ·
              exact window_sound block3998 (by omega) (by omega)
            ·
              exact window_sound block4062 (by omega) (by omega)
          ·
            by_cases h4190 : i < 4190
            ·
              exact window_sound block4126 (by omega) (by omega)
            ·
              exact window_sound block4190 (by omega) (by omega)
      ·
        by_cases h4446 : i < 4446
        ·
          by_cases h4318 : i < 4318
          ·
            exact window_sound block4254 (by omega) (by omega)
          ·
            by_cases h4382 : i < 4382
            ·
              exact window_sound block4318 (by omega) (by omega)
            ·
              exact window_sound block4382 (by omega) (by omega)
        ·
          by_cases h4574 : i < 4574
          ·
            by_cases h4510 : i < 4510
            ·
              exact window_sound block4446 (by omega) (by omega)
            ·
              exact window_sound block4510 (by omega) (by omega)
          ·
            by_cases h4638 : i < 4638
            ·
              exact window_sound block4574 (by omega) (by omega)
            ·
              exact window_sound block4638 (by omega) (by omega)
    ·
      by_cases h5150 : i < 5150
      ·
        by_cases h4894 : i < 4894
        ·
          by_cases h4766 : i < 4766
          ·
            exact window_sound block4702 (by omega) (by omega)
          ·
            by_cases h4830 : i < 4830
            ·
              exact window_sound block4766 (by omega) (by omega)
            ·
              exact window_sound block4830 (by omega) (by omega)
        ·
          by_cases h5022 : i < 5022
          ·
            by_cases h4958 : i < 4958
            ·
              exact window_sound block4894 (by omega) (by omega)
            ·
              exact window_sound block4958 (by omega) (by omega)
          ·
            by_cases h5086 : i < 5086
            ·
              exact window_sound block5022 (by omega) (by omega)
            ·
              exact window_sound block5086 (by omega) (by omega)
      ·
        by_cases h5342 : i < 5342
        ·
          by_cases h5214 : i < 5214
          ·
            exact window_sound block5150 (by omega) (by omega)
          ·
            by_cases h5278 : i < 5278
            ·
              exact window_sound block5214 (by omega) (by omega)
            ·
              exact window_sound block5278 (by omega) (by omega)
        ·
          by_cases h5470 : i < 5470
          ·
            by_cases h5406 : i < 5406
            ·
              exact window_sound block5342 (by omega) (by omega)
            ·
              exact window_sound block5406 (by omega) (by omega)
          ·
            by_cases h5534 : i < 5534
            ·
              exact window_sound block5470 (by omega) (by omega)
            ·
              exact window_sound block5534 (by omega) (by omega)
  ·
    by_cases h6494 : i < 6494
    ·
      by_cases h6046 : i < 6046
      ·
        by_cases h5790 : i < 5790
        ·
          by_cases h5662 : i < 5662
          ·
            exact window_sound block5598 (by omega) (by omega)
          ·
            by_cases h5726 : i < 5726
            ·
              exact window_sound block5662 (by omega) (by omega)
            ·
              exact window_sound block5726 (by omega) (by omega)
        ·
          by_cases h5918 : i < 5918
          ·
            by_cases h5854 : i < 5854
            ·
              exact window_sound block5790 (by omega) (by omega)
            ·
              exact window_sound block5854 (by omega) (by omega)
          ·
            by_cases h5982 : i < 5982
            ·
              exact window_sound block5918 (by omega) (by omega)
            ·
              exact window_sound block5982 (by omega) (by omega)
      ·
        by_cases h6238 : i < 6238
        ·
          by_cases h6110 : i < 6110
          ·
            exact window_sound block6046 (by omega) (by omega)
          ·
            by_cases h6174 : i < 6174
            ·
              exact window_sound block6110 (by omega) (by omega)
            ·
              exact window_sound block6174 (by omega) (by omega)
        ·
          by_cases h6366 : i < 6366
          ·
            by_cases h6302 : i < 6302
            ·
              exact window_sound block6238 (by omega) (by omega)
            ·
              exact window_sound block6302 (by omega) (by omega)
          ·
            by_cases h6430 : i < 6430
            ·
              exact window_sound block6366 (by omega) (by omega)
            ·
              exact window_sound block6430 (by omega) (by omega)
    ·
      by_cases h6942 : i < 6942
      ·
        by_cases h6686 : i < 6686
        ·
          by_cases h6558 : i < 6558
          ·
            exact window_sound block6494 (by omega) (by omega)
          ·
            by_cases h6622 : i < 6622
            ·
              exact window_sound block6558 (by omega) (by omega)
            ·
              exact window_sound block6622 (by omega) (by omega)
        ·
          by_cases h6814 : i < 6814
          ·
            by_cases h6750 : i < 6750
            ·
              exact window_sound block6686 (by omega) (by omega)
            ·
              exact window_sound block6750 (by omega) (by omega)
          ·
            by_cases h6878 : i < 6878
            ·
              exact window_sound block6814 (by omega) (by omega)
            ·
              exact window_sound block6878 (by omega) (by omega)
      ·
        by_cases h7198 : i < 7198
        ·
          by_cases h7070 : i < 7070
          ·
            by_cases h7006 : i < 7006
            ·
              exact window_sound block6942 (by omega) (by omega)
            ·
              exact window_sound block7006 (by omega) (by omega)
          ·
            by_cases h7134 : i < 7134
            ·
              exact window_sound block7070 (by omega) (by omega)
            ·
              exact window_sound block7134 (by omega) (by omega)
        ·
          by_cases h7326 : i < 7326
          ·
            by_cases h7262 : i < 7262
            ·
              exact window_sound block7198 (by omega) (by omega)
            ·
              exact window_sound block7262 (by omega) (by omega)
          ·
            by_cases h7390 : i < 7390
            ·
              exact window_sound block7326 (by omega) (by omega)
            ·
              exact window_sound block7390 (by omega) (by omega)
private theorem finalEmpty : database finalIndex = (0, 0) := by decide +kernel

private theorem anchored {h : Coloring} (hp : Packet h) (ha : Anchors h) : CupCap h := by
  by_contra hn
  have contradictionClause := derived_sound hp ha hn allChecked finalIndex le_rfl
  exact not_holds_empty (value h) (by simpa only [finalEmpty] using contradictionClause)


private def Same (g : Coloring) (S : Finset (Fin 16)) (t : Bool) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
private theorem card3 (a b c : Fin 16) (hab : a < b) (hbc : b < c) : ({a, b, c} : Finset (Fin 16)).card = 3 := by
  have nab : a ≠ b := by omega
  have nac : a ≠ c := by omega
  have nbc : b ≠ c := by omega
  simp [nab, nac, nbc]
private theorem same3 {g : Coloring} (hp : Packet g) (k : Bool) (a b c : Fin 16) (hab : a < b) (hbc : b < c) (habc : g a b c = k) : Same g {a, b, c} k := by
  intro x hx y hy z hz xy yz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> first | assumption | omega
private theorem card4 (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d) : ({a, b, c, d} : Finset (Fin 16)).card = 4 := by
  have nab : a ≠ b := by omega
  have nac : a ≠ c := by omega
  have nad : a ≠ d := by omega
  have nbc : b ≠ c := by omega
  have nbd : b ≠ d := by omega
  have ncd : c ≠ d := by omega
  simp [nab, nac, nad, nbc, nbd, ncd]
private theorem same4 {g : Coloring} (hp : Packet g) (k : Bool) (a b c d : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d) (habc : g a b c = k) (hbcd : g b c d = k) : Same g {a, b, c, d} k := by
  have habd : g a b d = k := by
    rcases hp a b c d (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hacd : g a c d = k := by
    rcases hp a b c d (by omega) (by omega) (by omega) with h | h | h <;> grind
  intro x hx y hy z hz xy yz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;> first | assumption | omega
private theorem card5 (a b c d e : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) : ({a, b, c, d, e} : Finset (Fin 16)).card = 5 := by
  have nab : a ≠ b := by omega
  have nac : a ≠ c := by omega
  have nad : a ≠ d := by omega
  have nae : a ≠ e := by omega
  have nbc : b ≠ c := by omega
  have nbd : b ≠ d := by omega
  have nbe : b ≠ e := by omega
  have ncd : c ≠ d := by omega
  have nce : c ≠ e := by omega
  have nde : d ≠ e := by omega
  simp [nab, nac, nad, nae, nbc, nbd, nbe, ncd, nce, nde]
private theorem same5 {g : Coloring} (hp : Packet g) (k : Bool) (a b c d e : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (habc : g a b c = k) (hbcd : g b c d = k) (hcde : g c d e = k) : Same g {a, b, c, d, e} k := by
  have habd : g a b d = k := by
    rcases hp a b c d (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hacd : g a c d = k := by
    rcases hp a b c d (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hace : g a c e = k := by
    rcases hp a c d e (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hade : g a d e = k := by
    rcases hp a c d e (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hbce : g b c e = k := by
    rcases hp b c d e (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hbde : g b d e = k := by
    rcases hp b c d e (by omega) (by omega) (by omega) with h | h | h <;> grind
  have habe : g a b e = k := by
    rcases hp a b c e (by omega) (by omega) (by omega) with h | h | h <;> grind
  intro x hx y hy z hz xy yz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega
private theorem card6 (a b c d e f : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f) : ({a, b, c, d, e, f} : Finset (Fin 16)).card = 6 := by
  have nab : a ≠ b := by omega
  have nac : a ≠ c := by omega
  have nad : a ≠ d := by omega
  have nae : a ≠ e := by omega
  have naf : a ≠ f := by omega
  have nbc : b ≠ c := by omega
  have nbd : b ≠ d := by omega
  have nbe : b ≠ e := by omega
  have nbf : b ≠ f := by omega
  have ncd : c ≠ d := by omega
  have nce : c ≠ e := by omega
  have ncf : c ≠ f := by omega
  have nde : d ≠ e := by omega
  have ndf : d ≠ f := by omega
  have nef : e ≠ f := by omega
  simp [nab, nac, nad, nae, naf, nbc, nbd, nbe, nbf, ncd, nce, ncf, nde, ndf, nef]
private theorem same6 {g : Coloring} (hp : Packet g) (k : Bool) (a b c d e f : Fin 16) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f) (habc : g a b c = k) (hbcd : g b c d = k) (hcde : g c d e = k) (hdef : g d e f = k) : Same g {a, b, c, d, e, f} k := by
  have habd : g a b d = k := by
    rcases hp a b c d (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hacd : g a c d = k := by
    rcases hp a b c d (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hace : g a c e = k := by
    rcases hp a c d e (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hade : g a d e = k := by
    rcases hp a c d e (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hadf : g a d f = k := by
    rcases hp a d e f (by omega) (by omega) (by omega) with h | h | h <;> grind
  have haef : g a e f = k := by
    rcases hp a d e f (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hbce : g b c e = k := by
    rcases hp b c d e (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hbde : g b d e = k := by
    rcases hp b c d e (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hbdf : g b d f = k := by
    rcases hp b d e f (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hbef : g b e f = k := by
    rcases hp b d e f (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hcdf : g c d f = k := by
    rcases hp c d e f (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hcef : g c e f = k := by
    rcases hp c d e f (by omega) (by omega) (by omega) with h | h | h <;> grind
  have habe : g a b e = k := by
    rcases hp a b c e (by omega) (by omega) (by omega) with h | h | h <;> grind
  have habf : g a b f = k := by
    rcases hp a b d f (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hacf : g a c f = k := by
    rcases hp a c d f (by omega) (by omega) (by omega) with h | h | h <;> grind
  have hbcf : g b c f = k := by
    rcases hp b c d f (by omega) (by omega) (by omega) with h | h | h <;> grind
  intro x hx y hy z hz xy yz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega
end OMA.CupCapBranch

open OMA.CupCapBranch in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro g
  dsimp only
  intro hp hno _ hno6 base tail last
  have h := anchored hp ⟨base.1, base.2.1, base.2.2.1, base.2.2.2.1, base.2.2.2.2, tail.1, tail.2, last⟩
  rcases h with h | h | h | h
  · obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, habc, hbcd, hcde⟩ := h
    exact (hno ⟨{a,b,c,d,e}, card5 a b c d e hab hbc hcd hde, same5 hp true a b c d e hab hbc hcd hde habc hbcd hcde⟩).elim
  · obtain ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, habc, hbcd, hcde, hdef⟩ := h
    exact (hno6 ⟨{a,b,c,d,e,f}, card6 a b c d e f hab hbc hcd hde hef, same6 hp false a b c d e f hab hbc hcd hde hef habc hbcd hcde hdef⟩).elim
  · obtain ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, haxy, hxyb, hauv, huvb⟩ := h
    left
    refine ⟨a,b,{a, u, v, b},{a, x, y, b},by omega,by simp,by simp,by simp,by simp,?_,?_,?_,?_,?_⟩
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h <;> rcases h with rfl | rfl | rfl | rfl <;> omega
    · intro p h₁ q h₂ r h₃ hpq hqr _
      exact same4 hp false a u v b hau huv hvb hauv huvb p h₁ q h₂ r h₃ hpq hqr
    · intro p h₁ q h₂ r h₃ hpq hqr _
      exact same4 hp true a x y b hax hxy hyb haxy hxyb p h₁ q h₂ r h₃ hpq hqr
    · exact card4 a u v b hau huv hvb
    · exact card4 a x y b hax hxy hyb
  · obtain ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, haxb, hauv, huvw, hvwb⟩ := h
    right
    refine ⟨a,b,{a, u, v, w, b},{a, x, b},by omega,by simp,by simp,by simp,by simp,?_,?_,?_,?_,?_⟩
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · rcases h with rfl | rfl | rfl | rfl | rfl <;> omega
      · rcases h with rfl | rfl | rfl <;> omega
    · intro p h₁ q h₂ r h₃ hpq hqr _
      exact same5 hp false a u v w b hau huv hvw hwb hauv huvw hvwb p h₁ q h₂ r h₃ hpq hqr
    · intro p h₁ q h₂ r h₃ hpq hqr _
      exact same3 hp true a x b hax hxb haxb p h₁ q h₂ r h₃ hpq hqr
    · exact card5 a u v w b hau huv hvw hwb
    · exact card3 a x b hax hxb
