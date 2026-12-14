import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Adapted from the bitset SubRup + mono5 certified verifier by @bajisci, commit
7414cd75797ba9e3ded0e6921083ce214e8ca907 in bajisci/open-math-agents
(merged in proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1.lean).

Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1 (g 4 5 8 = true, g 7 10 11 = true).
-/

namespace OMA.E107H2R1H1R1H1

private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)


private def Anchors (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = false ∧ g 4 5 8 = true ∧ g 7 10 11 = true

private inductive T8 where
  | z
  | l (a b c d e f g h : Nat)
  | n (a b c d e f g h : T8)

private def T8.get (t : T8) (sh i : Nat) : Nat :=
  match t with
  | .z => 0
  | .l a b c d e f g h =>
    match i &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | .n a b c d e f g h =>
    let sh' := sh - 3
    match (i >>> sh) &&& 7 with
    | 0 => a.get sh' i | 1 => b.get sh' i | 2 => c.get sh' i | 3 => d.get sh' i
    | 4 => e.get sh' i | 5 => f.get sh' i | 6 => g.get sh' i | _ => h.get sh' i

private def c3 : Nat → Nat
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56 | 9 => 84
  | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286 | 14 => 364 | 15 => 455 | _ => 0

private def c2 : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | 8 => 28
  | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66 | 13 => 78 | 14 => 91 | 15 => 105 | _ => 0

private def tri (a b c : Nat) : Nat := c3 c + c2 b + a

open T8 in
private def triPacked : T8 := (n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)

private def triCoord (i : Nat) : Nat := (triPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 12)) &&& 0xFFF
private def triA (i : Nat) : Nat := (triCoord i >>> 8) &&& 15
private def triB (i : Nat) : Nat := (triCoord i >>> 4) &&& 15
private def triC (i : Nat) : Nat := triCoord i &&& 15

private def val (g : Table) (i : Nat) : Bool :=
  g (Fin.ofNat 16 (triA i)) (Fin.ofNat 16 (triB i)) (Fin.ofNat 16 (triC i))

private theorem tri_roundtrip :
    ∀ a b c : Fin 16, a < b → b < c →
      triA (tri a.val b.val c.val) = a.val ∧
      triB (tri a.val b.val c.val) = b.val ∧
      triC (tri a.val b.val c.val) = c.val := by
  decide +kernel

private theorem triCoord_valid :
    ∀ i : Fin 560, triA i.val < triB i.val ∧ triB i.val < triC i.val ∧ triC i.val < 16 ∧
      tri (triA i.val) (triB i.val) (triC i.val) = i.val := by
  decide +kernel

@[simp] private theorem val_tri (g : Table) (a b c : P) (ab : a < b) (bc : b < c) :
    val g (tri a.val b.val c.val) = g a b c := by
  have h := tri_roundtrip a b c ab bc
  unfold val
  rw [h.1, h.2.1, h.2.2]
  simp

private def pt (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_pt (i j : Nat) : (pt i).testBit j = decide (i = j) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem and_15_lt (x : Nat) : x &&& 15 < 16 := by
  have h : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  omega

private theorem bne_zero_iff {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

private def Holds (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i = true) ∨ (c.2.testBit i = true ∧ v i = false)

private def Extends (v : Nat → Bool) (s : Clause) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧ (∀ i, s.2.testBit i = true → v i = false)

private def OptOk (v : Nat → Bool) : Option Clause → Prop
  | none => False
  | some s => Extends v s

private def AppOk (v : Nat → Bool) : Option (Option Clause) → Prop
  | none => True
  | some none => False
  | some (some s) => Extends v s

private def bindOpt (o : Option Clause) (f : Clause → Option Clause) : Option Clause :=
  match o with | none => none | some s => f s

private theorem bindOpt_sound {v : Nat → Bool} {o : Option Clause} {f : Clause → Option Clause}
    (ho : OptOk v o) (hf : ∀ s, Extends v s → OptOk v (f s)) : OptOk v (bindOpt o f) := by
  cases o with | none => exact ho | some s => exact hf s ho

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)
private def rem (c s : Clause) : Clause := (clearBits c.1 s.2, clearBits c.2 s.1)

private theorem rem_sound {v : Nat → Bool} {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : Holds v (rem c s) := by
  rcases hc with ⟨i, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩
  · have hnot : s.2.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.2 i h
    exact ⟨i, Or.inl ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩
  · have hnot : s.1.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.1 i h
    exact ⟨i, Or.inr ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩

private theorem not_holds_empty (v : Nat → Bool) : ¬ Holds v (0, 0) := by simp [Holds]

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : a &&& b ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra! hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit i
  · exact Or.inl rfl
  · exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))

private theorem extends_disjoint {v : Nat → Bool} {s : Clause}
    (hs : Extends v s) (h : s.1 &&& s.2 ≠ 0) : False := by
  obtain ⟨i, h1, h2⟩ := exists_bit_of_and_ne_zero h
  have e1 := hs.1 i h1; have e2 := hs.2 i h2; rw [e1] at e2; exact Bool.noConfusion e2

private def bitIndex10 (x : Nat) : Nat :=
  let (x, r) := if x >>> 512 != 0 then (x >>> 512, 512) else (x, 0)
  let (x, r) := if x >>> 256 != 0 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if x >>> 128 != 0 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if x >>> 64 != 0 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if x >>> 32 != 0 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if x >>> 16 != 0 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if x >>> 8 != 0 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x >>> 4 != 0 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x >>> 2 != 0 then (x >>> 2, r + 2) else (x, r)
  if x >>> 1 != 0 then r + 1 else r

private theorem pos_unit {v : Nat → Bool} {i : Nat} (h : Holds v (pt i, 0)) : v i = true := by simpa [Holds] using h
private theorem neg_unit {v : Nat → Bool} {i : Nat} (h : Holds v (0, pt i)) : v i = false := by simpa [Holds] using h

private theorem extends_or_pos {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = true) : Extends v (s.1 ||| pt i, s.2) := by
  refine ⟨fun j hj => ?_, hs.2⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.1 j) (fun e => e ▸ hi)

private theorem extends_or_neg {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = false) : Extends v (s.1, s.2 ||| pt i) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.2 j) (fun e => e ▸ hi)

private theorem extends_or_neg_mask {v : Nat → Bool} {s : Clause} {m : Nat}
    (hs : Extends v s) (hm : ∀ j, m.testBit j = true → v j = false) :
    Extends v (s.1, s.2 ||| m) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  exact hj.elim (hs.2 j) (hm j)

private def maskL (a b : Nat) : Nat := ((1 <<< a) - 1) <<< (c3 b + c2 a)

private def maskRGo (b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc => maskRGo b c k (d + 1) (acc ||| pt (tri b c d))

private def maskR (b c : Nat) : Nat := maskRGo b c (15 - c) (c + 1) 0

private def maskL2Val : Nat → Nat
  | 2 => 0x1
  | 3 => 0xe
  | 4 => 0x3f0
  | 5 => 0xffc00
  | 6 => 0x7fff00000
  | 7 => 0xfffff800000000
  | 8 => 0xfffffff00000000000000
  | 9 => 0xfffffffff000000000000000000000
  | 10 => 0x1fffffffffff000000000000000000000000000000
  | 11 => 0xfffffffffffffe00000000000000000000000000000000000000000
  | 12 => 0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
  | 13 => 0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def maskR2Val : Nat → Nat
  | 0 => 0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
  | 1 => 0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
  | 2 => 0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
  | 3 => 0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
  | 4 => 0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
  | 5 => 0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
  | 6 => 0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
  | 7 => 0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
  | 8 => 0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
  | 9 => 0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
  | 10 => 0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private theorem testBit_maskL_imp {a b j : Nat} (ha : a < b) (hb : b < 16)
    (hj : (maskL a b).testBit j = true) :
    ∃ x : P, x.val < a ∧ j = tri x.val a b := by
  unfold maskL at hj
  rw [Nat.testBit_shiftLeft] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hlt : j - (c3 b + c2 a) < a := by
    have h2 := hj.2
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h2
    exact h2
  exact ⟨⟨j - (c3 b + c2 a), by omega⟩, hlt, by dsimp only; unfold tri; omega⟩

private theorem testBit_maskRGo_imp {b c j : Nat} :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) →
      (acc.testBit j = true → ∃ e : P, c < e.val ∧ j = tri b c e.val) →
      (maskRGo b c k d acc).testBit j = true →
      ∃ e : P, c < e.val ∧ j = tri b c e.val := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc hj; exact hacc hj
  | succ k ih =>
    intro d acc hd hle hacc hj
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega) _ hj
    intro h
    rw [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact hacc h
    · have := hle (by omega); exact ⟨⟨d, by omega⟩, hd, rfl⟩

private theorem testBit_maskR_imp {b c j : Nat} (hc : c < 16)
    (hj : (maskR b c).testBit j = true) :
    ∃ d : P, c < d.val ∧ j = tri b c d.val :=
  testBit_maskRGo_imp (15 - c) (c + 1) 0 (by omega) (by intro _; omega) (by simp) hj

private theorem mono5_forbid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h2 : val g (tri b c d) = true) :
    val g (tri c d e) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pb pc pd hbc hcd] at h2
  rw [val_tri g pc pd pe hcd hde]
  cases h3 : g pc pd pe; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_left {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h2 : val g (tri b c d) = true) (h3 : val g (tri c d e) = true) :
    val g (tri a b c) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pb pc pd hbc hcd] at h2; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pa pb pc hab hbc]
  cases h1 : g pa pb pc; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_mid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h3 : val g (tri c d e) = true) :
    val g (tri b c d) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pb pc pd hbc hcd]
  cases h2 : g pb pc pd; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private def m3Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos.testBit (tri b c d) then acc ||| maskR c d else acc
    m3Loop pos b c k (d + 1) acc'

private def m4Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos.testBit (tri x a b) then acc ||| maskL x a else acc
    m4Loop pos a b k (x + 1) acc'

private def m5Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos &&& maskR c d != 0 then acc ||| pt (tri b c d) else acc
    m5Loop pos b c k (d + 1) acc'

private def m6Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos &&& maskL x a != 0 then acc ||| pt (tri x a b) else acc
    m6Loop pos a b k (x + 1) acc'

private def mono5Mask (pos a b c : Nat) : Nat :=
  let mL := maskL a b
  let mR := maskR b c
  let lab := pos &&& mL
  let rbc := pos &&& mR
  let acc := if lab != 0 then mR else 0
  let acc := if rbc != 0 then acc ||| mL else acc
  let acc := if rbc != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc
  let acc := if lab != 0 then m4Loop pos a b a 0 acc else acc
  let acc := if pos &&& maskR2Val c != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc
  if pos &&& maskL2Val a != 0 then m6Loop pos a b (a - 1) 1 acc else acc

private theorem m3Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m3Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd16 : d < 16 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp hd16 hj
        exact mono5_forbid hm hab hbc hd hde e.isLt hv (hp _ hbit)
    · exact hacc j hj

private theorem m4Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m4Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hj
        exact mono5_forbid_left hm hyx hxa hab hbc hc (hp _ hbit) hv
    · exact hacc j hj

private theorem m5Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 15) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m5Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd15 : d < 15 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp (by omega) hmk
        exact mono5_forbid_mid hm hab hbc hd hde e.isLt hv (hp _ hpk)
    · exact hacc j hj

private theorem m6Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m6Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hmk
        exact mono5_forbid_mid hm hyx hxa hab hbc hc (hp _ hpk) hv
    · exact hacc j hj

private theorem mono5Mask_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ j, (mono5Mask pos a b c).testBit j = true → val g j = false := by
  unfold mono5Mask; dsimp only
  have h1 : ∀ j, (if (pos &&& maskL a b) != 0 then maskR b c else 0).testBit j = true → val g j = false := by
    intro j hj; split at hj
    · rename_i hne
      obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
      obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hmk
      obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hj
      exact mono5_forbid hm hxa hab hbc hcd d.isLt (hp _ hpk) hv
    · simp at hj
  have h2 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then acc ||| maskL a b else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hmk
        obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hj
        exact mono5_forbid_left hm hxa hab hbc hcd d.isLt hv (hp _ hpk)
    · exact hacc j hj
  have h3 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m3Loop_sound hm hp hab hbc hv (15 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h4 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL a b) != 0 then m4Loop pos a b a 0 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m4Loop_sound hm hp hab hbc hc hv a 0 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h5 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR2Val c) != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m5Loop_sound hm hp hab hbc hv (14 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h6 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL2Val a) != 0 then m6Loop pos a b (a - 1) 1 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m6Loop_sound hm hp hab hbc hc hv (a - 1) 1 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))

private def addLit (s : Clause) (v : Nat) (sign : Bool) : Option Clause :=
  if v < 560 then
    let b := pt v
    if sign then
      if s.2 &&& b != 0 then none
      else if s.1 &&& b != 0 then some s
      else
        let p' := s.1 ||| b
        let n' := s.2 ||| mono5Mask s.1 (triA v) (triB v) (triC v)
        if p' &&& n' != 0 then none else some (p', n')
    else
      if s.1 &&& b != 0 then none
      else some (s.1, s.2 ||| b)
  else some s

private theorem addLit_sound {g : Table} (hm : NoMono5 g) {s : Clause} {v : Nat} {sign : Bool}
    (hs : Extends (val g) s) (hv : val g v = sign) : OptOk (val g) (addLit s v sign) := by
  unfold addLit; dsimp only
  split
  · rename_i hlt
    cases sign
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.1 v h1; rw [hv] at this; exact Bool.noConfusion this
      · exact extends_or_neg hs hv
    · simp only [ite_true]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.2 v h1; rw [hv] at this; exact Bool.noConfusion this
      · split
        · exact hs
        · have hc := triCoord_valid ⟨v, hlt⟩
          have hv' : val g (tri (triA v) (triB v) (triC v)) = true := by rw [hc.2.2.2]; exact hv
          have hs1 := extends_or_pos hs hv
          have hs2 := extends_or_neg_mask hs1 (mono5Mask_sound hm hs.1 hc.1 hc.2.1 hc.2.2.1 hv')
          split
          · rename_i hne; exact extends_disjoint hs2 (bne_zero_iff hne)
          · exact hs2
  · exact hs

open T8 in
private def pktTabPacked : T8 := (l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def pktTabGet (idx : Nat) : Nat := (pktTabPacked.get 0 (idx >>> 5) >>> ((idx &&& 31) * 8)) &&& 0xFF

private def pktMaskOf (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)

private theorem pktTab_valid :
    ∀ m : Fin 16,
      (m.val = 0 ∨ m.val = 1 ∨ m.val = 3 ∨ m.val = 7 ∨ m.val = 15 ∨ m.val = 14 ∨ m.val = 12 ∨ m.val = 8) →
      ∀ p4 n4 : Fin 16,
        (m.val &&& p4.val = p4.val) → (((15 ^^^ m.val) &&& n4.val) = n4.val) →
        let r := pktTabGet (p4.val * 16 + n4.val)
        r ≠ 255 ∧ (m.val &&& (r &&& 15) = (r &&& 15)) ∧ (((15 ^^^ m.val) &&& (r >>> 4)) = (r >>> 4)) := by
  decide +kernel

private theorem pktTab_monotone :
    ∀ p4 n4 : Fin 16,
      let r := pktTabGet (p4.val * 16 + n4.val)
      r ≠ 255 → ((r &&& 15) &&& p4.val = p4.val) ∧ ((r >>> 4) &&& n4.val = n4.val) ∧ r >>> 4 < 16 := by
  decide +kernel

private theorem packet_mask_allowed {g : Table} (hp : Packet g) {a b c d : P}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    let m := pktMaskOf (g a b c) (g a b d) (g a c d) (g b c d)
    m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 15 ∨ m = 14 ∨ m = 12 ∨ m = 8 := by
  have h := hp a b c d ab bc cd
  cases e0 : g a b c <;> cases e1 : g a b d <;> cases e2 : g a c d <;> cases e3 : g b c d <;> simp_all [pktMaskOf]

private def addBitIf (s : Clause) (mask bit i : Nat) (sign : Bool) : Option Clause :=
  if mask &&& bit != 0 then addLit s i sign else some s

private theorem addBitIf_sound {g : Table} (hm : NoMono5 g) {s : Clause} {mask bit i : Nat} {sign : Bool}
    (hs : Extends (val g) s) (himp : mask &&& bit ≠ 0 → val g i = sign) :
    OptOk (val g) (addBitIf s mask bit i sign) := by
  unfold addBitIf; split
  · rename_i hne; exact addLit_sound hm hs (himp (bne_zero_iff hne))
  · exact hs

private def applyPktQuad (s : Clause) (w : Nat) : Option Clause :=
  let a := (w >>> 12) &&& 15; let b := (w >>> 8) &&& 15
  let c := (w >>> 4) &&& 15; let d := w &&& 15
  if a < b ∧ b < c ∧ c < d then
    let i0 := tri a b c; let i1 := tri a b d; let i2 := tri a c d; let i3 := tri b c d
    let p4 := pktMaskOf (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
    let n4 := pktMaskOf (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
    let r := pktTabGet (p4 * 16 + n4)
    if r == 255 then none
    else
      let np := (r &&& 15) ^^^ p4
      let nn := (r >>> 4) ^^^ n4
      bindOpt (addBitIf s np 1 i0 true) fun s =>
      bindOpt (addBitIf s np 2 i1 true) fun s =>
      bindOpt (addBitIf s np 4 i2 true) fun s =>
      bindOpt (addBitIf s np 8 i3 true) fun s =>
      bindOpt (addBitIf s nn 1 i0 false) fun s =>
      bindOpt (addBitIf s nn 2 i1 false) fun s =>
      bindOpt (addBitIf s nn 4 i2 false) fun s =>
      addBitIf s nn 8 i3 false
  else some s

private theorem pktMask_agree {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = true) (h1 : q1 = true → b1 = true)
    (h2 : q2 = true → b2 = true) (h3 : q3 = true → b3 = true) :
    (pktMaskOf b0 b1 b2 b3 &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_agree_neg {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = false) (h1 : q1 = true → b1 = false)
    (h2 : q2 = true → b2 = false) (h3 : q3 = true → b3 = false) :
    ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_lt16 (b0 b1 b2 b3 : Bool) : pktMaskOf b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem mask_bit_imp :
    ∀ m x : Fin 16, m.val &&& x.val = x.val →
      (x.val &&& 1 ≠ 0 → m.val &&& 1 ≠ 0) ∧ (x.val &&& 2 ≠ 0 → m.val &&& 2 ≠ 0) ∧
      (x.val &&& 4 ≠ 0 → m.val &&& 4 ≠ 0) ∧ (x.val &&& 8 ≠ 0 → m.val &&& 8 ≠ 0) := by
  decide +kernel

private theorem pktMask_bits (b0 b1 b2 b3 : Bool) :
    ((pktMaskOf b0 b1 b2 b3 &&& 1 ≠ 0 → b0 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 2 ≠ 0 → b1 = true) ∧
     (pktMaskOf b0 b1 b2 b3 &&& 4 ≠ 0 → b2 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 8 ≠ 0 → b3 = true)) ∧
    (((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 1 ≠ 0 → b0 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 2 ≠ 0 → b1 = false) ∧
     ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 4 ≠ 0 → b2 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 8 ≠ 0 → b3 = false)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem xor_bit_imp {a b bit : Nat} (hsub : a &&& b = b) (h : (a ^^^ b) &&& bit ≠ 0) : a &&& bit ≠ 0 := by
  intro h0
  have hb : b &&& bit = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm b bit, ← Nat.and_assoc, h0, Nat.zero_and]
  rw [Nat.and_xor_distrib_right, h0, hb] at h; exact h rfl

private theorem applyPktQuad_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    {s : Clause} (hs : Extends (val g) s) (w : Nat) : OptOk (val g) (applyPktQuad s w) := by
  unfold applyPktQuad; dsimp only
  split
  · rename_i hord
    let pa : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
    let pb : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
    let pc : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
    let pd : P := ⟨w &&& 15, and_15_lt _⟩
    have ab : pa < pb := hord.1; have bc : pb < pc := hord.2.1; have cd : pc < pd := hord.2.2
    have e0 := val_tri g pa pb pc ab bc
    have e1 := val_tri g pa pb pd ab (bc.trans cd)
    have e2 := val_tri g pa pc pd (ab.trans bc) cd
    have e3 := val_tri g pb pc pd bc cd
    let p4 := pktMaskOf (s.1.testBit (tri pa.val pb.val pc.val)) (s.1.testBit (tri pa.val pb.val pd.val))
        (s.1.testBit (tri pa.val pc.val pd.val)) (s.1.testBit (tri pb.val pc.val pd.val))
    let n4 := pktMaskOf (s.2.testBit (tri pa.val pb.val pc.val)) (s.2.testBit (tri pa.val pb.val pd.val))
        (s.2.testBit (tri pa.val pc.val pd.val)) (s.2.testBit (tri pb.val pc.val pd.val))
    let m := pktMaskOf (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
    have hmAllow := packet_mask_allowed hp ab bc cd
    have hmp : (m &&& p4) = p4 := pktMask_agree (fun h => e0 ▸ hs.1 _ h) (fun h => e1 ▸ hs.1 _ h) (fun h => e2 ▸ hs.1 _ h) (fun h => e3 ▸ hs.1 _ h)
    have hmn : ((15 ^^^ m) &&& n4) = n4 := pktMask_agree_neg (fun h => e0 ▸ hs.2 _ h) (fun h => e1 ▸ hs.2 _ h) (fun h => e2 ▸ hs.2 _ h) (fun h => e3 ▸ hs.2 _ h)
    have htv := pktTab_valid ⟨m, pktMask_lt16 _ _ _ _⟩ hmAllow ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ hmp hmn
    have htm := pktTab_monotone ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ htv.1
    have hpb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
    have hnb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
    have hmp2 := mask_bit_imp ⟨m, pktMask_lt16 _ _ _ _⟩ ⟨pktTabGet (p4 * 16 + n4) &&& 15, and_15_lt _⟩ htv.2.1
    have hmn16 : 15 ^^^ m < 16 := Nat.xor_lt_two_pow (n := 4) (by decide) (pktMask_lt16 _ _ _ _)
    have hmn2 := mask_bit_imp ⟨15 ^^^ m, hmn16⟩ ⟨pktTabGet (p4 * 16 + n4) >>> 4, htm.2.2⟩ htv.2.2
    split
    · rename_i h255; exact htv.1 (beq_iff_eq.mp h255)
    · refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hpb.1 (hmp2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hpb.2.1 (hmp2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hpb.2.2.1 (hmp2.2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e3.trans (hpb.2.2.2 (hmp2.2.2.2 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hnb.1 (hmn2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hnb.2.1 (hmn2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hnb.2.2.1 (hmn2.2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      exact addBitIf_sound hm hs fun h => e3.trans (hnb.2.2.2 (hmn2.2.2.2 (xor_bit_imp htm.2.1 h)))
  · exact hs

private def applyClause (s c : Clause) : Option (Option Clause) :=
  let r := rem c s
  if r.1 == 0 && r.2 == 0 then some none
  else if r.2 == 0 then
    let i := bitIndex10 r.1
    if r.1 == pt i then some (addLit s i true) else none
  else if r.1 == 0 then
    let i := bitIndex10 r.2
    if r.2 == pt i then some (addLit s i false) else none
  else none

private theorem applyClause_sound {g : Table} (hm : NoMono5 g) {s c : Clause}
    (hs : Extends (val g) s) (hc : Holds (val g) c) : AppOk (val g) (applyClause s c) := by
  have hr := rem_sound hc hs
  unfold applyClause; dsimp only
  generalize hrem : rem c s = r at hr ⊢
  rcases r with ⟨p', n'⟩; dsimp only
  split
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, h0.2] at hr; exact not_holds_empty _ hr
  · split
    · rename_i hn0; have hn0' : n' = 0 := beq_iff_eq.mp hn0
      split
      · rename_i hp; have hp' : p' = pt (bitIndex10 p') := beq_iff_eq.mp hp
        rw [hp', hn0'] at hr
        have ha := addLit_sound hm hs (pos_unit hr)
        cases hadd : addLit s (bitIndex10 p') true <;> rw [hadd] at ha <;> exact ha
      · trivial
    · split
      · rename_i hp0; have hp0' : p' = 0 := beq_iff_eq.mp hp0
        split
        · rename_i hn; have hn' : n' = pt (bitIndex10 n') := beq_iff_eq.mp hn
          rw [hp0', hn'] at hr
          have ha := addLit_sound hm hs (neg_unit hr)
          cases hadd : addLit s (bitIndex10 n') false <;> rw [hadd] at ha <;> exact ha
        · trivial
      · trivial


open T8 in
private def origPacked : T8 := (n
(n (l 0xabf6f3a1a234508d1e282345ae08d5e28589bcd976a270012abda3b6af16d7a9c4a5e0d056abcd8a951e22a536752961a62a534708d19e94b7a690a2af358dab9c5b5e271172534226af342345de976a2f023456752d69a68da9bc08d15e825abcd08d16b6275346 0x52d69e62ba367016af362a53484a560d8012ade004916a8fdace4a5e0d98eadbc5b5e2f012345a52d69e1afdebc63aae7408abcd9f626f24d578a5316da54b586952d69a18eabcd49d14da2ba4789356af217523456de9a62ba3459769e2d05123415e2b78012345 0x15e2f36afebcd81c84d401245f15e37be8fabde56de9a12b78399395e3605123453561b22ba57885c8d1401258d004962a5edabc9769ef24d578b0aaf3785abcde0049e294a587900aaf3412abcda3aaf350725134a560d13a4567096b7bc58abcd08d16bd3b4a69 0x81d449107451215eb7bc23457d062af352b7a398a1cd1a1752364f12da507142341c48d11745234f129a401278d63ab6716d7abc09637bc23457f41c48d812345f095e2b65da79b00497780127ad45c90d80125ad82884d4568bcd22af7be2983469769e318fdebc 0x9769e720a512416af7be07513408d177e2ba349091e2b65ea78d5b62a714d786c86949e22ba34863f367812adef63ef7381234578ae8d1d4c5b7963efb34012def9b5e6f24d578c9762af015abcd81484d001245d45d14982abdef63af6708abcde15e2b350a1267 0x2af7be4d59bc09e37be5fabde53169a42345ab97aaf342347ad4f12de02578de095e2f42345ef93562724e57ad468919e1a236741c904c0abcde4ed15a58fabde4f169a68ed9bc4a55cd24f5ade8aa15e58fde9c53569a012345d572ae268ea9cd0495e2a2a5368 0x496af801345a00497be4d57bc08de2b42abcef08d1a2907124552de9a12b5a398688d1d4c5b7893562f14b587997faaf0125ade004a37801245e116af365fdace006b7bcabcdef569e1a54cab69095eb7a1a5234048d1795fde894e561191a25679355e71172536 0x41c54d01abcde4e5e11a2ba579004af780124574ade91801345d0916f3445acde57ab62537455663aae70289bcd535626e2da57885c8d182578cd04977bd2a5846049e2b58fadbc5356a6d4d5a784ed69a412bcde4ed29e13d786c8284d1529573697a9e2d5cab78) (l 0x8ae8de012347a41c94d01258ad86e89625ea89d8688d614cab79004977e0a81274ade9262ba46800ab7bc0124de4f115a41234de00977bd3d4b784ed29a12a583497de37a4d579b09eb7be2a834763f7aae2ba3685356a702345be53569b22a537886951e24d568a 0x869492001abcd04963795cab7953629b21a2378015e3792b5a4682a049401358a4ad29e001234a4f16da55ebd89116afbd5ecd8909177be5ed89c8b55e2a4f58de5356af22ba346979e2b423457e869499c12367a41c90d96c7a9b86e89e25ea7bd08d6b7825bcde 0x8d6378058def00496bc2345bd0aaf37c012aef8f916b4145ade04916ae1b425a4b169a54ead799355af25d879a15e6f34578adf53561ac158def095eb358fadce975da292b5839006f37a2cb478531eda25fa7be091e378127acd97b5eb25fe7ad4ede9a401578a 0x97de2b423478d4a960da5fa7bd5ba36722da79c056b7bd2a58394b1ece41abdef8aa0d1a2da345529619c027ade81c4d168feabc8aa0da41234678284914025ade5b5ea6d2c783900496b94d7a6c4ed29e61a257863ebaf12a45674b12de014bcde116af782348ad 0xaf378012bcd93faf3445bcde0516af92a58494649cd95ead798a951a00127de53562f11a256882a095c02578a4ade8d20a512781d44980124ef815048d3b5a6800516b424abcd576b2263d478a116b7bd3a45684a8d59c5abcdf015e2b57dab8a08d2af65ed78a 0x97b5e302578df04a37be2d857a095eb7d29784697aeb34234abe8b2cd290a456763f7a6d2b57398a9cda12d783c08d2b7a2ba56941c49181234be048d16e4d56ac4a51cd929483615e2bbc2367ad4ad69e24e578a4ad69e4589cde45cd51a2ba36900af7be0b2134 0x418944d2b58468bb6af00134ef0116b793c4a78052af34045def0916af53a457886d08d53a4569048d2b41234ababef37801bdef8b55e2e2a83574ade9222853475b1e26e3d8abc08e37be5f7adea3ea7795d7a9b8b6966d5d7a6b53561aa4d57ac93d5e354d5a6b 0x49eb796d7b9c4ed21a64f5abe82945224e578b09627341278ae049e378025abd468d19d3c5a68004aaf80124bf8ad0d6a2b445a93aeb34489bcd4f569a4025abe0226f352958464f521b20a857908d26f51a2836464a0d12b5a498aa0de401345781d44da072136) (l 0xa3726f19fadce4ad68da2a7345575e1ac127adf8b62af12b583693d5eb64f578a57ab6f0125acd979da365d79bc08d16762a856982a055c0158ef86a095d4dac6953569a54c5a78096af78125abd055e2b52d78394ad69a56d789b8a9d1a22ba35804aaf7d2d683c 0x82949202378cd4f121a40124ad0916b7801234e052b37a1b235a57af2262da35b8b691e02478cd82951e00145ab82c48d23d478b4f16de01234df8b6d6b22cb5780af37be2db4784f2ada45abcef4ad1ce62a73480096b7c23468d00577be5ed8bc535626a5d76bc 0x962f360a1258055eb79071345469159e2b534a012f7bc045abe00916ac0125ab092b3780124ab00492fa0b245a4b569a4245abe86d0d6823469d00963782378bd0095eb52b7a564a9611e085124016b7bc028def08d19ed192734535e26d0725164ede1254cab89 0x81c8d155d7a6846960992d6a3c9395ab519472386a09e58fabcd572ada61cb25a5b22a6e4da69c45d14d97dab8c15e2f78025aef08d9eba2cb3688b2cda54d5b69048d2f61a52379355a6d4b8a694655c98015ade4ad21e41578de535ea702578bea3ae734015adf 0x96afbe2d5abc048d6ad4b5a8909e2b7e5d768c93566b15d789a63ab26e5fd78a575e26d3d4a9b86a08d01258cd5ba36f22da56b049637e1da27b531e1a61da25b9761ef14d587a051e2b4125adf9f6a2f25f78ae975da6a5e76ad9b62af14d689c579ea74027aef 0x92f37a2e45ad4f515a40134ad08de2b93b5a78048d3be4eabcd4f629b25fa8de12af7be4edabc57ab224145adf42848d21ba4784ed15a0145bcd0916afe0b145a41d148c24bdef86d11684bcdef461149c145def93f6f38014def16f37be1ba23406f37bc125abf 0x82e95e25d76ac8aa0d260821358b61e710a28574255c4c2358bd41c4d193d586b53a36713d589b57af5e4235bcd8aa0d160ba27882e849d1b27368b69ef20a51374b52a6d0947128b68d2c012adf095ef360a21458748d68245acd8b51e2c01247a46ca9a004abcd 0x9e37a0a2138532ade20b2135468d59c25bdef829049c0bcdef41d144d1a23678b291e012acde8f916ad7eab8c872d1e004bcde4f12da14c8a9b464a0da0a55788b5526a2e548d0048d1c057ade8b54d28027adf4ed692423568a8b5d1aa2d546a5be2b380127df) (l 0x575e2f25d78bc9761e721a8579572ad9d7eab8d8284d1d0a346782c4968015abd4ad20e56e8a9d5ba2e756e7b9d8288d140245de08d9f7812578d9355a698fbd9c00aaf7a4e568d86949a012abde86d48d13c4b794b5e1b119482686e95e01578bd04aafbc01abde 0x91ef355e7d9c975da714c786b15e6b368fdabe97f5f398fceab09e6f368fa9ce8aa0d64568def97626f14d7a6ba3eaf39195734049e37d5d7abc055eb361852344f529ad2b5734095e2bd4d5b788b691ee5ed7bc87689e28facde4b160e66e7bcd979ef366e79cd 0x4acd5a60ba1458688da01245ad85d08da1ba245009177e5fdabc936d6b0145acd052f7be4fbade93ef37a4fb5ab116f7bc145abf5b62af24ed5ac82948d22a53490096afd4e5d7963eae7a2db57804af7bc125bcd4ed1da62d579b93d6f78568acd97f5eb81235ad 0x4ad28da2da4bc8b6d17001248a091e2f40124df08d6b3401234f4ace9a20a412346cd5a20a213457f3a255fbc8982e84922ea45d57f36262da45c46ca8d60ba2450048d365ea8cd12af37a4feabc00917bd3d456c08d6afa4fabde93f6b3a4da5bc8f516f24daabc 0x8b952b401247808d22f40258ad97b5e2e2a734657df62a5d78ac4a9e1192d486b8294da20a5128425604a09813482944d22ba3594ade0d02347bd4ad68d20ba258424944d2b78568b6a2f15d7a9c82e84955d7a8b8b695ee5fabcd53af5e54ebd8c46c91a0278bcd 0xaafbd8fbe9c092af78045abd8b6cde0045abf016f37a0b412593ad6b62cb35a8b2d16a4eb5ac86c9168145ace93f96ac278acd11e6f361d2345531e9ad2a78498b5d2680127ae4a9e0d14d7b6c004d1793d7a6c4f5a9322d834c5b9ef355fae8d539ee753d4a6c 0x8d1eb94d7b6815e737a1a53459761e282367cd4b2ace42478ae162f3782369cd095e338015bdf86948e015bcde9396f364e5abd056afbe3d589c048d26c12348a095e2ba2a53694b5e4f0125aef63eba725febcd091e2f801245b86c8d160b41230048de801234b 0x571e9a0127def055e37e1a823646d68991b57264ad5cd93b5849049e2bd5ead69091e37e1d825a53569ec018def049e3356e7a9d469e09a1a7268005eb780178de4b564f21a8259575e1a4123478465608e1a823986a091d195836576adf12c5739006afbe4d569c) (l 0x56afe1db25a4b1e8e423abcd096af7e2d58bc8ae0da64f5abd4b2ada61d527b428549d4c587a8754da13d489a009f7be5d79ac97b5e70189bcd63eb2fa5fd7ac8b54d9d8fce9b4b1e0ed6d9abc4ade4d94d5b9c97dda296e7d9c97e9f7812468a8b68e712c5b39 0x4d6bbc0245ad93e96ba4fe5ad8f91e341234ae0516bbd2a453800517781234af4b16da507451686908d62daabc04916bd074536049177e1db45a052b7bc1234bf872d16a3d478c93f56ad8fabce8b55a2845abdf4f5ea6e3d45ab0516af64d568c46d209802345d 0x8748dee2da34708e2f34012acd5356de423adef08d16680127af5be2f7a5fa78b8b691a107231608d2b352d4a6b4ad29a21d245a86891e001478a46894e207412346ca914045adf8f52af22d4abc00916be2ed45c82e84d13b45788b95e362d435a00492bc0124ae 0x4b1e91a7fdace5b9f6f25f768d4adea252d5a4b4b5612e2a75684a9e15a0a812497e2b7801258f00495ea0a21584ad60d00578af004d17e072145009e2be2ba356535eaf10927134f56a6e0a8135535e2f13b58464f569ad0735148288d614d7a9b5362e713c7b49 0x4ad64d12a583701627340578ae091a2b60981258b68d312c5b784b1ed192d6a384b5e8e22d53458ba91f53d476c5362a714e8a9d4ad69214d8a68535e1a82349cd82884dc2358ad15eb3be2d548a539ea700578bd015e37d6eadbc5beb7392c5a468b5cd222d748a 0x52fbe4ed5ab8b2d5e4125ace86c89e21a42784b16da12c7a49826049c0278df004a2b54e7c9b5315e6c01247d0049f354c5a7b11a6f34234bcd9faaf340127ef8b5cd162a8356575e9b25e79cd979da280278ae08d1f794d6a9b8baa2762ba589009637c2378de 0x464e1193957464f529a62e54ab016afbc24abef8a9519e2ed5bc97f6f3a5feabd11e2f7a0b51248b552b22db34a97eeb782345bf004d16d2d3b788fd2f792cab464b161240124bd00499ea2d43ab8b516b22db35a08d6af62cb378004afbe0cb45a4b531e20cb124 0x469609e1a82374f5ea713d9a6c97a1e754d586997ea3352d7869872c9e0015abe57f7aae4e568a97a9e3057bcde08d9ef61a53675b62e7012369b08da6f415abde4651c9a1a53780491e2c1235de056277a1ba57986e89e65ea79d53561f01578ae04962ba5ea79b) (l 0x8b68d9d3d4a9c575ea310a182787609e92b6a39579f6301258bd4f521ae1da57b055eb7c1578cd055e2be1d827b049e2f41478af42860954d587b57ab5f12d5839579ea365e78cd861c9594d689a41848d01289de86e89640178ef579e2741267de4b5e9b1195826 0x53976f24f5bce048eaf415bdef87549e95c7a8b8b5cda16e8a9c08da2b56e7a9c5b5e6721a8246535e26a198234465e0980178cf4b1a4ed2c593b04966b401578d4b1e4ee1982365b9f26e5ed69c8b54ef0239bcd8b60e7089adef4ad65191b5a29575e9a41258af 0x875096d1b4a6882848d21da45b00516be1db4788f516b0014bde4f56de13d4a784f531e21cb23497f63380589ce09627380145df4f5e9ae4ed5bc8750aac014bcd4f529ed5dac798b6cd154c8a698b151a55ecdad8754a2d2c8b39056af7e1d52ab0056b390a2367 0x916b7c4abcef8b51e28235adf8fd16b60a413593fab791b25688b516f20a412582884913b5a794a114dd18453797fa2f0045aef0916bbc0245ae86e8de00145ae0491778589bde04916b81478bd04de2b41478cd052b3be3d48bc4ace1a61d425a461148e1da234 0x8d16a2a53588a8cd154d58794b5ed192d7b499feaf796f7ade4b56d192d5b49976e2711b38465be373a2da46c97e9e354eac89468d1a18fbc9e53ab1e54eac8b46891a12d7a9b4a915e21d245b87491710714360051734145cde4ad29a40134af8748d6c0135ad 0x5ba2af25f7ace97ddab62d758a8a9cd592b7a584ade9666f7bde01eb7be0a71258b552f25fdade46ca0d91b583646ca8d91b57364b5226e0a8134004d19d3b8a4697def793b574982949e20a257808de2bc0258af46cd51e0a21478b68d214e7d9c4ad6125073416 0x97ea2700258ae08deb7a4da9bc092b7bd1a28374f5e1312c58464655cda2d589c67ab6f28ea9bc53ab6322ea58d8ba92351947364b16d252c5b4893967342469bd009e2b52d487a01e37be0871254ade8d92d789b821449e0981248b54d214e8b9c015eb7d2b7a38 0x52d5da67f8ade0049e3d2d7a4b82a09e54d689b08d5ab62e74ad57dfa356e7acd4b1ed255f7ead8b9d2365e76cd8b5eaf25e79ad08da7393d684c08d33794d6a9c935eaf0237aef08e27780289de004d7794d8a6953a2a702389cd004d1e82348aea3eaf360a8259) (l 0x8294d9d3dac698ae8d6a2b535a4712ca92dac69052b37c124bef4b169e52cab790916b3a3e478b86d09e13c4a684f531a24eb78d048d3393d45784f515a22d749c8b1d1a22ca367425615d4c8a6b8bb56314c586b08d1f362ed48c4f121ad4d58784b169254c7a9b 0x8748ead0a13678bb52b22d54ab53d76f22d53ab016af7d5fdebc016af7805bdef8b6d2b12c3b788f92f363f45ab4b6ad195dab7893b5e313cab688b51e313c4568116b3bc045acd8b91e2e2e45ac00496fa2e478c93ad6ac012abf00aaf7e2ca5788bad1761b234a 0x536b1e62eb4ad08de2f82378ce091e33a2e568a9395e325fdabe004d6ae0cb25a872d5e2bfecde97ef3794d5c798b2cd162ed5ab 0 0 0 0 0) z)
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x3479478b124758af57ab246934672367012545670124457acdef0123127a12ab69ab68bd5abd8bde289a278a589b578b578d34572369456925ab35788ade9bcd478a346c478969cd589a67ab124558ad23467abc345858de2347257845898abc1234678b78adabde5789bcde8bcd257a346969bc567a2345678aabcd457878ab 0x24574abd234968ad467a247a78ae5abe3489247949ab234b4acd36ab8abd58ab2579689d47ab9cef5acd4bcd5ade346b25ad8cde79ab3789013424785abc49bc39ab1267bcef245a45de23568acd78ac68ab5bcd345a027a125758ae57ad89bd45ab89bc4679145a39bc125a0245057a3689234a689c8bce45ad458a567d157a 0x9abd679b125d46890278267a1237089a46ab4abc4ade468a579a7bcd017a458d58ef8bcf39bd367915ab1578258aabef378a345b04ab124b01451346235a235745bd235b456b8ace89cd2378679c567e79ad678c9bcf237aadef4579459c1357057858df258d34ab2467589d78debdef236c489babce689b69bd24ab01361345 0x1bcd2bcd25cd036989cf578c89ce239c349c27ab9abc024668bc379a6bcf7bde4abe48ab69ad89ad5bdf5abf68ac05ab4bef467d47ad459b459d456c67ad479b78bd2368289b2348025a45bc2bde2ade48cd245b58bc045a014b02577acd67ac9bce0349278d246b678d9cde27ad26ab23892789256725691278458b01ab347a 0x23ab789b124d25bd356858ce45ce2468247c7ade8adf49bd348a38ad57af567f568b58bd345d35ad367a48bc358a1347358b6bcd5adf123634de45cd234d023745af014a146a02474bde69ac123b 0 0 0) z z z z z z z)

private def origWord (i : Nat) : Nat := (origPacked.get 6 (i >>> 5) >>> ((i &&& 31) * 26)) &&& 0x3FFFFFF
private def pktWord (i : Nat) : Nat := (pktPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 16)) &&& 0xFFFF

private def tautClause : Clause := (1, 1)
private theorem holds_taut (v : Nat → Bool) : Holds v tautClause := by
  cases h : v 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

private def decodeOrig (w : Nat) : Clause :=
  let tag := w >>> 24
  let a := (w >>> 20) &&& 15; let b := (w >>> 16) &&& 15; let c := (w >>> 12) &&& 15
  let d := (w >>> 8) &&& 15; let e := (w >>> 4) &&& 15; let f := w &&& 15
  if tag == 0 then
    if a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then
      (pt (tri a b c) ||| pt (tri b c d) ||| pt (tri c d e) ||| pt (tri d e f), 0)
    else tautClause
  else if tag == 1 then
    if a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b then
      (pt (tri a e f) ||| pt (tri e f b), pt (tri a c d) ||| pt (tri c d b))
    else tautClause
  else if tag == 2 then
    if a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b then
      (pt (tri a d e) ||| pt (tri d e f) ||| pt (tri e f b), pt (tri a c b))
    else tautClause
  else tautClause

private theorem decodeOrig_sound {g : Table} (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (w : Nat) : Holds (val g) (decodeOrig w) := by
  unfold decodeOrig; dsimp only
  let pa : P := ⟨(w >>> 20) &&& 15, and_15_lt _⟩
  let pb : P := ⟨(w >>> 16) &&& 15, and_15_lt _⟩
  let pc : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
  let pd : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
  let pe : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
  let pf : P := ⟨w &&& 15, and_15_lt _⟩
  split
  · split
    · rename_i hord; by_contra h
      have f1 : val g (tri pa.val pb.val pc.val) = false := by
        cases hv : val g (tri pa.val pb.val pc.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pb, pc], hv⟩⟩).elim
      have f2 : val g (tri pb.val pc.val pd.val) = false := by
        cases hv : val g (tri pb.val pc.val pd.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pb, pc, pd], hv⟩⟩).elim
      have f3 : val g (tri pc.val pd.val pe.val) = false := by
        cases hv : val g (tri pc.val pd.val pe.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pc, pd, pe], hv⟩⟩).elim
      have f4 : val g (tri pd.val pe.val pf.val) = false := by
        cases hv : val g (tri pd.val pe.val pf.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
      rw [val_tri g pa pb pc hord.1 hord.2.1] at f1
      rw [val_tri g pb pc pd hord.2.1 hord.2.2.1] at f2
      rw [val_tri g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
      rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
      exact hm6 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1, f2, f3, f4⟩
    · exact holds_taut _
  · split
    · split
      · rename_i hord; by_contra h
        have f1 : val g (tri pa.val pe.val pf.val) = false := by
          cases hv : val g (tri pa.val pe.val pf.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pe, pf], hv⟩⟩).elim
        have f2 : val g (tri pe.val pf.val pb.val) = false := by
          cases hv : val g (tri pe.val pf.val pb.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
        have t1 : val g (tri pa.val pc.val pd.val) = true := by
          cases hv : val g (tri pa.val pc.val pd.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pa, pc, pd], hv⟩⟩).elim
          · rfl
        have t2 : val g (tri pc.val pd.val pb.val) = true := by
          cases hv : val g (tri pc.val pd.val pb.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pc, pd, pb], hv⟩⟩).elim
          · rfl
        rw [val_tri g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
        rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
        rw [val_tri g pa pc pd hord.1 hord.2.1] at t1
        rw [val_tri g pc pd pb hord.2.1 hord.2.2.1] at t2
        exact hj44 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, t2, f1, f2⟩
      · exact holds_taut _
    · split
      · split
        · rename_i hord; by_contra h
          have f1 : val g (tri pa.val pd.val pe.val) = false := by
            cases hv : val g (tri pa.val pd.val pe.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pd, pe], hv⟩⟩).elim
          have f2 : val g (tri pd.val pe.val pf.val) = false := by
            cases hv : val g (tri pd.val pe.val pf.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
          have f3 : val g (tri pe.val pf.val pb.val) = false := by
            cases hv : val g (tri pe.val pf.val pb.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
          have t1 : val g (tri pa.val pc.val pb.val) = true := by
            cases hv : val g (tri pa.val pc.val pb.val)
            · exact (h ⟨_, Or.inr ⟨by simp [pa, pc, pb], hv⟩⟩).elim
            · rfl
          rw [val_tri g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
          rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
          rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
          rw [val_tri g pa pc pb hord.1 hord.2.1] at t1
          exact hj53 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, f1, f2, f3⟩
        · exact holds_taut _
      · exact holds_taut _

private def unpackClauseGo : Nat → Nat → Clause → Clause
  | 0, _, acc => acc
  | fuel + 1, code, acc =>
    if code == 0 then acc
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let s := (c &&& 1) == 1
      let acc' := if s then (acc.1 ||| pt v, acc.2) else (acc.1, acc.2 ||| pt v)
      unpackClauseGo fuel (code >>> 11) acc'

private def unpackClause (code : Nat) : Clause := unpackClauseGo 32 code (0, 0)

private theorem unpackClauseGo_mono {v : Nat → Bool} :
    ∀ f cd a, Holds v a → Holds v (unpackClauseGo f cd a) := by
  intro f; induction f with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro cd a ha; unfold unpackClauseGo; dsimp only; split
    · exact ha
    · apply ih; split
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩
        · exact ⟨j, Or.inr ⟨hj, hvv⟩⟩
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩

private def assumeNegGo : Nat → Nat → Clause → Option Clause
  | 0, _, s => some s
  | fuel + 1, code, s =>
    if code == 0 then some s
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      bindOpt (addLit s v (!sgn)) fun s' => assumeNegGo fuel (code >>> 11) s'

private theorem assumeNegGo_sound {g : Table} (hm : NoMono5 g) :
    ∀ fuel code acc s,
      Extends (val g) s → ¬ Holds (val g) (unpackClauseGo fuel code acc) →
      OptOk (val g) (assumeNegGo fuel code s) := by
  intro fuel; induction fuel with
  | zero => intro _ _ s hs _; exact hs
  | succ n ih =>
    intro code acc s hs hnh
    unfold assumeNegGo; dsimp only
    unfold unpackClauseGo at hnh; dsimp only at hnh
    split
    · exact hs
    · rename_i hne
      rw [if_neg hne] at hnh
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      have hneg : val g v = !sgn := by
        cases hv : val g v <;> cases hsgn : sgn
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_neg (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inr ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
        · rfl
        · rfl
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_pos (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inl ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
      exact bindOpt_sound (addLit_sound hm hs hneg) fun s' hs' => ih (code >>> 11) _ s' hs' hnh


private def initPktList : List Nat := [0x6789]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs


private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) true) fun s =>
  bindOpt (addLit s (tri 5 6 7) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) false) fun s =>
  bindOpt (addLit s (tri 2 3 4) false) fun s =>
  bindOpt (addLit s (tri 11 12 13) false) fun s =>
  bindOpt (addLit s (tri 4 5 8) true) fun s =>
  bindOpt (addLit s (tri 7 10 11) true) fun s =>
  buildInit s initPktList

private def initState : Clause := rawInit.getD (0, 0)

private theorem buildInit_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) :
    ∀ qs s, Extends (val g) s → OptOk (val g) (buildInit s qs) := by
  intro qs; induction qs with
  | nil => intro s hs; exact hs
  | cons q qs ih =>
    intro s hs; unfold buildInit
    exact bindOpt_sound (applyPktQuad_sound hp hm hs q) fun s' hs' => ih s' hs'


private theorem initState_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) (ha : Anchors g) :
    Extends (val g) initState := by
  have hraw : OptOk (val g) rawInit := by
    unfold rawInit
    refine bindOpt_sound (addLit_sound hm ⟨by simp, by simp⟩ ((val_tri g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 7 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 2 3 4 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 11 12 13 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0xcf4740f4311aa 0x1390423a0760f41ec3441c83d 0x2f671649d53809 0xc607c1483c70e28542865 0x460036aa0679391be4d4011a00520d41e45a 0x22d9b61be8380d8cf06b181a22d4 0x3440c229d1eb8f 0xa70124e57b345) (l 0x58029c14a3c36d1162e1b0 0x14c60272008538cf 0x8c06856a8350667c1c693938a8f5648a7052008848d0 0x1180cd1900b6a9d519c534226426811592afc1a93914e0a417b8b 0x71e06d1e8b527229d6a239 0x2805aad471e29cff444 0x23d27229dc7861 0xa700518014939) (l 0x1d833c538298c00086e035 0x1a070eb546683447a3b09a12c25449d67c600040a54205a 0x290046c2300a7 0x52008d8460 0x3600a630b8f 0x1049b005200907a3c 0x10b4746055401b142134c938a 0x23088b47a044db8602166093ca36) (l 0x181576168872a2 0x14aa3d47429ccd9a30782d5079b00520082601b 0x1c523a473101b7aa8 0x11845383d47a8e8d9127004485b9b8a 0xa551d19d41e68cd802900449d048b5 0x12714e8f40d861 0x2a230418118374 0x3758c229d41235) (l 0x3ac0124e453bfb 0x8c2b048700914efe8d838d 0x672d305e0a51d00927249dc5239 0x8c2b051d0110c049c671b0052024179b6 0x75802453834503185c3ab9 0x294dba3d7588e9b9b86 0x4615ae4651e8ce36e8e89382931c02417aa7 0x440336b4c0d8b57148e8c72a8) (l 0x461272b4cff23d474498d08290048255eb8a 0x230b8d3501349c8a1 0x46c014ad4 0x8268f6 0x14b8b0048e8d8139 0x4612583b1c3b8c16a8e8d6009 0x8ed6ac61716008a28a7 0x40a4d838b) (l 0x8c2b545380206a8ec14939 0xa75ab184148354760089a20f 0x8c2b4d558cf44a838a48dc28c4b0010a74760d41e01b 0xdc25449c1a23b0040a466972 0xa74b4aa404939 0x3600a40123b 0x20526c053809 0x2387146c04cc4126e06c1a90e) (l 0x340539b00520081e139 0x8c2e296ba3a00429cd903d 0x290046c053b74 0x539b00040a51e90f 0x526c0010a7 0x3600a40120e 0x4d84d4e44e41eaa9 0xa4011b0))
(n (l 0x2f71c4d02f281440e3014a0f70e008d5461 0xa78c2e289cb87 0x46126e179c5002702428cd835 0x29004dd5c523d 0x1608340040a4948ce 0x38a0040a5ba834 0xb5d1203521400890b72 0xe315eaa64b49585a8021a2590850352108391d139) (l 0x8c2e31c0abb41266ca492116a4212d00214e4e48504d 0xd8c6114e00814835 0x2309b10680081490b 0x8c296951b8c582eb05280919e4e51d38b 0x24e6c40485b 0x1fe3620a4688028c229c67b8c 0x8c20081a1b141e0a42d38d 0x46100429cd8829) (l 0x15bad759a428679b1012118140648c200960a0f 0x9a938 0x539b18c202401128 0x118141378c243c1a0093620083238c 0x1243c314610c86c5c7853 0x14a6355ea5a 0x5184539b1 0x411813824) (l 0x46114ee3001035 0x5382821ee304ba5a 0x8c2e34d70640500242b1a134c43c1a104 0xa308a7 0x10a6 0x71e0a07b82721e008c9a3d 0x9c01105 0x418dc13321c3a82b0021040a0ef0cf) (l 0x47a0a0011b1 0x43c76a3d8c00956a20e 0x23d08863c9c9b01da43c010cf 0x87b8f050094d300b 0x8f414002 0x23d31e41051b8f 0x1410f8c08f4120ce 0x11801390f5a88f476a0e) (l 0x10f0500911ec60 0x1b837a04e0a067c5e 0x2308323260201390f0508f55e0ce 0x8c2e2d5e23d41e03c1900b3600a030004 0x230b8b0c84340799121e1104aa3d0060155b9af 0x5043d1e824 0x14e63d5eaa2 0x517024a11ea3a0b00b892ad520c29432460272020018ce) (l 0x1185b985847a8e8d885104e87c998a50c80395e805 0x11e828 0x47a33d1d00e27243852a5b 0x11e9b21a28e9c3138 0x1c638b32264c03003024634519aa 0x230bf47180ed5d85b5384d401a3a31c04c198a7 0x29544a995e993 0x1c62a633e6487a18e2724c4090f605262805065) (l 0x1254c8e9c61351ec63831004 0x1aa26a0a42d80e8c2698019217e8e39c6813 0x38e7102895b08c34c5a1532bc0240a5698a6 0x461474e2d1e90f 0x2d571ae2c091b031814e309a635429c02993 0x1185c585b54c4395f99d 0x7188f4028850c229c87193 0x4d4310d01d83d02b81e))
(n (l 0x7183415103d042638028f40b629cb8939 0x2c114f18430b8d 0x38b8c28f51d012 0x47a6c00c9ab 0x230a3a47a015c5b8c 0x4617168e91e805 0x8c2a89c72c12728e81481314e4390f38d 0x11c5aa24746c09c90e01000dc605a) (l 0x38b0c81303097135400d5d833 0x2a214f1851ea3a272e2cd5173 0x12700604c9503d 0x4617168f51d0a7 0x8c242dc623d474e2cc71a1 0x28070e0a40fa3a14ce30d00e6 0x2a27186c0ae90a 0x4748f630b8b) (l 0x11d23d8c200c9010b 0x8e801a3d70c48230926 0x4523d36449c5e23a70c00c8c934 0x3424801d00e 0x5393904e00c07aa9 0x1c51360764e48c81b00629d1ab75 0x34748f630920 0x23a47b18401b87) (l 0x11852b9355522f5b8819 0x3b0108631420149caa9 0x11851d23d17a00c1eaa8 0x230a3d47400c5e83b 0xa426139142aa41e0a6 0x1c60d117a8f48719d 0x11ec610068e85eaa9 0x347b1851d0bd) (l 0x290c20149c813 0x8e801a3d8c2dd554005 0x71406d549396ea4641e1b000629c8503b 0x370e1c5200355629c7100f 0x18a77148f430b87 0x1a30524e40738b36029551819 0x8f4079154751809c8a5006e18909b1 0x2300a4474e1868992) (l 0x520031328e9c58a747ae180d9b0 0x1180c623d01c4e4d80a7006429072d4 0x8c0e2d1d23d01c291c380400629cd810a 0x1181fa35867cb50451aa2d05f94200e2c8290c08d1 0x321494764b9c5861 0xa747ae2c2ea3b 0xe3c139b00062949c80f 0x8c0e2c0980314a68d1ead4) (l 0x68c5280e47ab5453b8f 0x38b5aa370678a527200c26033 0x1c58d15aab3d1d13901c6c05283c00800dc390e 0x118084b8b70ecf96a8a5354b05510f75a2b3c689a30524e40700300829e158cf 0x2682942c88a 0x1c3b751168f4952cf01c00cb981b 0xa76ea8f402003 0x814808) (l 0x47a29dba802 0x2cf24849c0292a0520f1c5861 0xe2d6780570e3b02983c24816c3001a 0x38f34c4d40c88b 0x139354e3c298a3 0x38f27229cd305d 0x716e3c9c8a70068f4450a5 0x70eb551e9a32660156783c14e16968812))
(n (l 0x47a29dbab87 0x8f5ba8a7 0x11801eaa800a4984db8b0c608442b86 0x38b8c08f5ba805 0x11eb75 0x290986841e065 0x19eb491d0122728f4929b1 0x7143449b9a10108f4190ce) (l 0x23083c26e4e4019334741911e8d1 0x29c07257448aa401c5f0784e468013 0xdd0dc23b0524e4260a6 0x14aa90264e42e005 0xbc6e8d6553a810260391225724e1811d9350071846885b 0x380223b4480a5ba0038c24e4098a5 0x538a4052dbd1a973 0x2956b85925117d12a85) (l 0x6e88dc30280 0x6e88dc6e01347600c45860 0x2302d755229d42861 0x9cb731784391d8a78c04a22d380 0x1ba2d71144651d9b850a0a45384d07800d40938 0x8911da351400381e25a 0x23d 0xa2f38f) (l 0x12c1 0x2 0x879b1011175c7ad6 0x16b8a5018805c7831 0x45d70283c1402735ea4d0e0cf 0x1b121ee3c0445f 0xa14060ce14a03829ab0 0x312c136043d0738c) (l 0x71cb54311b01a243dc68a4 0x3875a6b507b9ab 0x87808 0x87ac1 0x5ec87c61 0x2f6025c7a01 0x10f 0x1079aa) (l 0x1c72c0 0xb05c680f 0x1c6b8e 0x1800985b 0xb055e8a4 0xb05c6460 0x25a71c2962120e 0x1c700f) (l 0x1cb0630a0f 0x1c710b 0x22ea1171f1842c00e 0x461 0xf 0x1c7a0e 0x1c78a4 0) z)
z
z
z
z)
open T8 in private def multiLits : T8 := n ml0 z z z z z z z

private structure BR where
  wi : Nat
  cur : Nat
  rem : Nat

private def BR.at (t : T8) (wi bit : Nat) : BR := ⟨wi, t.get 9 wi >>> bit, 1024 - bit⟩

private def BR.read (t : T8) (br : BR) (w : Nat) : Nat × BR :=
  if w ≤ br.rem then
    (br.cur &&& ((1 <<< w) - 1), ⟨br.wi, br.cur >>> w, br.rem - w⟩)
  else
    let got := br.rem; let need := w - got; let wi' := br.wi + 1
    let nw := t.get 9 wi'
    (br.cur ||| ((nw &&& ((1 <<< need) - 1)) <<< got), ⟨wi', nw >>> need, 1024 - need⟩)

private def readOrigIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 9
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 10; (512 + x, br)
    else let (x, br) := br.read t 13; (1536 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (d0, br) := br.read t 1
  if d0 == 0 then br.read t 6
  else
    let (d1, br) := br.read t 1
    if d1 == 0 then let (x, br) := br.read t 10; (64 + x, br)
    else let (x, br) := br.read t 11; (1088 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (p0, br) := br.read t 1
  if p0 == 0 then br.read t 6
  else
    let (p1, br) := br.read t 1
    if p1 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 10; (192 + x, br)

private def runProof (t : T8) (ci : Nat) : Nat → Clause → BR → Option BR
  | 0, _, _ => none
  | fuel + 1, s, br =>
    let (b0, br) := br.read t 1
    if b0 == 0 then
      let (r, br) := readOrigIdx t br
      match applyClause s (decodeOrig (origWord r)) with
      | none => none
      | some none => some br
      | some (some s') => runProof t ci fuel s' br
    else
      let (b1, br) := br.read t 1
      if b1 == 0 then
        let (delta, br) := readDelta t br
        if delta < ci then
          match applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => none
          | some none => some br
          | some (some s') => runProof t ci fuel s' br
        else none
      else
        let (b2, br) := br.read t 1
        if b2 == 0 then
          let (r, br) := readPktIdx t br
          match applyPktQuad s (pktWord r) with
          | none => some br
          | some s' => runProof t ci fuel s' br
        else
          let (code, br) := br.read t 11
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          let subRes := match addLit s v (!sgn) with
            | none => some br
            | some sSub => runProof t ci fuel sSub br
          match subRes with
          | none => none
          | some br' =>
            match addLit s v sgn with
            | none => some br'
            | some s' => runProof t ci fuel s' br'

private theorem runProof_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) :
    ∀ fuel s br br', Extends (val g) s → runProof t ci fuel s br = some br' → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro s br br' hs hrun
    unfold runProof at hrun
    generalize hr0 : br.read t 1 = p0 at hrun; rcases p0 with ⟨b0, br0⟩; dsimp only at hrun
    split at hrun
    · generalize hri : readOrigIdx t br0 = pi at hrun; rcases pi with ⟨r, br1⟩; dsimp only at hrun
      have ha := applyClause_sound hm hs (decodeOrig_sound hm6 hj44 hj53 (origWord r))
      cases hcl : applyClause s (decodeOrig (origWord r)) with
      | none => rw [hcl] at hrun; cases hrun
      | some o =>
        rw [hcl] at ha hrun
        cases o with | none => exact ha | some s' => exact ih s' br1 br' ha hrun
    · generalize hr1 : br0.read t 1 = p1 at hrun; rcases p1 with ⟨b1, br1⟩; dsimp only at hrun
      split at hrun
      · generalize hrd : readDelta t br1 = pd at hrun; rcases pd with ⟨delta, br2⟩; dsimp only at hrun
        split at hrun
        · rename_i hlt
          have ha := applyClause_sound hm hs (hprev (ci - 1 - delta) (by omega))
          cases hcl : applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => rw [hcl] at hrun; cases hrun
          | some o =>
            rw [hcl] at ha hrun
            cases o with | none => exact ha | some s' => exact ih s' br2 br' ha hrun
        · cases hrun
      · generalize hr2 : br1.read t 1 = p2 at hrun; rcases p2 with ⟨b2, br2⟩; dsimp only at hrun
        split at hrun
        · generalize hrp : readPktIdx t br2 = pp at hrun; rcases pp with ⟨r, br3⟩; dsimp only at hrun
          have hq := applyPktQuad_sound hp hm hs (pktWord r)
          cases hpq : applyPktQuad s (pktWord r) with
          | none => rw [hpq] at hq; exact hq
          | some s' => rw [hpq] at hq hrun; exact ih s' br3 br' hq hrun
        · generalize hrc : br2.read t 11 = pc at hrun; rcases pc with ⟨code, br3⟩; dsimp only at hrun
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          have hv : val g v = sgn := by
            by_contra hne
            have hflip : val g v = !sgn := by cases hv0 : val g v <;> cases hs0 : sgn <;> simp_all
            have hadd := addLit_sound hm hs hflip
            cases ha : addLit s v (!sgn) with
            | none => rw [ha] at hadd; exact hadd
            | some sSub =>
              rw [ha] at hadd hrun; dsimp only at hrun
              cases hsr : runProof t ci n sSub br3 with
              | none => rw [hsr] at hrun; cases hrun
              | some br4 => exact ih sSub br3 br4 hadd hsr
          cases hsr : (match addLit s v (!sgn) with | none => some br3 | some sSub => runProof t ci n sSub br3) with
          | none => rw [hsr] at hrun; cases hrun
          | some br4 =>
            rw [hsr] at hrun; dsimp only at hrun
            have hadd2 := addLit_sound hm hs hv
            cases ha2 : addLit s v sgn with
            | none => rw [ha2] at hadd2; exact hadd2
            | some s' => rw [ha2] at hadd2 hrun; exact ih s' br4 br' hadd2 hrun

private def checkOne (t : T8) (ci : Nat) (br : BR) : Option BR :=
  match assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => some br
  | some s => runProof t ci 5000 s br

private theorem checkOne_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j)))
    {br br' : BR} (hok : checkOne t ci br = some br') :
    Holds (val g) (unpackClause (multiLits.get 9 ci)) := by
  by_contra hnh
  have hass := assumeNegGo_sound hm 32 (multiLits.get 9 ci) (0, 0) initState (initState_sound hp hm ha) hnh
  unfold checkOne at hok
  cases h : assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => rw [h] at hass; exact hass
  | some s =>
    rw [h] at hass hok
    exact runProof_sound hp hm hm6 hj44 hj53 t ci hprev 5000 s br br' hass hok

private def checkRange (t : T8) : Nat → Nat → BR → Bool
  | 0, _, _ => true
  | k + 1, ci, br =>
    match checkOne t ci br with
    | none => false
    | some br' => checkRange t k (ci + 1) br'

private theorem checkRange_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) :
    ∀ k ci br,
      (∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) →
      checkRange t k ci br = true →
      ∀ j < ci + k, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
  intro k; induction k with
  | zero => intro ci _ hprev _ j hj; exact hprev j (by omega)
  | succ k ih =>
    intro ci br hprev hok
    unfold checkRange at hok
    cases hc : checkOne t ci br with
    | none => rw [hc] at hok; exact Bool.noConfusion hok
    | some br' =>
      rw [hc] at hok
      have hci := checkOne_sound hp hm hm6 hj44 hj53 ha t ci hprev hc
      have hnext : ∀ j < ci + 1, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
        intro j hj; by_cases hje : j < ci
        · exact hprev j hje
        · have : j = ci := by omega
          subst j; exact hci
      intro j hj; exact ih (ci + 1) br' hnext hok j (by omega)


open T8 in private def ad0 : T8 := (n
(n (l 0x2ccf70d8218068d1c207040dc05c484c6982a04d08e46c7f03b2784686f8e420904c34e108e3108e0dc70c784ec3a9a6168344d29a4166020fc05e1880ec5001234aee14e3a1d89f0321780e17026f9a163121acd4340213c630201d6018dc2985d3ee1fe84c2c81755be8fe42e20d9a32324e8ceb00d863f4b793f0001a2173 0x604951fe1d401fd104fc1f8f9eac0981d051fd50b30322880cea5dce82ddea410859b040c4076695b948e2c4c392ae6572ab914f81791d48e8d205f51d0660bc9c60089f11b0be191f71a7213c65527a0ec44d3e064510b961986bd486a042d0084f18d1df71000142019e040340ec1911c35008435869aa7f518dc067c3ae2 0x5d948ab18c620420038e9cc45e22c7ba16b00a0298257304c23477d481b0628340625a1765232120618414b01d1a42d817d1801981e12c2d8619192e3240b50a8191ff922cf010118ab86b18841680a5a854062480103475eb3c8cf372d08864caa38c4010c281846c9e8e10760709e0a31be0c4b8e1ac461a8680121031e13b 0xd03731992a1f400ac40c680a1c082a8c9b9078c027fcc7e1d872175246bfd9671044176e32d0549506553f1f33cd8c4044403d0d7f2b81d051f73911c300d31045fb0ec475b902b8e5166318808f9dc68807a130270332e943227211f1fc5c6480ac2069025662800988f0998a2e270c8f188c604042535e85fe88f031a73546 0xb70ee6b80bf7fc1d4436241d0d696e0c4150d6b95874920e91c20c9d344d22dbac73f630e9a1a939e91a0a86a02d1d25ad641fb9a9d140c2ec4c61d04affc65a3affa1a67f47314781a50141a10385206c0686b462839ae60cbb18fe0e7a1890d64164e3f447840cac3c7402d00988f11d633a78d3e40c80975a4152546cb098 0xc4d42106000da20ce01604042186118262181800a206a8c301c0647596bc909193137384d09000846831275537c009d5a028623863721b539806181a1083ad002068eb87447104044385b7c00a0286238636a900e60186068424001e00a1200108ef8e7c9c66163b94b23bb97f5ddaaf3a8b4abe0f44504fcb200c604e220468 0x380dd74470be2d0429508300ea000484a5003324b8ff0831751e4071518105c101827ff042508750b40ae3587f9619e01991262ea22b0b02b14004838b9114187052961d942c038abbd395ba41c17dc1bd4743a81608ae0a3a0158399e00e03224c139b85ed0084f0c37fe07c12014b000a101e0586382200c74b80b360120 0x27c30c9180124b1b2001498313431298368230744496070326c40e0011d2c00d8140702c067f02021073461b8be67f8a2e811da599b8ce917b1611e4601b833e6bb8260911df1486c10c0c006e5a1c9306b0eca68085a30ca2c724610f4135da816b48e0328dd84d96752d27e06b05800a0b58c61c092da417800149ea45084c) (l 0xa19ac108edada80416c2980016b18e03c3582209e6d0300980383a4118042d8084d41240b017c158011d60c8711e881060820050c1d54901901922bb58d71dac2000a9ac108f1d0ea0e600142019e837de284601c90c0201416033f808a42d0a4b40005421094601d47467a366006bfe0584b875056000509b9de0862c42e3 0x581d6490a18331b2c106a00089905c1a63206ac9e6d0300230423e0923b89114a50c0358198d00022a1e162843a80902d6d00b07dc740331104a1ad00e0d9687a9ccae260a29256e17a1c84402c1abe4c08084713e464f8d916d1304945306d0501201d1078d88070380042ab0282c067f040a18b876d6d402067b8744350200 0x708cf3dc62b11a5a8bcd51883089244d00c9300f87793849101c08210dfa90bc0268e5e4a460e2a83089d44791d1fc406b4ba24a8c00c91a2604cbb51231a83845c8d961c0820a019941845d45082c0163f00cc5a037a0e1a61cad7ac92d443ba8162d3e3563e1fc074147d440b424b5c81c00a0cfe04042000120618049a146 0x228590f984c0201d05c0a3ef020417aa0b0780242c80b02e24e098520c5253065d82c42c7a20408d06f00001641a20010890980cca4e3a00b00b08e2c8199a605c098a00561480d062929a0688e3f80b02ea1c81402003a930782dc0d06297a25a1421d46cc3d1ff1ae05877d0de9cacea2884b9b568a26b0a0070403244d260 0x81e40681ac68b2938560684a62812c494b68e31005233642605306d3fc0f84214881181c0022d40250108d7f510e5637a9301201e20040d63067c182d3e571680406880e2aac08084435020d90a1a545306d0f01602f83aa8003210940024292d0300d13a32c05f36600692e010ff8211c4f4a8d70ea2e045534cdcb688b427e 0x4721d659040e0340774e0278236af740324695245282a062003b680df1194750446e4031410168312406e0640bb067fdb8006c0c5b9062410dc1b705a3205d88c21ab02d095b4045d5241d9014a900a8189b6052dbe08801fe4001283a0a3ee63038ce4c0486a02a0b2ef64ea2d6b45949c2b11e35a4a60cba005d06bfb158e2 0xebad645c01902f3f3795128628b98249e939ad88416818e0c8178a70445f680e570031db92afa4f221e53fc3a9919e04752389e37105500d47b0844f4033cc4566820120d4505ef3b790701a34671866018ec04c02f1a789234785200a4622487c6061e11357caa30f0a4683c20195f08129189eebd6a11c60884c02a132dc26 0xa80002081615c130c500e43ea7f83e21ed15c5a1bd7700645283c1f7143008c19e5833e8b3025d1bb09e80016c4958c89a338c039cd41f0880d00c0cce4a182db3838300f6108410090330882780ac015fe80e4562fe57ea009c0e50106049f067407a2b11d77e20cb63d2520f3a7990b3ea18ce80f45623ade34751544fddb2) (l 0xe20884b0016cf6208699c168fa9cc3300cdaf04d2344de940eb8dc19bc4a02c505c120158268f82d3e11d8596414db01b89409000616601301b30f47fc78b84c44470a507911e40e1d652c191a1804711c125070b20fc8536c07c12000c0456d42ce52c02e138182b0f181e92c0987a1004644260ae283e2c0223141cd730481 0x795288e0321ee4f6a4b9291c4f267c04de129ec4002b8822120416116106a4312867f806f7a7b90f88004f6a48105812929003020c90cf7211610b074f62b8841a2096e8ecc2a1e45cc1df1b9f70d3648040d3020c90c460c803dbd29eb582a205100aca46c9f1c563fab882212c626a2008547f80d3c11606ae0007b7ad3d4a 0xca5eb118a12d42229c608840dc04f000c1e200b2b00c8601068066030120607748da491380f0c8200cb98ca0441e48d843a2c04027c16d597816b331f0c585a7c11008bc614923510b888f7236622888e10c8bc0b5ed59e823dc5a0941b9f808e48c13fc33d89030d2244d1043f8485407290220102153de87c4422190580034 0x18d11e193c718410020d004b2250e0a609327d528645a229286170332250d8469df44ed13ac884430038822d0631c5fd4c34d8f896b94c0a4333a31cc0a0fc219f5e1e5828805d84675007f120480da0a5ed06b0318a49adf344f30f51d30e4f923786302e0467b1f154c08844f0e31b049e1a99624a92258600a42d3c69e24e 0xa8465042099f051487b0044018e48313097ef33eb18d2ac1d708c281e86b03120886060060a62d63837c05cde80d1d6005dc12654090627af0d6034ba8d901a7de1bb1230000f2980d81190617816581c208010680b4160050504b5f463622d0bc12752d7d18b0350bd6c19082313486980709c026e2bdd0658921f64026c7c4 0x83412842806623ca3977132c932786104810c713ed2cbe00fbb5058006dbe6a3a38c17932c2390b0a517700e13c38cb410c320498a4c251c23524e8504944904f20c68868c8aeda38c0083405620c20ba38f8a49d11a9240a0055494169063440f82796d1c60041a02b1061058900cc93fc454f8bb1230c8f7dd3ac13ff680a5 0x85d60d1b25d4779af3134204812945a093318540904922541a8e7032348edc115841e430034d00003c0f048360646052433cd9311011c49086ee13c1c047a22d24c842ed1f449d6a87ed0035346630f6006112f05cc04ba38932df8ed03e23c4eb2210cc158d411e02aa8e0f8278610480041a0437db46592508e50607c2f020 0x24260660052b4700f03f6a4e31800bbc82f26598b2061158a011d04c144ac5007e93f28bf7e001952821958070462a0e71aa03e8e279262b0136e022340d862a8738a29305628000ea4e02e8604392b08a05c1e0520340d80980b9c0620684c0cc2d17631342601645b09143512a44f00d47b1421ec50806a7e10bea3208c0d) (l 0x54a55ac40c4065a2463ee8d2d92961e4758a9f8888e001a518ca0f891a4796308c6f033dfe404ec1a4d80f4166592433e09001300c5ac4a0a606092461a50381fd41729c70c7f11584b56a581e808d8fa819409a71bd0022008a5c20f018cacdb30684204c05ce198c03d801a904806c0fa0e0e080185cc5d25886a5382d92c1 0x348f616000d96715918ae2088951c40484008e025ca120249bf68ce3715d341207fd627441b01e8c8cb390d20026250b20a779112fda7e92568f00987f1325d3ca7056352c0f4177aa084ce04c5864934c161998c1807b0840063194ce3158611cc0a09c64edc0d05206c0f30a0219a4060a6497846a10d767d6318b5a05815b 0x32325980d991b603cc2c326220326bc40029643313848921ac1e880563c98c5e48281bed500d0360f562cb964a2341201b0805248420e2f83000c4316b40fd82090db789a46b1d51b0441e421d16000c24319760c3c713e487f52a01b43502e0e092b4bd283eff2c6d013be2b6584628015c41112a01b4699c04b9090848e27e 0x408a035e1904bd8a520a10ce612732d80b06771cf4463e81ac7c7470124b8411cc420141a079807e000cff0bdc900a5e89818549d665d0490010382c0461a84196577a1240a5bf0bd0481241a80290503c30c8c99186c3cc44086c98584016607a7dcc0c7d78d834a424095d1dfb6b715c3203000d507167cd426080a4140f0c 0xe1649486e2502408487d152f0a8112d11b32043b04c0fc8d85a0767864106810de4d6fc2cacda360bd012ba481217610801808d1df1f17c0014e212227c780832c33094188c4904106820001881ba40a87a2a30714241281638c0a603360714058f01423a41a0a91c41a81188300e0b01d15f04894188c4c5160321d254cb1c6 0x8082607a41600a0481b80cf80000b3e8a112a1b81f9a52f27200084306c43b2360cdffe24471c1f0542835e1e19040e03401e00c12081dd8421fe244000a0d4200cc8505814c92711036224e0645a38e0dc1f0bc3c32081c0680941b816053480030a2593605b2f602c528050000dc48e0a033e29790cfb30932d102a4b82506 0x87b0fa5b80cc2308aa01a0900d80b2e8e3e48843030216ce469ea499af4e6ac7943b20742611c41113250800029c2506301a1ec210090231780b06a067bd0d3109099f4020f2034026a90f28e2131f9bc48514e0fade74f324ab520901933cc0a02c740e92f26448944c608372d0498cc131400b256038dbd5aa0b70341201b0 0xc60343d801a2c94809202b9407c1203600082408c3378b4d1426898107901a26ae9e0ec0000224496c3c9b8075358e404302a2f47484aa04cf44243e979b24255225c41a8e2889001b000a19fe098a5e41a05805ecd3549d2403291304b60d507c8c13ca39264a807def4acdb33180d0f610808d34509866110284a224d05831) (l 0x111d65c960d0121c66415403e872c332d8010300b20d44ba83150c4d8ed200416a480ea916650ad46fc8293304d8081e04eb0da12e97600422b03067bbb4df993a82521a93612c93640f28bbc39dbac0486d2a020cf9321d91c1546a0000780b620435803a34cbe04604072c3403004c0381d03685e5646e18882126a8794c90 0x707c12000c6c0898182cc5270202984c062605c00e86755104c6588ac019b1a8a1603173cad0f2b2a47520f49e2bf1bf0702a876971647a3793575213b5511c4284231d90720d1a82bac1343902080065293a49ca9cb4d9ac2fa12483ada70b7e50c76905a3d1441375f967802825a8c2c5308c003b89ce0304f9622c33fdda4 0xa417304d3c57e13f43837c2a8de8ee37853411011d58621720000304104428bc324a0840343d8090230cce310826641e40e5db5818067f315982b8997a0ef6066eeac20504a0792a82156e8858c1dfc1b8791d60079724f942280dde5a87f4222eac204170702f44bd0dc3104c264819936e9ea84122c04811d2c02b07d3c83 0x102441626066186360cf704a845010d0549521e25384b1424822014058419605b262c2e1268f2c1669f4609cd102c200050280a649a6e5d82d9986420f602408c7ac681b02c9b5f6e193888044318a4052079a5a84c70892199ae606f05e3fa84c7041c0aa0b6283e10a265664a0e553012110941b0210300120cfe11866011a 0xbe0ac0084f3680f8240296d61fe0b808d020c019c284d528b28112cdd282b0026c0410009afcd96a001d6477b03e0ac009500d38e0c18f8be000a48823082004700912f808c308410020f800db5b680f88ef984da079ba0c6c1c430d5374081196c06001c85b9f4393673540b044026690490422399109400ac48f4701273805 0x54dc6e0c60503211048040326fc280a741188a41304811a3be6144b881685404812008a0004a7c0a0456298d83880aa60c840840209a04525908c0202581c16011609308420020259d48515101c047a2495e09cd7a1082c00b04406601824f41f58240c814219edac021405308ca3313c8841374d3420c0003c04e12eb1e2580 0xc8a8cd636c0911e4269000e0c3324c035ce96315e0834dd61c40f80d2a8c2e2f42551863702314c4a240018d81132ccd206292011c802a0c2440eb64019119810c33888183060c030085577301e2000cdc00a77a6f0711520de0ec088050220b0b605c04b6759908068198065c0ec7691c03e4b4a806b0421f16a1c430c560d8 0xce95104d07a00fdb641b001845672a0457b03e5fca58132e680d212b09507c5007109c43615371fd42c60c3e1c40693060e200809643788868ce390c0ac4a1b8075d62dcf934893240590534c9f0480031b0186118c659830049e4220600326fd4249aca6803b61f2f62a57a004e2222a24124003238220c4cb37e84da48d2a1) (l 0xc83018500284880047661930c230a15dc6e013a098101ae42c82345f21545812a2206b071200284a5e0a4d8c130003e0c320c900467a1626d0241e050069c265b008db64f01b0bc07d70182c0485b2e60faa9c1bc7885802a2f48581712f4382881e82c0dcbb60480618466e00602c2cc3300c127908c705c88803b60d2a50b1 0x1a0986300116b1b07121357b05acf46768234ff1380381b9000200989698305c1a6a9faa804bb44099992b43d0089160441d82f0ae09862801faf84b1424a9c4b0549b01903b2f30885704c314bc07d60b064044902e4f2fa3760112f326031a0de7b11c798b861ac27a05014f9c1286cd12034210170120864db89c00008002 0x35a2285517c2c0036c001069509c1604a8100da0381a573c86943294441d6950031b8337d103681214068698c4309222280abd0942ea4e68282345634059facf967a8ee0d69f2d900529560e6800024ea58d740868379470e06a483ad6bcf12869c5f2709421b071033000338f0033b35206c35a02452b9a2ca4e15810ca64e2 0x2110941ec210c100041808048aa203473c2ad73019d4a210a21c049223d5e03eb089798503d00911c724d8ac842542c0750be0386b81002604e9b826c660113d0c180d1cf68c2820426fcf000000b09041a158a5100084616046402200841201e23ae83796c9cd41f711c53b4c23ecc4328dc5709813a080dc1ae5dc85968a82 0xc0750be0386b81002604e8080842117d192db81c06e5c3ddcd593c9da023b0437ac39ae1c4a3268d0ad12050048780004bc00b09041a95de43e843346531627192e5e5f4860a19bc21089052198e46a244388b51dc1ac40e1b404200c24066296609b1b828051507581fb4081008403808979b460002804820d0ac043346e5d6 0x2b0281088095c0b436a490a501440625d9b711848ca0a9003b5296929da275895a2eba0292a1e45021b56d852142643150f0fb6a3ac0e33c112610003c018ba3b341bc623cc0604fa00c2406611a7490b0992d6753a39f9a42d1d0cfe32a699cf20c1b43cb00a04211780fae1d5018581d8111b32100968a0c04d0670a12542 0xf085206c00229da611f661928d10005c781303d2251428200f970118c5e45410fa2b13f15609585a9d352d0a832b470ac1474d40183cc740a3202137c30b00fa2c86081b64f6c0671e043797ad09d4b1ae6ba04301119e94ba21408764e202c42a0a1415ab50613a20ec83fda4aba022e996232a3a0dc9e03a0560502110751d 0x88a340c0164018669d0126c023ad02ad7314a0cfd9ab07410fa18149c2b129aa066b399d20a3431b2016839ac6119448ee0cdf4d7ad14c495604003800a9619a869481b020865735d09d0a32513e5500e672c9a98383822a82d82f11cf98b63179844250d99ec1804204e2200a009033699fd022c72091e0041f31708a0224df) (l 0x24800333a0852234cd3a8083b3b835a4ed5f5ab44ab18c343a69badd3aa0a6ae990d12609c4418407a12432810231e0f9b1583e893889025481b0b4c7310804e349210dc0ec7ec885256b4b4701501f4b0b4c27049b470d1f3138a6a8084df9208ceb000b448880280f492051e1011946013cb36110214e53199c22b98a5a824 0x6b34b58c337cb8995a7301e80f5b3400947a82660500a6510ad3d34c2707d0bad4f4018b84b1c6a5fb0ec4a6091e944a8fa4281705320a11401a95e7d40280558068339d0c31013ac2047cc027803436601641cc0b4d3a6c6291e88810ac043286681184413ecc84067a720bd754c291220b914aae2d4e4522d3542eb4c55514 0x695251625b80915054228538df31242c182c6a8a4e86963d6cd022f424c1100cc32287806216ce2354c93b18c4f300fc13ecc9c34cc49d122b4a825d050a3a052a0b92dc8a9452b535d322841724cc304911b6f0ab08e2088052229d0e6a5e1b5825b0013d691ea4b5150f22747125c0686dfc6b5299d042804288d20601e1c0 0x4556409c0b7eb58c3255719a1d0930440330ceb2b0a554ea9562206b0842dc3887974004f7562aa2ae8aa4d16577a145554380c57408b92809562ac8a9408feae83150e3a02aaa2e454a429298ccea17a9ab28b52b018b54121494e2c477152d555562aa21418b55145a84366b2751cc558337f4856bc38e27cc0d556a89582a 0x83e89920b2703605c388fc23b01403cb308bd37009d1e86e5c4ac43d825b64da30cd0858058501e8ca12ac5341bc6e2548bd3302812f002a00af432a36857264c2575194fc09841a044e885688004046441475818549002b08ceae75c2b533438b21bc03e4c43318686ce23148a98c7a06b48ac4760ab4ab09d4ac15040c13a0 0x24fd2280902ba8801b42c56263d3a6457176433fd1acb258b1ea43436858ac4c9011caee2b695a45826593e03213cb69250da46287c248830280d471198a00e61c713c44d868e4d43970316532e0b4b3c8338b98c280c5465273222300825aa62936360826518275364ce27d21e20c3882e1594ac212baab92918234c3aad605 0xc4d2410629602a94d0a4cc0d96ba9966b8924162a1a76418b2b9023e57ac616188c039019a5d27320323d47a079ec61128d50708e635181a22354db221715c135e1ada5791d83a0e500e61c30c805f595e89c01c98e64446a9835ddc56d160a7c11c9965b49283e0355192491899b42bd5862309e01c0c8f501aefac3e0c61a2 0xc40c406d636022417258d168a206c88b340a2d8d76580a88019fe5a28805f0304e50c8f58505c96341ba2d114895f5b125011668145d9602a88b8698c0c7fd854a7d30d2c1af0e02763428f40e81269308822f19aec84015f5d31614b128d5118b604cb35f51aa585440291755ac0b5e51a2053781649780afa10e33422ec787) (l 0x186c10c02019347f0e1ecc06166bc0b6518a5690a43b0af2870bc0b64236d0a4a677152d6451b200ab68b0431868289007e2800e064c3861a105f9760b54ca02398d4652711aa6d910ed08ec10018c3e394d9d1d8225000bb323b1da0fffd952b42b9295844815d9251bf9705322cd2ac893b390d3b2235f4c18b2c962c06b08 0xba2800b00acc9660b8dad4fc80841d8c88025e8810ad22df3eb0130e331b100d0d9c4609b34048a9884324c0040f44117ec3b11d7d60d3aa3a84f4838021124300ccc2072814a9915c5210d4520150e62ae2ca83853c00207032560feb4ab2c56d4a02c03a4c63b1b8be219559866304c3436711aa609b84412b93694ad21413 0xe11dc8e91448e60729fc046015a5fb20c5823e0929a5832e1a36304c62298d11ca2f0e1805664b323845ba3b0760ee78dd259e210642b44b82e23747630c0ccf3f20215c8e80a4d90950ae298368161642ce9a26e597c688b3a2b9b212a22a865561b4c00cc873c08aa6887816758612e14400105ac86396b0694af7e184b80c 0x8c41100522b89321b5e2cac00d6a87ec582663a4d88367118655320823e917a1b1826395c8af2db1064ac00119031900c50510c9c58a48f52d48bc2dc3b85c28d94748a24e51d74fe16945caac8b422e93942e5006a9c78a3b4ea0c0237e23ed05402a29d694681b131044036b06b429a40323105a7ce874c200322b00358642 0x7870f6e4b916c4af23e0a05704d00e0646d98a15e75c4c9820341788e2e3e41da06b543c720a4c69db2b206400e203a0cd03a4b5a9a001fd95ec58e6a6304d8852711a84b304aa75931a074bb60058a59c0202134c0269997688e01c72861846820982d28a304ca6290c219428311487636d45827f08d6015704d00e0642251d 0xf25a169c9a847352178558e72426058788fc76c0ed6c47e061bd826811c06b4b9b5835cd49051f88f56e0a3417870c800658c72022e11dc41bd694d16b8a2f52e0a345688fd1785bd2dc8742daa663dc56941631c4488d56004c37b04d02380c12f5704f00e064541ce86c609d265982412d22c5070d0b1620cd032a9edea341 0xb0c85c2419480a68065845a2d714ae1697dcd47ea3417a97055a0bc2de96e43a16d5332220064548322fd3dc05b71f24445d25704d00e064568f73835c936c1900961da543f7240904cf3a4e231c8097bdc568b921901da8f16382f9374dc54868c03a85a16382f969c9a86479f8ed8210643907392121491203c4093e90c705 0x4c8eab2d51809604401714d1677152d644bf26406ca26482b755331625b1032c81f05f624ec3d5856ad1ce0c791868981111940c42354e0ad782d8a474af0502105f98c16c4bc17e41891d2bc140490ca50590be4917451f1ca0a1f318261b314167c1806716a9b3408e464b9a8895931a074b745210037ed988048dc4836b06))
(n (l 0x19785642f878ab2291fac72184806f30d7646025dd43424d774bb23010609ca024b152c41bdac68bc292943feb47f0724a30ce82d6a68007f8701ae63d0e230d0d954d50f1cd2147a1b182749966ca19a1042310aee976524a0d90e85d5182a34524212b7bd20537dc2246f2baacc04b023cf785bbadd94cc0d90e8305490a24 0x47b81a2049532057e112057649aac5781f17b58c1ee2b40dd07c0cf0091818a885fa0b9194445cd07c0dd3dc9112303151788ba401b94143cbe191f1f2dfd4b8c512f0c447172523f13537e41f25c186a241f836bec0dffefaa241f836bec03602248df8c6e731807c18c802c68b45d966b7966a5c1b5af4a24484b7c4bca330 0x4af0ce70682c2c81702719c2184f00378a47cc4601c00cc82d51749ca1d09a0b22e092a59dc9151005f85aa0d94cc58944c5d1178a6810000b9c990e2bab418c342a6337824460a47eb0c8f500e702a642105b52305d11001d00c6e266285b91c5ccc7b8ad222044460c6070f30d111cc01c8191ea2a6097d300f936ce0d5e2b 0x1584322f3c31d403ac138f24c41303342169160207a130221d60c26735346b348a05704d03201c339a9a35e2c4c958150f20bdc568b92191a9d60c58b822f54688e55682f0b7a92d70895a44418cf3a99a55c1340c8a8390466f3090dfb1b108bdc280a6812637cc46098686ccb308d535653302812f1a21fa1e8af16622083f 0xd6d1ac0ee8180c74fc180230331282e192ba8bae4f46320c0491080a01180181c541c2626433839323199c320978c4ce1e6390522c57e4349a00cbc44e1576418c5008c0c80709262c31949c91ac62e6006401fa4cc2ca086f8e116e8522b29665aa166258fa9af8a434dd24d4e40b74af1104b303f402f99cf4c06778b108d1 0xe0b8218e291f4329428171d83201f87ebe250a4049ca05e78603afa80cde19ac789e042fac2741e8441520378a44bde46110c8f53160659a6a6291fac374f715a07c1ca30941164a5c0465e1dc3252fc8321908b2525a0f9dd0728c38857d60b6e6406e9ee2b4419116c5649abaeb9e1d2300676bea8893003256030d3a38be1 0x4d720b8f4cc10ae545020cc4f838e4c02e35718a534403147169584cc3fa215c1599cf4c017a083c0a00081e83f03440ba9263300404c4c815f899b52b740a1c40b82df34089b010004230e809cbc850502f3ea0012ebc3067026274011d62524a80e002ca0ba3e8a97a2827049ca297f42705c1704302924c465a5406528502 0x915014bc932d1c70b2c48018f0d783f0ad630ca4c1e4649d020a1711fcb945c40581c0e30299660600602643a61900c1194f0ce46f1de19a86a12c78091b0ab935c92e4509bb05546a4aabbc0002880a02f70d821d27192084e26116104988a0404c1a7cb6092383252cc5f95d01d0c0a3054a88483a679c7c4a1798440b9099) (l 0x960906dfe4c36074d8c12c13147f8e786392123841a038882155804345086ca09211a6840b4205d12e1a08f2364128c42a2b44c6e054c886822e82d01ade259659e6fd067f34c032c83960309303059f3685a310a8af9a5ccae611e40a85905334067a96112c018531132cf9752ba8a02d3964452065caa5a7d8745101400095 0x451942495b050378007d3206a92618460d3048c947717e4c0a82b61107a91c2501203a03007808b308da1262c5d6c34d5a75c11c1a497542123280dec920c44fdf3e9faf0adbc003e6702b708b308da1262c59a6ab823834900813b7cf2ad801254c45f4f88325b4241082f0717e5a5cea2d9738be33081c965348351cd63574 0x21a20de024617f80ce29c60d4262863289de18a5c40e012c1282994c018298652e6c4a16067fcbc874078023c12c017351c50da274981c975039bf8c42aef818715d3374d85466a600672289de073160f129e16c8e32d06400e126350354280740602581e1bc225fe63a25c41803c0459846d093162cd355c11c1a49755d024 0x9256c2eb4a079810e4f283018591065862c0d468c328110d8193190780c0490581a8d18650c65130d65df26c1bc2411c07e0f03244a80780005816c3550869521a88de3169e02479202ff4c5746a6c1a8e283199ef2f2535c3600c951c40581c0e3029924e096de036074a032d67184d00f3a2501ae854e6f10a22a4258222bd 0x94c602b3c00080d8516418875192430a4609ad42a00190c080e926244303269c22815261438a6311182a11f0be1140c930a6310b4230000a800451d804a3e25024cb2c4816804af0420bf08d4910c251c8a17c0001504781803c4c0a5f46ba6d0d90454650d242d2b81a6ba554712618423568c4f8073a300637d228c906cd0c 0x5818ce6439247406c6251b0986167f21058c60516ac8600863903420d23077759e440a822a000620017965735918e9d74c832574218c6a99d16cf0d2956196824c521d1331055280fc0d8319388c6014420bf13a38be33f9f410c124c41314bc0c0c59404679a528b415042063266532a9b0650034986c0e801e8c9914c6b461 0x10214ce14020218a56b50b2416af797c00e6a5d4a895288a1e19888c31ea0426735a1a13e63c003c0c3017d34c1384182021823a52b03934a329131e01bc351714899d4262d1b2858f9b1920364d48a2cdb5130465c50da4c5a3654d2a685ce3260664185c1800d00336bd521a8219a56170de224635108e8164504289b48a4c 0x9a164c0cc6073806913012f00de1ac8905130a2fc077c063e6c64848fe30d81d0420064dfbf09506b237177588c94e738ba8c1c260d013e00a2c920328d4f0381938000fb55dac2710f590c010418040003c1150d5e501091a48784f234a9a8cc54114017589c270083c22958401e041885da60207a0141a1038879cf08c0548) (l 0xe8c420a81620a2d3effaead4d899042198c5f8841c5fe200eed8943a23e4e87e86204a05840b4d0840c64e8068180dd420a4d0d5659048e2bf10171002e08ece0718848086c1cd8f59bcb2234671cac4ccb276629f200186e0f802689ca4b397d4c08d748c3ba3681588309e267aa4490d80d0301ba93444c28b241780ef932a 0xae30d03f4af2043e61303356713878464508590c11d2a4350e900a0e60a0a2056a0c27e5033fc00245095552718ac5292b2d3541e6c64800c9bfeb50501007d053a0aa013937a7c087202fc4025224106f71992428f58a5d537228b068180925d4951dd6051864599b531e8b41647311815b9b05d04a0c6392d1c72239b54d82 0x86ec0fc00d44435f8840c62744e06fa1985a13802ca704fe7cdebc418c5f89d022494c846010ad4144dc075700b4efa728379c911203a922fc6784e0c1a08582421823ae40a87900125090baf52c3980868cc3268b6428748556a1c2caf06f1e22bdfd7264964cf0b68ce0367098c00cf2265232d428200bfa380296d3c198 0x5969827690c8c594046019a4cd4c2a1d0672ec5760acc0e833505ca67225891b002880c21cc0a3a438f800acfcc0e0fc1a9c98cc74009806bb0734f8c02ba04c2e00b2f0cb4126330634bb0fe4e0bc8114a4c20574f0fbc16803849d7430f908a84520a0645d861ae8f9270039e7f0df464784caa50a21159460a03a23c0b3c0 0x1c1a53046a0cd76a966030124e000950b24516c1a85c3b84562947784b1232d848a1a8a16a501239001b98280bdc32211488056bb4e56006a83b2820937e140fa0a6218246484679bc827160837780008a164320b03b839830a714510140e8bd16604449822caec160398051e3f0258541230bfda22b254024fa044402b5f009 0xe1c0091fd35265232d2a04f05c2142bde212ca10f0d213c92622860d3048c94773b543a0c14c0a8b99420ac3d4caa6086713c4a29061a8f8406609c2eb575c335da21e0f984c8697669945cf2a3c80f907307069511088896054335dae2648d20283807f1dac200740b3f1e08582011d29588018b8ae00083219d929c93fc1cc 0x2d3253701403299e79864be51c90234f18307b6797160731602228b06da678bd0d47940a86980d5ef60b44c6359b26430044e68830bfc03e32103662008299859ed19c02510998c1800d033e492c111054f2031a18c1c4e0380ed6100fe04c0591682e03302b710b11d6941f89d2524bfa06109c00ca2025b265bfaa04f05c0c 0x92c73e502c39253c78916393708806eb74b74ec3449f9b26c1cac9b84319658f04853d75e29e03aa581709c0c96cb29602422e18f2fa092842ebc1bc1e8890d7f1cc225e665a5413b22e0c9a125578378f115ef153629ee5a5ca392375e15fe689b67c9880211c633aa3513a25484526240e0734486f01d57d019f64be51c912) (l 0xbb00cac85901761b85fd9f202c9a1be80186e0f814cc8b8ae610cb284c886061d211b1aa7a44aa12542a226f10c416648a3c83f2edd42c9e54e2bb65de0a22a58a449dc81291c03413c253d233e107ca42583517a4ee84a509c589b83000336bda338c4a0a6641f400c371280a65e4430312b092430028116011065300679e61 0x36bfbb5dd28a8150e44ee8e40d412909408807016c1e5485809a9ed18709ca0c88e17f729a338d13330590b374df41b83e0098388430300178846419688151e4ee13e45d90522a0b1b9612a48ff56be402bec2a12c2c8fa0061b804cc62fc42053322f92e404098642b6cf201c088041c4ac748150e412c0a80d2b378809088a 0xe4a080e0264362815402cb09f235507c0b97f153f9cc6333de8af9a134a2a126e9ba5a25d458540453308c394bf4fcac1205679fe499f291d99bc9a338cb23e810c0c1c83707c1f211806815402cb09f235507cbf8360631293fa9f91c299953ea381658ef11e49e109481c6863700acd2c20f6614f88701e465d1bc9c217003 0x1c54b4bf2b1000e3a04011432520280540004d6299c820c5221709e7b42181830c632108f221a4c00712efd50885c1fc431831d2fd30707f2855c10706b0be85c10c0e6f1018200435cc2e00611bb09f10e03c8ec1d2170039f565838d5089994019c08e34712a0d1c2a825df228c3e0488bbc125bf94b3bd41b2b348034a9bb 0x981bca90a902149fbba5fa611022033f95be4f0b6cc6000001146a1062001452d809052098a5f41a38945c2591c2a7f544aa8001cb8f92ca282b0045c3486919b48dbf86a884953f848d5543a0f9500780d854df9a3a6e9613063f4c227f09c50c86c0250c00dfe0a3f80baa61112501413d2c125c10c545845b9724fc049160 0xc08a000125246223f3804fbac1b57502213096afe329809f381a939966293890abc114bca5e9cb02e0037a27599286cc1a00aa0fecd35e86803378b20d268ac384c43030618e402092521183686a7929f204483e429e5405a24ca90b1f41b814b2cb1e090a7aebc53cf1d504f19326bc555e1e22bdef57e22a8b9605c0434453 0xcd04230a811f2d174a290072e08a43c6711b48d446e23652082a9e53dac2d711933cde1bb152548310110044d566ea0850449b938014000f31c310e1aca66410a60b371784779ed60ef9b48464cf2de096b782e64d6a702ff2290c01a833b8bae6a23711b28da5e50464cf3782a4a9010a160c1611173071d121bc10d038761c 0x31ccc32c83ae72043031c1884334908c2a2e73a0300829340d860116446062aee872a2a08163603e5300f91269999064c4142960d2830c063a4d0d56091eaca36e5c8ac3600c10ce26ec24bcd74ee0930fd5b201006115eec2489a0a2cba0d812859092748ce442198600ffc58085c0e99077e1b23bc00022a079c9818258510) (l 0x43e136a5a11805012a3301f0781c41b0a9bfe6361b6098850f350106e32e8c5e720308b0f9368498b1798282cca1c4038c187800872a02802030124ad8a624d0d562c0122bcea9022c3e4da1262c5e60a2d1940381e0020602495b28201416072a4d03616a798882d5ef3886b00410617fcb586c045007297390181405324be4 0x8095cd93dcc521f09b52d02e205804023067204330fa3b084631388442a3d5a989aac04014049e70a6044432cce5462a461dd134205deca29048a960943e0031fa07c2cdb61368d605c10536c0686ea6013558246e5d9d4c560208374d83bf001778003932e873236107c1b0710133968cb318ce3298098942c829828231b984 0xf87322e86c25c0680b20a7e2006026060032cc527388360c310d137908ca3923c421c08b308da1262c5e600d80300e0941606503c0042ab048602495b3ce26839917414ca600c2cd6a11805012a3303c30217b8989330097c61f1b40d88cb2595185440b335e43e8c42197ab10c0c186712d2119e4024601436c4c899841b35 0xf812a230318141310084cc787c64e0101402603f1b374d1367518be01046084b281a487873a138080a0008aa0330023a60aa16894048084a1e65028002056004cc1f568c3ba13c8d4f58b0a10fc008f51d344d283688bbd5d7c4b021c4000088ba63300266058b3298c1b4008f004194580492006099505a817f86c07031b64 0x3810058038d4980091b1201020c059c9a82710c0659e588010d3c640d0b3c83a0260207a1301f8130025b00280b2aac641845e29c34500806841946619ac04c12644235b1098bc2cfa018146a3880084c4b4219d084ac28626bae721f814cfe7a661204f5330e5c9c0a00807846450858081e82b222e8649c09c2bbe271bc3e0 0x741d90c37ac4d4a19549c031dc05ab070111b3f8c1200633f85014f7341030018526de8f5a50001061038279ba609e9c0a9e429043c08e6a42f0e1c0722046506019550e814b331690c0038a3d0401e19708477790dc070f1858b4099672093b8f6274a6b8ed67420911848fe7a6037d1c9e2e134792174d8209ee6050020080 0x87e07024b238b911c0a0121740300e80f01c0231986478049820810fd3a608e0cc670393d00bc180698843a101004c121a7518bc63891a9c4a08d28c342bcf5e722291a1c3168b91d32599906e7a43a9374a10ea0784ecb40b428479a8634ea078522bc8114d20e3780463070a7acb93801cf288210039cca402c760d0267d3 0x800e3041f8d22b4344a934552924f1824024b0082258841b5ed3e4e934d23d15e91287c6072066e6637d686895248aa0ecf5089880288067817bba0496190362601203a0430e8018e84eb9d1031c83c60125945112c267e63f03a01493d0e8bd1e820e9991dd5690260b8a3f2021c00812587410830aa8830fe21193041051bb) (l 0x8158d70c7f008233d348a12655039d1a4ca10561ea200caa6086713c04c9a8270100f0081900a00081e9840565f04888f0c20a00ab4702d0155140480601c81e082004a0c86f88b62b2eb7cdae3e42e20cb0ca3575cbe191e140530008e388617b986047b88e0601304802284738112154291370495cc3d255a1a24551e33382 0xce0fe4e47601702454cc249bf290661800e6050ae05c3f909670712348c00731a50858202803d0d7f011004e18320140b8348080a0282aca50e863071803c82662e1a4330b80142641f86bbcb40081f0d0307500d38485c8ab58be5e317f9c66406c1a0081a70cc0281980a0d273c270083201401e86bfbe464138040100a000 0x10c70835cb530218cea17f8509888414c114aa252c2e384e6b162aa02e224000ac0f01816a1501b06b1de1c80101708344a46083000b80914943382b94505e148a90f420d1cc0141a0e36b9d697c114348080a4286890eb4be08a1a404052143a902f0eb4be2944450d214850e73507cd7748fac0d00a0517f557a88082a82b8 0xd6e99306083f06df1e1212d82c81ed294dcd9c0e4430c9b04040130a00082602b172238608280485d00c03a03c07021bee3b0d8039c330020261806084e010295c84608d20480600d55d01d01e0820705d0a5150728dc57019d4c08010c3a42628fd1c9e2e2ac002c00b0e700a1805a971c84158a503c058078272077c743c00 0x1a20ec0710c1d8366122b288ed551ee878e7654668a6511da86e048f483c098f3a937468831838cb897067750f731e82100326ffd64690a40280001408314c4e040040e98082804c1121afe8e380ce74a4cc51710e2f7e7971b5cc81cd0be1c4fe1a43b10401e1970a00f4f6069dcc143a61202c39c028470c00cc3cd2ca954d 0xe651278e128323898172125b0e8a2198ae96911e0900504d15c0ceb392248fc1e44ff3d740e0167e45b09182814bb30d50167a84c0512d26641617a00e3f00584b0a82d848c14018e190302758e81ebde30e098206258510e56efa4eb1d0d52d031c19d414288818496662d2019fa1922e77fad3e59075c360064dfb3e9a04dd 0xc9e685f04501009a9439b9380600bc1a84a27344819d369e32a89fbee74d2050000928201a048a213d60100d0cf0db476acc8f1a58538b6014188071e619e34a9a44ef021d82c638b61805bc5cc6778b041c20ace6e208068300332c9ae9864649d1eca1d14ca059f91de12c19d56c246003d84b52a6119ea974d1aa303e2282 0x403c0261400102c00e0a033811dcb0382c21477710603081e0380040c9aeef98741084dfd141ab05833b8a4280a60338c51c70876d2af30cf2de348816188acd66301040346397e03a000079c9ae60ef9be88e2b81d8e401c53a94402c5a7ed2ca2538896006e201c3c60b12c7a04103009b73a10009cd184a724f5904fe7a6) (l 0xf10747cca453c8aa34c9e3d59f9ac8251082b3068122936e1416609c14d93100b37e3c0194ec5020245e0c240440103d040014199c1615c6793381c8860838b06da67876a53959e64095d802d05900a18e34cbda5bd6cf26ad432a8f19ddf702f3008d4f1809a28999280883001a048b26a6e8d12aadbacb74752f48c116619c 0x1707098008440890120506cc530cc255ecc67518d41b50697341149e94eaa9f54d29b93a2f5899a290227cd6bdc5eda3e80a16acfe31ca10000f40a709418c1800d0e30914c81a62f0340e58107896c178570fe338050011783501345006724904940c04100d0245108040724c1042781e81963f2ce7e7020cc40c720f1ea85 0x693cdc40809010c421302680628742386faa7147c2385da238c62f797ba88c09aad01540516810e64c638332eac7951ec2000ca8440582f0ae09c6cc6005ce4c1012809958a056a7994026034280464510c1200ca09838a3ea0390f89fe0f69642d0b80d10faef0066a8b10f5d1bb09e92561601604419961c40009428799906 0x882f01615c2cb84a470c190e21e34b0cf20880b2727a03f8d32a792c8290551e3d581101615c0adf26095ea6e27fe6c92f0b0cb9d96a593138200437c0d3a3cc06f3200610400717bb46140940a63001a02404c330b949b72481ca118e4aacca7be892250f8c0e3482080107e0081e0c116602050ebe086551720704703f0e2 0x7d266be05950de4304e1e816ad8e4463c629c4cc5e16c44c3418ca0a3aaa14870530802cf288d4a2859840870639302ff9c8961383b0860b573906a270288a46308044ff8c51704177c0b16f32631c000622b35cc1df1354302309c2a053928d40e05e4202308701609aa8a16451f13808143e18001b2618c8711fc6266d9900 0x3a0081c009f18fc6909410e22621a8902498134570e3780bb7cc3a0a3e070027c63f1a425043889886a24090e948af89114d20a2142e11300e0a83f8530ebc3ae8b12f051ad2f1a07045e348018ee18705c80505a0c6837a50120213cd3823c08ba646032998a2e4c09a2b8599c4005ee0ebe04080840d821ec609b89e81003a 0x64b16c2460017300874acb4b0ee2762658e2af95b0115714ea1d8f1cf5a58071f1a2880b2720285a7d3854088c40c0e0982d80f09d8e9817e99a58021f5407e9c82bc811673c23228261d88040f4b610220639078f542f8bbc40c24bb48070cc144098033b45934f8063fe63307e0141a86bbc9c91ad6602c1385710e3787c0d 0x1830d61a6f984d462ff74d33145c280a6200430b8aa00f508c020eb94482099140d07721901f2b3888c580070db1382e04cdd317008143001830d61a6c1c26e70ca000b32298d0fcb5a2a34d90bb40f3e2f8344c4e4c30c40cfe7f2ceba0945a7e8283f8028b249b03be0fea6a3a58f917e4058023240e2a4183db0e9c99e5d4) (l 0xd4c6d4c4b89e08a94b8ab7cc3a3047a1d8814405380e8bda1944f801056124b8ca82d41e94424d13e0041597189888c05efb105a386b913e350be32a1222280701c971a94049528090f4d076c00bf16b62ced82020be0f064fcca131081b14c2e5e25810e0e1382e0c18321c47c01f2a8781f063b000e25a1184e06817036ca8 0x7c9ac0b8aa00003c00820a5d6a01b6008e0d760141ab0394ce004171614c8c1be513621601f002017117b986b905a090268e1a7c0e00107e304040500981aff496871820202804c1720b40e0e181693e364487a4d77a4b3cc240581cc0a180271718ac68d2aa964e720996c1640f6be74e8182225a75016f8202de008f02fd72 0x638268022508152a84909a320a6e440afa9568f6bfa54d82ed5a5e75d46be84d904e5f16372be0044a486b9b0c7e862067fb0b0780ef8109486e25078844c0326fda3a951c6999643e00301310c0c04ca59824045412cd2b915222e8422128600e44d1ca00316189c80800671820a1221f95c6b965918e0581e96131392e5a98 0x501d76a57d6bc41a2aaa559a08068170d8571980af85d2e404caa953b0aa54c82a174641288a2baa113471bc23d8542051a08805910ba00481ad91c2190902f090a268ae1c35a5c63128116e4323953a2091e42584d6450a211ca991a08ba4d8ae410e8a33c8c5212909ee912268ae082415003551dc87d05d0e441612e2d3e0 0x28fd2740e8a31667f72a657da964fb0b5a7ca6104a2a1a00b0472a742506e1e40a82992c097d407021290030587202a454fb1458299e619e3489a5472fa2cb78c90c45d4acc602080681709b7171108802b983befa0401b8940e27b4671a665900acf800c04d1303013a9660902308c5ee21824a7fa2e80b1921881fd6be4e65 0x9e9c3419d22490a571457151aa4e57542511fa2ab17e68c03a88280e2f481328a9cd0d07e4aa94116e762cde3704a6e890c0346812e05819dd69f021292c2c2a12c14c0326fc487e2bf04272ab5960a60059a5522340533ce180b0c2443f2b8c1348a26c84708645e04a2058b7b7e89a0724d2034810947e839268aeafbd25c1 0x72a253045526fff9539340be30355a38d356b2c054a8c8f75f1816ad1c6b2c1a00a84028203715f1430b801936fc32a555d6fa01d72610c81777280c3fe15589a04373f74d4a391399547c82e6e0841106a3e4390cba0cc6774111606005c0c96975fb2ab53548cf4f905a047bfd5102aad4d52099520a2a73423dc8e10c8bc1 0x126126798240461090c4a018298032235129868243a1c8aa8858c1810b0b85e299b801813a9661100dac4153fe44c2ff52f413fffc59122c7f68ba0bc5e8530257310c9024de544580927910b2c2170c626a9f40159b83e08981809d4b31800d0120461126dcff45d0a61c83c9e73fa409a458c90c45661701a10a8c422c791e))
(n (l 0x2071b70098a2ac0a780a010032c530103d3081000282724328dbc3e0007c0c0463378251404599038db802aa100040140095b12666024865012077a50308116640e344c9e06c7a8a8380712c0c1e6043ffe81c08010f8341c48641657d90040280214048606015568d841a439d05052909c14ea837004d4b26c4e251ae803010 0xb35849a28a61350174273325c10c0788ce04bb34013024040010050300f8279219460103c01808c86f00a4ccc061022e92c5023c61119038c4813c0c0410020781c8051b81c66426a09c4f0860e746914a4402a824c450116640e36e0270155019f73ca1056caac81fd14543d30804c0eb5d03c02000835fcbc55412622808b3 0xc13bf1bf13c4082a60013000f41499812eab04011af4c199c00164c88c0e36b926cb006405c1a6f9fb81cb0200603a000700033304d912c9ad54320d506225d370e66183f501a00845c348512af40a170270170f801e442aab9604c45a53d48b2fe015bc8020530dc1f080c430300196670aa09330a6d19860c965170142641a 0xd12d23147d8f4680d300c138bbc94562b92d9740fa1095ac4719901cb0a872040086060336b52e0099ea0cc144a88d7ada8a180060fe201921999a62128614641a8861a0081c421508c0304e0e066b60d65440505200295222d654e10f807306d6a2300a68520703ea97a008a19ab44940c00a19987aa29946d8204851075512 0x8330c9fa65c10c00de4338d58e669e8b4088054dc1d7d880ca8e3d46d8200dc2726fe2ff28c1204612b88606000f44848a3aadd153200010d5811396285a28a9886112c26da2c0883b2b24a16290d0918a2e9c2ad127293a559a9cb00145eda6c43142a1c07f02222c09b75922652f848d2c7e083802272c2652282e08633328 0x3da9348ba364391126250b21f0019e12cf760f6aee093a0cd602629798e9de08a80003c309759c75826609b05c26434ae01a1038008c185014cd319fc015968810d5040a6421ed4c25064993c8a03e0300e46f0410020780950f6a1a2051a9438b037619087b5770c0018f24c562758083319726a1268a298078817412ec4e04 0x7fa9c4dd028cc8523d42858e72a270a2e7002ee4b145c2219ee2f0d312d29c10e685f0f81925eb00343800f85014c06702d4a6080023ce344cc81280683001f41a3dc0e5bc80cc445473c081a7f15e9432481a476b308285c049f284128b3888c36c228999dc9f3b001a3dc010e0000152f95aa96869e0c358591cb020f20e64 0x737177e08c2768de044a884d6000a40a42f74d5430f18b56016d3f499b3a8f3a9838142c9943b15208422096b821a7cb2a20bc451e9895e35ea65c10c3b0abd085dc72c003e0036460d72a98a1799137431178a7043090d156893a49ca9cb4d959a5f19a08a1485e99a17c020228a194822d254a674a0b828179be07029ca681) (l 0x8c1811e00033ee0080a5f951a338cc80681a9998e0a69be0140c59329001a816a5329a0e0df009d6c8ba0e037932402b3e0030527ba9552000043834180112ee5a338cc80064a3e219888a3802055b2bab2e8622104c911602480acf823ebbe5bc0412e757212d1886b50e05c1be0d3178a729a007cb1dc02629798eaa14380 0xeb569faf4ce3add1900d1eb072c081a41e1a6680065f8fe733471cf3021ca31000902304c52f618c90925af9070b28b00acf800c50e0e20400460cfa2c1054cb00660265446bd2e076bda811f28a18b80506901037ff5aa96951bc8a6b10869802a570fe338cd021f293919e01bb298be0102864a20e088a19b609424f2111f0 0xa1c81a9999d681e55c2a251dca88513a249852af92049a5150c040018b9c5fd906a0147067a59a00055021a601824e400271fccd15e17ad7c26c251396222ce6698bc505c8a17c0d1ee0a445fe000524d62f17ace424617f9c75ba321eb072c08239e140535f09b08a4e594814935af5888a2f0d3390772408d4ab01ee02a09e 0xc9b7f0815d5dfc6616e815d4036b10543407212e48fa4f5049b458092a58056fa0dc1f044c0840609023018599a0fc80ca29e66030a3471c7b5321184081683005e1188971407237827958aae866001586ac7c0481ccd32e226b34df30c189a46723e37301e066683f2032e661104001a6bf4b00544220434069824023065202 0x25b8d8ace85ca8ed5547b01823a0851be66cd708d2008670bc01f860de70c11100daf361d0469003b0037258f5712344b62027ba83eb9ae9069681c9800fd6af7a061612f830b083d731a8c88c882a643a80619a0004d630ed43a528c025706a41c62824ae6651bc48250cc86504c3a50e54e053f20066ae13568e04cca07926 0xde05ebb41d042878aa48760315da0e60728ef4157621cc1e4832454a6cd66c18b047f381ffe78aa4876031477aed07923982a1e6398b101ca0c966caed004f5748a7427fbd807f7490f145623b055aed0732ae5200e50a8730e18c46c9064b36576aba453aaa95caab0782b10850ef4317ae0395ef0025932dc35cb7b0011c3c 0xa3d13d81450c4ac879aee027ac29d533a5885b9ae02f4742bc4d92148daaaf56706d16247a0656616b53b98c0c02d8da1e58a28625643cd77013d614ea99d2c405eabc4b735c1d034b148015c851b44d92ce1890cacf542a0f44282ab8290b94014cd8a4683c2aa87410a66c6f9310541e6bb83ccce827aaa9563aa5885b9ae3 0x63330483000b66ab277014555813d57e827dfbc398ab3a44a6696292ae3867aa1882a2621d59e89ec025e8030c108510000411798c7ad464464415322540304c3d55abc3c530b0cd6308c400c11d040f3600693bd7ca42c52584eb8c414611022143304c3c50ed412018def0e674894c6e5630f247aa7982a1be588ab0017d5e) (l 0x3b80a284f59d0037aac754c28dbaf6842b8eca922b58a29b7409eebf4567ca601ac17a3a0853da36c8314b73da36c8ab58161623cf1ac28f2b1588731490a94d9a8ad560047cd2c624c43ab04c98ce03d789146446f40882a665644a806800130f5403f3c51d8a485622ad768399d205255c00ce18b0c9387480620a8988756e 0x1f08a850997cb1c04fb610dc23c158c14d36e9c4f13ffda007b5e5ccc70c18291f9179e02b4db200ee00e6079f1085f148b70f75a003840f3da002e1da580292c0f3e6780ad36aa12cc2cbf4b1163f8039012f1882a013c100196619e243d92a79c1740f5d849885180432e63036d54662902462422044a87aa801c019582759 0xfd0e4f81ef1f60a6be4645fc466b558731530cb1482a2049dc3620a92f91630a847e0ad4dd2e8917fe66f60540c40600984662006599d58676107ad741461918808758680418bd473023b9208014888350149372b3e051ba4001fd182928e001310aa6ac14ac1525f22c61f8b095808f84542ed87c2b091f854d582be4580ac6 0x97e210c0855717f8e49100c103018219040e001dcc07819a8c4cd63189240478ca0780c08f0300a00f01d051fbe161a448c13c10608c70039302206030aac432080100307819a8c58c5241578671bb4152581a0303cf99e2c44b733e5201492bc3dd2c03d12bc6007aa011642dc122ba98c360ac95309013ff0601155425ac42 0x57ef0535f10e62ac41bc32c54429340070b3e6783bd0dcbe80a5880c5e817e8f25318c4799118aa96274415d0e4f8056a141025e217b0b579ffe0c10304cc2c032cd53b08b1ae828dc6f1eb3d91afe0f033209640499580a800c33f983928fa86a11440508f0a80600f0a62be4f032885a478551a84de001f08d4c34a0132880 0x8a52f48c349122651423f0de2060833bcc9896110603030d2ac890b2aaf91f83ab16145ae1962a2439ee2c5220614ef53acb049e630d809807300b354d635d07fbe386c500a70f091a2ac1487e1ec2caa620a085846562a33a6380146b1829a610027cda2a611f81413858b0873890439c004db1c674b1829a012e3f02c27981 0x9963921c9d73e0188a631481b0138ccb3090a9ac6333ae83dd0a4a1c68058181e847d819e0f40070b423ec5f544455877066f1876ac0ad428254b2a9425ac4060393ae0aebe0188ac220c061797331b845961962ca5450a88180e76420a520de61a3f002bc02acc22c751214e4aba7a96325513ecf919160c19afe258a8e62ac 0xbf63a1937f43e2645de5b08fab4600cec63d8e6fb157f66bae51cc0cb2cb5450e485440c2c200764a58dc5f98c1388cb30eb54f40070b423ec5f51dc54b01662a94c018b7f40180e4bae7c0311026019661d6a9ac639012f58181bec0c8aebe82bc6ed054b420a4b40684870dda3dd020f81bec0a92c033800b8ae885fe0caa4) (l 0xda1402417871c4215f0aa1946fd250530df28c0de065ddc54c4601401803c002ff1bccccc404dea5881d00245ee8da04844180e4f0dc677081b1c00eea4340c82070030398077316319bcaac06086a30a5402fdf414e452a58d0ef5e9448b1962a0176016eb2124cf6523f0f96de26e10b29574c202d5f41545f21ea7c4b1910 0x168282302d2ee12440701c823163717c022158901f0818066a3e0495d00c7346a8c450b310f80087890c774e02564060061872384060819040e001ac6afb86c328dfa0f1f32cb4511a14a911e1501406a3d968a234295223c2a0dfa3281e1600040c06a78601401e03a0a3eaffcf05a9248bc31c94611a46070f700c28541472 0x8c3a508058dadf08864030ccc27901a670900cf1f2b2acf04b71c141d27014d02c9c6ce47ca7096558b2a1c2b00196b356145e159c8f94e12cab165438560dd2b356345e101fea30030cdc14e029a02000209289a62458531a37896b4a304000492616401e1600608a02d022230720245019cff030a5f8142b46a8c598882450 0x606d50142509802909f6386acf459f8acb43023c62b010e2ec56b52d10c56109a65b85e5967d28cc2408010c880ccf820020c00307819d9058c1271448cdb0a51ec8240808cc88004d2818702ca560b70f042a1c6f6e9655a8c3f07ca04dc14e029a074a58c18080008a8048302f3dec6343cd195804127e05846161d206009a 0x9605c1625a699ac3d5170e60f06102d28ccfa415ed52d434771a2ed44036c5c1625a699ace645c169057b611199f4941f2cb169542d24130201cc0b500d72929f65a282adb8695aea8040b4905ab421f88fb4bca5255a282ade659659f495ac5a421fd4021d762c4b41388888167ec80733f16843ed66585a97942d1762909f6 0x3a990552c14509110613840c030cc2ac32b901c6470df266d02090b5ed686c1a182700140eb800769866442c80c532b12302625a8d51030c001c67f601e06610133d0c52915482815904010a2542752f48a6078374b59218a305aa82620620200dbd4100243080cd621e69d00940104865029974127801be67164022794882fb 0xc33a1824624128b450e7d8b650e6c83ec21c09003fc03ec8c10e5b0bec466c2007b9185aebeae2e2c606785285a5701ced339833780f3080fa9097810d6f5800f0882c40c04124ac59203bd1700758ee345d948294018613e580e72446407ea1cc1e278359cf648309c21808012103fb0018802e0c9895866442c80b6b6c0846 0x2a19327d0ac93c5b6bf80a86a051a2e0e220084c08164084702260ad1428f840c003078198b6b4328b255f730b840878085ad04041c31003b69066441622388c051a0ad165b24603e4ee1220843a267180e258010110cc08f9da7f517b49111c3507996c20206460d7208b540c0818075c23322169ae408ffb10da0ab0083c0c) (l 0xd80c470c4ac181706718d651b202da0ab28f532bdda2ed44771b942d0730902b2745080711326ce01e59016d20de2140c030cc88004d2d174864a308daea0f49b3b0304a4bdb08e2b804c080096f90123336936760270831e620601840db00941ded30c94619910d0d0674e9d1008f808d94b5416462c44394ce9000408b82c4 0x234025e7153086e919db8a40425b8c91c0dbe7576d2820e16311c3060dea4315ac9ba012b4607150c29445aaac94c200940c02613e91a38aa302d2e2a0fd46b3a064416205594601147c0307819e860938b65e29e3f85b691a7e82e0ce1a8040821ec1c2c623860c0a22578d6dcab202da28f53024e468757fc13c051bfd0103 0xdb8062cf9b90fc504332c5a2ec3ed48402d195c80fa82a062466162cf181c25e86516a8b1012e1023f3c058b0328b54d0d90384d67641b83ea354f98e16b7c201858b46a9043e63858a890119840709fee018860f0332207158c02113cbe48c01370c491a11802667551ffe7564fa6a9f33d80c470c18055812a334cd0328c20 0xcac030a760f033220b12b2cf2e326e8c2055473024467201a85b8a086e03f5385ac60167d5ba9ba38c85547305a412184467201a86dc027eb7519c0276a4161acf0e1ab3d6e40291f88fb59f242665edc031016843dc92005a5f501e014808782059f8c432b30b150018667ea58c02d6b910588793ccfff0484502e980b8de19 0x49309c50e7b0b650e6c83702c009079fb043873160102ff305542a0 0 0 0) z z z)
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem replay_checked :
    (checkRange allData 44 0 (BR.at allData 0 0) = true) ∧
    (checkRange allData 44 44 (BR.at allData 26 504) = true) ∧
    (checkRange allData 42 88 (BR.at allData 53 198) = true) ∧
    (checkRange allData 52 130 (BR.at allData 77 207) = true) ∧
    (checkRange allData 30 182 (BR.at allData 104 153) = true) ∧
    (checkRange allData 31 212 (BR.at allData 131 732) = true) ∧
    (checkRange allData 5 243 (BR.at allData 159 658) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 44 0 0 0 h replay_checked.1
  have h := step 44 44 26 504 h replay_checked.2.1
  have h := step 42 88 53 198 h replay_checked.2.2.1
  have h := step 52 130 77 207 h replay_checked.2.2.2.1
  have h := step 30 182 104 153 h replay_checked.2.2.2.2.1
  have h := step 31 212 131 732 h replay_checked.2.2.2.2.2.1
  have h := step 5 243 159 658 h replay_checked.2.2.2.2.2.2
  have hlast := h 247 (by omega)
  have hzero : multiLits.get 9 247 = 0 := by decide +kernel
  rw [hzero] at hlast
  exact not_holds_empty (val g) hlast

private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))


end OMA.E107H2R1H1R1H1

open OMA.E107H2R1H1R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1]
  intro g hp hno5 _ hno6 hg0 hg1 hg2
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have hanc : Anchors g := ⟨hg0.1, hg0.2, hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2, hg2.1, hg2.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc
