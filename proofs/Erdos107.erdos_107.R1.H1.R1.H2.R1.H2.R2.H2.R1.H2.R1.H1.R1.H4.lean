import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Adapted from the bitset SubRup + mono5 certified verifier by @bajisci, commit
7414cd75797ba9e3ded0e6921083ce214e8ca907 in bajisci/open-math-agents
(merged in proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1.lean).

Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H4 (g 4 5 8 = false, g 7 10 11 = false, g 4 7 8 = false, g 7 8 11 = false).
-/

namespace OMA.E107H2R1H1R1H4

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = false ∧ g 4 5 8 = false ∧ g 7 10 11 = false ∧ g 4 7 8 = false ∧ g 7 8 11 = false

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
(n (l 0x41c508e3b45674f12da63a456845d1498234bcda3aeb356c7b9a81d0496074126972de6a4db78c49d14d8478bef0051e2e8fb9de4e5215a8eb9cda3eeb7a4cb78a85d08da3b478aa36e6b0478bde89d0d5a8eb9ad569e1a58dab9c08d1e2e17425611e2f363b4578 0x571eda62b437882c48d01478aba3ef378478abd4e921a64db89c012f37a1b425886d08dc47bcde932de695c786a11eaf358ebdac936e2b18ebd9a63aae742478ab00492f412378b115e2f412bcde006f7bd3978568ed15a014bdef0491e2d6c789a932e269172456 0x936d5e001278b571eda801234f048d1623b469a63b366845bdef8ed1e680478ab4f12d6412348b936deb1071235092f7bd172435932d5e23b459a63aaf344578ab11ef7be4db78a004922d8fbdce091e2f63b458a8ad1e293a786904af7be4cb56863efb3401bcde 0x4937bc124bef11eaf7a1b425793ade344bcdef5b5eeb0234def93faf3402bcde82d049e3d478b048d37d3a785963eaf791948254a520d87abdef63f7ab014bcde63f7a6a3a4569012f7be5db79c81d048d0724135b5ee721b427845d148c0124ef00492fe2b4357 0x414508e4cb569048d2f5afbdce571e9a42357ab4f12da93a586993f6f3a5b769a11e2f7d8fcdae00492ae2b4358048d378014bcd08d2f7802bdef93adeb445bcde004937c23578b85d08d53c4b7841c8c544578bf41d144812458b11eafbe2b436711e2afc1234bf 0x8d3bc01234e048d2f81234ef82d04944589ac0091e2d3a48594e9215a4ed7ab45cd4992978360515e2c01458b0492f364ed78b872d1e22cb4788a90da16e7bad82c84d24cb56a1162b362b43681eaf37aafbcde972da680124be11e337a4eb8cd82d048e5db7ac 0x4937847bcef93eeb793d786a5b22e698eab9c86d0d618fbeac4f12da023458b93ef3792948568a90d623e478b0052f795c78694f12de55c7b9a11e2b362b45680495e2e2db47811e2b780bcdef63efa6801234b11e37bd6d8b9c41c495a4fb8de41c90d424bcde 0x575ee7119472582c91e13a476945c90d80478bd93b5ef03567ab051e2f62a4568049e2ae4eb8ad011e2f9afbecd11633798fabce86d0de1294736571eda04569ab93f5e2e1b24780915e2e2b4578932d6260b124845c8d5a3f478b8ed226a2d478b0115e2d052413) (l 0x4a9e0e52a58694f52de21b234806f37bc1478bfa3eeb381248ab091e3782367ab63ab2758fde9c93ade301478be11e2af84589cd115a2ae4db79c93adf34014bef4f12d692948358ad1e6a4a856941c8d581234ab936d5a92a785985c8d582478be575e1b25db69c 0x115e2fa4db79a86909625eb7ad11eb3795d7b6993ad6353c586a932d5ea2b459a67eaf793c4b7a86c8de02378ab08d2fbc2478bf5b5e2724ed78a41cd055173456004af78012bef45c94da1b4235048d62e4ebacd011e2fd8fbdac93f5eac48acde815048c4579ab 0x495eae4db5bc932d5e52c586a4f1ed6519472308d5ef63d478c8ed15a8478cef05162f62b439a8ad1a696e8bcd091eaf61db4784f1e9653c4a5963af6704568bd115e3342478cd4a91ce56d78ac63ab6712c78390092f79072415004d22c4578de86d15e13a5879 0x93ae2765db79a41cd4495d7c694651c9a0cb47800537bd3c785a01162ae2cb3570048d358ebc9a4f12d592a58398ed1a2a3d468b5b5ee6a2cb378418508e4db568932d59c47adef4a5e0d60b23488a90da50712364f169a412357b4f129a64eb7ac93f9e2d5d8b6c 0x495efa4ed78d4f5e9640148ab1162b795cab695762e723f4bde8ed19ea3e478d4f121a93c4b588f5162e1b235811626ac14bcef115ef361b42674a920e42379ab0915a2c148acd04959ec1278bd936d5e82567ab0492f7a0741354a55cd81458ab004962d5d789c 0x4a9e0d8124bdf048d9ec1478cd122b7be0712364f52da64db56908de2f4248acd4e921e61cb2344e9e15a4fb7cd932d66824567b4b1e9664db59a5ba2a70234bdf095a2ac1237ab09162ad3c5b7841d148e0b1458936d5e41248be93ade2a2b437a9f6eaf22b438a 0x5b5e26824568a4a921658fadce93b5e30247abe0922b7a2cb4794f561b13c5b694a920d93a456912273798fabcd832c4901478de8ad19e8147abd86d096a0b43584f5e16a4db69c4f16daa4ed5bca3ee7392c4b6900495ec04bcef86c8d9e2b468a8b51a2e4ed8ac 0x93f9ef52c5a698f922b55e8b9d11eaf7d2c5b7886909641458bf8f92f353c4b9a4f121a53c48794f1226a8eb9ac872d1615d7c6a464dc955c789a67ef7393947568ad162a1b2357976de324db56c00937bc1479ab63ef2b82479ab04922f4245bcd091ef352a4736) (l 0x63f3a6a4ed89a11e6af42358bd932da68024bcda3b66b0047bcd051ef3507143541c51596e8d9c575e9a61b24584f521e56d7c9a93edf796d8a9c08d59ec1248bf0492af5062413091ef7a2cb47a09162fd1927368b2de6a5cb68a5ba32b68dbabc67efb364fe7ab 0x876c9e24fb7ad8a915a56d7a9c81d04da0b41288ad0d6a2cb37a008d22c457bef4f561a91a47265b9e2b4047abe115a2fa3e47ab4b12da21b427a82d08e15d7b6c051ef795d7a9c575edaa3e458b82d04e10713254f1e1668fb9cd575e1aa5eb79d465e0942489ab 0x936d6263d47ab0052af55e8a9d8f522b00234ab5762daa1b42384f121695c8b6a1226af40148bd93b62713c786a0048e2e2b456a00922f4478ace93f5ef23d456b0052f7c457bdf96dda293d4b6a4b12d641278bf872c9e02bcdef091eafe1db47a4a9215a0b124a 0x936d59c0458bd8aa115a2db8ac09162f4489ade08de2f8247bef41d144e0b2458009162d0645128b2cde507251382d09624eb58c115ef7a4fbbde81c48d61db458576b1e53c7a6993edeb82348ab63f36681458be5ba2e753c7b68011ef793d4b9a4f52de93d785c 0x6f37e8fb9ae93ade761cb25793edf393c7b694b1e0e8489acd8b5162d2c4b560048d5c234abd4a921a53c7b5604962f8145bcd11e2bbd2a385993f5efa4cb58a85d0d5a1cb2485b62eb22db4798b6cde13c4a784f531e12c487911f37bd8facde8b6d1aa4db69a 0x86c95e12947564f521a53d5a694655c9a0b415882d09e15d7b688b6d1624db5ac63ebb3401378b011e37a4fe5bda3eeb341278be0522b78147abe41c4d580134df8f91ef53d4b790516af4457abd92a15e63f45be86909a045acde8fd1eac489def5ba2eb56fabde 0x975e6ac579abd8b51a6d2c7b699355e2c0479ab972de2a2cb4588b516312c7b568b515ac0234bd004af356f8dce5bef7382458cd8b50da047bcdf4f1ed6a3d49ab4f52da12a37594b12de4237abd8b6d1e8247bdf08de334123bcd876c9e82578ab8b91e2c245bde 0x4f5e1b20b423593ad5e10715230116af63a4578011efbc0137ab5befb353c7b6a86d0a280458bf8f91eb12d3b785722e690814258f916f64ed7ac468e098489ace048d3352d786a04d5e2d09142393ee33a4eb57d82c85222cb3484b1e16a5d769b048d6f64fd5bc) (l 0x63ef6b814568b5ba2eb13c4b8a051eafc128acd5762da41378bf86895a13a475641cd15a2a85690495a2a2cb579095a6ad29785604deaf51a483608d5efa2e478d08d2afa0b234a8ae91e109271346c915d2c4b584b12de24db57c8bad1751b2435115eaf98fbe9c 0x4b1e9a4127abf57629a4458cef4b4ede52a35685ba2b361b478a8fd162e3d456a93ede321cb47993ede395d7c9a11627780234be8f5166d0714368b9163129473557a36704578ad4f11da80125bd4b16da52a78560116f361b25674e91d643569ac93ede356ebdac 0x4651cda2eb47d4f161a62cb36963f3ab55e8d7a4f56da4457ade4f161e84578ce4695c993c58790048d6c1235ab93ed6b15ebd79575e9b16f8ade93ede295d789a5be2f362d47ab4b1eda0047abf8ad15e909371282d0de0458def008d3792a386900522fc457abf 0x5b9f6713d7a6953af6b0124abf8b2d5a22d438a8b6cde8248def115a7352d4b3c11a2b342469ab8b6d1a64db59c5b632692c7a398ad226a1b237a08deaf91947358b2d2682348bf08d22f82458be41c8c591a25684b5e0e8247ade4a960d91a27360923378245bef 0x495ef65db78b4b1ed662d43578b5166e2b437997b5e722d4358579ee712c5b6a04af37c45bcdf4b12da804bcdf092f3be3d45bc8f51ef02567bd8b51a313c48565be2f382348bd8a10d156e7b9c8f515a13d7b695722da50b1234872c9284acdef12337be4fb7ac 0x5226ad5e8a9c049eaf52c587941c5094135bde0516afd5d8a6c051efbc234abf82d04d53d7b594b169a23d45ac052f37e3c456a4f52d593d4a564f5ed593c78698f516321db4694245c8e0b417886d1e69193826872d1a67eb9ad048efbe1cb49a936def23e458c 0x575ee68012358976de292c486963f367a4fbacd93ad6b61cb47a5be3b364eb568872c9e96e7a9d4f1e9a13d4a79579f6715e7a9d4b5e1b12d586c4b0ede00148be8f926ac57acde051e338145bef8f915ae3e468b8f91e312d4c6804da2f61b424a0048dee4ed5ac 0x4f62d693c8b6908de3780248be8b2d15919243546520d90947130916afd2a48794b5e8e62e47ac8b91eb509571282d15e0024bef4691cd92c4a7809163793d475a4a560d92c589a4b0eda52c3b9a4f56de61cb456051637a4eb6ad4f169e11a5826976deae1db456) (l 0x5233bc1245ab048e2f40234df048e6ad6e8b9c4f521a93d479a08de2fd3d4c684b1295a1db46a4f1e96012568b049e3350b12378b2d5a64fdbde8b6d26a2db79c4f515b01357de8b6deb22d458a8688da04568bf468a0d96e7b9d049e3792d4b39091eb391a2469 0x4b561aa0cb14a87509601378bd8f51a6c0357dfa3f673845bcef8750a2e2d489a97b5e6a2b4569008e2f53c8b5a00af37e2d478c4b0eda001269b011e3363f45bd57af5a4024bdf011ef7c48acef004af7e3d468c53af630458abd4a958e4145bdf0916f7c1258bd 0x4b129a13c4b574b531a61d42ab4b52da53c8a594a4dd592a38564a4e1592d5b684b4edea4db58c876d268145bde8f516ad8fbd9e57a31a52c3b7a41c4c992d5a6986d0d6a3d47ac82d0d693d7b9a4b0ede63e458d57a31aa0b14784251c8d5e7c9d5be33792d576a 0x876cdea5db6ac5b9f6b21cb35a4b1e1a53c4a6897adb353c4a568e9d5a64fbace5ba2a753d4a59876c95c123bde04962ae4fe8ac004d62e3f47be976da6a3e48ac5fefb352d785a8f91a6c579cde872d1a92d7a595baaf34145abe0052afa1b42684f52d712d4a69 0x4655cd93c576a42514498fbead4f121ea4eb5cd8b91634245abe45d14d96e7c9d08ef3792d78344f531a62db369465609a1db4794f169e40458be0116fbc045abf4655c8d3d589a4f56dea5ed7ab116b7be4da7ab832d1615ead79876c9621db25a63eb6793d487a 0x8b9162c0127ab11e6b780248ab464a0da2a435986d09222e459b636b2711928358b91a6c024abe46c919d09241300922fc0234bf8b2cd292d4c564b129612d4c7857631e51a27694b12de91a35688b916b62eb7ad5b9e2758fbe9d82c44921b235a8b2d16a5eb78d 0x420904d1a386941c9058238acd8b6d1693d8a6c4b5e0f13c47598b6d1f13c475a8a5d15a2cb469092b37a2cb46a115a2b4247cde091e33a2e456b8b922b61cb2794b5e4e82357bf049e3384569be5ba32752c4a694b628e4127abe4b5e0e4124abe8b91a2c456abe 0x8def362d49ab4a95ce55ebc69115a334456abd051ef7c2478ad04d162802568a4f529a61cb2564b11d641237bd82c48dd4ebd5953af6282579ab82c8de81357cd04d5eae2a44588b516b12d4a594b5295a2db4564f165aa2db45c57b35e8024abd08d6af4245abd) (l 0x8f51af13c78564f1ee696e7cad006f3be5fb6ce93ee2b93d4c56872c9613d4c59872cde15e7c9a832c5213d7c59872c8de1d478b57a2e712c8b5a571ee292c8b3a8b50e2d09473646c91a024bcdf8fd2f363f48ce4b0e1a8045bdf004da2e3f47bd00492f11b249a 0x4f2ad661b437a4b2ad652d3b584b5eda4047abd4b4ee692d7b684b4eda92d3b6915eaf352a356993faf793d4b6c04de2fa4db89a4f52df13c4b674f52d693d4b58051a6ad08142341c50981257bf93f5e311c4b780052afc57abef8f916b52c5869116b3bc7abcef 0x872c96a5eb6ad63f3a752d785c4f5e2693d489a4b55db01378ab464dc991935260495f792c3b6a8f522723e459b11e7378479abe051a73a1b4239051eb3846acde11af37a3e47ad5bab2755dac6993f96263e468d4b5a1723d469c4f62d712d8a5c8b51eb22d43ab 0x4f16e6a4eb6cd05166ad3d786982d05292d7a69115e33c145ade05162b4045bde15eaf7c579abe15e6b792d5a794f56eb13c5a684f569a13d5b9a4f56da93d5b7c4f56da13c5b688690de16f7bde4a95da58fab9e93ed77a4fb5ad4f531601267ab876c8d21cb37a 0x57671a93c46694f1e26a0cb248832c8d20cb24a1159ead2d4c594b53160024abf4b531e65fe7ab9395e2d2c5a394b1ee692c5b6841d1458457cde4b55ce92c486a4e95da40278ab011633a4eb5ac0916b793d456a4b1226a2cb3584f515e93d5c7a4f115e53c589a 0x53f79e53d6a5c4f629722d469a8b91a353d685c9b5e6ac2367de46090d62cb489092277823acde8708d20012cde8e9d5a18dac9a8bad1e22eb56c00499ed3d78594e9a164456cdf049e3be0cb278571e228128cde8b91a312c7a568a9cda22e49ab4b129663e46ad 0x97626ad8fdeae53f7ab80458de8bad5f53d576c09166ad3d796c8b6d5f12d8a3c41c94d92d573c42048d22a84790915a681279ab4b5e4f01248de5ff7af001357b4b5a0f04568de4f5a5713d475c8aa11662db36a4689ce62db3794f1e5693d795c00d22f80478ad 0x876c9e52c793a8b2cda01248df8b6ce712c593a4b228e61db35a4b529e62a45788b6cd612d48694b15ce92d5b698b10da92d5b9a4b56da92d486a4b52da92d489a4b52e692d4b594e959a52d4b568b6d5b22cb4685be2f791724258b6ce693c4569115e77d3c456a) (l 0x12478a08e26b12c68394b2ace62a4379579f1a57fbdce8b516ac0125ab41d14995ebd898b6cd5e2d48ac4b5ed592d7b59 0 0 0 0 0 0 0) z)
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x48be35787bcd2345456723481245489a013447bc247b57ab89bc9abc45bd378a348b78bd89cdcdef89ab6acd458a356724585789678a378b34ab34567abdbcef48bf2369478c2359345747bd2367689a3569124b69ac12352478147bbdef578a047b69cd9acd0124234b23568acd3467123489ac23574bcd8abcbcde578b478a 0x27893579235b24bd69ae68bc127b3479145b358b7abe4abf478d278a2379123745bc4abcabde78ac2567578d589a4bce8bde59ac2bcd234a5acd678d45be14ab48bd59cd3789236a245b148b567924561569abcd1247017b47be147824574bde578cacef8cde4bef5bcd78be8abd568a569a679a1257acde567b248b24ab0123 0x1278679c24bc234747ac57de78de0457579a58ac369a479c258945de35894bdf567867bc8bcebcdf126734bd3469367b78ad134b357a358a89ce235a345b347a2459024b1236678c0135356c25784679235839ac12ab68cd568b278b89de9abd237b68ac8ace357b256913573689045b4acd356a8abe69ad348956898ade9cde 0x7cde03561689012523ab134767ad369c359a39ad238b234c9ade39cd579c25794bcf47ad125b48ad679d467a789a3568128a68ce256a45bf78df689b78bc126946bc145869ab48bc47bf347b4adf246759ad69de0257134568ad235c257b8cef234d58bc34583478248a7acd456948cd57ad1256236c136714bdabce345978bf 0x258a78cd24cd567a679e67ac4abe2378679f36796ace368a28bc1259234e45ef8bef6abd24be458c57ac469c34cd378c6ade0247458d58ad34ac1bcd369b4ade34ad238a9def356b0235adef 0 0 0) z z z z z z z)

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


private def initPktList : List Nat := [0x4678, 0x478b, 0x47ab, 0x489b, 0x6789, 0x789b, 0x458b, 0x467b]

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
  bindOpt (addLit s (tri 4 5 8) false) fun s =>
  bindOpt (addLit s (tri 7 10 11) false) fun s =>
  bindOpt (addLit s (tri 4 7 8) false) fun s =>
  bindOpt (addLit s (tri 7 8 11) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 7 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x4102195e010148a3806 0x8f0820080865789c852 0x1c70024602882194736f184af923 0x1c61470866dc9c0d3 0x83230aa880c495b7aa7 0x11846938d08e10d54a3044aad061b8e28e00958044 0x22581c511b8226 0x8c20a0a8a302ba6d8d6b8e0860082238d) (l 0x1448c0011472be10e30b8e 0x1185c7859 0x4464116b4068c211541224 0x461144111c794700410c61938 0x9cb5c8c2e3d122d3 0x7b8f8c210cf1ad7 0x51d180028c210caf8a2 0x8c228dc7853) (l 0x57ca384300518451b8f 0x132be00875150 0x118461086008a395f 0x1185c6a305520082238e44a10ca38a3 0x48c007950 0x460e342184428f1840138e 0x8c1c680228f18421844 0x1185c7857) (l 0x22ea260861140115e1a51851838f 0x16ba2508aaa63088471a00910059 0x2180228f1851838d 0x1184c809b70c11507b71 0x450868c09c46100451c61820 0x113225718aed69857 0x8c23080208a10c9c147 0x138c28e89630939) (l 0x44e51c050d3 0x22644ae30fd857 0x4426e66cc2384441e64104358 0x5393400451c0dabd 0x1c600228e89630844 0x51c9c15e068e30048b5 0x894a3abd8c24e1b98cf 0x10960abd270114baa50) (l 0x230a26718469c320f1406e49c0450ac00a2f190 0x11478c2e3112abd 0x8bee314299108a02569842 0x22571851e30802 0x14771889401857 0x20a3a258c2e3022a26 0x438c44a51e30845 0x8c42c19106a33828832) (l 0x14d5a8ce06a6e4a399100626d1bc5f 0x51c0184471918404227 0x9c0030a851c210a6 0xc04abd 0x19100602469044 0x25c637200651cdcc5e 0x8c2895c6147 0x45b4626dd00855) (l 0x14644a00dc6009 0x2ba18c109ed71c00e2280f 0x344a519c62bc 0xa31b98843762fa26 0x222bd018038108a6 0x857a5187500e 0x4610068955e80801e519b8a26 0x2bc51822b74))
(n (l 0x23128c02230abd00603d12820 0x8c2895c6003 0x3dc722528d184012bd 0x81ce3dac2d0548510049fb00e8a82b23044e06c62853 0x38f3990186dc61 0x117c01358036ad01023269cd1c2223080c89d15201 0x23040e712a11a811b19a8c0a03201b40800da0000489dc2856 0x4708a06dc7a3001301a12461) (l 0x6d2845f44eb581015f 0x71e01c5e23028089c052aa 0x23244e0806d062 0x16b45f2bc06dc78208c089d18007 0x100091d0108ad006 0xcd0a0940c58021d0184500422b0115422a5 0x44e081282bc03717dc7c60 0x2bc0822f81b44eaf1c7230) (l 0x8c289cc1147 0x1b70074029404685646206cc7ad3 0x201b995a8be06cdb8c3 0x8be6c88d845400108db8a2 0x2323624dd0095804006c31003 0xe3dc5930270b58e615e084801ac158012568a38a6 0x15e0208be06d28231 0x1ac15e460e3c21045) (l 0x8be06d130204005691838f 0x460af01001b44d17cad200 0x1c7a3036e4da30939 0x289b722646006caf15b040e3e2e946 0x461208e3c05901 0x578898af01b0408c22fa01 0x5aa4d1131b7036080ad8d337257a21939 0x23036c4951301b28e081c70442bd17c2b053) (l 0x8d4485791e374 0x1c715b2bc0800dc5f 0xe35b9ad544a51c0383408821069813260158b380a 0x118112ad704021166a3c012dccc12d555251c69057 0x36e38ad82028e57918138 0x4e55d857 0x2340da3c00e56dc7009272578f1c60 0x56c0d82028e579c7230) (l 0x1c701b04051caf15b 0x9b1b6 0x1c701b040578ad939 0x15a2260ac57804aab 0x8c233c6eb8e2bc148022b4 0x1465788962f38c 0x15e04006cadb8e 0x2b61b40816a862) (l 0xdc61040579c7146 0xaf23628e08119227 0x4615aeae8af15a0124e421045 0x46171cb00699392bc51c100092b43095d180 0x4346fcdd51310a2b843c66a0f 0x48c51b878c2579c5ba2 0x80ad01b2bc89a30abc 0xaf4610125681001b) (l 0x1180092bd18401b8f 0x11850fb8d56a569c70e8012518218a3 0xaf0a3745185c3939 0x7c71ab5d5e15e03428c1046101200c1a0d2 0x8c200dc6b8e2bcb5c698201460244a939 0x5644c068af38d013184a30a3 0x44c0240d15e2b8af1c6146 0xaec9c855))
(n (l 0x1044a93956a00c9b9b7 0x27318513225 0x36e4d06918271a4e4629470071843e95c 0xaa5550d244d18407144 0x40452b8578a3226 0x190d2bc519c68450111845315c 0x15e00e8c25190f0d2 0x8c2080af15a) (l 0x1c60a20411840d146 0x208c2579c60a2 0x4057a30b8c 0x8c257810146 0x2bc08230b8f 0x208c257801938 0x57810461 0x9295a03678c46acf5aa5791238d) (l 0x147040008af38e 0x71641004a51 0x712e3d6a1340162001001b27257a2e95b 0x113928e57810044 0x1c780908a578299e3 0x2040578a3939 0x11315e18ad7222c5c 0x1c7b5c5a84e0af020460025130c3) (l 0x8b810804c452bc8c0ba845 0xb51ae0022bc080a395b 0x2bc08001147 0xa3225108115c7a26 0x228e801210cad0d3 0x1128022bc081c781a 0x44ae3c0d809040578a3045 0xe3d12ad404057801358) (l 0x202bc8940138f 0x201a6024218da 0x1015e44c0240d38e 0x15e0400251301a 0x102262bc28804b8f 0x1181b9ad559e568db88d036578f1939 0x1f1762bc4a028c2102028e5780db8e 0x128981015e) (l 0xb5da80d336eaa14934211a0089c82003602541460 0x1289810146 0x1181a82d706851c422b418a8996aa25 0x46080ce2da82d44604886292801211507939 0x408980481a 0x22904688e3cf1042 0x10190eb6e6a48906fb89 0x222c0671ed402288445ce2c8d042) (l 0x1289810460 0x89804820 0x22680d18404ad6 0x1b121e4d412ad5 0x11856b821272026090a6 0x230c060120856ba24 0x11856b809042a9d12803 0x5ae2311298f8c30180781305089801064) (l 0x577148f02c021574898c0146 0x46171a45d129385ae02425835 0x8c289804c06 0x1185c68025aeae9c523044c0251e0a6 0x96bc6171489804ab4 0x71829c9c865 0xe39c600244d18407a25 0x122601f185c5b8c))
(n (l 0x53939048024af1b7 0x15a12714f184db065 0x38f31f18446025 0x89804c61 0x31f1815b825 0x898048a7 0x46014ce3c220a20ae899420cf 0x4a26) (l 0x25c7460 0x71cd151080b22e008108cf146024fe95e 0x4617148841a08c14e188010090ac33c3295f 0x14e025c70a3 0x8c229c5122771c0a013025 0x38e14e33c048df 0xaf345442518510340ca29cadb46 0x4b8e) (l 0x2410461 0x578a300304002469845 0xc65182b0cf04002430a01 0x2401b59 0xa30cf04002453056 0x68b8f44e33c09947 0x24100cf 0x2410003) (l 0x4820 0x24a30ce 0xdc85804215ca22aa 0x71e844750580ae33c06835 0x5395e46002412201 0x15e46002453c61 0x2ba5085f0c78532b03b0668340bc009528a0 0xbc024a02aa) (l 0x9 0x22728c8c022aaa 0xc7a110c8e3c0d033 0x5a6899ac1b104ee3c6fc5c 0xa771eb4c32939 0x8c8018605a8560a30ce 0x387118af152a3289e1f51095c1d856001917 0x31e570ad0602b03b067916) (l 0x71f18053b58 0x29dc7b59 0x1c78a7 0x319f185c7ad7 0x19e00dc7c61 0x71e2f11800c44e50155005 0x3ae3c40a2d 0x46071ed60a223044e1642204c14433d42004) (l 0x8c07e9c394644e8c02638f400038678a2 0x4687538f0b2114028d3 0x222b8f24a28cafa237161146915d5a6038f0858 0x72d671e00c67ad3 0x8c0498698cf5ac2982ca26 0x8c0e3d6b00e08a33d69227 0x371e33d6b00e 0x371eb5867845) (l 0x2b06e4a215c006110a02aa 0x6e3c67ad6 0xdb88301c11031939 0x72d771e110db883 0x3513705748180d 0x8c0b5cae8cf71e11007147 0x38f00633cae844 0x2280e71f1816b946))
(n (l 0x1a4e3c82a2d 0x38f19e03c01939 0x8b800cdca255ae03c9fc45 0x1ee3d6b938 0x9a4e45aad46b8e3cff444 0x9c89706a03d1e35d 0x1ee3d6b802 0x5ae03dc79b7) (l 0x3dc7ad7 0x48892b50710aa062c60 0xe3c079b6 0x9c38f320b596a15c08800a30388 0x27018d6b002088641c48d2 0xb582215c004e3d69b89 0xdbad6004e3c2215c 0x13801ee3c01388) (l 0xe3c07802 0x3dc78d3 0x222a36304ff4ae00f00651907c5c 0x3576b257007a3688a00c219e3 0x1e571c7b89 0x1ee3cae359 0x8edd41ab582b88d9ae0585ac34912c5c 0x1115c7b58320600f193808803d55231) (l 0x15c01ee3c222d2 0x1c780f 0xa3a30006e3d6b044 0x184571e8c16b147 0x8c1c7845 0x38f 0x455ae51d1b227 0x8c08f0629d52b800d1313828e03cc10ce) (l 0x1180ea8d227203ca395c006a143ea0e 0x23007d0865709c8033aa03dc5a0f 0x1a416022a30 0x160228d2 0xd308a8956b947 0x22858 0x51c228d3 0x8995a00308b184a3ad5) (l 0x45 0x2d506a51c32a0f006e34ae138 0xd56a84741ee3407a24 0x8c00a0a38d2 0x29 0xa3038c 0x118001146 0xa3000e) (l 0xa30225 0x230002 0x28ee363000f 0xe356898f00606832033 0x71398c051cdb865 0x28ee3630035 0xe3630147 0xe363000e) (l 0x336e190ae224 0x460 0x14e03801b8c 0x36e03853939 0x71aa8d128131a233c13947 0x1c6ab4290a54191fc31e19110ab1 0x9c6fa1114e039c3a24 0x38018a7))
(n (l 0x495070d314c039c61b6 0x14c34c07224 0x14c8940738c 0x38d03a18c40ab1 0xe355580e1b850c6281f 0x3185f46c0386715c 0xe 0x1ac2bc568800698fd14c33826946) (l 0x580af15d06356800d19147 0x498a32b403400cdc939 0x38d 0x1ab4 0x3 0x67146 0x2ba498501b741e4e4f72b5 0x4e40da0f) (l 0x838929b6 0x225 0 0 0 0 0 0) z z z z z)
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
(n (l 0x302bfee82f07c5040440505ed2b5b87d9e18060956b9947dc28e07cad40f68520958168130281ea445518ed9ad25c2707a87f3581485e91284452d58e06a09b0a43d40f15180e77862d222084f74d0b1602179414078238288e2f908d586171808ac0e1848180b000eed581ab5ea843d1661c0a364c14394438000d4146c9b94 0x21db28c3d44e05235a108d58612445726070180089703c0740b026ff633c1a969d3582b3ee715ac32c0dde058a70c38aebd708236be335cb06b6066cb31382020fd3042905f0e22f884677883d5180a0bda70d134f61124ad60412acdc146430a24644cb979af03f461a138e61821482994930e6b80697d606222b1f55206502 0xd4070a66ac0604a0034a1b20283a6220e42000385329207e8a46b8d88e62d8774820c11c35cc217bc15de99aefac600b82204db88c2f9b02d65dc91158916ae9a275c267d6d1bdc84900824022060422b10410a603f2a6b171db1b60880081d650bae63079482402206052c148297908a50480931801808e01a80e043e656212 0x860658023121e42056c01100d15c4c0118940b26c80a0e988804afe80f4cd6402ef80d1f3390801c303815becc08a558fead6106307910a301400e4f517b5ab0a401c70d7e41e20c850b4c203e74f01620070c0f74ab298b18c64c004030ecc581281e001937e1d6c524336356b03764b0a26181a1c287700f942690053870d7 0x135ccf40242322041260107000d5c0ec1114c0388ca0434072a009c0103d0e2386d174f1006a803dca610c288042f24072a2426affbd802d54400842f082037601867181a80b000c700f8a0f4956a51144430a209c109398f00c10460fa8415050a3b68dc21455004e5e280e08c205107b3021f3907907c40d373c511a022125 0x142e9834f63dac02e9d4582418046a4424af44296067b5590826b30b98845689c6c10846290690401806616408205802083422a578e9a981d8d16f9b5460bda1061005ac88c0e106218d80305210fab5e185f142a9824a61022982684990884640626050ec278e80a408a8fff82008220d5e684451b13c5ac30b0704561215ad 0xfa2c81ea18450b8f462b5b83936a0bcbebd89890302502c9b20283a622112f068c98658247f45409b784c201f5b46d16f99a8b589d100188854418f0c0e056eb9711c8619087e33c2bd8c8356b019860b38e0c22069040180a616422a62b01008a578c23be0401d842a530f9b5468b28f6841840054193c30013d11b0765b811 0x868580064df860d8001639fc59066011c11899f700f910ca9c2d5afaa9a09c1e861a838c335e3742111d76990c82809c1e861a838c33563748eba71af2f54dd03c469415cc34dd04e4758f4a71af20e30c0201c033369c5364cff7717dc31e82720e54044d1c41e002312019e530124a018006c221955004e1e4011891c35c0b) (l 0x11899857e0d05e4c899843318255e461976e0330082206344bc124c2aef08ba30eaad6328dee83cddec913431008006010dc1b4e1011e42e8c8581cc8d6053090524110230c558b084358181b70e329936ee2b877b00b088a814ca30c9203190c020522c8f218e8c6443113717c0262ae0c1a127b6184443115443aef0712a20 0x8664b3120080098606075cc8810c0482400ad5e420c2c8ad5aca30add7af6326df0ac10047ead63138e60424c129208c6580207d4694510f88860341054cc461520ef9b523a0bc2880163e054615b262215ac32d105e651e1800b98138c104254931a32c011df0c243a840430c2d6322b04db36b03eaa408a221d0f888600783 0x22b04910c465328ef01d0e2086862010080619b816130046057ead601a34bfac7d4520894e937062cecc0a0269340c8748892570442650956430a30492b5f868ca018113ec052818112f22009288100c3d4e6008c4cca2050410220301928c814412079fcb4510f8a08420608e604e084bc04141050900698a1961e448e34125 0x30e182c0701200401c7c07100a9c5783b2364681d8af23400828bd860d106a2c84185ce645274c92830180064df8c63364e361851300864a311d310010cc1232882400e5461ea1480584c3560f01382020fd3042905f0e22f8a8c28689a7b01d202c62010371599b4e140841464a15971c0d40a246002b0206e13c07a868f30b 0xc4342c04601cdd0516270cb5500381c41208da1e09180870caa0d4120c32dc9350b402c3280a1020f00206e169f049a80f0318c406007bc464180c0c8064dfc67b192cbcc72899c822d4cc7516f08610280d40f002f6a2dce0c961060d073db0030125f0a6011c11899a984081c0b283018006413291c89a0192c326ddae0748 0xb80300b42a4a172710da12b1817001bd9cc08c00dbac81bc3ac19710b618462131d8a060b8c33d8d1c45500207804925c33c0b018750d20511908202405e6ec8d00b01a0e45c04c3b0c328551c30380185109c28bb69ba04840716e2e0008900698a1238d011092c830100306073c8090c16f03c1a80cb9590c618ca3bc1c4d4 0x89e999a8160d4c4b48007015536198028010107d4c8792c41e02c30adb60682cba4c620043d00c19a006b81734d36c005cc023899a240380922d0080092618363a0c23bcc321e0b37ca240303783dc90e1d47208e4730cc4eb1382a402f1968285c162547b8251534d0e44687b82a0163262578809c4106c046a5810e23c0c42 0xe55033904c5401827305882012c44033f53162054ea53607880c1e100672d191e15b6c44bc1cd8659e80d08bf866010431e036440aaa026292fa49c21a48ea87d6f024c60046f7092dd86464820cc020c6a508f42e29809292c550c78180262a04100b1122582618f03006cc70b212007c2d00a01971294d77005c1e097047ab) (l 0x112148148c4af184704ac4a44831c240a5809a7c4480b2a6550588303165304790288cf47f2035801201359754112314588292e34a8470c77c2b077799ae66df844cac68754849a7c4792080c01905d044588482760a516627c0591958d0e9031c06004f1e22432bc789603612094a0d1e8d7bc77daab094072c600b8a609631 0x599bc02263878c4b42522d04813a17ca58b303e220240b222241b1e32d09d313500d9862e0b13ac2a72403d710a34104c9b8a02fd48a21b448ab902cfbb012b180016590124dac027298460514a0d1e4625ebf20901620d8aa172016094890638a58900365f88905900d2c1ed823ef1832e117605a06009580413029018f988 0x5a1e305119e8fe406b0024026b2e3e6fcc405211236c1494c1894c53c65c69508e3dc47d446b7c008300892fad54050a59b119c2a62231c09684a4480be13c4f8890163c708a2914b0906f8aa053292095c7c167e6e275a24e532926f8411bd0900c44427cde01102af1188f22118b3636b1298463005c2baeb9995c4494012 0x4410c41ad6c5278e1308b71e19c8c3336dcd4078059062234e8c533320da3038010060849371a54238f71222c013123a920402208265985d2c0e0044cc6a6402495cc3453786d890250ee06a5b47b304c00428ee34a80808e0988e87001c87818a47408825c47111cb80386910e6575dc83a10ea1c991c4884aca84861980422 0x1885119b0021603ac488732985c0009cc7586628c89c0924350d147404c47312e37874b128900046e70409c6c58e645a6e1e2efa8d72e0ae122c43d08bfcd8ba1e50043e41352443994c2e02c46d9b18e618112fab80eef106b5bc65a0e41d070ce625c01051b98c5a4b8eb0e6025d2c4a426103adc47570058091012e962500 0x4d21368fb34e81a0aef1cb2101a04a004e644c84d4943ca19c8301381281e0341c5c3058a1808083eac244a2ef2c8c01709d60974f236d8221621c66c008009262569d645a180092ca24f1181c0cc8311801006054e5407300fc6211b18a254692b601412149d100446250a8106030e63ac1313168d140112851b980fec8d4d8 0x18c88e01c03fcb40782b9dd848088d4320c8b4f80028d39266dfb674180c8bbd9a066010121192011113a570ca3cc09586619669a1809d661804750f702252824049860180632f084700e01a8d389002a1ae0c5049908608680f01822305d107bc00608844bc60275ee6f702212580870c9c0940a0420383053c17c06b5ab831 0x1810e24b8cf0d45f96871ca1d0db87200e1a8148471a3251095c26eb1164c58d42009c094c6b0381a02c558f09b18309bc043b0352468a6347ac10e18a8e4080a58070561a8a940502cc90440e3036e1c84385d6290400ac351346070b30d17191c577efe4106c9348b0922700b0201d6254238fa0bae324508601382414a060) (l 0x807c84e0300940f01600e0681cb2b02c01809c872f620c017000eee363901a8306c61a05c7043f83964e04003298a01c0b0252e37c9e101841803c15cea1a4489b7c8db606601003173916a236cc83a0c06024221199eb823602352c0458df126f621028aa60ac30c40175a659c86396dc62851b260702c2e67d77191c7d031 0x4c660840563ec00c877faf080c2d8e9ad500348cc1a695c248840184d9042128050d608fa17171b1cb62003b035060b59b19661a11631a84d4943ca1381000702c5d0129e10ce40c26f0db2ac066180020782b9d4374d2242208f5c209c0acba0201bc058038180ac0b01281e3230cdb606810c6200406001937e01e082e0fe 0xc82c882d68c78b8008c62ea02472dc212aa4216c32b3a0672ea3e80b80502e25804f1e04c660840563ec04c86c7a3c0f9003e10185b1d301701d6a53c43807618b022fe1869afab069294d81e236222ee2b104060287dac2e68d395c2d02b294050210a51ac2f5d858368441661a0aefa6bc8db60661960102318c2e25804f1e 0xd583499158022b85a04ac600f6a9ae982bbe1a0c7f019d17f94c9301917792552334108e452570b4378f38661c43ec2ab4811aa85041700a3a58a4e081337e4e6161c409e8fe0ac30c06f0876740f01e46033424df2784061086c38b9c346c6196d18e7d346bc03728866010233392183098f41803c0054a365c8449523003b6 0xa5802951882bd00bce286924855b02f8d19841581704a514a240821503302b5c842d5b584eb5cccac68712b180aebd3598ff3992401bc2e25804c4a44818d4257c102c1e68b38825c098a8104260490cc29acd146aa35905c0282910a1d47112168b38825c74b4a8fa0c7736bc05140028290dad914470cc18aa9470c34d6d5f 0x214481400f59a09d20147604822a44f1c014c280fb2275c30c64ca0903804eba50b902bfc58656343b58199c4ac601401489e27313d198221b719302809ae60e24c00cbbec238aefa600980e214809865161aa9d61a298b4e964b2083c561f5a547d0290260144c14c01c42b0a62487e09804a4820900ac2f84f0262759860cf 0xcb9098228b1170883c93449e2b40900e068ce604a294482264498603392183098f48d7804044c7bd61e04a170087cb464412b05811060186c62ea005844736f8e238024c8415e70d54b012048ea43fd98064526e584c411398ac24861f0013d79c330e21f615591c019f6e326793eb7d03007ac901a0b5814c028ec1f81685ce 0x999c9282d0e57382c340868bfc95a3e9a1f5d014bb58085c3ddc5c822da7584582484b1cb0cd8376b0080301230023171761955b216330983a8bd2845d893a0a8ca2649250b4c1456033801c1960a99351720cd831cb5d028a08b60905600476b1802e023631750b8084738b52506491e6561b2e423209254a50ce45aab01206) (l 0x45fcda4561fa1300b8852ee7ac490450567883652548a01980691147d85562c014068060033928f50ab195518a361005280501905f3582644a561482a174198bd6c9a551b1a4a99648512854b3d205c35d460a700a49240f85408b0561a0a96648280660c5469aa51b57f56c8a069612806774060176610992493a0a8ca27696 0xfc8520273612b5691984e226c32e88d50a0534b01161fc49bc8d4d81974b01161fc9b04bae2bc880e231bd8a5640b8fa05276250981f0572121662b03368c4f4010db5719863da148098041e31484009e88e198db8500532380ea4e0330347b012918a4a0ae2940c874894002141d31905f05600dec9a0a8aa17ac23b57c40f3 0x69c70687e8c545142109c18e9f29a54061177f182cc563149cf33d8c2c09e9f4186037b477191c208c5177c8819804288460954c195783b60f807d41c0782b01e47f233585a8c9747e31a3238396dc3fb43751b88ea0983a0e200fde66de116254e209722ef270e318a06616002010345c6fa212c4a5d0009c967f1994e210a0 0xe70f0388e01c1955a24e500524e62aa08138c10019019d8a5c6471f4068208c442260e80a4f38783804e6102109c1bc58800c9743001723442900e1bc0990b1320840650459c4291163ac37d1bca32270458cda759ed38e08e99c5640b9c70c94eb116054710bd68507e4d6052026297b34a68032912f07b70a01e1ba9163acf 0x2b1a34281307e43da07135836d33c8520262978e5f942287020a8850527941357acac81705271f9038ae825c459ed19d4cda6715902e0a442875242f88378e0999da44a8e212670b0b122ef0380ca00b388521be9161bc92c4971380a422016dbad20004c34a8a9a24fe310e466b6e46484c55c0382b207101fe4c2108983a1 0xa3e00df3aa60ca489c80e872438b31870a0d8132aa33c8520264cac41db02adda3507c80f23f98628dd5e4ed80fa4b913296846c9c424cf591122280c3c72db8782b12b8b9e730389508e01ff9118a067e31a300971bdc1592208974e20fe1747c8d401e4df3d640b862062d2d49426380fa7abe491aa50be41c96b01be3889c 0x38971cc6bf69999bc6a03a3838abae3a471208f7ed23946f33307971588af86a6700ca44bcfe3388e25ed3335a0e212671f9256a82e82c46f1b1a35f5905204c6781512e4708e05e52e8372e70a679464e38eb0e60283a0632aa0a404d3a22400fcc655414809a245a0e20e81fc3c0cca31955052026890b61bce4bda9c19b6b 0x995503e0a88661c07f0cf0aa25c3995b06a205dc04805512f4703100a882ac3e3e59d580c7d07412771511c00f897a3a0731d671cf68dbf93099c17461502004cc678e1146de0b6373e970420441e1cc2a07404c043f096347d6833103a8e63ac8c89c1127230e333360c162548bbd3a3b8188ac9dac1e44c208f71d20fb71ca) (l 0x31636142d2026407d31c38b0a81b05233eaaa17415903c6a00f27c9c81602441302b23a19312778dd61caf276c38d3f5e2007d02a9860081a1c72c1940b3a344bc6a640269074f691da3a0731d671c0e89721976f011000cfa0a8702135794e6b1b0900e6530c99552e8146150c60a4f70552ac735c4099e650e38971d61ccc 0x47cc73b4d5e13899605ffb40b616426d2e80a0e99c89d30453081d8101f32151d5b54111626990018198701fc040030303e24b1142103e62082144e12b51eabc987a270700534b01be715107c28c4c1d0c981f05451e2381ef09c32e99f4cca14db36b0290130bdc8d40f1a815c6c029ae4b398b03a336d1e049fd536812f0ae 0x4828846d0010d52365e5fc0cc03011af70cb2404732bd80609d411262b151f1a15a628b605eff9e2ea3f5390d60040c06c4c1054151f13287c63d64f3164101aa01821535461008a440b404551f2bd1d56101901c8bdafa2cec4300ab638060e54697298368e0064060332c2c0608418c043f8183f7394bc55027145f003fdd7 0xe848481a2e04c95f07f10d09b4af1d3f98060e743b3e41d0aa3088320244fe12a340d8bf707fb9389967cc62b39d0a8f904f033f8c2f7b0da25b4080138b6413e92805027873a4a5654719f194e16ed61506613ca1ac180c71678f452851e26126ebc03c1085b0020d1fc71f3fcc83400bd18c150685188806287a9659868c61 0x31f50762881102a3961ec8386b00c0f42001815e6240118e2041040eaa15300dac26d26aa1a16cab0e99fffa9210590280a864c575f50e7412ae507d61d6220ff72d8ba1c670897b1661c5c38341950642a83a13449a4411a3a5054dcd3441101271a258383d84d70d63563b07371bfea7ccfa099a39d021b08e36b1a4d1a80e 0x118048bcc52de2035d0a182408c27413269926c8ea426243161083b7f0e184419809030516403742bc48c040740c00f03c48aaac100695145db4dd0918440101d01e0c800001678076c83008030441fee206c1c6504c8de2a35d0e23c3595009101a87f604205414da2440244521a198742695100b683d2f00a846b64c220080 0x4610bc2c20ca8378018a182410923abe8a123f52323581516a0003e1cc06c3642e82caa8c0c63a86a3529de350bde04299c1f0000e300434e8ae054c8d230cc020c6aa3fbc2b8060039607e338320ef24361d05c3e015626004000718180f348e83c8d4e078087fee1d69781dce21900430308d61821603c0f0111088bbd860e 0x6609892135286a0a543b48641a84156ef0d212cf780995c719bb12a0d8d6161a70e6b179220554d3ac89f9102c330109c23b170601092c2147012007c1b1581ab44b193e98c61804e3548a2eda6e8dc8240202471a0220b80101801e0782e01b1375f838e1a09b8000645589151600e82e1dad4a1c5af5e50159264cb8011741) (l 0x49de4860f04c0940976170041e67c123e2190162d82718002832a1c98a7c30f010f9e880c7211b8de19804048ba06344bceb5971430d02184e8ed4132779218c8d9850a1288902e1e691cb58144e9492afa0583cff42ec6e8801af44a04b4351ae4d6a28112cb0d3958f223d07c16943c1cb88dac4418e81e081162c06146f83 0xc1fe1602583006c664270460325732046979036acff703b6d5a87d6f024b0abc1cdda71018354c02144f61b8ce941b1459078247bc0142500f8d8a4806724a05d06c1f02b1cb2086ac1180a9c640004ed040cc0e42fa2842e0b52b87306c8361ab5c43200b82c97402a0a6183e3e94a320842db658ac8a369904ea7404c89614 0x7c436ac9027886a124ab004db769e99f02580004a506b524b4d9ac85494a93ac181807cd34314d5200098c002d43e0d9a1f8d92e68de322f340c42300192621aeb6c822f8d8615086d388199169ffc98d61d610bd583ffd02e332a0010062c4e4fc32b1ca3010153864d2d206641881f042018989abc6bac1560d00001a93167 0x23e703c0037c89048ee2005b188f9c802412036886a4d47f8810141f00280023c0d80d85c2fc218fc09ba8c8a0024407bb10304d4ac3072c04b08c010fd85a1f80e4050f00a35191404589c8170c892d46c8d96298d800009b4041bff20759da85b413a099028779218446226c96e22caae05c2250000e02528396b35010f9e 0x6a0d84f5118050c900a4c6003f45f45d8b53983648f0a579b06c1b28130c1c3393536a8a54b532349d293102ceef0120006a73498b3e19a07e1c62d05c4719184d94f32ae63d50000539ab2914eca4c145c436bc1620c00d117fc88161d610bc66340f328bcd2d4e28cab07ff9a7f701c2f001012062d2380d42d180dc3607a 0x4205a46a1945e699660e163090697c9bc480fc353811894a917327849c8a657d1421708f0b53983641b00001300ff4648193b2c93465124bf80d41b09ca09508591e814118648191cb268830d2c682c580688bbc417113823019c8959cd5c459dabfa12613a099028779218d42e84920b87c0a155225ac000701286a283ad9fc 0x85414ad9a4448c449a23e680000d498b3e0ff0b012c180363321381895c23069759aa6513b5c2cd7ac1600840b5cb58d23d8f93b0c90278943f0c03fc06c04a80b5050292311575986488b9e03b0a64e42681700c91e08c134c912d4150d906c000f8c1323d0b888c0e593438c0b5418b1601b40028293954fc81d601e788c00 0x3009c6e71830702626ad4e04854d4c204060da2cc93512c0fc14d5c087c961f01a8361030508108c17028d2d4cab0009b1a0364e301c27a1ccc8b918db2020f0162c021b4ff903ae72ff600676a9884e8f3349bb05e3bc90d6e052b6633c3c9f960d72d67c00a160501190284e417c1705a80023c4a6d906c7c6098a5e8e225) (l 0x7c4f54d591814dc4058020783240606d7a0c00f74145900560af1b74990040a7660780287209326dd2334ed304c5ef06024406a302371be6ac88047f86642a88ca1f973026d84880c21593210b3e13d06c35c1eb05802102d6348f63c6be4fc32b1eac650000b9629b9c50d1047c94c64a9901383817f05c59c2181180f83c0 0x4f42402eafd87300848c780d00ff7ca0e703e000009598c414c1c122ad46640a9138380dc21c04a04b59c03e085b34130698084a8818281e0018e84e1241839e83a05d4050b4145f27a94109683e09401024378050b0c222173d0021f00a0a40400aa0928bdd04015e35c0101c24f421ecaa0743cb38c5a1543817f05c59c218 0x179170398c5651a918cf1e03689a08810640749e06143b5c7399033a1c09a81521c011b50461a057c2501998c4b4951206700009c03e6a814ee20e84080a0781b5e3194610b8862401854511f08a7018c3a0304801f04c118058023220e80503c183289e33e4c6278601937e5432e28761805b23193a3999327a0ba81002726 0x28fae0bba07332014443340298000f8a0a4611c0f784e1fe65089605c003725393f0c2ff5b83805e0082c02423415c18119032a9a25177788e769577c3300851380ca61f38088020380906bd35a896140aae0489cb80d2a09410b4e00208c0b01d0810140f036bee664000cc600283781bc11b4090d8a026e526ccd09fa4f901 0x26a500a118ccb28c21747103fb5ebd8dce586543930cc0204543f0f2b56d0e4600f8c6042a3a0327056652de42615a1c841a95e28018a904e4f7022125a84b2a594ac50392003748d30057730d85c3f03908c8a00a75dd6f1fc60001302851a66619780880328080ab3c8b700012ca0c3c043e3905e2245f42196012008032ea 0xaa7a07cc98741222d8acf9c0e844da207c250dc21e00a08c0103e8e2f80400c2b5ce2b300c78186110095010b70f20bc258242d2a1a5802620e8898206ed3101280b0040040a000a0e2f70c01e072400c50dd224b04ee6d12006263905e2b2e0028a4f1981715c36170fc0e401a0c29403c78994e8724a62f0485a62ff14c000 0xaea06c2a14a296426ccd0de29e8da05d47725b019de4013c73acf9c26c3b95e40f9316960b42063c0740282306d7807b715dae007b2e9328c18006a50d4045880940103c0081861100c501081038140aae040ed7a3c8d1f261e3c312117f9f4041570744e5870010090f0e2b80000c18044cac687ca0bd6b9719b9cb0d43148b 0x60008ad96a9007564e8314cc3dcc00026398141a3dbb46a00007c14c040f005001937e199504802180450c620136be33ccbce87026a0e00a96702d16a03e6a86809ea40ee20f04080a08c06c2e0dca28d1c4ae8f1aa5800cab0e99a1a026c021599b4f96acb120c0a0530942266e0481528a85a1ca5809b43d6061f3736f527e))
(n (l 0x809132009b4610402a9028870042f33700803a0873e2b40c489c37c8e04b814d5e400f68996432318740619c12007c1304600402c1e00a322306311432082403188019528a85a1ca5809b43d6061f038008e70040482befb9a4010c03498c400c422406006005d3dc6ed0080a9c0007832b14925e281c9001ba42da488416240 0x90cc16ece0c4a03c1cb1802e048564121f0c3dcc9c1c0c00a0a6280d20ac220906400014c36170430e4020154a32b2000026716321327c8c004e10c7bc3408c20698995c089b88e8893850f97a8601207005044c48020a6959b0b8af9725eb0e8d7120009e61085f93f0e2ff0cca8146010521950c04054f9963962e0606d417 0x2d82180a59eccf90100007c14e1c5ec34029800e2800780bbcc90588ae03c04865ac4c703467d678a4bd198b26244cf1f60d61b4709dc33802a2481550520272971e2dcc3e008e0f0555718980f82a0f05cd6dfa2700f3004040006832c1de9780c5b60cc5365ee661c8639850e416570da024688081c5fccd4ad522b3f59b08 0x4218287781f232e3322066697b9946399860238081895048d83e4c02287e1824d00a6940b2050138516d52dd16d2166e40480f0640008c82491148684e79894d1d0912786b085dbf4552af179a46419b80800304324b1891fee0d0484a48d0480001013a07983680f3830cef3c500900200c24b8bdec3dcc031a1ee044308645 0x45524ed040cc0e42fa2842e15c1a04bc3335583e3e60780d2105ab3e5902a2d494b641b0000133e02d65d3d304808112fc89192c06964b0dc38be0b08cf8f55e497095a6f92704a83618a12cc00ff08c2a73180098b270298d40850e80509c218d11771819826d906404c933081000a0c32db0410fd603c00901e4592d2570eb 0x50ff0080fcf4d2c35a86a14090202820870ab9060f20780f0a503034c82e04e8f39d0690961d03c00f210c422a6ed613209767c1de4865120002601e094a0cf80002e9291351c0bca1cc64a642300917415c1b0ed6111802e2d3716a54909a84d3a1a8693760e0e0dde0428e07bc270ff0f80000095c24d532e09ba0815c254 0x7894c531b0a560001314bcf3668498b6952223e78082cd22b3e2d7e9960258899b870b052e024e65d43c01b05e4542e680a303d0d0314d62f9cd128ac0c5e473182e14b83f04d5e1c32f9162508c2a4f80d898c00061f498c46eb58c03a6839fe5c570100b102ef348d4314b8ce51a3880a01a39070125cff1c61b443526a204 0x8629860ee10a0d704393536a8a54b51b259a2ff00b3c9293a57d0f25982565598586d51e6a1002d7c1705d8007a888f2471330146afa2842e1fe1b249d25a8d939808be0439a028c0dde6868180004c6a4c59f008fe40eb0c84e8ed413277921eecd9814a5b87901ae5acf8006a0525540d330390be8a10b82d4501cc1b2775c) (l 0xe8006a016ebc8d63ace931cc140064dfe6ab9a68629ae51025c780da07e48c5b0f90e61e0c993d074258ab83a272c3846610fac462006002846080033106b0108167c12398c020000c3ca2f34b74b04f4586b705e014088649bffc81d67901acf80006d04638c4782e00118520c5a8a01b2775ac71d1de0d8cb8e739304c067 0x6904852c20682daba84dbc66790ab4e433007890d7c170cb99d6216298199038d30ccd905808079b90cc0a10b8001f580b200895d24678058469082e431d97a24a19c1d8881c80a1e5c1903383e055000584e033c1080e03204880dc28c0681e8b0c23189a583008a45afd32c04b010000a8812e3c008b68918b60361cc3c029 0x699da3a86925b5352a61945312d22581600256102627401143d0cd0180ac101c2058674863559806560ce158050a1660c18c084bce56605192845151a41890347205c2594c560a0ae5666e0541e48ea023b10a841206923a0245ac7e160f4f301568082f82e06e2430519c23a87920b0a10f33491d038224020a3374161421e6 0xbcc0583d32e1750a3085dc65e64b02402444cdc38be5138c6897ac6aeb9e416466918041cc03f0f14400241d97a24a058e300e1901e88c11d49ebf3866a348417e98864b2f042c2c8e339862004c0c84395802d4780b21a420b3d021cd02b8a3a728e307c486287ea6120121b844c10004332b80a1a23e183130010404c02eb0 0x6287fa600781592c28bcdc38bea505acb0078041762cc212c05517069dc8101c8040928c3233835028f2e18970b01c03c1081d2e662599a8ce0d434b60bd33cceb4690f40868bfa7682a0001915806acf24101c81d40476670ba2843ccd21e810d422768d215482a178f0d95800190881c153161013742ca4c85d0e2ba117716 0x265942e2c215121b0ca6a2042205a0ca010ad9e98d4141cf01058783d021b861ea28c2c50e03f0e201052115800f660340284dbcc58908f21c4cb4219a43ce4a68580033835053389e850030a0000d23a1a4955280be9cc0000260d253cf1684350a10ab7e78e4330286be0b87a424d520142880db0f51602c8a8719c58461c8 0x70ca362809adc6950106bc3cd2f018b4b8a16480474d711770b930c660b60e65d43c02f2fd83130305001820a41a68322240de33d52e2bc8f92b620be13eff65c4055386cc262670620e4030416637eb20e858003214d06a0a6c162838c481a5683486d23ccac49433851d6626093252d781726181c00802816d19488e45a0ca 0xe22a8c400c055715cd4467b10f051780050cac52309a4f01b456c1912d87c8782e038683830e8f04b8d680a24cb4e05a09c5c41d02c06336be6231003041404508c63289dfacc80d460b1300a1d2022b06f00474d735e1e69780c5a5c50b45fc2e4c31ec368918b6062384b0305001ac6318a80414a2f398119e03a0287851b) (l 0x5be1c3d30cd06010369e631154620064dfdbc0904b0dc226642c0c147103a8c96a5245897149417a240de34059fa3f8772a79173889b58c40544fd8311294d0fe19ea5c028b5a54ce102b040175a659682709c074118a787720bd3c04b9177b68918b605622c3f8203823461c0021b4ec50065c69508e2bbf31cf90581c9d58a 0xc2c88c43bcc83288b18480180937089820717dd2c18583292503254c0689967205b416a3c069082cf408cbb903a39464c7c48628786ea30a179bb0e42e0bcc332994458cadfe50552c2cbac4310051163109d59181600a3414c96753ce1a420b9eb10e9e56c2a81602f57a03a56407a1c6f30c406a7a20aa07aa21880288b19 0xae154bc89001541c3f6004189996f9accda72b1386ae048c240f003a0706d1ad0b45c44e03a08c1b5eb625c35c3f9a9ef878b2a801332d6215be0b232018980f031b8651824aa180403db05f86003cc719800688a60908ceac0551703189828cce158130f160c63019400f08fc31300a0630154321381c02101403c4f0b98980 0xf232173818919e060a00300826a517b67c30884709924ac19c3505d64e0400b01d1510400707c9b4e2b116704918481e02a00e81c1b46b4a99c21380e82306d789696c4b8bc801ec2f455120186b18580080334415ae67092018c61e06870080ebad25c270bc89503e2658949b05a2e20e8230e1a2b15c0918481e00746d0b61 0xc2c0480806870b12eabd0100763547ccc20a7a20844c076acf21603800091040c81c6f0782103a0640598107019a83c04838216154c4b70dc2e33820001e23bcc8301810fc26bc0861218312089864030962505c14603a810a0a202c1805e06bc6f548c9a0881861589205d42b502a84850e06a2ea14610ba1eb32db42d83c02 0x90e704837844c42011094f4586a702320d3a6992f70552b43f819803aba63b1414700aa7c04c907c20d7458848d851bcbc800000bf60326059e0380cd5c251d681891b481a0242b12506419cf8caa4d900032020024720690e989b8450f0a0111ae244c317d1701ccdc02028c00f1c09e01e19c721250206e4058110c32e039 0xe03296f0aa0c3e0f16e086792f3041c1878087c5e3645f55e313f4c483c4960a4121100ca6190e438884156a861182417a97d0705308108c1b5e162f407ea933a20307c0c800326fdaac9ae18186200bac3c52a86a1321faa0c0600186c8f1f80f44862cac132300509b711910880c4c0a1d971d0862a080007678d107119d78 0xf3308594982002c43591816056070194020550ce0282b0c1338a4282b38865a2981c0167a42218601970069473369c03f2506a03c00408158680673e34485070b5caf0036fd37c804a3085e3317d087798902586e06211003c32095c8c294047414fe3000a1970028891454866724a03412102c088618e61624a12681a12424a) (l 0x66250d67836909942fb3310305910141c2a566bb8fc6226e2b82cb0dc0488db01602e9f20240c0897866912e02d805889f383e81c0084c6b3d091ea9a24c2992025ba0b0550082d0c404a3f5bd4b88c16080160281e03a0daf66801937e6a2332a1e1878087e20586010124606c010b007d010066a218907c8c423302080dd1 0x128c068075844030a76519543802e2bf9a32181b011b622ed2264c488b627a5663a113008c466801c785a8d906c00004c8c01426dd02e1251e8cb454bc3fe1b49204729890b09a202a9e3d110b684a1946206420834405530c2d0833a4420b985686812d808128c40207040023ba0946c1c01602443a09104c4b01d2c4a00882 0xb322f2833c7386c24b4b53fc1489c5479a5e1a3a78981f3438f4314fc2001ce262a636810c886a60679a5e0773c3940935a8003fc7343e19a07e7484400023b8bc03042d0e3419f035e0142001104e9109a4182d0e34d95f263d515d7f18a0ed90a453b16af9e81988bff9102f2e158e09020257199f404149a9c08c4349369e 0xc65181f48cc6804621188064921a8340d85cc4b19f052c24038ad9fc021436138435002120b427a9921a6a7042b4b91898f380000f829c440503c26441b09a5741eb0015f1e34d81d3344ec0017485e01824401f26353b102e7a2f00a100088274800822393595c9063558b4ecb38d0670f931a2b90b4d214f444049f65ad4f0 0x419af276442fa525e065218b1a88d2b64cc8f2cd3169919346b5c16247598c40b9158ec31c3008063cc600038506040120722d0c9022c241a60e1e40481390cab4947967b226956c1a86c0654121e41e59540e80c117712809ed921a6b4bb86021921a609ed88094ab8082654103dc47eb7a80160b0f026016026220281e06d7 0x21806c721215918a786075d01314c3079a0192f320c060488b7dc32a80934e73941186c6e7032e5336011864a3611782969c74250f75730ca42a0e44d00c8120025525370c9c3c8dd0516550801e5b5c5782d09a1b02b9246021780009c65d208235c0585724182d0f2caa1b00c11949780d43b83226b8bc0004e32e9041168f 0xd3a0a308cf331a0a700216492b4b884a816c1cc6641b0824801eb0000981400808d3506c1994fc04c0a2dcd3100889179864910b57855b3c95701af3e346051a24fc010297121ca4192ba06c5900001302801010411c951202af887c0616c245de3d2d16880f7414590099d5b44c8b715815e9236dd04424b01000a87802800 0x6690891156b523c3641b0000130285180608190010012992a431611c82393860229d69c5429a91356250035010001225064160806e086067ff45e0316a1611a2fe190240a5a41ee9c74250042f070cee064894250044d84cb885eae11281225004046ae22ee050006e5c800d9531bac1004716bac691f86010f010fb5aea579b) (l 0x8e0c1e4887192fcff9243ba0083281e0314053c2e7e4d09887e58e49106982ca0820d21121e62301a01183824d845f858a72d4102c16b5bc61d0e43969a42f0d391dc3608bf88fbee922132e21770c527ba71d3485e077012b70894f301048808c22d6af1292d602024000a0c0cfdcb3501e036478199122a7e026050a3085c1 0x717e4d280144d21a999935804d8b690296122043cc5d5cee1c69465a6a30e3433a3b8bf20e3481a84d24cd6975f99620e0d43354d491ac62c0c08c6386b0736adcc830c0eb0589100291905a859b010d7e4d2ac200282441d0162640911200c07583cccd1ac0242c1088bbb8c04809bcc68020c4b28c2271538118b0a5752189 0x40d000820048468110864d3d5b40494aa0748586c11ad230880200c075820b9617e022a5d2a2c0f57683f02e24418b778640f8024f320b50b360370430ab108762a900f0000947183428384b90d4e0981a3c1c1dc5f808a8fc3619f3a60846900f04c0007183428326b010a7052e044486afc12046f320c1000c08cf22a05250 0xc50b28284d217e1dcae0f1067493a0a8b51b20d8000099f01f8a9c42f0182c34b5d06c06e22fe8c0680a5a25e090101222429c00ad2e11ccca80200082908dc54bf062de231c07d5700a8b51b20d8f8c000267c0ba020a91082d42cd80870c03e4d6be0220898e4acf87c0642642e92f204d43a0000515ae33c45dd18147f217 0x404ccb285409828f5247014141f0f14d20284bf2c20028244091cc41f3514701fc1387f8162cf800302592ff8bf09c66438014273107c690bab95c0ce480a5a25127ae01b066448a9f8098c843fc1e008091121e228c071d32205a75a1cb5a825f9611e41629530f8e62198701fc1546719f00002aa2119e1d88e01ecab60d43 0x180207d1f84daa001de9b2ec000db0f51a80589323308861af80b9406286398e4a2f2396009b16588a05a014010329a1213145156a432205600819484c634670507058110c35f0172800b0c3c0e47332b1a1da419c5f0392b80a0025c10e0398cce80057c425935b4814b81026068fd4d146142b00be02e5081d222c0798d5fc 0x605263000298c8a1318d6e6671c147c213028380db50c3d5f711824c5f05c32e04634782c088619a634082415f0d2082582338c16f30507d200e3a62d3e010c8561e619c0c80a1a40a1ebe0125718353801289e33508e66d0b34560ce1b4cb00a050f8080032277a6cbb00be02e50095c8abe0b0628a90d424443fa3246e11 0x809a060b030e1c99b910412850a561aa28bd058508798dc9b92b02089911022ef2c2fe8191a40a28b80a890c141b5ff717c0a1e1e0a653c0824d04403714249ca7814c88239a8aa70af65e2cad424a56003fa66c0c805014023b3a8e6a508371104e82682d030455ac0cda714534815121e55826b3acb355164d322c5a0648ac) (l 0x274c79048a09010a4e153cfe036113aa1e41c60e2762a5ab72313180014f3807c8883c04c006c1aa6490c958acc320b40c915800c0a145f3a00c5e28370040c69e61e60002219c14f73548e601600782000a9c08c820943e51429581ec83224c8ac1340c90061c3926d3b829ae0dc79879978338c16e6a3a8a4a0b0a10f31b88 0xd30c88c01c0a800ca64dbee4001deb00365938cb0190da2a4f7857014566513e842ad0a28b44d22430b1714131f1994d0b880353821118d1866705072e175004466113731cc32016be0335003c02304ca07800b2cd95cde8c82d4d6b00009c000283479de9424d9736205004213880090ab561c86b9dcaa44e43a0032707033 0xfc37d1c0379020920317ff0f67065b2705133eaabcacda066162cf8096eb34bb0d220a5ac0890f31abf809f1fa44c44060f8261088a0e190494fa43738a6684413a0e30e04d05a06091803805181804f353c0a64082904fd17d3982ec1b8410a653c1104d045dd6a4dea3c604000098141b9730f30d16a400012941843ea579b 0x3abe8288070857f990ca4c38dfac21514e1d047001c498af99c3f30f9aa006404f8c5078300f2721ecbf83421e00196c0019f3721622c97fc14b920d80e80c5a445f8b9e78cb07b09c39ebde6ae8c83bce0b1595c368198c4147a583308a8d59138e6b6c8e729190d8b00bf0100c5a267b1b01b404c55bf80751be8105800a12 0xfca6a7353e01a09c8bffe37452e09cd3f82f95000f4c22185ad20682735957b0226e673244ce94cb2022259ec36917bc3862b2c500c6cc540a1e3d3920f21ae724d1a8c9b5383180d80320bc3ebfccb30cd5200426de0c135e26e71f360c34019fe1b459505e88013a31854c12e720d938ac104c1038094e1d055f0983f80891 0x831f9af44009d18c068e4c42111ccb5434a0e0ea29d53a6a9e0d48165881e11505a355e7426bc0b4680301868c00cf61b4978b80720bc5317f0706e00786165187cce10e0e03f89d1054abe1f4b92381ae4e92530a726e81000209ec6951168d1a440207812853568c00e021ec369ada3a10447f0a62d70fe1d1407aa80cd6a0 0x266803419a75910888c8350b01811ebaa7651502241c1394190e4004d30708d09400609de86533a450a2b3d8d18c080cdb8cfaa35c47b1ea4506181e24684a003020095c0f40324cc9d544007a41c61915038588930ea21a516a8f2e9c10cac621ae0c11a68c00c9bf34c1c38df0995068d93150287825b70efacd41462cae18 0x16e9a4d80b2c40f08a82d279409a268af07800808cf0a4c0087610705a9c800f410cee9f0043faa11a68c2500c00399d5b41492bc088ac004624510c6289801a75d3ac88426683341039001e8b70e40140c8f409b7af9f1a1596c141daac9acc44800b334d697830b97f995068c83738c617a2740d0030324118b189443aea26) (l 0xf0d1654088a216613c9e08d26e14e8362c8dcf60439aa4ef1c201c9b5196026f403201494e2a58804d57c9316be836694053611cf886b4093e90a5f130930d9820982073da6803968b1a516ab461c6833d45bd42114605104d27a443293039ad5eecaa4d1a32406001937f3cad792159001e85b021764c540e5c4c2d50d28735 0x42011ca23e498305b3125b03d86525e018a0bade80b019f1c86a22317851985c0042189826390738400519a0bc085dce538a9c9140361a0c104c1033e957c53d0788d43e0087c040f00208d31384c9400688bd860e022020781342194f0a4c1005783d00441c0e049ad4fa3144654578401580f4011890023916e3d00c80c111 0xc328344111842cc2f8a00a63082f81b1646e74021ce7f474110778e100e4da93f21781b1e3f883909e0f5859b6103b0854162b541655c6fda1b0a12362a04e7c6cb0131e80502954d50ec3494fa80f5e81214cd751d201c83fab600f16e7062f16af88c8301810fce481a146582531595f32a0e703a5bcb185e88013a1661a0 0x20363c76304e475ad5b74a0909c5415089db4141bc45ba0fd506aa010c13912a9514f682ddd7836b5cbe307fbbb4bea58cff0f1ec4bfc06ca090d884e2a0a81403ec3e4a97aa5c159502d9388fa50fa481d7c4d8a60a62d2f89c26d1e8c5e8b579463d1ae4dd14e41c021f17942000693250a6a00da2df37388018c2740d0391 0x460ba1196411200639a9802054ac1042a2091189514983a83c635a9081b0c650abe249c2783d6098ec081b411202c7cdaa46c6402d29e80096caf84c06b4a8a6011048e24f405143e10a8595709f635b41aa13eabe1300f97703414733807c870fe0e04e882a55f09836600aba482ed8f06e8e278501c1000085a6a967106c58 0x50f2d8833d10b655b2212f6131080c408b54b66b0c5d444256cd018cc104c008474d383d34c09c1b106c78c2617c0d8ee2c11180981c40236356c21c2f420372b28837893b7492982c01020c235ad5be743aa1947596c6e8e27aa4a4e000fa1a0609805a2e9300c735682021b530428b5cc4e0fca805c20207100e7380394782 0x16059061b84008a9a2d839868b211de44aa8e8630d21c45907da90bbb8e10c36312106e45f0981508b656513a3c60a03618cc111d34e0f4d302706c41b1e3b28a822d962654a0d8f18744e9c16acfecc82fd96c369c08152b0418cd41c81e01e017936805070a2c09d1dd44a3901e005158350274385627dc0d051cb4d537c0c 0x3751d819906f96010061d5aa6513acc088641a4a649f059608543141e4e5901c826297837b68b038f988c2096c1cc4cdb98138212ea80d05e468f006901608c2e54a639efc4b179877d160bf0300345138212d301f34e4fe84e0f4185121fb9ac80d8a01e3c4d300dc806080a5178ec069401f394c262a424f52841405128c6) (l 0x19200314435e0b1b92b3e17ef786d081a12601206b48c174f70220a8b204aa448298a4724800c510d782c6e54521c8f18688354a22178530a8327480be61c565c2227ca58b305204432c574001a4a6a9093e088424d8a8828113c002c0d10446e09f0197d9d14ca405f30e0dc888086b5a022514944404ef5c4382f837218120 0x5f859003166023ea934e6980e82706c4680c62a5d1cc3884303ceb25081845a22fc5795630a938cb11402601c4d437385b01975cbcb8d1a0003823012511cc4346d0c403138516f021b527c0489bb5cc15da471a0220142d849f2511f18142214a3c80701ac46590448491cc4e145bc086d49f0020aec2944400a0bea79012d 0x1885c5718026283aa241237b80b37a033e056d439383104c52f08b711ca8000f971000042d839ad5e4144fc41d91b3f01c42f8a023180a0985a800e1300ad58463003b511d4a844c103f01050a62ccc381310822804c02110f202cde8112b46b89f03124c02420d114ca405f30e0440d87d69f1e3199c4242734c69c0f89814 0x120a4e4df8482c0898641d51089006b48ec822418edca8b57e0fc4a00ba4aaa7896da8f26388f0980a2f54835278c087082951446299d6a00d94eea40c9bf13b7e936c5b5ada951286c4a0a088162d6690481602586e0a95820ac5231544f013c5a83ac1c29b42d8e407805e5b4a1753c2814606f198c1881b05208be8749a06 0x4c9346803618cfc086013449b500c51a3760340c824012919300581334c69c1383628e81d0e22986e51e7042cc269651e378d06c3180401211045c432957f85307114044d13f4b17a803618c0c5c2e5b92dc52058b40201116be68dd728143120acfee091af6f543a54968727293418cd0033700cba1040c1346d1c4030691a1 0xde252c5a3d1863c1501478444f8f1a60065c0e66c450b30d35a9e1365837a50e7e0a40c7e0c06623108004001e539385b07326dd320904e5255507613c4301b1e34c04623183d737162f0340c9bfcab029403270139a00b11246c1ad4f465c4011d0d21c43ed518ab3a4c14006610687a226df43318b2242dc2187211de44aa5 0x468f103347ea9b84f17a0689c0aaa5612b00d92ae8823c4d418e2505043610c11a5040d12aaa701fa8f6415f758068d1e448570c0c320f1c00c56019a547c364411e24dc2788bba302b9de25c900345d21911f886a5043f91b01b84f15642920d12340cd1faa6e430360aaa9b8370ba4f12e48ac31c4a03f15042b1c3644114a 0x58e9f1a20908c80a85e87526e1392841b4eb898005d9c5bc60b3861b7cba00b3114032f20282dcf45da3214121827c151390ff5d71a2438a097b0bb41113e00bb3b9c30db609009830642029d6280884960b1c2033f4025e01c45142166415b89e191521f8468097e03aa2a85601b22093709e1b02bd24611092f7a02c0d14e0))
(n (l 0x80314ae8038ce01795375ac819939eb2c2fcdd5775a3c2c9063b320d13133413427901203238dfba262b920a9a6078e801d00d863011782bdcd667366585f87522c9190920d10101b437926078d8ae8006c318a9003899a77e1c47099d9dbcde9832841b46e02a13027c688112f6013b9f041f7c0185f35c2b2f6f31c176a821 0x110935a9f035491b291838deb6122226740100958284e84a153f8301b0c6022e1324e210d0e931cc31740c03a354f055d1040c8f10d05f8d41bb2495168802e8018c5917728e4e10c3908a9a1455575f127810042b1e8bd1c84412782209a0573d1aa781047612bc2001f34c69c0a3d301b00c81f3cc445a607212008d0400eb 0x4f11813438c082b085a1f490880a1ca54b1e3845984c11069c1e85e2de12a4b4c100f884d05a4c88d8227046ee9bac05df5c9c9140d0626bd18c274050040fa1d0cc86089a0285f0c61e35f8002e9147a0c11340200a0225f40e342b5100e0a87e6bd0aefb287d02319bde345222f12c50add95131002f4440f1a40940a9ad40 0x28b1f836a4f801101100568af09a15c81d51e001bb0880398f01d50ba2b06dd1047250068ba7547304015e1ffe57a0c80d64964dbb041f80134dda458067fa017081c05692389011054224b202981c1a0090caa42371bc4616c1cc321101685721e001937fbe28903222956f6b7a5bca0b927c1a8c160b35075848e501b01b8 0x4000801048e6991221d0cf06b0de4632aa0a404d12476922678358d40f80000f54ba15cf906b1f27205819e1221e292f593127707870004150b0cd2d74032a06782cf184c2cced3e181ee2a2bdc4e991dc6080330483180400a7cdf52589dc7980283c2d2c081940b13fcd09098569ee04406b4496401219038a947954879910 0x13380e2c36062f2702a708b12145450400916af54d3ce82a0b59601254201e89c2484003c140682600c00326ff230ce830088a066f03fd08022e3995018d9301809ef5844b6064545ec9f07165ea9c0c234a0e08a80880805f0224f10c2005e89d034158ab01c093c5e501b54a0ca27785705c08ca580b40b5e47c903394031a 0xb032c44004199e53080022048f9d783eb58cc448018c2742cc34784be090940356153507a416b2c02a28658882b82e04806810d544658a44f891844940f3a1205805c694900099c07162e0b02b28bb528282240940aca1205805c6e4bd8333ec22ee5a0b2f1e38405bd8ad3e3e58dce1000286052164f481507055e3135e89d0 0x25e90b0164170150200242417e0aa8b202600c04d6649c9c03d04e0d895a4c207048017a03cbe90481600451641704f252815253a0f73ecc044100121d29bad642cc2417e0aa80a6c225ecdcce2c660aeb2a011b04517a9841d289e17cd2941aae03825697a4138c20b20b827902282a0f4c4c362f430b6cfb30c5c9e054528d) (l 0xa170ed67167b2d0b1a928282158f8f042117210203844300b0121539100484c05232c318a184433a0fe3008337865742101cc1314bc623196c1cd2c4a0d8a14926476ba451748fc47160b159491ca0a0829234824296160d285905c48408009240384430290c6646010cfe3420ba0630080904c425b0523989cd31482d381f05 0x7bc084e1458da93e52084e3987706f019f05b73a0960b876b6fd3048cb2e81001751a092c12098a1f2a461101af234496409541981c1180107303fc480b8dc01f2a461137a02c1a824043d0b2782c287ca220197908101c22181486328308fc60117024034086aa232d3e60c48c22026f61c5a649f1b90431202e002aca2c05d 0xc10707a09ca80141840b82c85ea078aa2a009c1e8c220e17a81e0c81e8271c2ea00cc1ab2c8140fff1503d09f49401e1640a0af04e0f4a817818417a84c0c83fdcdc226283a5027d0505783207a03c170e2b988b93053645608fa74088157830065c12098a1001b591be6b1884d2b0cd003182cc3415020c46000a010060e633 0x200a0e8a140181a88585110c6034000ad521396d07a5e00a08f0b20b80481004c57cc2207ca2a10031820c166f464c00501839833e0f06452482810c4782e0b2798058ee09f44e21e9b20be49401e0cc2c8141d38383d05409cbc01fac4b38d3082f50086180f0641fee4e227d6c84a0141d31903d0be40f0660b8715d3a0a8b 0x6180fa35834393c4490a01f54100464528990d1d32d839a28e0c0a802cfcc422f46301a0aefb4d460c609089454645700c26cb4207ec2e3d09be28a8f35084166c06e086211c603c00054283691f714e046be00209248e6262934d4075511d44fd9149d30803b3681629aa3e62101646cb0c78508c63400c60340048239802a4 0x1e540630c884c2d20ce2f8798161e9479a841b81d0035a0da406023459aa2b38c3a7d81b8f30f3338a322b80602359628ace37a50587a128a8f3508d206e3004402a050f4603401629c000467fdc5f1896e02a0f60188386b03ac1e0f420021ad2895b47b00c515fc0be04e2115055b5007935210d694499dc6060455619ec 0x30091404f0815b4d461958d0f133f306d0844788017a1661a34ac8308c0616c74cfffd495018c52003a30c8d4e2e8189c4732d1918685380daad03300c04681e7d4f987b1440d58241c7e62117a068ccd68199f606e28a9464671e84570f3fb8a717c2842adc0c54632022f4a0b079a841b81d01c7dc5f0343845827e40058c 0x6e33c0a825afdc000098257c0440705a0c308b1813140c0468e95b9896a0f3e87d4f99d021ac1c2881ab109120222f40d0060664142f918589ea7ea6cc4b5079f40e344bfa9f301c3e67b1447e62110823c400bd034026091ab08c460882d81538a0a0fa68d31c0a84f1a80248a4af0800f4079070543701e84015e7405711ac) (l 0x6b0d801807040aa471202202c040070231185b002491cc9b54b256d02fbee8022824525784007a52a8b3de8f401050d2262a8b580da0608017a06854c26574d4a060110016955b42003d383cb00c038151d0224044358c982c00944e091ca302a0418d018c0616c20a0473095416230088340c31c9e47300b18be923ae60a10 0x6b071f9af42a08f0831888401917bbe68003415dfa16353504a03604f2c805406b0c0196220a2f94c044091186460800e0d0538118c6230b6000e3940b047300945a0a88c0f2b9a451748fc47526e02a02a18c4303b002d1938cf01c048460898465b0d2a904c0e53188809e1007309a2378ee12c5e60262105982ca08d278e8 0x5a3e4e0260b112574c18130354061660440a8333622a8ef961516626893e1000883d002f9388419622804c803cc8a2d3e0da842c10294dc00c7400ad0a454247ee2c80a611052706b7f43e64e4510356e61821bc0a5370e80060525c26702a2c80a61aa9c86b00c0540988424e13c04c52f1e84015e0568fff50c2afdf90a1b8 0x7e0cca404732860640ea4062b45eca1002a1981503e37054b590f2a3195d00c0a828dc2bdb2c50c8233c089c62801c074fb045a8d5b56f340423c43fdc1345dc162240a9f680b6a150c67c42783d68907646c22147a100f881b0e2c355390d60180a84f0665680301aa5901f0c65741997b0e2c8a7fa0cb3ea7cc9c8a1a881ab 0xc6901b1574150c63c49f8091a8150bb4373d081bd06cae151818009906f17009ea4aa25750d5bc4070ba282356ec1664012062840dea7e18c1a801d41bfaa2b38fac4a0b4d743c4a083d67ff8d86eb490e80133607a06e300d38dc34c10054b031f11e54332358110a88809e0f58649155c02456117e33c690151a818c0d9a42 0x806d0032038518656411124280125292974d60667b00186319e0541b8b201c485b8430c8477912a98c16c460619459007990da93e085823700a5018148a867164053a8c0c26414ec47703313e2ccae9a6080268b4e3701500602a04c42018b90764006026297f409a1456cf0e30e9f6042038360442c48088918c42b55c0ee2f 0xeb2a2285115d09e648558280ec70887ad44206a541248e1d1d368fc7e0d7a5d06d9f6618bf04912c3554d23d9392a39886b18e0184783319e7029c2d93728143ca602220c326f588418d12f003dac00c45dd1803808c131c8e4a520e286c3d687c326310d55329763d598840972449d0585d879ca426880a26081d30b5252681 0xa79115ff20b32bbddc4491441f8e303a24f0c70667a8c0c70a9441f8741811ea44929d5b129c4011e22a8e331f2e83450af2950492383b88574a226231cf60332dacb44203b00e685017e89272c2112889888618e146fad6f6246b8285e11e4476560000c0c57428607bcdc44bae94206ac93110e909e0a470818fc144391186) (l 0xb23303bafa0b0a440ab07740921d90a03b06c21eb5a1e861d81cd2ac99992254206b864dc03549908aff4b44b14d40b023da96043aa9cedc370140a20f62c7310b34c9953a3098490127a8cd631c03015223ecc5000a9d400c95f4e00bc2e45a0ee1320a02fd00aa9f40327005e1722d0770a232a208ba3158a40922a88cbb8b 0x74e2df1ebea0393a3bab248130a2f4984f14e2d0e698b42f1530b875a9130750c91512440ab077400f8ec8501d83610f59980211d81dd0ec8a67a6d50c64c51dd428504701c9d90074096a33a80cde1925310b40f521344193c1604215853663aa5a3d0322bd482c2b30c8a70a2714e87119a641f678137add24e60979d8ec03 0x9944fd1d061309236618bef5bc47b94983f04510a5dc79081c55d6619153e2521441505e94871086b5262c61c611242b48b69dea4501cf886b45e2e4c98169770e342963122dee486bd349d94d31030604010ae263d030951a98859d889307e1ee44510a454bb80c130110ca0880b465c168718742b9c52db9c41911f66fc083 0x8f9784cd3c00ce19a3f5706f414434ee1c2438bf2100042248280375d197e8724207a08d22398800114716883cd8fc066f9b81b2209298088325740cb844907e1301047a19b0932117148224856a20fc1144297709a20c20871aba9a620693083ecdca41916af1c8112211215a883f04510a5dc40de4527156019c759864538a 0x60af58d1d00259f8468412925c840d127030e27d749b819112e840a0039161140646ac9351184f1663a40c7d542b07bd70c7512a053dac89f63807c11f81d1570550b1a56181104206e80ad7a0c004c4e310e895401c5c1d53a32482325454c9d42c49ef4aa1c05068a172246aa542033a0108384280bf4c993c4308a1034684 0xbbe84018a8c2a4e0220131b30c5c7c2a8bb2e822c59262d10611420871a146b104c0c8f85514858061916af538f11245066d6e839e0003cdac3000d0f8a1ab5186c06e2d1f3c0084190781346ab1e12c08437e02a2b8ec028012461a10301687160267670c0e65c6a6389e1961907705f20150cc59577c34ddc0cc1107828603 0xb88fcf0681e6b53a48a0cdac0add0485800360c006e068c1811ef8dc1964ac1634820364410883d49762182cb030e27be482c2ca8c8018848181040d0b91830b2e73001cba4361654642cc0180c1721eb4361040e4a520e286c3d6823df1b80e4a520e286c57058d088eac10406c8884800a91560610c389e16000ff4d4aee31 0xeb0718b45612029f442d22a2628bc553a59971ea137cd2ec64bfd085033a4c62006620317e106ca0e568681e6c4c07702a0dde161f14d6000f19bc0c02462d8e1ac0a8131654642cc046841acb78821b85081f00918b6386b02a7247ab5d9757831f2c6e7008cdfc721eb1bd066010630c7c54db8c5d0a1608282dac1a751965) (l 0xc260ccfa21e3547a0e5148b43a4e760c440c030c8116cb2df84c03e5568998069494753f42eccd84c07141f28e495a4a4031c2c2b09f54172b30ad05a1304052079b2e40d8001c302ac87c208098c9854c19673914440980b46ab0d91d438e03eb1fa1eaf9043e1564bb1f24f9753a3108125995509675a20bc4bf25d87f27ab 0xc90e47d949091058a4157483b9650a440429322801937e7d1ca409010046b57f28856d8abb461610c418290a51cb9341ca491cf0b3521a434388c262d28835a1358ecc9ac060273f052c24106034b520c168bb08a7e8310850262aca034187d05a2548982180c7d314e9a3b871d9492b0b0d9ae497340cb62d10152915a1303c 0x70c765102a5549b3ea0517992aa941ca491cf03a3203d05995af42aaad3200803b0f4485025f16b88c4445808307003000f281412b53e87d9804cc3ec28147548409a50484c64c0233393c1d87a0133f10c063ed602304c935520e954a3b8698543251dc0910dc5d8990d74df160586f57c904428c9c0ba067510b946e681532 0x6118054c1468c4851054610261347dd20468b418a61133d009a4c030c884026474558663241b091c4ac2dd2a59c4d48818341d8fba1d500e951435a2095588187446a8c801a0407ccc22c401bc88030269482432ad58834daa29aa74430950a1ad32060019edc47ea0152fc5568200ec01d1b0b954103a23547cd9018401bca3 0x349aabd0e9938a1007635419d5f330823a850ce04205c22125162c7628c06044042d9c34c11d20cad205c4155e85a1c9c53002981c1a1cf01d50e85995ae1a6ec3498493a24c62226400378380908984609009e82894b356a698933964660a000ce4da8a66a2c630482e134acd484831020061901c36cb4204825901cc650ad8 0x560b275072a0c8a03b0fd1f84760662d6ab2558a3302104c138a053e87d46052d48940ec24f9c46609c514c1e08419d79b55824380ea8a60509c5220517830e691982714536982161c263abd135fed7cca391088884115ba6c81687288500401049804d3018006992e61034850212ae40b6c88136f76134098e5d526a7641708 0xe83e058b5188d1a772d11d8bcbb6ba2103072556202d04b43b1d8258038a18030630201e098330500403f8a041d87ed3f47018406454606022018b8b900c546660640e4a330a01e42b770b3ab0336260e36cc1c04580cf90d5bf3a9ac5ee0420a4502d69d43f496c43300c00abb0004064fca6e011a10aa3e0e1c2c060841187 0xfea1e5045a00a7ec18e7609502815e51c1ec42ba5711d85599503a50c96009609007d545468d68960601c45c81039a3b05a2b40872dae5a4144780601c5e61ba5a503c50c6601c10015bc870302311a2421f2f0b0a4cc427b81ab289f4ac830600309345dc104c65961190462a31223ca438411305310384870374b71e44156d) (l 0xece3680e33dc088fe816a5f8592bfc87c11002919b243b80109334d1272e5525f4c2805562002e6a609679b001b81a2584b48e1680720a03b1d90084998079e41d1f02e669910028fc01b551818190330a07cc14d0c70bc603300c54632252cb44b5a7e9018a8c6446580c8054e17d80734282664a5802e718045c815f904070 0x12c01f818e56c0050040b53571021334385d02d551bfe87a45707c0980c083a04b7181e1800dc0d14420a5e5a3c3b0062f33912d281e4461963304222ee340103a611944631000714215be9590769e46030b2c5a0268582c8bb40147e0030d34214241e95501653869210e1740b5546ffa1e915c14c680f841d098087e9541a 0xaad10b480143c38d3c03045dc0a018a8c662a86003ca1f1451244141650187f10cc108e1d501f08428485719c0f490741802e0d00ceb340965ca3cc636003703422fee2782008ccc04fe89794022b14e632cb2ab10015ba686ced3018115cc217008492caa7964cc8b8060ad46b01e3e6382ac9601d032aa2a30309906d44676 0xad1a768d4eaad0944700179881d013372038050a03b0ae1234096596b9be04cc2bf88c8334c060460145dc23cfa2a8a628b945671874558aa30845c1897099c4ccf5129634009409611802f51818670b62f51f61f84ab001f70bf218c3231a1f1609619ae475031aa8efd1800a03b05e013a9ab881099b4c228056c0303330b6 0x21a2fe916a1f469334ae230384908311803002515cdf02c57e7f40b516aa3e0881141315fe4f60aac4005c3507735302b3ce3334d800dc0d0018782d018216b700143508713056e1e81100601c07255e8e45ed6762f2e883a6f800af479732a2c84080161d90385a04294b4960ab117456a5b96741682c3b25b58e48191c1c 0x783960f87286b10e3941f026068f3a93d61d20b506bb33526c9ff407edc642636541669a3595c1e90f8078261465e019d1dc31060a3a93d67b23783d20301d63e1ca0d0f09ce9151f34fa264b0cc8a1d42213d7a207c7f40b516ca5aa850fd022693fc857d9a8b38620f33b8010d3449dc4f6f8340100e641611984b2c6e0686 0xa3f028bc9222ee931340d098d73308460908b89e030e2596c1ad921083a45caa4bb490916f4b90e1394ce81c22a030140f411a58858d481661d0d3848e47e06a0c456aac200282449938c166a43f30900601e5d59bcccc42004289f961ecb70e50d60a0510d41635205988484aa815d42c34ea346b711c733b833a310a310c5 0x8c41dc2e90a1a80f482401800d5070f33ae5004360ce112f0b81607e3b43ccc00dc60121226d2b6a263a7ee38a338ee91177600c0a07a1f998458d48188ae15840050488474170243cc03199b384c8010c016656b9bc8500c0423062d0324170e30e8832e1059df08697622a3a6282c42c6a40adf6982177575ba24c63b380c0) (l 0xa457370be0ab44fe2330500795020320045340b44cc4c814ca0578858006c9869f01295197760de0a0108b1a906015dac201d23cc6e5258845a06f232cba0d0300b7a2b5cd32480908d47416616757f03a812124114889eb033419018b4e1096ab11756d322a2b410b445c93310c90ee5749f8014a98719a75c200533a8ea182 0x449117f3a67065015314d331175ea4cc222a2b06012d50d29a63a085c5d0aab505c2b10a05a5fc38ec668c00d22d260380c8d569a0927e64d72605f4a41322b0c200de091221160804211ba402660a0135adabb43558b438c0856605ec222d16d5320cc0060057f0a01c6ec3a63004ce73101d364ec3e89a05300df801401811 0xf0f2ec653848b4980e3a35cff3930491521152056f8c60826391031023588e403808b01597b222eaaaede266ab238160a9221012c1ca065b46b1cb445523c02b429466b72c0b01811aa522c501d87cad2832006342078102988f2014444130a9c88bf9d338310099880f1175eaf6001215541230608006046116661f04f22644 0xc21629e47f0090f20e3cc89226c7acb481708a4442b0a9b06622bf4002209d212d4620ee20c8fdf0b90186490634c169af3f8248f595f20901708a4442b06d79c7110240100707d169fae92587681d69b0c028e9262e63427600428be220480200e2a60d4b4417eb3b0fa5d59a850ece078a0723302bd4ef301859843ea9bf80 0x1ea518268a32c04f20ca0143c95960d78d3aa1bc43501c68f0a29031160aff8c40ca00420dc904cb0b0b809341f28780395978d1e4120b60210511298806280a754afd664311ff1fe00458d85c37924153220337a8c24fba4281e518014e63085de65e65995ae091b3d21f98a5848e0c100640ce440040182302360c47a24622 0x2b6b5dda180bf86f14c4604089f20ab64b5a055aa98168b100ad5a3066d39f87900192b38d360628822b45c1588906444b0958684547b14c27cba34400404ad09a0b49d55868f6298d190f1ea20436bcfc3c804db0608d6b908290b106874d1850adf9d8311b31a0010062d2e7d0636480181c11811b659a04422e5361256911 0x41397c213628ea22114d005995ae072e1153148444fcc240383e811ad3e75732122e2c3269314c05c0b13b192366318a50215800c063340c84588c00b866385070114378b412c01c849486a889a4052c24010070b82b111040c50fcb3125601418ad09a1ea9a258aa02432a090f20120b25403f0494b41fad4c1141e0810daf0 0x8341ec099e9b27628eb442b464c080c402093e801815966212109b13401ca70796a624c3458b4268ad122daad261358106cca62903087d00368803062618041221588b195be01046046e99cc2a93950f1362681a516a9d45132c745d6796b9d3803810fcbeb4658ca4c2903081828481951e5cb480e4ca850410bf4893f55f25) (l 0x349da180038f9a64b310750ee0dc9eb2a95b11a1e5e740ed40f7168fa264b3a837113418620ee29282f4160324016dadf3ab1f1a20081f40401196656b986e9ab448bc8e2c3269310359801e4986631068006097c88c1816939d11a74a8c41dc0bd0008c4582ba41045a3f1ae030b08303242d0f2e9e072a0709a3b40c97140b 0x21951486d8012b24b23c1344360a5a2bd1901195c8c691f0d3290db07e1c68198004b1a101200811c06a2ad1da015980be0c104051b080306af81086cece2b4201f02c3850d0fc3a77605a458140032b358d6215beed10d4216ab6b7c0e058711744bd05fab5464001038422f836776006042f150385623641d8158a40c25e58 0xb3d117fd8a865412192406b8a6d83f0f54b41facf41b00084504e40c09bf540ed2d3d00cd25a1c0acc00258d02cb08e336988d0c816b6cc15008800802ac844ca1905820916601c75584803101d46322121483206c0ec4cd2108512378096b402319bc59df4c96f4053336cda000c2cb1a3d62f4073c0cc0244493519618f858 0xd17019bc770d0202d462d1e211a3bb18500a0a01a3d63588016ce2c01c0182306211c86e2320a454701ab8c0c4e80db67a2a808409101d9c378b4202c7e006024d10f0457a660111d86404657223e74e962f1a14834f9e405888009263438d5a8c09006203a8cba424290640d80843b11bc5a00507e024221807e47c5a082a06 0x14ca4465e4034aa23e6fcea144c5c505588ca3e0487cc440ec518b4782bbc0b3f05a2a26c81d54faa200e631a3d04687e29210434cb042228c28c0cb6401d54e61f558d11a3d03f101d92a3e5240db6b8a5a1ca43044d101717b9080e10a057131c80cfc0a5c344355f09d04523797c08351b22ff80b74ef84341d87e00c4097 0x40884d0343804735760502c6c016975191f2c94b8aa711f889963a2105203141920166273052182596be013aa1a1f8638063480cce8b378ee21a7c03f0c700c0a5a1a93c0fc199c420e6aec014141b1ac63478fc8110359bcb29135818800d9f809051208089ec717fd15ac4b4dd300ad0f8533300811936e096ce2c01c01839 0xf9be6d9a90308280062c6c00adf5cf331a0b90080120cc7037c22a434b107e2f84d6aa4429716bad07a99f02add31256ac8797609318c5003000d6360000ab211328b04322cc7559bc111a40240e034c1c598acb4401cc148609f000c434e8b2751f86383b3480188661bc770211a0014ea5021bb111f29254a8fc1040c5064a 0x244b4f858090f300c235de0ccc021fee6b045503859944fa00eaf72c7c20864db31a0d1018110c924b223023a4e64c14620ee1d41b889a75a54d8bea91859b58482591ac8c14620ea1dc1b9c60dc4898244eb0b0951e66c5aa6c73aacba05c0c0f30d30703f0c02088d1454b100c003028060205f0f817621a3a69e1a00388b1))
(n (l 0xd1ee80250a8629e62a0208d5bbb4300070e409ca03b3540a83a445292cea0dc2e84b2359142aa43303118402e0c59f289ae04419ecc001c1951b895075685352ebad93d6751730b037043228560181c8187c2445be698603a86e24311880b07706e166a1672c46b03012013698ce9461828c41d43b83738c1b8ab54622c20028 0x54024a768600683c422311c9a4f369dcd9aa0545d0a141d2a4b3a8620d64316522e101a0a16e93cc2304c5231388dc3d0ed00e1802084e2b2181042a02cd8e6a4674a302212a038182c2188b392968f74cc00e1c813902452d127dcb80b0b8f33401d58f8410c9b66341b289c060303221289840211d4424408d0988b0967252 0xc01c0c884f94ac0ba6fc2f01563b0a658193302e8ac37e0ec2f07ca92815653292c80254831dc1800412c90f4548660170933cc0237117f089a61804946022ac1c064217d007563e104326341f21188c2cf8256b8e4827140b66032e26b23a81706e1142b00c0ba2b0df8c80bc5e83e505594aa4b2009a60d6db0e30084dbd48 0x58bd03b020354e88c822ff030f41701a63b044136a964adaeb51269e80cc0c00bec6844c0680823910d2dc3a67ff83828bdc44672f446a8c80f21c28a96209403048b0b02b0ac3e000c9bf64d260a0fcfa320d637c81c06362338210fbe76b0c230052049062cc42188d6060390450ea4f58446e285d6ceb14559543cb12941 0x4c442a8439006bb26107e8082ac9d8b412b8b3d108b58e99ffe0e0d05810b9133280d98140184dba688b001bcc07935722997a25e86a8c824140828689aa74c761a60e024406116118883fdfae42dedd74086e54104111131335c501ad583acbf326b00d066963551d53837a0f9e0b89e0c21e1085102ba46bb71cb0f61ac975 0x62c1333457b147c2b71451a3442d141c1f608003815b8b9b34c630604dfa78b4d68788d9320c32c063e08484609c0f44134b22169da0d05d484569e2075556e0050778210ae1094b90a036603068724fb055ba10b06001bf6aa41d8c58fd1c0610ebd066a5470c560aa2a652a1d43de808559589178439115e3c2063fb21043 0x107dfa706280ec22bfd90935850f08821a6d004440ca500e0bc1a2b0217226615fc063c2560181244420034991560769700604913f4545d6e766a584b4b4020ff64041764a6aed0495767ab59030680a03b05e1d3570999a2a762dc5e59c8a203304001c0adf3a2dc9ae0769fa2ac007d6452c038344501d8169030085da0bc0 0x2d605d8c1a1c08578a8803c1003421606d7803b3e811ae63a3f68922ed3405ec03438e503743ca1c805088064910cd111f70c0c04b2f099881e146e4af031119be23c4801eb964180c08f668265a84a8aa050e50402a29440bad3c0cc7d82000e031b0295a495801ab2a50c48d22c80849915807695601a96e2e09692c2d0470) (l 0x2bc9ec46986fbec0052238b915c5a89157638026c0c755a25c5c358513a788180e0bc1a4b021330afd0b5312fe1c719bb04f06a13052629c0b490e4c8b708709a0b490b41c0da73b07c2bcbb6ba205d61d06a4b98801a1fa676e9339113b1f8746e16cd8c4f071f6cbb55d305a1c685a4f06a2dc1f090e5b58805704d1b22d24 0x1087844115c0a072bd4e062e08e053b864ec8c33bc3958a0571a9825934ed02c00326fede0600256c088d341a4a47068624a2f0710213330c02e641340c96e07947616d47c2bcba7853003ca28a047440bad3c585b26fb04001c9e9076a9c1e58706cda685a3f43b0ae09a017bed02c0030c801e581da998fd0501d8e5933254 0x688050058b0060018440a7a8140ae14c4d007e45c358b9bc5a443c280ea31916aa015385ad68735d815c5a6664a5c5c6705c272bf51e212e40b204b75001628115ff90119860038380810d020e04165944e04a238b539a6ab969a1330afc02347ea6d980c45dc3391f08a0ec11c3d803cb510a072b619a98d0e102b4922c9580 0x93d2720bac7c0601f8c9c664470683a04b22839a8707d85562000e6a66d6c02330f01a068488229196983f062706501f6155a0e80af5336b04b1a0c0263085dfb4282a4395e2c29011aab14103a5704d3b438000fbc0e6b094252e44cd6af810420a02e60178a7822b7d900a4d8f908b6d1da003ace13152747a8140ae09a7 0x828bed66c406360c11e1665028a6b6b25a9c01da86b97b1b664180c0382100578237c5b0899f4021598c0a16061568cca0787b09300e4010b300d92067bd4c93bc5a00081f43750582cd37ccf199c5000801847bb5dd2310a83fe310920083b95dc23295302c166bcacda0c08e40f864c13f1158330b30d007032c3c1f591c0c 0xc1540616196656bc5ee01b941f01d0880443c0a6a59afe80f4cd72f08040d1e45df3be5480f61b48bdcdb5ea899639170746491f31fd0bc5206105615be0109b748b0ca4ce4df019580dedf33c1ba8d6140a162e3040fa333100090630085138ae808db0821d4ace8ef02c661092050100e50b26c8308940804116590fac2808 0x357c117f8bbbb6b2ebb0b100195f510c5e53947b0dd23ae9c53cee14703e56a03c4142d35c92d3f3026e94702c0402b0f9810419e13250531a3308b18ac2cc5351811ec991141ca07880823484da3250a40563105400806151d05d759c109c437c5b0da2200e83e9417919380df650f8581895a300874328091811d58f838143 0xbf5ca17948e2d021c9698701a53c0dd2d49707282982f11e156a43a4708524392d0be1c416936c8385609ba475d8c16921c64c22e641848daf09569480be501411e2d5c276a02553210e1a8bb66b49709c3ce510d60f164a0c243a11c10e90a48725a04a82817c4780409442d2d581c09af0bb66560c18a675b88e4200326fc5) (l 0xe2a28000f01a002198c4acc188020d003a2084df16c2267d008440369c12160635328113ab1810f858870a83488a5100e0000aac4000ce31b348cc5450f01a0431880100c9bf50c0201c14804a0409450f03801c9925143300a0aa23ca0b1d0952b457809c47db8c9b100e82510e286b6e03a85222601352d1e1665779c826df 0x2f31301a04345fe403660ea2b7ca750484c244bc0220111f18803381c04c5ef1190603072022a3c179081d8128a2300041d06050063343507207c21c50d09881a4b001d489820620e962528806588037537ccf06b02c5c6081f4024620cc1c439460b6f9c007c1101c819e08df02c36c7c8fa03002444bef3b0ca2fccd6200d 0xf00a69386a5eb01c03a783a983188a9a24ed9944e203a3078490700ac01bd3c1661a05650481c1814984598ac1c06a01e245f46930920e00788f0684040945199a80502611e0e0078342075306513806318c0a59f8489d5311b0782b1821c9681ba079e83704381c08f288000b994507003cbccae72b8fea8094428a1b40780 0x172f39420deab3862382181e194194978b8172404ec8048338e417838046082e0d0a55160042064265e1a320e6026603002f8012490d09e2330e004058024c853ba489425c47f164180c009046840f0701440204a2351081d878890e78691c5a0968aa34a0400dd2d4a1c0242880801e146a210639f05101a146a01ad486840f 0x548194238558b70722e0105c0ad811fc1e1c0682f0a655b953c45d15a82775592c10a41c25a03ef5568e08617c650710582128a6086aa20064dfa65be000c0c2f0893865d4416001962a66a9460038042bbc12d1ae44cc4301d5597d4ca2f6cc830813022ff08d06030a3e2a201071b8253f031d238a196825822aa3810c6516 0x1f859b90432882e06150781020090fcb79b07a991c118b91332b9ea20b000cb1528865a0e01da7e88e1941c410d0b000d6e0341784db90291c3f40290768484a8f95400c0c2f066a947199e425d7725e61e323c61f17330882ace188e086255ab82994180663304412ea31cb4b405311c110a585b0ad7443286470f19014881 0x79084c0940908e144e04ef5c4b49611c06417ead003c0494a11c10c1c169910bc8438f609e2924052e516b24a55b097356babc1330ad4ab11c10c55fe0617861110c5cd000e8aa9617174a0b2024118b913301d468710cdc020285e23d280d0580fca8f183f61e400242e07e5238c1b8aeb9a218e565e2060769fa2385cd0148 0x33abcbc840525d14bc6512b00a4ba2979170da14ee1d6b807250c01d401fe512c008794d7543fad088f01215df0303302083db02c00842604a2f047172266d9ae491e078d806522845cc008a1730c8b002109c0c6cc0945e08e08c4cc075185d867f5a34bc758022e2e8a28194749b00322c008426d981288323823133001fd8) (l 0xc5148b605f1765e5af294c48da47c320d1016415a96b66009d981bd1945408230a2b3ecd002090007c58c401038bfd9cbc008b9844d205281c8946145410f0081f462001820048265b28de86346519820862008003e4a81101497440bec784b810056f0ca0781c979bf0299c32561b4651170ca4bc1814cc2b54a88b88028a08 0x795c148e24d30620e800e6384c0a258b380900945f5905204c9cfc6016b33b8c8e00400b10818ad9826d60061bea0a5e566d23e6202906aa2e15be001eb01d2db60663a081556805a2802929811c7d089f9881acca17c68e8a3805410f0081f466801825501ecb60a405615befb38619495804a65015f831ed823e1f880d1ec0 0x4bfaca4404749170d01b4f202c0c04380de6148c04500329d04c45084202580291203d0766117fa0bcf44ea3f0cd6d83ce5a4222cde4f8870bb2178382035010165e61d060c900d102619036b84985159f369241dc00411888f80deb40024a9908a09183040030020914a040d58297959c48d61bc1550663a083560fcd43f228 0x90414f05eaac50d106c59c740057852e40bc5dd420760d10c85b2a84450b306506f567104015e143991f840160c29d7a885e2eca5e225cfc2f8acbacc658616131080240401138260503310aa46680101201088652207ad981c9fd7e9a4697a48d02ccdb00505801084c095e8a8006020481923899ce6030120130c22891f523 0xa02e1300980cfc00e2bc4e14346382c3250acb875958021499f48800182024822a88bce7d1a4c248010620114a873e0a5a584011f83d9142225b29764f52cc1300986f1a84e7180030480408427001a3c4c700a7d64c90f54d1282d2e4c415009292c2d07eb3004530a0f0260132738c0040fa0200c806290480482acf844429 0x9558b01d04c0b2b104d7d752b01254ba9483124d0e8a10400179898acb90ec07451e038de049484174008a95aee12ce04c1582f1240e44c049045419704c0a3340cd521300b8852ee7ac4902ca649601247ac0b84c0265b49537d01c56882b48450564509c8683ae34c26081a6853d234521a02da56968d14818053d05883d49 0x932206d63e1d03ec4c1922df56f2b75267b62102ee9d20e4801b60c0539824317b7157585bb72bbce563c5d1447881af4b82d22580fb54bb6d16ea544acc90d82860e44c1d4140027024005a100e9d24e789c588402f159736bd4e20026a90c20a295be05103d48010207d00326fd932484432415cd14331e808a4c828045629 0x755601340249cc06020ecca218b91aa5e18314804e2c905944ff6c12a324206bd2e860e444bdb1d7152e537b5206217143520105006816857023014e619b0105aea09a343ecc036f2b755b8adf499d75aeeb244ac78ba2892130595ed8f4108393748a900a024081f4b01696fc22000c288640218f82010924d2c10556522eeb) (l 0x8a2b3ed82844fc450e828a248330501fd5173d0404b012b1d441895f5e40064e0172140019696783cc6293e3014f93f652d89d44ac8315aab004048b9e408afc2031d24e65104be401b40cc1200404088fb278c0cc6d4a1992254206a807b0a0b47778449605117e96d81685b63c8225df8340a966027b51b40ca06012d49810 0x50bc3b85a1ff0c4532a481b4f58170635d7124058ac05a5cc6777c2430059a34250019b43d8a7a8096966f0700ac5209a0adf54c460a4f20002447a92460c1202431f088e410185020c2b8bed9bb881a14228592ab4ce8a0e0331323c2500532282c098418a563a857d00c9c02e4871697e810454fa3fd17ea66380958f168f2 0x38800379a4c2811a1cc416490c46810a7b88ff5243ae0f8a006d15242400a4817b65e1f642f103699d72721feaa051410ae1ad481a0e8d260e0c4c920ac2b7c02413108024048269a08f5ecd83f6d604aebf694a8eb86f0704e4158a41637cb1f07fac18e80ad744b6c14227e1b42608a013808862311382c206d2ea86d00644 0x48d1d26310740068106142e0f2acdaf7d42815506799b308974df33c05c7d0011be12e9f21e299c5d0369ef23590a05555902e066fa002384e0507411eabaa24881061511f44c723e2801108910e8b28e02ea11aaa21054f757258bfb359c833c37c7106da4283f2b0ee1492343158130fac52210008898e41330a0418514bee 0xf7471023a1d2681806210452f0a1c4740e83ba55992270284017b40b1bc5a94af021076403043ecc862380ca05f36daea08e2d03a41c80505e0f4aa50a278836b5cc22794cbc75213040ee05a9343a4c3c540c032e14022907b4098aa84f43100a0e823d442da65c48bc52804726340830a293ad86f84ba0cda64e62b1ec24c2 0xb932ab36b491a9ba03485115f4ea08625580a806572a048f96e01726b89f10802cdae4b706945e14bc068100be20890c3a4045198a19f025e12b4ae445ba2215c68124f20497e023616682801d996407d9a00681030200e87553980c0c5cbc26729808ae2c282281c169ab2e2d6192c00422002037021079569f04c529158c25 0x8921c9c02e42998720a2288b00d29017c1784983ca88f978b2b110b9a782782fa10c7243e0715401520655a550902419548b3aa007f20e5758d0f440d497319be005f0a500790ae5eb0812281a9ae854ca27acd0b5960d0805729096248740690a203caacff261010c3a40c7c42092127242203921f0f3a1c51a00812910c204 0x400c430094404dc88b371a1c15c58502791640a8a984407de95e049880d223f894e61d0184a6218088a278844c07488f9b5c05e8659111716140b20541d90ee91c18e8cc50097840d093008d5c741dd2ac1d92382dd2a5b84e30ee8616460d8ea94016001d458018b57944c09e20dae7307946670f543281ba839510c47104a5) (l 0xc5514d454bce198990032bc5914760500aac740b0008a631ab3f91770a28151074668188ec15318d06f0204507e155980d4ca200ca380083400a042043565ca626c2880560400bd80cb39825fe992c370e2fcc6a108bd340063960c64205b89198c0cc84d30a00a751042c624c64b2ae41f5a892ac2188e0b74a97650b654987 0x1a4c00afcdc0a769a0ce0509b727140442d658066f040211a3fd3258e2fba45270186164d0425502841a824040112e819281a99804505970ce42457504320d4fd25b114416472a7504311c1259549415c528f505d0640241818b05c7842382c098560c02ccb5301482a964c842152989b0a2010a882c35322b5ab1d10f094004 0x86091fe1742e5180348512b146601a4f8c602f0120c80a10e159722bf91155940531328219ea1df40970bbeb835564be34e1c1a813ae0127c00ca11c0c49f84ab1fa14cee161565e17226601600fcf8c600906400a8884956117e500c8bc3807e51ca8165841d43f42188e2e6409782db54f700405c899c65918e38028144d4c 0x5087282879386044862afe0d2604a621649aa417888fb802f0fd11c610439046e65f2a0682f20a0b02714f262cef1b0260025e22028108b60219444252e44cc025017308130370140190140b20240280c043288012e8600a202410ca0108a0c0587a85584311c3281ab9f0420b20506801d043288116600120fc54d085092a83 0xe410b083c8c7110142d8108498d91a1f422e63338a69a11412410c12717cd44275dc01004644ca190090d2d1a498e81a12639500153e64442650956430124100074e90c38b03116b2c009c6454c2a534171e207b467ad4416001937e03a7483104dc57a882c0a0084030cd55c0e88632838821a271458006b12825414a4063a6 0x7e0b98c5bb38930067d28c23e7360204d404d05482e5a82b08128e0104d8530630604a003028a42388ad20870b8f60a05f421411845395ce94d4dd21e404e170941584086d78060d24a6fc35552644dbc142f0a72b9d29a9ba1842284a05e0829ec05584ae7901af8a1a492153eaf9d01e99ae905463fa9586116341068ace59 0x431037beca140e0248b215330c00f289e531182f1d2acbaa424d0812c04c120205abc0442d689a23e580dc06430740c26c214add09ba0407ccc24d80a94281c0a98c60c2d424c60c920864a003089e603590a16e84dd02a41f2ee1472d42a5e101f3309353ea4961fe1802b5d0205c2b0042140501c169a6c2980c094014bab 0x9f24bb3065f8553e122a63921c54a4fbd2ec0b0b1ab90360f3033ede2958344307902620822081945e3e1badf15217401243a0df0240d214cf018720a5200685f10c04c5cc7274649184184fb97da8744492927802998701a17c430e1026033f3f284136a1a3c1a4f8430ee026308309f62fad53ab5c17c7097e01a1e890a1a) (l 0xda1d16e00805f10c384099398cceb2092186cb0be4333f35a510457161009e21809884046000e150b20505906184c4204f044145e21043528b9a082e54c8132acc7e482c1e6bb000ff49290b2044a1010c04c0a8592d335d2ec7abe49f8a9c0457ba0490840a2718f6ba0fe105887be0481a4567c22e5304d0a1a00988601a7e 0x72a0e469056508bf84eda0a038276958c575594341471ba1a04297700858cfdd475a9ee272a347e122c203e6610080744496656b8be96434c2d90663111330c43565c26062e2d7fb277524c248007a8087968681d2601ab4bf54c2270011b2790e08281640a971682227818fbe6430c21f858cb34c99529e5d19bc610613f452 0xa95a3141937fca7095187eb3205207e2d2e5c200bd0888bbb43c8e9449eb94696601046f844c482b3e9a1140ccfe992c0406e03200385cacc2b470909012157040409804c5d92b29481615a2ce9665a22e947f21a92ec7abb29d6066f388a0245879872a0e469056090a040982ce9664bb3445d28fe4f56352b29d600822c448 0x597460440508b0421822e60509b7c69fe28c82f1f2692f40cd70320515b062871cbc621fda800223130a169ad3e1567a2e842187aa88c10dd2517d94800da580813501356a28e2042500181408d980a0042d3419c24227fd2380d40a24ff2740fc0485caeecc69596c420640d37e19029005088524c2953512c4e8328810081e 0x920e40d7a100acc01664b0560a6080dc06559f2e8092121483216700acc06f844c482d0139ffa731ff2608520640249f00d02001880a007180de4380a0040707fa95c49564324acf55450ee17311821ab2e112903202816454c3f4270404ad0e227c992dea5180a16c0843044d85301800661a5c109c7318d0a6524068232179 0x893826bc3429a3450080dc0640c7815074b08000b525914000e3a85024089322f012fbd81410fc028811144d44b13a00820ce7903000031d49a9691021140288a1fe0104b03f17319bebb45120e9525a20b08465b502e8091085092b645ca228c1874a14525da4449c115aa0e1adea6c3fc9d03f092144e170f3f4c7c22c1206 0x609aa11bb8b20c2001334c49861ce70f18310b8c0b574d213af05b23eb68f13a4c9400664a804428988da42a504972a77d2d0068102743fcb485e24a0fce281565602e0a68a1a14c1826bc12c0406e1281643414283a6600641746a02100221a68248091d14003c07a8c92b19adf358f00184300ff3ba42817838002a9a68248 0x67d064971e0368918b61161fc82112035d12e91620cbb825c06770cbda619d1c54de200cbb003e98cfe3e41f8601c04972ca0742cd161fc529325a143ed04ca4c4e5e4c52f0e566841bda63d802bb51fb06200621709944b71369c6315801031cca5048a523190ad400d8d748b019dd029db4ed25757f8b191a0541001745682) (l 0xc021118a66f3c80fe294bac325bd5a144a11f69e15a184c13942e527dc019dfe8459432781233f422c1580154fdb47205b07f14a4c968512847da785686272a0617293419eea405a23146242601a64560044e50b8560daf6611fc970df24ad4d84e09518a675aa6961245a4300b562829cb10b229cf04e54c8e813953331fac2 0x2b7160cf40a23f92e35a2704a9596a82a843c4b00218a785952b71d6441005656b95813d463361412b41ea055dd6851509939e308c03a3126d78c400b00c29da86111090553310b940138011a504772b8eb22584d9463b6270d684221e045f2e3c2c50535d40339ad08c07f1621581d001ef878b0486472a19485aa6528b818 0xb11500b877125600dc6728645251186d288462515ce643055b07f17a5471b459c1414635d53065963100b453286452495885ea7f17a4b628e3682950033120a612d63f1da0ba833971002f5e47c8de11aff0b23d5b7709f69727eb64b568deafd815759051509800ad752e710989ea31bd85d50168b2d3643c299e164a003762 0xf600b4112a14037a819141148bb15d6894015b9cb76061254c525d59860c2f931d03180584402c1d0862a6d78a68fe35035977c3c5c602f9128760282d583a012617c9dc75929a2585a0f502ac9804cc61398e88c00900b0c540cf007654c52500c6300b05067148e4b349198 0 0 0 0))
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem replay_checked :
    (checkRange allData 54 0 (BR.at allData 0 0) = true) ∧
    (checkRange allData 35 54 (BR.at allData 27 152) = true) ∧
    (checkRange allData 46 89 (BR.at allData 54 549) = true) ∧
    (checkRange allData 28 135 (BR.at allData 75 716) = true) ∧
    (checkRange allData 34 163 (BR.at allData 102 321) = true) ∧
    (checkRange allData 35 197 (BR.at allData 125 582) = true) ∧
    (checkRange allData 23 232 (BR.at allData 150 319) = true) ∧
    (checkRange allData 35 255 (BR.at allData 178 49) = true) ∧
    (checkRange allData 31 290 (BR.at allData 204 770) = true) ∧
    (checkRange allData 18 321 (BR.at allData 232 272) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 54 0 0 0 h replay_checked.1
  have h := step 35 54 27 152 h replay_checked.2.1
  have h := step 46 89 54 549 h replay_checked.2.2.1
  have h := step 28 135 75 716 h replay_checked.2.2.2.1
  have h := step 34 163 102 321 h replay_checked.2.2.2.2.1
  have h := step 35 197 125 582 h replay_checked.2.2.2.2.2.1
  have h := step 23 232 150 319 h replay_checked.2.2.2.2.2.2.1
  have h := step 35 255 178 49 h replay_checked.2.2.2.2.2.2.2.1
  have h := step 31 290 204 770 h replay_checked.2.2.2.2.2.2.2.2.1
  have h := step 18 321 232 272 h replay_checked.2.2.2.2.2.2.2.2.2
  have hlast := h 338 (by omega)
  have hzero : multiLits.get 9 338 = 0 := by decide +kernel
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


end OMA.E107H2R1H1R1H4

open OMA.E107H2R1H1R1H4 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H4 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H4]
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
  have hanc : Anchors g := ⟨hg0.1, hg0.2, hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2, hg2.1, hg2.2.1, hg2.2.2.1, hg2.2.2.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc
