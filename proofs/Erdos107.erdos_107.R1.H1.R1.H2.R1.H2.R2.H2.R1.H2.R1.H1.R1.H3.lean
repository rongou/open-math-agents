import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Adapted from the bitset SubRup + mono5 certified verifier by @bajisci, commit
7414cd75797ba9e3ded0e6921083ce214e8ca907 in bajisci/open-math-agents
(merged in proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1.lean).

Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H3 (g 4 5 8 = false, g 7 10 11 = false, g 4 7 8 = true).
-/

namespace OMA.E107H2R1H1R1H3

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = false ∧ g 4 5 8 = false ∧ g 7 10 11 = false ∧ g 4 7 8 = true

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
(n (l 0x861c8d012347ba3ae7360871240049fbc234567a3aeb364b758a92dda6a8db9ac529e1a40127de08d1ef412346781c48d12978454a5e0d82347ef529e1592978348a1cd195a786992dd66a4b7568529e1642347ab929d5a22873454a5e0d42347de8a1cd59497856 0x48d59d6b789a0048d1d19782509e2f3478bcde935da7012347e41848d218725656de1aa4d758b00491f61723460049ef54c7b698a9cd618dab9c049e2ac89abcd92dd5a929784681c84d14c7b595b62e72287456048d1f55c8b691eaf37a4b768a08d1ef82347df 0x571eda54b785a9f62af023467da3ee7795c8b6a93de3780124674a5e15a6d7abc00491f801247f935e2f27db8ac85c8d161b23471eaf7bc0127df8a9cd222b734805ef3791978238a9cd5a6d79bc08d59f42347bf1e2af356c8b9a048d1fd2a783908d162e7edabc 0x81c84d617235663f7ab26e7bcd8a9d1601278de939da365d79bc8a60d166d78bc08d59ed6c7b9a0049e2d3a4859935da2e5b769a8add16078bdef939e2b427bdef8adcd6017abcd41848d56d7b9c08d19ee4d75680049ead8eab9d005f7be4d7abc82dc49007bcde 0x935e2b14a68595b5e2b22a73469fae2b4012bef8b2cd1c127bcd935d66c01247b63f7a6a4e758b939da2d4b786a975da7012bdef01ef7bd397856531eda218723509eaf36072136004af368fbade939ef351978265b5e2728eb9ad0049ef95b789a86dc8d27ed8bc 0x935d63023567e531ed5a1a723409e2f793c4b59a3b66b01278be049e2f60a712401eaf3427bcde01e2f358ebd9c5b62a70012bde004959c012def63aaf3629834609e2fbc78adef9ff6f395d8b9c8add1a0178bcd09e37bd6c789a45890d62b73469b5e6b15c8b9a 0x63af66a7feabc86dc9601278cd41c48d20b1347869c962071356a3b66f14b786952de1659fdebc8a9d1a1afdebc1ef37be4d769b006f37a4d76ab4e5e1195d786c08de2ac0127bf09159ee4d76bc8add22a7febcda3faf34278abd5ba2e740278ab935d5ae4d759c 0x8d1f3478bcef935e6f26e78ad6bef7382bcdef1162f35afbecd049ef781278ef41c4958127bef57a2e758fbecd5762db00278dea3ae6b26d79ab935e6b14c6b59226f3794c7a59935e2ac01bdef935d6293a486908d1634027def935da6a7ebacd9fae3364f7bde) (l 0xa36a6f24d768c5762a7017bdef935d6ad5b786952de26aafbcde1eaf3be7fb8de5b9ee7423567f226b37a2b739a869c9a023458a9ff63394b785657229a51928359fb62b18fde9c004d1ee2d748b08d19fa4d76ac08d19fc0178ab4a9a0e64e758d81c4d195cab69 0x9fef3795c7b6a9ff6b3a6f78de091a2fa2b745a8add1a812bcde63f7af078abde005eaf54c8a59935d66a7fdabe00af7bd19783508d2f7a7fbade63af6b0017bcd8edd66a1d2347575a2725d76bc57a36715e8b9c05e2af608712622f37bc2378bd5ba2e728edabc 0x49f7bd8fabde82c84de8fbcde86e09e55c786a09e2b3401278d5b9eeb58fbe9c08d22ad6e8bac009ef359fbdce8b5cd626e7acd5b62eb14c8b694b1ed165b869a005ef78127abe4e91964123457005e3780178bd9fa26b56e8d9c009e2f67fe8bc004af7e6f7bde 0x5e2b7a5d76ac56e29a64e75ad86dc9a21872364a920d99fabde5322d594c8b59975da6d4c7b6a08d15f54c785909e2f7e8fdace63b366a4e769d005e2f96e7dac8b9d2359fbecd05e2f7905123441c4914128bcd459148e1872454ed22693b4a594a920e4027abd 0x9fae2b16e8bcd5ba2eb62a8346939d6753b48594a9e1161d728b05e37bd2c8a398b5d2ac2458bd8b2de281289aba3f6f395d8a6c86c8d624e76ad975eaf14d8a5c531e9a40bcdef531e16a2cb46893dda2d4c7b9a821c4955d68ac09159f67fe8bd63ef738017bef 0x531ed625d79ac4ed21a64f7ade09e2af92c68394e9215a1b72484b1a8e401248b4ed21694c78695b5e2f089bdef9f626b00278be5ff7aad4d786ca3f67396d7b9a0049f367fb8ce8b6d1a002bcde535eda55c7b9a4191449097812531ed692c7839861c91a4e75ab 0x869c9598ead9c531e1a808bcde535eda02346ab52da1658fbeac8b6cd1e2cb45863f36ba2b735608de2f99ebdac8b5d1ae1b7458049e2fd4b6a599b9e2ac24568b93de2ad5d78ac8b6de296e78ad535e1717ebdac8b5d16c2458cd9ff62f94c8b5a5bef7392a7835 0x935d5a94cab694a9e4d428bcde08de3795d8b694649cd62eb78d009e37c2468bd5bf7af14b8a694f521716e8dac5b5e2698fbe9a93dd62d3c4b6a935d6b13c4b5a939d6326e78bd86608d12a4639004d19c78acde531e9594d785a4f522ad3b4a691e2af7e1b728a) (l 0x8b2e268018bcd022f7bd2c7b4682e049d1927344e5e1140278bf9ff62f24db5675b9f6724c758a01e37be4d79ab939da300124578b9d22e2b734a42448d14c6b58939e2ad3c4b69975daad6c7b8a536296418bcde935d6f13b486a4e915a59eabcd4b22ce66f7abe 0x9162ad6d8b9a09e2b780128de4a9e0d0234bcd08d2fbe5c769a049eb356e7d8b82dc4994c6b5a09162f8178bef86dc96a1cb278869cd1a4cb568049e37d2b6839535ed655d7b6c571e9a54d786a579e2b58eadbc005eafa1a7358935da2a7ed8ab9b5e2ae6d78ac 0x8b5d1aa6f78bd5b9ee364cb69a4f12e6a0b745863af26a4e769b8b9d2756d7bac535ed616e7bac531e9a15c78694b168e607134552da9604568cd4e961a423457b939d5b65d79ab1e2afbc2356ab935d5b27fbace535e16478bcdf8aa0d1401347d531e268027bdf 0x86dc9592a7859861d15a0a712656da26a4e76ab8adce294d7a59531e9615d789c8a9cda02359ab09eafbd6ead9c63aae722cb35682dc5213c4a5908d22f62db78c414904c13467f575e2ad5d786a86c8de00128ab09eb7bc2468ab08d1a354b8a59535e9a62e78ad 0x4ad20e52b4a6957a2eb12c693a049a2f4124567005e2fd051423532ad652a483552e29594d78698adcda8289abd8ae1e68279abd4a9e12445abcd63f3a6a2d746c93de2f54e7d69939d5ad6e8d9a57a36b28fe9cd4f525722d748c5762eb014568b5bdef794d7b56 0x8b6d1627fb8cd5ba32756d8c9a4f119696fbecd08d37be2d73488b5d26e6e79ab8b9d1764e78bd4a958e55d7b695beaf795d6b9c575ee721b727842c491c1268ab872c9e92c593a4b1ed216fadce5b6ae716e7bcd93ddafa4e7abd4f629714d8b594f5a5713a7849 0x418904e4f76ab82dc4a28fb9ce4f2ad654d7c694e9e15827bcef22737be0872460922f34289bcd8ae0d1e0981275b5e2ae0b8279535e2ac28bdef576adb21b278a08d1a6827acde8bb5e2e2d748a5ba2a766e79bd8b5da2d6e7d8c63ef6b96d7b8c932d5aa2d745c 0x876c9e012567b05eaf793c4b5805e2af8178acd9b9eaf55d6bac93dda3a6e79cd939daf55e6bad4a961a401347e4f561b15d8a698b6deb14c7b8a63ab2764c756809e33792a79364f565b28fe9bc67ab6f19fadce8b5d16a0871450916af52b4a3601e2af5061423) (l 0x4a2f93d685c08da2f66f78ad9bdeb7a2e74ad535a9727feabd5362d727fdabc5faf6316fcdae832c49e4eb56763efab64c759a93def3a4e769c8b5d1616f7eac091a3362e746d8add2693c485a67f7ab14c8b6a4f515b12d583c9b9e3361cb2684b160e92a5839 0x9ff62ad7fdebc04a2af53b4a56876c9a12c683a4b22ce919784605e2afe1d72ab4ed2960078abf468a0d478acef63f367a7fbacd46891581bcdef8b5cd2e08713408d2334089bcd226b7bd6e8c9b9fe2f7801278f4245cd0028acd0a2af3519374508de6ae7e8bcd 0x82c45e20b1278936d5a8278abf4b5a8e52d683c049e33818bdef420491478cdef469e096087146869c8d64c756a5b9f6f16e8dbc115a2fa4f7abe579ee764db59a09eaf795d7a69979dab53a78594f55a700278ef08deaf64f768d93de2b52d48ab4b5226e1a2458 0x53a2e754d7b5c5b9f66a2d749c8b5d1a27fb8ae5bdfab62cb46a535edb24e75bd571ae693c8b5a939d66c2357cd539f62d3d465c5bf7ab14d8b9c4b1ed268fe9ac4b564f12d5a39048d62c1258bd048d62a1b735804d59fc12468ba3eeb396d7b8a9bde2ac1237bd 0x861cd592b6859876c9a91a4826049aaf52cab3905ef3be2db48a5362db22d78ac4ad29622d73ab004def54d7c598b2de6a2cb39aa3b66ad3b495a5bdfaac248def4a9e4d00278cd535ee6a2db8ac08e26ac028bcd8b6e27001278e468a0da2ed78c08da6ae2d78bc 0x86e0a6a1b826a4ada4e92b6a59005e37d5c689a469e08d2a45394f5216d2b6a459bdef392d685a4a9a1165e7bcd4a9a16401356701eaf7a5e76bd5baaf355d8b9a86c8e28027abe576b1a53b786a4e9e118289ace575e1a52d4a5b575a2f12b4a38571e26d3d5a6c 0x93b559d2c6b458b9d16d8fcd9a08d22fa5e7acd57f7ab12d7b3c049eb396e789d4b668da2b534700d59fd092734005eafd2d68398b2cd5d2c7a458b2cd9e2b768a57a2f367fb8ad93ad5aa1cb26a049eb7817abef86dd1a0128ade86e0965071246005e3bd2c9a36 0x8bae2762db45a0a27378279abe8bade293d6a5c091a6ad4d8a6c4b5e9252b8a465b9ee712a78469bdef354c685a57df6ba5cb69a8b1d16a2eb34757631aa2cb45a8b2cd222e746c976da712d4b594b12da53c586a01e2f7d4e7d6c93def352c4b59939d5b0078bde) (l 0x4e9a1647abcdf5fef7398fad9e63ef67a4f7abd93ddb798fabce4f52da54c8a56821c8d107134582c84e15e8d6c8bb5ef20cb27809e33bc468bcd67f36ba8fd9ae0922b34018def8608d156d789b575e2f01378df11a6b352d7b4508d26ae2983569f626ad5e78cd 0x821d1590a451257f7af0468bef9ffa2ae4e7acd82dc4d001347f01eafbe2cb34909162b423569a5baae7423459a63f3a740137be579e2751928364ad20d52b4859939dab20a745857ab6722d75bc821c9152b489a04a2f7a5e79cd93b5a70124def05e2f7e1b726a 0x531a9616f7d8b4b5a5712c7a465beaf38017ade4b628e53b4a6886dcd592d6a3c8ae0d161b826986e09691a792582e05e4128bef4f5226d3d48bc4ad18e91b4629869c8d95e7d6c4f521ad5d6a9b63ef6721a73565b62af15d8abc57eb73a2d768a8b5cd9e7fe8ac 0x571e2694d68594b52da52c4b3901ef3bd5e7d9c53a36722ed48c0922fbc078bef1162fbd6fbdac63ef6b16f7ebd57efb362e768b4b1ad262e73474b628f12d783c4b568f16e7b8c04d1af92d693a579e1b52d593a049e6ae1cb78a4b160e50712358b6cd595e8bad 0x575e1ad3b784a08d66f54d786b0a26b354d789a82c85e21b279a82084dc178acea3eeb354c8a5b5b22a6c2468de5b1e2ad4c6a5b52da16846abcd4f529712c7a49572699d3d7a5c8bad22a6f79ab5362a6d8fbcae5bdf6f22e748c53a35a95fcdae936da695e8c9d 0x9166ae4e76cd8b50d1c1234bd4f52d661db28a46920953d4b56936d6b0123abd875c9ae0b72484b12d614eac6953a35b14e8c6b81c85153c7b5909ef37d6ebd9a5bef2b96e8c9a53af5a54ebd9c8b5d2f14e8c6a535a2ad2b78498ae0d662b83698bb62f16f78de 0x8adcda12b4a689b9e2b15d7b6a8f5da6c25bcde4f5e1713c7b688b2cd2823568b116f3782357ab57a2a742356bd004de2e2eb78c63f7aac23457e5b9e3358fce9b63ab26e0a712882604911b25394ed15a4245bcd425e1152d4a9b4ae29152c8b45004aaf55ebd9c 0x4b16cea1d725b875c9692c8b594ae28e52c693b875c9601258cd4b118e53b4856829c5213d4a9b875ca297fde8b821c8d824acde63eaf352b4a394ada9242358be82085154d78564f229262d76ab46898d53d459c97deaf92d486a579a2b16f7e8d4f529652c4b5a) (l 0x5bdf6ad2d4b6a4b52e681278ac9b626b0018acd4b5a4f21db269008d1ed3c8a5908d5b361cb28a93ad6296faecd63eba722cb368005ef7d2d8a59048e2ad2d685c4b558f12c563986a09a4125acd062af341237be579a2f11a782646918953d589b42848d27fd8ae 0x4b561b12d596c0496f78458bde049a2fa1cb269872c9692d583a872ca680189ab04962ad5ebd69048d22c014bdf05ef37e1db29a048de2e0cb178872c9655e7d6982dc4e13c4b8a465e114127abf08de2fc27abdf535a9615d7c699fee2b07acdef9bdf3792d7c48 0x8b1d1a95e8c9a12f37be2e745c535a5693d485a8bad2316fcead4f162692c4b9a4b12da007bcdf93de33a2d738b57a36695e7d9a939e6ae2ed3478b9d1ad6fbeac425e0914d6b9c5bdfa2d4c6b9a4f121656f7ebc5322e68245bde93de2f96ebdac4a964d81268de 0x82c8de00128df004a2fc0128bd8749e2d0913458a5cd180279ab5766db02368be531e16e2a736908d1a2c246abf08da2ad3c485b091a37d4d6a9b575aa722d749a9b9e6b54d685c8bad1a94e8b9c8b6d1aa2cb48a539f5aa8fb9ae116f7bd6f7dae092f7be4cb59a 0x4188c562cb359464e1193c564a08d5a6d3c7b698b2cda62db46909166f61cb378832c4a0246bcd875cd216fceab8bb51aa2b834908da6f61d237808de6f62b8346575e26d2d7b4600626b12d7b4a535eeb27d89bc82e04a51a293508de3355f78de571e1ad093714 0x4ed15a92d485b57aae74078ade08d66f95fabce57ef7391a2459009ef791a243563ef278234abd4a921a41248bd539f6f21b74564f52da93d4b5a4f52d610a23564b62d1c126acd4ada8e62ed4ac08d2b3424abcd539f1a61d734a4b52d612d4b5a8b5d2b14ead6c 0x4ade1167fe8cd5beaf353cab58535ee7007acef4b129665e89ab004d26c23458ea3fab354d8c59536b1a4237ade092f3798fbe9d5fefb3427acef4f1ed591a38464ede12607234509159f92c7b4a539e2b489abde531e1ad1b28364a924d50a241357a31ad5ebc9a 0x57af5a92b593657ab5b24ed58b4ad60e61a73684f5296d3d4a6b46d209a1a7458869c920569bcd63eb73a4f76ad575aaf22c748a57a36f21d23ab468dd1a2e76ad46898e51a78240915b355e8caba3f6af92a78368b9da352b485a4b561a52b486a579b6b15f8dbc) (l 0x575ea714d6b594b5ad255f8bce86dcda17ebd8a008d1fa1b22788b6cda53d7b69539edb4078acd04a2af93e9c474b518e53c4b5686a09661a7289a3f6af12c6b3a46d188d6ebc9a049a3352b683a4ade0e90a1423875d1611a4526875d2ad5e8c6a4ad60e92b593a 0x4f52e692c7b39936d5b0127abd575ee68012abf832c5e95d7c9a535f1594d7a68936da28237acd535e9594d7b6a8b1da282458ac4b12da92c4b8a53a2d9e2eb4ad63eb3796f7bac5beb3792d7c454b5e9154c6859832de2a8facde93dd6ae4f768a9bdeaf407abdf 0x5e2b64e75ac976da6a5e76cd116b3781258be0496fbe2b769a04959fa5eb69d579edb52d5a69979da70458abd08d1af4025bdf579f1a55eac694ad68e0145abd93b56b15e8a6c4f122692a36598b2d6694d7c5857a2db21db258468e09a1b72354b161a92c6859 0x91aafa1b236808dab78246abd87495a13c465b4ed19694d689b52da26a6f78ce8b6d2324cb567535f2692d7c4957dfab55fcead536316a2eb48d00492f95fbeac57dfab15ebdac8b9d26d5f8bcd57ef6b26f78be00d19ee8edbcd4a9a4d54c695a5ff7ab81468de 0x4f1256826bdef4b5ecd14f78de8760e6d09184586ca2693c9b4a08d26f52b79464ade4d54d785b82604d0089acd8ae0e6a2d87ab8b626b11a273509e6b362d879a0a2b7be2eb8ac8bb62b22db79a09e6afd3d9a4c86c8e682378ef8a5cd5a2ed89c8749e282368de 0x48e2f52c463a4b1ace52cab5953ab5a62eb4ac8b2cd1a4f75de4b52cd59fabce4b12cda4f76ce4b52d5a2b478a425e0d50a23158b5cd2a4e759a93b56691b345953af6694e8c9a9321a682368cd8748e2c2469cd091a6f51b26398b5daf13c469a53af1a91b2459 0x5b9e26d6e78ac579e26e2d834c8ba26b40128ef09e6f7c2359ad829c920469bcd46890d95eac9b5722a6d2d4a6b8a9d16456abcd46c94d95ebd9a57ef2b92d486b57f3aae2ed45c4f115ad5e8c9b46894e62e75ad004aafa1d2358821c5594dab6c53a2db12c8b5a 0x97adb34245bef08da33a2eb7ad4f565313d8a494f5e12423457c8b6cd242356be08e2b78027bef0915af91a27344f5a930235ade53569b02369de535a5713b78695355a702356de4ede1594d596c08d67793b7859095a7793d694c469e0e61724564e959262b8356) (l 0x4b1a9166f7ace46ca0d53cab494284d161d237b4a9a0d50a2435571a2ad2b78358b5cd594e8d6857eaf355eabcd57dfb34078abe53ab2752c4b56004eaf93d8b5c419144e0a713453632694d9c5a08da7382369be004df7a5e869b4f1652919453686c91602458de 0x42848d52c563b04959f412358d875c95a1d7468875c8d0389abd4ad14e95e7d6a86dc8d92b453693b55ad2b563904a2b356f7dac63eb26e2d73bc08e6f341248ad93b56312c583b57229ad4d8a5b8b5cdae1a746846cd8951b48254ee29653b8a698b5ce296d8a9b 0x4b55a700148be468d4a51a4829579a2b41234ab04a2b392b8a594b5a9701269cd571aa6d2b5a394b164ec1259cd579e1b0179abd0626af61d82ab4b2acd90918340626b363d89ac04e37bc129acd4ae68da1d825b87609ac02467d4f522691b3526469148e1d7268 0x575eeb12d6b4557eaf792d7b5a4b52da14e7dac531a9666f79de4b5ed262c734608d19f24f76bd4ade1aa4e75685bdf7393d8a9c04922ae4e86ad04923bd1a782946918a53d589c04922f84568ce939d5aa4e78cd5b9ee28126abe539f1b52d8a5c048d2fa4e75cd 0x8e2b360821354f5ed593d7b598b6cd660cb12a4b6b1e22cb37808d22b4027abf0915af51a3458874962a0721568bad1754e8c6d872cd214d8a564f62e724f758c4f229a55faecd8bad1694e8a678b5d15824abef8b9d2ad4cab684b5f1195facde53a2f352c7b34 0x496f34178cef115af356e8b9a876c96401bcdf876e2692c9a560a26f7d5f8bde8b2cd1426cdef09737be5f7cde4b1e1655ead69876deb13c695657a35a91a38294f52e713d4b684b169a65f7bde4f16e693c5b6a04a2afd1a483586dc9267fb9ac049ef7e1db25a 0x575a2692c495a939e7353d685a04da2f81238be5be32b57fbe8c049a3391c7b284b630e62cb35857a31b67fb9ce93ad6b54d7a58872c9624eb58d872c9e60b13494f16da21cb79a4284958239abd05162ad2c5b398b50d5e5ed69c04977bc034def8b54d1c17abdf 0x48d26c0189de226f3be8eb9bd535a5621b879a04d22ac12368b46518941237de975aaf0126ade0052fbd6f8aac5ff7a280178ae226afbd5d7a6c4ed65192d5a6c9769a6c125abe63eba752c5869979dab012358e979e6b64eb58c539eda65eb69c))
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x3469127b89ac12787abe468b89cd9bcd7abc69ac7bef568b4568458a78be24599abd68bc356978bf1234178a8abd467e569c69ab569a0127347b9acd78de7abd89bc1247278a2789cdef178b23783789bcef7bcd01238abe9abc345978bd89ab8abcabcd467bbdef234623458bce278b8bcd467d78ab457b457d8bdebcde3456 0x39cd48bd8cde4689247d6bcd68ad027b235a469a6abc78bc7ade89de78cd68cd236a78ac248a7abf689a123568bd68be7bce01472359278d45697def1237239a017b17ab4bcd58bc6acdacef345a478d078b234b245639ac8ade59ab369a017889be468a458b27ab68ab7bde68ac78ef457e8acd69cd369c59cd247b59ac2348 0x27bd23899bde2bcd279a1345abcf9cef9bcf147b024759bc39ab345c47bc349a378a59bd7acd59ad5acdabef347d8bef47be569b234a245a8def469b289a027889bd8ace567d7aef58ab469c47bd237b457a245823699bce89ce23491357678dacde457c359a58ac2356467f28ab289babde248b24696abd078a128b456a78df 0x47ce56cd678b235c259b356a3568578b489b459b369b128a9ace5abc237a56ab68ae047b58cd189b269b56de359c48ab39bc257b389b7adf378b89ae459a089b456c79ab58bd69ad9cde6ace7cef8cef2569abce67bc568a0345569d78ad47de7bdf35891569469d589a478b47ae034669bd457fbcdf6abe478e48ad49ac346a 0x246a5ade136a156a01342bce2abe567e346c278e56bd27de3abc459d1346023759ae13472468689c05695bcd27cd48be57ac49ab68ce69ae568d349c456b23ab178d135856bc25686ade468d4abe12575bce359b129a012459ce238a48bc278c01351267279b678aadef345b58ce58ae58ad269a3acd689b269c358b678c239c 0x257836cd259a48de8bdf27be6bcf236c9acf369d45be39ad679e67cd68de679a27bc138a56ad67ac57bd268b56ac2379256a46ab1238189a34ab25ab6bce245b356b256b258b237d1356 0 0) z z z z z z z)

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


private def initPktList : List Nat := [0x2347, 0x4578, 0x4789, 0x5789, 0x6789]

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
  bindOpt (addLit s (tri 4 7 8) true) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 7 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x238326025c6abd 0x45d470d645003d 0x786ccb983b4d85e9b9b8c 0x2386b264e2e809 0x38d372039ac84d8c08e001846 0x11380e470d641e0d0 0xdca3801cd6513945 0x35c8b88996a144) (l 0x45444c6c4bd028578d6607027 0x6e5ac84d0068e00738d 0x1ac84d0066e51c00e 0x9c08d2346e6e3023844 0x35947003c01c5d 0x23800603dc6abd 0x1b947000c26b59 0x5e8041b908a89d1a145) (l 0x89c07a38006134dcb8c 0x1c6b585ac63d1b846326518078a044e00c462d4 0x71ab5861ad401e00d1b8c4 0xdca270068e02680f 0xa044e8e0bd027 0x11384d0068e0dcb8d 0x23809a00cdca27 0xec5017a6e6d608c099) (l 0x99818dcc502d55611848d03b 0x1064290789b0ea9f0141180a8b560060ec9b38e 0x1ac3561a4b5c68b8f 0x51ca20a001c00d13238 0x2865111cb8f 0x10a4a1967472b54a21f018e51c501a301c00ceac60 0x418f1a3091833c0384c2bf4d88f49a0ba 0x1a2601c51ca20a0) (l 0x14428e00c5084d 0xb5cdb8a106a0144c139 0x714728800d13461 0x460076130238a128e5100f1b8 0x23042971ce1d5e03341e0ec4ca0c14200d129d5 0xe28800d13147 0x1102320e04e7863009b44c51001993 0x629b75808300f803142dcd6a939) (l 0x1c00ca2226 0x1382882840180e8c204d699b8 0x46187aa102623c2880381400432400dc5046 0x3245100980e8c200c5084a 0x1a03251855c047 0x3861a651014a3c50a08409372142afcc92c1 0xa2461006038c90a1 0xcf2d32884e05000e8c200d1e9e8) (l 0x328918407192 0xa200e00718409a3d 0x10f472280d883d 0x980301d184a20a0 0x11856b2844700f11b0a101c89ca20d0 0x8c2e382222100646c5097b0268055e347 0x1a26e513947 0x17b44e50c09805) (l 0x301d184a2013 0x227006340090a0 0x46168e8d850ad621e015c6b8e 0x301d184a20d0 0x6894444e020c9c61024285baabd 0x1938c2285c784b 0x180e8c2d1ca20a1 0xd15ae1346913910aaf001b8c))
(n (l 0x63a3871c82d5e18c 0xa08c264dc7012 0x61351c227 0x2089b11e0472f4b5c1d00824083407133 0x266ad0bb3822fc264ae0d244800c0e9b7 0x18f01e00c45a3d 0x23871c346308a0326af069003 0x1118477180091217f) (l 0x8c288d6b91b41a8f07b843004b05c2849 0x230b8c316b5d1ea3a4465e9b81352403a02497308a008d9008 0x38d8c2af03ba71 0x4703445019371c34a30abc 0xe39c62bd4689c0c98091d009868a381a40096b820 0xa0326e391c4611a434401270 0x326e391c4611a428068802 0xa00742650604557a00d1c0c4) (l 0x1185b884157c0e9381e20964e44dac157a4d8019b2086830a2a3c 0x326e3a308d247028068845 0x1185c637557a00c258472ea6341aa3d 0x1180bd1e15807555038e 0x5f91e0d11a4e11c3460 0x15ea3847800c688d2 0x37532634401c611420395e944 0xf0620c6094e11b8812) (l 0xaf4688038c234d1c1b9 0x11e23857a00c68c61 0x1ab8b81305084a1a68f0469b8 0x1c5b08034839601413c209cbd1e328e0a0022cf 0x23857a00c68a3c 0x23857a34401c60 0x57a00c68a38 0x8c304cd011b5ae834fe0276ba67c0994605000cb8b74) (l 0xd171834c142d30068e630946 0x3750061351e8281391851cb8c1a66d8cf826 0x41320fa51c8b882 0x4611a4af468b8d 0xf15ca84 0x6af468c61 0x23023c04e5182323944e00c50828 0x4601428e40184d) (l 0x1181c78a147200d42028 0xa18c08e401a84 0x50a8f02623914318014147 0x8c028401a39 0x8e050a3d 0x4680220f32651c26047143181c78c6 0x314251e30138 0xb49c781304e07d6b46014234c9c97f) (l 0x1c4aa869ab511b145026d60909ab03e00c1445d 0x1311c02714251c69b59 0x1c49396ea28511b4c 0x34c02a386b00849c846143180a2ad4 0x1478c000c50846 0xd59ac0d288a344f645c 0x71a6dc1e0040060396a8a15784e5120d0 0x14318001947) (l 0x1180dc99300800c68812 0x14318001804 0x1c785044e6e4c98a32880a4a12aa 0x1180018a1 0x1084b2fc0a1132d48c0d60a2946 0x23c00b17409b5d 0x5007181ac0d3 0x5aa2680401e140b344b282))
(n (l 0x17c132d611309a2fd17062b5c 0x35800a00d6ac60 0x5038f00a11d079476b000d6a45c 0x1181c5abc618a904b94706a6dd498c5006d60bd00f 0x1130472fcaa949b8f8c0d609b144 0xf06a4d0108a02fc349c580371ed6118190 0x71e265ac354618e2cbf0212f42806900506a00c079b7 0xd7090047478014109b6) (l 0x2b588c000c098d0 0xa00e30358 0x1ac97f 0x14000dac97b 0xdc1b76b264c9c89d 0x6b200dc78a1 0x65a413c5c09ac3a22acd 0x1b5936ee3cc98d3) (l 0x115a2a0c56ba0391c20c2f4af0690a0824514c6190 0xcc99b76b2d75c7b0d 0x36ed6401b8f 0x10ade12396180856b8996e69b10f89a 0x30c47a6dd1d3c2132895b9a83 0x856465c723d3aac308b460 0x70032702811ec60 0x46044eb5d66a704d88f11c91a21e64c071b914000e13820) (l 0x64c501b96b200e3080f 0xa2a3937228013847 0x71c8f0c98a06b200c9c1b9 0x46143edd5b799344c1342580304e8f1c3239 0x6e11e19308e084501b76b200c07a38 0x10482132600dac9b806a11c501b78c08f10680f 0x8c10ade30273261341400350696dc3a39 0x1b76b200c50138) (l 0x9c370314a29b70fad640180f 0x11851c0a0318a09ac991 0x4e4dc1b76b200c26a6d 0x238371184501b76b203801820 0x8c04e566ad75aab3d1e0a0006d65ba9b9 0x36e00dac8a0 0x230b752700f4dba8547200c28919 0xd64019b7) (l 0xdac8a1 0x6b200d1c046 0x46178ce316aa6c47a8909911828a2f04c02601c4d0db20f 0xa0240b5554027 0x6e61351199347200d1d26d 0x3fc11d12372 0x17a36c281ae87d08e00d1cc61 0x71aaa166ac104c480d90a034200dc3898) (l 0x1ac803 0x33eaa09000247211cdb271 0x6408e11e448480ce8a000411c41933 0x21d384402b4dada3b27211d13044 0x1ae9b614118401239 0x901b66b31851c271 0x34c5023a0046d810934 0x6b2282309b6) (l 0x267183391e18e16a9b06998004278c040a04e0e291c45e 0x17a06a3395f0d3440601c62c0 0x8c28e0109b76b211d38009 0x1185c635908e2d4c72384e80845009f 0x23411cbf38c4709c0a0044 0x117a2e1b72fc281bf0b57088e023844 0xbd18c004278d9917 0x8886308d89e2f49c06983c478638c00a00040851a374))
(n (l 0x13545e4e02784e17a300e3023035140008c61b3 0x600dba39268118010a0043185a2939 0x230938472600010460429c050035 0x11c9802686dc010a0043185a2846 0xa04782d4a3992 0x43a04207dc20fd1402d5c32396b211cf623c 0x6e41080235a28069192 0x1110d6b743102788d1b908e9c00118e140084bc044) (l 0x35937228010374 0x6e6081baa6a3706dc1408458200a30b86 0x9c5049a81022613c008511b7370e313f045 0x1185ac8a0 0xa16b2118a3828 0x509b86b227cdb939 0x1bab5913f1851e1b8 0xdc847142d644f993) (l 0x4fb756b31851e047 0x2302944c6e5c6192 0x8c2a10230297180091c91a 0xa16e80a1ac846 0x1acc61 0x50d65ba0a1 0x280dc02800411e30374 0x6e23002808e2800123b) (l 0x780a05046037011c0123d 0x8d1b744c514c809f0400f023809371180d9ad4 0x11c101b813e0f1130e88c08f00489b 0x8e081131b80788f2300091440a04f9b7 0x44c50c1e23c0402881446037011c0101b 0x3700a01e0028c011c50020 0x11410a3c096465382c1 0x1151e02109ac308cb5d) (l 0x1b84780842584d44c310010990ee11e301b6 0x38b70a4e4c145a1a42696ab56 0x13671f114222d327211da017f 0x7162781d35c6185056a23c88a51e30139088398db80f5a611c9b0b5 0x780a02484714000a301b8 0x8eaa16a844 0x2d4db89b08a4e424802 0x7b5857a00cc9c43) (l 0x117c1e2cf2e60ee2126c 0x2308a11a400c07146 0xd28c2114c9b8e470265070a0 0x1c717e08e1158613936e26d6a8b5 0x1c731e6181144d9391a45f8dbad50506405a003 0x1a46401e2d75aa5f8dcabc 0xc9b8e040a08741fe012098692bd005180dca38 0x2c044cdc221144) (l 0xd20106dc9c845574b544d802 0x46126cb55121390505fcdb899006e35498a1 0x13971c11c2289b36eb54bfc61 0x6d6007a39 0x71cb54db84513611c9c003 0x13871c11c2289b8c20096a8a1 0x12d615ec43 0x28edc1ae0a2096080141906b000a21144) (l 0x4608bcb5d66938050468690a113200964a0e 0x4500426c23991 0x46013611507802142b541e021 0x26c239b771cb5422b0c 0x1c704736e1156a89b 0x1181862cd44c894041361320184b020 0x50dac145050dcc5000e5aa5f801938 0x8ee38501b708a00d6ac60))
(n (l 0x8c24e5ac0276e6af42682831c6449b225 0x110813a74042135669910065e8b4c5f 0x5f8239b75aad610609b 0x6185cd133c2578895b7ab9 0xdbc615aa1340197a 0x4615aa00c269b7 0x2d500718426a0e 0x12041eb56308031406d82580f) (l 0x461006b5426abc 0x2384e8461c223d 0x9a00e30ad5 0x9a71e48001c6136c8f10797a 0x461006134db20c 0x1b609a00e3097b 0x2309b609a00c07098 0x1b609b1840180e) (l 0x6136309b6 0x9a00e3080f 0x371813630846 0x9b18401b8c 0x16bc610061342397f 0x1389a30060a3093409a00de3224 0xa28a046c8946383d 0xc26c61) (l 0x8c0e2d6b22424031dab03d 0x1181160c51a2b5950388 0x23013944ce385004701c00cbd1b7 0x9a00d1200e 0x23c01e00daec5d 0x4604e05f8dbad514000c4d847 0xc26a24 0x1340180f) (l 0x184d 0xc771c00d12a26 0x8ee3801a37 0xc12d7078a94bf2ba 0x50078250c6 0xe30847 0x46127000dc7828 0x4610248d8c01385ac00c51004) (l 0xe30b8f 0x5af18401939 0x46100607d6b8d2 0x112ad747000dc60d1 0x230803 0x14318469029 0x14318426b8f 0x1a407c0104c) (l 0x4d14318469226 0x1185c6a9309a284088d1 0x3f184690a1 0x2308d271c07dc6ad6 0xbd38e2fcb5c0fb8d8c25e05003d 0x230b8e71a5e1380d02fc5e84cad703e5d906845 0xbd38e2f05f80f97671b184690c6 0xc691719c0908a82f2ec08441132) (l 0x249b703e1149b224 0x461818ac06811555c46941899 0x11e30b8d140b5dc701f 0x42800f008 0x38d141185c7047 0x1184c038d71c280f72d6 0x141185c6b8e 0x11e00971f1840d9b6))
(n (l 0x971f184dbad7 0x1185c68a0 0x118450b8f 0xa346144c284c0029 0x44d18426028 0x44c2863097e 0x28630a26 0x2863084d) (l 0x2308a1 0x234500a3b5844e5f823844 0x68a6e46817e01011ca394044f18422abd 0x372402d144d3460128dccd940 0x38e6e4269a2b460128dcfd944 0x51e30a27 0x358874338db20e 0x6e00493908c08630a0f) (l 0x5820251e443 0x1184a3846 0x1d81157a0084a991 0xb56b08f4501b7 0x230947 0x431855e8d2 0x11093845f178518dca26 0x461) (l 0xc017e05089d06a36 0x45f0120855e227 0x9ae3cc9c5d47851c1082844c265ac0026185f822047 0x34e21c5d36c124c0179 0x886ad9c7c5d47863c23049012084c89b6 0x957917c10947 0x57917c10809 0x3) (l 0x419371e51a2ea26 0x41faaf01a8218be51913846 0x45f70e5107e845042a7c268286b089cbf0a0 0x26c5f44c28607144 0xe3c623564580a106810 0x1c7a2c09a2d46207704212c088476ac8a9131b6 0x1c7b561340bd6a0b51408a94128d 0x38b5ac8a9540b51a6d400db88) (l 0x22eb8f08ed60c98350500845038b51a2d4a0b57 0x143752fce2506b56 0x17a71ee24bf0c444c348108b5050d622ea36 0x2bc050021ac45f 0x5a8a044ee3cc8147 0x5a847140e3e2eb59 0xb5140e3c23c5f 0x5004716ae3dac020) (l 0x7a514140b50421344c2266e6e3dac45c 0xdcd8813444c2d44a2d6 0x8bc261b984d71e0f4db356 0x5ab8f08ed6050226 0xa071e2d423b58 0xb5140e3c23a27 0x4716a281c7845 0xdc82004c0241422608ee3cc9b58) (l 0x71e89cc7145 0x44ee3cc8147 0xe3dac2d601208069146 0xe3c50047 0x71e2f08d97e6b089c24979 0x281c7a27 0x77a13a38326b551e2243704e4f1b5971a08490454 0x47850c69992))
(n (l 0xe3c50359 0x63dc78090922340d9391a6b50098440508915445d 0x3c61111301305046dac0d3036e3ca1820 0x96d611320d326118a281b71e0a010809 0x5038f 0x1b714117069808 0x1b71a628004a3d 0x1171acb0c09245d382bb096af4dc943) (l 0xc308ba7257a46c421b3 0x8b8280699b7 0x1a71705023c 0xba8d319cb5615272 0x23d1406d8698ce 0x30c59e8f4f19a00126d8a2934 0x28069c5c 0x28069a3d) (l 0x221b0c19c34d6aa73 0x500d3 0xa155e0a016a27c62138 0x45428e2d450192 0x259391881dc2384d13e085132c1 0xf99302651c10a858b42d45009f 0xe34504542684e46223d 0xe356a9b728a11c0f821092af09c8d24e04d154a24) (l 0x71a04c23a71 0x1c68a0042af51c045 0x215b0c592714c712023c0840d935 0xa0 0x9ab5513abc 0x5aa6e410847 0x5aa6e410849 0xb511e02109a89c73029) (l 0x1ac02804289d5e45f 0x4456b0af1131414425ec23a2509a0a04c808 0xdc029 0xdc04c 0x28a135c58c7 0x1b74726e1bab86 0 0) z z z)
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
(n (l 0xe07219b610180585908a53011c9ad3e0c00008422897850ace438bddf34182100842789ae008c0d1a9a31820d4e80cd3e002b048213130cd2809d8441da482a0eb2d50380d98200cfb444716bf032dd9441a11f60f27453024b50002213418040201ec0cd04759e26b80ca68688607c0c9684a7274403368280b0b443803e5a4 0xc2daa6f4ec34847c20e02c51019d1d1089dc4a318c0c00b81b05401e9db54e067f5182a07206544068b464de163eebd185c20e03be031084edae11ea20e02c5082a0630b10616af2192d8842d07483215d10a854004059ea1420588996a00d388542ba41d44c4190a800844126085e858e62dfe11a2a03d50631cdc912c36453 0x14184002b285d6e484a060893dc6930360389dd0e67653aa44b30cdc2e0aa0214a830d80e30400c9d12dea9e024e88262e35393902e4c6002735392261a525b9024120074941aa300ef2a6938a20d3baa740243e0095b91c581ebd62509c14dc8930d914fa85fa84252886385b21c82c061070002060ef8867041aa0d86018 0x180c02302b4cd03285c025ba769d23844200a0020364b99702082c108409e121095c4a84a8b91715098508404c1064b6206762161b0c2ed63405c9d2106407a60dd3ac0628c94c0004044c2e0a819fc32f983008c1300a25f61683042010c4c935c159ca60010641034b42a03216023a2a20d5309d026092c124e40b931d40 0xa01b29d9141dc610c182602e53077506c0366035e0ebd392b895019cf48fa4f4e19099380a1c500d591398b3d81bad8ca2719f6717c42741bc24b5c92c639cac0481182686277d06c2e569ab4af4c4319f4e196c2132701407371895a16844170a7950827805052b0d93b85ccb84142082c077e7205c98d1c212ba62263984 0xb0622b04e1c00b8090062a000df0000d8ca2700be58702c809ad455440a1a820188611c6c6f961c0b202688840572b152c020445619838131945e0920cca80cc44eda38afa97a7ab8ec2d26022928086830181665512c626b98208b0026430ca24ec1b260407a3e6b80932d10702a8f02d0d1500e13b2d093045cc87486a20cf 0x123438c464c300860c07a150198960e6486818269182428c12fa82ea8282e2b525c21744657d20023404b9d200616800d400001a3f0a3c48bacc21801416a1734030b42380016a10e5ec1e2459606dc346ed4538e1062b9958041612bc1a1d4021c4b06185800b8be441262e6940b304954198580325d2a7844a008f0a06b72 0x1e1ac0b0df0381169e555218025c9ab778240b42800480c1a099be601810000aefa383801c08b4f2aa91c16391da4468729cfc2d521149e444e0286a48b468cf685da32b1a0040aa2e890ef008711be0b29a01847893c6b545d53938f1a9a4211a580c00abc6404c1be2843a1d19c418c1008834c88145ec19660822c03d6ef) (l 0x60402c0f42a83312c160398118864308bd08c23804780dede24870aa184300e3795058e7c5aba308756bf11e380b788720793e2f702da4380b0b2caa1847c999980118e379a583c79d7b836bb70d11fad084f8b5642da43d6942cb2a801e901691840205d73da8bbc7a15019809bbc58f544613554f1aea88617e346f3296186 0xe9ec0b2f5acc2180688871741d5965b803080824786c1c670180158c602d2e5995057884253289da21b5968049ac31bd300a09f503cd282d23085b1e648f3de1ac4c0b19689f0e00722fc2a1c98745a7d084fa81e69416918479923c2d8e017e3d2b930e80935898163d31ef17645406ad40143e030e0006219660820003479a 0x527c14441c040a70e005c10c12dc2cba7220a436328be4304e2f7061e987404b8de0402c0f439811bbc18a800206f0206ac9086b5fb02cbd20030c2175804c03444381d00616cc39ec1e84756596e00c215047861b8ceaf032c82a62c6083a33a04430e0042d85dad38bba479870b6004019ec1e84596756610ba770139b000 0x831ec46f27f4056a03ac0400011527e5adac402a05d4a30021d40190935a4f5ad6501bf01bb268f8dc2025884c49a335ac207c04a8842531a1c14499350385ab59802ebdea41b3584bcad508922f50729115b16e5688260b2f1620d48bc2648b005c5f1b840e171582588423119ce59a6671321d0d40601c2f4848435ac34410 0x6b5f46703842e23a1b1af4b5e4246f54367d61ef4057f18404cc32e3e03c000880a27039e03961a765b27e586ca30c025ada8bc70514e5a6444d3e8c51aea689ad2018a30542880d11f0b594186c071a99304ebe11a335afe025442000012005c2c2ed86cd7101c701c3075bdc934222847dea8a012100736f6a0b76e13e3650 0x14127c51a5ea2a2c17c98ac332fd75ceb0f62580893e36506f27f4000c394c0ad40143e74130324379b023abd853e086adc65ec686ad403a5868a80288828a70bb44622708a2d8900c2f9110b5262018fae19c5808922c6b0279f1148260f8d940c42f3f5f5ab00e9a814757b0a8cbe1010088142e5178267af604881cad922f 0x9c180849dd048be41c2eb0f626488820514e5a646f889115489fc6ca06202404b04978f3fa02bf4c131480540143e040e60e54406894e3a5a8ca000122800c4211088280a5ac7a30980259849f24670160a82e12108286ca806506946038e075d163644c57890c14757657d7160587f1b281885e7dbce1000020180849d938d5 0xa152fa89c0504d7df344c0344f92e10a1144170828a702e31c04b40c88178ea416d58635a2a480b179414059520542f88b75061da3e6ed64e21cf88d4e3e494618880211c018842a1111a8362a4d4c9c0504eb8404c3e068ce1099be68778c409889b7c165030289e53f4dde56717f846000521001300891b30d504eb819be28) (l 0xc2b302bc580603a38844921883941b3b021484ad6f49b05f4fa222ff138cc0ad9a6b11f548d6b82150041b3550b13674fa2029f222c2140300b0086a41515414e02c5385c14205c1881312a187b1218c9c75c2315044511868be417ef102f08bb43962e20181d2d9919c8cdbe05844889fc6ca06201db108baa1a5b7c841432 0x3e296bf2f984c1174b2fb56e143d418c9442702e10704b77cc1302f717bdc60b0c54fc1a4395cf08280b05f4aa22ffe893caa1d17089a061b2b14196ea1034018c1c138101171bc22c892edac8e479930969080286d08154fb05e4aefbb82e105033392d2c2e31c4251866340cdbf7cc08017b04dc5704b2f1cca04001939ca6 0x671e2c4b70305b2302c5c0717fc65d8789a2641fc6ca1060c4d29460a014425110503284a9c8170c27193cb581b2147cc6f04d0727d0b6b0107990011817032619c83025881b1f64de1a41e62311df699718a85380b01cf0d807a5e522e9194232f3309305fd31c4250358740c8232d606c46103bbb6b6381b353b59d80fa22 0x102622642ae39c966500239ca60c0084641d02328c41d1c4019b8a88caab9b17ac13819c5e918eb6949a01ad322561d032025a6620a2d224ecc16097e2a19ae8a571618ec365129345acab1f32aa0e464b7e126cd71b160b2a050042a76605ec1c70a1657d7160046823ecc58b238c4b871830a08f5c580e2fbeea5c5a59a0d6 0x7af28e4170362149bc7d4241d10630a00235e12591ca6382b9c82a01cf2b0318248044267d04ac72c8b7715d7040b1fa6d89a43f02298c03b44d28d5f311a56b192c360385e5447b17b5a018cd610203acf90389efc08a6300ed134a357cc4695ac0d80e17941036b51d611b8be6200efbb20500108ca3b09c0b841cda9096e3 0xe0907b6111ccca01bb08019a2d0a8073c06015d6729817b0600427945c29013c00f1a2e1909fa2369daf6e41b2840f8429795ade8ac3ecbea0c090a41b1bc0c4b6d4450904e43211662fa7d1117eb11a60a8fa0fd09a7cc15d5ac0d8de030dd1c88a05c6016c5b207181501c718c2800814b08c5741b1bc3507e8c81a00080c3 0x207b6170260e844c530a8398669350b08005017d2a87d101eb3d48362189df57964515c1728805c012b16b951a56022925b7a18eeae82c1add228ac116eb11a6520a7a5b02004e0286d891c51f08a16e88f401ccd3572e1051386e60b01df24b23901e73841651e8ec024863270200175531a2fcae631f02c0dbf8c86e09e38b 0x701906720a0ec60503be41bf28b3073d92d4a2206100c245085230510864414429183725da08bf6053f28b31ce262135c03fb0b80e3a74f88a0b8181f081a3ae35ee730d08d606ec121194c0af7148a1845641f05d0e65608f8aa1a038c76b5713c2951b822694a212b6c827a42c201b999427014135f3700998ba2d125f6647) (l 0x291319504c8cdd318505c0a8502820207d92d1641408ccd3d60900d838bfb3a138662542b83255109082184c7d83b3ec227711762bbe4d6b12306e480f98a076c4806c25a7d803de57064a1d9210c77b81b7ad49593e4095a1fe3224508eaa192d003441143eca1971373431a12fcd86b0450681841b08eb26b713e305109dc1 0x3f64d1d82767e01388511e549260d3f4b1c0a403ee4508ca1909c01df070de1a4120450320cf7dd10789e01259f4c685602a2840cc6374d22c0422c2e8230e3d7859868a415b0b80e43ee2284e05c0644f4dd56e6c12c183e15c0ec950201f318cb85d5f06480cffdd1167202f2c2a125ba6a5122c8e48b0ba62c591c625e50 0x920043e4bb0124290043c084fb614014b580020cc310d487d1c277e57c412f73d7f9835ac464b26b008a40f53c00e8b110a140041e969a0ca5a1bf69963a61900c3a569761863ad8b420271d33b156357e07fd4f276286d6faec77141749298c0ddb85efca713c644c0a1f081824fc0158841d70d1699660e7817b46b14ca611 0xd60104104007f6057550a03f09347e00f5558850e30726b8010510596272f042466c402e22c74c530a9b5204060c9bb24514aa4280560c2d80f0024f0e9c73603c0450833b028fa099b0c874e39b01e02286108a03230c558e902b138837ec587cb734bb1dc302a82c63425f8ec2d90f840c1206ec641f810996a0e140580083 0x4580c2a0010c1e3a59198ad31994c03f02d1d3c79fa16004629188308458e997e9ca3259f44d0ffa331430980290664f10653a6a1b2c6100e6c3a0641186d6841114ff2c809a16007eb1e20629092c826ee9e25f5bc0fc1ae166f08dc2f788feab48f17f11209167b5c30981f9052032ba623e9566c020d845898669abf03b6a 0x84c2373a9873083d800e248103698440d2ee1190914cc0ba2b03b8f0242cfa30cb02c53321d5ac54146127815bc5800d8c234d200490206d30881a5dc232122b5c1746193c0c0b3357f02411229167b5fe42f029243091ff8330fd92160ca3b809f83fb3e829840048060036302b089660e3c5ee082cae0103a1a3ec8eb0fd50 0x48988491afd92178560ca3b9fc0cd448a24122cf6bfc85e00314851243023cfa0d414d60198a603101488b00374dca0c6b521f46609120c833a4d090a658ffa2e9fa3f6488e980ca3b841202c2a8609a160078b1e7e048b788cc012bb00edbf88904c3a459ed7f919300c520c828921811ee17ab5991ecc1e00643e9f90107b7 0x8113b0ae182c0969097be20ebc111bb06f695c04664a6afc9ad4c384e018c0087c482459ed7303f2006290a2015906047a2c2417b5fe41490123b891a2496158e5e11a940691dc24548599ca015190ba282e35053321d5af3390c2471b36100a3001b18a410d810bb7a54ba4895140426d0b7f16f29606b86604924850d0bf82) (l 0x4932ac00d224546436ff81477242d8a4c321cc6a0a7091895f901a5bc28091dcc2b1012204914e6984207b9d4c06150c20ce6191f817c024896fe86753116031099640692147193c911857a1a460ca3b84101199106fcb7d50c0117a9a492aa65530a622c06156158e5f2d11352892aa65312a621b0969bda2814c24d0ae0115 0xa6fca1864424935c6ab1a80180032b2f07e1ae0d0ed502348b5c8e13b58190512431f02c012292460e6298444ddf0ab6403a8121b84408fc08ec1e28613565e3946c4a6d355c8c1a80900d28485a81530491c2b89912a0424203834ed04140d2fc808dc0f6daa0c81d9580f32e871806e0480fb8a50ba40881b493a075704a01 0x1a8467ae4fb8a50d05b201d467ae0b049e04960cec4ad0350134e2d98a0b824730ca92f683588c83e06404ae94a88c585c80790858a441781721b5408826e29811f2307314d3c8fe40cbee6b46b8ac28ad240d43f94ea561f732235c6ab361d221dc809468b980a29b5c18a671ec887000364438000014a54474e2b90c57b314 0xc42e1d316b62774e292b03496c806d041b34d54092740ea33938be34aa7d252a347128435b30ee1058cc9265583240f8161816c5290e0945103408422952ad8692fe85e3946c4ad051f1098b5c3ad8989204469206d041b49d03a812b8d25c324a91470422f0e2b9a2a53520056c00045e094dc1281d24cab06b46b800322568 0x85691a161c6a48953aa8af8e4ae19a5428d452174f28191fca2b8097dcd68d71580e4e9206a24400f071a2e60f8475ca3089d72294087677092434a04de829026b6f481338131a974c32489716b8d48901f46a2668ac312d3a025f71886a4644906c7d3ea341a28bc0340d01178f82e9b3141714dc57e19025b1a492a5c5a491 0x54efa5c9320b94c620680004069598591e9da082806040060042b3188b038f621a08fe774a8d2b03b851c68341228d895122cc345896d60530486808bf8304f613b609dc0da49d02730cc85349978612ff20a320f862bd98a5242ce30756c808cce44f11471ebee1679112435c0cb62c0b8284815145e71b542f00d0000683b9 0x9c8a16b2280934b87894242d40a872cb82e4508ae264318892e53950200c2c8e48e1da6ac080030183458ec91105a1cdf358fd30b099c064100d662c0e358f564060138f6454aa781201a902c18cc2c543189ae2482f00d2a441003b51907c030475daa0101cc1229bd483672498d5c8a2ed1a5c3c57094295085a2e1896a120 0x876b10b72109e35b85e09fd53287906280b400200044185abda03f430b6317485c8dc789fb4ad258b6a31c80628c150015c8fe278065ba9551e8ec7059701a902c22b24d0a82cea6495ada90f20c50168004242000433880d46038f530e357fd13111345acc37011918399aa9c32183004944f29800081599440851e8ec17005) (l 0x31144222689cd640138d42f945c32ab5a9755287885a63d02e900318a0e4200041858c65c1422d5f31ce40b8130dc54c58d8ada2d660e81cc7c38548024403f48795174d753287820365541ae4d0e410063112dc1f80b1003920d50628b3d06fa0d7268c61a5a007f0dcf82873f88357858e4aa555092d5ec2a740a0cd01fa03 0x4eab0c308c454b185844d4a385e320a2106733d31d849109e6a6618149092330e90b882e0865027c50458c6c46c0c3b78df11064cb0df41187ab34d8afd3f88741480293028f25c1ad00c2ed028b120e8846218c2800884d0b5552878800281385ed1109c2792036edd2eac5ca250be19a96c7aaad4260ba0a04e08c45da5380 0x825337cd92d720cff619182d828218238231618c02d83438a4a6b07d72cb95508283d3e84b96286cede726c56286ccaf120a40611ae8fc16c001bea8602901840fa35d5707d001800ad129a90233ee46d03fdc944191bb6c8a7d00d2ad020a44161918a696180693229905931f43d5b15974a4b3fff030002e20c9d5d95985b4 0xb2ade38ce7e05254cd198f0a02247b10dfb03b611ca05a27e1186490a0861caa14362939307d2648413d5be8c50d11c6f00c000d1ec3a64ce33ffe5441857108aee9742542b8f68c12c48bb2a4535829b0297195b65916e6ca165238141520d845a32872e8004303f0077ef8a9b4c3a910c98a4099592e250c44d5ae230b0b57 0x91332418965c0180101b1178a8218689af1064c4485004047803f7d50c34220f3ab52c60830c17cf07a34b28119cc4480a1f6cd48119b022137c08b6d17a35fd8220a43f35c9311be385d0c1487e3984000caf12568ee8f573f08c1b4b4e264360fa013053e6f8ae0d8422b4e68c6f8b02822265002617deba232b1483626290 0xb52bbe36ae10df0d82d058d1af5a9c5941a06876cb007c34667c20e20da9be1b0010b41635f52843a05c0ce11028bc151baa6e281022883d55a8d8553148065b03761a11ace00288437f93d6130e3688b1a843a069619efd32e0671a277cc76106730c2092cc2291e0d5749883628cf1268cb786e0124ed004200188e81ce231 0x1036a5c9e9be609a941d841d0cb88bb113e71424aa474852971176227ce27881615d7b4be6d1aeaea090b9851b942081a01845b0fe7e8789d20b40c6a440da8fe666a52862ec44d5df35d5a5dd4121cdab98e50821460038f55239a46c2e10c9a5c88a14a4881b550cb8889858ae1082061228e651ae9f462800b7c04f841b81 0x38c62c18991930030b209a0d599485116819d2247d00fa668ac08206836916c9f9619181800039e4770a3089c1f4990fe3e835d0079d557a84d385cc408f6c2a668ac20ac481682081a032e33ac66c1874df072c9a66f990600f858048b28765661114aa4f3082ae18a01854eaa900caab91b281a1b0ab220c870d9fc64d3349) (l 0x500114a24010b1c17ac143c990201fa256895431222865a7f1177c2a854365acc19fc126ac0986e3d2f7358da2c7346fc0e3051270436897a560e0b940aec0adcc105664b502af3407e8ed70f1001387209aff3e81e0e3b05563710aa1cd66544584a60a9cac07295a1053876f112f68bf23268650002a60c008566b72bb052 0x13872096ada1550851dfd0a704c02e3e6310261b844d5df15096aaa10502011702146e16e428ec6ac98024188130d04d00815a5a780585c0ce0cef115f105040048312e680b5840bb22783b09c0161708280b0c97a65165436d7f8057eca84c194458e81562811d97092f465a9ce662f88723005a7c922a8a4c8a7d06711b1fa 0xac0c48661b8bec1b6585464c7a3e619328100422a0182359886550cc5b0b5016780202cb02c76142eb1e8798880c1d0a1b90bc5180516ad8e018aca66f99a5c3cac12209fe4c885895a58c400080cb255406fd23e11438d332899682a0e4415e98502e13c8ab146e28b1ae07275c8594d048161948f8d941b02600900f0c089 0xb84d098150639cb13240b6c19ec5c4308444784c91bcab34490022bc11d02d702d32e885d165a1e9c01842a099a2486ea8cb6592648e4044067b4b06f63920c7b4270201524f680e4303fc45c2cd06f27820b85c04be85050ac911493151e00a2d5a608465aa12c62cda1a707275c37116c48161ac5948f8d941b02f3c138bbe 0x4170885014b0392c7fe0600b86384c7cfaa481842eb479a72f072c1102e2bc1bcba344915e0141780905c61cb60b7d0ca03360ded741659d59841c88f163180837a7c5782b3a257909646111e2a8290e60e4130fb634e5e04789a22eb0e04d098083ee020c7b42a0330cb403785c04b38c9e178fa72f023c4d117587065d7d0b 0x32888a46da86d12486912e802296e4ad5e338a4c1005c1c8960a80cc01bc62b20177ba4437205d6318a308a4053c2fbc33096acb84e40cc0e582e75629e45317f170b2c8c9878489625c458d3830a25175c2d89a120586523e36506c19757709830686b5ff0921be8934a308c7659418ad11baa32dc8008478aa216148730720 0x5704ba9504008a4e417425aaa749abd52bc2f4744224c5552a1e496aff0ba32a54e872138101d3a4d5564ba650e25493d024dc38fb9c5de2f1465276d63001005c638097d2a875436a8275c87139c22926ee126c9c1149dad3144224d5d155c61305b431626414b448830627c6ca0bcf18541696ae32feac0c0f58464c79a6be 0x1f7c2483919c0803cb4e0a91995177a3ae1a6edae4aec0527530600200b8190b8130a452619688fe2c0a80616437c715d83c4b64db2df30601616af0802a11ac083862184b481d5aeb8c80404f48b80bdd5aa640630041008b9faa4693a9412efa81241780bcc9b2ef86326a0143a9c6026078030130a405ca4ce40dcba84072) (l 0xcbad55c25d09c2250811a33cb4791c1631417621757a1023471c34e5e0e587234e5e08e09ba68c3e083f0fa1c82205c20af5ba3ab82b7001702a10c1f810fb55c181281e00c1c64f003f4d51885e03f04a0268e5519a8b61b70c63368d23604d91241784719a55b236d7588220448a4ce04a0fc00ffc2d7421e92ad0210c250d 0x6145b1d0586da08c08808d090aaa0b59b5e396060c32791420c135fd1804ae93a0970da08c69c8e1e032c6e0b091c13e148447ca2c6140500c1c609ec7253827810bb8c0a89bb80c54d9c437a4f84c2aab4604a2f4060ec13468f2380ac0400534e538b4db25781107021bd75eab949f154134e6f21b1df2194066c12da55f5 0x57a334e2c71c0b661c1e0361baebb5ec2601d5a0468cbb77001e0861188b0bbad700bec9da1c13a0f8b3eb8e0902f64259a46c09d24e500c1f80100ff1cf71e17e006de37c94d42999c7096903ab5d73705848e09f0a42a8970cea230e834e1f5c70881190348d800042f09206eb6af6e62c1706919d42f36e06eb160e4ef12e 0x34ab300fc0a3403881300c3e6341133702a1c304a35ba4311b913c43612ad781289a9460225885e0620d43a439030fb386cb0b8057118da87253835151c940a8171727b432ba901122159728c588310bc26a3a4730171727b4c8b2c97a06c54822d3e590c0f8273ce651a0ce051a01c4030f16f984c44c6c13282261c2d99166 0x9720240b86df86cba30084732c42c4f52a42000800a2660602a05c18111a085c262266e022c1e2580c64e02e22509be62004a57a804185a35b8601150632a32006a3303a4005584e6bec90540b83929c00435151c940a81711800400f628c67b0cc0dd60c0d5e27cb1b01f28c04405fe5d1004e3f02e1c6b53b0771c888f0399 0x89e454748b2a390318f22e8125e83876699f4392ff9240e2cf2a90aa0ae01004c5afc2494385526e92860a64f2f390d5e1c4198011460881c542c9915635a084d6546560f32006a0d20bc66d27a8926dccb10b2d82a4475c62ea60a0750062234837f649b2c21d81c4ccc45ba08d4a9060446b5a138906726d218a30691b00b2 0x164403a84372ed12a4ff08ebc4696ace42b82e528c60ca8109080d2b010333734dfc6d54e06069c9265589900507140c1dc30981c808931c36bf5a2b880b2012a0400cc01009840b632ac9a588fa0e40c41e64016a00492c12050e21671b19c3401a09bbc15b65854a8b32831273419f5605c098b18f4030f9a26713705146b0 0xec01d42362019b4e162a49a04e028654ed90e4181fe0385e40cba462070a8d8ce021db65a47698c2e099b81a117f998028d00e20f478b18d377030150734ccdb7098f9a268d69f218017214254061603951a96c1c4a10304310e40041005a8b632ae10588720620802d47487200ac020141c8d00e20d0e9d564ac474ca7a76a9))
(n (l 0x57fc486500b8130661b844c0026fe8e2440f43f93d2b98c9acdd36901109b404a8b15d8f1a442e0249093438642c63811254830010014b4c320118839aab038a18108a3252b895036ae8c02051e2c62e0374d8809fef56297098cc100022d4092abe401204a34bb840c3c2c20d80e3040049b1762ee538bce10050edd0a87812 0x12f1a45a94a18732e20707951169f61502d1262740000488606213a823a3004aaa6430180404f7668132982266e0e357dc480663427413a862012aa902064a930ae25414400bec668a0074409012022e250c3987189fed97cde64c19295c5c0951016201885ccd8d0330b1294a6a02bf450f9c6892c9d404aaa42001013de03 0xd2a4931c313f41121207b020650198200047748e354d0034a924c70c4fd04489c390ee55808c05c5135706b0801c3b35241d27843850bc38b04ce20f45f8ac0480e62a1c31a09bb8c444cca01013dd1c0289106e00200032a9060d97cde5e339827f8948125270fe3940626938290a2011eae074d9449e9005c177d83a2048a0 0x1c00015004063dda3f97504a504a3b9732130107d033129280e5d4306202920340c13724905c47d027284e5a38668ff1e330c62c262c7430e62ec20c000c44ff9103d1f344c7308831f031b045806a7419a818b940499612a09136c00c0c0c8149103760280001229a899629328280a205829e318b621430e6107dd238d53400 0x2054010200c1c35ba7221b31e8f16f99e68b16a08c1cc036128954e2933424aef54e800d055c488029621813ba83ae1006c071850286087810a5de6140225c50c39b1e115ffa4c481c5e500807b38856592c838340bbc46d2f847400d03c4b8d001303945e38c1a05506600de150661bc0491860c0236481aa6df80c188651 0xf2ace21885b008211865a28bcb21387cb8b88b22b0016318d00e054066138e288b2dcbbe8717940201ece20000800508400809a187e804c44c462358d0f852b2c73019c08306e9c35c884cc7a3e679a2c5a82c0dc004122f3201b447000002c9e41c16c000b0d0c0be83f089a420019c36038920d21bc1c58e4388bf0681880a 0x332a239c939203bc3902c9bc08045c5055888f00c4e540e441c34809afb1f88bf06232ad6c2d41605d0e3477e5000c298198f44b03300306027bbc69962a6c06f0000cbcf7a5c9b18a7b0656064ed58c128780c8d32213570200044a862b0cda14780134b9272a200c47131ec659f106146b4b92709e551006090470347c90b8 0x14150d16b3076088abf4822b2d1d7e21394a956c349316a01467a0791059741a9e1d601d809a6b867a6a83516603c0d760226b85901e008835d833377c86304c56da8493e700bfcb35125cba82aeca869427d44cac541c34809afc17356092ea03c27d008ac60058948f03061c2442cc4103139e00392021ac1351f15401c4b9) (l 0x5044e0285048c042befc0402a067eb1d4508b3776b4d5ec846fa8a1115d8eb8a033b13889d2259a5a007f039b73fd2383489b1ca0b211beaea04583cefd450b8a5809c82007f04e0c04f8a15f7e02b1958eaa2cca372f2c22740d67811353025235556639826833833758cbbf40f35e50f0174800400081e819a71f3a2a6125e 0xbbc80d2dbc0e25a50265152739bd2fa39ca8813293801de0592be5889415170f02444b9c199ee7221536016c1ca09101994c310b60381501e802003200b53480e6000536097828033215c08095019b428f048014d4a0ec8a52a8395664c6839033af80208045c0083c1e958025fdcb8e80d1dc1cc60d0c7b1160b02e871be2b 0x2868f047ce0f7a1c48a64a0689005866e30c42d80e054066035342c069e7bd6ac99020004067640f0547019a8be8100f6025edcbdb5914458b511df0e12e49830182a16338e442cc1d8898a74c1b2c2a085f238af230030003478f478b04dc6239d38b66150a890c8a1297403629201a2b0038d605390b38d1acdc19c89e3980 0x2c3191043558281a829841b38f641b807513c8a15908df411601a3957148a5580aea1caa29401a73067bf8cf0925881abad606c21d0068ae04cca871afeb435407fe20020df13a08185038565845aad9c27c0ce2b40e2be008551421003f8a4d333ce294aa23a0e4e0efa0403d872a0cc7c55073a473dc657c010401fc300399 0x5983b11382b65829b658542f11998d840231c9444fd35a0301c92975806615078c06f6b9df268d45a80231c94242aed415a40b244cac9454038585833c9fb1fa14c0709520102160c01358d709a9470bc02ac383351665c588a63401981c2c3195983b1ac19feaf253289c5ae0e479c8c475c128d7ca0bc560019e1ab253c6d5 0x28a327a66820020004084a7a100270141805e2260835a0286fa1d528c00810fe68641bd1a026ee0d7c0d6d6525ab82d1aa89a018dcfe819fe8827f8b1840c48a88ca2723053019d830610d7bd6451d30a8a2a458b50581c627ed2c5b93b6497aca9fe14339a0cf8503856584414db388d8e91a057c010801330b91915013183 0x468ba1c6823620820a829c681d88d7730a30201a37804c9a4411a57801190625b048b500a8e2562036df886804804ad80a8e643938300873a50d2a808d47c15067ba7c718620632999560163316c0702a073a640e337053c22694a28596624ad416ab0565a9e90f22ef5712a386100100021a2f734dfc06286aa07ad4647cccb 0xb07088bc04e81b7876d836b70a98a430245485c4cee1fc377426ec1b3bf25145193140691a0a26770660f0052003f19025788b1d77e32d114301481e27809160924938afd1674a8619b01c45c8520858789e0426916cc1d61a88e84d411cf6a93708adaad040d41d801f8aae0314bee1fc06c63c0ac240135944df1856a52b02) (l 0x3b588d07523a5248d891313a79098b5453c74142071036920566aee0b53837756c079105c8751a8bd0506951858e677003f1b25786820d978ee013a66034204100de01c64410ac0140000d0350bc1d4bfa1a4b92c77d83736c44a971cd71ca13a3ac4cd1cf90b0f123e87a78667bb088ba0a7580e653406d4009205dc198308a 0x1a0eb5dc3f80e7b30a319de8a28c8d048a2a24320b36b0c5226770fe03e3f3893c871c0380018ac73049de3758298ec00974e40923e20342cc104582b67f40796c420bf8c040385e0a30d1c707648539479098b40dede3aa291307c7c7c801ca681a390214f881138d4ce15b01c500248159a81b5256032ee1fc1c6f82178603 0x38150147c45203e0d054514647f2a34c53ba0509581dc90b8991a0005410eb0a21461a003dc0a273ad4958a6798e7b33f838def18ec0497404fe4002086b01518a28cb122281911318a28caa00a41909181c1f0a40a2f191c800e7e7e2290a28682f208a1aa0c894ca275e80dfc90280159a80adb1ef5123f0923c950e01a167 0x6a46869d23819dd04144e3c6fca40ca0f17ec78167228891651b940d009f8f40c8251d714c76038f28e84b40e34647c3c9547132c1c5bea1f8148f01238713700e3c60a07c0a63b1b2d580d42881a1240c806829826ed320015040689cc0e02814c7c145fc71986b84289d1b35191fc070e0706629c813a0d4ce051034004a30 0x48d08c011af234000160513bc68b032090776076e6a0eb01d98bc2286691722855b80702167426a05e000d878922e536997b46cdd6195b58148022131907e008f6a17ec780950029201a00010804a821e300844e0ebc0eac7c3ea03a71fc2810281f00e8c0e7cd41d6039b1fc490cd01cb9a8039353ca2e46a23f82c6dd63508 0x8d7807004067832ead39f0680a3f3190150581c600b83cb144078e52534860d078922d235e5a3f969fec7804909059c9ca06828c0e004aa10ac170050150461c6043838be0de1a41e0038d024cd4301480f0c0efcd20f00868fe2908a21dc72809fc5cb0afca5281901a89b304db976686ca0f17ec7818d0ac59e83318ca348b 0x20581380a01a73b0eb47408829001540e00568026112aecb8e9e7303b10083f18312303802afd80b044112f7f8d9b8ce293b75db0a02c0d49431e0049ea0f8c8068047bc64186808bce6028048442a03cf17497a2ac1099d2ae4474f39802bb3a0c90fc3c6b41235d84186804dd33cd1659e8c43c01090a448c0e1f800954215 0x32798aaf509a70bd40382cf14562d6317d32d1411efb427069d2d4e0f5cc9968233c3e4671682ec20c1371bc01f83971910babd0ca25cc28dca1045a07414200aa070b819c07a6790082ae6745e16a00c8e17b011a1a7b11490911149a2d045eac41380a04ecc304414800aa22a03801005ff358d0a7c444d34222bf0178b526) (l 0x5540fd3c676a169930c80f5b1e766527ab7b901864b18bb413a6b96316b1559b0083a60210cd3cc1418f2600603311403209a07346403f4d4a98beb1932707665004203df2c061833ae98502558f803216c801d940fc19409dc74c08d7609c5a7e1456923f94317609c07b62e979aa3047f3a62acd815733a53c3651fce99b00 0x529023b0095300a5003b80d3e0558851860d0e652ed119a2f911ad4e0f9c0f8d551966ec2d1a18988824401910720372b04774160efa82f5d6418ceeb400c0c5826e37e6600b94605abc673072e9a24e2920f3cb50574ab932c799192209100fe0a46a919074d84049e1570904c42197c41bd6810631c416e06401400118af39 0xc87c019fc0f0192c2af160ee8ca4281e64c0c786623209a0734c9fc0f0192c2af7e17c0b82188432d6a720d41f0f54465103a46882265a46b98beb1931a95380a00062190432917c12014a8d1326982acd8019a0e8b4fbe00077da2034ab01f59ab49a186356e5a1cac3d4c1fe00f929589c659bb3435d8511ca104880343944 0x1bb343a4041220106343aec138c43432091001f79e6018bfa15031008c8244018d0c88691aa66b84d4a4022d4419a444280ebac0e498f3203c4288cd03f4cb05c29695233fc68822d98d1f316717c42b2325aa4190b9bf042090cb75169a8603320fd3fe9fb46403239a40d92d52dd8f81e445af8b07746525abc944c940f763 0x144d009e49931320b89602247101d2280212331818b067f6adc642ec0001a013e0c0175a04181874c22b4b905e3398512cc34040180a02c0e48b106445104e0b4f411b4bcf4f82b550d5904ac9a1fa64405c580610291e21fc08d8439420910013f0e80108c68bcd55d3500e09ad424272b5a01ea138a56d625d87f19630862 0x8e560503d4a573d73b00e53a0300d35cc422acc4d233f0512cf0c33a3bb89a0a03f681018e9f00c8b763c81cd0143206d3b0c06b7519e3981f81cd2b4790220425aca2a30c06b7509181cfe5192146097994ab200e9236187e0ee40817a1409c19318407a80a3059788eb4b96b53a242818811a1fdea5a317c7840fcc2148cfc 0xf54460729d033859ea0ae993196554321ea232155002ddae9eb5e9ad409b2ba118debf495858c2948f7118b0eb421233719b40600cfe0201652f3d15196ab07355533e388ecc420b886062c07ee791bb2c4dabf0288a1aa5bb01201ca740506fc108a5a338598cefe8a8cb5cc62c138b5c00068e0eb3021cfc2462b0125d0dd 0xa0c3b00a5a57fd1d4050b3dd8c145d02476d0a44502100c2acd8189b57e072fa7590126ec03945c0a4108a414b4ab36062675ae4c3a026e3786808ba600fb5495a014468c22120a4191e92debae9a81eb5ea28cc500f081ad5a1900554084222d840823042122a30c6598c00748a2aa30836bf50574e6573491432c610641487) (l 0xdbccfd9fa003223a63942081a0182b06682727605c108ab313581fd6d5a5f9146b92c3d47e04e020bcc2e088b657e08507e3161de9342c00305000ad97de0201643925e4675602e45ae072805830b15919607420c00356ebb1886ecfb0c152d0140302e0da71901a022e9c672f012298af30f5630aa8291840b82cd828eaca08 0x10640a0860d32500f81732d0240422ac0cd6275931e3ccd302802ac60087300a01989fb569a7507821d13080414ef5c93d30314132614661a6844853fcf810ca03bc449933cc3e086888bea5ae716b87e9ab74705119a0ccb7632c56b74c67f26fde35d809f0600068f5a0419cc5a5df3309a4128412143428510ce9343fe87b 0xc06824bd000e042c0e1069f07aa8105d30280431090c1a6489796812019a47d62688a420f6aeb0891c214010821d689f0ef032356eb9da0a804073f208281a4c8a4203422517e02fd7584d0b0112140a6524aa985a8112322a607e4420280dae7c69810f0c17ce0ffc0fed6d20c8136d5618716f806510025f04c43206771204 0xc32b0b07e01c085ae688656a02c4300415fd4091e22a09f019abeb47000068f10d1a71088fa55989f4c0816080e3c563c4d1f802019e233000c0e7603e80001050b01d1ab7581c931e4745415fa0fd5644700001053ad2e586585844bd8832ce4d5add326fda2320a23c673083023ff07904d1f0108626500420c032b190950f 0xad444c958cba540cd1c3730094bb1135c95902c768cce63f4c677b391688c12380651461a013f1ab76d2283f8293aac4274cd80ab31320df36afde3398713c86412b4ff00b7f4912d4090a07d1dc0d16a02098207a1823e91c2ace985a1fd41d02c2a05d9da2ea4c60120ee67ac8820680cd3c40001616803810b16110cad468 0x34141d875a607219012578d1277981579e193d0ca2071bccce6146e51ab7f592d020c481e432092081a013f119c1eb8668f02d147f28ae4c14472841040415210c5242420c1371d1146f16000125d8c2c5c430fb0618611533d74292120000df641083f80ad716bb661d020dad4167a32e82d00b0bb2db4105d09a5494c00776 0x324f870b610218a484800060424f38109d1b208467ad6a0ae8e13f60848cf12790d1959810fad6951080581a1c20f8b318000050228149b017378c93108ab3136afd682ec20ce62b59e432097c1ec2501572065460ba61fcd80ab313e7555ea134e17a80704142b7121000c0692344e8aed15fb023dc15cf836b0b0840230653 0xe3cc930d1b983584b3733cd09a83019004c2a055a0ce9628e51759804c0f40d609a83029a9e61900ab2f828014234ea4a438c18062364cca45be700126980cec8e8118b4bbf40cc3ac431094708f25090031e83d60c0086661100010aca728e146e9e81ac5353cc7c0c2030286090431181902af6356b069322b5021000d4dac) (l 0x80a7b00889580311e529030445b959f481078a078ad678a8100f14ac9e56f2d291525b0d7a2910b850d3e58408bb7509a8300e2a8305b6d6b9c0660517ed83586f06adae4f11f2717d918849df80a9366bf03a244e4fd6535bc8801a0323358a1a0c5cc301b46c8ea8217b6c0b48d61bc029090f692d8f657988e9056b8518 0xd29c188af1b04143f3340390d30402123c9424f38a6297919a6c5f920c1884c31822e80e1340616b3021c4e26cc604d26601c0614424244b0bf25b0d126bd14885c0f28a346d1e2fd2c70e31b2ed679cf98c186c0704c35341829607ed5cf086601109a2ead95c9603193850d829cd067f8b66498f408c130898716f9940e80c 0x6c7a4396a1824d6585a0c6c11a60810e4243c979c7c134352f3e76683062130268070ca032a042b3021c7a7e5730603a046026a629789b233c608306201c0804c09a030b59ad865535e8a442e143009ac538af1b04c9a189eda040340723270904247921e9e73e004408ff8be4ab07d21f422071419ecb0048ea203bb3c809b7 0xc0bc308602e05a309647a23681915e750db1d182000a1c11004030043b614368610baef2180db0bd2ee0ac2a8010080e81199e33a30c0400d61d0320159843005962817403587443851a36872362c981449865be8794c1b26918f44b00410800c1cbc80451b6bdc410dc3eeedf5f99808e52e84390c01090b3becffc0cfe3e 0xc90f41c811e513280c0081a4325d0248012ae14c97a20ca995a23017706b40e21300133c29c04978e22002c33a3289130390c70431502b483062179f8e29243e832222394ba0c021c4680d61cec9a1901d55a791ab440cda73d50469182630f94a8a3119f01480aa69d063a0467e6652385090f243d3ce0300204918985b0405 0x5ae802d80e91226cf8d061302892fe8c5703911840a032847918e8269c1d6639308b565968d25d170a0483586c321a996462072300b413ac607f800bce8c2490b70d8a6380d6721742a59268921be86b55a2089558a803fc0a51cac70d9652a1885c2eb2607c0c02d0a71418c01111c2f38f160136be2301950e0e811809c243 0x833ddca480b008044f5349d0c60034a80480403798223b45501c6b8853d86c6314d002a8020070b08f480b4b9d34688112ddea9d001a009040125084b16ffe8c0b065a1936c90063d03ac48250615e6c04414080a04032091d023013000eea0d938a088e559230c304d12110d3b2c4d06106056f13109150ce019b0b973e043f 0x734518be14f463f8c2ec63cc0a09a082fe088ed4d803816ee9a7bc98c7985cbe00242e9280c4a23d41f0e68be27615589828cf3189eec10c99754e2ee644547344f00b20e16633bea79d761630f930f4b44b84cf2411b26eb046003ec7042c28510940e51c00e0aa0a40802432311d009807b0717ba98c4e41394e19742a0864) (l 0x4996996002d00ded923e1cd03ae8300a467209640161c3403180d9e600f4282685d83d9004af95a81610a82e93d4b4d47c29c1ec906f0d8098ed085e088a5c165d8bb84c26c1c85cf13187d26278e69418e4067087605a14b0601038c98c5e07a8462d710d4623a0c8f020211e8eb046027cd20e278e8c024c0e40041389e276 0xe0f8506599502a85823ae4635af712f81038435075af80a0d1a6c9098c19efa52101c8c952264e46030019d24034870d61aa2080180a0030003478768530713446b5466a72524a700d60121255d80382627751e2115450508e64f30ed29c106a8361806314d1de41930c5e51434337802ee21f50b1301c0537901a009b225004 0xcc2c024a886040d30610742ba0d9423badfa31c854048a5badcb6a02ba0d942092cd77d2d2842150c6ed1665660c35e00876816a81c0518335e0080cf1a010cc809783016071e387e9348901700f2288822bbe150ca16b6114d370f2610b8d5c68027003dd314a4899d401f07c173a0cb35391502a8580bc7003d15242955e63 0x171322a85803816a83620aa843b2bcac1e6f8cc8102980001303da0382a0275519c00060457c4a118004076929862a50b9d81a1df200ce530630cd830a0021934003d348030598d9c5ee39896a040ec0f6b060983314407b4591fc28292e04fb27d00cb19b5002c901c0770c1a4c0e1a43226e19329831966b30731e8540aa0 0x702a8331fc1609b8b30a2914cc1e1e6010e079bc80d004d9128025c693011405a1e8550b05a60000609ea49a1a8874141003f8050018040e042ba104830ad0372da85b82856d4f91610009c000ff0791620112bc94f0a458be34d43361d2af240824fe24032fc075e9400c28d8d58001a3cf225460162a27d3b4df0a12c6166 0x9d340248210b9c38475e2d708b64cfe6448006dca5e65a08b4c0e143fc006172a0d6f8c60d06870ccb3198550b000de0c0c8764c7a486614c8100ed0fdb6cd3f0bccc65c507b4761e2c5cdc7aab2e3a1e018c333c941fca8b547b09c0800701b2c80403280baa10a60740ecbccc6428a8b7bfa825a51d004159290f25e4a0d3e 0x76e1a814281e358e4801b4903e11d72f0656d5006290b08004e4e803c8c7a1f02c248368ae45bc1a441c0b213c04d4a468d7b42e8af0024185b0a228dd7ceae54002920da2b916f06910702c84f0135291a3451f68af0024185b18d0ac2d42e8718969475f523f51f25091ee8b25900e061e5c04d635c5fff20021982c850b60 0x80f08ad040d40008ebf00019c98d08e014350b70c72285178c200138001fefd0f22546b1c91f025a51d7d48fd47c802d424f96a56c1d002c9297640383a5c279701358d717faa0802198b8d644511610131cf845e13a7004ccf7491950491a164200e43836dc1e3508ac2828386902c84f013449f99480241f98542b02c0ba1c) (l 0x1a065a4607014266218bfc1823ae1b042c5747426a152284c855c712a056bc00bc040411193e057120d85aab9947aa7810e90d4141b54a8a1777efafa53a59f0b084505f183332098870919080380a13336dc22f8c44023e8419e342b00d306710cc82601401c1cc235e49045823bed22f81e068101c0798d05866c6a074a6a 0xb306800022f3c967a2b18d1da18818c332a8330b0070208308bdf482cca4cf316071db4e29ea0e2c0286a0a11417c4a4541c430609837973204fe64214840701405410a848b247cbe447e8cc166363382701c0dc166fe0174b30732a0550661600890e973a882ea8500d97d80ccf08a18430609820d0208de12615332025fc0 0x5995019858038056aa42b914906d16f06913468b22bc00851069063da45a8ac1e0c68530630ccb32a854066160e01f520e00700601fff42878d16400400080cf8811e8906341cf32cec1580600d306098269664080097828e493c0755a45f03c0d020380f263e00030140079a0920725200401807f805de4240c1fe65300b415 0x14c0cc63d20140042cc400798aaac1b263d05306004182c940f9a0c2b0713c2f6b8274423170c5ce887041c974417d118a1370bfc22a829d2c49c8c1d2464c165dcc4c5aee324c12a03f27760981c863808a80000864f35cd668128f860448532701405f530fa352b14d4a6051b02d1c82a833002c382828b2480241620c40c6 0xeda866c3a55e498fe257e34a000c20af0020d0ff22b1512c806340dcb6a16e0a140f36a008b7266803dcf20e44a9be1423b489913eac60058759661c0aa1602dd6e5b5015d06ca11d90315058390c242a018a3054062b35630bbb494c000242d520a9d941b24040f274125ef80800978981ed024a601dabe45085179d8019d3e 0x46e3f349bf83cc73080a8000538fcc458e49541b8588272ec0980282400c7441500e782c0081903d06c01971b05824f241444b9e10990e9b34b98c6a62a4f0bdaa8810a01941211b84f416a07a36feb09318d8e5b476b90c1800ce9401c6a789844912e29760d934cc22451826db846a218a604052d18bfd923d122971ae403 0x7c0cddadfc1b83cc7346fcb3108702a058080da5892f595097439217d338a480b13c4c039051dcea483668e3449f39d917b53c3c25950d64006fce5cea4804673289bae36126b08280f74224914002046365425d0e485f5742b9d49035946c1300007fde5432bbf019c6c8001138b9b00c217c28762b2ec020001807ffe6aa02 0xf404a806a7419a95f789d06ca10e305400ca9130a3c40ceb2cde04000c080001a3d82ed6114cc02c700009c788010b449f028dba41ca440a76116e62c20058700cc98710b05831100164d262502a8330b00106880de450536cc52700032cfe4730482b2862a610194481864116163e4a128fd164f90661131b19c0128964012a))
(n (l 0x8540e45180e3c90bce064d805814efb225c60010062f0d81023b1372841e6391467d88367d685660800853a13835a9213b0d640b1b149e1cad4e038ed87913c3f05f066136281e14ee1368f1c4ab1500e7cd88518c26625c6001038a7a85f0716a83881bc130313e14acb24d1b79055a60300801fe82a2d547a81e714681360d 0xdb960ac8241cf50f1c95c542a4af3834ea7214ea9202c4f0fc283071822e38f00b13c042ba24828b39b0afff449b0d5653a8ad4e4a480e0165084f010290503c34d166c023cd1bf151cfa24d77092f4fd2469022b8e26c06c0714207234001941c745d42a898630998c00e414773281831f95450948263eb5f629c853a1ad1ac 0xb94607104056a29802a3b073b600205b5b8cfc4ec069830520c8521140801d9fc025090a887c869d0c6b43b985133328dca06804fd12356a36574a17b67f0485443e40c6b332881a04acfc08815829064026f2b376147d56182b2137fa908d65019437601c048317ab83252940ad64450c44c08508d7330d561cc50dc2799268 0xa8694a2abad19c92452579c10a0d44e8a0bf968fe7dc819515dc02497e0ac270b992014a22c2e88efa66480140c6864170ccc2570d00efdc0831f70424290fc0c89015814a1582e902206d24e81d4156ea0575234524cab00c8b61911c87dc1487e0cc0085452a082178715814a245a7443fd2423ae9992006983332c1424609 0x8011986f1a2c1d8ab0e63a60605340c03614909d0ba560068082050113a906e0f18a600ad64760e60902142330de3acaac3980946dcb3e2924eaa040da49903a869421a2e8332ac104a2889d06a2669c0ba194ac1f6a00dd692459c222ed245023f9032fb9913e40d400d15842ea2a541046a50239bee411bd4ba57150a69d7d 0x1db5858a9c1f248c5100b01dfd58ff1630c95a2d130000338f40306a16a2ccfccdc010a316798a60c0340e77960500c4f44004e028474020100f61cc8e74aa11c51f17c45ba0154cc12d5dae680c489e3c408c0a511871dd8afa2502a82f0f652850c99f00c7a3e6040020980071a00c0a23a9140c8cccb39d863f804b603238 0xf0f8a4348e2909047b372e11ddc519aeca5b5761a46d4889537a8872a601024f6247d9383fbd36ca4343e23015449091ca8124801af32e7804028d1c51aa72ba414f4b6165a9908009c05039d1ccaed427a8647c402a738c02661909dae424aa11c49ababcec999824fb7246d04cb9c47c08aa6eb4f8408ac1d8f385c20a6e67 0x804c8ce75780523c04689af609a40a6000461c474e96480ac1c4802e52cb331031afc5b01c0a8160198942878312fc142ca4d7e086253d3734008e3cc8270141fc0c48724642550c0162788aca435ae880124559a0c84b564d0625197c1ad2e4805f4c029053b58b59ac88442224d5d104272130d33ef4db21f14f0909395847) (l 0x49346dc823d3e62a76b3ce06c46100c2698c39c18c93841c2c1f9a0997e491b5f8a91901417922a911150bfe2a08021982c8a1a00b611a54fc5dda461b6c054542ff80133466848c02745b45aa09fc126801b9fa20591434016c0213cac45dcaa31a0a56120ce419ae0346d6f0cab9152a6f240cc04cb78348a2d449334588b7 0x14427003d1ec2e1070b01660ef9340281023a630c8c9a01e9f806c690de04f45820e02c4e059b780d8302588fb217d34c9d86d002d620ea9a4307f987064d2625086b2a8b5006f2792d892007a4981b01c378eeb269f407218886b5a833fdc62571e02803ae560630104004623be8300c000c4cf318ca62f77ce94030020a18e 0x8fa2ec4510008590cc3e583aa24002ff3b8c0a560d2665587064d281882cd6c43593c2a8540661608b8b50e301bd261542c05c0364d300a544b08c3618607a9dd6d8103c0a0c49a018475e4748c21c82e05e0dcaf04a318c6540392d58c0ff1a9f66b4b850011098460929540713b12615298c5de9d81f01707ca6354200d814 0x2c1813c93026e12492166833bf1c15469825f934a1d0eaadb4d001838ae40ec42560630a0af00a2d40304d794c010cd7b56197b98e85991f07354dc12c1b26830e35314a3b37c8798a681a86390001a022f1456ec7386d95da87c462a8289c0167477183afd109557d323268717eb0ac42002941c0c611d7c44b0104f0802d43 0x321048f070189130ff510a4fb2fa01c170578a1811b40d80e1a437801909974339c24582438cc0982b011a18c28008200d98e8471d6602c12fedaca156e2f15b960e3346f46f04d3bafe83400080b162458a521e40e0550720bc9ce1228c019f34604f2038980de0ce71d56f4268d3072c0211dac6dd06c019371bc00ab9c270 0x6e70330e05506647aac345aa4150c083603c690de0f00660235e5f43d810012f60d9340d53fdabdcc7445ee03003458b5166030021998e6798a6393954cc0a0020475508fc0b841c2c0e30da12000b18c381541982ba0d8d41bc32021542a854004240fd063011af072c95591de482819089a131e6aa1d00c0067ff86d0aa004 0x631a45e68da474070de08004fb0b14441b84807434c16bccbc18260f6040acff5429d46e18000d0b564d02c47622211c3480502440319ad002a7b560204a0188f81966a3731d8399e62981cb280e24199885b0330f67e8afa7e60529b83c54080793709e49116c1540ccc46940102f0f645499af2047c3c1331a41b4be801 0x1c101b89f556957e22c410c0904a17815818d7e18829811000252f45bc0861285e00f0265bc0265fc2fdd5ea8862f0aabb29bd3f644fac8eea5f433fe50066531377dabdccaac227030196b52f45bc0861285e1de00645ce8b339ff556403e56601fc7c350f915375301929b8a502981070e461e639d26a1643c4a109c80a018) (l 0x49f5ee9f852220b1474a1d0c49c833592aa165918251b52428a1df00a2c49cf034b8132b2013ec0c13e800080e760632981101901ad444c32c18045e0f3f35f9209977c028d92f547020936fe9049704930d820f7fc2fe556aaf648c2445fbabd513093c4c12f448a86c7e287e77c0284d7ff2882dfec9b2133e6319af78638 0xf035c473d181648697d250005b50d27c768e70332982503e10c095eb3104ab7e8a7a596a641008890800115ea7380a2fed5659cea5038c0cfc150f21604a74c840020004345a6fe1aec3853977d1b25f08d4089eff1542c601ee68983c008f933300dc7815c38c182061138080cc805d4fed364be85706e44469801084d84a3 0x5f48e648e239d300431c1ccc008692281e0240198c681a6ee2b6da2c25b9fe2c606113351b99c68e780c000aa085d80a8e6436072706e31ae1208b9d176212ac6c2a08a85ff0207a21e2094198471c474e96590259802da86af427891815808d18818dce2f0218250d407c0916400020759807f272f946322e100cd073260133 0xf0725272734b813eea25f68ac5e69ce0c6631c80088b8403031b0262220dc1cb26bc265a6812a8124fa0b11d818ca60809e8162888760d211c17827218b70e131d51671df68d42d4dcc18206dcb807635490b581423848332ecc4622dd00aabe94f40986097e888102430490021a423801441206673cc84002000404bb390055 0x85ccc3a882f1380eaa941260387208971407e06c863131ce24b568c18212a80202c33171c9ce71962a24f02b09c02441418d4ace218ff79afcf3018c721170805470d6142d264f0f33106a16a08c38c1839c54fc0601fe0924c0c38600022f7cc234a143188104600f2a33517d05e7f8880172804094d2b10927292780048a1f 0xba88018900005700818611cea8680bc00c9cbe55882c8630c43e5ae29b22f00f83c04804aada2505ccc3088430700e6a4981ee092b801df8a88164cc03624946303e5e84f12f0a8c8018835014299802809dc6b9986941260e6a43070048005230cc0630680475193c2006a0461c6b100a00400566031927278738a8d4acac1a 0x942cd311080684db84cf110b8c0a02003000070522171820001512be49c0554e65160708400412b111010124943e9137ea00101106c050be5c44e4a0ac068467ae6192b681904f02000060109282b01a0dca8c0885c69417330c100e01d9493bc8001f9d20e0126a36370afd4630e065ce91753fd5252849036a19be65a11308 0xfabf95fe8054137c697d22ea1e00006250722381594165c8aec82708541c01e004a0ccae0061d6c1e01004a185eb0af6817bd03e128835244a8bffd0b0afe40e0c6225d458b087241a810d84db382e135c02a09a6bf1d22ea1e0ff94b068b6cc6a5bc0cc3ad8100000983c067f03b202a078115804e015c24d07c0110ac12b08) (l 0x792d1159c60107924a2c8d702bda185ebde8817630e0012823e30b2001b00171c88009aaadcc58cf1859172525a0593ef1b00079d23559b0f641781282181f15348c0b3065cf2e5834598caf8fe10002650066530005af850f00038935802400200040944dfc83b30aa172cae0066e16608894c52679be41cc0601070c8a0a7f 0x94b82c12449d25de68ebc1838cb235c925057b430bd6022363ea3de88c03e1286e510c1c05304e76a8823641b8278e2fca00ccb30181da00a6ee0a0ae3e41cc0802412631fc200089b859822253035058106457282cc0280cc037c83994c078041c3ff55fa822e0046c6e15904d93349225d405d0e8c05328854040ca960006 0x97c321e29063d448f2b4000ba00b546b88035a5c85cb80b878009d89a980046003e16b04db973b06900211c02003253289c83b30e18e6a10004207c0a77c20016000e83143c4000baad0351720b022b07909c05880010250c2cf001c901970581744b8d732e20833d23ae351ac2988118129007800e0b0f18591ae04e319e92e 0x3c05c59839bb81f0517b206cc63bd90f047001843e86102d7adbaec6008b6a14c0cc3e128218273a4c20d931c02502459810cd35cfa458386519260988e9144436c01599049aa241309545262640b30015802817631b30c0a18865323304c582044601f09456601fe841f50982403180641800020007c3f07c55484e44717d5a 0xeda981a09d6298663e443299c6e4002e002621d3f8120343238d9002341e0df12d604a2ab0007194610b8b5b09ceaab4ab730720e23a40cc940942181205fdd272035a3768726cce0c22438000d60cacbc0d41f0a602bdef49412d6570e0000005e9391645116b41c9c1c9886c2708017a4e4aa22c84421f5198048dd2cd0482 0x526a9bd901501165a0482507207983844b707eea3e627383c0cc0300dc227c4d37724d1b710cd30c0d100140638607fa6593060041b7443ef054aaa1b0de23dd635c9e89041818378220a8dcac685608a001b000f2a8b034bc12ae6a46c67065668a6eb39051a3af557e324e5b91cc07c250120863a40ce82c1330b471f0a09d 0xa72801444ae60a88632be4f03881b252b8a0010e2420f281068340f326dc2318c13715c004940380924e04f32e4cb88c1132d0241282e6618e021d6be544929424822f2e09044c68046b99861920a931f84025225e85485cc22cb40904a011821b84e4a552123e115402898c09489371fd6f102a46ba0091c012518694a08f20 0x98800102534acc2e9e1080682b1ad425624a5cb26fd564c16bd1a21101380101140e23c4220014217a1644a90eb282370619c6240acf09c1047415600a7a12825ccc642ccc19600149ea1c90acff83fa91055149c5cec12e304010a4f00924e5445c93c14ad734e50028895cc0632be1c40d945000810f9e502340122e4938b9) (l 0x809e1290a2f9ac840048a03f0f001c5080d08a158160230e3477c5ac000e54318b3b041d2631867660f37c83984fb3c2b9250f027b92840e18d427223848332ddf4d0a1f901c88957aa6473591e884034200450580a5fe2c611c26a98001000204a0e47350cc2d37f089028380b90b47f88d21b223801021f2e52e60f386426a 0x4b3309d252c860fc8703114c283bc6164f911b07d46603e2a68860fc66926cb0152913c02c0037a12a55950d6f0082632a567a100315010b8503186c20e5aa880fd040c2102cfdd0a6a3383186e2be126800444fe14c191e39266926c827f95351b26a18c82b370801fc0ac3e90a601aa8ff80d092126467c8c4ccdb7298dcfc 0xc0ccb0111298108acab1304641262c092a8a0413088848176311807c1fd4d2eac4c1224320935128167c1c225e843303ea13048003e9000cd5aa64126ad08973b218c240dea43049f503481007b40107e043e801663f8530211593c1ae25cbcf0846c0091426ac4a4ee0e357fdaa208d906e1c5ff181f1b945932e7c8a00daa7 0xc021fcb94410a01596c888072a6611c0072b3064098445ccc3b6843ae445c8ddacb867a949178945728d89b232e03a823278e2fb558d40885700065c0995ae04eb0e11c00610fb586a894a0ed2088c83e053160a62460e68dfa4ca0c241a61113bd280663804a10c10da20029b7f26ad09d909037a90c1a4080c807b4013a80f 0xaf198d6591ae35409d5ac2081f0dbac15077b1b03c1baf6a1eebc66359646b8d03344a726293d1645511109900fa8cc2ea812374b340f06ebda8ee09047818c2e145e6e166200323d7ac045b92f64146d02ec614c1cc6c5f8be4510220593301987cb0e54c60ac04d71531ae66190eaf9b8649a36e9303e12809000022518062 0xbb474871946e2b991e4a1b9f0cc630f812070094218d1139ef95272662e426b318591714f9749ae66196812043aaf5985aad0c2e46b85902859b741dee495301bad7acf06d401149ebc627ce6e1fc6c8f18591ae3541a8820c8720ecc386817bd2c60b029839a37e111e12825ace015c0001f09436eb0541dec6c0f0c8b2f07b 0xae0042878134ed0f21643184f2401002e871824b278c3196c14458406c405b6a869449e448bbe801f09241788706ca5554a5c8c6e50281f914699a3ae1da14cdc0e643a986dd7b5200114051bd24f4780e40f00254b595c00001f18790b2025fc18c29880166445b04dc8242f40d84abb8d2639839008a1a14990ea499e68db 0xd053321c0c63584caa0ba5018c240e012899b4422fcb9200ba23be111bb5622e01200a80d2e03768224a00508e0000d1f060ac1880cc637681204a2f038c8a1a82e879b449304db97038780784c60a0ae6c46c378b0444801a45591e82a0d0e5924e4306c88db72a0c3b45e0719882b0450d41e6498277a2de07800e0f08d00a) (l 0x86a0a28695ca13a21452843a1454a681e44176805059c06a5b00555d5e44af97302d4916e5023709c435257662462e055d59c050150034822002533089c0c045d2ab0fb429ae014db60286c8448200a0036ed644b606328c0446709183403925023cb82fec04d83404774985080a27422524c04cc310b530192c4d3a2489180 0x40b142b5528d71ac03af723242b2bc36a8f52460348708207c0a60124df221048000d03202e2a6db1ea0440001a1703c4045b68c400e0146d8f50c35c0ab034051360cf4025063b61b72d802a82417066d0dc077f220475f02d4a5122f6e37c8240dc4e8ac242868a505db64e69203448c7c80a00e0344cc53321f385a094d2b 0xe5dd3074dc0531cdb60d41d83124e2201c14828d882ed00a0b8c57faa7d40ea555663c3a40abab389d36601004e0ac6a2aeb241248ee20880f90fe9b10f852a22710dcc48b53d6ca00ac2d90145c00cd05220b80837394178d98e2bbd8c6b3452145280f220b9514041b98909c40aac895f1ae1700b5245ae4709d294ac02441 0x2af48150c14fcc7a0352e4c8816a08dc05e91bf4166d58500a035053b05374148299bd2602b82ccf40ea9454a4822155947fd2b66c85611864f1c5f0a5e0a56d888978527125978661ca14a385e456e460d48c95a3c35c0aca64db60061924c13714a3aedcf812a27790632148c147de9089d81a841570381400dc16a1605d21 0x434a1a80914d417489c1c68411731ca0f8321caa4e1ab409d20af621d49aac6a119eac2b61dcc916725546725610eca460a498af644681cc7c40e95629430c23717f241dc95519c9042ac30fb41209c245116e045534e809b8af03a5287019a59c288a9c885b81108dc2710d127d0f33a4041032151ce0ad0b70137e81e44169 0xedbe13344bc4349ea0b5786dc0e32b18d1161a80a960006b40ac1a147735a244c9016a6e1c1aaeace4681a8922900f81606dfdd5dcc28d4a283e1a013f14c760e6498275f122c8022c2e82bab848a2110500b7076154a4e64470d03c882ed00a095835c3b99202d4abab38351240cca5102d5911aaca3361d7229424927a843 0x5a8bc5c86e0d51ea2081f02c06e612afa5baa0555c80aaeb816c3a94d0aea90dc038dc3fceabe2700905c04a11c18c905c0ee80ebe0e922d4852282d4dc02a22c38cdb7d980d21c000008246a174b80482fc124050ac1380553610ae05a0241b43c5568001f82a7a4e5c0c1d0a4814394208347924a4000dc0eb9dc00763b80 0x69ce0c60223e000707e661e00cc060087e11f02441c2e0000530580ef914a8c0e00c3c019848010480fa10884c040940ceeae82d39f0a80009b7210450144ff35e7a60204a22c1053b444bc0c1a82e8618306cc13a45170010199e0039dd148034000093e87a1b83a68b0581746cc032104e43f0c2ad9bd44806e0482e1b435a) (l 0xfa9076a2ae0c05423d6640600d09b7960012d8892d0e0e00d802251cf112020c07681a5465d04eff698d0ac08e8c4066318082000900800351b988c38c2a5466d03e0e0008450234f9c7c7181504e7998fc13c00c3b0f9c7c0910701603be0b6cf01200cc63768020801a838c02000182664700a094d786d03e0e07180109004 0x5383099b6646385634445691e4851b6a0084aa369f516209680a616bbe124233f1c038690de1c44341802c40400504c614bfe77c2491102c5d1b2069811aea00120c260231efb577209901ad4eeb01770a382fb1e0067818018e1a2c00dc8a038c70de1a44acaee436252378ac4055f6381e0d20ce73c92007027887e007f822 0x3d222fc2b588bd9f0a0c3c0e000111846b1c4908233c8a82525881b03c0f24dcc31444028b1258525a0094da348b10c000c079bc0ca3031d3543f26e1e4c3133cbbe444028b1258525a0eb6051620fc03fcda7fc030467d55f882501f0702f0028b11c44493fe4283c80e1bc320e8d9e4ad288869180606556d302b3a574011 0xc32579b46ce1240f488bf05362203c0e012801000c1e1a8a34112fe4100a8270995bcd4c3384901128e274a4845bd40a0c7a401271be2300b0c06b140300960048a357f30d4918648565e6111a39287da8202980028c1a119e080cc0140f03804a018628e0ab6811390674a814906e41101ae0830c0c91d2181740960649a349 0x1a711ad2e396096e73a4837a381572bdc7b07152043004b2e806426150e0e8948720da0d872bbe10578e2f36703d249045f8883f13644087964b11a2b44382e00a3381e90e59b4f41918e0603e000139c3c0e0128c1df5de74609ae6e51c429802ae28669db468c3dd826235a5c224e7490325d0961290222467900e135dfc4c 0x4258010cbd1ad4870a7405a7483600a2b44682e2584d40951e5f7c1100a6c4c7159b92faef33884d7370f24a416f779c45b04fa825a0afe0af6da815dc15cc2b7919baa03619f43ea040267b66c00f644c2809b1d044a8719d06c020c0d7b03d114a9c543fa4098014349815bc7ba2f0aaa14d8a08891bf4384304c7a807c2ae 0x5a0453c83f12e80b0e1676b9a9c8862f050c2543d24094b17405681acc8186d6ba4c0286d385831a6870da5241d0003835a5ce4255f2587c2501e6dc64f215a0a04684b05c1fa8e224c04845a3530c1d462778a73307e581805930301e0700944cc42e194628123790111c6412a5688d0960b83f51c4498d1d46798a60104a0 0x8b3c418821c12649c029a84b56d00295a6387ebbcfeacc8004f314d85767855a6d08d05343c2568e3aa502f1b012c68c5388011b8b804b9c010a9af82383f00a0180d363960007a449294124671600a44711784d40282e0f3f014b02c597e40128eb36805a36be2a056860600c3d12c6198720297804085dbde80404ca8889b0) (l 0x299794b90b975c0be5618781084600c0748795a60001750b2ec451a04d8297b72a031846977add07f38593444348c6a1784904204aa947662a206764903fd95693233c9c07d6503b2dc4675ea67505351015a266d6b8386787d655a3cb249232348e4217855a710cf3001f59a40914408f2cbb7231c2c783edd7c808ddee8023 0x318f31e8276084e68a1f66d6f89085ad535f0e37de77d6713a301171604ec8e1d4131e844107c90807038185f0c81801899800060e18c4b261b086d370065ddcf300eae47c021c5e818353cb0e1f94aab88c0c4c6442d316b445dad5801c26887eb8cd0ac00859f059b786f18e8c7029800f41a21fac5a25878cc74bd2649892 0x38a7a24c42286013dd9e148fe5892299606e4a751e51c4095e7c06761fed32626a700728a04679d7717a9813bf4bb4c024d6be089b009de69b23af5330c224021824d8c102714f4a1b5beb12e33b13fc719e3b5a100a098009b82c252c9d89f0a4286223531081115138814d033b0ff6e11326889c0012c501f559d7a9804ae8 0x58de89846019c460a5e86d0325e8ce99e06c0200c00bec3e23028143c2558047d4b47e00f00e132c6880c01e118007fe622170b968443969c1026ff2c7982e95dc0b4e009e125082a0d183460c9809bb6844a4a005a50dadf1d10e0f8446b4b81404f741804130267fba97a3181599604afde5e6172d11f5e8c6182d6870b461 0x82d78984206c2d587d515a15853a2912f09695e78122983603e2301a101d1c810270d00200c069998428a961e04a0b2ed9ac43d96740405028782100d0bd5aa25959f3144cf1362609b408423119a9651b4b09b83c012c158bd0be7c71e806f44c26711828da064bd00becc06741e00817a06046050287854b1f50b2f773ca30 0xfd4312124c16bbce6c0e804e520403c9373427a04982150c2dd82dbb42fd04acb425ec8811a4081292c21e43684d7032f33e5507800c38b7f3e029b1101315a45623c8692144e6520d02b8f043154d9b8ce421f27507e14e8560844d979cd83194c410da00010251436081321c0c3b30dc576ab8ad7a0d09040842a8802982d9 0x82d1ea000e110237fcb60d622a6e451b38bdd96018e4c440600001a05304199888a31a8b6a0b06a594f82118ba23ca8381168a80042502d20848605162018000ada7211a43b50a885e156930429a7ebd111503a112ae1032d68f0b7e6780421c114caae1f59809c02108c76585db2b50e58c88446e0539611e8600e8cda26c54 0x9082ca895fe58d0ae19e688ba55eac48c41d89c87a02c1a55432280104f71eb34d54001ea9fa85ac4854bfa289130390830da26c0b81f213811a46342986a982c0080c09308542f5e88859f41f2b49e99f4afe49413bc020b490d7049c002b9195570804830620f28a35c96650d308542f5e8801ecfa251042430bd70d451a00))
(n (l 0x488025e3e48418ec620c205a14c0e033072504889acc1cc6854ce4226485951a14a6005b000e0330725048a909c03888c40d6d3257615244c0e44e46389f0665840e0037855c847f82ca8c424e9204036dc029bf2dc3290b57cb681c49fa5484e023e12724ac1c94383b83853a418df60cc0c80df8b21e55858463102ac4e1a0 0x316e92d836583d142c8a76402daba4c400be45032061459de0048bba2094d83c6f5065441b085710b474e73008e61623a2c40cba4df61f4a214c004e4842209189417140202c168f185c480321b63d4e482d04c324019ccc4a9c9453011042016d5d1140c8d38272621b0b887e0520c80b8918ac049319b7ec96a5011dd64209 0x404a980430c2250c15b30e0531663ec1089c90817069546de56024802c381c83853a408c4e0249336dd800cc96d03893f4a909c066727849081188ca09bb17706b524c981c8a492b18e0e6a352840019d5405c32a5a463cab0b1880b0021f814891895824ac82b0835220111106c1e31eb1d8316c41840b474c4ff8bff82fdb4 0x160d6a260032f0a42c5c0719825a66450db72d896073b0c1289ac6cb00a1180981e00c726298000d199d7428131160724588017d3111457419059d742813112072497030a2300601d71684f1067659198cc9843a6f505a1a0008751f60158c2aee04a048a0b2b56e30b81604e1468da39826035a87c822d231383ca1a549308c 0x9c616464c80e8222428033b8749c57e484126555d56562002e38a85417a92823ec9713a8e30b225c45421192ba89959a0cc2a20bc2d49f1731023978e2fb8594053869b94a2c09c0ab429490a4112a35a8e0a37a99480c4f7ecb0bb6b10ea3243418ba8cd06f075e5c45421194d0575510661394a2c132ba9162214988651c2c 0x138837839e0eb8202f9f930001a2034304e0a4e6139a460707850a8513f0f1870a7304344023308c5dc05404038a99818d2c004660f6a392846310407d12c116a38a9262c1530a95b38bdc0e2462721e9c982cccc0209eea18000d001aacc0e053066148009d02099c059b1948208046b55915d0a04c45818b38c1481713a87d 0x318940f910a22d10c1b84a2c611fe9d0368c484e20b0ef03e40706c46e27a8902734405b04e5acac344cad446026078740afac614041b98909c4161de07c80e1b8a734405b04e73cf0db82dc190a9848eab5793a03fd2ee89453996c8e02739e15c96e3c7cc24805b0031b9e2dc7a81532859c7a8db1e3030242dc45b8898ec 0xe970c5a3064d2330856cb07e09409071a4b7f81cecf317b9140405f3883b028272031c98a64df85cb66600034006661ca1e86d8390042142396b20f00830958d2c65105c548083702419c0a8f41de55820d7037ca5640f2e40416e0a808370242d89240f8321cd15e438e08ab942742e87a00e7870a1ea4e61f0a62982203977) (l 0x6c524c3e44288b459e095418211686c07cc0e0802408889cac287f8255060836208044c0c124ac2c9875304045e7ac08474ee0884843402702ac6c52981f14c237e2b26318d9610c10c7acd31f86dfb202690481282d0e246ed42e92e62796a16e36a4ba9bad0c6f41b0bd7e1c6d205ee4b189f03e5e820ca61e6a62cc184d2 0x110aa0c10a60d80f9460222463f20381911d0842ac4e4841c8362927516833b2050b7e80804a07864c020300582950c7ae6317f83418dc5d12836268b59563e61341c98c136142acd6c014c54520c76143e33280b04c00424943f54b0513300201645225e05844c83198840981e012c30560836222d2af721c80f9251d204627 0xc10b54c1c0e000ce00f6010d000389cb33028063930007a0cc215894008c68f40c854c2403be850220f0a141128e4ba90c0d8139edc3502f0656dd63628e044215c2e793a3581c8d424903e1a86d4b70dd72ea431bd06c2f5e36902ec6008af407c2505314c184c8f34873b60c58198040c9ba44e42503c02c1300104f76cf82 0xc76c9abc26fc7c5839746a9c861aa83ae65000045b30200729bc2750c42bd66410c0e43e8fa1e4479144a392ac268601f18500105204c0040582029241652f0035a3310813012f53ceb0405f380670e441ddc595402760e1ee40102d4f4198428020323106360d1b80b41919d7a992463390c834168f5012d9c5ee11075c0211 0x12c17de266ff30a944ac455c5b3586cb59f309a6304d09b0a00844b04c0e40c44f85208a05c1105f3b8c01109db2a8a5c960313e5843880904402db1989636c286a30aad2ac6171510a2ac4e76112ac12160ba800c049ea80378aa6d8a58e613e0e43884c14e0081890b0d01a6220720086980b297852233098960bef50d06f0 0x289c4bc84c09007859d909314624308001cc33ab67171cb4082a70e602270a929a1d5e040833787603dd98a9b34e421613ab1c48ca08157273d60681060c4c60fc13c4cc08011aa0e286f06276385e39c592cabf07c50a0020ec160339070b82700585981c2c17500180900de3d552c3885506629c188680d3648070d012ca13 0x601dc41a9303901aa00f608d1e50008539888a2780480718e0c5e178c1566802efa5c2c48354e62478ae7bee803ba805e058504293c024b4b9cc00194419c1fd85db0c3bd58175c40a9d81c806442a883385c20a16078b0e825bb06c9830020218603983d012f9304d42e9b024b43d5484b4c521d00002000e69790800cf8a77 0xb4b084512ac1201c2c175039050f9a000a20261b607d54f869abcc39d19c42a819000098f71c471e0332054a80cc408faa2f2a9c04aa4858200044d060028105f24d332280900e000228498900507004c29cfce8c0bcaa82431eb18b0806f012f22d58e104a1d00671100b03210a24b9d0292750445e4717403881bc2c1035a4) (l 0x1106d8d0f0e746080e2070bc8e90e140d056550e0823a0ab60969b852209c18571e58ea921a40c2175a7c4788836c380f786b06ae9e2a017950673ccc7700891c7460057a0e1611345cb2f005691e3d0af072cb09850381759842e9d00414edc02c817940624400c120900e16050d057018018240aca17d218ea2eb3088f1c04 0x50313e3008ecb52240a20b222c214b4c82fbab4b971de1624680ce34c26bf5639a8b31f94a4000038462a58970b127dd2782314b002c2ced2c7e54700302b4c99a01e8698602f9c20104a0c0732d841aa2761a24650313e300a0ae040e67261d01453298ead2030ae3cb4a0b48c2175b804781702a52679cb4715d3e5f84886b 0x78018009cd05f0600407acca00cec18c464c9e4067307a0b8e4c3a00713270bf49016352d01414890d39c8465270bf4ff2480ff2a0921a7d8b21ce501f18715e62dca488bc74e207b0004e6901985c626814819101c7503f2b240010d0a41ec050113cb800feaeb0306999c02b341b1a0dee160d696082510c738b16195e9136 0x8710682bbec015e2472d61c21ac7455a80105e1c41a0caa5b0af0c42d4a080484d26aeb895dc6c1b267981fe9123c7e639033278598f44b0540660b8e4cb0264165020b61a24020d0d2c086b11c2c81fd46055f8599501985812376a29d47c5918bc8c55ce09a00093802c8290809c0c0b32237449d5859038aa8b0001006053 0xc1f31cc4b7417cf306d583c8d932683d0d548df922a119a92183018901910a898463228b80e80910845e190207307acca6a44f4400ac008545300760422270a90a958122ef010e2b027a5105c13841469840a8200004c0de0d5ac81881309e527018e601171c989c0e8093981105d4ca00832d8655434b020205911700a01890 0x600ce30012cc368809ec4645be809109ec19819a4400c1f5c8c9a4200a0400a94a92185de31f4cd64e028420d0dce134475c6815295243080663e89a02a802200040940309bf9704e10522e484698a704bf080262ec09084034028008200d314e18a87c44e1b648b22b0b50e2f287103d8c00042a28ac3b0e70317f45a882e09 0x2cc083a63d60104994075720489a9f98a0564179c671384fc36910ca5b00034cb0c4bf0289605e2462805545f39343d8042bc1e69907a01874d62d1380f734480114cca328188983e3468960b0640abc2b49f8b17d9b28418010288e00326889a64c06628688230080f4030e9824ca570469870a81600012b44e1050a944d1a 0x706e999414f65a2110a280000eaa7b1a61e6013d97d02051cb2686aa22140029c378262ec0908403409c080990a71a60d2aa1abbe46aa36ec1b260438327821079403599a811871a3bee982584453328093150f89b64717c4073e7027a278140ac2d438c43950285005453a592e9d82d59ec475e0a7459d82403aa078a20b827) (l 0x2f123df82800499a205ef0ea80a5a50b2ceac5a4611c023caf0b1808f46c1205f20012437957848c5076c58d1e184e8d5783790bc248ba0eacb2cad770017aca909c0506510dc80e42809746da48f1246ac06aff8a5b1d57e644a88422af072c0a16600022f10f2340cf341bc0458a82582c08eb8cc00abae1960d930203d00c 0x1b26699663d0ca026e2f9c82609f2ec62c92300823ae09540dac561c28385e4068e9222d5ff60810bd247957189060ce27e6311931a0598e8b1d6098f43cc23577e23020220430c04729cc4b0550a80cc2c0a1ba40231f0d880083eaf8800bcab0e0b621acc42d4028a16240e20d0198581c2017ab08c736892d82786216a1c6 0x2c9106d8c39d1b804f87c2a01d415e004087f1649f0e4130bb0918c3e0563cafcc8a538c0013c719e52cbc70e0025c016e60be0283b96286891821a72c4f98f21b9510694169184261b611e260f783565201417c1210d3634d10700c9181c6f7004c3df80cd6af089c38268b960648c0016720ee41c004b80e2d4f8a1a220aec 0x3806f043188130a41140510d0f619488d6af8eb00c0201028ce6286098240239f4e6669ea11e123e8c32c7a024188080b304ce0475d261424e9162b822024801123205587db08048d050328188982b861c00891a34140bd3214d1080458a4789a22eb0e0372918a6111e1008b15cb1c027c263c56034a78080c223ce8905f31 0xd6b44a47ce7d82abd58b18460302044df9c5ce80854c5a22fc405e51408e1bc13051aa48584e028420bb1340120a00383179e64501201c1300bae8c400c65c08a024038260933b09cb9aa91346fe232387604c146090e344c9055a9d8e0680c0011cd5df188112f9c9a52454e60180499420844a098e2b4c1f20e647a9c64989 0x16142104cc591dbcc85216252e004f82ad92418f640a15917e84c3243d891cbe85646123389c004d9a64b8dab6613a89a0060a401c18bc8d58c0900ab558bf8c2c1267308c04cc5d025846098042265092190001a04956985238c118a482ba8038f919219c44c0004c0082437949eb5a249d59909c32c93346ea9ed2a4b09534 0xdec6836d886110bfecc8520126c08fd9ba9335e71b34cb20a02968f0a4040812a708e4e8cc841a38c9e1559bc2f1e2809828c4334c3024611189cae50603d600022f0201609339811826a1864523130ad5e65002502119c4f00b02fd83548f204417dd3a1cc4027c156c804018692e1d38c040a58919428b28188980bcf0d140 0x1408126519cc04c321138a511f2906c0141bcd8c48064378ca1cb546273926e962f225180184343d888bc6058b140ca13006070d496142233c02c0404d386030388980c08c0d126831c2f1c6b4c1a158012f146b2a78a70b33906eafcc98465920a4b2b2c82831c2eb14b1888f0161484f00702012aa71864278102447eeac90) (l 0x916c4c8002c39f8fa3141183d84d0307a62918838982c60234650461784029d4903078da4c92c8d2642d8fa2c39f902baac972c020702ad80a3102a7e240651f1d340fb6382c853e88a02619206828c12f39889ac50d1094524c130c984003de8034182c5b3244028d91ab0e7e328a6816ed564e7aeb089a5cb7d18a1a202825 0xd9fc6830bcf518184cd316ad3340c4bf8c55b8d653dc846476a0480b32681955466204c889022b565008c0840c06d793460d93029118180cb5a9cb250601d093000098c5ea988c71bfd332811781017d45150c854a6184627010025b4400052b6baf4d5c285d53f2c951daaae0a88ce34c4e059e40913402bc02ac6713834c36 0xcd0601c86e4a314e2887607c283071a98a592e82b40d6642f04186cb9a1c81c3181b901cbfc0c0518a718c06c2a55089e42e60020bd04a80c4ec2020d48f841c5100efde089a766d6fad581404b40cbc70306d380097332142206b0d8062760c6144152906045381f01a941cb85190469061706c6300722a500b302534190449 0x668136098d4964ad917101800418310bcf6cc3edb9c9c414c9063988354ef23e06029a08804b72d1bc2f1c30f82854016b5f0470f632413091b0c058081cc41aa30137a5b51f0a7002dcbfa2600d73418e025e24b694bd231d0c88ce45403372e2a31123b735166602a687c00d6ea00c224711f1b284185e7a860d6ea0c8388e 0x70d0f619408051807f3002134d4e30b594986c08f53330081530102135e766261a43f08e87617c11c378100f614625edf806236300ad41dd89e8f95080283f09980220e1700bd29cb59f3036230a1448e87200814b1f560e40315351859838e5929349a921eac1eb263c127028060004064d7c75986d6b8b850c032f2335311a 0x811966962a258000045ead04400448c2b5150602f40000305029a8b242180611394c91a1a659a582c1d9a60418310bcf88c46026553d308f06b4bc86a981015146250b5462271d2118740b14cc0200011ba5b0a722a018acbd273906275a69c4268650831f063c358a1bcc118156ff25809b10663c3599424c4746cc3a2d3f31 0x58559802588737e1504b06415a35af7c05e647eca5b1ed2c285d6600503a87992602ae3a46b21a060030960f336bc06006316f3a920610bacc00c016945850c5e1e56740c0080c21802cb140ba01154d6f210575cc120d6ba0b2cc218046864103568d6ba46610c056691a2b4f88bc18b57807f8e58880280609afb0b60d9343 0x63a0831b80623c8f203bb5412c26895bc9955956b61af4522670396af0e213ca482d886b138b50235390143300800c1501eb0002679e2a0403c52b2795bcb4a45496c1acc80d7a2913c4a4c8054883120300c22760d932a82e1f350cda72cc3310cb0544662580e811f594d6f217304c00d01fd2d550633014b4a1658b48c21e) (l 0xa80cfe4b2390017b60da746220b3578580561a60c05ac4c708d0e0602a896383000117c46190f32716b2097c8ccb0811626a38078a8107d01e144fb60d60d5bc42094620549220061813e066219664e29541985802273cd2c074acad3ec1b260415318d45551c8042e57886b081518815248801806c84103cc440601f1378b3 0x2b706d2f2014805d9e7459602fd240c2175ee03004b060538c392e801762cb308600da1dc8e41302892462cab0cfce420cee918568024544183117a0c034ea6179e0b33a678041572e820ca99a30f4452a7908d1e414a8d61e8a605702acd3e68c24a598046bca87502f1fa81e880a452ab8116598450cf81804c14185c18015 0xd8e0301594001e61188c2f1ff43cc379402d50782cf8b969b0147580186449f1b284185e784008c22701771193aa1d032010acc93048c8a4100826e3785eaa6a1405924c08306200bf6943082d2bc86d37009a8c012c3583565f0486142eb3314c00a07986b0f3426a04c2ad06752521c0eb2a85e386010d2c00c00c5955d187 0x565d5003a4d99f172c0e14607becc99420c4c9411127c69818629c0589e0063b5606a8c02c737a5b51f05fd538016e289130390a9946a31334302018e37506aac24ef272d4e89811bc760a214e039ec1a3750c0a32cc1403abb99d18667843808012c02098133c361f0a0f563fc070c60c02c74d1cb46f050025a34f6980c03f 0x9a58288581f430dfe04609b66498e64114c24c308de21bc089c12cf30c8e4152687657600780a0d04e6470a3130c9000045f99317509038523e318879ee6980bcf2dd4024ea830020322b664146dc12496f3201c4d8042ab930a3a85ead5003a4d99f00e5c80007620082604cf018190c18fc18ec2a0bd47621cb24b3c3eb90c 0x8ec031b9b2404bcbc520c22893f65c6778c420828000d02912301961593101580d2a85c4361110029cc0fc0a448ca650b809133008242e55887a688bfdc893d9b685206537688975de0327832595c4229833f1bd6a2a3610141953a701a066d3be6317d4c3603aa9063b38206a8cca061e309800034025630385c2d6478c02a1 0xbc088eab61326914234c41813ec0c8023fbc0cab7ac0a46aac064c9455018b819061a888a0b08ac86d7ba607050065b578ed820202881d80610e9e0496820236009fb1cc00658d853ca19f4a36b31dc1a22026dc1848d06400523189cfc1008d8162a63620ae21580d032bb825c4a795408c7029cc17a042e5982bbdf85565f3 0x14d22ab680c896438af69d05d471859141fc8caae45758d8b92240717c0a1d8b73133cb6264b0d134490908c140190047c66e98640e4061300c17de501205543bd4d075199029cc064186a3221715d0a04c4481bd677a01a675119a0be4f04c774c320d3920aca5c00cf0144c87e12022428109123189cb6102ac32cc8c04c2a) (l 0x521e9844c352cc643c5888a09a01706c09e60459045a8ecfb0aefa341908ea2cf020c0ef0197d6c264d0a445000fef5a8a80a0caac064cab3620e981880f73715c500240c9a75d2626f59de8069903aa9341d416661a8e5d54a08b85a7fd2c06d8655de22c128b680dca2e06c4ea077477a01ae4812f3a550da875504e3077a 0x2813341880e32209f96191810f4c15aa0a272c323c69900208a8a5f434401be2054fc230bd33c7303f001648070a950a80515a2b8a3079c83754518821908d0fef2cc60118450323105880b336916c02961865c609f8b1702b8e680c07474f262e6d988c04c9bfeca6429d5f43440398832622428054a8b883a519b2434cce1d 0x912b41cd0a400e202b8a30066b066757801d650126580e704883f42900303110032d6a774f2672cab864e8027f28acee152a0fad300a2b3039c7059e34328841012219dc2a541f5a60141fc0086630e0ab8678b0f43231998988a21040497de518740c8d112e44db954bd6062c8378d731c8441357d18a1b311809e982ad5e3 0x6218f0301b5ffd6b20d82a02bd182a15abc06c15c41805c265a80a6a582aa3980b2293278aff8243017d314031791ea3165f043df88d3bec591411204301e10caa3a30ab9201855de1a0cc83f4362149758a082e1122066d396cb0d1380c8c04c2805f78ec03bc0320ca2011f591163a6f1e66010c828a4114c0759404996e8a 0x687f0fc356ae955d033ba6224098509c361710b1531890a98120b5d2620673066f5e01d12a008cd838be8e21a0d1f540a320df360cf3039d5c4c418432cd0e324262209100c05f4d632f820217081d806102904384871a801de23546c219564681920b8f1884340c06d7a2425366c203dcd63501265cd4091604b0564c9f6504 0x1602305009717c0ef089463fa906f1e66b57864623b01752ccb40b0492854048a47e51bd4a219ec922ce08801847f1120cea364502177c01ddb88d853c138fb1dc5d5803b2811fca192207d5b88aefdcca2b908440ae5d0c2a10420c763c6262289998841550082493212983ecb89783f4530138aebb56ae948923648278bdb6 0x28823dcc44910ce8d949018859c0484150744a801417c1a3e9e6862622884121208657ad8c1400609b944c350cfe64d630b06c02305001e2a8daf825a4aa81b2a445c4050a02e3d0c82027e582805c5750f282800b00a0125828064e17e9635162c3480460a00863b22bd1fc061334c9d22001de2881c6c82027fb1944c35360 0x145106a9e086a90071b62138ce9000319100541691c04e11020179e15c96e0ecb39a1e66010614824400d1a191020999a24c79932ad5d517e08003f7bf05545031e0d8bac50444853fbd59869a1f83d1a5be0ac645b2e5001862d17d745b286fbca0073d6800c6ac8215aa326c882802d1a1e66633906ef1e31a3fcc509abad4) (l 0xc90ce0687604ee8dc032e5a03426dd9d5b71d01f59a080837273039ac056467024368740699fe85649d0c3740d34c0da0fadd01fe828445f83ae8802a034ed9011b41f5ba03fd014af0ea00c65083748b05c13c74c5a137ef739e15c9c5f5b841824320da8466247e2b873c0c1032a9720c15704b906833a03ebb40282ce16e2 0x5bc94ca27b2b58d5c72a16634cca459eb08c7ac1801070ce324dde0c41e50093c04f184e809c47d6682020dc33812003723123dc6e0df2de4a61723a81d28cc3c1a6dc0e829028bc425b02c260e78090c95c96e106111483aba1170592ed8218c01413683eb7407a0ff44a278b7b8980ae441838a4f02203cce98b4f40b220f0 0x10b2a94c786459548344ec1444784e95bc1f8baa74ba012ba5954c0bd8080881d018cd328be2ac3478de568c564704786c0260cbb01eed508a234b221068b12bb2f945862b3b119864139a9321d4f8b4804603c15a8d33051d05207564ca1e05b0aa5916026d3f27c92769d01f5dec6c06908ad3a40100603c30904033812016 0x36e7a01f81a4c9f04404880f71bd7471028ab538516e2a2c11f099f523295d05868c2338e80104205278796b2ac0db21ecf0196020531a0313a5c0c28bbd8370b0401ed78161438a760e969e0120c5e002981400630b0d1caea464b2a2a54241c611926018c59864f0131c83ea7960b008386a20786459548344ec1d2e800485 0x4c0833aa5c00db0188ab30ea44091c2b844022c53800697963a498c560d80f8a9625086078058010080b45c9f87ccf3470cb20809593086f4ce2bc8ce24f837a4601f30a5773705e428b5084a0632909f32c0b3fd821580d07f40befc0060a78272e3c0c10098028012ad4a7568c0c1c609020e19261108c9e0261924842b06 0x58651e1b08e03630e132910034290091115e00a3a282446d3844ed8b154b1f8430245784ed3a29d04442b11f58dc8087b3284b22af0223b6097ff1dee8a410828bdd003ec0100375dd15e9235855e04f00900602c0906805c0a00ad2ca862f3090ac84334f7e2f458d5c7087ce31eb060e197ce160ab503011926000d212a93c 0x33d7e148a20b1a8b09d0a2c8403426ddd005c9b416c9781d258b1306600a15eb19da601b8610bb9abe2ec34801e0261182b506976584609ba2c5148201230cb09f023b80a25e0186652833157a11a3011698a5a3c3611c15cf1580d03009ca780804c014fcc03108b8111032f6455ac8852010421207e007e09260346020200a 0x61ba45847092119fb72bc2c5ba06d003f8b83096e897d276bb40dc00c5862bdb9a21d01a06d1399a46750bcdb81ba740ea0d0368ef15525c00e87840301e16c18bd62424216b36bc842202904d3eb01591d40095d2cb02327514425c4581e108ab03f285421195108b0e524280a280cf12db9715d28b0c57a232c207eaea12b0))
(n (l 0x42a5d66811a33cb00a3c8e01301258ae59b906c07c8202b01a2208204ca1b0463a20c38220560b5898fdf1d146f2af1db3d2c0a1b4ec1201044c0d231402b2340699461e02410c54b00824082c6ae381838c9e2d5e58a95aa4984609b867909d40000c54c5e06e9d4027b3096e84ed4bebb40dc00ea48ab1b89dadd06121dd1e 0x8708ae4f82c942300d0214298601020e1d76878374a3c375dbc40b16d7b0250811a38e05b163c380129d03ab22069b800f0430242a5804835e0de5df1b201034440283962e3ae55ca3e10de87f4d8a440e2abd98713e162b966e41594f2b843612ad747e410099e03fc1f0940880b06d7c78a01d6a3f14559d5e847012964302 0xf815258e38374113c22c483c4319c9338016002b9207871806e4f015dca010cd300c1817ce5701219d75966a06023020e1a24295b78bf10140f21748617ad02dc0069f069b16c251ef03368c865948cfa0204021600fd664860083a1747e23ab2d8e03de59468d52d0210c54fa001cebb20153741ab2d0498260e35314b8e0b1 0x1e202810f632bcc0e4c0ef10361abd95a10b6b3218810f75e93e2203cd374f7969955d94029654b707400502421a6c68378600d56af0023d110353aca062ba01e5d6ea0017c121919e62e0da73ab01fe0d467005303e128b203c1023468f23800dbbf159ab9e1600271ce5bfc219ed051418a8e0b1c002f82e03064680208b2 0x226d9120297e5bc22b0e12d4f1625c39ebe2da54a520785b1d0046c3481656da03c04c23056abc1cb1cc0240f83c13757801201c0181102a22026511ea08047e277856843d95e822c5c17c0a93129630d66ca965691037410b7ef23a2a0aed5e0e58e603ae5acaac7002403882baa5a30540880f34dd3de18df6504d4b32e819 0xd6a736bcb6648ac39f8460432f9396991f40d1e0f0c300dc3a3444b9628118110b140801de061421f39626ea3010c0c815ac6074500e704400db22ce80a0093008b234df81e086018091101a2628bf506c30a2ab746332c498a5f931a6c95186bf260b2348814a8690920226739de0030d76022e371045a0ce520140580d6e0 0x8b815f144ab23d981b248b65873f162d321187d018099f0d8e015e01561780428188123a0490ea00472b549220d8c053b23460a2cd10827fccc1fc881405021701c601be25f729ea86495702d8046d61cfc23001182d5648129912e5c0c211a60084219a62817a0602f9c17db9ab5d4d9e5aa72d323e8033c632d94ab41180c7 0x53034c3980f827384403dcbe1dc84300c2270d9694b468180026980db0487809043152c004ad0920bcca10eeb22514230011b5789f8b164637e0658bc2ad2647d0b538143cf3c0205851056549ba087fca57591858b8c01932243710248d04c362b030210a034c8c6201b88128180426484d2130047d81b248b65869927e3e85) (l 0x6981e00a0ae0fc86c1d05e8300d347010fae5e78d0fde2acab868410c300e07ab5a3f0e570131c3e4c892e4070e80c047091844cb9628ae04ca08fcd313bcee597a2181d0930b1511f46851aa58940901e052d116a711861846b8132b2e411123039322c395c06c09ce3f3214740602f40013220f80a1cc698140032b8132b2e 0x4a30d012b93a836db274cd0a273c81bc96554c7652056b5885ca41081530a230bd1920000dae0da60d9e13b69010ae6242c6de36d9671ea265f42d020d5216a826a725e0e32568050aaca304aa58051a3442181203c0a40a155865825ce0880246220006ef40d8ba0300102f4dc88e003d30281cc0f02f855621800085d82c50 0x9532a4406c083e78a1841f2d16e0b46d809000ad6513930a3b04360860a17026102a6149008c15a86000eb6716336041886090bd4be7717d8805419089648050002a759844458061e36d8f52435cb589101dcc902d16e78690188433ace06c083d0d430dbe98fb4120874526163490a658cd1580902d13124cb289671c252180 0x44004fc220a1963342c90988a24400d0092d8a9d868b03c04c2316700212b8659218afe879811b348c932c6200a2982a6510824400d08576700203cc2e02955d61ba74c5a018050115084bf9827013a057905480d4e9201de0dce740af27497a4acc03f625648995220a5573cf0cbe2c7019b020c221b8d982740af20353a498 0x52de3680c137010eb44f8089c1370b973006841343b4cea3700e90788cc881a6670144f59d0520ef02a145e5b324266161303e78e2e78b70831d9e988402192f8731cc101aa9a4e026607fa4414aa7412d014052abac0c06e85c3a62d09bf6d0001530187809801e78b70ee6486b12200502d0995ecc7673c5b8a9f0c4200482 0xe80260c1c334c82097486aa0baaad080105437b84441bcd660584b0a0b86a1a981d849be40bf644142c0a020030740d300041398686db1e37a8440020932d42c0a4b428028841000566db1e3b38f51c240104944e3b1b219aba00dde57d5a01412b02a92a082bfd05a0481dca40410342a612152657891b85bc50b7c0001badd 0x1430a80d00375204dbb27e98f58260c1de6c61c2845e040b22180a0416d6629e35d523c6a68d2c0212ece2144321baa84520318942181200006fb478ea998a68c940f8128120001a5f35a806c0340c60085f550aa8640624052d081e0fcb004200040d0500d13a88a1550c8fa55f50800107101d7cc09ca3b0a113011c008030 0xa66741604fd0d31281e02429000fc3e14c530440e24b01fd0441f92eaa5600409387e32004f46b020402233354984bb1ab58dbe2bae740d31281e02418680fd8805f880a6e9d52583e69d34d807e47ea9ac6f8a11300448e1d00c9a603dc32ed1445f2cc901c20905c8c35699d46f81d24552271984c231d973d6000bef21003) (l 0x69b06067ea9bc358a108e2f8000091be044020662405c4cc8a2867600211c0cc484cc8a4c81011203299804240760630009bbd985006b1c308b6d0baa48144981fe1d058cd330505fb0e9006b0143a91984c0305f7cf580c5d50fea58044c0c124ac00812702425d8fc64199ae8c100d5b7c26907c298a60881c4577eb311081 0x116241684d2a13d500499f840c04529350c06343ff5701d80fcb078e1806e700430605f38282b95d60181804c080f59e483210f1432bc0381a1a4432585650687409608c2a35e0620d4526343231211b0938008eb97c10c06d878218250081a4621d2cc8ab038a0dfe7512c6ff272df041c22b9802100bf3aa3e69014dd2583a 0xcf04356f91645272527202c2d90a902a022c481264d7253c21143c10b4a2f2ea0d07e819812b6b40c01108b2f9daa459013b610809b88e4a90389851418a96099604cd00080012f4f46e3d684f905e6477d022116241684a909302560c0450dafdcd1af0e1e0e1680b0e0ed2b100020c2d37f08d5df10097202ea46b4022e930 0x51a0ce5303e0f05e151cd4088fd25ac4a4944602f0686045f9c9ac85a500bb575c0209f10091137650687403112c1182f0a8cd46e68efd8012807fdfc8c6658838db34498a8792fc98d00a9b25466a2002448d819880026ec2111c809da7a2a402664cb96018a145012f400201173c44838bb2c489614a871049b871cbe1ecc8 0x6f04c080f5a44b3390fd4840b0228a1fd81b84da871668824d814300d7664809fa1d50da881c40014343ab34404fc98a7712fc4ddd305c6038f9725b568aacd505285250d14a4297f56b201e14844e03098ea22302103c765c6cc8e0037431149cb04d50d02f82424c45c4b89aaf10623022c85f8343936c802ec028ebba4730 0x11c1787b01004cb0149c06e52028753324aea2a13ec12b209014751e50cc53a8523b2e1f709846001386e2348198100842024c11225a0658809f61ac445c301a60901017ce5621b9ba0c442208e390febdf80801222a877466284c2fbd30448d105172d22e79684209b78eb57dd642bae0600623aec1aa63100dd93000e18450 0x14582a8040d0930dbf82431548e126a1898e2b010484238ee0a2c8442ccb063330002a42020005498cc0340c60083490b09b5030020429dc52647021f4f549466d6dcb600aa3484908e0081a00505e1b4f6009326fe0357fc26227173a6c99a41a6cc65b0db8396ce04001472a40316fcc08021cdaa74d445c5decda348d8092 0x34159540564b6ae82f45489fa101773705e46652f4e09e11d233860971bfc58ed318c6826ee4987237a0d0925084370e0104c014b406a1663be84130098180423e97a0ba1660834c1120840d48e20bc8020aea2022401fb1011260b6d437d8dc78240c0698ac57dcdaf09889d50008083ec4558dc26d6e8311390febdf898224) (l 0xc0010bd7383892124c0028ac6601a03198c010f9c5c200498bea05010194bd185e84f46b0ec1202b151647002260087c0c226dcbd4603002aefee61320338d161a88616fcc7d2d0b033d8281521b8a5e4200681242382f2c00143cd030589e0131564da81862a9d877010a238082165c11823a41012daf293d13f50e3f844c90 0x710680feb0f581010508981cac0491e25a065d261c9dd8a32d4fc48125856cbdc48d20304501033a8c0fbe4449a8112b646daeb1004e7e2408cca46887a8f18122ef030b20323d7b381cb40d354621781a8477c44135f156b2228c7e2c08c55041d1be40f0430702bae31090250ca5a4fa30bd09e8ac11c7cea30406b1f22c84 0xe0620d46e40f92501a3387494606c044c0c564ac04851abee0e2c940682b1820fc46007fd50e08bd1823329a35303f11807c929b901a01230d8bd1460225240036c1222ddc0c6ce0d8f748010c87ae095e2608f965306c07ca30113032192b0122bee4d74984711838a0ba94607bc5dea1b20028b020301301d544d1d7908a16 0xf0c8b0d14bc9d82a28400086d53b0a90633301889c34e5274a2e75f839a5c7cd377028e31954ac5e42ca26d1d8a30d80d204074d11c0083f26adde027298100189900986822028e28214002e7017a9a8d813c0242380305e4352058120c5524ea2c26226b20d25ab13980008ec77e21b09e2cc06308045c2981f118546a1b205 0x845b2d00a240dde7a64560f050332aa425cdf0012d079b46a60605460b3a0cc06040a01fcc60912e3bc9305a0481272803318c0645ceff163000097e8341015eb08d4a916840e3534eb16516814d67c028822dfc040dde7a6456ff01e2c62504015c000094dfc43098898f581fe09830020a9577c2271a8884afb01246e22a90 0xe431ee1ba346812586180b0897e66bde047eef10c4257b1931b1491a5c5ce1803c10c1280195c0000f064d8b5cc6226d6437c56b04c1801054cc604a048971de4982d024093a90ba12e28000a1ea2e5789f2ca607c21855651c5defd078518089280032b80003e29829864abf41a1c2051eb3883403310c4a048098898a8a2aa 0xeae80edfac029ea6b5ebf706d686108014902c940b6aca346813a012c0081db6ddd6941cac92a20b6799b25797a474900c9956184204b1a336b460a00b418cec18746c97051550eb43997a42b5cc000e004c2c144e21a661e2900e8118d98fc04e98141d517e3ccb3158602c2c6bde2d29a308987a00b7458d3c6baa2fc020 0xc9409cf11886b4a31bc14047c21d10ad1955cc70078a401207408c04c7e3661914872f010b5ec02a6568640315a02ca15c54d7402b91e5807b221a15df01c01e2d5591de6591ab20829a06212c919014beccc3c0019cf0bd0963461aacc62d056034ce9118200280603a00600022080e011036bf70bd684102d0c12868d0212c) (l 0xcc3c5201d0230136cc02310182805a12c68de62ce9187e8320156180be38c8965477f1a3f7129b2879a409d01ba6e0301800be0643689b04d418002640b25d9d2cc00a9ad004fa990f8d2e81e061c8e223744087965dbca4f35ee370374409d00c06002f8190da26c13506036be045e852b31dd494573c330d7641d687292c6a 0x95f56805041429991e8f0d081443b8ac0a6519d21036b6685a2094aba54e904e007d64870c72f5793a4a654cf3374eaa02ae03521036b7a05a3436d999826f861681060f140325874798d5bfe8120230c675cc4304cbe71d0161b30492596334288db05a0645588183c000a988c00fc4a351c942a0305a0641087440d0ad1a55 0x828013101072841039fb3841cecf6a7082924a8840ae03ccdd3aa80d533aa28f60ea40c6cdadeaeb4082830427f873707297367919826da1b6026f3803a04c10856a259439999e66e9d54055c1bec0d4840dae7c6187a0b40838119c2070dd3534204b13ae7c25422b2b80f04f79d536c1ab2085a08ac1e0105c12186499e65a 0x4d025010ce0481b91181856864002422288c0d1d9a0629348bc71d5541e100e9364cc03809ec04684164a9cbc0f1198a00309d6000460262130ae00c82d103118d99666643c3363689d047901c288bd8d1ea6b40962758a07606903a027f01081f06cc7e2f80080302251cb533cb40da158050a6647a2ce2103b80fa53516484 0x944eb98741d02301354db32ca64322008301900013a69ba6006c04901030c04b7819bc358f30500043a0c588c04ca2a6a10c50275cb2bc00bc40d3f0dd1032f60dc7600625100b043568c9600fb1f07eb890317418747a00e0460e8018e1ea6414087472d4b39591b528f04794093a09c26887eb0e8696905eb2542eaab8e825 0x8083d4d682759c03a0219a7b1933b2f117a82e41c2e2b64139e9324e02b51d43a1aa1c2275918108a40bef4cc88225f9d26787d73421b90122a0c0f2022a7a0b40f415c88320c547414d090259d2678e11b45c834809ec0200c1b9b433a41826793426d1153c808a8f409fe2ea108be0bef11767512a21094dea0000b04928 0x75552fe01c299586014040db1ea4867d70119e0608454ad0c80b40686405a08a80e2b69c8517a0c8071ec0b40636ad0304cf15f50106e00fe4638640682d00a0640682d15a02031fc023a2a0c04697401d700ae1cf3cba91e8ab9d9bd01553dc34da3f0c25f000117ad010c832f9c0c09ff11a1020a54510ec11b53e14180c07 0x70000dc00c1603be2903089208bc9add86cf1b47158c5324e00e5425db493aed45199a69d44460423865f783c0181900e26c01d454aa8001920146d8f1bd41e119071d0b474c0e39095b43722f5dd0327200380d1ec0b40636ad1eac304cf1b400fe390c12b46782d1b4028089fb3097ec3230210c85280ab168e9b6c2f80a00) (l 0x14d0b59d470853260b7257941dd38812b02800002099f8a296526c211aa0a2f443f5864210e4a1216a008eb3188ca4dfb82818d867b00967ab0e964cb31d2c88824051863243a869c547595c8da1a21c20109360543b508ca2a0a68ea17a8ec400002099faa1687ecdc3f7502323b501093c025b8a82117564abb455c16b0086 0x11241a900664046540cda758da33e04b283008c58387a1a9824fad9e0843ad85d42aa14b8083711a00429907570a05e8e113ac22517a21facd370d45f5a9190be01834037090040e0de0629ba6a6b409627597c3810004312057068f0ea6051074f1da89bd88cb54015b065c426c0a50a481415c7211a417855a1212b69c455c 0xae6098000d07158b581a143244a024256a763b223aa470030900b074358008018f103ae41ca093300950056478a244c6242a56a418e80c94a08685289552893b861a0f800c03fc42c1c007ba0d87f758000466859a46751d0230882881195d80240c8012242044408cb031f8064358f31d85ec008a206e0060efd2618007f00 0xe1d7c81a2b1434dd0191e40e89530e8120fe7bcb1b8093b46a586050f743c840d018a694026e2204a8d23602482f29407454cf808c1f8819b4e210ea2f800d0219084410088918242a96233a03004412c40da314543a1a64a03c048000519e57219084410088918242a56233a03004412c40da334c5053c9280f0120221d0230 0x10fa6ccf8421c2145e887eb030a2f9a59e36838918e2b4c9381530e54bc84b0f1199a6842004468c17089d79d65128bd10fd61904444840c4e568c96104023041c3d0d4c92e1fd5597cf11da661c5bee1b641d70e8030422300006408264923ae9c40eea6a405003151440030670242b4119d9a46dd5032dd50325f4f82a02d5 0x498266d78d48f8045535f00b024006818a4b9f0843e0d10e122170b97158840280811a2d079112032088108010ea043e9927001884b50cdaf9a93848c56d08a8010ea392850560bf295003238828bd10282b8460bf28e4a7102579f08413feb2231d10498605c84c014030892085fca38860b0b9014248eba71029a1510043a8 0x4039bd89d204512646a08cc334892280470843ea21d8248a0183be4a1a3258d93e021d06211e82660e3536abdde004060a434026218b7c3a03070c460005080095a01885e124510316f4002372e41589c26e89a90ee9c4768cf8420a2c544faa28945c98798b320c809bd9802020dc760a21e80601093d6d96abc5ac02018338 0x8a40d1fde4982625faa67c00800c0083f17c01fe0808210bbac2a9472e18040044c549f049147e015f2d0c300804217883b382e5c561d8c751c2354ea92023e6412649c0a4212c066c699fc0108066a4e12e411aa533a0750023c281c6b09794c165e20b9715aa49904991125380395097199a69c20201ca90085eaad3aed30) (l 0x16153551c04a0a37881ee06016097e3a071520956a00072090081011809ac57456a06012c088d1db41d02c26b0410ed6fcb498380940485017627600629a52858e7c9a0681c2e6842ed410c89c47b276134a4316d31350b348d81aa7646e93a4fe7140c608649d210b0719da499898e8348d51ba492abb898c2d046899838118 0x631aaef5ba01c2069280bce6849294135e5b27c081add110be7680c4371d80045a5c5e065885f840cced3ae86e01876006288d6a79a5285cf59f05f003153090492e83ae98c7a0210517e60f64f804416c82e2062f0fb4421b00a2b4a1e26dbd405f0b57811b9d81dbc0e12603c54c020fc4b965609cc190442d905c49941db4 0x216d128408d192c1807910e0e00f01d02425442129b46223e1331d0230882801d08213311808abcb790b9d5cba1800967b03d10fe8314810bb72951f0438430fe516f8d868c965d0ce954010099e362085400c8b5784448c92f030485928aca0c4406088e630b83803c07440c2400004d72f93e51241714a39a278049399eca0 0x91668845402cd7aa8a2cb342160e003dd06b57815f30fe0aec4af03158092631594fb4422326dbdc63a076534814130a7a34ed300cb05108a4620e304075ce8a2442b22402498c565609691ee008139719a01d10982034c765428582da601b258c4522104c1bdc6569f308180202cfbac1180c000365bac3b98785e840b5d005 0x588706020df496b9a6ea3a0584d607e02526045280e009009b57e2b2634ce261749e1444aa800d6c6c5b40892b3065818244cd752f4f4b9dc62713754982b0329d28e898c2e46417547e404fb42b01a5402e92f4258d1a304dd48949400a0186afc4e274a3a21c1f004169842f419a64d242b1c012292c1302119449c3c0d8a5 0xf0e1805f3f85878321002cebfd11abe02540e15aa9cf538212d3943562921208908c7403c778e1806e07f87400c184a5ab72b8eb1330200911809c4c74a10c306d73e0438984b242090403f1b443c174077f210bd8058cd1ad00e87912a0b690212c04074012870d3008e00911903deda0d80881dec316c3bbad421c9742042 0xe03a11bf36b088870032ab28e5207bec7ee10e2040791a16812c9f0218a6352b47f01d03996843fc4294070164a01f878f1b5fb85eb43005240b16d2e81e04a102346700021d6870430883803c4b5a180292f5a05d94f702da251d01023464b27c168380f1438218463a070078778f6a0f167081ca8cc42670a040386e9a992c 0x884f1308c740283800f00370095c10dd60062301308830108102d56020a2320a64327898226c0bcbb10601708c291d166b9e231bc42f134052fc77131807005ac940b44f801109e263a2341159c007821846592ae6ad40a0258d1a304e5474354018810962e81416a17343c2da272a5e2525450274e0a9450f08c8d5018314e) (l 0x539836ddcc01680e0248910b828d69fbcae69faa78a1f0785b41203a022075a5096b1c0701f07b08141f69adf0f26460b3a12094070278a7da460b3a4f140e024891075a501c0b4f8e801807fda816109285e0173075a5007009a5001208b48828a0c531825805bc0e0be6469421a400120b4bf98070c612817c12111ad4e198 0x221b9c128619b4feb29ade4400d00b9b6409528716bbb4a3a4870230c8b5781732929e6374c0009182f80784108680e6c322928e00861814340cdbf0eb88e5ac3c0e00e8110932ab0002301328e235130d55a1f89740f0599346dd1024a573801ba1e08780608206d78868703c0e0118098a661d2492f403e07691c002d36409 0x83cb9b247001418ca218758781c01d2421192623013acb640957aca6b5ce00680c8d43790013cdb21e5b9c989dc9cc17c25995a021eca97b83005f2d37306d0f34216d664813c342b6e85dbdb5ae84084b0503cc0ab120633a1c0f83c20806008cdaf10c4a02830e2df4084b1740a0798013681570d03e0f00c1041b21e5cc40 0x107011b0be0f002030131195c0e801864823111861c5bf5d60601801070e43619302400b5dc06003cdaca7406e84b0be1b41351bc7a1eb33e5e58645a50d595c16885711c64c6f0c0054d110c8062ae54a9a989e5ce5674156641c645f0961fa9a3a8c4efbe0036f2302ee2187998719369fd6535bc8801a03235a528716baec 0x46ecc1c680c8e001b4f38004335852a12d4a40f003e820180988cae5580e8018648231118d4a710210432f84b00bd8314b523217c340647eb231531a6a5017b66ab237119f04212c2f8dd0434010602f9ca2c0a783ac141b5e14a121001821192609879f015b6269c2059d9f1c433c0e50529b4466ea24d99d60a353b8b0276c 0x227374229426629a840b81516c44565138858c714bdf80cc044270a054045a001a89f22f802033489661b370c4820def112a4260206805838080202d67c8637a440cc0427c8be028381563e0356e180437a567aaac3a88ba50985f7ae499800604002570005a51d707929f3d388c9108410ce0286e7a02de1453182f8218840f 0x7684429689ee0457051804946490d039cde43d5af83483c00710c0f055551c088d02e017c1a41e00380300ff27768628e0443b9cfa4a0c69e201e066621da0e01280a0036ccae00006004012bc08a1a81605d26371050450580f05ad5a4cd835009483adf04561e9d360cd5a0133be0dc2b217f32038c0b8150a2f07031ba920 0x54352d238be0e6f360c5eaef9d28060444b87aa01f6d433667c90c08db98f7c02402f103e0f002fe4a0970f5403eda866ccf921811b7318043e0f0a389537c025e22506604dbd2c6e8343b03bc6adc23f0a9086856d9830065efc4a0289d226400cc300940f0111c01900f33020212b800293892d1008809581b181f09402663))
(n (l 0x5c1e0bc0703800427c8332f8910a44226c680945e00f2ac2506c883383c2f90a13e5098940103405e0449a87ea23bc032b8c2b9e62184cb0101b30170818000081014d4723de23911c0aca045b984e107c2506d2fe38c050971f3b48a632943502c6f822bb4eca03cec06b1282a0048f702c5a44102521a8a61a83e697222cf 0x40f012aab5a6c9098f0411330387e5ac037c2044287189c208b4898d033010f91b25e48800a68b35e382ef91b25e48806bc14c04066016f00e07030bf0d60f6d6a367518066a0080e5032b8002c3a1ff90f0a8cd402402570f436c02361ebccc0c33c1dd61176993db017728214244ace664748c2488340330105f13e50a2137 0x63e218cfd40864b6c8e701203efc43b41e151905781886b90758e02b80c0d403cbc8cde0b6efc2440cc040a5c0671b6661806040a2010002c3733706835c807db25c08cfd2188f8d91ce007c43b43101d6bc04a0e01e00f2a3049a8160210c830020492b8002e3b13c1331a41b40cc3e094a41519a8c81a93811c8aca128cd8d 0x40885091002277dfc7180a02c5a422b05035053321ee547227812a0e8070244ef84e1652a960548180864a04e708b01b765320060110910cd42e03300144a07821801fd758246670eb660d98066195c615c220600818400627939ea2b8136db836c7610a49e94296e51eae144e4a1344b128020c2c33e4e8300181e085412504 0x6254e1d8c2d12bbe6d1c639828be966400f83c09409cef702a57e0300b80015ae40910c330f02501e7e764031535abe0dc2a58ec20b8f404226c049ccd424a1513632036496938c0a845683acd9be0a274114088500212207b32d6afc0f000e6a85c1faaa3c816906a05822b0a8e33d3a595e7251ce008bf951937f7e153f411 0x2a0580200134908e8e22b135901e949b00bbb3d41ca050136e3327f79d73720b182342f530782177160e009d8e000f66195c3a566cfab018d502251c41011da43c51ac54009006044a390210acfa2980b0aeb8546b11ac0181100bf82c1f4afe5a4c8029937f9fa8107d10c3745400902c67c90c08dbcd803ef7c07b76f4249 0x210304662aa9780b284c52c04185b608e837adfc3a8681ee104a733593303e4d62553d530889961eec6a1377265c5c546d9da400fa67d22207d0104260208e0c6131dc044a31690f3530112104db80c0201940b87a9f4b600282f26a1a8a8e4a580030001bc0f6bcd6420080247c0a799ecca4209018309c4cb80939d1c3e807 0xca2f9b100c1c00e003d810617c92b1ec806b372042089b20bc0097d40045f12f2330590aaa1314b30b010002aba936095d958840400504e2a0358091ee04cbcf583f094c0201048df58b490d7c1d4dc843e063f31d1f8738bcc2f47ca3192f854c1604800c7d51f940808512450d40b0d8fc47351614ea0deae700402ca5e466) (l 0x82f805801de63b2c48a58f7240452032f439a3b0a9602c1d94120847cc795b300117c1d4f012571d07559b5386a9b8842c5f5932e0110c5ea00a095af861fe84795c80a240ac9b02188816205841a8eca819a492b1d566d5420ec0bc7384cf9e5d2c18b50869a20c6389560870c23cf12bbe11717c5371604ed537f80605326f 0x84aa8ac98d2a09804005076584c031000208e0c70309b5cd17c0dc058018eca97284106a021dc272e4502c4761a44447e03723a73813d05e8ac11c5f00b0031d9483540cda70b15083b034004444348470160063b2906a81814b048899f9a8130c309109e82f47ea3e50eca2e1030c0210795008be0ea0eaae706e5ec4f1031f 0x40089526ac2c4a73922c10fea961a03a80117c07c7224bb2fb029e842e834311048105a610b934a7343f223d0301393981c20858b8d824e894f409a11e57d80c338d420c611c11420f3e6b20d5dc0c64409553e9098b01d9452061dd982030c030891c7f8200041a69bf84c80d5ff1caa6aef9080681f0c1efc59a1b18191004 0x10dc8080b08256c8822810cf29b87605e7348184da9b9a02127e6a0f8a370160eca3121141a668eb9249483f00228e84b4423ea0c422284209476500e83b4c2171a14a208497083536dd8206631a6ee6984c30c0c366031c5703fc08386aefb7a8e844812e002378cbd438be506ee25a02c20b62010be058085a18a38471b01a 0x18189804931e368b4469a3c9460031f010bc4abd4047418b008fc061b7e4aa93aa2c0765148e41001400c8e01876bc44b4a850ec40021b30becdfe4d8953128dea6a19b16b43c322e361204b88628e0d28203603483f12a4d58949dc0b08881623b04508473591455551c26b7e11d002de20f969ad5f069141c29e6a0ac63492 0x2281f3d031f847400b3c82c5a02948373b24b4af331902ca383b2904b0108435414ed236008de0318b18f736220d73c5ea1d8441d9804804811418460307e043ed81040f8b499b16b43c3eaf22d285ec883ab70a108e6103c80b04bf0818ca431470d24d8a6ac7b43f00258c0f84a30b425a5bd0ac0f96322410709b920a0b1b 0x5181ee1610336fdf31cc08047f6dadcb6a17a2dc23ca5d41e6c78081b28b621ef6a2181c98417ad421e44a881763334138a1f09451c4e8951240f8a302779060f0a14d42b70d40bc6103c8d612a0f8530c984408dca60f683e9acc1c418c14d8941794442062c07d50f012147425afa842082587029da40883b28077c26b4aaa 0xa09cd05f4114080c9f4890e726d5e029602470dee046130d0428709d7647160b1ba208a964083e9819ac379120443dc098681504e65625691a41754289cca41a01081300e02418bc1d75f98aa08aa6030ea0fc179421f2c10fe812362b0c41f5ce2a3c87d0a17bd82bab46058dd190cbcb6cc1052c7b8270d005c11069878090) (l 0x7f81036dd5073813d1f282f47eaa0c062a61207651710a05d4ad27a0562e68691d849e2730b0e179a0a597b06e40c4f0fc26d5e00bb72100b00370c22031533cc2419cbcc765beba0cdaf12d2deb0b47f2c0c0e108068197385209bf3416561154c3c020e60270755018210120ba95a45623489e1ba606090261bc7b94b0d02 0x8811bf26818c2e2c00006804fa40550e8b802c0040455315fc20d9590483c0201383aaa14340f70d62a09cdb00fc3a810f80c088e68f20fb603063e92b0447e6b027b86802e1a62f28780908194607baa6160222658100903ea81c20909cbf83aabdc358681504e6d80ea0fc087cf3188b8369ef3bebf0c7354c2c0444cb018 0x4287a09af58054c693dc0e841641ae0008b4f0e4308fd03575c8e1d494c7e5a63a22cd1fcb03649ac03c0aa8fa135bdc3d03b2520b708394d0401c6a8eb3941783d0b712a0066aca17068dc05a487ac1ee135adc20cf44a6820764d80ea1fc8b3581b240f1ac0554f70fa13581c3d0b7083428a407c37006810b8b40b55534cb 0x4ac9be4373903d83a156cfe85e3c871cd89ca124438d9921a74898b5783c882dec514629fd00c58bc790808d62b600c9d6404e389d2262d5e9202374287a3c34a8f507c2ec8211d09ec72088bf21ca3661e84a90e07c2dc7a8302a0609b8af0138e2143d04d7ac02a3dc168f502c0c0a1d08d520e2a6329e8760c250dce3822a 0x248d050c0eac2b63ac9ad04e9ec1d0a534e1ab419c3414350685ae13a44c5abc1e434a20b10d495d988d08216e003f2d6b1a56835c3cc0c8b81581058255d73b8d2a1d9370c907a290727e18b072841013f0507a10a3941a1c5a2060190c23f101958a3d8a29e400c5bfa1781b92a209d3d862822ec9c45e00c786576b15b1d6 0xdd008d80efbca8bd34a9ec314149468ad8dc006439890f4c985b8b8076191f2998aa67a2903ac04f433b8e50820680cfe40756607a0fa06404adc5c0f62674c50a3db809bf5e900d5130bc7f4a2813a1a13d8ad8c5223758b53859b0193303d13706a5686e0f11cc58190ef628a3143a9050bba011bb40e1ae40f618a08bb2a9 0xc45921968ce8191700ec4e8c51ec7201a8643e70145728628f616a413a75931ef29a01967299e2d4a604afa61819170191e21aa4168050403fb8890a687998280a82d3e22665d0f4394f0c25f209100340c40250297033f93241513d0790acabcb2cd01c0c8d9834c716a45200a812a00ae846a7209996829c35680ea5450285 0xf1fd28a04e9ec314ad8032759131980d08f44dc88c6a2dc24a4a83f18065315c0191981e83e8893d68050dc05a36c20f263940c58026eb4f9b7e07f9440650396404dc0354784641c754a05a3a60700c1040c501d5fc6197992aa34a87df3100280000e22c54dea4c49b64868560600201a816a7827997f2f32515880288c959) (l 0x1f000ab4c0481040d009faecfe121bf889155510388d127b693c6136d68149b54d0adb659c04dea04affb1983fa99a2b0288e12a616735c2b00c8b81040d4ce09d35c3d8a28c50ea5dd0284046eb63705600321cd043ac89809b8dfc8292bb311a262b7092897d304287a0ee0b4c90818b0f0c25f54c505481ca1040d0392 0x55721e82b2be011a8ce2b2b6811a81d794ca2714a605b8b8083323c6209cf810db433c0c1568778294c0b7170106eaa6fd01abd2514fe85e027533a7b0c52b65681a1059b3d0dc26203203261ccc8718c4c000347e487582d3c340c58225ebb00456997f03b93e2554262b0da74320961e6000022f0697f2a800eba2c30965e6 0x6fd4ce9ec3140357a40b37b43383700190e7311a8b813a064050002a80200f00428fc10bc87a0aca1515e5f4424019703be070322dc5c0418341f03439e8711135c462c0137169e1a0613a2f1342031e9510dca29fd35b45e03f380777593d86297204555b0f401930486e00321cdac2081f0671b433c0c11a6a4007f0a8741f 0x41901a0b4cc8a89e86a7a2065c1200a0a695a06ea940b474c320841a3a6ebae8ad4f540100640682d00a010a1e07e007e0604bf71bd4a4641c754a1d30302d0140d1e09bced450187eb3dc5b8b80f951d841991e110ca24f9ca5a933c57d30cb40282050153381680c99d2604b80762083b9920434e2288f43cce901040d0eaa 0x83ac1a13303d0950587a4e2556820b089817d56019558daa1fbceb01a00008bf683581052906e039848241453321cd30f085651a25e482804533d03b0ba3e6110ca66df21b8adae40eb27b0c51ec3ac98a3f5edc6f90dc4e8b578fc04b60324910e013f12ea5b3076409f88b4f8342654ba1e800920a298b426b00fe1707a076 0x150a1743d0010a83e3c324142421587bb0680005328c22f429710b98182489536dc3fbb12f581e80002aa8cfa40fe666059210caac82c223c0c0beab155006113bdc0576699f2af9a605c0b703c0ec09197a20d0aca3323e93e9336441611302faac03001593a0490b05723e55302dc5c03b0832f1292a2813a7b0c52515133b 0x1e933653120b2e8111e06059f4eab26540314ca323 0) z z z z)
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem replay_checked :
    (checkRange allData 38 0 (BR.at allData 0 0) = true) ∧
    (checkRange allData 37 38 (BR.at allData 27 957) = true) ∧
    (checkRange allData 31 75 (BR.at allData 55 484) = true) ∧
    (checkRange allData 39 106 (BR.at allData 83 450) = true) ∧
    (checkRange allData 31 145 (BR.at allData 111 108) = true) ∧
    (checkRange allData 27 176 (BR.at allData 136 978) = true) ∧
    (checkRange allData 25 203 (BR.at allData 157 602) = true) ∧
    (checkRange allData 38 228 (BR.at allData 185 568) = true) ∧
    (checkRange allData 27 266 (BR.at allData 212 626) = true) ∧
    (checkRange allData 30 293 (BR.at allData 237 841) = true) ∧
    (checkRange allData 40 323 (BR.at allData 265 806) = true) ∧
    (checkRange allData 31 363 (BR.at allData 292 918) = true) ∧
    (checkRange allData 28 394 (BR.at allData 320 469) = true) ∧
    (checkRange allData 1 422 (BR.at allData 343 510) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 38 0 0 0 h replay_checked.1
  have h := step 37 38 27 957 h replay_checked.2.1
  have h := step 31 75 55 484 h replay_checked.2.2.1
  have h := step 39 106 83 450 h replay_checked.2.2.2.1
  have h := step 31 145 111 108 h replay_checked.2.2.2.2.1
  have h := step 27 176 136 978 h replay_checked.2.2.2.2.2.1
  have h := step 25 203 157 602 h replay_checked.2.2.2.2.2.2.1
  have h := step 38 228 185 568 h replay_checked.2.2.2.2.2.2.2.1
  have h := step 27 266 212 626 h replay_checked.2.2.2.2.2.2.2.2.1
  have h := step 30 293 237 841 h replay_checked.2.2.2.2.2.2.2.2.2.1
  have h := step 40 323 265 806 h replay_checked.2.2.2.2.2.2.2.2.2.2.1
  have h := step 31 363 292 918 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 28 394 320 469 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 1 422 343 510 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlast := h 422 (by omega)
  have hzero : multiLits.get 9 422 = 0 := by decide +kernel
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


end OMA.E107H2R1H1R1H3

open OMA.E107H2R1H1R1H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H3]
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
  have hanc : Anchors g := ⟨hg0.1, hg0.2, hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2, hg2.1, hg2.2.1, hg2.2.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc
