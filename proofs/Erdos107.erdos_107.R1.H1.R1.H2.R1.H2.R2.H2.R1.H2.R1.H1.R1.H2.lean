import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Adapted from the bitset SubRup + mono5 certified verifier by @bajisci, commit
7414cd75797ba9e3ded0e6921083ce214e8ca907 in bajisci/open-math-agents
(merged in proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1.lean).

Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2 (g 4 5 8 = false, g 7 10 11 = true).
-/

namespace OMA.E107H2R1H1R1H2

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = false ∧ g 4 5 8 = false ∧ g 7 10 11 = true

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
(n (l 0x8e9159e8fabde2af37be4ba5699b5e6f0478def85d08d93948568a1cd158dab9c08d159e27435608d16295b78690a2af344abdef122af352978354a5e0d812abcd63ab6f16d789c5b5e2f1afdebc52de9664ba57808d1e2814abcd525e15889abcd56de9a68da9bc 0x92e95a16d8a9c115e2b414adef8e915e078adef9369e2e8fdaceabfaf355d786c048d2b68ea9cd52de9622a435745c91594b7a561162f35071423062af3527453693b6af22ba4784ed29a617423511637bc08abcda3b6af16d7a9c0aaf7beafdbcea3aaf354b7a69 0x86909624a7568116af3401abcd63f7a718ead9c12af37804abcd02af7bc12347a81c84d27d89bc00493782347de092b7bc24abcd45c90d65d8abc4ed29662a43670049e2a4da8bc11e2f342347ad09e2f361a427863af67217425641c495929783452de166172346 0x85c8d5907241300492b51745238e915a228735608d19e81234de15e6f355d7a6c00aaf3412adefa3b66f28fa9de048d1621ba27892e959e2a437808d37bd3a487945d149a071234975e6f047adef08d59ea074126a3faaf13a486981d04955cab69048d37c1abdef 0x12b7be2a834722af3793b4a78465e0961a42574a5e1144578de5b5e26e4d8abc004916023478d63f7af15cab79115e2f63d478a97626f01234ef41d14481abcde049e2b55d8a6c116273412478a63eaf7845adef1226f340127ad004ab7812348a0aaf37a1a2347 0x48d1fd3a48594e5e15812357aa3eb378234abd08d23799fadce004b7be4a8579048d1f4234ade41c8c544578cd00491e98eab9d81c84d4278def8aa11e401adef63eb7392b7839048d19d3b785993695e024578a9369ef24da89c4ed295a7da8bc8ae8d1e2a4578 0x491e001234f41c48d64ea78d00537bd4a7869115ef352b7a4509eb7bc018def048d2bd3b4a798a90d621a423508d1ebd6d7abc5b5ea6d6d8b9c5b62af00124af815048e3d478b93f6b381234ae46520952978564ed29615d8a9c0049e3401248d11e2b7c478ade 0x4ed21a64fabde63eb6f00124ae08d59f55c7b694ed2166072136569e1a60a8127004aaf414578a869099c2347ae52de9a22ba357571e1a423458d67ab6f20a123463ab26d8faebc00493bc4abcef861c8d012356786e91e129483652de1594cab59115e2bc0124ab) (l 0x8f91e36074123226f3798fbecd63ef7381278bd091e2f4124def532ade117345608d15e001234d04a37bc148def11e2b341234788ae916218725609e2b7a2a45689369e6e5d76bc09159e94b78690049f7a2ba3484e5e1180128de004937c2458de5722da58fdeab 0x8aa0d2402adef8688d2001248a9761ef20ba1244ad29e00abcde051e3781478ad048d2ae1a23574a51cda3e458d93695b24d768a4e9215e4ed78c85c8d140124670048d1e4a85698a1cd196e8d9c0052b7812567a091e3780127ae5b1e26c01478a9fb62b18fde9b 0x9feaf7a2ba35645c90d8248bcd41c48d28fd9ce4f561b012348d0048d295b8a79004abbc23578a532ad593b485645c8d58479bcd08de2b629834682a04921a82799361e721a847963aaf35192835935da724f7ade4e51d592b7859414904e2ba3598688de15d789b 0x571e1ad294835575e272287456868959d6e7d9c8ae8de117253609237be0a21344f169a60a41238aa0d159fdebc4b561b24ed78a005237a5da79c4f12da61ba234049eb79051423009e37a29834593695a14a7859049f7bc569bcd57a36713b786900491fc2347df 0x51e344568ad575e2f208712493de2b52948564ade9264da57b5b22a6c278adf86a095c12bdef829049e3d4abc428499d3b4a6863f3678478aef86908dc0178de049e37a1a457841848d012347e0495eb61ba2578ae8da64feabc4e9215a0a8147115a7355d7a9b 0x8d5eb67eabcd08de37a4d756a529e15a4d75bc535ea6c01247d935d668457ade9369e302357af4f12de00278ad08d19fe2a83798a60d5a4fdabc4ed69a53b58699761e6c8abdef048d62a5d879c049e3351978264a5e11a0a134793a9e2d2b7a39535e1724da56b 0x4ade919397845575e1a44567de4f5e1704567ad935d62a3a456901e37be4f78de4f5226d5d8b9c08d59fd6d789a531ed642348ad575e9ac2bcdef09163342478ad93b563012458a93b5eb24eabcd049e2b9197823869c8d0014adf0492b7e7fa8de09e2bbe2a7458 0x4ad28e64d759c115eb364d879b82e849e0ba478052f7be2cb4785b5ee714cab6908d19f53b8a565ba36f023458b8aa0da64d89bc8a611584bcdef82904962d478a01237bc01234857af5e62a857986a091c12458d4ed21e4034def05eb7bd2c78390495e2a1a2478) (l 0x56de9a0456bcd4ad61a53d4a9b4f12d64012abf1159ebd7fabdea372af20ba2780916b7847bdef4f52de24fa8de4b1ece53c5b698f51a724f8ade00516342348ae09162b80128ef048de2a1a227881c4d18127acd4651c9519472604923796eadbc4ade8d53b5a68 0xabef3791a2467092f7be2d478b8aa11661a245809162b58fce9b9761e6a4d879a86a08d23d479b051637a4e87ad116afbc1278af861c8d66e78ad051e2f414bcde4b158e58fae9c0049fbd2a784505e2f362da89c8690d625da69c0052bbc478bde009eb796e7a9d 0x41c49160a4158005e2b4178def464dc9412456708d1fbc23467e45cd49812367a9faa2f67fdace5fab6f0017ade08d2afa2ba4688aa0d640458de932d5e24e768d4ede9a44579cd4f521ad6c7a9b425e04a2ba4560115e2a4cb5695362a702378bd8288de08abcef 0x8f516f24fd7ce0048d5e4d859b4649cd54c7b699bde37a4d79bc8a9cd2078bdef41c90564d87bc5beb73802345841c944e8fabce00af7bd8eab9c02f37bc45bdef4a8d59c04bdef12af37c234adf41c48d94d7a6c226f7bd07152308d23bc579acd22f37be4ba589 0x162af362ba46986a09164da58c04aaf78479acd86a115d06142341c90d52c5a690492b7a7fe8ad41c50d64ed89c465e0d42378ae8b5d1602478cd575edb0124abd532ade56e8bcd04af37a4febcd93a1e764ea7bd5ba2a764d768c8a90da14dab78008d37d2b7869 0x5faae3401247e004ab7d4cab8993e9ef64da5678f522f24d769a4ad69a55e7d9c63f3aad2d4a9b8b50d5d5c7a9b575ea715c8a694ade1142478af4ad295801237a08d2afd3b7a689bde2b53b78568aa0d5a2ba3498aa0d5e2da4580916b358fab9e4a921a40478ad 0x6f7bc12578d86608d1164523005237e4d856c4ad5ce61ba2480495eb8234aef535e1b02478ae8aa115e2a7346115a3367fd8ce0092b78247ade8b691e0012abe8b691ae2da78b57a2a7447bcde9fa26b53d7a6c4f5e1b15d6a9c575a2704578ae011e3793d6a5c 0x1159f7d3b58791166f344579bd122f7be1a23675f6ae302347bd0049ebd2b7a3441cd05607314582884e0278acd004d1e20a213782c84d22edabc93b5e2d2a487982a11e4024def52d69a62753468ae91e65d86bc86a09665da79b00516293c586945d14da1ba458) (l 0x6f37be1a823611eb3be1da2784ad61e607123682851e0178adf05e2bbd2d785c428491d1b4a78052af7878bcde9fea2f96d78ab04a2f3413467d0049f7c2468ad861095c24bcde93aa274137ade5b5ea2e4fe7ad9b9e7364e78ad939dab4456acd4ade9653b7a59 0x571e9ad2b4a698ae916407adef93dda295d7b69532ad9c02478a4f12d6001348a936d5e27ed8bc93615ee2ba346004d160028def4688d9e3d45ab0048d2c01248f8ae8d618fbd9c4b5e4f25e87ad87609ee2d847b4b16da61ba2588f51af048bcde8690de27f8ade 0x51eb7a7fa8bd5feb73824abdf0a26f366e7bcd122737a2a456957669b13d4a6c939d635295736115e2f80124be8f916b41278ef115a2b92b7a36535e9ad4d786b93615ad2b7a564f1e1a55e8a9c4f1ed652b4836535e16c078adfa3f6af8012367419144a0a8457 0xa3fa6f10745235762db045abde8f516b21a83575b9e2b423478e46d60980148ad93fa2f20a1248048d2f60a127882e85e21a7256005ebbc24568a4b5e0f20b1234048deb60a1357091a378178ade535e26c02348d82885223d458a8748d1e3d4568091ab355c8a6b 0x115e37d2a4837936966e4f758a576ada54d7b690092afd2a78348aa0d196d8a9b8b5cd214c8b598ae8da26d7abc575eaf22d846b8b6126e2d879c8b68dee4d88bc8ad0d6a4ed5ac57af1e63f4ade8f51e323f48de08d163d3d4a789769ef13c4a6957ab5e53d5a6c 0x86e89a21a727841848d5071456535a9726f78ae0052af412abef006f378278bde8ba9e358faecd8b69e6d1927368aa11a5194735935daf11624359b5e2b00234de5bef73a2e478d93e9efa4cb579575ee722a7358935d5b15d68bc93b55e63d489c8f5159e4d857a 0x8b62af01478cd9769af0147acd86a08d64e859d048d23e4ea58d4f521b0145ade8ae95e401234e4ad29e4458cde0492afc125abf82a091e18234746d1c992b4736049e37c1257cd41448d11948264ade0d91a48260515a281478ae0495f7a1a72584acd5a0017def 0x4ade9202348af8288d2023457d46ce1195e8dbc009e37c246bcd4ede1240128ae82a04d62cb4580916af60a813482a04942abcef86c8d6a4db58993f6af8235abd00492f64fdbce4b12de23f45ab8b51e6d8fbc9e821048c2458bd08d163824568d97e2b7a081345) (l 0x8d6b793b5a78464a0d81248ef116b3793d5a784f521714d7a5c011eb780abcef4f529ae0a42384f52da43abdef93ddab64fa7de935e6b13d7a9b4a51cd52d4a6b82909624fd7ae531e1655d8c69004d2ac01347a00499ea2cb378932d5a26f7ade08d237c0278bd 0x81c8d152d593c86108d52b356986909a12c6b3941c8d592c68394f525723d468a4b1e164014abe872c9e0124aef4f515b15fdebc0a273795c789b09e6f340134674a9e1240234ad531ed598fad9e9feaf362d749a9ff62b12c7b458a9d1a11b2a788b691a024578d 0x52d69e608123493696f12c58694f529ec1258ad006af7a3d479c469209e4fe5ad8f91e280478ae41d144d3c4b7982e91601234bf8b61e6c0148cd86608d54b9a5653669722e849d4ade5192a7869009e2b80248de87691e21d42574f561ac1378ad8ae0d194b7956 0x8b6cd5c24abef5be2f7a4fa78b00495ea7facde832c4a95e7d6986c8d5e0b234a468d19e0a827953a36713b7a568748e2c245abf8688d60235abf63eaf3a4fd5ab4f2ada64fbcde936d6b15eac794f161ac458acd86908e23f478a00496293d48698ae8d9d9fadbc 0x93615a56e789d00492384567ae4ede9623d459a8f515b16e8abc93dda340125678b51af22d4abc4ad2960469acd1159f364db5798b50da12b4a684a921592b3a69115f7be284357579f26c23578d011e37d2d4a5b4a920d92a485782104952b4a59829c4900478af 0x46520d95e8b9d4f529610713454ee29a63d47bc418904c02478d091e37c0134ad46890d56facbea3f66f94c7a6b8b5d1697eabcd82e89220ba1284b2ad1402abde8a10d5a0a413511e6b792a483908d5f7a2e458d0492af98fabcd4f569a62e45ad4f16de004bcde 0x468a0da2e87ad8aa15a55d789a87611ac1478af4ade1241257df87609ac0148ef4ade4d81248df048d6352d693c939d62a5d769a41c4c9812568a9b6a6f20ba1485beb6f0246ade5bf7af21b425a08d9eb50a3467049ef792cab69828559c02347a5befb342478be 0x63efa724ed5ab468959e0b412500492fc045abf4ace9a22d45bc46c95a23f478d97a1e752b5a398b691ec02348a4f521ed5d8b69048d6f53b45694e915a60a814586e91e52c586b4b5e1b01458ad051637d2d7a6ca3ae734348def0516afd0914239ff637823478f) (l 0x4b12d600134ae4b2ad1a2ba34508d1a28237bcd08eaf342378cd53ab26d4c8a9b5322da65d769c9761a68234bcd08e37bc238bcd08deb793c7a564f22d261823454649cd12b5a4608deb34247acd0916afa2d845b468a0d023569b009162a1d2358004d2364fbade 0x939d6b64feabd93f96ad5cab78579ee74014bcd93aeb364eb5ad4ad20e62d43678f51a693d685c5be373a2d456a935dab107231611633bc04abef5b9ea716e8b9c5b9f26e2da3574651c8c378def1166b352a48354ad28d5094812579ea724d859a63eb2fa4fd7ac 0x8ae0d162ed7ac4a9e1192b78464ed1d660a247881d08d54d6a9c936962d6e8a9c5ba326d4c6a595b9f6b22ed48c531e9642469cd09166f62ed78a004a2b61da27b005e2f6273345115a2f51a24688b68d20024abe536b1e002bcde579ea762d736893a95f53d796c 0x49eb7d2b68394b1a4ec1268ad87509612b5769091a2b96f7ead5b9ea361a73588b9d2344567ef535a1724ea56786d08d61cb45886d1168145abd052afbd2d5a6905159ea4d869b5ba2e742378be8b9d176087134465e0d95fadbc57efb362ea45b005e2bd4d7a9c 0x52afd2c9b364b1e1591b4a254f5e96c0567df464a15a2e847d86a09261a846946920d67d88ac051eb7c1235784f569ed194823579f1a52c5b394b55db25e7bcd04959fe1a8269410488d0812454f12964125acd875096d2c583941c50d8147bcd81c4d5a1d7258 0x493352b5a6801162b401258d4b4e9e12d387b4b521e52d4b7809163bd2b5936091637c125ade09162bc1358ad05163361da47b57a35a60a14584f52de64ed79c16af7be3e47ad4ad21a41248ae92e95e67f89de0049e3e1a82395766af21db45815e2b34478bef 0x4b52d592d4b698b6d1e004567a8b6cde22db347539f5a401367a535aaf24d7568535a27078bcef9ff62f8234acd009e2bc2356ad09eb3bc027acd46c9cd93d5a9b82a095e2d859b08d166802458d86c91617cab8a82084d20a2458012af7d3d5b7882d048e2d435b 0x93a9e312a78368b5eaf16e7b9d93de2b8078ade4f5e1a64fa78d5bab6722a735682908d42389cd53ab6f22d4568011e2f52b7a688748ded2b38564f1a96c047acd89d0d162d468a41cd44a0a43588f526b12d489b4a921652b4a368f515e1094512004d2be0ba134) (l 0x8b5d1a84567bd5ff7a2c2468bd93695a62da48ba3ea73a2cb347532ad6024abde0092af52dac454f12da24e768a4b1ed662e47ad93a15f53d576c00923bd4d8a580115e34045ade115e3395dac7908d2f7845bcde0048d6a3e45ab8f91e2c04abde4ace9e53d695c 0x1162b78248ade46de0d5192834531e1ac2479bd57ab6f27fd8ae46d20d93d4b5900922b5071356091ef361724568b69ef14e7c6908d1f34027adf4f1216d4c8a5b004d1f54c695b4b1e9241348cd53a31ac248acd53229ad5fadce8749e290917348749e6c2369cd 0x4f52af11b7a234f52a701237de005eb7e1d428b8ae8de61d478a009e2fa2e749d8e9d1a02368de464e11846bcde46891601235ab04d2fbc125abe4f129e21cb4780496af41478be8290d5c01abdf93a95ad2d783904d6af92d583c9769a6e2d745b8ba9234245aef 0x4f5626c1279bd876096d2b47394655c9a2a8456052277823457e535a5715e78ad46de0e63b457804a27352d685c08d59f812357d939d5b52d563c465609a0a413893b56f21ba4564b22ce4256bcd87509ec1237bd85c88d93d4a5b46ca4d66d78bc4b164ed6e7d8c 0x51e37c2567cd8b6116919245682a08d20a81368608d5d1a28374f51db14d5a6c009e3bd2d795c08de3bd2d5a6c46920952d6a5c86a115a1982564f51d7001578a8f515a80178ae46de0953d485b048eb781378af0495ebd5e8b9c05167341459ad46d5c993d5a6b 0x93eaf341458af86888d00234ef97a9e724fd5ae0516b7d3c7a6b86a08de1a845993695f02357cd97b5e701458ae15e6f7a5ea79d535e96e1d829b42860950a1824425e04e1d456704aaf7d3d4c78872c8d1051223876926d194523048d2680235674251c8c0178df 0x539f67208213582a09652b593497e1eb62d837b82a0914245adf8b6916e2db35a82c91612d4c78832c490045abd0048d6e3f4bde8b50d6a2d478c11aaf340458cd01162f63d47ac4b12da50a123453569ae1d837b05162f53b4a6787691615ead6906af37e1da25b 0x4b4e26e0981234b521ac457adf8b5166a4ed59c8b50d6027bdef535eaf079bdef4b6b11a2b4378531e1a56c789a004df793b7845535ee714d8abc08d66f42359cd418944e2d836b8b615ad3b5a468b61ef22d847a4b56a6e0a81298b615e929573497e1f794d579b) (l 0x4f5e1ae2e46ad4f5e5712938568b91a353d58794b5ed655dab785be2b3a4fd78a87509ea2d456c82904a2074135575aaf12d485b4ed699d3c7b698fd2af8047adf8b51ef12d386b00923353c785b8b51a692d3a7b93b62f24f87de93e1eb55c789a011e3352d589b 0x8bb62715e8c9b9feaf393c8b69a3aa6b62d74688b68d1d4e8d6c08d22f62cb34a535f1580234ab936d59e0cb24a86895e14d8b5857631a24ed5784a560d95e8c9d979e7352c4b5693a9e753d9a6c8f526f25d7abc4f569e62e43ab8b2cd68045abe4b0ede23e4bcd 0x8d66b5093714464dd14237adf08da6b62a33484251c4d6e7dbc5bebaf28fdbce091eb7e0ba234008d2bd4c8b56095eb78024adf4b1ed1a1d23688b692324ca5678b5d228369bcd8b5d2726f79ce0926b353c485993b5a700127cd0de2f34469cef8b5d1702369bd 0x8b5d2313d465c4b1ed25182435872d16a0b12354f169e20b14580516af81234be052b37a1cb25a04de2f84579ce86d092812467a932d59d5d7c698b2cd5c1278be006afbd2dab398ba91ad4d8b5c57631e52cab798ba9e2d092813424904e0a2178004a2bc279acd 0x869c9a24e7acd4f12d592d68394b5a0f107132593616f21da28b535ed610a14274f52d595f8dbc8b5e6f22da59c531e960456adf08e6f363d756886e8de22d439c4b22d641378bd86908e50917238f5d66e1d479b87508de4d859c00922b84568de939e7353d456b 0x91e73a2ea45d46ce09a1ba4690492b353c465987688d21d4278876895c1abcef8f516701378de8a5d15a2d43bc4b1e4ed2c583b15a6b352d573c579f5b15e8d6c8b68db12b795686608da1984564b5a8f12b7935571a6ad1a7825115ab7a1ba269095a6f60a4178 0x45cd1141248af00522bd0912348f61e6d092734116f3bc89bcef4b1e16e8ed9ac85d0d58236ade82a09251b792582a05e52b79454f5e9713d6a4c8ba11751a28354f525b14d9a6c579e2760a813793a2af002348e8f91ab5294536821c8d02457ef0de2b79194736 0x4b565b13c4a798b91e280458ae015e2b857bcde4b12de445abdf4ede51909183457af5b15e9d6c8b60d662d834953a75b11a7847876126d1b492582a05251b4725861091c01378d4f1e16845acef876c96814abdf536b15a3db5ac872c92a1db2788b2cda62db569))
(n (l 0x4f521ea1d235b0aaf37c245bcd8bb51713c456b4b529612d4b58832d1680125ab8b50ead2c4b5a8b516b12cab5a4b4ede22c435a9372af1074516011637d2d4a7b82a11652c4a798b68d6c0458af4b12da00abcdf0116b7e3f45ad87611ed0a181586a15e4137acd 0x82904dc2368af82c84dd4c9a5b009e33401367f09aaf3423468d08da2b42348cd4ede9202378af004deb65d86ac575e1ae2d857b8b54d1c025def53976722d83455356a6d0925138b60d1d4d9abc4b5692d1725345356af14d5a7b81d44da0a85794f52d622db458 0x8b51a722d73588b68d600279cd8b60d5d2d586a4f522692d586b4b569ad2b58364249c4e0a42788b50e6d09571282915e22d459c4b129662d458a424dc492d3a9b8290de12d7b49535ed652d7b455bdeb795d6bbc9bdef794dab56539f5662db46804d9ebe0a5137 0x53f7a256e8c9d8b9159d3d9b5c11a6f7a2d436c004a6b64e75bd01e2bbe2a736893def780125bf4b521652c4a5646ca0da2d48bc4e9e15a0a845642520991b25378f519f23d457b8fd2af52b3a564b4e9ae3d468c8fd1eb63d46ac8b51a6e2d437a11ab7bd2c4a69 0x8748ead0a1367468d59d8fbd9e57ef7397dab9c53f7aae2d458b8b515e00458ef4ed69e62d458c8b522712c4b598b90d5e1ba5690048d613d596c08d63bd4d78584a9e0d55d786a8b9162a2e478c8b91e2e1b435a93ad6362a43598f92af40123788f922763d4569 0x46d215a0a235709ef3be4da68c53ab5a54ebd698b68d2e2da4bc531ad652d7a4b11a6f355f8ace4b1e9156f7d8a8748de95e8d9b46891a44569bd474926e1a7348535f16403567a536ad614dab574b2ae2402abdf532ad5d8fdecd576ada024bcef8750ead0a1337 0x576adb22ea89d46ca9153d485911a77be4d857946d5cd80248af0049efd5f7bde4b5e1155faebc8bb516828bcef57eb2fa1d235782604d00128df004d5f6098135828851c2379bd1e2b3bc0248df8bb51f21d23784f11d6c2469ad8bb51aa0a21570915ab42456cd 0x92bbd4d8b6c08da6f80128be935d63208712501e2f362e746d8b5cd2d3d564957a29b56e7acd09159f94e8a9d8ba91b001bcef93ad6b13c5b68048d6f824acde576b1a41378ce051e338124bcd4b2ad592cab4808de3394d785900aafbc245bde091e33a5ea6cd) (l 0x939ef352d785993a96766e78cd46de89a1ba4689b9e2f5071425464e09a1d435b428508d7ead8c8ae95a54d7b8c4b120d94d7b685b5ee321da26b8ae959e1ba2394f5e9ad1b7a255b5ea322da3684ad58e54c7a68049a3341468ad8b5ce700148bd04922f40234ae 0x8ba91b401378a8b68d713d9b6c46891e02579ad8f916280148ae04de2b8147aef8f9159e3e468d46d28d61ba23742051591937264655c8e4ed56a46d60a52d789c049e73a1ba25957af5a61da78b57a31ac1258cd46920a52d9a3c86e89e41479bd4b568f16f7ebc 0x8750e6d2c7a6b976daf21722464b15cee4ed57c4b1e0ec2367cd531e16d1a7835979dab53d4a5c8b9d2b41348de0926f356f78ad4ed25580135678b60d722d834c46494da2d859c091e3be4e859c4f921752d356c469e0992e486c86a091a1a236808e277a2ea47d 0x876c95c1358af876d2b20cb14a8750aad0a2367048eaf64ca5688b6a26d173435531e15a2ca456008d6292b57368768a6e1da89b4b1e0d907121404a2b7d2b8a34929d626197234005e6f447bcef8f516311b352693f5a34259bcd4f129592b3859095e6f41248ad 0x491e3e2d839b428a11d0a28278204d1a2973468b612694d796b82a09190a78358760dae1d82574f51e6e1d847a424608e4fd8ce4f1216802358d0055eb51a4823048df352a3569048d6fd7eab9c976de716ebd9c052f3bc135abd42c491d3d48564f52da24fa6de 0x20a815682a08d506451393615e22d845c9fe26b62d89bc8b61e681234574ad24d823578f575e5ae19824587609ea1d829a4ae691a081247 0 0) z z z z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x289a45ab236968bc0134578b489a6bcd78ae78cd1247147a2459123569ab235778de1257567a234878bd3569278a8abc578dcdef5789567924782346456759bc234747ab8ade78af245789bc2456abde234a0123bcde34568bde8bcd2356478b478d458a678b578a9bcd69bc4578234578ad457a67ab478a678a1234abcd78ab 0x3458357a47ad1245356c1267689b58bc78df89de568a3467234b02344abc4bcd356768bd027a7bcd89cd347a47af1457458d68ab247a7abc24ab58ab89ab568956bc124a145a79ab134769ac3459569b047a489b467d47898cde678d4ade4569346989bd2579012448ab456857ab4abd345748ad69cd789b457d2458127a2359 0x568d457989ac5bcd9cef8def278948df59cd478c568b58ad5acd578c2379178a47de58bd045a2367569c017a89ce579a9abd8bce1278278d15691357bdef69bd679c45ad48efbcef56ab12ab2378189a357948ae147859bd257a48de39bc68ad59ab278b12379abc04ab3578248a9bcf458b236c14ab01470135adef689c234d 0x1345468b1248679a048a235a679b148a256c78ef467801ab7acd9ace4abe468d2ade8abd2bcd237a469c49bc3789567878ac24793679236b014a017825697aef68cd345b36ab67cd8abe136749ab479a369b3689378a678c47ae579b456c478e79ad27ab378b589b25ab79ac9cde4679134a34790137589d27ad67bc24ad469b 0x346c256b39cd469d58ac48bd59ac359b68bf68ce248d69ad789d467e47bd08ab35ab8acd34ab1346369c467a04588adf79bc245a145839ab0125578e0569123603455abd8bdf56ac69bf345a5abc078a3489356b37ad48bc567d57ac4abf235b7abd9bce47bc359a2469245b2578abef7ade58cd57de69cf67ac0478089a67de 0x237d345c489d46ad3589026b06ab3bcd389b6abd8acf56de579d347b267a48be0248569a46bc249a02ab02580245679e79bd023523bd125b2acd9bde67ad34788abf59ad78be127d012778bc16890145248b8bcf567b8cdf5abf3abd49ad459a38bd0357579cacde57bd57ce258a4acd2678789c45de45ae26ab36bc17cd479b 0x279a1259478f357c45ac027815671268148d125859de245c379c358a46af34ad78ce279b024717ab569d128a28ab369a38ad46bd56cd5abeabcfbcdf157969de57bc289b7adf14562abc27ac347d237c58be6abf57cd24de457e12562368367a269a 0) z z z z z z z)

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
  bindOpt (addLit s (tri 4 5 8) false) fun s =>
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
(n (l 0x838630d2 0x87b6f582af1071b1 0x289233266bc0495a 0x1ac45f1be43db7ac14226bd072bc 0x1114db3585a6e3c879b1 0x71e6b86f993 0x4726b852a3c 0x6b86fb8f) (l 0x104dc723d1be8383200201268108938 0x1185608253deb45fd38d 0x11004acf0684d540006 0x942b23d1be6dd001a06e202429c61 0x1911e8df0046b804a0e 0xa8c5388450318209825 0x24320df0046b907c60 0x10f714cc51d2a804a37d1cb6f) (l 0x36e3691e92544a01c08a3a04b18494281 0x320df47a6b801009 0x29237cd7065 0xc809c01024 0x2714a1906fa3d005184c1135 0x23086447a6dc9422504e0091d281 0x37cd7002 0x230b6f3608e95410f0060251caa3) (l 0x255f923d00603cffc45 0x268c237cd71a3 0x6fc6100603c3223d 0xe34508038c2a1404ab5 0x8c28f0b490f01200c5190c 0x3223c35e25c6fc6121e09001809 0xb5087a2204633c8638e 0x1c346100603c50b8f) (l 0x46121e0356b92971a00cb2a1f 0xcf1fa57960a3c01e00c8620f 0x294678fd35e8f1c600301e37c108a1 0x641bf1840180f 0x37c4d82736118453a3c 0x11841405a44a7f0061ef304604a493225cdccf80271be00c19374 0x4610c800c6f90f 0xdba251be29c2300321c03a308ce) (l 0x8c2190018df 0xdc12e1bc33c3103d 0x4610c833c6f012 0x4617a430809a7a4748449610e24eafdb8861 0x118401864 0x14c1195ca84 0x82f5aeabb5009c91e9680426b8c70a12684980183d08c2986738c8c23191823a 0x11a339aea804e48f4d718e3040949a02124c46cb401214c118508038c24c86338c) (l 0xce0071840910e 0x2849c8a671b184d304b 0x29a309390a6e34d50a3 0x8c240d1c8631fa168299335760480bb8b 0x8547a0142898d 0x14c3e8175765fe308500c620c2c387 0x88f4670128c200cb438c 0x94611bc00c6723d) (l 0x4611bc00c67012 0x3391e38d007184098c7 0x8c2e346323c0063394a9ae 0x1c68031bc33a30a3c 0x6910219c00c23929 0x1a632614c01809 0x1185c699f36ce2c671a60066b869102 0x37009aa836c11dc69038c200c63192))
(n (l 0x35c6a8d30c432600c228a5 0xb28e02b93900611c1080f 0x238d2026698d74615506a9c69030066d86e0c6 0x1327219401829 0x4e42d97e71a31e308c4 0x230abc1d431cbf38e0b64e45e0032f41340738d 0x15023635464c6905819c6986280e 0x8c243cd638b34c6b8d41aa71c04c7600336ce3467193) (l 0x1185c6938 0x23080f006698c938d 0x4611b44115fb8b27200c04852 0xa527200c04aa9 0x239714294d720e27200c82009 0x45aa90426d940a4e 0x4616b2499121a024a8ec1080311603cdb19f 0x2308c75aadcc810c300603d0720d) (l 0x44018651407939006295b8c5f 0x1184c922435c838221252723100790214a00c69b8a 0xe2c8119f544a98109390071846f2bf 0x8c2e2c810fe49c00c222a254c4e410abf 0x6682141c6489c90200634c7f1a1 0x2308547146bd07139324294019021a603d1d021 0x4617184089299214a1109c80f00683c69b8a 0x718a891a0ce06a4943013531c00c288fe) (l 0x8c2e2c951321bc49d5110200603cb7ab9 0x171342408041ae 0x1c38e847a408b89323431848b808 0x154932254e30d91280b0408018e88c203c69b8b 0x6dc952d75a618d1ea25714295538038c234c0490d 0x13237008461882 0x11848aa7f03600d52b87 0x4617184a89c1920b09c5c50d300603c22008) (l 0x461784e291d04b19a9c9072a90421349213400603dc3375 0x4c2915ba84 0x142abf71464807c6178400cdc387 0x3c2468b553927070c3105200f006898a2a3b 0x230bf23244e51d1ae104e305298c1a600c10b87 0xe289ca84 0x8c2fc9c623d54064807b8a1a600c9ca3a 0xc946101e00cd30d3) (l 0x4e46923b00603d6b821 0x3243491dc6100603d6b939 0x8c2b5cf812836e6c86923b00603c529a1 0x230ad336e8f513225040294a39a000603c61a85 0x84346194821a11a6080519ae 0x8f48138c0b0e2e308d300603c74138 0x2951d46100603c101a1 0x1185baa0e3466805282000603c69808) (l 0xa501200d5e993 0x435c62d75a618c810091a629407c610068f474138 0x1046100603c52a3a 0xf14a00e30820 0x5871802069c6100603c22138 0x847a29407c6100634dc61ae 0x4618883f83008c346a892723d27202052b8c00603c53993 0x1186220601180207f1393268f452b8c00603c53a4e) (l 0x295c6461006020078d3 0x210ca03c9c8a5006e3069193 0x47449d1caa8250195b7b8a 0x4617188e91c85124a4087f13906a00c670a7 0x9c38c007184078a5 0x46100603dc6138 0xc812408edd5c52a8 0xf007184228a5))
(n (l 0x46100603dc6045 0x1c646100603c5238b 0x718407b8c 0x718407b8a 0x2246100603c878d2 0x6504200c9c809 0x8407844007184698a5 0xc07c61) (l 0x1c5b0c00603c9caa9 0x41ea081a9208c0aa0eab8e 0xaa1e100f0064e62db45 0xa501200c9cb45 0x12501200dc5aa7 0x8c0fc9062d36b06b81e17f3048f15d20f 0x1281a30be14a3010426211507008 0x2d550036810062) (l 0xc07820 0x1180878212d28f001809 0x1c7a3c00603dc5a0f 0x3c01a3c 0x680528a600603dc3b8a 0x2300d1618135381a00420a11ea8014800c8cb8a 0xe2d679ae204108538ea00603c67835 0xaa609c6014e8ec13386) (l 0x83e2f2d500603cd70a7 0x18507ad500603c31b87 0x1e6b801b8e 0x1e6b801b86 0x38f14a4e4d3055 0x2a80886b821902 0x38f0ca6b89c8a7 0x387006294079ae) (l 0x603dc38a5 0x3c018a4 0x180f 0x142111be09d60a3c 0xdc3064 0x6514e575c338f 0x1ab2ba8f032a0f00608453461 0xc22940604401c64c29abd) (l 0x230a9c70c5a410a0e11a0a1b486304e64d5ec42 0x478e1801821 0xdc323c 0x8f42a9af 0x1c62a847a6b075051142020140f434264c090c7 0x38c57a130d623d5066847500e050144238f60b664c7a2a8 0x20f007181c30a4 0xe2d6a92508e83c32827) (l 0x341ee1a30192 0x9b84308e8f44d991 0x11e89b08f1811c38a 0x69c5e1263791e80e8c0e1a05047 0x45e2ea34d6b86570d18013992 0xdc3460 0x8c200d428653261191e8a5 0x2c10061182d98f) (l 0x38632600c2338b 0x6e18c9846 0x4e8dcc1412026e09e2fc3a 0x15e80370ce28c9827 0x20f0b6490d013755317db983c 0x1c638a006b4c6396970c64cd9239 0x3b470b4cb903c 0x45f57a8f40728547064c23aa9))
(n (l 0x2668e041920 0x1185542380b620dc580e7184e4b4aa7 0x38c01ca982c920 0x15323857a11c50027 0x240aa01d83c 0x470ca00d1eabc8c264c5038b 0x8e00c329938c28f55e0a0 0x46157800c23a3d0ca64c2638a) (l 0x2389b47a6d821991 0x14997b206684520de0a600d1e8478c264dc5b8d 0xdc3193 0x3892920 0xe315305d3246309c8540be18c420ce1e83491a040 0xf40ac2103198c1a44cc20975 0x461714e18d1aa70ca6491e8d202603894058 0xb24a154a3d342e19698a5) (l 0x8c2e29538d247ae18c91a101c16423844 0x552a14098a21484e4c904508e00c4d99f 0x370c11c099a1 0xa89c58de18ea980193957f1841099f 0x544e2e3086357e00d531a327211029858 0x46171631c6f2bf026a14529390068e951044 0xaa4424611a64e5b8845 0x8c26816bad55a6aa542a3b3706c8ba0d2050dd05213900604c0201e) (l 0x4e1429a002600cdc0d0 0x611dc3013 0x11855da7f0c605d1c9392661942d008024dd430b8b 0x11cdb00811a8f4699a1 0x8c2b4c4d84502f17c31a37010a8554052 0xdc3047 0x1185c5a3a0a64981484650a4e5532bf 0xdc3012) (l 0x23b25c6e0140e200a09c3181f 0xe1801938 0xe1801a3b 0xdc345f 0x1b86 0x9b0878286ea481c5027 0x105b871411856a83d 0x50831c9c8a000718423921) (l 0x9cc6147400c098a0 0x7f464c529b68c2831c6859 0x8ee2dc3a8401c17cdb0631a71850623c 0x2fac1272294699a3340a10c12d58c200c31858 0x2308a547404c699390063142cabf 0x8e801c610264e42399e 0x15f28424a00c239391a71840d38c 0xc09a3a8c24e463826) (l 0x4d1d0038c24e463993 0xd1d46127204c63b8d 0x13900604d1d461 0x359712a442208d0266982d9930064e62d8a1 0x3264e409a3a71a34c018a4 0x70e29413a85 0x46059e1919f0cf3463d00f8f6360a006f935 0x326168c6829) (l 0x8f0819ab71a04c02ac1 0x7f82cc2b6b029622c5c 0x2301933464e40980314a34dc6827 0xca49c8181f0066acc9ac1 0x63b878c06d85235c 0xe387bb44684755608c717875d531aa006290fd01332634966b8d 0x47918009803 0x54464c1a84d8c034d1d38c))
(n (l 0x2303441a2715071035780d4269e300464c0d9a8 0x479180098a4 0x1180c12d571a294c992900434966b3c 0x71a34852a3c0051816a9ae 0x295c6a3c00434a301aa 0xd7b8f0ca49c670020424a412102 0x11e00214a34a30044 0x23c004296300d2) (l 0x10a58c08f0d7044 0x2478296301ae 0x23038f71a194d501347884410062 0x500714adbc28a01 0x9c60478080d5047 0x4635e0245282047806e3038c 0x53a3c042d7404abd 0x118160b5c) (l 0x118009a3c 0x3b01084459e4095401e 0x2302d52000215aa3d04c3f8410560b040964acf14a64cd8021 0x13326022301af 0x1ae08a11c098a58c064d6a8d3 0x46001c11dc3a382722951eb8a 0x1180629ae03c1140999308e00cea8a5 0x11822dc455a80ed079ae08e684638613541942d80302664d1a09b) (l 0x6751c083688039c4920 0x11d17e0b6e3c63a0d 0x520038c064d1ead4 0x116c520038c08f4c9812 0x1180690a0248b341e12001cc20cf23a 0x11822f0285aab34239030b63485005510618c018138b664cd9239 0x1733420382c920 0x2303425aa6a81e17301c64d4e0d0) (l 0x1c58285822856780332616c09846 0xd10d08470788e1b8924 0x520038c064d1ec5b 0x5246000664d1e8a0 0x11e8038c064c520c6 0x8c064c018a4 0x2380332718160a3c 0x2d570e11c5280e8c064d1e812) (l 0x27200c5284d 0x11816a23d35c6342385801c64cba8d3 0x64c01c60 0x664c23ad4 0xc9c6108e8f56a812 0x247a6c0db1af47011e309ab 0x11d6ac6147a294c99af 0x11d6aa3d14b184c9abd) (l 0x62856474008c6b8b34c34cd70205aa64c1a104 0x230b8d7162102b1ae2bc0241029c104698010a5326b54628d3 0x46171ae2c4220e34c6b8c99a814c31d4e00214ab5441009 0x15e04714ab04d72d532718401371 0x11d6ac6147a64c52808 0x230ad508e8f4c98a5 0x927f84c81b54e464db38a7849c22f89a 0xf13c213c7f89223d092e28db1b22324cd3804754e2640dc5f) (l 0x465e127008e6849200236c4e51d0098c2b55c6371 0x11d1ead58c2008c9809 0x2309245ae3482a9b21404e5ada3b04211d5289b 0x50055248b5c6904d36c6c85a847272b54108028c28edb845e 0xb6b5d6a859042154ab8d216a0100119308f184d723b 0x169974248a9d1ea3a16a0a01089a00464dc545f 0x4911d04d0501149c8215ab185c5aa7 0x8e8690b532026c2380224864db8044))
(n (l 0x46108e64d1ead5 0x4615826b81084509a64c2389b 0x16098e8c264c268a1 0x3c2036125380472328e84c92436c26953b8a 0xc72c18c264c2489f 0x230a3d08a11cc9924 0x11e9b613611423991 0xc9c6147a1142389b) (l 0x46147a0fc50845004834c98ec 0x1185c5abb46c41426a0d04012d4e0c3 0x8c28340584d186aecbeb7f 0x4747b184c9845 0xdd4259218c28f5269af 0x230b7557a1dc07a013fc824258b547a64ccd8a5 0x24a64c07a39 0x8c2dd49280f16a134f184747a64cff2bd) (l 0x582024328218c264c52b8d 0x11ec613260842384d 0x230b7047a8e0d780714e080012113261940d84c 0x23888829d1b0201bf185ba065 0x8c200825a3d41e60c0d82035eadcd9375 0x236576adc2686200483cb3a4c 0x32611d1ec61 0x11a0e83c46e0db139208838010451fc40030842) (l 0x23d32611c269af 0x46014a2814999316a641c3b3c 0x4d47a64c23821 0x1ae3260fc79052 0x11801f8d23046b82699347a0816a8a1 0x4d47a64c23991 0x1c79935a806dc49a82bc0802b1a618e634f1b3c 0x1181e10435268f49b1ae136008db104040b510e09e) (l 0x4d47a11cc9ad4 0x921471a46d89cb0c8c0025380d1 0xd80914a4d51ec60326b5446ace 0xb544209b14a34c1046001264d67905 0x9c9b6716025862a9 0x84c846047a64c1ab8a 0x194d51a832600919029 0x23d3271816a990) (l 0x4d1a6e2d1ec605aa64c108a6 0xb5630193 0x11ca3c 0x810c601a40a16a84c 0x50648690218c000826b8a 0x8108d28c00a16a8a4 0x8142d58c008469284 0x13507a853240a0694600420096a8a5) (l 0x118014a7f 0x50b18026829 0x71c29542abf324e1c140a000408469938 0x4d14a64810a85005180220d2 0x142d40044e4520211411811c0d3 0x1400a0268028c0084c98a4 0x23004d00408542b87 0x10a86980232428208008) (l 0x23028509a008108a0 0xe1a30138 0x4600040854284d 0x1428028c064c10828 0x28504200a30193 0xc904c8c000942829 0x209834c140a4 0x2858c008401387))
(n (l 0x8c008401285 0x43d5aab3c2212c106398699750980086f047 0x472084140021a7180d904c 0x23d2ea18c238a50424e405007 0x51180c902100434d6a8a6 0x14ab3c26a8447a03cbac600504c8012c91a60209623b 0x45770ee141423d00403d39883 0x2cf0504d49c84d5080091e864) (l 0x14223914edc410ad51a6135678650044e5c2809 0x1c5ad51a61946f0022721840f8a7 0x8ca151e8b50fa00832835273184268a7 0x875045c237e6b688d6bad35528986881b4025d4108d316a4e5aaa0f 0x4617f40851c2a81ee03481b863c6339c620e 0x11862238e7185a5078f321e06c698ce2022d44538b 0x111087b8a19c34cfeaa0 0x38b0420081a9921a44e54284d08e18c5a975) (l 0xe383082132411c268d250a2d5c58352e84e4010a0 0xe38309922ae2d4108d208ea149c84d0040d431b8b 0x8f49c80209a19567808 0x3c80aa847a1349c8211a7185fd047 0x484d00408432acf35c4e630046 0x4d1a68f4108020ca4e5678a1 0x1400263002109ab3c698020ca4e4c91a0 0xf47a1349c8211a718423857) (l 0x2f23921ee3032809551184861a0 0x1185c602f14e0d09c9270164d51c86555008467285 0x8c2af5540650124e487a39340085428a7 0x1c31a05000a10712447a3122023a 0x47a34c9c84d00419567821 0x658c029d1e993 0x13909a00809a8459e29c46900 0xb3cd02d4) (l 0x1c388d88202553a81 0x12e2c9caa9 0x47a19469802272b3c26c60 0xa80101ae59e34c42047 0x1541391a6b3c14132 0x1a6195679390048f426a84 0x8c2e3092992108080048a000434d678652004e4af2a8 0x230b86036dc55f88d0ac081549390128e803b7f) (l 0x11862038659eafc2b23d20806c4020e2bc234210d3340aa4638200124e4f1a3a 0x1101c33735aa9fc421b8208080048d303611c4023b 0x1a61349ca3d0ca00967847 0xa54e268112125012080930a64764e46145f 0x1186982050a4e4048658c206d6ba3b 0x8e80da3d34002432aa98c24e4038a4 0x4610120802684659e19542a3d1a606c9caa9 0x209185c5a51) (l 0x1a321eb04014615506822f0df 0x410f1acf068e1846aa0 0x8c2dd55404947a8395391f 0x461068aa010065036008f193900e8e942acf0124cd1e9a0 0x11855401b24e6c11e8464741941013920834dc545e 0x781b24a6844ba3d20834dba0a6 0x1949cacf0041351e8d3 0x4b8e342aa0103f27ec8889cbfb) (l 0x3c54ce3023924 0x1c72d1012af4c10d28c20089c9050407891caa8 0x11811d374 0x23d8c013423993 0x2047a4e4049051a518026924 0x947a4e4268021a4b3c10105 0x5e401541d341f1814138e 0x8f51210431c0081019227283cd08d3))
(n (l 0x100d314a2108200927318107238 0x11811e82005034d679040364e4010de 0xc902847a008108d327318026b8e 0x27318092809 0x272a1069c6047a009678a4 0x4e42d029 0x46024a4e410a3d 0x11180db23c) (l 0x2951ca3d273180d02d4 0x4607167882facf3464e469933010081bf858 0x4e630125 0x1391a71816a803 0x4e6300d3 0x11d1d1241a428007044 0x22b8f3240391d028248280ba021 0x68345076b555403c) (l 0x23a2480a16a8d20064e4c938f 0x11809c803 0x27318050812 0x11809c8a1 0x230139 0x11d0a000434e3038a 0x34d42b87324008501a1 0x40a230021) (l 0xb3cf19b828806c2b38b 0x1180010a0 0xa30285 0x8f4820ea01234cba845 0x118001020 0x5088ea3038a 0x6c0960d321c06d071a1 0x230002) (l 0x23001b 0x70eb55088e619e00c26033 0x115dc285a54c4b86d00359e16419004 0x2924c8730d300a03031047 0x115dc5b8770adc5678dd47a0a09912e03434cd180325408553127 0x474a1230021 0xe1d1d8ea1a65d45e045 0xb6aa9668055084b8ce1d7) (l 0x23005508b3c2d828 0xe1c9c28508c01413828 0x460 0x5d1c72ce 0x4f2d14e08f4f30a0364490520a208ee1c0223a 0x70e4806923b50a010ba003 0x8a1497387 0xb68ec68009) (l 0x2d30048ec509a1 0x11292850b17c32862 0x22f92844aa1452857 0x13825ca1402047 0x14671c681129b750a07c9445f004024130a7 0x25ca1402138 0xdd560a3d47402c4f9a027201cd78b3 0xe301082f5508e49c8ce50a11c04856) (l 0x8f5c600227219404120 0x52a850104e4022a9 0x55034c32a3d16a4e5c5047 0x50a8f4231390fa2d40113706a194c98a7 0x38c06aaa11e8a527208432a851a61f45ab8a 0x9c80257ee2c50aa1 0x1c5aa657e34c0493900418491aa1 0x649428a50ca8f49c8d3)))
open T8 in private def ml1 : T8 := (n
(n (l 0x1218dc61b21a46480138b27229422aa1 0x49569aa714aaa22f857 0x142a3d0ca4e452992 0x28547a098d8009326194c8821 0x494d817f4701941302801264c0123d27206d42b74 0x1ba92514a08099a3d0040a1540093261940d905 0x11ea8514a4e432809 0x11e9390caa1452b8c) (l 0x1390caa151e8a5 0x2853260091e8d30ca4e41081a 0x2bc1a6e390698e 0x50a4e423003 0x11e8651a64e542993 0x6547a4e5428d3 0x18e1a000942a3d0ca4e5c5b8d 0x11e865004348c7193) (l 0xd07160091e86550a4e569829 0x280b61940123d1a04e567808 0x23d0ca4e542b8b 0xe289ca3d50a34852003 0xe280123d05016c692cf0ca4e51c9a0 0x59eaa54286547a4e426b87 0x47a4e432a85 0x11e80227219423029) (l 0x716284528d90044e4d1abf 0x3280247a4e42304c 0x38e5821113384d3c2a10140d30044e4ef993 0x71ca10ef84405034c268110044e4c90a4 0x69a3d14a649c60020ca1349c808 0x5761802b0020ca684b7aa0 0x1c3abf474210048de0364e4100a7 0x22721951e846) (l 0x38e2eab04048d314aaf4012840ca4e4b8b8d 0x5286547a4e4010d3 0x2728f432802 0x1c70475820149c8030ca6495438d 0x57aaed422393044e49986102e048328a501c18c508a6 0x1aa474084678d2 0x4e432a3d 0x4784e414003) (l 0x3fa09a64cdb03571a3cd1d1a0 0x1c6b8821a6d83181f04234d5d0ce 0x1c6a3c1a64e4140a4 0xe355b1af246008948a701e19410a85 0x14e195fd38f 0x6571a4e469821 0xd20044a4d7820 0x2d771a6d8918d224e0089486571ca155b1af) (l 0x19c09209929004084079af 0x4a3c35e5a41080258234c1220f 0x9c865 0x472b541322427268107370 0xd002647a4e5b9c5f 0x6816080221e37e2f2a8 0x272839c6021 0x51b8c35e8f51c371) (l 0x9ca0e 0x201012890878a31be8754ab8f 0x139 0x9fc4200241e4941a0df 0x806fc83c010a50c2209b945e 0x1b638a6e8a14100a50131705001a 0x3280914487cd7c5f 0x9fc1a0a50ee23017b87))
(n (l 0x24528214fe0d017b87 0x13f803 0xf4fe34c10808 0x2942c27f0ac03d07021 0x846e80800100f14aa1467c5e 0x1af 0x8004a84 0x290533744400a21e23a) (l 0x2854e0898520a60500251009f 0x8004a7e 0x50a0253fb87 0x8004a3a 0x4760a142826036024530a4 0x800481b 0x70e11c07285 0x114638de05000d1923b) (l 0x20 0xa11048d014c34801046 0x70e338928240ca02417ab8 0xa111d0d2 0xdd487828714adc13a7a 0x2bf50804c319250068e86e27b 0x655088e95f829 0x8e942003) (l 0xc757e8e82c27e 0x1c38d34680091d047 0x41ca103ba7f 0 0 0 0 0) z z z z)
z
z
z
z
z
z)
open T8 in private def multiLits : T8 := n ml0 ml1 z z z z z z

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
(n (l 0x830254c030ce834e15725356d19ae745b4b61e9800e1560b0d2923e16c03f391a4e8003d4971a1c82b2c84dce47e08d0f82707e0c8173207d9df3851ac16070294543c461381020747e0c8058565816ae5434060541c869211d7e8fe384c9338fa755600308b0c5470a48921d0665825234850078d22ac3f1a361145f1054d6b 0xd402d01e00804c9308e5648e2dc4aa8a33e1d4af282c0d63f41b8062ea101681658e36018e043ab0eaa4e8810039d60b1c91218508434c121fdce925656e0e24d323c4aaa545571d4401fa340fe60fde74d3f0160fd06e5658758168e36018e0430295613a675c2601058e7490c28422466982400f0fd6e9d025b38b24e538e 0x9d76e35004683fc40d0b24c04084e26ac47878392246817189a40b7c252b40b80cd5ce80d49ff82db685864d50a1602013168713525643ab1e04182d702d37467020f1d5a300c18b848d5283c042ecee02cf09db12838033573a0355d5a380c9754ae652ba0416f04e0943287738acd61f0045cc81b0f382c2b07984eb18944 0x6718a5c261d681721826d0b8b0e5021829b30c86d8464dfc7c05e6ba54ac88c3f449927000715a409611e021760b3d3187fb324759d623c0611a800db96102ef02eb088308c112002c7507706c7431111f304e2ff7e92b2470771204aaa584782e0027bdcda1f4e06b0f80882d00b9ceb2001742047ce330c322906a0b0bcbf3 0xaeb45c1d80d4207c13398668b61281c8ff08a0447845fe72275916800071a05f6ba11d5dd4ab472cf0b398780c23a61972d2480001a83f8229d6a1c872094387e52d829597000011ec32cf2c1e3541a8b9903ebea6509229655c408f6ec226d12801f6c8017b86a7946a01a23c000292dd32d8eba8bde32cd61f0045d04326bd 0xc275db8d417d6118c6e8461bac8e37a1000334c02170eb2bb106e89c0668b63b680381a75a3cac06c1a80d9e0b6d2da0396a80ffe7695c88bdc634bfa7688f2761ca83649d6ecaac06c1a81ac7cc133e008b90db1481929406abd00b41301101e1a6018006a0900f802cb3203c1597700b85d6bae42e17e4d4094794e8c5c1c0 0xb4bb93fc4116c0a310cb83ba823dde58b401f6351aa06a8385cb1924b89d64b4a221860f0d85603c0610f348d024000770a36090a4093711902f76af4cd2c62489c266b17ac23b160201390c3ac427c011724c92710231006170ee21c173aecc4a02606a0cd02e72ac60502c901496770f014607a149e99ac008d4161582f2fc 0x605c01859d8030763c2717a43895deb523b03005c0e040828092ea2511d609bfc19bf1e138bd21c4aef5a91d803071802e070204140497504bb2511d609f941b3d8342c2f2ca3391ca0e34820e3000e1986218e6a56bd6f562d065d875c86352203540d5103e111083032b0f48c0ac784e29712489fc24aa0202ff305cba8945) (l 0xd62f140c6c5ef9d58807767762891d7a2713b003aa05a0980ccc304f25c04ec50317246c1f5c97e4c225603c1c4f061eb9d2b0eb976097e42e2f143905f60537b1de48343a64d7120e35d7a9d89fb951bba11d59c64cf8cbbc802901898a36a0770d0f34b1894277d61d602013065c5c760af15120d30f1d7ae8ef040c3c7025 0x808477c9394c604717710e04a0ad04a0c592602013089daa811e6183579aed11d010bbc83c24673a150eaa0600503a400062c66d804395d9a02d7280987193a85a1380ccc3f31ca062fa740007a4a630216b5b04ea1684e0c3f31ca058187d9216b321d99c4ab001abb154b0e64918002cca30e76116203cd6040586442e25e4 0xed906ea734789415a408f309ff9ca8e841daf402d0221861ca00032a3b859a39e9415a408f300c7d731e14ed2604c2a049db20dd4e68f13f73b84ea3a513cafad264136eb624e9ac3c0a5f4a9693218c9d4437822a76025bd4083fbbeb5644c9cc9c0051c73951d083b5e83540b40881998609062604c817160b18862ffd0b0c 0x6d3eac90b19f66878280484e35006ea737591c7cc2ac094b70771e245b102e400c5c87023cc27fe11160b1cc6210086661d5804cc281803233b849927818c9d493209b75b127408a6b00a1e04046c2e1d288673a144cf402d022558bd14ec049a7ab012dd6699ce7219384fdc13562615aa046026e2f831f3c29da5cc615024 0xb1bc218eb51f0b60702390fe0c05c43589223814b29d8165d845b17ac3ac2645eee1a5488a2958e4640d506a3662c09b44521e3c8812f0b0923a30cfc671d0685601e440cd2954c2f5433ab91db278d1ca83b5e805a0441cd1e0004a5530bd556cc0b1990804f04ea5692fa1b7d284742edd7a03282d0221ce818074b94014ab 0x74d7958d7ed411a4a2b50747dca064e0f072182e624e1bf8049295d86cc29a4e89e157173207c14dec64d671d583b9aa0ae38bea1739eac04c1179d84e13f7049772bb848d2744a28e43f82b8e191452b1c8cc0fa4f00b0923a3f8ce3a0c030cd1d718b1601d7098c46044184512096ce2c17f840fa74081b32c102e10265580 0xd1ce82b899b8bf619ac61006a1389d609d5813071abb177491a3ca869dfacbc530cbd41f06f029173a68262ac1281a13fc1488d3ba5b5732a4f83c1d396d02bb6191f06f1142ae007e346c73b0e787a593e8e3267cd3acd330f09c26447c1bc0a428f5008232340f08d25142f0c6f98d5c635683bf728e438609252b66119cf0 0x440c2f2cf2d981f401f757173ef52342d00b0197bbd5de24697182ef02eb3a8b8053206088f60c1112c160bc2593929313fdb341fdd347d10c1c88a3149dda4697436ad8849f016306812c224e0c3a480699f06f1143e300fd23c804fa3b8d4081738c70032b5ec8f83788a0ff03316b12801d583b84cbb307f1393b848d2515) (l 0x3419523c2ce7642669e8586e93f733075a078260c34811e22834c99d22601bf2cad1a56d30e251439601e8384c90415bac525683ff85c0c3a97b0469dea3981a0fa1408730cb00059bac99913e8e3267c3ac62491873b16031602022cd076f841a5424c13104e418c0af498f0024e2389020adc1144ad0e4e8c944ba9fe5dc8e 0xe803a20fe5305640c0676d718f1e65032f84c9189534265fc421bbf420fd7baf69df2ccb17843ef5a6b01a5315b72e20ec8d36acba34c38eac09c129ab3133200f0041b5f6183373081ab61d6100b0258280f18b0009dc00dc41b8704cea52c199acacf82346186c0a14762b0ce630803509c4eb10660392588ec48d04179da5 0x5a0cc423bc140d0cde06a43803308a4044b17801937f7b21393b18340b120310bbb4253ba4c327954ecf58271c2f46825043f581dede31a76087a586e7c1959874ca12334ef951e0cc5d02ebc90580203788a0013b82f3580789e74453c04082f497c2bdd7b5813b0f17b4b701d6c19f85e6b4d605a10c14672233dfd8648368 0xa50318a41f23a92358853084f084b4c5dfa8132cd0aefc4c18ca8031a907a90c066a9cd2b9ac1a981a7a6a57da7a5135fb81b5034b0d4a5ae695f1eb4ba851967b568701357d21a924896b4699302c0400482690e3d092405808027fa48228972715d945067200399100433f8cf825a9bc450f090d890e5f481a581a39960063 0xc04c58d88e2e3af72e734cdc270c52481cc2c09fb08029051124e34718065986632a48b20e15b8bedf03ac5810649a5418bbfd1da9ed45320607888a0dc924033b4043c4f4a9b53d486e57f29b114c818937ab5dda83cd9060166b4a8f6235fe8300deb419885aa6c527a914c818215c056eed57d61e6c8348b4a9752da4d69e 0xa5e852cd6f5a10b24f4731671a38e8342b00c3354c837da7a5524f71cd7751c674697d21477372e8b4382701adb283de98158027b9144afb4f5a9b9316aea04450d911b0413048328d01a981a7a6a436a10835b302b004219d71df68431842f83f436a10875b10b6033dee437a1a928006ae96b2896d5df4810f69897a5cfe2d 0xde723b341e3b35d18c0a1e08c60f5438be00263581a0e502584c028219864df8a5b28051ad0b08c6301009a3be336c8384d02c2249c8621bc21acb7302533a3607e301400f915b5687707076a93afde6bc9d9f99072188c2290f1e45d1d06160030cd24033346c065e56b04913b7b1017b4905a0737a89f3c348d108015e4c00 0x2760d1440550e0816029b34f92fa3e68f2248c1b19834ab0d3e4be8f9a3c89236e5eec6403850748ea030878aebec583633069561d09e80d7cff2ee4722055570058dcf917b34f92fa3e68f2248c43d96e1dc9895e931e734389020b32f9a3e095ad06710ee10e69bd5d83a80c30450f3204759141cb05b60187448d5d71810c) (l 0x150a410fe2892da1c5155bf152608fc036b24c93c77c94673b2ee6c58ccfab11e09c12801bc1cd1f140d9c1daf409e2e6029bd502602203c34c27d866019f8bc0c6abcd3aaa7c1d4f110e2af031a9d54830185d89f12da6353c45ad8c529a05012ee7338527587487a72a76bf2041eee308aec4a68e15e220e94f83a05229cdc 0x4c9c026299c698a023c8dd825b30bbeb111e11160537c96066f9a0bc48e43007ce85e8354098088020615b1619825806118268ef478228d5d4e70fa2e4b9b54c6466ca357522e77cb19bdef4221c77a039cabd9c2bc759406f4220d39bdc83d5f561302c0dc912d0e235f8c80302f783a9c13e68ce0660948b22f7832bb9410c 0x166c2a58b04829811ff011e6ac3a50f5804e841baf41a17aa04c04427002033bb8218259c73982414d846ed5783bc4312f41c97cd04a04401009a460134fc841980609621a5038c12271dc27fe2184c9306de1992789810d7bd580beca33a561498540903744e2737c577895a5e0ae84e0e94ee0fc612b0840912878af2109c2 0x6c93115e785038f6169ec0980ccc36391c659d35e541156f313c281c7bcb40e2c0e1c0e0c0dfc2eb88a7080bca451a60b5a037b3eab54098271f97e4a2a1a1739b0a9dc3f5926012950440ccc320c261c5d38f89f9c460dcc228c0ddc38ad80f9831b9f80dbcb81da3c2844f81b98e54f8a1136568225c224c2d0d308b541f50 0x2d535e148e84f8a0bde7e033b3a514aae625cd5026022258270b90a802434c334a939f5598639220ddc7c8098fd61906fe117e070e073678508bb038303970393159b116e63d038b08b33e2802202f2914674a1eb08fe5ea81302d12c1382955ccf2544c7d9448d0b2a01987bb4a93998786238b20d854ee02602432337c2614 0x7dd14c82ad90011105029dec8cb14f362dae6c488f9e7cc0fb679204e936e7caddce2b0d4b70ee4f82238fba003705029d88296ada2df847501388e934c9171e476cfe12c03be502b8a080c1f74532a0159a82ffd6a98a5937e0b6c1ad804118e0480ebc0eac0e9c98206f607467d508c3039f79a9904402086189314047bd8f 0x61c84678735e82579b232c53c6b8c8af3d2a6dcb82db389fd6e13880009b21f0000cb88e79e4843a4c7079c84a3f29862b80483a33ea95e06c58c82c72453a7b819898088019b5e232d656d578182625629600f8a7b0102515c50006773f0222dc9c51dcb0d4471f754101803b75080766a08fba060470a6538ac352dc238772 0xa931d05995c60c466a8195007c94576dfafe36ab14b8a8fe220c2e3b80a829895da61d004026331e318f930c9c6b81da6581d18a2c4d3dc0d8000b300e249fb47a23cd082be815095e2d59d44c911fb04d66093114ae39e2649ae1d45abd90af1fb5cf310587a3d10f8105084a9e1e68f04056810ea030af1f42724073fcc7e9) (l 0x188c717c25d9449bf08c6202001f0e809e5c18d3c239d0362da300067b8e482c7afb330cf2429b24822355e248f27d4f8ee64547f1106171dc04c0a8098a4931d60dac9822bf63aa4cd0758e89f3bb8235c7823a9061fd53e0f54c6a529980940759b594411a60f1793d141e01641e3d140b25785320ab6242bc35c008cd01dd 0xfca681f4664788db7a485ae3ad233a8b56ffa83062f945c67a98061708409ef5f0f740efc7b26510a9b48c765018868823fc800078321e0c28428b8cf530b84203c018708ca26704707650182857032a4cc82190f060a2c0a1b5885934f80522938540f1e8a0592bcaf0cd0023559861d64184c14b089c0009fe3a02015c300c 0x8cb0018e6a9f859bc415260b6d2394cd3321fea06c8418ba9098b2291d007840019550727357a04415284343ba1e5210f550a5b3c948793627d40af67c280e10566970b3471c820f2a735eaa6554a4d89071345ea210101e2ea427a68a4580c590f091cf2c36598a9b0383ba4ab3d962a86cd8903c815ec7ac1df65128842047 0x2c0c8702818c2371160dac3fd81432b8403d6cf2d36b8070c310ce3261dae02c6784100a1e468b077dfb47a23cd082be815095e2d59d44c973c6b8cd19650800235581430c26054fcb00c6270003907867f1106ee02a08880c820c5f280471846f8361c7f53a00c6f1c2028b240050dac2453c578f807a1e4b640a60dec5e2b 0x4eab30c52c3ac83f901302a154855dfac81e38a45e89402232c1e08ea15499358da1f0a9b8907c1002651045f05d131a44500ddde41090a1eae2b33e114590581414c7ada2cf27d403778d21e91e08f847520c1bc5d0516a960507e1403702128b06d61639958f5e2a8400d9b075c473b194166cb1dd26317b46470684ab14a 0xd925fd7d56296793ea05c771f202605478d2af53661527eba3d94049ec7482a0ae0e60247e50e06e5c47981e58477890dcfc0036cba1eb11d61b373a27c00bec704028f312984a04ab4a806d71613c094570970367d41000709170e77c9ea833fec3097626017427fca80ff77302203c34c3300cf047527255e15e7862128010 0x5a5cecb280debdb423dc37af691b584fe596c4449aa60bf6507a8184512438cd68d6ba0ab436efec0f48267b08030f94ea8333c812ed22cb20108f0d538a5b8f823b96388032815c566156d9c14c8764231c5fc4900468cc323801828090156cb3570532195266230020f0d410186388b3f0897306389206b7150a264382db14 0xa0b7677afc1b31de305b66a603d46d68d6e02f21b80a3d60062be3a8cc4286bb3ee45c378e213548703d4cca07a63718974319607c81d1ade871e84e970b7807a606f618a0f53059881110d1ee1fb88195090dac22fc2b09dc967b084ff8eb4d9028a06491600f84bb09941806792054198c661e710223e503cf0143d5406af6) (l 0xd08134e12b125a9bc1301a938096bf8cc432c2601f1c040e9767dc8b86f1c41acfee21a1dc3d4f261eea33f612ecfb9170de3887004f13548719949c2a190906a41f25ae0746b7a6e8ef53baca037a0b76fa28211f29de29850c444f7260b1a938096bf8fab425662068f120611fe11f626135678204d3a50e3d09c296a6f037 0x1807f186631d5c3483d7081b0fd03081a58ea5891701cdcf2a7a4bb06d49cafb8e23ec1bc311ef27f13a198574150a10ae08c669058419fe307ae9e507e86d504a5ccce07ca8cf94e33890f4068485a784206fd940d6557ed2f757b6982f280308a24873f25a5834aba0588ab46b700100d6f3915f1c3120e3cb2607d258d0e3 0x3e1305cdc0007dc409390e1832a1264c96b7c8d48134871e84f12b125a9bc1304dd1dea7759406f53fa8214f08f94c160c22893bc5801ea9c12989f90478562568d6e0080f310160207c6012cf7299958060918c68f09861866117802313a4cda12262b93a3df53ea9f13f8660b107e4241a1ce457c70f684f68ce01832b0994 0xaf4d8048d848b93b47a0964b0b09a980de573a602649cac32b087da205471828bb861e0f43344ed12c959613539914786f0140120682b9500851f71940231856a2e7dc22661e0c615abf4050680b10d01e8f0de20c0245c03118184e0171239c83b2323c132c074254268895cff44ac8f022a658bc09807c90d730a969866cb0 0x7c70c4343ba0bb6ca200dff5990f74fdfb469189271c870ebe34403832a2592d02e169b1246123eaf9fd67bafd97c0aa1fc05912c13fdb06e5c3c3380195809f7d18c9f57e89f13f86613a1620c01197863f00c2a421748ccac764150227a3c378911cb0258303535889c23c55c0a02a3f433052b2b90146685e0aa1fc349ee8 0x8c54a0288cc2062a3f4014390e1b44669080fb9d1162c1f18804e59c004fec21027b89088c1b569cb007be18c4027899ad62502a7400de1110a8428b145c381bc50c21f030190bb6d12884079660f6c3b208be40fe31e5f0a268216c160daf811b5b3864d5e4d8bae83931aea0646116141f3a8c620460efc24add1162ce45 0xc4100b1048198341fa02b780c82bd0820101c0c8030d19c810b93024cb04e09f25cc22a105413c0e09ea10c0439d75048db3878313a26f01de274b6a1c8c7d57c70d4ad624f686300821fcb90c687f7d4fa87e3bcf796d4c7d18c3307227c5fa1c352b58807062f60b7f0cc27400df51fbcbee1c806d386c16a56fe19ad984e8 0x319c431a544ab6f96135358815f946290cc028a010681f09da88e58080b08b102bf80ca29f20903a06675cc420e0b14bd0b042404040607223b4c632c0231a1d9c44b162a12566a6f9dd68631bb6a569e21d0e197046b20c23d8c5ce8a68952814cc0f2c80f08059b06596e1013195037b3ed0784ce83185006e100ea80cd9c3) (l 0x620b402c54dcdc350a09238e3020e88566910c840392b5cc43f0b8195a32240fbd99a545c0c901f5a0614c1286127ec853acc81724818530b3459234824ec0f9c2904ed800058014811e228140849b84998497ae827c0717158006210e86f13228f0de2fc50483018cbe8ff29e14020d0218841c3102583a1435092b08303b60 0xae0025800cd998a0c5e50403bc141ad601dec1d4d30e3178a00c30900104ab84a984a787b44b01c005805e747e2001311cfe24cea2d127c1296072e128ef683f388a94000019039ca7004602cd4b88517f003a560975811190630e60681e850260839e68b200010a3a88295c08185303391ab182206418c0901a07a1409820e7 0x506bd609ca1103f725887310c0e5b6063acc18871505abc0257c256ded26340679982eb6c9f1a0900b1d3000518a00fcc4c15632c058b204543d358048009641d67241c9d493f459a1906307a140afc628b02244002142ce4ac4300c62c2328ccf7698582888066c131789181ff4934ec60e68818c0701a3d80f41ce063a0059 0x84b1932c950dfbbf1f2a285600330219669620e760724f9c9ae6952864ad7b228c60c82e875a341cd8478f510625180724b0962805586b9860087ccc1d68a87f08055140c00ffcf2ac917acea80fecc321076de3d4007e8e3b25f2631607b9a07cd5ef5b08601200818c347a5dc5d332142a5c9773134b00200229173f910963 0x277f070040750ea3c30eb184fe20795fc850598e0bd90a1e5aefe342501ff8a81b00ce3c0e607ec42d8686193cab2459d72b3d6385e259df3a07f632001030284a5e7260f041d8081f53788a1ea25e32cf50010776115054a85016260100e49622d17ccbe24a021f16008357f0a0d5088201b00648afc09ce4fd65dc4fbca830 0xd1500488f03409c505142a5439005c61c0cfafe83214046d25c246afe16aa060fc8b3544a349d9793a081620d2a28687045df030b347ea349e16631b3a1d43be2b6c6fd82d37ca9c85f8c993dca21095924ecf236161b0839879d34709d1cfe4d42cb3c10f98c599eeb609f40f0042c58262986669e4683425adeb04e7caafc7 0x2b8ca175874c3467424d4559c14459b04459407ce12f612ee12e6237604ee536cb9ccb65631b7f03825083070c312a0e067d09400d0a8c8508ac3505308951fd1404d02c4c24004b20100d922a0d7aca11340a8a54001225bd0403dd96c87c506afe0104cd024b1308103c3409c10109428d703b4081ea581b24b13080498c3a 0x48c635cdf30adc1320c80734fa2951d2290c92c50ec26a60d60304338deac32c7305851848ab841a9ce48084a80174c7307ee51928299608a8380487f9f12f9908a87c54015efbf059761824dc82483467051166c5c001edcb31fe0e600020d2a1a45e8216d1660361a400e23f995872b0aae58516b3808e82e0659e7a9bcfae) (l 0x39dd000fd0c225e48331180da1159a0713cbacb0085be5958b00285c2290320d7b149ff14201bb50000860d00e85482c000d9f611801604172142cbff97e01c00581fe3da2580e325594a8589f20e45d65628f0e100fda83a6a0300068074389e4d061f0514d6718548818b419e22019b17941842f61a05cf042b10c0326fc53 0xb4082ec4d0a1659b83d9d80302f4831282be441c13e1603c9b8d607f2698cb020dbe95743e849f1885981b237803dddd422a1d8a00c2c241460010c0e82c120630166a5c428bf8b1d2b5cbac608c8318732fc0681e8c10736ce68b200010a518ae802cc90d98a0661128e3eb0bc0d33da28030cb7412002265c21a28f00028c4 0x30b2c70da7889424641d34a053303cb3e8e0062dc4fb303a11e00011d75c1382c6d3c423adc8001d3709cb45463b20c4160644259946e23c1eacac1c10861829c9542850c020089580301ac6378dbe584dc1a9ac47cca2a026583ea03fc72c2036561860a29d8021f7ab2c8afb9f80c6d6c7265d02203c010386c33708689201 0xf87a26006c88caac964b0dc1a980628b8004a848ed701cc070423fc2889dd4212599c143b09a9a3cb0c06275886f56196398002cc0209a0d0ac70dde5906257573305346607d0b64382675654a104ef0241e6a72fc0472940e28581207655c03dfca06070ec352b9e1b5043910df08412cdc9a9ac4090498a2e0a28001d08568 0xe892fd2598c5a546f82429181b338422b3628897051c2e16e807b673036646312ab959613701b4970108c3fa0e1324818260c25fde17032b4041f1e6b81b7f8bbe9e3aca8990a759902e49030a67d48485970cff3f51959cc3e8663b40680cb28130474f8622086df051f1d039c46002580a641a159a65980403cb99e0284446 0x6eb98afba693f39306362602203c2713d62725219936e97012282e31a05b7c08e431a1f1338b20d12298980781983c1d92f019538b090011387da870087ba1d7d8a854190cc2f832050ab0c33cf8251840060f01318b00b0d0940f3cad1fa87e46565aa971032281b480b685050a3518c50d7d882139bac1e2b5fd6bfa7659f 0x4a56fe1982e63d629262cd7219d1092118600ae0400e809b300492e73120f8721c3c883291d788e58195806271c5fc8e6321148230c015c081520494c62f5810adf7279518c330216c3e7619172ab3509267141c570e8496d8843b03e006de2ae007f61cf010c8210ac661e54216fd6092adad865831424de3d42e44b0be09a0 0x28390de2a681b303cb3e8e0080f2db68020f8b99f41c8396cf09218599cf7a3a950822e91286603825a0b9b861f019502a67901c28966172aa21b4370a008ad3e1f405764a1503e433bcc87130e340356dc4f88809b8aed9601937f61b080d079e4601bc289665442e51b85006d13e1f4a4b05764a18c4a81f2566999c870e13))
(n (l 0x221d045de662a27e2b1ac72e03085e818c9309539751108430fc12658ac1316a887b3d86a68402cde48368531bef3305d6c565810044d19accef7ad0e3b14c3e12418b5cc80754d03323fef4b702fd9b863554451d43074099645021783c53979302cde483685308acb00858a64d03e2e7b52362b5a8e98d55107e1769061145 0xfd8289034cd920ac2051b4480b30f654462b3704d15014cf602b08049f2fa97e4a0a4ea2e040c298937ca0cb520de6604414098202c80cce70f8a01733e8f90161280cb53de838d9b501b4cd78fa7ad7e68bb438ecb42941c81966f1981f4700263d283f25f522982b28f4530ed59625cba394a01489c13e46b39683d8c128e4 0xbacb018c518103b40340662f945d7740b064013365580b12346fc4cba3c378086687fcf6388f1100c7060c1280f09b71326f8d5eca3c378a1d43bf9203a0262987c8a0a12ab9ea0344f5af81280f0331493184908c300570200740f8b987498e46134cd73a2124600ae3d47f0412660e00f2c80f0f8b9c307004121cd83711c4 0x6520982c42d3e6cc5d9ee0c43d090e776b265d01f9cb8d9c8991034305804c20024ac4f9601ca5b27d2be843b0c30096fb08362e50bc090ca0d3be5125b3305d77413e085b80049589f2dc576212186f8de12d4e27f6018c015009572287a895801fcc642290461802b8102154a313e1601346133e3305d77407e7621378715c 0x700f8b98407006b79f68b2c305873c043989b41581a26a06e01e7261f0302e7619f46110b3f82bdf451f30636bd0e2dbe3805cc3876050e5e2d8078b96517caa31198ba05d6580125627cb60f2417404c4d3ae8786a3630ea0acc425c9530497264b58d49c5f65009a2d14190622018d6a054199589bc25a91d73e8bb2da6476 0x5620b001840c2ba480619d07390593100c78689175d5c700f1960477c4ac4d58d304b959f8834439602ac5054dc576f096a08c1594619548869a0980cf2940e28589f2532209bf96b288253868682571c5f68907404c1f5f8eae45018e0ac2251b9580aa316df0326b3cc59c5a8432261be066ca23c450fc52903e81d1732f12 0x41cd24a9a0980780208219924c2e914b16098ca92c40722854188cc1d69da150e900907349230b20d341300f00406748a24ac582749349c5334cfd51192456b32b960d1967918d0e01320410489af2d8a68b165d04c03c010298266986649272d1256b1950c6a1268c00166032806287a895801fb7c20ee8043765ca926ccf70 0x88608d32934633f1451d0481f40106403868e720182483da74d406850965f8a100e23392a46b78c449e009990e1a003181100e7910d53711c02141be02408550bd58c457dcfc06374d3931300f0220080cc031486ca9a098010542a2199e7fa295021b08e816186050d0a0002cd2c4b5b084f850a8311983ad3b4e905401402) (l 0x389c80620c4a0a1153ba82436438185c46fc1659284f92d73c0434301128c6020d264396ca164ceaca93bc09108253879a06fc165ed4250919a76a46c56b2ed3e87804514a2a63900c20664797a9ea4f0c488611c25b303e87964078003403a36a46c56b7d05da5283910338bc02d0001ea29c0cb6607d0f2ca64e6e058c521 0x680b038010b1a5045c4f8885d013477c321406310816adf019f8005783da77c802660ba24410b671814a1dec4308bbc99821366bdd5f08105e02f498f164020af85e02bdd7a4cc17b5de4e5997a3892928ff70876fd50008834252bc1ed32677cbf049966608a3802eb48806059d9c6d90095e6ba5102621f4649003c0001064 0x964516424440558cc99510705a03c5031d06b807d0041906300394c52756b2c883383373464925c14cbf94aa9ce95d05d6175b136ea4973b190632fc6681e8c110a1cc001118cc2502066ccc215fd6a4ac53178a98061dec4378cd3321c6ad9758682c034a70091089b8809fcb580bc04a80698eea190619858049094c430456 0xa3aee02174502e78630834f919056a3e8393c31f83ea0306b3d46718506f89509201410c032ed46c780451ea0e43cb6607d1de45c031e1af691b036559025282b0595ec462106f66b7ad1141cb488a0042d2f502a260321537006b7d0691605003f68d1a0eb697a087e14de65ae05640c298d9003d1a80190011a61465827419 0x41f409198711e8743804a068049eb04a2969197fb1085b889602eb0a7cbbda259609bb534a8e9148160f02802629b7c4a9218d0eb16260d30cc0303d48319680860d0004c32603d1641c60728bc48c435000fccab016024a60ac6c8397297d1a445019303c4a522982b3c307d0c83182939b8d8b659b565d6299601a5787c341 0x52c84a2988fad463d82ab78e56584dc1a9ac4465c025a2a3023a68f5c128692cc038618d900800a06b18dec6ec959613706a6b1010500a54085d73a69118980112c01314c3300d404cb07d4198483bb8c998f59cf14b4861a00c66815bf74dd342aa353084b142a74b0852d444ad42d66b38241c1fd19f46328d4c204a1e61a1 0xc00155a15e4641806b92cd1cfb4c060c088c6350e584acb09b83537cfc209a8461104d620042837c2c97805800aa1920082238b4481aa30110cd220051e8540d10c379c3ac388e23aeb87a15052e870094709c3652c9b409bf2f4b2bcc5155b0c54b9585f24abb09b83537cc125186896889a06c0053680886ce023aeb1d7006 0x22d108e858da78a8c389ea625351f588e858d96893c5460164c0f597cc268ab21140b0223a86508aa31096e27cc00051e8fd901fe00a40150c8b44d222f0cd032c4c561e7011d17cbae024eb0e17f8642248da00a633119fa5922625a78814ec961b878d2ac0354b5cc8071019c336288a114b81da170a8e6e81d01b19240f6) (l 0x2010c037388a3e0942bf88060982aa118859a178180010b4423aa050b1b4f10c0008d02d3dc8a93908001460632583a3d3611626a6010c828a950235353404f167051151a84406582603401227fb2fdd179b0b36f11080f5b248aad73258e239f4a05065e70eb1d733866c5114228444a0f590a6e13c064d0f44c004d0c80148 0x1c5029ed18c0bfc4e5822f992045b40ca615c0298114c39af9947acc924cec10343340490c0ad4107f07415290457004bd86649b614c159c1a9c8229b260e6bd8664a060e6c922ef608271c270dcf0227864526a52680530d0115b89f0c02258c60c4bacb03158858c5bc66b79b8261b1629a47110d320900ec9a8e7825424a 0x1926901c10806b2592b2c26e0d4dc2000b300b4c8164241afb22a7e196e9d879c3ac75c70bca3008a22ce161e6c1cd004b7834a8bc0a7c19bc78c60045e842d318c6612c959613702c4d4dc201471c454cb07d599af99fc20d009262680e0d465670943303e841d00d013e1a01cac81e8312eb1f9f9e34034010ccab016388e1 0x98a9906950235cc80758b051206d9699b84e01a1818c2201f48641956f822a6583eae8f84464248c015c0800187404d02fb20428041211d4721844a286eea0208235c992d635262d07a996046326a8455f16320980d89c07c64123cac418e62cb342b2fd05804dd201b07d1059402316f1eb99c2c3cd8b82143b4ff1b720f403 0x277d1764f6a2e23ae273d7e0bddbe87800601a53c162ce407810ebe386a56092700cc0f2c80f0d08704e45c26b0e8d3a08cefd80e3b84fa0c63c0fd13a04615c7f0060824cc1c034e82338a3fd8f00c60a4071f19c8060605fa0204248461802b81d013ba9cd6132b168231b2607a93e7d5a6a94e058f190402603211d748b3 0x4a0101c0c633096284b08b135300847ab42312a07404d1df03fc21700001a8063a3e21910c472c02306944d5ee17609d3127b49518841bf9aeea4dcbdc2486a1015b48b1bbff946e02358e47c5b845001606c4d30207c64c205432173a0916286418c070ef0004e4031fa3c268074040d8cae13587404d1df318d3afd05703a 0x5f2dc1a9be628ba861d6bd610f90462c83c0f50428966344a994580b23500f9511a95fe28e1dd7f63ee754a3c3a8a1752aa8f0ea295167013befed09db0f8cd167000ffa482206d1e81f09da0f1f984930589d7335ce8118600ae0f5a2587404c400cc78c964acb08b135394c061263950d332b0021118d6233883c310ea0518 0xbf0d85c204039498262189786590968403c400111aa6e81a040602ff906c1eb88c536d019936e2aeecad0830c86168454ffe4c30c040a07ad3a3682f0210854291b882a18c900813c41ebb4c400c6396c000e49bf131545ee5c06278c81aff5306c9204e23dd03301aec2126e2f97fb2fb60f6c0e41c32b0105572c0064ac588) (l 0xcd110684b4802c3d33c0f90c1730d11987e101660a6e05312e525b85e656cb2c2b715e19531b8ce0018014c80b1594d22693d6107c1b33659aa80b299497201a15016533922c814f62429181b2077473c4f38c0d9982810a6b9f6898cfa2a7f56081833ce2202751711d02f2300de4423bed16050231a1ec39e021b7c42b00c9 0xa0ce27adb164a0fa1b8bc9db1aa4e93266102c1b17e0dc141f0b372175100f5922945016ff04b40cb94ca4b2e9115ef594c80b03d7dc2191bc7e0ba09807c12187ad8b04c19f30774dadcb40cb61e699b84f87aa882403e4305a07d19d4802fc104283c4660a642e88ad0741f2182e67d07224c339cb651c9fa6104193a408de 0xb2c13dce8378fc1984e02c92a21a0660427e895119886042a1098e06e77589f73a44193f453d0448682a63e1054ce0482d3f4720f80b3ce041be034f91342c8b9900f4727e984100483274811bc842cd109020d130330fc37a1829b80f8050d5274993308160ff8fc1b876c2507d0dc5e4143f4466e84f984f786bde14a51485 0x4b3d9d807607c370b9bf04250a034c5a4080b29827fc85015da058605e9db1b85e47a85b2a20d00b01121938832b1c9a322e1bc3cb3e8cc1f838001f757173dcc3e538a8348b4e0092ce0108590485188cc5d02eb2c02914259222820ce190001f042022d5c8e0d4affd7f884fd81938375331a33f47758368420d0df0cd7c82 0xc08eed815108740929f479d3a972668a281829e5516000c970522a08ca150b2bed8090eb460a74b33043ab90540121e74ea61050a4f90cbe11ddb009a544d6b1a1f23518641424183d4007e50a0c0661723082eb4b0580d6f5cf934f14d2002740781104c0080cdbe20ce6329945d6580b228c08e6140e995046842ea204b343 0x41602c8f19adea8a2e812a38cc301160047c0091e00f4122050892e8175960020590244a8a10821011512e73c510289910013a1b5f0118a0c08d67c91143d420de8efba892d52b2ae2271f23c3a8bfe460208f66a93a4bab0436650104f5af81cc0300dc361428c81985c8c23b81828f3bcf020282e90013a03c010318a619b7 0x4e04e8214e834032761f2f1a046a3e3701b03b003321d424c6a000004510a25982823fa3c0a0b1508f8143b06080327625e004d81cca6400804fd44000786d7be57d4c51120a459bd69f0c9d80412f0a86a08f9320d8400079f4ad403b06c47c990f95cb498e13fd080039140000115cac9bfa311988f0893245d02eb011143d 0x90b9b804bd00400dbe342b02b77d641a4594462de335bce3a0c030cd6219c4a809068ea85001b5240b0c1e159f038d1640309160cc62c00b996046121d933c152d6120d502d994900098c4048764cf054b5d40b66470001e086e6f17432e516fac009060ab419cac4162e80a0f000b2bfe396f9a0c031ad066092a701098e06e) (l 0x98b4a9246818ec4e4980bf539a83f133b85e476f12cdc04972c0a8904933a42215faafc50daa815d47a5316952411ac285cb0031db4eef7a225048f3dc8011800fb3956d152485262d544afd4e92fc4442a815b466b549670a1b569c34aea10af5d7398e7b54dd3709e6ac2871436e92389188a8c509a0540829ad3049a61301 0x1a300c54882ae0d51700245a12d4833cb3e8cc1f81acf9d671659ad2f1d73c0e3a0c0a00667033588950225948b2290fca99a30c43f0f8c2478011b39426a54967498b4286c44a7bd5f8afd5502a893a42215b466b549670aa34d970dab4eea10ae0fec73dff296017e82499d22a499ac31ddb45804422537fca86d110aea3d2 0x34420182a5e8e44910124c06404488c531685641abbe160d6f144e7499f24a97b449097a30902400583c43217c4e16531f8058b8124013dee6e921a0ad68908354dc6f2213a47a50a23234004e143e468e915359ea1396a44b47848b5c5862b2e5ed2382a6b3c4920d7754928019018eea54b002ae0ac039da6a53c08e00d271 0x2750188f1832e100804c930400fbd7e0a61a46106337aea7479982af314567ab14d0a1a6e560800405000b7c0c987347dc23512bb7813da2d8ec2ac89212b42c3a303005ec3ad8b5b5cc8314bc864396f50721e59f47e05e20b0095f10e5ba4cf954c92a45b1247b40016ac8a01a61301904621cb4bd224002e35dc01580fda 0x4529500f5016cb0a60b0139525a60009f40cb000240986d81483d1736587d04a002f29c4c000ac902281c62504e47c1960a45ccfa5e5a7581a862e631416dc0b07eb0c5ec36117d7442109468e3ce6798281ca052a1267707a48080075a3187606452c55127413019210d666086df0040b0a753089e0498a4e2951c8038619b7 0x321f80506e09424a18680e09881c4465e1864b02f92c4d4c5171f0622209bb00307081a40b0c2f96a746a078630034141801828f392828fc472c153f3d061a1316f0038c30be5b81626a799231860a299bd6140f392828fe75cb004002112e23d1c78fbf5b81624c61423a4b04486c2cd1cf649628824d853dd4eaf320c1410 0x8e13848a4d34c3188a2174c00101d84f90c821911a9e00e5bd41c8819f47e0796407889b2d8dc1f80d8190010385269a618c45060a60062a76b0400d0521b89c8b998a9c85e49e0f5043520dc0fa3f03cb203f0319bdc2f68e5324801991e3ea0a0df051f149cd7718b419e23efd4b001009cc6418c492914a90ba318242d386 0x78396995588018c6617cb702c4d4dc84f010ddac6c290130dc0fa5347e0260961d68c65c73301a15a9dac6c024bab748652a24c02348e43c3932e4c1e300069591aa55327488326987611415a9fa1460005e2a6ec2010dd4e8c60c83cef3305250507c807600001ee0cce29970532fe52a80447305bdd401137a56930b6480cf) (l 0xcce9b84e616ce340b6d804a5853b370a000326fdd3456a6a051a38e69b958a45cc66f201c2837c24c28db89e01bf45b4c9044081262101e16e421099c00900caa619b96aaa4eb1466448006d028bcc02068c306c00c6d08a1a63b5d6444c1a22496137f9fa19bd0834c8ec228ac80301a0004492c1307d29a101e216490fa93f 0x9b084eb4ffc24f81e04480b298c01dac8ac00226ab2065c0219d2234babdb019231933ca8a4c204e49d7ab302e765ea801fa9d4c2001d99e4320c647628a400dc1924a12a5e28dda0276b08801925d649cd3f70cf266520003c13023a8b05514acadc3f4748d529c88d13009c9d8462aac80cb802b234b713900c24c6cb2d800 0x30013c1800862629a3d4521796fc0fa1e589850108a94149f20081c2541d80c9438a8a452aa500f022098169542a74bfa4b8496540b3473fe440904754c0ac21605b03256a048981d31600010a08eb3b0645c83b0ed20c953a851d984550825184f4abaaa5150479399dc469b6010db3c80fdd528c74128c6c04e5542a29586e 0xaae00170a3f7a85090985012847d418fc5065829242d0b5e1b78c20364df0d254e81e15024b4c03d0475078762f605311a525b081392759dc0dd062e1124d1cf5ccfa02084bb70a70b604a7680b02dfe794d41ab094682ba34ad125cc41b95649cd56400eced75400a3b09c2f720a0aea508a8940181601c066715f6426ec 0x589a994cb8147acf10970ba318242185a7416e9b89e010520c85ccfa048ace5e5a9ee140e3440050431f50a3e252400041251a38e0a1d25d580430648ca0203b86321488d0580c6cf2aab6596f04e5000d806761926619d89841c69d6f962d6cba1387b109583c360900ee000d40272498d4138238e262ec471a0351f00a3c52 0x410d10006702744082ba906215c964e29504201830915a99a4301092a2fd0fa07e1909030a0f01620cc031056b97b960fed334084d6a990629a8e4a2014ca54e491112814c80bdc09fa03d51cc0801313002d3df807edd39000128c00027f6462240d4c02f1a121f5210039070480a6012d31eb34c1c1558c6201e212c2f96e0 0xe1596cc1f80a473a44193f469858a62012bd412a4d5f856519280239a67ec070642a4d4e440c426381b8156b4b804190c01838e8a982640398c9d0119e0097e012ac4521f9a3042565ce8e40ceb8c87e0fa37c04ab027b109f1d659c76d0444cd7c81b833ae61ec5218021473a23a2301a3cc630008b06a9826837bc00a12981 0x71ac0fe4633c169a65e026b031f24405a2430d96140471c3bd834ac8d5269836114044f43a8225a935293b59e0e293d532749840a3000c00b20106432c31889140050280880030bfccc6d597438c430284df94ca4b00d1758084b0580b23c601419cc2c13ca548e1ffa6a504b36768525afc63e9095a337c77410834390027b6) (l 0x23414b631933caf55a0200dc74d847b18c99e4cb36ac63db018fba4c20650101505b09809c09cb6ad1a1d88ee062e127c8e7c059b05c9319065002f772189942b264012998e4c530786986601a34f603d00035491a2603151b814ae0eb6e930804b716ea635ed21e438aaa9564a993a4c204b6f92c5e0a53564a990e29d26103 0xc8c9421162c1921a1a1b815612bc0701c12c4e91d062626cb2518a6aaa850012d3148358c6331e3b085f2dc0b114396099200961080fa9e8258ad24e881062396c603c65f2588117907a99a592814a84989c9960b09cd300c452703d40594c051496960b2005d2544b0802034859aa113008ba6463198c6cc9c09cb6ad960043 0x6d81282409848c03d40594c0976f4b59131b2ca21002f48014befe4b809762994aa0116bc3995015b4911262e5b9596ebda0a6334c499d160a2c005cb8500101f5699668640a5f18caad2058ebb3cd1ae94417f94c1585d04a431b65a38fa1cc62dec08089bf4b2d92020ad0674485d6580a016478c6209388051218fa5468b4 0x6fa2cf120c74c2618b204bf03fb4cc5c526bceb2cc1541ca38eac094008a6b5b898cee13596c56b5a7ca44096716a1bb86cb84e40051b0486ea499c621be68334901e2498b96002d690faf60cb11a14cdab2e871d58158252dc4c6580b20c4ee16c9000920c581c402890080000f5f92051602ca60a6718c0a0882005a63207a 0x423114de06beb18990a44652278910fc3662128c822ee7f4014c37a9e54ec9002a5fe00fd0dab9c4d0b4b3bd6501bd05bb7d1385a46e33db460b0f5054a7ca7cd366f620f5305888822f0614dcbe3778621ea054b342a31a1c26015b30efacce06631be5a458665313521489aea34f7a3bd004f02a8e342968888947d2e8b25f 0xc26e8ef53bad111129f4501a097e07f62562a3c4d685200b608ca62a2cc526d82a1c2a0d751ec422231151cd6a82131ba195d629fc29ed35aa1829dcb70c5d803b10b4b93059b411118868d4863778a7304c71f49ea2b8802b83d491032056de8440a8849aa48b14bcb35a5efad06f46b6cb0f93c66b784ca0c033387903318c 0x5c4ba02c2b585580534f2845d87e86d53fa1bd03082c2009d91569742a580cd1507e826599947e09e408bf00dab9c2ec3f18c223946c0480571689a0511ea2b8842c2c2b5b8cee1ed008c51f1cf7e6071b15c4b202c064b414482b538176d220a5f17fd4781286575c40aa804472c1381bc59f483a4a96f5002b974005b09482 0x42b9d4002af2577d5d45a0bd48314df22b73d231b62a7dd5756a878a11ea40c90000c150f509e4d0a982a6d762360fc229340463d4151191b304bc5650f3717051fab10e4bb1318d04013402ad06148ace1169d35a05b22f7152ec0dc2c02f95ff70f68365a0ce39efc031f19f81094d0c0d2246400b6d194c78562a4ca96f51) (l 0xc7a82a2321968bd4d5a5585a1ab5280cb56727c144713d5e43b6fc314163a9ea2000b3c2e571092002dfc63d69cabeb0236917f60d6741bdc3065506019cc8bfc730f9da1b2c2320cf207c8331c8062148325016871134212546623ec005308bb9e507e81840d2ab508db154e154640036a5d80319b4160825572a41396122a6 0xbe72b0c01c2321141883438ea86255ea0c0a82b8231c5f20920628f8182f154cd1504db07eb9c00c0b03725d055a1451ade018c135dce27a501abd9697943da47ca079eca1697eeabd8313db437a36b81d435acc9d904d31ea80af1452e694051ff650f585ca206c4449aaa4104cf305801f0dbb1556061144974235956af60f 0xfa5cc7e0cc60db2cb62e5ee5a66e2fa758446877cca2c03323e403b804cb2490c80403988017810080008f23811d05e36b1543e0aa4f804b4ca25ab3c106eaa991ca4c032eb2c0f18aaf006356088956974705148d6523ec19aa214832f60c42e959c00de5a05b0035b474450271abe33489e4a10cc4830b40dc8033af600c09 0x4ce00ffa4204001df1566e8b006611f6292121699782d831d0580074dc4f8890202390d0027500ac0ed9a9e200600cc400f80aa48428010904997b00ac774ceab3800cc001683a61b3ea01c10021f40040e2396c021f194b99bc1e9c424a9a04830242f62001411e4a38243a26f8eeb5a5de404e743c508830180f5e596130ca 0xe004df80aa28d11c51101112de4412298c8f4a9c408834ceb3577ca440301020c039a3a49807195447a7fd41c420400041a23023c900900d8793ea120100a2221401ada3a41801dc3bee0e007f3f088e3c4100300660a648003d810388e186c1d703847a8381b3ea00770efb83801cc13ac0eb91c7e1020239070039827580e2 0x8118084a02908bddc24659348244819ca123670708f44008206cfa87f0aa0428bc6e47c80568027a20c10d000431446a42770cb81b0823c489a780063ecd2d614fc288516c14c040f5a0669b8c8400eb80c7b86972105cdac08a341ca2900028e095947d184814c9334d43089e6354d33498801060ccdcb0bb6b0290851872a0 0xf2a29500e60abb266930fc13c8c8b969c00c0fc33d140d211eca0b5a0e9d9c00924323de2de2520102d2800c4cb00f3c0202810c07e3bc2394409b32412cc540d62b80b120a19e09e540c6b1883d398400ed007ee12cf613c189b60ce42428619eaa33e907c83e127e83001d8ab72d067500682c003a6e27e043f12a72013349 0x494d98c424919062211cbceb0403aa8c806172ccf4500330c2ce5ec120830ce466a1880ffe041f831172c5426659102166b4bbc5a04150296cc12f408472150ef1b3881044e94282c622174dc4f010837b6596c90009bb848a04a3002425a65237e11c81aefe2c0a140729d3000730244408a34256d939a3b849891b66419a60))
(n (l 0xc3149a00fa1180c0ea1401511925392b6cd4c025a861d621a652800629609dd89a1900ec1d45cb3390a88c85526f5002dcb1988002cf2380102b419c00a44d9a9850c1250055f899d8b7b6aba0b05b63a6c44dcc613bc341d3908b028387308e14680203e84acc300c3940123d02499d8b7b1137318201b9096e23894902c2af 0x8bd2905c09809fa661fa868b51b5c511c020216095e508829de04651154ae00462061868a170265202a9572119672c3354c8573a804c9421d0245066a552224a104652b9d41000158f4ed71b028609bb85a47cd1f30010568338d1f5e3e67f588c54f72e5320d4c2bae011bb63a03a0241308a64d201aa5ea43c400a1f90332e 0x4f758c8916989321e4a446525607415e5a4100344008d02d3dc831922e5510300365963d648a32b8891d03294008a644205dfd2d1228045b006e4010e009e195418c844b56801634b70181d43b901db353dae36039841875d66e170111b750e71478209e612d004c00b703f5ef014ee7c05fb6b800034510919488e527560c30 0xc09008f2dc4f552009fe52169c9bc7d355261ca351c446581105ea2d137a54dcaa400908007b100d80902a5ee17011a358148434104fb7a68c8da1aa8b447a3488f0e611eaca3f493448e3f006c051a0088437e26444be8c8e135b5108dff3448d8300a8609b8242329be6a61b320c1358865427100d88160b802646b8471440 0x80424f9b85c4729f3464c5291a36e257bf013848a6133408068e380c8c8d9854588248315a6159e1596e002a2158e5b8772a1025aa8c1db9484af382091b829010020d1e2b0c223bc6c8cb14f18300b4769880a470c30d542e3b8098818917ec32917a95e4802164223680c65a053439e9eac6122b024023cb70ee5a7ab1848a 0x300c210516d1d8c72910c80613a0a1e510470926a282e038459a9b26b245921c0318a89baec02d424f505471281660902858a30d8616fb1325f0238d18093050756290d40183847a7e92689b9f2a57c5b5aba63ece00d80014842f811c038657019fc940550443c4b64658f0fc2f108005034e581c109408710030066210240d 0xd8862b005216a1e6f1955fd46b5009b223e816d564d799ee299864cbea8b5357a028f90e46920037d0004b828da4235cb504145d49219ff5241c290868a34bcb8b0a4313f8bea0a7bb00499558ad706c33fcda195b5b8b1a291ba2e2e2e7ed033106f00033ec60011ed967301338b90c22d1cf32764d6cb30395c10812044851 0x4b1a015e291a537400ab152a526c45c1a52264d7a1e121aac0375d688bbc32d9a5e95946006f4a00a756484842a2759e9aad0dd7603a07649991c7aaa345568a254b0a4313f08d042a23fd7d41210800d8028c026c027c2a2acd5648d04dd7603505472520a890d4029c149c006c291a0a6c40080a3009f1a0ab3549290900a7) (l 0xa2c6ac49d8008cdb31d1a9c443a0260185c211e5711a669df10757c2120adb03df2559ec843459e6403800084006936c0d70903fe877454a949b1003df005db2c0881003309000cd25088608312320a3ed18e6918061f6fc3655052f4e6aca268bd440b332407213174523d243c2c59052b0ee8445016ee81a9201665b9211ae 0xdb07a9c640304c022bac2b9d8f029b828d81b42b8d13a6b951c1e969415be120d0132479050433b92fb81943c1f90608a084a1fafec2b8e2f84e71709f1a96b56d13434ab0f544c5c291195c30020066122ea10ccd8b3b14b665ec33d884a1fa95c03b6330f8431a1024027ed52f0a2605aec652e614cc446c9bd94464ca6030 0x8cf485257d80b01405d0118040e03478a6481eafb400c300bf2baa2845ea14d00c70f48f84282150f52f60c458b1f86f0381402d0000f207c95270bb65d063c4d32c660e5b0739647242150040260180c32baa284342c782bcc2bbca7be658a6a2743d2017e1411f0962cea1e45ab1f86f1a22a5920688cc178032332d00002e 0x3173a46e23ca69102a006f9acd33577d02d973994a84fe08c8cafa27dc2a840050500b78501cdc4714a6692c583e328405912c378230ae174822502621d0130a85107642029408603f132d741ec1f81fee2c1dc96e7de9474034c222b64342628450a025580cf0a81887f152816f168180cb011e6e3305897faaad5000aba0c8 0x3a90501d54358d0e61667f8e621236b5995b28a9435a8c0e0519402d1a4254dc26fbc3d2507889e0c4d4c431c91910324029a039d12032d0b734e414edab2940862788550800a2a140db2116786f110e57a20e32aa73415ec515cc80d3be3fe90810813de2380dc2c0e080198480061458e605153f3e1059ed19845300f608ce 0xaea8a10d08902a58fcd5d0cc02d5e220020028a8083447d107a42bdc5ea3294689cb0a7e6ad7ec32d42c87a4016cf22bc8bd429a3dd01580bb09ee4974cb45228a2d420747c10886e7de202fc51019b18269402cf308a601ec711091f8c0c06b8301248fc1d497a328368df7946b22368618ac0081c29e1b5accad945489a0ac 0x4463d209ee00ce579386d10804689480719e20ead32c8c6a6a18020091720b85be0bd450b23497aea02511ae997c083038200f64d70900547288239d1b72e4e2d5d1443e13c4a2d5348e2ef0180517a0ea8fc1d483c44f1941b422b189a98e48c81638001d07e1381ec0a861a1088741a4a27831072464288a09ea00c35ec3c8 0x9240e809864030b1df2598e58547e911e9b001c2cf5850123496c414e64101651081202109a25104714d430080200f98e9021dc33e0bd465225883a94879030dca0075c9e4138da3a651054b006b3d418cf802b5ab13dc4243920b85938b1945117378945c2584691be68db853f3568cb4593c8243a27ec189948e820014570a) (l 0x402b851e60bf55a423718975aa0010c8ae8996957d80b01405d010002070fbd28e8069aec0906286f16e5ec28017ec181d44ab019e3350a81887f012451fc7c2806d89a7c0828435811bc6b27831054018118100ae38befe02a982a79665e40302302015c049b5c58021d02cd03c580cb0d0e5d063a4f1301067f8449604681 0x5f0a830150d6020281fc5eb087deacf348ea0011bc6b04c2314f531882bfcb2a24d5482636b2a01be578b56a72e782bec66ef59421d487eb4abd4c7a510a018e3a0800805ec120d73a263480ddd958308302aa806a98460439f087e0cc2280108ce5b0c0c9bc78ca6030a2c934a0f98aeb819f8abd0605204f0a241815006046 0x36430cbe1715404108e4ab09005571780000b0735f3058385819e25962f8104d551a0ab44812c9d01c8954847891a2b2e2159febb812597808c030d9230b3473f83241bb1c60045304fb42a7e91d463830842524656e92811cb980263804a0f404d7fa33e96413c6482b08147525983aa481ec0dc14062b1d87b09a56ca2203c 0x64f31ac00128538a7b80721bc58c46cc2b73403110fd74fd223d15e882167ac28091a4b621a50d4676f32108a4cf64d70af4c3080104680cf191569a9a863549e215f308242468057a2087d6c31a033c2007901df32d2559d040048091f000e3210425a500b3dd3713c130a8343e26066c534cc5e246119a632ade5c2392a87f 0xe097cc3201937e1cefb456ca1ac3e1fc0a86558b228657427951842ea50626a65ea3e950c33951eb68067956325814ae119a88e415f9040000b21207c873549e155761f01fc10be414b406782c2d7b2d324fdfe29c9e9e035a4b56510e84f8ae0c312accd519acc3710a22a17d02785ca6806d14007c93e1159447c89b20a10d 0x6c86182c3c157c038cb710d44e6c03fa984012d714a413dec4178133f1ae03339fe668490d52935c5961bac44055b0042838049ab1486a5cfc595e83944104435a90830c2a521c8806c4431135f11c5dfc1895920e8dc61459268e3c20a79cc005d9561088aa00af1fc2008438017832b2404102ab80a2ac2390a3e000162a6 0x63ec0a119581cd7959834b618b0ad752dc58d7f5a1c8aac92c4841b2461666739a289006649899fbb210024221912b6c8252b45aaa34144aa421a2b2e2189f84696a81614fb0ff5dc10e45186c919652b14158c039c7d6d8108100431005f62a0038caa0a5e9cd594bd015ef321084588410e44010c414ecb734e5ab29405508 0x703aeb049a024846053222029d48fc1b84f84565121613c08f125104056750e2a1a55aad608620b4d3017530d400f40f903c2c0502835d1e2e3304bec15c0e3590ba05ae54004b201203800c5856bc9866ba96e2c690e45562420d8410703f28aa2c28fe1000d8c31f60440a10168cac08d8663138e07e51545851fc2001b18) (l 0x44396c40036028c026c027ceb0544682016ed49740012e0e14848b9d6e2c6ab25492acd375948b0003bcd7a241a5067f42042352402dcb73a02c68059b742e0d2bd410b132dcd792c6ab24d7a2e3c903ac200352d27960f24c304ff56d03db32b1cca2c03d09b44804925e81801c4159d761b05e035a47427c14401d63352558 0x6042e7310a1d4bd8124806b8fc53cc0c222209e6a7d018273010c061468e38e63d03446d0dc1159448594517a0650c0143f102c20b01800112c5e2a6e598a7419a611a158c42a0064df826b1699a4759e87631938801b8ad10861840353aa2d4d5e829002adba029397044c90d4029d5a0544dd70e3c5deeb1ad454a14b3494a 0xf78642b9580a163e5b82c6c2c5c108c00b8e0d80472c21570ab74d72a88311b1411a501a1d8646679b6801828bd228fd4416b6393fcc020f022094010198c4055af46a8b534521d66e86b51a49321e8d2800a070fb10822cc8dae47f01202bcd7ad29162d9055001f30b718030300c4e81cc043147c06b8fc53c27981f3010c0 0x2598b21560d08f61159b4ae90debd81a6626ba0a0186020130e0012144b30b946d1401b84f84565109429c59851066592b5c815ad792b0c41f05766d63820140f20c10d64f2a01348620e00790adbc9d0f1b1ed364a2d49574512856e95a057f8421c15ba16463f0380d8540269056e0f20c15009e570a8601df80a4a000fca8 0x622101cc01669085237400832e00adecb105223210025d8b2164ea79177e2e8841e49b870a5610fa00006e5fd2459e268342b208322b65b8c00df394c0614592628b86623f88da0062ccc254a8fe8381666c00795408b9e014b322691b5c58e4cf34a028f8c8ab60220940780203219936e09a662f12334c2348f4673c10a915 0xe0264943bc5a00ebc0059e309560d08a01b800b242054549666781e89029e2a7e0904b7d0000214473d4a019b0ff6d922c1b5c4410c0a0061a23686e0561402491b4480518e6221747400583425a1152207e16024564548da2cc4814f07a06582c08bc59e7162431a1c0cdd066d67300310c0a07fb6e7c2b999e3f43c94f04b5 0x2bc5c073215b63c6e901608f2589a82911802f0ea478ada2cd7a588ef1b232c69aa9e3f68f347a2a0820aaed58843d0303a9afac7173c64535c8400119a0006ab54dfad537c691a6021b97c41527fd661d87a5209809629601937e098ccb29a50618026d338a81d6171dc106a1a4f4412118b2f6e40af60aee1656a0820a3a13 0x8f7288414228d0046192d02e027e25653a34d083b6cc830882604a00804d2314c323a2826b3f10cc030ed1a4166e166601de1c013efce4fca5794e11e3dc0095189ead07e625022008df839866fda3cd1e8abc420aa087501a5422a3aed58884001003cf1ae2bcb190515008828f64658b11de29e2a7ff30e603b32e00afe399) (l 0xb44a85446822c958006be69172348ad609657a4c827bc842900d6b028511738b9b28d1206ab30d12ec8027cc0730e5366298bc50c2c2159cc56d00014b34c5e500c42b91d54236100fe4b316862a9e725b9af22395fc8509fa0a3eccc79d8e0167e2a8fcaadd43be592f3d076879d8b3b0e00b06a403da187f22ff303be2ef61 0xb702c58e217ece84f8430d71c4f6cd0f68914673946120fe0c0a2103bd12d2ae534cc5e3664b29353001fe6e20113fc121118b24015cb00b1ae6e401e60b0ea4caf4d81fa467efb542d2c156cd10ae4e18881c10486cd4c267418bea01866d20104800bf114b06c06dc6eb5c15a3514592f3d5202a9a6ad91960f25498b4704f 0x56285a985a780719485c01080a682fdadc27376001acb65070a4447a3437630a309089719f4657a178d9a640b8a6003fcdc402d9ac2d4f85abdc855206471b19762bd53e0a214893ff6b8860b4154e61b2153f28c24286302886686003a0d70b4072b024b734e4a42265ca456334f413fcb7290008f69a8166e40116400021c 0xccc8030221d074373e3cae98d22be0582621c01b026420c6ed8f888d0800480ccc90181c049c3a2a6e29da64e01318da21eea0e260e101a2f31383daa83e870030c80aa17084078209091ad41a446cd25080325301367200c09c4cc7a5accc8f70cf748d6b3a069255c660000af5343839882a019080117d543cad892900739b 0x6515688b4bb39c7b85a5cd1d93c188014cce4006f56681b865101941f24381180ca0ff02ece70160460a8d814061d00e6647080622362a929f42ecd8c46dc4885af85ad85ab9e02c5a660d270eb302b3dd15e9b0595e7494df301377d0936cc4e4663daa6420c12c12f1cc4251e5505f4c20ef801c00801fc012ef8091010181 0x9a6c10f682b3b5a53e0264164c98263d058f7544d900db10cb33cc01fa29fc0965dc74c0a0e6333512708a846e1621a23685108ae160b631f8a59773ca5487f91f683c38be3c2e067e2af4181481440310602008c2b83f2828acd0300cc8fe8b1384f062046218e622a824021430418a9823042d48058c0e044d423f03ea87c6 0xc7146e3581fcaba41694034c8cc5e27c2895c3b004830c42c5acab559809b0081c3134cc4e04687110459890a21816a030030c8780095c8121d0130880c508cd21507201a55f1c31ebbd80ca1c56830f02a0ae46aa2790281181d013477c62635eb5985a1c4b867f92bb34b75d6096c4752004b15c08482052807019d0f00d 0x9a87c2ad38814b058f5b16d69e81601306908c4cc545673e16accb4f82b9424aa909b2098e24d2cabc04f841979a018e535c5b3806fbcd4a5aa1899a3f8077d468327a018af34f935b430f8702801e2b85069c202869990e7201215c851f84b1f15dc8cc80255809b25949a1c7cc2bf10c0e7458247312544e3c5ab828818a31) (l 0xe14422b5a04a2a426cbe8150a1ac9e294cc051140060e69d6699b3280c50c0f151a807095d64f02007c269f0a0490b7326c82843581ce2dbd8d6046d0e57408dc5f04831096486343c2c288a02ee0f8a801c892e166af791485058ea050cd294f4458b0b2e50872133aa80d270e72eb3400d125320803093fc0bb39c088a6243 0x30e06f00c0400e80988c0b1060301168bc455a40c0a07cacd0e23aebd69202c0261000c5506651f88112ece70621c30b009ed0190100020708112ece707e1c36656d01917d2a6084326f0200c40e809a3be5199ef818a4f37208d0e56610b81ce190e0ef1c20b5827b18783ed50630a48cd3321c030a2fb92cc2e51b83683b13 0x4807f02ece70160460a8ab95202b81320b0166c3da1ad54220c069094a4b2064800517390e1ed0310830265112a4048a2a904a4f50a8ab90fca230ae6c625293587404d1df50c82c464244f504422f9c1267d16346eb31ce72e93570362fa5b66a62041068707241a9640201aec135088982c42ca207c82c0407080609e064a 0x389ea10d2cab85dc06f741b26a6012c02021c022cb702c582fd80f71545ab9f0d9ac2d2ce945429a00a1848ce8d9a9800905844e1104824a4c62fe8b1cc4c5200ae04e21c2583728066903d49242a8b7720c0995200b0e88bd851229432a8191fd60944104615c2b9027b1896b9d03c50630a48c6d5a4d5c366a608453090403 0x88475ff02ece706201311857215028f9fc2a80904642a080511857212045e99d6647272d4c4e3006f95e2ca96acea6801193e05ab9f024a32d5484d91fc087d9328941d4722043147c0658725779f9695729d70bb8026c12f6304830a48e93321e7057d1b3530656f804947f24329d693e47f8b573d3c0064433a8662d3d1040 0x51b44236c6855aa1e7d8dcccc428a688f21002a58b7b5541b917aa415728891228aa02ca72d3d499363488ad896d0891554d0d6f8fd805724002371b057cba8566418c4e81270404511e11cc13477d600d8ee99d141750e040e0b29806093c822a030a2c930b2eaa937a325154e080b2809d10e809834aad4236d76386d11001 0x9012293d5040aa36ab22ed2264920db2dcfa80d0d8d6c49115b42245553435be3f6015c9000d7c86e4e0e8c830ab5a5db03858c4f011124811c6f0557849c0275f24456c69326c49b55551b44236ead4341c2ef04bea87862002f8555b9998b07428a688f21000c6a9741a3aec197ea0643da0b362589ea4c95f24456c6b6255 0xb6d92f88e3a0f464ae208c030f899055433bb08032201581dbab1136983e8c3afe4026b5aa58d5c4d205ddc3c82242f11347f26a16e05c185bfa535e22bb15926f5d1603fc026e133854e79d6499c5eac0e904c9cdb3811252315b3ad99052b6544a201f65a17f4a305b22451c01b0490100f21b642aa5f5048a2255506e45ea) (l 0x80c1380a85e8142ec3140c8103054adc0488e1405a0e91d40605929870f3a35315424e29045157eb654b2a24d2bc0e0ed63616afc01d44080c0545c5a36cc175248293809b17b609842e6a6ca023be69ec5dd8b8b095b0550a8a21810718463ae4ac0354886051030892a6418258b875c5aa71c303de9430fc24808c944a90bb 0x85475d79e2490113e94fc97c49522893aa60d33571085ae82802aa98495349100c2609a0f506358806040c190a91f48135627cd3d4b70161ef551ad9929a3bd003e0d5c70af1d6888894fa20b3ea48b03074920682149c6f879d1a98171ebb13f200c159889a183a3312c01a1602150363ba366293816a1219c0c0a427a2d040 0x2d192c00ab1114068682149c6fc0da848520b02948954052fa991c1534009d342e2ccc53f25815302ac44501a4290580881de347a3593c0302a2a62359a8e1f2147cf2245842ee9ee74e208c1b5049e62c2650685601866c9141338a387902a5550083a19451291061a3bcc2d19820d2a88d082aa17265805fa1a062aa086223 0x20b4e07f760ac75222b694b4a141775fd8710b4b8b9b14c800d805b5089ca3310a2906024f220006576848b01851628be46b40ce07c32d0aa99c005b1f89ca711f61060a2aa3400a96090187d2a19a323315241357e0a4844a278662b4b9a0187a149c405808d467e37a49433d0d89887e2c05b42172e3f021b8b54e38356f3f 0xd280d0e00348d0043c042d0713238599489c44d683168266a9a0054b24d66410c8a3e497fd6e98a5c0802d42426d0589e81808b45e21452c000dea2903a7100a1b863ca1af1aef64358c481d7e08b9490cc444a0b04dab4b1ebcba4343fd80236180624181508197891ad73351c72014aa8152020eda97d832d0042c0d0aa8da 0xc6056076cd4fb39091ba2d4aa30b76581582022e0b668e119a068dc2580cda3106bb85b71129b7416034d936ad2e3846682d982d781a36e9600580b560d372ca008b9f1e431005ecd471550274856c87d0007cba6b45500c1a3d6804ca0cce006b1ae7b98e619958b0934454b79048122c2249bb080899244bea8c90548b60d0 0x88922d69738c030cc7e338338152359320008d0dccde53882241328300c334591c06e0048d61a2185b24c7dc21905840c0307f6da2359011f58282b52633344538822933815568000b63f139514a46b5086b2023e6d158282b5263337100feea67c6dc2145011b46696017ea9235aedba0b04dad00016c2df85d1834da35da58 0x6198c86901f0982f8974235a2682c0048a43f24c46a83653812ca2290fc93199b880d942e1a9c4d9d6606054272882456aabeeec07ac865a32a61bcfb1171aa320159235ae66703e3688d6415a931a308a4bc3331f8e22a60188b94923456a04d5b5a19016266b260b9c55a359adea7a6cc543cc90ea3085c26506e96050f25) (l 0x40c847460e48b941cd46403500320f220666703e005b4415a359498d18452ccc7e3885e1b9c5ca9806139519a6dd011b069b96b5e0dd009396a45fa135058ace2c0a48171c4aaa950076b5da0d6f0b04da048e5af04884c12812a968207598e4577c2e1a9c48833c424099418079103390ea31355240b1468a2ade65a8f4c980 0x5396432b1511aae31cb48b780c9844ed98a826d0e45a039efc5e12cac3046a2190e4760c806a22607bcc63419302d1ae94f5b9b43e161c46768055861ca05af3b06a52f06a8c9ccc6cc54370a38320999a32c04d5fd4c0ab22d52402917122d69794cc401840fe398b09871d0685601978b22066012c564c0fcccdc44706e152 0x5ed345358ec04a38cf94c82d8952b882521a06121d89a0be3cc44d0584482b25a7c224cd7632717d5841f28346b9a801c261110f680f3619944d22eac2e05d3b6c4b0151418a471716442b113cc8ab1e801817b0b10d68334902526a105cb00463209650406010cbc41999c048052a4048c45a3612d4a66390a981c02a40d0d6 0xa44d43b8bb1d76898ea2a9ba6c1ccc8261c637206f601da6198277f23c0ca1a43728f8031716eb098449226a438e8300c330ad49338811a48bfd5fc8ed4781944a5c689342858ec0eb0c3f0ac2d471d0601a240ce6a106a98b86e52686507802d49108ac42c5c05cf012b47000f677171a2db52c094941585899b46222ad1340 0x884a8adb15888d66de82c5b3160524d99522221588b3d48e0574004c045c1d6d9b5be2902f69202c5c4b954c8001e4719f24a916c448920be25c8f0226f308ad134c1885abff9d6396112c0c22cd7e106b4c986430756158c83e235cd41890483351ce207ba24e3a0d0ac030ccd612cb6e404bc6207a3148561e0c391b21a8b5 0xc043d9c68a5249bab8b310176cdc202760c762ebc175c04dc2e24e05d3013357a9b74b622fd26ebe3ee904266d58496052406f6d6b858a2ad34535ca63b2c6418785826d6758e5844beaf220d6823717d130f935102c62418e004ac2150becee2e345b6a580cda31005ee5249ba66b0b10588ab44d268a6b94c223b03ac328e0 0x40ce2673220b8650dca3c09a08ad2267884c2216a10b00460ba6db16728d66e09b759c25b1013f6cc6a111091c2a2b6c4f322aec8416245fec84162259004f3cc0bae176686d013f17eb3944a6e217026e821560a922c02594368885b325c55227492d1e176c44ec574045d9ea470004c18ec09d9adfc0d24784170173c04ad1 0x50a3ffc5dd85db8d5d813b05df5c5862b6d51c1a46789534920e218835dd5844c064580a387e02251880bbe8496963168d752adb51e5901ed6f801b124739d65984482c248bfd58094c3e69b848d752a860d217c489a04a268e447560aa530f1607ec8c563a260ba2d308b067c0cf44d4643cb5d152a19018784c1c8055ff8eb))
(n (l 0x60020007448490030a0d311405b709a858728fc044a0b15a585ab4559e5930a8519abb8a0b109a85e182f78d605eb7a751a092e177ece1013f6cc0b16e282f3aa14dba0bc65f95469d65b823e0147fd59c408c31715901432f000fd9b416ed782821524ac12c0289ac04112cb3d48e0007aa447c15351c221f1ef6e92004e3e1 0xc6b1088a6e17a0f8600083e8265f867b0d143103051d8a1804ba1c62b1a36cc66096491122a58b5e8725731885ae810cb001028013a96404c0308b08bc638a31543cab5505a4c0a002f989e0058003eb5d1e2ed217aa28698dd08c0340083e18002020d03e8642da88c26019d16c096e1205f36c4a58f45004c2a81b814bda31 0xf8163ca1af1ac6875183120c0a89c08100a58b31d555e8621a895943427063c8f64358f8188dc24a76c1883f24a338050034d762821d40602a06220ce39168270143d802cbe060032185400f12095a7da30fb6290cd5032481aed4f49963124a006081d31bd4184f4830181482d0040e569c0432481940c030e0bd11401472c 0x7f5696e48d6440f8dceeb00a300b94127259408f508343de47cc2328b24c3754490073810202659bc8df0073a24062f2c0bae64eebe88102df042ae09516070bc490790d079664f2ef969d8282d385e3ae2d115b4aeebe8914a1e9554df0801a23c82cc34518c92f2004b25203bea10031f82966b24250dcc0b28c3007006d72 0x5850f20b0a23c551ec854dc18e0842a1b951701d083f8400aa12c0595f05b91adb8910bd37ecfebdf1240800a0baae046a4c7f5690bcf36027938588ca123270f08308f87d5617dc3e6c205be248024847ec380dd2201b12d31410c6263880198a963e6c2fb8205be248024847ec380dd23c840362264850411791be07a42006 0xbd015a2eb826e67b21a1c81c6f3591e7fa25c961be617ac25945927b10080611abc059192a0a7041b9422f04011b6461c04ef017026044abd2520307cd840a481080593e064d10ab1b4f838202ca52097fdd6010a82f6c2f5c42a5795e38202cb1b44185c0982961139afb5785320ab75e0830a80b200c901b9163a64800f95a 0x302f308c902101cc847043a584b00d440be359282fdbbe03810011ca40b90868400ee8902105102a6c5552405ef8f645778f0a0e10802ae4216e699e01531e488df032cb6a56921a346db223827f85a314ca0f1dbd3426e4806054029e3cd1e8abc420aa08750185e4057705002023b450d18f8868471aacc30b813052c2275 0x2fabaae1a11cec806142a862963f0ce338155424cb414dc802c242a07ac08d85eb6e024431de584c38cc352169803b12039807b1a0590b17d7df37308c03101df0125b90056d1ba6bd1e8d29300360001e10040e5f030d0c4e262e00c400e0388650ee84359900005c852e5203be2fac0962f9dbaa0a50b2b744106ca408fbee) (l 0xb59058c4ee162fbc5210e42100017214b1611e494861a5a55f020b020eda94841c35cb4a51c08a0caa9b9815842a48067c3ff505ff7f821141c29179e8468c234c83178841d714cde06ca51642006045e4d6310b827bc25927e904e63719c3f500c725e1e26ac8404458a494d41d2400830ca5bb22a9692d359f875900005114 0x9442020df04dce3a0d000a00ff1550a436aaf3d084f2060192a0000ff8290496b4a64c12f5bd6ec847dc459628664d00e9200aa8551b55692f36217d0cac627018400124f28c5a3e090d08e12c083614a11f7b3a51118270b02160c06021e88da4155070e648f2f3e69021322258d80a9443410ae64921bbadcd264420d80486 0xd543280c4200434fd33205c9d4020070990ce70b944c8000f091cf16121098c52c044a4077c601205108920894434172041990664907902962c23c92928e06506054b739208400ac43e190881d70bfe68d1b70936ff5035f70838522f32776299bcb0c37508c48da64a2c8400c08bd5ac93f8880a01904020985ccc8181d2405 0xc5089c385fc882a0eb891b68c8e12c50be6010482601924932513100a5016b674ea2305b2270b02160c06021e8cd62b9a5c60e5e77d0e648f112e042640ad42941b6c0ad97f5722374d7a3d1a52600000d83c2b2d128aca414a1655695df22318a100400e0403c68e381c30d2d2993be031385c9887a78001c6ed6f08d2414ad 0x60540081c791483738bd0d0108bf34e5954ef0bd00afb6840802d520b123601089ca2d191c25837012117cc395548268ef9c5806116002884a5160107c414869b42040d5629631fc8098151e41003c80821a0f81f8b7230d2d28e3564c06054281482d02508450af011db1030ca05098db2ea1c186413702be20e1a0d1e0802 0x2d02f154c031160735d109a06053b44ea80200a806a917f68315625ab6d51aaaaa054868058bd9f60515411556d48062e4099b99e4790a97316a12a92108bc0901f0f800afb6842fdd0d01001c198f20801e44cba0b040294180c1003c80cef287c04caad70d1c4f5a503af11854b73791470400cfffe0a45e64eee6312366f0 0x5bc87e3030c084a3591f85189c081742555e85ff805f2783700c41884e70204c0b28cb308c386a71988aa4b11401472cc6b10b0a3e0761ec508259b84ab92b10b2c0040a00a28ea3faa0c1ea80c290988b40d67deb24b0576aca830811c6f0c162e831836ac022c1b5a2484d12050435c8464910300c22c13ab10e47f54183d5 0x506e47f0626b58d0e3107e4946700a106f521310722d008a8432061743e03f9db16ac141d4409250541ec1f15d09e0c40adc52070938a411455fad952ca95e12696afc018a86c1d40612505419e8fc4c427815baa40a19ee061382c580045421908c8170b0d192459be1304886b4fde6b3d0e440a206113884e2c0308b015447) (l 0x2fd30588584d32c01452d09d5116b9005530c032cc28d40381ad0bc82a00c4e0408590c8411a3be052d9d61f6e2c1b59670981440c35da66bc0046213c15006102014b07db58c268186bb08d92047de43f181860408c964f0754c90c1e1880623091a895943416555fa24d780a187501827085413c76b54870bcdd84c9d41500 0x3fb0793846c742162ca65e88d1209481c184102181c80c4607404d1df4cc8fd84f31569440abb3636a975da12d164b88ab0e5301851649854f0249663bc0276592944d8c0c1b0b7920c1358401181d0139d515688b48eba675990ab160dac3401438b40c51f01362710e70402032890a018542cf4450229d92cc3d5774135524 0xa18860992400c0814078d346f4a1836407d2658ac74b2191800ae944076c12e4ac5368e1310f22010280f1830acc342661004057ccb95118002870acc1445836b0d00515c5669981588c060076f841aa9a208088f0a5e4351c8e10868c7848e7eb59e6184d771f30e8030a2c5172d140c1b2a0200308b3786b380eab185404c2 0x14cb228396d1ae60962b575f0a1141cb79d4608d02b01a004190911a3169045abbf0723405a031180b1b4b49b030fac6061b6f6830b9b60b8a6d0a04882b1d00968aa489b461931a045807ebd1340ec86025207d2659148609a01f4996910561e008d942bbed20dc2e70f2143d12205807020d1e04ab84e5d23318e4ae13081 0x317a50016b2c488836c3682e0563a0f0fcac4b45529c9715e3402ce40500c88810c3d9896c9132c561843c05918ad94062b0a1e189c6cec022987c140d186401011735003f4886119257485636c08ae01920288837888609014cf607c0376d231a0008aa4191d07886c8b23a3231bf06746833c03e8482b5b26a6144c028006e 0x5e91a26ac52105a7068b0e8819b0b100e220cfe1e406281906a0a024946011000ef864e47200d302070f112e04470c110c107c515906bfe100f9623b546094018cd47a110c107c106801da4cf1a1ba0d0e301c3f0d141412308a07190037488892130295a30d001248018e40b556759a661a250063351ea300ac7400fa190140 0x76cb44899b84e190503460a200dca206492d84401716620c6e6382da01b6eb51c870f340607f0a56a41aa0d4300010b0191a324801a90938c711456624d82e1135e84d1381b45891daa50658a03268016221821101f07b1466046209b0be228b883041105a24e0163228936134b19bda6d80fac4d18e1249be76dfc60585c318 0x1830e03478040151cb378d18263900c422940c92144521391c80340e014003619059b08e87dc1500a230057046306d160608a3460502a206490de0066e29c884d386fe14adaa0a400df40d1271144a413631cb3113417089f505e8c513800db31c69d598b0c0b804d6680c04127f0a56a41facdb56a835081f7f0d5213429068) (l 0x532ab548f99bc100f18e6b7866c8705e00308a5c1016f2ac980113a06c2300570463061c012416396061040462918806354700b846c93161a1205dada8f56d506a3140517dc218e60123f15ad1233837829188041420ded1709804a2181468c1320806819240602a00ac86050d103f0144ce3ee3905206c22893905403430023 0xb95602c02def185e07c0b5b0cbe2835081f739c634b46a1a543d615642256b027615223065d6b4242d318df384c0f7008ec99c0a6f10400c03785604d5471caad7e2d45480305a40203201846196e73ac0b8a50063b4c0de05a3f74b8231120280e038b8c714e0b2f0d73c60f8121698c681a84f101c4a303a1c4f02e6bd00a0 0xdc0d148129181b32e2b58082ccf4178dd0b804ade6c7690e28e1709ce04ea600e80d8d1800ec817a1f013a2f1e1b981c10177017f2768bc71402f61f1e328c0e804e66e700e04e9ce66c4610f4a221b9f17543835199995cc0ff03d2c5ced2a211706418cc48c1344dc470096f08713007a504e679b0440f4bfe00e0c5f4600b 0xba6505feeb620523050b375d688bbec06dc6eb5c15a0e66fa8795a60a95416dea8cfa66b5a0ce3a1b7f758616d6a0d8fb2b4512a049fe902566a0d9970f40c02f02678cfb0c7e0704802744707368c0045a8e2c5300c22c2a1bcb35004f4470b7c4060cdea0e118586c7d80004c7b8bb28303c276c1c063f6aa8d05210d2cff5 0xe811131d158c1f438ccef811c09d22499a7860705334cbc0c000ea3809188970405aa0280e0383d0df2e98d73c634cb7f40b0446241836182edf9018b2acdfd00cb44372e0701c46860c66026304c3162d2ccc4bde24df16fc80e0800316110330a94a9f90ce98fb003b002a2ff1a8a00a6c12b6061c993747f8290732f40f2 0xa3fd44828804968e01380807480a00f7303b25942917a2c61fea0707940e282c73458a9ff4c7d831922e191514b86a5b7e8075891e247080c19345650323803d80c80ac0e68880e8ac22b8231120280e03880937cba635cf183a1c4f18048048065f60a8adbb90c338b18c428d898e030a2003a655ac2a006116020130090643 0xe1914cde3c4180f1ac65e052f407106ad0880ad59cb338a574414d498e1015a050192cd5ad013113e1d0713ea3dad19c848af21f02419c7080512806118c01c08d0432bc1e8087ce81686dfc2ace47863f14238639a882c00c1a2120d0cbad15448f8c41c1c02ed4c011441d2843fd544030cb51204553c83800e0c011403883 0x61d66f0421d0135eb0a8018c0198f1e968ae2e28c242248c164c0788602341c03011a0e00fc3d0063c142ee8768193d132d990c00d829a6411d594210480aacde75cbcc32c7411c51079fc04b08f0a800068eee09c01851606a836a2ea947780048a40e84d1334f0cf41808d0700867864704ff13b7e190c2391a0f433800b6e) (l 0x2cdb20187404c12315d07b0131f899601234908874246d2a680cd3c3e0f784382f14ba0ca669101930c2b0ecabd405fdc500bdbc651804a88131dce3c4009a8548bf16a00581834709bf45c352c075891e2268873651ae007b184e8e137e8c062441d3c4510a93864701580c8335b344515bec73007f99581cb4e0318c536496 0x76c06198e0070300100f00ac650a326ac860d48d03915df2b04181ee04efc300d26470617a7258d1941b40c84563c02d4390880059345184427d4195d1aa9f13f8da8d506a103f6c1ca180080e2f9a06506135c2d69464e4831780b59b64b88d51106f1795972e221821ec0f83502d439183711fc324856203009e813de8aca3 0x80987428806bd6011c067d5d26d86d05a2e48355442a2025f42cc8e5166c6a0c96cc01d6a1b885d0ec153560a3a32bb15698968106016011ca3ae09019b6b6a394561d83144ad1bce05378943d4b08f6040b8180f9033018406460e00a40ada304c86526470038c88aa1180c2bc10c149404ab0a0fe1aa4269a87a7c56065ce9 0x411b72e611925748560040dd9100cb6c69a1b158106281f00cd94751ca7605c1ca110049d000b06d498fcd388eb9a1c76820437ab52835081f01929480d18b9f186e0606decdada07e574da08b8ae80a019324158610f03285ad315a0eb2015483e0d42201907205a95df2485600f72e84325318c28d8a43345701be4b30eb0a 0x839b3eb8e9340510d1090284a115e05403002bd1029bec338e6028305bf806d35400bc80440325b07286002001bb00b78888634d0c56010628066ca3a8e53b02e0e50880254a2d0207ce87e681b56c002cb8586a4c3d58d40081bb6f1110d0d6b42b0083140f840bb88f5d230806ed922d68064c56d01014c503e0d4220a5382 0xf4451594701ca4b350d021d02a006f0982629140e500c180080ac3480a685fdc528902840600300ac331813a23c401a7167e561d0023628642a1c6340ec8902882492e230003b111c33fe0040b580d3b440e4248196cdb056010c48dfa8e10c430c3f385a56832fabe18ca60061d9586906f50bfb4ad38ae83a28be11b1f8808 0x1db609d204803211345247e22f87958bfb8d06149143888bccccc5509c22da84e20356f0fc45f00076a20e07fc3a16b0c004060d5d7189e1896188e361054b57c688a136a4c4f1000ece07fc3a06002030609f0c22c985682076d8067c2b0114d90d949a01f5c1a14f4386041a260040a00401f899663f80648f813ba100c00a 0x14d894d1ab6b2e98f06330b020b21e239581814b0a3721e658fe8da3129a358f1646658c5736ce1524a8003bd260687f5921d2eac1b4f6b02001845b258ac740dcfb8286ac87d8401a5026912e31409102d40022e819063691a18101f863f804ac05ebb204e99a7865e1e22d450c2a00630091744870788f186632b018a6034e) (l 0x12ac430814991c31dcba0c6040a03c6dd00c0540e07fa9ace33aa88840ff289470996601aa4130e9c329a116e99217438de6564092006e57bda34f5c0273981af5259843c03fa0cce49570a98240f6d13f4e6a0e4860d9fcab18ae862d97ac93e1524a8723faa6b70516e92e46d1cade60d6ad31580401334c537053cc1fd1b4 0x71b84c8c68621da403048102c0500b23c6317c06cc19ac90aec0bd3e806fbaa959e8574e0a8f1004934d65ba8ed59ebb364b38daad32e22f834de26d82b0a024be09f49ed6461d00642290a228d92dad220ece8cba60631e869a0921601a50400203026a0040181c113a8b4820d000932c023741909126ad94025c603692562b 0xe8760d8b891f2642e5b28c694da2f812a45089896b1a47c45911065931800b448e2c7c0ec88d6254ca3d8bd610fa38601840107868b28f85b088090ec07b03e754a6416cb8825215d0ec4d05f0254011aad13085d1c61025b6c3ac685528d9626e569965d60201331ff241e0158b9cc607b86401142368cba12404b18d124958 0x49a65949c5a0a16a98e40b5044bc46d41b811a938318ce51180058304d9c2e5abaec0051f060796103e382150dc1f763e23b410ec7c5601a1d15ffc3cb4510fee1c060346083c346dc1a5f007001b8a66f04f703010b98ef09de412018642a011b6d29b868c17901b70c8a32f5a18cb6c6346709107a62800143c9a447a8500a 0x290560517b4d7801c30a016501bf12880ddac9565a871a233308501cde01b0a477000ee1df63e0bc0c02400314404e91244906e464803b52354441ca2306701125c543888bccc0059c006acce0b80aa94269079028b8bfbd016709543e28e60c2d6015a94808fac151921b888a229056a295be19c0aab402d05cd4234454b790 0xce4801ad4414840b8cd63070071c7a1f60507302034800eb4200cc58ce054030d4b0a0b96d18108b8230e0b8d0470e065589fee41745aca25d290465220255070018ed62191a84643019c3c0b1503068fc32e08c27201091646823870272c1a07076bd651d81208ca57d170460d1cd87280509205ebb204e99a7865e0600cc 0x537ab430cdeddd16cd6b1a024373240f21a64c42d605c81016280e0c63309175a7e3303160d8b181c73ece98e601c09ee670280701f8e5699625ef33100070c2dbd42ca5556f080898c44e125c1666c41fa24c039a20000a4ad605cb7e5be2349b7010388e0d06301013a44902de2d2df1624df94c004010acc8692c7499084 0x7609c2394f134800eb4262c2d8240545acd4b0605c11837c80848b2933803eecc95bb25bd37486e0c730dc5bd0c6f470a3a419ec215a228ad8304d03f0ce6ddd0409a076fd6e5b8580eb123c419831ac3162d2ccc4bde246fd06736ee832fac5441608a1f77be0204f2091f3736319c0029f5a84af0ad24088c0b32e1a96dfae) (l 0x6d5b4d19c819035400bc8044032394b608c3203200c9596e506823006944816c6e0f56391900d4459640220191ca6407608d2ed9370b609057d4d86f1012ac340908f7a966eee2acb81a7eb2f8860180569f40cac3c45488166f07e6444211188a47608d2ed98b0b6090b5804ab0d00752d165265c118705b478900ce065591c 0x138e06e055e05946416c6038114833bb46720640a308810ab1c0dc80ea2cf60a4269b4a18f6b68dc34672064040fae58448320058c1e343ca6e5081584cd340c51ff0d521c0b608929c08c352418e422490a82900cb3fed10a86e545f0e89a005b9c2ce1c59885c063731c16d036833ba52431dc84ae411c1a95fe2eeb009e0 0xa8c806a7501c9273125f05c28c6289c1901100c9596e51838e8342702302c8a9ea440c921c609ee783738b424110002e108032b350b8a8719981ca8b21501c80ccac6e1a845d2e29ce565b43ec8117442a1b9517c3a2686a1714010cf65f809902e14ec63f84017818004ac40561f30184d13619291445f02342e1463144e0c8 0x3013a40d4c05ad288131cbc0f85a104e8524242d3e2835081f98d054396c6006c02e60083d631d1c2ab14f102d47cd10534c143c648b846ce106f5484181ee020e2007fe100f1c42fa380172405e652002035efcb41144930681709211c1cc04006081ce2089685860b811a9d810c80c2260928601cb4315480e440f82710239 0x108468989ce5145910c6e03401256416714f4500f62864aa08ece50c113083d12355935e69b000408209208609958247e9afb45818040913283d90c0f00f8255115b0028c100d468c721242b0e710458c0d46f044c102d0827408104407333870e704e7083c7c1ec0c765c1188b33038262498072c19fc9b1ce5a6673fa6292e 0x7d05800205d72d944c8b8802ed1c1848ed04a8be0683610d70040b049c1703902d4bea4513144e06b39ec0c884be314938b4262024a711b0dc00c2e5a20a3926a3201a94da4915942e5cc84719d2c20c56c52e217c3c12708ad565197a6172d944c894bb889a11c1848ed17cc21ae00800414867fb4640b82ea113c45937baab 0x5a34a22fb62328b82309b8e50320a44e071218417c407217cea0c405c6c5ca4e0461b99ae8ec3d5f1008d0b82f8dc26e2281b0b37a26bd252d8a27008e69957d021846113630e96710df78c34c00bb0091f1340d8a650ec388ae9d2c8aee208584a8be2283c3c20728d5144e264344b43470612630218435c16435bd0344834 0x37800008112ab198bc3102d42b0499875308c51704dc4fc8d555711260d07095a2988134d300010449b1ce714e0b1496dcc8922c98ee33491d10a26c1754e660a820711d362e280e4e068cb14761442a4e05cc6a1135e8291a1c6306b2ab0256205a8f9a20a200663c71cab2bed8ec0b83942208b22890c0c8d06e1596c81745) (l 0x6dc0386c38b50c2498382484707304061b8c6c370030b968828e4640ba1680bc80db8645ad232cc64ce36c2443e18d21e47565d0e3c511ea140191a4071bd0cb00103b0afa5e0280c335606138220a6b3a2410da3880490817030281ca220a8c0b238de07188038b451c01a08c3186983511975915540d12611c1cf521d8450b 0x8c6272ec5413a800348ed270d47c863579afeae44744d8a720081960d18c5ac30d6850d07301fe54fddd446a7800c019182450fa16b75b06c286b980c1a3d6820886342ca76912897f572260469214170a3e4e1a2909b2f35a14800011d01a29494e549dac3b00106354b1b0a1986b6008205c13558c13704acde498a2e69002 0x42b286820410d6670e0117b74b8c6ae7204ae14232374670430c23438180bd58002510504d5a2da30288192458c86184e056c068030020d1e0170b7492b58c6f23731a11d112481118055c7e97254e0b81c0039e0082fae21023b1f08a1a3868471aacc314b0b81302a51c290402b610c2e9184554132970dcf481ae84000406 0x213aee65c0d75aba5a912a9934ad43c06012202b87d286f974d63217804cc11004eab6ab72b4cb14b00fa40334ca6010d740d18c6e67006823008d054b83537086446a7d0b96f014a0e4dcc1812a9341aea680c800991825c660d18c2e5e2c8d027f8d830acdea17e00180c58a878b6cd935cb8c818a92a86c4c40497a859a05 0x607ba38c2132242cb65b8ed15c42dd0ae80e997345f02549a042c0864014a0844c004d203202aba18100308929ace0103fd43448d196425f2e871814147cf046c856224a2c07a728c39cc0343890346c18e79e0e3040e23cc66badcd534c98d0b950fc878892a042c8e37fc81982f002355f55b95a05a658d1e0900c13477fe 0x18a601051719a6357218248650601866b1f128233c80c2ae81f87b086164a04301f810ec6ac864867103fc26355844e99601ad85600612734018326963c8ee3030356892906812e4ada41400206b7800b04433ac208e26448596c96171586275c42f8d6202045689e405591ec14899b8cbd0b410306f1344833a74b000c00041 0x90003326dc1aca43987d87a316400dd8aa32e4845a8523782048f46784584df8a669899e2807a388a000a09b8981c2fcb8aa22222c8001b154770c5979b85e2cfe780a1003984940afc51fed131f4854d830400201304c87097001301849ba76803f7e82cf10964c04812ab6c29c6e8143531ed528389f5b2100a2e401630119 0x490b3d0671cc0004b1473050a0b868b5a48b8040b52d6f5890075a102a4341be5c701c5459044b152e02802265550b2b7846227092e08525c0a6995ac415090620962bf4a204115403894f16283f6b3440904985b1c278400002e4071c671cc098e01937e0205308895805c61a7d182432499a4db8aa01c22c34966154038c5))
(n (l 0xb58671f60e6a0fb984e82d376368037e03764156e885944a2b2559695405ea1c2d0807fa8859a83478f4038458320db9216504680df9d459280ebb1801bb056ace4c4b39445ac7270ac686343337151785b929e8827063e2a33d83e16859c2d98b0f4043e0015370d16b491700816a5adeb1200eb420d0a8b840ea1be5c719e1 0x9bd41a6d4f22a17231271480efad254f2a8b0382012e19fed8a68bf389e091f5411943eba60b1db5b9829d0240d2e01096aa740882d0daf43d655c66190a00908884020a29e44f6ed24076dc52541624b306512c5d08b6a0500906438349b1800e84c59fa16506db32861a34999d980a13308f403806bc597994878f443a6afa 0x8ee1723b87eb255130b51272ce090b58462937150f874f160a057d6d81216a24e13079849f99e8dedaa8440932ce38a87c3a61a7ce324e80f1800f80cde8ed0469d408453d135e182caa2de0a024d084f34c0dc26e385f66a20109ee1a3c3fad46240ce45b24a19c0a010f8a669846434a04f2060d1600008405110300b49714 0xb79ba6e2384428494147cb2643887162c6560245688051245900f7c3e8068bc0d7401117464a0bd6a41985606e03428f02ccf70695426184088c02352cc930700318c2a8a2b1403731c1849c45c70422742cc324104c8607a4a548047c0d60669304e6780502607b82c01a033e6c01e008debb0cf32ce6e078b79c6619e2c0b 0x82218d3b4a3e42ca4d84a24614c097f5720d20008e968271d03428c037850c600326fc4ad43e8c06389e0201aca4048bcc1c10569f24c3259b000011d05acca2eaaead1c47c20123ea7c0d60669304e6281300481600d019f0437370405bcd1c770d5a09300b00687c033498273480780506f59e737003f0cb1854d830100988 0x172c82a80680d1f40a0c304baa3eac9a302c8d90954233214dc1015033080403b4505eb1022e86e03428c24515aa81b8dd2731c5a44e20551456cd14f437020dee895a5b99e854c4cfa20e301c306098d0e2113a1666936e020d318c0d4465b00b3f5881db40d13a0b46d1a63181a88cbac8212d15a918803420800155489c40 0x18a4d3349801c587904990e4180019835ad48500d0e600c0905198d534cd264800492611800198f40386348770000059e3ccdb12707a1ac4a96f2c24581112c9fd894d6169a98c02a996c4cc5e004090402b2067f885260347d0bc30c132a01121564d181647484ea11e05990812db2cb340ce201991e1424058609071198a3e 0x18952078c81118186130029100cfe374a104e2a042c8152ac791dc635630ee43ad8031f43c01b89823253913354085902a508db808aa9229641ab0a96e3c8c2364d2040a956300dd72dc276d91908674818a3e34790c2cc028900d6e41199c0a55181c0408060928984383d0938a71d309034799c6796b123598c0001054d161) (l 0x8a5534cd260bc54885dc0c640004fe374540980b34c8277a2c791dc635630ee430880046d2402f87826ac08250a61b662c13055028540870c0953f44510d0101284892142cbe4f342c791b74b8c244a629383c3b10068286f5c941254f301001178a104de6111a3c86086b600c479050247789682fade8b1ce6710724ee02a7 0x868817ad4c5501cc9bf0c7c10256b3d2bac0804a8e3a0861ca5cd0089f1304589830c29ac00219fe0a16300dd1b402052f568d9d6c64c03718d5a56a01a280960d6f3b10441680f073d780015b4020a8239e0918209719c6742f172192194b26637444cda571f9cb510ce86afde0c0c0894a8101ab2f97186871860122d48da5 0x11dd0120a6c90c9a606ac5c1195acab51d42cd1719a88431ab2cb4e95224210b227410e7a5480895c01814eaab55e163c8dba5c63601e1d8aac0068be25802095a8d5dc7918467564e0084084ad52e5160760ce469a6cd93ad9718046aca75f9ad83b10441680f00354b1c82904ad78614050095a8101ab2f971819e136c68d9 0xc443a998e4129401bf9c0d4603d6180ed7af06c7e74c2c2f933281104c2741680f0935c42aad4801e7390094e4a50c8f464a4acb82e8840f25d4cc441ef35e01cf118cab5b501e73905d1170bad0c8b4cc0600125d780911556ed609a20140e602300fc43018361d40d07110a02080d01c71c687dfa0e77d0a326fc24238e090 0xa03d2a864774a35875646008260a71c38801f92f54b001a769438a334789d679948e0d5ac88754a06df192e19268f91ca95750e221d390e4fce4a818011786ab1bfb31d2a0ae40203296aa4a5530048496020435b51503296b221d390ad5494a0df649a1401aad4a29848085a3dc1b039ebc0011d10a2b68a85a8c10280353a1 0xa849da89c829c521c32963f49995400c07064c8c48802c64600003f08a61400f424c38010d0d544190dc54b0db402272171a948682a4e04680f7ae958a08c0fef222d40128c54013ba8d607f23091260a0733894197036e1790c8ae9462ac50460094580031296b00c87f2d0d1201078c140e698a8ddfa906330c00784178e97 0x664145c1c2e582a2e113ac9694cc903f193e3410c9b01a3146332c8400979ec6019608c3265c0cf8114db1d00ac14c981146c8100a074606123591e208c3a022810008665a440304915602ce203c08c0f0798cf03c38407809761848a33430680161008025158c295403413dc5dd800321c7a1fef6d65d0634a009b3e94e3d08 0xc087d5eface885158001d0795500e02e0c8289cf34038e97444ba519578335128d00ac0181d01e12110d1c404223027fa661a0d01c5c60c00616c784e2bcb194e0606c784e2e3970882452ea430ac078380b804328daba0d6e0d6600ce561a406364c02654b0341311406af4c424c2ac721d01e0d96000b41143cb19d4544eb2) (l 0x6044e360b352c8018248bdf630736762925855966b4b80044102639a82eb1ad48ce5a6d014d5a400744119e19a8ce0500ac64ccba4151b9fd4b5c92b0b28740786fe800238b166458109be44629384b1d00140824795c5a30d1781f0a7ab442081a2be267673e67081e00ca79824021dbc59a0b3938a8bc32c8115340cf0ce3e 0x7253c0a415afa0f087a03d7e4248a08edac5ae822de2401d104028d16c82c1908c958698974408a25d29403e60a0880436b16ba08b789007504a53138c145f3744a05a4037d088981e2038e9024ec85408bf2adde71cb3a0d8149e6140c07801002106088c788a2b0e8dd23d1d31c66381b9e238e084dc9c04602138e1861702 0xac685503093d00600564f22195a2d100142080703041e01c19ce1423212372150c3008130227be83605274b832ad1f23250783805c1725801c951fa30ed004c04770b2662200f03c0d3ef006118dc85408bfba0d820d38d78073d85068030e399560420c12a881a0cde7629258281b9f3029403e60f08800c298aa04981f7358 0xcbefc1d03980042b00ec8239e1d25301bd8c2860d02e09ee6478e41314b089d12aa2b3080b6a14c98118280590081f893b50d76d0504688c2da8d959803c0181e00403c7fc03032dc2f2b34cc200bcb432c0f19ade32cc79624ec8c6281fde614efa898a61c24548bffcacfb4b6a5502d646043020030386e422f20854865797 0x326f02721802e10f3e40cc1cb0000c0081c003d63422c021118879010182889a187002694e3d2baa285c303399629a10a488b82d492b513a8eb7d101052e52af8b1646a781c21c3060a2073e509a0646d09a1870c318c0262684e3b43992d20d86581484e595a032de958c6b35181bacb356c2a2d27eafe4280d7e48da305f6d 0xd5e560742d657805838228eca0000601e11c59168b0084182a4c1a4b496041b0d213964600d9638361b1d5a032de958c630166ab349fadf839a0de1afde577f0e6375de76c2a2d3b48516824e1f4a318948171160e842b000598060bec66748c240d1eaeae3d0a6b860f0c78a534e20713a7293e8779b430e2c5e90c280108a 0x684a9859e0025f31c0403ae014c0ec8522c65e8110a8a952a82c825103d00e39874c7d814021fb65515aa82108b016666ace4c4e19090ce6fe9567fcd38041cb48b08c707a2154372e8e385401009b84e298065cba4669b88e1d0687dcc82a3f5cf1724ac03c5ac66887a47122c0c1526d5661f1082e04c20b5a90e6a1add952 0x43e01eca4594ee0aa073bcc342b874d706dcff0522c0375edcad0b80064692d456a8b5344aa9277a106f705d36095b030edd1fe0a45e805977d5173e981757029bd4eb0a94d6ae989909018586ce60fb0f4050ad102eb12ab351208899733c1fe83620482175500e1160e673000166157c32ec038d1833647fabd0220321aca) (l 0xc0330b2e5d330d003002a7078118680f30d00f00a0a71b3049008000e813dd9e2a8260460a20f0538114cc341a0718300c2cb9f528e62e18883fe2ac11902c0600434e22c021118d09594bd19b28c17035652828af3c150844484982025835b05919806aa1c7427b9461a1c603c8c2c025bc0366c41e509885954161b6fd2cf4 0xe29cd4861af0c003e299906a5210b0d00f0058518780010987002888008054a1d38203082e164cc1e08801608c8380000600411601088c33c3404c0161401e81c02409439830113550e3a068c604f70795a0ad84dd6b82b46fa9c84bb224d4d86083d0e60004283f6cf40346308802806cf01fb1460011609fe857810b340b10 0xda555736043018691c138444855946000730484967115261408e082aca30e1d10484960150a94735465e6090d5641381e24402434cdc4a700c3d02b0bc0633b03c2d6468058e56011782ac591c4016246a70ef5030f4052f60dc47d488a0121182749c5fe000e201008a2c0c11182c82898cb5503036092ce226790407fd1204 0x28d481e05e104c334f231387b2824530e12a80a5e0001c0e6a0b814b810326b4d0da41640201c05200ac5ee5d06308c0a0c406045e710936304401c04b48c503c0160000f0a71c21bcaf33882ac058080cbba1790c89a01a08692185f8f31a462838d3e5181e0e27d168002c853806a17891ce632fde624300b0fc400038d866 0x52eea4348604e1eca09023ac2440783713847a1c9224cd320100409067f9fcb5200017864397438d142a6f91aa40700201300c6317f8bc977432204068692183855e603c8b01858702016b40cb48c504100061b841e8b2133178918a00c81a0421e2da4282800481790c893e6606c8bba040e0406e45064b895910c6865f1a46 0x59cd80082830e3063a07a0e6d20004040dc405a818488f4093e4d0cc1100b0b42aca32e8c2fcd31c5382cd078c713c1a146003521d800828178061f196ab2a31a617e714e0bf19c9a3b0281780247862885807bc0223f1465c880f1591c23d024c4e0d81cd417448fd01a02c0ab28db20c8b9142f26918a13e0f05299814f773 0x4c7324b505c42084c24297a059c404c5279c41e160001aaab1020c91c4c80ab28cb35d51a6d9002b147026acc8139710be0b5a8ea2ba44c2551ea30c38daf58876561707612729646007d964cc81814eb405191690590080e4ba1c66e2450f40731b0d918ae0041e041639869222c022ea4610b882f569a851473b2035ad42b0 0xc38d8860311c47c41900bb88bc61a62e2024be04a8ec2283ab50c4ac2274d03fbe94068c631624c7e801e0820089466427d081e18460561930ab18c015e09060102419fea925300d1c7010a0f8948760d42d8a713052cb7802272171ab415221fe78498889f940c04a1483201a83b14b502004a0501994b1788204308c003d02) (l 0x6112ac948710b78a16c826e3703ccd42861b4c2e24e0cc34c4518d41904dc6e003022fc61a6036985c766d424e0d49b931006285846a6e370751b995835d0cc8ec49c50b7ab9b86a0524e12b880954bc22764ba651e0a4b75d20838d1406fb1ff719676f810b88092f87611406fb0952280176bd23e2385d5165b90b1869805b 0x3899a5f6064084a2cb0c0820435e8033eac007741b1ca24410e67e2824011049b48d66a8f07249b11116a035c284fd060a815813ae401ccb78c705c5349200603c0822e04d83cc430189b05d5b70d42d46396f29a478142f7ae6c1e628fa8641844ee99a470d5e6e17e1c44c5363069a2c008e731f0400474429640b301775fa 0x17811b1816d068a80184d70101214a317a0044d036062c6007d9187352948cb75d092b30024a443540f0698ec708061e878424c6c226c9a8609410011e0a72906710ff50203ff80008c4e1041308a44730480311408671a900c0199881c0663946046808014a58146318010019181fdda24079cea25548e17547808af82a402 0x4ee0f2638180e62143f5105ba8829184c8d1da964587010994843d09a31454558e0acb8049200922b580f311041a9c41cc30fac626c0c2eded016336c170901644019e015d0ec0750484d0760761a00587e233dcbe04a9146003402da2d01a2308e835c28c4d189946299a5fd58ec0f9d82222428a0d826bd17ac833c1c07d80 0x4cb300db7f1a849032da3000020439096258b8ecd76401cf089b049b0180002149090b8ecd76409518c61a8304459360160bc28d1c71e035063810a21c153502049a8880480438de04288d40919e1820f40c8bcd0c0a466c608c0feeb9a4cc7ada0840b04d4341e711043010098e4d221018417c3aad0c93c2cc22e0a6906d72 0x9fae0c02c71764a17110439b079ff85c19b36e39c4d82ea3490a01acb300cd42fc5a8167dc7870731e8850c9550c836e5c04002a5168c001c4b2190a759902475164b874c91d619ce6111d4d567305c110bce6c386a444b50c8506b9ab08cb2469002c36b9202c887344859a4ef4d22c923a9645f5661170785b0404eb40149 0x3912182d0100a33b8aca9c3b22b368ea20a4610ed4b220426c8d29089a31c628492159701764311a8196a16220439b0c1034250009460114304e1c60e5320c131cc740f4e013808b64892682206a758cd8196073aa39c4d9c605d5d901ade360cd42fc5a961204ca31d0018e4b6e1484d88f2f317109c0d0ed0e636c91172485 0xcb402ceb00975d5188cb059a61c25c5382c02760631986a17e5849f200a8b6522a0dbe5604a07040b07242caf846ac30e197053908252b760351aa71050b2f8e50162683b03c0d0389e41b8c763145715d006db0884d0760760f03405a023173824e202640bb958683cc0a0a3e71a244508213251816f0882d1e3035995655ea) (l 0x1184d18d0ead3e1158f010ca7e13036113a6a7b8dbb0d0f966810464818b89e562dac632e8010e308a28448e49289a86c99069964902e593891904d0390144010c389a002048020c51344a62baaa959ea3c4e0a07941f50dc65c542156d99d2f4819b6b7cb3455b20ac0805818ad4304d0e5488060763d0f08a622a0a5f013da 0xdc300f6a46c82b7d05da528451031c95f0ac02170c6010240448d4891c895e1824970760a71130e8351aa28699648fe8da3129a358f164478b32de612414cd36c834a020afa8ec00ca6c514060701386270148616e9ba0101088058dcf826aa42bab3d38282050857d27b5ba008944a4451942883c8401a536457d4762429b6 0xc1384ec192db9f6782b27c8ff0027a90820432b0010f0090cf7e3010f8355350bf16a0c65e2ce666a4c7f09eacac123ef90e34109182c44d5c4701f6b98460679c5b000a909417481314c031a9c51aa106072a9a9a05a631c263036150e0d4510540302030814023341f03186093b5356086cb029b588078c002a435154ac232 0xf980800c6a320389c501a504555398ef44209fe1e62b2410cf12e086560021e0704090cf7e3016406820437c8070cef00bccf335fc258906e72b0760ff24c0ac8f3680090b2c225528bd6089c116dac5b691a4088c4c20896440928884980491f58245892468373832044a016c1cda85c268e274bf983f6c8848a834283ea56a 0x768221b9f2476184c59ee807b6a808422c35004a1752308dad7e3e6e71837ab6c8658e61914c2652e9046018080e917f839b0a66549310de06ef0d464009907351731b88ba4150843c944c4932035406a05256b06641bac6a06e022b22e9ce5658843eb2a1340121698c64981444b178a93ee48000f5b44020d28129522d4c40 0x6422cd0315541653881181b304a8e3d86f71728f20b1b2040e0c823d0d603a91b58a0eacbe1642c004168544d7ac7618609a2590669806122c80048ed0f803962e01bccec0984000c102a8b679221f20ac8326b5ac4a4c005be4498dc0f06f59748f31200a106f7f821110000251596821b2f5609ec432b00900d1c5c01b0445 0xfa80e8810097ae9323dcf0115818ea9b8a641471cf30f8343a25bd58e6a979248882f11bf41bc0400640ba204102190607b8263929c0a560e2047d130cb200adc63b0a35f20857460468667805dae29364064d0f2d02146a183eb719928c300c832f83fb8ccb0b844d7a270629299c2b8178e1ca5b05e14520dc9c08c0b20dea 0x389fae4806aecdac531f649644196a1c74000732c08890a32cd1cf44fb013fb2c11a5fd5de59e0a4b90007a8d91e0e48242cb867f86498e6c474000599e04802b15013400b221700f01ec045e081e12c104d884d484893341f07b0882be855d821f00074d5dacc903731c20a84208466b8669b880b8b111f11c20c83224c7e8a) (l 0x5d52448523fcb104403206f3170465445a348984000c10219b6a8b7504d05201010922343711055ecf242da2cb6000d6b1cd5271c90c0f8343c046283994e6ac0c2705ed4b2032b44203e38440860dcc70e22518210b23401201f032518001ccd61841d48da3ab2f8590082d8a3b024147cb25c41c22f8040ee2d8a6b07a0ecc 0x20024858ce7310268c72de0b88f88e1064798e6338c2e066f98e0b69f21628d74722b50dcd6c54892a4e181c44aca108593b26146d17c9ceac4a73211c2ea85ad2c0d28083c6b6282566f4498e06e0845a5dfa0a70934c1024c853c920bc08819e8e3a385d547c7f962242c0042735478032525cdc2d8798e68b28f84611c010 0xe5374e5103c3171ca76c068084e40722ce0460a98d5dc661719c0cf5b14031a3c13dd65821f3d5b205cc00065b541a8ba2ea5cb0563588be24035861ca58f419d63ab020b628274ad12d1317931c243022468e3a00042859fdc8b94612655ae0087d0518430c2121224490225963b0302f5c2689b265183a8be0105b14761861 0x43acc30982fa348d801849fc5de1c8a3731c2d8a210b2004005711084141719c8a59014646e62431a1f6348d1040129c8a281ca2d8a8c0b2032a01991fc82da7a6065ce9639b60211180a5d2c687a62b27f84a0f31200a01955a7c420a4724310673798170b10954503007044d938e1ffa6a504b367682454e910cb463e83210 0x4025c2669862ebd661808aa0297942a6b3ba58baa8962f0ba544931b8ce2da9c6a01028218a3e01a86402050120e29c0045407507d73a1271924254e47200d06e3e83213c0ee873a8259b085420628fbbc1b873ae387eb790062dcf6310891a37e73a802afd60621a00e2ad3eb7a8868111816471bd1040980aa00380634784 0xd0be06120c5541106003ba1867aa592324e150c76b5213114f70e060dfef008302640a21d46d66a28200d6eba31c9b240c7d75870000b9aa605303d0e141d206073aae8ff08f53a80c1d55780fc1ce8d47d0102c3605eac33df12fca26caf04629d541bec0c2aa4f4107e63581a02061176ea0000281cc92e766a0ae005a2416 0x404bae8141e2eb82559d58b59602800410a02091919e8fc4c436913c6cc281208d4467a3f13109e05024177a4943d54587f54f40c05967501857039d556a8a0500e06f008302650ea820c7239d1269655e00ea030353ebf4d923a8b56232049f9c24f78af312e86003e5975c13851995c89e3b5842e817dd06c282eea0003a6 0x2f218862da9c6a007814f1e88f3420a3a9f42bc578b12e8220c099414a7008ed14284a13037da30457a8c50346d5554400360137fd13a828c00084b0c73dcc903c80908180c24c5b52854e350c1e3f04f090473af944892fca1400c46a21085923a0cf301d71c9b1c51fc8fc4172d05a0be630d4013c1d161a0204c550a0cef6) (l 0x4651097d0216405d4120064302828f80aab193c0a06a239d442164279251300280613d30a3fc2791d45abae53e019ee419413b61d3e0d6c18f4e14583f84b014570108001a2e4a4666a2e60898505eb087ca155a7c02050822dc87c04ca8cc3338792d303be2001022580e2a2c8205461544833c24de1000010839ee6481e40a 0x8d0e3110c0302ce3a8b32963faaf25232a904a0fa52057d0d707b1661b833d2d00e0e53fc67d802518483d50ea8119a1aea00c404af41794a4539940a00791978b240e55e0809108dcdcc4201428cb31d95630982e2838a1501402eb5e1ba10c09541f5048211182d2fb98307908aace8499ceadd2bc10c1b98e3c471cd8c422 0x8d41681282413e4541018dce092400c5b9b06210b37f80d6e7a504aa8340ddb011b9d40843515708cc6245890b0000a07324b6b14b09666f45418d61b2fafb86f58c43ce4a260bcd41f02852aad3f64a19fed7136a82fdaaa5ec3c951610267849b81df684750213737918d64121014aa0007324028b97ca2fa9cea418641308 0xb2c30525ae4091299e71f37a4944c073a0613d062458046636952c108b900c4181480d09fa024382eeaba0761ea9fd51627a794ae11986ff5043a80c0e7401deb046e1b0211661028fb51b1f43c2d68318aa2290565165920830028048062687c09d82424125f74149e8a014010098001cd417018bd05f52954e7520c32112c 0xa04003ec8a1fadf6406202d6e608ed1428ea13003da0c3b13d077409bd64d956ec96f58c222c3a423edd420c2a801ec215c01141d87eb105c2778637e9050003a6d0bacdf2575c1e304b263d7a40820c1af7a0a58087cca45e60194caa0f84801849814008c0a74281471405980bcc8a002d40684baa565025fa070702025085 0x4d802140d21a4c415476150778578c4021433286949a8ea17013f04105112cc31788e3d08578c42d2434b40a3a85c251070b6c8b8c4d802150d073a40551f65692934c8411882a6e0aa44b19809bc1460e2f51d102026210c354dc6f38d72154a416913210462003ec05a7eb7d90189838bd0d08e8a9edca40552d2264348ad 0xa025f654822f4552474342934c8411b00d850c0a78f4420a3cd1d4af15e2fa18974110604ca0a5383b06aaa10af3bc41491d120b03108811c6f1a0e9684b0c3b0c120064185c098fd609f800be839f74ce90515e62682bfad243451d7bc05ca419122a8fb2b490d2934c8e98e609bab68d2000d9d0528945b228c5070f7f4a3 0x9b98841854e95fed39ca8afc069c11174b7a709192b434071362e28d402eac60e001aaa184abc6203c60b809fce0c0b108811180cc685d8304c0071b8519672d20a71c2410d01c8001cc0c558c831c905c77001b453107c9517389b18304561a11d1533518811354a8603a81aa81aeaaf18060104ddf3089569f0083180c24c))
(n (l 0x4211535a5d03100772a38e30004158a09b8cca29da631926098147cc4231165128acb5652008b09054181ca8013df108057bd815b2822421f020a8800b08030d2475c704ffb10c19208137cc6008008c5310876a9a6a9ef287c4906c07d6ad21616f28406e76ca0382113a0342107a01c2277c00e547c620e166c12402e041be 0x8e156a172161310e0111a0387a01c6f09fa052b7550cad610ee8d242c210d0242e52905844a2b2d0528745b2977c34c1d7040a9f81c08c8303dc3284360489707002332d9579806b121027bee711d88241343ecd0fe6f28aa100540072031b90d38248eb8e6c46e90a5ca45696e8820dee7ae21b901aa0088642300c4f760c90 0xa5041bcb503898dd403c08f3380cce7d611a4a2c42c288d0ee9080f8d8108682bddb28840d0b6689062d2803d890088602b291a704322c7add42a03f8550bc5a4de83e014100258054db9a02ae4210f8120f82c45a4de9a1008788c4ff74c4201576e687c01532109f04308800261a154540070fe020de069b88e522f300c8eb 0x211187e78e0be82a12605163008a4721194c82adabc07761b854203170491d1209020841f0cd3d04af1f7408364434a78a9fe5c3c93558a5a9aa4185c098151fac2b79f010088cb848b21a5a402b60a506db5fd5c86bd46e8f46949801729482c289903be3c28391d0233b940321027b86c291dc2f31cc007006200737550ca0 0x5008ac8ba0d1433d972cd0025b22bf3102a46e90dc3d000ab98e2d1f58240516882660501c48607f8840cd6cac6030609be62002e3c6a98042259ad2e39248068b086000100a80d424c14962c1200a0094a90255e38211c6f6f92e58200116100ad812b805181c0109c700059680138813013fb4c6324c0a3e633b8246241380 0x498b823110a490346a1500129f314d7e2d434e8819de10a1204021a05e07c0281ebc40a902650b8010a9423698c620093028000365308b8408323300aad6a2a471800a8089b13185c0a96431a00108aa7e2ea8706a3782a0a2008322c91f01b032500962ab0252d4c40a90537181329a60200a3e61702a500845a1f1b901aa03 0x1b9328ec5ac601410140a4f132a1df1b1524af78316033a874c10f5af3f30100901e0441680a09305141250a153a0a6198060ba83aa11ecc0d48423606b01e60639c908020b282572627098683cce2c530ad67312769809334c2e048b2019a35939a60e91242c4c2402014c3300c1b500867f01cb0a4936630350852804e262 0x337844e08edc9d85925898471f2a440c8f92494a21d003712ea9653e8da4652d44e4266626b63ce4a884c60022a1a7ce32b994aead6400fc4cadb02c012d794082aa0835d8ca65490b009d208758170e2fe065003494a72189cccf8833781c0e2613d13a957463a2700813ad78401a10119f9c0afd931a1e5b5022a496113f26) (l 0xf0360b912c0105b0c02950b994aeade1b4837dd2c36d0089c840b7e08b500b7c632009f6c020551575e26b6254023f426c02810d0c994190dc44e03347567c008300ac72d2cb780227210d135ac8404651464c628cb75d5bc95d5cc8edfc11b60994b6031f0418999036161808b8d58201053294b09942918054b16a2103c354 0x6f1c642e0121838ba3e238bab328082881100c8086cf39b979e0c0512a24843d633b893b97961c670e3181868d42a0a20081034345c090c9b3181043508f2301004e622168a8b898b7a028921420148f1eec019880ac4406613e6167ad884c22f98c9f441a38fc983c4e8021520a6198060907d442172a9402a55d1383ab0cd1 0x60c9b96e20094427ac10024f210979450ecc05db09848f2c106505b444396464242d7c60c0c17d06c028459630d3002ec125b954091d6f05c2a2a3e238bab3280125460c220be2884f5d52957402a0c0c601219c656f05c47cee044021d9909210d0e1c5c8e2ead7c1940c867397418c10d9e737073bcd41f3602d04c105b89f 0xad81b0d9e06180d8082e09083630347a2c85a06c2a0496a0bdd5871f238609664212b2f049d994c4cc81b0b0e3324c6c028d318c005d824b2a2a3e72a812389c715805af83601c6cc72de285ce73211c5d59e737032421824b67eb4c069362012b18f181a86095e3245e4843986dbf4b3288902242198579a83e1944d4364c88 0x8452c5605181838acd82e43cc26dcd5e2ce5d1ba8830696c2c1e0b401019804205149dc4c181b868d22f8b782e2a002000cf59ca85a146ac713600a860f9b9830d82e43cf181a84d8a1d98018691c34da093145d8c044c8586192339b8da0367701a1ef38814a1b41101b0e30938cec355d06c97c5bc1707eaa51f9685a88049 0x61720ca10c0086018d19021d02535c8328192985282186161b092c687881a10e5da27102943682201c6c1923b19518554b0b917c064db485a171819b05c801a0d91baba4046e23e066c3d02e4fcb4eb0887ea478677d28880498d800a2608ed616298d1e1b092c0cf428540121068e78280d503c1689d04c0080cd520242251c 0x886d739b63a6d794a82e2b00b5f01994b3613193e82a7880498d832808313321c6a01102ab4b30407236547cb2652f48ec0648635100ca02024cda4361a80a461552c1384eb24b00d58620fb2580513047604a621d53018d10ca7d19400d00430668c4edd545022440018c9a26063f2e8dd5c9d858a6090831a3c129887431aa 0x3289d0b2a1d2802748c4c100a619a6ea961720a4320190c044c24790a402182343100157af29504430ca485f2cba47268ec18e97a4a826157b3020136f046874a10842e3b336d2168ec4bc5b06d284ed6485a50b9781d6862cc8471756113fe5b0aa348c1c7cc63a168ec4bc431664238bab1a3e36d3ae868da32cd300c60d80) (l 0xc4e2043e2a9642d13a044130f16299faa1984ca012c87270257194ee9152d545423f46aa04ae04361c9ddd22a0c6b2a194a70aa200dcc270ee1fad1c78f90d59ca98854b16802e5388150720a01204442080a8250a2a0d804763324f14e313b752b405168188578b4b0c98a6e4a0b95e34150722108818e29fcc5a2740880203 0x9af3f338b4054a54b62867bc04bee6101481318c64c726c941087536498e498a04be7b1cc235153c0cca5f494208c94ae4072f0e8aba2b44c52781994fc4a1072b06ea6301069845fc02a08e7e148e84052ca8316e2a01db2f0812d8d556e2c295a0a71f980818c6c3dc149c120a012125e45c1039f617a85c78d0cdb197608f 0x4be89c127152e6106f1a77009f994169918a5f4e35e7e667bd7098c1e0a6698062124b1a3c140444e8260e2d0250cc120e4528111761cdc0520e6660102a89c4081d770401318d82e4369045e00ed18a3193b5d2c9190056c1a5c272a172258360d40fc03676a05dd49c466f9234d40804b089d3a08731750001f13d574d0b56 0x1f80ae6006e3206c0634192aa513c3b001549e942b4d4069a8100929550c821ef01339dacec124e110cbd873d19c8d951a5e8c5073746086959b05bc8ec0c60528201da7391e295744e13ac601e69e0a4059e63ad80349cf992636bfa06395e06c94107391e287fd8cc93c025f364b984c720294104c561882c77b14d6942295 0x9f549df67e600b835bf88899f5db5eb586971944b921653a0a015022036c036f20291949d982a7c90a44b0b91fe1b2a9e2f00c7e80699a085be839d81d7bcb4401ec535de0f89119d2ae65ba9794316de3409f93834d408e912a00262610a1992bc18e5a5cc0cd0cf78e7a4f030022f7b0a525684f1dac6c05472d8edd25089e 0xcd46c12678a0e9657943a3904588b1b1d9b261d0ca2a0193a27c90984e99d1b4126399543c54589314000a32a0021e39f89e012496869fbe02e40c0d8a8b1326d8aae5345b9e93c4308eafa7904289ed802812b81c09ea1f434ecf81784bcad08dda820d832adec038200cba038200ce50c26c06cabd83f8098d04069b839f8e 0x32867290ba883124a4052e6502734fcb811e2a4b4300c74192043631a3294fa5c989860950698d1fb0166026f28c1886d24b14b15a2e4a281812c2e4148641f251606870e4604d6301073f143b4f10c2549eb876c051a116c1060182410803e61fcf93078118a64968e38980889d00420ea19a82e5154850ad21382a819c082 0x4eb3cca453096924aa70f706c1aa8935e10c000cca454e497b013c3e6406d5a7e6b1857e2d01e2141a3f6348da328ca8024005e4b53f0c751ba5e1494a8a01495a73281398624359b4a9f4653135c92a03073080a56fa1c823719c93c08065d1809bb4bca049e329217b02a20c41a1fb66460a342106b1885bb4cba5e5024f08) (l 0x85e668f0d300ef0125b30dd40884d6c13c0ccfc06374a0624fc92d46e8c75252b900835e0149ce4bc2181ef00605404ee820099d150374aba31d0c5b0ed4544a1389fdba03b65e1025b1aaa4956e2a612d2d05cc1b14e1ee0a4f4c24952d29c3dc8a8760d35e82f00ffba71f1018788c66407ec92a93cc64e11e14e88314c227 0x15a60726290118e8102f0a4041b2188195693f24b411f80aa3ae40c1ef0063683c5458822406d5a0c40a9d20687fcca342810fad807811c2609022f249508dd35ca4a5df1974dda1a86b790149ce5702d090c29f925a200f61b14d819304be6057213c101b568650620543ebe906177224a405218b786278d072f0e883950ed6 0x25b43ea9c020348f702447e81ac4f4af2d2127682e6072a170a740120c03089caad3c7e6520222740104e0538105a2de609783c08d0750cc305007d3141dad0b9f80c6db35683573a27c1153e23dca71118e2839581bba7e5a04c502760146093f37cc2cf1a8eccedc5152d00255a3661bafcd54f47902083f812320e9e3f1b0 0x5742792539301e682191749fe66f283c088d1679a50147c4afa34c1dc0040a709de683a86601860a15022fc0c306f41d51f89192e4e4c622603ce4a458b5d5690aa37683a99974080367c488df05a4661274038150aade3021ca43684f01100400c14ef34a1bd1f30b3c1006c0ea66ed7c465d446070aa3e0b48da0285ef02a0 0x8f729c4472d3f3088960044e629bb80cc3850e5430560102aa1d41ccc0811e408b314820864585084ac637b81204324cb4541d7f30781113a00850c3300c30504df2ae081fcc8b0a12a01aa61a9e0a50386615a40db6602b291fc2016facab82191612399458de34f00802227420831786cb1068aef46d0f9eec018640300d4b 0x2081428ad248a61af54eb0e738c2fc0703ca30d166aa1cc0d5b716a1c0a619aa0a20070cef0a16ec58d7b205e99a032a5e0033d8cd1a447d603dca820302ee03ae0c3619771eb0e615239ce30bf019500c21f008c026fc93001e101380101d0840aaa0302a09c049f5f060806ab839d819dcfc4e96fa8219161b0aacf303c6f8 0x9328340bd7283154d200699028441825e48ad2851c28008c614304c4ac66044e40ef6314c9aed30101d0632ab70158068817273a4ef3b850b8b842b80d19421381935540c79da44c832784743a22b5f02ee6e840c530d82b2a64b4c04026919558c6d1800b296002e10847870ade770aeb8ae03409c2cd25560142262aebaa03 0x99ca19806210a8ee21c009fc09a5067d0e0fe80987087e52e3b2cdac239ab3086d0836853eccad027b374087716a74b90f4e6c76403648c1495586c548b51520386d166032fac39c5f80da8064df84436000478010480c180c419c43a03c306b2af54eb0e738c2fcea00d00e03405f617ae0d83dc8063a3b25980008f11cf4d8) (l 0xcd95508503bc96420484841b2467da870087b2613b8b3e027f72c91e41932b43f29eb2d52f897009ec610da07573429434261bac327f4e693bcbb2c27dec61b24619fe14306345af5843e642c38cd2859830b0d80e1f6065b46ec145c5a515a21027ba46343966257616b605a026851d35a97f320a39ed901e094011098a669 0xa800221419f2d40adb1fb60f21c193a1e368986a749a80ff875cd8060ac01b1d4c1ba75881e4382305a8875d934aa03909981400373f579c0d46c09ef1281e641603254714b7d5892f40d5f3ec1c104a0cd986d1f6a10f64c277167c4790641c06417c5600a1e73964d8a68b4a0798a3e6160f2d6534e39688604722cd2f9246 0x6ad5a8509f68ea3e06963123b8115e91b0ac06f21280f05a00804c341e601e460938849924fe374019026381cb412faa8d1027a8700a0d4ba3503809a398cc53c799afc5a821eec2081d5cbe050560009e628f86a85a026a905a521ad4a1190403f9f8486c4ae54626099eb1706daa81caa6c10a067d027f36089a4ee21c00f2 0x369c72d04be8e78d670657a46f2590f7058025c660d18c09ef730639cddc027e9406b18e54061ce4a2d93f88077aca5a0bf83834e396a5a06ca12be459a5875b040b5a0bf8a7201969c0b066e1c1a5387b8210b8343e880190e072d3745501211c724c51729d03c58b48c5334c13f9806e250d0518d858b401009866b6280651 0xe0a627f9900c81174e2ef9abb206b1a45f4cc80b0f311003339af4b1309001053471cd802e81e2a669d6008cf3147f2350cdd471012cfa8b00cce6bd2090010587985b139dc6c98d732b48b51bcbfa0b064fcc5fc3991d2aa720190e01ade1ad68c069a9cfcc025ab4160b63434b0041e33b8cf28dde6f203460d96bf917386e 0x36c3a379f2d344ca9cd6c063e696056f4e4ae806549f62b92da953e1c1234b78c6247719e51af601167c265540fe8b6031f23dcc81328583266e2067fcc2f48de4ef250b1aee18db64b8911428881c1dfc149ce645aa6c1134a2e5d963824e46dae55095a858a0c380104b8ce2e46f2140be3fa0640543122690e072d2268534 0x4390428f3a8c0492458e401a08804ca3471cb3008132f06aa1c74312a2c14dba0d0fbf07a0b004b1b060a1cc183b1d3659a8b990d0218141d0c107338a9cb8309541d5b5061bd084c320a0308623061b0d7f06831606d82b020164d4028349a9360e0b310a0d241e81ad6a0487b849b52a7c3824f19dc679404550024dcceb96 0xa000c631a01ca39804780d44cbcea301158002303a0a20f048b2771b671a232004160341cb04f1e95d5142e18e5214d2947d0b16c9b67851e00a80619137e0c800a07e10d94d91935300b0241a66439680480433fc001aeae99068674182918813030a6102a00d944626c8120382dc81600040b3554d304dd318d4025b8c2af3) (l 0x9152b046502870b3f0b0f344c302082cb10c9429ee361c19edb30bfe1641a878687800502f009140ff28cd019eed968802318b6c1285f803a066a58c234414526642c048342308da5505f19e2b0832130c4f4334051078186a700204833fc19f43031a258a62f06151100001434c031d0e27a666d286804d421a216d6004d090 0x8574bde92ac6c8b2016784708f414e0f4c8c2419fe07f8bc48c3a1a68e3c4441021c4008c03f191434b5a3481797e5774157c1810a0ea46d17c5616282889f0780d430d4e626010243a00395a851d83514e7388822e39b5872e30c8a02160e4f96c63431d801048f01a83822d906df4209f200a9c3915295ab06a8ec01c594a 0x60513e0f01a8a9088a5639096258b8ecd764c701353cf830216e3c38281130c83d26c0e6180001cc4296400850ab74bde9280e18d91567e4e40d4058b21c229c1e81205c48497642da6384d16446120a4a42c8d20bed41d41248565c0c380baa267428d41103d032e6c3041cd1202c28ccf71413607a02c0ad788628040ee0c 0x844634e5c66ca6c809819ea500f99102dc95408c81870605617a90c5b922033814021f058e9b88e000824958c2221806fb19babe114d3348c3a1e61a00a1a6b9e4d2ac7794ca86c5abb5e9ba5918a2006cc19ac1bdc90afa1cf0f654841155a2a146610ec8c0869a0885c6067972a7ad9e064680023433400001051d81f0740 0xcf1195a1ab084b9150646801f2154042cc4e0ea412804fa6190a3a18f051907cba01a05a6ba256122acf84ba5e0281100464a14e29ef51b9803fcd000041021c863a1c4f088309e9421f21fc1876dd086060a4a14e144500356dd08c010ff8aa19e1300a121a55900e683862ac5910c3862ac861a71ba061fc33fe2ac060040 0xdb9f3d8442502c4ac446c920414b2d4ea0520acb80610da24ff019341586d1202a033bc441ec64861086240230a828862646262b0204d0236e5f3300b5eb031d82238e1926c0102304d2880059100090c0000b0f62a6eb9a1eb71103e0d4b8c045538016f9383001521d3059219280cb53deb00262186bb20c0f788b46913402 0x36153fa8f2373190ac813ac475090ab43049923ac33dc3852e03af8485c922e71b2e458430c27908d95059ec9701d7c1c2ad0c12649177f85984f2007a5c19aa1fd24ee8b08665c2cc7a00860921934e286c6c98881cc3d99702074298725ad0e6811792018408be1b1e08b66490cba3aa985701460ac368542009022f24049d 0xc6b8cbb51b2165177a90da80bdd056fa142f0c1b09ca17070dd829452b030391034101d01350c231b94031a8d526a3470c170528061d80d49a91e27983faf2029b129a34d931e2c81d9d18d280801cb902dadcaf32c81744c02a18daac90013480206e2030f417800472b1b1403608045656a24414421dd9c9c540b0000a01e9) (l 0xa94767aaa90d9b382a3c43828e2ad938323007a8e6ae1ae74bd27b5a7c228db042c200ac020c563b00c2447a129b148082900861c4d0293822af96010cffb6b00a2731c5ce098eb0e849153706559350c6f540ce150d02190607b97418d100261902811b65a744928288ae1d02285a09253a0e42334e9284118c19c069d1c80e 0xa1580f2a85a242cca3009870440d46081963d26c024923063a073e205f183e209a072162ba812aa68212dc4feab628891f4285e187290b20db61b4644c0c0767088740012554ae7501c9cda1c95c2554b15ce24d0018f053fd8a1e78c41cb1a268158ca020006a16040d6f70b300e502d41578d9f02cae56680761684490560a 0x834c8c12416f834e91c004570c5c6c9b660a203038aa062a133118600201c6a01287404c021a00a3a532cb29103a57d0d9e1478066a5280c0e81449a03214370db2f68206490020a4f181e74d9915c68ace320e406839667bdb597418ca20007053488563389401500868028e114016a4883aa845b304266284d18e124976476 0x4d853480d76002e264b852b80d0732a86acf2c0523809d420a53c9681304a50084328c63304a5098432c3c1cc18120455326392923ed180430c2636684a521961e1d00608aa3a944a56b80000210cb498e818c66122ec98458e4ae2791c828010c39681319651295a33804991c118601c5f630b180413c8de2e1ed039001017d 0xc00ac1550003a1ae264037e3d45095d5c403d5e111c08535c1c4e9244156fa2020343805c1ca5a4162c263c03905a01838639a884553442b1a192018d703b4041e041634911618290ea8c217105ead35d901ac16000d48a9bad40680beca3070173832cc8950080200318c66122e0aab88f71845c5724c0ff0087404c323aac2 0xe0b1409671310039c613603ca5180421d4d403ea318cc5f85614364c834e91c80695f1c3688560660258755083b2070170e0618b8c4618008838b8c714e0bf19b9084112a0128c0cc000bc17e1581d00d002112a318ccd21f2158112a8e20f962749228eb2e0fa2020559c8e10e1e9000da20340b827b8c648f9e5a884ab7800 0xa705f8cdc94617e03421027b824637cdc57245c1303fca300012074005703b40416041e34818ac458ba91842e2b4d05ebb200800c1c035d1c5a8e3ae0c16550c2e22c478ee20a4b417d2c7de072427284af4f0b324039800058a9b83ea0b020550d9320c0f7178097cc243060104dc47018498843a445c240b28c038b8a032a1 0x870cd13b42e20f099b8c1dd5523c57e15820c0f724c02290e8098063a232c419c4411360b883c2660e2e31c5382fc66e41b561b4e715e8c1a85f856145550d9320f00187680266905608e26cd04c8e81204550343a143c70870da21586713105f8410da50700d02e2b80f099ae4958076b23880fd84e53b977235ca4c1c5c638) (l 0x951692a45f811807830cb8c04a461110036bc0009233091704c0071d12188672402b607cab1a389582e4a3f520ae0d0f41eaf1085f40104844e205cf90152522fa23142e0263c2c848b50b82fa1dd61240edc056002e5e770a1712b84cd9b5688b188c70f630002987848cd3321d9a1787183ba95860dcc1c400fc7c40607333 0xb420e023fd580bb8d12f3b853a794252d50306538c1f17630b84209afae0b8b842b860c030e8099dcb411ed6c405c66955c6508df53b54000252323d45f4416173e4054e0c3c005c3840d100038c1ed49304dd632b0490ca6a5d3488bc334af51f5828b3342f0299a610b817f019302276664101c5c638a017b705f8ca315b01 0x17d64734012de10e3337c8413aa4a610108a6066c00f586950b485340d5239ce30bf16a15808c194e307e510958326b0b8091cc72110e8098062e2e10ae0345461c0ba8d4095b07b7ba1ce66c4612e08bbc32dd1c7685c20d166041e85a4e61522fc5a81190810551610c0000201300f66529f80cdac87620e050d867f903b0c 0x2425ef33de0d2a2f02d220951dc7315a8561cc2f0c8c2310c200484453e0dc61267100c9f535199be42088201610892340cbc13aa222032cc9a1a84610ba89d51110181cccf360e69a54012cd9bc21c019f3003a39c139c18500cd5bc604a7cd0354fe6308013c1aa45f8b50ac38c088a67100c8303dd8334c32099047f50a81 0xea00232821d00990dbb5388292d0e0078301402d004c8e8010830412fbbc008d600fb9e04e4a9056be83c21e89450c171085f5f238e4d4ae7405071082c687d8c00135e228735c540a595ac66187404c0208ae94a2a0e482e04cb0a2c0c8be8f15570170261046db873439a46105ebb2484a53548aa06d9a93c4b259c0274ec0 0x80e1a88c300570206c699935950acd74508bbcb2771b663562a1c2511810133accae4d9b27718d5b84a1e020384a0406acbe78464c1d4a60c3090011d2c5e19fe0100039ae6a6438b4a1104c13716c1780a00a61102c73332344ea425c049718267a1281ab7056160e410b68e443a0431b3407ed16a1cb04940a0860f6d690ed 0x531e1038048cab898c7a0ca209990b1c550594cf701b6059c372d98078010230e3a000740180e6bb2f06056698a40a092b19c4f3c8dd4371c370cac17241dad27a8999561dcc421675b0a4d86a1930709900606083c38be412fa146000240e6baa927812554661a84d80e00e15829d504466218a3e36fc7439d4ed77d1de0183 0x4181efab0645ad3914d201f59d82f2040e5dd05583ab1417c4f835078026441c83713847a1e10240bc64d0c72838c9c187c1804e5119fe8802308864d31089c5e5439550c5239715f630004d6399043a027a191171201502972b01f13b00526a29d5216024814786a354e4d2e2f0af407601410c3410649e65cd4a537a598193))
(n (l 0x54730f0100fb5a9170086c1ddc2da638f93ca0a04116d210c320d00202175f4e753bc0c138470cb2c3c1f68421caa86291cc1aa160f02300e0465c50d20781282cbe414481f1029301ff6a438cc3c00e11e850033be83ce28397368eae023c158232814b8143ae25d5224488aab01542c53dc147b934d94033a0c60141021b26 0x4754015448858c72a416592853dc147833da6ca019d023ab24c40200cf0ab08541d45f39d4516d2e11830c082e80081c0cff00905b3ebd8c9ad0472884303dc3b54305d04e0c669c40097c5e2f6a0911041d02300fc000e65122941209ec43bb85c021b0b6bca31c7c97d1de6c79a0500600004d61ded6d27f93842cb08c4372 0x3c04010877b08c94641e0461f695845f01d45105e18604042dd2f130081c1104e2b904674bda82410c8604aeac22f861918808626010380051b441218065d3b06442f25dd27c0ceb4075090bc8ac505f1a409aa61f84708011401904953ebc8f83e751181e04a2a422751e710b8839736b0e511d0c78232958029702875c4a4 0x320a07a16a05e55196802503c3438ce44055fe9f880502f04e64627bd46e61ac5b6822d93091a424a891222aac8854800b7c84a212d168224303dd1048802300fe3540a088064a91520147883eb55027a8a003fdfe5b4a8041823ed3fc9c2078717d2e00425f34d7c522d44302828f8476326b000090732c87404f720d03041c 0xd030a10670fe25c6e8293ba5cb4715d630536187607fa20a2c0c7bb8c6ae430090c560ba2d3112e81159ba529980940f0230e620a08806e982af8328f67400ad5409eb4928b7d82560ba251939885e525d2947315a878baa0e11e80a5f223d37352940c82802a7cc1a00940f0231919d5b1796284f83c042bba90d0dcf78430c 0x8b01dfc0f2d663ca8c297e51cc0a047c9b10d82be6030437f93840f04a0a2356ae828467828080003c288c60c207061c6c293b46a002c3758140780a557e2a4730561026aa718375dca28400302a116b0910b080a31aa024a625e98c1b410e97420fe3747081e046294731660d00511407a751a20aebaa0a627a3e46315dcaa 0xea0500666052808cc511740ec049fcb1611a510c0a01c208971ae534e431a1c2247ae46119e6a00032c028e64181ee790101d013ec948aa4a04b64a39d503c959c5d8d2e2b8c0c1c575935a00adc287420b1eb73067223a11852a390fa283a9b83d552e212a5118c44a0dadb0559815ad79216b315c6ed802f164d6090780980 0x8270517a09882b1075eebb475018595d6699a608220a6efa13d19caa181d089eb0715d751a5c6b96430af60aee1054f8a087406ef83b7b115de2d050059d004b2b30c2e04c7cc0612688ae075d614112501d6d587babc5877f218acc4e266102814147d8051a3c233cd4000e6e2b8676326b858511740ec3e94d34b85980eb1e) (l 0xb0600e003428fd27da8708b02a00a1aaaa601837823020267598285d9c21c356b0b00ca3c88128065da9e8b3167161163e2f86842bc6d17bc4140086185c098030037d1494d9a9261d6f98146b94f3500039ba6a230ae0400894aa51870081402d729e6a001d351cc460400b1e2c02443028fda3cd1e8abc4dc285410542020 0xd078b03400d7c0f0e0b779402c5a588cc280d3ba64404a82f3c22890309d041e0d3faca13ba3109d206919aa6b02775f1767b847d38dfa40bace44c5b86717b400308b58c631ad5f2d4354b2b0111fd406127f99e11448184e820f069fd1881b9370b283c09dd274a9aea8644048443ac26186010000e627ef0afe319a5d88fa 0x3a283c7bf045c5d88fa0f0e0b77942d2c2c08cc2819051206723223e599fe4c1c358f682f0799cfab51e9dd40286260e8ae6b438860c430ea0900b845301606c41023ac0c20631a45bd014be62c222938b0980184599c30c82518804a26a5d9ee0015f093d0bb8a260171df913544028843300141385046058311f1cb5869b37 0xdcab5037ac379d35a035e0415de85edbcc6e55a8f4c667260462c881198801979f4f32d47a64c1d15e203c58f94378c6fa0d361bbd2d6b52260049cdd1780661204c0b0670200040450f93503c7b4541fa7457e0e70bb11f4160824e8afc1171767380b081ad3e870a230eaa0b9789c81b085408c40cc004057fca3d1507e90e 0x4b6352b6a8622d839436145c17b6600ae0406090df71be96c56d26a40a8d282053e04d0b81be60fd0dab9f402781332ec47d38dee18217305fe48ab4d0161130f811cd42092bee0a2410563220a4e39efe2c0ad8d8a3ad031ad245a83e3d7d021c9e420c423378d1e5138b098018459863190eb856e2f964075b110def3cc6d8 0x20f828ee6a295b86bb1aa45c359ee55ee11f4602b9436115cbe8062d83b6a60020058fc94828ab798b0096418a7412269721d81f0c24d49b15c6be377862106f28f67439af634104d791122dc674382710c318a52ef28405949b0f265ed24a8964f32c85157f93dc5209a84921130b03b03e0409a8061a7586002cc053a0c1cf 0x9a1c067f16c1aa0acb33930e202b4ce2a60fc5e06700c01fe6008246f0223628eb0c3681a67d023901aecf30d0e33a20507c51f70f6b40ca98b84837fc6fa5b126ea7850420613a08f954d6ef0765209ee4c168987cfc8b026a45586285edfc6f30c47a62b2108d8a3ad031c81330b8d98bb06fdbb3e7d2681d8d4244e50563 0x628abf8de3931998569c4114b2c4ce1331f9530d67024e44554667152cac68649cfa87e498ccdc40281c16989024a7c4820564d526a07c0ad4985e199b88031530120a2a333807f87c5e1350983a2a2e2ec14b8de7210e07e83cb8265840d839b0613a289744c0ce2f00c85bf4f486d5171760a7dc0657498ccdc43381f8381d) (l 0xe1d9879b372a2ad92c7ff82b54d0671ad3e0ad203cda362c882b00bd01cb228913e35e0a981fe8987cb192e68ac0464728d9056621f35190b4144571118952c73b1d13054c19fb50dca7153ccf4c98118aa30f90906875d0510980198621643a8c6f19ade11ac1079704d704db0063081b06105bb099e43809cb96501c1efc83 0x15546018d0ee18e7913686fc5e05100b781818338791394017d1b0bb4e23339306f07e61802467605da8d889d1431034791688a0e48b8881aa0d42b0061db52890607bfc6130c318d22d5321d40e99a354d65129b1790308972025e310f7291454d244590074c9a1de42e36646c17018ac16a577f12c70b924168ec90e132241 0xc1c7504812a611922407587c0001dc3ab020c56e81dc538cc3160e32910a010214780e42d04508b5331b774400a9d1b08a0a88c8033c5c8780a9d1b08a468d39a539446c054ed398501a0e5914e1032ad660d2342bbe02f8e6a0180c145cc4680e20d5a55815a93199b881db6386da00783a65a1b7f579708ace1254c3450fc7 0x5bd2b08eb42f8d20f83262c0d63c4a3123ab0205d004116a903c808aa2b1d06b43e0d20583c4a756040ba3a2bb727894583e4aca0c24d8a6d550abbd0e1f740ae2c3b38f86dc9241cea372228dbffc64980601fa3ae77022cc8f77d4261c661f42a137254130caa605a888a0000a54807c0c20003ab6480418add03baa719862 0x49ae0c230eb32f8645ba74077022c03752e582b3c82400886432de958841d4312e850081788dfc159ac2f87565d008315e06c9b67099060954c13477c42dc577854261c661b96a498a40d59a13ccb864c935c16e8c20ac64c587903b86b1e353ab2e8130e330e137295940848a0061160418ac130316ea5cb056790480010486 0x3475c123903d415190e4d4851dca0ada7a66b37040a7dc97ee003239413160103943c4a61b98a01188468fa54c0e505464393521477282d987c014f8583c8bb820b3e7cd5600629247b847d058e8100646a8261030aeff4922fe476a7b5184f20ca06e44526c536ad98f52308972490dbbe0601ae69b31ad10646a826684f326 0x91ac7415c6a6d43def2f5e99acb69b7a7a97e45cd1849a52f696c409a37d7e4e895c6b6f46b0964512605079f1be96c58026114a08135f92c84e82213e73439c9ac0204dc7ca580db38408bbf031c460eb6ce6a0d6be2c6c418a64d43c2b03dc5872800c2300fc93717c0adc04491f1df5879bf1924591eaf1a84c38cc373561 0x5f90f83eea01cbd119b3b363dee695f9371417ac6fae891acf4c205d4439d0c434bc2404a143e734380821c4ef4cd65c6893dc11eb03e2c314362c2b0286605079f6008df4b62941026bf2590896452ee02c3c997b4877e50293692a6116debf202696c46fae891ac9cc2002dee82259735a186514d65c690e09c505e63f6b25) (l 0xae192432f97a7411778463c4100a33b8143c116647cb88b74519dce193ac6297905ed21ded20be63409362c19379958afa14f966b0eaf43020f1a8c65d0261c64fa30c13735613217dea4c52f206117b44b21c56b6804bc415cd7a66b193161b72559442d53ca1eea439e3a9c172800de651608fa0bde9a55d45f905e31beba2 0xe5c16a80403c08819d558249c1d5bd4a6b2c87a6640d2c625c99b05b00cec130200201e066fd721bc8a010415d63149ed461123518295451eb4ba9e9849b160f2a843f1ac3ab020f1a97409871f428c304c937354384c91d61dc7b572c309e412345183a81bd8bce1524abd20fe9b6790159ed78f1894c3a1a50fe8c23cca685 0xb51dbb1f949c8815d9ac6042e9cd8fb2c3d397b4283fa0e2f2c587a3218e6be4eb068626ec19d886099744b00418ac0402e84040f0220a6c02b6aa198c735611bc61904d72b409ec190c867cecf344f5f26be163d8c02c0750100ba078112b02feada2866798471990808824a6f27799a0c80645992c60329e60924614685262 0x814191aa60f0220b40c829805ba50cc12140820c2bdc42d2d8160543343902753f5a5c1937542e4c06da78aab2706c0035122e44270f301006283c0882d1636e5433008e4175bb8c1a83c6e14334714620b28058250891ea6dd43308e240a415520f6efa90d38c81e0246d94338991203409c10828b44a008be30631c220017 0x34b2e1b645ca4446f2978be0ee0b683d5afe4b86d922264b6ed652c5072d542844fb30c06c0c801ca0209f40f0222140cc920caf2c8c133aa55049b2d501ca6b16c01ef02de06af210e3b0e374e70d6536d92fb358c0d574c4a2fc96c15003fe1a7637ee3d438cdc82f59950d83b69132711203409c70bf13321583933755858 0xc18e5263844073a738ac72187e441084ee4149c992fb358c0f5035ea4be48296ded461071f962fe31677e425e2f6a43441eddf4e328f50248991203409c129233d33206961e8c21effa2c814007fa182e8319b0e6b137609b158a1e490c9a181005d1c443bf93ac0218b408c03f0ca58078837833b78c042a6110536f1433288 0x18641ee1a5875b32596aa2e7ecd6374c4a01ea1a3065b5847f026f2929ee6c7898982cc4e1460a012282f296eda04d44a0a6467a6a4a5912962808579ab1676490c9a189bb020c560ba27d1c4141e43441eddf4e3204913224068138252467a6a4a591296280ba79064b58c0f50d12e3630f4e5ed02642f8c65aa18d128022f8 0xd2c5cd81076d3981f916a8732e143440a6d8dd6d0a0556e69028a1b246766e989403d43425c9eb5f064002c63d8602200130619034b1736467cbc2489bb62b0c9a181005d01ee391f92868814dd6d0ae6906c9eb320be306005e6844c123a33d3927247576584fb00b5f04427af0648c778a4a3fdc155863db6c2212e03648cc) (l 0x9c8dd5d9679ec76160ba1687ff8c405dca58fca89440af9d2869bac4cda3aad84e522c9095cbc3b86917c0b68a0d87ab1b0d8c17428789bb27d02689860c4cc80043202704766e7a599712992f9358c4303d52c094078261205709ea84326c3dd967120a30500900f558cd6026a06aece7303d44a086467a628032686179c640 0x82079703b297c74699141ecc3a2a594a03649f3e544785405223c81dd965aa62028bbc53033c5ad0677bd42c737506aac2c041380882d04c2a462144e37aa1990671023048012c836abaacbc42d5005f0c71130c1c9e26640320243d7aaac3dd9b08917220ca580d02183c1383809a46da01531c5f11724750a5b1e7613ed8e4 0x72583df9ac4bca8a0a4979358b6d130802c1dd93447925c199ca8528c10157bb29ac5b6822d93091a44d12e15007774a30407c323c8320e473580f7eb89150a518204cd80aba45fc17c746811183dd83db85c1b00d923cf805411cf0a9faa060c4cc81658cde20ba16a800a45f01925e31caab2cb8917223cd3ef638be2245c8 0x54f2f166401146110aab16b8909f7fa6017d221484d064d96651828320182e44192aae24514fe01b2768072765092a15419294150473e2627cea31132cb4b84d002c5c07b70e883dd83d980c999152da48101c9da6540d97c02a05b21ca6082668101c81c4393c4d3a44266c055fc11c7148776dac4bc9461100c971207101c8 0xe6c5a8b5b80a199061138811864e20f2c281c0031b4030a01050688b1282e2ecd92c1ad63049422314adfa866119a41d5dd8f731314c70066610e8e3501d2c5416740119351528c1819d14c4498c71013c23484952f208b6d60984395d6da4edd460045e907c3767821f40e89cd50aa0393b29a052f00228c4cd06414c5ac880 0x4c119f0881bc802c9a4c5e0c7d500412b979d9acc992d630554354251f4504c220b4130a905300b1aa2d6e1286609109c408c52810817ac2fc0d00fa832bd51b4134018016c98223348872da1c6ec0c97aa1a4b30089c9b015795c75c0c362560d72f01357c9422006067b9ce3001cc541e8dd41aab0b01021926098b4548299 0xe44000bdc37939480203aada30467c221831f543438958e5f4bcd8c4a2cc82219549d9b25ac6fb282ea02017409b1ea1104c0a62d6e228664182462710231ca442258503804a1b68121193531cb306920f40d6b50dd4033b36d0c960e2ac6faa82cb6160201310d8e50882d10a0b5b86a198463144842b4ba8701908e6297e2d 0x315ec10075d7e2446ed3a429884c18580c145d2e1500480150d0a0086454227c071943334a54aa10917664291985d500e7c030850a2b40abcb1830a4e004486218440184205adc550cc4e05408c342b8eb8414c846bf3a2050fca895c91434db1bae4456c2ecb8b91648d2099b5f0380db44d263802a428307905f5409ac1933) (l 0x3ea2420d92301358c860c0c0e9a8c18f689acc84a1e61a3b364b58df9506943540ba16819053428110a9c424964942209820c2300fc040b5b8ea199455212a850b3f24c43115a0e6707cb07c774c873192042b2b20a9c44ce65447f11d75200f614c51595204ed3a409828bc4047d77024f1202a51f98b40abe2b4423a549025 0xf6970404070605c093c60aa2624c95a031b35805667694754b3021d8620b40adeba3e49265133054ec2fc4067c1378745ada26961a5ca29fc0380d1e7f1334f6144513029858e010cce8cdfd50481a3f36494e295abc6a11083147c2056d00333e608ecd92d9358c1a5088fc93291e48a1a20536c6eb9393428155b9a5d97198 0x2aa007b6810c14424a27ab313d6a98a62d60192628ba5c90c04044130e52866090226960850ae6a1d10a0c116a13348947903bbf382d04c0a6e4a866118257213a81f771cb5f59d1ac3929e0520a43d044388e4280619bc6ab109940625c00e74038097f559254ad48310c930f8e0f966410e6b31ea4f513399409cc7d7d3229 0x5d47484bd8e8811493a09b6d60159814105c24bf964ea189d33401ae5d5ae9ac6241cde8e9320814424b6d61da03d6019ffe66e85ac03719361aeea30a8117c4c270a98b414c4e00600389ea7ac19d845b01d00f7358b5d6245314749cc28a96305163eb181bb02a025ec77c968f2a9007b000a53128a8606740a8117bb6b51b 0xb2d22a3cca113bb6b51846caaa2411493a9d86ca1abca8d61c94f029050229274d627602b71b2af44aa21abca80e9cb1a78295345b2095bf49d0229ac4ec056e3650d5e5478bbd100df150132fa05041687ab9871032555a4624296803e9823f74882879c8801182b335849d37425d0228744e62050a5a0a1e700e79c7310c0b 0x338a8d904cea01483aa78a82c9801f1cee4c16bcfcc2244c0cc129910b442a501cec1902771fc7b000ac1901c898e723c557281d599049827c039cc24af15072ed167f1ec28ea9e1cf414091f3eb52d0e889e24c81cfa265bebcd54301403bb5689e1cf4a98b40afc0f58a756d6f6147518099a2702989c56dc2a29c9ec3ca 0x163c3da1cf663d49e812e7a00baeb01b73f1ec296bfc07c49e24c41c060105845205133a559561425514014f61674e7201e68995163da3c5046de5b900a4e7259d616a4f5e969e3e00ccc1cd98f40901b7b03034f048fdc612bff00080434d138138113c08baf3f3010cca844130e7286619048a97a94628970858b683f30894 0xef5f293e0aaa205059885855682e67e620238809fa5c89961702286472af79381682989c0488e3ec60201741104c3a4a19a82e5154c043055887af07bbaab890799242f5aab54c4800f9c1804161b3c697bb102527a899af3f304e54044168298b5ba0a19c04a1c082997885cbfc266402a9700279c9aac2c5a0663e21ca45d2) (l 0x8114324994a8020e43ebb9e40afc0aec3a3dd1a1d166b09e04f41dcc1f6c036ccad8f43a1ddf040411a8609d81819a6a4f4b3a0fb66b00aedcf20fae51514fbe9907d373c815d9ac0e830e7f0a3e77ec3e7a4d5018f8b9254003898627ca8c993a9b3f31218052676d3408995c92999fc2800442b700827f31010282cc2301bd 0x6a4c41f4c1f3d912e9907633b44810e9b0e9773c20b6f6adaaa985c7130a54c9844ff00023a4d102cc5289350a000fec2ca3478270217919f9826e118b4811406f2a00900070393b2a15424a681105a3e98a437106a93346ca60806f950d344ca18edd493a045358056e0513b2f441e28d5aa66ca3897332a5ba82e027e1c313 0xc37e973a2095c3b4991b33f04f03a7b60606ad24c520208bf5e7c02c9f59858d0e4e193042b3aa8f0137138f72950fce46024a604303a18fae40524aa615b143089d5a0b49694c24941f7cf6ac54d81818b458e0451c905404fed543a8d4c1ed59691502a5c094549027680afc1a6dd229810c4f0ad0281f5985ebc1d3ee5d29 0xc8c14d841d898341c30fecf89439264b04e04516b473d630954223a4a19844e18a85c30ab84d959d50954223a4a19801eaf27452d15854813d8e9533aa12fdb884f41f7db01ed57b9683eb5a528a81511e410a1700498759863f1609dd04075780159569025615ec74a815f80c7ba356f21d561d4e029410a405513c03932b43 0x1232542c834b0a55722804a67cae10683cf762048761a1afb3e25028b14db64b58c25505d0261104c0a7098b5ba4a19f5411143878157902ae3ae0947cb00814a8ebf408a261b971c9006640d2c43d8ebb2ccbfa2e73e57080178931d6eb209d29c7230536107671649e7c14026004274a7124f3e0a0 0 0 0) z)
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem replay_checked :
    (checkRange allData 44 0 (BR.at allData 0 0) = true) ∧
    (checkRange allData 59 44 (BR.at allData 27 1008) = true) ∧
    (checkRange allData 31 103 (BR.at allData 55 897) = true) ∧
    (checkRange allData 26 134 (BR.at allData 83 789) = true) ∧
    (checkRange allData 42 160 (BR.at allData 111 204) = true) ∧
    (checkRange allData 37 202 (BR.at allData 139 850) = true) ∧
    (checkRange allData 43 239 (BR.at allData 166 1014) = true) ∧
    (checkRange allData 43 282 (BR.at allData 195 707) = true) ∧
    (checkRange allData 36 325 (BR.at allData 223 903) = true) ∧
    (checkRange allData 41 361 (BR.at allData 251 1021) = true) ∧
    (checkRange allData 43 402 (BR.at allData 272 779) = true) ∧
    (checkRange allData 28 445 (BR.at allData 300 496) = true) ∧
    (checkRange allData 28 473 (BR.at allData 329 78) = true) ∧
    (checkRange allData 41 501 (BR.at allData 355 0) = true) ∧
    (checkRange allData 37 542 (BR.at allData 383 58) = true) ∧
    (checkRange allData 25 579 (BR.at allData 411 855) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 44 0 0 0 h replay_checked.1
  have h := step 59 44 27 1008 h replay_checked.2.1
  have h := step 31 103 55 897 h replay_checked.2.2.1
  have h := step 26 134 83 789 h replay_checked.2.2.2.1
  have h := step 42 160 111 204 h replay_checked.2.2.2.2.1
  have h := step 37 202 139 850 h replay_checked.2.2.2.2.2.1
  have h := step 43 239 166 1014 h replay_checked.2.2.2.2.2.2.1
  have h := step 43 282 195 707 h replay_checked.2.2.2.2.2.2.2.1
  have h := step 36 325 223 903 h replay_checked.2.2.2.2.2.2.2.2.1
  have h := step 41 361 251 1021 h replay_checked.2.2.2.2.2.2.2.2.2.1
  have h := step 43 402 272 779 h replay_checked.2.2.2.2.2.2.2.2.2.2.1
  have h := step 28 445 300 496 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 28 473 329 78 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 41 501 355 0 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 37 542 383 58 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 25 579 411 855 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlast := h 603 (by omega)
  have hzero : multiLits.get 9 603 = 0 := by decide +kernel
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


end OMA.E107H2R1H1R1H2

open OMA.E107H2R1H1R1H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2]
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
