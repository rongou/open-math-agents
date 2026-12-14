import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted from the bitset SubRup + mono5 certified verifier by @bajisci, commit
7414cd75797ba9e3ded0e6921083ce214e8ca907 in bajisci/open-math-agents
(merged in proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1.lean).
Parent reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1 credited to @paulogeyer.

Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2 (g 7 8 10 = true, g 4 5 6 = false).
-/

namespace OMA.E107H2R1H2R1H2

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = true ∧ g 7 8 10 = true ∧ g 4 5 6 = false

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
(n (l 0xa3b26f68fcbde85d08d92a78595b1e268018cde81d04996d789b85d08d64b856a1226af1051423a3b2af67c89aba3f2b793948560049e3129783585d095a4c856ba3726ad6e78bd89d0d594a7856529e1664a8569636f2696b789a08d159d6c789b525e1596c78ab 0x49232172356a3b26b404cdefa3b66ae8fc9de115eaf16d7c9b09337be28735681d0495071235122af78148abc004919c478cef529e1a53a48594e9e16539475685c8d1812356763b36ac478cde93722ac12346741c495a7e89bd414904d294836226af7889adef 0x533bc48adef049e2f21872345b5f26801247881c84d823478c11e37bc128cdea3fab34248abc9321ead29485612337bc01478c92e15a44578bc56de1a93a486908d59f0456abc09233780124cd45c915812348c931d5a2287346569e1a66c79ab5b5e268234cde 0x465209478cdef4f1216e4dc5684a520d53a4759048d1e0278cdea3fa7344569ab93215a8148cde0122af22c45784a5e0d92a78399fa2af40124ce115e3384579ac05337bc028cde012337801256793b62ac234def4a5e0d24c879b11f37bc458abc00533782478bc 0x4a9e0d427cdef22b37bc08cdef63f3af5072315115e6f01234bc4a9e1a41278cd5b5f2ae4c859a22737bd17243500491fc01234704933792947365b9e2b6298456091e3398fcead8a10d5e087124048d1f11723565b6326e3c45784e5e158089abc932166c4569bc 0x5b9f2b6298356091e3bc012cef87091e0148bde8b11e2e1c427808d59fd1978250626af23c45674e91d58248def571e1ac28cdef93b22f529785693715e218725681c48d0289abc93216ae7f8cde41c50d401247c63af2b58ecd9a0491e30459abc08de2f13b485a 0x5b632693c489b5b5e2ae18234793215a42478de091e33c489bde11e2f7a2c437800492f0014def4ede16823567e4e9e1a423567b4e921590612344f11d6c02cdef08d5e302478cd00493bc278cef82104dc4568bc00737bd4b785a931da2c12378c048d1fd9fbcde 0x49e3396e8cad01e3378127cde93b22b53a5869115e33608412711e337c1234cd8f1166e3c456893226ad2978455b632ac12cdef931d5ac28abde5b9e2759ebcad939e334234cef08d19fd8fbcde226f7bd8fceab9b9e6f40124cf86108de184257821048d071423) (l 0x63f36f8248bde81c84d04569ac011e2f117243656de1a4479abc931d66e2a836963f7aac24568c1162f781248ef049e3bc01247e826051c01234f571a2ad19482681d048d06142386108d41478bc5ba36ae4c769b9fa2b364c879a051e338028def8aa115802478c 0x62af023478f92a15e423478e022af795c786a8b211ea2dc47804a2af13b586a4a9215a7fe8cd93fa3340123480048d323c456b4ed216448bdef8f11e2e4c76ab5ba366e071346531e16c018def22af7bc2348cd049159c1248cd45cd15916243508d237a4dc56b 0x931d6ae4f78de52de1662c479a67f36f9afcdbe937166a3c469b82084d001278e529e5595d786b1163378278def048d3bd5b789a82048d01248ce9371e2c4578cf93715a64b756893de3392a7846465e08d6e7d9b41848d6071356418904e4c857a08d23be081347 0x8a60d1c18adef4f1256d9fcebd93a2b358fcdab9fe2b796f78de4689cd8012cdf89d115a6e7abd5b9f2760841258b1166e2c43671159f3907241508d22f12a47364a55cd92947358f122ac478bce4ed256a3c479b93e337812348f93f2f781234cf41c48da4dc89a 0x49e3c247abc93715a8012cde0491fbc124cef0226f7a4e87bd115a33812347e9b9e3340127ce0049fbe8fe9ab0049ef13c586b05237bc1234ce4a4dd5a05412341c8d590714564651c944567bc4f531a61982361159fbc4589ab04937bc1278cf05e37be6f7cde 0x571e2ad5c789b531e1a818cdef4ada4e98fde9a5b9e33408acde8aa11e424567c4649cda4e89bd115e3bc0234ef1166f7a6f78ce08d23381478cd4e921e63b45674ed1d681278de4a9e0da6f78de9371e699ecdab04a37bd3c486b8aa11a428acde004a334013478 0x4b5ace98fce9a46090d62c456845c94da2c435804a2f7a4e768c08d1f3801478e122b378024cde8b122ac01248f08d19f9297846826049d2a4859115a6b61a8234115e37a4fd78c93b5e323b456a92e1e68478bcf866115919472656da26a2c735605f37bc0178cd 0x9e2f12a48368f11e6847bcef05226ae3b45694a9e15a4cb5681159f364f7cde87709e023467c05e33bd5c689b009f7bd1a78259361eb24dc7ab00523353c4a5b4f1e96e2a83568a60d1818abde0491e3a4d856a82084de2a8347004b7bc08adef091e6f02456bc) (l 0x4ed226a4d768c08de3364f768c6bef3794d7c5a0915a2e0a8147535f1a42347bc87209ad6e8cbd4f121a80128ef4ed1d653a47698b211ac28adef832049c247cde4649cd607213593b22759fdeab536f22507241393b1e342378ce0049238024def009e3362c748b 0x535f1591947369b9e2f64e78bd09e2f793b58694a920e64c857b4a9e1164e8abd05e3378048bde011e3392a7849531a16c01248d536f22a1c23474e9255a0841358f11eac458def048d37c048def5ba32763b459a464dc9517352601f37bd19782641c90d56d8b9a 0xa3f26f55e68bd93dda38024cef82a04914b685a4691c9812367c4a921a53c795b0048d3801236793b1e2e3c45ab52de1a445cdef8b1cd182347cf5b9f6ac23567d08d1f795d6c9b92e159e2c846a4ed21590912359fa273489acde531e96d3d786b464a0d802478f 0x11e33e1c437881c48da3b456863af66a7fcbde8b10d5d4dbc56a3f2af96fcdbe9bde3354c786b8ae0d692a79355b5e2721982478b111e13a785608e2af21c827a86a09e61a826941c4d5a1c23484f1e16c0128ce004d230238cde062b3794c795b82a049e4d859a 0x4b1a8ec0135678b11ead4dbc59051f37a2c837b468a0da1a823586608d424578c0091e393c489a8aa0d268fdace9f626b22c879a091e6b0289bde00496300178ce051e3be7ec8bd08d1f362c749b87211e814568c871099e1a847993e2b7a4d879c8610d5d394857 0x82a11e63f478e425204a3e48cd8f91e324fe7cd8ea15a40278ce4f1196d6dbc9a8b1cd2107142586a115a3c459a8f51e692a38694ade16812348e87211e61c45784ade0ea1c4258931d62d3b7859115a336287456935d5b012378d9bdeb7a6d79ac531e1a54d7c6a 0x93a1eb56d78ac4f1a96e2c847b049237812478f6bf3af40234788b21e6c0128de826091e2c849a8b211e61c4367a3b26ad1927560491f38127cef9ffa338189bde115ef38078cef4a5215e2b436741c50d92a483593b1e753c48ab93f9e326e7acd571e2684568de 0x93215e41478cf04a26b012367b04922f26f78bc1e2f3bc78bdef048d1ec0178bc9ff23792a4639939d5b02347ef5ba32ad5e8d9b048d1f53d485a469e0994d786a8ae0d5a2c84694f531aa4d857a8b611f22d846a41cd0562c74785b9e2722c83478aa0d661c826a) (l 0x4f1626a2b45688b115ae074135465208e4e879d469e08d3b4a595bf3af4147cef005f37a4e76cd008d338012578011e37a08423700491f40124df0049f7e0981244ed196a0c712408d19ee198234821055c1479ac831048e4ed78b048d22e3b469a4ede5692a4936 0x9fe27792d693b4ede9662c836a4f51d6c247cef00626b22c83494248c561a82479fa26b6082347464a15a1c237893615ad1947358b2126c01278d820851d4c9a5b52e695a2c87ab8b711e919243508de6b24e76bd4ad18ea4cb59a5362d6a6e78bc52da1663b479a 0x82611580478cd8f51e324d769c226af396d7b9a93f1e2e1c847b4ed65a96d7c8b93715e66f7bce04959f16fbcde93de2f21c72348b70de13c685b935d5a15c689a93de33423467d531e16a1c827b87209e42489ab87209a52c693b87609a8456acd93715ea2c837a 0x8b1166a084257115a2f92a57395bf36ae187246116b3796e8bad08de378457cde011e3be3e457800523382378cf00493790978124b52d58078def932de6a2c469b8b20de402348c09ef3bc01247b4b531a40127cf08da6f109142386a11a402348d9361e6a0c4125 0x4ade4d52c793b8aa0d1a2c845b4b5a8ed1a28698aa0de401378c4f5e96e1c2567820491d1937568bb1234278cdf52de55823478d8b61e722d849a82a091d4b7a56424904e297456052f3be4e76bc5363168124bce63efab4078bce93ade313d8b5a4ace1a4247bce 0x522f24cb5784ed5e69195726871095d2a473981c48d412578c4ed5daa4dc57b1159f3e2b7356a3eeb784568cf937159d3c589b4b158ee4d758c4f121694d6c5a5be33782479ab8b20d6e0c23484f5326a0c21340051e3d3c786b535f1659facde4188c562c83ab 0x83108e02348cf8b10d2e2b7346091a2f22c768b8b71e2c12358c4655c8d194827a3f26fa2d837a5be36fa4fc78d93f5f39081423464dc9a198256a3f6afa0c412841cd4480123788fd337a3d456809e2f3c12567b4a8dd660c123493f237812349c4f121a56f8bde 0x861d158278bce8f922f4489bce4f5ed6909251341c8c5a0842354a91cd507251383109622b436800495f13c5a6b4f5e56e2c479b9b9e6b62c745b535e16e8feabd576326c4589ac005f3bd5d789b8b51e324c85678b10de92d4c5601e337c2368cd0049f34234bce) (l 0x5f7bd2c685b8b20d5a19834608d237d3a48574f5226801478d00923352d7c4581c85593c4a6b468a158124abc42490d62c836b5367159192456091e37c2479ad832091c248cef8708da24e769c115af7801347c009f37a087134009337e4ec7ad939e2f0078bde 0x8f515e23c49ab8fd237801234d4b161ae3d458c9371e323c468b008d33d5d7c9a8710d621c4235049233c14568b9371e6e0c1248575f26d2b593a5baf2b53b589a535f1a13d4c5905e2f3d3d4c569bdef78027cef0491a3218723593ddb3a1c7256571aa6d2a7834 0x87211a92a5869048d2b22c746800492b02369ac08d1a356e8c9b93626ae2c746b831c4980278cf52da56a4fc7de051eaf21a8236115e7356f8cbe85cc9596e7c9b87509e90714268a915a62d479a4b0dd6e2d837987509e13d589a048d5e208435783211e40489ab 0x51e6f11a472563ef2b4458ade429e0492b4856576f1a93b78691226b78457bde8b215e62b8369115eb793c58ab81d04da2c458b8b51669091824091b3780178ef008d23a1c4268122af393d685b8b91f3509182300523be2c439a051e37a3e478d57631ad2c4859 0x46891599eacbd535b1662a84598ba11f62ec47d63f3a6d6f8ebd4ade8d92dab390491e352d9a3b0491f7a7f89ce424d0555d786a575e26827abde424a04d5c786942450d402478d8b212ae8ecabc4691cd8239abc871c9ac178bce939e6f62c73585bf7aae4ec7bd 0x49337d8fcdae4ada0e56fbdae9ff22f53b569a86dc9596e7cab005e33e0c134700d1f7d1a7829575a26d4d685a8b5cda0178cdf81c8d192b7a394ada8e54c695b8b20d692d795b049e6f12c9a3b8748d222dc89a46520da2ed48c82a09e56e78bc08d2af13d4b59 0x42520d60981238fd1e300123570048d2e1d42688f5159d5e8dab87509613c48594b1a56e1dc47863ef6ba4fc7bd5bdf3793d4c684f5f1a61c4237008d3363b489a008d23d3d4c7a832051d2b596a86d099d2b786a8b1ceac147bcf536f1e92b793a4ad5da823568b 0x91a3354c685a464a0de0c41274ad21660c812408d337e2dc479536f1e62c73684b5b126087126468dc98457cef4f521e51948358f11a692c7a5b41c4c9a1d48ab4a8dda63a456993e27792c576b8f515f01479ad93f633a4ed59b0048d660a84568ad22692c3869) (l 0x535ed694d9b5a08de6f22c45ab4a95cda4c86ab82604960871254ede1a92c7a3b4ad24d8456cde09159f80278ef81c8d58178bde46de0953b4a5687211ad6f8cbd8b923356f7ecd08da3382468ce8b91e313d695b9b9e6b24fe8ab576b1ae4e85bd4b0e26c459cde 0x535e9581289bd535f26e2c839a52de964014cdf92e16681279ac86d09e01247cd46d18a60871464e9a5596fcead535e1653b4869051ef392b473a4695c992d7b3a871096e3c457b8f91ef23e47bd4b121695d8c6a0051fbd2c48ab00492f93d785a52de1aa2c8569 0xa3f66f824578d4689d652d7c464b5f1251a37598b20d291a24599fe2b392b7a454f6ad662b84594b5ace62c83460915a353d7a6b468a0dd3c9a5b93b15a11a273546c9cda2e87bd08d5af0456ade42848d609813553a71b54d9c5b464a0d4247ade85c9159192436 0x575f1a53b685a4a560d812368b0052f3e1b4268051f37c127bcf4ad58e96e8d9a115a2fe1c72689bde7795d6cab4f53168127abc5bdfaae4ed567009f37c126abc4a914e66f7ace4b160ee1d72588b711a8247bcf8ae11694d796a08de6b4457acd004d234247cdf 0x4244c953d4a7c8f115a92a487993b55e012578d04de3351947238f51669093512571e5ae3d468c8f515b12c5a6b8751e324f79ce05e2fbe3d469c8f11aad2c596b932d59e1c478b8f1162e1982374a9e55a4f87bc4ada56a1c8234048d2fe1c8259115ef3e1c4478 0x91a6f24e879c8b1226a3c489a008d2f00124bf8add1a14d6c9b53631a94d8c9b09ef7bc078bcf83084dd4d7b698b20da54c78ab52de5693b486a93e1eb11a482686a095a1c435982048dd6e789b8750a690814278f51eb21d827a82a04de1a836905166b5091523 0x923bd2b4a354ed255a1c427a85d0d592d685b531a2692c489b4b0e1ac0278de5bdfaf54d685b939da34047cde8b91a363e457d4b55dad5d9c6b4b0e1e8479bde4b561aa3e458d1166b3a0a82344a520de098234424a0d12a38598b50de22e746c8b5cd2024567d 0x8708e2c235abc8b91ef609813493a27354d695b0092f380127de535e56d1b375967f3ab608112400923390724164a960d96f7dbe8b115aa2c438b4ad20e92d4b594f165ac13578e8b522b22d4578115a735197824575a2ad4d689c4b5e4ed2b483646d1c9812567e) (l 0x8b1cd2d6e8b9d009ef396f7ebc8adcd215d8b9a4f5196d3c459b8b1d1614d8c5b0da6af12d7a3b4ad5ce91b372987212ad0a1423536b15a1c427b4b66ce92c693a83109e15d7c6b8b916315e8c9d5762da82358bc092f3be1b2367004af3a6e7abc93b15e22ec78d 0x91aaf11b283693b15ae2ec4788720aae1c829a9fe2b367e89ac531e9ae1a8249009e6ba1c247b87092693c4a9b82a04d27e89bc8bb5e714dab598bb1eb62cb4788b7115a0c21488b71eac0289bc0926af22dc79b4b5e1ad2d7869006f3be4e758c005ef381234be 0x8748de14d7c6b5bde2b22d849c8b612b22d834a8b60da94ead6b08deb354d7a6b53a75ae2d83494b1e9164d85ac536b16d3d4a5b8ba12b42347ac8ea11e54c7a59535ed662e84bd46c915a2c834b08deaf10a23155b9e2b14d6a5b4f5a96d3d785b8708de91a2839 0x93ddaf12b685a4ad5a6a2d43675bf3aad6f7dab9ff63396ecdab4b1a0ee4f76cd81c88d1294635048df3445acef875c9a14c7859049e37d2c5a3b52de15a2b83595bde2f22dc4698b611a61d829a049f37c1247ad8b611e93d486a8bb51f24dc6ab4251c4e0c2478 0x8f51e712d3c690115e30047bcf93ed62e3d45ac931e6ae3d459c009ef3c14567b4f521a61c423883104e1071325005233d1a49254acdd6a1c846993ede301378bc4f52de52b789a83105610715234f571a93d5c7a08d66ae1d827987711e414578c87709a55d6c9a 0x4a9e4d21c849a8720e692b7a5911633bd2c795b05233be3e459c52de2698fceae0495a321a83590051eb41237ad468dca61a83794a8d5a64ed58c8750e693c786a11e6b361d457804966b61c479a4245c8c48abef011f37d2d5c784b4f1ea0c4358115e6b401238c 0x8f916324ed79a8b51a3207415683211ea2d746c8748da22ed78c85c88da2d749c464a0d02379cd4b5f1a52b486983211ed2d4c6a9371a68469abc83208d14d8b9a8b711a22dc46b8bb1e2c1479ab8b711ed2b68594b5ed268fc9ae4e5e11a4b75698ae11a60c8279 0x9b9e7352c4a5b4a9215e1c836b4b1216e0a8125579e2f64e87ac4b5e96d5e6cad8f91a324fc78e8f91a354c6a9b4b129ac047cef4b0e1aa2e748d4f5216e2e468c4b0e2ae3e479d4245c961c479b8710de63e47ad872126d2c3a9b82a048e3e4acd4b0e1655c7a9b) (l 0x8b915e22c839b4f55dae2e457d8b115e801346757de379182437420904d3a57694b5726909571283115e001259c4e961e52c469b4689ce62d437946895a62d45ac4f15dad2b58394b531695d78694b571a62d459c8ad0d612d4c594b521652d485a8b50d624d869c 0x922b78047bce46c98e62e76bd8bb13353d475a4ed15696e7c8d08e26ac2469ce93a1ef23e469c8ad1e692c387b8ee15a91948378b90de19fcdab11e7378238bde8b10e6c234bde4f5256d2a794646c91a42379de115e7793d4b5a08def7a3c849b9fe2f380234ac 0x535a568127ace428548e1c45ab4f161aa3e45bd4b56da92d596b8f916752d7b5a4b530ee1c829b4ad64da1c42ab8710a68479ade4249c4c045abc4b122693d586b8b916368fe9bd1166b7804bcef116f3be4ec59d009233c2358ce00922f0012bcf86c8da11b249a 0x536f1aa2e749d04af3bc2369ab5befab67fc8be86c8d1e2cb56708da2f27fb8ce004afbe1b25688b9d2327fe8bc5bef2b55fbcde4ed166a2b7458004d1ed2d7b458b5d1712d6a3957aae741269ac8b9d1b55e8cad93f1ef96e7b9d93f9ef24fb7ce932da680137ce 0x46890d4027abc8a9d1591a483609e6af12c493a4a91de61cb278979e6f4145abc4b558ee4e758d4b560ee1c725882c48d01459bc939d6716f7e8c115a738014bce8710a2d2d8b3a0526af12d8b5a871ca2e4f7bce049a6f12d693a46cd1654dbc9a821c8d26e8abc 0x5b9e2690a3415468dd594eac6d4f6ad590a2356536ada56f789d9fa2af10a28154689d594c7a69091eaf8236abc091eb382469ac8708dad3b6a5987092ad0a143542890d64e85cd531e9594d9a5b08d26b024acef87491e0279acd04d5e361d249a004d5e023578d 0x531a56a1d259a8748de82469ad091eb361c25784695cda4dc5ab1e6b3be1d248c08d26b54d9c6b9fe2af20a812682a05594b6a5953ab66d2d7a45531a96d6f789a8b60e6a7f89cd424a0542347ad468d164237ade535e96d2c7a4b4ade8d14e6abd5bde2b99faebd 0x4f571a11958264f571a53d5c7987709a21c7368831c9a14d7869830492c124bcf8ad0e690b129a04919ec12357c86dc9613d4c58005ef3e2dc3ab8b70da812568d005f37d2c6a5b935dab24d75ac41c48d13c685a5b9f6722c8456872091d2a794541890d61d8269))
(n (l 0x4b4e2695c7a6b8fd15e13c48794b4f1592d38794b4f1612d387a4b4e1aa3f47bc4b4f1a089abcf53b366e1872364f5f1593d4b694a4e1591938268f115a53d7c59575f1aa1c837983205251a37254f531ee1b823487711a53d4b564ad61e8456abf87209252a7936 0x4f5e1a93c796b87611a95c69aba3b66b19eabbc049a6b4147acd4a91da53b78564b2696c12578f115f37d6c7a9b86a08de1d847a8f515ea1d425a048d6353c786987516693d4a56048d2352c786b1166b352d3c9a424dc4a0c43784b4f1a92a38568fd1f340459ad 0x226afbd2d4b694b121a4234bcf8708d2c2468bf535b2694d8c694eda5680137bc4f5eda62dc48b8b70d214e8d6a4b1e12a7f89bc8ae0d262b8346535f2692d7c4a04daaf13d476a4f631a91a582687711e93e7c9b4f572693d586a8760de4149def4f525aa1d836a 0x8de37e2d439a8b91e722d469c8720daa1dc39a83051e21dc49a4251c8e1dc36a468e09a0c41788b70de94ecd7911a77bc246acd0a2afbe2d436893e1f364e86ac8b50dea2d47ac4b5326a4fc6de8b5d2314d689b936159d4e8dab53a366c249cef08da7362d849b 0x8de3be3f47ce4a8dd5a3e47cd8f915a23e45675bdfa350a3512576ada63c856a8f916b52d5a6b871096a1c48ab4b55e6e3c457a115eb392c5769048d37a4ed8cd048de381237de46d24960a81494648d5a0843568f926b12c389a04d5f381378de00523792d586b 0x5237d2c493b5bdf6324d759c4f16a6e0a82494b1626d2c4a56116af790a18244b5ece52b4a394ad1ce60a83590e2b3792b4a364ad1cd91b37254f129ed3c4a564b128dd3d7c5b93a1f340237ce939eaf63c87ab051aaf21c43ab4284c963e456c08df37a2e47ad 0x4b571a801258d4b5626a2d458c8b515b22d45684b5226a2d457a8aa15e52d4a568b50d6a2d457c8b915f24ed57c4ad5ce12d58694b531ea2c4569004927001257b536f1e12d5c684b5f1592d8c594b5f1654dbc684b53162081357465215a4ed89b062afbc48acef 0x8b91e752c786a8b61ead1a593697226ae09824683204de2b43798ba1276098137832092424bdef46ce1a52b7956870926e2c859b428904c2479de8a60d5d4dbc5a8720ded3d9b5a46c91651b28594289c4e1c834a8b916b53d5a6b428944d2b4a5609226f11a3869) (l 0x8ad0de20b213400af3be2ec79a0092f3e2cb568535ed5824567f4ad29e24cb56a821c9192b4839939e6f22e456c4ad25691b35695766da92b385a86d1e695b796a8b91ef11b275946c9ce62c857b8b916f53d5b6a46c95a62e459d4f565ae2c49ab42520951a4723 0x871166a1c459b46d20993c58694b1e4e802578e86d09a61b435986d09652b356a4ad5e6a1c439b8b226ad2b796a8710a6e2c859a8a915e52c589a4b162ac01235800495f84578bd4b161a80456ab4b161a52b583693f9e362e759c82d04962b4357936d5a91b2468 0x63af27434bcef8b70da64ec5694f5e5693d7a59936da6a2cb3488ad1a691b37568f91af23f4bce82d048c0123490048d29052312051ef7a1983564ed25a93b69560491ef13d796b4f125aa1c83ab535e5ac1279df531e56814578e062af3824579b8ae0d28018bde 0x8b9d2714c68ab8b9e3353d495a425e0d64e79ada3fa6b64e76ad005ef7a2eb78c8b2d1a02468be08d1a2e2ec46b4ed1a6a2eb46c08d1efd4e8c9d049ef392d6c458b5cd615fcdbe8b5d1615fcdab8bb11b62e745c57f3af54d8cab004d9f001367e08d1a302368de 0xd5a3012368c93ada324eb56c0052fbe1b745886dcd621b42584b5e16a1b42578ed15e21b42354b5e0e92d683a049a2f01268ce051a6f01238bc939da762c79ab8b1ce2e0b712401ef3be2e469c8710d1d6fbdde09e2f7c23468e08da73a2e74bc939e7359fceab 0x515a6a2ec78c4b1a0e9aecdbc04966b22b436a82c49212d793a8710d2d2d7a395baae764ec7ab93dd6396f8e9b4f962b24e756893f9e2e2d458b051633a2c75684b5a0ee4ec56d939d5b61c423905166b24e75bd4ad14e80147bf0051f3c0368bc86dc8d017bcef 0x1456ab048d66c14569b4ed21e52b36794ad1ce01248bf8b10eae6f79be87709ea2d456993b55a55d8c6993b15f64ec79b 0) z z z z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x124478e9abc478d356701784578356a237859ab2359578c468c3456356b47895bcd568935796abd8acd8ade678c56ab2346456a0123478b12359abdbcef78ce6bcd0478abcd8abc48ac278c569b4678cdef48bc78cd127878bc124735699bcd8bcd69ab235623478cde569a489a147848cd45682348bcde456924781234478c 0x1569357a0248289a3578047c478f48cf25796acd28cd69bd47cd256a679a0135247c347989cd467e2569378c89de89bd2369234539ab8bce235b28bc678d2379abde59ad347828ac369a235a178c48ab3459248c02782358489b2367234c345a78bd01348cef478a8ace124869ad2357125748ce467c34676abc12451237678b 0x359a68bc457c567c69ac2459bdef7acd13461367479a012778ef48ef189c148c24bc567a347c48bd239a246714572578017c68ce79ab89bc469a134513471267089c78cf8bde369b034501484cde689b7cde26798abd245aacde348c289b56bd6abe189a679b13569ade5679278b2789467f345b56ad5abd236b589a8def68bd 0x89be269a47bc14bc468b237a239b1246127c245b4bcd8adf69be3457456b0569569d1236bcdf79ac247a568b27ce78de4cef013789ce4acd58cd48de137925898abe236a479c147c7cef467d56de56cd56ac3bcd36ab089a1456259a245668cd234b348d78df24791256013602350145027c469b3789468d59ac458c49cd489c 0x59bd259b257a34898aef27de278e234a457b18ac69ae57ad68de78ab356847cf246846ab278d7abd18bc247b279b9bde279a28de156b39ad025724cd47ce578b0125adef12599abf157935ab13591348269b34cd48df246b08ac67ad347a1578248b27cd47ac58bd359b679d2349024c7bcd078c9acd589c36799abe256b578d 0x348b168b18ab26ab25ab348a157a34ac37cd378d1589679e127d346a1479026725672568567838ac148d248d14cd127938cd378b68be349c3469149c014c267817bc46ad568a49ac379a79cd03468bef134947ab79ad6ade356d236d457e568c3abd5abe469d5abc5acd24894bef4bce2bce12bc9bce129a234e58ac35890247 0x3562cde369c0147689c128b0359459b237b67cd56be59be238b368b135a358a126a567e1689368969bc57bc579c1249139a179a147a58bc 0) z z z z z z z)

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


private def initPktList : List Nat := [0x4567, 0x6789, 0x678a]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs


private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) true) fun s =>
  bindOpt (addLit s (tri 5 6 7) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) false) fun s =>
  bindOpt (addLit s (tri 2 3 4) false) fun s =>
  bindOpt (addLit s (tri 11 12 13) true) fun s =>
  bindOpt (addLit s (tri 7 8 10) true) fun s =>
  bindOpt (addLit s (tri 4 5 6) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 6 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x89ca486301c34c0e802 0x14245f548038220d347a18c2c8a528c804b6c60 0x6dc519aec5e 0x4c57f114528dc19e80401833 0x222a8428c89c31aaa0b211052a0101c6c86996c 0x2d2a724216560ac6 0x8f4318a12360380e802 0x3e72c2201d01c3388da0114a18cd09b2) (l 0xc8063a3d2646e0221b03ec0380fac0 0x8dc6114a110070030b2800e5b8f 0x8d43188340118410975 0x1eb05a0b203630b8b 0x11840f8d34001648db8e01c29431805 0x119b8701c2eca49460065d0698a144d1842204d 0x1184ba00e5a6d6c2c91b1a61105280371c18c199b8 0x3991ea230b445c6780384a16426033) (l 0x15138b5370030a19f6 0x118169a3b2926e05a94614a1642201e 0x8c10951023b08831ca4946008294072d3006164dc032 0x11821eac119e0cc5294928c16401ad2 0x2c114a5d5c685b 0xa30a58c0164dc1f7 0x11816080f14a16538175 0x6e00371e0ccfb1b81425185d85a) (l 0x8c0c801e12446a5a566222 0x46014a164dc146 0xc1a40c813044 0xdc05a14a16630175 0x1642d0a58c06e001833 0x28e020229170b2169b9ad6 0x6e02c85a14b18001b8d 0x598c06e05285a) (l 0x46014a6e02c802 0xb01900c51a4018261098c046d1e9f6 0x21246d698d225c00dc79f7 0x1c68a547a348fd00301c490a385b0a718022a3a 0x22601cc80923d6006348a39b88c0e346e1a0 0xe34019fa3704c80705b14a34967044 0x37016452c60 0x16e30925) (l 0x5d2308e670e34c60a7b 0x8c2f59420dc4fc7e89200e106800dc00608ae38019f6 0x5914a00cdc05b 0x38e5a65c06980308818c2c91b14a6e1ad974 0x20d698211bc33c7546140000d1a975 0x1a6100dc00314a164222d7 0x46128c164a48dd 0x2000314a164dc0d3) (l 0x714b291ea01342164690a501c1102b11b 0xa5006164dc040 0xdc00314a165c7201 0x11850005a4660fc0f285006165b6804 0x23085a08a164dc146 0x23083c1062840600558221152a84 0x14a164dc003 0x168010a523616630b8b) (l 0x8c20082d38e14a1642291b 0xa500416630b8e 0x6c1b923480013a3d 0x20f4007d8bd1b92347d07e8d8310008a300e 0x7d1c7c6114a1642d00f 0xa58c20082ca01 0x8c20082c8a5 0xfa2001480096b147))
(n (l 0x518452200 0x2309fe6bab5969a7433c8048680905e338d0a1f0b600861b86 0xa1404c61370f0955b87 0x5b1a00080984c 0x265691908c2f09c689a 0x461004164a39b8 0xa3ad20051842c8a0 0x201373184a3ad3) (l 0x5080237264ca4b8e 0x9ae3d602011483f4f80a100518468146 0xa171eb48dcc61004e28109ec 0x2951baaac312ca 0x230b8f718398d6aab4027ecd9b8809a648f394604200965044 0x42e28dcc6171eb48010a1 0x5a1114c98a5088aac198d2 0xa540208404c25) (l 0x19301208452a39 0xdc802715185c7821 0x31c7204681b402008d9862 0xb286295e013185c6a91 0x2901d464d1c8563f66340d8078c2579c6c1c 0x461012805331cc14a114c8842 0x242c02054e6e4a28c3 0x11860741c578114af042) (l 0x8c3091c780a13e08100a930126e467192 0x38f3d8804690d1012126309cd 0x46171e008dcb8a 0x8dcc6147264dc5947 0x1185c79930128e4010d2 0x1264d1c803 0x8c2024c9a39 0x8c2024c9b8b) (l 0x1b8f01318500a83 0x2630993 0x602569a01 0x3013184dc8d2 0x46101200cdcb8e 0x602500821 0x3013184dca01 0x7184049b9) (l 0x1698090071848bb8f 0x11e8d301200cd0147 0x293184a30df 0x1318401a00 0x5a47b404b593e000cdc38e 0x40202401c25 0x13184018d2 0x9007185c7947) (l 0x118404803 0x402e3869947 0x2308d3012e38dc201 0x1185b7b5d0368d4f80a70c6024baa85 0x11842c14928c06c69843 0x461048aad1a8d81b437846021004dfc478cd4006e053852 0x90b80ea19e0846680201f1853fb7f 0x1700420251d8cd1d42961291b19f184d1b8b) (l 0x461012e38dc0d3 0x8c21456ba7e0828f5199a007e4c82d2d128e15dc3852 0x11841038e7ac51c692d118a3442d1490ae02429b8b 0x1184a39eb5a202467b8b 0x11855384d00e5951980914ab5c92885 0x16088418a02513945 0x3da2940db5971c6e100843 0x4611b0024dc02f71ce2810052))
(n (l 0x1185c72260a6025000200b431466165 0x1175aca2740250568862 0x8c2025c71b8 0x146372e38422d2 0x35c1d4280a32d33248cc048a5402008d001a 0x8c2e3804a01 0x54a0284f91970f18403835 0x13185c7020) (l 0x2630b8e 0x4610420251e885 0x295c785a3e518405857 0x4610420251ead3 0x8045e02101318566146 0x2d00888f44fa0104202960807 0x4d100809014084a3856 0x118404821) (l 0x90411842b200 0x8d0090411851e856 0xb4e3c01192041185b923c 0x26e3d1e98c4000805285a0af1845e044 0x8c26e0010a4 0x714b41089f229000c8184d 0x1b880001b8f37318452a3d 0x800a20dc8c2e3c2297e0066e4868a5) (l 0x5708ae3cdc80318f18486a00 0x3528c8ed008d28c228402b8d 0x15285b2fc166308031a43451db8d 0x44570c038d8abd21a20cf3a011a200da084d 0x6a1428b8f40264c690d10b71855e8a1 0x46188ad1c86a85402af42c91a3623a82d8571a200c269ed 0x230a930a2af56820132616c6938f0065194284c 0x2a53268e5c68032fc3a82c8d25a11842d8d1) (l 0xc9ac00a2e3487969402b42308d2006518680a1 0x18a5a40184501023dc79b903518486857 0xc997f4711862fb8b 0xdcb8f18a00cc98a51a5184a4a38 0x11452a370b26e5c790d007184a2200 0x11c85918ee30229b90064345286371f1851b8d3 0x5290d18e6e4a300e006021c78450c7184262ab 0xa30450b47e913aaa) (l 0x18a00c868450c6068041b98c223cb4b8f 0x4617141dc072333726c8ba1192902ec732d514a59dc405b 0x4610823481f853714469c716714a6e56980e 0x4615a68ccb3bc200603d42b87 0x5d8bc1a48ec0983b28c00d68b5a 0x38e28c59d0090f57e6e48d0d20067b007386 0x23080f5a64951da33006294042d72ce34947885 0x230b5b5a60ed009a100610450a75) (l 0x1185adad350621519a01076104d08d00065a53f9b2 0x70c0396996906a00dada334026e141a7e 0x4618268cdae84144ee1842a01342340070032ceb4cdc35b 0x4613425110096771c2140180e28e6e020b86 0x23096757ed740728571c6e01db87 0x1184a22012ce00cdc14771c038208a0 0x230b8f076d741f91a28e51168386 0x2bf2880ec6814707ed748d201007185c78a1) (l 0x20b390d0061140d01e371184628d2 0x118422b8a1a66e06d933 0x10461 0x5826e113a012ea6800d8a501231c101fb10802c53284 0x18e681b90a5402b04cfb8d 0x222b875a4b05138202ea06c6380719a234d00a5004184058c4 0x1c7acb5721880d9fd0260094001e 0xe3ca4803108b04291cd))
(n (l 0x1a7180dc386 0x1b81a608042201 0x1608201a6210dc003 0x71a41190007254524a192c1021680d9690a60816babf 0x1c7b8d5a668003a675822940984403630ccd2be 0xdc02058221069853 0xd31080811a9fa 0x108080dc0d3) (l 0x1009323f600dc7ad3 0x994334000d908d0 0x2304450860d4079ed5a4294d0b8700659c4ab8c 0x44571a0d4079ed006684f82bf 0x4603427c026ad206a59d4138c 0x22f22758251d90c43 0x2302c108659c6280837018c420d20067ed008a2 0x200066e0421fb) (l 0x201086e0019a0 0x37008042003 0xd09ed71eafc2181b 0x201086e0d0b8c 0x1c7b8d19c4680d9473700255e8a534211403ab9 0x201086e0d08a5 0x71a8f4010a434208082200 0x6e010084) (l 0xd00a53700810038c 0x71ee34170bc5ae1605284525400d5fb1a 0x2c1370080529a0 0xe358d21c2546b81a821006348c0058 0x45771ee340985b2e4114530c45ae00c87827 0x38f342e356b803 0x460336e3c961410b08dc52802264b04690448aee35698b5 0x6e05d8a0) (l 0x2c1340008dc020 0x71e87969a3b19e090750cd1bc084960a546a00990809 0x16bb8f 0x2c2d7004521000a6 0x714dbd1ea353646e42205801e0d431083 0x2d519831c2ca8537203c6235b4e83f608b6e 0x230bc670e83d6a9460ee16d3fa0b 0x8c2f196084b6e84313a09a47a3f5b7b5c) (l 0x4020096b9b9 0x23099a0162950082f096dd01a9a170c03c4ab6f 0x96ba01 0x46101ec84308a7 0x16b802 0x5215f9b214e6e410b86 0x301f184dc845 0x110dc80f04200dc32d3) (l 0x46171eb40622392b8510078a503400cc9a91 0x118463b8f0c6aad68145 0x46171e6cd6904444e398ae082556e20530031a603ca201a 0x11861538f3948e40199308810d68175 0x8c264c1aa013ae26cae00314ae180db8f 0x1b900603e30b86 0x301f184dc8a4 0x17f85600c0d861) (l 0x1b900603e30b8f 0x603e309b9 0x1b788401e7c16880346a18431171 0xb044100f00610d1091b 0x2b98ba10c1080f0067fd428a5 0x8201eb4c019cb 0x2686811e8a500606c69947 0x718407b8e))
(n (l 0x301e10a308a4 0xf8c200c0da01 0x71840781b 0x2c1fa0426e16b146 0x4c02c1a010451c0280c 0x1a4006e001c61 0x6110dc020 0x23038723600c2201a37029407883) (l 0x11547a188d907e010728539f609851c0d2c0 0x23001a0880844100f40000d1e947 0x2e2dbd698613f67c03100310803dc2ab9 0x1a4006e00180f 0x2302d60426e0fd146 0x40000c0d1b8 0x11802c2232ce495001b908020c22a3d 0x87b8d14aafcd885b) (l 0x6e0aadeb2372348e99038b 0x8ae62001b8d33e0395a8c1 0x8c0519001fa3f0284638a501c18c868450b243c01a3c 0xe3dc4ad356e59cb484110a164730032902941f9f7 0x9416c0f10e 0x10046001c6e4018a4 0x1002be18a114109f6 0x3f0800fd18c3721642200301d1803191b) (l 0x38d3731800180e4007e01085b 0xe3c2201a04229401b8d01c8002d11a 0x71aad402882314038d08cb 0x1fa08a1695f1a0 0x23080e37200d00058 0x46140000cdc8a53f40380f044 0x1f4006e4509b201c00dc7045 0x511001f6314518028030a81f95f0d2) (l 0xc0d200 0x26801b6f402e3c4180f 0x38d008804a30d257e00c520a1 0x69c68211a400c02146 0x100947088e3401abf 0x55651c4dabc 0x64c221476dce342daab 0x1a2118867ca3844148e341336e) (l 0x38d40251c5280314011110b6f 0x14ac84e589b01e00e21ab9 0xa3a01188e34220a006a00c52992 0x28e2802101a 0xe342202100651d008a0 0x64ca38d3 0x1e805c684400651c10993 0x111c69470068041080f) (l 0x19301c2940fa39 0x1fe71a80407147716110508a4 0x4401c51c2c0a6 0x15f38a006b485094771a111b70a4 0x10844006805c6947 0x1ba0d36dcaf55f45e 0x22058324038d98a6 0x45f68e8046e04c14a00c67833) (l 0x10084404200dc680e 0x10b8d40200c22193 0x638a31921a60850080f71600c8db8d 0x648c70a540203c1086100620955b8b 0x29a2f88b0428048d8cf01e294dc38a1a600dc6460 0x532aa14a80407992006085c391a 0xcf71ee1d690630423b1009ed55489c69ab908846cdc00f03400e229ca 0x370e308db8b104804f681a14cb482200f00608555460))
(n (l 0xc738b01e085009920061108db8d 0x461c60084022089f93207400d69c60 0x1a784459008450427b08600301eb044d461 0xf09862bd3d8b008609a1326e1c59e2 0x134c304c88243ee340d2c1 0x2229465a6af469b8d31c7f00d8a700620913835 0x1a66e48d823 0x38f5a646c0d9b214a00cfe221) (l 0x57a03c10a0100629c2201b 0xf104084c9003 0x1691cb6b203cdc2cb 0x10b32430c0782110410c30a01 0x3c10802104069001b8 0x1920422080781a 0x8401200104298c9045 0xdc89b10406c69843) (l 0x288084531b94002096023d 0x2c2bf14ae342b80b 0x88ae3dc6abd40006c699160886b4108a6004208cf0c4 0xa604203cdc992104802302cb 0x52aab372009c7c61 0x11b910480053021 0x4575a68cc229b21c4464100844422946e857 0x218203724680104540020826b8c) (l 0x88ae35001460b0294628200043484210a 0x1115c68c51a451810082400008d88a5 0x200372008410a6 0x18a100518099a314e0802200a 0x80300803986cc010c414e8015f23b 0x1c6aec46e730dc8c40fc200300a314e008cc863 0xe35762a5366080b2115 0x411b90400090038d) (l 0x222b8d57e0bc0ca0e3f429c2b321 0x209001b9 0x20900003 0x842b08028e4d0d0009 0x100082 0x38d14a02440a2733c0842b80b 0x1c6a00004084a3009 0x118222ad354a074cf1f81fa2942b8210048ec07abe) (l 0x5280f57ee342d059 0xe346394614a800228020422855f027 0x1c688147815c53002042800a30a5 0x222b8d14c6c4a300235a3f5000a4 0x1c6a0028c008108a6 0x1200042519c6abf 0x84c62be3f45181a858 0x2728c630dc91b) (l 0x2d6004800a38a4 0x14a008dc059 0x8f4fd1170b05c490035 0x400085c6802 0x80010b8d 0x8500003 0x100021 0xb4c691e9f4036410039b071a8005e1b9) (l 0x200 0x1200c52b6f 0x71a634a3003012294d0abd 0x38d14a00c10044 0xa571a00c10009 0x846ea51cdc8cf 0x1180dc8a508651c0180818a03d69375 0x23000371a294dc84521a314041476e803e2f835))
(n (l 0x1ba8a508a038c8882 0x8c04c9baad63f6114ae83c3da5fc070c537251cabc5f 0x38d14a00c10147 0x8c0069c6845372434018a528c03955c5f 0x7eca305a8bc6e469845 0xe14a6e4a345e 0xe3d1c8a557b18450993 0x14614a038dc844) (l 0x6e052859 0x2c10c449553aca 0x70a5 0xe3d5f8ce06a5a46808570e0155b832 0x8c05a56099e10a89dc39b801c51cb3805 0x16981344ee3ca183d 0x1b304e7c047b8f0966c5692c1 0x86301b808ae14070a0) (l 0x8a038a39b8 0x3372114a38081491840d0a1 0x1c114a3c61 0x46046e64c268a1 0x8a51c07002 0x8c000cf838d37228007145 0x8c07c0a38a0006038a21e9 0xf18c8b103fea3c41a3c3d0e255e239) (l 0x46047864cf814408228068013006038f42aa 0x460578510a39f00b6db949990 0x3750b65ec09805 0x11407147 0x228038c00380984c 0x228038c003809b6e 0x8bce2c8d2ab23283c68b0c 0x1114fd2ab23229042b0d) (l 0x7045 0x3720396938e 0xe 0x40a0006e34a3844 0x3c28beb4801b6f 0x1181ba238 0x38d28c00c50044 0x38d28c00c50021) (l 0xe3dc68a028c6e401b6f 0x57c648688a4 0x1406e630003 0x3722823038c 0x1c7b0c5800251ead3 0x23038d3722f0a302009a0083b8a4 0xe355f0d114aaf40d82028c01c420d2 0x235c6c5f32406ca300204068cd9844) (l 0x1b780733c7ed1d9cc036158752be 0x46071adb8698bc372210638a557a0800da3d 0x23008432634c04845 0x31db789e05e2691a8b58bc164c819f 0x9e71adbd8823905e2d46209a18e164cfc5e 0x125c3a9f3e02691c8771fb17c17abc 0x23045f004db9c694604228160193 0x22f98e57c0bcd9821012519a3856) (l 0x37318050146 0x23044071a0bca39ff0426e467009 0x1179c69a105edd51c8b513c310dcb6f46a0842c89a 0x4608bc280dc821 0x4e3cdc9470402822f36f 0x8c0280dcc5e 0x117cc9ad271a26ca3aab 0x352ff17d18b75))
(n (l 0x8c00d54981d06717cc994771a26ca00a5 0x1180501b9 0x71ee2cdc021134281c6ac0 0x46014026a2f821 0x71e26841803 0x8c117c50020 0x2114a025c3a85 0x222b8f582afd5c8cd47a5246f28414a11010809140008120b4) (l 0x88ab402b080268afc0100904228005947 0x2300a001317c0138c 0x38b47aa9c2102f0acb0053b66 0x22f92628e4d1c582f0420248a856 0x2301b3583114ab81b136165c1ad3 0x8c117c50002 0x5a4afc5001a05c26cf4147 0x2823045f) (l 0x218bc024dc146 0x118010809371178660a5 0x2300a0 0x8630003 0x1930042840ea39 0xe9b80041623004416b17d49b8d 0x45e0422d6300a4 0x230008) (l 0x25c6803 0x11822f1b9 0x3f66e022809 0x1b828e008fd845 0x2371178a3b6e 0xdc45e 0x406c6f04c 0x1a2845720246d006) (l 0x1b8 0x118569a3d0ee280d0045 0x230ac1 0x51a3084c 0x461 0x147 0x841a6364c6845 0x4c) (l 0x110d9820 0x1173240848d9b3 0 0 0 0 0 0) z z))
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
(n (l 0x9294c5a02d009f066f50cb53078a23c004c68b17d00a3155a3002908c0083c0ce2754196440eb9647a38c238008b1b216004c330136bb0bb0b06d40f9398345316a865a9a50804fb3951e026550ce0bb004d83e468298b19760b03e36468b0780164cb975cb23d24e8c032c70c7a566256098670011632808cc32c19c26290d0 0x489aecf08232ec4d5ed8a4db44e040038030206af783c00818973014ece09b176426602ee50eb3c5109c3078232283980166651173d0e9765d81191f33c4e08a0290b366003ec05780a4230339805594e2ec661760137701e2e60c7929b0899d1a31b8e37878300e19506c8ca00317fc004580196008d241c737143808340053 0x1867a9504168404c5acf16a66a24086f12b4c620304f1504168405a00465dc4a96768042260600b44824a0897e2580c03bd7ac3f491aa0bc006acf812f848aa8097390d350102c1c5af43a8d9ac69d1262c04e0798d5c1481308d730cfea2500bb3b444c0c2f05d802dd43abb819ec19dc05211800fe78099119f0ce94128d2 0x181418866dc086ab0391c5b1e8d643121056dc78b259c334b1167fb53414012456809b61d41cc002c8505c0c15065011857bcfd0c2af278863925891867caf002835932691e7cab0a1b1c92c494224504835520836fc605021640068a42021188c0051a740687680031896000a815580c0cc4308c0a4c6af117903419640e6b1 0x24c4c2338d8c46f18d44aa35097aa353168065834d82bd80c7790631090378030cbd0aa3188de7909e157094546a3500144bd91449adb8f16ee12b402bcec7cc1812408d8b59e2351254a726846c820abb81a5de3005f89241a4d4629d01a3c1f28316d4a8d2e506a6d0c824b507ca0c5021aac0e4717010345a8b496a0f978c 0x162c172f423702c016787cbaaf12c917003cb9703bdb40260c795850d46246037cf424e2a066596540061c611986c62f20ee0de4f03c91eaf404cacc1e22c08c166868ac25e92842417a154d08482461a1a4c1016992494112f257630ad09057b63125002d15419f75617a51c8de1b3ec8a24d6dc78b9d8ee2c37cc182044ad1 0xf1620af28560d4027b2d06001f316ee1e2df31050302b049012ee1f3809e0012fa0c922502595a63407c287373443c5a304491e82603c45959de8019ea2d0b07704b6c06992d41f24a047a6e1a21e2cb2005924c6b105155e70301d56560d43559e6b47d16806792868878b10525ab381242b06a1aaef407cacd120f2062d0ed 0xd4c4604412c58404db801770f98303a8810f050609973ef56560d41241092648462f0420401935e02a84804c526503482a3d00d701493044b28a0c5228023008d827b30189cc5e458b02c05cb91eb13161e01b811eb3e4f1729a3004c0077cc5f493a4884cacef4400458d91b42d0e2c08f4dc26e68878b4612991e8586886e0) (l 0xcb825a0468c13019d186dc78b38b2cb0c830e856da22a0467180df028bcc43415ee0a00db0c2aac0c6b706d435d1a88e35cb4d9024de7a04c579c08fc30d460d3e4d55228147986517946e09a29e02c12841049d5e621a8280a3c84f016099a461b71e2f442d5f2102020c4c125082096ad1071701046011bc4c13dcc5842e19 0xcc2c708d268b479c36902624095423346439d4c622c014d886763e67519140c2834a11a892831ab7000e72d5eb969aa6cb1156e4255080b400c48466259d4c4c145e6037c21a829a2aa491b280f40a20f5a224e112fbcf16804dd305a50a0e46a2175c454166c904038c2229f094112f0276be3d21b0bc84f016010fb6c0185 0xa05107ad112708d4422a0b37050021aade92821d5cf8f213c013a024d941418d00eb52889749ca0d0caa84508c9281a8912f4d5028f302c172c464940075a0a06a752883426aa80028b6bf30be0066e43ab3c9e402cfa4d1b68920665a3ce28c01bd186dc78b38b0c972f082d007912841425d26ca72e7e5a58e5ca7898a58b0 0x1810303104c00d164d59243f3d5ff04cb46c60c79659f5e4915212c9f2c682cccf0391439b8ee2024c741835be7e0296403bc4c20d13f19541abced347509259828ef3c086934a9263a0c9200042bf38a32954037800ec9805818300541c3048462311308d26b40409db85a000f10be7010181c59658668301c6365524b45407 0xf2d522cc98e840c88537cc003a60c0033f1e3c020b3c16888d5f706bd252cc9eb263603dc5f0d24bb17e2f04e926c458ef007997a00006bd21234b0db2c05b9785dc4d8bb01e22c2481adc1acc96ace06a1aad520067e3d0e8944c6a8b8a3b0b7711ba791842e7a33c3b826502bb2b0f980006001aec3099c0d25383c24801c0 0xa974092cf0176caa4e4247e762bfe03ec016351bc9d8910c04aaa2900bea92027a898c15dd06f982280003004cdc4896716d1965968ab8c1623a1f00180909adb8ee1437aba0cac1a87cc002c60c00311958168100db12007020606209900003458490fcf4c835afc259780db023047432a4e926c80001a2c6c8490d41558149 0xa7202065e8242e2c0406bb1642ab05763e0d41329430001b06648b36e04c770e2f843e7d785db01fea18bf13a43e13603c80001a2c0004b16600f32f0659011b2f9a6a2586925f89d24d9a0aa610068b1b25585e800014586adf9e8cf111abee0166000c775b8654022c1308cb400423a62ab095248d58bb86f12a5a5a185694 0x3087c1766703493689c1e107006040e6acb2c0c4132b300d163283ffc36185a330a862f0a6926493b4042c597b27d9759b282088574ca0c0612b24188d25b60b62ecdd1152a3ce0a9b689c0a0f8f803103c80001a2cd0932e8f401076880206b8b0d7ed391641f0410aad43ce0da3b2cd46846ab2cef3010d186c3fdd032a9) (l 0xa12dc139091f911a32e2d93bcc3001899a1549c86f23750ce8aa5dcecba391e8245e8668c64c04090a867a82a808a471eac12a97a50c04501e80431aa760903780a18f70515600f43e24401dee2fd1caee4e42a95617a6908141d440c04165842e4110adb4167b700006ca4e1046e238b68caa13297a3b805075103249a10040 0xc92abd44040509e28411e80414e48410285e8899540450080313342a869af48b0240cf774d6af371092b6e2c600036526716596d19f4e411b45d5980030e195004c222108c125a07c287570ac1a84f10268f42cc04106c7000020490c01e61b1160b58474319a12a80c5053c2cf415404953689940624ed010f334a18c6a14b7 0xc20e00c195608240c9171f11410a08c800ca10344c21703103c00844034587ff8265a000f0c8182a02908e280288321b2cbf0962cc087c1049d23d19e13604c80001a2c4f5008d3d3349994ee33c02080add5cd21230142f434e2c3340310082a9a20023561b2938a9c7c586ee2020642175eb7ab50cd468424861b46000ff70 0x4d18561365e81dc678247c001fee411b45d598070dc5f08b087c083b5046faa0835609d10cd202b634aab99c0d4355e84018e85169eaf6024a82154a6d018bd627699a6e02691a73922c0058f59c5de661a159f4e082261230820086d0819661b0005260108d3493b4bc068432a26123030215b687311533c0b88a832a258da3 0x8b0145143ce028717e7215818d28c4d968c9b8a18940c0da22a06cf1c0834336ba3a29440541e8469053ce68c9b8a1904128da1932cc0406c00137143d182507025426d784cabdb1f9d66a30036507ffa06b30917f2b01fe5999e17e2749366d8098a300345855004090b4615850d7a79c1286f1dc2cc2a8bd01400803d4e 0xb46f3d0505d07e43d41a73e24a043e1b248246037828a2870a3814140da611533c86b41a27e50026763529f89f2671401da011353ab525b919d53983be9f21a93b467031a3cbd18ce2a7100cfea22c79066d094468c986005b77986c208c82715d12cac4dc6e12980070c0c1e42c13c0a800c1880423d4552a9b4060b0ddc404 0x4259f5741b7ca90ea4c6047ce98f81856acb40175e76a82ce33b0de02857fc061b08eac000073c27c06db426b421a8d55340808d9da06d7254b5340aa0d0ed19c5000bf7aa20102419f4ce203d0d6bd0505894a0e0200ef68e83452c9525002ccc6ed2daf5340aa02f61a1da5000bf7e979da01021a828cfa022e1214f257bc6 0x58383a0a4586754e622a38d0c4af86ae8b3512075c381808baf30dfe7713b2231214f2a0b0180a1930176a8506fb3b40deef289a26e06a26e1c5812b54080938091a62c9c5a01da45803d68c9ce895aca0de6a7d3b4d5506ef3408375808d9a05aaaa7d6b0a8941b9c1b8c71861b079c1c7049286093890042305009b3abd440) (l 0x4c36060208581904312d029030110080804f907701101001027688dd357dc09ba4c6e40d87573c0b04f82d00606229717cc236a2a1b998611b84de52e86c5a5ad290133012f02c952404f2024a061318680496849b9b1679d006e1a024202800071a7696d7896030433ab9e0581904791132c951a1581c4c1c3d95630a097c38 0xf201c8c04eda23c80f8185014f6808cb063621a05f705370014b013f0249b8071f6b09a149e20286021ed651c2a44090808980a3a9c4716b53c843ab8ab028e829aca10d0143013f024a027a884d1c5d3e95205858cf3930756098dca63233c38d838bb5a5053ca086a154dc0aad345a10d41d59f5fb9006234bce781b089176 0xc8c7be870a24d5e44b108680ad831dc88d181cec0cef3f430abc9e229c42b039b822ef033a81df0e663791040d8055c242ad048a02a64b131ca0e5a720e5e4dd31c89ff30c5825889147d0ea02007dd3f44d6c395802302bc9e93c2c62421a0308c17c36c1a3d93a2b38b30b010896030182c609800a4c430e4e4cd408d28072 0xa0c8c738b14f61b068750152483f545671244b4e8931602703cd502e6e3781370e6b206d45429308ee66c23ab641043e196c005e00185a0c308c333e0b01e402e6ad81cfc058c05adec00b7b4a426a9f4039dad2f290aa2ab6e10234a6b080b7bd834280b580b393c702c684f5746ea1687a00af97a0462f20ad0c02fb0296a0 0x1b00af882328b5a44dec90785503ff793c2c434813ca2688aae043706abd08020180043a9938495a3516b8bd201a8d044829390726d80603a79804187392700bd9931c0346dc5705d25493d4023466ba80d5ae2073c3a583a39a34cead29013d44268ea01a8566b6b3d41d0c2b00d50b2a71025e49a12134480bd819d817749c 0x82028480bf0100e5e20604b203e5afa1190c2d7932751c1a9b4514941ff096982433d811bc4c0271b289e806093acd3a0265403304f6310896808c3adaa54d2202fe119e31645a75221ce17509061e01e2e16505a1b2e90cf7898087caa00fd6d5915b6433dba40c626f901054043809c9e1d5c962a450c08914060ea3289274 0x63307801e0c04e0028cb05ae0ae1d7b4eb203c1b9610883a06f5001163646507ffae5a4e83330dc6f04d644c10dc0885006f4d915067c02d2f5a502414a6721445807fb875f139b5cc466bca7454a964328f6839c2e8521d4c4dc6704ae5811b04f6c9972e2c00271cf403049826540b40462120c1880e5b72f234a81841f211 0x290b3f0900003651356021c67023609ec1251085cc0026541c32d0118c43b583b39e0546ee0a45492c9f2e821d8c1e0c02829c338e001606c8ca11328d23ce84a26365011148f102d080b3e2a0d4d285705eb288b025233ee92f017626080b5532a35330810060cc72030e62d432865401803eb220d4061c060cd3a69926097) (l 0x993305a13800c592a374f7072a6a1330a4b4a52e6cf166128233d4143703c0444f037a00db21c8a722cc4e8b00001fee1165171bd82e62e6adfac12b1bb8202cf8a809d4bd701272752721c5944580002094b1781b627015c788951ba0783e0011b81113c1401bd4006c87226507ffa74ce91f03492ec8256c0aec2c63e4e08a 0x7350c261b0a0892483b78924063ccd3c654eb614030f40b8287c34dc1abc3507c057039c92764c0c7660229310dc670d8000ff7300e182646043e2108b2ccf424ca8026119e4b4408399155d0c2c8064cb21ba0a458017f78c031e66833a1a56c099657623e4e0300290b300806ca0966c0a3e33c17032a14801b28f08020436 0x69439d334f500723a178611d85124a1b4b213ef8cfd44dc94d432790f803bf838696c4b72e6e68c50e440f83d0065d020825468a42027ab38533438b39d355c08ab81ddc072d3d78c19b66b239d334f5834a005fde2c83d02e00ad93299a46b239d1ba99a1ce99a4e46ab811570d32600828b1433465f8007c0e46f220850b87 0xc0248003223938c0c6706594e04a8dd302f01760a6ee674233c6e0444f037a3910d0e1e0c003c5cdc36c87ffa7498b71bc821e89c094a7802e0b60d099646f39d28b225469900fb659330ce138002cf065400f8f81b81e022278078191bd007001b21c895041684054324427884847a0104b32722c04e09d00add5c669132a04 0x2905187226507ff858e54006046218180c89455002143651373d445004c0cd8024eecc415018d8308d665e44d91b4a0201cafc5076a31e8d2f17ed648a509368a6ba8c0e402fc4928352506d9522f181dedbd6356c69ded44b906bb591590604aa7da6510cf6fd78992473072030198080001998b5419f2ee13a97aec3390ea2 0xaaa844ba03469cb9413f195508a63969450c681228465699d40613d060439ac8505ca2b97b1a030090ccc336dd365790da5a30586dc245368a8c0e57e29ac401cc8705a50760485a82150c4a0054344fa941d18a8a29440f41bc88252a80cdb464dc50c4a326060021b0a2f711c22c21f0000223e108033e12971ed88a060052 0x34e4fd494aa906db1536ce00bd8d4944438a026610d015b7858d6af25f8940a1aa01452dace14e23a25a94c993e8de44127c06c28bdaac4a2f8f50068d54224508c86057933f4122aa4a0a016d67500c06639de044cf8c8c217bf99f2d28b21905371b85077194c00008a4cf2065b2c03824601216a2a8d790d0aa5314bc052 0x1d0a3236ff6c4a60998c08b00cb000c08c21f2590dcfcc22065463640f1e5406d25156ec670023655aa23a9004061461e2d4180c00012250286a803383993388624c7a0db639202f74514352819547320f0ef495621c931e8624d9602bc9401bc9f46f20f064fd6c8a1c41dfd282802d4a296d755a9f0877a88871420024698) (l 0x36251d01af0945f075aa2b063671244b38b6810ea5417837200c9f13c0f2186167ce434d1804e8933782c03cc21f108074e2a82688c08629c5d8f000578c03568195141e02528684b319e19586fb50de0094d9d118e9503c1802a0e1bc01a154c8202f832b0df6a1bc012806ac343bc09c0bb1d0354b664c5721980020517b4 0x1c099c098001be008267bd00e7267980c0401b0127120fd2a0bc06d20f26dc8bd06af782e6b00000101211d49660b004845894aae4d1a1b3670a938d120d80001b57904055a8e04252670d1a93870a000d120d80401a5418e480004803666000237628a80bdd458348a20e6a4a23aed1a08946513a9086bd940802dc4702eef5 0x7472a19c1cc80df94304de44943b95782e02a18213ebe01dab021d8b7a28689f5280de5d1e04f8006ed2a04c01b71cc81cf15361b6c040e88127d29056a4a1d9bf0004a41002515414608002144ed621c9048df9bb145402038d8870057451d290b524e904c08012851942802c028969d1266f05800800238de99f267980cab5 0xdc474b896153148250d87087c32d80401821b8ce2f042081c3189861e01c41e7c2b21945c28e604af0071d0fa959462b443c94b4d6a5b05c2b15f12565184b091d6855877a04cb0560b8009de1e6cc10b30f2e2497c4037e1b7638a5110d4a7e746a183803860392a19c55e85629484c465ef8011290080bc0d86f227d286a50 0xde854007f0ca2e1472bc6040cec7c01562b01681c14c450f83c81ad81cf1de982518ad025a4ab1d503c8e02988540381b0b704c407fd35ad4e4f6e73da56d09ae50fa12d1e0a8c568a3025a0f4684c0e58a24b5781bb0eabe4327f035013eab24070381da92af8027c070702540c6441d229484c0ddba41102b8c1cf6880eaa0 0x1665c28e57808b85f2c10e09ce970a2451a4b00f2295035b8eb13077a608d100adb2ca442a003fb8eb35abec338dba01cacd2b05b08d67d1bc0e7a82bc4758a86085c2b34072ad40e06c6a028d2dc10001b9dab02535d474604b50983cb6a5f22214070a249563600e996e0988e06a43752ace001eacb60ed427381c88507a71 0x4b41c00e09a8525c6956b704c40e0e00d890b13dc124b25300de9af6a5099e0b6850fa951a801e5b4aacd7c86b913e84b5b620e00704d49569701c1c01b0960a24095b826294eb15f120e09a94e42d156604e00071d0f287d41c1352d86f1490b8427b5aaf8d7a6b9665c1c958532560a6af81f22930e0070a1f0e76de073ad1 0x9a2791ad1e9704f71a1c186423b194aa2343b284e0e5781cf3352d12895829a94c45c28e7005582d038143e0f20f5e8892ac03b61681c23e0a40abccc8a30c5a1d2e01d7175eda80e47c228290ba6084b0d189fe073c0d6dde3443bd21c130056c2054304033e8f8290ba25868f685b4a87d1e0b50566a545681d503cbe435c8) (l 0x80c00929806e9e1a313fc1acfc274dad3104391408a0a44b05d0e021c228291af452a56025ac0826a8388561eccd7a3cd1e4b6f5b72c1807cc07bc07ac079d5aad4529a940f3c501e301df1c02956658ecbe6560a244d8284ce04ac8395a20e770ca6f039970a395e302385ea6a28d475b5c9de3043bd21c00fc3801c29d0c6a 0x5eaac547d813141b0443801fc9c018010d87dcd2e2542810780885d304055815a1c130a1a941d1b38950762fa8c50a052a2b659d66e3d5a870326070b612c258b412a1f0628b80e3839f5302374363cf44062c2d14f41d6d5a44a98a6e09707d4fa1b63e2e936e8951ad70f760f6e7801e037db628221958dc2e9821435eb04 0x7fc5411478913a085ca35801867d88eb7792c1820984392b0f81ea8800ee84e5b56d92229c204a5132c015c25cd6e12c087d93938f11ba01c4ab3800301c00400dd3c7081c025264c0e255e00380b70960380e1f01a75b8aa38a8232be085020e1b1ab04298101c551844100e27d6e9582acf4b071150aba0444cb3b10601eb5 0x80fd9505ba232b619c10b6014285c220388b81f0a294a8a3eb06d2a49de2a280fb81f4ac0b81ec956070168e23b7ca504504cfe08a820fd450932fdcd108fb11d62602ad821ee90e01ee0312e2e6e37dc60b0086e62f010004c0c02618461e2b747b2560ab2274010e02d3715b92f811120e0d3aa38a8232be089508a055bc45 0x80713f001085b84b3774a9a9015e20e15da3e16ec82047aa630410b60140887c2f2c8009cb6acc645a9de1f2a02f7547c26cd1f5b7c2287ab8d818c4cf3812987e9525c12294656ef22455d28b11528a34df23ae941146087ba4382a003f4f80e03e383e189fdaa0b824569d007bf57280ffa14f0ef6c303870c5582d16c454 0x40e6299d6ce2546ec1c0c403c5742e805074195a7828c0660850da30400108412c0080563409261819b27025230174211f71533f1202bc5bbaaed2a6abf4c603857c896038380457b568702af6c36a88429010c0fd96c45ca2e57a98609ea9d5b9a12b0406dd1195f08de57044f05b00a1f494a70c551368b784111a034806d 0x909a05c65850388050b052386e1020b005b74183b6c802f8246609807e694614b00258055569c9519d6c522b5f51d001cde117492b2d8040020ba1d065782143128d0054314ceb040e6712a3760e06200ba0f15d074195974c10a189428c625d05e01028be53b010a8c10d5a1a010b87e8107264504cf0089e02ac0368c0602c 0xf0ad923c22b03808123dab43858016461859e506e3240caa51bc2741f518a56c84a49581c38d809564091a012c087d13042e0288db98c94b088103b051780ca6b058083ca72d2e507d404266296128c146282144f02c004fb42968e0441c4110dca8c1675b14041e74d394b50e3e8f8a3728281068e06d78bd07cb042b832811) (l 0x1838e80f108b990e066c122e7bea067d23c207100831d8412812b806282fab08814042e2d83e0964a7198d00eb2705d15a05c7405037b4140785be26ad5889d01f8b7c41d028143b629f51d06f6804f3e1f80fef358b83046f4ab2d3ac3ef98a7d40850d0568e803ed86e6f587d75869ba42cf87d31c58a7d4d507623d107cf1 0x45700301c0241b0b71a012c34c54043f2161905805154f5a1d265359380b90829805c3f9534afd0408794c62347c59383005b00a56c98a7d40fc60cb1038af80482a096004d61959fa8740785c0a1e082e8aaa3583a23454c010d9bac3ad88585c02b111600fb55fa90d721340a834044466a981341a0cb0e415486e1acd0c12 0x9c718840b9991e6300328804145f080c79187ef57a98a6758e05591ea81cd98c139418af57f5efc83f582ed8dfb0fce6198504f562a06f7c102349e2bada34b99388f57a756e69a2c7af760f693c09e9a354ea6011718609c80978740f4af2e1073e92859f09c5f0891ec9ce156aba190fa4afcba29441e402c8a328a47007e 0x7b4142c747e2e053a0568df26f56f89d05888fc4140a005c0c3e3247c16471417d58064300d13048970ec1441158e00643fd811381118d837883fb83f9810f8ac42828481703a7d5c68b82f8043c0d60448cac434b1647b190781d009400e73d338055a38801b8106ed1acdfd52c1eb50b2b8a5680180387eae023a90e24a617 0x4a8fe022f0e8b18e17632c4540a2a4203cb82c64202c1228d5154bb3271a188072009e60583a8341474200c7500058486b73210401dda380b856a54164a6957100a164255d41009051ff04b0c12e8f246601fa04278db38a06609122040ff4b1f15a05332889c3781f83cc3ff9d07029bd5bd2b1d05c0e91a20f37c023581aef 0x87056ac0453a6ac244c240b02b51061578d7b54164a695428d5812011d8ad4ac2c301d022c19f26b02001699f15b6421fe112c6930f2270de0510f320d35b24ff72e0e175ba1d07e0175c12c42a0840b98a6758faa1434c6104962601607832b3f0040409ac638087c561a4c07a026461ea608dcd5ae0d3d01f138004666fd0 0x12230006cb00cde1d0c6006d90a9c8228f82c3f0090c516dad565ab286b04159c00827082302436e2aca4b2395a9523cc0901626383d1a6207c08fdc424050003a570e9474250d2c1a39cbc114272bb2864208590161fa020300ac1c32e156ac51500007b674ac39652c83828d2c1a146343881b61cb289fa120e57f1d902b90 0x96962052e038e0247598c487f2374e172f0c2c3c4b8577c62e73d36d95829b852e09a3007a96423f8dfa7012d23742918d34e30647e204cc2c1b1f592c06741066600f52c8420bd6725b11b2e294b4e30dda26884072f50fe39c511e9854361f895c178406335966a593d8c1a610bd989302c6050334c161a4090208a2f28f6e))
(n (l 0xea62c610e1a69857a04ae0f03a1c2cd2d13b1072f88430e8b18e1762180560c3872b8f6942e9a718323f1409408160142c7aeb015c600a5767ab394b4e31581ce035fa6e98702bd190eb804a083f02532a5a0c1a3d6acd63d8593c1a083b0837024f024b0fc9080f0358f6152ec02d5a0cdcb080c96103f20363dbf47f1c03d4 0x614020c036c843e6b0fe5c02108e5494c003eeb394b4e303e2068192d8b41301ac7b01aeed343dab490f495a419068114c1881634ced15c5a1e12601f10340c81446dd594386ec4308168e2ad4c1a086602a481a0702e9c611bf80bb415948b64509681caf4d243591eb2cec0104eb08051854ac0e73d32bd6081d18718a388b 0x294495b465d67ba4c81c018050f346dc0ac4c3044386180420b70ac144d1b641e3104204cc0a6743b069a9e9a662c711314b51386812b8121e0081389306b004b6b113a0b5131471104c93007bb46bc3205210486647d881f5675b14b415a887c4e813058883ddb8c8431520c814841218270e45081cd9cae101e07ec1d04617 0xc175c1002a8254efc871d884b195f0405d61c2e0a03026c58f597054545298041850b3e138bf5e14af10266e1f9a5a85c181eb601812294ac01c4a563a16c195f0405d386e067c549861466506e5f625a1cae992e8657c116c02e87456e958038a11f8a900556545b4c620e70515f618414699608008190e075c097ce822b49e 0xe1a983410d8caab565534b10f60144951e80340e151c058348e10700e95563d6571c2f2d9300c6035974180c1815a741b92e6b425a1cae13aac0f40602e6a171c29683d6a9d886d515c70bbcb52b1d0c003a71890dc3f4c0b1807080b2b100880049b7eb567e13350b8eb8c03688436aaf2c22265338a5300830a163d78114a 0x6198b5520885250c03fd9a5bdc6fd03dbac0a4314034e351081b92d0330098c822e3156c0ff70c0fe37e9ee3800fb60b1ea128081616521002069441d80cc68f0a81d25a1cae3b0ae0d9b1eb10f121488c049a8806d1781001986412e37e203ed0e5be31080d321980147c4c026999b7e018591b25a4c448008bc816c20ba0b4 0xd8772868ac3e0170e3d0a49560ec3d960413bcfa1701cf025781d9c8284d5c4adaad8a5a3e85c38f406ef5f43d679c5bea72be829246b34b10a68cc0c7b38ab0f65c7a2e16b2d30213c00eca4d8e6518207b072f87fb0794185202a0402a64201338126502acba30443877a30d230080d072c62d34a42d254d2395621ec71cab 0x70d4c1a665f268600eca13838e423308222976f71e8040ee012e344980372ad009ac782b615ae85a476b924b63e0044b9151d26a066212dee2089c01881480fec6338d06306ae0860d1e5707ac438d92d8a8dbb5c522b85f07ac534e02aac1fda0c570430c6024035cdc6f8e1174c400561d133b41080d32d0e5727028fd781) (l 0x518a88084c8870900130b15e4aea8f124004eec616e210b629b70b01399d043800eb01f15b6821f90d200c4ec386050f30882442b83220a9d2c785a0803151392a62438481fc243d60c138340e204de18f754b9b6682209852879805820101243043aaba68f605aca24302b44272b2da50f2e515b29a81987b88221480fedea 0xa813fae04218c53ec325be9c23c6e520a13b58e60c3080c6201445bc8240671ea1891f23b13121c24004dc2f588090584a3182be8202080a91e29900110c42f83238478c284064d1ea1d800002a4013d83220a9d2c7861c52bc383c0743a58fea16027b0644153a58f0c383a2dd4e52143e3d4e17806511c14931c95311c6f10 0x54d18f05716006a3c6d5a089202b752107a0101066e58781fd134858ed621ad1ea10ce5810e40526051e14120a802dc788554206c73d8a6cc459a74709dcb40a2c3c15540a1c843432681e074044b7502832a58a1f84063058c188432467dc29aa1d8b8c02392a645b6a6243804c2209008277630b710e48fd0ec1c8e5a20172 0x202beb5a43489305365e3c45e4713c43ba3f4e528e943876b14bc02090101184b3100003231b071e2a4c0f70cc68f1514c49909001438bc4f42c1064708f19ccb48012620180318c0944cf2e256f24e8d9826853ddf5806641444e021cd0b2414640240580818c09e135abe963beb49851138044f3990900320110de4cd39890 0x6a18c725026d221054b0c90e252e16052eb403c0a88220e4032098662004b211990902dd50b07f50e12008872a5c2c052e8f82921c16083238478ce61300101100169072220c0941002138788beb0536afac6171ac6858a1a8f197839849b9482020c588546df0685841be5d72c843fa424e102850ca8f5205962843dbc2e9ac 0x3048040cc1300d66f90864708e0293984d3ad383c0223a58fea1600444d844b9054224ce4a1e0d3a088110877fd19850e25300850e50003fce6224004dc6f24d6669048841479cb40a2c82a1e039155509662063421a1b06e4a1d011086104933121c024021948074a4a83c0c60259e1cc74b78c44790543c0e94222c0a0c950 0x7222903bad68498b5f28339c90294663994aea2a760a8c0a7dc028e1e0ad751da1681125b1c8a8e9198053627fda819c24ed751da8e9350330782b91568113e1687f2180e8e782b5d47685a04496c722a3a4d40cc427c90600862d681449fda38084b570570c42587b8a98c6c1a0c61005614785c7b1ae0737c8462480a400ce 0x71944e62063400c18e41310c025e4695030b88190f690c028435e182cd4e5f88bf079272312af70c1a805086b110556f0608a33788155a4541529113500a0816c95a96a0d31600a9d732bf139661b9c95ac1a1a01717226eb0cf9c4801cd55129803b2e542aef9b46731c72c0a519803b61974e35e47ea43409830e691648255) (l 0x2acc84dcb2124052c20148c785227198d0b15b16660bc18599c589263a7b35b341608311acd33c8063fb5b8cc68320675fd09346b7b052073a70e7a63974220538805669d1ceab9d1980e80d0641cc338832055e24f03ba15ce8cc388860116f1e085620401d1ffa3d81ce4c019e2c2080303f1cf2225fc9a4c5207b9a452066 0x16e7ae5d38c41820ed93ba139e98e375a05cc07182b6c814e223f4ed6398a5806b10187802e7ee752422c5107830cc0c82f0730ce12619ba15ce8cc388860116f1e084735880c04558835cc27e2c2a9e2c4809dde0160e560c0f259040d11808010f86474791d73cb9848c88357e34a0ac8824b0af0c453ae9400eefa126baaf 0x80c3206260108f6152a8dc4fb4e43521a321ed38843086105086bb59cd208b60918174280369860e22cdc96910a0e42200df8861050a3d74291c5a8b992a9fc9c4c2e2c4149c15582a5222e8108af20e9bc4d4028435b489c6046d30b9a561d0b1524284841e0c330320bc1cc338498e9e2998e33150d4015b8b45cfa6eb6388 0x6a0586bb1058824499072060ed40cc19c10b62bec135b92422ec352bb13503303a6cce056aeb40afc32fb88398027c24718fa1a2074b4924aba9106f6212550a1905e04e18590c8e1cd00c045c6424291050c79ed03ffd200903b6661bafda190861c421af2008b7430828125881b291045b0576338df3f4286040a9d8f07384 0x20c58d8261fbb3491d235ea64960638c5d27110cc38f9bca149ae15340d1ec09c2c90b8e914a0bb97bcf0e9e2c488356439e44c398178bf1d12d41505c281cbf580c2f0b118e64c0406c3f92c6822788bf009de4851049be8d106bc408c3744b984a09f94f2c87bc26008224b64c0c62c4305829293a0845f82b40b1cc708157 0xac4b1600872b00ec8118f68396573995ae15300c045669d621ec9326020be28f69ae030d8a40491800c362d4e321d14e624c5c90294663ee5685752a6f70526c6099313a28774e6363e51c90380528cc7dc4b0aea54eb35abcacd88cb2a580800f6e2ae3974aad557721a9496aec4d40cc19cc50216dea5deab03d81384c066f 0x4007b1c55aaac81f41cf4a63c50f7371852219d015a35bd8139cea678e9a148e929007c073b10f624e478ae51c902946615d4f42601caedd2c3231c8c004030d8cf2b84671d152727a1ca3924c00a51987b00d15d51cad7001808190419300687199ee29f0d62526a0698b0040065408c0a620ffdcf0bacc92d6af2087a3c308 0xc3a8bd67bcb207a05c007bd298f06428638a719b994880ac28f11ae2c368d76aa9f80b4d4f072fd602cf7bc3d02e016587241c78410469b9a457ec6410726a06809819fa16576c57d885b64c0406ca4cb3568f91ec2103ffcaddbb5e05f27d98a5e61898195c4303dfc24944c04467a3e686f93d8049be6041abf0ea2f59ef0f) (l 0x5ca249de56498bee5680e9e195cc50a9bdcd7041030d8a4168542d4c33c9a1d93dcccb7a1621d24e9a7210abb74d1f07b0f424e5ca0eac29493f8c084cf15c90a7466052390a0e35be236c571ba013b081d6a71b934400d84044133ffeb2dc4771574aaee5d3a92d350331d32338320980a41043191d62c24bf60126f98106af 0xf40b4c7985641141705961904183404ef80101b0230f2b694ac6a109f241802d65420e1a983472141c081f32c6003484c3835afc9ae51144ad952723c514e81a4989d14e61cd5b1870183c55dcc07b0cd7ca3920528cc24fee03ee0742b839a58d70a9b65d66e61d15c902946621e56d26a1c915e4696076c04dd18ea1390ad9 0xbd834bb974aa4b4d40cc3a08ce0c82602918c8e8b05691ec335b34bad235818e216f16125850e237ca18943c8970366a60215ac13a4cff720c9a81a48e9624312618b092e141303e9641a54e56391cf1e1060d012b1abf07d6147ef80101b29354cae1675197886142858d4fce8c7d4d10674522059e1cb05a69f9d4af59ef0 0x90e10a85851f16772cc604260188eb2b582d7566291f205cd70b4780844e331509604a0a4ac015a7b027098275dd6892c520b44b0c200ac28f231a98069715afd8049be6041abf0ea2f59ef2426942915903e9240574321c60ce91add45a53d6148a9e0b4170239c238d7e27e0d480bd8c820c0ac1a019f4f0984fc19035220c 0x3da3802501001a0052c1d5bdc02b61014788ef5600ad3d47b0172a31d95003a15c7c91cad70a98242a11800c51f421098021e9ad450c642209f1c825d85286072884dd555b15b41d0af4522483dcd70098a000c75df54b4656a01c7060b6d5f2400100a300918094089b410150432cd4802cde547c0b801ce92b40b85002810c 0x911ee941d18faa147c046b3b91f42e1810479873571578d303b2b045c1ad4a5aad822ed5c5c8284efa15e8d2d1ad5c55b025dd60be67c084d56700560d321a1afe06783c8436b5cef4961535202005430860861a460b7c28a008eaae5014a3f9ed072c940409350055d5cca4b01d6c131b8c476a0a5700e50136dd555b2f047f 0x388c2c4060e7284ca31c93d7c6205c609149e8804e21625e08fe544c79c96100730cb23016a060f30fc7121e9414f2f14242c241d8b30c710843d89034a0ea508ff08fb004564398d8e58ee832091463978f04039ca1e1065710402726a068107c158ecd30d6f9c621819ea20333c88421300328485a8aa02a000a4c042c4420 0x83bd200c3cc0e69f3847b0a90c6c1882e0b9d0932003005dec3031c266d791cf58ec709c407147391e4090b51040540200200000ea2908ae6622a2330088609fc0bac66022db8c75963c1cc32cfa02134a0a798b24642b205d62095d2a42590107f4a0ecd302508c3cc08016a28ce3233c01db358ceafa33446b34c804e2017) (l 0x446609b252a069514c16505cb2505056b44c0c5c44070492812e833e2b49871944f272504a90b3475263541420984e567900854e89c2ca307ab43b6c006f03f001a81000801b0672b43950008a88cec811814ca60b282e43c0a1860dac41de27e60e840c24211812260fb70c21af2007484841e3c2982ca0b90f02861836b3a1 0xece4246c3ba75d158ab010035881988ac979276105088f43d2b0e969b06b985c0a9c48b9d745628d11acac96985c280027c27123a0227840d500c020669d0543643381100940332982ca0b801eb1050020ad7493c84c00c145fc12ead4a08b344c21db6a90ea4c64bae2b1ab6ce840000297782702cca21f84989d173688445 0xe8b23928233d3adf43b0b433181703a07808801940fc812a0402228200b6e120036290c8c448f98a460821528aff16c33a2541610254146b00c1303181e0227058c800cfe44180409502011141005b709001b148646202398818f23477c543c6d2fa1d8414343d2b0e81701059b95d1cfc2cd3c42192a6142b21acb51c168322 0x35800161c70406a51d758d26144fc228a103405e61b15658084ebc38d12bc1d6ab28e56532c82cc678060361a7890584104a019944e201e66a4dbf421058e2be112c611691826467b661d0a2274de079082f9b885812b970200fac08685d335842a568951ba0227022309230fcaf34086c087d1a274b2b10f0359ee14142cac 0x6163164c066f0e177a5c0400d609c2605b03810a9701acd8e8c0ee85c4a49c2c4e5883a53629647acb4eb199c4958493b630c01c0ae130c1151978088e27ea67e24e1e41280d283361c1acc6074180b9810bc945e4613a006498080417980461c68975aaca5902987a3531b102684a0340000600806c161040401d2aca59004d 0x5701ac13849e062515c04038cdb7f4c144f401a0704a9300854b80801ac74d1f00681c3ea09a98a3a4a524e22b11203c35a161b744a80a27a00d39c46ea334e1623a30b0f12e01357ddd347c01a7389016189aa524113c37493859f6872ec40268704978b2d926271ba2c7c6a971d7222bc4c3629647acb4eb200b404e254970 0xa68677126ea2b44b2815e00fd388ea80b40589f0619c4b5675e882d262c04e004006006432c80c0c2b002376d3c5399409501683890809f061a4c5809c0445550067a600024093302ff73cbeb03501ca0116440bec0bdc12059d95a872c87441499bc1382040309d0a20c8278199062c38e058970200faf72041d30802002a6c 0xccb0548765346254ca004a7aec06fb1296e800f3b243a07a5796272830021ce0789517fc2c8b2a7380504a3b3e2a00882ff73c06062c82b0257ec50c49cfb041204014298800400ab08ad59ca0200177d6b1a669d082d266f04e0b00a21e60304a1818581b42035c406a3411ae81838ea5e900d5ada15824fcc000d7849d8044) (l 0xe0825d60317312b612ae600312c9ff1c75daa1580527342500c92b079d92ed530092b71d7648740f4af2c4e4502071223d304b179271337900705330019a4609f4013dd102a2bb44c00174a612200de213e159ebb34590567fc66005012eca01809062607367aabcb139298b3d766bbac2e40ba061e4c90bc52b6617613c00c5 0xa08467f1eb3eb473c7b4e2b80bb508c42cf5d9aeeb0b9330bb0eca1483130e83d55e589c88940e6d4c2841ebaf8c407b431062e1d03d2bcb5991109ce2ac85a43da715c88194c880f0b22cabfe4a69880e45604aee70ca1109a3af89e0c62cfff431ac627a49cc1dff4d5423be0b24cc4001420b28cc304001303145ca270587 0xcfe7c29555ea9da58005a58d6311d2110f4939acebec214922000a5e16a84b1af440c6cc301d7f8865242c46db4611aaeb4f0630320ba5597d0169110077c1e0447ad6771a3681964159ff0ba2ac93c0b48885f42ce11032827baca8624e729ac6bc38a564575e3ec214922000b62d4016a82349e33d4257ddb2831172ce064c 0x4060b661615a482380c7cd3356078c40f97081335050140887f21b8597763f3fd801aec28041960bcb5991109800e85990f4b5b40c5ca379f4ace644188440ca3a4c6b00825802a29675f611021492216abb74002019ef45d0062c32f552aa600442c00ed23e93a4c6b188443d24e60efe44329216e7046db4611a4f063047da 0x4055ad094c244038310a07e60379f084b3af54c022e7708fa5802554e904f4311da4c337e5670ca5ec9a308d2783185b37655e2065e0656d9d5d80b921694c7d00abaed1ea9b547bfbb6be816c530630a94aebb44508411be01430c0e0bc0403177560c9d380235e1763f310e102ec28028fe067d6e2b83233158103b0162da0 0x94abb07a176160038d9a12d60292b289945a97e52071d036884526d9208901610276d01c3e542046fc1d78b51f28b65dca95921694a014bd53002210333744b8e5540da631671d33e90009da48dfe005513a4328ee22200efe44a40071a300c8404693c18cfb823ed67fc0c82c677071044a50051102a2bb440da08130c46fc8 0x600b80bd0a6d507e33053d091b4d16e15a3a012e61b8eeaeed5ee88e096f586aec2529aa415f9e81692d603381fb09916000c02b9c86050f36c847003dd203f6e32681ac375409bc0128c684afe03bedb341114a38679a528f4044bb0051b22ec8405805e1103e938e9dc4aa25a5294425236e0da6cd01c2d8420b07d0748116 0x800816d14f5021983d5c8c9a856e1341ca9554cc2be50e860be38b52a4b7790a6b9a4830d40058315c2008e9ce135bbca5c078717f52d6354b05801a0c3f07ff805840b00371725b490cc8f07769308e056f4d62000a48c3950d09a84f01985f082c2aab8e0dc1d02c0160de9b2006580fc0073956d02028c823309a68dc4931) (l 0x9c0858ae43020760a2f18a742eb019842080b004a501cd64364bab0f1871a6434aecb4c93c06600c7dab1a60dc1d1230160de9b21603f00928c02e2b80598008c2d4f3000594b29596819b9341f585874d6b4a9082c060a680a35fdce1ae96404027849a708ff5041636cd382c028859a6877d720421de27753582003c06e5 0x804f0580d1e20128006fa4b1805a7028891a667fba37f856099a082c120a5c2c03cc24006ef2080499f59780891189582523019d3477694204c85a033f0dc5c8fd647123b4d0f6ad254d1c80dc1e95c06d516c569390b804526c9385fd0b79499f5844067621111836840389e81209901fb6a86331000699f18048037ea5ac66 0x8320780696315dce38be6310c7e6343d9880fdb5414d631f80b0033f0b3a6001938640d1d653a45f6b56008000e704227e9675651cafa406414c1a39406ac44b00321c324056ac0000d0cb3ab29d204bb96b4b0032482926218ef50dbf49b8ae51834305a9e60004052d6aca565032748127720a14c8ad0c4100c85f5a4c26b5 0x28309033a00149c65aa86501180c238055c054d7d00b984bf8e646b21d95502a5bf861bc096d42c14a7e8b0b0289a10c21077d3582003c06e580e405e02a126a961010629e998386848db906b0d301a7afc4a56b90ae0641e03707ae36534323f62d400f68785f896740d3cc016c4b91c8097b0e870bb1906b864e311b25c0fe 0x5756cd0800a6492708ca5fc8754441d274064956c008bae3aaad97f2748440ca09830dbb034e4f1c0608bb5a5c133a7384e58295d7c550a404300c761109e142b3bf47d0531cd105785b9408f28c7a6e0a18053f5b2206a61894f8bf86b2bf50d2aae40839d0acbbe415ac8c668163d04f487d2ac52ba1cc714b22a4648d303b 0xb746079d804014a52a31f129009ee03273ea178294e40d9de304c40d8c89cb0a3a5fe88401c651dfa5952005290c4d4b06befb939aa600a3c00f3c04856126fd80f1b16d106bc43a890c408f58023de78601bd5f480c17e7260535710acad521a80ddebe84c58020d6d7d04c38b2035704bbd0800a640d180c3282efaca8b203 0x38026c880628754e901df1326a4110286d3c69924e6aad0015a9e738cb148080066c6218bc0f148e3c483152ca2c953af183d6e8c0f3b0880280f780f3a585e12bfd16e94a55d626ac9886af8827bf50b6f5b723300903b7e0a00c65ce60324c2a72b0324650b20ac01800a07827f898f3c48314026de2418a965164a9d78c1e 0x62903242f303d8c3e510c8e19403c606d62dd099b6a07484401df0c921aa901947c81bba905720ade2418a965164a9d78c06c62e116e94a5e1213564cf8827bedeb6e449208c36bc142d60bec03d99803b60900cac0c56c0220e90b740dac86a6402d651216b6d9668120095f86265d0da0376ad689818a8dcd45405384e2df8) (l 0xb4d9a95f8607ecb3709ce3363daa2c629b866307e00628ffb82407a08acb016480e0a410dc679ceb35a1e32c6200de5d603252c224a88b20ac0c04125a55200359a78019399e0078d1c1c065ed9d3c00b90bc0fd4585f402ac962265b238547a9759ce63b0b35295fea8c4b09cd406eea45e30b3da1abe2099f1f40480db00aa 0x1c9f51a95844170e16271c81200c82ba1fd0e02f0113634d0efa1e08604e35854b1702d0a1f5a1690e41159c8ee1abc53905c8a125ae5c17830bfc82e05a49c738e2f9042b8e1781fb70d390bc5115cb45092d72e0bc1858b8168411ba15ca8158c720fd64568625a28416975626a171292138d8a7217ca22b5a0b9a5457fe5 0x4359d34480427a9e54863ad4191e457801b78a659472b3d1d20c314cb40b80389d1b3be906c4e0510fc38de269cb8208885211b60e208d2141c1273ec055ec69114c01c1783c1df587134087b430d6152c5a16c5a1690e4115adeac6218138a7a1702d019fa8c39a9b15b1942e268d292048cc048d809b7492b42d1f9f86e409 0x79502fb5984900001ec820458080d8e57e183a94274800d0608f33ab14c41f00760eec564cca5a1d308ac90335bcc873591d9a187f9968147d0c3f5ec6f3266b1cc905980754d5808135ef5826ac0123384ead7517806e643067bbe078ce60b824803bbe849aeab66b3d1b9f4c2c93d45a1693f3168456723b3430cb401c287c 0x891d60f206b69720752a69110f4918bc9480ddca72ac57c4a316ca9580a6c971e740123306705aca24302b44272b04dd80f994e40ddd2627450ee9cc728e488725c524dfae1ee0ae8987688190ae03a95e4a98ae8ce605ae292e5e1a0c8f18ae8f60508932f0411417dcc67402003d86c3fdc732cb3e9791f3136eb606ea1366 0x3a49711140ab59909ca733d5385e8503000db0c9194009f81096415800a078190889c31ba899426fc78a6415a213f1952206ce9614ac6b3d4e5a12ff47d0431d2a40029924d18441d768981aa60ea14821b8ce2f24e6c67ff861b04020a91c431196fd650b8a67d1102969e355a0a25b5284eb15f12565186b3cc26ead48a726 0xd1690e41001b83c1342d485c2b4138b23891b660a7ab70ad06e3580a3c3c7b81b8a11ac2e4aa05ddab191ba4d0ad3dc1000ad050ee19b3e9a1421388f97cab353d01489a2cd5661f203a968f1396719c0354b2cc041fef3562d1c272d36271d7ba60b12b6fd647352c4150389d25206cee160013d3a497127804e00ee16a013d 0x4403f33058a339752a85185833761cb2965a4d0496a02a109eab5914c4e89c160144010273ccc1a8472a4f50b85057b81383703c0446b0b92509ee03c1d09344861116a56d2423bc9c351babc526827015a96b9715901209c30b2f02e041777d2a5a68acc125a43904006e0f0593c2872cdc354c032c02d0fff1c50602b8efa4))
(n (l 0x18417808037267851d0673d9e24d3959014f815b859d84db13a605466a0e00ce0fc8930951fc5b11b2f8b6ed705ff41e06b073420a9d9a99ad64f048e70118a359c17890fe0b87a115cd6849d30a8cbc044100e27c9c03d712460100a201f50a86df9c64a272199a610b8b58c03184613a2e6019e4a4944e31b0604a854e0c2e 0x47058e5839b3187f220ca00061a2945ee1200367e0fff1309313a082e7925204a8266db848a5e48423545522006b04e4b8d0cc2c8601834c127812584eb81a7888b04094dcea2d8b41085a41f91001e06b04e274971d998c54b1905e0c2eea437267810fd065d4461b300e930966200846c8254ddac69fd1080fc8801acb0015 0x3de8503977944cf406c97d0b059856a21d0980009313a270087d085c57bc00340d1188507a01352fa0d8b30204c7035cbbcac656a21d144de09c00038898a09eb34e859d89e731413c613be5910b3f590d67058e5844160500fe441a0c8332d82c217074a1f5675a545a0e22629996e8276d6a2585c02f6784c00c1ac0f01106 0x598530761ac8e74cd02c7f495624601d7aa808c2bf548db0183cc1012602400040021d267fbc8cae942b200766b243041266b001e185aafa36c79801bccba4060852c49dc98520862669180581865a006f14c200d1e8202a2246360c51f20b289cbae32c064666df8581601225c1e43f91f5804064688c2208007d4095021311 0xa903f0733f3e0ac01de981d8cd7b984819d000a4c4f990e412ef940c0ad8eaa84c524b621d84565709006456d2a71ca5793dc3ffefa334127661a188b47e6795202010c146a423049816001960810f56ea24d16e3d67bc3a12c81d9e323a816a298470e55e2a3a14085903b0a61ce966334bf816aaa899ad9127eaaa2067c5fc 0xd4802cc41f402ad68064aa208426621a26e338c081d80c56c0220e93a04272c34c035b5f44354ae8ca01bb5915220acb330cc09102969e355b15c5c8284e0c0ecbe8713283101e1469110f49180df5f22e112953948a404344dc608002607232ba50aca041049eafa44368533e827dd7119249eb92c564f8032c715e3a0a1120 0x737c08821b5366730a817824f7308020b9982c519cba95428c2cbc6b4b2d106b9e5e42f10b0a5892680313d0c80306ce4c083f05686028710f1008fb70bd000184e9041b3288e37800a4cff784b160620c318c43560d0600404b8719da6ad254d356186e414c578abb40cad481d94eda073eec32caf955f27eb6d5033b21688a 0x987790a620f806b124d0640186bc9e9ad0028623f56e2600adb239830024660ce1261000ed99806f61ef7413be44920d37041b6498107cb7d8acb6345b6c4ff8b9436a10bf0d6e6147f875181c99942b22091729614db06d52124c0a6b8a92111c34109fb004adc0b7b4c810ed8e26e982c0af2d773039742b6ccc6c68ce1728) (l 0x2621b097918805961f968aa461072c63ecc24571ca5d6611ec5018224656f4a09b6e601bfa625e52a885d2aeb8bd376a354552980610804c2a403e6096e111800c5cf2502c8e0114a0c98c036504cd88f423657a7c947f0935cd0c019813003540520dc1385ca1b50780752e4b736b0a10025e0930803734e0a4030110b2ca84 0xc0077502d6fb1081b40311c0867342a94c28c209c198499fc140ef0c52106c0350cb80099542064c682af34ddad0630809954033488a4210b2625b8239301083e7d40901001381304a524c044d602020c087c00f7a90c6c1de80cce3289c42c28facdb37508405ac723ec3680623810ce68afb8a00080418f34a8e2a6b413840 0x81b40311c0860a0f0e5866038bd3982e904fba89312aa0840d845c64ef4144ef5ad4d0645a21615405058c20fc82558d108375ff4ae06c11e1604cb08365922c13a0a4a461235411f29544ecc27da1020ce40b58c8479a19b44cb0311c08673428bc61fb496564004e126102402c8f096621004ba86340d83f2b715eaac130c 0x58a5f096620632f11c60960c000066243815502601fb842c11728325a40c0f1900e58330e609c04818218517dc625a8e40204a8b25541e848431a7f43600ba860098cc22ed4c4a53155172bfa5a400dcb8d8245c624f316c47b1725948a891935a1274e206176832cda35c198130b04e829291848d5047ca5b2027d9062d6321 0x217a9bc2bcf6f20726071e05360e2c551f35881035a127b83aa2d5fbe37e1a42f5378121e72115007b5d10400726b790b8d693d093071e0537d5370038b1bcf39038779a9f03843484a244908a9bad745a178d102c20dff4360166cb2422244bc509b9652123600e0d0d2829b327a154ea8b57e00ae04e10d22040cc6177293b 0x3685ecc094ca9c0108843120c16c7021d9a0ab84c8adc11cea0480e4f143e4dd0b2e2decb24286cf81105b9cc07ccd87f4ef11001987304e75424d06040142e1ab2f90902f5126332a8602ae43843484a29d08178d1ca4106e6246f3ac030b9853b2081288d25504453c7f9c2c480830507fe8592120baa2fd42c1205f20a1cd 0x244bc341bcea50a2f0b86f049a408741dc38c143cd338d9e01824f984e58ccf413b1c610076b3a0b10184807cd5bf0c7695aa0c515842ce8366e3093418100b9742b31060204cf20c6262e30002f28858328a658642201033072e5910308de116b121268c84ec77095a7b10843613458683a13323f939649fa0198289c288dec 0x79881c1a1a5051745be0fe5444c87426637840d5e7f6b5091bcd98f62d88e20c142e21a47f0d81d0251225e71a05e340800635a1263303304885c5f4cb57fe12cc40c600183308a402126101b30600becb220d1d60484ccb1241025138022d4ca8aa7c6095abc02de0e81fc171be1a44ed60c2591624072e32009c4904087422) (l 0xcc0d841051d9765333005513d050d7e7a73d31c0254814dd75c0d87f40cca270b36e23966068042c442b30152631c8c217068419a43a0818260678a374ccc01544f410b886bf3d1fc7110c3dace82849626340808573d00c6b424cc05d52e318866b578a335a44798e073a70196017cc92c42092a80c08b4743121fc171b1048 0x99839bb5b66730640e42180602dd83ab554aa2570c110959628b9449e3434ca402f7068e8c1d381d18c273e8b44c71badcf5fd00953b5083b14b62f1205d44ae182264d9e172a601609d0525230976a0b10d48244295c294c0afc060167149e1496073e38dd3202c70a47039b7a0852198e102830f147e1abd98ba263fea24 0x743f03211c0cd0aea28fc06db79264c399eec9bf58f9b76b8a9196d13630182d005d9b2b0558539adec57b27e03810a4d081d990a3240c93403e174bd2585004086381ca207e8a9a15eca674c90ba4382e01b8015060428192ab0310564e6036e200a0248eb05318524297c0ebce12eb579a63840a9091789c65442e5056ad21 0xcd66ca7b1046de0c080c26064323c61f391c00c675147ef45662924ef6534299d7a2992174870064b80851e34797a0e609c198470031402ba8c5931ebc209414ec275730f2dcc16c9a160ea675e8a64982268d2e5c00c86e3064471e3b2b15d4e609c1983162ba1f81908e2228575178210a36042c1f0325560620ac01b62f05 0x2bd351d3d642b3261e481bdd758e00ab0b92f0730f7a0281a6c533bd54d62c2909e9ee4ee2eb99332864480c563a442574418bc257a8af3c2136dec9a0776428f6a076ee898427288500301c1482638be6caa48e5026027d3582a188b161569122029848c06f178190c888a0c1853055cd66ca7b1046de0c080c2638bf853055 0x889930101b1c20a0348b478081404c2b3ea8b57a0741fae81417c8aa03bf064708f18082f11a40004c0bb53506604c1f90e013717e53155007f691681e4c357fd9e5d01985f2a61028e0c5243eec6a3c63903440d623a9805cfabee18262429bce4214d68f11880c546360e1c0aaa621d59a08cc0cf24b70c287ecd42399a141 0xffbe01614723ec508882dcce64d2862dc31682e02ddc46afbc66bf01e1bae49b0344130b60e0f4900619a6784c0315398690544e1bc6b421624098801f8a7b2fce3526c2ed2a580014ee0ad2d00c561c0aaa6226c3684e1340e689a7504002b4fb1b317086003788d03ac03335a218f1138439977a260c98e014e6ecb6612a5f 0x80cff076e150ec0bd4b0980f06850112a5b58dcceac022ba011d50a842d35d40dcc2a0ccba795324ea83330446e05744705cdb262e3631980203019fe41177565659be0dcc50f0c8f18b0a018a48802661b0921a41ccf33fdc6c5e99d42dc11c64985a1b54b9d8a7f0a486ac804cc1cc04000b708408e3a81711b84d8d600447) (l 0x1f49782e1201945c10bc3c0fd0033fff4808e963678e1b664900b8be095883c7028bd9f18068574190482ea8bf414f8b688e0d2a192cf835a8c42110acf403101b6718bc18b145caa06c18c062f0b300cfff1f373b2f33e82a21711193024d936cd52410089c15d1200c111cac85d6a137454715080645aee968526031030c03 0xb81c5b025232b88922a95600c46b2c9c8a2144513acccc94461288556880e2c5873b5b14701006a91ac061f46f07e3b46fc070055815898bcd0e344cb075631628b8080c081f95b04125926d0e0068a9a480018083e881de6018585f25d515405009a4802a28712f000008f6518488803cb520441ec2ba1951ca1c0c29341bc 0xf825b13d05a01d11e10020c4e0c8f694d481e78c2544c505d266b1c09d6f4168074c7131a0155e88a89da2602e09879abbccf2018ef408003466b26d0e03e002a20089a54d2d03dffc3678ad7a98b8069711e823c2004189c1904c7ec6677a65965e850031408aa8892ac129070170073745ed25b06568aa55831f4d25c8a85 0xe1b443271824344beba38503ea04d1543a045aeb041834000020545aa2186b0c48ba7880d06040c04360a25f88b254d034a6103d369aac42269e8099f61a6c88c3e04c0699720636dec9150019fde280fff9ad045fc66c20507c0054401134f40028d67c0054401134f4009d807da40f3d3523098a2a2174af44540e0d1bf01c 0xdb18ecd5ac207130019e488d5f715262f85a21f762a3c1d6c524c72f3415adc10e47508827d934a3983319e0dc809dd65ab5fb681a1bc06175885186a0d1d18fa8033b3481d011d0b86784c04c1e45d0320f320c2afd8c00446020ff734819fce2f417481a54407ae1c1972de214a701d2038182800309833004265c4681abde 0x6387153ec6102e05a0e763170302031981315ffacc501fffa9c46f132e0346790306604c1410a054bbae4bf15348b25d09b0f42cc28128a84041c0c068af053489a98023a00c05ab7ebc206b6784c026d9188ed45daa884a0c3401c31405cc0ac0f52f343f21b91287f05f06045de5a27a015a421edac7041bec9a50c8263c09 0xa8d6af90eb16c2b0f80067d1c153e2495085a2ac2317ccc415675561aa13be837f901f60ba01315ff00975b3ab88dca06562c2ad8265843861a46260100c59e532c127199fe2970ca417961e9580baa6c40a0aa2ac1d16f4d4d1858724cc4c3043cc06020ec10080002a6c5e2a88e2a719330662e858c5c4bcd8ca84998080ad 0xc83a041834033c4a1877986c3fdcfa4282a9d608b4240e806c21140c20c3a2c685c130f403303e186e2fc541737118e0a2f04c326793cd22e91454933331123288c40a2229f02be03db4448cae234f4a4d9d83332290d1587c02313f83f9d863861078aa32ac5f9a9bbc1692c01ac9359d24758de11841c3532ef67d05e42ea2) (l 0x330c7159300174a65cfc58d7470a07d5832b982c23cb4590b82614ca190410a040c20e6340d2e622c8f2e994412064c683a0b0b0642e0985de8382e03098a03a10020faa09c1903164c7a359c62500c700c1cd9c54413646a807be9981c3dc58b1c67546884c0c26280e8419d01ccfa235c14eb00c2850b1a18d6e01704c0fa0 0xc3620d14f31628099746fa3d05604a0a5827cc0635ec2f62d5e413c3908060b32a0299c61b0a2f46b2b94c865d1be94047a055785b5b82f62d5e2aac2a9ccd0ac0a580688e218208060367b0bd9e429ad268430cca1591048aa5044693e286c7d11b804ae7a2c2a08190160db0a27f0e421665405300dd0206606383008bbcdf 0x87309a26ae315ee27a11c9003f08004cacd6a54964635e49800cfff2a036a14c73508be41e385b4473dd40a3685ecf8fa250a16343960c2068e7215668517b0e613977b0635b820a28099758b29e06837d10e8f40342081b00c410160513f87210ac1666162968105340d066b53ee4f8cae409c66097ec3985ec18d4101600f7 0x7c6a79655890f8c0344703601828bcc35a9ddc4ec04c988ce9e41b00c10e834624a79040d3c8a50289c1f181619628d21202aeca934f0e50a20196156ec300603a108a144241931a1c7fd8fdbf61cc272ef60c6b7006cb024b57a6a831df55d860a0de2040486624af8c58da0688c15ca640459e404c03f7c518a92754b00c3a 0x1481ee322158e00b4cf632a9a224e38729601b8189d8330007a6020ff738eb3108031d38e83e3125110615ab21593b0de00c74c1f381431ee1ba4902dacc02b0c2afc0c014367f1824008642fd090030010c8640bf42c0c3289c935d566f3e34d0ccae8d7ac60bc45546818190f789191c9093d0aa0068b39ad504633e080b00 0x106c9b3bd8c63af2a630482f21b1112520281757bca73488918b6862004745d82a0c0e7260806650afc5e4362224a40502eaf794e69112316d0c4008e8a83036e039c98201994121c258c3657b09250414c41f44ce15d1a2691a87ab4d0c176e08e0b6bc843c6c565b3002293d4619bc1997e346101c0e106c8baf5e50414cb3 0x481ca9b516ea68744c28612079605f7483635e5220168416298a45e42ea07de488880621540dd0b5b885434ca8612340361a41a710162ca6574113085d42073830709f00c0cc03fc3240ea48061994178081fa1e0141712c60698a45453206a2eab663c669032030b0c1431efc9207d60577fe26a104b1a2ea7bea24081e090e 0xe0f6ae532a4a6091a40a810843e0fcd0a072c1840d30d46f0147c6790b21a29e6a689a3080461c83541b22e0572131cc0a20988532c0f79d9556e2f81838faa7a603044467fa74a6b18d16759ba664173417388430eb01421af0c3e48b39cb2610bc130010521923282b6c1a14842b5c2b4c10a1a19805679da06cbe30e14482) (l 0xf307c282e0308284a0815d8300501c2379f1865b18e2d6c56f89849d6bca0c966a632a8956016000046a5986d70500f6abdac5135e8f45f025e94b0cb134038136962f13585035478153ba00032304028ba26214abf907006c0383c1a9a055068e8d9c4a87680a02fdc4450ce05742a8956998e88041fee75aec921635a17945 0x80b1789a30944280e0385ed4da8b74553a25043095ec3757b0a411020388805328c6597581efa9120144b80a827d1849a4006e76a5ed6289af47032c4d058bc286125601c00e22610b800ed1177461a5c178081fa06a8f00a00100b6ef30c08185cd9845a20ce80740616182863ddf24143e2532a5d1d622f3712013b0df3465 0x3f717a8d2224409b137c17e86a090339f9c54c37831880e618c2fce06a6f83d9b32242eabe363fc500b6806f4ad063b2a8f98ae30d42fd238b59b9313f8ef603000d124110f92319080e2da49064018124019d19f5e54c7750e31ed67a12606002067d5323085f447a607f947712b8d63034ca22a2f4e64007fb8006088800f8 0x81893980db17842200831639f4f44465964159892ab059056546b3e33e87d5120c7b954bcc0a786140c6e1d5b920a1a8ab05562b2af5290f0231e0e06201c8b02f19321100418b1ad4121a62badb43df403266524810b32049012c1fdb0257b3de41b21a9120bf42167b2d45a6350bf40fec2404bde04af6204890490573ae40 0xf6b5e5284a63e28060120e47b500012016dbe628272e7a127e57d50444e2ba8a83474622a950ce19e49f205b6f6a9480f9ccfa120e2fbb48885506a4a2207fe67129221730933a80e1a6e6a850c6b42f29e03cb07129bde8543480380917871f26c980c111004145ea345905667c1f5448164159892ab0c7f954bce521e008c5 0x430c723da9260a0de084469d504441708b5b30aa004824cf21ad0d0060550c81b6a24538470223dad42401baf280c166a63048000504f424c723dafc63304208898ff6790d68824340aa0303206da8914e11c08800fc68d2e2017018532a8601421adf258609843406b5f1a0608d28914e11c08800df7041412b30d3548d18f7 0x604b55aa15e60976360847dc4b059aa76d6b560100601c48d461a28a65b03a179836d0ec9eb0614e250748a6e58b24017bc7986daa70222d81b5d208ae0ec1a010a9eb0482002a2d4000b10135a0b15807155b40181908914e11c0883a08da4082411b4740c80900b84221b7c57789753964c200fc06d9795d573d2630301982 0xc0084445da889d30897ccb80510a28361e40384f91712c080128519128100041a544c44b16e02410c06043e302aa6aa02a030b69acc52b62a2f8045cabe510791170894f0a070518668b84422c5400094101b84cb3258093606a0869f2a01961571096828dc0659910499f221955220a5ea0a90da071461d785902bdceaadd94) (l 0xee0906d594c000081ad41c5c4d262182493cdac19f4282bd98a123c50b58040ef92ad2e1c0d489614e0d00e14ce127830443cea481c400ca2729d15c049ae1ee2a6f906c505541a5bcd6621824736d2958d4213e48302b67ce9445bb218325fb425063a36b290220764902b9ae1ee0068c10000415f6048403110ac97cab500e 0xc18a123385e2124320c2c931d3e4819021108ca8f5d3a9153505383416219c2f049888388892480aff1248825df26790d6a2454a84429c1a04d789b66b18306d87e3e55d50a6ac84468392ae0abd6b0415630513c600906d6430a2f6a06724b58b21c9b125f13882905e064150e68060240a5f37242f03470066c6d728fc0631 0x10a9094f5830798b529c2240c3c83f3a11762002a315c96b165b126a1610c75163e95830ce0e45f13889251070922f0320c2f9a01821937ac18e20ce0c824c44490321698b13142a89030f19762c3c2c2d696d414e2c4149cbeddccaec57e05838bddcfc11137a71169d1e8465d3a915350538712484b1112061e2c0ded7542 0x183e42cc1d5059e57756be183271099b5947c9e45aa856d0549eb1036718ec36b11192073b33ea4411004202a04806f66a03ded4e5cca45551c15c441a0b10036b11c1c41055a848a8c756122c7d28e0107057830bc0c8d99cdae6806086145e6dbb3c9d658f076798b086d62224f439e9162ca507bc9b9200ad87980a10ec1a 0xc6c0384f897252b1d807fc1dedd030ce18103c3a07e038b331995331b0074d2562f008040f0e81f80e2ccc205a1a7608808816e459aa67e168f1b00e13e03c0816440b721c91d8b9e208091bf0004e6933932851fee200a3040513b68b2257870bee30086812221e94c16848c6212c68069824cc82ef640080e4390888295ca8 0xf61481d1cc600671885ee40a10c0091b21e50dcd8d6408261e17e25c83dab194d1c8120393c58fbec409df812000041b21cb943aaab67d68441b5928b88351f2092af70035791ffe4819affaca41ec0c1786a21000040cc8405410cb3a4ca743b01e4152c34210105cd5058d858b98670c0826429046a2b5f61c6f14c304026 0x47a61511df141062a298fc7a90140ceb352b289daa0b2f7d580629f0c255147c63a8f2318f445958322c09d2df443c15a1383e03c1f44e9605012e367c5d4608ec164351f3468243149cc84630031410b275f88783c89524b911d48e2105398b1744d1a35c80e0414e62c5d0b230251c430befe9ac0f287812078ec04808124d 0xb44cec0106b0fb224b9b0faa9c176cc5d1c4dcc20f8149881df54844dac088d406786474bed0720781ac240ad09c6862229662e878480b7374b78e3603c1a81d6110c98c10bb850a4ee42c65c4fb10d48d97561f0946fe9f34220a4706463888083ee0d6044a0321c874b0f0370785305684e02314bcc61ec058391001663b14) (l 0x30b330d479163090a4b7208d2a61fa54903eb5ac53fb5220545768a14f28b779162ae937cfb07e0a94999468840108eba504502aee3488b4253003073d900820008236f184f2242904683f439eca2e2c454afb0df29429a88a2445a121e94c004148d48d84e0035d20498c6f9dc16f5631c04acaa68e40901c9fc611e4107809 0x7d61e2117b8546418150052713361521f80182c5a1c59b9aa07bb07760167af86661810c8d52063fd88f6564b00760335bd3808220e8b18aca70b720482e2288f4d800a6e20c41b4a9b851d82506c786621e31016a16a98383f0b90e471a8d518c0fc0f763d64e23600699991e930ae16846ff080c6c184412490a17d2b9827 0x19ec981748167ee78530724fba084e100a902405898de457d6b02f059472b79dc934a0b1b677d22889c1536dd2386d90d8b4b0903ec9f543c1ac67424b9b1b97da3b6686720e470f03a0225304482cec20a7310f0b00d19485702568e2e0c9a1ec0f8150d87b88e41c2c7f420a7312388783c7602404d1948571c193408461d 0x238582ca58511c81202cb55d20409169dac2787fa58db614454c5a18323a58f0a59bea40136021584cdc8883c0e8089da08d54c34300c162d0e891125c19341101e0740fe8162ae82154716a2415be28c44f1382a6b47ec5c8082118284f18d4149daa17fbfb97788330a92a45322b391c08005880f302e90e576a15003bb4a0 0x8c30714bd0c482169f0900029354c23de5c2cc40446a21000660407ad8c15c089442a41918c2a0c410c0214afc5ab408ddf80785dd26a88f200f0285a38c84d51be417b903b44cec02ab4a17d4e800a1e6aba47010ac8286a04855d5ac0bddce6a78cabeb4089c0332787fa6d8019f687e0106584d1b75c1b6c8445800f03a02 0x8f8480720483b80242d04804e7dea6a5ca90e42d4c2d3cc9392ce2bb2085e0cbd21720a2f201928284221120e63f16203036b1c93d7a607e3cc11080236ba414f5e26b1100589f98060f303043f1127968325c878c285e63b61b58883252845a5ae54b8a439041b0e4b9064a28bc81f5a0a11ec1cc7e030085ec4cb7f2d127ac 0xa62d7d717a17d30e4710a2414c52f16b616d106bc42c291c1a77800c3958306cc305d207e081e000127e65a051f0876638fca02b610dc10ccf9216ae1d37161f85d31f40048904b599c2f07304e344e68060d80a8bdb07226494bfcc2f79cc045267fb9885a3c0c718c620a42f5011443979064b90f19cc0305963992074d3a4 0x2a88d04437b0bf0509c1c9588575e13ef34c53101ca343614d5f201e42eec3801c071398bc8eb7780f12221e94c24603010004145df22a62f002490b6a2388024f81e32f0670e64d457189ac4218399202cb16c600919c275043f4e29f03c65e0e6458e680624441520b13f4be8537ada80127c0bf23385e0e6126220a277c15))
(n (l 0x6782ad010cd6c2080e7c964016e69bd1c40709f1e75ca07757224397380ccf6126671714937a001354024f3a3393d7f926a7e68ea083c5b78765996302138382dad2723c5724e50b8a43924de8ea1354e3363ca743ca1f951864048483c300cae3dc5791688e566594a8ca43b284e0e3c696e48805b38f44de31a439a9687645 0x2e589875ac444905ff096001c271514020215e4351f21ffe118a6b478b776308f44de073af0b825b9054a0e29a9ae58c278d0ec8a5459c46a9242799b780001cac8dad728d4b06e84523adde5c69110f4a60060a6080020c58a2e620d3aab34020381db47ce10f0a228c302ad2229848cc6431611b0dba066380fc3ebccc5256 0xf1a1d914ab32cca509c1c0136b726e80210f40800278858517e86a238b582a28180104996800c51fc4c18666016cd30c12201f8540d007ab700901385682160a5d1f0038d8351f3417fd66dd3f148989aa46a148f19cc1a849dac11172028451639e40d205bf847b0a96fabc340120576fcda45900b7f088e28b16f61036711 0x226a48d83faf8b078351f341d614278c32796bcc7e29ba0780894c09c11a88a5d0c52f318570030085485bf8323a5a54b80b02fc50dc1e046a569a18f0ce85b1d2f521c40781d6953e2d531a88927cd05ff75661141354319f56b180751805c2770c19f310319a63904862a0329a089d3c47787e01ac00475914488a60023104 0xe6352333050a4e072c0fac29ecb46a6750104c78cabeba10001381447c9a6b9864a03a90422013400e0f20f03ac86045704532c0822785657d03c0a2d5a11ab4314bc50551845704532c082278785641595f46a6516112c1108d4226e986863fa088790700f03ad532185706a22482ff141385e633eac0300819a274824a81e0 0x103c5a58d175293719c21d9f94cd2fa50048ce005320e47e1046377414b4492d6730bc150219cd00c3e868802124018299421b32891171be3406c28bde45652fa5781cafa44d4030096cd38444a20a406f1b514598804831814a472b0628f8001706fc9045f410b50940334a019845b2278da10b449036f5b044c0c1cc78e361 0xe1fc6320025a07e0608034297322e3bd273888c414936ab212e431745659689633294d43cf811ac2b03740225242c823395001ab3e0ac4f80714941b37a7269c00a588b8df418bc3cc06004c0c0670400928911490b124441527e94debe84012119dd2d35f9224398297b48823180172c51982f0673f3464046248c4c985170e 0x60686649280c0ccc71206c96f96020237bef535252c68700be0d0b0c88572da78cc046230b4d99a4e9831b242cb06892661f9e4139613aaee0cc4713e078d033980226a7e49d05944c860a4e080b398c66298000d82e3d3920b1045b63897e5532ee3e58c64ea1c8c1886081a317160d94b681414c13776c0301a606033213a9) (l 0x90126914d0ac326028cf9310d26297928a080301bcc0acc173646106c830008c094c0cb137648f868f8fc3fd1006a424c814f32090c32d1bd0100a2f398c404c21fa0966000533319204731e423b9f3261fe1b33a810dc2e5cfca7956a085c99f85161f44e6bb6043f047b4e293ae2c047713a82378640859c611cc17fd56830 0x120a5fd417f4231fa59011f5dd2d35f9224490b105277ccd8468348332ea144f530120c63992cac1b6781966203d44123903fc0014aa0108355ac0d0cc02d126f830b47b01c324998692b81828720934864433a37e23e9fa4162008cc0b7733192047f1bc07eed8801ff04c3afeb6a3e05f95a7a1669033ae06c07271d4c3108 0x9eac86c41a282fa30506f143ab12a0562061badf1bd283039c982029941212ca92010042e0300c06c0c3e84004a8124490431f94f2a6690a5f4cea041638fc2ee8fa1a206019939a1c82e7c5566a0424eaea02303a5392ee8390660609cd3caba831c20f747d0d10cf73036e1e05a4775042c130bfc6d451641396105b8d0731 0xff5a800b0d3002d282c699ba679de409581242e9c2e8c121dfaa468ec2fe75e88e42427828099746a1eaedc26837d262a82648109e320b5365c84a10531e633c3a8540b3ac92441000002644e346106c8241a6b49a14049ea350f576e03000813765308e7864b281ca10062421502cea32605304f529961b0a2f048e4965299c 0x21034055fa8480d297a55c1ab2b06a0dc4c0223948cd58598455ef341980384db0c339578aace6d0a0899a1ab2b06a0dc4c02d5847208a34c79048b5229945e51b82688ac1a8175608f64dd234d1509091a41e93858f24bd41cbd25159a0912cd740ff9f4f4920186c751b0a7c4f030c58190018db103579d0213c519166347 0xa097c246904973e2833bf50d294ac22d8ad43ab85a05308e46058e756030c32b06a3bae745a01a14c160109260246d490bb31b09ac40938d6e49f13c2330450e68dc4897faa090e468ec31f4123dfb2f2871a6e00b29f13c05d78345a58b1bc50034cfdacc14106ac694ec2ae300a466ac0b1e154556560d467001861b559f5e 0xc130901600d98042f8a2b44b3cf124770141428022b07c338a82d9f5cf332090050996a1d58097de43100002113c42b39e134a820003a7292f3715e525e62b042000620011f0556a1b466a06647d78e899301139d74021bd2a0267c99e7910180800247420b019e5024dbf74dc2fe00482c000f828d3343224c90d0b38415e48 0x86804d1105cc643382cb7202800075669b4028c8c7087c32d8108f04903b53c3527984603042044c3177ea253408d4187b31155ca35072e616cc1dc3c1cb14779e0423e60c12a5a134c5a1afeb108f9830c4d4408c0a80779a58bbb0bb718ebcf00cdd0cb5304b96b355230bf86d6813d3410aa15236586622262b3ccea55498) (l 0x2e2635c10b18cf3001b160cb3c1ee5e3c92f494220a303f50cc9023704698964f033e0c02aa17c146162914122cca2c752042790aafd90081a1d344123de50aacd40271f58f2c4b13b627a0693589d800803d54497c1d6a8aff85d90e252207c0cc84c4dc340011e4114b3eb9e090cc8023544ce2a0b3ad0f85f1d90d41fa9b 0xc79b8b32057e8960a0182f43b971620a8d0231ead432b06a0faf6d81c28f04911811c9b06c4ce1713a808c1ced3320922345d44b551683e4b00c4d814ad384519058d020c89eac926e65568184615f8bc72e5e3a9321bced566a12842f0c97a8cd72c12d6b48c28ad03c812259f4ead6af3874a3477408e3c13c33fd5c066040 0xb2043448510735880c012eea233e216921645c42405400002043288399d09645c4a60004987fa1006438e13c58cfc70c1c08266090f30854c80b07d82e2b01fcaea0117c801fac5e9b7ac24f85e788e04603ac0c43f7d1dc3fd660119c71244681204aa35508cab1b5090469a3b8bd0125a5201f6d2d73c17960602401431ee0 0xb184051911c0ade841242cc644118a6207810147c138cd32c0f7f4c5ee033a45333cc067ec9a14882269218708c72744c0a2a1005ce2832225a660209e55621c5146b0e20946a91a6076147cf17c048410b5154046a030e39103e09e42329a682c24c580b19e60c0022f5d07a798032e381616b4b19444989c1605c424000010 0xd1108a86257f02cf1217a4a09fd2768bd0c3920085e2a3951a89c899a37d024a82536b242768a62cc5a8b977f02d461d54f3141946467c840607d1f3bcc422cc2997f2aa2bee856f3154048410001b41a4ee504cc07faf1926826959cda19826b49a16b477282319e6a1eaedc05de2f6cc179902c2029d3449900e171c278016 0x6151b000e89ae345d408c62417cb5485302c4c631a111e092081e39096689953323085c644517840080c6c194442166e2f88400179b109480805bddb817104af26e821da2098e305a64b30f51fc5c83f404ab360200d30730cb348e9ec591c6cc2a1358474da0495fa93b434aff15f4fed3e291a469a9182f7c0926e0129c9c2 0x855c0e5cd2417d990be770ea51101471581e8340ccba350fa2e440f803bc0048c64ca35f19908e418066475250e440f820b34d5c979230d4766496000920200e728c2c13c38c4281abce19c7824811b6808b34c120e45f1b7afa87e49f94296386c1323b5bf0ae23f497e569f506c12641181d29b1dd00efd8b4484d0730d136 0x800fc8c0936fdd7946e0332bf87561679559a81151d4a731897f4bbaf405fc12150c08b355058e5565913c4a56d4a3e9c7257981ceed17a648021146b50962f8087cd3a0c2328848000821540100afc42c1850819112414c2a3e6e9d0c35501e84802825550c3a91dc5e8c7f8285e8773b140c3c208d41dc5e80a1c14590aaf4) (l 0x4032651986be3b334c2420855009844e3361d63039c08005b18d833f1c230954330b2540119c06acf82b0a149c1263c852508ebe908d604b528664a18ac3b154879020076326000044a4095693040e33810a81c9804145d2414c04868288c36be786aabf9c3aaa875118627fd287104a314abcf2440f8c4b30c659f42c809aab 0x42fc194095041685f584057d6231186464f2007f722f41cd5159a682c225c15ac6b01261669c0001b1ea820b4202a1875208b0692a09f1a00e241678be7765f62a2ad7c0601cd515926a4225a4c2cd382c028cd30b000023e520431e81a98eac625a02861cc80b3a0455c2a9646045d483555fc1b7c355d301caf3c1c90eca0c 0x2043f0f1440675310c4318c4fcc24054410c1d266c381000bf49865a26228f8ec591098480000204328839c1480cb85fb8b75bb82fcde639e08c3555fc5903b27af8748c2aa6260c012219a68495580931c6f17de100121042a85eb06942c819dde006362015001ab3e43a97c0f80692f5aa003567cda86baebd2304684f1b60 0x3af610f352d88bc4117e9b8415502601fe28884d8c0b0c070642f53c652222693da12418063114c87dd14c108f983034d004f31521d43f1e637c52d6bfb57d11a45610c006852e640a62a23e809a105ef30210840b5093b7982ffcf8af1d2187c0e105fd81df8bc441ed92725e480210840c8f1946690200658a6718fc3f3c1 0x744b04807fca600b978b0b441eecc4191920661e6de374e66184a98692704eea6a93992058f08000189f9c98920398c6c19f9e304c303cc9266010825d87276c32510296276c3257d6b955802096e5a8b4fbe6210c94391126fc57dc7244c108f9e4011064a9c523882c400fff59ecf3904b772a8c94391f0685ac47cc420387 0x8341120848655947ef8025f89a4861746e6c17c80264a01a6466309c0236a3e0d0bff50906dd37a823f8611912134c81206d9b6024ca46d402d3e057051f07b964639b02416559ae9b03e0290ae09a464448abaed864a3d9b11b0206307c306c305cec0d75b11575d526a518db02b662edf06859969120e6bb64ea907f1bbca3 0x538404c2638482e895e1340b04678c37655a4082678d84ec9cb44021866b7d6c46c16602659814e11104ed64d0263acc31cfd083003e622f90283b9ebab8142c7090e0be40a0ee7aeae04e121c218f1d2029a610bec9cd59486c0683946463915946efea03de714130cd81014ec1fb430bdfea1a766ba343c615bfd4fda4d500 0x8d81fa4bf26c15c40b15a69915e77e50c431349f84d4a9e53b09d91968e81b09d156063816244b22b9e10748cff4484d11c569dc40e94ea9036c016229190256bdcb231c12466134c42ecee0d597ca16438097e69801b89040c029ba095e0876ca24415c4fd0d818e20c2918d068f28c61fa77479630ed7117f42eecbd580a60) (l 0xcda1992640842013c2693f690c66099008a9787938d00840e1e074121a42647baace7f8b320e5ed057bc14146343b95f48f8c936cf52c13007cac006852cbe50b17547701438285440225e43828c195d20a027a429880f19870a093154862da1990c8238b8b0600a3e300d14826b27869842e161d358c00058a6c2fe8441ecd8 0xa2cd88e51b007c690af784df145dc7d982434c4200c0888729946136d7c3214d305607699000896ad42c3e1e010861a463e0060860801e666311fa0fc4412904bd8bc81c0d88880a05d47710b4e98009cc745bd193ae828a2857a52024448ca304001062010988c47218b6866410808760fda26921860bcc0135dab253ff159 0x74a2b07c03c09ce1cd7fc93e75c8b901bb01e9ba07a58fa05904e32cc9e15942b24318009234a8787a922490a220ee2e812206c666311fa0fc440037bc807011e440783e1a012c69042b8789860d8bed0c4531100f660611880e6181435fc6940fbc25ec5e42ea3b93027590d3b00c4489103a04a6a44025e4081e0e13e0d80 0x3f8228a600e004c8f041d708a445002df0b310d8c01408101c211102680a058bc4d614428e5113a4c8665c3681f043eb88b2031e81d2c181583e01e27cf4e22f224000c3d1783200b941800060a7613bcbc3225ffa609346ec09c2e44cc3b481a38eff25086007a04eb4782c14d2620bc10afbc105a649724bba01134c321f74 0x343bc92fc7cd7c580071b8b807bf819e8d03c3648033fbca34d84a0260262301d52314887a90230214c207a6d35390370312cc90c3586245d23a81ac0823a8384058380011a7082d035c90cc8f789f911e435010db7c219970c046e0da16628032f234b9a479404300d83419a1808b2030513bc2280d6a600857406b77969051 0x4e040fba0b163112244080b7fd45c7796f08c463ed8c645a39e602eb9970b380c42532e8b40cca0e7231780800260628bea4689b9812a0562190ca9f01c3ec9f543c3b61c80092040e964f09006e65160e2330481909c026af198870d2314c631e574339811b0651218060ec0044b93d2971397f00a29e92bc009b8ee00f0c35 0x83bc6f85b2feb0397a24410026112e7016652a508816854e00e0c4f3575c6fdd248051e7493244002c0fa18a6ba0b173da14c3c5002577e942d0922440101f2448827b4652a48002d74162d224400215d0c8745d1e6884228a9204437b097050023cd22e9145493336f01ca14c62c08190e313c79a45d021b020fd0ca5002441 0x1da0788982488500b864e0861d8658dea1a88a027d8cb5fc288435236138529496e5c02b7a70158c5e123c959429a7206e3b87e4083f221909aa7e01a91b09c3e89aa0c5b1d8250fe0946469317fade9c05631594e41aa23a9636300d6e1e45fc0060a2341f915c041f5567f38c5ae4861904a462802318ae11813dc13cd9326) (l 0xc2180600c731031e4644ab89f1181000840e3f00348c1e14422dea45065a5a519094a386d51961b4270df20ebaca3c9726468dc306832dfc4d45c88f2370d51f605e898f5bd5a2ac60e1b6a8e40902c6b918c387a1acc5ff49b8096f56326a3ec5e1389eaca14d23c9c81b8240d53b87e03fbc7e041e4118be96d36601a47256 0x430400109c248300299e92349a8af1f61b8099dc32e6189e27de91d40d64ca19974c0291868dc3240cb36983a2e169889d58e2370c96fb26a128098fe1b673c0062b467f3a2724a96d028a7a52e1b24c817310c3c45fed9c4604002060c2ed32e0dc5c0000e5f88d094636af249b0723e828b09846a369a18758e43906e0663e 0xc0c04ff3e8119dd19610c36567c42e27d8096203c684d8390bd50206438a3e31ac1307a7708a1f832e1fde7807269b89e21841e31e462118ce54976a9c752560401afc044e8631816499b7c0654502ca260800224821989af5564a8f348baf000d6041de405e46ff20ed191fa0a06501ceb8ff190406df010dbf8789519e044c 0xc6f08c7411a15a0242b73e03737ac9c52d6140c0ca70c0a0651318c86010ed191eb9b7c641971b6f3c0791c825161b4271001704e9b677d103294a0651318847ba1507d04c0465258b89d41c88090e40986d1964f8a34026ea17aa01844d0010321d13038011804004d1a0467f291e4003ca503289c86318090b884624844 0x6c7743909168909a2bc8f11a23071c04bba815bc4c0ccc875cd141b0a8c260958f46d9c03713dea4010630554339188631ccbc17607cb6a1604904d10026c118fa05c5dd0e42bc1c84e05ae34150310e1b2c368330c2cbd58e04300c1d804009608ec025ea8269807888c08050b00136cc9d04e0740f00285886d8507095e232 0x585da004c9a4601993ba01d7e68064022490216300da22c0190b8872b90641863f9f609fb7d82e20a1e0192841ca94002e04f7acadf10b8c0b6a04b48eea0c7b0c7726097624897808c065400078e19e6004c0990fb001e60101de02ccdf2002e52827ecb01806a904615f993b323721b5c3d94f356d169a880b01123c36408e 0x361f8417b6112780f03c24584c0f91e1b240045811851700c82a2e4924085826984461e03e7e49d301a4c9da0e44068462649b01d2ee80778c8704b3478ce81613213c579a705c501a391b9623383231f43658095cca2e26586118d09161303e025dd417b717be4c82899241b45cc600a06dbc030adcb0026643814fe5049f 0x32cdc0f4b887b02a2882d1173b5450b58c6a5a08d8c611bf12bd214f8bf3556198a4e350a41388d93ba0282564638efb02552c370481721485704827059d000f88cf1a9f988c9c46c50b028e238fc90c5035c00dea4010630594430088723b00143c0321b8b9142001f085801b24660243270d7072035c05225931484670616) (l 0x9a80cf6054a804d26c5aced0720dc2bc0b0a22d3ecc945d0d960a5e6c0260f46d9c7e2d58062801750cc10086323c720dc111b0a460a3e3608a14a0146f91b4270105c009cc9089de4698348a0f62488074d50645bf845df3502f43c22236d93802b3ea6152fa94a014e707b1f6051b0128dc0023070ed00e2704b90e471e830 0xa0370350ae00a9114dd086010348958242d07102999a30a5e99d324005609f63caed046ab2b2400028fcc996746cb1400ca92ca01876a01058520f64ee82938336f81c6f2e0d40c8280334090231e8200649b2660e992725f35df00a56059710f64ee829383d5f257383d8498cc3d8152a01b7eaa38d48c84d0dc1b40cb1801 0x234852084edc97085eb391c22038bec0c4041800060064b16e1f8009429b8394de1d644040c1e514c500a4b222313025480370480037a04ac862145c9dc09009cc8bfc80826a207296343c25cf8863a8c1c5c8c9950a660a5e388d1cce9920c97002b768aa130a0d3605a5fd23a95ac1e7e4083eb832c8e0f98208cc794853b8 0x41a3c2238c402c5d93e4715f5328b0896235089b195618cda144ba1e46dc201946538325c878cd21d41946410afa0e9145a64b901a26c04d76b0446cc0507701836c3480a3661dc193e8ed06478c025c80f9c43199cd31936b901a2f8916fe89234193a75941f60ba13506604c58b10e2340f6c9b3b06675f21a00ca0d2a0348 0x78e8c4013830204d0e63c6632041bf00023be60a2607b3fc126332745d0108affff8d20730d23c73a002000010e9be681b8affc232b685632bc602c8c6a075db88527a98319661329a631006534029d04ff7b0c7336383b5899100042b458a2604c0f899240ad2e00601c089a3c6b120042589dac36004af2c09550008ea8180 0x1044e6319762f55c8349e1030498cc1098c029d83a45178da7cbb900528e42507300c0100ccd828bb901a20b0426c65b8bd5720d22a404b78ca5101510423bf8c02219944f1326357dc68f75d20e8d23609022640e90cb366457d5c6b18064330200038317f71308c7448e2f905b44972ce4d7540a0ee030111f1226b3481a2 0x2e9324004ebd193214000ac06ad86d96132ae604ac5fe3ca37030ec60406db798818c3360e23031c165862800f536fc9a119f190d2513806306d54f10b0485a051f28d4527b90516693206901118c02a045d759011f45177210756b0d21b0f08bfb36dcdac12052be6181ba3a614ed8c31b4f96392e253b3187f8198aff82400 0xb60a03185700950151f0370483b837c14117bd864108c7f490e0b80480f82228821cc78c2651a80329a0033c4acd28990c020c902d5c47c11b8578d809ac1e1485707101e07587c0cd0d4033c160a003d4e3e0ca31091c4dcd1156183c12143ac0651a814fc05a005e9915701e04834e03cb51a9838099417531804a985cc07c) (l 0xc1b24ce6540dcc1c3c60f06a07580cb519245045eb9c4643d9350932f06300958bfc794f42e71190f615c9a8499244e1f59b802d4901c9f119049a166a3183601818e062d87070f8120ee0571e23742653989a303540a400bdd307812009944e4d4fc84678a044c06502548601064b88e04a84cad9606ac1c3e04800c5b80df0 0x7ad40021132e10bf052622a6cca9d821a4b0109a01b069c46132a85ca0868a2129708ccc4edfc8fe10e040c62360fc012a3978845321410b8bbb06b61ca0a6e6f0b82758fd10378813291434c065340067a1e80e73801808053715d867f82202f02ac62226a61221b6eb160f2202466323d801062f03110430424181114412c8 0x23c138060d81c847827093110513a0040c265f2b8bde9828c067cc40c6c1e8629c66010331a3c0f50586df807b3448f92784993b61c86b19a15e1359489e1264ed8721ac23cce841898c1919e497da11e4d8ce9619062604c60ca3534c1974ca458780f80150f274c0da767a1b2c717e1a64eb2a3ac058e9ca42652790d83400 0x2908f0875020af334185a6ce71ce0301042907b09313869abfead0026dba45afa9f2530369d99c814d120a5e0f2fa58264a57ea3e0a4479351ba09c568480e44a5a3ced0271f413025d422564900480e45a66c31309945253036871944e4834e1c84704f2f6c7d94587d51c86b1d307823c24b13806097528bc2276c8b0723a6 0x2905f1362bc138bfa30801593cc2d4e1063239c2e07f8960380d044c6870487b00e60611857e1228033698758792e6b089407c00730037920d143b01664ea8a510319115b3d8c4062f0308d6e024150af0be160ab807a095a9c1a0c809a3f888374c127ec0a84d611c64570520020d1f517500081b7e5828129f66680a849d2c 0xf66893474152d4b2769110c20cc1ab5381d08328839cd2864367fe1031a0022741a6090230381c036054718411929caa1aa2944150d5c11e1442cdb2c3a4e8470419a660a1383306402402149308c862b829001068fdf8003d2e4a0a4e0fae0c79d0a0aa1aa04a55386b0c22e0ae02901a004735a1c83138330ce0c824c862b8 0x663801b91a08c8c24445383406adb01341cca23f8b7c106e9b66093f605424c23571190a40041a3ee24e8b20569ceabb215840fbd4d811e0e65108374db3fd815093291c9f6689052f0200104d45840a1992919e0c18b6d568f066197f4672d39250cbf4248c2c736cc932918e27cb1c83311e1441cdb30e520602036466343 0x2040524914c141168181dc0a9ec30140e8004830b91721117161421e0301200a08b4772604173ed4020c33a0ba0fe0c1f462e2811b60cc86620090f332090eb07f022321badae18c8724080f32010a61202a6fc001fb0832900101a2e83f9f6a8b93a75d37e18294941ca31919aa317818042301810a8241506325250c584609))
(n (l 0xc714d20000242a85a8821f3138e98e60900ce8000e33c462930c230a1453715e320041c8c6a00104ccf31005cae900a07421e106170441b5ce8e281202a2d4410001f374c1d381d1ba30d0154c00dc8d2220d597c0b9d3220d437f1360fd82320707b00231ef7c7064d232046cac3aea0084717f7ac35d986118640223c0c144 0x30d41a3a31f542822d1dc705028065f480c40408e9404bc3a0ba0833cc4c0341082183ab38c0566d91552e4b759236832ce802681a07400c7c88acf2165810b246f42b000024054550822f374c4c0b8a1528a61a25f5d1c281f51f404d1d016d61e106113d84d6b18e609df00112be0c9a084420870f02805cff0155c5973a0a 0x99943cd6b9f903e8a61889741d03f8096c6678ac6fc090151542d44104d25d400fc210d3085e3238be2fa85aa11884020d1f5000826679c94018298ccb430121c2a8883560d1d642920185195e9b0008760156d94aca1023f003b6c83098b31438c20f1c4cc1cd742bc58d4034c00b34b6b825002798bca2984608ec7726c40a 0x679800010c0a9293a0932102883c0c72cfa0bc95861ea6c40a05d43a2558771d6327516416c132c1428514c4002000420444c09417d4a3108563055f4b5ec88613303edb65ce83f8740a404014d4240547cdd319a6e7d17c6385a2095205e347a8f82b319a39063820d3006895e38c7f1360fd81500744d68302000470680086 0xc7081b88998398659a44c0d80836cc2f4322854fd849e063a7cba801fa6334dc4375e34b30f51f0451a3cfd1c831c0e69815e366d81c600e89ac93fd815020043eed629000518d0e19e100207909c726098983cc5310864a210430ad60ace19b619ae009663840aca1654ac14e7a638ed640aca9610348016812cc2646b819f2 0xb1e096c264980fe3881e16477820fdeed4162098609143000e56a794ec0d819681211d90611c438c998399d034894002d446c4191461722b2cb2b0456c673aed40e7c1620910072b53ca7606c0cb409088567656a794122ca93b0ca5650802598e0e5825b19c619be0ad612f6dd6991ea239e132187c3cd984718197f5005ec8 0x92518b4a0c1f33f1d4406602024206e989819940f774ca2366150931d3c23e4c62e2b805868a0038104ccf314cff4643881dc19d6d9881804700430688793329f96b5aa431114c090b510405807d1d05d04021c8120482e88804122b213d400848b2a595a9e56509d86528025864540d1c7d913318e18400b34839ac6160001 0xe7a607658436b3a822000048245424b8085f1a75958436b1101f6e18056f435874c8109003f20ce81a48782ca0a05321affc627421b33a80c0fc7feb7ccc3c51440000908216a3a66329f5abef530c30cd833d859b8de0913289092250a329069855f05636c8e4b091010b240e4201065de08fe38846d166067d261d0833a025) (l 0xb051b30ee088067f8a198902325b6e89e0586d81c258e2e5b10043b0cb1003b5849d9196802784464015f60a3661dc19e68601d207b61d0839b109003f0f36612a644c7107f06358ca20e6740fcf3d9ad73928f942446d1003a039aa4a98221f2cdac723073188410c00048477ca4067d984689393048c47477590cef63c93d0 0x4cfcc63480996456211c5f2f1046a2fec5552987cb19ae41e500819825823b340002803b6588c258431d3b09d1264b580211cf9d91968027867dba0483a75d5a6991b046102807483a695cd890d42400ffb277a9c42646209479842a644c288398c61a220db360c9ac2a7ec6c049e0621cca867bb307c2818028009e428030b8 0xf3047629804d0002ae5a1c8402f355beb46483a1a8f1b843482d2be6a202a048410e9cfca1e14c349bf02420878c6a1349f943c298a90242080b06903453b272d5be8804ba2120373ec40996c0517a9814350323fa9e37081f3cc6598a5e0161039652127a812a63966132360c0530286a42c0c8e11e37f506889af031d3ea64 0x2dac6ebb4cd87b88029a734610c756117c51600262082060e99cb11e1442cf030d85179cc7104189c190d99261809450301ca6cfdc4610029ac24e697c42200241860710740a20e67e7904e585986c47d236a121d0a984a2840a220a27311d98e8eb908d83449c98a5e998003cc3751314121114dc570e8fa2123053304b1294 0x1b337843aeb01a02874659a6e57a0ff063220c2e1e40e5130f3a172118201a00211354efc4ccf32182938001314530486c28bc2220a887fe1b32884a2a073a00406c5490ca5105470543184538232aa1aa0a2166171b2d0641d73a2d40381cd72102aa4c1411804289c67fba04611c00849074e31d748168fae595306358484a 0x821a9c6090aee0ae641d4e49f2f2d43906612661107415dd96a0ae61c8333ac415bc666cc24e4b231d1c733481413adf4074d2b848419d00a1d60b342ca379e82d814c4eb7cb261421b354931c66750fc7710be21c832066072859f448b931153012046c1f274b20a96288ed2220d5cd28cbd98456b5381701a27c20c7319033 0x8638a05000fc28186608900a0524bab4b0a1a5615383db065f02d92dce46624c969abcef9721a0e13d4849431d086d811e47198a5fc18587dd0e095214caa9318485a80011df4082109e032aba0831910040ccf324829629824395259454026c8a8782433212e814272854758b4b47d42446d08824ce80cca9831b060bac9c00 0xd101f051af80497b21fa8ac37003549e2e8128a1874e41a506ccf324929a04a752fe6030436801e284503928382331090f3897a8452e5b2aa800680aa6006e119234f396a27f4562dad430700312300850e289cae8db9497a84532a972ed44fe8cc49cab8b0600a2221dc6d811875e181c5cac1e48cc19f0b80a2220303b9717) (l 0x77c0d14011a33808b8ab03d6cabbe02a83423464ba0115751731834af98264a00df5121200a18f712839a875327d90ac2f823900840d5ef3ad412030c556d0051122220d5cdc83465e958410acb90241a5e2866208a303f520450d523404ac9e042e1da08c0470b024a3052c632294cf32480303d50c8a4833b55484a3a0d1d1 0x214362055aae8998943cca3018752820009df01548d192e2aea2c1a564509008a042780ca9b4bbe02a8233ad51438d0084cd0304d57c043eaf38d030e08eb5cb90e695847ea2b1d90142728340a5c94eb1697f9f7c0550680657a338d204a29440eb4be0135051d90fd4563ce1b4852c028190bb09b608b9e07706afce444055 0x8539856090b0016ce53011f2c48d33044489161251d4ea8ac0708c82868e0ee787f1a06357153a90b2e41a12336d5a58d05388c1b67b681229639aec8160494012ad266e708e529966af7c783cd1d7248030431c87ea290d1d1a8aa543382851dc8888d22afbe02a9a041a0ac764e8e54338130472b09090050c7b8e8993dd80 0xaaa00ce022c0f5df11a455eca8147d48eb5d9a302700300671a0e1cd004f0581c15b0460532aa1460002423be7161c2109d90ac040ae708e424a58ccc5c99e649322e53008c440520886818e09185b0aa85194c0902101f57384723315540902110553b56d4190008af3a043051c60011c19027809123048a5fe601278082e2 0xe3c00c289d33a10d99e6490e22188cb4ba2996c10a53c943601c951d18683c15434f8a4a1282628300004133de87980c3bd4101468c1540583208e09e0249d5190470db3ea477012448f39f18689b929082143432c59832e58aa0608d01232582a9915df034234a011575160ea8901c100c928210afc046d08902960a18f70d0 0x9c7995a5870e6183020c1431ee34030f4ab548020ea4c6898a58240001182422060085a6342a948118a44f092342c518650c508cf45e4c5231091550265f087a2884c27185805577c08943474745288038a75a38d0085f0594084f033085c141b4bce2467ea1910001081329e8a24a10907d90ac2062966128c8c7e4c523101b 0xb10759beac30d0182b600cf9bc2615b8803f9f8a92841d498ff4418a8a2a540d872d00c0147c601a04b34c11d9a058c2304d4921e402218a3e999e7d60280d130b28de275db06e93ee8a64a0aae4532d87580b81401972cd057b0d0f0d5c4437843a26105c008d8a7e068151650415ede837852e8874532d8372ba3f4c494b1a 0x813145329a60cbf866da2cdb2cea5089207da2a024a824ba815b80036d4fadd312551d74ccf308c0289147c120331820090c57179882028503075004626001034c53a6292864a1826ce480259a608ecd0005020a2800020680135040010038cacc8290a9e57d664b8d63000fd0213c0cc08706160003ee8a608409d40c226091) (l 0x454345ca2a22f68d19b47020d1402dae8a01be0c6f7243a870525006f4f93b488929894c900425f02a2831c155418919ed4a58c92158bcc242d4550040f7510892a362de1572299468060010014c3620d137237d200868042931509891863243cc5a8120dac32503034794cb602ca86b2981721e050e28b51040480c940c6261 0x9603000704a646918cdd80430e5c3c9f905a80238a6048410f329c026598008cc4300a44421c099b41a3a32ab46815fced26c4a1a7c5254a8abd43899c4a494f2401084a2d415141ef40002974ef314d4f55040010021a3a32ab3814a8abd33867133691a057f43884842a6ce041a28006db1a3efdd33691a117b1a36aad0e48 0x5c99e10e834034a79a9a30b981bc0600a01ac365f18082b90baa302fa01084639500008ef93587681308c21f3c91e051f1a56e2162ca781a2aa40d147456a3e5ffb4349c09a97d0688514f2138328781d2f3c300cfa349da7c6792246f412992008416a421048410b51e60aea98a36d00800081ba659b8ae2aac90130798faa9 0x357bc90514b8901a3dd40d21e6641cb1a7634bb39b401c51604f01f9869b872e620d0d2ece6d064c2ad9d866009ae068ac204500833fd484252731a1d08586a85131d5834cc020114ac2c301d019fe2b14b8907cb89281431ee08a01034bc0e28928f215f9460402c756b5346161ca5d5e8036426ec040baa210a62cc051f19 0x3d1709b10281d12ac1755459059dc620000a14c98a2b7a0e533608080020baa014212b68420d5cbc3110c0b120ae49403306b633d3940c0346b5ccc81f4b50421888605a781c38483003f0185485409e05898cd37c9a5a80080572f8dfb44d2c5834fc561d865ea9e6280454bc2780201c5b4b7c840a78697671084662da0021 0x1a9e870148c8a14a0143754028409a1baa99322e6219ee1639851807a5860b0501408f9082bf9cc404c9423be7606350f8b521e10060908bc6191814e11fd42aa197c3445da8582aa0cd0040381a1c543435a95205898c2001018146a586a3a640d437e880352193589fb6a82aadb69200fc8ccd00258faa9960ba9f41792b0c 0xa6192128c842dae20303c5acbac0636ce4960114c0a0fcb41218060402f4f02260812858a96160c356c355d94a09f633b68a3f82941f1014379643e40040e315504a9ea0fcb9017cc69500094151841bca91610106598c8b68b04e608de5029fa0cff421d987c289c23ac1685b6a624a61d0645280463f300c0240a826191aa6 0xeb0997e87810d0a03ab0b2380901308c53371f72a012b4982402ef102844cc7a0145c86e3280c3bb98b41da4f41c8115859730a8534ea0e5f09d05930d5f3543cb168193102848d8b1a66a5003551c92dae486040600c41d9992058f3e88c8591a9f50b40c802260d0669e04132491228fe1dd20b16b988a02c385c13882f5c5) (l 0x9029681fac5a11c5086014a7505c96e34e46088c8e246a164e0c0014553c92df63a82612d2da2941ace095640934400ae9cc1976b8dcb8458bea5800672eb1412180c0206dfc66c562900c875248d0e43ed780d0a465cc1876358cea292cb00b80389d2b98161cb6a62b44bf8b44e2781340d605d6030133b1fc082052d00107 0x16000c13028300a2299501a940c1d8023e1ad64d062a12b70127509b07269c238130804863f35e525db45a90a6e1a16a352845142b4a8046e203c41702de266a2084005738619c4099ab480a3eca011b877505e898204822298647e23ae471fad804132d60f024588a16d42e12448a05af5e083e4e245dc0267ec27f84fd8a60 0x28fe28c8102d01b4d789165946fee318540e50f92182cd796d24c112a1017c054550adaf4d1df1614d25e034242b500bba8f0d30c0047ba24621823813ad4b0094401d44b4b702e26b166232134420473b375011abc8f0d715df0816d31d49a06b796a462a238ea3c2264a4b68be381614013c315ec30f82c1060d1f1163d042 0x2dac3eca6c4e09f55da0e40f01b87da8e8a60cb34304140384234025a4775183475d8c01400c2b73eb0582822f70394d14198260078c0049c46e5345c89200648b3f3402210b368b9a9005b6a650f405853a450803d36d9c2a42621818a8b228000e012388b3bc0d0e0996000cc2195191b8080197af1dd4981142daac043e20 0x7c200c6dfac8db255552c1b8b9986b8800f5be152c660371480ebb1ae6195625b50adadd4707496160060076d041f30099a8c87403c058052003645eb391046ca1241f6a4a06e0e85200b1de52621740325203714202cb4d0741f6b4c196020a370c3505803285d2487c80ea3f0b47990e21639012d005d4f4c4172cb0a91809 0xec8a18307180128051aa4050e3509191967844182c068f08b0f80b10c52c0003b64651d98c00884615f884a2704cdbf00d12a0af70852a22a90a9e49643402c2a8aa523062913c8f01f0c002c08d94032909503d5b756988c25932c02900fb66153246023143568f832691905270156a9529c5d8052e0c9a00fb658cc1e01f6b 0x941008e5b4e391814a20c12b2c0dcb8c4160a019d48f50481104bba872a6a1330a9948c5f032a29159611ea1603e0bebc213cb6899a90028d52160101464580330356a18cc007d964699330c3835dc337946a698e81b847af7ea864bccc1478a8032a658310f917b866916600561a0520052460de8e45000b00d0e3e01e02c 0x8ba9f570966201231826c1842e436c2839e008c9c10001755687c06e6f59388281aeac6bf8fac4305557d40ca058050f30655133b0042d04591a6403ed98580a703a0d9914ca3e06e03c6a90de8e44119800591084315a012c04847a8e5a030094a0143003904815b82c14117bc8676008315843e35edac16d5fc09a4b4420ea) (l 0xc9e93a10bbd06c089519d4a2704b40c5019c85d0049e740324900ea10b7c8290df50a2e0192488c52e482209cd3814fc00bd322d4c780b0a920e4178ae059637164f10b360096300e3318b98ceae37a46fb27d535824b7d1da0e40f01b86c2c7c14901a1b84e0461c87c8e1a272963438042253004b659a182ea517c5fe08ac6 0x44441fa1e01b0e19521400b65a1fd44360c91750e60054183dc0dea391bd4e3289ea3d384035e5258e4a47a8240488ab01a2a1da173400060d8750119700707742a04c1f40cde077d259000301804e2b4591d960da85ad7646d34305d4a2d244808c52648424bc027784675051d4e472c3680325dd406aa876865930a490187a 0x216e340108263601c0debb92c01743843485b8f5a20b7901ba00be68c138a102a019251e2254f65654e88440f02850a6128b217086c5ed90fcb02288119499045de364decaca80708874481119401834abf43c0b47ebc80c261100c5408b2a3f400b62d540a87000db1b1e1b161b17d6459002f6abcc13715e5a5398bc04a660 0xd614ed783981a116ab5e005b3dab601107497430a52032866a640412c4799a141580f0705ed92bdfaf203098e2fc845a1c32997153630385d63c281eed8a591cc31b545e02717b82070c060a572366d933d54365d416f720cc0318005b60059b005f6505f9119c072801ca91570d08cdd061ba64db457181cc880800200c258d 0x36d45c28e82b042593d643feded52d20cec607303021ef445410cb4a2a01c2c91d205581dd04a86c7803ebf22649b0b64b08157fc2e140ca3a0ac2eb038afb9a0eccf00041f0d20d3078007b460125936a2dd2f6a68614ba193268059f2f6a81536a2dd00675e6ad7846900e0a7806cfa814019df407010ca382d2000060a375 0x1e000981b4627f8f88e8fc2054d18059afc05b565d64000e2bee16adb62670169cc422ad7e5708ce590a4d8071ed4ce02d193e5733314070ce4f420c0e63930989515357ff545465b0ba3f07f8862ca63422055774bc1cc053bc216675d685070060729ff22095904061336335dee3dcda04a5ca6af3b8bf1500e1758ac1c013 0xc985d8c0e1408224a8a0651d0bac0e6c638056011e9507c278078d1826830dd01c07027be9281acfc0bc1b55c6fb8c431313485b84b00249c2ed495557fc03382cfae864cc29340b7536a5ed442f40a08864738a9b186e8b542d082c78500d75bc299af6ac705201b9d20205552e3a40a90c5a4b1f0fc19acd3dab9cc73ecc80 0xdab7e0a2df6c100630b9b380702d84369c018c16bc86a1b4603d604e08f34763aa00bed41f2aa0dee4f0a0dd7c8038ef13e0381b044a9650629e250705201c2c91d0975005e3e6dabfe0a468c01412792eb1d0d0dcac6880ea96512ea18a789622863dd7c2c80722e112b934300438028521b0f520d02a63e01e1a62f01313f) (l 0xd00bc690b70d301839309400f5cd0a5020421a00242580925d5925429e581c740097d15aa51ff24ae3a40c82db856011e139c542802e5b13c108ecee32583e006010680010965078d1b043c4a8bfe4741f00f02d9819d8f4ad14b327b9119bc88d00a641ba13de82e275e00bac0e035adc2585da92aa36bdf12d8426a0b5e435 0x9065002882ba771b486800408400494f6c00c0c8245e124131a55b236dca500a4959745a52943d964acf7542d44f4d629713f07bd16c1b09f01c3c80085c30db33dca55416fc080ced208d7087e10b20b867b92cc82d9819d8f4ad15083d05899b0b7e0ab6ab22d8b3b9f48a3515616edc332206e86c006e303808002143f800 0x169110749d13c24f9e4ccc940e82e58f94171d16a95921681d774e90237e46ec324f20755c0c1c00c3286904cf2c6dd8b55b0122400223777303247965b1f8650178650b3942824bf02cda2af60244803582dd837479e440f53485b8d038614c884175d4028ee3039c9820008030a209b84a944da00d62d80503d5c303245327 0x344dcce302b005dd31e1703210760061eee69ce6040620989ee41289862f062d031100ee0b6e8e9d708a5cc09d1e584082e7b2622800e65513b89d2744ee5006f64411f6370d9920bb61b7e0bae61505d32faa944ac90b4440274173d9311400732a880379dc59104f4e93a221292a4b88fef34b74816779f52943cc021eafcb 0x1564b36c7d0b79f70037b22212822fd605032113cb1e9b0262d2341ea48905df7e58b48883a4e886527f103261d666fd18450222d50a60eb858501480ca00091bf108387904f21484f704f35e886e3b264d06f92e206368b8e501c34842d1108010b4820491a0f53deba230caeb00101431fe56444a2d85b279011108a662cd0 0x6010e070025d60306271ab669ec2f994a0142c82b02ef9db4092c82b14878e82d00e143ec80840327007b2f045079610203817276d6d8fa015701dbc3dfc3b417cca10163fc8067fc46fe4ae731f078078507804062372c85a0bde5e017ac8a178410276d000f05e7007777294a01446de9011480e05c8d140b04e501aa6178c 0xf1fe50605141cac74eb85c264101b6df2c3ae32080d934bc0ee5ffab68c1248d10580cef03d1b678e8ff20ed7fcc85117e137db982cdd0050c31580800260678002891f11964ad2914406156f32b78174c175c376d8420bce0bee1bae5a522809d36ce14ed854374d317730031c1a33cb3ddc566128b222800ee5a50dcf21280 0xdbae6bf8e681e48104c7f54378d0422d52800016502292f064d05c81a4fc0004772b6891a575c1c488e80c9a3b92f00e542e50320693f0ca0002b6891a3401ea1690c7d108803be377d8fae8b61d31088b0593c84cf747781e805016146598200098183c018094882601ffd2f064d1dc98251d2da24684750ed7fc1457781e81) (l 0x62d20c57e5ec0749102221d02044c1677202105fb4b095d3a6272c18a0d59c88b108e2fa2584930df70df3007f76e82ff85ff1bde7604423e559c6218d2108129c17ec37ad2d6e2783bb41486ac1c096828de4c3c9650329d70b332919aa039100e3bc8078118bbc326807d5023c0a60717b94600788410004018a904e72379d 0x1c84ef1ba0c38b9f2a5fc8161100f17a013ca44038690382d9302ff8093a6830e81281d06988401d79671404b0108381d0423c97358e03648be92c15305821b8ae25ae8018aca80b2f32213944895858dff5f4c99cd614acadabe04421692428c77108e2ff442218d633b800828d967943ae27c3290190bef201e0446fd8425e 0x141a3c9007f40081bd99cbae114a575210e2775833302df060b6e8221d0067f3281da48d31088b0583d0b364027fdb4a0d1e4a68418960183c01fd2ba0c166856500c0e388651fa1e0008265830e8162d5ad0fdd60c3cff2620180c384cb2abe15f1136e5c707b09539ad582c2c8780b846531ac67723104db0b06d79d700450 0x100052e321bc960f86400f1a313fcbf55095d0c654f12704388cb25c455482250028fc2a69501611db30553c2ca8b2295ffc94d5481eb508c40d7f0036345340259718f8715c56320078d1b5884f58013c57c2252ac85a43da1d9a82b241e293c9e40804f80e16e12c18c8809ee050d01a6618cee52ac5df8d6d0a0c1e0c0e83 0x9c816290ae83d3bc2582e8ff1a37904b00a09428fd45a8076445910911d001c0cff5f1e427c12d6be0f82e10eca90ff04ffeb909aa6a404380d6e2e7de04014ab2201c74005d0e8819575a9095144c801425a90591db2c971155f20c112aa400295352061a8f5a846206182c3c0e37980a0b214507c4f099e0621b8be006c68a 0x653c00b9034b8344cfad3c02c00a34a0401010de52aad56658ecbf04c8213839521925a8af0178010d537891400e035a26080db7039141e202c44c101e08bdc2d5178bd79180468c4ff3355be0107f0960ba3fc2994500650d0e4c10004001c12b904e931414422601002b1520ce030b8309ae60a2988662a22f5407cdd082a9 0x13fcd20059e647827280843280180c5379279086a519a0fc8ae06c0041c038a162d442300819b4a940286524414901219a806a3f71532100b00e14c9d30b547f50700137647aa3e06b070f84e4451be2902088d281c2990bcc8c020388bfc3f4172780386d202ba4eca1c2e4f0371be4500651f580416234a0400e0146300ca7 0xa0240c2b1c4664861abe02fa5b10640cd1509a60088dc015865c66b201858e44062027f9c5ceb579229ed34c758022481100c3440fd050166b47da05b1014370a17190c8196d7060066803be1062be7a629a8044100a61123af042ec0416b560303392250029cf69100789d63f43cd68fc0c0a2988809101000418b281856310))
(n (l 0x42c310213a3cb1e8c3accd8444407e22014c82d400040181e2577c5a5f687e6661e2e18c3042aa2d48031b443601c01feda2168c420ef605114245c5ce680d3c884202ae3ad4c2d083e0c45e34401760b3732cc0adb6758b880910a0615827f99c69002cf0205178c421d47389145004488191817c2085101a600885140100ac 0xa848303d00a240531100c30f85981c00809fb91b8015304b2243d00a6e841802ef7302bb482422d7051f1e9116831a66e6057690087c0484442190e19910018e2f8240c16720b05028c14d40220805308a940d8149a05315f686c03807d280cc10a73da4400103c5341d63f43cd68f18ad09ca3a6422de76080c7158713830d8 0x3111704653ac0d5665ad50d012dab05b08d7950fa3ac58b2e196071bb364d00976021110bf903ff288816da7c82250d28a654018d206c0a84f80e08207f8e335e65190874c100047e1f70354281532214160072393a8683613e1f4341d81d60a690220220008fd0501660b1d3bcc71798241e297829bf01f80d261d10584405d 0xd2c8570f8191fb67d05e42ea3b96b27590d3b007c9781e22e0ac16c1ec9561a58623061f2b04551ec9560e3b30483c4a008c0349875116598f40f11e6a00b87cca48ec25e1708055089b9f83141ab395f20857c16ae923ac311170465620942e0c7a66bbb6de41603085f6188700a191e02ed8409828d8265830c42020009a1 0x9c5031203e9741fc8c03d2c3250d161f100040511e9854e38ba25a645930a5aabfc0a0e003aecc2e6850d9b4d2b14cfe2d8c494e0d3b904d5fd45f11c5d9013ed08638898af1740c61609a027919876398285038fd2f0a30b0ba08328071834d4970f99492f841096ac02d305e42ea3e8772d6587a868eb3b0170560b608c4ab 0x49924aa2559b12140dec3d445200d14a205191fbccd227ba07a014690090960d815003242c6870f845a8384c84e30e4b3d2830f87238315802156d225170cf501a27b2390d5ea9a19b188492af4c82b99748b9b1e0599eaba01c5e940747146242903d1025638968d16a17616d73f42600582800745828400082a10672564418 0x6192868b34d00040511e9854477c42548b570490f8db3a1c34b215d302c71316ac8c0662800328884328643e1018c4c485fe40f7309a4be1588c54de2e20991a2c3a41426c3b0b43d2b0e873a85cf88e53051f31292447110205031783158be00a8727a02cc743d0e2485c2049558c237e6a6c1235c518010337a550a82adf7c 0xa857a5cd628068096cfe2e69c0176b6418685f42921c85426808acf523254036999c2b04d5c2a468fc701961d06040c6dbc1718fe2e69c0176b6418685f57c072151ea1348c999c715001a0659b41810307e46102545a2d38f5108598e218e04ac8357851fec26b611c802020cfd1d9906c640fa5d0b22281890fe4600c4e1e9) (l 0x4a8fe04c828d920404a6c9e1024472d9895fc1b9f1cae12b3608a07a3a8b2be25674003e25161c0ea22e23b40a16051c474c03c21491823564300d5c066347b5c289946d9c7e412a2f85a27a966108146ea083e41fa3b3578ba082a01a60c44255709161f083068ba14015ea22c7a04634384d36c88f92368c342fabe1583d30 0x14389a902e2d58a08183000357001068f323cda0840180678384f92520354fe5b6f70018cc398c5da06fed9044ed854bea029681ea0e5440546e5c52ae2b05a0028343e3850b01060e846032c50306a0635c18001944333285f03178054188c397c0d314420dd1de07a014168b638a4008c5522f8e038952d31c02333806fd0 0xba156b3347114634804836054043f0d0ab5b016e0d81500106045df503be24c9254ec17a5171214e5376434fcba1566cd80f4a3e519a831fb362d5863b654be02fa869bb1ca0843d4e522e244ac2cf3575d338b9c2adad8089118a8a5102a514667a518053334d216e0241b02a113b8d7350c3765f064b250151005a031d0637 0x1b830b04f1741065000363217b7618f4848ba26c0585107104ad54781d32713063008198244c0a807001f84c8bbc3e3b0ef893249557ca152f482ada42b367e59f29e9466ad80198b8e5385457aa8b0891188cf5452883485b80906c2b8108050387a5c6618dd7c16ae321c42ad05c14103002063f66c0c765abca90d05f57c2 0x405154fb8ce000c3b00e13e25c94d8201b908b786d20363010222912cb7842122c0a1c004a268a12e1d8070db39c6040905089e502012a44b860a5ca34801865ab1d063337a8ea50b86420a197a280157cf8986499028942c86870865f808a5c6760080a858800a711275400212a458140088a3bc11fb2ad0247a1c40a071032 0x74a32c1eeb2e40c0b826054664873981030687379244c327d16f49854bea04371921b1970045b25401cc39ac399c072b94021c67a819440127c09c640d04c735773ea3cc035ca0b960b8ec951e69f377903addd01ccc9325bfe9580d8228267808726667a0416828448df8709a19b188492a6f8bd2228318049b5422b405b0b6 0xb1ed913ea07aed60020c1c01a07481921e581ceeec0c1a3dd00835281f1099e79fc5034051ff407386668b3552f1bc2d8758c426f8697ad6a004740faa388ca2e0c228055089ca76058b619960cf421da03054e348b64a37e599081316f0ec01080c035cd5378cd13109d60502d937cd6b07d3fea8e2328b8308a015422728b1 0x9d0c9b04b5c8e05993ab218c07480ebfc0c84c3270a2c9ae11488a0409be31802889a14d2f082043e27a0d739020493021c1cf6fc04511400471d824382b4a8040d1135082438e121c2290b0ade6b0210015c98122eb94021cc425582d18465830e43cbd077b068e320e00511b723199dc68a04c004122639c67600808522890) (l 0x7f000d6942069b39a0535dc003d82747961c01a1688be4d49fc6b014d138230bc264b081f9020493007480b58e1035c00cf64ab05a30830d580703cb7f013a228870631780805176309168df844b3133c3e25c021216db389838cec10552195881ee4f280c78810a5f053535200f65390812e1741a02828e7f138630d100fe00 0x114711945c30a5bcf98300cd5018597059330a8f2d5a5402b1029a7511c21d164096b04c0b18700e80d210486d716c1a5a809784231041e20abe18c332c21c145c7438741830d9821ee82c5b835730f2c3838c82f18047832393af581f880a7f090c03147c2fb8d6d806ad946dc8c666cf1c641c0f2dfc04ebf005e9306b03f1 0x6c611bf04001380176ec74c4a6f905c280140fc5fc2324d94c16437f02d2e6a9264ef0b659a26f01435ae2c4ffa7e8e5323a388ca891170c29493e619a9b6f2a552822971b04cb07ba43808051744c03f1b0970081d85890552267c858380ca4cb3559a27fd2b0039c335ac4752f01f4696a003c41ea3cdfa378a48c13363942 0x22d8f7a2d900235048a946724595cc0bf6326c3d4073862a8f1b2e3928040ec36cee5080db65b44aa25a53406e7ce3380421a42dc2580905425c20aa562176c3a4cfe3f00263254a00e3640a45a8b64ef126492a210bd2cd88b2b79f30cd50180f705ef40585eb114874797845f0855730cf4432228071fc0c9b1695b673e50c 0x4a41f1eb5c23600ea9f87c82d9718046904b17340e23553c0e28c5b8090540702814060253e03880814a1f2f08ca0bf186110960a6220244189f9096024150e19c04f8f949924abbe2f4a854f7a2d9242bf2d1545b14c59b3e66c033570c48544a9254932ef942a45562083d54400358b2aeb899b1d36cd80deca955d63a5d9b 0xb4dcdfa1144403f12029848911003c880c7f33332e04604c0044c7178080020462995aa190314625ccc620fc84816a1f29a018830a9c053166cd8066a098010c9e0c960ca64550c4ccc02da28b366149a4510129504b843f01c0c9dc6011eb43aa259f217340dc57a8e2a0653064f1c00c9618999a2a914544336614a824016c 0x226428660810a1e28b32794fe7ad1073b6f08faa48022cc132c4488b851cc8c9e5f98301b6f40fcacc40c6261730702a072190414c210a95a0e00c012285c3e152e084984050280212610140be18a8ac4c22f106f11b4058025cf70f7501264b81702a7b4d3ac1c01cb31a0b9cb31a4fe026446853e606ab332e0462021310a0 0x28136883280610854ad07006003032002bb2d0d2e05c3e942a77d05f0c55c402e1400a02126103a8c816025c024c0936767133846c022642bdc2794a2704844d8190a013636bb2d0c2e106f709e5a382739afb76121cccc90d90c88a3788ac45f0c55c402e1400a0212610816091d3e01263886c025520c6401828be42c04b8) (l 0x6405020ca002752065b12898dfc5e497e128cb515888545f023a185c3f95164bf0940b0b5205000ca0055efa1d84486c16b88647f78e44b9119888cd3e07c098318646030628f80c00fc380d8248382c8e4a25a8828a3a9c195d743366149a0ac03554904d4ac45f20242cacb51f8a170125468001c4a05950121c02c203032 0x1388d8c61c31554c403814056288aa09063048c008d46006c18a3e59249a6c20b28eb321418952e0eaf180a6a45f14e1368705c0cd002ae591510a06009828060006195c3aac5d297c2150e0cd904c219114cb8f100340a5cfd2e4a01c04028ba5c8e0710e0404b87cca4974162dfc446197c48ec8a304cb08700e0200ca2606 0x10004145dc32bd40370883803fd037906549b4382e005028042a2d8bb2309a1850a8c3a05c0a9d1e1f0288600989b140544e3810c85ae0605c368db798870c6315095a806c1dc41850b9030da00463541751355102e09fa3c417d6581141889014c020008316360122928f41414ce528c02fc22f5096b98f286a23c0c94d038 0x50a188b972037311c12ace01c4001c50070630620120c611a8c60f144d7a5ed0a6814ac03548506c114c95614875b8045af40949eb5953847c094c5856263bf01c067ab78622c06e612ace01e44d588c32f8d01a7e46668a210c4a4e2b923be11941704282a207e8f12580c4a3608a099f1006227c530007b27718c581c0e003 0x5a110ccc7e0c4311763168ab10a06a88c45c33380c0313046003fdcc5e00408caf514cba5089e69174086de20ecf0ecb0ec723e9bc44891954718254c758318982e01994ea1aa5a3dde06034b006b1d86cb04510e01c040014b8091509628ebf324004e63d4334127ad6501d765c50641a83ca4114276823623ca682c2938121 0x169183c03dcf0087420f29e8a254413233b16a83e0951360100094963407e010fa3ce4d14398ef0bd6ff1a348c32080026641d52f8b814e0d03919a076db7043b5c340940a5b8090ed3364e7a2d4b9452f89ba4392230981f1900441c5270340ba534478b91c30582ca892a0907e0069183c3c001c0834a851fa188bb1c06880 0x4b2caf341c9f6b10646c0262383594db7289c1228c147d903460322ef94cac50cabccd0d61422180156685c8d33224283ee888b1e80501a5a9601291e17c7750edf027f980e9007e8080347d986b0ea33401282020c68b33dc3e32017d2d88c34542648d31721b801160e832d0c778028092e15827173828a0b0bf514c7e0078 0x3402c5863d38e1f68c5422132238b0bb08220ba1f696d42211c006b9c481446de435784f0cff025345d2ccd08f00742217389028b9018597017c31d5841e93c220d5e2e827871990eb909a058538722d617c5c0f824c804a0a93fab0b1108e1a2ccf76b0596019c8e1f0165505385f2cac2ab9706a83915c3385f1a1a1200c55) (l 0x80bc28bc035258d0189589cdd1740207a2fc112a098fe0ec4180826a83e165791842f9a0ce4bd69182000863a2f8b82c20600983917c5cb22c1c8e999a1f61063239a47035940c10c1a1aa15a1f0478ad7dc10a565bf01c17017ace470c0091a1c7738047833180cd872af7417a5cac643c482c08895b44cec01036fea943b8c 0xf12b6113b0040860449c096a1d6286cda53803544c5ae03413647084c5ad145109b67e8b321c333ac27b81315ba53224d85d05adcc3fc097dc336dc12315a8c00c0251786135cc0c2e0e375d3315aa2eaed21f0160f428c2d193e4072e6662838dbd083004c0b56db105a731056bf4bae16d6a4a01c57df542fca8cb63f0e4c0 0x2458f4028902450980da0f0893d875925b34f02d02eb2c3a745815a4612b842e513804161e0048c762102836a90132507d58643bac1528e530ac9905130e5b12d40745229c0758a1b1a1613a2cda3fcb0e0744a022a10ba0c2a1f122c7a0140588a1945ef0db3bd48120c6a300360c026426197e000d5fe5ee9864133c066c6b 0xcd0e085731491c21322853a00b98a210b5a8c04883286403c10894c251504601a140fc09224c1ac14257ca8c3dd275825b036a7e20285d00550bd6b44c090200d8ad02c0ad23095d1411816b4c017a4816b440b23005601b15a46ff1b6f3b00401454380189448dfe21c00c145009de1b6718d522cba0144501f1fe07c18d49c 0x5029cab17ffa400f09d4424c202656eb0eb31d48c184a01a462107849149457327562ff36b63bec316f0620885150eb14375c1bafa2e483e47f8290e22e62930b34a6128066c01fd80438dfe1452342140304804b354b83bdca70ae6b854d2ace00ef3210ab9a1aa517f83408665c36801085ca2f2c94007e8848a5156b1dde8 0xc2d8f32cccce4fc12313078190346080020067e39a4b5508907d317b9bca652984524600348c1e104d2ada8baac3122298d48698c41b09f01e246a30120aca3f019500d230794d2caf34298ee04505651f999bc4fc83a28c45cc4f71c158c15cb5195c1eb0704e01953182b284c1f830003b0b00819844e3289c2172795c33f0 0x640eff10c8ccde5031cd002205815d9597c0a02c23e04321c0c9428180945b05f928a1610745485c2f85002810c9fc0a5b0cb67dd050945140508e498c94119e69832e9d7119454604c0f8e2f99c9f8055afc88c306a8ccd0e1f015557ac1019c8ba38628bb46ff170258097c43da26291a1cc40c64604c145f8d20988505e2f 0x95f4e044155633524054514d668ae009d386b0220a45c18212c04be0fecd823838888280672a96aa0baa16a11f4944e8324701d002892ae5aa6501065e7ae203c1c3c0cdc22f8140036985cd2b0a9dc24006c03065d0ad92a1ae0048eea335414261bea6f29c629518010d81186415972f25c05522f8141f407420df6687090) (l 0x41708820789c3e06b003c10b81c6f2e8960b5570c4ff93929a20a09017542d4e551a1dc32e81e3041c04414e5557dce40aaa0b28440f119a151412f90b23415ae52c7898aa5830d60f0f0f0b52c3f09728d1f2f2310199d5962705550f0b92509d300c2267e0b556891625a43378c609110518001b0672ad8470c17542d423e9 0x9700a214513e14799a1b0b70e228c2e141c024131222a2180c29d4e655654fc007e21429ac5c07004e7342f00611054b94e553e12b0d61a48b60ee8c60446c90a42b81810a4b0ab414e9ee2d1e956300032d5422710e00aabee2644dd2148572560601dd255872a30410a628ad3ea0f173148c10428165ab97b86e925586054d 0xa2d23ad9f3a0066dd90c192c947b41d8a70ae6b836f7a91ee2a65224800601003f22d41a60760f1b11083162a13b619adf13e65463805108b99b20482625b8519284007183854c0619feaa0e22587c85caa24a73a84be1515a53f054282c04fe4295220100df222e97506981d85ca8eaab6176a68a54db670cd60066dd8112f9 0x47e0cf88316c4ed9568e20386ab54d2c28cb51180022905a1ca3ff90f1f340ac544a15408603149594c02552824401c4c1011002552b89e8a2944e74a8640150ad6335ce22f011040290b6a0a356963012855074282c52021b8ce52248325e0589425015113510c027429f85a3ec200654aa461100142a57c81d652248006253 0x18091485aa17ad68981204c564600340b02b48c3238fc413a808f2069895f904573745d008066316425f3082c3c0698c80442012858aaeae081e4ee71202a3c8ca42978088b9a28ac56041b34a4a956a7e2be4aaafdc048a428644211c2baaadaca6ae2c60521532529158ac08228ae33c5ca319b20889881207fb4112000083 0x13390b0090c88482182a94028c4a2e99bae08f0b081a61f063058c1bfc4b00101e1c66201088647217aee6124d85d11309c58703a0eb1e805120498078449ef1334c023cbc496c795902c1ed89423001e058c67102b0f80b1901e048c1af84c1e4d209088c40450b96cc7e87501f15e02c4c081799640780074c20e261908404 0xc97c1928b0f8a2d496b1e91306360d1df5116a2300044ad54703fcd39fd0744700cf974709345d85801b51819cd80e8142121065f1742bc8989226252943057374198958142e86478f370249e0f33326718c6c1a8667f87c230ff003078010075085c162e04b09140d0468f0888452490c56124d889831b06ba00202c150961 0x3b2696a008c006002c4587c1e80b0540987f8960ba03c48d07141065f1742bc2e805170286810589628262fe3418f6902421c83a64ea130064be2bc01d054fd84d7b9080c23b323001a0c009c1048502f8af0023cec160321ad40502813fac8b25f06463c4c18e5ad83281910a) z z)
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem replay_checked :
    (checkRange allData 42 0 (BR.at allData 0 0) = true) ∧
    (checkRange allData 35 42 (BR.at allData 27 520) = true) ∧
    (checkRange allData 44 77 (BR.at allData 55 497) = true) ∧
    (checkRange allData 45 121 (BR.at allData 84 113) = true) ∧
    (checkRange allData 28 166 (BR.at allData 111 335) = true) ∧
    (checkRange allData 32 194 (BR.at allData 139 627) = true) ∧
    (checkRange allData 31 226 (BR.at allData 167 401) = true) ∧
    (checkRange allData 31 257 (BR.at allData 195 140) = true) ∧
    (checkRange allData 25 288 (BR.at allData 211 739) = true) ∧
    (checkRange allData 43 313 (BR.at allData 239 264) = true) ∧
    (checkRange allData 38 356 (BR.at allData 267 80) = true) ∧
    (checkRange allData 33 394 (BR.at allData 293 625) = true) ∧
    (checkRange allData 44 427 (BR.at allData 322 353) = true) ∧
    (checkRange allData 20 471 (BR.at allData 349 939) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 42 0 0 0 h replay_checked.1
  have h := step 35 42 27 520 h replay_checked.2.1
  have h := step 44 77 55 497 h replay_checked.2.2.1
  have h := step 45 121 84 113 h replay_checked.2.2.2.1
  have h := step 28 166 111 335 h replay_checked.2.2.2.2.1
  have h := step 32 194 139 627 h replay_checked.2.2.2.2.2.1
  have h := step 31 226 167 401 h replay_checked.2.2.2.2.2.2.1
  have h := step 31 257 195 140 h replay_checked.2.2.2.2.2.2.2.1
  have h := step 25 288 211 739 h replay_checked.2.2.2.2.2.2.2.2.1
  have h := step 43 313 239 264 h replay_checked.2.2.2.2.2.2.2.2.2.1
  have h := step 38 356 267 80 h replay_checked.2.2.2.2.2.2.2.2.2.2.1
  have h := step 33 394 293 625 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 44 427 322 353 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 20 471 349 939 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlast := h 490 (by omega)
  have hzero : multiLits.get 9 490 = 0 := by decide +kernel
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


end OMA.E107H2R1H2R1H2

open OMA.E107H2R1H2R1H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2]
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
