import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted from the bitset SubRup + mono5 certified verifier by @bajisci, commit
7414cd75797ba9e3ded0e6921083ce214e8ca907 in bajisci/open-math-agents
(merged in proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1.lean).
Parent reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1 credited to @paulogeyer.

Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H4 (g 7 8 10 = false, g 4 5 6 = false).
-/

namespace OMA.E107H2R1H2R1H4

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = true ∧ g 7 8 10 = false ∧ g 4 5 6 = false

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
(n (l 0x8d1f364c759b1e2b7bd8eac9d8a1cd582347ef5b1e26e8facde004919e3a456708d1f3a3a45685b22a6d17245681d049a174236a3aa6f68fa9de63ab66e4ba5689371e2a4a756893295ae6c79ab11e2af001278a5b1ea6d8dac9b4a5e0d6274356525e158234567 0x49fbc4acdef00492b18ebc9d1e337be4b759a0049ef24ca78b08d19fa4c768b861c95a4ca568115a6f02347bc08d19fe4ba569115a2b18eacbd9f722ae4c769b4ed296412346785d09582347ac08d1e280127ce85c8d1a4c7568abf2f798facde8a1cd19297834 0x41c49598ecd9b1e2b3780127cd85c8d5a4ca89b1e2af7a2a73468a9cd5827cdef8f11e2a2a43788e915e023467c861c8d24c76ab115e2b117243500493354b7a5963ef3780127ac4a5e1141234ac5b6326d3948560491e287acdef11f37bc124567821c4916d7c9b 0x4a5e11804acde932966c278abc051e2b16e8abd931d5ac01247a81c84d801247c8a90d9c01247f5b62a6c01256741c508c12347f08d33782478ac63f3af407cdef00737bc027cde049e2b012347c092b37a4c756a8a1d15a4ba56708d59e93c485b0048d1e2a4578 0x92dd5a22a43689fb22b417cdef6bf36f98fcdbe048d59c12347e0493378478bde5b9eaf66f7cde08d19e823567e0051e282347cf63ebb3607123481c84d24c78ab8b11e284578bc81d04968ea9cd931da2824cdef08d1ebe2a746808d59f18dbc9aa3726ac178abc 0x6bef37a6e78cd048d33d3b7a5901337bc47adef115a2be2a4357115e6f14d7c598a9cd227feacd08d1eba4c769a932de296d8c9a5ba32754dac59115a2ac02acde45c8d593c4a5b00491fa4ca79b8b1d22e2a4568a3b26f41acdef0ab37bc1234cd048d339162435 0x9eaf15b689a05337bd197825048d2bd2b7839048d1e8234abc85d08d40124ae115a2b8478cde571e9ad0724138b1cd21061235931d669afcebd006b37812acde0049f3c027def571a26e2a7358048d2f21c23474a5e0d93978564ed21644568bc81d048e6e79bd 0x414904e2c74689feb37a6f78ce86911e107123500b37be4b769a93715a447abdea3eaf7a4e768a00492284567ac092b7be2c748a09eb3798fde9b931d6ac012cef005f37a18724641c8c564dc57811e2b794b7a56115a2b61a2567935da30234acd9fb22f40acdef) (l 0x4e921664e768c08d5a28478aef004933801234f09eb7bd9facde67ebb362c734a571aa6d8eac9b5b5f26a7ed8ab93de3791978235b62e695b7a6993de338478cef11e2b364ca569012b7be6e7acd9ff2b794d7c6993b1e2824568a4ede16401234a11e37be3c489b 0x8688d1c0124cf92dda284568cd011e2b001247d8f11e2d7dbc8a9fb2af67fc8de9ff2f78027cef9b1e2ae2b739a5ba366d4d7c68869c8d02348bc93b2af64b756a08d37bd4b7859829048c23468a8a90d6001234c22737be2c74ab821c49a4c758b414508c124abc 0x8b711a22ca378115e338478acf5b6b26d4b8a5909159ea1a42581162f7a4fa78a4a520d80124ef939e3364ca69b829c4916e7c9d8b28d1c078abc08d19ec0127de048d1f64dc89b00533be1a425741c515812378a535f1584567ae93295e24e78bd531e96d4c7a69 0x9ffa3356c7a8b4a9a0e62c734608d19f64fcade4ed2168014cde86908d63c4568004b37a4ec89d4ed29624f7cde11eb3796eacbd5beb3794c7a56004ab384578ae091e2f20a4127049e2bc0178ae08d59ec0127ae4ada0e62b73569ffa2ae4c758a531a16e2dc78a 0x9e2b7807acde0491f3c0178ac4ade8e64b758a1e2f7bc23567f9b9e2f40278ac1e2af38124acd86909e012348a0491ef04567cd52de9a117345608d22b21a426700492f04569ab67ab2f64e7acd5ba2a764ea7bd8b291e04578cd932959e3a45699329a2e3c459b 0x11626f519482593715a012cdef052b3781234ef04933bc17abde048d1ed4c8a5b4ed1d660a213756de9a0478ace52e295814568a5ba32f424abde86891e0012aef116b7be4feacd4f1e16e4d768a4f2296e4dc78b9371eac0124af531e9a18fcd9b63f3a6d4b6859 0x491eb21a7256536b1a54d7b6908d2b3c457abc11e2f3a4d756841c50d55b786900ab7be4da5694f169ad2948359369e30014acd8b11a2a4d759a531e966071356931e6ad5c68ab9b9e2b16d7cab41848d00127df9bde37a0723461e2afbc4578ad871c8d23c468a 0x5e2f7817acde861c8d54b7a69091a2f0278acda3f27784abdef1e2b3bd6e8acd0091e2a4ea8bd531e16c2468ac93b5eb18fae9b5b9ea766f78ac8b1da2d2b8a39005f7bd5c8a9b869c9a16e7d9b8a9d16014adef048d2ac1234ae861c8d95c8a6b115e2bc2478ad) (l 0x4ade9652b463901e2f7a4e7abd012af7801234e116b3793c786b93a9e310978128b11e2c2378bc004ab342478cd11626f001adef4b1a4ed19782667ef378178ade531a96d5e8c9d831c49a1c726808d1f7a7fe8bd8711e281478ae93eb3782478af004b7bd4d8c5b 0x8d5eb22ba3569bde2f13c489b5b5f22e2c7356049eb342346bc8b5d2301268bc81c4d1a2c7358051e2bc1278ad0491f7a1ca27804959ea1a4378051e2f012568a0492b38127ace226f7bd2a46398b1d1ad4c786b536ade4234ace091e2ae3c45ab0052af14d7a59 0x8ed166a0c13474ad58e50712368690d6045cdef93f2f798fce9d116af7a0c7124091e2b91724360491ebc14abde08d33bd29485645c94d95c786b00492b61a4237092b3bc2368bc004b37e2c749a815048c0478bc531a9654b6a59465e0928ed9ab579aaf66e78bc 0x82884d16faecd63ebaf53b486912337bd3d4a69011e2b847acef5ba326e0a412563eb6fa2c456805eb7bc1278ae9ffa2b56e7c8d5b5ea6e6f79de46890d62c76ab871ca2a2b73469b5e2b12b6a399fb26f412adef87108dd2a485987291e23c456b4f531a0124cdf 0x9226f14d7c6b535e9ae4ec7ad8ed15a023468c935d5a823567d0491a2a4d76ac8f11a2e4f78ac5362d693d485a9371a68456abc536ad642378ad4ed29595dac7908de2b21a42380915a304567ef535ed662c4357831049d5b8a695bef378012abc536b158248cde 0x8da2b02479bc571ea6e3d478c011e3360a127809eb3bd6d7a8c9b9e7368ec9ad005f3be7ea8bd52de9622c749b09159f80127ad091f7be2c759b5b9f6302347ad9bdef793c495b93695e41247cd01e2b34014def05e2af63c458b41c90d60a12345bab66c0278ad 0x492b3e2c746a8bb12367ea8cd536326d4c7a6b4f5ed656ebc9d8b28d220a423808de2ae3b478a4ed69a62dc4780092af10725134a5e1596fcebd939daf56ebcad93de2b82348ae09e3379394756012b3bd3c4a9b8f92b353c4a6b93deb781478cd8b11a2e4dc69b 0xa3ea7354b685a4ade1640127af8b1da2a2b745863b36ad5d6c9b049a2b0017abc049eb3e4d758c63eb2f879abde11e337e1ca2345be33792a376893f1e2a1c428a04937be3c4567048deb107235682849224d769a821c51a7fa8de09e37bd071436048d9e8124ade) (l 0x82909604578ab11ef7bc478bcf00492316dbc9a00491ec234aef9fea33a7ea8bc5bab27427abde93295e42378ae93295ee4f76ae08d22bd3c4a69011e2be4f768a93695a21a235708d337e2dc48b5fb36ae4dc59b011eb3401234d004937847acdf4b1a0ed4d785b 0x52b3bc1234ad4f5315a3d478a005337e0a4237939da34178aef8f115a93d8a5b8b5d1a93d4c69535f16a1a4268049e2f12b4a398b10de90724154ee29653c7a5b83291e04567af09e33bc78acdf009e2b93b465908d22b55dab795fab2f63c47ab09e2f78047abc 0x4b129a44569ac8f11a6c01258a0092b341278ce531e1654d6c598b1da6c078ade04aaf7a1c72ab4b6ace66e7abc049e2ac07abde63eb2f66f7ace9bdeb7a2d7348535b268027acd87709aa1dc2685b5f2282348cd091a3340247df935da724ed89b04922b27ed8ac 0x8688d2107341593a9ef0234bce45cd49a4dc57911eaf3a0a4278009337a7ec8ab115eb3a2c458a536315a4e76cd1226f7a4e756c5362d6424568b8b2915a0721350915e293b48564f129664ea8cd936a26c4568ce93f9e2a2a4369531ea6c078cde93b5e316fcdbe 0x4ed226a1c725687109612c785b861d1594d7c5b4f5e16d7ecd8a011f3793d8b5a4f5f1a13d7c6983084dd2d6c4963aae744567ab67af2b63b456793b1e352d5639418508e4e76ac8708d280137ac004d1f1062413536b1a14dbc688b29e2c078acf939da71071356 0x8adcd222e748c9bde2b95e8abd005eb38127abc9b9e2b52d8a394b5ace4127aef63eaf787abdef871c9aa0ca1275bdf37a2c745b57a366e6f78cd531aa6c017cdf869c9216e7dac08d5e298fdeab8b1ce699fcebd048d37e4d756c00522b24fa78c8b51e293d4c59 0x8ad1e2a4e78ac4b5315a4e78bc08d1ef8278acf09e2b3a2e748a0922f7a4e75bd4ad20d92b4835115ef7a3e48bd8f11e6e2a43598fd2b794d7a698b69e322da46993f6b395c7a6985c915a2dc4ab8688d9e2c458b4b5a4ec1278de4b5a0ed8fbc9d63f7a692b693a 0x861cd593c48ab93ddb38469abc8ae91e0014aef4ede9594dbc69536f1652b4a389ffa2b14dac6b04d59f80278af004ab3e1a2378008d2294dac788b10d6847abcf82904a0247ace00922b13d4c7800933bc237abc091eaf0012bce08d1efe08724653629664ec59d) (l 0x575f1a4178def93b5e293c489a8ed1a2a3b458a8ed15a61ca2474e921a53d4c7b5be2b7a2ca4698b5d2b17dac8b4ede9a64e78ad8ad159e2c43688ad0da21c72484a920e41247ce8add1a8124aef8f11668014acf4b5e0e64e76bc5b9f2f67fc8ae85d0d580234ac 0x529a1654d6b599b9e6f19fcdbe531a26d8fcead9b9e6b61ca27b939d630027ace87289ae4dc58b5bdeaf11a26349ff22fa2c745a4a9a0d11a26398adcd612c8a3b9bdeb34027acf87709e8017acd87709e21dc27b00937be2ed48c8bb5e301478ad05e2b364f78cd 0x8add22845acef41c8c5a2c435893ade2a4f78bc01e2b3a0871259fae2b0278aef004d2292b4a364ed29a4247aef115af793b58690915a6a4fa8de41cd448078cef8b692322d478c9ff2af67fdace53a366c0124df5b5ea721ca2695b9ea354c68594b128ee2c73ab 0x63af66878bcef83049ed0712340492f3a1a227887109e92b5a69465e0d4034ace004d59e2c738a8bb1e282369ac4a920d64fa7bc8b9d2f62ba3484f129594d8c698288d224db78a8b1226d5dbc798b11eae0c44ab8fd33792b7a584ede9623e4abd576ada4278bce 0x51eb352d8a5b051eaf20c12345ba2a6c1238ad871de291a4629048d2fa3c458a0515e2919472581c48d61c428b052b37d2958364a4e15a6d89ab115a37a4dc56b935daae4e76ad08d5ab0457acf091a2be4dc56a9ff22b53d485b8b9d2354d8a5b8b10e2d2d4c59 0x4ade9166f7abc005eb3c1268af0049af12d7b68831c4a15d6cab4a9a1162d768c875ca2a1a72588b1ce6c1268cd049ef3d6f7dac8b1d1615d8c9a8b9d2714c68ab5bb366d3c465b4e919652c563b83049296eac9b8b5d2701278cd575f26e4d78ac005e3353c685b 0x8290d613c7a6b4b121662ca46b9fea3362ca46893f1eb64dc68a53ab5a62dc34a63ef6798ecd9a012b37c247acd115eb364fd7ac4f11d6e1da2695b9ea328fd9be049a33a6f7bce8b1cda12d8b39871ca2e6e7abd009ef396f7eac4b5a0e62ca45b5bdf2ae2ba358 0x52b3a0c41234b4f1e11a2467536ad58024ace092af394d7b5609ef7bc047ace4b5f15a2c456a01e2bbe4e756a939d5a002abde0092bbe2ea7bd5b9e2f64ea5684b1216c457aef4b161ae3f478a4b0e9a63e478d8f916363e48cd8a60d5a2da378004ab7a2a4569) (l 0x52e29a4246abc579b2b51a2456821c8d13dab591159f3e0871344f129a22a73688b1cd2c27abcf5febb3412acef4b5f11a7fa8bc08da6f24c789b5beb2f54e7c8a5322a6e4e769a4b1e9242468ae04d59e94dac8b08d2f3c01378a83104962c45ab8b10d6e4ba578 0x1226f3a1a74784ed196a4dc567051ebbe2ca479536b1e54dac7b5b632ad6fadbe09e2af67fecde83084d12d7c685ba36692d4c6993dda314d8c6a8308d1d7fcebd4f529654d7a564a958e52a453963af2b4178cde8284d1d071326428508d2b4839829c5224e758a 0x8b5dab12c485a4f569a64f79de011e2b64d75ac9f722b16e8dab86d09621dc478011eb3c0178af4ae29654d7c8b4f5f1581478ab46918961c74688ed1a6a3b456a8710aac178ace048e2b81238bc0495e2a1a45784b1e0ed2d7b394a51cda1c427b82904e1071325 0x93deb362b769a5bdfa2a1b7258005ef395e8cad5b9f2296e7cad4b5a8e4126abc87289a14b6a58871c9ad2d7c4957eb3792d6c4553a36ad6f7dbe875c9612c583b08d5eb4013467535b1622b778a8b1e6ae2d746c875c9a92c6a3b8b10d9e2da3488748d2a0ca124 0x8b29e6e3e478a0115e293c7a9b00492692c389b0048e280124ab11633792d3a69571e26d3c587b4f1626d2d3a794b5296407adef4b1226c4567bc8b516318fad9b08de3351a24594b0e9a12c5a69092b37e4fa7cd08d2b7e4da68c0049b34024cdf4b129664f76cd 0x12af392b3a688b11e6c024acf4f6ada53d4b78092f7bc2456bc5faf2b61b234746c98e62e76bd4ed69a15d7c9a5762da40478ab4b5ed655d8b6a8ad0d60459bde8b11668078def4b122ad3b569a9ba2af40134ae52de1592c4a5611aaf7a0a214846c9cda1a2368 0x468a0d878abcf4b52de21c237b8bb2af4247bce09eaf392d7c488ba92f12b7a468ae91a12dab46091a3394e8c9d93e9f392d7b484ad18ea2e749a4f129e02368ce93a9af62ca37b008d2b8234bde4b571e22a43498b10e6e4fe7ac4b531611a256708de3394dbc56 0x4af3e1b25674f531693b68598b70d224f7abc93def797facbd5b9f2ac124bcf04a2af12b683a8709e2a2ba35987109690a1467048d5e91b4825829c8d93c4a588f91a324ec68a8b11a6a0a412611e2af4469bde53631ad3a48565baae757fce9a5ff3ab64ec69d) (l 0x535e96d3d4a5b4188c556fdeab4ada1254dbc5a4f51d6c2478de1159eb53d5c7883288d22dc78b535f2ae2dc46b53a35ae2dc48a535e1ad3c487900922be0ca2784f121a62ca36946895a20c42358b5d2294d8c5a535ad6a2cb46a4ed626a4f76bc8b2d2282468ab 0x4f5326d3d4c584f62d64178bce04922f21b72564b6ad64178cef4b62d6a3b489a4ad61a52d5b698f916f61c425b4651c9907152382905612d8b594ad1ce5192836051e3392b3759464e09a0712364b5e16c4578de4651cd91927364f1e9a42369ad009e3794d685b 0x939d6361c72588b1d66a4e756d0092b796e7d9c8ad0e681247ad8b5cd2a2da4799369e722da89b4b122692d4a694f569e55d68ab8751e293d489a8750a292c8a5b8f5162a1c778b87108d53d4b68051eb3e0c127a8fd1eb12b6a5993ddab21ca78b05e2b3d7ebd8a 0x4b5f0ec27acdf939d6714d68ac4b62ce92d683a9bde73a2b749a531a1695fcebd8b9d1722e78bd829c4a12c78458b9da292c7a688adda296f7ecd8b5d1595eacbd0049aba2b645a576326d2b58394b5ad260a71264b1e9152d7c4557ef37a2c78ab8b5d1712d583b 0x8f91a292c48394255c4a0a45784b1626c456cde4b5e9a17ead8c8f51a322d438a091e3394e8c6b004ab7e8fa9be46891a00278cd8f51e2e1a256853b36ae1c25675fb362c2359bc46891a63f4acd116b37c01257a01166f22c649a4b1e9a52c7a59009ebbd2d8a3b 0x82908d55e8c9a8ad15a92b7a5600492f92a48364ad60da2e478a46ca0d92b8a56829c920238bde8b915a96f8acd8b916692b57364ade0da2ca47b8b2926e4ea56c5be3b364fa78e4b0e9ac047aef4f121ad1947238290de1093712575e9ad2c38790115a6801239a 0x4922d2d7b4608da7382369ae53229ac1378ce08def3918245608d23382348ab4a8d5a12b3a694acd5a045abce116af3e2c43ab464a0d52d7c588b115ac024bcf0092f3a8ea9bc012af3e3e478c4249c4e1c23ab8bb12b4278bcf9fee3382456ac12af3be2c437b 0x8b91a322e74ac5beaf7a7fc8ab8b70d1d4e8b6d5fb36354d78694b6311a0a23478ae92252c4a5b01eaf3e4ca6ab4b5b1214b8a58939da747abcef004def14e8c6d539f1b53d4b598b28d2e2ea46c4ade9262e469a8b9d1b19facbd4f1e1664e79bd01e337d4eac9b) (l 0x831d2ad2d4b68939eaf18fbe9d09ef3bc459def5faf2364cb56704959ee7fb8ac5bf3ab55c69ab87089ec128acf04a2b3801abde115ab794eac6b4ed29a0127bde46de8961c724a4f1a96e1c74ab869cda21a7468869cd596faebd93deb3a4fc7ae4ad29a12b3a56 0x8b5e2ac0234af12277be2dc46a004a2bc2469ac09b37be6f79be009e2f62da3474f571e91a34575faf22a4ec7ab93def38468bce4f5e9640234bc93adeb22b738a932da694e7d69932d66a2b468a4b5f1652d7c69535f26d3b495a935d5ae7fbace93edeb13d4c6a 0x4ad5ce61ca27993a9e752d783b82851e207423687291ae3e456a464dc963c45698f91a6a4ea78d93a9f341237ae46520d96d789b8b291642378de939d7362d738a67f7aae2d748b67f3ab53d4b5a8bb1e351b244a091a6f4247acf8308d2801347a5bdf22824567f 0x4f571a10a2356051eb3a4fc7ab83051e92a37568f11aae1a7238535e9a20c71484ace5691b46294f121aa1c47ab93b16f61b478a57631ac12368a571e9a12c3a794a55cd9195723464dc991958264f16a6d3c5a694b561ad2947358f9166a2b456987291e4457bce 0x57a6d9e7fd8ac5beb2fa1d23474b531a00147ac87691e60ca1488f516314e7dac87208d15e68bd93dda3a8fe9cd4f121653d685b93b566c1378ac00923361d72684b1a16d3d7c594f52d621c42578fd16b20c14ab576b22d2a3567052af38125ace052af3c178cdf 0x93695b10624354a919655d7a698770a2812568c877091e1dc24a4a95ce21ca24887109e01278cf87091a22d74688b68de53c795b53ab5ad3d7a5b4f15a6e4fa5674a915e22d43684b5e9a62c438a93b5e2c0234cd8b70de82468ad8748e299ecdab8b5cda12d489a 0x935d62d2b6a45535e9601268ae4ade0d4127ade535a9614d7c5883289a12d7a458bb0d596f7ade09173bd2d6a454b5ad166f78be4ed16691a283557f36ad5fcdbe4f1166e2d74585b9f22d6e7d8a5b9f62d4d6b58571a268567cde4b558ed2d6a3b4ad29e4024adf 0x115a2a2e468a4b569a53c7a5808d26f02459bc00499fd5f9b6708da3354e7b695ff36f98fcd9e8f51eb22d468c01eb37c01259c049a2b54d6a59939d66a4d759c57ab2750a1234005eb796f7ebd5bdfa696f7ead4a9a0d51b28358b9d1695faecd4b1a9142358bc))
(n (l 0x57a326e2b43574b11a6d0a4512821d1592b466a4b1e95a2ca48b08d1eac2456ae00922b93c4a7b4f12a2d1b2a3646d20da1a257846d5cda2ea47882891e10924134251c4d1927354651cd52c387b4ace1a63f47ae4a915a60a412911a337a3f468a8f51a280125bc 0x93f96262e48bd4ad295a3e4abc8fd2af23f4bde8fd2b392c3a9b0048d2d1a24374284d9c235abc004d2f11a3467468d59c24abcf8b2cd1d6e8b9d4b169ad2c5a9b4ad69a04579de46c95a11b25678b916f53d7b694f56da53b58794ad29655e8a9d8ad162a2b459a 0x5362d594eac6d93eaf7a2ba4699ffaaf007abce4f5eda22ea48c9feaf398fae9d4ade118246bde5bdeaf407acef4b12a6d2b7a48091a6b8237ace08def78237aef08eb3793b47564b0e9ed2b3a678f916b00135bc4ad68e11a23674b52d622e458c576f2244589de 0x8bb1ead4d7b580492f790a12359ffa2f812467e4b5ace81249bc93b15a8456ace8728a2c01acef86e89e53d56478710d681257ac005ebbc468ace009ab3812567f04959fa2ec46a8f91eb22c469b4ad29a62e47bc8b91ef52b6a58008d3bc0234ce428904d0a2315 0x5bdf6ad4dac9b8b71ead7facde4f531ea1d237a04aaf3a0b712401ef3be2cb34886c95a24db56808d5a2c2469ab8bad230012bef5fef3798fbc9e46c92692dbc464eda168078bcf00492fd2b695a53a35a92d7b49535ae6a4ec68b9ff2afa4ec6ab8bb1eb6072156 0x8b1cdad1b245646c91653d6b5a0922f397fde9a8b9d1b53d465b429a04a2dc56747090a91c252a86891a21c238b8adcd2a2ca78a4b6b0ec23569b091eb7a2ea47d8b70de24b75694b5e9262ca368831c9200234cf11b37be4dc57b67eb6f93d7a698b2a26e0ca248 0x46ce09a3e47bc8f91ef52b38594f121592d786b051e37a1ca36987291a51b48268b28d661a72475b9ea702356ae4b514ed8fac9b0115a364d759b0915a340248ab8b28de62a4348829c9e21c238a0922b3a2ea78d8ba92351a24364f5a96e2e74ad8b9d2753d495b 0x8710eae1a43594251c8d0914238728e6e1ca49b5366d593c5a794245c8e1c479b82905e00179be865d1581378ae00522ba3e459c0495eb84569ae04922b81357ae86109592d795b428509d2d793b4f561ad3d587b8b916362d456b8b90dea2e478d8728dae3e456c) (l 0x46920953d4c9a005ef3d3d4b694f52d581237bc4ed21aa1b72344f62e68014bce93a96f52d685b4f5b16e1c7236575e26d2c3a5957671ae1ba2360522f7a1ca45693a95e11b472646d28991b372646d60991b57264f169a13c5a7b4acd5e52b356982904d61b4268 0x4deaf014bdef4f5ed613d7c588310d6a0c413587712ac123abc4288d9d2dab69428499d3d5c8992d55a51a4523048d6b91a482605eaf3817acef4ed1da0478adf4b5e9641234bf8ee959d3d4cab4f529e21d426a0d5a2b13d4a56831c5e817abcf05e2f3e0ca178 0x4f229ac1237cd46520980178ad8768da61da4694f521a61da47887689e28ed9ac4b1696d3c485a86108da184234048e3791978469369e6d3d4a798f11a6a1d42581166f38459bcf8f916311978454b15a6e4d79ac4f11a692c685a05eb37c0234df87515a0014bcf 0x4f62964078bce8b1ce2e2c737b4b521692a58364b5316a2c43564b529580478cf5ba33362d45ab4b571a22d43588b5162a4ed7ab04d66f12d4a684b521a52a48699ff633a2d736a0922b367fd8cd09e337d2d4c9a4b5322a4f75de53b35ad3d4c790495eb40148af 0x4b1e4ee1da27904922bd29453687711ee4ec568575eda01257bc575f1a12a564787089e21ca46887689f013468a8b6915824568f08d5a311a24398b1cd6e1733569ff23394ead9b004d2b54ead9c08d62b62da79c8a611582356bc8b68da62da47c53a359e4d568a 0x19fceab00923be5d769a0495f792d563a5bf7a6d2c463b4b5e8e52dac3904922ad7ead8b08d1ab61da26882849a00268ad5bdf66c126acd67f36ac128acd 0 0) z z z z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0xacef45787abc457a578a8ade3467467c012478aebcef24ac247c678c89ad1235cdef78cdabde678b678a24592348247a689a278957898abd8abc7acd78ad8bcd4acd235989bc234748ac247835694568478c4abc468a2346acde234a569b9bcd12473459456968ab78ab47ac8acd478956891234278abcde89ababcd78ac478a 0x69be78ce347c125769bc24690123356b78af345a68cd013447bc68de348a468b234c7bcd23454abd124a68ad378a478b235b248a2356237a236778bc346a46ac67ab012768bc48ae467889cd68bd9bde89ac69bd568a8ace7abd047a468c278c24679abd6bcd89bd59bd48cd2357178a347a5bcd345b8cde68ac569a378989de 0x5acd1569689c9acd236924bc12377cef359b78cf0147034589ae27ab127a245627ac457c01352589267c128a017a7ace569d58ab458a349a8bdeadef12ac4ace5abd456a47cd567859ad78bd8bce48ad689b6acd27cd027a467a9abcbdef359a7cde256969ab4acf467e3469024735674ade235a34564689027c679b27bc68ae 0x24cd49ac38ab589a2568356a47ae567a257a12452689469b59cd127c458c247b2349247912781478236b69cd047c3489358a469a368a024a258a67be34cd126747ab789b46ad6abd2abc58ad6abc8abe259a14ac4cde234b6ade45ac679d1357248b078c479a48bc678d59ac39bd59ab467f237b23784aef2567248c48ababef 0x12ad468d357c48bd269a246a125623586bce48ce5abc389a245847ce358959be268a58bd56bd07ac56de017c345d239a013714bc245b3bcd79ab67cd4bcf238a7ade1246134a7bcf1367348cabce126aacdfbcdf1345078a34ac456b248935ab045a68be9bce459b78df568b56cd58ac47ad79bc89ce0234178c148a2468246b 0x3579789c249a2678024656ce568e58be268c56be9abe47de124c127d147c014c25791248048a023512ab135a123a478d479c2cde29ad237c7bce469d129a278b59bc3478378b578b4bde135602ac24ab467b8cef46ae368b245a569c1589459a39ad58cd279c39ab267a2acd49ad4adf49cd239b3458256b259b9abf369b14ab 0x39cd9cde4579479d56ab4abe025a28ad237d024c24ad2368349c14ad17bc236a3568458b45bc356c135969bf025778de26ad146a25cd48de347d145a578c89be589c467978be6bde138a3abd4cef234e256a7bde8bdf9bdf7aef7acf489c014a489b3479589b68ce 0) z z z z z z z)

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


private def initPktList : List Nat := [0x4567, 0x6789, 0x789a]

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
  bindOpt (addLit s (tri 7 8 10) false) fun s =>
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
(n (l 0x2308c53e0460b38a03660ec4cb8e 0x8c0e3d880982d26e5662c1 0x1b6042638902c0 0x71edbc4c1b034600c268bc542afd600bb 0xc6620e284c460 0x4528a8dc109b916ae29671e8 0x11849023d16a50417821714260b938d 0x5b6b223e222214e8890fec5d) (l 0x6203184c38a 0x1a171667c9404509a0855238e 0x13778ce3c1384d25023c228218c200c879e8 0x1ec61076115c588f26ee3c63003 0x2d55f1f031c251c62d0 0x903c6235184f838b0424dcc72c0 0x18c261c5c61 0xb604c479f052663dba389) (l 0xe2c4c13731caa063121 0x4a45f3e08942487716aaa1c3a8d 0x84c7310442b04902d2886af4cf85b11e4dd1dc5e 0x71ab04138032400bcd9169 0x1c7b103e067c2d88f342aa08d2bf 0x18c26188137 0x1882c057c26063003 0x261880c6) (l 0x78cdd0d63103463102d8c7372b4dad9ff 0x1882c05564605d1ec372330f00a0004260ffa3c 0x623101307a160a3a 0x338c40dc20c3fc4ddc78c707a0082d8a0 0x620260f4002 0x318e0f407168 0x8d4720809b9fd0067a1ac05a 0x9b9203d0280cf38e3fe00c4cad2) (l 0xb4d1ca013fe7a090137006678998a5 0x4d42a2d744600c45809 0x120188b48cf8ec24a4ddc70580067a111a24 0x60981121d4768896b9a1 0xf6ad211e874fc9e93fa4dc108d200688c3ead7 0x345690d22fcb422ec44 0x1370068942c80f 0x4c5a67fc2503b) (l 0x1b8e18e4ddb71ff 0x812015a600c22127 0x1b6e71c4dc63b10 0x230a0154e2956993701e00db7b5b 0x169a010064dc07ad6 0x80452937006b4c4d36e 0x8ed69a2301e00c9b8a5 0x88d6980f47600c9bb5a) (l 0x11d937006b4c07a23 0x4dd1123b01e00cda0a4 0x230a221d8d6d69a0114a00c07937 0x1185c5ad75448011d93552a8d47601b20800c22020 0x80368d50f2a234000ca3925204e207e8fe 0x10681a47640863a1c 0x8c0b5cd91fc14a0211d93700603d00102 0x11800da802084944693534000c6c0fe) (l 0x13701e00d69a3b 0x13701e00d69c61 0x13700602469044 0x603d69937 0xc04b45 0x4200c2b009 0x38f5ae8ecce8a518a0386e01f 0xe3d6b99e4761105299a4382f0072be))
(n (l 0x45b0b28dc2d2d771a00cbd8f7 0x1115c681d5ae0d46718a24a07c2d21c00603822344 0x49401b8d08887004104 0x29b4435c870928c7006039c68a5010110c52d7 0x1b4424a2950e008088e3407137 0x4910e044006e341a80e 0x44006e340421c 0x2238d00603c04345) (l 0xd102211a 0x38d6880845280f13600c8da3c 0xdb0a543a67c0d34411e34c07b8d04200c04136 0x1c6b885d4ae8c889719e068e510f0426bcb32c1 0xd7b6e1be8f51c389 0x3600c52a25 0xe355f0a74486c09290f20406c1088f01000d5c0fe 0x13600c0db8d43a2951e861) (l 0xc0701b 0x43a0389223d088e3401abc 0x738d08800d0e924 0x222aa47a294131cb0060851895d206e351c1b4 0x1691202143a8f5c680e0061115e103 0x348740738d24a1108123d 0x24019b7 0x2401a25) (l 0x254c8803012e34d7ac1 0x8d01200cc9853 0x221b8f6e600d5eabe0128ec518fe 0x4200634c0489b71a2345321d 0xe3401844 0xdc68d3 0x9b14a020cfabd006e350e2d6 0x998a301034882b45) (l 0x88ae34c62d76788dc29980266168228a31a4ae00f040 0x1e46edcc9999f00616820885 0x44571ad10bf9050c66010d05e 0x1114cfa3d14a28cd1b8d010870019cd 0x1c68a346e14d0e00814a114e6372 0x1b985388a28cff45a 0x22b730262111100803c14d1d0a3438e3482abd 0x4003438e351e8a3) (l 0x870cf00871a00cd7444 0x2608a07c9ba3371e00c902d3 0x211e99e43800dc681f 0x1114a1a3568a038501370068ec92222 0x88a31c9234546a164d00d25ae00dc78a1 0x1114920c768a3a91a9031a41644ca3b006e3c9b2d7 0x1c6a9309a5e94803c3e000c1d9e9 0x3d44a00c198a1) (l 0xe342697a44820d4800347288c42372 0x1c6a1c01000d1e99e 0x210e19f3421151123b 0x23771ad1221a220780205019f43800cd503b 0x67c5123901087022858 0x38d4380f1a20a2140888cf80836800d1c80f 0x21c6a1c8866d0cf8a2078d11498a007400d11239 0x3f86888e04ca371a47fc82a92) (l 0x444890db1ae33e02001b8d1446d10e0a0 0x71ad091ca2208a0785100833e8707a0a5 0x6840211123d472079c6925582870019ab 0x3446922443800d0c8f7 0x8c26d41e89a4461451ba3847a00c90aba 0x134fd83a4468f50e0031a440d1c389 0x23d33e7c099137 0x4d8a2898))
(n (l 0x371a0211ea1c 0x31d0099f0b718615389 0x264db15e389472344e6a93 0x1b61328c04353f084 0x5800851e99f18e0e8d99ec 0x71e12c62ac047a7b07ea91 0x4d900a374728f404099006e34901b7 0x43a4800403a47200c1e1b671a4d9119ec) (l 0x52a3d44851ca199e006e349b00f 0x88d1c89a3ff10c92a2401e00ce5373 0x1d1ed006e34db132 0x22403c67d60b8d00603852937 0x1d003582e34f680e 0x7ac143a00ca182071a89052936 0xe35609b243a22c101b401e00c20a38 0x2c1006e341d1ed) (l 0x582e340183a 0x1ac126ce351b920 0x582e340199e 0x582e3401936 0x19f582e3492098 0xe3560803 0x4463b06201f0b6dcc9a820 0x4dc9219f448e3560a1d) (l 0x13771ab04cf924 0x71a024c99b024eb044b821 0x19f71a4dd60b72 0x1118452ae1649b82171a008cf373 0x23909ae35b90a1 0x45f326e34f3abd 0x19133ec411d9ec 0xa55c697e1a508868c61) (l 0x2397143113a0453e0db07e9910b600863c60 0x248e2db64412ba8d9488c7 0xb22d4012c01a44dc2d844 0x5804dc4d190 0x6d4268a1 0x148021c6802 0x886e2d1eb6c37e31c6297e006b0081a91 0x8f49b9b7) (l 0x1c792101c4dc690c7402864018ea43a1142d88f47a5f960389 0x871a2909ba3d 0x17e8c200d1e137 0x4d1a05e80188307a12c0738f32318555a8f 0x738f2885e88784d1784d80184b36318441898 0x230b8f362a948d2854726e56917e1a400c041441400395e8d1 0x640501b908a020be145 0x230bc271e7b0689b1006020c80d214003c619ff) (l 0xc88d23725fca29b78c200d1180f 0xb415417f1a464cdbc2b0071840709a 0xd1e461 0x46036e5fc228d24466440180f 0x46071a88cda80e0065fcdb89a 0x23023c18a348af80e2fe345c3b88 0x32200d1e17f 0x1910060391e291) (l 0x40a471a5f84c937 0x8f42082036aa9948808 0x64401c60 0x23d26e6442289b 0x326e038c88a5 0x38f70c634209911a43a801a834480382d925 0x2308c76e883cff88f1060381e80371c4dcf604d 0x6038c8937))
(n (l 0x6038c8b8e 0x38f00718407191 0x9b0038c2e3c072c0 0x230803582e3c9b098 0x14283c2980571f184d02d3 0x46126c510dc09971eafc0183d 0x2308a171e8049b04b 0x18dc78611063a8d02018c203852ad7) (l 0x4da3080301ce3cdc144 0x818a5106681c7c6140203830ad7 0x4d90080301d185c79a0 0xe71f18401936 0x68001c6101ce3c508a4 0x1c2949ba25 0x1c6101ce3cd00a5 0x2685b1788ee3080301ce3d5fad7) (l 0x461006039c79a0 0x38f00603a30a25 0x38f01c00e30ad1 0x11238f5a1184d0abf 0x38c2039c78a4 0x46143a00cc900e71e26d0c845 0x38528a0 0x71e03801c61) (l 0x1c78593e02955f9a1 0x598c0038228a5 0x290d08458c00387ba18 0x11cad147a8ec1084504e894011ec076e3c8d099 0x31071e00968898 0x8c013401aa90760f1609e9 0xaf151a391d0078df004 0x5b71e344d0abf) (l 0x6afc50b8d 0x291c3a71 0x8b18007059 0x8c01144db86 0x118007045 0x3a302be 0x4488d42238f1d8b5c1081e 0x23000e) (l 0x1244488ec69044 0x1e23b25049107a22 0xf0b317cf630d 0xb5e30059 0x28198d141e01d0b1a0 0x2d70041163023b 0x1c7845438109a2104 0x2229ae438e3404b8f14a114d9042) (l 0x5ae11630002 0xadd9e8a1204020b39a000718069344 0x11816b845 0x15faa801e00cff1a1 0x7cdc2b92043987f24e08800c69843 0x11816b808 0x11052809026b5dc7b45 0x2c0214388eccf2be) (l 0x11da1c2e033c2c06304234c051a3 0xdc6000434d6b9a0 0x41100481a 0x8c0008102d7 0x2302d7 0x1c7a25572b0410044 0x5ac6d84b8455a4730d0abf 0x3431816934508a235c7820012b055b89e))
(n (l 0xda1040ac1151180271ab04cf937 0x460326e355b88d68a025548a5 0xf09c6b0c036ae44f0843d82d16718c5a4b00a389b 0x1b65a4b58d0b450121155f8a5 0xd0ad2040e3da28098c011446ab7 0x1c7ad25ace3410045342d1404ac1 0xad9c96ce8c51d00b 0x46008ae35a28091a4b015f0a5) (l 0x460784dd15e0344727f8fd9ec108124cf8d20ee6dcbf03c04c0080d36d 0xf617e1086dc2291b 0x635e130c5a45f8010498c00249b238 0x684048d271ed1410460 0x1185602bc568114f600236e348469a113c0255c09b 0x1185e10434708dd6508d2e60240d9e6 0xe3c100091a4d14d0b8d 0x8c20091b9a171e081c60d20126dc4f1ec) (l 0x1c780934208069345 0x80d0b8f8c2024691ec 0x14a02401bfb 0x11842280971e2944d803 0x4d9c78d214ab4230820012894d9042 0x230a2557a1dc528a036ce3c6199f 0x230ac844800cf689a26e025119c6 0x46144a2944d38c3420256519e) (l 0x8c227da20ec718295c7820134024d0a25 0x1017c33e024c90c3 0x8c20244d845448495c7a23 0x230b8f4cc7f85289b08a0240d929 0x46171a8dd0e0a535c67d0b09a040024af0c3 0xd08d271e02410461 0x8c030d5336624a134db1b5 0x2649b8a5446e34cf857) (l 0x4dc0789a8c0e341d003 0x22b440400263038c 0x971e348d0820 0x71ae2d6b009438084da344 0x16b34401208560136 0x1250420251e9b5 0x1208452a25 0x8c2e3d0e0a7) (l 0x4c61042e3c52ad7 0x11849282171e02467057 0x230821012e3c692c1 0x12e3cd08d2 0x1a1012085c7c61 0x342e3c04821 0xc710006caf0207126e555366 0x1185c780a00e57804a2414aad10e9cd) (l 0x24d0b8f 0x12684100a5 0x8c2f09ba35933c2655409a4e0b5cfda1d 0x40024d0937 0x1e12ab5ac679381ec012685ae89b 0x12684102d6 0x68404820 0x49a1) (l 0x2410993 0x110d008a56e6af50e857 0x256b021 0x3a1d5a44956b2240ac0240db73 0x122956b19f 0x67a27370894229cc 0x11282014a024229cd 0x57a296301b7))
(n (l 0x11144000b39806d680c544a0255fb88 0xb58048a5 0x572344691ec44b1856800a 0xfa9e744a348f6057838025c7c61 0x100a48c002512b8c 0x8955f9ec1a2349c689f 0x12b580dc60 0x461134805e109918a308e638f) (l 0x5ac0244f01b 0x4ad6 0x2469225 0x1a40244f01b 0x14a02401aa9 0x1c580914a34867803 0x2335a60246909e 0x48d2) (l 0x230b8b52a8ec179330ac1810e0cd 0xdd169a350ac02568853 0x2a139802429006 0x150ad36b228d1ab8a208024102a8 0x8bab5d692393fe4d40d9250883b06f09b0ac410e6020 0x5c06f01b042028678a7 0x681ba1015aeaa1b9a1d 0x9) (l 0x230a1d18e00d692d7 0x5b26c164a3a3d71c49001975 0x136b59548c547a16cbf0ea1a4165c70455a400d5c813 0x5b26c31d13b8e47ab48a389a 0x8f568239402480bd1b026c00c1d1b7 0x8a0692d85743a23c62c6100643c822d2 0x118569aab26c894691ec3605101da272ce00d509a0 0x23091a5a60eccf1360066856b1b6) (l 0x8c2e38501f03d06dccf1902ce0ec8d0c501c460a235a 0x46171c7c0b38a018a0ec8c03c 0x4613d1111c72253e0280b38c507600e2e83c 0x4dd6ba25 0x8c210c9bad318e7ec0184d 0x2309e918e00c2d8d201cb5960ad3 0x43c6281a00659c2288f43b1852d857 0x11d80318a03d5f99f) (l 0x8c2254d08c536c4a08109a0064960e38b 0x23089a3f6408ae0a501e2346293725000cd0a25 0x11855f128134570079370064954199e 0x18a11630a1d14a00c46ad2 0x118452ad343a11407137 0x4616e8d75658844762940713643a114d02a9 0x2309b62ce8745286318ab4c2280e 0x11850e820) (l 0x1698fe2cc8d51221e46e408220ec04200d27052 0x46171c5996bad346ea85121a014a0848119e01e00c7338b 0x2149265528d492a2401e00c45975 0x230b88114b5d69aa146a6e0760a233e680928030884087eb8b 0x8c24d8d00215a62948119f01e00d1a8a0 0x46147a67c82020 0x230ad64487b49381b20400c53835 0x19f8c200c07a24) (l 0x11842191b850111651ca 0x46101e00ccf925 0x1e00e3099f 0x15f84401e00d690a4 0x1e00e30844 0xf44b184228a5 0x461006e3807a25 0x1e00e30b8e))
(n (l 0x3fb5a83a90e04500603cd00a5 0xc07c61 0x180f 0xb4c4180326e16c479ff 0x18e7f801898 0x1b79216b68040185b26e3a84cb8a 0x9a5a68049b8031d43482885b08a34490b5b 0xb4c2d85108a349008ea26e00c4d04d) (l 0x1184928510b648dc5a9d 0xb4c5200308a3496b937 0x11842280e716b4c52a01 0x8c2e2d6b9a04668002d04503c039688d2 0x1185c58852e81682fa9d 0x23080371603969845 0x461088b4d1d81a7160391205b 0x230ad74488ec0d0445a6038528d2) (l 0xb4d1da011a40840184503c038288a0 0x1c51365a68f463ad702600c8289a 0x3e03852aa9 0xe39c52d30060380f8d3 0x18823b076b4c4d0c6 0x7b553b5d71c31c2d99f 0x230ad226c09c2689b 0x9ae39118a1) (l 0x23080e 0x8c2e3d6b04d4482856809a 0x1361238f44885ce49378c226c508c6 0x16b2be47a4940109b01e48463859 0x8c2b5826a242424dd41102 0x1424dc01225 0x8c2e3c9b8a1 0x46171e1655f1250888599e042) (l 0x3fa1411855f192 0x8c24ddc7ad7 0x12501eb58c98021368f405859 0x32603c1a89b5ace311ea22 0x46171e64c5299b71826d0e9ae 0x8c2e3c0d9315a0af80680b26e26d6638c 0x98b8d57806c0689b8c24dd5d1af 0x1185c7b1005e03510ac10b24dcc8ad1) (l 0x46171e4d4979371d8114cd9af 0x8c24ddc7a24 0x164920c75a1185c5a91 0x11a850a8154059402514621245a1184d90c7 0x2d026ee3e30a1d 0x11280226e155c7ad1 0x3bad034251d12b8c8c2e3c52aa9 0x46101a348a299f0ee1349b01b5a0e3d12b8c) (l 0x46171e1350b0a1 0x71f185680c6 0x230b8c71eb409b224 0x230a257184da2284c 0x1185c7ad0 0xe3e30937 0x230b8f 0x4615a634dc58a0) (l 0x5ae8d42204c00403d11063 0x230b8b6e6b5cd00a155011111295 0x44ae38670d3 0x461320b2c529a11404d9c345c 0x444440dd02c84401e895aac5d 0x4da30844 0x4d3401145200226ce38f62d6 0x4da309a0))
(n (l 0x230936 0x13701e009c72d6 0x118450045 0x138e14203c9b9a1 0x461 0x509a0 0x50a25 0x284cf9af) (l 0xa1 0x2390884dd1a903 0x29326c295c3b66 0x526d9c4baa844a29405c5f 0 0 0 0) z z z z z z))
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
(n (l 0x1f603a0197b0541b6e172af55725f01c5c1a215071ee5ae669757291082203575cd407c89996388025f2649fc59481cd3300069b0756a2a934c9f800cab15058fc05f7916032ca8598a8189b3a990316198981c833a11b6061031cb0bf6c82430cbb087925f0812ab5b32a61c3224011b750081002d5987552aa500c3f821153 0x74a2200841e559e8ab04e189c12369a0f35d1b2006361b2be93323336bc38db3216655a94c6214822f771600183b4ccaf8a6640d16d2aae57c17c004eac6c488040de012c364a6820d3da1166d4a1d019c85e67322c8061b0019812420c01105797102378030602fe02f60d1631a841a27581aab1005dcd3ab4c72c7ae53b8b1 0x6051920d0b900243840ced494572294400d61584cdc6f2b10d5b86b27fc32d9e7e4b2b14a420d94c83597d06ada8ea2643595808a50cd032010066de0dbfe381aae4c12e53e203d771600388db0cc2589444f6a4719481882a29a24cbd83980034d836ad79c8a17183d506a84a06e946418ed2628a85807cb8c1ae28145b5480 0x5115608f4479a640697e73d47c58728694d6a4d856af41121944886b155587c028c922620842b23379169a0365592be912266288ab047a23cd268f38c83d435a8b00a634a52911ff621362d4e1c9d343f30e46b289b0f75621be294a2a49b0694c8038faca7a46a91ec9ad59b0b011ee667c880f8019b4e56af40ca37adac555 0x9c5a9f8a35595cab34c93320b44e01b20215f452d2501d809a66e37b7c8ce661669c06b41da64116ae28657653d21ecbd866c04ef59f094b5b4a4a099edabd635ebd026c6b9068ac434eab55eb01a7a000ed8ab44c822c5ea0538ad0d2a284b57c549105738a6f5b55b242b956680a086e33ed6b330e91b4f318d4af811bb82b 0x762500e6e030edbd29883c517aadd06eab654c22407330187718db945be1cbc5b6e4645cafa0d883959af4ca22470c6b7cae59629c198fc51aadae4d82abd170391330101060719238cf64112cae025ca7716796599b5e7d2f385820b83936c5b6a3d135ebd615ea2470cbe959224f6c5b6a3d135ebd615e8f951238667069d0 0xf6bdc2666c12838df1822e0a3accb8c94900210daab749c05a57086c41d2659992314de0c30e8eaed574a6c427350ab435edb141da6585600946c3704064c063cd82f6879b973b2e361d0c1eabf063ff0c0e7e6c1018f6e0809411f686c0b80769bc16fbae5073b56ea3055c203160e91b02e02d266020477f53bcd33a2b8b5c 0xc3998510ed59406b7996010eb61af61d5c4a20e3629c03b0bcd96364832d9e7e7d21c83204a1c6520620a8a689302e7260003a0197110f387e20ea6f71b8a1af65d6c0c983a783a580cdb7147daf70a6a048d9b221e710801971243f1162b82c0c1b07e8b3f893b000942f38c1074ab2e2a15c0e50144cc695ea370404adc51) (l 0xe3344b10a166a2d57e2ca075f060af1093e0503e40defd3700a3088046b57977ba8c30010abc5652fc110f39bd6b538d6bd848655a033edcd1f4ac81b04e0b9729ee48b2571642012fda54c646ecf85c71280464a5e635210c158dc83a599e75df00d51e6e3214d489f101882a29a24c1283d671948e4c7300069b061d03d4bf 0x481106d1166bf42322a4df08ff998bf03d4e10fd551afc0f537c90c464549900b8f70230025708f7033c6dd9568125e6c4457a9485e90f7424f9ac1ab70d62803f5a16402680708354256ee2cac5e6b53f1c08884c676cd0d09d602446039b00c5aac41eebdc0b803462595f2911ba231beb459a2bd422190222ea722b85837a 0x2d13304a97e2cc128031c56170e3003c6f41dad9d6373880941505229a24c44c4ad80004b0669c881e0152a0674b054886d512c0eceaf96e899079c2c0df0b342803b18964669fa214b01166afc53c0292987cae2f7540defd3520a3088046b57f1c08c071a243021ccb99958acb116acd0bf023475f330c15e2dd55940297e1 0xc0788400d61f22a0003984010303360ef654157ea3741a2c44c814f5c9210045b3836961a1c116a86b4dc2b0d5401c14d082b0d90809be7258ddb90ec355007053419c076aca5409a0ce009d998e1ddc2e0f741b2127f7ae231411b26dd7bc4a8db2479baa0ee68d5334d2be2bb297e00a06a8394b57f26afff1c0edeb090dbb 0xb30502aa8b35a56dd2e2b9105aa0a9bc25516ee9535a96295496ecac65ba20b9e7332cb04c659a0eb48b46b50c5323dc3318b1c1586a681ee87858a872415ba716a0f0606b611ccccd0a8a36bc3bf80743203559d66378b3e310620b7a27c9ed484a0a82914d1265ec38db9439800309a6c18688d4710150872c401a71c60417 0x1ab035bf395da0b80527e01a2b211d5880b2e594b1d3ac350d6a88e105880d14d00a82e00a55014e4fc02204eeca65c0d14d00295400cbf0670376f92320575d233303453400a5501f8064404376f32e4308d1d7ceb24d6a798c532c1c4000712b6dda171e90f741b2127c354887804ae086354dba0b87d28e1334f789503e4 0x98afd378b795371b5703761276072d7f07e01c7378abf5e9a062981c3014441c03e70b015c1081b7530189f480df87205ce381e3c1e2c3f00dd849d8787420f51c900d9a30406bc263794dea10537881363299806ac0d6c035daf385704206dc3523e90e4a60173367a60539201b37a88c10981a16f280d79bc420a04d8ca66 0xf48404fc203cb9bd204129dc5b7836feb741e5c3222f44a39315071d66118b2ed8203b67e1bd203ae3f911db5f036aab14901f91920190d8b2a378f687d2da953438c2391824fd5ea395056096170a40980e9380b318969aac93a67c2ab1ce22c0030669009a61e4c05a6f101c701d37b41f8073c37ecf2d68420cf111fa83ed) (l 0x6294c103781c5061b70ee2c9f7e4b1a930098e0af3ad1384cb32e8718c43cde3942033e4e02c8098e6e2fee585404b0d57101505213a074e4caac0030609389a62027e0dfa80dbe59700a43f0103781c511fbbe8076c075cd8223b63f03d186ddb6080641e7c1e6c0eeef8160b25590ccd2aece20714bbf05f1ca248654de91 0x3759150ae52989cb8b0b957a034e5f0c90d402040c5a047be28dd5461a0844748714078d3237b562a1010206f06d036565abe9c732a1b6f719a81313403d79534aa20f5603bee5156202116a94e46d2cb51da10b8b9c3400cbda0d8a33ca9322fa71c0087a76f88031ba8e96f6aca4390d10149f80808c6702ee23f701e5c0d0 0x3724a0596c003c2b080d4940b5563a1c101ef01eb3828365cc06465ce4e9a14818e6324917b87ab40238e5b27e1a004051ea6e7c06380812d9e0a818839fc58250409008c3d9944425ec0f3a3c5662d4c434ed282c92084b960e84007c38a07c19019fd5dc6e1c06d56be1ae591d8c0d005fd7d3a3021018306880bd95750811 0xc84359c0b0340e60d97c974176433382b018492f84e02cc7243123f44d389c15093393d6b1cc00085830f6e0d1bea8b87fa03d01cad037a8b74881a07300182a06245587a87801aaca4ac2bcd2847c9c249523357e16621428c984586e921596011158c86a44169315940102313917bd9082bbe02a29a0c4e4f400458340d584 0x10d52533072c2221ab41cc39ac741240c3608033df91b7e570b07258d4a22c2357dc06415e677c263a68312f67d5ce6417919fde07dcd320d0fc0064a5062cb7421878a4b901047eaddacb74e02ab147681fde8019075701d3488b0bf72123f9c0f9a415c50ba01df17bb1097280c878a4b90102007b79536742d102046aff81 0x1086b4eb010180ff94a3f003f62c1cd0454b321059a808684d11c917c45cedcae7003a2dd3b80f762c11914d40d2b55eb0ad5a10b01728455cd00f394e5177805c58a28158b8a0d28b84d565e088734020853dc375c60070ac234b4a0be1c6f8bfda0730e8b6781e0100242354d2a88ab4eb23e4b603806a94e5a976216a078 0xb86016adc3e18105b62c060e1b34b2f1ad608a10dfc307391824980a1ed22c0441c02321280609200003d59ca4540821cd0380695e20f7ed2b0d50e1bf49c72c220299a174a445c738838abde2009b65f001e067b0c81811038895a56907242980422dc6f8ed68004075611c0649c8481ae732c0081c22a90d7e7081c3514008 0x1f0b83e711b8e9fe02695b5a19d411d326161c40141983313429893802002e32449d993456d5a28f392b2f1ea102482a7cca320b0f9e52b6088223cd450b417c4038691920683e58fb5ed0f30893c0532ed024803089cf276704a4ad025756d180767ae055440f8ee01115efe8e84e8160870146660105009c0b3d340d812199) (l 0x2736b9406b47a9c8f4457af405e3426a60004370e2e753805a99839c45e677b393d6b248c19fc1eb0b8582502860efbc4e1139e4ec14814041e441cbc178982208804176a782d1f8017ac115f180799fd587833bc8bd91ee41679b84587df1dc128001454a185c4387603ed83eb83e989a1381d100878bb493bc00c53eced14 0x6161261265c29e0b47c276a0b05bd71424842c346158b339d039e3039d6c9c6170a78104fb5a103f383f19fc2a6312485a12287180dd0b0d18870ac599ce800841b8c2e10e482fe15322b4d115a780d10bc26c678084dc1a1a57b4aeb5a8a62a6123af409b034d890838434a781582e301ba3cd4505a888bb46d5fb558201000 0x417a8a304d10724361fbc085c1fac266e530f07d2d44677adc34bfab10e735a1dac72fb6c11704e44502324d023a5750cc33fcea0585eb84999da69f3d0e2c0782f51f4042ed21c0ae195a6934124f30f999bf8498782a40145cc7328c481eae386d5c5b1729adc018246c13339da27342f06963aa069c2a3e8f13845811c424 0x99ca820cdc057ef209306b17888f87c370021060bc0c8e3b045600023a03fc663480512b684ac115811389c1341882a9e2cb86084d1d9b8888d02482ab495a29064556018e6af200867bf128111a524685c0600765c42b4d70e810f934348270ada1e80a25c02573918249803ddf304364506d6232b58647e080d7689875885c 0x6c29f04d39e0449d80aa4d04d0b82049f388d6af28c03e4c2438615b8de8006f5bc8fcb1a1d10f2ff7b1638ee5318bc00bd64d06212105569278b00c2814c0f85c1c43e711891b15808dd2634a134e78918440cc7a4ec03801848b5d5acad5484272109282324a0cd32d82fe44f454c1198a420e8981d8045e4801f0500c8308 0x94319e61202b7247625ad4c4dd9270a0021a6347f1480670fe602b65d7cd0136904e15b40a22692704ac1556b0b80c53414c0a081288d054556e21f300c73850af20087704a4251431b02c03e26800c0fdad24a5214cf32e008ed1182682284a3017c8290f561f0ee17e9431299610e1703d5c641b804ad4e4197c87556cad31 0x4725723240d1343cc4d5b987c1600920900338a5f0888ac02090d2520836722532e039e10b8e784a4e255a68111934023f098a3420882806bb5c1d01c40f472942819839a68e190d0c098334838848c2c3263d6050840d0eb99e0dcea45b4b4304d24c720053f2f8749a2d634842902884ad14026828268d0dc470e95b41b6dc 0x22b69a471684ac283885404e01a3c472831f440490a3e091c033ca784014155835e46092f1304411176970507e1e102e568cd085628a1098b04380d03e3c4a0c124121cb4afad08053e245000c2c7d5a2c48e46481a2687989a806fe110a5915804121a4a429841b2e039dc73c0bc600189e6be25a080a006160c148b17ac042) (l 0xf2003942f1043b8d80d0225d5ae840d4ac1cb771b502ed2e60182572c29f2cf3568291971aa4e450208f086634c0085071929848c9a09a9125d5f442ed2e67801279cd5c636e405ed0b5c2ad990ea9604276edc409a9f82c01299cc525a049e04760496071c625c83ba6b3edb48503ae500783c8e51843061f203303641a0a80 0xcc54e230b819b8c020982cb8f5262869a9b246ad2a6e30144508e84e841575585c08827b98044dd86618045bd4dfac1a394198399a661f518035386011010015308917ac9a6101355d5c2c1cfa21769730491436b1a1d7471c84388da85c609806097c101044020e310800309024822f9e1340880b0bb42924f4e025b008609c 0x110352b2e305d2c29b6f08f68906fda478402209a8bb5d11a8722aa200ce4139c82ae8218681c220a000d0e4218b503d02f5014100a1ac68147874d60602e1843a13a1521e03cc00004e90aa391491d447cf90461a0c00e032cc403ce900b2b7571e96255311052717b9c8068c910c5a81c63d0050611a33a13a15220a88304b 0x9c81843560f16e180e552bce06395004d624b7ca2e4d49c7412202ab6a9702c1009639abe8ff5aa16555403fd8220f281e065ea42a0021561141a1cd384be4de609c00e730c891f028fa07f72c8ba6465844c0c76449726ae492dcb7d4a4848e7a298f9c68139024698410a0a60429e2de4099c9176a21202630c5824948bc50 0x4300f989c812455818f7d7fd7ab02829848c8070ffe0c82930b0681801c3d42ab728b904cfa4c8a00631f4e3324c131cc5ff79701b59ef30114a9b06a185c9cf735b926a298892df44960c21abaa80f2141683e87e013b96e03c1abe99196b2204e6e212241d96c583284fd822bc3f8ca2c22c221258fce09bcae213d2c88c00 0x7e918f48204089390a5dc48c46a455801bf540c00e01a049b489562c2f4809a880fb8b0c82901039c9c852ee24623522ac810140040a0aaa08e9c2c73df502300015c47200cf04970a59d0f456b135690aa8622ea0f9acea1206450da75880308e843c9273d4a48d00c22a1ca2b0cead665270037e352785b881a78b13d475c2 0x409fc12ec938cc32026101a824400ee4500022c1a46124c4080781966208c748b7502470b1abaa80f2145c6ba40a3bc0ce4019e09ec1e24405a0fa2d08e2cd324f63d1ac0243235018986756203de99271982639a4f97401babe82221aa4a0f80c1a90a82ace590449484970907a40e04059cf40d04038202443091a10443180 0xd23201c1e354a2b1ccd30c8d41221e058d05fbe6d526136c8317bdce8224a424b3f08725a51f43f0010516d8b5712dcb5060037d89c814786ac1e081302fb84ee64c1092cfc03c1ab048632435c145b9a4063dca84740a1dcca04b0a0a60aac631cc68f1ab0480f04740a1d820c648721e9cc2203c141875da201d366998a819) (l 0xdb860516622053e348605c8c57a9845b102e59149eae04399a6fd667bf1c9230486427eb54018032558e882707a690135101e236c4dd9e058d736826d926b701320829b7482301e23e8a80b42d087a358052e13118eba07388c640a0c0a4c3a6f9a5722745400e65034a4c02425dea6b22e5d1f5fa7c7228b24c46d82626ec22 0x16028043e208c207dcca10366091a01519a0f09768f013f8202443eb7495c889306918418c03f307757112d83b0fd33ab28b8cc00247918267fba060908900f49bcc54c2e6e701b5c489ceadcc47461063ba146860886a6180210f4741534312e403361807b417003019c42c071b0c8050474e8a2a05304fd8a2818427231d0e 0x1a0fc429abf96da325350f9820a4413a891e15ca10f42833a0a908a0088185415605005464a8090fc125a54ba904444814bdd295c574a08928aac049627a44c5240da300303ac0d1fcba25367513c4a0a4e1268f0aad4c3946a80a24330e2ac2179353a6adf423ae7514c3f1d60aae140041538224a424b3f062212b662a4a8 0xb773e9986b4104e68c4e73a8474d71820f2b9e40d2308950c4410039da4400d6a4160026120402b30efb055e25b60aac782ed5762050952cc15c14b620a759286721521e695663004043f75a048ea275512bb00dc22f5823c1f10c0618b42fa0716818f4e6135856bd200908dd68414571d44882390c311e508a98f40141843a 0x6b0bb97429fe2d6830775d347f530c5de9fe7058a887ac9c056e060530586057e049f60f423cbbd3fca198605444e2ee40aedac0135d022537d0a04820edac1c7576a4a8adfca491e330e816145a1dfe0d0030d1fd48aba0c2bf82161935e88a3203835c086118060aed772d6009a056e56020dc20cc20bdf5002a8041580c02 0xe354048752b235064c263b5814575064180215cd209c5b04490aa81e0441e74838b798d6006faa0b2a058e3fd45c698615c0892d84701e503ce902824cb201cfa1683c91a667b886d98a7b319239f916214c213c383a340c0c80d054d6303761194601c55875ab0a8b5b52d89fe084b5e0ba25d735a007a14211c0c78843083f 0x20b4c3c6c5c55c1c00c16312b44d0661b6d5a410d80c1a2004ca38ab10f0a10095807887f52aa10864c2d9685407d060326093e830193199c1e004431380182e863af0f40247557d06b09e0627a0124a888078e154016796543f20596e912241e55b06a89e11e342ed622c77996c09c0aa802033ca68605de81747d07d5af08 0x259f05b9194d88b9b6609ab85a9edc024fb187202cf44b0ca8eda95d7dc4552b80f15a3621f0b812c2de0c844b2053b49d94b723280d609825f5b102c3ad946856d96d9885b0fcadc3bc9590a66507e3b0ab40a6b41145cd0980c5e8184c30cba16408d6afa21b1b43e39ec14326c180420c038ab10f0a5b4270852a18499028) (l 0x84416984ac36db9280c34749fd01c088a30cfaf5c039b04811d65fd83d15982417451d787a0123aa8d33e8898f8866fe9061ec2fdfd01c00c39b5cc21a14981bb078f30f000de9189c147c39da05a159c58662ad9d76cc03247c4303a605be039e05b65bd29c7f83f0d402d74b08ca6c430c54d8a65933c2d077911846322582 0x202800cb4758e991386b0918647018607055411accb60d50ca5b1a2ca541f464d6600404fe78160c1630cd5a4106b00f118491865a175710411556d0134af1174b7a2d122c95952a0fa1470416d46516f52c142cb45873a2fa55f6202cf4134e218c2411003ca7841a16e0c0824b186659885f4fc1576c9a143c00104329669 0xf6892e25e58f280354de6366a90fc174c404222ad6af02b2a0b804ae53b60d507a086015c10efb9510fcbf36b065a38bb703f2cf179a1536410987bc904ce9d0388ba047b129c5c09612ca46510440b0eb749ae6856d96c56d9827156b53de28e82a400904a70d9aa0b3c5449512c76e2583983c9f6202cf42328ec005a1764c 0x7201738cc52d2771033b75523486ad197100d1c886005925ac2e1461d6c40784c482a59667d661c55918fd8097da7c64ce84e84652a43b0010517e9d020bc5198e0d521d800969831b73807051f15f62b6e21704d7142828cb4c15b717016381058bd50e043387e40b3c107bd8b311c00674681718f255436308f7f5aa221f13 0x62e891646c05de448d4173d910525b43ca3c92a20715c077923005d6d897029c4b28823cc103e5819864bea92c05cd2ac96244111b46725c172c580b9286953043bb8f51ea869d4a54975081e48e38b1b9181dee58421cced3a95d42a980f204de1cf672044710de10d605946e81d5af0cd4656791dd52c215901db361450835 0x9b5ee611c05955dea8854c96bb20210c580d563a233d39c05909aa5aec05842a2d962657205f6ebd01a91d45b205f6471061b50b471e18764eb94b8bad4e710438c845718bc50960b305ee08ee05e8817999c430029758bab421fd0c312224e59728a33d5159088d31a3e5c4f6000d8660181c477e88470d8c8cf1c821ec4a00 0x61967d606619fe54044992c23ea4e108bd4132f710fc1740294b881f45964a0844c40462e88aa22c28b9d95c1ec2f5d66b53b8cbac469886227888f3c08464c5cb47b869cf88d84d0e4f30c031e9b990c90c76481610c5f88e2ec575a8445b1402f70887088300c77d62c448b10a394d2c0451e4ad3b04599679ad2200822801 0xc0014601886061c9465036d9c81190b8bd96cc04363f090224b0488601a24116e05ce0651d494157436849cbc819422cc09dcb70cf75d50b8ab88a04578139a4e2b8822087d98ec892c9e2249d82c2060e11561e12ea0606114e1146113e1136112e05feecd0aebf00369144a7570c02e05b85ea9411a084f4530c076681a47) (l 0x3a0a9096662b62bdfd2a2ceb456c7806604c054328e112146479866d399c00886407a3be1dec143260980420c1251806261e00a7b126e2288b24589213513a10e9e1422ed18a1d0bb2658260f3f97d0e43287c15f733843a9a9f93b2d3a2400a8ed0b2194007761629a65d06098c636a201dcc43c32b4f8323d3e8b050c98042 0x51948789f074040bb743c1e44897383b64320bef117e1576af018796c4ae972ddb4f1a66b6783a1600903d5c000c5f01878ed57689800fc2211e4bf8d3a4692c078dfe0e8789194120f804c285854918eba8ab308e101d490a577cb308dda054708650b216629803b75d0daa8300c908b0261c21f02c859dc0765030b1942603 0x8b0e17d2ef134805113812bb0d8422800b6d99b5dac46fc0fd81c50b103e087c597599c04ac621e86ec018d818bbbb5d41d021825917f88d73268527f8f9099d9a4b68348ee97728964c284698467846584639b0037b039c4619c7441226363c35c5f28d15b30183a77c220d5ee8cc52c3b84320189a604896656b03684b7222 0x74ce1166c8063eef52eeb9c4f9dc45abc46d856daf09a44b406d1088a849c3cc4ac4394c5270384d6c0e75c55e5b077e24cb54c544318071574188c7b81c2fb4bbabe97788d14d201444e04ad1434852b79913812becfb400498d9a2818236ed1b4852b79913812beccd15da1e540c002231ee0105dd045b7ebbed0c03454502 0x885e20106310e5311ce11c63680c8d722e691f6e0a4c45231360a5ce8adcc1a51a24c0c6a572904c410a98d5cc48108c80368b81031844c2395b04ef94c4a5203481b4c127615493061046f8d44c13b046111f4682ab85411ad141a6bb342ba06d2dced0603b31b513805fe9750247150043661a28ab82ba06d49ced0d4aecde 0xc62403f8089ad895ca629389c00d520738041a3c432c8c6033c5598eade57b224b13130406463684998e8fc034802287832b5fe85c75811e6949dfa1e00c9c4b1e84bb26657f25d97ea7a112c11de92b9952f0ad44a41f9c475a3445ff30a0883099124481a599611209f73914ae4c024c8f9450f3b2c8404881983c00f730c 0x3477cda574181ae04b449c862e0ce0e4621983c47913cb60095cd23c146d3ac5f484b49605c0e4930782f1ca354670f3aba0b8a2cb7a54a29a44381181fa7b045a371b22b85664d381cba0f3a5f80ccc0cbcf70163d29774efa690799aa823539e2808d1d7d0cce5d05f8f3a7b80b019981979774d20a822c77d2b44cb3cc23a 0xf133e1a8403147c7a2a403760f73be93fc71d5b45d50b81ce866715227033301f1a3c89e2d6bb371d3d4ada0b87f839821a199cfa86e023541924c836019043a569590382468130910a00eb24859e4e152187807b64c9c23c82348527a95b4170393704e343338300da6b812d57490c5c0e4930786709e5b00382978c5522700))
(n (l 0xe1610f0ae8922300297d75b8c8435ce61521abef81208f637ef025e12491207014241c240c9e1d3427ac01768aa08a0c076623fd29d5c111c79ddc0a03399c8f2705e155a24d3741143e0b7c23ed5416c4026d7840aa8eb066e26f76a1eb51b162c1b52d0179816d847b9ec1867a14c18000f6c98d0f8b03358c0e245e6018e0 0x177427c46c063e067e5e13d68fc78a9160a6f180cef54d2912219c8e59729f48211155f661e6c487a533002ca110bd20e1317816f727c46c26881aa1aa30144629a11e4154f6aab869a9410c04f0b71d3427a78bae860170090b550369e221e129e85c38c8bd50e366124ef60854bb019dbc344b0860a63c2674f625e52e0060 0x577d5c42ba02b2a07511ad9331d1b41715d30043009306d1f834ca2913741079b15d39cb4c765dfa06961e1e3a1695a80c77332c0d2ec740d9ac64b22ff1d903270347429fdda06861226c60751e4575a2808506dbd8091c867202357dc4cdba0118220384c5e05bdc9f11b09a1c9fe3203762181c34c68fed1d998522711193 0x98256283836892c22630069e12369a11e6ba22880eae0b682143016e768299d998452718c03c0c0ef05363192a0180b1a1aee56956f14880f1f326053020c21044614e01c52a23c92c0f4265420a1934652a43b07800209170ec81b5802451656b32fceea5014f0950f41a52214c3f0051755c163d6720b3a0c3ac4348c5c55c 0xd880468eb9183292e281e006af799084e0040204492440d5c1930cf35d114407572ba1e5144069227494c483dd892718a88c40aaef909231347b808ec6348c1a98d57123eef902a92e0c73124912f48382462e0a2db879355bea5277e8c741c12440da1fbc225d98841a413ec45f180e9a5b8bda00ca7822298187a95806532 0xae83dc11846059d9bcc69b22b81541782302541c3b60488283e66f08d4e91561ac8a81f81f0670a605014f6e9c0090b52b395cb2c603a28de1509ab7ccce18739e086c06b7975a22e3981c00c4362086f844fc2a09c935661ce65d6c4304087019302918c0800fee80a297e3dcc152f89095352588553c84460d440d6cad0730 0x31c308c24794302442e09e139b0c37010c08f09340cfa61438f6a5b4090bfa9550489e6000c7087a62b495194a9336579483e4ac2f0535a5f91b0b0c2fa84959ea21e8122d48ce02884308e8c150b60e93c94ab0e2d124af1c85b45706ba06be38d863d45cd7218c17049b6651c2600003048046860c9ee4301635403319c0a2 0x4a239082eeba6183fa518ac3063e683206c6720ad76d2bc0a5dd58670405ada129eacd54a5609c700ff96c499018940c180bb0a3c0224bdb523a2b0af03fa14b6182d6c138e0225b00c00bb749861ef5b507c4c983c46bfcb558143fd04611e8425134e2117088a1c091a261990b148301a02678a7b320d99460016313801886) (l 0x8b1d21402efc148f1125f98887c53905707183058cc65781c0f724cc3328c381458b8000219aa8032a82215c3e28e3af0e40c63dc838145a66ac07f4c02720f82b695e052c5addd5bd5e0c42563804b71e5b00c00bb5583e2fa0f7af253a45588d611f2d23091e4d88d74ac26b52aa5f96d5cb8fcd185e0afa029721b0c16b68 0x58160817148471c7d80a136a46124ca3a7968f40c793fa0ceb893310470024180d008a2481f70c96c28c0c00bb0a3d11521627003147cc82c65152b471c920a7c4024a95e2524d1ab016f60207f58225a90064f6cc630cfa08c275d3463e2090ad64576d1435997988022dec1b5acac9dd8367190af17ca47819a248a81aabf3 0x7810e81b3849b89dda8c720412061372af051828912c984a83d15e1535602500f540c1b7924655ec4a8b7c9245a248d5445a95523468b38c73000698c4e4f6cb601879900bb190e1f92be80f89ef4e904229ec723836a03094d0085588d6e1865580fe9804e41f040c2da5781c1018065249505bda3c311008c11224bcd446a1 0x43bc201504310157d326b065238b48c98f2011886b0030ca471664adb1f312748d036055966e131aa2463404cf599b19065d081f2c891aa86b0120041c58aa803147cba04c2213541a0c00327e583ee0f00e715b6001132c9444394ba91c9aac46b70cfa7e59c6e42da18caf00503203c12764490b80513a60014aca245a0a3c 0x3c0682c0b40455cd0d2c03080087242c989072c0ad825b991417916d971e034215ad011573434b00c204a1075902eb32cc6c7d160f14a775b461b0061241003900c024b6008b38920002c66910f03b088417c2807cd5a508584500be2c3a2036124b30c000c2547cd60e8b66065d11a24e8062a802942e2a7b61080dc6015234 0x191456cb01bf94e07068c940188cd22098b83b8250006580300ded351b155004c32c06de7610fca88b433c5e688245c8cf0a4716a91ac79e923a006d2441cfe0840084c2eb4a1093f45ca00250ee45c06ee06e619bd43e686d2fccbacf37780013395924ebf401814fce43f22e6fa9bd47fa188373095842b31b188058d1b4a 0x2a0b3b7e1e621883702e2866964566da3f1c9fd890b22c4c47e840724765250b6c3f004d4620dc0b84566da6cc7e0a6b41de5040abe990106cdd84d60ca47164c7825b6cb7cb463d4a2bdeb438e63124898e419044e24640facc000e1859f44143b1b43ee9a2664043c189958c4a19b4560a2c0521b55fb3b87a0814462a6a0a 0x32fd1948ee094c21286799f049d018b111601b83f14f58427613c0538261ac6189181948e2c00d83837246f54cc1883723f4456d9930e1f6ecc2062004f7c2d3b087e080a88299745a19e1de2d5e51814a9184a58d2d01f9663460947780605313fdbe4d60e2c1af8c5d8106ccee24e84a2d01f984aab5080b3006025f021c93) (l 0x5681651a15b662104f704c32341aa3071701bb81b98ee094c2103082640e3c193f332524e80c4acaad5f9c5c6f579ca4243101c59e82f81f81a0884b40539170188013df0b4ec21f8200535a19e1de014579f527924a126611890a3b44123f42110ad02caac1aceaf22cd42f8a4c4011098acc9571dfc070e6cc1324e035a9fc 0x418837143bcd45ca019e054dc5c57d196a46104135c33852098f41521d00d0b41e80a4320339062701d7b3020042051de0a627fad2882313c91642e83ba52894a0036eca3e12b21dd001b931624a7179a965104072e1f86727d57dcc355c009d046a40686053ea9a640e4cfa23f9f72b662457bfe2eb2d5c00cecf012e931c8c 0x10d9945894b1b48f01cec5c02824d11704b40b6b0856919479e2a07a29ea1b405d2e63834835848cf0375858a6b4a92840a220e251c0b215375108d7c08a185c1cc001c801bff2e72ea406416b0795401cd9655170ff4aa15f491b5809005022066020e2ca38e03ca0382aa00ead5173ce43f3f35a0dea14b5a983840170b008 0x291dc8d91729b8f9702506e00079119ca0077c1419280c0a61314e46d1be43f2c44d6a5f11da53d29c131a16015a985a2c03106e2100984a07208013de6e4d0073e2c97a489408c101ee012310bf5333e41dc129870461f0cb0ed203013a088e410827be558e6c18003d04d3e1e8a2db3447d43c3914688788ca70c122088aab 0x61eb2b71e987584681994fb084122d1ad4304c8f768fd541707ac0311621e0c58aa4fe1c6630001f40280e8dac0ce43ea45d195ebc6ab7f013a088e464bf510881195f2ea070c2b7c55b433903a3252b5e355eb0b690fa98356e242dc4ffc08412371390498952a20050132e50b8369e9afd8231be4548ee0948380b8f311b41 0x63ed185a30c6dc78161095f095b0b9b7090f022bc8cd429c8314f0d758929b17159b8922d1645a244b5981d699ca820ec3fe1dd1a348f021e61944f82d92c100f24361c7a30981e00080060c0c1c00216c53c350cc14e2b85bd106b11413a10bf41c8a3babc45d0d03288b2c41168912c4ab84a984a78c624c8b87e2b3f15982 0xdfc567e2a8bb313223900c1f6479701a36e4c33ac426cac30a16020f03581f9e1737a0756f5d6b003f7602c4d4f5c18ab81183a753c570fba20d401a6d1ab5848019e63b686ca31891a6e1f8aecc4c88e40302cd3ec8122101b79d6a3ff25c41e0f0523980044c0ada176c83ae390c83444312c6549ac1b239031841d9a8174 0x5b4e2b3277662644723d540c0b34fb280ecc2544201f2329590e334cb44b325413018bc23811a30ca37e91a3237c96a70d742601d981d7a9e5b40701c0128ba2d1375f15a2c912d6621407d4a820da39c864223c3d75ac1fa626a0c53c561dd1f8407ec037308368d4004808895a7015d27b912c1e13825f561850b3c1a41ac0) (l 0xc3ba026b684fc0eb00de080010522e92095bc8ee3f292a545ed031829b47030b3108e0f613648963807e9ef1bf51f27092548cd5f85988534013088b08142e1fc1a924c1b9c988450c982a4e0b598f41083461b0042f048bb31b1a85e183c0d63d75e163f26f407ecd75362d6189a9eb8314f08368fba1a6ad6120067074e611 0x6390621605a82991ee48ec7803bb2b822179c5fe1428dc0b8e99a5896e9183c33ec80ac1818799701a36e41ae61994609fa66cf8e689c6688b9c582640004662221ac78323f413a8dc1b8132d68998a98685a00efddd04b787e37c8584e1287bea2096b03bb63c20c783a6b9a8651826259c7701db896094000df3144dd2b681 0x225047f847ba21014ea262881e789630a88823438d5c7741e0e122d8df3d958a27784a0e32b847a54154407569bd01fb640a031543f2a21a85a19e16c3f0bba1a633f845d35a80f2ca9a1014c8f794117b915c201152b80cf63c15242222c03c15c7b29de11ff7ba0cf258128d8464bd843626593501e3bd044b2be4da24a091 0x141b80d1b73486648f96c030298e406702b441cfad4e30ca88b5123ad02b0e31301b1505370414882fcc1e9a2a3a88ae595c78619422a2008af30e82a405ae61962c87c4c314e280019c5c09854138490ce4205ad42cf02210050a9935e79d0b5b0260d429ccb8b53405680a146e05c1c825b8a67704a425143c080a1be4868a 0x60dc12dcb26cac31ee27e93b0a383c35a7b4b6a0bbb9f9b43db4ac146390209037bc4d6b0bb9418a78ac3b87742083db0c89f8851fb40f5d372351ee67059b2b0c7b89fa4ec07851cf696b4da93f05dddccda1eda518ac1c8104bd556d2073f63f69285de7f9a07292599441a0f9b95e0b681062704a24ce4c1df68e63412018 0x1f23190318340defd456f0464a05701c1f14cc3124412560933684fc1c0bc07a7721dd023148973085100cfe8b2818718c43af682b031830ba05aa601a17ee43ba2b0da13f042381834bc20603092a30c83e46330a2b081831b59f53684fc560cc18352a03ac4e059e0f5cd18a423570a3ff05838f8139af63681f405f80a152 0x61d05499e22a21054ce420595c0d82105323df02050a920e3fe059a260b994609f949981b295c09777ba89645fe3c3164e097d5863482b5b5866b7d96d438cb2021c33cc0c0e410391e0284a87a34624e91a1b484a1c6051cc130a6b00f1743fa6192b0f4d638c296571d11e7e72928182aab59f51665109502704a7276e24a8 0x7c0bb2d207e40f006a12f60357740316f7d5728d803df622b18441a1d813a455224833f8c51001642410e450c1cffb84129c654f795683e8ae1f45030e349915c40b42b108010237cb322c401280308d0e3ad1960f816c095e9362b04ae640a28db32e9198271b21708d01416c250ef01e98414882fcecae3c3a8a845440115e) (l 0x823e7068c0ec526410677019ca23c505aa46f1971400e58c5a940d892061707b741339c64000a71c160e38e420c4201ca49643e0800b35b06a0e3901000c69104fe938a09f6ed090de68c8929ce0479538400a960185095342ba4b00011a865003c2742497c489149d0de4d854c1f3be140171160f8c011ce58cac8028a00ea0 0x1bb44538cb26a7709b140621cc917fcbe843f2b14e54f7900ce11e06e1d04060c3e317f70fc9353b2d200b00a503eb46284bf9fc45b224d4b8089ba9d8065b16106402c5ac674e11764f96901eac2a66608012c72f832802c0f5797d0bdb60534c8d2e1a54cea5143bd9d09819d0e5a947682c0ec1d0548410164037b65c5ee0 0xf0410ec3f88b6518a07d624d4b8089ba9d80b0832f560ebd9d6ec0dd5f122494b82452de83fde669d00378528fe0fbce11764f97751960980cb68aac71198fb85003c490cce2c1e6e016260d8e2c6d140768c3248480b33538ec0dd5f1270512489152e03fdadeb33ba89d1c241800c32d8982e079f80e8cad91eb1a4f0aee0e 0x4b8f917c68d877fd1948780fcce11764c3a480152484585c805231eb754a130e7f963086d5532487287f08561a04c63c8064e10ae06c185c10706f1210e9c0a4f5797d1fc751fb31d4fea3691e08ac3a5ca1da098cc8e1072ce44e28100d84601b1061043b0741524a59c669cb860b61d384500150ec024ae06c8f949749a300 0x8389520ac8b0a704c30c9b8b50985680726f953eaafe0fc07f62092ca2e8d11b3007667132de02a4779620615c98f131891f2d642940cd131614910cce75790d0463382513bc9b3208af24c42319c304a59426f8b58ac6000e2c4091cb59d05483d04319dc2ace320c4806c00c000a75104ca3aa527454bc79037b03f74d45bd 0x37f80236508c321002ed8d803818c0b06d691a170dc388651a20e5d63994423b4f446313801a947cb09963e82a1d8b0ec400c1ffaa87888da29e8c14112f643c26a1a93446a8aa00b8d6a01cdaa86a88b8083d896998461bec32ccbda5887bdce5a4591ee1f6ca81f8088d61560e6380f28e2c0b5078022e211400c26546b221 0x9b82802a1b804d11f74c5ad5e7529fc1f2e6e0a00a86e0ce100932c1b1ab3269c247ccbf2c1f76ccce704a8090b34cb259023bcdc44318fdb4ec18958e0185ccd7141bf6ad63a44500a20610026c0c420a1b56bc1ec1b584801015b8b80e0120283d48244dc7d06120ce0500b01225553f69c80480600edc0a2749b56122d62 0x6a09079808d514194c7ccce1f8710130c300807dc038246864048850075990261ae26e26585420c517261370500543701204c5a5a0ac8013a422d1546212f0010f60dc006c3a20c517279b56057c25e3404d11f44df2c2a1008554a501e2e280a0587a904885c5ac00c2a058028122d0bed81d6232d6070170dc3ff09b8dabff) (l 0x228d92d3f05cc98d1f585874c7348f023d3120a9c100c7a252020a0aa8196a0a8245af055801b9ac9d215074940c0550f59476a28396891696a5e02b0e308063d129010500fc0003ee62a989199baa1aa026226214481120145312e1bc24b48921661866f61f33f0e207a6e77910fe7401898f3a48d64e90a840c05570492e49 0x833816bf990f411851d7004ccff089b2276044080e1197e01701c342c0a0b584430508c85c0a6360e5b028151b5f07fe089540795aa344294078043e64af78500b0918f407952012538a1ae69609a8c5d3445c0dd80619e2467f10c041d80899ce212c811e45431e06ca1336132e0606aa1aa12f4ab352506fe856a01b4264d3 0x10050e2518a40a0588d8a6302c2443d10df3054f898b530230220f41190e00e02e1b875cdd39cbc4826a2d6af384c145414bb187020387d4102df529693e23673c1e8110a39d82f09af579ef21833816b8d9cf20a03c0893b0e62bdee70463c8b4eb86c804d11f00e36414fa5624078268caf2ec73c14546c133ef814b46c9e1 0xa8609a8503d0622c5d11a8204080494e2b18044d39825ecb8941125212598a8fc0868838b8b2bfad12a8201d5834a4c18418d1bf39009a85004ee4280252c027032fc25e8a8005561545eb62102609dab0a00fbc6c968bc05660601bbd80b03980848d13c48f4437fa3406ed22007499d8dcd5379811029442e26c60401e0588 0x10096408c5320c6c9d948700819c0076ebac483162c1d36402b1e04581306735c2658a75a11453709819de4180651ac8009e5400c62b0ae1b4629040f0b88f00f0145438f40142a6411b0fb202b0716202a0612833a0a91c300d2328c7a1e80514c44101222e646adce04026a610633cac686b80406fe0b1cc332c811e4443cc 0xdab960250230407b85f11cae48dca8894818837222cbf5f214300139da60d609a23fa1d4935e8918c2e0f596410c123f01fd9f557030d413aad846a1586f28b0263d6501a9b8dabf0626ac104cec2024ce0f4130f59685cdc6301d633a65826212f3368d22c7ad1ac1350cf5f339ae07ad9c67f000086811083186c60c2e187a 0xd8661d66996670082e2ac4405a1f8df2368a7a5382623d48562506e7a68da0d812fc2a096932c80401e85bd48830285f262b74c2805800012216b579db3848e41298f18ac3ac28058ed8231b4441dac2f92258b581074c5c0708a051699b70e24236d624f493f02c9338579da23c29e0098073e28b75005af904f5a947cb9b8 0x7098078a5206e0a808c4300d1a1c64c32c0a02d84a0dc19ca0d14409488c76185c1eb30c0016410c0211d8d66c61d84e68a461ca8111521ff861e99c0b5a94d0b7cb0a894a670af18061ea725890cf7785634888941b8b23122bc4a53381602d6730cff075dd942433e06641800b4cf57118ed22508a250f42098a0370672830) (l 0x858091284630b83d6117200c0824fdab58320874233b6058ac8641235ae0925b00c34628110fa0d1458f10802800922e1c05c25aa7441d2cd00f1c402a4dcc684c059dac43d51400565206e72645a88b46b2c8a1fc804d11f508c61707ac22dc38844304847c10e5456038a2c0684cf8586ea6a1525c804441e0b00a61511453 0x307306cb8569080a615244ca354c436e3cbe0e65d6010140061104846109c20afb9220a8423cc855cc62d7dabec4108d88088678758107c106c81c47151ff4c529d54bcad10417085aa619b26ddac81588cd19560111c6062a1301c0341b705b40004e46c91a0acd705b18ae830a92a6840830094601bd48ce50629b461d648f 0x883bc3c62b18a40e24c1271235a9c6c00c9d31a109b77a46801a1902646290062a2d025906801d0bfbc4111a66b5784174ee8a0085854601370b37cd01dfb81684540d1de0965883fc088be161a18a59b0ae2641087d601c1d126b53b00ef18818a4dda4c0e561d7d573b2157607389b309af03ea4400e82a4f5e3cd0b38c001 0x16e0367d22d6a054902ca3a0810bc20aef026fc8824708f1e37a0991301c0bf88961a1b43d01c923cb0db64c160f2cd82cfa543691c74d6c9098398001a33d3441c0226ec39b8641846dc7aa7280330965f1130080a02201a64b989828b010ad340b540e202761a06c21014c42fc2c2a3749b45b826e63cc481c05c00c72b4c1 0x95418c8217bbc4bc600dda7a12d68e1301c0c78f181eebc2cae3c7e68f110420a551f72c85345b789547dcb214c5a083e04c67c1b273aa03be8477831960478d800acb98f425ae204bc4c8980e06e69a036eac043c30250881119a95541a352d687b0c8903c9d6447152c815c98cb20a601b843336889adab484163083610b54 0x52b2006e480c6058087d2341c05c026883926e702c551b1888757c2c88630c808c0e1591b076c04d234d903ac503861678aeaf2ed3437d3310c4211aa72804bf04f66aee0a4818228fbd2640276da2a0384fe18f26e08cf70833300ce82a1a0438690025725e374b7063c1700d659102d0d7cd9150ae264b2b8f1f9a3c441082 0x900a4a5a7e0aebd980c0e240ca725605e9317730467e02cb870270c65729b0845016a46fd2ac632c84800f700fc1e3547b010b9141701c0bac5e410133e721c45e903298b119d8ab98292a412985a914118bf153c2299493f058c2905758a4a5a6b806063f8052ace14481314fa2054c6aea08a10b4233720303811beb43d707 0x40b9810dc6b3811b0cfbe3d82c831a6424001f8a43f51ec3482e12c2bbe5f073240140044f2a920b8b361c49f627874c5252d35c30806098a7d102a63575042d08cdc88a0e046fad0d3c18eed711405a802101f66cc1493060c0c7f06a6989264b24591a68bbc0bda138eae881cf0866465fe28e37dd066ec2e446212b298f72) (l 0x9a8361d311943c16abfe384170691314be1015a21680687a01f29a8f49fe2236800401e00c68c530a917ce489223a0862812672751ab80bd12c0613827b90e050b6d8d92a30bd2b8631106b1040901818c4a9006e4ba0876ac81c05c19006bb8040a58ca340b9e92aa9a37ed008a493ca81d03e9e3a38291f62841494b40b50 0xf8c39f1030e8b085d63b4d0d720cb2086afffc639800008e56dd25450a721986c620bd54647aed809044106a2ff0ad460ed81c0bac11d8243c86c270ff1048b264b139632b0617da900918661d6851660a090e082b4050e505e046b7201158e4be29ed08761f6e8204fba0d901eb0e09c14d039c00ebb2c327e403505285cdf7 0xcca4c629854b62367701b87050816280a27a01598ce4d5704245d1b887d41905d4162a8e086bc48e54135fd2aa28fd083564213ae13a6a7989256b4c11b09dac121959688ca2628646209164882c3323e63139e07b60886c950d00eb428dc783cd8d663a8ff8651b403c87247a0cac0a028369535b98245fd364c13441e2ac21 0xe2095cda429b98245fd304f1f42527c45f1b3348ef053443c3618759934f981240685c13ea8ce586aad9597f70ba04c730da0b30d0b8201919cbd856cacb088efb85d03419a96803c826222e1a168508c193aa9ab409362173edda75051ffc323ec846c2b1d3b89d606888d681106cc42c9af702d4730093621958d028e03575 0xb2a1b42542d107cbf253004d55b04b1fa36ea354d02c05ef1c2519a66992a9b953c660952fc07cbf24850c7f028aaa0793f363598f6091f31819a20e5f1b951d2354dbae381320c1334c957bcceb2d92a3f24f502630683e40f1982aa9bad2a6c73f10a2cc6dd46a99a7bc2e9675f1ce212a02636c9ea1e807969072498a1293 0xe446e6047d83fb24b190299f5d07e9ac63e3106ec3f0f999c04d1077d061d6769842e510ad326632b203c71091ec61d6b30a30a8cf1f2f122940184124ba65f0333082814009a21e4d78b834898a018a51f812699ba649308a0df50687a024a9fe80f40725f1680b74697cc1a000c1c903ce680516346109906099a4a0c9509a 0xa1c2404b330a8900cc5c032b3d0e1249459854480e60f2173eed7de2a36312d8a288aa75866120085c92b7039832b1c88c64c6b4112dec1b4238e2cecca4c6415a01a31004c7d561a8342e0ab2cce4791dafd80447174fb888f85413b6d0b329318a61526e3c2a19819d56c84b2e81310357bc21f850014cd8206fd2cda46a12 0x9b74c2a24018a39eaeb9558803184c2418af3ba5a90abe5f42586b37864e8227ab1562a7c12941075771cfa8d4033b82bb20556c9a32e030362a29f04b89f136596c4a53e8239302fcd112baaf2649f04a1e6419f03cb2f812b8c82cd2459c10f30043e1fa140098464d3e3eb1a0949f117c3486728314c3609df04136e4670d))
(n (l 0x1240f1fa26f0676c72f32388f6961532e7fc708e96a42af86b37812c9f5044f562a645f4c9d0e28344c881158a9b9f60b7c1298cd04090a362680545215f4359362263a58bc9207ec1b02104d534e6a24021d2d88c88462f9eb84d3a36ae2020f5237e43a9a91910c4c0f97d03640972974b34c62713c61357f6124019d3a0b 0x23991acc94a110872d802bde651514fa19303ee0d0d3201916e9f8045372870101c9a0505ffc6f089d75a9418b1cb6011e0da5c7340d44900d003242b108de04d58251240f165abf81a2044d018f45b26f00f280ba8b29a011c70a11406f0ea08409aa31380de10cd7f034596a045656279db9a335068f0b1cc5de0f2750d034 0xb9d5a3486ad197e0eb33d5dd2ea334c4f99544a9a0e8f0a758ed16c2306e1274838151201ebe102361650bf55951000e846941c0817c68904a96dc25d92740a8902020e6cf21eaeea3f54800744728f24148cad764032bf808160646b322d90e836fc4f784f584ed845b22130fe8cfd66317b89ec18c898cb310ec331defe020 0x8ff9990cad5bf121c1df0992e6c4d4879bd1c21bc8292407ab3d7e1307eebe14d46e17eabe34bb207e6960a969d20a49001079e8cd41a006594a265039b1750d478900ebfe03aa7accae0347917041a022b871594a1a93f2031198952e5802020d318a8a3ac5cd1068762a6a0c4aa23c9c58dfbc86a1b0a0b40ced18200ca86d 0x62f708c66c5654bf650717e4f6bc04119cb96c62815045f09f7195d4717b866a004634f68780d0578e1fbe5a400a8117d51b1896c5bc455198a292ba08b65cb76d3c68f578352a5ce019119c069f1844189d62e6a8a027bacb82d033b4008c13346a20ac3ade5299053225823af9421d88d21ab3c9e7a335068bf8081600e5ba 0xa0f0903b2ef318b08d6fc821e5c521c06026092ad04798062f0097c1911d2ce18c41892022152447ee878322b785bbadd90545b0eb1544a9a155752f9834098d48fddd6f082a0aabbb2280e964ba54e5009aa698c4fe71524c80ae37c99826acf41d08ebe266a0485d40a3a54fc060072e17c19003a04c74318922ce13090604 0xb2ccaea00e0802ca424ca682a2bac2350c1df1e051edead3e18fef96150ee09484a286360787b289437c0514d60002328cf57645486198044e4cc2913d06422582607233062e76196221d6569b011e84fd9b55352c159d0a0210640571be0673d1531354061409e8a995c481c963529a97ba8f910e86e5640237aca43c03d406 0xf2038d8660c283fb365c029f0c7f1e800343a0c8ff3b0501083202b84a11a37c14cb604ae19aa628ad9c318920e308c001a63138c8f4c3adb053432161a34eb1c07411cdc390d320628644300841826765dc0585fc231d76c24b1401c2500500502f0384ec8130b0f232c5dc0584ec04ff8d9f6312e3f6305928e08702e50948) (l 0x3ac402458a6412f514fc64b2488800ef437847a7ab481db1b014728028028179611291dc12996a7c95f2601348963a6b97fb04bf50fb85ee98ad1a0442a0787600c6c67ec503af940568d0204c560fef1a42d6396198c3ed808f45b32ae0ae2f71406e4bc512959286f8f32f4c4457cba9dc30aff8447a721db013499e12ac8 0x102c0262484ec84b41c2c4467b8658858428a1416420a9948fdd322822396f96c61eac2a1ebeb50fac97d9b1e997956199e58460338c1bc0c00795c7c8384841914a02035fba3b01506d52402e1a85b047a54c7846611c88768500f5724f6a92b2011ed9015c1cb39003092020001399e5d9c3188312ad2401ff17b8280a3639 0x46c260047b12cfe914054c6c7f287a1d83a18b02e2d4921161964d4f4158299629c6d512c70bebe4580a40c4421f9093d96cb248770fc9d97351964583206b38cfe996b532ac08f0000338f008ee1b1191e87615205cf810a2b2c5dc0509851411cc2c287bc5079914117cb630f56151204ecaf943c0380d8b11193d5d6a0e5a 0x4016014103103a4275d67f0fe40627f41da89856192404a360a5a0ed250f68a71045f03cde6a32cf695da1436033e142e41055a717ca40c41a91648b2c0d437264929680957c03d46c0ac20851d07a9bf40a24300d7e3729c4f97d01bf0e4101d11d05fa4a02929481883702e2879a0c39e839c45e287c1356000239cc23fbe8 0x3504ab010efa44b17d58707a053656ba24ec123c823038018f5832a8ca1446161feaff141c8060483660a804bd62b20e85566c0c3831997223f265e873001720fe0903cf1604699ac64029b1d02fa38c330001b1bc0a1f7f6af2210a025361f232c86bbc8a71a21e6e4180c3719722ebe6b5007f1f007a80d45926585973606e 0x77e8a16ccb5234128c96719a7bd074378287fdc4017bc1f21c6ac0426bf018990c65845863b8e76846aa2b04165cabcc0c0a627fe6870c020ec94d42d12c1b5479320a5803fb0005f396611bf0838000700032a7ffac157fc98e54d02458643c688308d5e6120236411245a166289c121c2215a2c461162c18102c1d141a95a 0x2c48091878bf3f20b9becb841c364fcb32052af30555c5f48cfe9085f9378765be06309006c7ec4101d1bf4c169f0c7f1082920c740e410049062f1c80cecaa64d004a2532d53001d7970c6182e0c1068227f5117056f8067f0ed0233005be438d3b0b0109ce693e3288ee32698c4187c1c1c4ccb50ceeca264d44c290250025 0xea1000f760e0c1550caa8f098a2b104a4e439690745f8e27c88eb578685658b0d8308a6012c0016b20718e8410c163603a1c80b89f0c7fb4e8af8635be036ee400fb1c825a9d09d07604057c9b0f9196435bf884cca644d3cc557c8094d87c8cb21ae02dfc2c0825086d2ed3cb931e8581fc7c066209d43c8251958ceed114e3) (l 0x5aec4306f20202c84d7e04409151c4232218f211e4cd63201a504cc38cec331def25272d220806aea90b000b092e8306c062c7cdc4416001606a969660af25272308201db1591e2e124c1b022721f00a2f00ca011c81595928481b02b037258113252d43e0c2e0cee2416037804b287e584eea03b62b2361450d0d8f1b091e 0x341215a655f46860167a5b358c89c0a9f8a3702473c5028cd6f0009bff5db27e146008b6a68321e34129cb13054a964da568b720082572d1d40aa828b69afc0e8e27b20904000287c160c08c14128d8b02204811904699ac64225b0804e3346fc24f80676498862889819d6b0936bd50d0ec963eef324526c06d90a87202aa72 0xeeb1650299648209a02c738128c1127604b313692c0e402b08cd4561fce80e3bea0f40a6cad738f03071403010001195cf09b53e014d84418778b2762c44657fe80098257b054a96ad003ff263953419101846a43090033fe5ae5825a3a81550516d35f81d03cda0807de0956147e1476ba8c601ada60000353400ae58c820c2 0x8d319fd42c1950616c30c846c42097e2711aa9e74e912e44f36ad5a13809135208d006119c0f8c320517641790825dbd2d7c5216fba08d93053669f6e97c41027dd0a470a430b08239824583800073f09e44be21e0a9b87e000c68ed12ffe4456b56c72b394d2e39c0b96281db4321e344184682402ca099660bbc12dc1c1623 0xf89e82fa9628743e0b6b41101a36e418e6a160013e586318840211a842a2d800264553c8878387fdb295d53476d2a5b08050095abc4ece4e05cb1403200fd846823116696d904296d1f000381d99e44295c0c3cf1a7e104a7780a574eda20d622f8878004529825797c43c2daca17f210a4f0a4b2086104da5680918c2209b20 0x10918585e50068ca0c8a630a5f04c7474a3e5908414788110e404b059843a0a90f30b8a169f0be7a4c1bfa0301be420ea8868211b76e7c0058612fcf32558719e84923753b061d3187052740a92e1f00d809869e8c16a026840694e00171268b656d6fc07412417d72e08080752903106e07084a475719fec50c1cf1319f13a3 0x62520ca424c129286517af81b8602409bc4e8f56151975fb06c097f6b0240c60338e6c21c4faeb3ab477d1bf1b820209867ed0a673900900c1b00585e500681ca99f04c3f89e8dfa78026072014a5fa6f937e8720fc8e90e2b3e2a7e35208deb2945de3106e03be51ec742879a1f010639a85ba701a7c0c84611475c63e48f48 0x73c090110167809d807051ffd8112927382134cf23970c206c305897f3902059300164504cb48462c9c5a623613430504411901c50b00c2c00848cec0f41b18102e164b96098600150402743e081292e73a11344a0d00087e09801838a90f469d0f8744d43c002940842002d160778b57d049b94196401024d7c7285c50417e0) (l 0x6c7ec60b9ce22df027c19fc7400590631844238cceac06750b0c8fca0d58c6a11248063447685c03e2042003b2a949205928b1cb1da0980a901aa4b6f82001ed84cf567c94098490b8be005c007c006d4c092014a252e7003a20c6255f049f800e11481b97b3931eb0b8a1a66df333602d84602c79750de15898c3d59d820c9a 0x4e200e34860d8159505581614c2463d303e4a4494ac2c040b26204007e023ea6e60378066110228bc673d13e05c0c8451d72976118e72107541c5c9d0c58f074d04406360ec05c688a726854028b7e9203c60185b2002e80d070a6829c80c934a87bf01c84904065c0294a40c41b8252fd8a19248dd4ec1874c613a0545012e0 0xb5d17d7ab1c4f7a1348ccd04d3214b0add03e4ba8861c85a19a2afc41c6c93f1690f8c6b0a00e1b02c6e9c07b97e18bc5c80c1840a62a2aeb0ad46309079856ed8028030091751894692c702201876c6c0163b2f2a18c2337015fcc41f5717c330384904d862700336b6c01401811e9b0058ac8f2a0a0d802541202b706868d8 0x10a00799a6010a6f0a6b4c69e22c5dcc625390c705b002134d99a7a16d098d2149b06cc06010b933b7b9615802a537c9750a6dba0349218518016f1af0a2e741ba70181814de556b1a3c091a680139ed4462975002318009ae4bd42283f5b313c4ceb43430bb03f529ba0d99a516472313da90c18074069a5c09e3663c426b58 0xf81a6a74c1f815a9360d2b0b46a6d6a356ea6aacb02d1602c171453869ecb84d726ab498312f60e669624043415ef80201b8b10f05c32008018145559cc0c04ab04db5c2ad756aafe10a735acabe092b0afb6686c2a498e42125ec26c90949b9037b9814f1463805abcc83600eb4caa5946137e899779846c32b10a0138d9 0xa8c41b8581855161960a707232389e4432ac81f14ee7c8c9a65515820b3b8df16a010e056a56f324cb26bf4c1e1b32cb341eec138d661681aa63370dd318e0346dc3239d7580420c0004421f0cd721729844224291d7245316d8003e068a6aacb1157142c0d5766022f53a6166a7e056a498312f63e5a8791890a475c914c5b6 0xb2b0fd03b452182c766472e0eac08754de7618c6e378ac561490be0563900889280cea8563106e148b98a02483f82b13018c5d4501732be390962712fe494902d556baaf96b298024a2b08618950028b1e96c2a61103c7012a324ac21b1490be06c0ac2d4e402222c0940721281885204a0cea3725003be07ec1cd88894d433 0x317361084e4284c4944d6c3a63090132f1e0d854d82c445c80803c0688040db42b1584c9252d0129945f022000ed4e7b43c83b0d8158cd110c7e88973d6b96b3fa9a99246da0253443ed3c0360560081001112a5839b220656be15171b91658800309406751288563106e0708a41d5896e282fc058205eb41b696a1f88403442) (l 0x2a0c08bb8c3e04c86c0c6c1625f9d5d86ed621824131416aab5d492a0e63c739122f6b242130c61d1809407f6abe0fdb00b9b169624a430901894643431b1811b02477e094160111720200b5186000a29ecc921b92b8025165c582504414e080bf0943da1059e41886c0ac10c44b3ab5cb59fc675128521260dc12dd400acaf8 0x82133e0070ba445802a00012c1896e7118c48509a91d6de94c4aa0c406eb8c1f2b8600c14fe09c62c96b5884b961b7fc1ae2865717af695d6ed03c124be0312f6000a7906c07c2e0cc2100419f0038c20c30003180443c2bba8852721687b314c3ca96374c14030611f1804089422137c2bac060108b0f82b28cea5206e1c62b 0xac8c1037804b287d085361f232c1c90d679fda5cb0b4fb2df0640ec1080108304ec3039598c611897e7c0b30007900cfe9323a1f01a75f3a23226c3e40e909c358b42abccc862406103607612804c027a67c23303859986092c972c480cb26c005aa4294a5a4a17c0622041d8430ac0262d23330d5ff50d259241c8200830e93 0x4835d61418d73518e01c0658006670000cc770155009002b0771f24a303006404c82cf37519392005619bc0209c46b92825393c8c00566818181084d250e8000687a50c01780159461dc24df24098601d83da52d5f0408940ac0801d83103a0b4cd502601ab067f224999002560cfe14004199eb5c04a02f3155f2094a11d044 0x485024500690a808c003b003721e89f401200c020d1e0cfc2a1cf102779bad335183e0300f681322d34812b2304e0243d2b1a1b8008064f285153c5184ea09d6140b53c642452260104e059f598c686002da2c1f0860b45281d3c82cfff09ced6b03029acee67b844c3cd509ff2532221ecc62046c3cd8a83348af02564609c0 0x2104e235c9440831e4d430003b2b319df423904d0c2d03e088500428b21fa10c1404ea838a312053cacc9e4b3b92290c005bf950ec0991fc09e630df20b486b2b0fe091486002d91591c1d81d0321cc33fc12d1376b00841b46798458c09005848a2397510c0eccf9601160649ab398132802140080120c009905bf421856002 0xda46e01314d6a7245218ccc82c5478023bfb542a00868384ea140f9091536146435a184814f333007e2795667f1a313dc5a7ca9a247c780a00881fca008501221062b9905bf421856167f928810242ac90b00f63b1131a1c9f56190439518c40f15168c9601f23269944c428c0ed222d28c00569c91dc2b025082c3206053008 0x641c008626b7c9fc21ad960a0780b53e3e867f3280108310861b462d0f313df520118c92b3ba04608e4823b0fff92979d668b0f3ccc7c218c39168a50d208b42564e08c3d28dc13cc68011526430016d32d7300c0213ca9e428822a30275a3039c89d51919458d19347718c41800b7c9750e3441940ac042600133711c501169) (l 0xd801253188c94532a56f01858b61c75a0987769185d8629abce8d31a56820025083c8c9a40ef8a03703d633bcd593c30c5a2d4e139c86002deb588482c0c000103f36450a0096a1541c2cb39837a00868384d64c2b419de13ccf921ad96100d6bad0f00f37140dd70aa4284c31144d6d9209911b802e8b57985c181bd53c88d4 0x4005742c9d25780594c81384b90f58484cbc28b980628f8c060d50c58c2628c7003e0ba7584b9048d306e20c005b1838d6f084c02989acb3fe0010831402702cf2453d2b1a5683011a7bc18c580e0ce6100330902de362b232d844a38c9865489ae320ac7fd004f3259c69334c4abcb981c1d146cff34c62ea3879f2c0426a9f 0xea3e3449b104ff07490eb418594040c920c6b2026d9fc160698cfef03ee00420c93a91085d013447c228519415e97320b03b6430ac1b07e93d6011536bd03d28013a446b22d154818023ac02cd314a09c2186cd1613c4d1006802b827d9d2235d789b502ca4e06050c58d463801f0131117152e09ee090456d196c5b523438e5 0x97209000dc01200c51f18b65b11a3e480c250328140d6e0e34292a002443167f18089600ec0cdb75d87198001ed646496086433fcd5dbc4f09f9a663e0306a4131c904987a66508804cf916309fe7beab940f7c13fc09ec3a4875a0de49aa328473374f127f1297efa7f9432b2559c61906c14c5eda80087d0c572854f802dc2 0x34b61445a18cccbf40e281000663b82a8ca31c02d5ec1894940a18001d833b95820b1c894a00851badc30c0000133fde4a4451300b246303029804fb12b2006e69046150003b13809087a009006250634010a5a46eb70c00004145c27787b429acce1320194011356500468cfe1a62104f72d08d0b63e480c194b7071a14950 0x11001944e6201013181924242f70940db4310094d107621c3ed3c004c0800440064024e7872049582186c3202cfe199862138ba463428fd1634125db92070fd1bacfc584a9282e7e66d9270dc0110090b9002418008060a21a185a07c2d5ea330a01009034387aa7ff80422120dc0bca784f285128c0204ea141f2013447e32 0x9631040024a416f00f221c2b0430d86407a530cb164df07c4c30029908424a2ccc04c63f82ec50014ef1a7c8438a9e808403da900498370a4096e2805e5e6b3b9d5ce48306b0c9863b002f1149e439504ed840d20e2405d814ec9d4870fe0aa70380a0e838cb372518048479b869b0681c2f70a3a250310a40358cee28013020 0x19048452309208c63e00860c200181730090f8a4c28744420c1403d3cd106404c82c0c11002804103221cd15c10eb981862d404d4c2d5e7d0c7c5d0084140320490c316a01051885f803b3f129c05095213de8285062318a2f99641c881cc5558a7dc948cd9ac0002402817c9582186c1fa6405cb0253248fb46da4a03726885) (l 0xcde0f9026f9834014c0a238d5a5ca870c62f03029b20500c30142d442028094424a5421034c94194248b5658aac8097a109c03649f20e70d60108313dc33b0ec2003114c96722b4b4292a014410b0f324fe041dd0ea500ec950072c896641636cc8041923320c133fde0c66624eef546160100c0c5bd6b00021a9e6e25fd4402 0x76140245ac90c330e940151986738042219188a55379109664279b46c4ac70bf20a1ede0f90d242abcf90287824d938748bf24b9023b08b111424056ee804476c801218181a1c0c6c091bd40a11d17209c02111108649231805460dc1f974045484457c7c90d7a311a050b16c0c143a820719a6c9a6551dc631300140a084928 0x5b3024009d2ea004600b634d25e9ed508a231278301a1a185d8e8044510a1c758110e82884863435304e06871517409fe615b27bc3ac1a49d06f4430223430a264cb36b820d1fd40afc13bd62d228f72cb3119463133c82d7313801a21e0aa431a60c8f0cc93030b5398584aad6360070141724879930c3a50055c5f09536004 0x27f8c98c058b788223a37404e3ac0a4e86013a1df8b3942a2090852c2beb1bc1d01a49c74f8a7f8c98c058b789d1df8802f844385f9c2da834172024c6043e692125088c2b7c5390bcc4c743199e145cda3fa8272c318c2bfac999a1851dc70ee243fec2e4f82818718002cd80400bc358028a6dbe43490880a2643199848c70 0x42ce90063100822f23fa98510b744d60c0486709f435604103a2b00d643b585b0dc01878801f418a789f35a20e4fc300031b47e005542700336b7203400a11c661710ce024b0a2658100c8d19b800d030c18500249a200d005704fb3a446baf1430302e41581128c612004056e4e2866140c0b90b3085c602c6381463801f1de 0x8206e198217e192c0c778381c40ac820b722f92fea8e4028dc6b41e9cd6deb815761bd3305fd674a4f4460c850a2661ad28e0101a1c9f45d66e0cf77950ab75640cdcaf7308d3329f04c023b88721fd003e018cee31c17c97e58e26b4bfa2306421a3c03516ac1980ab36b07c1006733298052aa005e619003e05efe04288026 0xa82481b0c32f87c0d209fe0006c2f80015841f148251083710ad02c32eb6032a2b1c392c36ccba3e456180b43e2c202094b00dc420ef00a5b488e1b8926064a2049f84ca90196041030656337ca22e4908454202984c7785d055f80a20658aac9a1001f4318d5aedc41f24a99da4798500a147a1e7495542d7f10e07aa0a917c 0x83301c846e563d7ba6290f8145c81900419e12c56e600380420c82e199fe000637ab3797579e29eb9586c6c0746beca8da428b30cc62c72c0a57ab3782c0c04818acb32cb3c46f1eae987069aa201e00c31eb3f89d05a0188880ea260b83b8028e2277880202081ec44e1a414f880a8e4d2617c350398002b03fab06c91fc1) (l 0x10820ee84541a6883f0004032c635097c5842814d4108a3705a065844ac1896ee4215be56b08dc57a604a2c01cc688f00d4064a002200062987f121157c114a370a417ebe42860d62f09af009630107fb36762b6c2b5c2b4c09d6cba80430aca9d8641454b2d0357bc640e6cc2c31cce47af18d12ab61740982b3c118c68955b 0x548c7913840757a5a34a1e006b0b1b36f723156570a713cdadaa59242af704a0a3620379901b60da8e456b390957e564a0fe09ef5f05003aea1883b12ff3416681839e09d667f224890ae8966452c8637183a4935f7530aca9d818b9ea06d4aadbe686e30003146c42c6cde5232aad6244008e6469aa4e861898169556fe0fef 0x23753b07917a5957b00d6297650eee140b2559626e27851b2b5b829f01660dade5928097caada8091801bc083961fc95742602a124101a01c203a921452022560f0e4e4a734772dadd80e8c4c4a4c0ac06583e0060420408e3c388d2137c139a0a3e7618996c981580cb07c00c76a8ae5321e3019da21f99eaf0b09d34589839 0xaa8b304eb308e92062d358149f8ef1084a0098042ea3181204d2239600c959aa8b94ea99e775b240d8030573857187e58c40061aa601cd54a5ab03de4607c1b12c4880020239919bc9fc0844256c08c0c04be5d0e67c804d11f0a2e0cb40dc571cc41d897ea1839e322c39cbe0c4ec01f09bd05230fcc5578589870849a97049 0xf90e28cc435613acf500ced5768a754572990031e36003f08859ea9197f02740ea5808d28787212ad54f7f02602a43c4e8e11b5754b8256641b501b6210fe1281c8062724af2daf13cf849a9703a0ee0942694e69d83181218715e5b58e838d1a43c075d2952e09348d03224ab019f3137c033fcc0b2c2428f816c095c0af341 0x89e587c090a3e027f8159aa90304cb3acc23a4818a1134ef2d4017e8ee1a80204000c590cf81fc9de1058a605032094a1150687e00cb18d420897a2f01a2010001204840be00b5610b806590000de919cb010044bd155d0980a8e101d4c00b390c40018ae2f960250050fe449084503012fe802295260dc290c1845703970fc9 0x8201dc2bfc2bec2bdc2bcd37a0a463350fc0d18aabf801ac006d972bf81a28a4c0a0d0149c38a87fe7e509e26c7a713da20b0130151c2636af2052b03a98141a029387159726893f263d29c1602602a2747606ea63049215de97099a2e0a70934006ce23e2701abaf4c05759c14030743e09600da9280ca3497049a125580cf9 0x1a2fe0009a2636803da3e4587d13c02e9a70299964051ba602602a0bfb55927484d53f0cb031472c7bdcd58b070fcb1814bc2c0dcb03e0b4a2d036b7f0341b681c582499a2098ff833a2cc63dde408d1d704b0a560cf501cca981b9b2c10c5c2789aa9e0302643905eda803f9618cfe4911310041ce40c04be01770011c3003c))
(n (l 0x689413440009660985f121a1c158401060cb56bc81d8e460d8a586a1c52e520fe41a6c384211260dc760c63e14cd200fe1305c0503c004c087c0d61b1cfc5994116868820119c2e8b578b171baa8443f0c4508a834796c1ba658008dc46ba598ac282010a8b2507978d16a52620fd04b8c42c4c2c3cc5003bb8a42c2d4521f8 0xf28258d0083bca08b32434020d393b83d28087584401094498a1906196c1896e89d060914cb6745e03440012f8089448450281084005a2c05822e001fccd2598152434382b08020c1972404c64593ca33a9903902fd8c7b529096396062b8be14dc3f03449013191633a2796c64c818f6198e5a940316c6105b780810085f5ad 0x804a019e110010164e49d6580a16468156153e14b21d8007f0b230b1f26c91a0a0c680981035d2b0da13f3587c0d8c3ad66504778b57815851f053b0b1b0087718a824002d1064af9819641a008b3f09b79f0e65b400479583bc0218d28259f0d7400234b3b8b00c94021c14ec4d2f98802128418658cee19e6a9024e6022d9 0xf810338a62a404c165ec112b00936e912e5b5689a5400911019c3290b2b3de88c1ac9d20c4a0014c2a06f0fc3883394a0b40e9e356c4068fd398180840cba2d5e61fce832c3201a49a4031eb0900957bc636abbb06f022f7a3342e9488b8871c85138abde067b0a7e660802020db2f80881c44690531c94f489217c77159113f 0xd4356673ec03c14e733702aa93d00434c68f166e5ad19427d2061104ee6003c9c339e201217c86075cd68cc1635b519c08fec1b81552d6a087e77312140231b600cc282b4b88beadaee83ce859992e50f3b22580385993c4583d749589a40379009a23e12a04760108c0e511940404804e342314a0de1546206023789baad867 0xc5f2343c4e05470093031fad198009773e8be4024c89a7f8b5a36b6a50a5e156dc2e140243388805544faa0da3fa8a81134540d048d7d306d46011f5d999c3f086fa20b602a227015b832802041a41545dd1bca311382788b0dc223e08af8c0c0a7e18cc40806318d58041a3e8ad03129412111595c44fa02a1bae6b46600916 0x59f8de0902250e88686f4238116670080d0178470e6192b3e1328c3a0cf80a6470681b8a134b314c0280985d19e45c83e0d88806466f27f0497f9231e24ab2399f200856c5a9fbac59db9c0840ef6c1994a6006025f1c8a403189c009b054351c80bdd1a832585c2f64d582daaa2dfe2d8bae744b5a2b06619d2e7d330d68025 0x42ffc0282dd4206000502662096ba6b76b4c0d900f733fc55d975800039c63cf151123a08aa02ae2a0eaa572a2072b3c68c34b1bd4e406c0190800c2484ab03fe8a4618659848cf1028699aa43c017015500181003c833cc21f2e881abde39804228420230cb87e16396c34114a000501404cb8841a81037001bd58a89fe2ee8) (l 0xa964c1b1b43f083036c82a1f3583a03dca22708cb5170a20a719972b20540138465afcf6360520de4fec1e065e1486a5a07a1d5688282500ff0881e82d29b80d4978216473ff897941154055a75963f19e20463c5a18541c04c0d91004e220ab018e5602aa6403fddc226030530e53958144c8631695151b87784eb5501972f0 0x2a0b4b74708202c0606c1c92d0d101a1c62729014e1af48d01dc1c62a4ee9ff457042e230e57f86d97bc71548899a17485301819ec40dc95f341977f0110226296c0a504441c5a3832e10342e326e330c52664c2245c0554c8f9ac1d454ef13ba7fd085ff804a208b9852a005d69c220f6962471fe2d008584c9dd3d0f519020 0x70685103f005092ee206408c8899a081b39d0cbb40138abde067b007e7110b57748018e2af78b61ac40420d922286106099a6958b536883712b29caf98340000dd6c98c2e1b15a46e25650b4f59ab4245cee1a90d220d8d66006ee1136600527e0a6ae22d0d101a1c62729014e1a2c1e90395fe39a08a8b7407a0395a0e60d02 0xe08591ce7a2f243f21a865a78c564da8a24bc10bff03f2bc919686a144b408e2a3b70bc0987a6883854b1744c9b1b43e466cc31501983881252c87011c7c416e07e5fe1384217fd32047a32142d6ca82a1121272ffa336bc677810bdc181824d88e60b9fbc948830d3e02808e202e859193085e9af6e2606c86800550554dc44 0x188f20aa13acb1f0cbf80ee0be03ca81e8a3682d67ea0bd0d0d781038608803340a9e05d1449b67900b070a083605252c703a5ae6e98f5e0ca90190cff04816038dd0c0281902067c90e40925e11ceed7c9a2070da17231920bacb4174435ee200721602133048b6331685af8c651025e085ff80286d2731b83fc18888d5e325 0x18805576e88b9aa19c4d43261a597c148343fe65d79223817436b419da1f080052003ec298160de6ec3f1816481f3dd0155cb2a8b87fa5509d62910e4053c8040a207171c0045b18059a69580a32a84395186651d08a24cd0634b42005e66851200b32a8c2358ccfe4081f16ce68b488290a24742669460304cca013e5a10553 0x543f205969b5050f207171c1a1f1c03401864800e6d5f6028055f3a281e6828053b4042dac0a3cadfc27932e65481e2f74009ba3d1148933985c94ac73c10c42e65ba004f804de4cf80ee0be03c148262011e0ab641bf003268819c4d43446a8dd1cf2c985f052098804782ad8053b415a022136312a3d114b3f417252bc1046 0x80a7205c94ac4c4fca699480f414c0a04da9cb685c2b18acdde0d0951c2f9d7a26d0f09c8e9216f616ee16e6015613111497825a9e308029020f3151f5c3298e5ba057451f86c73543ec0b0b181c40cfc6ec378e20ba045f3437fd3b8801f27216021c34cc231082af0b6f02ab2d08175af2ed4b52fa17626d9e4002158dba16) (l 0x56f31682b595b73110089220a4b98f1804564a67d646a40ca605858c23d7a1491c218d3342897948d94742009cbe0301e18617d438142e03fa02e1cc5a0ace4a99da478d1631a48817a148cd0a24f1d5838b5a90f898636cc9062b8041e590afc80c6cc0c8206ad72002291903e2e0c3bedf949d2e790fcbf38e02dfce92d056 0x10230347bd6853b509161eee8146b29a54004b86f0fc0f4c0b7cf4e25895451e88a4a5773a608890224a424b3f1bb08c16843921ae100a624444121700062462adce4c034875518c03fa4c0a3ccb883561968181c2e80e2ee41216081700d33010e194462118b8b332aa81500136ab3e03b82480af595a3cfcf3b49502b399a0 0xa38582459d0d013538848c81f1d760ca0453ccf0d031abf8dce03ea422c3e8801f7103300e334ccba044926908c0599c2c5c9ae04b62300f5a00f6bc214ccf43ba91c398154cccaaf0ab1dc1005a1054f11831167a0cb59d526d62043cc071412cc3061c095adc42462e3d543546886a1a90a86c674200ba4558540624533763 0x6c51a3c207738d0bfa6e57c421d909e8c02e0729047b14e904c53a64658ec8d045405cf85cd85cbaa8009b771f016e09e8c049c5c08faf10d300c719bd1034c5c0892d8470a21b1b43e0124544fd9c4224d2903456ec92d2e4759f8dd83d302df31e5224b608805050a012342aa16870b36b04886b8f2a470e6428440716d62a 0x98753766507cd0dfd8b083739639de0d091c485c5a228350f04515700d182c19d35e9615fc7d6972905607d8751703e748a900b1a064221810e0660ba3057b33439d0577146a08520a048326c6ade2fe003c541553434156cb442844d766f175832652098a5200136729057364c7702e20783338228fc6ec437d1019eff19208 0x14c05888e04c6a01911cf1c088a64c680c0060641631eb33fd1348810d700f70421f502eb5e0ba88e1d4048d400a3b586436168897d58620848f03051c26685d2377615fcda11149823200905d402dc81a38e380180d058ec846c2a49764699b32900f0d1105833a689cda2814bf4257805d392c66c6d02ea40cfac0a032bc3c 0xa078356d31703e8c9867a33dcc3f4b175e300a60ea25c7d8216f282c6f9eec17560aee0af67e975c148161ccd0e7451a7d00906afe003c540216f434576c2ad8a0a14168d111b0a384cd0e75912fa0beac3177a56923cfce2c728d3e882123ca19860307660ad6091f42b4a8623c821796b5e2b7eda130402dc0f240cfa54704 0x2caa2e1fe86075a50bc345c0b1edf1ba042dea8dd886fe7e8bd4d31ca50e05dfbd3b0dae186d53c85b00cd2ace2ee2467f984000cdad3385811c700110f2bb1e7eba434c7d03928b82eeda2a6a0696c504f772917abb23680983927d10e0cff176e176630ff36a96c2386c602ed4924b07ea98f265e0c38fa3ae058b014399de) (l 0xe8c84f704d624b7b17583b317be17b6e710bd75e01311c40b9055f3a29b817a81e0d5b4ca40a20a635c0c3f74009b2997729074c6986f6d2ac19596e7e7f02734ce2c70450400657c6fb2e27871d67e37602bb7cdc421be88022018c66900869864622f4c2f3cfd749a909a1a198a802c99500bcb021b388d162f1dbe02c7b74 0xf0252a803dba62a34746d6183b858241ab0780917ee0ade31914499a0bf30bef0beb214e2f9c6feda2d2252895003c1ab04807b9f42d10a1dc5ca82cbaee74c1ab078b702bd95fb08379302d596e03c01860b900bf05a705a3057be98356adf809b0be3005855b0b3e0b36bb972a0b2e7711401e2f696e13c16d18056b00007b 0xb1c17f60f379220436698b682e400ba768c34c95ce82ad8dcb5d1144075732442dec2e42dafc164683368b011df609ee62add1aa04aca6520870f62b06ec3f0f983290358d62fca220f0c844330604258840e7c601824020c6012084695781d54a4d1ceb4ad9a05870052267c8a34d712200c74842136164ca802d7913488ab0 0xf612087356c9773465bb0fc21bf4aaf8c03de8ebb30c1dec238e0caf0c1e38be2900847030099ef711ce0060918d33001c92812e8a118846034c032c033d342181e1b96ba22880eae00d7041b4ed64682d9b260c0b00cf00d300cb4d086e5ae88a203ab8035cbda180e01a6019e1806069e17fe01969a10dcb5d11440757066d 0x431ce9d5430ec5bf8c373341866d2b10bfb1b0293521002f0e36166c70146993dd9b321c05b73ec489f7a6b830bd76a7e94843852540498606159fa49124202c3232e309c0912a6301fdeea488a479396c98c0321431634795d2ea5af12a74c0b900c300bf0c230c1f0c1b4864965b7d5c182e18260894faf187b59a68574101 0xa31004195413188e298b72d406fb2116e6572a00b0ab6310c16cd73a31504460929092cfc0c3f34cb888801a5e20120ebb1980ca40c6ac7e5df9e1a44f8c03810132ee63fadfe868630908470e14d4272d93d80162028190661cc40c2d582cfb464d72ee3ecdd8911ae6c0a18130321a67d04286badcced23c4a816ec7a01204 0x23881bac350cd2759055998b80351de4296cc37591643e133ca3e3ac460403831204715ef6e0a1a75964edc23e2759f086278e0d8c4b3e5180d5bacc814562d0b278c067c29b9724f408ac31d85bb21762a296260340e1800288318a2f440f2c2281363209780010bb04719d57829647100e4a65502df8232786f1a842c3d811 0x6b48549265900df4658a4620073ae50f1ae00db0665222554c655072d0422cb6049da697297410042a1084518dce02c4b12da01141436b07d05485217c09542803e85205482450a09bab80291e35e0fca3a5154d9088f9f5bd816b00920508100a3039050044018c532729a843223e133ca3e706dc00cf460042bb1062e08aba) (l 0xb600eb25c94b59c04c0680220d6e1a4c70e1d863b22b289100165e006b67121a4336cd454ba0c7729ae72da0115b0470170dff2d009de42ec000659666d7df5af03a50cfb2a81916b7b02924100a50851808a0a006028c8e28814aad06c62157fc87500bc540e7805d80201014211c0114145c119c99f50d35e2c01a8240e227 0xa5904821c340012380403255200015e9280449814279075905c70c5726c82ae886e0031000d8c87510bb4dc5f29508406d92e7fa8225a4a4d962611b617d74ba0809625b40224c0a10b375905c7055d10001b190ea31abee290045196112508983ea4f41aa0678ea6793fa82653683971e1bc024d360b1336716c52db704eb0a 0x2180ee99c2f078c5226eae0040efca3a55d8d90553c44a7add1f5a3683c20e04aae00e9e258b584010da6d509af3eb049200036a10a37b11c0045050033317006a3c62b21a0ee99c19ce46a0036480cb4ef26cca200e30ee99c2f000368e370270b4a568042c4ef12061bd03a53000714b58a8380980d038628bd100637b185e 0x9c14989944f492a4871062fb485a6a009e2069aa8e1c400e003894715d5490ce70b8619f602ab40277cc68b372430d3176402b32b0385509b57610439c255098fa97a5a98c07382253cb10be8c2e5893a491c0780a4a38bca74d8e44aa0cc18dc36b8035426be97500a0812da0112582cc13a20a136322946308e0a006316d49 0x7b2a230477fc60d800e685ab575c13100cef5c91159206ce5ade81c03409836e0c6630c85bb3a91e5944139cb3149cae0015e71cd68704c5451018c8e5d8ce319098e8e90c630e8a8c075a045bdac9d305c788cc541084f86918d047c89184b04610ba7c0af18f402ec037d63a2d54340f151998862435005d95e69aa1e00df3 0x868af2ec5088414808f83960821390ef218af196361b847a8583a62d78ea08969e8a033cb4e4fea0b54aacda04bb8f0396de02258ead3d33cb4e4fea0b54a01b41cb8f0de3c6033e411a82678c6765c04b78d6a4c3284198a1e1e41a93d699a4e986208b65c65818e240caddc4a1a669b2d3a4f5c658446a1e40676240cac07 0xb54a27fc8d10040c48206c4658d46cb4cd43c4e98622d500ef0edb75851164626062578cb201eed2100e30e838d1c00f3200b402778904f82679c04c0aeb8c6b7d48b314815f07460d06dc70e0a288e08a1164626062578038ccb201eed2100f35d84f88200c43604c71d0801e81c60574611c1a04c1b71c30cffcb411f01023 0xd9880f1065a0611b8ae726fc63fe8e3db66bdae1c51f010324aca0611e468e55a7a0846281ca1fe4de1e36181e22c8c01c5f6ab3a9704131c7c4b520b9e04b15bac8805100cd8d8c9940605edb34e554c96bd4098197591293381624116d42e324f8016610142258015e8289816652d6a518011c020316310402c2cacda0edb0) (l 0xb913d3341c0db8b9c0642023cc8590b33d5c91536bca209ce2a0730017984463df112c001601d6397603edc100d431cc2c0644081180e85f88ebf070f0a2fa8c6a1068f2040e31bcc725a403bc066d3e1c0db8b9f8c50c84406ea0a20c62418333505d31ca86a3458d1b78d9f4c31fe41e22c8c021c54c228072a040d1790086 0x62950bf4cb3288cd63a22620038e0c707a811c1a0a59910163744e001602aa6543c8939c109f4623057de25fe768138470238196800d831ba2b78c5f429226325b2ab514ca219531c00b6e8cd7010164e084d3c4752e8e562840818970ea8280735051c0861a001d618ee001625930138006a31d119a080e83601255afe500fb 0x7102f318cdb74603e6e22325a7a86a7044e151ea487433e960270831c11344a1944e617e308e760121fe2f189a2e089c2f3060615fe28883e6c07faf205d7465b70d40d02e081923cb4e189c4039944c28bdbc7e42cbcbd1e43ab131c6c468812c17518e84109c06c4c04f98d6aebda639ad58468ebdc8a58700767062a08802 0x2c3a9746016a10201a8ad3809053504c705a33590c340011d1130e3831c1a38341910163744e002a10f649f46118058458e68000c68021e568042c4ef26b099eb4b020610c9352ccdafd8c54024422c292c1031682ed863f8a069ebfd55c2d3933cb37435048099e3228f8120c31ed0628681d1280d801f7c10d82701691980 0x9a678969c2e0ede1981a9a9a238242b55a83a34f5704f585aa9ebfcee452c3803b17304d33c4bc311968e04708b3e630b7679649a94054ef3288273dbc4dd0d4d4d1d8b51432a0154c6dd39028e8802789a140b0933a97462beceb52b142625fe70ea8291c0935bcc63218680f5fa2019c4c17d3c629192d944caad450ca9ba 0x1328c2c267e52d308ca54802e851a067dbc629056445b6402aac6a88334181630c851ae6018880515ea700320c1835459c11c24c82ef89d437a7314d6d902cf26b1cd53492d48e33802802ba313008036470d38087b5cc22fa34cdc470cc42cda7e0c0038ae2a2f313bf9ac03b10e2fc813c85624c91c5a0009e2009c043dae6 0xdb8e189c0b3c523c709158db0a0076bf82ac0668230c04986404d5328d7300c6458964c04e021ec6c63c7a81810c40a11c6a89ea40c021652146026386e607340c00838295b803b5b4ff008c00c9a72ad066321cbf0741c68e21e6704f811e640013d1001642ccdaf01f6217b71b21c00b3d1c1c79c0744f4899b7138087b00c 0x8868c02ba300e03021890e6a0b9026394054c3304887f947a3324f42c859ff48964c04e1f6a1b366c0615300cc12cfe9070a178ce991002bd188728c052b821e4f7325e1ec86c63c7a81810c40a2a31a84c3d3b70440261288841e4846134e50153b906d3b8befea1476ea0435100a2250e0c540e603ec8318ef36c8610e052c) (l 0xc58eac21a8230c04986404ca30b36b98064409456e2de1981a8f1b0c201a92a29518d4261e9db82216f0cc0d4d4d0d6894488f80ff27ab825c85ab4e0b3fd3681427cfb50c2ba330d2c5b6685601133c6178d5a2110043dde00cf0217b5cbc1b36323c9a201f6e086c13857abbc3c6c30f54043da921118d67973020c2cee040 0x20030151ec2015620263aab652f4069c01740deb4c0407903167b01300c1610ccc910aafd422008b8ee411182468bf9053bd4d1d89ba6983f52f44dd1daade42a8165e8510bd0aa5e85e89ea058dd003195051e324da8a2405182745132f2b375c182256bcd4e007c0600a0011ed6045d09824684355d098246878c520ac88b6 0x5401aab0db2e2290fd47821c0a407c04c445e6330cda780be6b269c2dd9e59244cf080166c033089ce430d0165c571cc6318512c080380634f5030006a705561b66d41582189c3c13c6d123bd0606d8b902f4162b30a0480a322002ad462063c714abd00fa58bd282b1e335819af42c370dae002928e17c009206e81018e146f 0x766f0d6452a9c4742bd074a58b1581609030a9481e097a0c297803eb4a6359b5e98591cfd4f184bba3816ecf2c007023604aa22e19c878d7d1b0898e2870da36bc521e094827a88141623f50e03bd34480340c06836cf2848030012a141720c973c62fa1a9130ea5a62378c70162c4b4c231686f0ea40b0801cc1c8d420a7aa1 0x28b2397c0cc00730b025443d1b088936382186d5a739846100dac0e6a08daf00c42c4c730c52af41ac58b023607d0acd282978cd2120510bd0f2ca3791c0085504cee4111826aa808b8440c29760c47c62ea654160a158d1262040c9b05eb1dc9740ca92244d6caa07d4f2a025a58f858cfac5605802266d85320bce00d37405 0x9e50f858c563c61605236c2c7601a6e831a0c0a403342902f41952031a08070a185635c07a60c8f3a52f0015678c2b582f78d60c2b56422008f8523408607443e164329c328c74a5e0742a711acd59088023e14817a3219c2f284802c452af40c9f1aca711d08441205e874a3d5146f2110fda8bc01f4f18c1e451481e08e5fd 0x2ac0668520c6a154181fc70c0d12c9077a54db63061620a0b909af048647042c81819058d480f808d3d4190b10e08591de81819068936cf284802827a8935a9eec2c8e0978f6a6708c8102868794240141481e08e5f02561388c2201a22e49022e3b9044609aaa11030a5d8311f18ba080912654160a15dce344988100fa0b96 0x3d40a0b91e3158db0525580cd3d41c16930ff01641f01184c269e1388c22f18be85243cd312fc47166435101c2cc9b5cd6c70463c880b3d8b12b80bc04d11f24899e711eb2280190c340595e97a0aa2c5c0c158f18a420987a62433980b09b4481ba31c28c0547b1620bc04ee2290b1dbc62b1631f0118586d801a6e9716d829) (l 0x74cce70ce1a4121c22184432adc9b1c2bbca7d8b81e12e7250883c804ef3445dea375a5487001474e7044b1854a4002c719ac706d478cc83d46d9e51bac2f41612a418063419a14801638cd6643f005294804649bd658c5b40b54f9304f0619de4802c0f8437d1073b904420d52049122cc2c49881023a854a0078e0061e5090 0x9ee101e41ec04c03147c542d5f24895021457212cd2c3c82e541324e438c84aa252d3a833111750417dc01bc86450caf04cb37c0e540919b5417cc2ca5e90dae001018e08c3d8b12b83c8bc032a18532a82f582f392244b17a2f428c9548df812308898b28c59506b84bba38101ec54ea10940918444c58b297a12a82005a8a3 0xd9091f2f80925d2a60f063131f9ac02b115039ca442b566a2744cd24d9055a384eb0ab1336cd26b10d6a9e5518d404c481279c023f399d1fa40ae63439460d21a070cf30080b09c4a2142700c4b1966399c017a5b2a1ff1bd009f31aa921d8a63a791a4e8e8e17c149a11dc5283b55d0510bd14231c2a8b11881181a3f241459 0x40bd058385126098649c4a134b57800739a043c17944aa395c5f50d2096e0e0fbaa5d31c2bbf52e630f564384bd857fea378c5251cc4cbac2012611fad6e801366d07d44aa080a102fbb02c7841c1d316b339c205bde0fa821ba5342d72d2121986d1388162885e8a13800a4080c70f6145ac4447da8026480a3790887e48228 0x5c93e8fe22e28c1b4707b2ef0aa27588e02fd807396c0b8b51bc63078f008ee24032fc3c05c50bf64708167b2978b1a1ae24aea5cc61eaba78f06c040f4bc19763681c05ae3c092b21927a80e052ca6b31dca00660568727a5183409836e38601fa2aa01b4a90c33064bea1e181065b8c7f57151bc60bac18641736d9e409079 0x8677e9ab0e5b5c862fa038599b5ef18a480b231ff326d31ca014c70202c4ae07b3c3c4c902943d1df0a318ca2c5e114a09a23f9c06a238a8ce31d16d7871f04b060831b768502f2ec414440119a3bf9c11c1445e1b81b3978483380d4470f191a856102e0e24c0affe1c1602d66739d2b133406136e3860f0f4405d660a00324 0x2c0d06dc3d8d72f2e532782a00026480b3d0e6014147f7aa1849f46c97762f2040a4c8c330655215e2b8a8de30b1644701860ba1a00c3c8120f2902324050568d90aa2846214b47e511a8523c62625e0550035092d0524680560c3f29a968a115d58705acce77b02ba039a625092d15d529ac382d697a2a9b90514bc25a3d815 0x28a270b794ca020efe8176c330cb9a04f61d2439104ca9088c23366d7b5f8c360562ead0214a85a1b5e6633743b2c4026442dc25012172007d8281ccd018438000003245d934c8047c2202dd8e15bd1ba02db57121360038008669f624408b26d913206018d0669ae005480f80c1433c213c6b87b3b3ed0d729d5fd1da200cd1))
(n (l 0x8729818c55f7078c991ca31b42e800141467b2f4c72511003159c5c05b43f7034a4513621c5c058e77016457fc95d8cc7205f9042b6cb3212f13e4483ca103e9908201ab8be2a2e317b8e60031840ca88422202264b1805ff08416d81276877812e175867f1ba056831a83e2d2908096e95411ecfdac32092b15ae04000f86d9 0xf2198af2dda04fb1cbca87019b5fd2201440408011df2cf70398b81a5210bfe8660b274eaf14affc88601620487072d69f0d0260db9df0f635c27809d66d53fa085ee0b10e60d077c3d8d709e1e8accb2100e15212ff4baa6b8fb3180fee296c93960a360058b0314149af2c810a489213181c285219ce5b6490d5a6c00b102 0xa24235c08009c60290ce439cb568e53600280b1160ac9e060126bd321a698472a9090e221b61e266d44028852aa2d1875316244728e466048760340982960bc3d8d71321049e126a192b601040ccc4790cac0799607fc0c060ba63351e4469078aa61ca9604841a36cda07511ca003dfd220144139e5846eb9350d1fe4332daf 0x37405b7e607ff58b024e6e8016ce80960347098aee3a0258dd0303816d8ffe2d2450096e4357dc66797043890031568d5093f0fca0a432018c000831a6400d144e0c9604ad0f2fe8003d6971a2b4d38589709c3c992e8a2700256fe831911992f318dc5fbc55869f36e2c012172007d9a04c070076084132cc2300d660c02148 0x66f83827e8ea4840c1e0850a4866db4b5781ee070979034b0cd77e0bdaf186309e10ae9754182d818a4aaff95ead7020786fb2ee0fee399018a360175f9418806818c0009811980918c02993daf181a6afae885ab044746992f6b845274802d82ff86698093a664bb1ba3a02290b4b72d7308b709f1415ca5d7770203ece8dd0 0x809c4f1402c34dee2c8e713526a286943298e2c404c0e258269d5ac42dbec17d6f87815d0c4dee02ca4b4693b4713526a286531c3d8b100e0448de4c29ee0704fd060f04fb1798a27326bc16df9434c80d8fffd607318e53149c22afb924be1a06018cc18001043998bde9c46b3564713ba422262d7a0beb7c5d07810ce37768 0x56ba14c279482b00a4857411d4e0824c844e721c525b6003969bd808c2246f1244bd228d514486184dda0a6120c515d2861759264f38476730a08904fb378f70380f097954831429817939b9cd5d20881d31e80a5d72ec5430675764c510194891bf19b6dc0055780de014a1840ebb2370d5d33a8054336e93abaec9490e3f50 0x9de1117ea0c3e9955fca343c5818e0d5d92219d65ed264816f0b94ac5d80aedba2f488c42d204b6617e193c12b40ca6180240297a558407d89d27a1061b5388d60ce7422ba3d280b1ee37430bf300b6d0358b1ffc7c525fe09003315ff86531c0cd63038018c01cc0208463bcd1df0c946a8a08c4185c182c035d3c2c60baa15) (l 0x21851aec378b27d60070492bd45c82f14c0462eed5ac7f7bf55fcad44cc9763d0b1ac11fa6541bee1c2448ee44b28f3b08f64c2c6841149819e61951dc835df4604bd0fa48952ca56062310cac02da5d06f015db744486165190889af4a2409038714800cfeb129861f088f1d49ab0351a1444980895f5cf087bdad58cbff8a1 0x186c6b3564e56e985a9482748e2774822c44dc04507cee433fc7129d46cf86bb008cfb021b5e93dc6e8181c0b6c80dbd40e0d16b905e27e8214220313a62c594bd007d8961488e577b152094ca62f48224184c922ed0533b319ee01b6772489684835dc3e8311af01f59209a2d1d4f209627c6a82da7b1148a903c58cc94c527 0x889b2021e2a13c00711374f1dd84ccaa42c265426134e2902642c0a09ba081cc35d11192abdac0a0581776ad67521cc200c6fb07f75751cae19ae6070320cc10c0201f6483159b80fbb0150ca802dba4040581d213d5d0d032388b35f8a9b9c4351434b530ca218c72535cd621ec27809ab4c50398040f5423109c49c816a258 0x103801ecbb017a029d10a34f91201494fa0281402c102f4729f405028058e804838649a0bc7441c0db13e4aa10d73a960078d3ac0c7fb1740dccb5518e04001e39ad5e4d7825f26806804bd6823cd0d0b450f892b127fc0018bcf1a648cf5415013701334d283fd96aa5323ad7c41237470a3265d024a63800d0714ca1d54da9 0x5631818e343c9a1c654083c62c8e30688e07351420e544729679d4800031cbc24040f92cb2403854f500d84380a0095a6b4311a06c87029606476b1502182423bfa4d0e321a6a60d0c34f982370ac78d92290281ec0b0999207cf065d5c98d280b14426e8523c78029b50ea2991cdb4d878a388101f3bb0550f642c2654c3098 0x3d638c10d1448907ca400016781e133a8d3ad6ac63c0c0c70402c0f20d8e0ccc1843814b0d00a810c0008412190c064d93121e531136444881013b438a20144139c100a884c58064c8f130cf60121142ef08e22a60000a887cdb330d034cad370880c92a14e33ec48e0735500110d7550010e54461e0c44a5d469d62c0c21e6b 0x48ab2c964cda1a9d822a3240f161c88b971f04300db8019e346ce31d2c4342003a4405ab29d7e824c10315ba8289512161c1c428c21c0a586802604442331dac540462918c02fea6912c0b53d614448810a5f601203519e5c026b12683e538c6482638d174388a2670470f19c61e002801b833c4ccce70c661a26888296e9662 0x9d9b5c080753280d0908910c24051b253e82af9cb0b1178bb002601ca04ed4c22804ca88850a988436f93472a66d1e8bb00780407029615083a440289fd32014e8938856b2a1613ea88fb2781a640099de190540c611ad5e398cc10c620003178319a627ace18a021914440c6e14b0f0622a34ebd614c488804ed4c21a3e3953) (l 0x1588707a8596d5172626040934cf86018042cc22094c802bc6d13f4fb11435c0b53a601002993585a9c448682970e2fe87a288051100186083b0198121c19c0a586805e2053202698472a908348c41eca01328a141d22037029d12710a03979c1846c94b0a846126b808323c2171cf02f1dd6c9e06990038c00a5a2ba0484a1 0x9143138440b2a62d7a148ab00b28c2bd2721c40854d58ffef506150e00100570431c2404f2b35ae42cb021096b9ce688be4818c2a774d6876ccfa02287334fe344c42019b58241b58da4e40436711a2eff49fadd0349c026cda0f087d4d52b05201fdca614896e022be374c28010508480021918c52605ddc97927e8da5746b8 0x2781165fc7641b4e34bc522389802964550e57ab933ab001489ba288059356bf12c01c2cc460fbb1950c08aa1b80a76dd1761bcbcea3483216b57bc6958864a717f8bc240c72b82c45cc3f74ed33a8e252c8aa2880589b2732f0af203899b8ce00a81cfc0bf1064f70160c3bba02b1442f4508480aa2c4178c991862010f93c2 0x41a2941a1c9014584028d73c900b0ed430ee0a5705887b01300d440c57a2841a6e6205506998a64d7a0c7e4d87100150390118852c8aa1e29a828884c5e148a7b01314b24c383d4089658100b50668f6063b021b388d16d1a1592d1e04070d389d189ee02c510a119d4052a48f022cb52896218046070b3675014a92430671d6 0x51c18b62055022032952a101a86c8c0c0c7141034a500b14406406550926c299276809f8055be1b83468e231081d1545100b05e0a4033c3350504003854a8c699886e33ae621ae07b013447c114e9fc7097920624900cdac3159b80ca80549dadf14a1a04b2395408d2c004a070b30382317e5d0a502f1ee1181cc7a40e2f438 0x1cbe432f3043618ecd16711a35be14a145dd0828a128c4f7022a22925d00156f86e0596317d9012070b3a49740055be1b8338df0b8a81d62457bcb2c0350ccda768d1c4621b20aa1caec7063278b56b122f71782929e4762a49051f389032e71605d80cc1321867098660246000b6510ca93b49a2523c8645ffc03444c6690be 0xd4f50380e42d4296e3c25d881558362d9ac06509508c0e06fa0ad1683214801389f248c63c1046021f16b5c8b9946a39cd5ce64981010805b8013f14c802c15dc0405909afc47101c2ce075be027bb1384e0246000b0088c369da34711881541a7e1a76388d1aa516f8cad120a502300e2fc187611bd00e0a33b502c588bd144 0xcb58461ff864333482ac0010631865a75963ef4139405731bb8a30690542274b1301a070cf304c07507146ae2261002186302c82512041697935251963532f4513f2670eab830013087002942a1320c5dc609a267b0b29c31359109c6087901070d43005c1827922421412a1182ca98b5e82302550320851c49c85d672bd2882) (l 0x438884b219966b23fe62418bd290189364b03494240334719322955a01aa6a9881017dc7c4602d00a18236e0350a209cf08285d1cca9e435a408eb2a6755dd686a786a58aedd3ca1048c2174732409530c40d6bc61447599c11c1cc83303114abc61882895332651f0a242080c4b20e6405ee8ad022d0e0cb8d4726cb494013 0x20e62ff1508988821224972805f6e319e2c82f0011086470a5ac82f0e3390fb4c073ec401a4308798c6195dc117a288397c3a0268706a01044e961c03402a002000189a50251012dc3f265e9a05720761880ca60c9e0c960c8e9dd107b7f90d1b67d1e496447c6cea60d46e1100a2478a10015280918b020980d01c0150898 0x7d3bca1a3671f072c3c2c804cd336def246594488019a109814a084080c59a0308700020e4227118a70eaba656704d178c8c08c09451f1642040bae0080ff0ec04d0e5c8308700e3100a209ce898a432bb822f4397c45da86a1a478b5310944414b8813b4310d969d719651002800335905e296184380000e221b8ce14a02068 0xcaa403e8c688108224f1304d6d656a5e0e69ce40e10c4dc0c340d3501c0a58d902cdc662a1320d414807284689804129924944410902fb6e0356d1121a0a59884eb05f6056c6ab845d963fad208a650d7c59cca3e440a891c0a586104345103a0ec4c82a21644289303542344c000052231826d326051a5c34a98ff21a367926 0x66e235d0019a0c0dc4f28811e590449484970907a4e7a0680e013d98d102020275859b00ecf55aa069eb0c34196c3d25512f1bb5e335c443ec52caa462040648a916d8a09502d481569d604cce30e052c309460541e6001b23862702cf147787210d60631844f578cd3245004542310ac433cb208929092e120f481c39e81050 0x86714448324a9f8a59884eb2f806382420244dcc1a04400f10b00c5001089914c902118c4e00628f978150e33824a295ca7893a4d2a31d39692c5a13e22c28a6404dc04cd4d2551a719c531a75864a8e17c889024030f911c00510161f34f95858344e917888a52b3cc4248ebe88ce20b77001440a5a588c469c4eb2f8010801 0x435bc35aca63c8a81c79a2c185a928c0d6749c86b181045123a136c1e92359e61438e6bcc0380686120cd2448893ec0bd0a41abe6710208a247429395186d9a91547447cd3a4452d38fb122cbc58419c500326288959e62121c0a3ad4ff4b1446ba01a18e93a49e269539692c5a13e22c28a6547009f95427ca9a5002c2f4e28 0x1cead311f511c245d1e23283e7d0003051412084d552cd773c0c0c74ab04531002b1af6a31f1840858091cb246310b635dde60a945a15000c726881c006aac36c4390400c031a0cd055ed92800a83c12902212507c69ca692381ae606839ad510387392380aba0800223549c42d3200442057461b2386028c3d228969582098b) (l 0x14ba075c939943c4024c20e160c2bb9e635d5d400202fc030c168da32d755dc16d2f6847dc24e80f9b88ecd0df5d1ab01a3f5857b061038c21a3af09c21ae1a6a072ba5065f34a888d8ea81a012f4acf88e5153f4485daa850cfb5d111b4ca402722982562da291560511d01f3711e20123a607bf860a280671002f300272341 0xa07b41824a0f8b8b8df91cf074d68f34e16102f920730694030a9c72697cf98069a9a7e81957cc2d7a4268ea95471272740ac09a29005b7522902510f9488a60d02236d2a2f109c8a60ea96e60806939865b25e24d0d2a28ba45111b4fd0241d56a6e161404306899f98229534a7240074d1ac7305554ad3e45502241688d7f1 0x41c14cf095805b4272f1007be82b404029c426d1214c24b90b189608087cbc4172a3d1aca567f5c24f311d7ab06c39a61185096a6e5af88d2a95959a789ca7080cf4c9796a7770a2dfafa00349098438452a84ac0ff1d37391c4752b10efc801f1a882eb7cd0df14f8610043033c6c18e22a0df14a200765a5038a4600453e85 0xc8c0c481c528cac4f13940cce4510f9d1e8d642152b189400848a23282cea94168231c9273d2dc2996a04e41beced5070022ca48d0d32fae12447ab3283e6ba3c304811838a10b8c699b89f818a443d755dcf31d4063ab01c034f09c21fac2bd8959b2ae16460121680b4e028e07015efc26baba65dc12b36557b574a0cbe38d 0x42e6460f05710c05a1c00c6918c1e0e00347d2ac1a6a41c436c71bc1c50a07728358458f808ddc0b36f31fd7ab3c334b03fc21dcac8eb043ee997729149a1e211510772f861166961009308dc47f10b70286fc7eb06bf8cbc0863e1f3033c331b7c038ac10e279a92b4b9ad29c05c48c1f42d10a0d2d0d7695396b5350916844 0x8104199c0f2e7c8a3409ea054af300d1fac1c385d54a4d1ceb4ac104199c51a079413d40a95e601a3f5b85838cf924640f838a4601216800945886183730cd244c90450637d91123091ec00c02034ab4780c72a012b14857b2a5038ab1d41b627c8d9570b2305a068024c1821b88080d023c15c46c58e206632a0df14a207160 0x2aa2d042cf01007cc80cc23e50b441d3f8bf8004b26ab8c0d8f6dcb3c59b26a7ec009290958f27f10b44d910bc05822f40c8b5d8c50ab194cc21405e03e1d826911c93e5d81782418370ed4421e3c9fc44d2168c1c05e4683a6611d80f8790437300d677a8458f824e9149a06817852031a0b53ec1cc1a574c02526b4aeaa1ce 0x6c2d2d46d3b4086cba935eb2080b29d10ac80ed958360013c2b08e418d71113b5802408750cc02a1acee7b2c67818159608930182000c2a7e364c3919aee43b483d4e83a076188006543cac33582e0f4c5879ee622abf885a20ebf80443e13484830619048c81407a280420cbc1ecb51045886e33b88e2138c002c6352858149) (l 0xb208e08c4b512891848c9d1077b0a378190420c4006c120076c0c2702b06c167f8cc562c5da6322b358102808715326bdda70661a3b0740030cd61c907a620a1950251e561707a62c3cf731157134cc3a7d0823f808995219bcbd62b23602b260010280140645438a9f46366c3224084b2a30cc148cd71113b238b004820421d 0x339bb0002a624468e345c0de5d8032457af41312f61c68422860ef8b00f809211d42e0f58ee9acfc8c3a42609cf024cc33b8250a04060422c8011660c33e3025eea556628f10848484d72e28d5761034d8c410813a2a917084cfe0800ab0b87c20336bc294002e31d989826a1904609128a30418590400562c590ea018c0052c 0x11f00f06619e1700f97187404c0009aa119263320693f1ca0280cfe3e54fb58910028b2d8780f97186ea4b5f308324826a8f68e855190181a55ec4381f35950b3665c6033d833b96046f209d006aa4902806f564823162c207db47d41072c55d07cfb919e06b56552e19a980010d8a00c100a1892a414d5718108368c367c9b0 0xf5e4410e84e801bf962c80d0e988ca222448e18297502d7938c040410e84e894b16067f949b2a91701014e0f84c44d91122041a0daf22080b29889b3aa40e1c26ff603a13a252d64066619b4e21b86a1838e661da0786781f3205c63b02ac021061d0133d849ad4e71269c8240b9c6000735128770520d6022ca19faab203328 0x8c406ea134490af4ca2c27a01cddac620dcbd8010aa4218801080ef94283a10649b59e32abb40f05c03e6404a17e83095c61303205585c33fc7ad1ac7c3e6a1839e084d23ae0d084b8a35584e32988c456c8374ca3d0584aad0c4bd821052213791701007c0623919542e54a994068b44828022ed4350d23c5a9884a22440852 0x9c06b6cc0c7e814c4ff2415f308ccf750c7c002a2441a3da111a01580428111cb5a026946425a789a193eb4e36741b47fa0533f94c2a54d5202b6392994aa421040074fd1617b61530d3605a42b0e13b40f971fcc0082702aef605ce4c1df1499829940b42110ac32a026515324d51bc843b7ae28a6203e6e5952a02b6532eb4 0x9019c48b31097be318e2d7d426935750172ca951cc80adf14803b86d5b1b4109c6231c41ba84d328d6912c8af4e0f8741b4e24ca74a7248451c488014596f8c06e9b3c8cca035a22e5005ed9065c00677681f0c2571a27a918801580bb21f6552f2b1001a3c00a89123402b0085022396b404d0969e26864faa0da370cf35196 0x13e9a388de250629825b30b01218ac2af4e045f35abc431397040503a96730d0e9894c386448a8144414b310322a4ea24e30821d09d008252c580780f9903f414e8c257184c0c814cd4c032db4e6a70d0c44e284251106db86d9845da8680add26218c8a46104a8914e911f3a37ae230d6b4aa04e30e84e81b5e04a6519003b5) (l 0x38019daa3b2cec448ac58b24942f99b5436ec37a48ef42e841913438d7ac00600fe05926920e85a07c120c1984a27eaa042f0116011906422c360140010833d809a662189ca3d1c42465023f946754381f3eac83b8c1acf6026498673002a235a135009681a450160050b95a99458345150693039e1e03e7ccd6809ad0c4a 0x3034f86626c4254ac0d360877760163080904f0dc2665e054514d40670893b095528c0e0063c2d664d3a44e3001d1fba8122ca9f0390c155d24751261112c28580520459c1e80e2e63d00404654a998a4a2ba6780ee51dd5236ca1d569818b5e1a5059411ec1a5dbc100528be8c1a4140082c2cf71b27c134e78ab0e30cc220 0x3806876a0593e09a73c0893b00819ee160a82acc58143043665181c58d2300c7859cc7a26406f0296bd00e08c1daa9402c9f04d116049b10a97602c5d01a9c76a9f00e3e95181c3f2185e1881500ceb8128f2b4c84be96a0d4602b238550744bd62b162ef41cc0593e09a1c9f0ca05378b0dd558d3267fd2691bcc1e8472749 0x58a6d98aaa01ce62ea8a6b3173e0c1411355422002960b32555d348104408ac5de89f0099c4b0c14960224ce9ec44d69022cd7825e8501c8e2b17419dfa517610a91d5992ae90444812f048b1c85825e133a4bd06972f0d282cade059ef4c2673e12e1c9feea741011b14c4ff819b50021989ce8dc4724c8601004c1e80a5af4 0x65800aa348087712a9590eaa6d6d5a6c3c542c0c833026138090016857802a0e9188048359506298c4a00043b2992b092d23d391d7091e21cc24d62a9ba8c8575339df310c52eb31ed3660182702e1626c3c509c8514312d4dfad4252b13c409620463840aaa020241b5f8054834788193c0506092090143043881795f31ed0a 0xab0504a12d4dcb51d674ee46481a3c0937e9cfa519e82222c9d90b111f57506ab44a96153107749b2021e2ae34586e21606409867fe0018914c7cc3ddd02a000863da9e0bd661d26919343cd5e60f4dcc52c02190cdb30380190485d8d3b6cb0003e2e06b96212f02393a4dab02833002370c123c07088eb95810ec34d86df94 0x52f0f14d048fa301d9ad8978402cd48219bdeb40c292901814c4ff08856ed6c4e17e23b393838ec0599eb4bc214d9374100c187c92ca8004eb51d6286ffaefaf566fc0ce23f0fe32eb90c042e810c2380dce11400cdae12324765c6a8cbe5174c46b939d9895b05d22ac2a1a924a56a122d2c46b288d7442404b6d48b0a2a0 0xcb73f1022787bb16b7cc6e5a254d7a0c7e5d14044d849dc678a859b99cca09a23f40a800bd64d37e20c833f8ca801c3594d3048e9f95dc6881544c0398dc27f2d208185843faf562e0f0da644689c245d0d91b8e3ad7c40f15ca0337134058781a678868b4c5c0893c20386296f20d4e48bb5067a698b81e2c1c7843f144f46) (l 0xc01906115018c4aa3ac60d8a60e308784300b81a6447fd7091746acf88d30eb4b8384342953fc05605f40800bd611269bf1f31f1f19f484bf0cd9534fd40068999ee0208a0a3e093ed568f0ce3348c8070b8422ee6f91b9e08814ef034bb1d0088a210b4b72cea278158b18a5d2893846b680211ac095d111b4c5c0601e2eb04 0xb16330b5302d2369618010dcbbce4e4e6b53ba080402408df26b9fc64504e007e1a1591b09802200878ae1c854c145c86411508815cd184b254c14355db82201b01ac9a75abd930180601239d06742741d83c079804145c07da50b704403604c030899d03c079804fb1d224491c06021ab12d630c007aa663e0261a084f48faa 0xf6a4f0bb09a2f488c427aed1e19806a50a5f8d71a2740bb030b9ed469abebd59d1e35f8eb034756f841e7819c4f28200f661abc421e2c0cf14e664bb1d0747092d42c5a458c0845327da003d9eaa8441d44f0c9c38d29bd176053b5c18198044817f833b74642a5d0bb09a135e94870b8253300f163000c7f2b218e500c04bf8 0x40b54cfb5098719a67d00038ce64024d9a2b480f42854235abd145529105a24b0017ac9a6f40289e0ea0e729669a1ca0d634022d1225680f57003e1c6fe910dd70c0a8d10cb604b1c3021807ab801f1798358c0405563789a6696a627326bcda5031c9a4ceb4a4385c0008d2ea09ae4bd0027784b560dd35f59a6a11512a0576 0xc250c15636a386780981c60000f78592f5830acc337a025a587681810c088b9a568c253c04c0e3180eeaa8d1de8863449733c00a23a0d0d1878004098e43203febc42c97ac0060c3ed49af4a01acd19ec0bd300d01eae00880604ad5583c16e036018448f16943030d6603d5c01101a07200cf5601ca0287998c0105722a0d0 0x3ad40e42c04c865049e0b78eeabd10ddb1de8f00d00508912ada2477a1a0020f01282b87982800c917083c1e789630a8eac143983c0e1ed4049511f4419a4c9039e87d0e300030fa05e70a52fba526301e64a054cc2cc81028b6503d49302068ad203d2dc06c0307980677a1d13ba8605468863449730c1560041e0247c8655e 0x87d80481983c8b5382610bca582038cb80841601e3830303611344d4e84e83b0798040b8018440221b8ce00087588884665e8a5c4ba24584d01626751a2192e889a20c8844ba2269a60b38701fa40c0319867f9a6377d0aa3b55e89f00b00242abd52ecb797a24584d164fae01078ec37148638de618bc011298f42493c28d73 0x65008e471b94e28b2f72cb351b1199c80196412af3000db288e446d366b920e938118115dc825089a26aa90e81d85583b00205c04c4c70307980610f8042379f009344e28f948da460e308ad920748360683444989c302841adcd22acb2804ca05d6a897602080b20e853a24c35b9a44d3a5816b0a20511052c0a788202ca9c1))
(n (l 0x1238240ec004360076e8a5bc6094b086f5894521a7cc881d082027b609025dd47d6f22864107dc8208c122515bca282d0d80ac8e4fb1066337408048706c99d03b0012531d86ea80694227809ec47d124ca9c104a4c42315967f701813060c880265caac6d99c6510d845aad81686c05655c21bce1bc6040097b1729b52a42d0 0x460d6802ad1e4211170c086a4ad224a0103800d558d208329e02216ea9284200c7e90f30030082428744cc1451a05a36043e1c00101d125c0583ba19873024f8854bb280518116756b9157a01c1da8164f826872790c0cc0e5708584507a19ee971160f8a51d20060c3ef30a38607728062f0023b2f304d11f37d5c6f2254132 0x4d052d1600c2680b0bc266b43866b981c3b96160bc04ca00508995ce0a141d0107759cce0c2e3268aace83b06fa90800828ba26a0d61168935b5c20a226aea00e3c22244353f9f553bafa40a3b70b1410242d075a5093429fac50467a24ae0449c235b4519a5602b7e134f8c52ca6584b6cdf308c8a0f4437de600601172c266 0x27443c141223e4149c95675409829681a988141526f3116506b08b5a1ec2ea209ab6c049b00ee7a4123048aa0b4055e067940d4bc06c018060f3010110081fe00084086731106f78425417ca0644411c60744614e0bc1c80d80312ae93208620a74d99c66207b81845d4e84e83b07985c0082432690105182645003019d5a458 0xd264704208022b349f70f31d84424a5e6010c056cc13048650d72394035a43304afa089b024ad03800b802018308c5268da0205a0c054490c010b99144480c30140811015d69acf008403079804145c420aea060f01e60112a4016eb0c85a0300ec1f0440935a3e4a0248e5445c42310b94957d6900895610d44610f401dc4b5 0x41e32241b0061c84abbc849ab3e82e78bb503361c2e4420c032b940038bed98df31d04e510ea4a1155a985c0d2526a91c33cc8202c972c21f5890458629974011a84f5dc609ad1e4f111f0b8262806a248a8a1beeb4083b012080644411185380a51c80d80306c0a67411a53b09568328374c022247a02619609460ee84103ed 0x40fef62b0ab48c7a0064c3e06322460810235288da22b8f07203600c03fc42128210673a1be75ee9800db46d6741d834b1c991028d880b0cd21d0548e19e60000210628b90ea09843e1e20a1014f526410165531525168cc51c903ad946a39575e47200a1a82c3600c310196097472029e82d0789030ca60c9ebad064b5ba9d4 0x3b88745e4460562ce89365082350cd258024118055a0408dc575a8d9c2e881dc16a935908da001204a4ef21040755082ed4b318b2b15c5f208066e4c50d23d4af2dac74176ab00ac560c5811c33fe5aef25082ed5a849ca0c86b252046006a25ac802bdf0ba161790bb50755082cd022c8d08ee11333dc6451e29346d115f062) (l 0x10110a3a2b00cdc1e8b3b1c5724d4c1500105586c22b0fb6d9915ae48f841d2350d12384010367d644a845268da22b1210d1dc4066ef25264124c437ec26fabc5916d649a55903a8825277906fb8d42669964c7aa10ee2317db2f13553f031081b1832107f387824d4bb52cc94566562b8bfc1a276d6b015e0b01210d062e84 0x20041c8ab10dc1e8bcf07451b09c40b12e1c9e1aec91602ecde528800146c73f2511d6282807b169b1bd2479e200ce27102c4b9051e446c1388b04fff191bca5100028d92848b0d7614149c50523606a326c956475807b169b48dce017b58146a00ce1381efbb8f1911c3f9da206ecaa3103794a08c0d1e012d263d102206a0a 0x9e7903e5c79188635a8b6a010833c9402e189c9e159c0d4c0f48e860a9c8a72a866ad021502016fcba29711fbe67a458970505462a50b23a5c0583a23984706873d154140700318ca6118bc39577e589b9c578cb201ee1d150286ffb0e6fca0a6e4c4c1625c393c2598723be806da1801c1780a6fb22582cc2262c2b1676586f 0x98cc901dd824bc2a5b941b541a0e62ea8040007a28444e2a76112651b145c504a4ab6140d035f85fdaa82e1267537204c24a50ffb2b50028af4f18914969c6115aa68d28b034dc234edb2d54234d85585a4ab6c3e5940340053a6aae32446882c532d8422ea6fc0ad492a87846952b52e10c41b8933eac10640bd80027351503 0x4ea68ba391214a09516152db0b50c42e40628042047bc44a2e5021c248116481910c6f51cc3e0bea002e30307967b2886f3b121fb6620e440310a13a9407543f9516060f2e13b427e07585df1c68665d51cd412bc64008243c1e4088863728e61f05e5001719eaa1934ee2aa1e3b0a00523488d1408b04a007018349af2d2540 0x81db1231125a735216802f1033f91e545d6a60d1c479407223e81d6562428c95300a1ca474820c181488e3204432e407fdca010ea694a00544699202020b7350a79027304898e293c81f0733e178b5719ffea2a64898ac102c50781601f2e30c8af3fc621b8638a80020c6229ae27684fc001d506643f6f624620c6014ea8010 0x61f1c3139a90b3e42f230993c18390c4380c755269c930e8bf2c7135a5fd007d50665d51cc5516c323b83faea8383c3d219bd2ad804f821fd7541990e0b59e9546a42cbf937cde25060e0530097d41d171c048ccb44043c4049744ea80d1cc55165024680e28745b00c0a695a9240abe5504cbe60643f8011d3135345d23ca3 0x3843d06c301573de88c3c45410a0b402478afcb1c4d697f4461674f1283ea83326a50e130a6054d71a011a92c9d93321024b6018088eca0186e8c42d46502fec360a719223a08011db123f86204206c92d39a842092c1d67226ebb8d0a123fc5af99b61f240e1cc497a84c9cd5d52a2d1a16c030299240ab00089966e790021) (l 0x702da846718bd155f25fc0b03415922265c03e104831d88306850181b07952718401241926207842d07c788722820a60765c791a14098192780caac980413819008271d206c704802b60086c33de8a94055c0e1502e48e86422310a07304bc4c8cb402480efc0c8112d9f18184cc431d94031d5752163ba40901b1c056c012a5 0x9bf05444e3fae83d5829f87f180636a788a7f81530cc03041205492a6ba0ea5103bc934cc3a389e21900a002ad1e0078728d20a6a40304690ca11285013088d0741f14549e2b2400051625a4a14113822dc258bc049a9ce65b1fac0c034198011f144300869f08271e000b40eef5f4057cca2240d8a3245c0920f2b230f80b4a 0xcc009e20a26825b9d300a3854436afeb070603c2138a0de26ace8975c2f90097054715281c0048544b625ad3fc007dc2c24dd458247cd6746d7d414f73b7611efc3d69d50ecdefc1984114fe3205403248cc870d80499fe015b7d407001254054a071e109c056e385c01edc2e14024ea0f9a3e8d04b72120147038301e13b3e9 0x341069dea40ab6cb0f071ed58e6001075005cac47903e446472acce2e1e2469db65e44333e08d082ca0400f8e48e439b874104c0020ea49ad4e418a2e343a84831ba254d208e42569b0f14d0a2782f0dc0264994589692d5d4c22dbf5834938387dbf212fc4770a162d5ed982403840a80633002042e073bc47ce4e024df9f18 0x61692a263e2f4aa03c2d5e2aa82392e0200fffdb092a468502001fa04ff2e5446bf40a662224492adb1242501043b5988fe6a6a655214041300619fe81625eeaa5c60b8328b8f2310827b802857dec2b854057da92850b08f106bf2868a8dc267f0cf71c462a903bb40baa917001821040250bf46d8c81616a7bcf060c62aa31 0x48c29d142bbac3c33c32861998fd07c04ff098e503c034820a9b8b00f80922701ded075041843230c93c184306c98842174951182d141011e01505041a4747284d799084e0e7bf3e300c66004a91410103d60920c8123c003433dcca7cc04ea40e2b084b095b202bea900e0c212241ddb58d40409b284d7f18453a62bdb0389d 0x8ce703b286cb083b5156bea9c26a8aaeb31f8ca2c60c56300038edce0af509a65086fb3c041e80425844fd4d8512dc50d83db2cd02ed3bafe60e370782481f032419fc0d80308153cb0305c0b620c2612480119804238cca0275581c5cb9c6be876502d4c44d506cb32830e2416bb3317b062d8e2f54cbd02809c177f8f121dd 0x698c4f59800ab4396289a7dccf81706613f82251b0a69b2611009c126909b0660a416780147c8e438fc256241161f016848243d50748309833085007c20543c0860304f7e10317d06d445e2b34cc9306b4cd478d946b98068d0b62948b04fe1084460516aeb21c65e0bac7300083afc8509489458a34d2f508b26bc8058b94) (l 0x20e84d711846560be392813b48dd63b03038deb5a14cca0e43000ac8002899e4d719243b004c05011cde0592804fcd1b8518b6a2f8796092252dc92817c0c9098e5f0d211281adc670a0614c92172a9a03e3588102003e51ac8994faace4c820b201698848982d0ac38dfa727f00961b3c592a9ea20263419e003a064812e4a0 0x12731115b199034070190d24f4ad2064aa44491060640049e9cac0055a3cbe4e6e33c102c556404c76064920648be71cb3901ea45414fc0822e97107315c680a98723b9550aab09115b1994640980e2a446927a5690324bfa1997802300180422b7612099fa2895dc230d001e5b929f439597c095c9f421a14260730b2500801 0x3d44c503008547402019a90d80c104aa2b265a4009498168b256046c6b2274223be1ea8b3522863004010210b9008a600a85ef1305096be1a4b780e571ac89d08c1107aa020a40304180d2166b690531107aaaf8a43780e5306cf060f9143a420a129fc24827b97c5297c8420a129240081493d178e205d20410e4f276a392d6 0x7d2b864c603d44c50309000908ef40cc7405021020dd1480660e036b83698304a8ab4812fc941d887395820b0d5e21029de67ff805c2290194423aa9e60205e1a40154f542213c1d46886404589d0883586fa1792b85b1d16da1937e90923186160c0132d5402480001df0534452833cc0353bd1028681be84444e8d6161b4c1 0x5a40c051aa9d1ac74113a1106fa18060a8309000908ef46e8198e80a0331086d706d32a28304301f408c0953a090097044067a19be95a2780bb60205c47984ae1c008025b979032aaa1680db65cd0c0850fa03651f0a41f40c074097046088d0cdf412ace505db020b53c8007019ae45689e0040b88f3a9d1468d644e9d00883 0x2381801c0301a00a1720a69fa13a89e51901e59b00a12e91352d5bac1c2d87e829ae68317a665dafa70c268d2418c01164021f8e119058c238512518a00c21011bcdf2412203e148012af51b43c4720428600c15a46d169672264bbb119090141e6c26bb4c13d932872da8a5d5bf42e56184798a680b188a3a46203a8083cd72 0xf51cce1cc60dbe258f62ed0c20fad3c1d490048247563a0660a1aa2b4909a7f001cb3cacd9da036f8c010c872faf025cde9012d2cfad3c1d4900012411468e2844131d04219c64c2310c8285c8d515a01aba1a5c4c16988896418018b092061200ea0309007521245e2f7c2280528d404d461ced6c0ecafd218429a02161c001 0x24814064740204201c06639bcca2b91aa2b4133cbae728104554946b20e0bcb3a13c81e44ba5494efd9ac5250bca0e6745b03178d08c2f9010000d946ad7a43d9340e61d16c80ae135b7c0cf34655903b07f66129079108a31401883124008b380026279189241051a1140020a984660aa1c5295b3529388a5a32090c2b09c00) (l 0xe186aa9a91449063004108020398e4a2698c4e046d9b29d46b07378face2419016e5309e0ea48010c95f7c148b48228ea531200ce523d25c0ad6869e0181acea172569608a186ae2f90c04b6519055c325888bed0e6b40c8ce5dc815ad0d3c0e0060114752580c8b4b72c86285ae63174ba8c824ba24f60306698c4e0a090594 0xe830f348826b0733a224204b601ddc1c111674e40b60121b8c6b2a74d5a4c1594f487b200b40e60c80ae37c260ae0204616398e8ef861a80420f22114418920c6008b39f16040060e4a29c0215b1e5946f8a422b93620e67427913a801fa6459089959c5251aca9d2cef3ea359132b21671f4486b83c87ada60802e964ba54fb 0xf644ec03c808303763a01318bf2250744ab3820003c82c2d4143a2a746b3900047463c26b838a4ab28342e407ba20019ba58bcb3a4f425d21c559444da26698c4f6422641b8cb0b907913be512ace026407835a8e8c65009133dc34683124660010c50060bc3890808ce7514c828a141c1b33a5a46780e2300044440eec1a388 0xa562096899a404c175898059de96073d81d8af075c87d10c8803140104f1166c6802fbe25c80809d8552b100336b0591120e90982ca9209054382f19740aaa9286850728b44d619cf474b34c373b361ac1796742004ba54d0e089b44d5658c0cf16c674640d014946b05e4b6068461639900069aca11370721073c36a0ab0b11 0xa8541d270362b2a59186eb54610264c5d4e609ae0e10830bb4ce62a6f432358302179674ccede044b7b016969827b265514bab239318903307abe509334b00484c88994048d666285e53637a6741816667af8103075b84ed3168420c349948c79f51ac89901034c80e93805a44c0d883021f1137df07634677ade615f87e89e5 0x2c61b0336d001168818f85201184c6110f1040167772a6a41d20d48e2fd92fc54dd2c01c2cc0408c278b108a5703d865a82582511fd8b2bf7798e732b6a9210e1462f013108e49af3c7689d46e5642073bcb04d30654304182d2698bc0762d99ec1b41358b4b4d7475c398013d8018082cb091ecd97b01692c03738a15910377 0x50061a40082779e26a9b93c04842e001c57269c23916c838b5529443826b5d169be80fd2828030584f0040c085c479a2cc4b441306d4302e6873b836daaa168180b1c2800c043e83cc130c21c0b61b41859cc060b1c280d8c50060744cc0227b8662528b49283e1480478164834a890e76e605d435008589ae23219618438018 0xe8c89382131681b0061a4049e645106008989bd10643029b1b1ac651000090fa200016432d8d4044b80b051f14c3e88649701606ef7b01683a33146b05e5d17360026f4ce99108a0c0a7066615fad830b579d8a00c98cd2006f384c93df0c2ce60042291815e41bcc7305e510c38d9931abce4d62d2d30fd495ae8ae001856ec) (l 0x30b57051fb81c99cad1a0ccc002006020a2f1620994673180a802edbe80c82bf0e0061f80121e81314238e03e14841a91c5fb25f8070b31195c162223f89614a6110f104016743e8865dca6288b12c005a5c0385993c8080b26a569a661d21354fc0411433954846b26c0bcb3a7e883b4b627f4616401c04072ce1d16d03980 0x17e8430ac2705cd418813dc1689948c0a04c80a107490fd811c5802413e3400217e886c2e0a822641f0ab35497ce20b48c102266affc1888ad280740181b33007480210f8847504ca910a0ac6b418a3414020ec5ce7af345319a466ba652e590c2b09c013447c1325084685d20f29650e130a442cd110c00e65c31819e4d590 0x204920a089403c9812ff503814828225071932d21a41710cce45043009b908c0421516d042a1d36b5e21a61d4ca00937e0cc10fe304904a79b95826fa02050de65c0016702809d13085c6c53454ba003d4805e20101f502561a951840a3266c30b17539814d1a0a381b41cc0990a18a06c01829f4d3e1101f0a419ad72c3a266 0xacc255445c6219eca2269155086a5461e2a65f71d4442833b858150b239e09a04edb0814d15ea6c180c3486b28043cc8a724842c08245989e2a0d560ff675aa6d3680d3e87537ce073922188846aaf20cc0e42c00854a3812a0905560301d9844b9410dfa416fcf8c2ed80473f873d80ab810473a28d5548505a1506868a9470 0x13c3236915568315123860baaa841421a8ea10014030ea3678660f21508101e2a0e43024d8098080721305828fe4004c842cfe1161159ad4ec1b1401821cc627b93cecc843a04aaa9f88bb7292c2be214c809bb6b4712629a2a98c43f10eb4d0a0c909ff112e101d3c2086d20380cc471905314aa6f918358060122c4133b321 0xdf40b88f3349c30284500cc005a4555aaa10d40dee2596c8b65450aacd555fac65018a890e962c043516b9e450154cbd66ca8a14e9621a00ec8bd80b03c86601330cda7041919509d46b2a162508741a2141172b9e0498c09360241666ca8643024d82ea0dd673151ce40b18840a2e83a168482a15268bb1ac6503e7330a132f 0x8965b22d95286b947ac108e3162500874aab0c5328707c0f4072680800b32a1155b140d8033302484184c213dcbc226010f32280208456609f49066213a868b2868422c2b556ca0315123942caae0203d01ca82c1edb40678800b32f0421130d803252693302484180104309953324d4249b0eb449fd0d0aaa969a8286601c00 0xd4025a00a1e0a07a0891b22d9512c82841d39c32471849fac040ea163555d555b2816018a490e0fa002ab0d8030a85413cc0a0cc4184c201042002115abfe2499cd66142820ace45d203d495881b9150cbb8c8132f98aca071522b4819214e82f94484812d6659ab2d76e0207b715a0088622a28005ad12282c743812c26dc56) (l 0x300111814cc067f83cba2a008d1b14261248418020c600c8e801210002824b3490a950e2d6acf0a840812420c0100305e466730a57d0078acb28aab58d5d40208917d2b2418a718802b246786d29142106dbba58869000508a0020750096bbaa667ca0f05e1001085a1caac5806c018542a09e69210613080404466004284081 0x10e977a43cb680a50d38c09b6199490b4268c2b528880b1901418a1d26d401becea01a388fa9716298c42097e07a0395429a0730b8cbc45044c735e901a202b5038c5110e8f1785e94685140ad4d520c50e8b12ca2b4c8316471ac54f50c90cef280e964ba54c580788a0d52115016b3b5ad8a58194555acaa25b95c2a129487 0xea01488d74108713d015a9716298872242d1c092a5719d402911ae8068d67e109e04da80c610e53600bc1981901331ad1e610685e1ca3140499ee1100944f70c9a6b2162d640a1e6020c65489f450c1a010b8cc0c9942b22e20287513c100e090ad552c1a4642c03a7c5c290908a9aa405acca2aad6553910a682043a6c39a04 0x814c02420025087eca264ba02689cb38953e9024a609b50289e0ea6501a0c205e024bc0cc9cb4c9298e81940a3028017c3aa0e066d0383281d492b549fae74430906ff2c0aa841c0c3aa6d03a8c352a156da13b751f558a68fa024ca075002f80a53eb13210d1857e2ea58106ff55086a5b6aa1429aeabe8805bd519f4049940 0x485ca799a40100419c01ca519fadc9742aa2829ee25c1716c8458690d33e846a856838165ac88080089cce64d791400c020d1e01293aa47a8042d5ca009022b227eb00ce601294623071191720348a0e52621114c02012b59e082b39174a4ac0f522a103632ec265f31594ad22e11788c80e01a5a40c9474318898043cc8a00 0xdab9ca095070705dbc490eab595cf495e0d00ad1d40a91d6a0c15a44984be08ec0411438946000503471c121114c05528149250c860b9302142e23890cea9e0ea480568c180822870a808a0409f5245402110bd6e85541d4edc93da0b167b98a00e3d839989c381980b162006021f43c59e69703f5414586901327801a93ca01 0x9370813dc876202166328d6920446219ae1c81541401d4a2563502452192b1aa055b9038056b437e902e87d5b015e0d03e848a8cc0276da070314435c936a885a02de92b68ce35020e505e00ca50a926a0110862baf0120d00ad1d40a91d6aad20ad1dab9ca095070705db1afc0208ed930104530f4712ba6330323b58100ad1 0x3995a3418020ead5e40a98d5b9343088e042d430ec80c060016f1a2a0392b2710eaf524d2d37c54d1e2a1c1795b317543c26e3f52ce24362b081789e0ea0074978986731900ee515a25868ce656d081acc8da0f0838013b6d09613c1d46a0110c8ed6019cca041840bc74d1cf60c21726bc095291496533fc32390d155e43083) (l 0x3a0189c4f0deea2d0d40e1e02e60d1630c33310527509d00c5ce082dd1c875b9832a968d4ee006108339eb6046730e6500828b8264f263473c2854520d16339c33c20b77d2c60685c90108f84c90cef0e166cd0200c50eb32ae9d6158a4c27501d22bd59746a05a14a82340c64d9cca556d186c4908300400c21010f90078810 0x490c37276404aa5b9c8780704c5579072861b919c013b671b93c54961b4199e0954b73969ec857fce639cb4c4c518b57bd6035083925c0380b1ce046731c57eb8c20f63a6333334b94323306181730ebb00730d40d16301034e8ae41c4c6619746a05a14a8daff8b0e1e02e60d001cd633294350ae4080d407130b430ccc4149 0x4525949a73b1524040663539c0ae65790ec362457938be3afc199c484c502f64f3641ec18ba353b802067a6280226368c0952914965147fae004130e1ec52581c8354f6bb2007ae027142c4c4d8a0468ebaa59c4a9243ca4976461007bc0aec9bda0805935262931b9c54fd2c0061fa6d1b20f61cca8193cacdb84af0ec5072a 0x66ad130254844e6010a4525943458c62933c9ab6050ecb01e83458ce50072a0b5cd463da04901087980a54096513852f505825f382a968a4136e6aca2f1d8e04f63cf64b6ea603bf01080a1837d8b74e2a70d2729d401e80e54ca285464dbb88bbc3859b342103a4eb0af565d1a8168557cc036340018920e6544c095210010a 0x6790529a038270d1ee9a001ff7247880c490831dc010399 0 0 0))
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem replay_checked :
    (checkRange allData 40 0 (BR.at allData 0 0) = true) ∧
    (checkRange allData 31 40 (BR.at allData 24 279) = true) ∧
    (checkRange allData 42 71 (BR.at allData 50 740) = true) ∧
    (checkRange allData 30 113 (BR.at allData 78 154) = true) ∧
    (checkRange allData 22 143 (BR.at allData 105 200) = true) ∧
    (checkRange allData 21 165 (BR.at allData 121 825) = true) ∧
    (checkRange allData 29 186 (BR.at allData 149 565) = true) ∧
    (checkRange allData 24 215 (BR.at allData 177 821) = true) ∧
    (checkRange allData 33 239 (BR.at allData 206 862) = true) ∧
    (checkRange allData 32 272 (BR.at allData 235 393) = true) ∧
    (checkRange allData 39 304 (BR.at allData 261 174) = true) ∧
    (checkRange allData 34 343 (BR.at allData 289 783) = true) ∧
    (checkRange allData 32 377 (BR.at allData 317 944) = true) ∧
    (checkRange allData 51 409 (BR.at allData 346 631) = true) ∧
    (checkRange allData 1 460 (BR.at allData 375 30) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 40 0 0 0 h replay_checked.1
  have h := step 31 40 24 279 h replay_checked.2.1
  have h := step 42 71 50 740 h replay_checked.2.2.1
  have h := step 30 113 78 154 h replay_checked.2.2.2.1
  have h := step 22 143 105 200 h replay_checked.2.2.2.2.1
  have h := step 21 165 121 825 h replay_checked.2.2.2.2.2.1
  have h := step 29 186 149 565 h replay_checked.2.2.2.2.2.2.1
  have h := step 24 215 177 821 h replay_checked.2.2.2.2.2.2.2.1
  have h := step 33 239 206 862 h replay_checked.2.2.2.2.2.2.2.2.1
  have h := step 32 272 235 393 h replay_checked.2.2.2.2.2.2.2.2.2.1
  have h := step 39 304 261 174 h replay_checked.2.2.2.2.2.2.2.2.2.2.1
  have h := step 34 343 289 783 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 32 377 317 944 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 51 409 346 631 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 1 460 375 30 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlast := h 460 (by omega)
  have hzero : multiLits.get 9 460 = 0 := by decide +kernel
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


end OMA.E107H2R1H2R1H4

open OMA.E107H2R1H2R1H4 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H4 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H4]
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
