import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted from the bitset SubRup + mono5 certified verifier by @bajisci, commit
7414cd75797ba9e3ded0e6921083ce214e8ca907 in bajisci/open-math-agents
(merged in proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1.lean).
Parent reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1 credited to @paulogeyer.

Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1 (g 7 8 10 = true, g 4 5 6 = true).
-/

namespace OMA.E107H2R1H2R1H1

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = true ∧ g 7 8 10 = true ∧ g 4 5 6 = true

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
(n (l 0x8a60d152957368a60d1a8fcbde45c94d0012578a3b2af52978344e921a5295836529e1a55b786a0049e302345789721eac23478ca3b26b4018cde52961a4128cde9f226ae5c879ba3f2b795a786949d14da8dc9ab5ade2692978365b1e26e275346636f2696c78ab 0x1626af00125bc63f7aac12cdef81484d0248cde41c48d25c89ab53161ae5dc89a00491e089abde571e1ac028cde091e2f0148cde226b7bd3c486ba3b26f412578c5b5e26e17234508d163001258c04a2af27e89bda3fab368fc9de5b9e2f56c789a08d15f1172536 0x81c84d65dc8ab08d16f001234841d1448289abc459148c01248c4a51cd889acde41448d24c578b048d238048cde8b151e02578bc85d48d01278bc08d15fd2a7839162b7bd4a58799fa2af62a8345048d231071236162af791745264ed21a98ebcad8a1cd154b586a 0x63f3ab414578c45d148c1234578aa0da56d789a93162ae1752364e915a61723460049160125cde4191448258abc81d449001245c048d1e0258cdea3b66ad4b786a08d163828abde9721e6801cdef815048d172436004915c01234581448d001248e00493bc45cdef 0x1626f78578bdea3fa734489abc04a37bd3a586997a2b3408abde63f3af40128ce4a520d95b78694a95cd93a476909737bc128bde9fa2b365e87bd97a26f64c87ab9321e6e5b879a9fe337823458f004b3bc289bde04a26f001234f8608d165ed8ab00b37bc458cde 0x15e33bc058abc63b36ac28acde05737be4c57ab971daac012cde01737bc48abde0962f7a084125531e1ac24578c4a5e0d65c79ab56de26801245f048d17001234e00637bc458abc004a3bd071423465e0940124ce9771e684578bc08d15f98fbcde056337a4fe8cd 0x48d23c058cde8aa11e64c857b8a10d5d3b48694f115ad8fceab4f161ac2378bc9fe2b792a584663f36f857cdef93a2b3401258e579f2764c879a67af2b42345ce4a560d089bdef82084d08acdef92d5a6a5ec8ad571e9ae4c857a4652094579abc4a5e119afbcde 0x16337bd2a58365b5f26a184235049e33c1278ce051737812458c091737a174235529e16507241352d61a55d7c6982144900125cf15e37be08123404973bc2478ce062af7812578e86608d20712344649cda0841230048d313b456a08d5e3028cdef0048d1e6c79ab) (l 0x1337be0821350226af15d7c6b22737bc4578ce091e33e2c58ab08d173c4578ef97b22f62a834692a15e64c579b8a14d1c012def0049ef008cdef12337bc58bdef0049736075126861095c1234cd22af7be0981244a5e1158ecd9a4e5e1192a78345295da65dc7ab 0x5b5f2ac015cde67f3af4127cde8aa15e55c78ab004923e5e8abd08d17bc257abc0a2b7bd0725134e9e1a65c768b97e337801578c0095e325dc78b92d626a2c534800533bc01278e022b37a2a8569048d5e13a48799771e6c0124de11637bd29483593715e00124bc 0x15a6af14c589b4a9e1264c89ab9761e6a0721344a9e1155d7c6a81c84d95d7c9a52d626878cdef53161aa2c83454a9e0d81234ce05337bc1278ef122b3795c796b4ed15a412347c4ed1da92957344f115e04578cf4a5e158012467464a0d99fbcde00a2af023458d 0x22b7bc028def8b20d5d4c5a6b09637bc2578cf004b37c124cde162b3782578de63f3a68018abc82a049c01457893e337a4c859a93215e507153641c49153c489b004933e0741254ed61aa5c769b095e33a4c569b0495e3e1c5278004973a2c856b8608d5c457abc 0x8b21eae2c847a97e2b7a18524793d5e3001245e08d1734125def4a9e11a2c5367055e2f22b546893d737a1c825786608d81234584651c98478bde1162f78025cde08d23392a57398ae0da62a83494a91ce60713454f121a98fcdab01237be2c734881d448e4fc78c 0x9e33bc12478c6bf36f99ecdab931e6ad06251397de33a0981275315dad1a27365b5e2ac1234ef41c548c014cde97fa334289abd8b2116e2c84790226f793c48ab04963bd4c58ab575f26e4ed8ab0049336074123122b7bc0178bc5763268278def535726827cdef 0x48d1f91948264a51cd64c59ab8b115e14b786967f36f9395746571e26e28734653571a517453653571e21a823486148d12b783a05237bc12345e0626f7a3e48cd5b9e2b5afcebd115e3792a586982a04913c786b8b215ee5e89cd67f7aad5dbc6a5316268123467 0x5762daa082137860915e4c85ab8b212ac18cdef571e26812347f049633c478cef091633401478c09337be3c478b08d9ef20871240049f3423467c45894d22c857a00491f25fcbde4655c981478bc04962f24e58cd9fa27353d576b08d1e3a8feabd00523396d7c9b) (l 0x41c94d00127ef977226d3c4a6b41c54d1192734464a0d404578c57631a801247f8708de14b789a009e2f0048abc004963c01345853571a91825344a921a64c56ab8b711e22c578b015e2f15dbc6987109601234cf0496f398fde9a00497be4e87cda3fa6f42578ef 0x9177be2ed8ab091737d3b576a4f531e53b786a465e09a4c759b08d1a6c17cdef08d15ec2478cd095e3362c546881d44d22dc57805162f21dc278866095c248bde062b378578bce08e3378278bde0495e341245788b216ad5b7a6993615e91948238f11eac1258cd 0x49f3e5d87ac00577bd4d586a8708d164d578c4a5611a2c546b41c945a1a8257048d17d2b583a93b22f64e89cd049f3bc089abd1226f796e7cad575e1ac589abd00a26f22c83478b2116a7f89de4f15dad3c489a979e6f61982350626af25e76bd861c8d13c459a 0x531e26e2b8346009e3394d8b6a4a960e51a2869049633a0a81258b2126a2a8459932166c248abc93722ad3a57690048de13c476b41c8c5a5e78bd4b15cee3c479b05163352c593b8b15e6a4c579a4f165ae1c2578464a0d0279abc08d22f00478bc08d5f355d786a 0x9163bd194523091eaf13c487993615f001248d00537be5dc69a08de6f001458c4ed166857bcef4ed25aa2c549b82604962a8469821491c248def53571ea5fc8de97b1e2c01345c820491d19472500573bc1245bc45cd4982458ce4ed1da4045cde57671ae4f87ce 0x8f115e13d4c9a4a9e1a64cb57809162f24c758b009e3352b786a4a91cd8145def93d637a2dc8ab8b1522e0c51248ad4d9c14578e41c491a081345049637812bcef575edaa1a825993962f63e478c115f3799eacbd97b1e302358ef9fa26b56d8c9b979da315d8c6b 0x95e38028bde57a3274278bce08de3392a793682084920a845708d6338148abc424904e2b836a8708d222c859a821049d3948574b121ad3d456b0496af25e76bca3f2af82479ad8f11e694c596b4f125ae2dc79a8708d1c0128bc93722694d8c9a931626a2c4358 0x115e3358ebd9a52d5daa3c46ab93de33823457d8a60d582347bc45cd5194b596a08d19ec0128cd931626d2c576b424508e1c82794ad5ce81589bc0562af41458ce4691c9812358c049737c4579bc97b1eb42478ef00626f15dac6b5766daa5ec78d535e1ae5e87bc) (l 0x15e6f7a184357091e37a4e8abd531e2ac012bce048d2f22c859b8aa0d5e2c836b9f626b208512708d1a693c487a0915e3d5dbc8a4a964d889abce8b226ac01247ea3fa6ad1958264a961e53a485908d37bc237abc4651c8e2c479aa3f6af82378cda3f66f8245abc 0x916f7a0981454ad64ea3c459b0516af12b7839049e3355c9a6b08de6b55d8c9b051e3395e8d9b579f66d295746465e0d42348cf8b1166d2d4c69095e6ad5c786981c85154b569a5ba32b61c23674a920d82345bf42448d21c8234872115e1c4278115ef398fbcad 0x122f78157abc005f37c178bde97b1ab52a576993d5e3a4e87ac8f915e024578e93a15f67e89bc9395ef0257cde4f161a82379ac86a15e53a48578f122ac2579bc00915e22a845741c50da4d579a46494d90745168608d1e2c879b8b211662c847b576f2265cb79a 0x4922e3b469a115e6ae4fc8de535f26823458ba3eeb78278cdf8b215e61c235897dda325f78de8b1d22e2b73458b1d26e2c835997df3782358bc004d5e22c846a67eb37a0c812553161ea08514700977bc0578cf00973bc0148bc0515e3c158bde86a09e63c458b 0x53631ac2378de095e6b0245cef4f516692a38694a514da1a84799fe2b3818adef9fe273825bcef0048d9e2c849b53161e42347ef4b161ad1945264b1e0ed0612344e915e62853464a961242359ac424944e4dc79a575e26d2a48794f531e90745138f126ac479abc 0x418904c158abc8a94da401258d00491764b579a86108d12c7a3b049163a1c825a4ade4ea1c72580495ef21c425783049601578de15e6f38017cef93f97341278de53161ec245bce4ed29a65e87ad15eaf3a1c827a4f569ae2e48cd09e6f7a4e89bd579e2f40127ce 0x939e2f53c459b9355a682349ad93616692a48598b11e6e1c2458004d2322c478b11626b24b879a932de2d4b5769055e33d8fbdae535f16478bcef821c4942346ab08e26b02356bc83084d539784501f37bc0134578b1cd162c856915e2f3e0c81270095e3c0178cd 0x91ef792b583982a05161c84799395e353c487b93a16b64ec57d8b915e25f87ce539f2765fc7be63efab53b5869979e2f22a8347464dd1a2a83799361eb208214542460d14c579b8b15e6e2c839a82a15e401458e004d1e15dbc7a8aa0d664f89de08e2af1284537) (l 0x575f2ae2c746b5b632696f78de8b611ea2d578c9315a2e2dc57a535e1a8257cdf97b5e300125df5b62e6801245b8adcd18158def049ef380234ef0495f3a1c526787151e11a5726048d2713a488987211ed3d5b6a4ade4da3e48bd08d5f3a7ec8bd005e33a2b5369 0x48d1753d486a08da6b54c5a9b535626a29734642514493c5a6b11e37bc01234d00916324fcbde122f7be4f57bc116f3bc57bdef8ad0d5e4c557801626ac0478cf11f37be4f7cde8b1d1625d768c4f561aa09825708d1af22c83698ae0d2539584641c4d1a2c7468 0x464a1163e458c08d5e3423578e4f52269094812421144a8fdace86a11661d827a46891a60a8257095e6b62d549a01626f22c846b8b215a94b5a698b2d5e01458cf56de5aa4dc57a83204923f4578826048e09845793616714b796a04923bd4c586908d1f393a7849 0x4b56d1a5fb78c866115c0148ef469209e1a845742048d21c8259048d2352b5a3905173bc125bcf93a1ef52b386911e2f3a5ec7bd93b1e340478ce93b227609814782104dc1458de115e6b0457bde4f5e1ae084135531e1a94e7b9d095ef38027cef0a26b782345de 0x9371e2d1978364b5326a4f78bc8adcd222c73688b20d2e2b834a004a33c0278cf08d5ef00127df831c4965f78bc8b1cd6078bdef9ff2f78578cde832095c01278f82144d22a5469015e3396e8cbd01637bd4d587a08d1e352d4c6a83149224c569a5ba36ad6d8cab 0x97e277a6e7abd4ad20e52a49369ffa334027cde04917365e78cd008d37c2359ad535e2680125de8b7126a3c459a937166801278d93b5e30127def004937e5dc6ab011e3360c2134091633e4dc58b8b10de14d5c794649cd42347cf11ef3be09812683104963b4578 0x97ade302345be97a1f34238bde5b9e2742369bc5b9f2754c7a9b53561ac2569ad97b626e084357820915e4ed57c4f11daa0842358b611711a256993e2b7a2d579a53632ac24578d4ede1a52a48395356de22dc47a8b122ad4c789a9361e702348de4f521ea298347 0x8720aad2d7a3b87211ea1a824587609652b9a364ade8e60c127883048d13d4c6a87115e012345b461148e2b536a872096c1289ab93a1ef14b5879049e6b02458de4f565ae4e578c4b0d5e12b586a0115e3a5e869c8f21eae2e845d00563be2c83ab53169ec2348ef) (l 0x8ad0d623f478c00495f14d7c69425e048236abc9761e702347cd4ede12907134581c851827bcef4b571262c758b97e1eb0578cdf4f11a6e2c53788b71eae0c217897f1e340578cd4ed1a696f8cde8add1a12c793b051e3bd2d7b3a82049150724360055e3a081257 0x4f571a93a57464f121a529485793615e65f87cd4a9e1582389bc4ad20da6e79bd67f3ab65e769c055f378278cde861c8d52b563a4a960d0127cdf08d5a322ed45c8b14e694d579a4a9e1652a49358b1162d1957368fd237a4ec7bd8bb22742459bc8709e2d064513 0x9fa26b13d476b05163bd2a485797a1e753c589a4f1626e3c859b1626b79092813091e6f14d5c6b535eda82357ac009e3bd5e7cad53569ad5e9d6b011633a3d469a8f51e693c576a4f1e9ae4d57ac4689ce62d849a874a2ad192534535726d2d7c458ad4d213c479b 0x8710d616d7b9a86d099e1b5267536326e2b83454ad64da2b84695b9e2f22cb47857a71b61842378711e2e4e758c97b1e762e478c93b16363e478d93f9f34125bde9395a714c786997f9f34569bde01173be3f45ce97fa2ae2c57ab576ada62e845c82a04a52b7a45 0x8d1a2c23568b08d26ac23459c575f1a057adef46094d80178cf4b571180258cd5bf36f95ecd8a8b14d1e4e57cd469e0da175346576f1e0189abd579e1b52b473a82a051d0a142387209ec12347b8720a692d573b87149212d793b871d1601478de4b55dac1579bc 0x8ad4e6a0c41234f521e63f4cde4f531a60c512852d61e90927130915f3e2dc78b53a32b55d8b9a00516f13b45678b10d5e5fc7bd9ff237a0c41274ad21a8478bcf4ed65a95ebcad831c4925e768d01e2f3d2a79568a60d5c2378cf09e2f3e4d589a871cd152d5c4a 0x57f3ab55ebc9d57f7aac078cde939e3364e859d4b564ed2c583b4b668ed2d6b3a08d177d4c9a6b00917342349ac8aa0d5919483509166b509451397b5e6d5e8c9b97626b0579acd11e337a4f78cd11e337e5f78cd4b521aa4f78de8f51e318fcdae4b115e20c5148 0x46514da3d4578115eb34457ade0048d615d7a6b820851d2c7a6b8748de22d547c8b20daa2c549a46c95a62c837a57ab2f54b7a69005163d2a79454ed15a14dbc8a4ad61191a28364f116ad3c48570115e3d5d796b115e37d2c58698b21e68238def11633bd082513) (l 0x4f12a6d5c7a9b004d23a2e457d5355dac0258ef4a95cd25ec89d97edf3a4cb79a8ae15a54d7c6b8f21e6e3c85ab5b9f2f56fcebd53a32765e79ac08d637802345842461151a35698208d5d0928458a6115e5e87ac821095e08415793f633a2d437804923384579ad 0x87148d01579ab091ef3a4e85bd41c4c992b4739939e2f24e59ac93966f41348bc575e1a55e8b9d5762da64e759c4691c8d5c79ab8b2d1613b5769048de322e43584f561ae2ec45d8ad51a42468de9771a6d2c387a8fd16392b5a36468a0d25e88cd4b0e2ae1c479a 0x42494d20981574b564ea1c829b05e33bc01478e820515c138cde049e37e18534781c4d1a1c845a0499f3d092734872116e1c849a049163c1245ef8304d155dac79871c9e21dc279876096919352685d08d81478cf87715e907452386a08d81245ce0052f3812348b 0x575ee6a4fc7bd8b711600458cf11ef7bd2d4c594ad2268245bcf93dd6325f768b975da70078def4a964d26f7bde8b1d5a22dc89a4b5ed194b689a46894d91a5836004a3791a28398b562ae2dc4685be32f96e8cab97f5e322d548c53571a0015bcf0515e352c786b 0x531a26e2c7346091637e1d23584655cd00579ac00492715e7c9b975e6b25f7ade4b121aa5fd78d8ed1e6a4dc57b8ad22694d58698b715e62dc4694f571e92d4c794a5611e2dc3480a2f7be0c24584251c490735124f531e00245bc115ef3e2b4578012f3bc0124bf 0x93e1f342578df82609154c79ab8bb56322c837997dda394e68bd4b161262753458ba16f62e745c8ae11692c48ab8b1d16d0614234b120ed2d5b3a08d5fbc2367ce4ada4e96dbc9a9395a301578cd93b56312c5a6b0495f352c5a3b469e0a52c693b0926af22e748c 0x8748de92c589a82104992c586a93e1f7823578f57f3a6d1a253993616b00258ce8b60d2a082345015e6b5091534820855e7f8abc8b6116a0c814508d1eb445bdef0048d2c0578ef8ad51e00125ac4e961253a574993e1ef12c48574a91da64f87ac4b1226a2b5347 0x82a11652c5a9b4b129e51a25344689cd15fcebd428904d2c389b579eaf64f87ae8b20d6a4e879a0915f7a1c257b5315ead3c58ab4ad68d24d589b57f7a28257cef0966af001358e8b70d2e085234575e27119354608d1a712c784b08d5e68257acd08d5a69093514) (l 0x97def3a1b234553565a81578ef9fe2f3a0813471166f7a2b85798b922f63b489a93f1ef95e7b9d01e33be4e79ac468dc994fde8a9395ef65ec6bd4f121652c7a465b9e3352b486915aaf780145ce8f91734458ade8fd1e392c387b01163be2e87bd4ad5cd93c4a7b 0x4a8d5a53c47ab055ef3801bcef42848d00234bc052f3be1c84590055e3e1982458720a2c01478f055e6b41479ad4b5e0ec1579ac04926b21dc258051e6b012357c4f531661c723487108d52d786b049173e4e85bc871096c014bcf048d6f01378bc87711e0178bcf 0x4ad60da2c546a535722c025cdf41c90594d7c6a93d5f362ec4684ed226812578b86c8d9e1d549a87549e01257de42460951958238204d5d091823932226e3c457b424548d2b57698ed16692d9b3642c49a55e8c6d46d2494147cdf87212ae18325786d09621a8269 0x11737e4dc5794ad1da801345f4b521a40458bc4b5f2682347bf8add5a002345708d2af13c796b464a0de2d856a41cd4520c23584ed5d282589ab08d5a720c21375362e694d5cab465e1195d7c8b009ef3d6fbcde8b615f14c7a6b4691ce4015abc0096af02348cd 0x1177be4fd7ce8b50d612d489a57b366e4d758c01e337e4d759c00491f40147cd8b516722d478c0e26af10978459721aae2dc3784b571e22c54698bb122e0c2158a3f26b94b78594b4f1e14d5c7b83149e12b48794f571e4239abc4f5f1642359bc5356de824579c 0x41c54923d459a00523341478cd0051634017def4b268ed2c596b8b60d1c178def5b9f66d6e8d9b97f5f393a785608d6b342358cd579f6713c9a6b08d16b62d746c5bdf6fa2d734853a366d4c569b8749e322d745c8b716694e7d9b97f1f790958128b5166a4cb59a 0x8b151ea1a8369009163d5fbcde8b2115d2c359a92e1a6801358c4e961192a57468a90da64fb58b4b11da50948354b561a94d9c7b8b20d265f87bc8b616721d234809233bc158cef8b1d5ad1a386946c94e66e79cd979dab52b4539465e08e3d459c871c9ae5ed7ac 0x4244d15073416468dd253c9a4b8b611664d869a424d448089ade4f5626a4d879a4f115a92d583a8f115ea2d457c115f7bd2a453682a091445adef468a0d60a847986a0de401579a93562ac04578d57ab5ad3d4a6b87551e25f87de4a9611c01279a8b54e6a5e76cd))
(n (l 0x8bb15e24ec5784b1296d5e9abd8ba15f65e879c539eaf65f87ae15eb37a2c839b09626f11b346900af3bc256abc8b20ded1b386911e6f782347ab08def791a37468708da16e8c9d8bb1eb60a8279091e6ac0278de08d1e722ec8bd08d1f793c574b4ade0da7f89cd 0x4f521ac245ace0916778245ade93d5f3a2e546c4f11e6a4e568d015e378457cef4ad5e6a08512346c9cd94e58bd009163a4e57ac15eaf7857acef4b129ad2c5a4b53169a50a4713015eaf21b23484695cda4e87ad67ebb352c389a46ca4d52b9a458ba26f64dc89b 0x4ad1cda1c437992e15e95d8c69a3fa6b65fe8ad8ad0da62b479a46ca1a64eb78c0492f3a4f7bcea3b26ad5e789d531e16e3e49ac93b1e2d3d796b8b91e362e458c93a1e702369ab00495fa4ec8ad0052af01234de15e6b78459abc8f916354c597b5bdfaf64e758d 0x832055d2b576a832051e1c824593b162e1c72684b5a0ee1dc29a535e1a52b587a4655c8c1459ad0495f3d4d5879877226812367b048d9f11a482687611e91a5826871099c1236ab830496e2cb3675356da4145bde46c91a41489bc0049e6d1924360522f78489ade 0x4b62cea1c849b425148c147bde05e2f392d9a3604a6af0149abc4b6f0d91845274f1296e0a81494b6acd81457de15e73781235ac82a055e1c54ab8adcda12dab399395eb51a4839055ef781257ac8720dea1a823946914982569ab86d095e1b72344f52d662b856a 0x83209e50978165bdf3792d7c5a15b37be0c51274b5f118025acd8b551b22d5468015f37d6f8dbe8b711ae0c517881d45580258bc0059ef22b53688b2d1a0012bcf008d23d3d4a7c87509e12d596b0495eb61d82578761269081245005e3791958274f125aa3e459c 0x8b70d652d4b798708d5e0c4458821c4d1094713004d16c057bcf8ad0d9e0b41254b571a62dc45b535ee692d7b59821c5160c74588add1612d5c68531a2ad2d584a4f1a52e2dc5698b70da53d5c6983084e13d5c68095ef3e2d73454b56d265f7bde4b5f1252a7934 0x8b70e693d5c9a8b70d1d5e8dab4b5726a1c259b4245cd20c447893f1f7a2d439a8b516324f7ace8b5527209813408da2f11948364b571e62c589a53561ee1c24784651cda2dc4794b4e1e62dc35883109620c427883104d53b487a009633e2b83594ad62691a2879) (l 0x9ef78178cde4ed266a4f79be00563340145cd4a8dda62b569a871c96d6e7c9b0499f361752468750d6012358d05e337c12347d93566b12c683b049637d1978454ad25a91a78258b552b24d568c08d5a34027cdf53a36ad5ecdab8bb5e315fceab9ff63395d789a 0x86e0d655e9cbd9371eae2c4367115f37c2468bf015e6ac2457ac0096f3e2dc45a4f52de40124ac4b5316a0c8479531e16a2c457a832115d2d496a4b4e1ea4d579c83215e62d83494a9651a0c82594b161292c584b46ca0e65e79ad8b9d1612c489b57dfaae5e76ac 0x57f36fa7f8acd8b516b22d435a00516b61a2369004aaf22d457857ab66d2d4a6900916342348ab8b54d2a1d857c53976322d5378004926802578d876166a1d25784b569192d7a464e9e1194d6cab8fd2f3a0b41234ad69a55dac7b571e1aa0c824583211667f89bc 0x46cdd193c58694ede11827abce049eb7a2a7349009ef392b7a3408d5a6c1378ef08d1ab22a537908d166a1d837a8b61e721c839b4f1e92e5d86ac8f615e823479a8748e6889abef4f525e801348f4b4d66a3f45de8f1226e2c437b8b60d5d2d389a93b62b0124abc 0x91e6b12a38578f522ad3d456a57671a95d9a6b8bb11f52c4a574f5ed293b584a8708ded4e7cad428944e2b847997a1e68259ace8b14d2e2cb34853972b54d8b698b2cd1c025bce86609593b589a08d6b782345ac095eb794d596b8b14d2a2e85ad8b14de53b5846 0x8bb11e25ec79b8b94d222e547d53165a92c596a46c9ce62c547b00917394e5c785ba2eb4057bce0116f3a5ec7ab115eb390a35124b162ad2b7a46004d1792b4a369396af62e54788b963361c834a8ba12b52c497b0915e2e2b546a46914da7e8abc97a1a690a4513 0x11e3be2e759c57efab62ec45b9ff22fa2ec78b011e37a2e458d93b1e741279bc011e6f10928474b126ad5e9cad86c8d620b21340495a3047abde8b916b62c435a4b0e1e62e459d8f91e723e46bd8b95e353d496b004959e2e746c979eaf22e748d57dfb342479ce 0x830456d2dbc3957dfaf25fe7bc4f52da8128cef870916d3c45794ed15e62cb49a004afbc2458be9ffa2f15fbcad4ace1aa2c835b8b916f62c435b418d4492c496b8adcd624fe5bc93d6f3804579b93f9ef00124be93edf3a2b459a00491ee1c53478ad526a2ec48d) (l 0x9626b01259ac4b561ae5fe78d87711e4147def4251c8e0c147887712680148cf535f22e3c468b005637812368b0055e361dc4588305160145cdf83105622c569a00517bc1378ce87111622c545b0056f38145bce8ad0da8015cdf4f531a21b52684a8e1e412369a 0x5b9ee750b1239055f3bd0a2534872c9e22c536a87149e90a18254ad5ce62dc69a430499d6e8c9a049ef3c157bcf008d2fc12357b05ef3bc478bef051e6f20c13484f121691a492583205253d4cab4ad14ea1c846957a35aa0c13574ada0ea1c5268871096a0c1347 0x872d1e20b123404ef3be1c728b0491e2e1c457b051ef7d06452346cdca63e47bd871166e1b4269048d62e1c527b8f926f52b396a4b56da81589ab871526c159bde4f125ed1b472657ab1b52d5a3b4a914e62a746981c48d91a372987115e93c4a694b569ad1b5726 0x465209e3e459d8f915f61a8237049e7341259de87609e54d5a7953569a4125adf8760a6a1d527a420549d4d9a6b048de352d9b3a87209ac0158bc8ee11a92d783a4b568e56e7c9a04a2f393d496a048d1641257ef04967391a47254f126ae198247048d2fa3cb59a 0x46de1291928564f5e128289def4f5f15a2dc356871cd6d2d7b494b1e1265f78be0116af20a8169535f1a20c857a8b551e25cb68b46de0da2c5345a3b6af16f8bde97f1e2d2d4c684b6f11a1b5367830856e5f76bc4f51e6a3d45ac8750968157acd87611724d858c 0x8d337d6ecdab01163353d587a83104a21dc34846560da2ec57a00962f52d4b598b711650a16574ade26a0741358310d61097823004d1ec01348b0116f3e4f568b8b15aad5fbdae57a366a7fc8bd4b5f1664f79de4b571226f79de8b60da96d789c8b715ed193846 0x57dfab02356cd8b5d2325f76cd8b5d1a16e7dab57a32ae8ed9ac5356a6d4d789b4255c4e0c257883151e00479ac831162e0c24788308521093714464dd160c23788709e6909571283115e10937124b4f26a0c43788b70d5e2d73584a9e0d42359cd09167362d749c 0x979da766e79ab979da6e4e75bd861c914017cde861cd581459cd93de73a1982469355a701378cd04926f22a53499b9e6b618725687549a16e8c9b8f516321d478c87509621d7258875cd624f758d875c9a11978248748da13c684b8b54d218ecd9b53a326d4e7c9b) (l 0x4b5f1a92c485a575ea6d2d587a8b60d652958378b211a54e9dab8b611e54c796b8b612723d859c8b611aa2d857a46d64d11b2649821c55a0871268b9daf51b56394b1a1262d53684f1a26d4c6a9b08d1a355f8ecd821c9162e78bd8b9d1765e7acd57f36ad2d693b 0x4e959261c87ab4b5316e0c845a57de3795facde9fe26b11a27694b571e92d4c7a4b121660c845b4ede5aa0c8129468a4d63c469a004da323f45cd8b10da15ecd6986d4da23f45bc009173e1c234b536f1681245ab4b56de058abcf8b70daa2dc56a4b4f1e801235c 0x46961255e9dab539f6ad1a354993f96321d269a97b5e6a2d469a4b1e1a80457cd8b60e6a2d437a4a920d61d235a0916b367f8abe8b515ea2d47ac4b529e62d835a0915e6a2d84ac0095f354e7dac8b611f00259ad8b616691825378bb51f25fd8ce9bdeaf11a3846 0x8d67791b356908d6f794d5b6a46cdd290a351408deb78256ace08d5b393d684a4eda1293dab498720ead0a18454284d161c28ab4f5a12d6ebc9d4b6f0d25e79bc08e26b42359ce8708e693d9a4b08de77a4d789a870a2693d9b4a8708e2d3d8b4a8b70d29071546 0x8ba166a1a83598721e6a2e879b93fa2ad2d476a4b12a6d2b493587096682346bd4f5e12d3d794b4f1612d3b794a4f5e92e1c237a468a0dc23acde4f5f12c2357de82a09660a813508d73791b3749535e2ac2358ab08d2f3a0b21358ed5e680135bc8f211e94d7a6b 0x9bb2af4057cef97f9e316f8cbd091a3396f8ebd97f1e38057cde4acd5a23e45bc015e6f63e47ac469148c247ace4f915e12a78579395ab52c4a698708d690825478b152ad0a153487096ae4c86ab4b129651b36798b51e6c45abde004d2695faecd9fe26ba2e845a 0x539b2b61c734697ddb3a2c74ab535b26d0948274b125aa4e879d8b95af61c579a8b952762d589b8ba12752b56348bb1e34246bde08daf78469bde091eaf65fe7ab8715e6c249cde4f125e92c5a794b1651a2e847d8b95ef54c57698ad51ea2c469b97f9af42469ad 0x86c8d5c24bcef226f3be7fb8ce8bad1722eb78c8b2de6a4e89ad4f5edaa0841458ad0d695e8cad01e2f3a0b5124016f3bd2c359b8b2cd5e0b712401ef3bd2c7a4b8b9d2714d7c9b8b952362e549c53166ac249ace08d1e3d2b79354291448459ace4b1626c0125ab) (l 0x92f7a4ec5bd055e33a1b423586d09a815bdef0491a2d3d4b8a4f52de014bdef0516f3e1b5234056f3bc12bdef04d63380127de8ba12f61b836a8b14e6e2b579a8ad51e62e548c8bb16362e54bd46d1ce51b45398add1a51b45368720d6c249bde86c8d1e2eb48c 0x81c8d153a484587092694e5c8d4b5e1aa1c425986d08e93d58698770de53d486987708f21c439a4245c8e0c4178464dc961dc2574f5315c1248cf87108dd3c456986d48ea1dc45b57af5a4157cdf005337e1b426893b1eb52d7a39049eaf0147abc005173d3b457a 0x87162ad6eac9d87209a92d6a3b5ba2e752d7b39877099c1239ab870896e1dc25b86d49e14d7b680495a2e2dc56b05166f417bdef93def791a792583205e54c7859870962d2b796a86e08ea1c857986e09653d4c5a8320d5c03578f0495a721dc25a87709655d788b 0x626f381369bc00515e63e45bd8f91ef12b356904de6f0149bde052b3bd3c4a59428548e1c45ab46d20990a4523091aaf91a58294695ca507152686909a40157ac86a11a63e45ac8fa16b445acdf048e3be1a5234048d16a182257861495e0b13674285cd21c57ab 0x53a32696ebc9a049e73a4e79bd08d9fbd4e789d46d5d19195847052737a4e59ad0526b3a4e89ac46de4960a81794f1216c0178ef42520d889acef049e7792dab560626b78017bcf86dc9621b325893ad6320b1248872c95e1b32574b55ce91938264ad5cd12b4536 0x5167784579de8720d5e1c459a8b1ce695e78ad00d15f95d78ac53165e94d597a8720da92c6a3b87609aa5ed79c04966b54c576a5355da94c5a798755e6a4e579d8714a6a18523793d63391b5823871526a1c529b4ad5de52d5b398714a2d2d793a04966f26f79ae 0x95a6b04579cd876115c0239ad87611f21942364b114ec127acd4f529a402348d87522ae1a43798f515e94ecd8a87509ea1d459a87515f001478d8f515f21d457887508ee1c423b005166812458d87552312c376b 0) z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x23691578345845690125678d9abc89cd578dcdef578e2357578a369b9abd57894789678c369a48cd8ade8cef8cde69ad6abd2346458c0123247812583469578b0124589a278c24561278457824586bcd8abc124558ab58cd58bc69ab12578acd678b245723483457bcde9bcd257823478bcd478c123478bcabcd34562345578c 0x467c7acd12372789bdef134558cf345945cd78bd017828cd013645bc78cf045889bcacde28ac35784589478d278babde89bd3467346a2367469a579a0134457c1248236b0278246748ce567c48ac456b25799acd236a12352356679a78ce57cd78cd289a478b457957bc0578478e346b14571247234c1458235848bc489a69bd 0x234b0127469b689b28bc6abe258c467957de57ad125678de567e39ab247947cd089a269a356a58bd456a012858ac03469bce128c245968bd027c257c245c58ad67bd79ab23795bcd2378478a8bde125c1236347abcef23496abc9abe8bce67bc189a478f569a679b349a014834891279134634798ace458e48ef015869ac5acd 0x125b35698bef8cdf489b239a48df48bd35797bcd589c9ade567a578f258b14591348569b9bde57ac367948de0258269b457a459b016718ac8def47bc36ab257a25bc248c157c58de125978ef3bcd8abd235959cd1347579c89de289b014545ce58ef47ac245a457e489c479a468c79ac234a136728ab6acd0234014757ab1267 0x234d8aef89be2689568c49cd34ab013769be025c59ab45de69ae0126014639ad458f035614bc7bce58be379b68cd234e58ce78ad459c18bc129a59bc247a567d67ab458a036914784bcd135713561379368947ad679d479c7ade249b124c378949ad27bc567f1567357a246979ad48ab246a49ab089c459a589d058c178c237a 0x278d245d127d57bd045c567b78bf378c015708ac56ad25cd125a023626ab49bc158c367a45efadef124b248b259a145a2678258e278e9abf359b248e579b346867ad367b5abd279c245b5abc2567579d0248bcdf58df59ad345c457d237c247c078c457f46ab124668de3abd017c8adf15bc2589359a56bd127a1358459d18cd 0x27cd458d37ab67de125d5ade489d569c479dabce89ce5def034927de347c047878df56cd35ac456c012c126a48bf235c7cdf56ac568d68be5cde256a79bc69af15790345014c148c147c145c145b56bc36ad0245358925ce246cacef59ac47de46bd46ad27ce45bd69cd356b4acd69de126945ab356748ad79cd5bce249a78ac 0x12380379268a36bdabdf348b1479178b348d6abf1359679e368a2bcd458b247b468b479b136956ab235a28ce245e1456acdf4abd37ac139a) z z z z z z z)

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


private def initPktList : List Nat := [0x6789, 0x678a]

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
  bindOpt (addLit s (tri 4 5 6) true) fun s =>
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
(n (l 0xf10bac615048e01d97a 0x46147000c1996514e05cb1a33 0xa401a0106605c1e2388c229c68183 0x6329337251c148d1 0x1185c7a3306a7bc4c82701e00dc3191 0x985c47264c14805 0x3584727ec419d2 0x182747264c6e0a5) (l 0xa43041000d88a47200cfdc6132629c68387 0xfda3905204c158a78c200ca39b9 0x11840d9902c80ec1e00332629d339d3 0x4613208e40c8270066e0c99fb14ee180d8d0 0x3ac14ad64d09f03707b52d38e 0x970353d8b0453b8a47a7bc1e05b3e004c0182b11518500b8f 0x38e00674c1380f 0x1b8e3d4281305200d660a5) (l 0x8a268e1a1e03c58c6e15c83b 0x525c3acc8c20a4470dd 0xfd8290268e45382b28e00cc8461 0x28e04c538034720ac14991 0x230c440760cd1da013fc2785381770c06c0203c0066e1aa9b3 0x11849a9b834051d428a503203884033 0x32d755503333429c2ca3d14b18405935 0x11841e1b80060a4098a728e0acfd38e) (l 0x4706007800e30b8f47a03c1aa00 0xfd0034720f1c780804e6e0538138c20aca380f 0x1d671e4d009c6128e0a5498d1 0xf903c14e4d23080371e4641d81b 0x11861538f5a00ec1e23900664cb99d2 0x138c251c01a3914e0a41e02b 0x98d300629d6a03d 0x9ae3c018a18c20ec1e1f2) (l 0x2121925811848a8a0 0x9a3900a64c53829 0x43e2100582804633d1e947 0xa0538a4 0x230b8f4020a4329b90060acfe9d7 0x8547c026803077184b9b83 0x6e5c78298c200c32a00 0xe345d97a8c28045e422) (l 0x633c411c7b9602012f40385203c472134bf1b9007185b72d0 0x8c2e3cff80307a04ce9ad1 0x144f10bd20109a5f8520ec01c0a49a0833dc8e4dcb8f00718402013 0x2309b907a00d68238 0x1b90071841ead0 0x8c200cdc83d 0x1d8264a30590cb18401a38 0x46171e1648d9e814023d691463c800dc5035) (l 0x4e38f5a4518f70a400c3b0f20a00107b0f41b90071851c828 0x4026e3cdc803403184502d1 0x280dcb8f8c28e5008133dc00c02029 0x8d8c45800991cad03dc280dca018c200cf42ab 0xe3ca30a04726e4018138c2804021ee 0x134dc9fd402b0053abd007184141b2 0x3df089682c0074b184ca010105191c8031411856600e 0x20e18228ce315e17f) (l 0x3c018ec47213453993 0x1a99301e00d1c8a7 0x461026e3cdc80340228002239 0x117d1c04d007184c0b8b 0x4614026e41a94747000cfd826 0x230b8f5268e00686402608c0280328e6e4a0828 0x2680401b8f141184dca38 0x3cdc86547246c02946140e3c47c61006805558a4))
(n (l 0x19347200c2a009 0x230b8f1d829c268030ca8055d809 0x98a08c2804a300371e6e407865 0x28c00cdcc61472805c78a0 0x2cc88ab40c98a128c6e56546147280401804 0x1115682ca5982851caab4026e4a30033266d630813 0x11c85100a64c458a7 0x4026e5c794647200e30993) (l 0x19228c6e5600a18c280401aaa 0x64850b8f4726e46983c8c280555812 0x15588f05013100c6110429d5eb8d 0x1200340229c048de 0x4028e4dc80328d185c7805 0x987dd00ac01a66e40980303f184c90a6 0x1270c806801c5f3fa23da1833 0x472e3cdca0100651a3080e) (l 0x6e51ca0100651a30b8f 0x3726cd1c80340251a3080f 0xe387614659a6cc139d7 0xdca390b4e38fd812 0x3402b4c2a009 0x4784d006805698a7 0x461784e3863a8501e6e4040a036400d3835d 0x2015a600c07827) (l 0x100a39007184a31b9 0x6e007c6140200ca32d3 0x1185c7ad018e89c2f8820c6084079b8006804cf2ab 0xdc35b14a00c079468c280453021 0x314a80404c25 0x52b8f0ac89c01c61370804a3009 0x46171eb4007aab31c6e0fd84d00680453acb 0x5f44ee3c6d0650b66e013a01557184cf04c) (l 0x168dc142 0x46171ed6d652bf04e3b0dc20114aaac532c7 0xa3201007184dc38f 0x2309b855602001b8e04e80453028 0x8c20ec4ca74096e18d9b5d 0x1e22273186e0eb38e3d0038f1ad2 0x461788e38f51e83ac805390a001c67c4194531850c9a2270066e0feb86 0x38e37064052005024804108a15a2298f1b5c) (l 0x8c203900aab286e38dc0a6 0x8c2d74a4ad301c804470a5 0x23080e4028f51d8a746ab4cdc00317850d2b9d6 0x11e8645826d414925 0x23080e13206c520a70068e5c72853708040cad2 0x230aab71c80407003 0x118568b8e004a15ae9b9 0xa28a56e806e221466ba80445c5d) (l 0x118453b5d5a680412828 0x1ae8025a6806308a0 0x1180f317a3726bc328bc0263f44f19d004b4cd0829 0x80569802 0x36609d5f1e81400a0041a0 0x5a680414460 0x230803472805c7146 0x80569828) (l 0x169a01 0x230b8f714510711033e400c4581b 0x47b18569829006038dcb8f 0x1ad9b271c6e6222d4 0x7140111ea7a07813007119034190fb172 0x19b98c2b4ca3029 0x2309b25a623cdc9fd 0x8c2e1d1a9fc0100d16a84418e00c0d8c2))
(n (l 0x461048a9c479b470e00c32009 0x8c26e56980301e518d938e 0x5380340203dd6425 0x3522a9f9c5082 0x1185d638f0528f45e01b11ca105380f4fc00cd9147 0x1bce1c07b8f8c200d3f064 0x29c3106571f184f9023 0x3c32b8f8c200cdc146) (l 0x230b8f3f434ca393224c00c0d009 0x991155ac7e81a882 0x23c9923d0ca51dc780f8c200d00061 0x3e4e3c538658c200c04821 0x2646c8329fa08818053b8f8c200c67082 0x1bce1c07b8f8c200d3f1b8 0x372e3c538658c200ca3201 0x32b8f372378c611b0883a8a30a78c200cc0082) (l 0x1438f236298079b9007184a31fa 0xe1dc78038c203d3f0de 0x195c79b806a46c53a018c200c3001b 0x28e29cfd80371f184dc00f 0x1fb71e8f41386428e1101a1fd8c202001828 0x6e0071fd28e1902238f8c200cfd834 0x311b8402e3cfe94706a23a308cf 0x7f4680ec3781882b81e) (l 0x1185c7b8a598804d90180c42841e83503e048a1926 0x46171e4d008ac12921881d9b219c0a5008a771400c09acc 0xdc1473f60a453b8f8c200d60b8a 0x1b83f60a4539478c2e3c01ac1 0x1c6a0114f1851c861 0x46171e51cdc8990520e91983514e00cc99ef 0xe29c7a018c200cdc946 0x88190310d1402e3c5388e007184679b8) (l 0x268043038f00718453829 0x50e3c53a01007184dc946 0x1403c026e3c539b9007185008cf 0xe3d0081300718453860 0x118409a0100629dc7828 0x10080302718453b8f 0x538ce01e00d1c993 0x340318453813) (l 0x1c714740229c091b8 0x6e3c09239403184b41b9 0x14e00e30a01 0xe296821127c7b0a40270067c80f90f 0x461006e3c539b9 0x1438f00718413947 0x14c8f510a00 0x3dcb0552ad0) (l 0x2393200f425abc 0xe30b8f 0x138c200c4ca01 0x52b6f5a6164f80038c206cb89fd 0x2816ded7569acd1427f4dc1f055616452c6100633c0401b 0x230b5d5a20691ea3b46a800190a5370021558590260a42d08a 0x1a66c868c6128e0a5acaab 0xdc0138c200c1e029) (l 0x23d0ca524308df 0x4615a60351e93350249c1088d 0x11861eb875ae0846680d54633d1a90f02651cb8932 0xb5c41b8b007184b880f 0x2001a2112308130060a0dc2aa 0x23087e4a0aac220de14e00c9f820 0x6370e29c220138c200c42a7b 0x1c3aab18c038538cf00650c32833))
(n (l 0x14a180c5566e05aa7a 0x138c200c1e1b8 0x3f8b4c142d10266e407044007185538df 0x7184b81b9 0x4616ba37810a001b4344a481255616c01a85 0x230b875a28ec090d146a18432075 0x8c20d414a0037014d5c8de55600ccd012 0xa66e001aaa8c20a407013) (l 0x6e014803555184090a6 0x8c2aa86883d 0xb84610060a4070de 0x7184dc00f 0x5ae49d1ea353405cc0287454e33c148a728e34486061 0x14b1854085b 0x118401970 0x118401aab) (l 0x51c9806034001445018 0x1184018a7 0x1c61 0x70e298688535825d51a83d 0xd30f6aac6810514ce3401b6e 0xb4832aab02400c990a0 0x34d1a0031a2298092ab 0x2400c53146) (l 0x2429801804 0x38b1428dcc984b 0x48018a6 0x71eb4cfe01f46a0d402971 0x1c783d0c4e34538644000140d2c1 0x88a0f43120003e34c5e8a771a014fe2b9 0x1c781a71a8005381207a01450b8b 0x1c69fc28c0f43101e) (l 0x38d10c7f43d0502d046445060400048d19b3 0x460232345c6a0014e048b981e 0x57e8edc6864400048300de 0xe3d69a3703e638149190c8014309b3 0x38f5a6aec3223d4765ccd00055720480f9fc 0x46003cb055c9730527f2099b9 0x23014947a6809a01e0c20495c8df 0x29d00c600c2048dc947) (l 0x8c0804dc96500a28c0f80828c37cc9949 0x2302012326e51e0a114e0480c948 0x4027f48c9b3372048a4992 0x8c014cb9ac1402e1c520a3 0x1180471b840204893ac0 0xc09005 0x1c8de3460102638d14e049558d1 0x38f1a608468045) (l 0xc40f4d18d1 0x83f4108031a0185130a717a57dc5b8c 0x1812 0x3100419eb5c5086146a00c6c223 0x1095c3a353f88ec688a100833d5f8610c400ca4ad7 0x110612b8557eae55523b44e7f11180437029c678610c400c1e029 0x4255a6afc020a7554518308d137000d5c862 0x3020) (l 0x38d634510109490342946292a43800cce00f 0x188dc144 0x47603d699a3292b04308620ca00dc6b20 0x1095698621a25185386137000c02028 0x10956986214e010308d128c00cdc170 0x67e1281a47600c730bd 0x385640194a49a3476b0401ad30c2188b880f 0x38f0c2524a30df))
(n (l 0x1106f06314e00c12201 0x3c319490880786f14614e00d069a2 0x308d114e00cdc146 0x6314e00c22321 0x294538d347a184318445a600ca3805 0x68cc800d14546e5d4970c414a34d8d1260060a041ad7 0x47a184538d128e00c31ad3 0x38f3ec18441127) (l 0xb590fa3d2487e86708303eb505380328e498139a0 0x106c80fd00828e00c31126 0x4501b23200c1d9b3 0x19012728e7e83008347a02001ac0 0xa38cf0068f404033 0x22fad306487c2208554400d5c9f7 0x6384b895237006514260283028715fb8d 0x8983006264020cfd008006b4ca38cf) (l 0x151b8532feae8061f6 0x3123b0c87f06e028 0x623f40210006028e00c41b20 0x31d14e2380402719cb05699470c000c99033 0x23969ac10c26c89382919c00d8babe 0x1698ce04e00ca3b1d 0x31c47a20c149fa3ec3389302728e00c870a7 0x13ad328e00c67061) (l 0x10188302d328e00d90083 0x2d328e00c67027 0x18ea3d00715c0488f 0x671470c000c132d3 0x14719c00c30026 0x11c82971a2646714714e00cb238a 0x53a0104e00db780f 0xd01327fc138a700606d42b87) (l 0x2bf556504f79e134209c4c83503600d4180f 0xe3d009d3050014301d6 0x3875a40ec2c86004e00c682bf 0x11e92771a8045385d 0x1c6b8b0787491e83b40200c19b6e 0x71646c1e03b3fa00ce981b 0x618067147 0x14e518450ce00680468858) (l 0x30c033952a01 0x222b8d01c80050aa528c3446706400606ceb2be 0xec0b25205288a 0xd158203841a3b1168015c8a7006165c281b 0x582ae5001fc3f423cda12504e110190640b200c5d9b9 0xb04fd23b4007f02206403409c2c88f006ae4a3060 0xb04dca003f809c478cf14a1115c8590c800c5d876 0x1608a73f48011d8d108809ca31fc57200cba865) (l 0x11e88304e020fd0d128e00c53865 0x160a003f87e03214614e238148211a200cb9061 0x538a51a600c8d83d 0x1002c114eae42c80357eaec070a5 0x5a68f40402714800cd0147 0xb04fe00306a06d10148 0x2bb57e1655c8a758200e2e200 0x5245281a0b200d5c860) (l 0x51c2d0a6 0x1645281a57200c30947 0xc25245285957200ca30a7 0x5903400d5c8a5 0x14e2900706157200c3eac0 0xa430ac114e00c68201 0x308a714800d60947 0x1a57200c2c8a7))
(n (l 0x61655c81a 0x2b940000c0d8a6 0xe5820a453ab940000d5fb8d 0x8aee2569abb064834bf82957200c5d88f 0xb4d1a80f11c00cfd171 0x53a00006ae4a3029 0x2cd5821d8d881a44e00cdc009 0x53a0057200ca308e) (l 0x70ab4cfe06001eae42206503600c1a008 0x6401951a97501200c6f2d7 0x781a08852032ab914e00d5da3c 0x345201a82128c29c75082 0xfe38f28c194a48df 0x38d6de23d1e05806433c0414856e0a18e827 0x20014e00d5c946 0x5a61951ea37576024539473e000c9801a) (l 0x5a61841722628e7ec1e00f14e00cdc1a0 0x33d1e94705c00d60809 0x1c7a3d5a606807082 0x2d344c8f45394758200c0d80e 0x629d002b9 0x71a8f4538d301629467ad328e00dc5809 0xc48000780828e00c301fa 0x28e00c0dad3) (l 0x2d228e00c0c809 0x14747a06c0180f 0xca381b 0x38d6385bcfd31a44c0d4328ce1a65145280f0060a18b2c1 0xd923d3f40d42c2c0 0xca380f 0xe3cf804d5a451c21aab 0x51c018ce) (l 0x51c018a6 0x28e00c30a00 0x51c01861 0x1fd1a251cb4829 0x1947 0x88a29c31844006b4c429f7 0x221948716c81603d647a3886f0a104e31c2c82814a00d481f6 0x5380347a0a068a00) (l 0x22f803702631529fb04e0a0d9917 0x11e8cf0060a053ac0 0x222b8757eae46f8343ae8ec07a010c800c0d9a3 0x35d59a89c3205a11c00ca49a2 0x2800633d1e8a7 0x308210be5d46788f010afd00ac104c00c3e81b 0x370084618a0 0x532c140200cba809) (l 0x5009c5305b47a00cdca01 0x47a00c67828 0x1b71a3402294679b90068f42cb62 0x1b72c057c168679b947a00c2c0dc 0x239c6abd47a0a48c9b3 0x1b947a00c678a5 0x1b90068f452200 0x8ed600ec01033c2d8a740200c5db6f) (l 0x40200c6c0bd 0xec5808ed008bc0b633c0700814e00dc5942 0x339008a771a00c5236e 0x9ca4a2771eb04470dd 0xa70068f50080e 0x68f5008a7 0x40200d1e80f 0x531b34728042c8a5))
(n (l 0x47a00d008ce 0x2000062982cab9 0x1a3d 0x46db746011e7b15e2ab 0x20101e7f4018a4 0x1200db7238 0x20101e00cfe8a6 0xa501200d1c993) (l 0x6484200f11c00c29917 0x301e804feb6e 0x1e00d009fd 0x40200cc9809 0xaa86380d3268e4108a4 0xc07a01 0x1e1600195d 0xb4d55aa52b85248d91606a378068b514e00c2c0cf) (l 0xc702601029c5282101e00cfe149 0x7f0c714804c29c108a501e00c6f8ce 0x16988f0a40240582804c00c46864 0x5a61484780904000c328df 0x180f 0x459b7a3b33a2cc538cf0ca00e2f8c6 0x67abe00619441ad3 0x3d28e4b499f05064c3198e6dc00cfd885) (l 0x16905b0508e4318cf32600c47a3a 0x8f00619467abe 0x71a09c329b357e378c911b 0x6511e00c6f0cf 0x1181ba238 0xa001993 0xdf71ee356000e36689d5e9460506e62faaa 0x71e6746780e0c0b351d833) (l 0x8be16955a3730223c320a724e00dc28ce 0x5000c3245f 0x32400c53865 0x1828 0xc67064 0xc6708f 0x18ce 0xdbd1b9711be3982611600638832061) (l 0xb988b57e00c1d81b 0xa71c400cf183d 0x11ba0011c00cc92bf 0x31e89c6fa32 0x1008a531e5fcfd91714e00c6e81b 0x471a342200c53858 0xe0267f4dc9b30521640d18f14e45dc6a39 0x29c2c83c11c00cd1a01) (l 0x2be14e00c4701b 0x8c0f498e3164788dcfe1f63ac180d19682c8518c300407803831117 0x1abe 0xcc7117 0xc50865 0x3 0x37db916503718116a38 0x45d00b8d14e06cd980e) (l 0x22f82936645dba964 0x8437202467947 0x23080771a578529694668e017864 0x644660d0089693268e42b0ce 0x19371a8e44215e01318467947 0x56ce34c9a39050578321fb013184c7aab 0x6cc0d8a722e805c6c61 0xc0aaa0c0804dc8a7012dd4c9865))
(n (l 0x20101229d7b36f 0xd8a771a8048b9b3 0x1b224e19053b8d40209c0d969 0x54e0a0fe9278c2e341298e 0x118500809472e3452829 0x3fa8e40d8344020251e8648c2e35198a5 0x2111e80957ae34da923 0x928e19091024) (l 0x5100e80452c4304aaf5b49d7 0x364e363038a 0xa70366c804834402e348c864 0x71a1595ea3d012211551b9 0x1b40229c8bb8d 0x2925bdc638734075c058df0361480488428c8062fc60 0x2814e025c5a3d402e300d824 0x140090c88f4fe835) (l 0xb044223d28e094140cf 0x1185c7b8a2d0804eb16212e6e4e802f28e025428a7 0x230b8f70c5244b9b93228c5660a70120bc31065 0x201012211c6147 0x2b1d601289ca01b8 0x211008098c2e3dc61d6 0x1185c7aab0400256806103664dc42cb 0x21004b8f719185008a6) (l 0x211c7c61402025c61b8 0x2308097188044238f 0x169146012e305e38e 0x460826e3c750da40289c048cd36433d5c88437006d652ab 0x29dc3c3d1b802412a85 0x47ae305381b012805c5824 0xae43022740202467949108a10538a4 0x3695c8095088041a006) (l 0x508371008cd572134529d0 0x71ee1d428090be23cba8343faae4eb825 0x38f70eae4fe9d72ea0246688f036090a28a4 0x9108e3100aca 0x165ab95827ed00b8c012519c3a85 0x9402e30420a7 0x402e3042009 0x1c6084508804128a6) (l 0x3502255dc628414880430460 0x4238c14e805420a4 0x2d2ab0c006c67835598a561e88e 0x461036e3c67a013fa7ec1ac3d14aaac4704c 0x1fd0c8169c7aab8c209c1288f 0x2744e2104701a 0x623fa80467b8f11d1841a947 0x4610163f49a38c0ca34c0d91b402a105a8ce) (l 0x71ee308d81b1faaec3299201680445ac0 0x402211c6284 0x46171e74d428cf0220d45e2ab0ca804689b8 0x1184420cf71e805c608f 0x1c638f19e80442461 0x4cdc0a150a34e300a6 0x15fb8f3700d5428cf8c08045381b 0xcdc7ac12ae3385a835286a163020157eacc0d8a7) (l 0x38c71e80442460 0x7638f036b48328ce04f184a30a0 0x804a338f19d1840d865 0x1185c7aab3fa0441384d402338688a1 0x2816034714eb307eb8c 0x14671f18467201 0x29c0db8f8c27d032061 0x8c2e3ca30ce)))
open T8 in private def ml1 : T8 := (n
(n (l 0x35a025001498c2e3ca323d 0x195c78a728d18404a01 0xb882071e06deb2000b40a00486528d184f71ac 0x12169001468c2e3cd6a3d 0x1c781b14f184a3065 0x3628500a278c2e3ca4acd 0x2504e191c7a0114f1855588f 0x8e4feb8d0371844708b) (l 0x380940229db71fa 0x1185c79f405033c04abb466190c61a1 0xa771e51a3081b 0x71e51a308a7 0x30466a273ec6e0088ae 0x11eb8f28d185001b8 0x71f184a3200 0x89dc78d3036804532c047318467829) (l 0x5802991ca0109b1848d8a1 0x230c5d5806751ca0103631c8a8440122811d85b 0x20144e18c0d8c714019422144013184a41b2 0x230b8f71ad68102010c206cc9809556294628c2 0x230b8f28828063a39402639c504423616c0d813012b00c9b8d 0x38f28d1840d948 0x1c79460371840485b 0x71e51a3081b) (l 0x1185c7946 0x3d28e804508295a1184dc0a6 0x461554805c781a 0x100b8f053185550a6 0x147718804fd809 0x368f4fb9be 0x230b8f052805551b8 0x230ad04023384c8a73260a42d809) (l 0x230b8f470804eb0a50125fc53835 0x14c6171e805550a0 0x7f50094903718450b8b 0x46171e80555029 0x8c2e3d55201 0xe3e30a00 0x1185c78a6 0x71f184501b9) (l 0x1c7c61 0x1c7ac10c80cc6715716a0d5598a757e804300d0 0x3396bb8f05251d068d1 0x6171e1900da22 0x14edbc45a01 0x53864582e340d861 0x38f282e345a82914e51c682c1 0x4416aed61498993020a5c4a39) (l 0xa7052e3ca3808 0x38f14e51c14b8d 0xe3c46b6f5827f01a0cf3e0e1d132b928e0a03002e 0x33451c6880a06a024a092c 0xe3d6992706203c4785f06a09492a23 0x2858251c1a8cf 0x71e29ca3b8c 0x38d05009c07ac1) (l 0x3528ee3c53927 0x14ee3ca3835 0x5808f4fd00714e19487072 0x576e340598c05e15a2b96f 0xe3c53947 0x2228843f4604a408f04ae34be052 0x1c698c57e024d9917 0x486471a0a100025))
(n (l 0x9050e3432201 0xe356988d4668dcd9aab01633d1d01b012454be884 0x38d5a637d1b8cd22a5180598e19e1682901b05002519a3a 0x71a0a032009 0x13824 0x466b4c138283023f46f94671a8dc4780b 0x23757e168c0827050e34fb31c 0x19eaf876a3c04e37c0d8a506a8063023b) (l 0x1901438d 0xfe02801e09cdca3d 0x28c0d4d1b8d47ab4d1d9b9 0x2be050519c6827 0x1c68cf4027f4a308f57c0a076192 0x22fb89578aa8101b9016200529933fa06caf18e 0x8bf10dc6b8957c135009930c218d550ec3fa23c0d9b901e0a0679a0 0x978517d1bb75) (l 0x71a6015588f3fa46cbfb66 0x98beb49e136f 0xc771adbd5f2bd54899cfb06131c6488dc5f0108ec0d9b3 0x5181aad3372e34d1a3d 0x1c7ad304c1111d8a5012af867835 0x50e35699fc57c024a345e 0x6dc6ad331c7f00494601a0a22fa3a 0x632d3476028ce8a771e194038b5) (l 0x45f71ae25698cd4760d02d01114e23c300090caaf8dc980 0x1338d5a623c04abe4760a22faab 0x22bb8d0128ed69abe28c0a0a48a6 0x2828ce3447abe 0x1941408e 0x5807e8fb0e43640d4820dd 0xe3569a6747a10c0898816a390d71b9 0x14606ae34d90a0) (l 0xe34539b357e46c0d861 0x50e351d808 0xafc0486571a29c22035 0xafc1400971a29d1e9fb 0x22bc4371ee2d6986157e8f40385a1ba2f1600093f40a00d9ad 0x15fa3971a0a0048a7 0x64315c639b8036110500a4 0x8aee35908a657e7ec8d80958023c63821) (l 0x1a6e3c32947 0x1c6828 0x6e00971aafe2b8a5 0x57ee34049b8 0xe355f809 0xc40e42ea37cfb03d 0x8ae6895fa002eae34d90de 0x22bb201beafc45971364e34fe01b) (l 0x11b9f60c80a42d01a 0x364e34a30ce 0xe355fc57 0xe355f9b2 0x5a8620698e63660a4fb01a 0xafdc6a00 0x1c6abf 0x3c46dc5011b84d28e0a5a3a34) (l 0x1169c69474021945204d366db85001b 0x14771e8dd00c5714c6ccf801a 0x1b314c805c6947 0x71a6cd008a6 0x1e1b3402e362f81a 0x3c0986ccc90a4 0x71a804d984c 0x4026cdc681a))
(n (l 0x117cdc91671a29c0d9d10228055e98f 0x1b71b928c18053829402459ba45e 0x45f3a2db95e9b3402e34752a5 0x71a804d98a1 0x1405188b2aa 0xa7052805b7809 0x805c69b3 0x1c6a01) (l 0x1c6947 0x1c68a6 0xe34c503d0084601c84c 0xe34d981a 0x71a6cc8a834 0xe34d984c 0xe34d9834 0x6cdc69a1) (l 0x302cd4768004405919ee3c1999d 0x38d 0x8840001c4314605e2f0089d00b4e3ccd0dc 0xd92d38c2224dc9fd 0x11aa001100d06d006 0x4760a453834 0x1001190b2220fb221 0x1460c88ec1a8a7370b4c4438f) (l 0x2215f81a 0x5229d1d888 0x41371e5195f93419e524688a706a0a445ad2 0xdbd60c818630b8b 0x1a028e4d05080414e0a56b92f 0xd8a73728f432061 0xd4dc88940018230b5c 0x3014606a8f4dcb46) (l 0x373185699f7 0x8ec148a7 0xb040823b14ce3d1a9b9 0xf838f3d21955f8d2 0x4600200a51d81a 0x14d6b1b814d1801e946 0x8c20a4531b9 0x11d829) (l 0x23a 0xe3cdc0a6 0x1c78a719e525c3ad2 0xe3cdc064 0x370e3c0d835 0x655a6e3c53843 0x6c9a076 0x2d45a68d46300a37033c1a0a744e194fd084) (l 0x11380a71e6e042970 0x44e6e1c7860 0x68c66ad70c00d1c28a50cae3c059fa 0x1c79b8 0x38f0127e96a971 0x38f 0x6b6b5569807292518050da04a1902c222 0x7a402c12b8b) (l 0x38759a094da12501421553807 0x2d34fe5bc0d927100024b89b9 0x284a481b016b4c479fd 0xb4cc085a06a09c93948 0xb04768273400d555947 0x169864 0x1b780b3e01805a0840ca02559957 0x335429fc1bc29c0da4c))
(n (l 0x1455a2379558a719a23c048800c09fca0b87 0x6de3341a0a534602d3f881 0x801552d6 0x1ee14e0241a006 0x169949 0x539b2372195adb86 0x71445c31080012a00329fa 0) z z z z z z z)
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
(n (l 0x50b352c165445a2466245e9fd7a8780096adf286c7499c41f0418084cdb2c7aef3ecc430ab680c094ef0e015018859a960540314452245685029659210b6b700c7855db260f8570b19c0328752932e8042639e19227610855b85599444fc9265092e3d0049118b14155c0999084c90f90206094408003161f0486ca2211583a 0x87b04918809d917bc21056321c9fd6c7ea0b3188e567162b1c04a4ce5c76679863b80de0585c2c690fd1c06588592e21352e2160b08b39fd7a822f6f00e4d8465c1c7b22d055f166a582ca9b3fd8dc6fc2513ff940e210759804123e18e4b46e9080aeb2e82b0dd9b358abf2664962bae41099b0c80701940ca804a10cc8026 0xdd29d00acf7320990709cf304e2e11a88c58164b00ad92815a6159ea0501a335002d2e03802da04fa642c380b1b35f2283142b2c296b717c1787f015ac12ee7e3485e8d305a4159c0300cf80cd80cba1550a2cc02c2032660e80539c30cb951032459a0294b0009cbb388e10830cde7098f8acfc2c0471eb7328004a80c43165 0xd0dda7f8030a200cfd30f26158c628fe5884ef315d0088c049f959d0fe1615bc5128349116e3fcb301704001c963a11164b262dcb30ae00d493a41198292c0c9903b3015bc512834b721a38de20785c960062a09235c2c033c0ae141e424c52f321c85f05e01a05419fc03b2b380660a80c40a831100cd66115d140025191e48 0x99ae1643b057415cc2dabc8d317a068806265816a8549428595e4698cd6bd07606083352f0360ad30acf01a35e469939af46a185a50f944021e0585c2c0d02800cf18c5170cb8cfe56d317a0ad76148e2350410066c067c065d0aa85166003261610648b0081e210d9c9a18e14508852cb24216e7e2dc49d64ce490a4b02b8c 0x175b50383359d80483b026140bd12f0930d9b505c41c1fc12702c12099b84c501189cae60008781d9868033c25d8480a828b804f42443a3e2ac522fc1eb00cc8105de434d8dc6f10bf5fac04ce6fe0b4509e168780086f13c0b0b0d007ae454fcc3125085b4cd6761020f01d813025d860a5e6259261b00c708978488d21c425 0xd9930b24ae21424e852e83543a5b8a1ed403d07004893acd85815c05770056570ade288056540420a3e266e607679602e1e4247615d008961e5718312c5c4fe36a268c0b0e00908c4e560d6f0050204c35618b6c7228764bc8009205c5432bd8f1978da81c01204c8c91984bb8cb58dd2c0c74cb28840c35430902618b6c722a 0xb2ea0a1bfcb3944a8554680336a053b5cc000c0cfa11790f280541f03104019866b3804528657208a065424863cc133cd66450d5c4a65aa2397a7618583526711664d401217810ed4a210b083247102bf96650c03838beb727e51082bd8585c8a247e15960c90628e20a5885b097681e1c8e6724f268361061536a508838024c) (l 0xb859d9b80809d86283672c825d8547782ba50c630cd61487af104019ffe59848019ccac1300a6c86d058f01ab37ea8a4030a2169b034e2f0162dd9c307cc04080028b3ace049ad088f4161c310962086f91c85f0a9af592472ce904525b7a82c39533315d629e1e856fb9544c28142b6d0d285101970adb018b303758b485d45 0x938587201a4a68302cb8406dc858482a91410f4406bda961d7c3682c980d785e59d1065004400d00238ec8cd8aeb12e02e92ef86dcc8cf61208901988c15d70102a1903a1cf40242c5811d8e3b233745215c615d695926999c85f0a9834a00e9615373507d7c51681a05c041335830e030445c6b3a869208cb8d43d2c222c266 0xa8fd6c81a4550d8c3231813b149445ac92018867ff848320e966db925826b70575b9742b9c166c2c2029438b974196e620229a82d4a62220ea80d0b21c0122cc8094270e21f5bf58a018ea80060184d337f8398c6a985406833f86858cea124b1c44985ba5a554c6410e1fe000035428788296be01a00c38985218cfff3a8200 0x2232e53581485850c2884798c0912d763e038605867b72b2f199bc0858747f328961c854e236a01b3e3bd1cc24a5024f513fa9f98426a0e563e0503c00d82c2a6ba213f83cf95c603a1f0d50c2409862f8f6c01b3056b50083804c2817a0930bfdc4709764cbb359e4380a00481b166404aa092f0314c9076003e493d09afc0 0x7280f83881b08354b7498e1744cc03280e1a025406218140881b112382a8d417fada87622415e6a31384b6c67cf6006dc2016c597034d965c6c1cd72c18f1d9b61c15462cf8d53d873483605eed9639bbcacd6c5971c4fcf00984fc2f114b5a441010220d067f15de39b6494c48153a90b565b6d337110e1903fc0c8a4a24900 0x7dcfa2f82a21e4679e4952e750540406503544d0130088dbf3885edde609048736835d84bbccf0394da372bd01b1848108061fe0a48b8e2a30da324ae54d82c124170ee1500c511480941c0b842b9c8921c546270907404b6e2252b3d10870f3da366130341267aa3b0023084e569178001c2543a9a451c9803807eb027631a6 0xd92004b6af00a5485abf6b10e361945bd438710398264d0240af70bea1e4166c1c02802692b5ad638ee3ac3a0e3b0b4e4ad618b1ad023a6070cf163978600215d61319ac54190719011e2bec226eac3c8037ea3d0af775817d04c8782a3ac0268be010e496ced6168cb72aa806edcea990fd0d2cca05426809886050a2f51016 0x251c2aa25496005a3100a495085c5522858381317d0053ad6f5482717c5f4c56b8a1cf26ca2041b0321d823f4113756154f99099e06180d2c030983d6498c2428f4c56497c1821f5896b52e810b030af305ab02c3d96e07090c445da246ce8c427f8a80b56160660c160cc15fe30b2f87b2021d9475c0e82f17049412c41f044) (l 0x92e89526b13409ed745b162c4c4035ac8bfd08aa7a85ae292802880a520a840b0f2e282d79802c0551f97421a4d0549985178f8c4952495d71616650072c26ec03717c933a94473ed735d0a71d6800d902772104030e42d8d7241183af320302de8261a5d50a4d7b4038e71d680c490f817d4fea8f42c2c168c06fc110a8c029 0x43148e67fb80613175e367b801009cc6118b1b55c725635a040c1288162e71901884510167dcda2f8056f20f67e75069b48842312cec6289d3098a56952a8f3689a0845ce1e1261804f7b4b081cf24b506e8041ea932c13d8f9f5f1731846010737e8f200389a0376120baa819d6397549a10d24b1241530955521d51026098 0x893ba86127317cdabc55560a5d748a965a2048027b46b0b6e79033bb968d344e3374d72c03ab02f154f48b289f9d47b39d8080130f549961800c0f59ffe017e9551e46c5ae88482eab9b53209a08424c827580b6640849bc49ac166ce522f8952600081ac7468134e02954501fa02891ac20265a458867602609ff540d28d605 0xa4433dd05c72ec82e18782040386889074250e1e00aac5d05bf4429026358b2b55cdd0811c942c9c2c8c337803e91312cf74e98ceee620e00904805bb014978e3003bd049940108c03a34fd1c0014e910248184a0c2c7c95ac5905073102ab1ac782042d0070cd60b8d8748196813ae84365f46893f994250321f9845bec93d 0x5128f5f88f113a3abbf15702e5b74031e00f928b1eeb195132e950481815ecd10cb0304e609810e46ef781b41788d61d0066ec0580007e1688e912add14c27114488161c43a029b04b6e0af6b8d8891a40c5c438de053184218081cc027fb9f0922cf549974426308f745309c451220180b3b04468d346abe8bbaf6b870e200a 0x183330536276dd300ef3d00d2236040aa001ec8075c2cbd4302eb8be2e4c691b43d12f08b95a21d30c02ccce6a03a65d11b4f682cdc2f28a758810130ec011ff57142b407d226830a0cd4103e5235b800e8023dc0263d65a002e338b3339a9744074c4d00e7860448a0d1ed16074cb12f707bc3b0174d4302e78f454ca165e88 0x396c822f4894ba934e3aea15842efa9b54da021d2a40801a2f2b9e4076c0100ddaaa01bb554a4d01c76269c75a1154f25264cc4dd820719011e417000d00a5269c7589a120baaf68c100f5452a238cb420bc15f6e9d300580af1547e7106bb20944f3211bfb4b518290fdf34b031b185db0261aa3e00a7d3496f44d303b6beb0 0x1cc4b90b4302e80868c73512748a06bb4845781eb129b09fba750bca7101e7300551cfb469c54ba95f00164e400f1baa4c000868c8a5414ac8097b9cb1b5b19748145bb0a0f20d6206008c5a18e625c84801df454ba940b28a502eaa2010c510b3f05e302c88ed9348c8076c5cec840245e56c6010731676b0a5480206422cd6) (l 0x385e124f85b91a330c9a1940310f20a004435436310c03208098c4ca13404c0211c1d0c4ca13404c1005428bcf850f036ddb5de799e06f5647ec6300e43aa01971d456b40348d1914a8281c2650b0393a1007ac97ad18e6a3f152281ae9c4096157690867568d8f3ed066699862a42d1db18182e9752be002c8ea3e60378045e 0x57801169603deb503121aba7d26483f58e7aab00904847c62b991d7217d43c10cf3f720078cc03aa54f2d20e725815615e414ac8097ac4ac0063f2c23aa1b184413218061c22c4312b5097a243641fac0e1328e4fad5f029c5d3aa101c273d02cbd61064a7d4212f56a090d8c4bac431051fead050363f72eb0066098075602f 0x6230408e8a144e41b6b030f570f2a86c6610c121886540e01c403804a52017ac700a81c42d9018129483a080fd8fe44aac2d4ce400812a712a301f71768427609d051721947f2970913f51c6498a5fd7a6cb36071169ea3d38be7c21b1198240cb8795920a315886180b601f35180e03f01654e2eb57c0eb174e8394c03482c0 0xaf3868d8056b124b93651bb0d872337c9a8cc32c960d87151800bd62d8542035202d5c730c009006145ca8c01c4b942814b5b916a0e02433664c3807515c025e0403a42114b850216d6e25cbaa0100e90701219b3261c05706508202609f923b321c90d9061d20201c0482cc80958e2389eb02bf3a37d98068980df896293cdd 0xfd2134aa78f81336898b5e5424e0370d0063910809820149f0747c20a9198659940400101bfe24cc028be2b5817bc9723992101845800e0c67031c5d5008074838024223574fa0a147a169603fe571cbadc5ea40025ca601facb58816213b158ea149c323616e0aeb0a4120908f8c56813ae42fac6b160ea1049224d2f698012 0xb25518750a8f82ced21144020f0abb0b5f0f802119c5f95408105bfae400903007328c178a2e40c280c102fa80e00404f1e5a610845e9d14898b5b4628103bb240982032b88b1466178c74ecb9d92b30466902b25104cd28091794421731cc8bd85636250e0c69427eb5081bf645c60a904e948984a970a16e2ba54922658970 0xfcbfad7d5200120c22f12c8719020149c31f25761cf0750f0ca06abc3040286c37de0671232518216c6b2b511d9e492a98e2b8849024d35fd43cc1d765a2152330cb019e66046dafb380dead131cc9300c52f58811c8600bd500c05ea28bd73f8bd8d0201095b944021747c2ef67d1ca2fcbfae4000463ecd021332581087342 0x1800dca7c8d30e50f2e3af795809618e25f20abea511fb71d7bc2c8be98ac4839e80c55859de2a581a5582c803588457a05fac08dc2107540ea10417817dc79a8d3a482351278f7ac965fc211418b63062a305192b2b511c92c50f884fa217cc2d9c641c2c1300869b08a270192601be65b30750f095f82a46619603399ca812) (l 0x416225ead65a8c0116208b284a0af02350aa9e4b3d8962fa62b8cd0700a1f329f4602ed168cc7d12cb2c49000974d0c48222dbd4e2e9d300dd80b2a91106c0a0ab16d6b598018049c1802e6b1310c625d621ab2a028f8bea904c56a1609154708cc8f0c199e06293a063903009866a81947cc963a3e05fb021b19c1205fa0615 0xa89503a460a1201c3264a79b23318c51f0be622925ca14164852c482dc8b566cc98ae0e01d40200703a4698ccc304dda45b5bd5806f303b344d032d849806f98045317d2e298ac38328ed06c01451986580ce643818e0d820475436381018001f54874adadeac08007204eaa0e0798309a3a3001a90043e8b13a881458f2d308 0xb017fc540963e5e384944b60045301bdce51f03b42dcca506c0900bfec7951cc084b4c756e831cb781052e5330551c10b6510c02dc4881da3e881048022312c80f994a0d825817ac8a025d986aa3c7c2ef62afdf413304b10d6577c829e5c2349e04205c0c83940e90588b50900e18e214b5997ac0c542814b4b9085b2c92dce 0x3b86ebc218bc621c65da019cc4409a52b30d2a9f4aa44c54606a4031f08c9c3ac80a5d1a10d6321904c2812ac0beb1af402448a5795e8c64dc65ef3045581136612108043d2488213416dee9d300dd8b9aa910bea904c56a16091547c0c301948260bb54091224b09706120b5e553c634bf21261862f697798c4ac905032c531 0x39ba517062150147ca81c00cb01bc5e17404c13f1b0f01cad84300048aa38b5cb800ca04076b30076eaa44b037654a81a4c5632260009096d80ffb2451a230975b1212006af003a6bb652223334ef21f5a9814776b2f276c85bbbb455610e642b23498a065275ec6d97912a4f4450804f60ca25ae0386bc8e7a4c518ab2146f 0xf46be618892268075913852b04d0149d3d8c322b0d340a0407019c65daed12dc8be2905282ded1a23f9146f22048086406001893a6bb65790fac51ddac31104661a75913852b5c80de4522a0312b40046c02685bd848468b001fcad6480528e9a2ed405d05d823f90b0f0b4f7a88c138be241cad963c01403e0361f08fe5ea03 0x4ea80bc0f832a5780a2bd1192233eb170e03ce90b1706450ea286119aa5d0e5a858249a8e984cb5919300548b7654586137708232163226013158b833000493502d98307aac027b1085f102688ed9365cb80b66408183c2dfd420305aac0842f80165816bc9d6276d5d772135820ef31ab18d0a661a1b00908c0c32443aa0aa7 0xf9813f08965f06018a5e11864263a621030f120d503380c22fd3940c36ad8ca246518b2b0e119a045654b408e4a231061745c2350d8120911ba49829600aed6e5b16318402006c26812e85c798410748196100799dcaaa8f1b28bd0a981490c530e10c1c5f9685d133148018b8b17ca5907c0e0089c5a194050578293818d6b0) (l 0x7545b81d2eed254a9d770a42c1198facbe41daee955ca75055861f1648e67120583360c6418658b2a2d428052c360628d861c85c99e81668a25069222dc1b0462e98f012214421859a0b066122022f54c86df25bed8b1d5ea64911141444c91c5840200633890cd8eba148318a3f2f07600cf9308a52d0ba1e62d621990715c2 0xddf28f81daef5294ef13d580508394dcc5d18782f8851ddac301071bb4843018590203895019faa118682c0b9f4d00e954e830b85cbaae0b9b180bb647cf98b27c6a9f300dc480b9747c60d023718090863cba44c120ab03e6b598028c423e093004b294c5e1e68563ab9604cc06f75d0258c61028218acd8b320e0952920623 0x124b8c871d85d40405acc0097a0c56c89032a974ca0381680a0898a85789431e4f56842441f59c7192b417ca5952e8382700a0e3208abc03eedcd0255488e41daef5204175604467a0c1209fc487cc64e35554ac2b528362834f40a2182a8e244300b7165f590951eaeae39030551c64b0c3e300b707e0d8174e73192ac18189 0xacd80a2e1c0480b285006c3611908d5171caef4423ee31a40bc3cc531b0b2bbc00d84928c9c98caa9757a2aa7729cad940708605a0d87968290ba5528380fc16a65c0bb2721690025e6c3178380a0aa51769933cd4a0d8330e40a2325a44301716b2f825ec6319b1eb22b209ba66018c412006dd309806103e0c232c8e6a8046 0xd4903c294ea953204862310581403e00b4200cc0bb7118952c97588652422bcd01d7b0c6e4383c3636611705b47578169700b6af606230bb75240486738462319060811f97045c16d0f017663190baf54c9ce7543a9c18f24ce30bfc200f019918cb2640da19906330f040808fc37792e739c3150f0c71023b291e1b0500b292 0x5428127b27553ab481d216aea855a7dfa1f07d6203f338e86031e4bbddb0c051f3e62f8ad605ef25c92a0788125a421869647718363fac4807030079d188b9063e091d20012d72c5e3e609ba66018447321864d32c031906196006dd309861208462981888806a850c0c764ab360430cc4b0288318a3fdd22cd0bbb2dc488188 0xf5170623a0052a10cea815dcb703a553a4a81da3eb4b9055f748b24733870121933364b4570700ba0262f0ce412e42407e64ccd8ae0c1529f82992fc04592300b70979a46063f3c0c9d5a43015ace91395e001746dcd7c43c2d60a3bb4808cd542c9d5a4a85180a3e7cc593c5df848422e1c6c860748520714a1c01b0b2b8bbf 0x8b781b425ee2d87fa00fc35a623650402c198049c3c25043ea06476640f52e4329897852821ef3763f5fac38819641e98f0d556a080e7b8d90c29721fe80e37685a43d70412a16018c9ac19f03f674152aa9f41d2908190d790127984784a08527618276b34e0a3b381fd6e502ac0c5200fc54912acb318c20115e9c0238c8a3) (l 0xcecded584c13fd720a81850668364467a21eb82039edd30982ca60806214acbf0401445ca04d46a88a4191c062d6b6fd30402027b8bcb568007cd84b882156250c420bc76640c8e5c8062d6b8eb021cb4384229cf8431145d380bfb363c7e4742cc231cd44e261485a4651bb5513c542e05e1a673313f80192d619474981d378 0x7383221cf6d138b69645e40a005a0415804c23c25042931eb20b5c9b56457885657099198c463080e82ec14b83f545c1090948ae5de40cc53a9118a808f25fef094101eb20bab10a6630311b05c87e2c69255ed5905ae41ebd6b820c10080c89ce41050c03a19040c443d609a52b20b0a0b90540a4e80225f63bb6b9701676e 0x81b1de066b10401930776419d032b225430da5681507a2d105ca5e104c74cefdd288981bb22028da2e8bc64a18dc268410c74b8a829ef1820100c027bac01850a4fbb3184167acbf69ae885c44d0822c0edd414ebd3bcd106d08a70c9e14c08f2d009a7048c0671783d7898180690c8a080689747701488502ce320b0d10f5c1 0x8cf441f5d5a8f449c03298263a627f82601830f9cd0e590668035805f0614187f6426160c16187cda204b442f08b9441b2c0c179d7018c2c18c841f1c55ef20a76405b633a065568c89068a867a58a838cda205e8820b3d11729784131d313fc70287993ea2e800cda1c71ba0d1428812985e78c7480aec81619612485042c36 0x3186755d74f2a896982602d62650832f81641c2dd8e10830cb6f80095d056199de42ec8198c33aaeba79544b4d6202432f81641c270841865b2cbf56a0e76195c80aec833a4bd544368b12375a72d4066c3e0baad78e863147d60625b80823ef3f2fc35a623652212f489abc3fd3087653ac9015a7039df05aa58b4aab4319b4 0xe5af29455d5abec073baab40d587bd0b318fc75e4a8b7f294b10422d2aad025f0bd36f4aab2626ab92689334d6786737c0c6d01d37889c2f04b680b80bde819bcb2bc7089878333be01a62e073f21443ed7092d866b065f3d45899983888edea41655d659b84811540517021ef1e2c4f708c131eb48c13f0012b8333bc85d903 0x33b6ab1450f82fb261180f052c611a26763c314c2609ffa182630c29133fd3b4bcd522033d9034d8039d8e9b10d5e952c63169556984405719ea03ebab54903d106535609d30ca080cfe2d87fa6c019ed57aab549017ae9201d671619dc0d69aaabd6f86b9e623f5d344098d1bac4bb5031840f1d606293da817ae3fd0677607 0x5e72b8eb964c8f84c8c4c7c4c6ddf28f85f2babd3082a2f930ca3e0be3053e64a049de200b944218f2d308422c4ed29116a00ae2c5a501200498b8780a3b4cd0bdf5ac54bec530ab5219de81c568b0610838bd0e3df03182523c75558ca52c41736ee154a85ed90452423e69cd4061a02b911a82b24ed20ab9212034e0687068) (l 0xbcf44d0c4cfc5f2f3955485bbab14088c9b20a00829f43d759b284eb17d68dd147a918546778bb304665230ce3e0b30d0c6101020f002b7196212ac18a878385d6697b4ee22676266e26660550f040863278b72107cc310be7132f262ab46358f04084198cb8ac1a4056dc2c2304dca0718bf2af403a689932b1327294301298 0x810f82f389a3bae419a850bef294301217e0a09827ff6c4112b8ec5004c991f34e2c9fa9073db2a142fbd2161303231588181e2c4f75286025304d5c208b2647cd38b70b25a129d470010fab14c3291061a591d531d766738862b429852e099dc1fd002f6f9ef8553cb00c610051f08e63a20037c1c40d23aa02dac5f2aa97a0 0xedc74bda048077c9b2328b32847dea606b1030026b4548267ac3880b20cb70841da861501f316c928a1d1800c52f8b13b4a4648804d5c30880ac539b2375a5096024acc339b06472818521062099c0ac56849291f16e77417c6269e3c364d2c2132d458a420c412532d2945f16005b96b0b2419cd4ea043e6191800750d08345 0xa93b88a0f74c34985fb83478cb4811e03158edbe4d548bb35ed574ca92264986009812fab5b48f8b8c68c03ae8136e0a0600981103ee4d10f032d18a98afb7421102f52680d10e98bf301f7084409d7ad498d62fad01a116f4e2a26914a3cdf334d95640c0133f2c25fc0d8546778a4e9ba20ef3145f63553c13a75636ba9447 0x1e11da16d0a400c62cc38b809f996a3230c94a0d8f981eac2b288913420d08ea7048400c3eee12dc5294825e30ea3a40d217fe0d2e31977081a50332b434ac3924426ae17f6725026f760528b2b9353015bc6bccb1992041e0b17d4598a9c943c1020bf70693566962724f709868f235c5c529a10cb49118af93478eea44bdac 0x900809ef0164a6fcf459c55a7087ac23449fea06897a24671820ccc5c7a685e800cbe30a852719552ea965a21d3658180260a8ae84d7c48012d89a7dc0d8c4a26b67797a00314bfd24507b1083e032ab452ea964e9bd48289b2aa5026fd228c84180754a38c94056e1d1e3f450e592c9a8092b3cab1806acd016802b200b4462 0x408bd31acb94e9d5c89b789b580001a31b4a050c0b0c07658a2017bba51069b13670c13364ac804034fa2007c872c19498a7a809dde5a40d6f46b94f204e60d3e880303c9a200fcc4d6793636885e10f58c4f5a0f44119729d313fdae027353c93441a7d102aaeb4688181edf85ca1816cb10c07440a5117bb0d366c96d6f575 0x99065270b2687d230c421062104f33c0c00f38c5377134c183604d17ccb5137b72a9ca45f17845ca5a3c103a75724cd06ab0c176f40a96630f41acd4a22601abdcaa04c3cb2e05426eec281aad5720d4e4cd6f448c0826819be914098c1b14c08feb009fde328a1004351a044675d012f8c144dccd3013da204152335e9821d3))
(n (l 0x49d345402bc06c317c4092f08b94bd002136e3c41a8c2a34404c0d56b600a0c0f226feab906a706bf130aab0d76dc91560400eb82a598f0c339701cff1972a8359a9441abd87a8792859300a989d25b5afd6013fa284819658257441aee3c448ed734e2a09b6a305edc76abc7bc2cc60d904ae9021e2c4f70d6e25363d779840 0x41894822155cb259d06c07d42615002ef3ea0f5b5be4e1c81a25772c21450b1e34110aae592cea68138306cf2069894d8095da088556e70a2ad10a0c6106c023d02441de601fa83d691944e79a50c0400619a4104a03f42d20d134ccb91381096d0102f41c82a03449ca5a3dd3ae921d028365860fad06f404be17e60d8e2cb4 0x70b2d005c1803b9b04c204dc200a3ebd09c5a934093d062d1dc4010800d120854c3f50b00956ebf4d664c2bfa8a18461a419a5a3c262c800c18d8871313fddc46db941e598a739836b791a834cc2d728ac2de042c08143259402a2f46290f86f1167b9d2613ee006645d0067c065c2c20c9428a1606c0a81a25d0066c192858d 0xb08e64f7988250c7adde004095ad55e7d9c666520108986580649d74810216990b2280023dc038b39e169e0378926060af218a9a64b8801ca220b31542caf234c0c11400d90b165f0c91d868c08f84c2a012b0b24a10801d815cc2dab0bbc9596d3106405a28919083095524015b04bd06b03104034c859e9a0f561588098b47 0xcde955716fc50860d9f48100668041d8d105fecb949ca5e1385c2618046db807ebc61068a3d471731f8609a358f59e828bc1a48d7f9191284260605e9041687a8bca03e25c140cc8213c334b610052be38024bfca84143bb86f4184e0d4e182e271e0710b8020918193030a18a87965c998eea4093d5945ee02fcbc290c2317d 0x145b8007298c40efa9ca28075c496d603800dbedd8816fd69b31842f0306265a3443bc0db68dd1466d3784608583961b0655cb2cbd20859d4d0021d4300c334bc2de9e5a4d15001b81b0d5b2f5117c7210a824972b445608131ebc0c52711b7030f448128693a61808348cc2a1272e2726880796cbe0c1f06d706d3025f455ef 0x3f19028f06e70a5be095e0fd77016183cf65ea0415d392c9801018768a10c1b2ccf81343e906020809f8a4e111ebaa0820b6435a169006062f96861ba2ad035f637a555c7cbc45b9620afc05903943520dc60cc618665c830bc1ca051617102db1a90293028f0c2b0a5baf0c6aa88a1db5f06ba258cf813420809827e4e6cc10 0x3186f313ab31e98e41bac1bbc3c6d0adae0c4b3a070113a735c0dd6a7909ce00ba6693442e0415e42188ede9e5a274617a6ccc1c5c1681aaab2ce634ab14c77dd25b58e496dea3a070129c58850b866b7e01886409107020300a2e91b84e04014ba8a020c0c2172577eaa187e8abdc9bd10355564e7c1bac1b4c1b5cd67ae894) (l 0x5ea28bcff5882054608c5c586797e22fc020a0e506db46e833d8131ab24c31034d822ac0ac39d829f6a0add20e89dbbcc409abd31e9085de186015ea026513b31328627aaf49a2f312629085e62d4157a26513af55e907409c5586fb564ab3dcd3449fb81ce0a6c30ac0963d07294e09ce470b3f1d1fae1bdd082c37b01d6a96 0x94980e06d403a6d075e1a3e80130371fa2382d218c9e01048c61fbd55156094cbf37a206aaac61d89df8153a6e1e9b17542a8611bd541b3c4eecd81b6718b618ae0da677801b59fc964c037f89e106150367862d9b027490344c01a15004a64110aacc9eaa8fd16c86b4315ca1806398b48200a3e314d5d002020880668b30c0 0xd0a81e36393f2e1a49ca04c80902441a0842566008100619a818080540f1bb68393f2cff418fa04883869272812503840909401a08cc089b870d24e51c582434428f885adf2cea845fe3d639b34f591988383a114c62278ef5907070c6302ab145e212cc113c30c5f1540cebc554799aa1332095c26cf9ac735c928cde9e6af2 0x8fc4e0019fe852f029870a82e8cc841636a38e3f40993d32a042b18d67791dc1b1276a101e02204c0bd49ca0850c674207ab0395ca5d0006c61d84ae4f3c4f2c66a007610220bb0e92c15183347fa00c630de6af80801370d10b48982728f85b40409ca2603909e00805460cd0a5ee01faf18415051728bd04212b300408030c 0xc3037b93c4f603ac379bc75082c3fb031840147cc75557513d2d722c04e50297226e193db3a410d27008c5300fc1371385a3c355ba0e7680a1b11f898145561128407d037b88801cb0c6b5f51842a58c607a8b4a3f44f3d544f5c094dd910140abc0a2c85211f631bc062b7169858165040b10401bd980100a8c19acc841609f 0x8394e0211f6c13ac0b376b5ae4d518600854420902030272ada089bb40b022842109007c2687d23e07161a270c722269caa88b90614e81c042225384f8dd906238444016dd0380839dd6e8385bb2790b31419ac31dcad7799f6ac34050b8a8b18e6105070f29c139c6218836b3c8ed93df070a947e03d761c2d5ba0e77d91014 0x35a8c0cdc002048c0222a4f5067aa2b844114613f708a815babb49ea0cd7204609ba9ca28513b9cb354cd062f815db8407172a3e4fcc1c4c4fbd9a2056e641576982147451285a004011807336b1c9f584edd7481598436b5c9f3962030ccd482898010a89020303c5915f45f92b325472a4c63da4300dc0ebbb2028b78c8157 0x95992a397b8815fa435edaf69320bd940cec1ada16b860d0cab5c8500c4ffc1ca631484ad0710d59ec21a9033b28c68216b866a81f953082570946027fbb1603cc20908a19063311edb11527a86e4066f30431fcc820db75da0cd1d7a4b2b0a728a7ae8147b364296ebc165f04ae9c964fec1c6d5c2e6b208a3010145e01cd97) (l 0x3c6d7928db760999aae9020cce8e5ee2cc90f58e60908dc802c70c5b0210503878454c18b83cbb60f5008072923168e05862c8da13e40b0c5905c6b41155b0109051b33dc39455643033dcb0e56143cb2c830cc2e1831a1ac17201cf5705808ef9580eb6157c169c1c3c119b7ea7041431ec09745010019bf6d77c3e199ac0fc 0xc4072826f6d3be815b81e4c82aed0500cd83170342bc431ec1658c1d82577b6b761a65620c218bd67c0e4ce6064b41448d72636960474477dc210749f92a700c8f564079576be012db1916115140f140b03c8643bdd5593e01a62e0ce4c1ab7feda190eac8c8243130be501cf71b2564aed32090c4066d86f7a8b1008246e108 0x32398242320b849a36404b60d3680b05b77c0675572588c12b201004f443bc14e0ac7ac53db84b2df2d72eb33036aa3af474941b02d3185ba8d5202d7071f0c9737e89554b3df4324ce72f7902d30b5f080215c58860b1c9fa2cfc6478a0bad00044550501679cd4c9fc00c961151ccb4067a3295ea0219ba0ef623221821234 0x3c2b384699e6b320c28522865980618b946b380e8804fde005d313fcdb7aa04963d717f945e211cd024f43d34c5a3b8ba1004a9a083301fafa8f90853c09546a04d01726605581c921a73d3049c361a227a20ca616955683447fa74c0e028adda7ce221978234acb655683442d23fd7bc1eb097ec318d4304d4030415f003540 0x84306c982e8812d8a11a02d438f157809b6b9aae999de67d2268120826b5f85f8618fc3cb2e0548cca2197019996d6f56e2a32009807de0600d4640d028a0f8365813f8be480902415228532010040d0c541f484204830c16d8b95f0259d07232080391c8b306125037a01071601ef4320c97dc2c4095048c1202c4125669869 0xe2876286e28660795768a178393abc39a81559c640b7cbaacd94b5879baa819a66e0038dab85cd66964d146194ccd57481010481018013a397b8b324111eb36fc3642c28196030520b18519004e1334bf0d804e02be014a050a15a815caa15be284e34e20b0f5102260022b324dde52883578359932026f0f5d6013f91248ee2 0x2f91936288e05c605ce11527428c16f9cd40defda75860840033193e7357b4608371831a0697aa11df2b1552ba57848cdb74ceb858da268a30ca666a8a104810183dc5992a390f5826118bdc17384a02e30c9f0c9b39abda758ce557c8a31e775e35465cae1735d74268a30ca034ccc824080c009d1cbdc5992089443023b287 0x1b059919c140cb6081804f73cc431cc067b8c0f51099004f6c67c289e2896100217d93780ca34d00d8010b5605d6d704191aa62326882680ca306c00b2c05be0454c4e812d48364b58bae0bac41b22b5408ceca17740a393178c823607c04d4160004355481c15c0b40fc8e8090315c4438868ff3a053100e796a408a2452a41) (l 0xc96286085802f698b8a8657b0da7a58dca9809ce907376dc3210052c01af0209061453478bf01cdc09f89674b6e19081ac087dcd107a740046fdc00a0bac5e0e00c5c399952e854b305c4400e5e4484864c0d98667c28395aaafd2c1778da1c8bd859a867ef8450e43f00c748c160000f85a23a23be4982ca0b7c382363fc051 0xcc6558a3191360205e628be33063a19563df6516c515c14ec105d9811f8caafd12493602416dc2c88f3a5b9905b26882806dc1b8642194e050073c329c6163333309018f889b2cc700445e7b3018e81cdef036816112660117a222cc108cb0595dc0036f16642cc7e286ff0fdf2456e0151d3230b1981205e41b22643b00206b 0x2684006c649140e8a2a40baeca01406ca99684451421804c40e76440f322355211c7448e0aa352da87639c28cef8d2ee9d2c1d54ab3f57140bfe2354229012681432491cf911626b5c68423501e9804c40e764407ea201cba8714c40cb608a165042af1aa60e78aef1f1b0f8096c345485a9019e0b2d30bdad338d8e221c3fc0 0xc55e2369e962165c3f8aa143c414ba1d16a8da114e2f20c7700000b07e474140a1bfcf1542878829743a17116aabc46d05e7a5c1810b1c00023a0dc195e3880b09347106578ae078067d9155170623608bb870e37d7856b7995503bda6609639ca72123f5c342b86ed2c6700ca1d40d9222d701d0c1cfd31110684e080826451 0xa04819e3d6dbacc74d9003bc2a2c0e27c817b882c223e618bc8c98b2cd2370bc1405ee418e01a8e18bc08b463320c51008c43b8e3a02c1f85a138064a25b065b982dcc60cb0564a8fa2102e1832454b406740d60bedae5559b4f8548c2cd4314bfc34de2582a8745aa36810a28d60ba6196604855e9c890159dc16382888b32b 0x7dab04499b4709faac341c7f2a405044368086c1d2d600ce024a39be44b40d05832c246823385c0136f023561a7ce87a19767894e4f15676b062d0cab0e8e547c91432dd92a73084032b867524244055b00dd2a6f0c184d210160023489818e73246451bc4c6d363c48fae721a633a17122ab0c32b867524244055b26927de48 0x45002400c1215aaf85fd3c434c1a05c84c66f1cb67902655cce00083200986814cc4da4ebc54b323899b065dabc4f1211d4e4e95676b3c5d937802ff22cb0d0a9b9c94c1b60dcfdea1c57cca48468258b32b2c82e0a2d6391d2102e001fd7008d136ac3174ec9539842061edb6530cf11a2893c184d24fbdd95a724220281 0x4cca485127ce865f9fe70488804e22ccb3607002d61398d1ae880000312e7b5123363c6ae338c92fe806551058a02d613028c7018189453f274966c78c84024259b1fc5804b0944eff00a086391cc033f5fb82c0f0c0c235cd5d7c02861b082c5ccd871f029c24817536fe9006858d5c1d4380c80c8026ef1fc42e97c0c6f10b) (l 0x7258a824469a3004ac6171240e4866f20faac6a0680994100cc304724a640e1826e221a43832822000025724e9123c89217d08b205c040516b1a102e02988ca4745c29d4d5272ee24e4060e06f651dc1a1aa53aa72ee24e4060e8e5175dbc00c6cd0c2f7fc9700d25dd06a588a0c3389253107110712303fc45d8470e21a3200 0xb893900292118492a1c00008b1018c935621c949483836c398090c0002a0c2a3172253b0df32c10d0fcf12361c6c831a8a41de34608023640098a573c0cca0e512490be84014207305211641a1806f6f21c46c34c426724e16e918354be80c2cb5a061e790890f67a114e5dc49c8010481eb2d6b525f478d22406169cbb89072 0x3c51ed6a06658831a924a198e1793a3285517061905708e807f82c0a10e043fcafe87346de36047d6a059512ac08907159ea9212c5fd099341942017bc2420cb7830114b40189a2b41d3df224a9d6a21873188104160d4a4dfe3206d90184868c03727108bb8690e236004d30480128c7a7e84092e093284473065f9aa2249cb 0x5aac300062e0beef6beabac01a0005f4d0c30f62125ada86c7fd0ab010c05838a58b148bc27148ea3608c8b8007e89272ee24e404b70a8b83079c92845db65871b7110d21c0e6115f97f5c8005140552f10c772073520f9b6581428bcf9d906351c3640121a332981864b2ef052f08e63a21b18a6332da609c4e10b85c49c833 0x18cd302582674c601995ae605ee881a70d0b0147f75c831faa151f24248c0e8e90da46408e6024061558838030afe173300aa05051859117268c038bd0203546b421d4c420122f286ac0246600281ca5821a00410026653330cc3e9940ccf22cbe81a05e6508167275c12e4730a2570484ce03c42e2d42116090bba33828fc0f 0xf4a3c8ae0ea1c006540e1809347cc2f039a8d10cd75ac7593588cd38be246cb6093b0c14c0695e943c8172660cde09bc000e008dc603e451c048520db12592f814b3e981028f0c143469594599c0bd45b98b6062777ca3e2458344b28005e038180f9147012778b43d8a1038c6a05ea0981eee50c8007ed21f314c317feb9001 0xea671ca210f986021cd2680b801baf8a425acf99db00217b8b9f4d010001a9d76c8f9f324a49168971306ef3cd588e61808b90480eae067c383c6240121e6aa0185460fc29068cb254225b807ae98913d66587eb9f9b50d8f1cb61c12740ca8240b881c987915c1c00d54138514229f8296592cb04b17c2dc48893a0e081c99 0x3ba79f206360b860b8e3dd05c70403dd265aec82e1a134d00d1020f02f05a2044e6b091122d738c002ee661ecf505e22e1803c8170303a2e7a80c0e2350c68bc2a69113052c041f258920ba034080998a40a8b980453869318cdb2e0ecb34d05c04839aaa57cc0076a9e15a00a8e1dc998ff0a438115ef947cb0017ec5faef10) (l 0x4a2258dde191092806862ecbc244d8e586084c1083ed2052006e31031884804e1a0b8b6c5ecc35060a18406cc18cc07a16d02a806d8cc9020f058bc31980d981b407a2350b686640aa3ab4083c006dd042d140050e762258dde7607604c9784991a88a41b0400a0800d403ad80405ee29003cfd55c725635a04dd0523c522cb1 0xf2c3f5fb87793f363da8919b1f256286c2bda458644262ef0b424abc0140182bc869af70ef27e4e7b533f4e4aab80c7c1d7d8d6bb24083c2184097e9ee05c5b62f661a8f44308ec0609703ae8d334d011e1325e126d40040a00bdcd87140d4036008b19430b3f4e4aab80c7c1d7cbb208840c6b34d3c6810782c5f56280019ed 0x1e55fd1628731f011aac6ae18e027319740e0502f406cfb9191a8128069b53d301001bbc4c15e802bacc1212cd2839868017a0660a20540c5144fa91c5857b039fdd2a0d03db8c18723c80216e244cc8498a5978390be3904d401ddf95aec48801bcfc2c1a7a64cbe168495780280305790c54252ce70100ad978801714882fe 0x647bf58c6524d45a02772c0b342aac30bcfc2c4261a291f9ebe025502907ca2aa81403d4dbf13365aecb159407c03236058a0980d2033df6799819e7160e7aa633397408d1044b3430904cfe9580814881afc00e73b199004ec75ea04d58b86017413a8325d0a229965240c6101104410a80d003f080403545855111921ab8cc 0x679581084006c17545b385ac7c766067e502676f1a36e71611849038f098340285179b7ec70120184ccc07ca31218054109842a3c418cfc75f0b98440a024dbf510337c31019380a4309801f2823b76b5cc3b190add2cdb7e985e1221148761441001b02bdbea5dd274f2e4605b89127e178861442161500a9af2e5440290aaa 0x3dd87086130011dba587caed685600f92810fc410cfcf10b6b700f53f03802474bf5bc420cd30994637f0d20c22816357070006f84c1a135b5cfd2ae3364640606651128a0321007aa4c8944fc8120bc0494970aea2b1c04ef0853faf50e572e1e024402904ab9407c0a01000daf899506201283e54cc4319be511d312211487 0x4c81530f9412f1c938c065efeb80c3b397e47700a0460184c84386a314e4218300450c21405d4142e4c546283030818242582f36300e82119fd610bd4395bc0161645d10beb50c15dfa01535b507f03e05006c865013b94c630c95109e0395fd683843015145751614c8f1337942600f8141d9880fad08c0656fb818a0d9190 0x834f40cc1443c94716e244300b2fa66b9840199d22ce2c1a9a15520b83b6cd34201020f014163264fe64002f03a207b69103802428919c64188716b9840073f4338c533c8c7b1800a6dbb480fd42300c22173ec469c805fd05c0212808cc01e3260a32300049a505e76594a30f0293e19b6543ca4d86371024a0b36636c67190) (l 0x4e8f8085c52ac6702555100ccd656d9663ee140ce73bc70bfbc4bea05d7b340427ab728843ed5f984c09942457cc02236e580630280938242bd806f21688d3417001d8e89004c99ec3b819294ef50084cf40cc3581880c6e1817823958283219e858c902306a68554876d9baf00038024aa53ae8407cc141856c9c6a846f577e 0x2f12c804164b501424b149b7ff301276cbd04980403199c63081b1880a1182133d06e9198188d6179433ac4aa638190cf400b481076dcd0042eaa91baea200f1be6080c2b1f0084c0fed92c9bd967e0107346de140ce70a64b0021502551d438109230c06f331191f00905050108023fc4cd18759005092c225189052bdf20c 0xb9ac6090e479584c0094585e824ca578635031e16d0ccaf2060b8f4a202ab8559858ba14f7911741c931c09011c26337863b28101a5a80a1258c5220ec049e572f24d57a093d8c37536fc42e305202601d840271d8caf216034d1a617073439490b9802a09f98093b65e800b049834088d552ea0ec240979218536164204e448 0xba380c0966090e542005449109fa482b99a60ec288312000800d9791a658594402d0c4e8d27d9819e41e808e205670ad76581616c84d30b005aa7915c1c001bc04250a165791a6426182068760a00a41d8720265272f0930bfc0304c667ecaf4c0966090906db99004fd03b8fc872981009416296680404eca3099041a2443b0 0xcb46990b2281ee004054081e15e8120b3bc80600ec724802719a71ca05594c30cf71dc490f4062358100d33d350b03d50026c0a67030ad640cf369c19de908070a5f993521807e52ec1dac6710814b705ff69c6eb2966061da600693049c2bd806333880abe2f4c09661108021a8472e32842ccb016a8f884ca030863805092c 0x84024d285901d4225d1104c701a078a2917300c225179442398d3203a804f30c1ac02bb18c2012c54c2a034010e4acfd075f55c063e5d92471ad022e08612249274893f1fa7b818c1a3c679390d2012795ba6699797a0930bfc0215ec667718290240265d05316b00c2221a37fb1b1c0f14ba0242399719c3b386340ca876a29 0xe65110d030cff286b5e3ca9c8524ab0d53b2c167a44400067db5e43e89ad8044a4f2a1780b143486a1c06c3d606552245096b80ede4451c6d1239384485e281decf3f60bba1937ed6096e23f432008c3e5d8c2ffb881410dfe438869498e71b012532c4e6ca638494e20c358102c27d83373e5bf5925fdcb5ad945a0a4994fc8 0xc349890d449161e1c24726e0d19888d033fbd033b3cc8701f49190d0702833964a58b7550e2b4c3e6e1014d9a41bbc9c45c0a698b60233508458533c0bacc1a60015669018bae2492a720b5b7034c865240f1186001c868601bb90d782d6299d438c12f02b3cc12ccac230f9419754fdad33363c45db88640337e849c2552a0e) (l 0x7591527067e4d8a2a4012483b82422636417a91e40ecb3c076f2d5a249ab4455948e3125431f14cea2a699b88870ff1730880590125820f911cc5a0c17831a36f00e615cc4045326097ad484014df2d48a6dae24e429ae183cb60d074928c00441976a1a1780a6ede0ea8167263826207770d0b3d005d6331ae0ea02803861db 0x51a4838ff12314bfe34e221c3200394326dbc6c04bf6308c137eb009a9f86975806878000d0b4c40eee7a1f923307718b59e0494166c22187073f059f0a719c25a123eb6d503b9b5e684bf14e1265d6c64820686cf9a1270907736bc66ba581dec7b1e54646f3e094822034343880648cfc105bb838afffec5c8cb217824a037 0xc2d397712721a6170689bf81dc19bde745b6e0e01c08818b88834949289e462a679a6665621b887f90e21a52641b205cc000d41354622114bc57fab40a740139bfb909485e21aa7402cd70141c443810c2151094ca1c78188433a1229de709224a310348775957593f24e829d629ced0938481a43bacab1256a487d076f22444 0x84623961f16adc47e4039421503b65e5244ca6649a1b7e41987818a4ec8013289c68f868d908020745e8101b1441d4c421d6407bd19a1ab03ceb5980242e33098172b08942c122f2b4a0bc488182c10d2034904199c848e4f94908c262c4226224b021701e17e6868b81414f7023328c8b614f3179b3237dda0ab9252d6a1c40 0x5aaa4cea2b858c06fc41e8afd10e04400009031320297ad59f4ec80135ccdb7e09060ea686a622201dd704d11068989a1a441c13f44b52a4017b9a4862ea41a4090033cc4441a1ae0948112382a8d4c3a7a1545f04440f42a8b61d0eea8d5a1a44931032dbd0e69218b0901a02ffa9069053021c45dc74be35071c44387f8918 0x8a127af680efa24a35382b7449ebf5514008729f684f3e404f601a093fc111ab3a13bb939686a0e4c44401101a404c4d2d4836678a992d6b11411202686a620ac441073f04112020aaa1dfcb5218b1554367e0b3c54c96b588a08931014225a201bbd5e70d81105550eb6068b4a119dde52604792054ea4266ff00405ef61778 0x2308ea09eda00121e0c090380f7b5d54c85bd28c209973ac40809876008f7850842686982018de7e16917441c4226a63077c515151142a20461c706804072d1029f9580475e810d230240e01e0cbaaae8a3013dbac4080c03defdc2de81df941535904cb8e989bba90b43cc7323c3268652fa020cce8d4891c143b36c2d88515 0x1e85f425ac3c80e5a805102d013f15ff2a0ea6bcb81321e0a834b1377e19941084d010086317102c7c810a818b8de2c8154b80b44089c95a3ab6b141005d8d2765c8a14b2eb0baa0e0012f853fce525c8072c09ae9024c10baab2d758810236f1017ca597a28124d404cfcf01a00d2dd313fe0e2bff12aa6b99026ec8b7e810d))
(n (l 0x51308f407876808d55fb29492ce8761513718005e4c11e9040e8a51519828a07235507874a49ce66023d2289044a29e30b191805e94031ba46004d62214408b78a16150f150b4403ef70a2fd90e0a22024795102f786505408404fc3041d9008e7923e02efb2807ca21a95ae4a1e0a8719786650354210100840a086a0981bf5 0x762889ce0d2b5cc6a97f0a8b94741a03c56c553e1c5462bd97e352eb0412fd0c0f8396b567d38b5831ed41e310b98dd2ca2738b7a96dc1a56b98d52fe0c03438ab054620406161f0663c5878b04815018f80cea9a66019ecf719660989fe030430002114990490052d25a08b300d0a3a018987eb32594a855b9d7c0a80801377 0x1547071c82c2f7185084289efe3ce81a78e215c0f01a042c940341b8650ea2c74101a989040d2544d52fe68cafc688869d834151b053b553dc141e2fe3ce81a783140a6c6ef16b56b2503b0104b6a1a6e5580d2cf5a8ed5ec1a66068e9ebc9968aa5351003e53515ac4b4396832864469621c434bc3c2ce97f032dd6c045378a 0xaade8548c1a4c1b7c3822a3e071035768c9360793674b73441401060dc0c89fb0f03174806e75980338b8b0cd32d53c4571fb2cc143a073638250e220dc045220ce90177c16608587818b0f1ebd8a19281b88833a40585935f0a1d3c450cd31b82e042ec32b85aa250419c43a8ae006f79d3e592cbf9cd25cb44b1bbc9056735 0xf0d41bc4067994ab626e922e63553d324256ce2eb55482b040d3c196350e20d436601a8e17069934952e874f10d3170ef2c32d55ec70bde31716196a86a18d3cc0f1052d042f8ccc99fe305738ae32d48434fd1da77102ca41856eae1bb4b19d40fd208521128e31fba1d91001ad8177af60253741b040044830afc6e500ad88 0x14445d6e732640c7a06817daf65009ebd153d6a202ac0f90d4b0e5826f0ca86e47690626c50c82f734fdd37529a10b1b91d683143a189b2f60e5d6735172dc4ff783b312ca9382cbb4324c6978fcde740f261e102283602850ef63506e82aeeb32597f26a507c63f743b220035b02ef5ec048280d82001a5292b316604512085 0x4126c13875110020906034179605ee70dacf97e347496352c3cb87a4a4a42b8c03028baa1676682040198a4bb71918c2703886a79bd5980191b4ad0401c93354c56d816a171240cdf2aa78806a8508a214bf8e221262ca92c5f0df23918167901a6640a94013ff80801110416210177a207ee86e71810b1a668801f21cba1896 0x8858465c2e3e39bd69b263170012dfcace8862766a5f027033178499c8f10b01348fac532a668e15f806be25f761203505c28b920313c19dc4cad40e18d5704408bf4cd746b21aa600174e0e6a2370e6c58a84e152f44c44b9d849e064b01a00498010c8f8c5b5bd59042a5607119806ae86d0adb0b269550b2b9d202ef81202) (l 0xaa389e24289818fe0c049065b5a008a6a86c2f9d1ccbf8073900f6993111daa1b0be74070e65fc64c981265ea13dc05d863b1f061aa621ef430d0067a6639ee6a1a7ef496c9a26bc8e6ac2a088199c060cc2cee328953702826d08e9e257311743d6ff84c5382df2c704d508331d575ca73963503cdaa2d164b3007dc1868b0c 0x9f154303631d5d04ab84826fd003ef6a52d22298a04688e519858e350a9fa48055b08d31460bc8160cd1d6d82a760012402ad83376909ed4887841b6292b27b52acc19a9668a6cc25fc3871856ee23fcc832cc2d154405250280f93d8ba85049b13b0c30c5c93100dd0cc1d40500702358a2cd53906ad80d5c70e61b094a57f1 0xb788905183b3858201985a2a5254407b107ca827505314ec9b0720930bfc0e1872406b1b5008003537889a43da398aa03d1aca4a9759a47231a30c7e02f02c6ad848539766a9c9c714a5fd26a888a04bc0d5d57282fe6949a80cfc357c12a06c61d926c4b0271e54a2a095033f2584d8d9ff2bfa5f84b0d179f02c7b47412b87 0x40a19335d7f6934003b54e6ad0051d609825e64ec56df65a4854be82c441dc28bc6b586b3a6a00bb9d8201994752baccc6980f666e80a06b57f0964ae83d783bdae86a5d0c1cb8c10b006d87ab225f66067f50063c82cc30c5c655525079726c86d67c4b1a3a03566fd11e8cc3c403522883d389842817507e852d0412c5f0c9 0x202f4a4d40f7619b635dd6728e10d7328ca482d060bd4009204f6422287c82462a81e928ca5942cae95fa62338f494652ca16574ad5435c4d0117300920351a64d26692a5ee6a0fa9a88858a82ac6b7b4e3e60732c4d901b38f60ec83e51025841ccc09dca97b9954b4400f9097b0f6e8e1324bf09b1c2f0b36551c0cfc17074 0x96ee4d2b0d2542b804021d80070ce2c83229dde015d66352981947cc06f899a526a415944e9c2550d1965ad5f263021700387503bbb3a07bf3d07b90a603393db0f6e6497e13659ea3840106beb091a6c5a930174cd902302365bfb740518ca50e46415bce8b2efe12cd29352b35cb6481edd7e13659e8031c26c85c0d30b87b 0x184686a134806f2e069883ef96c51aa22e81b584744da2e16120b87b2b3d2935172dc4f4d0f96c51aa2949115242420db04744161f1cd5053d84fb0f766a8f972426288414e4553d1c280b541c16d8ce9084698049a561a4a8570ce1b094e5fd2f9d19c9212106a9fe254befe17000fc3dd8ce490be74d510838409f61f0c433 0x1195571aab4648c251d258c481a0c4471d759f8fe801053091ffa649612fc26c1b16c95398421ff2110b9635dd1c2b390de8aa986b9a480d87692bb2ffd4392b4136c730cd25a0a6ae401561d5da706c18e6305b260921cd0e8848d85c1afe0cdeb3d364d783b23d89b12c09c5152487b50d7b31408d11c91156527b52486284) (l 0x53fe4840b846c89ad6807cb037349050f06055b918003d692ab54900016e303620abd38a96a0f99c2ab6ef161f84d296146d869a66ae06f406de1b1eee80bfdc177e19c5a2b4a441936952c9a5390b01b2840f000e1a13384a857019f1a8f981feb963a38f9b178037b4622000626b5380035c633788431f17546600c38924f2 0x5d79474304c24ab3d3458470a07d769488afb0c9b44720d065264eca471c8c50c00581bdb8c2d04981f2da52338db033216e70d14557c002c0dcc004cef03e996828621ef02fb3b0948c70bf8c07819863f76364c6703e782ac2cd8ce358062011a24bf4b482206ee60b41d490d38092d403a230d0158d8b39896960cc955878 0x6dee0b1c132ea0ad8a15c08d5f876d07db4e436511c85e04c81b59b64b8830ff890d97055806fa70c9d89fb081483b90351f308d9e85c364f395a6a5b57e022018ebc8cb7796d79c9925a6afc007f311d060e09b0c9b4e16472ad979e99352d0a6033c05929b4e122a9433d123392346e17ff2afc7f468b4b03aec4948c23e9c 0x358d2435038605613a8cd2a0103d81e019f1b14babfe467236401f9a762a0ab26969c081552e8552103d1aca4190fceb5160c96d02fbc18eda0fc6deb89d13ca474c1600043d9461f7c596593fb46700ff0df62e11b20f965a00d6d704742f6cc3a51d068002e0f19196ee1a1d24306055b11d15c26d07db27ceeca1b1e0d7e0 0xa45a088f5033e01efd341fa6ebe30d906ab9e879a9040efb0fd2908cc2cea525340d542c6d9b447a0fd2f8410200c3f5014194a330afd3751ea48b2ddcb354b507c57d840b89dc62980ce652f351980fd3769dd40007dd81c199d4a56c94d186212ac6921a800d44d23981e8d6520fd63d149756a001eb49490001611d0b8e30 0x328c247a163719b64930a4266d37587a774497c2a61faf4c1cddec9187a1374f406f4cd60d9d962961059b1252581e907ca20156b1dc0e669300dfd10349596200361d1036713e866dcb087edb26513f9e813b8221a444b193cca40a3ea15670cfb671555daa8467aebcb144006cefdd194a5840a0d27d4f3d027726e912c1cd 0x69687fdc90053e5d5cab7872c226b80a0fd7ac12a8918237db59a64d21b2e339a6a78d040d9f48596c338366c19fc841bff9793b2814696b4c51b21c5626ac003f3fb6157a71badb271890b1b3e2d86706cd833fbcd4cdababc080d3da5a1df68423645bb81c41515c5a129097c36466d3e6701bb475012f1a8b3a9494d03557 0x3e640114c7034600a808a330005c606280aa2f2080fc8e85a092c232cc55528dd1360a609324ea0008d2fabf09b21b42f2c369cf12d3907ef5f81b4664960a7a07a04c589aa599838b17f699615bb240655f84d967a6c833a1705bfc8aac32391b4de041611017b8c3003e1c11d13816840a0eb50696a4c0429e04346cc2000b) (l 0x1265238c2c0788f507ca2001ab0daf2580fe6a656e81a7609d008040222d647a23ae92f23199d3740000602621dc781a842cbb6e07412d5f8fdd3de92b5100661d587ca5d425a1cbec01d2063045989114e854210d2ebe38060818a0b33e6d84b1b82861b4ad3f4b51526c0fdeb0d69c88e5198dab6f06b7c4852ea38d1154c 0x41862101358842a3ded0303940613404128005dfb452b8781a006086021c2297c7483c59734e2abcfde0db31d84cbf70a91483833de8013bfc7608191da1b8f62a556dc1853de8f3ff11e162d7a5e988df6110a7600e800bd6c8023161206d783f9bfc3de92b5100eac3e425a8a01d20630430b4550cc1812e45e0a6293a877b 0xe661ec19bce4060c0c01f0d14960201c38447d5fa76ba8f17b0421e2855110614b336e0c5c7580467f27b79192e806000b8df21201211f6813a0416b23d11d20f163b00208219c8c06038aaa7a45966c11882629cd41cb0e889a0e86163963326a022a083c304d34cf78306c5f32d5e92c10bd10303d40602014c677bcc6d9a6 0x896290c8c40424588423077c1314c22aa3944b370d0aaf64442ae6fe55b080ad833707fb2988015a3c035326806830adb8721f2c130915f02a235838b12731d10248a636fc0e2c0dfc0c6d1003e53500d583f9ac2258a653829aa4a8afe6e894036ed7b2b3c41410eaeae0db77c490641fdd2eac55478ff07560d735282268b4 0x80404712015de6400a94ad89ba1cacc3083af91a4580c10c20514c228833a5aeb4f57b1fc120acc964d43909a3e051e0391801585742b8c090d8ebe01adc1e7d35282185b7a8441ec28bd12c331d6f0a34cf3599082c06000b8f6e464240a4c236fc0dfd10a8f00c7d100f741f20716fab391352824c5cd824d9d53b14c40e3c 0x19829388582609f995b08c82370c406c3ff9567f8005e7bd56c92b433a073e1980e0c0e6d5b218b004eb0812052f28cf5e8aa201d587c84b4396ee2ec00e5c1d0ec47a9b3fabc8d2c039300ce3010aca69374652c4c6158957f5a2c922c04265966217440e2c1398c23077dd201178013da068b590200e8096d4ae1e1d81cca6 0xdf98845f2090e4615d7c086bf8abdbee4200c371d67a0fde50d6bc68b408b8b0c8e424230f72ea445530308a606a8e004146600005971830b5f07e27034b64411302250a4204d00ad855dc0d5c27ec36f83c9a905f824a208f0371ae6e6a19058c2813b72e318b1b9cd208ab056600c0002184890ac034884f0c104100614165 0xc28bc82f6e0483cb0844b10bb8c6ef04e6dcd560dcb69281c5a12cac1a2151e0f740e3c896a7a1b6ef8920ca5d41fddfe23c69281bf83bd85e4202c39204e6b08f968ca005c9740d6373e8aa2007c8cad957f525885e2a8eae6a5044d07b01c38e4647f562212c1260300044a8403916491602043059c60b31c84804e6308c1) (l 0x1832be0e42869a1ae03577ec4d89607a52aa1bd3dc815d8adb7c15b085e5b98280066a006ba0687203306b117de1498234cf3599026de20a082ba00560a771e01ade0460b390f486f4374c161d120020aedcace42a6194d0a1807b6b822b884363af806b712fbd4b7851a679acc8000b3ecb0e5c6e7853c8d667a8823110a978 0x60ca885d2641acc1000602112892560084329a18260180847c31a1c336c21796208082233a405df07c1120a091e06148806e35c50c32417b7062c240a6795982161182c01971be08945b0910674c41017ea2be0f965964839a4b964b26a67480b4417c01a1202593506a7856dd68bf64469607a52aa1bd2087b92308900aec1d 0xe92b5fe0eac97425a0a0d61cc41ba8181d01df18d5e7398b450b078db3e0600f806d2c2003aa7ff880f28c30cfa5a1826c186453009ad68d7581fa4f0079823161848d2c4204430158f158b2e02b0e0a1250168012040241e066a495416a41eb135366819a830c4209c06959e45a072d82026198cc44d06ea0607498c2319861 0x304c42226c6807c19269854e89cc286b5bd89ef4375cad64ba181009b5e1fe19e425a43130a1cbc0e06074077c29469959b0dc3038005e2b2e2b260ffe5c0d16860604bc16ad9e530a1cb44d40c0e800bf5c4a14988696205521c102625d25c36d3584303f20dd40c0e8872d186ba3606e22f9031c85bf07d46da0a10f88d83d 0x86814081036dcf50581765ac590207d4192d749fb97c0c86bab5d003708be9b2e505f37e0fa83214085210411bc01d98841f072cbe574801bb045ae8525e65028e0cfa102e351c192de8183ca1919895a7bd1d5ff812d3048181d0c2cb972b3eb4b066e1276a97880f1867d2007c7a2466db9c64d30314e83551d46084467f4 0x24080c0290801ba96e45f37e02684ff6212c07213580f85a15e050321c283582d10303a03be4201e53310ccbce730cc40fb132b4e2b460ffefc80aa5c18b25e05a2350396198181d1ec4ad6f7a541310bfc2f08f0176c4b43971120cc0c0e8c2ae5000ecc422f8e42df83ea36d0647cb135314198336f3330b2e3e040adbb2d6 0x9310c66005a187294e47ac604cf28f009ec4b465ee6151120dd40c072e0e8182d3d0ad580c2e42f81f37e0faa6140f19a68c05d0a42083d001b80c0b8a73078400d74b722f9582ba40f1d31f5049f5827803cc118b0c246961804f717b769799b46233eb5998a2546165c7f060f29ffe33f804c0c01fc10d02ed533cdc840ec8 0x8acdb530a8180e5c1d31753d0285916176ed04f43310848b9f7216fc36d6688233200c40819df8389503ca7ff95af1a60101e6fcff81425c81416e45f05a2bc4a0e982687d412799884243ea1685f02ed972e16dc063830794be6a28f942310c27428c33a08cc4b11fee563c30c112a46bda830267921898540c0e8016940c2e) (l 0x208da8a3ab2f8250303c6bf204db0f8396980d402ceb814128086398a67fbd06a309a1861aa1080160c01fff8b722f81172d1a600befc6686e204d0508431bbeb40943eac3008460c026068d633b8ddb08c4e98ba0ce825611af6a0c099e48626150303a0cff8b200b4a1498cc10d2c48701545a3164918c099e591a04f665ee 0x7ec10d0267840ee9b50f0824080c06ba5e917c3710de71fc148400dd4b722f809a2118a2df9177a95f6848c521003752dc8be0269602bc0c9bf0ad997accf71f517c16822a57bd8858184c13fe9ac2833a9ac2f59b683750305346b22ddc84d60281685e92b59a81cbc0c3e0c5ea82bcd030800f28de35cc3336260923428de4 0x8fe7d003b142b3652029986dadf8db7f86e9b8be50ae7d1fcc511b88add84fdf3a82840521154d6c1a32e204c8701d397045582a9ac1b6869386eb8265045cc05db98a28117f8b2ea15668183ea7ffe8689a551c38d8adb86a9b9ac1028c108098603d57b898c022900d06140b43585eb3503961ba8181d1837c5554dc965a00 0x7e8ee2008574c573c0e0ae58ae3adb4376d518df30deb15c30cc4194e66a1782569706209010009d1493ab68b11b66f2f6b02911a10ca31cc0615bf082f5b49701448a3074e43820bc66ec415ad9427edc0480a661386b132084198b22c28487041386f781544fec6f5a404970282bc321f5ac3272811b6af160031b3710508c 0x8e9cdca410f95df00433948be0fab7e36de8cfa0c83357864397c1f57a28321a8af92bfe206c5f32d53c0a25e00562bde34edd313ffa8559d749d31097c7e996a8752a9f69779f87cd6100d2c101861aa088242153fff43518098841ce6609a210379ca563d1c07508aed8aeb84179701ffb07850a8753a60fa8889905971ea 0x10bdb4191a88a06f223763f21985f3d15a8a129140d44e62315bfd504120409ee1c5d8994603274564007860800a044431cc0304804719fb33b7a904e53c1a05823b5450a09b708a879d62040603716fc0d964a565a9ac36cfcf272964597c0a10052b420cc757fe0de437dc3f2a6b0a11404e54126247565f12e252b9e596a0 0xefcb25c41879b824c04026120643888eaf7455c02837ec00222539bc6014e8a99be9d40009334f00eac020c31cf5308c30166230eac6455cb10230004578d518948a9c064a0128a8a019ba01d58df5a98008461249510009306e8f10adb840e0123767b0441b8ec1140939d86a00400098c680663223c22c9ae0df77f810667b 0x8d07e31be83a6e804b7620de4320eaeae0464314d19f0081de14a46b5a8698148cd3c1ea8e2c7300131916e0945d1a8248676caf7800083319fbc557f83ab1908b21676e522d01d113457ac175c956012ce621bfeab813ec295fe00138eac41d8d337936c30c7e45c795e7083752a8b3a923d548639cc727162f435b54e619ab) (l 0xc91a4e0635cd21b878d3c648112c8a1a828b1a0aff97416b16b68ba350493a540b0b4404d49066afb9faa95449cb8b430c3cf34f03982612053c60381c2ba1bd084314712041f99c5b8a2203a30e834cd82786392d1ee0e619a86298007310284301ba0e87ba0899f2731218009e6681d1144c68f742d6e3c1bc870187e51322 0x102bbd5169eaf807c12954824025a1914123c00535bab53c5800cd400d67a6890ad76e0dc90d8314c64478e29e99fa8800febc6098a40316152220fc5d0014f849905b7b86e0d74a1b781900d4c211c1fec37a2bf62bee2be63e16a699a0280f8860f648d15ef47070200663584000a2284cc330887eb894068370a446b01449 0x21b69ac160f160b2808336107aa0a810263442040f8e30084970194014c0a002b07fb0e1f1607035369e870d8b01829450230b1480d1134166c14d9ee808d838f035826bc2820e171273b112e534ceac0caff870987007c0cc13e19b00e80e0f59c8705bf62a49550f4ab6338ae037afc9073f0743230d70076f880c5a6432 0xb03d03a06436df744a04d0517d0412d073e67b840169aaae4c0c2659280b1ca02b59c6f1ae6a923908ef876349aa5e59c24c2ff03bdc60a400c4ff04da21a29ffe29a45743306301001a054011363136791c28321b69ba45d0202666c2ea2cab164b018e2a1b05f80f02a43e24f06478c6a5a1744cc0210014819806ca23f842 0x5138083ab37900576e8ab8f92281112200584cca2109e3f8420021405a818ecc6f16816ec290cf74084b09c81d992e6266f23ab1c4e00aedd15703ed81410d1b7f8d2cf94d87c90645a9e0263f71da0e157607a4448320e2303c9cc802d48890b4d59346060b41b7e9a2ae1d5b0e81d781e42ea225760711acad6a0b403070ab 0x40932b792808715b414016df622c2e10a62113226253e89e032c1995ac1067c27cd12878c8b4c61654bf0ba087018549c340524cd1bfa0c7c431a078bf25a2782e81524cc022a9e110c8f88635aba00821b7108437c08d39685d141435631a968419746b09980410ad4113ff35d98aea68016e67f9000d7619a3ae1d8c6dfa06 0x1e8fa2991116ac63c06583328e3335820c6ac0a50183c6100d6d481964e755080770658cc16a45431bcdb40f0839cfb944016a308ece68016e0615df18d2e69c07e0b48918b1980c61022a1b09913e89e032c00c622d3185950ccb341ac0f887198834f03561520294066478c6a5a17418b6bd6faa1c5e00be4691fc0ff76faa 0x154b785630b094b034cbc1145d079198318acce43ba98e4c08ba0c61001db91041501a035b65eacb58b0321c28e24b2a6c18c3164b067d2b7f3401241840bcc942a6cf2385106100941c86791c28830803427b80ea111e681282f0103181c28e24b2a02fdb062c960cfacbd59696a62c06364503238be1e9d302f7561054cc6f) (l 0x1aba008196511fc211a0a008d60226da20dba451f9a6c725a1744f8a0a16b60d602093111c33475c0c2a08839284a01a630391e572c01ddb184c08bc03b73c63afb3e8044bc18cc59c853112600dc3d01a1c810ae049061006843d1c2f0a34ecc1e69ee03a8447b5d33e80405ee51816e6ba228191c5f008b5b40cdb728b158e 0x318d3dc22d14a9738b8cc203ee08efa780300a25953603894b0c58587d65a1e86db854bcfb38cc1ad1301019649c080c0b50800f8a730786ba01031a1f9361842e69c19447f08428080235806841ad40c76020942284b512e883799dca5b900424b28dcb0d85a1ae82dd8f742d6c4218574416e244443616e24f03e27b831a1b 0xc8e034783790fc8b8f34860e8d6001cc5399e8c4d42ce2f1aa614a5a86e0d30d049dd88cd22c041c58273183bee2f9e749886120736889fe3e2a6d03c8798b043309004007eb7d0e3b5bc91a41fec7c6828843e8a6451706ac63438dc45a718b2a961daa283611afc80c2a421a37e1c6ec2559d06aa3be8a6454183c1f11f084 0x92bdf702a8d534116d9c02bb8886c01d187431c9b9b125a0668eb96271747b899926a1b78148099b83f7c1c1b5855e15ad0c3d883741d06ff841b8013bfc1bc87e40e6dac2018588c71ae95218130af7e2abfc1d58c84590b3b72944a841b8465c68cfd2a96d4b172e28996b4130030df41d374446812dd883790c83abab8893 0x2b5651e064545885b30ead848c2f607d3ca8892000b943ec8223ea800dadd4252b613d48181889a0022a2300cea4017b962b65e91c4f82b810c58158285b1e216d4016af3bc6981231a051387c240396450d41655ff8888da25197a228341960fcae01507444402b5d0790002bee381c37a10a61c7ec61f0230a2c28d9627c68 0x70200664406b3d37493cc471d3328d5e70ccb2fb200367d50949323d4a3c512002ea42349390c809b73823c220359e9e200690111ac445c29321ac250219c218c0efc08a1e1162f0e472349c001ac253d44cb3105b0a683dc9f0441859e217c89669014145875ad21c8612932a5995183ab78c0011beb531313b1ba1c617feb 0x30e4f2ee825432100d83c36aca3c072e184d7565d7132b01097b1c00b09d483224ad438f4324d6d417f852b161a61f313431ad04f451c040880b0930102202c7d93ea84a40c223551220889e32bc0fe9ea548062c02c0605ee0a06f40504298423a9948c022d82bbb010e4b3eab1c42521b5df6511a04b66f21901b6f1647847 0x280882d6e801ac208dc659dc04c4383dfb0184aa87a437a7b9460c60076dc2f0abb86992864c0adb3828fc15d83a362c8900eec0d6f726040e6e2237850cdc1fbeb33430100985ee0300014619b068d0f646b16948c1f64394d3d04a421ac32011401ac0f1c0bcc14ed960067002ab80444f939c88ac041678282880fbb8902f))
(n (l 0x9580e8053931416c036fe63fab20ada8721d0221eeba540b2be6c007060736f493108013978096872c3a62a83fb9065a92ff0756bc2821ec16760e1d3188844d145ff5601bc58cc317d180372c58c74336dc13039cdc1c8bb01a093be0481322f00a77182823dc857437a00561c3ed3d0e1b22672228b30b5a9c0198d256c1c8 0x2732c562e0a655d8074e16f759bc54c4023b006ea36218d8016dc377c0e1c7cad61052ac2214718d1aec01d23a41ba34c1318b2cc247681fd466218080cb1cc930c08f25446fa949ba2506203d94123c268ab87561cb888ec1571343667571e083138bc2824d838e76225b3a86efdd127afd50c8ab8a8a3ab8f01cbc4c816235 0x5b54731a0b7e1cae5a96131741188512633b8e5f14691c000ae355183cb4c6882d85bf0e5b5845a98ba08866c2310bb00740dd506aa3b98872b9504317a1926cea72d5e59a685651fae0190d170f3dad202958144f07aa090399fef4c2010215c8668eb826f92c8e1c2e2c860636407658fc58ecbc16af2c6e8852a48405ac20 0x46de209d84b38042940d649888001719feea927e801fb8a4eec2359e87712a9e05092cb29b5b45222c9ee1885a0b9e0614ca16f6340dc02c000816c1e018b381ca9ffe8d65a221449944e03ec2eb8a0686b98485c8cee020438ba05521c1026a2b28110a00851048b47196714c48603a06e8b2582e790c29899a0e5f2382910e 0x187d60c1844d1a5110e6334411d71c310e735c4a52b98106c0235bd34e8eec06618f8749d8397291780060984b9c95023a478a9280be58c5b108b2d90aec27606751a85e05a10a0e58480e81ba44d2e41d397002a8b2b9504010c80c6c2957deec0a4acdc6007670025ac204fbcf9083b4d835027040595242500052e2130030 0x6fe699f5dc01d1ffa8cfc803cf2c671825ed987abfd03a740f601ec01bed9d40915766e07a1461a28324e32c1965f034b03472e012d16881378655f5210be095306e20c549a9886f1acf21c11475a2234907c0608503af0df6cea000c19658078986888a643597c06e085b9cb98106c02a220602163728620c0e9c90790079ea 0x29c6353c803cf766e04a68622160c9229495653b0d438bfd18e83708ea8cc5a51e8719864982682033a472192ea599cd12394c407546207471c3616b896c2600df6a621305992444b0df6598c21dc21cc0f4d063ba6f5f1c1a8118260c4ca00c4184555007303cf79011d28e8d240c14c1b5a08ae039cffd2803082e0039bc81 0xbb0cea34915837149a8e84350886824a25e4980523a4830709450171d9c54936011d6c710bc85eb898452a0c2445b4649d05f74002d4d2a18802b12b5b00154928011d030739c90b7651885306104ae54087b3eea1acc22aa8039bc828e8343a481a1b2cd628d31ee2118f47d56c1dd8b8dc33703d042530c9304868a0b8ae01) (l 0xf4d0c93bc860f3161a0f291d343254981c53942e0960fad704db00ff00dc87cd62ee250edc60e8acea5e13b21acc22aa8039bc8066b37a0360a870b18c75498292bce1035846760260304616889d21cab52e23195146a21811e041b951731ce28881850c9d8397291780c4a34002a8c721802c04dd4c1b814ed06747d8064030 0x49514a4478b57896864053b2082087602609fb0e9da56422cded6503ab184310ab212b2796540ec1fb6417dd0008df5a9b1ffc101a4d1a128c18dc10bf103f6cd64a80016a62910b1b8831b354821bde4183130e2ffb04c89635d4832bc47884248072c921a8579c6e782410452c7b8c401737024aad1e5164bae8fb05d8088 0xce654821fc872e86a5d0c1cb2d13b5ae02eb19939cc99031e65a6c0190265e8979db2ce00772aa85c79060c923105295345e08f16af1d0c9865874692d695346910159844a90d7332002e1d06d65211615c1a8a525e08f0645a68775e723553241194cc8646b49e844ffdc044bc74466a5a38c12ffcc820cf8c2a61b46213497 0x260925c8bdd46721a841bf28704d2a10b0096a451d68881eb8d2468ec7358a1760d5bf57bcb3b8a44ce3e340e35f5a968f258ba0d54728b6a90ac13ca09bdf44b0852c204651af9402368978e806d697136cbcb8c28c8600ba987e11c6399daf243810015470a99d085f904a8220de41f8421ed7814c1605903193ca3b001f2 0xc59ec01fc03ee7271c1a83b2287c9234460ca2db145480c09e5b0812075d807b1f291743968f02b52917868887746927a92c61203e027eeab9109286a10768a1ce651d1a497040123910e6f024a026e7328d01db2011073906a0928d1db3cb8024afc56c0ae62601a8ad752aee8b12f3285f941249c1f8ad8109286a34c8839c 0x978986e88ba1cb28d1a8248a177d2380c800932400ee17038260d5bf2d1e1d0a5a6d8718260338c2a09e8c17d823d96fef2a1676112794c324ef2c7b846e96b6a19f6d8132aae60d4a95774551288916146616f6245a2c696cb438b418439b5e088f6c284458b3f7c137438c92d12110e131a1abdeb8207be10ee07b628f659f 0x16c1b4424b4499c1882c0f1a6d92607145c003f2876cf2fa7742010c8459390d94581b608934b49cc148e608921c52b02e001ff2803b7afa07c69693982916c39848e958170ee88b003d87422e9b601fe8f37ad6af02b1a8260d0f2d2609f6b61301a8248016b16b1ab6f6c3564c9064324b2ac03d91e08cb564c90646782b08 0x60d14520464a72a68c511e2d5fcc2ead580e28b80d5b45d3145e08f3fc0c81dd1aa858db241902327a113fe897a9686a15c1855160d5b1d0d1b6c93807f969b646b16687824815e52985f48e03200246ca310db242c041844991e3141cf6d90e60d15cc2c32902e1f35605c003f2d2e1cee1ff7240d0d804815e507054c35e40) (l 0x5622064096b356c9003b841f0a50e8874035b6c28b20f64933e048873d8563488c20087334a1adcc1a28daca4081b24830ed180ac09129c82e195907ac0fc75357301c53945605c04b526b04c0f7eab41362ced6d5720c3e587a3a2e933cde54856b1650034126011cd13899712b055d2b055d4b89780e7f37438c02224d216e 0x226bc3ccac589aa39887703df03db0897169f71c9c8350a3d8d5b1d909800f60df6122248c1b14479291a2225e4433fd83201f3ad34a5a1d06fe03536355965ba24972a460122158a72d601702448c003d91e03e77ec52d1241a97122dd1558ac490cf1e41008024076d58448fd65ca0fc90004cbd0c035a9c6d19e348babe8b 0xfaf3de43b21a80c3db1afe006dc12a3b84338982488c2f2c7459975f8a07d6d896bc12533c2013c80092b080edce41a8037c05a3086a0ec9584532468af78c5b7e54e00911b2e8975f233118e2f965804a2d836b048809d577d38a22e9e35280743860030138a90a44db11e5610f44877601211a4cf308e6ac440002801a02a 0x1f0c933f82bee5a8c8c00a4c6112d105fd00dfe5008da3c12f7cb0f4745925847b58ec4724163dfcac815a6bfa0c80600d8c12a12537e8904b5601ecfa70d02214b47184818e020542a5553a9c8e9a6b8bd8036364612a3b824a1a80c3c226c2b3fa47223d8d936240301f59975f8a145565fe481f7b43cf8cf3f601bb12537 0xa5a07ce0415c4bf615581b76a83700fcc000254e98e835a68766b00a76c90640ec29565e0c67ffa1c104e1996d8113e0311d894c2659c00cb558b53b5420cfe83a3c7601a3844f9b35c0320dc258000d16282ad1e3a3dfd01800018e0205419fd12c18ffe07d7926063935b2482b0028c11dfc382206a0c615323158491630d 0x18c2c603e716af11eb58236a8b40fbdb6364419888b4ce8750caad145511823338cfb78972a0116370de0295b22b19b618c04c7f15105042618a0d815182318a4a7ff818b964a6260f408a704469d230bcbe8b01049611ecd3e08e930f844135046908a31089351400eb601017b8e70113c0e970140cc749a02008498718f80d 0x3b6069d5a22297701db924034888c9888e2167180cfb9771b35802f5d60002a025c75945819e1908dc08f47461721308fa2c0a1e735665602023d88619edc3e11594731c90e9b0a48c403f730891f50638e3701d95c032bdeb4688e0b32d6e6953245c0321a3d168b1ace017635ac7b2bae220544910996b308ab6b003906c10 0x1323249ea48b01fd802e4e406ec785b0a119381301a5b10d6112e10c610ce7c13741166115ebe170a4c806ec1df800d8784260a65381300ea301db4c97c0900b9b0bf6626c3cd8ce4014d722b7577588ebc8306adf8e9f4aa87439a842b15efc408d6f1aba00e152030139a9608a88da0079b0ea30e9f038549a963d29550ac0) (l 0xc2d852646892916afdcb7e51dc3d80822912d58344d0920642f86f0f2a64945a1490e9b03f72382d9ada8980ffc2611a03fb005b5291c4c1838807df1c1e16c2932344948d4a05003ef8e14c91c4981a540f5cac20b36c4110f1a7e7e57f03b8099d42910344d01106e55f0de1520c820de21f59b286a001b3ec9f542524919e 0x285ad921a6111331e9008f030191699f5e7b1a24a45e1af296030e38023c03eda940a0a648e24c06a01eb9a547b16ac12adf93bb0b362d60128eb03b6ac2443df94773d304de22c1a1b8391dd69200e48986c6a502801f653247126069501bb07ae06460b36ac26208e18251301ff84c23407f66a5238983080607100fb03763 0x4187e582308a260758a16af38c4000143ccf4087d160202bd8447308f6223f2410506188473d050949c8144e01c16d3d14c9584992e14dd2ce5318283d82b0a357bc902a4138cd6b1d0041808204ee44a938e008f00fb07119c98300a389a940fdc03ef8e1a7af2962660962d60a2de029b28d5e74713549a954b1830713359b 0xc6bdb1ae7196bb7943986c2e38dc1a24a4621130cac0e2fe8c40260938f828f7198800a81f6f2315822dcd10e61b098818803806ec9049c84e1d47c82609f8dc94100930309c1119b8680de06e3c408760d1a83f864c4471e10801d84fa00d60a77341fa4c90640243df8104d5a0d83c20116470024d3818d7038fe1b804073e 0x28580c579fcc2b8cd0d401a11428c06006b6543aac526c1a05433dc023a1c0198b8c0ac06768002040686000130cc5a500174759f1bf447a0efe3308a2788482bb8be075380d381a58c00d444ad113e867d81fb6800e6c45da7a14c802984a59e2e64992dd5c42f86dc321120009208764dd04e030331118443a8c9808b03454 0x60ec1d6e0488857ff4304c2f7a4e2399925e7900033019f66b0c8027e050f324b10c5c51cc025fa9043b1b82315200084a7b0061f525a9ea61d81d9732544980d41b80182da926106f3384802a24ac287882977717c034018519c4565032b08c128372a637856509411824a99e8e242878829621396bf0eb33f8e383abc45130 0x6fa24c24672a540a84b10a4e252a3ce54a81509620016a6b165963dca4515794db28c060e8370c982711680227aa46ce5414db24cec0208899ee0d1e3ccc2ff139281b3f6876056034009c829b776034127360b61a30008f58c0d8a911b452ece65518447400c2dd24eaa234e974626230c252a30d801acd01fc114117e28c0 0x22851844060e8100516b1896a11c08206f6441103532685611457fc8a0ac5d0661e2096b810b63875598ff7ed7984177f4a85001a14bd88de2c6165d277700cf02b3c8f700028699aa609b2622388830ce30bdc10046094980e4c0b8cc521180b9c3ceda80cc1288da268d19940876132946fe32f44980c1be6db1530ec0ec95) (l 0xcd75301160400984609baa635ec0a1e7499258860917947390808a12a07e62482b0d25960f1c1a04423c4617d34397538c74b3099004e3201a848d4c1c3f8a12d494116f32ea16e01e5808d864062e02d12f098d4ec088ab244d464fa3906e0932d967a0892129518e801801dc231c4fa88b64c40044390d00dc1ccaa3460d3a 0x94c5ed808b0cc1d76b9823092260158d62951e18a89d0080024816ac180c041817ec821d4f4d9311bdd2cc8124e06dc12ad8d124060122159611029134dd084b6615b852503cb3d89700458c868bea029cf0c42762949782d5e61a04561473b14a46a1c5f167671cec5291a8489265180c38c1870884978e864c007459458682 0x60904c523a05f50156f808cf040b08c15822bde50ec5cc4c929276120f61c515209c060830105290b2ee6170a7605620dbe28102c233c3b2544111b8762e6260118af38440002201a08ce106cdc048d4eec127999a6c225800b27a99263cec1c9a046a2875d86608c248c7bdcc11964c051ce80188dafcb68c54194068080527 0x8c01879860eb60d40ace40731683059483986c20354a432b6207e38474364d01c1001f6ccf7088497a00e58a98d7b3d0f99c6c6bf45847b63dc000142dd42311021810a098c4a39aa8012e338840207853009d464c52dbc4281b867a119e63340ac0afe6a00d0002a6c98d7b00f45d26050040860328c0a3999004ff530ce8 0x11814860b3982b09224c2d9efe05204bd92460b1580f0c10afed19c2c8e5003f4783b0c3afd6a25a05235820fb0096248106c567305605c09ac3ede86187dc856917053922e8cf4730d859ba03811339130d848e0fa062efd22e001f8258413398470070b644c012663d2d01e119c1b9ce673060b1a36520c22803f3dfd49827 0xa2c346072e74670fa0ec704424bcb6984a54601400f32a8c20b9a7581052c8a2f842051e664cf80c64d3e6ac003f310b912bd4c8245b3e9441ec40d914010e0136c08a188d30a5a662b2ee2f854da3e60c9a00ab0681c80400ac63d3400877131274b6022124498493a0038c4638beaa0e6188081e88bd0da348b03801be4787 0x4c569124e050a250836210366cf408db724a8c23d89cae84236d8d12e2905cc8424294808d701436fcc7d8a0498ad2520902028083c00effc560092f0c82b1a072010067bf24acc20d9fa0cf329810f629d6a6c7f8b5f1cc9000c22f146868c0303804a80419f24b01806a1294d076384a00c06e66809315a44939cca8d005ce 0x9020b8a847d096529dd28b619cd9d6cc92e150a8e60414b6304517c133f89ed08034205c1c5f0c5e62cf30d56be2e68efea774a2d8673675b32a3873ac0810a114e2101aac6280a390065e475d7d4482d803f018f864e582b0f4745847ba8dca21022b63dc084f9ab004c09524bc0228390080158192c05d0892634e582b0502) (l 0xbccd0c61470b718e2106239dc922cbf01c1e58a4ce808e3018f01ab9a0e03f68e26680c958c38908df1c4ba9512b3465084d06ca9e18e014c4cba014aa164829f844b2dbe2db629f6670b62fa87678905211d9afb50040d540a146190e84482d803f11a2e945b0ce104a8e6042dae083e013eba516c339b32d9d25c1d960f761 0x2adf56f246907fb1f1941a80d59c454d0ed316287c424b3400de4211b7143615ee03713c33475d034f199991e281c5f49864003808719849249380804d5a2190a541144c260d8a2cacb8fe1e3ace881c5b95b1856d4c6092bc0b182836c04c03165c4a5064b0acd3dec8869d80a35661906b5114e0c944a0d811475144856008 0xcdaf813b4a525c389752a2536de062cd0ae0e016f716f30068475802185856317e14a8b778b7582b18b73beb51510e3c0b196161924a525c6d9c69d80a3350073e9ad0363fd5f720d95e663e1330283b5c45ab182c2c8b6a041ca03e03f54ce9ad73ca03e03f54ce134012c611683243b5c94a5f9941a80f80a907ea998ab725 0x2f0c4043b07a0147b98c11d43114a0800d9898148012e2135940e80f8acc7a71e8620679703064a1d47164967a002039e597c1aa9e01c264cec33d9873203381a32e0b0b0c90a6b31e804ec62060a242b1daf69401a11d62dfe9f834ec0519a8064ac602b30e4a54456190e00189a872c1db6b19eb32c3f589c8b7d8e20c623b 0x108c8573166618e1442c5137bb183e18c22081a326281636300d19c45da210d5264b6388a076087181445d04501a75494de846a89d4c60e74f4076f9ac3168479bb2c6225cba9519fc42ba2b671367e8320c86da7a03b7c52a760db7ae75f0c35904523abc63477dee009f59828d5ef021245880031c530a833fd66f7098541 0xd801c2b34f638ac3b0840841938a801084006c00afc4a5440a1e4d02029054b280f81397086c86ccb1e57319443a1f22d3c0146a0109c45047580345c1c010c2c24236d3a57dd7e024314512c6350630ada6cdc1918502ca8e749709d43b032085d81442a0b98800d8063847b823bfa567538d3b0c8abb0146f0b22851ae889 0x9c40883c477c01d864b18237c2b0e20543c806a8502965e17c03415819bf685a16018c51facd5ef0fd4844542511000076191fc0ac3200d0e2473a63159ab69b37a2019ec50389e643b2458a303dbb4099c3900c7c707d99861259a15c1c03a8b19c64984d9c4970e743109d4b98c4210d5225501436fd09d8642293b0021080 0x76982aa091bd6cc57a85a1528839a0e001c2e1653029a08567f90b4c687301847e2342c868c31f2c056a8c66619340100c5a60a28dca418a69a53c23318f925e032c1901010f418813b2c18c0c25a13130281fa965bbaa1d47a0020ed31c420c6ad5344203f50294730219003116e84e4ba32c033e23bc31a5c0fd483ee0b9) (l 0x608a68028034022f4442e2e1dce6fd00688f48a2d88de2a6326d011c6a68771b1801e805387c0b597131e63120af6a4660023a480616769f6651832742ea2a1c4ac661583db94d3c0f8bb41668a263003d766753f682b946a00df696f300538d83b024a781650b44eb4f8af7cb42e1e26f6c99c6011f02813301101810001004 0xd481dd643d544891438050456388374d700a3f30f1af2119d17498dc30b321385f10089ae232f3c1580af60b2d3199cea712900535bab6e17237102e3eb9810cc3c24c88f2521548d26256c532a2b087a05838091428236fee86a5bc60a1534cd235cd32531839e5c6c9154810bc00343138963530107186629dc6c1830a41c4 0x8019fc41e5b88685292f0620392a4ac41d5590718437324b08320182868815e5298001f02c1c1b02c219b060e28485591c6090894307420c515067b0233ec836abc1ba1a400f158800d80a022067d10696eb40ca271304992003e5cac5c9cc1231d208e008c23dc32a418320186782b1c30160e060f920caec02b19e1ba04464 0x174192fa54821bc85aea169f14a900c0435c282ee319bc706c0c0806f0a43211b860e3944f29bdc3abc73d1a3aa93113de300aa6998e6c19fae3a07440301300019800a10294629c665603a45094127a428b57ed018068e0ca36ce3301069a9d838bfc83eb31fb0cf80c36c50cb4c766e0a991322b05d62161d00002c1c0282d 0x56c91ba425b2187ec232992fa5f0db848042d6ac1808804120c0bf7a9c75fa66b013f98b98c040695f02e324a2f0a51a618b830419522128ba6e92911f611e63911dc4186225e0b5602ec96f40b08e024c498422022171921908c2404629c0f14a900c0428325f40c16c5d42d3199c525601438705059f2ae312b7c9ec036fc3 0x293889d9819f9c28506991e852d436f0c1dc6513926b166e0d75f5002370594c9902bca0cbba60007c3836060422121564719585a51280880a0360246e6d810bcf86421ddee21ec3702ee8bacac02c1c0282c08a43e1f290a03004120c358237a249824c93a800234be8640302b1c53931c1b0303416d90220a6e308c137190b 0x4c067018000a360c3308d50f448a2b038050419844b1d600a8549cb4762006877baee09581c81a4642e08864e30fd14d03550b1b119498bb826278c5c49581c8400ef3006b627ecb5e438249995a3557e7af21de600d1733077f7e883c7aee085f2d5e492925f2165cbce71e94dd01609888251bd68ba345146007368ea9f074 0xc8ec0a20fca8ea0cdf58f400b98b48d8410619abfe513909b2676200361d81a919808a122a27291e7409ac1e0160043454c068b1af86f021609b8498c52d66346692d10388353a65b80160a0bda1d810824dc1261b2c440d21a52288e85dc1314a281d4f18b28a3d180a365c04d2602034019e14a34d66346692de609806a111) (l 0xe6fae82d83b8cff7028310744496b99c824c52f0cd5ff34c531a91980ca132986081ff441a00b0c80ab19c90e0a46c069a75d006ec0633fffbac1a1c8bebe8c0e479a3a82e0c41e83a25ccb9b89d4c713f4afbc2692102ffabeb20d1e60163111f4012f2e839cc15533a548ec007d0e1a9bc60f7077da4a0e7f2a08cb4d81038 0xf109b4fd05db38d31c2e76f0f6ae1308c9d499691a48b4c66f00dd801410c730007fb9be9564011dfef18232737c9ec0813189c30d06786d18202d14ec5c0ec21480d17025080b5e005619ffd4076298a62e135c069a2d105c9d8027cf70524a631834f0c67f3ce3aca39780c3aa4832265ac800dd804020d78c7fd08c00b14b 0x16d18cc4a001188091cc6a065833fde330214a3f0a1462230a3bebf18100db53d5265b469ce005bcc9091ac1d89d2921be8e65e315652a353bcb7fd08cbeb4cc33a0b3703982cb8d6a3cc1880160105a507398a4030b2132c037601008153ffd2d4c1927b919fc6a00ea13aa50802387603b321c4b93600a0d5bfeafac9ed973 0x843f8df4231a336149360c0950a56731e064e99d6002a37602d10ad9cc9ff4232731c904a3500c0d057fc42ed6233c60400b3cda5b804c514106623263f18100ac3862a0c302144d4293df59e63111d4010044140624e60100c5663d11d426a150010486426104a10cd7311e4a4fc81d0160661f0217846214f18830541866 0x11a4efaca05058e6c1858b719fee0d6b19260986c36d432062c75e261390826e10026d2816a198545c09420c1780159099d854904c0c83b09302942a5b392f003008e4a103b321c4b8050a0645a17b2e8684c2a140009da283289c02c5a59c00d7740c1a35431ce21800bda97680282169d028439acc0007fbf04233b03b2540 0x2b41747081b7ba805590e18a902ce0338a3819ca785640216d6f5613025f6c1762211452b385c9835b26097ca650213504623fc3c2c0f20203c1daa2c10e2a9e0cfa109470609450260a8328a304202609fb8440f03bcf080f410944e0615ffccc2d50090ea7ff81aac1f8402090301121940042303ddbb590402d23da801bb0 0xfa21121880cdca610ec21221360baa2813054084946027ee1042012839cfac61e878981e4241c010c4c0787b7225492950ea038e6810047564208180425cd6696131c35182109a05db0262a27304051794480e3a7857ca7e6728267359a58a8518210105228057a784704a8240c8165810c5eb032fff4f500578d5dbb0976487 0x6085eb988f252074951f900802c2c8078ea149400066affa589284e4f6145e5d2d3187c0176096cca29593404e1e18588633282c7344d83b8c2e51e2e989ec0866b988f2527e40e9d32059b836a06628236fc3e08c085e428d62950d9d26176e8a05aa51380bb52b98e1e386218a8a0b1cc665c601b69005dd47202d28ad9c49))
(n (l 0x36a4c12330afd3a569d44021c62dadeac43010399272a025f0137a9df588ca0b000122e30496730cd5f7a4c32560cc802637042dbc4c6f12881a618a8b80e7e1e362e9e0e865480c38820c041020a1829ac62532c1fd34038824945f59ac2289f282f5360ee328c6808c05c605ce629340119607264e8c10824a811800273086 0xe7b52145c594b30595b5aceb4e951cdc399524d89532c632608bd110f6595648ad680e3e462b0741e719a3a862004ea028fa7c6c8cced0042ffa0cbdad254ceba489d2a30856087e2a52b28c466857010fd370f3d881425a506580ce60a3582563990615bb3019f6006cec675ed693a216aa356566857019641a740656388b3 0xf70a12162401f00d38ba987403bb01fb9b96eae492cff5a2981775f47d164a10b5b2a03f601a6703f02c5dc7f02e077b878f812c7332b5e1c7403bb4c081cd915b40359a9895b1fe01bdb7032c995330716419c45bdbb584402c0cfbeba0bb8c125090033a46000334f816002c835492220586588613e7d5805cc7da04364d66 0x31ed4d3850f1052dbc54c1b87eb8687ed4caabc5060ac5701413ce8e24a42b84a0d22f86f0f103c2540581a0a3f00cc7e60f34792881d458f341c004f0cae0ce132090b5c283e12042827353c58830d67a6342bb83f1ee1b850dab4233bb584402c995330211e362eae00d32c0b1b10dc356813c32b80988d61284c97719c147 0xb3385b0824202bab083ec08ac1ee3c09b271800dcc941560f6c7538bad9ee01c1a115c067c035b2a1a54f83a03f3b30cd5ff033de242854c731a80378a5926de1433717d777141541671ab4771b061a28244879431e846ace8755126d1a26d996c90b0ed60106d90dd641210102fb4f10ebb083ee4df30cd4a2dca2b07086405 0x70d84a726288f2525342e01b28b834ca41885a0aaa06bf20d734360c3554cb3822826274c00b57541805a7cdb10463f1b20a6afba7c458262c8d9c0b803919818818e3a233305325bdc0ab3255e06eb781364e30011310d1b3083c8cd6ac8d92e9600c00b4f8001e39cd5f788c0e2c689975f051b00d6c400b4f8002730ed690 0x1fd52159986899cae45dd6a93a3471b9830d4e6a511b4038d6364cea514c0670001a03357fde354d331cc23033c8280293beba0bb8c3b518b0601dc4e21d0f401749d1c844588c713e93f442264e9a44c9a5080cf12546d8a03b603132988e0086f6d432ec54d9028c2274310316fba8b025610ec2326844184868c921ba8666 0x8a28b00dd3e4560702701410b834ca41885a0d101ac1c4d70a2e4c6042e001f80fb79d71c9494d0141a4038672e74aba10c4ca68672d44c165209e57004647e387e75648bac1bd8d22129ca17044bc9e5700464212eb291130125a99705a0d0044f560298980925a01e02c033fd1f24b9018fa460b0a3f7ccea3fa9324a4348c) (l 0x173a0381615140d667001ddcea6843c9df22a8d3a04171100507d0317c8c7919574591082b000fde64f9dd0993681a9800119398665b004d982dcc1484490443e8086c026c1d2ce60a4310b006823392320c7f981705616f0a47105a0d001b9877590f429e8ce67249190b82917025a1ed206bbad35ce1885a03811031705f64 0x2618b05805a824a3f0cc466a602cc611400b834e481881d3653a55577588ebc85f48e03200246ca310db030f6b83823390313470db5074f15c670a00c2274310fba8b02562303305805a824bb385256f3e645d8dc32bc55c0b018808c184e11d000064ac146fd56e19c5833fd1f2438c830c7d331cc03724cd211fc893a1cc8b 0x70022568e046067f92190c91124f4122d434320814c9052463a0650caae04a905c5c8aeb46722dffbafa3dcc7408f765582f75d8970440abad0c81497b48d9570234c5c0f2b5d68c2488500580fcfb751489ae18eaa2c0e4183a8037f0c42d0441c0619688e89c07e23be426cac146e8988038f860f2b044bad488cf127012 0x51fa261d6f1aa6999e7f23982c639b9442018bedc8714243cb16516ac0b80a69903df84639e83dc922c04781c4d12e04a904a105dc88bed8b81d0056f71b219c8b7f1d903f771019d110116e78d3fab8e34430d326a607222cea1f59882c0f980dfdd62aed84541828122e5cb9494d1782469c2450690c22800166170d70d331 0x4a5fbf24eaba4dc33ad42304e433201e29459a0a981389880e84e19e2a604e26e0522c01a0a980f2f009b176b0d010f6f5668a7301f3ce69c000730101c32560331180b157405a824a3f012e4709d0330883cbc026ce60a400972384e8198447ab003667a2712248fc70cc46044d4e22d124620b0081e56014498a6891a28348 0x95825e865164d28e71d61029f8f0980ca0239220286814d437b879193db90acacd9a5a62730246cb60124110ca6a9981703e5728ac0b86e8c8c039ae25a3a2abcf839212f6042945b48857586b70ce336b3450017327198002904ba812a187f2c3d1d1834e8b39011ec34126fba308a029a01a8b007aacd27302b0a43709a101 0xa6170045049148d4d6834006b4d1a1da4a2c34019e2b3901cc5a0c16b60124172d21a042a6a7285c003f50bbeb54cf474699f2440149d0584771882ac184868c31f9cc0001410c440e6297b85e0f203464c742a41e9547182cc146cd6230c741ee516a6e178228be2ee6cabd34d00d68c1a02482977a9f8c00d6330b81dec2a1 0x56e34c818e398dc71a24a4f600124601d3c0c3c7b3c801aa2b0467941383215542567d66ca3104528948b02305600c02101a8cac5c19e8d3101df7461046280158030327e7d3016d5ee535a1bd335d9c879b9a543ccc612d047225007b0e84092a68dc2c542b0a389853abc0092d342ff100ea9a2665a42f7eab70ce338b4c9) (l 0x550031341460d762a5a0b60f25e0290170d31056c32c07e785484c0468651601bbe769008687b8d9082cf60945e072211f6a8cee13e8d63568dc01cb530b80228e887402479bace4d2a1e6601861146451a803c54b2ce44b629a05cbc18b2c312b3100229a62e0fc703809ac6f980dfa1847aac23b4b8602282ce338b60c2151 0xa1e04340a5e0378880914a2c0370000504311149e51cc4ac065310698540b909995808111791d86b510e4bfc45b0f25095004b6c68223a6b521907bcf8d2230810a010e669280730b601254d0cac7142214d5cc02e16600266138ae515817032029891f151b12364402e1dc0897032025602298834c2e1958f4a594a32209178 0x2232be61a052fd995d28e745b12e042ac00c4ce1ccf91a623d5573123608862a100b70e497e4172666274ae5e0065fa7cbe622ab94065e420ac1c21703202982673c0844343c5f3708640535d0921ee44450c20411032392d0c340200a9e1c271d6052fa4ca0207810429542685b00d6156173342d0bc18b3cc148b0e6604403 0xc0a25e015ef0f061ef6e322df74d75d050427972f3701590824080c04d062cd2f9ac26207e1e3a849391309d40208333149ca2c1223af668ef844ca02028c6c4b6262c2143d23cc2ae3001494c58c1246630a3296516c3d974c4f0204c7fd9c09207902219a30b8aa0d34d05801ac63141a56150a2c0384e662e60101191ecc1 0x831adb1e2e0cd6311d453019fb30b92c0f258c660c61dd5302076e3b880254c634d01501ae131400233201868008f1303c8483802198a450adc9daa120e62903c81418a145dfc5dec5ddda96b94604b8db383db2cd2e7820fcfb1838dc5dcd0f27150f0f34084e4b907b4c52ce50e5942a0146a03257c95ffc4c13da2045dbd3 0xa0dca640041b95549904201e389f99e0666256dca14c52845252a9a4d021396e484d3e286e5f5a5c53fcb304aea9e0fd25ad6240495c4372c8b04d2a461621256ff280f85c9134ccf034b5125da60512ac1d78119705043ccd91040c01aae6b34b099f97e1892763a9130408822e80d18e0a43b909806023321a052f03769197 0x24f623338cd3195ae65e290071820b6c6407f5fd897e417066f0286df9a658063d2b00faac2370d6871a87ca82004d631294228c0b745320912b0988344116e1d66e3898092106598958d4471325a20a40268639fd60d709afc850664030d0650100a4e0908e63a20ff21b92e2a784c87e80125ad2a42127e99725c53fca5aea 0x85cbc0982b0c63a18e4230d93302f79cc001061302879cc621d1024ba4ca451cc66f1e928ca594d1aa898b4d0362301164a35b0973664542ba51ce8b284158145a2610a5791b3f62a3cfe454ebb6055a981246d310ffb920110c7d285c15f7333ad493a14d064013e0352b684918d15191498471b75821bbc0a63c15db2ce140) (l 0x903a14e4c504c2b0a2c18800519e8a6591825521f5c45988d7109462012201867f825524458959f598834c41f0877e20b7516079d8921b3fd560120e6af03898e199581c3f1ca7dce649904000460526310c44510d8857b29147300dc1e5017612b6e0623166b882e2d89b03921914165e8c105bb0718e5e048002141116c055 0xf13b07184cb3801814280b99268efcbc9352c801d492c52fe08a60910858a262d742a8e958c79fa1d4181d30e4e38b9e0e1dac81559fa04131a29cc1487e91a4714b16f1a9a820d9a33d0050f3e6071927762e3280e5158145970d8d265228e6393c12adb025ec9220cb3e02ab7122ab7dd3488c2280018613450017037736c2 0x9018f828a71000a9a66050dc035826219849314c730082432310b944e511024ac09ac75cc709f86e100216a8209c8727535d54c4934084e4177d9ca00d442081802620603ac3c34b0d50a8108f138c10606155c8d298d1081d8010a040696a028209c870664227db608025090e087f09cb962a3e0ecc3b05225c9b189ad40c8 0x10bf202819a3afa57dd67f193211747b9887becbc0b11e62613dc18e8e08038d0053b93301209b80619108c4927ff862a28aa2081a1741480d1104290ba31c4b54d80c901213849d838c262c824bb384980609088847217a89ea018f126408d7d80989390309c1a99204186b07653b072cd44d8069012138eb9abc08e884c23 0x19a869925841909603251494ac57b8416d904a0d1308fb788a8cee13e8d66a60a29e41a1c80392300b83a07448902879e8621c26920131cc0406c10029888b8c2219108c492c60984cc1ee1e40b8072390c701a007c384c0402452003b40106433900ab21c75d1a682e0e887a387a191a4213c420bb402fc9a13f4c721308e03 0x1a020064c76416a914350341000441f8afbca61107e3dc20b6c82509f48d0d20284003b22286a02d51a0aff8e85088058c0c738f4304c12fb8c2f79cc02d8291a06a111514230000faccaa1e96d8902dbd79e53aa4030ca93ee4d9ee007d6d892a4d78caa51575487a5816df94d713a006180ddfec07decf8001d3095d0e4b96 0xc1429e8d244c07fe468103c5b04a0283491ca06f62f1612951dcea2c1241291604c037b4b48a447287542622c0946207e397871b080ac92f68863e69b274d684a63d03fb4728754261321b0a26310310d118440c296c07fe4680a0d2062e3c2248523535a008a68022792280cfa89200deb350981d62d81a045262d5ff4680a 0xc83654e4310031dac1b61a6203d700cc831b9c61da2c28a30cf136c730021c31ee5a486ae60521a44346cc2270500580fcf9b112db830351f3439068049c220e03703f0b447405834093091475f863dad09691481491881e9e05962f1e8312322d1fc2de1f8e54ec914106c220e04003f23a2700580c2b4488b310c220b55133) (l 0x7db02ff1914887189531a1601686eac685900c23f0a41380dcf2984000c631f809e4d73108aca82a846198e7300ab21c34d10c11561ea6d61611454091900c00223dc4b6c9d43a1114ab2003e38d931e9e149188059620f7b82de175900b5053d0497854dff00186be99422e1a822010a9bfe0030d942be8031ce18b8d6020b8 0xd94156a60b61b5e9a81e4bc8ce2b03f1055a9836bd350b41b16987284315f4c1678296c89d63e8e8514d061b6de94c0658f5b3b286bf1eae343e7334d51fea0280964f9819f20012d5e4070b0024e02acd81687428d018f808984472848985c381e4e76901ac5017581e7472848981e4e643021d837d8a6810da980991566992 0xc4585bcbc394ce8ce5d2820f868d992849b82aef016c308061033a0dd64126b5162a2915d51f5250974f4122c0339843b775eaa82c4ce2e8c4003cba82d373141018a71aa2115d89932ed1d489d63e8e85ff9b7a14d298765061b0f570b40792f228b5607e20053b282ad4c4359b598412b126622b6dbd130054359843f16e09 0x9294d353059048b60247b18c235a94392813093113deac49da4c0e6a6d43d7d419b5b0caf0715a980cb4115da86bf04d678cd3550070b0024f298f418c0311bd8376bf108fa86b3088221f56e094c16c2111b5e9a83211418c03717f08052a9181840cb3510844c30c5c231c8b2a1eabc1841044592b84b637590488a0d08940 0x52a1900c045038d0b20b353f021768d82b2511d815cc09471b24480f50070251c6c84122d8f0299d4a41264a126e0ab309782594d6a6eb20978287a09fe01038a9824e2960ea9452a09e824580ab21c34d498127633916fe3a2eebdc5338ba3a0c405664a360dceb60a014e3541ea2115d89933a824ed813715b3a93141b6004 0xc7d5bf1d30054145c838203442222b169c184789abdfc997697303081826591754b40fc2dd74c4dc8a841904d43d9da636e4a0f8f40305b29445c5560e13294b11ea4dc85a08a90c4240c02bc3d9c0d63d62823814095bf124ec750f4020b100c04c2d14822d2da844ea7464a0ab530fc2f20e30a2e675d19c0bc903c4d287a0 0x6e4b5226c8cef80d115ad816820fce2f867080f414364bad0d5ef48c0c3e60957fcd0f28ff93ccf0340f832e14fff08c42093ae66117947bbab20f730f6f0f6b21c01a63f8033dda2d8b80918a8845dba80d205abc1c0b032240d219103c1f556806525874db6f38d6448143826655c1408dc2c61f06500cb320ab44f44b00d6 0x6b600a588d9870832e01520a00b697a5306d76a3ba0c73721a828fbe6af3ac05c901a22b03fdb6fa8b830c028e922001d8b072818fec7c0089e3ed7280896059218883145c15ba0c035bdeb02b22bf109816c064015e0203d8c24dc6136d51c0c05d8a53137a18e5320ca05811351607690c7dd032c2604463db51844310933) (l 0x26f430253097a07850b818f93aff96a31c0c4928055a98c91156883401616eeb304f63d004441b84f17a9000962d0327bba0c635051f5798e13c5ff0e34b021680f1ec455fd091d3029f3728e1003fd313722a12b07080f2dc10f7b18486bb513d3ba095cdcbec0d4f80113c7da9e8032cb11b3059065c02990441805b7cc517 0x59620709723668160b2431065c02a414e108300b6f98a2e457398501895a84bd2989bd107eb038471a1810b4078db380880c27044b7694881cd0883160bc0ce104419613022191436a82d0c1250eef2e730782125c8066d02f76218bd61060f2735781406256a022b9f34114c07fc035d9229bd093f5ac531d8a1ab075e578b0 0x12861295184175d5edc87a465a10709a60297107e20944c2bdf23a0f66d30683ef5c9802b4c0b606800870c7b7312d2291ac03adc8e98151d13839457de43e60ac0b801ef3a06a0a3fd70f360d2310c660002a16985603dec0f2dc118406b70d600a9e8b9085d895c06a4401fe97a5316a0b01b5fd89b90c7f00fb4113d3d006 0x30251d881a15062546f5ac45852607595172d70601443423a1b7e02ed4ae1e065b8420dea0fe91b5942ae05824410bb830af0684744e01c2bc69a234499c1882c12202b512b07a6310ed2ccc2b5f90617b501ecc3dfd6a04a3b4bf2488310256260d0f4583a3ba488579c0acd42605b06dbcb481f19cc148b60250c252a31efe 0x3a75919053801ad93ebc4115a0691abce39642235019023717cb85d811246854a8b980d2511030195094d45568b1154a81a52a1a34263e34250182a4065568104629772a0443952088f032ab408235ccd856c0844584a39a15796c7b9a0ef53ae046af78e59a84c03fa60eb20cc48e740003fdd93ccc8336dd0d5bcc5172f261 0xb235098045587a9b583240650c84b1fb2b2ca25e5c0c145416781bb2176832275094b1cc868546016026ff21589d18182c2d11d10e43f0dbfcab1d1d718364c6604799904a7fba500a03123320ce310e7c07dedc1f7206032a96b1a0c1815b1993a0162368025a23a0a02816041955a12c0fa9d37a9051364112c32ae509637e 0xbc4c92559009cc1e5548a86a6c460eff39c1913088cb25d6aa852726018c45cd32c0c2066184c2e5420004d21fa8bea512331a8418287655c6592e95e03c16819273c0a26131d8040110e111e51154ab615733604222daf0182a46851245153cabc66acad83240650e58c84b0c921307322f3612951c54edd232cd050b1dee43 0x121c8a97500440f0e00b688a4cc2ee51218040938b0adc6554307c4556e2a03c380cc2ee51218047160920d3fe92e1e687062665ba6118cc2bf311075e290035cd32c425129e6d9f9340d5e730c0c0402f14fff32009a701f85a1023128640c4cc22a1009cc1e018802d2aecc770e4ce026599004e8806609388c0a57232c764) (l 0x2a9d04804a42712c28aac045e7dc435c2584186b354565858e110dc014a350165863d983b7881a2cde354798ee07520c6683808c07400cf1d2b2c830adee553987c10955f70a5064f2460b0002e86600b2bb02950b4890cc016576052aee02da0788712e4e6014ab1d92f132445bd65a0c822c20626aa86a1071f201b61f061f 0x1680f00270660aaa447519d41e0241a41304550c05e8c01a03f600a9e849a24958c0b0cb0507061b35300cbe51116ce14a97e11583f30680954e800ce088480dc09c4b0cb06542196bb4f4339d48d057fc83ae03f11221a8c6a5a11b431800d09c799988d01ca67d97ec078e9e821ac0bcc880d66a807e60d0019c40f8280901 0x2670194022d14a81448d717198770283e644c4a7d10a01f76c620328045a8b8cc0145dc02201739a466c3865840c88e250ba76849298c2c32c1401b14c57501e0b41080888304c0ad946e7c2bcc431899019bf935cc52027e3f1642bee8eaa07c1ae44951a540330d492e96b11215f37c95ca6011780cc6844a0a076804551b5 0xdbb5b8ae280366bc873382c03ab1821cecec2c50765b0064e8dd814447504004cc80a3e011498407a14439548c0c0a0100c9cd828c54660f32cc0b4188ec13ac73660135661670a54bf10e409080167998b4e1747124c93b40d0956e70761b00992f0a0126063924aea0b4108440452d6fa29913e6a83079a9a1f0e1f13824c9 0xc520cde0f2868cd0701630099004c13f479573e0d822528d4a6228073700fd80e3788e505eadb4a9b8037caf7b12996482b5378d7e1159140c834a3a0e701d41302c010aeb2f4e11fe0203c7c01ada500530f8b4f8d514b0661630e24cfa385495fe8a8b47425140ea1650a1b1f0a82501095b4c91062165c3f660c3b84bcc5b 0x83809115fac80d2058505c84d6022031699842304e63328b9d10c0c0262ab246b5085614d298168006fb659c0982009314081a8182c00aa8c7be0b28ca8041e028b8723a1aa299d085c6595c7ed040df0237c70a10b0f009ac71051716f63d012192733609560160f2cc0b4025058659c99c4ee02800c1071574407e0e4dbf40 0xf03c81ad802a7a2e2b762beed025c9b57b90f9568008414208181e2e41413146134108618a804f8314d021904915b6dfc9885c5f40c4f53254fff748debf900158a4283f2c127a1428b3b905a275e464133456802628c268210541e403c981838d73b4d03e0c12d913546d50898ea140c3188103274a626f56a3fe0c086240f0 0x7c0176096d4ad7250f00315021103918cc10c02b9ce838c4f5149e62ee3019cc259b4d5f748c0038be3c2c0f21e0e11fed5174295d58630465ca3833e8c2c42ef38e901008176a0986514605db08430c540278407a2040c086735c9b560f002c082c0b40130f941f0420a804c5340864125a0320b409b622ae5000ed5d00c17a) (l 0x219c218c22cc391c990d20dde0efc08a1e10948c37c14e04b1a1a60681119b8248517113c63840b3e930d0067b7478c4f50afc02c74120409a85b04506866690704348990459846581dfa70340370cb1e3625088e3c20d81faa6022859cc89ea3fa68c5172f663336378c8f092342abc5742081825431ff7304a7e41a0980900 0xf5e9afd2570831a828fe67cc128cd0ae0ea19432009a071041898f7ade3a206a1301141a0990d65c299c1280501b03f5371fb2ad10e0b624dc01bef107322481e3c47a0736161894de1431402538231e8d63403996a62623c49933c2584186b2bc124c40732f10af3d44b7ad301fae70af287d96be9f549919251e27a9098a40 0x4a14b77d57a8036997bb17b709531082e9522a624cf1ea1fca0c02efa6d069fe58cde5837252982619a0599404e66293f681f1e7c8e2a8e382671c4f58b1030046132630cb059218a88706e108332d7fe17481e00430c8319801ccb060cac261e74250e21063fa59962201c6a8c4a2b284c0c8b068b3c46f0aca130252bc7043 0x6d4f9aa0c1e156849fb244a63274602391ed40c4b1c45ea4002596046fc631a8198e6adb38d58408481fe14023148d182433818d1b0d1f0207032f1fc21084202392804a454c4ad233c0201c200b169457b922e95a00cc12f91c541340b0336653330201d224812adae32c33bcc1238aa40b44a14bd7ac9447f0845128024060 0x684b211bdca4088128415819000fc2334cb048004b1689528c7be3830cc42f98c4565a2b46fd03908eca682845e041d2cd054a218198a4755f91a61ca0c4b4c7c81890065e4e515809331841f3e8bd2408024e2ad40f9b4dc84adbec17bf33c1f2e04060d06ee88d200b62af6255d17aa8d1fc21141804b58115c114c3e4d222 0x45f4b29464a60c21048534d6a0fae218011b0070132a53688919a0e0025e026c1e0d08e015c03801049e28fcc8708b6feb08559338b080d188cee30be1b665216020c5b0ce4ac1b16ce810dd1c9c9604851150469852e2d4d1a283f546c47d1f243e8dfda339392398e6182d5f4da06c438a58b78c1303dd532fd1faa590a37c 0x8a6053410addb020514d3a894c76c18b0f057066f14d298ed95ea0817f312ce00ce84377959b3980c2711c0e18094c0a6ad210c22bf1a6de804513a5280f04b1b71541aa8edd6086ef0298759220b8fa75501c14899c06a40c8f3a929ece8b63ac94c021b630eb2bc05b1bac82571636154f720099c043d4a82781b1095f0558 0xa11f45603eaca024810040a9634b486ba72059806e6137045b34d44b21b025acd6a2b766137045b0767992e9635e93e2828b3119e1451282303809e68ba90a6342fc0ca06f98e65268a806314a02a580997cb17c70fa72b8849025ed18b5b020b02074802f1280a315d92251455c0629046f3f8423e2c0204c738258c0428307))
(n (l 0x25bd69a1880738861a7f00be78081b8a7143378242802e82304cea006111f1e20c4ad87cd84eda348abde3e87d78235e9024220107346dfe01a67da059044f107f622efe0ca2db7a07411e94d4500b6873486429314118a8ad0622248b2a3cabe61966e21c949c295ac4a0da39ab20d5afc310dea5e7a626e454214865583842 0xc210b638d3489ce09e8c22088d14951405e057d05899c3a8b9338c336190c58e6611f143c09670102b920022da19b3cf1c0e619804832c8f6a1a0d2200afec52031f4bfa1c9ba8235e909730040ccacdcd4da93152207c9ad40c48beba402fe9d34356010497d303c0a00ba3750460989731d400e8adf3288651bfb99148b354 0x1a545f8a3488c22d0500afa04b0f110c6d869b702ad4e687414684acc4081e0d769292106457ce420133cbe8116eef41e2a49700ae7746e0ea21903a02c46ca3101e2e28e71681a2ae845c269118406ee500afa04b2b8ea2b4c8618ae258c996db0d3101c7cdd0641aa8f7968a0f30486600ac06098d434d647d500d874005c8 0xaa1decd3cdd18ae3ecc73323831232da16b41491476f074188103d93407153009433b4e0304c3271b08fca03ac03273455a130dc04ac7418800c5813000a0199baaf531e96804073ee921551c581dce345040b2a4192e2ad7146912d07f927480609808be63df204612f01cc50161b05825abe8c5f023601101ed38b025bc5 0x617004ca357bdd550225f53e6198460229b4a39ab014d0371201424606025c8413a2382713f48a40f27675d469d004b91c16c9c91102fb660b81104132107301f39a43cf9820010c3300d4d951cd581703cda47f55a0ff2100118c74263d2d0015723da109e8d07398117c61182d402be812ca42d033d31e8e648cb5a00caf5 0x2675046f048e1480aa29790607f8d498f1c0e6f9a4405559991ee0d6902a0501e034194598231bc2c72a1144cca020e115ac2834675046f4ab36131865907798cdfda0431cc51718d100cd137920548556a29990fb700ef097b4e4b64398b0ca45bc3a1146086c104c1d2ce615f534212ee08ce18b34109e8de73098b4bd4 0xfc30c83650e8311d5a9108d04f40a3f343efd0321f765a00d602cca3230978182d405865215158500e756a4423413d028fcd0de86c98bef87dfa06402cc3eec612f02d0b41035cd09405865215141e2c28259c74213d254067db6063e026cd3101c222a6c025580a3be82604ac644968d94621b60dce19e1141aa3f8d00373cd 0xf44709f2468c6bc8cb5a0281bbed83680d0516c9afed3f495f452182e4e19c2e00a19a1c091a00b37568c228004b0f110cb48950232204c19b61a619bbd00eb33445925a050cd1a2577a185e0bee8315120fc6fcc22377cb597e35308aad9881d019103c7d9aa250635a097f0a48a39cd156ade370fcc0e5a603cd0327204578) (l 0xc257c3625194b28c2164824c969f02adc85e09b8a02c32a502590cb8b065eeac0279de49f2724412c08234c670c8408b982b014c03fd88a1a666402c5a478d534ccfd764fd334de23c433d0dccdd080fe60a959a0f3038718ccf0a052c4bf92adab4640800dc4ccf38b537810bda32790ea84c5ceae4175840f2742711f47991 0xafc0fced611c681f187e39cc03775a88a45b0bab1f36261574013d25a00824714b17cc1d550221f6eb5100412eaa9c9398dd159295f4261d0226d06f0cff90b2d841201069586d6ef2b60d7a07c6009e9c942814b05f6436c1ad434ce0449f22d5cc343f4ce368c4675605c0055048e1485026b08c1330c284b4219254038117 0xc9002e161bef02a1add51afb05071af852b58ea84c982fd8c5f69b2a88a7b697e60cfeea821b8d7d9c687540165510cb6125620b804f2a8853473c4bb9b822295647184679946094c94243c587c131e151d702825018d452772d0528d31d01620cc434ce24835375473b4d79c8643248d55ffafe80c1924262c0c7a96802412 0x986195490aa51805bd212fa4c518894adea4141eee1edeac9dba1ed630d9e00d328fe0f3235ff0067a0243dcc66ed0e1a686ac3375d00db0474561150e44845d897be816782378a35ef244b50d0cff2a479528abdac64d83808d6e1004220d6bc509606e2d3f402ecda296754b8402cf6bcf6bc0b900f17b5e04d441e210b619 0x55a07e57a90506208641e6462f311155b4cc1e7fc019e0b136800d15908a538a54beb23487002de42b48262ab43343110fca6e252b7a905016981e43f3defa1f967397bcab26bc74c5140b1dbf3de40f205a61f9ef7d0fcb5646a939c8dc4dcf895f25822b3ebee2cdd49fad1999189c4b986202e84320cfd77c93265daa5811 0x14c4b7e1159baa5304e2c3f3c163b62c06795d78bbc62d804c54816cf26255a176487031b812cdd41cbcd5218b60101a6d8b019e0b12e680805088618af0190620b85070b08c5404c20809f8a7798c58c4ec910cbb48dfac808b26718261988563a1199486528e6255a19e205aec8c5487031b8069a5f591a438016f215a4131 0x72f17fb6288bfba2ef7cd0b3f0fd3495a348451b7643565fcc178defaac85fbc5fac00fc3f6d0113b65f9c38ec3f5c8d21146b8b6a952c7cd0fd353682cf107dcb40d6902210265c11d07f16bd200991a97d21cc85188802de904c5295d060f37e5681fd7fe0508dc414023150131ea414720041aa46e23916d04c4a0350120a 0x260f1c4f2ed338a2ef50ce45bb108602200809ccf031d2e0c7c3320b478245290800833205426193b825404c150410246d58060a104d18142389443008647cc59f28132116d085a6b443071e26298669d63160ec4685221412ab21301424b55a02cf87a38c0387eb8c019d81088fe0fdb6559ba805f87a18bff842791a48af8) (l 0xb884b07103a5253d89700c868b50923827d06751845ba48d53fdd93331d40b3d913162491d0100492768262dcca8cb7214b07ef93f51516a6c59868a01c781315f789d06ce2630360bb41ea2a0016a9280a967c58040a9373f01a72a422d19050dc57526241428a5404bfe02ead0275b340a139c9f441428168c21140688afec 0x5f06355dd601e8f73bb100891405885a6340782806308b26bf00314ce853ffc4006eb34058de302491aa88f4097790d8a24127ba58337cd01018c0e80b1b288ef28914b07f183855f9c19d0a7ffc5a9c2e3356b0f51272d1c80d8d5d4545a89f13f411d8b08c46716b2511e619864c2f1f091ca618a7b07888a8a05f80183cb5 0xe3a193590199a5f247ab463f9cb81a2e96028431430182848cc750301e81932407129617edb4334050c127e932424d180b0ca8011b2ad0c23457bc6427e87f397003068bd78c127e9002332419028282f76b44308d014245d2c72059b8a60c3807a3dceec48e09f551fd41d149a280b163464c22f40975aaa6d0eba449453da4 0xb5eb3ae963906a91c0a8ac5ae6346182402140533cc66f148667180fc490508c00f90c1476f3f95fd064030d78607c1c7c0b5ca93fa181b06800f659b8c7f181755c6fd003effa2ad70866811bc1c7c0b5ca910affa5c830260d001ef7759d6d52e119aa8b9ee644fa52d2229564030a31cb7008c2402609f9c7698c7d2798dc 0x628aa51ed08023a599fe6c004076aec2ce074b19e6ab6b42003bdcdc7c8498d5ec450cdc3a4bb4484945528f684b3390473208e60056eeb2333dc07b8f374b0716d33fdc2a57500245ce6604670cc027984fe471524543957c83635749f193680202634ec0e057501319f50009984fd4281e63c0c0aaa7427d0806801613e5e5 0x1d4d3344707027496f080628aa51868011ed2c44a0b230187b20f88d10c146af7a8492003011879ea7018066b17a429106198b103faded1b30d0498083b0b30baf700083b0370dc072b7962613e1ccb5a54628f838abf05a6461d2b342510807c849c6679a866e36a42180c5a8499400ed41e2fc3ad4fff9685d1339093a49e 0x95a038d460a81081205a2759460104c229e63e28cc5b93da0a07f90dc8b55790cf32e428a5cd0f886e411dce16f8a798c1067f991450532b360f1b6710905dbb4c3c09876a898f004bced0258ad368d461341501aa108120020928d5e704c3308a263200a8e6a49a8ccc8d2808c27013254004208198a80900988800a392924a 0xdd431f0b16b44f827a14c330c8c5533901549752eb1ad44c079b84e9c274e0ca38e93c59261a14a5dc0020333b01202331011476525942315013003061282de512291a6b40cc0802443291d5495598e236802802059522745dd714060233d4307644c833b38010cc847452516423333af345b909a706130ed53ffc8064650a1b) (l 0x6e1ab46fa1d8e704c3468221b0121612ad661b000d64e8c8a4703b036080048452ac800dc6ad2d43701fade59be876078a4803dd519cc9ce34691f451f8c1306878a3ede114519a666c0804a813102adc1282060d9b0498c1cf097d0c0eea15f804d8da1bb08946640a846098951b80084c7d72a62b5806940286062a0420481 0x393346d0116d53454a9b9152241e7b10dc3787c821ba58a6a18e67fb8046e91982e8096455dc862c3318925835102147a52695a320c7c1a3e40f3ec21cb0b0a91668044013414dd29683e0ba2e49951ab7694572c31610c0b14b48a8266ce96b91e54995d8b577c023161982db1069203a8685010044cc934037d3702c32cd88 0xa34a00491a0fe2c020e68dbd6595db15f6103764511d80a3e130080a6019040a51f15a3229dc602619965a36127148601c82c4b5036140188647cb42e899b682a54481d6e52d5d744522180720b12d400a1c304e16d0b881e0d8fb0010f52559509c526582701991e0229684578c6608c3fbc38fc265ccd745a80100687c3b40 0x4a3e2818e4003c49579321992e031939c1d92f14c41b050506161e37984015308f62b13288fe244021400c76b524d449d9c0d849212b60d2360f4a0293b400c66bd2f5805c0087c27c5050780b08986814006798de363185063b3994b51da4545c033231964c9ce0ec978992aa840114465ddc8c671894567f194420023d83fd 0xaa39f097e2780a91b076915007b862144a4810051f305e9683e0ba26621832707fb2b11fcdd93b000d182b0ff3030368287c5bcadf47f07179f54c4a00be6589322b122094141fec7c03035064a28bbc501eca01859f79881f24092205280446dc23d99445623f926ab381b023d99445623f9bb276028ffe6be2d22010020181 0x35bec8c1d9330b106db1cce048e25a0788030cd2acd5447a2490fe9ce0348c1b9144f4a3a5286de01440087c0b5829b0f0043f31dc676803dd49222454f386c0800669564579e69e073008445301051925b3691f549d50d059a769382d4d0f881e4b02cd3c07d13e688b4ed3834eb1cce81d1f322007e1f0ed8983350601814a 0x72e012d18c9e2c74504de0515e0dc506f1bcc200a99248d558c07611ead836892b82106c039127cca50dbc1958afb5a89998dead61dec74058a330f36398100888412d1914ea9a8a5e23382629964e2e9bc81aa3fa93ea51bea84a4a121dd520751228a0cc1f87f784cba994cd224284822d82866851ad4d78c3610197ceaa7b 0x3cc10b9a14533c207600fd5d283551f723e281e40a0c3fdd4da3f811fd89a409724a90088db83c87fb81418fe240823fa9b4a90095d081d83c679581e465c8515892dc8f8a46fd7240638dc8806d5b04020130589a13e4b64f94f17f96610d0f04c7af356b68d461343e90a80d5084c0c32998e611049004ab108beb034b034) (l 0x54a153e94435c850c0e633511ec9202344186b0821f0f310d3ade2018a5e611ce97b567ca4302d2d202619804c279c081ca402940a0b5c018193340508a2fa7143811fa92ad4748c2c484538280f189003a1868bc50660678fc32a6a326c1c6a5aa4de95484800c0f3d4e0300d821f2f040824186b1102f48522e687c53c2b0 0x8201016a0602304c6a6018077947b2468d009143ca88c080580d8ec0e2c800a4b3801804080248255a9b80d26422c975f105dd0803636082de908c1300c1206a68d1061ac28804080256a1e6218e64129fee9d629818e710f9ad13e218e682d033067c228980e44105289582497d0ae2168d9e069d62a035412033049a503892 0x29920a96cadd90ffb09a3005f1588fe5be9a2932b793c893300c60b0267c15072118270311da79c68ec597401503fb463c80255867b148819fca01827f17b87fbdb11f83516349265e4aa20082cc583e629824a202a2b107fb64e2cded6c49b8037c49a65899ad42006b11a1ec88605883e27c13d218168bd731a75946298672 0x6044801862122c036d50215f66888174fcc5268024387ff9506cc30be30b6510615c03ec6cefb34b99102e8013ec48ca5f905c30a61f4e309e1555e48226804d382e40fa1c805a51008ed3a2791092b069b5e50ceb0040b03602a30009061c8463f2ee2c62138f388dfa1db80c1138c25a23151240d8b18801dd9455bb054d4b 0x8c6279303a618c51109ce898e2b4bd11a0134e0b903e87258e94431c9d117479124ca880cfdc5ed88b1f30ce43f61a6f9c4421730d76011b9704ff6346dd2ac040c4580064119ae1211a2c00032f907d02f43614a5c5886aca986310075e6954138e405ea2209daf38a9c06a40ee086b1a2568100064e19e4b4bf91318861726 0xbb30de819048f2fa8fc067f310d409732388ca066664b00831832e422314432720ad2d1804891108103108791095724c16b2f101c70c80b819f511c7a7c0b9a828084818041cd1877910244993f24995e880542901fe2026201ee98a22324402dbe230d68c96f8bbf4062ca22c74ad3d24279300c664c84c554ad17a52e97921 0xab7d5d92020ea8111c2c88ca94c034854683f05e268c16d892c01842460908807d0386a0352119a2188ca238c960ccc31b9056949e150ca90c0802b414809f918a2e58e88d430ef8ac32c9c605bf8861e708010c9f001c92953cfd0c02e2c24baf153a2db124cbc9544c69033e2d621d3c929049701c499792908a229e04930d 0x6deaa011058100882f4123ca506c40c803182f53aa3e9f202af0ac1278fa05eb714c61da3083a3cfe5060f1c4f48ca27b8ba807e236b18d7e36dea9987b540f907d04cd95af1490c9c8010323295a0d5fa074d150279e732a054a03323c1973f52558b5886110c5d1bf2480840c58006842964c3b89e5d48c39a3147f053f9af) (l 0x6a200ded2634a2b94d484683f0d1858b4c6c6fca704c61da6349fc79c200741f003fb01501cf897929597500743caba111008b4503604b59ad456ef6840887e3af344404cdb62f1a01431bd200247187f071b08b62193259f89c8540e70261c29a2a5232886045b239490630806c3903180436442a0276be44cc1c9dc2610747 0xe601985521e01a5b287fd9104268c017c5623f96fab7924c9f001c2f10957157b7912828055792202e498a91c8240857a216b54d524df113c203e980633f31c9fc208079c3902a16d03f83ead18a4810e7f32207d024d880d8b3f04c0602a463d730206135600fe420102242aba16fe80752b0bf47e2a8029a218472234800d6 0x19720fcf007dc8cd0702207d01301aa639208333127d0232992e1818de122ca810acc43bd015086009221f99dc31b61c24c417a3a91f4d0e6c3081f86dfd6598830fdf7a837859bb282390d0b350b3cb88f0700231870cd8540554ad20392953c0e0409d2622cce74ed12e13aa730e0192323b018861abca408c4322e82d621a 0xd6a0a5300c67e6173b803c4b8ba2732a104a0c805ec927902073856809f91c577c63a400f0145c024d0f929cd6242d0320b0318df224ac73032a7c6752e700993c14d665145c021c1d159509e0862ff16b10d7300d4339a85aa020564d525c08469d50c671103e889172614d5400851f4085498806580096024e690d89843680 0xc086d3b4c61531f817a047fce2b4f410195006367622281901e1d89840fc36fcfa0d880150d7b42a01508dac1e308f110d68fada16d6fa10943ca93054236bb384516c0641a0affa0691a22a1439103b17201e51140c93e20b5b30eb4ba28e024c459501ce8965151b37088efccee27684bd8455e41930d5f728bc87505a39d1 0x61902c0fcb4c2a0e47605ba5d0451fc3e81e533029536de29174010b1142dd3f87603ca29516e8a22e87693aa6304ea39d4ea831dbe68183c64df07d494c46f4b93986458db67db1124c35a14137a8917babbe07031749801bae6020580065158855f0a6aa03029054c02611c818c03c04366d7503e41f4220a83e45403b8108 0x114b96003811cfa0192535211a0fc51868c16d812af23c0eb126010f033e19234580b1d118bd4318093e02161885402c0fc0a8461131c828b9249c544335605aa6fe3ce4e701831b7f0a9fdc8601c3b95151982e82dd1ce9da0402884ea0afcc49adb54e03dd8ecb188f1ce88756409c0368722bc82a0a2e1e184144e0f12e4e 0x81f41ebe9597aac79e92562449f84128dc0a2dbcbae6947f2832157202fd6fe8074157b22f00e69f34d0170a2f159d1f24acc12455aa80782c23451868c31f238b97f406340d6a500d42d1552c8c1da1b726b504a349448919286952b2a03b4043639a841260c957963becd9ba068a2ec6ed6b9312e9597aa8291d695a401078) (l 0xb30c5dd2e27c1280bd81846945357fd73477f801258b1b189b04a70dbba792117d4403c402d9305545409544f1fa41881ddb4802803fcef00308b54cd649da0b8771be4f83e30387805355179ae40cd201d29ab644201cd05c928d6a3256d0a8054236b6c001928601e3930e577a09669404917fe1048eb30305139e5fe74708 0x4c2908fd0f414ea2f7fa02c1482067e15434618fadebc1b8731ba419700c10026ee1885641f80407c0560346f90246c17c6e8a3c00905666c7ed13c980630555ce01970b87915a640158173730486b29a9498822fc06d2a0c440bca827c0809fb5c12d982b3f3a38771f27c69da40cbc1da8962a6233884e30cef800cc304de 0x44b208b11bc2bd986757fe61101d720a78aa17a5e699a410a5354201cd05cfcc88164117df081c5fe42ae41bfa01d6c89a517ea101d487349a02e6cc206eb0026cd052cfd023704a76fe88557aa2fd47cd910817c40328f95ec8eb433dd252908b23d588c0189f09af0cef484698bd293719de38b97e6333903309af1d02cbd9 0xc026fc0cf9e8d09ce1d317b85c02b00c581e458d5a6403e0099f80c9641017e6f90224408198e816593083eb84ddbc04a827e416a0c4b71763483c8202a38a83e47a069831ac40ed0817a3759802f0410db99a0bdd73c60d582956425ecc090e022e34026dc40fca80089828f8014f0c0103b34c800bd0b3719d10dc066d6c2f 0x205142c3374832e5415a5287ebaf8e000a36281f468008b95e4fe12601e88d53f1763483146698bd1c676f96540777f19e0137e202683130cad317a2a0f012e813763ad5ec98353f20c505a01fe5b8bb1a464c71be0a50023e45aa2356d4e98b2b95018c9e4c03182aa8fd7e6e9065f92431bf4279062208e9f0633f3ccd3f43 0xdc00f02458b02a80cf8aa96573053208d80900df2297ca68e28d09054063c412cbb01ddb60b2a006ad0f81f804009bb6580fb0143c0270c590331ffed98085d7ba34062ac6cee9e1b5b314e01f622001a81232992c0856564aa9700809846015a1f0ccc12d97be221f6c96bb2e2fa659593c971300c61f0595e534694ea7fcd9 0xa382aa541e021a15ecbbc63c2e1590103662bc060025403b4c1a2f900412009336776807fb263aaeb720b44f0f010fb0776c96bb2e2c9e3a2b360241396928413de910a42433674c279300c615590c6d015dc063aa432a09405ef806841b001154f2b574c139607d7009b14682c94271d9503c6440b036002754120091d1402d 0xa01077a43bb412ac240364077d580175b971520e509cf32102ff05286cb6cd086b960b781fb3a08064414c7f2a7d00413dc6e9b2dec366bd008715a1ab18c51f0a00133350b04abeee1cc709065e09405ec2340cf80a6194797030c1e316ef90a72ac6e69b240129e4203e199f80950390ef05c2b20f560600262cc543ed4202) (l 0x88338831bba1a020be13a60c36c2a505cc5f8cb4046df410545f2395d86439adf01016478ad0c628fb0c421105b6a47b01d715a023618dd07308285538f51364077df8051764cc5d84e780adf6315e9404889b89e91818095ecc529c107609efc45a31b4412ac1b220aeba1071b991690864548ba4816557f829410c20ae0d93 0xac00ba547cdcdd75a2612cc116b1935811f164e0d13cb463d453820ecdcd8448be515209560d92f6bf0528bccc69911d98cf0f1b3196318e0106539563523d86c91b7b32547ca79083e820a830dcb697c4c2a20be17be4cd2108884a96121ca0f98c31a0bdd774ab012cc07f996b0000c88338831bba562933441ac68152c243 0x1f023e0a9f4308050a81ee2c1c37c0360026f850b5d540c006ad053009800486564714a40b1993102424af8a424b68065080bf40bec5fd84eb8253af554f09e41f7d58a918b172116473a901fff40bacfc0b0528ba2aa9ee1be000d5a17830001108445388d285ed6f80481b22b8fb041d84b70100e5018135650b57dc365c1a 0x6881faf746e389093149401b6f92b48a510ac2f44b2038419f8047cea57ba3401da20de45017a3f024008dbe809db3ecfb8240b841da22125245101ac08bf58f1864556430c6dbbd41c6d7c565617213b62e1550a5c1fc94a1100976909b9a83e635c156243001a0bdd00c8e5f2086dccd05eeb9e076bbd42414a498822c3ac1 0x640ddb333f4185ca510a5e905918b849121036242117046e094e31ce13b64891f88aac9acb84118266990a81af7f4b02117c813a5c10530dbb16f63600200e8f02859802fd76cbd50060603209008aaa9e4208f9933e618e363c61905fb155da491954212121148518aa15a43f9155a9422018bfd02c8a808378c6f8d0011307 0xd62c003740aea28d57b4752a5113ae0903c3b1706a6a5e101e044af645f20956575005b5ed5289bd540397c04f020d621351408f8666293f158f9b619093b097e825017b1e984122514e534fa74101fb3668284840194203f15241cf6e1ab4a519104adb08ee1bb043406025f8b2d7a707c02b314e08527212e1244888518103 0xaa333a016e3181e042e6004c3700278bd29c28e209ac640bdc127ed13c6c1107317c905550382537a278d824d503c4155ec8be402dd33a3193e093d80ff1c4e94026c1e1b5a0631d40397df215cdf15aa505dbac404597c1ba593ca73045d5a6841b0b2bb75a9494c5208df2b1f84912e0504a3360e8d8e51a0fc4840c7eb145 0x23e1998a4e446c694393a5386256c25fb080d0a536eb597e4c0e6844187a246060332490609405ef80206299e52a5b48903107736895d58400c1044251c002d82003368161964717e5639187df29410629a0094f203d4b080af1d48a95740aeac200603642128e0066d02fbe528e090758206c12b41ad706a6a4128d8f2c8416))
(n (l 0x78297d14020d62c20822bc149a07c1c2003095a8a771251352188a7739bd4ac6c045706a6c9470e0b18c0239ac09a0ca04041ac47c113ccc5273e026a096e5401992899259640d510859e5fa49806324a064ae2b4250233ef8080213f029160018a5ea0b911b1cb86256c25f8bc6cc0986a38630333e0ae0477c084622916117 0xc778737aa4896c8045d045db37c528e0b3255877807ac023d308246060b25144c1280bda07080534b141201de483b80918487b7f5b41ec6dabe80c609ac918eb47001d364b6404481450294cf8606d6a8391509b02c54a1f4220319a94a682a1010d09f21f4db96d02b77b2a2f04cff38e093f68c949193c239763736c17247 0x7c0a3e9b0b443c0c7b8ae04b7061b030c2ac8c40382825092b72d09a8105261d7e988ded97f104390f22ecad0300f46972e0789048f413501830844b208209405ecf825aa011498c21d084c799b015cba9052bce15a02634210cf8d9947053f1be4549dc81d409b84b72a0928f9096429038e1be030e53c802379f80006f4844 0x84c70ac1581518a49d2020baafb8fb012355aac024e9d9450340273c043eaf84d9930040616e2386aa2ff44b7560f75031b507138e54d56176db3cc1740028afb89aa1f40512830a8049b794642c641c68048024be17dc100e0afe320656dcd5d98ff18fb7a63d7860aa4108d2ed2c9a084150ad6d18247d8392b55a32049193 0xc87400280a250b06d01174259a0558d8a88e564fe2f945e2000245d98a1f6590e4b4e90ac0a8fb008024289e175b52b540603357fdb2fe20860201f40116125639293c8bb2b2a904208806982f46c2ada5de79921d6e281b5c220986bb50786c01504ef9f459001006103098e1583912f5c8fb2883d99e0a29b002001ae7d0e9 0xf22ecae934d97a3e4a2ea24ac31600a9740815525a0c0359195b46264d79c95845b968aa3e629907f2c7d9ee45d594a375ca74f007408fc242320f064dd84f80ec429363c2a4a860a288bb0c01d28487dc0b0011b0b2b879b5cb8f50408682f113d489cb0c372940b01e06c012b36a8d04946c50780b0360482eced0277cfb2 0x81e0584942a84a0bc06aa570a265683c1d0160190b8793f37c8b2f8cdf012c548c446d989c6e9251f2326f8253f4c46f4cb080390f36071c61f800c92131c08fc862b00c06717bf4681d269c2947b2092d4f0ef403a160018500496a7877a4890b0e80302230062d33d02f24a54f00758a07b40905851800c102a8ed97f13f31 0x647d84b012044080cdff126cbf8821a65b8c119c62241763ecb20290204620486093e0476ea83c048665aec7d8d9d9074fa01180303338b06cb0c88532fe20867a154f081916070727e003b2b24823f2b1224d808c149b3d8272239a50580f0f18cde131cfc2e190b05511a1a3038e189a9637cdd2edc4f8f8ec81786f911806) (l 0xcccda3119c0e386b1b65fc410f22ecadf3b19400049191140f07c817a7613e094fd32a84a0e450ca0015a8122ecc503da7d964392d3a42b01a130b20bb096178267f8556423c8511761803a5178b2170a8f20d28a22ec30074aa1915a812212a32178e2b67d6002cae09f8bbb44b230006cbac2570f362c00cf44f60538ac944 0xa9e04066da0618ffa6602534e94c209f4aa0b4f0dbd996a320e46cf32c3ac785669f358ce3590e19bbb0eb09962b805a2106340172025e4890f009d227616067af6a3d41e3030006d016d274ca302189f879e3b68fad2a037b30d09e35f48d002437774f04d4fb12242c1130f134a3d82700c0660188c2c33280802702c43dc8 0x43a057026794a070a1e00c706affc95b968582c60106229718072b340da3779b9b484ed7630080629781090cd211f8bb08780169f37c0c7a80607009983c1087364b64387210fc2c800c7a5081696171bd559e8812767e028047b643c2c2c720c4270140e3590e1841e2f1c0600309863f0afb92b72d0582cbf89c1886360022 0xa3005554758f8303802058062e060334f94031e8d62cad0d28e82942cb6f50d28cd4741530753c6161ac456aacd03713ff3e0c3c0104f577309d000a8ea38c723862a1136b10f4041f92277860d005c8097af3150d180733e980fa026e6c51a0aa812ede702c0d8289c2a1c8952c81829763e43a0b2fcf8b200da3050d28a23e 0x3f0d1e288003d0e24cc342130a787801a5658a091d07c800aacbee9908b09e708e3013b6d29fa6582894f83a1a12824042d6e0e24d8217763d30817a89857400544f72cb211621d09e736011c6054e027620e62895b8a09111b1776042c5ea2615d1ac531658a7a503fb3a09997854c8c001b5cd09412b95a8e24d8240eb3dcc 0x2af486b7a6519199ef320821f0268211823e005d04609b965c6c1780100c514b4c30006a279dd4213d65750f4c204c0bd4e9cf0c31e00d2ef3518210a24101131fd410006ec5676b2940080aa0159ac822df378d63390e1f660638cdbb595663d2ec024236d2020337c95e70a4303051a253f518804a3da01d0f4d90aa392484 0x9580f6730129c968ab40ba04c02f203a5e08d8040c306188422761c0d0050d002402e44e00979d36cdf609fe643d81b668a2f831bb64d61f6d41f178f1da7998a4ff10430084600c282bb1808a2a2a497dca102418a427acc62ea9a13a14b7a6d106ca43790a47908f7276818208fb631072b4861803d684e8506ca38740cc10 0x71d008c4090c17234004dc127cf8011dbaa0d81e0bb048665d906cdf63a602aa44a5609ef0a8893d0038164a307e1483460c200bec1200980d70c0884b825d9fe55420c5e3f951ebaf4027c6818ac84984e78259a9e3648317884b825d8544c57542341d7aa78424c273cd9209664eb6519199ef15a2e90a88b2368b8341b25c) (l 0x7a872b8b9422cc7543a9dc350c1e632800f54048241d147815a007e43264c5ad82126091b0b2be858087782c17e006070232e3a01fcbd42b48b9d506c328b31d013a45407c5898486782b3cb00eece82ec300b2fe3884cf813d90c9936084982742c5ada400858c031600702349b84ff104303001363033c8c706a2280ea7f29 0x8426cb627cc2382b13e604bea4073b508018ca3aa0286d50908a30cb616efaa1e088c38ae77ac8088242402002120ea73cc430086af945cf5a589c44126c6ed935b887f90e3f443417809b4d6578d81f6c095449653240b2b0f0121996d9bec7115146cbe80277d420a8386a183ccb30ca1c5f3c12301dda86bb0c00244cf848 0x93691b208d90e3f443400089038290308042392982468c1201d18b88428cdf1245ac3f4434058891234b1a93859084f826418ec3802309004fc18ed2120100103818bb25dc59d07113887f9fa12c40919764d7310c054803d28680e008b7816aac0890c8b8c89830f1c00b0001de8b264848d560448590ef4b1ab28f57b7003 0x34cdf272d634893bb42429cbb88df33d58f04fb8cad234816b3b89fb3380cb703cd484381ccd5f2eb6216f1245fa21a0442f73791b02401ca0cbbaa990085a321466508b023711be248b587e8868918003236b88df0857a1f4ca1160bc2156ae00b2e0110b523388386db90a709f76a40c36050d070163f883ac11f7493d6922 0xe5043bd49070da40b15f75c8340cc00d457126d51abf582382243c1648b2889878c49912de04d74f5849b8d90d1c47e81cc2401ca7fb89088848b0c8fa84238e12bd5618003175c481d37ca484324b40104c9c8e158324248864ddbc04bfd0890601e765212055b0451224696345f26a9397711be08c89e57001170598f33d41 0x4022a9fe9717d630100703c010067c03148b03ffd9046c28828a345dfc0ee228348db20ed013305bb15929ac0952ee23867d088320239e9cee9be10c80a3a304d2aa488536d14b01359806309e348a31870fb9e7192618a400ec80d29761d003d79e1f5a54ced48430d53c0f00904800ea2316001d180b17d2e1d02c06f66d2d 0xe0242032bf619ccbfb9e7223c88161840868b40fc1ab725042a82e4b030affdb4b9374d7348b54542e4682f8456aad86321e009332fee4461624a03a84206253548584c17dc0b91a0be115a82c18ca4a03a8781d2ac2c8e4b0ad8a903009173845d7e6c67e7db4b9374d515355d1df230fb012506052860741531b0f18580886 0x123180932a4c074513c699463238040dc0232a8ab8ae04acdaac88271c681b140fa1c925048100799f73ce0581b0390d85900292ec3a0b2f8c6f154b1c804ac6808599b55251e6100f3816011586c0f03a5585890960982238a93f3c3201142c3378aa58e4025634042cc681b1404ac0fa1c9298c67e3b6a880494045654aec1) (l 0x17059ed20ad40a02c4f085e3c789322029b54cd201cb8c3c033e0a312078062ea101dab887d1be0147368a582d71820508a0c3c815e1e608cee9124401fc1c650e2fbbc1936020b22909ae9eb3cd3304b093621c387f949b88869fa073300360a805ea1800cad3293c98063005504fc88004a0c9fd955fa69004cf0183609566 0x6c1a591ceaf324e0006c7829b050fe21780116b34861e40448137c27fc6309340b0c9189e22409be13fef4863047d9268801a405931c65858f212af0c8a798a9f04119dd224880036a8f0407a18765ba2354c413e6027ed70c8a1c87826d5488a6201e8ae4dba027e09b640bbe9a164616c55336ad0f4383604fc0cd5ff12908 0x2d6972886010480247197a00354957740b0fd41d03e214e2855002b826b8f33497b0711140711fa0733fde437cc5358dc3ecc0218bb208d80aa8da73c483b5711be2248fa04e30e0088a80867de9be1f41bf73107f1819d8fa2a027110c6f9712bf511637eca637c2710769507c60cec138c1177b222064ac78210370001d4dd 0xa5c3a1980108c3e338fc88527ac24db207110d3f40252305d5c358c1bd8ee92540b2a4ab8757d2058280c135dd323c10e428df5c5881dd388fd03984c9641c64d6e1804230900aa818036c805a4325e5d915e9131990f0047e164e0e86c1e2ca018c8780401990c5a5a8b251f9742a8210301a5c3c0665ce232d435d9b6e41fc 0x654aa4f083a46c4f51ec83e1f00a0962d7071b863911315078236902c00c87910c9d8c9b9d00888c9986638de10ab10af10a737c9cb2c945ec0758cc7f13a4c915c21a058e4d6119f00583821c3fc9d001065e284f5ad5849b6411b11f538a3be853ae25010dc47e81cc220c284d314492186cde01435888885920444e909aef 0x4d75886ac020a070908d16000192789862c886ac82d986278806580005508c130e059990ef603ac8e10b70c68ca00961b650ed69c00c247356b9ab2be18600e05c2e61690740b114e0c73070bf05280e01409c3ec4f55f695605c8d0113b6abc31a90d80740e01f1e4250bc1090d004e00979b37d8e9810080210c33e0898200 0x141dac230134e330b1d12c0806010846290302f002226c815c5ccc62495483eae7aa101b20906107798a140e141632860db6e7aa114e21056900fb6e801358830fb9e96201050d087401b29ab0906d2020efc35380f28c1e64fc114ebff81815b5fc1c42a5148276b0196004f1090a111a201904af7845039c370db607bc8ca7 0xa018d481412839e82ddef6893406346184ab30db66cb4536b10ea5e98100c0e809c6900814c8f0d9083b0206bb508288e32084abaab1715cba411a059f078f330cb378298e40251a5041a37fb1fe0e2105bbded2c424d39e9d006c8175a4041dca620a239010085008974a9453cdcd18694e30c04ac89ec0758fbbf4035642ec) (l 0x91c1ab18c03b1991e01fa26c815e55c904b210a8a0b10bf095310800809178f520a1d4a8a010c11a0036dca7563462c5802c0ff839840a3138483662a9c4c03b4420ad20b01d001ef4825382f348025d03d470b58830f88430050578940c8714c1c650ed7cc204861274872a770e804e38d05f080a58c24cb29eb58822203fde 0x2f405da9b37d8e981088e66517070db74f100c8884f6300011b3a8a334af03841c651112383182402940c354f3734c314e0640ff87ddac08065803ee6381c0c3008015bc6fb18069425959824551c85dbac4ed607bcb227b01d6d9af4021875310c704931bea283c430c1d6042a34046cfb1a3481108048bcaf8b0088dbc1c88 0x361782080210c32a81c0724e1b37d812f8758a6060022bea6dfb05d84363462ecfd00eed234210785580d2e0eb287f403e6e9ac671d1470d72c0261178aa79242251c8c4020247d80400c5669f0385b328423b6b4655890d6ab7c15c0fb6c4bacd014b5f08d009e35f4b4e42dfc0dec3e3c5d6c861f045617fe1e065a1200933 0x217336dc13d9848a94ac500e027012366fb09c5b45cc4202008d4540e490c538c8fb16338e8a386014394121840b43c332d364f2a33a325dd6f846804f180a592557d2acd194b07c1e085332eed4d9af0a9ba328e14ca3c4c2cf32941c1c91903e0702d0140544070302f5218e456b2bd3a0bcfc3f40d60c8ffcbb682403a3c8 0x440212af36b9f4a20867a78138b682103043c0664a20865a03ca82979ea94add3ca5154f0d2d40505099d843c2c65000940a42a809f8700491917615fb59001942a3101543c0b45202c407613606082e5a280f0139996d984bf3f01227ab7a006dd645238c00c03a03dc154040db2826ee98d6b218a615020059ef9ac6f1b867 0x5f2e82d6218a41e001ac60104dd313fc040b05cc322908850b997182c2c275239a922766802e4ab0093a7650fa6abc3009025e0e0483c009c0493c09c366fb1d3260baa289024e4b8384fbae7492601550821300c04e086794405c8d036294ac7b44c1794076c653cbd2ccc7346ddc001436ffc334b0404d04206a8f8226b128 0x4364484afb84b012590b854791761802f04a38aec6586ae692259758260e186a978c6b2aabfe150720400b3c2e468009b8ad446aa194001ed628048c6d8a340045cfe12601ea7e2a5fac8e2b42794a3732b2be52ac84b1580da0b901171a088db143da8018a00379e0fa01f41002cf84c1a1780e18809c024138bb1f63676402 0x8f8ca994410cb460b92506c8258c6700ca930203e2113c745070ca84f098725930f004f00a79d14c560900f4fe27e2ec6f92a5fac1ddfc609a504f15a2fc261b1926e23b488385ea00d65557fe130a9e000a79a403462b25809392c980260e032a4c15f740d65500c8217a86308028fb98b63af511738aca80c4860a9a129627) (l 0xd3144018b6f880f521f6bb3a62888c9108a8d0e68d798c008aa95a5e881c52c5128a744420a824ca2e4fc9cad80380029e62b25809103260c992601b8c6e1a2104a22c54e8980380499014f4fc98ac1213024c12167c60a03b4c145d8c13717c04348c4c0a0b000cbd41f0222920ad0a3178b0ad6324a20555d317641684e180 0x5ca3138ac72138510269c6802e40fa1c8656d63a34004ddd3051f2e87401fda83fe16efae879c53a2791628efd069b0081404884040a40d762c1c600639031632ae31811511d3176590e2b1ab2a1be03309f85b48e00c700a00609108e55a5e885300fca24104c2d54257dc7d809096058a31884124c142e1377542dd90fb5d9 0x1c219016a9e2881e13a232be092e79177e8954b9c84a78070074f807b45e38556423c8bb0c02cbe05a86d3e00390002346039e26c94c2fdcf2bd3c8987a9240c235ad54171e0f0af50127c43218854218040ab181cb01071c5f1890c80e0c45204aa0286df8b58868dfe2816121806e0929f631b80a0182000ba627f924b3b18 0xea82f4543d02280280f2832f699264403851852018f8b580621a37e0bae84fc6e6072463e078c965664c00820649806b5afa5c5734cbd519b80b5d01006000fe67811300360f29e05795180281c20e32810c9c04bfbea0926041e5107e01150a540e1f82c80cfd409195f99963180219325c064aa5cc5346df845a60ba8e6420 0xc3635f9a48460043c6f003f6e01120e328717e50195b82a09be2054d6ad330936096e21fe7e88710d0f3640222a3a4f6314bc0001410c733085ebbea0926041e51008a9f8a81052a600275992f847da807d8fc1e02c80cfefa82738bc44a2038421f012c40c980105ad49300c03780d7305149544c09610c99303814292a98c4 0xa52b451d6832c00dce584d3224690b3fa24790b1a48d023e8c0245f98ccec40aa49220c7de4090912093b48d2c6afd4a7a023e3c07b0b2033e6f050d84f9b3a4c4bf1013f67803861844621a92c514201a1806048b23159470790893245940bff9e1f5d908f604721806f421e40343224019922ca24c3d8f21122469634285df 0xc44827fc137c17798cfce13021e068b4aa99c00f864000fc900a1f00db5408560ced3133a22495037cfbd0dfb7a3c0a980998880abbfcc3b571014364fa015301332d6b11437edbe7a67702e248866fbf50b5844095e5ad030b6a4c91272e20048244531be01db460171245ec9aa5c49cb6f9850eb427dc816f230a3d8e0b6f9 0x8757e9320d2c9a1f010809db4c0c26780202024b5b54126900ec61828386d9355954c3114190120138d9a74a7647c2da00cf0c104e81a1e0193b29c05325ad6229ca54400d2f94d321c8030677e2b6995f2806785b94ab5ac452205a5678247ea4008573c2208bb36cb566288a127a2a931809ec02405fe3da3d92184482913) (l 0x5c96f5265cd074c026e2106371fc32612ec83110db18c8783f590d77b87e8d20f4125806193c84412192d45d05d829c16fc8987c48b8ad198432a1352e06c05e97611083110db0f021ae7e80204352101b480304980402801adca01089c41218a89eb108f7206d12ba8869b0c380e8568490d6f41b2283f33dc8410303a73c 0x437c03045fb140080088c001094b10032280fca5049e8aa018e0c0440003cd200253c1201ed031b0c86a1d6114148480cc3851446049242cdd459c1e50061b2856856422bdc41321ac068482ee2f0c48ac84c040040c2e0a19a807132f01720dae32d068f315c5cd08053c9d2260590c8bf36332ceca90489706120637898043 0x5615a5e00304407a8bc50481a0c6500ac1617602ff138f1776a2302eef080f440c5201804c035dd4fff28c19dda64fb86639715c244861d2be8a2e4328cb79f34438c0e389465ac0fa1c970a9d95b691c2649c1a9eac128db29d90389c0572358b4af11ab2700a274ec81b4438d0960e1a657ca07d0e4f8c2cf508217d11a21e 0xa20c44d15e9b3139180f60a46a45520ad5b8f8e7c1da8bc0342b903821ce699221f7f2145ec39373386ca9be40d0d60546a12a5e482d0b0118a0cbb81c3558157318b101973450fab809ec11e72c10ba80bfcf4746d62293628ac792a44a0060271b39ab23149f260cef23199c06146220ff72608f1d40ac8040a46a45529413 0x2c2c7146632f61176061872e54ba23010eb05283d474a081286a10222bc9a740000a08639866030441fefe166f6c04067b2618a02f704819e4960993fe3919ddb313857a941e03dc1545490b018c260202f79f1642dc118b301ea2f1841845c399c28a4dea335147f1826720ed4a98c6bba8340a9e18cfe29372019d03905e01 0x88ada9c1086ed053507f602ae10460cc582798fe70801541e853552b21de7d04e025fefd014768970a23b0c38ba0a833056d118c38511743b4660ada4b83da9387d0d3a097c874ada4b86c09c5907d00da0803902cfc4c30995e4b9a3be29023500c01d9987355b66f5a9eb330632fe9f00da1c80e2ff413bc8da02b6fd99c2b 0xaa766063c060515f740c035dd4fffb4d2d413dc29a94080c0a67c842584e443dc971c02259409b1796b9a3befd15241971801804b584cf90309b012a00014a0289e0733fdc27d883b1ea813ee132caa7660f1d9201c15cb54038bfd60082778879881f1466b6d19aa2804fb13800118284180052123a8160664c663c156dbf2f 0xf89960159843700b9c32a9a428ab650d2b2c3b466045a00882b10ff0e1b58e7550ca84d15db9c16fc954ff8815210c02f92656ca134650500a8b1402fc56221f62511fc5eb1c3629a80446dc7f9a6e02a70a3741e88c0bbb2c500aade56fa4810040a92fc6dbc92d3c0268eb9bdb84c040b02b110fb1fc5eb14d4020664d4500) (l 0xfe15033033e7a5cc9975c4132190af814cb23939065b118222706a6194406b1933d84825740d0d43ac0c84526ac1357fdd2d135013c30880894003392c0a2f00cd3c0e62201538a25ca0071a6e6d2bc078803f713b82b3008160cb353c20195f8456f1f25864228342705bf2661dc2ea1fc0090ff116870defca704ed22ef22b 0x52f30b423ad04ca3e2af846b1476acb21d054a632cc744fcd6247812434e95e4ba0a8626b9b1854c8a03477531c58e3f4ad2f4429c04378120130a833ff0020f38c80010ed66c0a13670c384825d1181f21d050d420440298e0731105407b55cd8e118acc18c165e26c60a54cc2824c708c544bc1a0a4e0c728d611a806bba9f 0x914033ffd5e426fc66a2418989c88fe33c106221d0edb09c8477b9625cc4c27d89e155860b300245e292d0851db581d6a7c74450dbc284f308da0007fbea833360b16332e319f9ae81554c60cbac629ab404d5f7029be2203ebd12a685452a03564f08e4c0a098cfcc4e1827b8545ca878203067c3051cd5a278323e13d61c 0x24c050a3f7440e561703714235691c5c684d98881bb32c765b788c56554771a38109b31103163bddd2b284a08c30a2f2e5c5ce22fc3cef0a094298aca12b2492720a44938eaf748229e609e05ce79a6058cc60a62aa09009832ff98a1b72580c000220305758190879b0057400879266a850800087b84e44022e49716241828b 0x2e038ba43440ad2b08a6083ed101c4533a405c0ad534391110736c81c3b83e945219a54fca298421c441c669db22c309fe7e010a9959ac96c05c105ccd197e1dc43bcccf99a439dc246c3a6cce5dd7b1b50b565471779e8e8f732b57205509207046f3814796ad22486650260dce50f14460dc08e612810ec087aa6284f8cf01 0xd101a05c0182176967d06aac95f54fff309567481b042c192beaf0085600c98b06876a028799dcb2a7c67817ad6314cb2033e793807385699005219827e0ceca334880a360c1d5cf9891b09142e4f284e0667b03f533660476a4abf5038c0d604b3c01c060c4223180116b182c30a1b19af19ab6d050013fc7227e14d0d642e0 0x54c7225a9fa45d0070ee222cd65356596c2fdd7c195df941fac8c04ae774470a600ef4cc850f81c10aa12c3e782219c319bf19bb051b336e840247d61ee88cac255a68092359091b0b820b86513490770de05ce9a1002a8535420669587fc0885e69530954ee7a6d188ce4d7332930cc06088b8cff7749419714c03f08ced5 0x9ad830cc22fe324b74948018b21e0648c6444d35a479051b0852b48887a106c87e1092c3a6809235919585c09542b42b214460c910b794a60140ca7ae90d102b4d2a14867700e00a98883103912d4e30183af817ec16ffe9089b2487e50959bc3b853041f3d0d826950a431c89dc056ae8050311095d44ce21e508859a231022))
(n (l 0x7a08c724628c6a74969360c060883fdffa2482753e6b1b868995e9b3b0827020d9ec020dea19bc0a066a42431654b3249f0e11171129aaee80451823c2c15c80994f494f415a04844400497e463000608804167a4a7a0ad025a85871dc112ae80451e230110582b90132249f233d003152c0394e22e774470a6083f270ed46f0 0xe3f0ba3959c91b00f412ee01d3867e0035904906b18069b100c7f864288c046c2fdca0138036d3caf4c41fd490664962cac8659ba4ab53805f85d1cace48d807a628e1900e858035fa6e1fa4fc46800d640da8a74ea1f2d1e0386d91128891b0e3f2844da4340afc302123a8b28447c13222363916285a9c6f7bfa52804e366 0x710960e1a657f2ff14463dad9161aa8620d18a4b0a2f5fc8873809da7c6c4c396e3387c677207560681c6049a659e2fe4d4288c2236e993400237ac6070317e197b0e8c0af83cd9864829400c04e366460b2d8d4030447a5a657f2070d42c0d36eb0244635c1659c8a03044030400beac946e8f91637c129986018185a1c5238 0xc0ec4dd0d41148c00c3f61d0acb50ee541126c2bee14a7cc535d1872b959c028550d420440080de79a7804d7f51cd68f03861862f5f173477c92dd4508c62093c884b381b757e2228eb13236eafc40704a486955453a0c7c9040afc3027b4dc2e8c5e5b98dab86456a2302b2f6120001971ca0a4d7d5a6815a5e177103221eb 0xa066301b84f6886faf94030a7436a12971c5813067bdf2a7b5218a2b0c070d9368e33260001c057fea6208879758ac9f31105923444c9413d20c8b60d43ac089e6a42c0010b3185d0f830e19c707bbd752b6a2a3b40ad66c35089d497062206f9b4e8a23b0df015f850b899d88321147cc02aff8062535d48e33c2848221cca 0x21607e12142e28e6a4203c700511d70cd5f700b86093baaa11a04721110d44158ab017e630ed0fe70801565016d4020c4288ec04b5809d95342da8041b0c627541ea9c51506cd2c68df9adb6384aaec910c9414314c356f8006f01f6038106dc803c2fab7d4141c041c7e05817892142da804520d1863e15a8a1300639c078e0 0x6c9ac8099346012491602442532362836a29d0942c9161d41609f2d1e221e590b04493144f4b9932e8a4453226bc8d62c244490463a8b2817f965ad4e7a3925662202f58d019084e0c83a2ccba224e149ebfd36c8b3dff00f860180e08947b09c5138301b3848ea2ca22649a4c0018a0581648d07e0fffc4ebe6fa80838bc4ad 0x790143d922e4038142e04ff0d8d565dca8eb4033f34908c0600163000848142c2c02ffc4d482e6afbb36ad1d7c477c9273784d6110c7c92c234cbb0a511488ca673d3e29cd112b19cb6b002ce7716da1466bfd03808d609deacbfd972a02c6248142c122de10407646dc0f64a09412d58143cd200301189e3fa1608731d0f98a) (l 0x8880c9634748084e0c8b61303ac135e958086c4e4236cada4b929c683f03185ea01ab48223a6b48f27e01aa948180473f82683b93326b48f258b7e00f0c675c674c111db200098355b0ca40c0239fc050b827d8289b8a491a0a1e070091801177203ad3b408fc1486670836019c8960315a480154088001719fee13ec144dc52 0x6003c51602fa8041cd484078e00a23ae1e28b017d4020e6a4203c7005044b8ced81ed81ef852b828b852981e9a574d121308d003f9a23146783aa2013c82990049584076d10fc900e1dc02fb938d4a12b88b4712306f85308e05c490abada0fc1407845456143ad0f3b016b094299160b042564902448000644cfcc6672a94d5 0x22dbe14c0b98816c1a866d502519bc2220053d74810a60228eb0444c6aff864a799860013c306a39ad1f5f09ad7308a3be82a45801fcd104c35284ad1c4c40a611c0b8d10a603885c08c00c58128c41b8025963b6b82322c09413765453f0400a7268fc211c3f3c06468fcc667e2d44c9e90acba41e61916c260758a405fdae7 0x6f8a4b42018e5d0771b27d293b4f92b2c3450d57644d3a9cd8c2a6743a27c6801bc286a10224e07f53cc9505fa81c425ecc44901534e0071116ee3d329820f813303881d425aa0d98100c677c546dfd42f24707029c1352d755262516af157630022c887e6030a64cba9e824bcd10524100c44bc7d25748d01435291c48e272e 0x1a07103a023e509030481118a277c67800e033e8a022025a66afb9958c030c22c6b42378b59e69e16308bb6a398a6599269d2344b9a14c2184e24e9aea470c62754361f20548a805e880dbed42faa36e4438415585ea39e380288a09ac22a80245bd0066a036d0ac211be94ada084ec4d1f57964405fd95585ea28ec43ad9820 0x27193e4e91a848d11c2c4e540e222ddc14c107c9fd8075a028819048f3b86680e024d807980a38a62c696368471e064123ccd024d80798a63b8a58da01c3f881414703a4700e222ddc14c07000bd03a2266144e37f6044db3012fd2047620b9268cf1ae349d11c3f8a0740e212c0af4576e939a2bdeb10abc14734c898930258 0x80418c0472bb6440e0df08a0cc32ab065c33538f7c0a6ee2806252865032cd87521d11376cc3c510c04b180b4208920aaeade94d7a77944870ba5860a1976c96f90e81e01f8de1430d77f1c545895dc228a9a7cf4d500b89305304a445eba9e648d19840a0d24ae80e24682abac1c8d0468f324f92a004bf48897852439bca80 0x8079a965e281c33494bbbd3728a60046ada2864be488349199f3113f33433de092e33d6da1b2372df8280b0c0a2c8812c4360b6862171300851913b7c6f80827800e63c8914b192df20d84f9f4096442dc8a22a10eb66700ac9402dd89dd4169e820b49aa540679cda04c391463408b1b0f905a51c0916205648f830a1c8e215) (l 0x59102590c0892616c0d057fc4f40a0025564d6440fa1640ce344010229c96d0500f4a04b3a0296c431432e11558fc26bbcd1102c8451534f819f4c46716b3cd3c0e6110806471ab01acd3688ce0680441082800f4816b09365560e0f326b94b01b658927812b2207d0b20e61994c22dca298473a27a620f8c4b308cc3135489f 0xaedc420b8640e1e69e042c7a8e6b47965f261846598a4b41db81b043a7c96422415c7a5144768018c01667ed219443a53c0d7ae01060301028c2228aa84826db9a234470282f1288c608b123340508d026da7ac24d838450900132967024711199f7045b856a36e8d2b18e6012cfea326f989eab1be6272914711436d0089280 0xc516ac182400bd1d8a795e9813b043f608b575c62ce0452d3e0053adc1181a173815c90e2462419bcd4490081185ddb6203fb92b7c8741131f8116cde143f8d6a2c4aee11454d3e22db0883413a374d71ab1b7409e28b560c0f6543051e04b5c6068180386cdfc4a4a2308a1b42460a23328d5e7f8c2216208b64f1a20011bc5 0x4214053be2c6b50083105c580cc8f4804e1b3de1004230333c661905a3e064cec5d02c81509f0f906c004b704609c1188a941bb41b035a9d280540fec5c50ed60040128c080cdff1913b034a3f08a2a69f3d3119c320700340c421113a0d0d70dd0a44dba049eca51e0681c6049fc5ae14948a3122460a0a3579f6c411d782d7 0xa0a6f1380a0094ce6288a7832df04c629adc6a14cea7092a1910a63061b0f760f0415578140720c42706479588fe051f7c58dca0111b7017e0a3614be455c4a78323b01c8fa1b6f0200cf9c6b20135a1e22598c466fc0c3018a3088462aaa888da40c0161660019152d034054509b61c021a9e5368480392daaa0b1228c6802a 0x67298071a0acaf83463048284e1282c8de1240fe81324a0218c59251cd68f008461954b1add571a829180b981c2e09eb492a70b94132495454e14440c27afc41a87580100b48f58471a70b02c65b1050b3248d44280dbc24800c3fa0780cc28000363d820a73a2fc4eb012898500992c603782621fd4649473a0cdd5a300b7a0 0x252789ec7d0619e12a0200ef86d7b923b12bc130607989aa9e05ec8e25000fc42544c283a89645de26d52b2f558f3d21558784b874200b12f601de999000310a8bf4454c36ee565d438375015f429add12c89b450675223855690223c4816019f08b641a081c1d92804086c9abe48cfffa07e05807ea19234065e8514be32e19 0x1859974902c325288210e6f83e1411be7697798a2e586d64402790cdd8efa0337df294410a53697799678e15c4aeffc591c020181b354193810c102f5ca62c0c31614069849f82939864daa5600e84a783ddd38e350a6b0a67037b5780f0323e8020186fe80a6302884055781921af68788979080af63e81b5f7cdc91d89b6f8) (l 0x216448c00334a410a4602e6dd503806f6b8222515c7b94623aa458caa0f830292850062a4b328c58424b285161405c502de1051f6b24455a0793936b2ce531416217e12a60e133c538d72d20e811653a9368b76174902e947a00eb0a4e08a608ae61936a13de01954058100427591657b0357e80ea4e81ae4cf3760709b45296 0x4dd20fe8cff96676804b180da21214c0a56bbd242883494012d4010cda05315741e2bbd2a892154902802c9f130c0ebeb982a8b0256fc27c4a722993d2688c501c4d73a42a891e3acd7d31efe200ad6c368b71f281a0aff804c850188e79bc147c02e83551cf370c4324984232cd9c51cca317d46022c08b2b8d191280e1cab2 0x774101c5822c80cf852b08d70382250147097f1a030a7370828d49c0eb26b2c8532ef403dc1dedb4106866f04b08c6180903774d9c1aa123a8b28898d9bb0c064985fe6f1215da12822c181090de3e2a0b066052f6b29f80789574455db4364280b0c606028755e918e45d627ec591d41609a355105048521c9b9f0500311cfc 0xa735271be14c01766d0dc012c604240bfc22dbe4ac9441a028e07044a01d60e26070d56426c169d818fa3111702c31163005f698a731569b870818172022c3ad9a1640990a633386659163441a08de2510c6a34dcf9bced079d46140000876948cd2cea8e611946302915f4d688adb6823c9401481819ea29939a017620d592b 0x82c116c27ec681c0b290175828400030b367d4c318941c01670a7b0a771e288af88ada6b48f22913e2cf56d02990d61d739a14e60a56017611ae22a601de99910a94225ec36ee6846925605334207e1ba208b36b2916191c180dc0bffe10cd0299a103f0b0c603700a56450aa3dc0678442670f232440e99a03877055a201004 0x1c89e431729772004f1d51568e3427a946a32db822c1810908b584ebb594fc364053342008bb0c603700508000217bc583877518a5e2170cde0c6a28fe260178101821966d02a042300891a070402770df2d8680803492e4116731cb1e0ea9160c022ae0a5ed6500136c87e0522c30f105377a447977808b0fdc091b584058c6 0x3f5ca2c0443408c1464d7698cce81b8611ad0e79c8a44b31956d83b80a7607029ec186f8b44930544424583012256182223780563fa7493d69816c3ac058143ae086e1966d0a8e6711914434e90280fe9f551808b186270058143ae24699e0382013b86f9a02b6009a48459c1d79219e1009be6808861e60978d1000382ab70b 0xd883e9b6f5e73fe4acba80f08adb250128355a0678f200bb95d4d72538d92dcd4ac22e6c910a7f15699a4e2b1c00eb106cf1e4364a566de83e980bbaea03c22b0a26905174bce404bfe35caea03c1e53689fe4633a9cd20016c8b7832c2bf6cd0868e3964045de2c9c290008647b9cb355732291096f334b4094003009b560ba) (l 0x78685c431c460c44222fe09e622f622ee3426218600b609ce141ea8d0fca115cf9a08a613de019052730c9b55405811a42759644f603adb34e9af4021a37e318d5807e45bc28f9855d745f6190fe506db3aa8e899c653149dd547efbf08d07a5600e8544456fa32c97501e7241607e2346344a0d728092b8bfe70682f57501e1 0x5d40f4138a288d58a3eaebe27173b668432380409c004141e1f3e020e4810fcab02da12f27b18e06ac5cdf84230eef8687db923b15400b06d63ca77d10cef84700836691e38571185ea33c538d72d20e80ea4da22e92059082cd28fc1c42343609e621de1f948e54a8161994042f300dc283827387e500b62705702c0101f2e6 0x83a003ded2c84167f0710803f145e838bbd547323d1305d0061e2695418045202729c458146a02c086adec7a0a504baffc0e5155b68218efaef98d31c2b895df14541e7c296041a886155915a5c0e50709b43bea9477c5398e15c4e834829c11107096041a84344564ba80e7528ef906a5804560f13c5ff1862c096449c1ec07 0xb7230e12b6f081d60c6f1c26a863147c080607d0456193ec4daa566e698629c0a4e59104eb3d80eb74d7a009e622fe22f6221005b118304e7117700a88a7831d9a232e6141c3f2a36e147c56283d0fcabd6a564e052f808033e356146c6eafb06df8a5f158828f97ac7e50a36270fa0081ba80b788e5cc51ba9ea1f694e082b4 0xa9f177a5000fc281f6bf008280b7bec4e293c4c33c25407b01d66d69aa18c53784144300739230e14029d02b5de6a704442199cf20aef828b915c5ce68bc260da3008138078010d159d00faf1a27240a0f420a01ce14dedd80c6d1bf1c04314e728c0db41a0af3105506efa5712bbfc42089690577c618381384e28083828391 0x601b9e621e34400d128e6e18a6b0a67051b037b5780f0323e80209e2a80c33c23d80eb36b4d50c6e82014a7044418ac28b88695e270c4c225b94028bbe09436d0089435815f28f10b604f5f081d6470dad354318a3e181f42a8ff4030d8a633a413d4434af08e06418fec3a4051086832127f00a2e18aca73ec016f2bc07989a 0x9cd486abd455ae10cd0237ad3b2877a6e1518259f8e46312104e343aa1810903c33281400c473c84f8182407dd6230a02a21ce26148c05cc0e1eb5c6a1fd3eeb651954853755c6a6cc29180b981c06594644a147c1bdae08ae0ea9160e84a80573d6b61d602c20e240609029c446898580f0672d46cca02011d06aa3c5def1aa 0x57fcde3eea0100ba0db822c0180910d462904b1801187fec511e2a8b5f54e0565e21d6728058ea15441411d7c4889a400f11199ca1600866aae65c2024da4359bac481c4c097ab0606ee95446a2848ea1201dea234850501510e4a3c4d54fe25038c11425db866845ac90a9a14ac3bd42408b36b18003cc0aed78a07044a01d6) (l 0x9204480ad6c52057fe2c424009bc84031d8741844829bad81f8e0900b3a100c10d46292c8116dcab80cf088440281d045b2c37493240387712703c5196df086044620b393679922e031068840200fed0137cb6082a221038e2d4a5cf89a214c00feb6078a14f6bf5038b60ee029d8387938e927a41d73d60239248b1d21303ac 0xbc742549d00c3230a361410c09eb9a00c19821b50ab47a758b414820149d7ac4211b04b390c6b592d05ab9a098750342d302013bd7fa3466070f5a96bae03a19304aa49004a8e2d830138000b36955c31a0342918b6b8301526044509118581f969925815b46059fec18ef319d7033415e6d1fa614ccfc2d20441629c9f86b28 0x2758b414c843adc29aa70c72226fa012b913d49b25383ca1406480ae24301405448ebe3480d115df888956221dd3d681c70e8145be915c671f91d621c84a002aa368d0e458540a9d6098a7012fb7408fec58c0ddb8611ac8da0ccb5bd681c5feab80a4f2c29d60d057ff8d459ec049a0542629c367c144c0cf13890008043b8a 0x74c0f040e0332d75c02359eb48c0387346e1d016a44d2a24c3695a76010e40b0686ea9955ca118debea7857001c053f23c1bb6c52982348156ac5850981182b244eca3a81801e0fae260584a8b61d63c6aa0db71c8b0a758dd023fb0e2dc0aac4098138582099385c3083f9a05bb04f05fd5361d33060801201e69e23421813d 0x8038770df0a66b00786b415800eb6c0a4350d03594d04aba8393f0d6909450053a3c9442fde0165c71603ad1f4260d0f173611284908100148181618308d04d68604f42d0023198846d12cdff523836acfa84c73493858226b2c890aa8f562344f530c180dc0ef40193d158151726000d44293d7fa2cf6449cdb201863476093 0x10a8d04377bf01bf64e91604635c115c28df782286228eda068fc1125005206011c14914c31d0b8a488c8b13624e93eab799eac7805ac9d0a622c8b058212b130687955cc5b8025ba4e69ad0fc71089e8f3000219b1e80006046343862d026441a09bc28dc25984629c02a37aff0d41100a7a1193092f3f8852413ec463d9211 0x5ac0b0baca63a82c1095a2c47d09807b66f884210e607be07a614ae0a2e688d1214a69f1075a3c6610acba4260758ce1c45e294d88063828781c053b075b00a1aa5ac183a416d518168ae1e11a06df81632c5850b49c848ea05245308c7b5800c72301a13623615d25bc9f50dde119c316657cd35a1a0e0955d09818b08cef41 0x12bc150469c22c130687ac291375865627a8abd7a536dc9ae746440602fae46e9028218d68002887d70060cc6c1568f0cf344eb5eb94c727e3a7c168118e6a519a4c2018096759040b927a67580cb41ab833ed5146b97f077c8cc63111115800760ab9a0b47b0518a7e18e2a690ce80b75538f509e4232b802522c0b83cbc780) (l 0x7014ec546c3ad8866c46f11b42222176464d2d75c00148c10d4af0160d03c508c80b58a61a575888d29844440a232e2215c04e814dd05751b38128693c692c251ce80444f50de330828b9a24295cd10a64f89a24145c691cc3108420b8a53338e90f603ac2a768530c9f12108a63d80eb12bc15047514c7fa6042114c2213d8 0x53b619e120e41d609c15435895b1feaf028638bccfb53d2a2efafc00ba1506539c1c029b05741df06315069e9c1fd86c1416050c70442c151bc147e5e507226b0488a88cd81ad8c64566f04c31ef0d66d636bc55e1970d93000e4eb009898d036fc4f42991c1ccf401961a0222740142014ae21052e7f077c7a831a6cb830a1e 0x100fff97941cb6d49b2d49841b058350c58467115a109867847b01d69aafc8251860c01987fbb90a6f22a718d6c3a0805174aa71ea08a80cdf7c8cc63c89cd051744dc364c52001d4f242bf09de0aaea2039dbcacd11988454066fbe29c571638ceb5c9c1b60a21850835115802aa32a76c30604e822b15069e9f63836c16741 0xb4e69c00f8738c8059844a3f4980a3187962e04a00e361447d14c12b3782516600e3085cca8c6602b805064f0517139488dd462614f411cc4f0031579a5b128e91e63220f4228eb061548c6a5e4ba498f341680129f0e71900132cc123aaab284c0aa8026f1ec21085cdb0c181d70454466c842619e11ec075a6a81ad915b90a 0x47005ed71a3197725891a637445438d2fa6c444ac23ee63c887b2e31647aa06e3229ab47eb830f30860765339e5ac46d918b0c7708c56500df0c5824f32a054a2b1ad13e275af5ab4155119f0263439330c02299bc147d9148fa509e910a44f3014630aaed39136b59d69d000746a32a527580293e0d0008ecb15380c1ad5d20 0x2740cceb886024024423c285aac40081f90eebaa2444468c69ad9132331805ecb304c08c08e696b0b77ad382284f8c9e0d0e4ef300dc68c62a28806a8589284e89ac03ad8543284d5086a218852b8d18c2ab229c28d83021b7ab05c2c7e60765105cf01bfb29111332340eb7ac10d4430aad0a4146c5c1e00a86e89f1a8434ce 0xb02c03e8ef59185a872154e58b3042798ddf4c2de9740025644521de6000d8f1302318f70f8218fe80614628b9205ab06169e687fba404f88601320c2cf4eb2cc523e28dae2d083698d0cf0562c4185a65cec18b5ab58c132a83d29549d60d008893379410ec2d41f39a2144681128e2314eac1e56054b0a758342da1201381f 0xe91a05ab560e42a9cb0420aed78a070d57860aa72c1f90b9bde90458506850cc88c240dcf2223cc4c08c888313c6012a000d8f001d01234e2da75c040003a05381a0462d30b1ab0004002ea62978d0095264a1150911858c8d66000a219f50641c5e29aac15db0c154e583f26cda14140660a80900e3894151d8224f5238469a) (l 0x106e4fa09a28c44c527150392063580a121db42bd020a70b180ab451c3031ebe41d05415ea9c24410018b4c0050b002a8a5f219b0e7ca34e6cd93208d3781adf061008adb950950d04c94da4340f040e0d215cb42f882643215f00b507c23037023ab00cf10800b3ea0ca8488e223e084c08cf19c4ac11038470151c9ea3bd03 0x1001462ec047eae285501c4f08ae4242cd5a3d927a91a238d581021516230b12151058111cef4daa0b5000b122a473428c0cf4cb18bb01000363c181e61f0434f8860732cc523e29fee0b2ea5d026e5380f007edd46a68fa68d0984f000295430f6b53d3a05381c93700401fb0b06c0586a6bf00554f19a29e82a2dc83ca0204 0x83d55981d04a01082b04121f8c6114c3019d73f20a4eeb068114b890300e857a150fa008024101448a14a301200a858019452f16921b74a7ffd661f06954f8860014052804b3248c4a31f56ea53700fdea645661840bcc13ab3531a06d23487820709938815cb42c8c5f03210dc088080b5734d58a1090026231382318f70b00 0x1055e30db54d7a0f069ddb521c8021d475c4f511976759b0f18010f81679a881811a7274128050f310d3e2180015180c1cc121120946599647f57110745b1158e4c004a074d6acd4429ac6015d450132a83f28943490dc2a802a878c192c28720a470dc1280a14f46906ef509119280e91220b06b35300542415486a45501cf 0xce21808253f811fcb9283d1a7b02ab1448a14a301037aa022804795450820a89f40dc85428c1c8021f40b0361d013c012a297840230fa3a00584f004a986163d3080149013e2184eb03091c861908925bd500900a5138b42ccc2a9ae314dcce1b116255308008fb4c97a46bd2a6a6e718b626b86451a0e13dc77a359a9808750 0xe9c01428981040c151be86dbc7edd7cbc38a9eda040e6b34b3e06186a8115268a30420207054b340908a1409c138a366c51551f2c7d14e1d3ca57866d2db40415c0504041aa548cc428ac1069fc012356c30da21510dca9a4d721454c826d4cc59821e7e21a60091ab006dfa90408fef37004c0d2c3201ea7c03544d1460842c 0x90cf8224855146e7c50a88a143ca83d6e408fe2756642e484edd34841586e55505156ca1c360f0d418acd89bb04860a8db677004c082004f4015f047bd4111af19a89009c0284e09d51b3628a00f80a8edb53c1b37d14e1d313febe594a36d412a5707a27549c09c85149715e050321dfa4f074c4ff2a83caaa82a27c50a3741 0xba9173bc80f97829e0d9ba6a700bb99e3c857535c838387e49018a5151e02ae631235fac84253203a3c8678aea6b911730a7f0dc80bb94e0a8f250c30f3342c1d7b40176e8a11b35d401103c0080408207c0c0f1627bbcc1f93e288d38cc5b902ed804b401f08201078b7d0db786a820024a2112330c9a28c2cc42e1280425f)))
open T8 in private def ad1 : T8 := (n
(n (l 0x11b07400a4163ce00480cc8f90cf0155d062908c001b1f14032eb01089819ee31232bd02606296639508448851c86c08752b1051f49a8840045eb280b5080154148052806012cd22432b580a10317ac3756d0af42a00205dc6a1c0f15e094b5382a81d1281b02704f287bb04c64a1519382794d2e2a71b3628a581456010fe36 0x90a380a1696cc18c238ad0aac3c308ba95180822d5da1442b9123122406cc12042dc0368c610e9987c715162407296649588057240ca80103a1fc08804ca8b50800a400caa024a0ebde09236cc0d544c930c804b320aa4895a2b0083223f975012a6a822a8a2ee4ed01fd80aa005b124947e2060aa986161c558a8b50c6f0800 0xe0085064ba80a88440083c5060117af42c22400032d2c86f49200268ac9c366fa04291a37e020520b000c81540c3208a966c91cb94bb8a351621d03689e7009144c0f48630aac3c0dce3d6c0177727980936051224624480d9810768cc13c454201a1601ec07748c5200816001900a110c965c9523141e506082832a312cd83e 0x2b6de2100314bc7d548c0251383ca59a05d248a85493a56619814a80800443456db380404845230100a28b02114a31231e4169b4744278780afd83bb0c970ba2454a8fd2b4e71d013c1c48874022351e236614feb70040a813c56801fbc5e54575c8ad83c5f8060022460ea82403051422e6a908a518bbc62599e5c2482908bc 0xd995b68030f802005940a086399660178924a46bd6cad410a292e19a8aa4502402709c366e99300c9ca3720c83725904b4c082064c03039cafa1b6fe6b5cc7d5268a31c0006da1a5f867c0420200554d41688a01d05415e9f403c0f8b00b4064108db3871701090cf828c1f143c0b0075e0f8c20b40640784507e3c6160120d 0x1ce4358c0652a86309370c121984f664aa82856d4375419d8508f1aa6b53b344c732bd0082cc020908a6494538d11b77c4af46a05499063668503e2b5f5c020941e354c43b7126639c86019f01080104a45f249a8386ab6d96182a91404a5383526bc50386abc305507e43337a56da68503ea2318f79d9120138901b34e94e8f 0xd203ccc486b0e04d7ac48900144461020b0f1aa70027a503fb3a0a1a66637c5de79352e90cf000400d9e6218e65d60208c00044c422958c64124ba90ce88a113320055623ee632a50e7ce320166218892ca830800048db81dfb712d46cc77511ac488c20e81f2f04013f5714b711e6118c21a40060000241661150875e29823b 0xcfa0266f31427c7c00f064000fc431cc26509003002000325982452311cb06524cab682a574450899bcc3956009d2017f5200515e2a62844293c6a991374f83c518c5a1495e148215b0279d13e3508de14332b4ccc6f461030c788cec8cf81256116727e612310ae4cf71cf80738c80598a46321261553441a9b8056db12234c) (l 0x7e59520a96011822e25238070572358f3021fb044452dc629b807ec6bdcf8b719c3e3508a1a66637ef09d25da342c1d7f5908c6694e2a308c628d7ac88df81c355b1880abb2a4152c232114ea11324c0400ab624dc54d718b3811bb266f32dc36e827b8e04029c02a04dd25da067f28d72507a6e7f12446ba302be0f3679a406 0x36925532a02b68cb00d38a8cd4489fc6a11434cc0bfabc6008ae40e00b99254f52c907cb91c372c3f57140f00a02041629c3c751aa6120c672b88b0742543cd54848070edd407855135e9b9f46144883a07c060851b30204ba0c958e4c730a14000264300dc52919666c78e4824968ce49b5ce03fa2c148df81c355b1880ab8 0x4302cb604f3a27c6a1133b60150dd1142520af00a0fd778d53319d160e691f982cf2073801011a82c050a13e344d6314c0c548c240265985fe8c208d43c0285081f223060850d405878c8a00ca918482cc19f99509ab1bc02fec011caa903a4461578050ad60c0ac2843b94468b393f8fcc7003c1ce32004412470dcb0d4da7c 0x4c451b846d83789f06324acf2c9e41085c614f8fa2286a11333c879af30bd6ad39c18df498000cd8377164e04804c1e50b15c6f1314f2216cfa0b148e0dcab43f00c80298649f5238ee78303745c62c3171d109e50e56aab3688728413b4aa19a9f1e28464300f34f92ee2d081d4f1e3c42902c0cfa248614a8049c5228f185 0xfd7f1aa476a104137c411c177ba439542598c3cb10b1b9270fd7250b19dc8ed46db84810fca2704c0000c77151e602851fbd202827805ec683ef5ca4e084a02241489e2d280bd8ac02ce4c5046dfea81716e6413dd21d25d039542598c3cb10ba9837142158dcb4291e59aa30b878f0a74410dfcc2a7ce2ee1b2a4a372d0a456 0x825928a78d0a4633bc59882a7ab32d50bab300d4718c355658ec3030604145c7183cb2dbc03260d53aaacda16aac3170796852dcb3685aa8f90bc05844ba1c84c46df9e689e495c108f20aaa3f4ad3e3e8905217913c02f6a190b8a104630da1e5fa5885d4c1b82f23a0241611c771831831bd196cb210410250c147a427828 0x517845828b2181c3c012033f18e4a3510aeecca328948e580a587741bfc473d3e0d579254472dfa214b62b38c7d74245c026c028b2060d995c1a51b6a742ee2a860e430f00ea78c0e0103c0161de548c2e588c5250a80844d575ecca15031fe3ce132a5b1140bd102e1e4ae51dab9440d03cbb9e4b68f14b42c78154ca421752 0xa061687e4cdbf58b20b79c2ec13a0a2e4b83a5658f09406e03e21300c04e0a00c880a767118f6832e8a43906213869866a3a57288e42a64cff20b0e3daad82e56898206bd0db7820f02b7a8cd4a988573c76e02a670c39a426e111d33ba85d45b241046292e8a4dea33512c54c1a00844fb302bc00087c98880187fb925844a) (l 0x3c386e99b32b9662521287980b6466af6112c410a987878c080587816235e8e3380844c0291cdc356603f6056dadae110a8b4cab8621688c5a6021e841602d40c2230580038e4262d80199580c1465980ada1745b20736f529b4de18323690a8b118010a1a26163d851182c001718fc2d02f1c67c4c063c0b118581f85a20806 0x593543855d8081d815a52a838a9e00986081252d74a1ee60203c15a858019e4a0523600b55c600609a063d031520948a70a1c14a21d007505888c6252b86eaa06090c145f39aad5611d706e722a82292a598c5abf0b5aace1292283cd5b9a2d36054f0ba81b4b33384a4bd44052cee2177fca443ac5a6c37f88e7adc014e8d6c 0x256b1b8bc2c20a93214ec01d2c474601bc2710a030dcd061aca00370c2de85d0b075d615508317cd8390d69558c03db865500c707140e1da87a070ae378583b916523289c240e4db73c956b5568721fd63689b0001680dd5e7568b2a9584078088930a20003550b502c10d0b0418c928342bd5ac9b388c222702552894ca2b26 0x141e08ec774296d255c3af5d648c8872a0710960579468d5f82a5883d9d40783481aaa3c7501e08ef88ed8149b5b499356094c65708b064b0a1c80a29a56c1bbcd5d932415986205dc40d62202b04a06df1a96449eb2a9033b0ad2d5ff566903c054b26400debe06b06e3065c7c4881828418f464803a07cdcc4e2142b5446c4 0x1c84a28042093ff05b63522a95d084b20b1b507c4287803d580af0db70566901407823ae49506e7654854db222ac395425c768ae4ab054bb004ab069b80bf81a585df358e0476053bd48d61915469112f052e8410740f88505213ab2817f840ae3240f4289c3b544655007f5e9c3a07092af5d64439560080bfb8215c81c0143 0xbe6b1a1465d43a0dc119d43dcd66760975326b0824fff6e029707442911819e31771ad2af42807b1b9f4f48b268bce89b2b66e6882800dc240270044461e020417b83689404cf500ad8478d5fa05b64179d06a45524404a0f007c4280da53d32c9c4f23c6afd6744404a0722c2b0658caad86b2c2ea961054f015f60c98d4b0a 0x93dccf61201a909c2a90daae815cb20220a0023787c4280202a53b544617bd26f4280cdce801ec06827342e230110b200fdc34c5e928042220063d0ab47834a0013adcc17d8a0620fab14874b29a16852501ec10888018f42d267a141724e4300f617f854a76a2c80ef352764a68c2ec43458744d8850549ac2039b56cbb02b5 0x654208701a5164d162f1366f036800016046e37a16081200489c0105138643858bfc3e2f5a1488f932a803f8e4b2120d698d67956355b1880abb8045080836ec2a7c29f8c4e42084400c00111d9416013a2a81529d29a6407e707b595a8018a04455e881bd0a0301a11df57e816de7495937085e44620210588801971bd0aab2) (l 0xfe76a1c0a10da02c000020183d0a1903019833b0a94ac3b591bb0bbbca9019302700503c0c8984088b041e851106b6d7da08887a49846072047757e92611e70bc9b852b2097c23babf4479c460d6b90ff1a96ce922020b20378321b52ac90cae5901564ac82a387203ea864dc2c882f2b4d0f4932a60b8b09437043423393bbc 0x8132690c3e21488d7ac22c03d838a070ee417bf27c40f05c22d6d0d488f5823bb867ea804df08b5b4d42bf924c1dde6997103c10d7e1a6dc4f35be1c81102c4f090f4931e844607e22612b8382b9640358151c0e1a657f26a16ac07d6440b169e1287221682221e9260b89694372a671c98378c467b4ea610db0b1400ad4f1a7 0x12b97c04f0b6856ac5030b138331b357a54ac067b000c726562c9ea28185d880c830138001e85d800603360cac05cb26c8a06d3d2cc2ec400000bd0a2f20803af09c0f8192d01c2c5fe1cdc87a32126cde06d070000088409e858201c291eb70c08893070990f4380000409e8503019b0661717ba28f381e02c076700db68580 0x833b8bdc52a92c55560127355954c311401498d718604fba9b4f4b6ccc2d8d40006636eaf6adb4179040902c01381f0b41f01081ea960a5500289b660410a1f028c3a046992bd46e5135185a1423de6ceda4271d2072e641408d874077c7a02000ba681a146cc3a5b4040616330063d6ab479eab219a5824f808458d8370c229 0x3f65154ae800d73558e2ad98100414d228906468728360a3c296fd742a3d5d0c25bda1e8183040ac260e9867e20940c1df34b35ce42b0f8852794372ad0e89c878604215436dc3a214040616d98cc63500c7b977b4183043a619f88277b4183043a73c23818583ae818401b95687101e30c42898464334b3e908460c0773e019 0xa1afd572961015f17fb073e1a9154bf25d06ab0f85530c2146cc3a2146cc1dfb68616040f81f4a0ac10370a3303e50080c3fde9c1aeb11232743c136c8da4026c1c355b664818d40b1b85138f7295844c0c7265a0aa6181296a7025006b81cf871542bf650d48aa5f903e5d082b428d56081b3635370a031ee56c028a678fa1d 0x8d22a99dca514031f2540001348046c7a414a1a2ad4ec1833b30c32212845925aac946e8f803d4070583861e1644d2831f1393ca94d23239e98e2a10063c2050203019c8ca818444150cd412c12d16532380407351357a65021c15f051980818304880a015c966a1fa946b1270d332e56d0d77898084129410005035e8f7287c 0xf88f001c7f511042b3cb07134401b65318b41ebd261323cc9fd4a834942f29a90f423e63e8147f489494d0197661374050acaa00bb8a7a122e5cb0d16c40300ad206bc0ac3067c338d98302eafbc0158809de4791f22c58b49da220060cc19f0ce3660c0bab0891e58158809de4d90f23e4f4c52d84ff1a51d04ca86291de92f) (l 0x530de064222901d64c5030e20884623978974a0e00a180b38f1429dc232c288aa70b000061c397d945c0c5d2436de388cb8506162183fe81428a444570c42d91dd04c9995701c2d8a23c1595885e015a5abd70440a181e52123a80f14c11f506111858400091e8f1aa800d49ad8303d423108042221a865a25b2a646dd11db5 0x582b906bcc14bdad2d90004de90f2dae3f050107223ee29d7028f24048d71a3c9f85938187d6482ac605865201eddc023ee8393f05003004645315557194eb5a4fc2f028f244f26390c4e0c022aa1c30b141173785d621349d1a000cf24188f4021408db0726a8460a292452242905f25da88e70048f151c00a192340e20f577 0x3d470c904f2639038b912960e1dc6485ed63849c0097901c1044a6064525bca011b08be8c165030e011cde0a6302123a8188a4823d012313814a8978e64f524b06591294a3092f540b591e716b1e1e58b8299c0ac79c5a478256aaa631e523066f04954584980978a6bdc0e1dc49c0097901c1004a6026e00c0f28856116292c 0xc0e3972618f8244c534986325fa8a48c74531d20b8e393060112d6228f0b053d27cbfe14f6860004a745d67926395c8013ca74f96792fe14f6bbc0c000815cae8bac62f8494de31415923c75017f8c4531329a056ba3e4959ae5a069c20295dc04370385ed6785271795b8040a181e52123a8188a4823d012046c473802521a3 0xc911c00240e1dc14c086e153640a939e506053084816a75047ed072154686b42d70c2157a0ac03f06b9b97de10d49f21412a2a66442a3cb2ddc5e18a43028d041126181564706003db36b14914cc282a1c75a460c40f2c03362b793ea7482823f1cac05ee6f25151c08009ac18508c1970580006600cb8c183f8a9c00c066c1e 0x18fc0700446b88002242a8c79607088326116c306030282ac1ed9b5d88060fe2a7003019b06262d807e79afb708b8611ff118b4d2a0e81809d24340afd6f0fc755574653ae4836ae19033b7a11640c167d5ecaf6970c369139b9e10380a7e9e121a5c1286a38102bca5f46d92709add45300b5226382c420013104617f9b476b 0xad73c2248181584f90e0088198b860c6b4262d81c72141726618a1f2a0bf5038770036eeb42227700e02718d7f8815c3002c1f1c8b7f03815aa15a7cb3c0301c01106b45600c067e9987b00505c9883e2a8ded29e114ce183802212030382054eea52c022e0facf2ccf40603360c88098b6001c70c305045e0e50d647ec85ae 0x4204622c8c10a861b8c1c2cc31074156f781b47e0111ae0e07e95380fc00089801432811b9601b6a804db9b221592077a6ab102ee022797f5674bf879049c6ead9b5662cc05b22596aa1ad0283c505530ba99b5b30b65f192cb551dc86b4b22b2c8265998436fc2aaa8028f58cc3058717f54026930141c5fa8017950011301c) (l 0x7b8717ca52961c3f78930044c00bcab04db95058293e43802273c1ad0458bc10d4741f80b0da1b7fe963bec29ba0844420af0a05c3cb17029882e416119959f8e0cb986000065c6a9811472a1ac98eaeea0fd5aa846508d423186d062a111361b470845fd41f82a7d621a22f13301286ca294898aa84a154e265029f2a8805 0xdd9629013dd2e46023f9d21bf60a16b5088a96480de9d05935b729be4ee9fd59d2fe56cfbd06ef2d0a5158f14845b22596aa119c6b4b5a9dc9ba6701889c46f6154c2ead9878abab66d5988960d6b3004426bd2116c89058381910ff29438a856023dd017505536cc3c55d5b36acc44b06b598022135e908b64482c1c0c31225 0x188878423961b861c2822f22ade03801af98b4690a3f0dc6bed131b0536024eecbb350aab3c487ad98e9d21ca8d819244406fa41e5aacba12967d08807af0aab59a842a81985d22e83b823e61556e9166a659384a773b2dc47d255729b20bc8532cb6013d6c34885622219d0845e48a8160e0de021a36fd3e43823a56c3b835b 0x700473681139e3fca1163f06259ae2a0930132c0a16b51ad56cacf9e1ac822f660ba8d83a83756cdae89316acc45b24ed660411f1c84962a677205823384499b5d122d92082583f022fc2009e56290591c28fec3d2d56c09fe24260536241eecb26520eb50694930fc1ae1a40880a022401d79a14b6119d4d4193cb8407d00c 0x801553f3812c3b93bc8f2486233b1a8f007ab023b361e60d416025630e16b94416f981c949660ce05714841fa4100123a61755b86e1690b0e670a290880fd118b5508ea11aa8e66a3c121f8d53258772ce97e2027e6e935196423ae04b034dd04e5d06613662e6d49446022c17f361632956c553d6b58cfea326237c38a0b012 0xe5984f2f1e1b230b8e793ba459e10b2c132d4d8f8f24048c1bec8f27e01f7c83a0ab7230a2652c0ca060de90d8d85538bad7213a24ac6d264acac36bb491328d8b8d8985c1e5964b9036a20cac88c08ea29558dc24d10bcab61a4051f7a0dde94b08845854f2ac959370b4842ea0fd5aaa52c51588c08eb870404a420fd2082b 0xc361c6575ba7e09a1541ac84405c41d4eeb4c41fad9128bc43b906f3147faa5856922650aa731a86d45d613af950883d1a72de8200d7da455270a2448b276d345aace789b252c485092ca04e83c2a5994aa298093b289cb25c8067c0019c308c162a9e1327cc0619ca027cc0a33027500171b846305a9c5b3270474c5a9a4442 0x55424b2813afe17789ed015ea02657fcab74fc1ae1e58a48ad8e1b001eff55a4ac33c919ebbc015ea02651f5aa554372b2288788432004c14bc275d8309e41aec1927fcd959154212656a0545015b728225271f802fbc88b3e116391e49db44da4f9e2352eb0bdc5e2d5fe900c18d93ab326548c24829f00610250d541fbe003) (l 0x8d7fa892f223e0fb61a6dc47a4b23191964b909c2139444644a2f70c16033e003d692add20ebfe479202460cd64817d97587cf420e0b479587851f84246e50a9b26681b79db444255813a3c963c0cb6e0bde80bfc4da6f93ba671853c24a587fea8ab4537c06de96d121713c93359d6cba6282a6ceda08d415a7095673c94b4 0x82c0125e11861f08048fb744fc0d998124246e66268551a502e3728a2f84911ab866f0120b3221fbbe5b146a82b2b281e2266946592e5b70a7b5cf09b436a1593147cb1b559420b6a81f1c29ed52fd28cb2ace455d906af83cf8093814981af86bd86a57da559cf252e1259409d6286292c2f955a482ad9328d9786d42a7cdc2 0xe796502746d1c242b354e58469ed46d0c2abc170b2da48e2d5fc6a8134d8f02818f244da08a2c197fa402cf0817bc4c359387740de4a58243e3853d905be5ff0a7b4792ef0056371c9b1531334a567056aa0b2c909814d827f8281a66403bc42a195c9078d9f8d9d899483ad41d96742b00444d35a0a3610a56923c8d9b9075a 0xa320993329c2c627a619dab1112245919ca01bb45890849da6c09963d1fd1634c502342f0337a574481d74156112b0e09ca6d3c458d870894059d740505c8d241bc00fc264446cd51aa144e6d2cf9689846f6a628cb29e9046ac0125e0313848aa04d8868b4d9fd163591339554726d587cf022c3ac0c3816354490f6a6282b2 0x505583db3eb00a1a8224382529c0e8503a80004c1aaf16e5205d2682a02be546d054b95601671e2853b835d81074cd1b5f106b2ac7719d66d6c485d2da33949ff13a665d27091550566d5cab1dc49cd295a2b0a21fe012252ac152e2b9910da9819f099446a299bcfd50ddb0a7e5597dad396f46294401823455270a454274d 0xda0b5530b0d3daa0afb202ff6f0b0d530ced3c487ada2c155eb450a8761443fd244406d564d8a52c32590289ad15d920ad166f0b0d5300eb9f50187045823ec50de046a6358e8e90062bce4dab0c5e73c10d385e1ff8e0821466588af89c262152800b8c03f089260e57cad1e8978ea4d158f960cb4144ebd05b9642aef067a6 0x2f9953044c2d56506d44da10d3d0b9e385e47fd8322306d8d69b6c4a89c0a2f78506121f5bd083f788ec422c8707b0a63042c861528cc00171da09ae60c349e5d8601b4144ebd0442adcbef1832c30082df230820922b6c0a3411d082ac3ad9641780f6c22411686a8487d6dca3a12028275f2a368f12155e23468f91d68f259 0x6234c0f5572a0008098401c30d035e86d9c2c0106281d94080b010969cd7c19101836fec0206bd031f820f928148e007f4109d1b423de8911b4ad3bed2ac1a969c829fa454376f780dab6d5914e24) z)
z
z
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 ad1 z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem replay_checked :
    (checkRange allData 59 0 (BR.at allData 0 0) = true) ∧
    (checkRange allData 39 59 (BR.at allData 29 266) = true) ∧
    (checkRange allData 24 98 (BR.at allData 57 53) = true) ∧
    (checkRange allData 45 122 (BR.at allData 87 94) = true) ∧
    (checkRange allData 26 167 (BR.at allData 115 159) = true) ∧
    (checkRange allData 25 193 (BR.at allData 143 1015) = true) ∧
    (checkRange allData 40 218 (BR.at allData 172 269) = true) ∧
    (checkRange allData 26 258 (BR.at allData 200 931) = true) ∧
    (checkRange allData 41 284 (BR.at allData 230 192) = true) ∧
    (checkRange allData 33 325 (BR.at allData 256 633) = true) ∧
    (checkRange allData 28 358 (BR.at allData 284 1002) = true) ∧
    (checkRange allData 33 386 (BR.at allData 310 533) = true) ∧
    (checkRange allData 46 419 (BR.at allData 339 770) = true) ∧
    (checkRange allData 40 465 (BR.at allData 368 568) = true) ∧
    (checkRange allData 43 505 (BR.at allData 397 737) = true) ∧
    (checkRange allData 22 548 (BR.at allData 425 1013) = true) ∧
    (checkRange allData 33 570 (BR.at allData 455 401) = true) ∧
    (checkRange allData 26 603 (BR.at allData 478 822) = true) ∧
    (checkRange allData 44 629 (BR.at allData 507 556) = true) ∧
    (checkRange allData 35 673 (BR.at allData 530 421) = true) ∧
    (checkRange allData 4 708 (BR.at allData 558 61) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 59 0 0 0 h replay_checked.1
  have h := step 39 59 29 266 h replay_checked.2.1
  have h := step 24 98 57 53 h replay_checked.2.2.1
  have h := step 45 122 87 94 h replay_checked.2.2.2.1
  have h := step 26 167 115 159 h replay_checked.2.2.2.2.1
  have h := step 25 193 143 1015 h replay_checked.2.2.2.2.2.1
  have h := step 40 218 172 269 h replay_checked.2.2.2.2.2.2.1
  have h := step 26 258 200 931 h replay_checked.2.2.2.2.2.2.2.1
  have h := step 41 284 230 192 h replay_checked.2.2.2.2.2.2.2.2.1
  have h := step 33 325 256 633 h replay_checked.2.2.2.2.2.2.2.2.2.1
  have h := step 28 358 284 1002 h replay_checked.2.2.2.2.2.2.2.2.2.2.1
  have h := step 33 386 310 533 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 46 419 339 770 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 40 465 368 568 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 43 505 397 737 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 22 548 425 1013 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 33 570 455 401 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 26 603 478 822 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 44 629 507 556 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 35 673 530 421 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 4 708 558 61 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlast := h 711 (by omega)
  have hzero : multiLits.get 9 711 = 0 := by decide +kernel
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


end OMA.E107H2R1H2R1H1

open OMA.E107H2R1H2R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1]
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
