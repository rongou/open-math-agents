import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted from the bitset SubRup + mono5 certified verifier by @bajisci, commit
7414cd75797ba9e3ded0e6921083ce214e8ca907 in bajisci/open-math-agents
(merged in proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1.lean).
Parent reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1 credited to @paulogeyer.

Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3 (g 7 8 10 = false, g 4 5 6 = true).
-/

namespace OMA.E107H2R1H2R1H3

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = false ∧ g 11 12 13 = true ∧ g 7 8 10 = false ∧ g 4 5 6 = true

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
(n (l 0xabf2f796c7a9b63af2740124ac63ab2f68facdea3aa7365b769a9771e2a072135971da6d8ead9b04ab37823478a972a26e2873459315e2a287346a3aa6f53b4a699729e6c23457c56de9a58eac9d85c8d168fa9de4a5e0d001278a49d14d929783689d4d198dac9b 0x496b25c768b8a9cd1401acde08d16b078abde63ef3782478ac41c48da2a534763f36f80127ac0049ef11725348a951e15b8a69465e09402acde576b1a54b5a6956de1a65ca78b049e2b023457f4a5e1198facde08d162812578a08d15ea5ca69b571e9ad174523 0x1e2b37a2a4357576ada41234bc8a94da129783515e2af18faecd08de2b207412541448d28fabde9329e2c23467a08d15f82578ac971daae1752344f129ac23578a00491f15c8a6b4ed69a516452345c90d9174526115e2b1172536048d1f023468a4e915a0123457 0x116b3793b4a680515e2823457d08d16f001478a048d1f8478abc63f7a6c01234741c48d24c589b575f1a529785663f3af5174536004aaf02345af4e915a40127ce9371e2824578a00491f82345ae4a560d98ecd9b1e2b7bc01245785d48d94b7a69931d62d4c5a6b 0x495ef045cdef4f121ac0acdef05e2af027cdef09eb378012cef00491e801247f00492f2187234048d1694c5a9b8a94d9d3b4569971e6ae4c578b4a5e1155dbc69575e9a412abde009e2b28ec9bd971da695c786b821c4916e8abd5762da41234cf048d2b0278abc 0x8e915e15dac790049f3d064512004973a5feacd051e2b012347a41c508d2b78399315a6e1a23458b15e280125bc571e9a64c758a41d144801248a004933801cdef0496af15c7a9b972de2a5dc89b4e5e1180124cf971da2a5e78cd63f3a7401234a636f268017cef 0x4962907251397b2af415acde869095c123467979e2f55e8c9d004ab364ca79b93295e045acef8688d6001234c08d15ee1a4258096b7bc2358ac4a520d92b5839971e2ac89cdef12b37bc07cdef57631ae3c478b012b37a07123408d173d3b48698b2a26c0124ae 0x97a9ef412acef63aae741278ae97aa2f41234ae85d08d401578a8b295e05acdef576b1e02347ac97de3382acdef81c84d16e7abd096b37a7dc8ab049162845abde016b37812348a048d2be2a5348116b7be29834686889e1afbcde5b1e26e0a41278a90d620a4125) (l 0x871c960127ace9315a295dac898ed1a298fadbe8b291e00124af11e37be4c759b92d5e28012ace576ade407acde09162b01258ac048d1fc1578ac465e0981234cd04ab7bc2578bc97f2b7a4c57ab049eaf1afcdbe932a26e08712515e2f78012467115e2f0012345 0x829c4925e76bd0048d3c478bde8f11e294b5a680497378014cef86949e02345ce004917057cdef53161ae8fc9de1eb37bd3c4a788688d1c47acde5b6326d7dbc8a0049fbd5b7a68011e2b0278bde829048c01234e08d22b25ec7ad97a9e3057acde005f37a0a1234 0x91737a2c7345049f37a4ecabd00b37be4feacda3726ae7ec8ad93de33a5ca68b815048d072413868916217234697b1e28145abc465e08c17cdef53169a42345cd8a951a13c5a6b4e915e001245f005e2b027adef11f37be8ec9ad536b1e1afcebd9fb22f40124cd 0x48d1721a52348b28d160a213581484d18fce9b05337be4b568a4ede9a4078abc9ff2f794c7a6b8b29e6c578ade979e6f40124ef0916af23b478a932de2a0a2134095e2ba5e78ad048d3be0713454a55cd95dbc8952de1a64c579b4f531e025cdef00491693b5869 0x115e2ac468bde0052af2074123096af7a4e578a15e33798dac9a86908d4125acf05162b02368ac04b37bc57adef8f11a6d4c5a78005f7bd3c586b8ae8da54b586901337be4ca78a00d1f384578ae09eaf7a2ba4588a9d16004abde8a915e02458bc0496b38125cef 0x8d5eba2ca45808de2ba2c745b1e2af3a4ea8cd0115e28458cde11eaf7a4c75ab5762da813458a869c9601257ac8ae8d9d2b573981448d01acdef095eaf22a7348535e9a65ec89d11eb7be4fcade5b22a6e1a23688294490478ade09e2b795d8a698688d5c2478bc 0x8da6f14a5869579f2759fbcde00516b0124cde08d5ebc01458a97a9ef18faebd8b2916c2458ae0116af22a736804d15e8125aef15eaf795d7c6b861c8d62a5369048d5e8012aef0095e2825acef41c8c58578def41c491a5f78de8b11e294d7c591e337be5ca78a 0x465e0d62ca49b012b3bc0127cd009e2b95d8b9a8f1162c24acde08d5ef024abde04d173a4ea78c052b37a4e5acd049f3bc1258bc04916b12c586b048d629071536056b7bc12345f52e29a52a457897aa3353a4567571e26e07512400497bd4c589b97df37a5e78bc) (l 0x67ebb358fbe9d975da698fae9b5ba32f41347ef8688de0145cef04962b812345e009737a5e7abd979eb34589bde4ad68e5173526048d33a1ca27815e2af4578cef86895e14c5a7b15e2bbe5facde97f2f7a5da78c8b28d5d2b7a3911eb3bd5dbc79831c4962a7346 0x8b10d5e4e78cd1e2b3bc078bde09162ac457abc4ed29624e7acd1162f7a2ca78b63eb2f42347cf05eb37a1a723486951e01278af869499d295834091a2b25fc78a004973e2ba34592d5a682345ab8a94de04589bc012b7bc4578af67eb37a2ca36911e33bd4c7a9b 0x931e2ac13457e08d33bc145cde63f366c14acef08d337a0a12784b1e0ed07153497b22f42345ad571e9a117354653569e42578ab8a9d5a25f7ade08d5a2824adef052b7bd4d5a6915e2b3e4fcbde4f529e24f78de4a960e65d768c53571a55e8d9b4f561ae187245 0x4ad69a54d5c7893d5e2a7facde8b1d6293c456b004d15d5d7c6845894d14b589a8b1cd224f7cde08d62ba2b478a575f2693c4a9b67af2b53978568b28d620871268b11e2c0458ac9771e2e4e758a5ba32755d8c6992e95e15d7b694ad61a64e78bd0051fbc012cde 0x57229a6072136116af3801358a93f2af8012acf8ae8d1a4ec7ad004d2b207234593962f42345ef871c968014aef048d1ec01adef41848d01278bc4e5611801345a53169a0578acd08d166a2c53478a9d1a25f768a08d6af22dc478115e2b65da79b63ab26d8fac9e 0x4d1721c23458b1522e2b53470496b364d578a97b626e0751260491e298fabde9fb62ad5d7c8a575f26d5d8c6a00ab7be4facde8adcd162c7368226f7be4e758c5762a6e0c213705e2f7a7feacd8b1cd600357ce576b1ad5d8a6b09e3378278ace5722a6c278cef 0x932962d3c4a7b63eb2fa7ea8bd09162bd4dbc78939eaf64ca57b08de2f24ec5ad4b62ce4134aef93295e65e76ad536ada64e5abd8b291ac015cde8ad4da012349a9771a6c1235ac00533781257cf04963381245bc4651c9a1ca23441c90da2ca3674f1296057acef 0x93716ae4dc7ab93695e22c534a016b7bc05cdef0049f7a2ba349004b37d2d5c4908da6ae5b768a979da3107124557a2a764c759a8b71e293c784b576326e7fa8ce004d2ba4ec78a9fb2af62c458a08d1a322c745a8b1d2ac78abef00492ad6e78bd41cd44801235a) (l 0x4ace9e22a436886915e12b58368ae8d5c1345ac97b1eae5e78ac8714a2c578bce63eba74258bde08d2b380125ae8b295ac145ace871096a1c4257871c9a12c593b869492015acef82849601258af8284d161a4267861c9582578af09173bd1a246815e2b38027abc 0x935d6322c748a5b5ea6e3f478a53631ae6c79ab09e37bc1278ab8adcd212d5c468b1d62e2c7568939d6367fc8de464a0da29834509e2b3d192835465e1167fe8cd11e3378245ace0049eb96d8a9b8b1d6ac2358bc52de9a0478ace011e2f10745131162af23c45ab 0x932966c0135ae979da293c4a790052b39074523052af7a1c7458871c8d0127acf8ae8da21ca258531626a1ca257428499e1a72684f569a5295846049eb793b456808d9eb21c235a9771eac4578cd0052b364d578c97ea37a0a512793d6b795dbc780049ebe2a7358 0x4ada0e52d7c46009f37a5f78bc46894d12c4a9ba3ea7352b4a781e2f7bc78abcf4e5e1153b5a684ed29e23c458a575e1ac23458c81c85144abcef4ad20e44578ce829d160478bce8b1d22e0a213809e2bbc245aef8a9116001247b0048d5e5e768d41448900245ef 0x8711e292c693b055e2b81578bc4655c9907253405eb7be1ba25787291e12c8a3b9315a2c12468a8b28d2c2589bc53169e4234abc53571e42578ad53571a14dac6908d22f04579bc93696325dc79b4f529e53d5c788f11eae0ca12700495e96d7c9b53a32762c749b 0x63ef2767fe8bd8290d616e8a9d8b291ec127aef9faa2f15e8b6d8ad0d5c0478ab8f92af52b5a684f1226a4ea58d05e2b792d7b39a3aa6f14dbc6997a9e7401245e00573bc1245cf8690d61194825869d1621a4278465e1192c583b8b14da012358c8f11a281478bc 0x67f36f94c8a6b531e1ad2a58498b1d1aa0ca12408da2bd3d7c588b1d1a25f78cd8b1cd180278af41c4d160c712411e2b3c2478ae08d26f22c78ab67ab2f4027ace97a9af4078abd11e2af55d7a6b08d1af13b78499b9e6f62b745a8adce680278bc979da764ea7bc 0x82945213c4a69048da694c58694f531622ba56900973bc127cdf828856119273697deb3a5fc7ad872896e5d768a53569a11a3468008d1700125cd4ed6124012adf9369e312d5a6993ea37a4f5ace57ab5e51a256809eb3be4dc57808d2b3c0125af53569e20a7125) (l 0x8a90d9e3b469a4b561ac178cef4b560ec125bce579f2365ec78d41c94481278ce056af7817abde006af781245ef93a96f4258cde095eb3a5fa7ce15eaf3a4f57ae08d9ef02468ab871c9a93c5a79006b3bc17acef05162f00148ac87109621c4237049737e1a7345 0x9ff2b793d7c5986891e19fcebd04d1f3a0871451e2f3be5e769c004ab7a2a437815a6f7a4ec7ab8f91e321c278a11626f64dc78b4b129a4278acd5ba2b342349ab57ab274278bce418904e4ea7bd4ad20da4ea8bd8f92b362c458b4ede11823458b9ff22f801234b 0x4f1e1ad4dac8b4b569e18fbd9e4b129e00125ad8690d9c014acf93d73792d7b58015e2b0478acda3b66ae1c245a004b7bd6e8d9b52da2698fdeab4f5e9a519783608e26f24fc78a53162ac23468b575f1a94d8b6a8a1cd592947354a520d5097812939d6702478ab 0x93b1e2e1dc25a8284d5c147abc05737bd1a3926425e04d3d4b7808da2ad4c7a69049e3352c5a3b0495ebc13578a4a958e52c683b05e2b34145def829492001347a571ea2c025abc52d69e64c569a8b1522a5fa7bc8b291a01478ad091eaf012378a93e9f360a5478 0x46c94e60872458708de8235aef939d6b22e4acd0116bbc245acf8b295e402acef57af1b402458a11e2fbd5d786982884dd2d683b04d15fc12abce87289ed3c489b0495fbc045cde93eaf38245bce4f6ada64e578c535eda52b45394ade8e12b8a3987149ea0a1458 0x11e2bc01249a1e2b37e3e478a4b531664f78bc92dd6681478ae05e2f395fcebd09eb37c278bcf004a2b11927349fb22ad5d8c9a9721a6d7dac8b939e2f23b458a8f916b02458de931da681347cd9faa3361c23585b6326a2ca35608d5af02356ac8b1d1622e75bd 0x97de2b024acef4f169a62a53494f569e62c435a4b531e12a376893f1eb64dc58b93d5eb24f58de535f1a23f458a92dda2a4cb58a93f1ead09451200537bc01247d049e2b42347de418944e2dc45a08eb3792d4a5983289e12d7c494b56d222c746b8b1daae6f7cde 0x5162ad5eab7987711e13d4c59048d2312b583a8b15e6d4d586b535e9ad3d4a69465609a1a52680495f342569bc04ab37c017acd049eb7c0258ac04977bd1958368b691e62c749a8b14d222ca34783284950725168b715e10714368ad5e28245cdf97b1ef42367ab) (l 0x4b62ce8178cde05ef3bd5fce8997b1e761ca25905162b96e7c9d871ca2d0927340495eba4fa7ce4651c940145ef82904d55fde89095e33a1a53679395ef65f78ae97a9e364e57ac0495efe1dc27a52d69e21dc278051e2ac12345b82905613d487987291601234df 0x116b3a0a2358095ebbe4e78ac01e2b796faecd57a31ad6d8b9a576f2693b7a49425e1140178ab08d22ad2c486b4b0e9ec478aef09162b51b384608e2f7a0a21458b28ded5eac6da3ea6fa4b758a4ad28e22c45ab81d44da1c238b8ed16681234584b564ec148cde 0x575f22d4d5c9a575e26d6facde5b5f2682369bd091e2be7fe8ab979daf14d5b694a9611802345701e33793d78698b28e6e2c489b93f9e291947230048de847acdf831049d8fcead9ffa2b60c214709337bc245bde9ff22b94c7a5957ef37a4e75ad8b695e424abce 0x831449d2d7b488add62a2ba47885d08da3d478c8f516b22a4369012b37c234ade00492b53c8a6b4f1e9ae4d57ac85c88da0a51378310494457acf11637bc04abcf93deb3a4fa7bc93eeb3801245b535f26d5e7d9b935d6702348ad8b5cd151a26395b9f66c0127df 0x48d174145acd8b28d222c734a97b5eb02345df8b952325da78b53561a40147df536326d5dab894b1e918127acd4b569265d76ac0916b34257acd41c4d194d5b7982949e22c57ab535e9a22da5788b152ae1c234b8b70d28245def97f1ead6f8cde97e9e324b589a 0x4ade0d92d783904aaf3e2b53690496f3d5e7d69051633801abcf055eaf10715238f916324da5794f129661ca89b05162b68ec9ab83048d21a43684a8d5a4145acf418508d2a453987709620c1357048d1f5194826055eb3c1258ad049173412568a049633401acdf 0x4f161a65ea79c93b16341245ce579ea765ec79b8bb11753d4569579f22a2b546a53a2a762ba5688728a6c1278de86889612d5b3982e84900abcef97aa2762ca35b46c95a0015abc4ed5da62ba5784ad69221ca4798ad51a14e5a788ad4d9e5ea7cd16273792b7a46 0x1eb3be3e458a115eb396e8cad004af3d3c48ab46894da2ecacd939daf2187345004af3a1b235800aaf38458aef8fd16ba3f4acd82891613b8a4601eaf3a0a714893adeb00124be8ad1628047abc4b129ae0a4578115ef781258de4b5e0ed2dab394b560e56dac9b) (l 0x93a9e293c7a9b4ed21a92d7c5993de2b24e759a93def382358ce57af2762b748a4f56da62ec78a8b9d1720c71284b5f1152d7b454f62d282359ac08d66f25e769a09163391978244a921a55e7c6d011e2b41378ac8688d9d5dac7b57a31b40478ae8b11a2a4f7abc 0x57f36f95e8d6b00977be2d749a531a26d8ecdab4b571215e8d9a8b7116e2dc4588708e282357cd4f121a94d7c6b93deb793d784b464e1193d486b009e2b4017bce52d61aa8fb9de4a960d24ec89d8b1d66a2ec78d08de2bc489bde4249c4e0a41284251c4a2e478a 0x97f227a2da78c115eb364ed7ac0048d364ed58c116b37c0124df04937bd2d4a69576b22d1a2567116af3d2d4a780096b3e07512393dd6b24f758a00492fe07412601173bd2d48694f532692d4c58831d1625f79de04d5f364ed78c04d62ba4f78cd1626af15ecdab 0x8ad4d2a2c589b97f5eb02345de97deb342478cd091e2b62da45c4b169252c5846095e3356f7ade8b28de25d78ac004d5e8234acd468d19c027acd536b1e401345f5b5e26d1a246797b5e280245ac08d16fc578bcf4b5e9182347bc08deaf12dab45535e96002abcf 0x86908de1a437883049141368bc0495f7a1c745a005eaf13d4b588f1166c178def4ad65a99ecdab975da712b693a005e2be2ca36b055e2b52c7a3b055e2bd2b473986d09621ca35886e88d01458af8b14e6c14acdf0056b360511344b1a8ee6d79ab41c551a1d727c 0x8d6b3a2ecabd096af3a4eb78c53972762ec4ad4ad691a5e7abc15ab3792b4a36015e2b8057ace4ad58e57ebcad42848d20a12480495f3a1c728a4ada8e61dc3578284d1e4ec58b4ed1da4015acf86948dd3c5a6893695f01257ad4f531a012368a048d2b60a1237 0x4b121a4157aef4ad29624f78ae115ebbe2ca57b4e921a53c48794ad64e92d6a3b979e73415abce4b568e62ca5698b291e62e458d93b16b24fe7ac8b91e321c725b86e8da24ea58a005e2b91b482686909a41235ae8b90d6a4fcace8b2966c0278ce0056bbd1b4736 0x9ef7be2b778a09166f15e8abd4ade9142379bc4b63115192735092337a4f79cd095ef799fcead01e2b380458ae4ad28e447abcf9329a6e4ea68b9721a6a5d869a4f5a52e2dc78b0116b365e76cd5baf2767eb8ac00d5efa0871349ff22f62dc3494a920da5ea68c) (l 0x8708d5e5dc69a83291e20ca1284f515ad5d7a9b97dda328fe9bd8add26a5f7bce5315a6e2c756b5b6f2693d7c5686dcd198ebcad8adcd1a2b74685bdf37a5f76de97def794c68ab86dcda93b8a494ed61192c7a5901e2b3c078def931e6ae2c43588add1621c278b 0x87108d63f45ac00516be0ca45804d6b3e0c51248328514057abc015e2bc4abdef535f1612d4c6893edeb22b468a975daae8fc9be93dd6313d4c6a831c5215e8c9b08d63794e8d9b9fb62b22ed89b004a2b4278cdf8b5d6316ead9b9ff62fa5f76cd63b366a2d756a 0x4ed69260a25788ae8d202348af16af3be5dc68a8b712ae5fb7ac8ad522a7fa8bc97deaf25f76ac535726d5d7a8b09eaf3e2dc358575e9a15ecd794b0e9623d458a01eb7be4feade4b1e9a23c489b93b56b001245d93f2af62c47ab4b571e04578cf4b52de12b7a58 0x4ad61a92b683a535f1a4015ace9769e712c793b87689e21da2798728de0145aef41d14da1d726a875c9a22ca37941cd4522da56997b5e30578cdf82944a207513497f6b38157acd8b691a65fa7cd9fea37a7fa8cd535ea6d2c5a461162b353d7c6883084d53b5a48 0x5356dea0c12ab575eda15ead699ff337a1a234883049698fad9e0495eac12367a048d2fd3b4a7982848d41589bd93f96281235bc048d6bd193726005eb3e1d428a051e2bd2dab698710aad8fbc9e830516a1d725a935d6b0014cdf4f121a41458cd8710d5d3d489a 0x962bbe2e758a091e33827abce0096b394e7c9d539ea7405acef9396af11a23678b14ead3d4b6987291ee2ba468576b1a22e5acd004977a5fe78a8ba91a16f8ecd97e9e382345be939d6f18dac9c4b15cee1c425b049ef3d5e8d6a63af66a1c528a9771a2e1c428a 0x9371e6c2578de97f1eb92b7a494b0e9e64ec78c93f96b047abce8710d6804abce8ad52695dbc6a9395a30158bde97b1a761c726b8ae91651b4836939d6f509123486608d24e79ad00522b92d5b694251c8d1957238b916f63f4ace08d6f791b35684f16a6c0258ae 0x8b2d1682459ab428904d3c7a564ed16693d694a01e2bbd3b489a01e2fbc248bde63aaef4458cef09eafbe4f78be4a8d5a12c5a6b82909601237bc4ed2966185236048da741234ab1626f38145bce4b628ed2d583a005eb399fdeab055eb3a2ca469869c8da1c72ab))
(n (l 0x48e6a3ca79b8b1e6ad5e8cad579f2b53d586901ef3be2b735857f3ab55e8b9d8b2cd611a28698708d6e1b278a575edaa2dc89b8288de00128ae0a26f78279bce82885e22c735a09162682458be93a9e2c457bce46894e4157cde04d6378045cdf08d5ab82346ab 0x8b5d1717ecd8a57a2a6e2ed78c8748e293c8a4b08de2b423458d08d1a362d5468539766e2d74688b5d2294c689a53572ad5fadbe9ff22b56d8cab8b1ce2a3ca89b8b9d1764dc89b8b952713c496b8b9d2312d7b4697ddaf28fe9cd4ad60d0017bcf4ad29652c4a59 0x93e96f24f5abc8ad0de95ead898b70d6a0c42354a8d5e02358af015e2b64ec7bd937162a0c435a0048df12d5c684a914e00458af016af3d3d5a780116b3d2d7c58575f2ad2d4c9a4b5326c478cdf9ff633812358d875cd624d78ac01e2b362d73588b54d222d748c 0x63f367a5fcabd8bb516d5fbe89009173e2c546a5be2b7857abcf4b5f1214dac58095a2f0027acf8308d2a0c22ab83084d24f7acd935d628057acd8b916322d47ac4b5e1a64fd7ac011eb364f5acd8b516322d438a93f6b3a2d478c08d62b63d478a016b37d2c4a79 0x8b68d222a546900ab37e2da4588b68de40125df8b552322c549a4b5e924025aef8b151a0025acd4f1a12d073416468d5a0025cdf8308d165fbace095eb3c02345f096af3d4dac898309168235bcf4b5611a5fc8de57aae261c268a53ab6254ead795356de14ead8b 0x57ab5ae4fc5ad4b165ad194835048df361d72588f1d6694d6c9a9761a712a69344b158ec0178ad575ea721a526986148d015acdf09633bd0a12698f29a6e1ca5784f531a60ca14b8754a28015def049177c23479a579f6b22ed58c8748d1401345d096b37c57acdf 0x51eb395e7b69052af3d3d4a58048deb21c52344f115e00145cf8768de61da2584f56de24f568a8f116693c48594f521a52c576b004de28178bcf05e2b3e0ca17800517341238ad869c8d4147acf4b1e1ae3d458c051e334125adf83105ea1dc45a41c4c9a4d76ac 0x5be2b362e546a4b1e9ae5eb7ac1eaf3be7fbace8b68d5e1c427893715ed0812369ff6b382568ab87149ed5e7d8b57b35a61d725c00963355d8cab8b14d9e7fcabd00916f12dac565fef37a0c12585feb37a0c134753971ec1267ac86d09651a4826048d62e1b7258) (l 0x8d19ee2da34946895a62ec5ad8708eae5fe7ac8b1526e2e578c57ebb3402345a8b95268057ade016af391b243746c91a13d7b6982948d25fabce46ca0d91b2a368b95e2a5e76ac5bdfb362e746a539aaf65f76ae9395a2a0a11274ad1cd92c4a6853571ae0a2345 0x8694da16e7a9d4b5ace64ca68b4b66cda1ca49b82851e24c879b82905e23e459a4acd5a11b47264acd5a63e45bc00516f12c7a9b4b16a6d0957124b1226e0a4235004d6f00245ae00516b91b2a684f1626c027aef8728ded0735468ba95e22ea7bd46c9cd8257bce 0x5eaf381257be97b1af4289cde8b1d5aa2c736a4ade1265d769b535a2ad2b5a4993a9f364fc7ae4ad21664e7abc93faaf12b4a7993ad6b22c43ab00499e8035abc8bb0d156eac9d05e2bbc1249bc46560d0025bce051e338457ade82849141245ae86e88d81234be 0x82885204589ab4f62d24248cef0922b380237bc86dc8d012359b86dde2856abdf8f11a681589de00517397fcebd04963be4c757b00923be4e859d4b568ee4e75cd8710a2d2d5c3b63f7a6a2c739a9b9e6b0178ace86dcd164e578d97a9b361c52ab4b5e8e401abce 0x9ff22ae2ec89d4251c4d19473582891e21c279b4245cd119783446914d92c496b004937805abde93a9e342357de4b121a92a48394b169a4237bde08d1a396faebd4ede9580137ac0922b7a8eb9ad8b2d228248abc0922fbe4ba579115e3be3f478e01162f13b7a46 0x424dc492c3a9b8290de12c49ab4b122ac078bcf8add668478bcf01e2f3a0b71244ade964078cef4ed15a80127be8b2de2a7fe8ac57eb2f55eacbd57ebaf62ec45a0916b782459ae08d1eb9093714464dd142359ae08d67395facde4b6f1167fb8ac0049efd5fabde 0x8b9d6314e58ab4b5ed267fc9de5356e696fcebd8b9d1b11b26398b9daf62b75685bef37a5f768e539a2f52c584b4b161254d8c6909162fc1368bf091633d4e6cad97ddb394c56ab428944d3c58ab821c4d608725608daf782369de82909e2098124832a26e2e459a 0x9315aae2d769a57ab66e2d745a57eb2f95eac9b9ff62b21d23588bb5e28278adf5bf36fa2d746c5ba36ad3c469b9bde77a0c72584b571291a28364b6311a2dc3564f5e95a0c278a57f7aad4d8a598b70d654d7a59004a2be2ca45908d1a6823569a8b28d662e748d) (l 0x4b531e64fc5ab83116ae3f4abc4b4f1e20c41238fd337a4f5bde831116812357c832916c057acf015e2f20ca57801eaf3e2ba3580116f3d2d5c6946ca5a90978234ad25a92d4c6a11e2b7c078cdf00496361d43584b5226a4d759a4f165ad2d486a4b5612a2d749c 0x91eb3d5ebd7983085162c445a8ed5a28245bcf0096f3d3d457957af625072416004d3340245cd8b711712d7846535f26a7fabde468dd2024abcf8b111e12d3a798fd2b780478cd01eb37e2c436b8b5162a2da3588f11e6e2d478a4b515e24fd5ac01177bd2d4a79 0x875cd202347ad8b5522a2d578a9355a2a2da4788b692315f7dad092b37e4d589b97f6b7a8fa9bc4b1e9241345af86d4d220ca15b531aa6e0ca24500916bd2c7a344b168d023467f8b28d191a35478b716ae0c523483144d20c537a8b70de13d5a685356a24489def 0x872916d3d4c7904916be1ca24597f6af8124acd04d6b355ead7b0499eb64d568c4b118ee1872464a959265faacd97e9ab14d586c5bb366d4d689a00962be0ca2588b68da42378cd468d1a62ed7ac8bb4dad9fadbe97de2b53c584b08d63354e8aad52959e14e8c9b 0x579f5ac1358dfa3f66f8145cdf005f37e4f79bd048d27012368c4f115a012468c05e337e3c79ab4f161a93c496a87509624ed89b8751e301258be08f37be4d758b4ad18e9197856875ca281378ad85ccd161da25987695e62da58c8b29a6e1ca36704d9ebc3acdef 0x5feb2fa1da47893f1e3417abcf056af3c145bcf87691e63d468c93f5e2a1da45c048d6693d4a5900522bd3d587993a95ee0ca14886608d61ca45993dda292c8a6b048d37817acdf008da6c1258ab049626a1dc45886909a20c4135a3b66b13d486a5baae695eac6b 0x4b1e92c057aef535699c025ade8b68d164e57ad97b6b352c7a699ff2b3a2da568095a2be2da3475b5eab01268cf049a2b17fcdbe5fb362d7ecdab5fb36682568ac15a2af25ed78b8b54da16e8a9b87089ea1c227887109e94d56785356da21c225a87095e0014bcf 0x8d2f7a0a72584ed69193d7b498b9e2f60a71284ade1591b58368ad4de02378ce579eab22e75ac468d5a50a13464f6ad265eb67b04d2fbd0a1367536f1e65eb78c8ba92362e548d97faaf22ea4bd008d17a2e54bd93a9e762e534a8baa2f54e8cbd4b1692d2c5a48) (l 0x57dfa2a2ba359531e16d2d9b564f1295e7fabce97a9a757faecd8ba917119253600922b91937258f916720a523957af1f63e45bd86e88d40135af46d60991b572693f96264dc58993e96255fae89004d22801349a81d04d51b354746cd1a1095713424944c2abcef 0x4e2b393d8a4942848dc479bce4245c8e1c439b8711e6e19824557a29b62b834604a2f7a1823458710d6e1c427b8710dee1b43670492f790948129395a682367ae8ba96f41378ae93dd6b91b4a3657eb9a61ca35b93ade28235bce06af3be4e57bc46d5cd95e7abd 0x8ba96354b58798bb12353d8a4b8ba9e6e0731454b161294d6c9b535ea262ec5bd8ba9e315fbd898ba91762e489b4f5e1ac4578de97fa26c0478ce8f92af22ec5798ad0d6a4fe8bd00d6b38045bce009173a5ec78b8bb16ae5fcabe9395e762c538a4f5a1242349ac 0x4ad58e8249abd049ef3a6e79bc4b5a4ed4d688a975e2ad2d8a3997fa2f52e7a5c8b15a6c128aef93a95f52d573b4b6b0e55eac7d576b19d2d573986951a10a3467008d16c1245ab9ffaaf27ecabc0496fbe5eb68c5fab2357eacbd579f1a4257ade00962f22c5467 0x97a1a700257ce86dc8d97fce9a63f3a6a5cb69a67f3aac459cde4a964da5e86bc9ffa33a2c836a4b120ec128cde4b114ed0a1423469149a1c74ab4b570e92d5b3a9ff2afa5cb68a04af3bc124bcf5fef2b67fb8ce86c895c12458b15e2f7c127bde4b5acea2b5346 0x57a32ae4c767a56de1a93b586a4f55da64b85794288d9c123abc53972f4269bde4f1215d5d9c6b87295e64e59ad4b5e4ee1ca2798f916352dac368aa15e04579ce93a9e724c869a425e0524e79ab63ef2b64ec7aca3b26f014abce53161e4014bce4f116695fce69 0x86dc9660b72344b56669194523 0) z z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x235768ababde2348457abcef234789ad145769bd368978ad1245478c124724572789458947896bcd245a7acd45ac568a2369234a2578257a012458ac0123bcdeacef578c5acdcdef8bcd24563469234678ab8abc567a457c45691234abcd9bcd125789ab89ac457889bc34578acd278a458aacde78ac345623455789478a578a 0x568b178a3589458c68bd478b58bd578b489a01342367689b12352569346b456b346778ae2acd158a126701275abc457e24585ace468a12371578689a247803568cde467a468989cd45bc2356235a2467125a236b7abc9abd567c4acd2abc58ad9abc58ab258a69ab58af58ae35698abd89bd589a57ac678b369b89de8ade78bc 0x567e39bd1356257945af13474abd234c678c5abd1367689d7abd9acd0147abef24694abc057a78cf8aceacdf568c027a78bd57bc045a68ac78cd127a0346adef237a45ae569b2568124a45ce25ac1236358a128abcdfbdef3bcd4acf58cd2459248a345a78ce48ac145a469b278cabce369d1345369a69be0136679b012568ad 0x589b23582567014a178c246b567947cf48bc48cd078c58de27ac4ace79ab69cd1357024a57ce17ac45ab25ab5acf2378357a69ad59bc69ac7cef4679459b457945cd48bd9ade48ab8bde679d1458134a257c258925bc45cf268978af267a49bc89ce567d59ab3789457f8bce69bc678a9bde36795cde257b47ac48af234b56ac 0x3579238a5bce14bc145c259a67ac25cd58ce459a27ab47ad578d04ac0145457d39ab4bcd356a0247389a78be78de124c12ac378a57ae345c17bc89ae01ac148a14ac14785aef348a347a357848ad349b6acd349a6abd5ade569a5bcd127c347959ac58bc025a014c0137356757cd7cde46ac256a68de567f6abc79bc59bd67ab 0x469a9def5689125914592ade5cef57de4ade7bcf9ace269a1abc47cd478d7acf4adf2349357c589d057c579c58be12cd027c346a58ef7ace127b789c456a38ab458b8bef459d357b0135015a035a368b2abd78bf258c34ac0235157c02451346468c25ad2cde4bcf89be9abe269b246a048a56bd7bcd49ad7aef45688cef4cde 0x678d378c489c023712581359289b358b47bd46ab237b257d8acf27bc15ac4cef347c48cf23899bef69ae34cd347d59cd0abc479b7adf279c46cd45bd57bd16894def05ac07ac57ad59ad124668be24686ade3acd789d569d078a2359129a3459356b346d378b679f49bd68cd34583468234e48ef248e124804570478236a3abd 0x239b239a456c679c9abf67bd8bdf49ac67cd8adf) z z z z z z z)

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


private def initPktList : List Nat := [0x6789, 0x789a]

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
(n (l 0x1214c0187e 0xdb88419e7b0a395e 0xf61a11086e0db8cf 0x15e08f8c009c8db8a 0x8ba09c4793371a338db225 0xdb1751a633912134 0x38d36004cc88d3206338d5832 0x1231e88e40928f0a63a0df2bc) (l 0x71ee356bab843c5bcc70ce06a194928034304d4be181 0x38f5ae8781a96f14e00cc0102 0x19171a6bc8109501e4dc87c4319c00c302c1 0x4dcd884447a00c4a820 0x716a4d1e86326e110d08ec0c234c0190201e4d4879b1 0x71a3a0811a126218cc580f1a600d60821 0x2d619c4084782636e00cb4935 0xd336e338c0238) (l 0x18c3282101e00d12981 0x79938ba00cc6b59 0x6708f8bb18001933 0x34c47c6019d1740180f 0x45d886e34478ce1a609c991b6 0x13c4311e64dc6abf 0x46047207d491030c623c6728500609d5e38a 0xb418e01834c1e028140338591b9) (l 0x71ee34baa391d000d478a124c048299b40c6348ce993 0x28ac1324e341e973 0x38c023c6745d 0x4608b823c740d21b400dc69b6 0x36a2e46011e00c740d2 0x71ee2d6b80d01e8d4ba99357a00c87903 0x71ee2d6babd01a18c4797526a03cc98210068d467292 0x4786171e03c9a993006af476225) (l 0x71eafc3186557a78c109751a623d1a99326a00c07a93 0xc988f57a00c268a7 0x894698ce0061089a020 0x6e619407b8f00629cfd903 0x1c793519c34d5f82101e00c478a7 0x4223c318611d86d007935006ae5c5a25 0x8f19c00e3038c 0xd111d0a35d88e614c5a) (l 0x1c6a3d35e1809b90f1be34c0782019c00cc8895 0x3c9a8ce11e00dc69b7 0x38f57c098fd824448b585390f1a6085c680f19c00cebabd 0x120a732633a2e292 0x38d47a64c9b82121e34c5380f19c00cae065 0x4780319c4d63000f 0x716a549a8030c823c0d033 0xce71a23cd8127027170138d3206b043198f) (l 0x47c6019c00c9aad7 0x16b22471a64c90abd 0x478ce26a00e30193 0xce11e00e30135 0xa16b0a03d0afc87827 0x71a4d0478ce1a600d6b192 0x11e6dc9a02101e00d1c98f 0x23cc9c6019c00d1280f) (l 0x2136e09c9a08f1a63395e293 0x46057823d4902719c00d55903 0xce11e00e302d6 0x11e00e300ce 0x4409418c19174 0x71e67801a1c1761301423b5ae649112be 0x1d9c4a2500717c0f8c5 0x332623d1293471a34c13829))
(n (l 0x48026c612d20a1128270064d0dbb8b 0x67828268e34dc10e 0x34c47b8d19e4d00180e 0x71a03cc98d35a84d0018a1 0x195a2a9171200c4680f5a413410c5f 0x89401809 0x1c684d5a433c132be01ee2469a2500667c9a1b6 0x2c0712e2c078c444a1344780319e4d169238) (l 0xc980f57800d1cb75 0x11c99336ee2e308a5 0x3887164d06788c 0x311c69ec28a8edb90c7 0x3c271ae2c6230c4764d0f604d1a60984e00f19e00dc49b6 0x34dc68cf11e00c9a193 0xc04b45 0x168ed6bc45006e34da009) (l 0x4458523a96b8213706783080f006839a28a5 0x262b041c8a11e81f43282371a0f4b9abd 0x13471a00cdb224 0x3268e34db00e 0x64d1c69b6 0x71a4d00180f 0x3dcaf0a3aab 0x8bef11c58a047a7b8f410a1383b0692c001c00c9703d) (l 0x71a00c9a0ce 0x71a00c9a0a1 0xa338f3dc12c8d919106af23038a 0xc9a38d 0x38f2e2b0468b872e613441ab926800cf408e 0x67850863052b5d1d8120431850738f 0x284ba00319e34c108635251841e947 0x21c01e295c78c3007184e50c4) (l 0xf006e2c9a0a1 0x134006af467b8b 0x38a0064d067c60 0x230b8f0064d0138a1 0x5038f0064d007224 0x4615a409c69ad60064d1c7828 0x714e09692cc076790971d636400c1e033 0x714b30f209c26800c8181b) (l 0x9a0a4f700359831955943 0x326803a30b8f 0x7886e1c719036e0ecf42d2 0x1184dc04d36e00daca6d 0x38c24d0070d2 0x4611a6085c70a10524d00938a 0x32691840704c 0x13400718407028) (l 0x71849a00e 0x11849a0bc71c00c621b9 0x8c257847ad147a8d569865340020dc04d01e00dc51b7 0x22500603cdb2d7 0x1185b7b4511a07c2682101e00cfda81 0x8c2e3912b8b 0x64d230b8e 0xf0064d22284c) (l 0x522e3d548610c61351280f0071855f8a5 0xe30934 0x22500603cf7859 0x22500603d68027 0xe3dc580f00718426a25 0x78038c2890269b7 0x422949aa3d01e00cc988d 0x1930c63b11e861448084528038c203dc3abc))
(n (l 0x34c9286134200d1e81b 0x1185c788b5a0295c584d01e00c46386 0x892309a014ae3d00855 0x14a891c7803013185009a0 0x43c271e890f71268c203c018d309a7b0479a1 0xe3c0784d007185c59ee 0x9a8923080f006e3cf78a4 0x46128e06c10a3d50a19026b8f34200c13008) (l 0xa04bc29046890862d6 0x38b09a685c780f00718410864 0xf78218c2e3c32ad7 0x340891c78a500718422020 0x2248c26802680301ee3c52864 0x1c780309b18407b8b 0x295c7c6109a00c079a0 0x1185c780b43e1902b28526e00c10809) (l 0x301f185c784d 0x2b828401b8d01f1851cb86 0x14a18c7623d0c2890108038c203dc3abc 0x1b8f01f184329a0 0x9834dc79a100718422020 0x301f185c7865 0x2a852a37e3090f36d070d7b87 0x22148bc70e8051e8a5142b583200f8c200dc6a1c) (l 0x1c780301f1850f027 0x371e03e309a1 0x718407b8f 0x2943246101e00cd0225 0x814a084d006400718407b87 0x804203c52c6134000c320a0 0x2309a36b296c878df4486810fc34 0x230ba25ae9411d90c0460a06f852) (l 0x296309a001e00c10864 0x619410809 0x4614468909280334003daca4f 0x294d046100603c108a0 0x301ca26a3f91a8ec19e40819035 0xd046100603c108a5 0xf0c88ec042d700668492a1d 0x84726851dad700603c320a0) (l 0x11840180f 0x1956b1a1007184818a5 0x46154ca8867a2443a4909b9332420f07505b5403442606534200c49851 0x6526a09c9b9b7 0xca28401ad63431862fb8b 0x2fc4d85010e1060a5e21ee007184bd23c 0x1b0e3c26a25007184e9ad1 0x230a7f576134d88833dc00cd92d0) (l 0x33431856b065 0x1185c79365a029cb41b909a00dc5386 0x12409a7bc53968007184bd23c 0x35ad184d084d 0x2c032050030a390e 0x11855b8320b01110ea1f716e3c01a8547a6841410f 0x38c2b58d0a25 0x2949b82800718622a3c) (l 0xe2c9b82801d1845290e 0x38c2b58d0828 0x1ba43a2fa1f7171851210b 0x8f401ad6717184d08a5 0x24eb5a1483d 0x8f401b8b3431856b012 0x14e4dcb41b7 0xd8a1f24e3442d9a102600d1e90b))
(n (l 0xd08cf43a8f4819d2 0x8c2e3c29acc00aa140f8a3 0x34200e30ad6 0x16b812343185c5804 0x21c0246851123b 0x1488790c2010246851c8a7 0x34318401812 0x2188c2e3c52859) (l 0x1185c786446e8610a00e34243c31028 0x136007184d090f 0x2188c2e3c53861 0x26ab5c01a25 0x26e396b80e34200c5390f 0x16ba3b0266849383d 0x8c268401b8e 0x10c38f0b68501d8130071849b8a7) (l 0x3431840190e 0x1184019a1 0x26a8ee30827050e3c6fad7 0x1351beb591da1e 0x1c7813007184878a7 0x239088234c99350264842d8f6 0x38f0071840990f 0x230b8f05200c09ad7) (l 0x16814b114070a75ac6810fc6126e0a44cbfa 0x5a08718244a03a22c6114e4d8148a5 0x4289238f1068cd129ef2d0b4a3080326c29c0dbfa 0x230b8f0060a4098a7 0x1ee09a5f96b10e78820c14b8f00718490136 0x2718401b8f 0xa5144afd1a80e8c2a8d69b8b 0x2802600e308a7) (l 0x2600e30828 0x16b80326e04e308a6 0x8d40722226e16c4c90a 0x2629c0183d 0xa70b451dc58130071848721e 0x4617e8e39c4004544afc4733853829c4185a1a2038262d3 0x38c2b5c09937 0x38c204d6b8a7) (l 0x2718401ad7 0x118401813 0x14e2149ba25 0x38b3464da142cc14f184d00df 0x5ad184018a7 0x118401ad6 0x46102418d6b8c604268093234 0x461788b5d3902124c3b0631a002418c47137) (l 0x1184018a6 0x6816b8a701c8900938a 0x46100a4cd6b821340e2c148a771c5ccfe885 0x46114eb5c30b8f 0x230b8b5440d40c12103e68149805 0x125af184d0003 0xb5e30812 0x230b8a5ae6843283d) (l 0x1185e202f0922544727471c684f0b5b 0x20105029c04863 0x4b5c099a100a29d1d828 0xe2853802026b5cd0805 0x3cc17b8e5ae7bdfa445 0x8c26856bb8a 0x3431856b828 0x2d7342e3e308a7))
(n (l 0x3431856bb8f 0x11856b9a1 0x230ad714ee3814a1e 0xfeb745ae68053b8a46a0a569809 0x46171cb5c148a7 0x46171c0a56bb8b 0x8c2e291a8a00ca6c8098023400a48a83d 0x230829004681c52d7) (l 0x14615ac68014ad3 0x2308a15ac6814284d 0x46114ee296b00219e681c7835 0x2715184d0029 0x118447a25552e3c2c935 0x8c2e3dc638a114b3154a2557ab48478d30043382d808 0x2d20ca3b0308cf714b59c78028c218cd02a9 0x461578e18af23d1d818c220090264d56001b472195c68a5) (l 0x5ad185c7ad3 0x11844588d6b6894f605b44e0a0f50a0036024dc386 0xac024460a6 0x28c2681c52d6 0x112802715184d0008 0x23c5a0383400244e0ce 0x1a071400a30a25 0x2a90124d41405b) (l 0x1185698284b6d6cfe825 0x10f86436c8900d80221f174d0b59 0x4dd0f8a50041911c8a705002467193 0x230b8f50a804320280b029c04896 0x4451468f4059d534206d0f947012a14669cc 0x4455984dd1ea1f398718d094750a4003101b004024058a3 0x46114ab41c30842628049b94726ae280d9a10120a11245d 0x1184878345461900481b71e685ae9cd) (l 0x44559887c0101b28e8f4049a150a190e6024 0xdc4571e6856b2d026e8750093128e0a032b868c2025660a7 0x230b8f1a6b40038ec70c684468613988751e88a 0x46171e2956806526ea850e81b14c34cd080970c4d4e6024 0x46171e41142865342a84698a526a024eb825 0x4a240511840db8a 0x240101a 0x92f11e11cc3d823c1400934118565225) (l 0xc712409206c4cbc28c2681122d6 0x6802d8098c2890c72d6 0x12611e0a02d9a08c202512025 0x2a83d80251e9b7 0x65013184d00a4 0x230a24340e3c328a7 0x1c7a2414b184d0057 0x54ce3c30ad201673052c61012680102d7) (l 0x1a08c202432a24 0xa5473185c59b7 0x8c268004865 0xd186433a0250f23b 0x11c8a58c2025c6829 0x117c879a044837d5eabe 0x1184049a0 0x971718432225) (l 0xdf21e28c52a248c2025c5c1c 0x38b0c918404820 0x2308a571602432028 0x14e2951200971718487035 0x8638b14e890528298c202541053 0x8c2e2c04864 0x75ac4940d86112f0a49ba3c 0x2010cb0a4808a7))
(n (l 0x8c2e2c04a24 0x8b46eaf1e101b44a02615849 0x2630b8b 0x879cd59837c1a064013184d8331 0x1c5284 0x2630a25 0x230809 0x9ae3d1ea854020441e1a10b7184a38cf) (l 0x6c31b8f21f184d0a3d0b634d49c23 0x11850faa3036e3c0c90b 0x1185c78275ac29dc3137004a156801a 0x8c2e3d51a8504e4391ea1f036294d190b 0x15f12816ae28da120 0x46171e4dc9986447a804db2be342e29c30a4 0x23d8c2685c5224 0xe3d1ec6134206dc50a5) (l 0x1184459fd036e3c0ca81 0x328023428949a1b6 0x46171c0650087702e6840d8a736ce2850136 0x8c2685c523d 0x50a6dc14937 0xe2a309a1 0x88020b28e450993 0xa16b802340e289a81a) (l 0x230b8a 0x8c24d46700204e3454e08f 0x230b8e 0x4611426811204d 0x230a3d356684088d304e164010a514209493865 0x11840101a 0x230803 0x44b184d004c) (l 0x1184d0029 0x68230a25 0x2309a0 0x34c672240c318539127 0x118414224 0x1184140a1 0x230828 0x1185128a0) (l 0x44b1854a8a5 0x230a25 0x11843004c 0x2308a1 0x2308a6 0x1185fd192 0x8f63090f 0x8f630b87) (l 0x461 0x1a81b09a0a51223c 0xe34bd03a066264018643228e414a93 0x1d1a10066482e0a4 0xe3419a2304e6845022400629c1d2bd 0xfd1a20a401c8d50c0f73240f19f0a714000d2b1a1 0x22204e6806700314e1341d106 0x3c21c29d6b82709a00c671a0) (l 0x2d7472464da02714e13401a240360d487136 0x4991e9a1360134148d1 0xd42622403600c149a0 0x23d036131121a10060d41380f 0x3f42c8cf90c0033423dc1e08a14e879c683b 0x6411c8dd9f1a143c29d6b0d1 0x11200347a0a40d835 0x3f467c6a8698d101ca88470293421910f2d6))
(n (l 0xcf919a386dcfd06fb89 0x18d3428f50f8cf01c51c14b8d1a200c0dad7 0x1c6ad63628f46ea1f3423440da2419e00c81a93 0x38d2044286780e052684159b4 0x5380f00664ceb239 0x222b8d6e6839130bb11429d792bf 0x1b4480a401a3d 0x4480a40181b) (l 0x5806b4928290088f4099be 0x221b8b6e8b000723d3264309b81821600c6782914a344b4293 0xb591221f0060a4d08a5 0xb606868060 0x52068019910ca8dc1d813 0x71a8f4d923704a4383181a1d43409b8290ca00c99a38 0x2d647a0a401a1f44842cd08ce 0x1d44dc1385b0344cc9a9b7) (l 0x2c01a28f4859a143e891ba105 0x298a747206002993 0x44800c14a1f 0x1a02600c681a0 0xc738d6e6b051b8330b629c308110c400e2d971 0x44546aae01a8185ae4340281f 0x30e5500f425b45 0x44c87814ad7034e34018d0) (l 0x8e1b723d67c37cd5b89 0x14ad7006e34090a7 0x10f2d724c0a4b9a35 0x38d00a00d6b829 0x4762e90c02814a2986e00e 0x180571ab5d0f0a6 0x629c22063 0x214b8d6881811c9b03241891d02800601445020) (l 0xe356babd34200c4608f 0x38d688b5c01a3a00a8791c860 0x15b01f1a601467a93 0xe3401a1e00ab5d1d238 0x16b88c0500151d8a703e878622be 0x5aee3401805 0x43dc682826aaf405825 0x2d746e1941781726a178c716f) (l 0x44571a878141a15ae0145381f 0x222b8d2ce9cc668df12a080878a75ae014b4a38 0xab5dc69a1 0xcd0094768702b2be 0xe356b805 0x88a07c319b82ea084761351a623c308085ae29475345 0x4437127f11e8214448600f8f705000c2ca1c14c8ed4019f 0x69c4519c7b9a145a) (l 0x19e38d16acf95e2370363390e08f7f034d0b08c 0x6dc8e11e8ce1a66d5c4b3e 0x871c6c455ae04c9a8a6 0xbc0a5a2809 0xc903c004684260a4 0x22283c26ab5c148a70048e91cb45 0x1115c6b44036af4301a114a238cd829004b5d1b808 0x88ae35a22d7036684d188e14e66d0e1750048e4148a5) (l 0x71ad10c8239078684012d714e66c2da1f 0x38d16ab5d1b8195261355e8d33364d4c0b3e 0x222b440127f81ac5a 0x2f62fe8e02f002574b34b2008 0x38d14a0a0d71a326ab04539a11a60089081a 0x6fab643033dc4021 0x1fa2737e4db86fa3d4700259f389 0x88ad10682d71bc0a4288a771a008c901a))
(n (l 0xe35a22731265a4828cf4700a053844006b5c6fb3e 0x38d14ab5c879a114e4d40f80357a0a0d7345 0x11b8ec03e4d50f0a700800847b45 0x14eb5c9ab8d47687222828 0x8ec6783500429cd1809 0x88ab5d0e829 0x38d0264d56bc45 0x11081423b26ae351110e) (l 0xb5c0138d0264d41490f 0x9ab8d026b5c010a7 0x71ab5c09935 0xe356b813 0x1c6ad7 0x5ac8f49323a242879120d3 0x44a6849a8ea0ca00c458631320a40f805 0x3daa80068945ea8f) (l 0x1551b901c8dc4180344ad11c484d 0xa45338d43e00cd0b44 0x29006e351d0a6 0x38d05200d1d345 0x29dc68ce05200c6821e 0x71ad1119a2543e7bc6802714200c1e01b 0x1c682914200d1d0ce 0x38d47a894db1b10240a442193) (l 0x505289425013 0x1079ac1b6362bd86eb89 0x41e71ad617b01302e6d8d896858033d500dd 0x22504e00cf780f 0x6e351d029 0x1128a7006e34140ce 0x342e34019d78be8f50e82819e43d12827 0x314ee351d225) (l 0x38d050890d08cf14e00c5023d 0x16b0cf4488e89a8a705000c50a3c 0x38d19e6841402744800cd8293 0x38d47a890d08a705000c67827 0x11e90f43e1111d22400633c07c5e 0x45f71a6bcd0a9308803c698a119e00cc99b0 0x38d14e00d1d0cf 0x1a14480a050a3d01e00c9b90e) (l 0x2240c80a06723d71a00c5280e 0x71a8f5120e801e190539a105000c5010e 0x71a00d1d0a7 0x16b0030c63b09a88f08818468a3c 0x116af11e8952fe64c2206300603c93b75 0x603d12029 0x11ea2401e00dc69a1 0x221a01473178328a7) (l 0xf47a00dc6a24 0x44a0a09ab73 0x38d14a8ec820df19e6d8c982801e00dae9a1 0x1c6a3d01e00c1445e 0x603d12827 0x23d01e00dc68a6 0x117ceb93544ae2413023 0x2d757e33c1400f0068d4538ed) (l 0x34142b5d1a93510803c5280382223db7808 0x11a88201033d059fa 0xd1e80f 0x2d704e0a09a8a6 0x50b590fa1c 0x1056e611009c5f0c600c93a19 0x221a010b28e62f0a5 0xd1e828)))
open T8 in private def ml1 : T8 := (n
(n (l 0xc67934 0x8336c894fd9d2 0x20cdb22514eae40180e19e1f62f8a0 0x6893514e3b00180e44aae4e98a4 0x22f85144a3a9540d11da180e9812 0x1b6e44a6d8419b401caf9c49d2 0x19ee34db36e47a8943045f55000c938ed 0x38d248894db01b1a24295f00301c29cce8a1) (l 0x8bedb9c381f3dc2387503c44a18dc4812 0x8bee252d04b0527b947b68 0x132db51a83b44a00d5c04d 0x61cafcf019d 0x61cb596089c268280070d002600cd0282 0x5ae87014a2200633907812 0xa103426409a1e052b5c539a1 0x1a076aa15f8290ca00c68013) (l 0x5ae094740cf1a60480702943cb5011865 0x16b86226a3b06883d 0x4588511c878148215ae0483103c 0x5ae3a8d01351168781480e19eb5074012 0x882b5d0880319e1900204c0c40d4308f7 0x43c8441493507801053ad719e04c978f6 0xd1ec5f 0x46a0396b82900604c68865) (l 0x148a75ac00c09805 0x1179129b80524380701314e00c0201a 0xa401a3a 0x8f4018a7 0x8bcc38f703b44a8f4f4135 0x44a00d1e813 0x1a3d 0x1a24) (l 0x2600c67828 0x117c0db6e01caf11d88302600dc4b69 0x3 0x3d0a60a450a25 0x48678a6 0x5e83d44802960a3a 0x12 0x14b8d0ca8907503d) (l 0x4cbc471a2d58723d0927b89304b02266c268d0052891c5c5f 0x318ec4481951d029 0x6e22b8d71629847a3d34234c220ce44917c06a1f 0x4483391d0a6 0x1b5ac0a51eb750c066c6721e 0x26e3388504c 0x1275ac43c0d9a1050dccd821f 0x4748906745e) (l 0x71a4ddc584d24e4bd1ec5f51a0a4851b5 0x71add11ea2443e6d0d099121604087099 0x3738be33894a1f 0x45f342e2ccdb8d19c89053829 0x117dc6b8b51aaf09b92747a0a09990e 0x22fb8d716af149a1f3420a1009a319c4cc5393526e66d46a3d 0x8906723a 0x87a1e45e29c1a90a) (l 0x9aad75668ed1ac5b05033853a1e 0x19c8922f828 0x16ba0f1a029c909a0 0x19f23b57e29cf81a1 0x19c8922f8a7 0x18712847655c268295ae890f81a1 0x30e5ae680ce09524c33887137 0x671872d744868097c5b24c3384a90e))
(n (l 0x3391245f 0x22f06a29c26ad5 0x339122d7 0x1b9a3b06a49cd0809 0x67224 0xd4f81a109ab484babf 0xaa5ba238 0x22fabe44a06ccd9340ca0a46803c) (l 0x117c4bb6e078894453870ca0a5540d0 0x30e36e9c95e935 0x117c0db0e2688ecf81b728e6845a88e1783f55eb8d 0x117de230e5ac9c91d9f028e06cab99026c3f45a84d11c280d083d 0xb04d00650523395983d 0xa4670a6 0x25049c14899580894db35d 0x3038d16a60853abe0522811cc42) (l 0x44a0a42f009 0x36c0d55f9a103629cff936 0xa46745e 0xa705268512b8c 0x45f4726d8539a1052894c1137 0x2805a8a726ce1d49b68 0x117cd08a70528ed129b6 0x45f5788949b05b1400a4538d0) (l 0x67029 0x1358be190671a0 0x699a1036190ebabf 0x33a2f8a7 0x3b82126c6dc9300f19d17c0fa38 0x45f6e80850f980580338268b555203dc5a3a 0x11cb8711e0d48dabc8be06c3bb8a 0x117d6000f3426dc1a8ce036af11ca92) (l 0x6005003c1a67a0d780e 0x1a689408843 0xd009c11e3381c0b4 0x6745f 0xce11e14cdb9a0 0x1b1a66dcd0ac1 0x11e0d5128a7 0x1851281b8bc34ca39b9) (l 0xce 0x22536e024478a7 0x6c048a644a6ddba8a5 0x11e06d12835 0x23853009 0x11c06d128a6 0xdcc14a350680245385b 0xb501a23543851c04908) (l 0x8ec99a1f0681901422624e0251a946 0xdcdb7ad74764d46f83511c06c418a5 0x3735ae8d41e22214206c2da1f 0x1129b68bc024478a7 0x8ba21402025862d3 0xd08d3012dcc87a3b 0x47a110c994703634c318090c2685ba85a 0x8bc890ba934) (l 0x1b9a390be29480993 0x8902201b2ea29404925341178760a6 0x5a8ae4fe056068a006e08c 0x1fc5a8ae50e23b46e8d41a36d2ea4d4538a510818140065 0x8406829d1d82826ab5c5281b46edbe2f08b 0x1b780947623c9a8a55af17845064 0x3547b1787b9a1 0x6807b8354491795eb6e))
(n (l 0xc22842ca25 0x16b9215a829cd00d0 0x69c5e 0xd2 0x14c8900d2d7 0x2991201a 0x14cb591208e 0x13431a24036b5933835) (l 0x12b59b985b 0x1120a6 0x17610043c3b15c834012e1c4516f 0x7f50e1350880247908d 0x1122d7 0x112035 0x1c690f47aa4cd7825 0x71a5a51ea1f3423340590f52602491821) (l 0x38b52668487a3d19a0248690a 0x71a51c9ba3d43e685c5a930c8024d7828 0x89032372 0x10f6dcb59399a11be4a49ab7314a024c6a3d 0x224 0x249a865 0x249a88f 0x4935) (l 0xd9750c2ae55fb8d 0x1c6b89016af960904476024400c5 0x886638d9aa90b6024129fd 0x1c49ee04a0a0f389e 0x2f8e35c4b6e47310cc99b936e13cc71c93ce0244200b 0 0 0) z z z z)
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
(n (l 0x7ce91c4e16df003c181f0c8e2700df08864a91c41efcde001f30f7f326286c206d646d1a591588689fca9a20df7648a9146baa91897d2274526918b4b6b1700c6ed812ebe33f08a3ec0e822b2e9018358c0250890964100602201be67cc6f7ad31c1c1781d0601a75c9498b8898236a28406ce17d0c58bea1e40d9c616cec670 0x69d61987fe0978e66d3d4587cb258a4d2c8ada254fb8dba58c30284b719c2204082925f5a3695b4fa9254fa5158cf90fa01809833e37ecdb2591242b284690133656dcc9d0242f0b1a1abc992b42b04c2fa122c0485e00209af0259d336c07c72409a423e9b552724c23cb3c1e6441c0004475368b3a467841d82261f0ce018a 0x1cfb5024d086a0e07d5967ec5530de618c1154088376a97595a1bfea994b27f085ff46ff3ae2ccbac06c0d5385946dd2371758940833aa3f872ba557466e26e565481b7b420558240f9e50c34510ad0181b70b82feadfa475a90e2b01a1a80c7c22d9adfac3237cea14a2319ede65284af0a1b6965425099f1a3f5301b6690fb 0xb0dc432ec125309665870355d6042c9a46ea6981b25e8626f6a2d2a214dc2fab0eb8eb418aeb845bf5f50a5127598cf94ac286da128cd6256036ede66619d66a9b98419d9a4194b4288d65ca5065a8a23025ab1c06cb10b8378457f722651286f121059d61ce0b039418060407a09488904080099aceb82c20210a0cc25d03a6 0xc088c53447d8c34848b578032027e46905e1163f426113695a29828b06ee8910759c60995808c5271c0ee8d6a491a74b00b2581ba0e1b80df46104ed98df556d1a37fd812c66081b9b82c1a0c0265d5c4662186797a2e8fd30e07cf024d086a0e07d5964de618c11541bb595a1706f2b60912fbd0f2ff805a3fc380120d41862 0xf94d2dc8018a5e636cc5ddc05d3c9ed8645abc1a7e4b82c3eb836085837b418a479c2b314dea938c50de4ff3f146f27f8c52995956702aa807ffe08fe103b9ab1c166a0be0935a9c404f45100d6f82c9ed86c0fae01870022ca37eb70b0c5c72e787dc2b02b023228031c24ecce0d2003f4401f4dd1c85ca449107025949955a 0x220df01bf8634bc3722da82a07cb286960965268560a4e1901a7e49b85c16480d2dfa475d268562d88d21c4a6d35016849fce9782d6a7e44ea7c4480e10c4942d621d8185037b37c8dc549a159992dd113a8993546001c08249cad5543856629bd5273080e137ca97e138a1351007bc4a8c7d9c48707822c3fd80dbab0bc3b33 0xb88da4957e6bed4176e7e3000e02157ff82c9d4480d2dbf4fd03a25c495155ba5c488a14fc60032210b6ea43710da247d2f09512732af6e61004db547e24c2883b069607b974168a56e22439508fadb927013c20daa0e5498690760425d05331870a4d0ef4a86d68c148f2837a9b4593fb68db308c527f8d426e86a8c003860c) (l 0x10736ae0430cff55fa20e8017f57f70306881c4e1c461c3e1c3610cc9d991b1c2e38943b4ab6ce8300c3ed882da758661daccd039b04bd131d0b9d5418f4c89839c1871a3f00d6d441180181f1c9022e9551a443e873830e3432a5e01d26cf7200618f838328c5b953891e4e96e024b88da379f6a9f8c02dac38101ee96e024 0xfce06885382c6007e313c5b50387787f9685007d8c483c4e0a418bc3355992ab971110747fba0a913a5b50250a07df370a7c25860cc840812b8eb521cc206732ff64a1a85e688ec2c88961a4e2b30c7402719a46b99b5e39d458063ad06370a245400ac1ac48d12c30893231bc2209ce0db2b711023b001f837b00c324fece34 0x56347905bd4c06dd45a28065132a2341633641fcc814c02e3f841e0717871582c0c0a9d40e2d9b2177d10f32b6ed72a1b354dc251520d91aea5009c8a5060fb929845a75866fd61fbc4f20388900804024c3f5898066d9a4542c1a5710202349413c1be50303ad42ee2034883d8404680e172d6740d382c6050661905b1cc130 0x8a5410a7907df05410a86bd034510a138dc21988d01c04020eb39eb46810346067f4540a9f5bc2294153374271c34a1cac3603303445170429e48d01c040a081e2ceb9400e3cdf2577f43e0c304e59cc8e54bd22159526e10400f57460e3762c68011df40c43f56407fdc3912e6298eb521c22dfad3ac626339d800c131cc722 0x4eb0cd2ac7304d331c87ff456bfb40e6dfa2072efab6fd205905e889601fedf70a2b1a84c103127d0c038b0eb6ce2241bafe907f703937f289e24e8e5411a7d7e5b82ae207caa04a163329cb069542b78388943958bd066068a0853c81c2340805d01c79be41e29403a17314a0c461502959bc1be54facdd7e870d060279fca 0xd0f880765a8a4275843fa57107a508a268cf4c33321c0e61c08bf8c0302041d06252224b8280010133cb92de9685a162e2a444a0ae0cdb0bf6e320b057112128a8d00427fcb5024cbdb78a2d4841675c178702c458884dd448675fe239d140b3842988034a044dc25152400b99b5ee2a1f1fd607014144020418066184088940 0x14281b473a051250eaca0511a28945c853447dc65bd1082d0b2e4b7ad0bcb503285c22822bde85710afee44ca88d0485eba8d306adb880754482c38cbf66f4420090bf691895842e38ed9ca06d140a841448530b0e32fd9bd108128285222e38dc090bf79725bd2d0b42c5c15c04fdca235522a8d45a9080e33546a234b3ade8 0x43a15002b118248d12c6cd600648bd0d0838469178026b5a97112042178008e7d9a5c109120a63673f0381469c64b440ea24200c1622c4426c675fe228154a853038e128a93668025001044dc2e224198e80ed2e699805c5fd2b5c1040281508ce514489438e809d8441cfa2a48cbbb5805ca00fe6a450b8a916749674046d32) (l 0x67425684c22b0e429485e03812ca4c7358035288c06554228352000e018a1108bd60c008e3f037f0645e1883721c01107f0635abd5c76040e331cdda6e86a8c00386709496e2204760601a583a7080b0d495e4041508e0736cc69461806186e2f40e8c1c250b348bc0135ad4b8890210bc044441fc18c000042340e0236639bb 0xc800de52a58d17c29106494084722934b1107f06300031768c737c54e85c2184a5685800c291113ac06708db3108e64cf886100e4084ecd324bc0011104a0e7fb2075e8c931c19913eaa644f2fab38b12b1804cb946802f40606e17822b2c68d8cfb40042edc2435a0d90c0b3adb3075620c4ff44ec3323c93a980db8c520751 0xac601c7717618e58064cb895ae75801d98d85548e64770e31cb180205d14a49d09c076e06ba851cc91e054a79410fe0204c9d6e527706d7a341c8e5e19aa0f923cac954a1c86070e06b17d13c0a86910a55084099ca4ee1c955733959e298b29d1b04b0693c3438850a65a433b55801d984078ee205fd59c60d6018958c0369c 0x20ea1c961a767717142b01218eec312807fc50a5d54c3806a33e5a105c04cdf0c72a7486098061f9ea07120591011021063778191320006f959f50c291113ac331296180ce3987c81bf8d2214639c9653a39921c36036229914ab48676ab068c2f85222501909f5fb11213c81d780e688021a3020027e0ecc696203c77102fe 0x3195404dc8206e1f4206c1d2d01074195404cf87000370b510030621c3fd50fa0195533f42d3fd50fa380a4380640386c68c5438d226b2248507687465091f479c9c701841b54da22e92633c384d2c4368c337cc0adc668b01fc110001724481a47608cd7845e96b53f2240641081c21a17666912e0e4f3002f02125c056e000 0xa90e4e024c21b71b545d12041caaebab1046bf3721185e021f8d8c5b85cd7e6183a0c9e070acc537aa4e7f437975c7f9f8a14fe0b52c5a088aad06cff92e4822ff3760fd6bf042c3753d2eac562e6643999b04e13930d22204a20ec1a5b4607b80db10d5c760128398c522ed233700da2221841d823ca1f58303a471aaa8bc00 0x1a92daa3ac5a0881895368d206c9e01c2034997416809a58078600062f0c001dd9bf41fa5683e032da3cbff556a3cb3489701df8a64fc0e0407a37e0f2040a43988c38973a4081f03bb03c85a526c00381b2b2746907c02653240bdb874a0488f22f0403abfef17e1b66aeba22e67fad4fe99c7a9ac68c8f08c9806430f7108f 0xec207c394d0227e300d281c080f079475a5c495155ba5c488a11bea7e3000e193a3086caaa10c28132a1547b71620242f04038c89b74950dade2c664d9a0c460a47af0f9d2d6a7e44889d4f82ab189070942c121a4df86e20f14f0577d031111aa389843ac1accf73f8899a43ac0000072b4db91a2048099780e04b1784c5ac0) (l 0x6062e1179e03747025d100c00a5436b4600978b78fe36cc5440c323f52c443b03f831a26b9ac21957d307e080aa8cd603263008704a9499b58b44600908bc5f8649ad4e410195508a0d4911fb91e99c619ecc033a10005685625c1d480058131086937e0d0972c1a0358ac04cd26dc365024078e2f11239af0e1559884b80e 0x5990fd98241100d30e750c2959866036c63f4d233f8ec15249088941cd13171432d812e8395492979a10d422822b10c1e501f66209df60a3c3111210468dd54cd051c0220253324e5a89d5e5c4c892c000adad89f32c00dbcf02434d2b815a0d851956dccddc3eb1046c8807aa8bc3723fca651bc852c501e5b2ac40554930a2 0x71621b66b90c7ede0043b58522256609108941ccb2e620d957294036a001e7f07629791d6831b36e5680371764df801c0cd45b01707e0e054c450457863ec0a870b0c5e2854c06d63804401ade56aa83769fe2cc8b00ccb7c0b8fbd4c02c075a5995e5bfcb602e0de595a571ff0244810704d28824293e619a8158117561be27 0xa85dc406925892b5c10ed5c022314c0009fb295001b3992346ed450238005c004c2d022518559a80482b12a40d0367508882908bcf0b988661008941ccfc12ebec5265d05a1c0a986f30c60870b6e56fca557540cf7141a608237d5b95d5481e40823afa2cba754a55450041a623adb94e56831fac23bf01261c57fcd40661d6 0xd09285817b50c23c4cd2258259db05171caedd81803d4126f2a422000da1ce676c741c5b671d6437a05ed47eb418019ccc5423004368c3ad5d70ccc8306d1811a980db00dc21940c6691c48bb4158358007c780960069323099e2348850026c06c41001e7924451273521c2992058dc800da6afaad105c58a630072c31d806b9 0x6833445c58d886acba6d81cbe9cd6d43a02a0c08e1478aae03db664872d97866aae2220aab33dc9e2f0cd5664aae5c44401516d41f8de1a3affba89d4f8189285a86760d22588ed002b47490a03d75042a5078a786758deaad4009c1506c4850a646933b558082c131cc307067834847281e986f41836c082b1b08e10540046 0xfe513c88d3eaa052b12c40f7dbc06648c2a052b12c5bc29f5582cdd38683045289e4e6273f9436240b199716216a43a87892b30dd100f57a82150a9cb10d3acd853c81eb91a040a081e2ceb940aef8dc8223a0ae084601d8e4dd3698263990cfa980db7c99fe29806314ca34081a3223a1fe8e0c0312bc102950941fb9822580 0x55a200681d61ea8ad6ec1105d0e64e223603311a04000ba09281b3de14aa360102b1480376060072e00b958d5baa903c902c6e51d7d1657013f9d6619abae111d021180e9468100839ebfd0010c1bc0d8040ac5295a0036df045441cb9cac6add5481e4817d1609a7d540a2941fbd2b12c5bc04e560b374180e541fddfd20726) (l 0x2f1ae7f085c08335cc07c64b5365cbc6b8102ff0398c20bc2e2e656485dfe2b013c86d9861fedcaf13145dac08620eccfd8583b903e89e40700199675fb0a34040a2040251bd1aac321c58358c027d3e5430101b671ac7a9a260197c008e51e2588a2c1a43a142c72ced5710528d00178226c0204f0940212992058dca6af7a3 0x3b7651378eb201ce066db045ee180a04802af4301c8360281060400d80a054203e2bff5820b0a7001b83aca2d99ef152ad1444a4a5a6baa1b90e02b8070964d1303fcc66559aa0ca352568912f45129400408314c0380d704100331cf64c1192ff89721cee1c15b01ce61cde8f535c171fe050d8481cd61cce105e4c1740205 0x8b57839b0fb64ebf4c12063b5ccc87c0d635f9d0619c06018e81cb3683a4c3a3c1ffc3a2dfda1d0e28f6e22720c80025802381f3b434e72de0bd0741873f80218665d41382027708b2a390c2300baccb226c20c438fd420e319276f1764b1a3be4166523e45520b15b2b0477a538e43b8268c91003f0c08ef544383538162880 0x3c16242ad3c4735566b4622428910627fcd5a20068af78e01cb04dc6e4570531d5607d688875392e420dc20ecb3a789fb1d04b960d0435aa02041d05a34250218ea30e9f39e8d0d832841f9ae0b86080fac9825d50e9b03e874b82c4468940a5314f98dc841d9675fb37a26080e034106e0204193e807dabde10013f2857e02f 0xbd1924018067f945b54c2229ad4e1614e003b03b739aae20586c050253942001b95e70f9a200e2244bd144b460105d51445c10404c0014d5323c536007ee0c94083e3c4a1159a4bd2242891063b0d2b0027ab641ea1d7e1d761d6e1d66d15260a10bd051da548e6487783f303ef0d013ddd31d5ed8cd81a46051921086ff8972 0x7230d11a42e1096aff8100ddc2b60c0ab4477a5089a0425bfe707fda328e41c4ffd5084b067fe70759ad1841fc62f714f61fec0fddfa2fd5454aa64d8130140a2ef00a63c568cf8fe8ab45fda721a330468e92641fa50ff40e2885da84108e0c1f7258046e2383ff03fb45fe3138ec7495a90ef107020044827f887756aeb8a5 0xdd806edc451ca10be00be009ede12b0d8692ab0105fe83684338cc00b10b6fd508573609ab3607328ad039b147b1d9620b96033020383a60831bfe20e4c0d9c012cc8042980239ce4bd2ea03e700430a9becb7111b40776d981df760307e800b6080e199f72d39603831304c5fe330203a5820cd10a478d0468302109e3bd005 0x12ed1a200a10982a64014cd80f140fdc192815668838bbe2a4f10701449c2427f875886e1fa0c713f6a395804f3a75b20f54ac8ad37c85a1a4e64014783b3dbc025da87890d8234011412504f05dd2bbf82042db45885f004f4acd2566e830388a395bb002f9186f0199f70d823400b10ba09281774d9d62a2146c17a6f000be) (l 0x4008064c15ba109ff1ae7f09e2075a640d9384a501068d01371b968035d142be31803a0be226010c1a6eea26497a6f009763311a69092d5163f47fc0c0f12b62009017dc08060eb10c605e99de9c2427fe868003e3904bd568b781b0097674a07de04a341a004025f10b68855628e94bd00ddb8881f782319834082eb01b0de0 0x1292763483b19e2639e19a470c03190a1f5eb583cf248812e840240ff10c333c528fe34093180298063979c2524ec69076076990a55c6c053a361dd1432589615a6e67d7d9840b4569a304b00db03e661639a0851d4b3055c274102628f990ae03925e12b44a81c3865b4c50497400a60d6be358e8344d117c4c08075ca05d50 0x66420414403b88290f900662f3c520a07d3e60dcc01ac0d09413e9a30cca1488ba859c70420300d0a39a8f05160d21e44cd554bbc086b04db64c0401402b329a434603bb1dc672078076f90a55a8d22d4876d801d886700676948ac4960615a4ad20218c330306c4430e81004ac120423300d635083b5c5636e4a404c96458ce 0x8d0c82c132cf67dc2ba516096258429170209b6a7e858e86a101dd840f016a4b3c3428782ec10401da5436b00be3c57e8209e287738ac706db2d20a3b9e0429e1dd802946f5c1865d728dbf905684a2c1a4258b22145c531983178a5b72b5888452e2782590de3a0625a152c0401470ffc239447c93418759c5b66aeb88619b0 0xc86f1d112c4b038a00e6d2d07e83062ced06b28a158c8cf036c8700a3e330b440629a0c319fd300de4b0851d14105c1f10a0beaec01bb1dd64295d2721b612c1afe4b082c32650b403bb1d06d7a0c10c619961602022e27c584795704398a74b1108a7c34286c33b421bd5d2429dc0209b6a458fd0b104b5080eedc4750c9625 0x74422c087723caab004e17d0e8008abbd8cb400774f861031250b50fc3b0b3b06909625836000ac8524240228215283c4bba9413c33824698c3483b05a0a14303e31d021ed1325018163508b1aed41074906bb641c23f41b4aed41074906bb641c23f406003763d6009d556362b8b278a19a4005642921244f6c0be9365d8477 0xe364feb728616510334503a18310dc744ca9403c0c0fa08364a5008369ea82d7955f26eb110658eb457a913b80ba7c86980158571a625cb00fe0016cc10263bfc3bec3bdd2718a0e0843f86bd8cdb6b0c534e443ec1300f603974d4147e98843d8f47e081a4073d002a20ec6700016af14983b120a8f103db55c1de61dde347 0x95cb01260683c3c023da8a34b77329a5702b425cb504022dda18a125b589116260b008106e996814b620ed5e75e9460010e00b75fa04d2e040878587839ac1509889c19200fb70dc22b988752c1af632855864a06013e8430cd8332071c0818e3301bfe3a0c0380ce20d639a0c804ed4e38c8194e9a5a165cb2d4107c792c4c) (l 0xcd492e602c3e61cd1897a289107e995c081f9d06198a63d630003471c03c903366ba00d46878b878981ad6f5a162e02118224c9895ac5c64161d44025c5404206c899552222b2b53c8b014c48bfc0e61c11360408360f4e0a008099b285893e8f234787dbfcc33d1103ea2407e71a7b14806b168fd86912c25cc4c6cde242936 0x742e6118060300c03792c214745041707cd8c07d88874868f140d0382b8ae0028c752c5009ab4e1879e266c004fa6adcd4880d255a33bcac256a526904911568d241ced03cf6a6872690962580afcb40a604025f10c3338b87e312b53046672f809181e999038c0380c021006025e83e15a972c1f7c4cd02337a60a75009b5d 0xb83e58219b66bba7088de81a38e29c80b031a3d135cc2354c7408603088063ccc3cbc3cac72a014e8203c9c3c8c3c7c3c6ceb2aab5ed48a82158030cd344063d82800521804658051d540e07c6709420de8300427088b2ecbb855e8a74bd152d13b173236a20c78c728ad4ca1c35dd00aac90114727914c430cd8344cc850702 0x80f430ea9694bea6cc1c09ef9c276bf01a9a4cb430cca245efaaaff17787989aa2b90de97d5e001c6a88a2194d18276dc4f35367b1181cc19177807037ad1850ee474bea5a548c84e0380204f24480702570fd6711fb82f89c15e00a2387e3e0085688280145c6256aebfe80c1f711a005d68879f879db4ac79b976402ad323 0x7088f29082010ac3ba070270057856dc558ec8301e68a2d100546c828014144fb819cb0709c8028bba9401e210b577cb35ed1caa08111bd5500089e24e853d8606610407742b6c7650001d4aa78f4c606c068364390051a21f0050512824a00f126c80140e13540fedab24d00ffcc802198217bc2003f648930058038026c890 0x86eba90838381f0296c9ad7c48df95e8217a2ff9f0331fae580403ab54b13dc44d821baea560360bd2c243301c45882c01cd188011201013fe2c4e402c01c400890083842008df51a112e76b02763e09ac02cb3473cae027f30ce836cd5d740dc55fd60a0501444cd064c8c10e1d8b0d102850c2a0758f530f4f08930f4b0f4 0x1c71e86c06801470ca06c81e25dd50408960b055211775b13951623bd686e42b45242d2b5c13b08aa41622c55b1395a30ef5a188ce0ffc3c24d00feda31c317b81c92b448801384111daba016608764dd04437f89d740e1e60f8d5526abc0237e6c2b008970e4b0d2c81eb6087e08764dd00299026c97e43d5d6124d52f41136 0x1a001d0b98462980c021900c08004e21e681c0f6b0f673cc06d3ae81d7958df249d39c8a2c764a42c240e8de2009d8457300843d84530369e6492846daf6a08036ac24f3043dc92b554029c223bae80293a7396ec1d90f630f5f4ac4b154a822993450406c4cc17f42b6c7943b24e91459e889ac2279a2100553e4543e0530cd) (l 0xa08b608865088dba0543af053a3615800adc4f2bd0cc140510144b0d0c6ddf7834da6b1a91526685619b06c9a261d7898080283a0520918c06d9abae11844035a557491948e805b9421cc4d1dc3be003f64894e3061617c49325083020c1a30ef4071a2028140593d5306c9895a66343875ca092b0336890532b9c9a2619e074 0x4499811d8601f781efef1852ec7bda5637c84538451ba38f104633cc9255106016ec15b62aec76402bd8c1b20a0289de0d2999b060d9354aeea820080283a1635cc520918b6600a6407b2b1177060126a97a0f770f735d4841c7b782178d5daf8bc228400bcc605040f300822f9814f306f48e38ea9695e0044fa5626eb4a5a4 0x1c31a288f846b518180522571a401368dc9479e0621c08f4ea4626918840302041d7680c160802dc60110665009e359dc802b12a30b0119ceca012e75125ea8c272a6401808d03bb04b1f1e1f1607521c1407c01408c6abd4ea46c604083bab260c1868b153a882c0f873984c1328608f21380f834ac0176d610ea93b5591481 0x304dcab525ae6b0fb74634410717fe8c18071a0044c0815686004010b329ac29588f0457943c482a6c72c7a411bc6d0201cc84252a3605f2b0015928291305d86c1b26898148bded358d215a34c4c0409ef41fa6347fe6a9866033846018a434278a60245cf451121a00bb4a0a2706484a2c6521a0e006314494b5008ab298a0 0x2fcb425bd3a6b42c19458a6b8b56c1066db985381160b2501927d0f9f56c2a947c82c29c08d21c0b0a7001d8a275d55465711225ea2e429a23e07014068b62cf05320234210c3028c925cbfe0c3e3e6d59a7a0f10631c08912f517214de225c8239ac551924ac340f9725c9e23a8b594fe78f933044e0ca1e4128445f03e0c4 0x9884a1117227655a2910c010be0cca45fe21866c1808321020023020756a7538c8ae49a9e451822bc69df35a47aa20d8391532625699809b26001868c921c93105890a9c1b915c4485120b03723b97ecde851a0c8716336d68402fce9a5bd032b42c260b8608e614e0cfe22cc376ec74657219064fa445c0e02860b291405f06 0x52668d21b06ce90ac00564a10c148ac3948560961e0804f820b90a006f25874504681db8a2f24ca74bd362e644100d76c82c65c20063896258aed298c59a834b563200e6a8cac6a494838013147c384c58fa30c649a8fe5a068364530d15fa08ee2b0094b9a222d19c13c55fa0d19c023ba602883ffe7a1d800fdda49c192328 0x364221bc23dabe0f4823782346809bda6383134cd082a4e453a2c95640f900cf786852ec21498bd4d07c98e14e8da7116eae815006590350cc808fb34954a258102c592ed095a35878051f01bc6dd94db60b0336c5657043b0b48bb0d3370b262bef92c04014bcc4f735b629a2741aa7a18c63100fc34289d35341f263853a10))
(n (l 0xf1e247c8aa41614e1e659a398070142ea813f1811924006db8dc868f1f5604bad87bafb8066d39477a961a1f0470d12388e97a2b8383f3c0d344958a688fd06ca1531c8061981020c703c4c0ea64346c60421ae08b25f194690070c3bd00b70a64e559148574998872474100a20281f4e115e959ac2478034cee072c51d8c0ad 0xc647baa7566c82c3868912840706873dd53a87d987d786e5ae2a8ea2421843e091037f1f35f06ee28c194f4c211806b82c042300d71548225aa2551843e22ec8002258aa41622c46df9ce845deb698243c226b05007096499c7c8aa41614e0e28e601c050baad2125ab840e2823fbfe3c404de3255903069092d5c20b3411fdf 0xec1f380258429b435bc12000fbac11da8664e72a853204d0ee17646dbfdc1992c34370d1a0243300dc471186109590806f806d932422fc7ba5e828ef0255ad75083b70d1a024031803966d3924a1430163468101130d162a751058a911f0ac04226d3d40705013e813f1915d184009c1e40c689a861a2439b1611a991a201d59 0xc423f0d64a2b9038088ee87940478433306c9827bc08c76bc9ce55e190268bb0ee0ca784278100500280cf0414f65f053109c836dd1a0140cc523478466900f5f43b2308e28b45fc07c706102bc010509af21f7e014e00541000961f761f6e15f6eda29f631906217e999401c601b6d152648f74bd051dd42ab04296e220c006 0xe56fd63b22bd1b7e7b20056bcabc268990268a956b689ad54f1f8ee08650531980202001414f841136c18a00507c1a21d5a6600a3d926a812d90268e21afa72b015e0089c64c05784e39583808cee2132012c77421a0055786409a0e61ec9c37009c844b8ab199fc20f82bd0a02881001406542060fb8332587a75938217c14 0xec1d58468184c017fe09d23e02802001402012fe87518f826b050e303c69ca0d530cc0308a66123c5aa5cf6047ca09167550d408ae75d15c80a115b60e4ac07582438d7d844241845d87940e134409118e3e5091b739578641fc1dc5d800526a9907f0d7d043b26c821981c00e700293749a26409a07c0f08fae4f425b90dbe2 0x911100ef0381e508db00f74a0b88049751588d778839100f30dfb1fae1fa61f9e1f96d5508d308ab883ac824ba8afc404834107713b68079a50560a11a6119ed89594b614124c8562c6c6618588666b93ffb1a009b3b1b11b1b739582b624120c03cc3623e5410b8bd8504933b8858d88cb00ef038077c44409af161203b6652 0xd2219827e300e3c0d00506418062104803b084a0c45c824d9de4eea0b007ed31423cc128d28a11de3b908eb058c093e86e44a22e4127dc510e5968830336a701df01c61fb611c6d912eab4aed34e508e700b72e0824686300e33e00a0a3fce83400a98075120b0e7a01f6830126d28211c611be39d38ebe34e545c9122000380) (l 0x19880c935a1d3ad0c128a0d230cc43711c47d852ede01bb01a6478199b7efd6333040844681181000d322900d4c8f75060cc4a48a8df15ca2a8e04a37fc4b91e087f1a5143f7c21211ee33be0c049b550872d3958d6b479de824f8638b91449e20e04484a10c086772279635ba8804b939406012f44695984ca2e0803f181cfc 0x2001c808c0806601509b6e310c8240301f655ad106932914a102e1ff606b005e9e46d047f87a40200818a270cc10bb093a1cb4cb11fe0f500ff7463fdc3fcc3fbc3fac3f9c129db023e526bf5ea3994069f2b4d0ac686275990de6d6ca9def0138150069bf863588c308bf00df5908f7428ee0c083b180296ee047d97a7f0a85 0xdd09c11462006d81008091e77d4558fff4a6b882e7456eb222f7330083a13071c56d88882438794c0210ee081e0c76a1d78fe06524241809aeec0141407c1a2028080719c80200111ae01ee120e0956092e01e64e9b1a1206e207caa2b39116a8044ccef0272080ee9dc529633ba1c24c0759687fe0652ec0540517181414010 0x8d8801381ac3050750848464405c404c242d8e0f947222d50082d0513a7e870d8bebc3b3125825821a1490904032090a401760f0100f6ca9df529a119010b06db4e80222ac805846529a229d7866aa2c5643288f09e06017d286dbaf0ecc49609621410c33aca00bb078183320b19c70212a0040380c803b884a68215a080381 0xe0a8034c21033657122ff8635a18d0c01da5454d68f2d18110c3360e838101181468810097c024a0c80a40324c63329b321c37662e8c48f8089b60566a203e12162036013e0082463094e00764a10c254abd7f0088667d6643bae0308f4ae8ad82019680298f00318087952c08466246c245c12bc244d662428243d2a21155c5 0x534b421e478b34745617af22299ac948123866a5d00204e358b1c4cd6500e1989a1c022e01d67704b0d6500fe0102c53a117c42499023214f0d3a010b25812468316621c37b32c8f1e02448b8424104c9622e08c8424091677317e1a14135c47bac2c259862d52dacf1056258782948560ce7013e01087022506ca7439619116 0xbf0d2c13c17d3a490a484a68514641761c94ee059d88c8424249c048de16852ce4bc0754e920d76047cf16c81341da8b35162bb5041d241aed90708339c01da54023604363a202f6a1a58258ca03ac0a004601b4e0eecdbda8ee5a38201058f32298263370c63089b6e19e862199060c2354e04388e41a0dd20196683f401cd4 0x70240a3e01cc38ad2d07eb1668e812cac1ac8b92938400fb1c5166aead4325815f80e3576849584640f6c091a082da99801270e8807da5840fc2d0a48482a0f8c8dd241aee68514640b3f96802067f802b004aa1030050b47152c13593826645318dc3089c640ac0e1ca8baf0023e19906ea24ac00ed2a04b706fb02361d1017) (l 0x6408beb2ab58d22c68010d88a671804da732011bc6b00539a145167f65011f212aa0786426a2872aa259e401ac602e442fe3098ef4cdcd948882cca1902076005012300fb08c809581ad9a2f00986990047c12fc12ec592206e20664292120d76249c049de16e9264040bdb3a91d2cefe100bd8e89434b04b2d30096804b0211 0x5808c8a74c36849027d80c0cd5e062e317d308244c0f8a8354012f0d48062bc2285b2b3d4acaea07c08d6b19018d412525e8a6027d8f68e8408ecac0462939680cd3c386e8a09067b870d498a01e6472901304d8c80c6a092916694c1d081273587c2b1a91d15290132581c1605265a033125e0ab08d4a446f19ecece04360c6 0x1a10bc4a807861c88dbba580413148982086378530385b5b842f19f0024133c26010440b6946d236b026e4a8132c04ccdb204c33da12c8af05a284398d8370ce350211358cac4a4fa52545915a0b28411955b207e578a933e07e94c086466d83b69150c2f62093dbdc8025961e0477c3300cac8b6567a0e37cd6a601207e8bc1 0x8d784fc749011f1bbbdb03984bf1e2ea02988066e0e15586810c0c051b08c09d8202458e89c31880651020090a8000648c613c530338004b39e8d21440002a09c2bf411dc91a2cf9ac125d42f12b20e0332860004e0dba5e8c224a811e67a904998da529b7c04c080644239fa10242b0c1a8912982b149691a2988dada91bc8c 0xc10342d1f45253181da4563ca005b09157e9383240d0498a7919eae59848bb206804855791d463e2a299d6298b81918884564a6b3b99fe5a0b74e181fe11ea40cc72099900c7c51f2ab621b06ca2040102c904823a7e64e8001872184b0073026b9900e400063080c2c00b4027e130048cf02027e131d2092195908fb5a09a69 0x33201a1e309be0c5c232d07612c25c259e407d41a2903c6390475b62095388615318fa169ab38051f21824bebbb93980893d408edc40c5814095063b09b6f2be6b57fc181cca282b0439182434018b492fc9e8d21443840c8701494c551d90034096c36150577dda5294e0c900016695ef2b01108362b0a0af2829d7e812dca7 0x2880486609382601b84ecd6316799c7298e3b78c084667ff96423816610c9e55e093710420ae4e0f507e195924e986d12000c5092bc0cc82984c748bb97d6340a80004e0413c412c92a0d0138d69a09be00d833cb50e041d84b84b3c8726419a0aa34453100015050128287c4541404340b34aa38401859dcc21660102760cfb 0xfd088e9824dda92369616146f8c245806e0303347039049f81ed924611001444913cc023bf0c0a382779ec2b8b555a8b200270574826a58404bc4c16c060050c134de5623a2e1023b3f104eb6d5a88a861f4ac41f687e3d850d4ae87e5081e15902904d4b087d209ce2af62000a1a6027064820049dbb639c208b539f580c381) (l 0x33b09900222707b0b57819b0a369164158d4f480001f894309dbf394ca7cdec067ad649d2014c7d4e1f040d0d9ad1e0110cf31eb2cd7ae5334c08048578111ec5a48930d0399e8890d01226a802a648f23ce09dba65066a57481ec09430fa8930d0d984f728a84004f34c04e0f6192004e04a21382f809e60301a14542d6f121 0x18b02543f1780749e447ea7a9b90c32984679818e597081c2861a73ac564a7010725acb6c56001862c4790e5b7112ca16b6f1a961070db9051b6a91985ee566f6d4499866404c45c70bf52278bce6804414286041321948b00dc0ff04c62794099fe3910d838101f0326563f01674c128e0cca80fa91c5209a8097ea60002798 0x5620224681bd965c2070a180002209099186019a0314cb84e812cc27d97c09864930047412a0301a3a6655a78a927e6af0a31c8c636c42b1c40305f9218b45f013ec260e14254cbf2437118b0255630474a0fb249800900c06861527884a78adda787383998699691a91430c7e7a2880cf7255420b60c96cbb97d6252db7a71 0x6a417009993c4d45792901e460a345d40a12b212aeb5d2f4ed0a622e0f68e85a195867008ec660d000b10da2c8a010b290532cc26419826619900c7eea2f495926a8ac04ca0218609708110e091aa181b0660158864980084b5eb18cb309088ba540436ca00a28408006dae92c9a4a600541fa2a101024429780008824023113 0xa50c3696460560809334c4ad8fe52b2569da0661d0be94091d2db745e0ac0ac08c8a74c2484123604fb0181703357818bc5c671a1803bbeb0476916950382789a834012052db4c512901e0a688fb467a0638cc225ba090098a3e21b070216213fd7918656313c080a4fb6104319b9b48801133d3e984115002584cb01580c0cc 0x6a90eee024b61670fa15c5b0a973367c6ace63881cb6140d8b18556318c5b084a78adddc58ac0207b79e42312a61117162f03853c8b722fc7a8297b481296e91772fadc46de872da459e78b2aa2f00e960c7916e400f4b58b0fe5752564bd04998660246dd1783c846293b8403fd3c3c598619d143eb32018f9c69104cc61c12 0x19840d859965404000682c03cbecd430cc233b09612e12c32031987770b67a769a09c69a17d61572d21a168a000057d99e5caa84af8ec2c892e12cf21c98c818e5300d2302018b844269ba45dcbeb5111708ded957b09d63e94ae87e5082904d420a4580482fb1658c208d23f334b0cc0f73cd7e3d478f73578396f1658c711a 0xd10102449a24acb35e533321a769414015270648f20002a87abec8f2a12c604b61b0a8004123d669906af39e6e1846293a22e3924a8086ebe4ae1bac131cfd032868b03fc264618878986659b2422641236929e9d91ea4706492da6a0f2a04b7180361502c17a0b650d6b86520530219063090aa41f5b86141c04083d4c069) (l 0x331099020e647d49cdb10e41ad0ac060bf05a2f809f653149626083788358833b1658c690a0fb249801a00c278adc0967245cf4881288039433000c90a84c06301a2d249173d1a42880356345ae828066ba800a5813632d7507cd40d1d9eb432d92729c2f54c0c1783592527ab0e0562802986718a1d1529386114000c91aa15 0xe1180bc0243f9090a802980a26367ce30a0e1c9254369106a0f8ac08c4b5b8e30ca365b8220ee86b79964c8925dc479110dbd5b4b165000a1e7913d4db1380898053c39026da02037b72b0616011e52ca9912c278d6dc8285a33131b6a70bdc260c4f01c1923c5d546a9918748730d061e7c0916e400c52f0082511704c43c4c 0xa0700307ba74db4c51252359da068da989a1c31e3670e1be413514d11fc4c3207f88752082918681f5640c4c73482c22f8a4ec24e8127e1c8530a801800b75234a46002091e2820f6899e57a80b64056192d92c767a3f90241c91784a81c3b429800db4c51c308a024267953026e2f039238d226111319d6ed24e16caa185820 0x25adc718651b2489435bccb265d336f4493165b4ad9425bc7ba1a36f3a2484023fd525f68530727850f58587057fc7249513c1b4a9320d5c02018dc4724bd4b65160a304b69da49c1922d5e033d004eb1f487e56ca95d5209a8097927199f5b84f6b297109733ce84b789205171feb50014b0e56308d8006039298fd000c0cd2 0x286ad54eab815e86a61c21069caa4b78d070437d2a06fb6cc1bdb8ae576f23af91c6dd6780935a9fc35701201370d02c92600684f1245ee2aaa1c0a7a28880001f804810067b4a36bda1013725498dc38a839238d2268eb898c99124b69298d4039202964a81c0da54325d4e736f4143c054d8b3264144d6ca5302420a0e898 0xec3245abc4360d9440870c423904bf85400481ed8187a5005b8c131b080609000606601dcb7b0c9072097b0d697841b1e8548226014f0e40e835a10b09b65b9308060030a378d7a00cc1275314961c0136576112200c2695b5b08979007b2496d2ecb02ae5b95806100c1ce00cf41482b34880301803c7795897730e8103d080 0x198841f3500640adc2f0312520b9e80330e0a613c4d4c51c304940f016350f41481e841b06b4a6292c22260820007acd324d1170005403427898c245cf4690a2014548c03f2bb6000a80684f131848b9e8d2144028a1981ee3924a8086ebe4ae1bac132cf13248840241fced203058200b71804c18160660904f1310924029c1 0x510faa905840180225f4146d22d9a27402560db6062d443ea3a14826a384c711828ade95b6a0db69d0223a6031ce0c7e80127eebf0e0356b02027fe35815af5ab800cfaf43090098262e31082803fb359403861087172a0c080b000750007f6a806a419c255e04be7196428101cd4026618c020f2524a880a5b5005062110484) (l 0x53318cd3c4062db47da0a00b32ac1d384c5a92108b1ba8814147c6fec0646625a46560b29403a70947019b97d6e8806098728886a5f5a8cb7352fa490cd02828680ada90008d29b9a2e15f5ed5a888731b0cf0fb4e27a38dc91748e83c290ac0a026146d352c2025e79851b04b94c0348b57811008276acb847da129012b018b 0xfd84a9c2605925870437ccc0449751049d373811028f80b580af84cd828109746cb5ae5f4350280993109301630167024165e8132e022602c602be132633040a341c6b47ff8523785e38a00e1092c38638625098f0503302182c089baa98e9326886b8f4b74419b88e423c033d00e7b08864127570dd6120037dcc43019e804c 0xe602c602bedc95516347da74c2804488bec1b9a134e981001f080d3567000d54381016f4f48006304c3b4a4b684d186a28ca5f413a14369219a5900a0cd00ada6044d25b423a42b24b98c12d5ac63d2804083848a1a3ed389e11b714b48ba48e0e83c2828da90667352c206484db1c1629894176f76531934133e02c67018e0a 0x207a024008067d475401c24a8a3324b0e086f8087a96e6a43beb5e0e232ac254496352614661eb59180a9ae2183f55b5eeaa303d49c004a9780083f54a7b909a3a65e263201ca621ae09626bc0200c2f00916e497d218c6b3eb8b8e17884739518e7a90c8389e146c202458250ad6af68b099406618274920844dd440a135602 0x8d6298a007422b008ec68114948ce05318cbc6ea874d906b430a0cd2614351eb59180a90c1fa828015e86d7074ddb5eeaa30031b98ca61343205bf88482801ef774e206a052705002ee521106a0200635028099f099b6e884d98031222b0269da621085e1eac52797d638b0b213e02be02e61085e0ac001f1068430a040a5eb3 0x8c0cd222c28106a7ae0a21826841cb6a63201ca6195b80b756ee80b386a1c5a9083e9b1c6f0ba3629050e0c8358304d9822210bc1062938d6bd028ea80226197086423324b0e086fca8ad751a1530a05e2d646b14c5000eb229c319c0705a9c264ad6070c30202104a46e23c0759288261efcde0851a364d5667234050b5d5ac 0x45e042067702906a082958254a1aa00e12a324b0e1a906309538002b67a9018668122c188609a4b6a6302566689d036dbd28fd4d506a198985017b646860054293f865300c3d89ae0c7816016c4b5182dac80f36139cf40ad709619038640084145702104a4686bcc286a017b64602a7b12188d07ea0a0057a18e9bdd535cb6b 0xe6213b302011a584b84b31330ed30cc223132018f81fe67bc066910da360e045c44dd83c1e5a5cf21900bb56112200c64c3c03bf007b5eb00b8c090098a3e146cf394c0348b0a36dc90784895980cc89e1740092c382908cc09b71049c0195e38a50014c53807a9110199dd3030132738022c12230c33e808310824b85833e6) (l 0xdb9c0990e66181861d5a482540b022655ef2a92107f35f8af031710951ea404dc4f84cec06627bea0a80016f4f4690a20225d599200c05009be12be010c5774020426ec050084aa8ec25cc4fc800611214e9f917a13861a87169fac70cd028015b2f00104d00c4c604ecb5a9f849614bc031ce2789bf5989404ae2a31a0b00c2 0x66029ba4e7e0b7743537a479a185f80b09a06739c45b58e21fc062d2491635ec299abac226f284b395ac6b404082af3f3de5186bf02204c823710149dbbad310d4630351235bba21f633ae70989051e42ad9c37a4b47a185f84d016027b88bde51a585004c2998d3aeb117d7e1c2a436f5388095125afc4306c298086be9a827 0xc6b8c9db583bf4b683c007b048278981000cb283c017723c803c881faf0ba001c14740fee931cf4e1872a204c963a6a18880a9199900c7c8205bc203b6104ded0883d1a72339e876062702aa900022548c03f718b579864602642e2d75ef2bb6104d382223302de3b01129a586607b90b310af49c09530e8162fc431bd20a0 0x187252484e5a915632de4271d4300056c70c62108941fd1d10b768409f66f0126f8a324c6b40606060d324c560768db51132f46a043128bd7790098612013a007f204c12242ad21fa2f0150230cc8a190b59017f4b8829d828b814d83fb531403c2ec0030c88030339a8ce01e5a57e14078cb2044a29862f31870c8165761122 0x2df4a981c050280463380ce22224447ed31310459e56721a6808e4acd451824c08107910c8c6651a21e8823cf81da0b042a4011e880e34416182072580698f10de054720080c383b5396d30de12e80c383b4250aa55b1d84150c16100414fc1420380a2a3119c4c3c6881f08c75de0413d990de6198810cec04821760616c00c 0x2e04a9bd078d0982100735622c130f1a128161e2435824841d5818f20091602412b1356980cdaaf5354cde125f7cc687aa19bc29fbb3245c0c7812706cc46ac0f8062cfd786034d9bc01b6ad92f04e78462a7572130f41e342dec91ffcca22b0334cd83065c101a76f2437c02e417c480072c3e6be9ed4e2bb16a4849ea0b0a5 0xbc13b61592f0462a6f42b61549d84150c1600e094698061cf101371c8151cd33043c40b093203825013f46fc0c7b9337876075d955a008841d5885f35a2c048256151c392540f80a967b506c13ae2cccd7d30d302c13484e984c1080387318c4798001e1067b199d4300f60804d4f2a0cd53ecc9174198d30c55c8de0ac97823 0x62a6f406359c8648f887f31350204d005631c958648324cd3445cf370dc6f02027f8466a033d88e4497aea2f413be08c0143da78c53d0b204d134045db1a81c26ca4f43e02949bad7900e71ec80155e012d90268e205a220b4dd2f89c8194713c2300c2afc2005b6fa872c0a6644257a44c0c5834d87c1304d20d93f5e18ab91) (l 0x88193294b7d215e0629a23e3d0685c633283080a9b441400a046027e237d282830eb2e2073a20b73d2940b0070140a067111223448800630ca942d10284d03da889a42ad8036c135cd32a61bc7883aed0040902a1ab6154885f80c79d841616f48023104207857181c05025013fecc130316f4c34db95bf5e18ab91bc1592f04 0xb021d00097a09c8b0d855301589824dc2f278063c209e8865ac002da7acd38fd2f42d12fc8129b2032ed7108fbbcfd278498b086e5e8edad7126c8014c817e43da5e91fa032e4c7c5876589cbd2054f26c8f6422ec014c6a4f95781ed025b204d1c40b4441769814f4c49db88fe11db5fc1330a8e33c464d779a1be0e09e32c0 0xdd390328e27de00abe0136011c2e687008504b99248638294bf21177622b4d6fe88847d27b91e601012c0a4c882e31cb1302041269754131a1a0d36010c430cfd6e575720ab61998611b46f141434312c3b5852220ac06021a3955784d0015ed0029274c813400481f16043a0050ee9900f084b701cedf92d29840e40aae1290 0x1b0a121f8067cb22f0055f05094947d2ba9bfa5e8277dbf2310332963a01b05e21f8b21ea2848bd43933ac4f182b5650c4053b1b043ad61218e49990a870bb28432dc12995039e5e2591c0a0a93c487e0d82691bcc4b5050d023ff8c09870be683c6499a6b1a3be01a22e51da64c0021e685619ca789944220438c6860103364 0xc52900df12448023a25d550007c4c4068d59dbc30d50a486d35c4bf2dfd1f4a6809eb7a499d3dc80cb845de48b29016018d282e2cae1f3e3b85385a92b7e5650c4007362984948e816a4ab26bf834621864740b505684f582c5ae213ce032e311cd7a1fc64d38065b2e30e17964008cc2f12c83d8f40683c6a90494298563098 0x11bb52909f7124480435d3b2a8003f6f012434c433cf981a770884f9a0c03fbb891101c00f101451826ef720b800289ef42404806120a29860ec04fc7003c00f6f406418804c9172210925d415a1f80679c3b1cf79204352505c0f962022c03f8c5371bc62ce3269c12c305709c020929004468ef940548b3222784d22908e4 0x4b88505b8540c02b3b262048a30ad686b2f917ea32c08f13f66119400744705038703dea123c2ac3403a590321494622d37a01202cfe1505671ee8be4280d718d2984017f4b884ff988414ec106c703d052d01ab05024d49427ec3b6c32c2e0103000b01b8ce2c318494a60c312ae3a05a8f60ec00c530cc13f1913420794c13 0xef3ac1bd87c1c028a7a06200c706a120589864740b50a63b09afaa0571201c5b21c672b06f61f2265bc04f08834d89ef6a840d3e7816286c47062c1e0e038d01418294609b81581af6865b2e3027cc27dd060f7528a2a36037c284c437c436c1f050ba262400346b784132811c1c051f0ab263e08509b8e15c141ef4b14061a5))
(n (l 0x74402a615bc10c86f04af802b040498c6e2394681208448e0c467841087785119c83ceac8593386440236ba61470b311b0820c4021da0cc8e345c549017c7e938a2625cd642c99c322091b1c810eb1b59ec21ce720de0ae5e0191c98048a859b9100b8b22c45c684f3850f850d82c415a6f8322ca42414530c1d80f0700a3e03 0xa47024d681b81d8437a465148826047912832c4200a82424020145720678060db4be2385308022603243ec47084491211d030139e144e381292c995b162f0f9e57132de0244c4402ace98401a18096f538c086a0f90f75c8a3d46f2c456c0ab76564221887008e104138eb18912248a52005f474702524289d932b659088799e 0x919e3c2a86025e8010b1c9d9628bc49000b887f8277af613480a399e4641885ea0e828ac06dc7e2061c3a40943581b3030e1d5906196aa3f101b762628a06f60601eda958faad44a1a755c2b56aa036686b02a6799018ec20b63a000853b0ade9a53864700d7a2e056e256c4c12651ac6e17841b8c8be09a42600c5c62505ade 0xa85039051780a3858594e4c02261c2f0af6060c15dc39054594be05217c055bd41d843781864133c0ae61736e800320c9809a8005a6198c4c24918c1228dc5200201816b5f06e07671c146650d3e08fc56218f4c32120a2b1107110304e9d0005c3219c20dfa5a8680d9bcae1ac0d59025c3a0607e22d96221031e88e30c1890 0x16698e211107c50fc6794b19319de8c002ee13907522d3108c4867477c03225065b8641713d1325600093389643364858756c221e61970e8181f88c44bcd686f064055b1f80105057821406a82c182bf94a5d979335a5ca80252002110b64aaf8057b0a48b15c42210010585228b15ad3884de049dbb2c85535235fc01f6f06b 0xb2f0004141050850fb82532a1c9332150e1765067f2f12c86f8321ee05489a46f168084a428a84c70282adea1b81d831e290568c40c81b14b243146e9783209a43f2cac84f0a762625d43f0fb43238b5c91e25ec3112f35a1bc190156c7e056b8a5090c43cca5d436084786be2516c1b1a60de3e282adb3c213ec2cec031e2c2 0x61770b61f4852189753528403f2bd85fa007e694472caec40fc8be593232108862057e281d4318d5a6067d8a3f64cad97b2e55c90645881f96574b19301d29282b5622c35c52590620640d890dd00445800641da612067f34ea4059e191d87b1ea28480ac100c7000820478d89010fc3cb08360120ac613008051d9424067c7 0xc240a3f0a4b0a47058756c223e01d30c6190fcac4595f0aab6058730c9f04812008cd7f9a46283cf32e38f7a1f9588223695d0a331f498f4f7ae38f82e4cfc474384e9d0108e42ae314d2a867a5858e193d83b1424f5010006056318a0b70a8180567100b2600e829d97c98631eac40250250d763088b8889a57406cc06adc3a) (l 0xa8742983a631b88e43389a941fa0c9af1288986606286523b28010543dca4c442d44cca407822b7907c20f151d1820ca401444e1406a8b3cd953a853c6ac99ad2e54420a40040b162791548a7dd6c008a4ae54420020a47006e64de35a1881396ad972aa45378009123055b7a048fcd488542c067fe4d34130007ec4595ba0b4 0x288381c34e58b59058f43703b054549ad40386037e2901e2a3c900181420e8c248a8dd30f027254c5008c0c7c3410c8534280463dc3eb0f05200233ca31c6052f2266225e38f76022256224e2102c02a4a56456117b1311e438de2221a8293da61cf4161ae01bb067bad56b00a0f920a83e0f802800f8e5df03c306420a40045 0x80d06203c10c8535d9aa7cd6280460a4e4213314d024038e008577159bb4e320da98f57d08ac0841a1e402492c4c40614542d7599b81d82a22ab21bc2281815d4606bda18a4f08886a69873d1080b07c04ad33ab014044006d728c01bb055867bad5547310846309ad0a680e38230085775a636a1f9046fa1158108340c6f201 0x4651868d65464c600e26b562a11816023008daa3231eafa06802127079151fc611a3006163d382d7119058f43703b05441a2c54ea20b152207062012155846c049c2623c818f4e01cb32c1137d99f00502804606841100402048160c8a52b7b0f23e340d63d3845214bc8670386037e048780d0f7104401058295bd8790e3790 0xe09004e053dc63d06803004216b3717d0024c0331506a3435d512000473088664156c3e20d0063b206cb7c1b68120ac5f930893303a61f1038048a0a02007082c2843d054423013f2ab98819846293bc84e1f1881b58f4e645887b88c00df1ea8344c08dc042207a8c408444ec44dd54004b83401cf0a1ed569008e75400e65a 0x76075c032110e30c011690e704827e0135001878e492a60707a08c111c7ae453c084e414bc14089f800443a13d0d0a8c0a2660603c010e413e482a10c9530387c0140a0119418e6433846293e9c08966520a28e43c71c8a400499535c0191485a02a20f099855888719c7a00cf8046163c072c4520d08227b89b2b9d0c8b2809 0x1308808089b038283825c0a4d9010bce3c480ed852d82c9ae74df20ae2d591632002012852018a5ef9ac631d7a9c302364d39059142c14ad943d8988f213822739049a493c12e0526c83401085ade254b052bae7432002084035583108811ce39078209e60a304878e390017110bd8d70529a5a56574b1935a94c1d396952c0e 0x9808601062456f635c3c84e0899a848c220138e86802382adbaa30892006c87c43320301a3b26f8c306da0482b0435f901d31084cc7c4090534c225050681e8070864a98e4022804606609f955915cc47909c11348c227108c52728d041755f901d30f8941443a2101a184443214d2a60705008c00afc80e987c4a0ae4d038b0) (l 0x34d11735de984172c459580412519ec82e573a6f83223231e82a78937d1e4270000540540180d01100842d7119b81d809fd666a1a2c235900c0002c88de30d14badf06da650111ec3c8228e1c933270b15165012039c450c392f15ce9f35056322d38c8c7a0301a00842d6152be86e2cc618ea8a62ab01164123849acca304dc 0xae105412e411cc1b292b2a0e57fe0075d50ed412ec665456f18efb4680504f79b16f83b10f8bb2566ca12370fb324bee84c10e3311e427009768d3aa06c89a4062c1a6c3e09884ddcacde00740150000396b538180d1820db585222606598460910c1370cb10838b697093c4c4b698252fc6b9dbc0f9ca25411103e44c00011a 0x428a0836171865c487047400003ae3130c471a00a838be3b6c0c065966018ecb9d1ec80c01085ade24077c1726f8320c2072c440607c4096d414453cc2202804025f3c814994425a480897100bd81483ab311e4270b11308821da701f12a8028a0a1a004153038230120605ac7a11288a5823992e4f12c55c2134495a3455076 0x3a02f54747890569860c800816216b4113f9ff1da6d16399e5bc6dd6120337a029a55897e887966167935e7b268665855c25b879124864420187cd9d164b114e77f43300a2cc2215883e9056a121ecb914165c1725401f0b2390c9035601840a17165704c8a980c425892a686248228a8480602c4171865c481e0e00a109188 0xf186058b594115eb8501b0647201f8360f2c000a604253a90010b65c1adf95d40f8165c297d922c3403a1a54680a0fa202b711c680cc1a500ea345869f441400ac3e70682cb8b65c8a975424c90e2789ff6e20d105c5903f14361971219133a9291d0494502c3426007414ec2b45ea740b207e0c885054000222e060c041b00 0x18462904c25827e398c4b348f425908d5c314be8fd4c80877b165a22cd2f4fe1693d916884e5c8a08d006ea4153c726c7e27c9942a01ed1d088ebc1e6e1f11e32cb8865a340296fa14c667840cf3251089483dfd1f4ac447b208d0a6372aae941f0e32c941198051664ce82b4162008fc7a0323825a624a2802982408d800b20 0x103fb5404701e4441c0b539466a0b2407b1348240314d614ce5ed2742684975404c536a9eb22b622ae239e96311d070882402649b3c3ed0a9b32829a8aa83e2a00b881ab8903c7450c455844253f8d924471a2c82135e60228c0326011bd8f3021efc84c161bba8bd16941b358000528011a0331537d50193028038230501477 0xb0a2cab2f581934f8222221808c02760a30b3e03dc9c42213288681ab21d1972b8445d203ce00a65e45850678079c3108e1b42088964d7d241cc537aa83558f480f1aeb4c3a4895b0c70d30017fbd162a1629be382893beeb01931284c4cf00c37c330140db54a24ebcbd02c089c7aacc4348c86f4c8a175bc209062e245cae1) (l 0x97f4afaa6f86b92f3b25d010872ef9649fa1a91a31c34cd31531ae3c4ad5067b0376091852a3443f53e8e22c2865e877d81e31d8807fba3109059f6ba91a0a73017b059b695f54df11ba6b92f3b2766212a3a3185063713c77d81e31d8807fba3109059f6ba91a0a73017b7548dd35c0b36979d93b3108c4a03d6a8e8c645898 0xe8c287229e0414bc8b0774270e4248300e989c9c4fecd1629a82809c94b60b10829c1c4a50d044c7a0a8886f5a57f00305a00a09aae32193e489ac0808c0ce03128280f802803891f04f2010c84ea11915f182ad868410829dd5aa1a8d70cc6808c9852222ca80f5b034301180407f82cd80f19ec51a0a9d8efb3b11bc44fb35 0x2cf4ab0888512f02dc4f80da2e12da225082a1f4858a29b98fb2bad185b15ccce5d515a8a88b588e27414fe2c76a0f91672d5af592641601bee80b458a6b8b57731f65762bd9c92ce02c14509480c33c021aca14f6138616c1b1584430001488c7b215281094ea4004ba14b06c6c0848188b186a468d603400f79e6040924788 0xd64625a06e0545718242278c5ed73289a2747ad19824b2d8262b213d64705ddba018874132d9e53018e003a6877e82ae646e9ae698d4df64062f6208b920c86f80414e42718ac4a4602e66829f64441be0100b4e53909c62b77500c86a05a319878d687ba1018e6146e9ae0b59189681b809043784474d9e066a32619203300c 0x6be611058442312d03406e05443b086f1a8168c03278ddd57426b9116b40dc050e611058a670a6b01f701886a1baba30a045bc6ea20501f7736b9a407cc967ba02f53dca5a43238e4298a8305ab055cbcba0f628d11161421431c8644b488ed865107b4c0348dd3543c24059e9561110d908c866002042fa01842be511ba6b82 0xcd203e6a61b222e910585c04dc4738e12c0d48990cf01e4589418858e046c92a9f88048a41900fc60a93732af40bbb0712740b5e4cb9985ca034e945014ac873480f98547854588e185ec88ba4079c40a0a007adad6353900a870c4471640c0747116d639d0a60e9be7ca35ac03191ec4042c8468e8d0ac0c5f40a171b5c14b1 0x5f287b1018b8c52c5ac82c221189681a03702a21d8fba02d1629ae2d5dcc7d95d8af6724b38412145018d650459e01060c62215b15980029044f19cca5ed274268d5613a20925898a7ad4642eee6e4e80e8265a462a6d9e530c0b8cb04dd343bc549bc673293a4a28547854585dd97282d7932e66014ac811c30b03ce034e3a1 0x4814f64c505b710607ec271ee4c5616cc322e86d5c86360fb4cf1d35ab2c53047dd262856559605ad055cc7b135c1ebdf657620317b1045c904a43219e37c1ab02041a9c84e315980b99a0a7d91106f80402d394e42718addd4032030f626b82d612322c8c4b40dc39c21bc980440cf02c62873863ba8f9ad13c90e278240821) (l 0x9904ab4187595d29ee410ec7b49f2af1752fe1c4082e2344b02971a1c478cb09ad52c0809418c501f005007002118a4e002912a030cb2c9057217a88cf1f284e42a5ce99801e8340423bc982c4e03804810b8d63118280f801c128e108c725158fe42e500a265ca88b5395d022f6e6d5da9de42708bb88b992a76f83218e5698 0xc1c0006c8c381380dc671d8156c1083675709644a08b6196163a461168806e400cd8b22e61f0b36212558049285002831082e041ba600f0700c6018d0141f4434a0b8c3298474120ebb505bf04ab11830a634180b7623f774a02933a598f72e307185cd0cb25a61209a71f8796321e814014c4fd8c62900da2c02167917f63cd 0xf9324c095698c665302c54d8244d49bc0ec35d4287a8420367a6056e800012609f8cb95061ee4290c03dc3c6cfc40e6cb27440cd8b22e61f395457a1250cc02909774a5987d76226838df7726f0c5a2b94c00c9b8c00478c2e4b0d0ca00a64d3f276984868b18dc47489d06181620ae64ca55935e7b332dc354171d301ce4a03 0x12fdbe8500a6e3795c62d7e6ce09acf8028b8c89411865c4601269c4a06659865b219a87c2c9b3a03fe0284420576b32c41cdb0b92a04485882b4442d9d05c95007c2c807fcb207e1ec009a1eb2b918b5dc9bc0047a05724a2a412514088c08d814707c8993526f03f0d742a2141082a0060eac2b99d000004fc6d164d7cd078 0x83abd6014063a3041a2c028757296421c754635854695621182c1d7713c0c10c9f2401b8d12c0a0a0a10ed54013b988274c1f1004161264420eaca86b01eb000432438a50460a0051718460144bd99043b8318f1f84080c05112097b0b1ce2235039b4388f19604690e29c1c51cc0b09a112495a040c98760d028e12d230236 0x5b22008c6464c4f212c67510a2b457c400c02580bf2d09d34b7a065685c2c2c52d5b04aeb53939823529c60c67f10951a2ca3041838a3151eb0108ef260b2e3e03028292843b588aa26238de09c8b00b89e8f0894cb04a065c8436592d78769848fcc501467c01408c0cd1348c223178846463c3512641600ddab54212663059 0x4661687371396600223a6cf0980c701ba014eee750d40195f01515283000b0540d403ae850de08d586a1ae850f150e14a643bddd5c9848740d620a01c311a7121b21075711614383d913bc8e85300081718e4a9f9300cc6303f6b1047988d1825188cfa51423bc23ac466c7720b0127c263c02dc0ea538239c465c41b060e1de 0xb8e81c3060eff1a819446a3b93249a601d74a7140023268017c8b0654503b9326b8d40101919818d9e018149486822e4875601084306a82985c674023332034ab075c9af12b64c032199149c6712859c25806918854f44f2be1a1658a235eb2505c329ae1a1ee2089e40a7f163b2c55f000c65153baa8ac0654b2e755f0e8c82) (l 0xd4081cd300b50b16ad934216494158444800426045200c52f20c0a14884cb30099ee9191b7378058df02e582e5c9a480291b816b23666f0172dc9e460b1be05cb954540343f8fcea0082a02241404b287b0c91e4270089d0a61457331de458acf905c70a496ac9c4c108d4e600229219dc0c32499e208b924a612243008bd641 0x49cdeb585a0bc12a097f43500f78444920077992c4f43d003a489aa131e7675705047df2082638283e4a8326bc1c014001107c9204161f01e00ed854290070f80a00504006300a272910f4e1089bd71454be4907818f224181429109c8634050bbd59688e47921282428c6c9a5ab858e50f24210585588aa2a3a30231c4f08c8 0x645f7585a32455ac53d02af56a585e83c02176e4b200264e37adf02d4e7d021317e88c4ca24ab71801d38da12318c8a50987802ee4191189cf2243051d125d27cf2209bda3d0518074e0886cb84c8a401b8c25d35410d235f939228c8e1b884a082e7b1e6c288df88dda715c82041e0ba60b9ec7882ad8511e8aa00ef4e08444 0x387c05002811840013fd387221bf622ae857881091d711d311cf720810782e98249b1e6c29535e23a14ee2019d92e70482a178222039603b6550f80a02001000a2749331484d615152c08baa324ebd537a14d11f1481de293b8cac8c63144daa2a492634732a309021b5e29064521514920160f3b2396238e33005283c6b039 0xe16c0d4e7d6e491c02628feb04ab3a0662535a1c83e490a8305ab078d78085c9102f449fab5827bdeba585da65515464d6a5308cb74d0efbcbc6256c980243304ff4e114803a8e43bcd176aeaef24150440862990cbb55181175e482a0881a82229c12fe9505782b4007bdbd6923a410e87a267c9264c7c0540a01e3be3e4953 0x9e549f9824fc8f386264609d2c2ed146e9a55ce4af24220430491e36c01a80101920e8dc0a89262480a1a191df325890e8915464c22c3c095a662a2ac055888154e6590aa30ac89c28ca6e5cda0a040a03ee3752d8e6973e94648e08ed854f80fb8dd53825fd5e8810b8565d21d01384abb4c5176b1c6a2feaf45d2010b85644 0x3822d1e04223ee23e604bf6251ce4852f10c017ecc7339f6fd2048300b3d915ee5955ac7ae1ec3c84e0c926217cc9001d4611878f3039905b9c74c4419400a39e89d848f7854f810f9f9448ecb95cda30d05d74209b9746b335955665b00618c381cf220991218032e47ac16ac05ddb922cb601eea30f1912184b2947491092f 0x8274808bc1ca74b298071ccc2158118a4e2aad99810827b8273811fded1e8044e3114d89b2e131556045edcc1159974533962e0044ec681a00c1cc1f1025b5494e685604604209ee09ce5b8177c703aac8ff84005df11fb00480c160802dba431103048033780c65d354f38176c088c700fc030748033dadf3d6b16b0913861a) (l 0x6640607e5a8ad81b105ac0846e126640d880520466371ea05ac7d429868e08b47985ee44a00628f804be86679158681f5640270f83d402130f288c509803e480cf214ac0d5310820144ed3ae1ec16673060e908c005b09106812fe1c86fa51558c10031a0090aaf018f6b2c1005b7480c1204e6461544d51e33ffc723f6b6a45 0x242ab0f1d9629a54c4e423050100038652e24904a2601d71310632a0c1204b6482c481d340543c62adc598787181823a8b62ca138ceb046ee301a0fadb35b007215075274534370aaa1c82a16c01c9f347504340605af32c039990109f97b4d6c0c69b100fd81889c4d070c5599e33ffee84ad60725b1bd62a39743914558d2 0x2ce2ccc645926b438a8609a65900c07c004235351483a3709308b466398403274fd605e89079954b52fa2d5c2c290a8a0f151e4878c039c1088950466192d2401413d0f420d9951e2a30f0e9aa62720a9a70f808c1400a08001c18c4b528863e110cb8c80c03792a88420701008641820d0aa22a81001c01c968766135a4ce54 0xf8eacce7471161402e1848398008a2a0bce24120eb9758563703adab598585e35d682f582f781659c24109041d154999e20909822467066f14361202f7ace3f8a8af974a2a0bd60bce0bc62410903a883a2a8eea30c51715d03ae29bcc116ae160185a02d66e1c4f0882500644162a221be74401806e11249978aa682aec3511 0xe46b31833389050d04466bf5001866e27c45b159806d09339f41820303702f582f182f7890484a3a8cd214501842119c0880b2ce0cde240aa094a9a05c3398608b570b00c625a088485480084183be2ba01933c8d177a0a0c72a90520020ae82dfacb407ec6e19cbb574882804423b71165529a03ae08ec156e2398099842055 0x6334cd3018448a401934bf0f424293faba388bd6b0a1c19749465d2a3755d0671445850047e00c9c2e00b3f9f4da00245218fd4138047e2e9050bd95eaafc2c5fac14518a84a4a839e86cb66d02c145094bd62c5dd8818f0303ea270f835e16592171209094cd2145018f58670305370c66e281659c0100cf894bd601858b046 0x8e4012a4148e6905af28c86c4ecaf401fb0b7ee6d0aa37b0047e154e15d32c80379976acb45508141430ac6e01d71769d01d49d53ba9de5116142cb4750b87b201418e4550bb45ca339d1fb042905f34dc86acc6408fc618e759a168ba5322d0e7ac131885b084709028f80866874353008cdf1183aeb47d3074c12e23c65b45 0xfd358e9918a8b2c9a30eaf64496a1a03018a1f55f8158ef504e01977f93d0afc7a8e8f982259c5998c8b24d68703f61e37372bb50a9b46b008b17219d03ed7ac6794c1d304d47920637f95f8134615861a88e06a3388561962d1ad9d5d9ae0270167fa81a90a2f156565dae600cf8abb1d5a25e459c59988d177a20c2842894d) (l 0xa5e627bca5b8e85e2188123856780c2c445978266540083adc34138091c1820306019e54d04a4433ba7680aa09cb0ac5003aeb189ea3338888f83e7816b4788c200070e2a100864631596679075b9d95ee86c28c85742726e0dcbdd1d41b03110b412013147c2746706ae6e1064166519a00819bc12196ae16565b2c8c62dc7 0x2d0e487d54228c9ac0e1f01400a0461000cc228118c2e9b1e25596a85f4456ea8400ccee0b4dc3415a67c911ead00502b52f5ca589c0287c0a203871d306418088f029a330486c862159e2410b08964551cc2609822d5b05ac44590b00c2185595de9ca060a75441808458062ef418220d1601866510c95042808f53827300e0 0x77d024f33c8125a1a08db27929a8abef0072dc439742a5d8f0913996488b811b1d1b4310bc7cbbc10400476b4121e159769d3075c0f79f250d19e41d6e9a180151105f784783d6c5e0ad35a01398560110f6083c006e7442b5c1010e724460a0020b41c802979ddea34050b2d11c90c4ea88313fc6a5e288e4e50224020e2ccc 0xadb3caf842b7dc40129a534efa049e049667943411b6eb292513c68dad7245629b75424d871c5583589c0101005201c7593bea494094c093c2b6ccf2049686847a080051362708e3e29296a701dfc6b11121c84c7015c3e028014100c0ff30ce0308c527e0829926083dc82008c582533be812799e4092d0d08f49b252c1c29c 0x32ce008067cb2140870b8238b331a5701b8ce5708429c039c5013a180854e13118403f30cc5270886466f68b02bd0c02ab22659c851e9950000096eca9dd16cca0056172c45f28b31afec42cc0b840a0a0d67ea6318082a04722cc000608525da878d97296619c0110609c4d0a3a03ce8553038c023c61702dd8b21408710d03 0xa29c1cca8b0986990119d602113647a94b070a70917ab2778be1105f1004baf09a043473148f13856a2437e106306b075ccc044201c8028a5052001b0a0050400000dceab0c91082fb81e025d88a61c62680040b9a1bc650028198205044630c8a5e4e01e438001e9885ae64e11c3388c8fbf8010784e2fe418ca100ad4d884b 0xed5754e012b97326b77059a91d2cef4160b6ccc5bccc25f69e2c0318d3ac44701f6e1b8aaf2aea9c1cc523c74405ed43878430121202cf6b3cb8021b650219c82cc530100504f708927a192375f48ead9d3bb59123318df59023d845401090b1b89575e44391688c3a28d1bc4702c0888163c2b8c22aac8cb02fd9d5486a8f89 0x643012783d30c076a80d0e29d84097d01243927c1794527633e82b5b2350c5c1655e44f0f92581ac078b9051f1093b0a3e50121793b19f4097450595791f245cc8cd62e404ae2c904bf15aa2c011b5640c06331459da50a782f0464096d32012d8851c2d02f384166a9c5f885e7340ef676a8f8aba3c9c2ffab2434a78049c1d))
(n (l 0x378e46371bdf2046782109091b1686214736658f057584242b9dcd05e09ce386ca310fa7429f0424d04090bf20263340ce8f9373408d0280943113bc86b19f475152c428f0e4466285ff47c8b076a8682f03bdd38d9d5f6b955fa22c198a9405e0e2a2c0604f85a25826ca7056a620166e8300e8e3e589debba5cfd3717cc228 0x485e9b10904025b4288246c02b0a01713c03c22888f9700df6ea01328d924130bd00d19503ccea124003b2b280158840431004ced99ed0c210c5c0190d9e98008c10908131a345ae9f20262f6e044431047685811032a0e6a9b428003b640a688f9e88b827c0df609eda3750ca200b68b02b0a0218852300fc23149f532cc223 0x850d584430900a4303b9c427452f23e4c8cd64c88240a3fce1400140d1190908499204b68b806012c02c261807dba94992d8b560642ea11cc523c91d88bdd3870d54463a8f8227a7834b78b390c73822058a4d0c5310c6e07595a82306b149c814140484822784c6040540899e9c040d84100ac7ac1000024cd3101502785130 0xa38277f428577972471c5c7c9b9ae4d0c23149e0c0923342a764303585d23c028fb46c180ce8d10682e1e6d198583c1c075052008067f1ac4314c935a3c129b65486224165217896a2d526c38d1e455a1c27979a5211460308a746849d811721c38cf003c147d9acd2c4e1c8c6b1482999810c6e0cce3907851a782281739c53 0x1789b0e446d7827dc4349e90af76ca9df4494d29a9e57fce69162ec555935a3c36fc464042c1b6c0679280bc4d8180c9429e08c812d812719b4e493da1b59e492c2bbc9fa5804f02302954a50d4842908674ea1e14789f265ca9b9060b08078c834044d66a248e09661090ae70bc248615e609660226b35123f097b811026cfa 0x910000868d650331a9dae953d904508242bed1a23048221810468540683099725b980493984010682e0a5f061a153b2184c88d62a7e7801324de6211f1a2472283159093596013c4384d611a866190c878518480b3c9338ebdc45b46498c497c496c121d7da23f6d17018867166635348c03f0c1e4a0042c495c0f6d0622c23c 0xaa44e2d74310bc84c44f22f6b9ce8830d830bb1e594848fb96409ac185c4a0c34ef1ad4047681a411ec49d927f04a74d5b82f9cae850aff0adf127b16bb77d127733587aba38b7c72c2c7abd4870e380cda7278202bcd03589c010720521d408ea39bd0c6452951126218a6012085c805667b986130e09911ac67d4183a8a962 0xb54722479b2a11906db15ee4e9ee0b2e1a128f08c89458b4d814195c24d9a8a244c2c0c9fa2190f3a752a224c040044878b813cbcd0bc68c52080952da554f12804737a22924621cc4a8c2209288a60d7d5a8e9120091e2d572caca49fa0c166914559287115b3916ca91e049b075754830ba744186c2bfc09bc2c0d8f2ca45) (l 0xc95912736ab98958c04ee5617ea9ed6e6496cc600c30d1c0ae118289807a861501734c60139a362dc6cb2e1db0dac8c23006b641273318811236813388a623861901584ff05cbc89e1ce75aaa2f222408ff4ec3b2d0408010b9cc7f403062e9344633338e92f2c758a9328c761ba8b94182d372137e08c83451f4e857584258f 0x2a80882949758a5ac11f3f0210c924a80652101f9dfc8ff405fc4da121029b4110c2784c6050f10102a6313c21210803fd40aafe440226d525a0886072f88de0c042c2066f46fd3c526719048d81128c3177a9e990806297970369026223a0404ba1849b84b758d6919a64a5c2c1c4a4c08200b0c813d827fbad49021fd21e8 0x3e217f7b9886306c7306777fa047cfe4090484db104430ce9f90394098c5981534096346fe9342b023161e541097b9cc2c5aee404813fbae4010e927817f6481e2f165e48607d33e186f22bf91fe831189b4242233682218026784c322302009219495a5f9d8c410033de061f2b0c99790000b0b3ce9595e564da8997f217f64 0x183f690419489b4ba23f034a8d02c4cf3abf910083e658898f502239eec675e8141861d84fbe58ac0125faa7c5b987c9610728b39d0f4009f18210c56026f220c7d3c2ac78b2546253ebc82feda00d5db087850124391929854fda04c61211fc904430397c1236cce8ec23f11b0b27a09075e9fb449ee7d430ed58129b024bc9 0xfb47d6082ca6c905879504162c25ee73bb809fd0120cf5c85fde2cbc90c03a4f51e4448000548e727d33e00618ac189ca8a040d41d813ab160fe82287ace8c2a325030c896c2409399a7432c64eca4865a28c8c72619ba6203332402c2c4607f53f2561d7a74c4419599499ac4ac43248c1804e7faec17a6062738e19c5e2d22 0x8f3313a86eb4ab0a0896219a6056a9b808b633af40a0c30ec27df2c560092fd4cba9f16e77fa10ef21f598717013bf83decfa21ea700b49fd0303f021ce825a68035601ab15759706853e4408862e6cda47a0fadc304c80225a0415811c24903b0a0256c26150246d99d0fc20458ff212a70c687bdbc59cc1e121cb54579012d 0xf04c43da6384fd74eae8046b80c3050e268a3adcc58b9eb4861a034051d1345f80a1cc525211867ea3e9b900314bd9b42c7c8ea69928e89a7c582874a6a423f51f409115fbc010b1b468fc891162e7ad04290c0a4ec52111c51fde96b5e008465630201a873c816062e09ec1fdc300db69d07a46d1fd5d1c45c071918d2324d6 0x40460892cc450c1d24c28c14086cdb10e4210309b4c4353f21caef90f4480305127b04369f536c1082c8dd02d4b1a9b9c0ab01529808e71609888f4a32e016728e86a354ac9f480829784c98a461863f9189c30d4269b30325ed06a3102556bc111de6102330ee81464321e2e0145e0318d12d166d1fd459c4599efee1505b32) (l 0x30048ac2401900a7878b30d58061f5fa95a4b7092194bf3b19792a076c1ef62114a78a4e36104051624bce9ea14618b9d9ba8b18a042e1452861b48b7491e46098a3f1902ce1a8c621808024be795260b3a04350a628e83cdee6086c4d24072c1082c8d81f409a31a86ea30b6cb2dd04804d23681062f1e80abd544d03a04352 0xb004262c2cac4d37445974908c08030f6288c7b83f5c143874d9068957829980b984202932445270a46ded4309911748d6027a1f488d240a25021b59e31c64939cd50449059381479fb4481574ac20b374e026ba8af6c0e7ed18802676cc4fdc23f0809074461817beced147964321e14648a5c0db33a4a83f07f29fd46c03d4 0xeb34eba4e405f42161f0ab411abf11e08ce700dee69c19662f12819400d1c40ac028573368d231356c011ba858d8427e408502932450c10685978402dcd6b6a1bd2c0108cad1b1830b059c9d249890a1e18b8b2b6e887a5bda0a46991515c302e91ac04cd2417d1c07d22251a1c45816b5e80880b028f84cbacd418cc76ec959 0x64d2f641927cb24b66500c70c4941a688bd46211c67e2b24008ba8621aa672b98402f7d98a4b308e1e10c5c076313200919869405f49b1994d3aa8c940840d0091c2cccc4095f895d92d4ca3b24aa0434e1ae26238de01308212cf332189186cf690327cb6200110dc3000796da022b821e1a7d90f818dc099db30a812b70001 0x58bc4a1471880468f05c20ab41f059b83bdf34e0cb401fe01720466c10da94a71c11942c050c0a0eca65043148a914d11f55d2083114307202cec9b1730f855a0b36d94d14e0637cf02f840468f043179686650b373e5b10108e8b831d94ca294548a4ca8090d0091c2ccc2f3444aa1384c40c885940e8876554813b01886859 0x4904c0650c90048c02d818bf11609d27669a844b0daea8b8fda2c13a430500855101c8ed45400c025b9cd046aa0533987993599de5328a32882859ba8085646e18269c152441f8f65926b8a8c00150d70cba6811661a03179920006a854034048a0216618dcf98840c97158c64a6f5c12582423816312ad708990776c3e525cc 0x497e6c58a42d6f29516f8181201229852a49d240e8c14353a3330f5a298ada12d079b6d991a183d0293c0ea40746661eb4d53bacb2d929b3bf6b8092d04188a181cbf20207460ae8ccc125bd684b4cba96bdcd0c0467d011f34b68cc2e12cb746503303dc63108e9d46e707380dc6733104c9bacb330c7ac4334c99fd4851750 0xfdc31d8965af5462af70223886b515eda825581aed9314af54cda2cba516da53d65c4750968fd5c6141f030122120017ad1ef9e059e82407d1eafda72c168e0c761686167ec093d2814b8fd5bb27493925f9daaf716902958105da26a534024912c7605860fdd6a423302d6c31db0242d1cf4a1686167e052e3f56ec9d2775ce) (l 0x29000d70820c441f2584810a61504214e68304096c034540361e6223879bce801a0d8d01b60feff928a646001c3009cafd9a05b6e92f3f6b0c11e6c91ec79416b421066f9e081a168f2e0086f73f68e96501104e5c961029b35412d312b2e638a5062a6b1da256d0968b2da06386b1da256d0968255da2c0d76c99b409ec8ea1 0x4d32362c38dea04111f28790121d15e4bf104685a7b83a8f439d872b846b08ab5e467d35085e0c1e813526478a03357bdd15022240f937338d720041314970043605153149b20f3650118f8a592cc8a3645304544348c12400a755cdf46e8ecd0b4b35089678340060a188b737c8c935c32804942894007010f826292ca61509 0x24f4a0316305acb0418fce9208530040602816324498ea3203c66225a1c223d8d700015ef25ae3313758264e0c60658f59a607f8ab36b80005419c41a011b82ef00d94166e1b8de81a89e40c5711c5309691a22e0b1a806c00bd8c88b5315033115a97adbad1c03c09009c077f3d41004989201659e8b6482222d0a10b0f84b 0x960ac63d2b0240605afdadd22b8992104800005ce318a48ea3f304ca30cc9c098a4b9e1526112970fccda090837df84337500009334f5c2083111cbe202a00b5744c0f82600754960a6e9336809991b161c6f2324c321b5c04bb08a0831107c899d62a802018c06c040d40823d808824e57100088c0b3d40faa08418fc2d61a3 0xf68da029f08031818aa488d7eb21239c0c9674c0838220ebfed3dc76a88c5a404460c8e42112db0f4baac5af890520187425a2714b582088c052b5a4ed57b868025a61d0e7b7a50b5b7b86257b5920a403e8dd93a440840f96de24ef024063295dd6fe380c8cc04474c824e72927e67910c0f775009d4651e4803971201c0631 0xc058a12029b4f17f1020841e6282710e049401ea032819835cb37c960ae37b1284b58e32e165db688c08016be241064f5b6897389054025692dc0a3faaf1c31284b4306db2fb0033b047c0c3a74a0b2c8c022377592e3600831f896f8317811b82c42d6718859946cdfcf01919820900c738ed073e991d07fd0b632dc2cbdcd1 0xc05884740a6f507e7c9a08d48a7312738006d492760a1e3028180b108e814dea0060822739d96e08c08078bca839bc6018a6237ae432906432a403fd7e5fc2e08101e5b4c504e0c67008700148cca162af92014b055401f13c5fc1083c6851383199521c092803100199d88203e2a08995032a0800f82fa9048474c3a0a1c0 0x1b17c17036b009293e0008c016a08bda43c369e05b390439c00d2478daadc3fcc9328c13b90886623a13081029dd26be2646c5829b0e362d9d91927b149809d403028309cc8c76c6cb003661d0180b108e814dea0411492dc4ecfcc5b196e4243684916e540ed84378c59c64bace422a1e036bc40118ed939b658301816db56e) (l 0x23048040061f2b0bf52dc56908e84c7588925408d85c0dac02403102020ed8652f7949a149d200cf6b36d0b485ac100188e07164984cabe10e712d0052396b047dc30a1486fe0864232020742d2c050208e0be3ac4262c65e41ef72d6b728d81d032b98c6d2832980ab9d20c6bdada821085ac10018b197904c21eb2c0fe9205 0x90da003ec8c673bb97a2053ef58f0a25de1c88e01ed924611af0151814f9d45a8ad54b83d409870be10454008277f3044933a21528a44c0fcba553dabf8496c2ac02196c630fa007c91092046b318b17eb0820b4b2e3a4f6b6a02d60800c32472318029e10b8d9d965c09227836b3295260125f0900d366b738a4fa080480673 0x2269cb09aa1f4099e0cae2b0db27a0a9ceea36065f028b5dc131dba16dee956bc7c168ae251e59464e0914b839300db6b5e02a37acbf14962626431a87e5b173da0e362dac8204bd87223807b60c1844e617abf00a8daf3024062d556a216a6131630020a3c0995d3a88a9ea3045000e573295fc498198472324c240a3e29c 0x1b87f9851e696e73a25a91d40e6618262186607b80030e4fc80f6d8403016804fc82292c4642605b98325b30133988028f2ae9505210e60989cc09f8920b273e581870e425e63096011633288ef66522c69d1207f5033fb60745ed14303fc06380c5a28864272048ea02310c0bdf66da0c3878430914b8051724d93f10b94924 0x897daee4f896e674680e96819d16e5fa85b9897b95875eb50208397e36170369030409431985dc22db63924014c0e37496821985dc2da90e4299201d220407861c9f90123406d99d0184c485bd902e0def3ae2e3a59caeb71985b52ee13a405060617705bba7c439060dc5c74b6810bdb3d01578244c385e3378ac08e8a00cb9 0x92d046d49985dc2900e90180b770e4630db0560feb2c2f8419240a584032cc8cf8142cd50fa0a5fb72048c2a395c153827781040328b4a494e6333c5cc8c2423be26104385b3a80474f1a2991b8681286015b84e9e1e2c97fa7f53805bd96e27c681005872bcac4b45d32c2ac408872d9121b6c0cbea187305a22ca490283120 0xacd905c2f3b98476d1720a64008a6a404a4621090098a3e21b686c9940c14b2222c2e0d5d24a14727c4093055cb2d2f1a19b7204fe029e1c901042fb2c7f59610659736e59f0fa7e6e7028700806090104f885bf80060a953e58b82d2293eda873130e17a7878ba29a93da6466182609cf9dc266116db1c8532400ac6a81c6e 0x46105e28468c404513d3c4a023204b6d0806ae17893b1d1784180b002a29402f6a19004f8118870e0f2c5236878938878430914b831338a465fa8a628b80422057a1c66fe414ecf3a70b480098459d85c3988005c82c442c602c015811c3c21848a2004501221b3d16cb22b1a0810b5c955889818117902e40f0440113f9ac12) (l 0x701dec032d1cd00ffb00611422b08b254e34201a9203991563338601716096e09766404815843329cc5f4aba908731025d08f5806b4f12826c58c9e23be09612ec2e2c12dc481584aba908c80e60ccbb84e6bb22788128601676aba9097e2e11fa3b857481edb0834be6923a9097623a5dca5617568904558c5d80115c3019a5 0xa8613b2dc52488001fe6811e251e282fd4530cc0f77a8a125c801a9c51df3190e0b85b4079a910b3f94305c90c03c0b1c7c8715012171e4390f9b0c17913e1ac961452dc46c475c12e2e024241b22eadf26e65c01378e4621e442338db45c85fa8a64008a063fc207154e1574038c049d7e27ed1cae2021794f28e310e1038aa 0x7c0a3d630c61e3b16d624b72ba8413da78c7e5782fe7a8c1124c2010124df3170d3011434504804f212013147c32da02e2788d82cbcb73222780b8d0a1013b05ab8074200ff5500120fec331857d814d9043590c2fe1e041072f864319480bf815586952e20a2e06031a9cc5c99f44198c093fd090a7840560a6c1fd9ac41007 0x4804f2c0fc5583f2b4cbe419ac55084104040ef6033ec983ac44a4b265caa3328165709bd43ebcce0ae32ac0333a7e449a04553839815143a4c5a6d80480ca1b2868861d82af1885610700e583220c0406aa0164c145ad35772686bcedd3c6f800320101b450b6f01592669808a013c9e5be49c10c2452e03b1c9de8a73bb80a 0x4ed3145c4d5099a618f800f48e40c50f1492b1808949403a6198426352b0b102e6c442b4d130f0dc7405b12233483339580b09f92ac213cf6186a120083112001846680ec0cde37a851876a31da7e9808813b85cb81198c2e3410882e19695864cc0100a9f90b13130b59582422c3ddce81602403e7e4c35ebc1d085c3678398 0x41c5602d30843b02843d086fe89784278a478a01180a033b93e100b2c06734fc81147faba8ae7955f48c211e5f7485cf88059832c3d01b048f82b32b01736bc8a1a1c8e6066f0a45a0c4100c63988609b9e60abc30efb35600900e5832838720ea2681e1268884188838f40f24551533eb1280a046027e27a031c0ac2330e832 0x2ed908833db266342636561832de11ea8040cdf4532310c101e71709318c0cf262e0110dcf4cb624443d1929e44f51a30e91f4350018a5e3989430e861313027d220e024e8b82500088f4c6aaf1d235802b7268a71070e60240a80adc1f2094154c0026355784d14e07852196c10b258d0e2505d19980157001bf4c40dca852d 0x6cf867f18c8c343706252c2d891022bd612013219f330ccd000bc7c61424f5003019a1067d824c9931a2111858bab347dd2174e0c46eed005809b4f819dd750fe40924305669f92b0ea1205b40b7315848ed55419ec176d1e4266d580867e4402cb087a76516c12bf2c10083399507ed181908b26047f07e8c847305a230c0c) (l 0x8280baf3e882e2a400fe2daa581873b4cc3f5da0b446b02e067f00e8c64d520184513e0677095b1fc9d2d7308e109584e0325099b0d068b815ad798a4b910dcca0016e1ae458c9af52b32d51488f23180318d1e9e0c2d4b40f0700a671af59043d500944f004804f26108a525ef013b98d4ac27b5842a05024074a4a6a927884 0x1862e3990ce4cbd41c47a56817a989a99af283d000b5281938935e067804ab18c6e1b8dea5a14c43099844150455a3416ed00a83003dc3c6c995810f96c4a716bdda80d389938991a504d67f180b859101410534fc6290201e48600ba32b0ea50d2a34075808813b8b6064763d4c984c7cac22e4c4c2150288ff52500e833f 0x814bcd0ef010290f30d16a095e6c125982edd342724f683e05585c281c004945900314bc30d833981147fac79dd2971068702ab3301766ba9c57380645953b402582b327c4c92b00481185a834465aea1060707ebb3228a1a7828c43a4c761c710023050452342d81a506870758a4283e882e0a46189e06e255c7400851f1828 0xb80506005f6731dc066f68a852eea0c8812d324202ea91ca83004274558bbb4e599596489351f02cd877b18f69a29c0559cc661dc02a1908563283081a2843d76430073ee0150c84514c9069375295800aba2a13361a3c316e2aea00604391cc7717503378a232204b3eb709d7643000651589e29321bc329f002c233888609b 0x83c926741779268ca0018e31f7ca08ee3e23f093449d20704d60a0aa09c39080173048288885a24d03da267c4eb899982368ca0415f705d90c016957a08111ebcabc2fab5b49d20a83d6ee2825385004f23e7c09c508a9054cb1362e64ffcb4a0915c815d9345382d17a66d3f8426b08028014752958069300abd420d1e40b8a 0xdc90a04b4c93b8050642bcd0549c105cf088a5058f0b5403ac722e2037ec4543505df8b558f05e1a0144aefe0089f4563505dfbe008a8b558f01019f855e003595d5349d26584d6c967c0500284150140809b068738ae66d7de62919ad3e1e6119140c7c6a08884658b558f01019f849b2ea40e13a40507c29426b148550f802 0x5873b0081eec764070e003120343964380031d65061a34087d8f05e585e19984188051d1e080d8f05e59984187e15781d8040cb2b834a23eed003803b64f07c2943e0280140d4992d330d0e9710bc740285bd84ff89a1a217ca04cfd8d64cec2ecd79a32102fb04871854d91018ac1a3c16dc471028304838f20cf8022a0c04c 0x4b70d0bcf4f68885de25980aec1e4d09c89e38c0558040b881549c0048006297808b2c09a766b5cc120679c413510d54247b2f00041413443d10e028fa354c003798a46690ac8ea2d40090e04803c3a9c2e06633e885e382e354ba3416a8e8010a00064d7c681a52fea74010329289a38283e882e30ca611d00229013dfc5b2) (l 0x97c5dc2641cc23d21aa4f40e0435dc17c57d28f95e29c2fa967f0bf61f0150200a0051450c25f4a3e53891d75280750d260d1eba8992d151ac561da3a841fa139ad73226af62c43df8b96316c15f8c84a9205f67b78847164813732d3c58a0f094569e165f40b41562ac0406091542605102347de69c24f8798462eddada0bee 0x2c0ae0a72021410bd302682cc2da30566ee906230ba72b01337dda0d3646002ac4b6c02eff584a01369f023b306327680300d59f00314bc045bc1052a0c4300a04f547a244b0bf64350f8a9528470d1e5b64b05b71f29c3f0b3456810540e042393e006970ec8454e1a2d16b69330283c218c9ad6770800a09a581c11eb180ec 0xc27518c22118a4f133e2d561e6d1985e803a84722a0fd1d95e9808d4f982c63d65980034c035031422152ad4e8903d63a93aa4306a01671e86a5e282854cec546639a22802ed0c2ce4346c9218cea6802390f08723f0834b87c268822fa4f40e00a0a43c92669a0e629c039c521314925672068f5d5704050551384720ea026f 0x9f62b3380c0614641a54fc02182826a45200c63085423cb217ae04c0b980b5acd4210149831985ed93f4d22339d22008e7d8a250cb2c8b00d40c50236352f146127e10d492b59fc8e4e52754023964098bd7006842029368640abd005ac9fab35348ba45d8a4ab0c66010cb210c03539179cea8cc0506b3cf300a18a0c0c526b 0x718496ae16175ce89d373839e2030cfa0aea6e28cbd6002ae984400c2cc4b1b8661da5d68223a70b00c1048badd94e73986a66d066fccc06062e08ed51a25935e51b2c834f898030b92203120018a5e4a039510c1452914634c819e090b4e0306da7685da059cc2ce2258501217ca9b98010a49965b0046a7d1fe4ba45da0884 0x414030ada42134033918a30cfa00cbad018768842338111d38585d75990499a1d042d3548620266a02219c1ab20bf590919e2a1e65012fb38a320054575373d63a6110027000616fb24934c8574a42052e68f101a83e818fa2296ae166259941b80d6333823b0f3bc8ba8c9a7808db4c857449252103886e198de10988b7d829 0x8ac30c121900cd40002a1ae00e44722cc34004304b570b2a646799a229a3649072a4a014529146326a604f523908bc09898949fa6910b5b00fb12082cfa7d5d91c84ccaca56cc421089e66102c161b7c12082f3a754cd20a1258988bc390911546083010337ae2812196ae16175ce89d3061603738399e686023ed1098a7ad9a 0x110c137a300609ab85e984f40e28002a014aa08a141e484a01c09975c0064cb9660900139129403dcf5c0000391500d01823a9710abc6259b8609bc26721924b133dcd3390750700a413fc1c09c148a70ae22ca31c521320c806a884601c3c904aea501414032855013f447e33ccd9e606d1844424225ab1c9dea85829a980da))
(n (l 0x82182850a202898a192102615649982454c460e4ef54287e95944cca474a84c7108f30c5c245d689ada1641cc4b1c9c42851dea8596525e0481450ec5f0106c89436f988d68fd24cc0e108e2909ec42572a9e562620600b1da621612fb8980104931a1b8751524222e8390622161a097dad5cdcef542cc4b097e13b78fd2390b 0x4d08234e1f89c00824a14c486480cc22018a5e3b042e230eb080020520043e06ab2c2ac1d85b04c50001a1084aa23381135c3d814ad5e25003f8b3cc6e08408421abe8060260b5ad03714d002090118b11944c47b0000044262908027bb458f5844d3445f83328091cb2433554067220092803ca1f17390f31b8b301201108c5 0x361f784104e500027a80cd0807f16370f318804123e2e70a929cd684063b4108112626b87b056a2500001ac4e00810c020913dcb370c42191cb655057c07911006146450980688138fd6a47212c01cf640a61908c52729115a81ac040a4049940084462416884684a40e14a21cb7d09c8140a0078d52848f404a5ab02c4c300c 0xa1a80c7d0ae53c192b01336262427d0844b562632c62759fbc018be03170310b3d60be30609a64e526e12fbd882f7c64a3e8033de6c021107c13087acb0b56be22642c5585d6060b63b2a774413e2c6e04ae2404ff04ca3260001c314bc9308d4620914924b2e910cd3ee90b9f100b2c0b4030096e735b2022514804424190cb 0x848de14398150c851fa53522c460a478260800348b352123e090022f9d0b0730115961a8ce1de627b9e62b0234701b2834022a05356871ddc8a1005d70068314d52f59090827988a9ef0c651c2cc27580c17be103664a43d022bb2dce07c5594b2b3a0cab600b4a0d167321a806c110b6202237e142c022130e90e6019879f0f 0xf640a6020560460900b54a127bcc4c1e2e428c0611488c120100c52fe0cca104323934be6127bc6a900c1c0453801d43cf000a4598e18e4625130bc40239c0c2ed867b099b70ab0c190e4ef5634008be742c17c62f00920e11c9384e50830e86105f799806011184ad997426a02fad0327f0081b21813e02cb06a7034823dd08 0xfbb466a2bd2f8834b9c832c1cbd7d484b402c3b2c15da824cc01c09c83e0ec4a10f888d63369edf5100ca040bcd4a02868828052752d0664900884826138c04535d9060c2512dbee002ada20602c00d14e00d068d15048f02940c184a25b73200559166a4bcf73048e1ae404c51f0a8642d8b9908b09afa3f4e184aa59841 0x14d48f04b865918944e28188f3018b55871c541602523d83b37ad5270056b1b981c2414819b0c30b009441229249e6120f070675ad80f9c1a2d97187c5424af8c323a650d582b27a1ec01e19cabe068b0d2a824b621c0080f9720265bcfe3269e0b4016b196403363355e0eed5c8720b99ec94d1d712527a8020ecc90a904870) (l 0x61c85980136c02a01175603042a11bf1376142370f505a21cfeb26e00548f008240d314bc4a7448001261529a4122120985029190906f0a3a8260586581d8be3e2c0c3b295633c2d93ba0083702950086472593ca2632e41007a4928752d300f76b5419c881de2548018dce2879e00148b33566487a075003008013cc1ad8a4 0xa6a839d21f140ebda6d930c4c426e43264b1a1c4e44f010506faa0103b0140a070d32877f448f44000930ad6e354c203441187100844524934a265211854b3306887c130092542aca0e2a6a6a4e108c3cd7c0ec160ab2ce7300301824e100522658559098785244cb0ab2130199cac25d5832507d9a42520b3c764ccb626c003 0x63b0dc06617282422392c9e533392a00016c05aa0104864a27148cc5b28e202ae29506a816783e0980492a15650707a05570e47c5000a0940adc3e17f486a0453d48934a02d06b0e90246e0e1cc0a80907205570f89d0bfa2a063baa09f140020c6e0aa6b41ac15640add04a9081f2d0000b5829a878414fc0e02a599807c950 0x6bf60672635502804508186424e253e292216c5593a324166015c8256346dc0209000c04426182a451df0c884624934a25534913c61c9082834caa5fd06c31def440a8c26bdec3a55c60102ac8c04910b630c00996029d800120018081300170c2f54484432292098502a1a0cccb6201830e47a82a1c2c022d626ee3856601ca 0xf15c2804de8070b2393526c678655067b424cd1877c8100bf36088f606ab414af000412001b443d1385131d081dc087ad384199a601130158c067d781b3702008240030c152209cc1f3984ab0b618eef8ae250d8470c30b6424678a87844f3d86c6555068044ab2840602e252442d8c332c053b00109fe4870c12015cfac58b4 0x47c031810121056046c73e433402d7358832180a68eb0032204e0060401ac639a3c83588314dc0c00d8acd125e72665d03cd3ae5360b14f13019f321c586426c62e16d5835806041444290d6e0d66e505800edbce38c9181abc0da38901af616846da65467a94eca085ac589e1490ac1300c8805a600e0606c0cf90b2942a2 0x634c9392be106e98fc43bc4a37c019e73008ad6199256af00cf334e0e0f40482c13317f6f181aed9d217fee4d2528094f0108180efd53415004ace9210e4d78085fd8c40d85110629d6370f1989ae81f8877a1017eecd00b6de40b85a536ad444eb0439a016b908180efd0a8439f72e047c800dac4037a069420f001b9122004 0x84032d393c24301d191e3be80d05c79c14b18063406026661591c06b53919c08898a9d93c41b1e0a188a7230b62bac9008f5f281246701ac2057406c0248ce590239598c4147f635d1e33c14126c3618ce73004862695408e4dabd2c6202613a1b0911aaee8305d6761ab7e5c786bf021f13677e09eb0b6ee2d5c803f63a0eb0) (l 0xd2389f60a8f150a59c0ac1965124913c44f00e250622c060103718303d9000a45820c45b1e0210f9d02db0c0b6944f507875891003d8fc43bc9b5b72fe40c6bc20e01b003de148d04910000fc5a9e1066804f13f0d2c856ba90d629a948368561123288cca3f2ce730000eb34a5348bd3340c8ae334027f20e8358a6a6276108 0x80dc06c705f75742211ca9764f5c90d59699a2a63485647013841e426a00de138c957cf03a41aa8349960826c32a8b28df8cc24d2cf0d0d0590a566a0b6244cc03f10ef00049ad4fa98048002400314bce30800200a2c604025f0ccd3d703a3858a87d80005a700c6099984359835b80ed8357b94160f38e3246036a65471233 0x94aa5843a18e04185c15839e603bf42c08b4a562a10e718a558a5e3f0900cb79c7f109c068410d7e26deba146e90afc641907804cefd626318a58c136258a8b086807a0ec37043782df5066a11bf2ab9100da99519ea2806cb29dfa151d720d41d28559d65e2590aaa70b0d96cf0152350a111b742bc4f626168de48c2ebb086 0xfae3fcb086808b43c1d60c132889c2db355506cb6c4cf06f312d03a0d1674808e418862026517805805fb8293860b894503174131b40cb84caa0f1b56a22af94b0b6244758e98fc781062488581125e22c8009937b160e9094a780796970a228b8368e248192ca305cd62a407a6cb8d937706bf1049b990ac262e5bc49125896 0xa1221e0e1285a71e05e3a89029a1f0d98c1b1603cd138b0c1f138713833c0a24137f0c1f0c1b16014d220e223c921b22bbe077c921e051203c206af786434900095d443a26bc7a0844713c09ad27aa540d0535252a0e11fe210036a56df0135fd76a35318e002d5e4f28354c140a0b8c2354b33fcc81f0288c1aa1506cf074c4 0x14b8b5cc1222c89100aa758a57056e9ad5e3161120ce30cac63f10ef128df0d4006010f378101df2481e9120682c40c82701c1805751a014b687ed402680003a81ace54bea3451cc040faa05c605105410a6643a00178e836028861588b71f9ac07a0d09eb000308d9d2959862184e8b5726b0c59d28b505933c08611a244ac2 0x241abc1acc1addca00edbce48c06d1c49241800b923883fd834098fb052cbad1244278a89d0e2f91685810ce110c855a95820d58997241767148c40d81884729616ccc04e3dca061b86198cf4f103648406278aa96045b2552389b5210aa05b15555f08e0c409d0b06abacc6c188f4833f8c2f05b711586c378c2512e840c3c7 0xf83b1d344d0230eca303a35a8bc5be259006dcd6aa4d464d818761f77e420e9232ac3ecd881164994ab8002526054aeaf180b4388262806c151e2a008006ed11ca1519a83a75c7f81b270b7d98c012f1f849c630490357bcc25140635abd646c40a91bc2ebaccdc1a0cc8e325a2062ffc164c1aede30617908078a589101739e) (l 0xe76b50945360d04dd00d5a1aec2d83e6031618ee0012432b0ceee71c09d3e0bd2cbe4980175af64c827bd1a28434dd132e722ec205454d8da5679807e1a6c624484eb8e0c4b0c47139b0c4306d33269ae44e5ca302b783a387e4e4c1b0d86aa192381880a9c30fc361b3060620954682e784a2f1801ae8288b50134eb05857c1 0x11183aec544b21b30a93ec3785d626ed03acc62d8dc0f43402205863052b439ca2e355e4a10c981c62400314bc4a1d4ae2fa66033fa464ec2d8382b58c7267f86700152229c0fa18ae7cc094172068092d58c982018a605a614f25bac58cd3dab3cb3254a33b1e412e0558c818140348e020a88508e1324e7dc70275b82189e2 0x8baec0dae92143ad581d39e41a87ed988f0c6c21584ebd2f8e17e9ef5080230d6812274ef18318ca31bf406dc15bc89a061a020e8080930c901e31043f184804c51f20d1b718b13fd847949d02c81603f14ac76074eb942a2f1464039ee38312c311c4e8dca0369862f993421a18866b90a420d912832c6dfbe8ff05c0a89183 0xa3451cc040faa051295cf585405c630aa5828140510f360d5c611aec0dae92143ad581d01049a932e485f5dc2893a8eba2d29760d02f5237e7aec7ed8cce7855706a311e197886c5a618ac4d22c275e97c70bf4f7a8401186b40906422812fb00c11352f210b4710826c265820521c423101309008356265c905d85ea1b08562 0xd4e4aa0d8092cdc5f06817208961980490873f90cd00b5cd0fb589be007480c84d4b08037d85c15b05b15b0639189ed29319f80dbe0e81b5c1b6d43a34103098c1541c0434c62523e10026314dab01066005a62ab311e412e057f31e94060eb0d0489ad5e0925530800d0352bf0d6a0b0570d62321352c257c5a865a40ce54be 0xc1555f1d35abc9d5bc62e83b82da07beb209d005d9d00c404c6c5d0910019d0af8511d304d000b0dc572cc6acd388c7e21df31e94268eb3e4000b0c043ac80349817905e96d5e94759f20169bc825cd29fd31371018a42906e31c4c2950c813147f4a3d083719e55c80e20c635649230204189ffe305ddf58be50005d899649a 0x3402d0935a9c2e444a2cdbe0940cbcccd33a95c5f088227d2b083d9c4eb0faa5750a028879807cca389e30c0431ac49786e70d80d50c42f50c675903a0bb26c265820b716c6e800012601edb82011eac9716808014be5007c62e89d95d008104e86c7260f7c9d05b4ba09459a01a5906e0e806202628fc8800ca21d004d3ac18 0x844ed0b84c9e7052e665c65d626ec7a1a0128656600945282955861bad0722211c45d80bbd230543c7193fc5f41182e1ac2a81377f313279cace5acdc0f4340923c46c78621400fa18ae00f8c2976224c077d4d0c024834089214b0683d6af78c67120e5230543c623033d86eb11097646405deb21fe2fa450040000bacdc0f4) (l 0x5305ec037ed0131a9b1642b64980037b1f0481228bb991c7819e00adc8ed835b18e664102743a53d6ac8d144eed0806378be44edc3106c28c147617e636b27669b099608118267b42033e3d81aad7829600412001b441f87a224d131d08185087acd30cc02b1275ee500e23b96423211080658154301de1278c05d84673aafa0 0x27861ab60f2277e0d5605e6519c80105c71b00259968c2cc110ccd1ecc0cd38a920258d7336bf360b04cc67fb2b09d7a5f1c2fd3de863f60181f8815421a8407538c74050801822696a006a6c2658c7702034d4878a87b003d96cb310d773208b6054c4706af037990c4211c0330c000e799af59279807604600066120136480 0x3330cc4638477443a13d200be3df51e0a8196611ca81f033152cfa08c05007232db20106405f361cbd841eb4c11002d5ec8a01bbc1b3407b0f2961cb4c5ec9a90168de06cb66c9d063fcc6a0a4c9845b7c15ecb9911cd6931a037ebd8005c49fb208d1444214074521e6c265a380401d0027b14ac8543379bc0ab735205ee10b 0x34532085cd91cb9b017b85859464ca43d0978a524c0160c0bed9b20f43528a48f2d25448b8168de790b5a0465e1483cb83d4500d90a0228dfd958cee4c00314be8300169e66b1864760663124e2334d125748c6f13cb13c726023765d6c1c5863d82c1675d642a46d73061c40126408c844943c54aac141300e81bcdac0032a 0x135109f698e46770cb1d867f800ccd12c935a9e8328c000ce2384b788506ba5a949a26b900203453209f2d10231410c83d1076b334f6a0b15d6711cc40bfdc833606c6c821679a211ac077443a13d0d00380478f80081c17375d1904730d140839002f70289275718b00a8998cfea993c1180a0a234408d9a50a0377b0ac3a02 0x377b9013cf0c77727640e84d805fe4cb040420eacb3d8c105bc8e65740a807014007ad0640b9b16f60905eecd893a1ab08c03d68320c40d87404238467afc3b4c58266391dd08dba58e80423e12052782b084748050d104ad93d4c230ca9493012405f6cd82921906d698d3be10829001063fbc94c9864a3260018a5ec184473 0x98d8ba0d62a82b889a2f68c2e6d46d631013221e0ab31498c8023ff04f5c883a15f103b0dd3715c40d81f30153087bccc8338c021e7882b9006a94c6aca23ac7780b7c318269133881bdc8e20f52f064059e4f6cde30f47100200f807ac1cc416083df584d504639cac360b400e465811e4f5caea050513420a4f1409e9acac 0xb2d3005a191606d6e511407af190e27c6263756012040a328028294cf858c81039152077431064045baa136a2552102d8530181f83792f689efb8e0c3f02bb0555cc9e65f1a38255057ba4fd2c087c35668f906821884a25d0e806c7a43101e0047af9401ec0aadc137809d7168640c4e4ec819ef220124442be73c74c67f740) (l 0xc02100df6958bea2a1448a8f934309d2b037da2d4b37a4821d0f427ce3714d69623c054c6825288ff1ab2888478034129427a1dd03854c21f81df40c040147150cc54b021fd6070794511a208c60c23149c63ccc331960479c7f808947563a336567118940cb0cd133ed662aea071fb2c94090c88a1717c24230cc4562e1f742 0xa08f282c0e31ee4501ebd145562441308508dfdec069c9253b58323d8030761cb4c7889e021038967a8c01600606c809200a405a8f52d033d0c871c486458647b94160718041bb4f72530911407afbd9c9052d8b03fcc800522315ec2200b06405ee0d1d04116c51f9d0b40de6c460c22cc0f64f9e0e6a018c3713ef26a89f58 0x89946a3bc0197739668086f378d30f84f6a005c3fda2885413f3074190607ae192e1e1c6a26b77c099d85830c7f020701685c1bc7b9e4270b6cd1442921926921236e1e01a72494ed604812b6520022f59300ab00c52f60fc348d14790a5e24a91444c6ee83c0cf51603cb22d248d312f1684bcba067a08a10269c6478e2467 0x4d5d00410619a890992a3108356adbda818c01f5bd20ab35a951a169930e0cc0017dc821f8f6dfd8170456d109945c7828288230230b8e14967caf8041f13f70b822b2650a481260294233e0a6c5815e59ea1976292780421082b7ef033d4581114f7020fac942e09c415ec17ef255d560c7df0698292cb10b822b378292049f 0x468037f95d439a14b6988a0f84f6af8d5409a81a210685c9ff9fac420a6932106051540344c839a20c2c7885200c2ce30846c69a24200d17d401093eaac64d8b00a693209e8842100093c82c264fd8418387ab575618873416064d8b0095dd58a6b634c80d04f44204d4841a17141c1830ef0153887e7c748b2513fb0381e811 0xb318228a530bfc9866c128aeff27bd00a4de03818d0045dac14bab009206859a4681abdfbb2fb1599306981308d40b182044b286ba069bd0244908836ab5eb3ab138a71cc3060ef9128630cb0cd13048c5126997c11922003a0940328c0e8d6a28d1dcb7a727596176c260b88411b5b268f7d845f95d5583e962003369ca4ded 0x465183878385af804c17085f940f1ecd592300e1e0e1600df019461711400e7b936f01202cfb9901a9a2ccac2f7039ee39e97e5a2f102bb055086a854c10a9115df417026ec0d5c900bf18b62436ff1c2e461b89cb3413a09866cac891a66d98a8340fb058630058502c15ec1c1d7c05c14070c9f420b92030f3dc42dc9c40 0xa2182501544c23b0f948c9416051247ec0b02c0d00e6852d240b00283d0834c809154155a20e0d133685ed414411971846090e06068110160b0e48462bd83ca023c894a561920a64d318cbe0940cb3fd5130cea2990420f460b3014914960e16090504c1c3d42ad590c031ec46001f215f0170f7182d720a932688acf66ac918) (l 0xc0ffa680298b521588fad05f9498148a0bb78976c0260b86c1f43ca48898016e802d606d5fe10b7eb0533f0384435752eaaf63110d968e7c8631a37e35eebac27d81c74d8bb34b941722247d5ac14cfc0041c21687ab9b121aa102550092542c46cb0c8493941b034282e001634839aea03424395a1f2ab6ebd4c74220e39a42 0x6ac087a96898a454606c0248a1babc9c2b314dea939fd03898de5d71f63fcfc526ea1b022e7a4985108cae7810ff3510bf09859c95f4bd20600d26390d1b286841c29f8ae0d21d8b4f0a2d68134c91225c07470123046d79888ac5c5b03ad072bec38490dc423ea4e678c20daa3f0ec24c28800fcf8d82a73458d694c3880626 0x4e61006092aa2881312a9e9261441d681844cbec30870892abecb8159d68fc1300b01d6818ba9c5796cf785fbaa01bdd301f32c1f8166432ad5980c053624875a5795e5bec30c024e20d9c000ef283e66b04ca341540ff3cc884c02c0c529959575504000cccc921d6865395e5796fb0c30093899ac12d96df003033c22dd804 0x815a15a306317b97f19c75c30800cacfec1f8f310b88455b03ad103e61f96b8e07170cb3610f312e6a9a51b298ee07688c050bc50ac509c209c237942379aac74656cf3d981b50b878ed8072bec195b84aeb117d4c431f5585fb039d9ac0c76cf3c146d963a32207fbb010806218a472898caf0057230cc53fcfc516078c29ba 0x67c65519114610171230baf1157c15e4656702df111c0ab76116400cb3061a4eaba224939642bb358b87b9962220700c349d574449289400ee3079ebce5be14679a9ad41d00308a3ad2aa8fc2988882f09ee48c22b3cc6544e27c18405c137bc455f057910bf7028855a2603e675a062ea715e58cb371c8d9796838bbcc54d2b 0x6180611f98a4839bac7787f04324a12a8778e844f4232fce0065da130e360e0ef99622b06314fc0a02af4865bace4ae2130e36193e0d9b81b340c73229b90d4006d515f486b82c088f809bde6643710da247d020a4e622b0836a9735261447e744a0077183cf599f9cbb028cf3535a83a00611475a98cfc298ac211c018aaa0 0xba5d0b8b604e2060214a55145f63064a681865a1776031b282a0128e38e44342549233fa1005b6cd1f20d050925d00334a07864e2748433412abe42c08062e8481e81604e23e43145e96945d01e06618043aaac38fac8007b239fb8247136ab71298aa83759b5cc0813a292448125661d319fcc2c820c402862e164a8a3dab91 0x1300f72c530346c2286e2866d88ca73ecec1610063a091650cca68a21500928cc308d295110c98864908b6a568b28e681a02cd3d2f2ae0528010682102c018af1224af2ea00f2c8b2e2014b0680128deac9c407784418dc0ad1b97a32060901aaf7a05fb3ad03172bc8655aa86f4018d5649085772b108e69d0401fc8b2e2014) (l 0x29f41f86a98418a48cc45143b2bc87842689ad933b5d12989b3cf0631f03ec57907fb06de7808322491605b1036814daf2dcb54a31c6e0361354628e5ac452bc885f0086e8c323139831b3ec4510aa9caccaec012419bc924e799646018db100a5b43eea0133184e1f06a581fe11609ab02a11bf26f620abb06cb84c9c421845 0x848cbe42621e48ccb00491555e2b495a2603e87cef2fa007233e6a82511c0d6e8948c1460049187044e1e109af6b845480748fa2602dc83a28c00907230740d361996463ca218fc192ac2db2c18fad220444bf99f18e8ad049686fc8ce0b3cff98dead9e7818c42510db44ec0330ca261c8c46272f9a198e287e195eb3007bc2 0xba19a64e939c50984396b7444caf2cd84fa0974382afc18d340f9808234d060e116240f43a80dd5581cc038088df92066b3e861826334056cb03e7d01f65788635691a0568f986f27d113208bab02a002901844e64e6ff334b0f763fa199e66b120ea01318c1040928c31714bc43518009ba95a1ced9637ece31d089a068e3b6 0xf06ca0e1516bec4790860648a851221445567a0123e4e59ed0191862431afb1134d981928910a22ab9f009142fb33c8b80df45306441d2284e0274b5c092a8513e80c9138998509a10c3cd831b0e5236f3c0394d00f2204f981c2437c124b8db809cc5ee59e46d86ca5651ade1981ee483b00e62b023008cd702087056cd4c41 0x8c49514840244a73209490da50c80ad9607ce0c4f009a05e81918955398304719a3e41a0afe7a80590c609fe4a81318b27061ed5a37f7e0c6235806297bfe85638a2587358b5d111b707587f1d3060ef1105e8e24f00c00cd34188b06683d1900130294e66309c045b26f82740b0d79ea0164401260c481918c21349cc181f89 0x707a41f318d62067ff05e032708625ed7aebc59825cb687e5c3e404c5edc4a860d9e498bb48c53e6070ab421be50a8cc940c06cb34c4552005f07442689a20a01f64997d393586e017ac81bd64e03c2d47c1222fe021324c00d94437a9fc1cc440c058cb31e5046293e9c7183ca08c1646822087e3e306462684aa4219a3e423 0xc3304fcc31cc86704807d914be13188f0ec90b0839780a0408334f962f01a48281f4f98373013b0887f076d806b072b1c631966050337e1cd05e25054b064e687e1e1e45c0366f8ac66dad269e81f59825e57669a84fa0393803f81a358c4d2bcfc1e907c8319e8299050b3750098a3e514c25ec43d866f85e034289e07d0cdb 0xdfba1f40e4abf073ed07fdb1481328c30719c6d395188fc7069883707b816d5685e513457121afa7ab495e22cb7d00ba06561004601a00cec14a20591988aa18b9e8750618e6d96111261fcd393581c17c8c492e8aab1007a0124d9651d249cb1c15f86e1a723d01c2b586cb331034750dd79a013270f801098e87c8bf80b248))
(n (l 0x3fe4aa05959707a01305b7a82680db0f2768b49f303844975a1f2c3354f02040d0684791700e0bb34bcad3d2a8b48d42c557fc8393972c1a005f21e81c1414970098a3f8a2389dd3e8647e5012fb134f90f414c5c0d60204a923116c63c01a079b06560cd031b748fa032459903e86bb65a4710f824cc4dd63988aa40023ec90 0x8228d6518519c1d1c3f0706065e2cf6b029b0a1150980ca111204ebc052a88b337d4e6d9a68bf928c63988aa5cb28bee51d61cac7a4516d362ad91d8a32754f2812edaf4992ae5a5c6c0c1adf9d9f6408d54030f2bebd28e2b3428ae5500d6090422c42ab971bf352c13ea0b97e12003984609cb81087931543425cb0695560d 0x39ea584804c51fae11e417d4684043cafa6c189afa0cba04561e1ba2401a88705462f285ded97433ac3c0f44c08673838f8626638d7bf695d6aa396155bd588afd60a62e008106687054f0324f96473b58d8c4b506909b42e220cc47f1d43758e601f9be8b3473f72c4304dc740a51308c01517de518e0a197706a0e8f9a461e 0xb8a9ff036a01504c69822f9a8a636c1f415f5e52444c012e2a7fc04c305384698713e862898046054ff8ee8133232f1a115f5e51543d588ae51bdf96382205f6397109801e5a15401060d7940390f005865c57a4a44581f4596e830db340897f80981906afd14d0252cce008001e5c1e60678a1b6b1d601a0882982138e93828 0x296b519cfc2a1448970aa13ac16db7cbccbe0103cd834067883b28eea550cef7a68bcdfa6b1641ccdfe282ca39ae6346107f940390f0b998b21615b881f582047960abc3c3b5e8262647e0e50833a802000711149b758e6196af3d4c09919ff8769416d1c60c517748c802a388133e8647a115f5e51543d5b60fa0afaf292224 0x440558d11b4fd26cc262283710b7bec9bf3b3d0849783c7022a1300dc2cf76039800e2b10347108405d1508d20349a3df8342ea0b960d37e2e5aa8df0132a74973426fcecd54794685d6b56725e94fcc28992242be910f1eb6f560401f18b40642579daf6319e6b9836a1eb4c8130d332b50134c6715d622fd9c97a5160960c 0x4072833e5801fce69b662a9fa413114487a10123672e36e4f074b29809fd8839d8624830df47e01812089019269d155c28a7c02450beccf22e045574000b829f348c3d04e1b9589b337d06e8783300f37b3142c6841cdd6d60d2a1100839054269d61420caae14587012000f1d8a3ad063728df4aaad2b1b50247802af1a8ba0 0xa00a06604000f74d028ae3140400a20281182500e074191380a284c01d2ca66067626ccdc4d81b95d937e2300e7ec31d537c25cecc2bf28f646d228099a101244806565806927e300c4855609e141cf6e1d2b0e1b3f3183064d204269f2824925d00237220d9e1e036a9f5695a05aaab1a23680541d0644e028a1330a135201f) (l 0xf0d3673e192c1999b23f59f085e3300a96cc033d14565c84bcc7a106f9699013419aa8d10fb5031aa6998d0f41240d240141e841a6471507820d320085500d001981f54d01c2ba8d000814bc313f0687ed408834c632f8347826953feb473c20d979451fc54295894a0df65cbb880d1320f45509215e7e0a66d1a89a609a2f85 0xa7405491b790951867b6cdb23300988a1626ccacb160020e45e6f963d08385161c9f0092eaca41bd04f9a1e02c22591328422d83713c019f66e918e8b03e716382e81c2ba9f81082c0d0bb749e022289945500c766135a0a904c4518972a004429a2ab07027a2a81d067bb5741d0c111d3a10d433a799560d55e031748df8c7b 0x30eb8fb1fe1b8341d00b03fcc80052219f5146120985d608a52b42d2da86212a9b83bc5984a29c809ad89e0ba1d343bf32d7af60048015574014a12408cd9a1d04017e0b61164116f9b2a86334136052c3304d4402533a8ea594cd04e016433a7980e0ae46aac5d7801f047a0e8619ee4dd0c883a6ae804d926a130666045132 0xa818b62f39b86723a82b22708d662162c6c370779cf11300dd301d56e61a9ff40c0c1cec84067f8c61bc91aefc062962db83ac7800c0d8720c5030714873969fe33cef835e0c0f180780196c0cfc188b064002916ebd424c48d0e76104aa0593a800845e785eb2889000ca604804c065a352b5b608786f5e3090746170726ed6 0x181d1ad5e624601cec02b80c5d007e1145ec2a602c70169143f4a33585185b470562f3cd820e8522c672f60373c3466a02941458b00307493980cf6b769072c6119e8d85333bac267cc56512bb300072728d32020fca94c3a381cf802360804db96a8d4222eac783bcd8d0943560d198227997d71fe3ec14b0215bc45b0d548b 0x52d12559910018c0346531a40060337b95c06f2d42992e20b58296043c012a2122a9f36006a2a2579ea30618f3579c9464e5ad41d1301493084f7f0802b8163a620ec52d8451828803d5c3784526513675e463c6d98c6fb2632652229e0374aa41603e13dc4501300b50561e0a40340ab90dde22601a44aa01ca089c523d44a5 0x612c22088439c1328e724260cbca0c8eb80020cc015e032b03cb02cea18801a2bea32dcbd2b392beb722b83503fec16026af3844a4c04397a5a51ac4c08124eb06266c1ce72c86728c6390a26007c8882801ac4430496bc569032397950420584909d54a2dc031b0d031497010f0807cd32ce000c30c731295100958caea1880 0xcd264d13650541a4e37561168119e61288df804120067827e347a06003ee58c582df73c38c031d08e3a64d3d4b435e8318cbe325130556935d04a21937f205944960a2b700593721c59cdc518c1208960205d57f5026acd17285a0490e083c0628620e7397e61b83bc3f9ba1f45188704ea173670481e868daa1f43500b01a00) (l 0x439c13685ca39c9087520583945a08a3363f4a532a87e2fc18c28e1a815d928a722e874dd2f20235ac58d88552ac9d015ec7820ea8d5856371554d820e9d71fe6c0d88131140ec5a06812610ded9a4ab3c4269094341c8e2300f001bd8b21d2daf0f2d1adf0116970138498056e164f9960e806104542a8263949b8b63600b3e 0x9f4308060337845d5829909a065e900526c3c240230208cdf08a5310e7daef2fe804c748fa01638fc0d0f18694c43c0c65661974ed37301863090033e5ba1953679e11b7120ea05f548c780d0f51a8c343714c42a1b04fb3cd4ed1bb4ff2321600bb61a1667bfaa1c00186c2ccbd898d026228d805d62409202204542601bbb0 0x62c621b40af639ae86e0eb1de3a67f1da00c0e963e88d6480c63e56e1c01a2e980232815beb91607cd0813478b368d346fa475186d4af8cf44b2bae4344c4923814ca294e0bb6b0b8b3df45e5bfc5691f40f374021e00c0d1423d04923e8ff036796e7601006c2571d0a72946293e72d3ec679c78480192e37917bfd560cbc4c 0xf1f8388307160c81e226e033fc712420adfa449c3e0d780b2065db40904982fa807fd56256256c980940cc22d9d5a665eec39dbe57462496e14ab14c3807e03298183e8018342cba2124097807f668ae13a0b100a592a8a61470d4b6a046684900c0e7625514c7fd6249082dc3f0410c6524bf018a00fd0b40aece0235ce430d 0x8ede22d86aa45d40c5b009ee6e32599c92548d7f16010944b16362435d0dc1de3a60e7c601cb4d82a350f04253307d8ff3ae42c80ad9607ccc3e80cf7822a155370ea02cf6c00081eec22c4855818ad8150873a37e28bb42e15ee13219e134341c84a4711807800dec590e960cb66714e822d42a9b82c5a35b3a8c6426a40032 0xa864b56bc6951a87820e9b043fec3a3fceb9b00021f08487a8ab346df6218491404c14b5a06e0d01fc2512e80e9e22d19a9b345940c5b0fc192fe2f5ac68d9f300804ab5986a2882bb46b84902a962d743a70aa029238df160e9d2cf3b1114565d04a9304f6c97f16240aa048451ea272929890009c527466c4950041b12190 0x1248aa7cd0318b759acc99efb09f180c0095109154f9b00a715e58a6634810d6ba23f16160cb8ca9d2db3685f3c236e7f02bd90de09946317dca0a578434410157cb50d6441ee48c150152be8d9a28098fb1681b83402c336630b8e67e22503304fe7221c26512d1a9b058c28393fcccb56b64bc690f0eb884ad8024062cc1f6 0x9b4cb01d71f65109034c02f2ee15f2aeb14e236bccb98e354cf7a40061e4a24821c3d015b2c044042f9a24966559cb580c380fb012461a94a333845d58151662885d41802f09201e6441124da22e102d73e779604a6755ac14b14a403f10d7722cb16988f504c1711908e1c0063ee45a623d59620982e2974440e0240a210049) (l 0x880b3b24dc0397962c482358408f2c5f5270b80197688e0afc33442d06286237077892050db5882812013147c66f579c4ad8edb260199c72207400619643396625022003bc0163e8316642c04100d5c9d02db0c0b5209b99a00a58496942e100c22047062487b57a9986ba1b83bc7586d3cc0e7132611e1ab8ea99966a2098f 0xa59c1c8e2630a463c6e331859c008240187bf2f5140b1f65c60d0c242a02204c14ba4d681b8340933340d82513bc5d14d27641aec4a2296e5e503e969f0f052cc670174010094916755ac5cb049034490dc193c391480f007ed596132e63e5aa5ce49b8dc1de3a605a7dd04c1700c3c242ce0d1f02c0889210e701084a0b90f0 0x25e1e3cc239f302188519864c012411bac778e9ae89eb9103990cff32c18376fcaeb4006297b52888d88fb98b38e131d000792582df0861c2f98c53f0226be4005d04322d603402d3ee8260b8b995921a3e05801abce052491e23ce5649ee5cc0580d0260a58945a068086f0212988808bccd33ab011232ee399f88467221944 0xa4fda3cac60db46446c47dcc5b0404981a2a8049b725c0266916545e1eac2301065798801a0cbf0cbb380058af3a8c5b90746b510438bbcb40cdc1b26cdf60317534a1adc4585b8090f7846563160c0925807608e39c030d4a5199c7cddc0325655d667f25ae33c4911c3806d062ca5d8661887d9d0a292bc711e80e857c8490 0x1a50843ae41ba150ba2ed965c9cdb04532c1d040dbe54370cd5010375b019842648019f0ab61a6c4e6ff3298e298696562030c13d8e07558cce316719646a5238e3e6cc947f1d873c6808ea00e5ac86f297e17b651e0c5f830a2a12c404f6e20609235430a04ca852e04203599ef2d639b6c3382f6c131cd4f2007ed4a680118 0x5602221ce31d55c8808b840306140e4b615ac540f064b41d08ca0b290aa3fc38c110b503c26081a304be955629619a098093403b0334990025a00ba8780497981cce82405b989236b171080019092b30e9ae830e920e61c1c1c6d970ce02c0681984b11011066b8583a0206e8c3230333c09ec533c09fd6632e6f0ac0124bb8f 0x79b47d40684b960d0441fc1cc2300b4894802e85b47200a3f07150344900904d7f59440384000209fd55800e1934cbe3a4195338a90490345a8c98aeb324dc16d0dc3181e30e4333cd846b0080958b90c6acfe370778996371f80ae9c666416d05c8ce02e952ceab580d124007700b6bdc02c05d118c65620b580d044026e117 0xbe39518630e2280680fcc41b947e01000e1004bd4030086609f9c65f0631d0f144c1a5b5807088010138c566008d46807342960d04426611333c8ee40258cb0cf700b6b1c02c3818807358ca068220221fc08c272200304e5c1a4109bf3a80d0972c1a0883f839c26118a4e21826f556d22dc02da01079013970211f862a8174) (l 0x8e50ea0f0f4d0b08399b165fe0b75730c2c2647a8240a3fb9c66b0aa0b68c1305861b37417fe31642c21e1e9a2f36cd20a7cc69902cb98ef026175819e33bd219065a00373eb6537c0fcc19a7cbff8d7a1cb068d0b94281ac601284bd40310c02f9a1e1e8216115425937893304850a4c114db1f3b250535c534c1524214191c 0x2a4601f80935709886268b41c87e020cc53ccf98d2703277fc0276af394ef14eb14e70cdf4e02d0d3296bf98196ffa071f0e08673a400f019d62ef72223d189a6b086b96e8cc4dd609f6483978780b080a04086cdae0145f1642c21e1d921a4629c6a0b469660c64097dcc0995967decf3191523f4d07330f016162cbfc5cc09 0xd318211a9cc02c0696b0980060fac0ca098c11cc29c539c51f86f4069fd65115ef5510988c0c7c22078778990a44668e7e1c90c83008051f20038e844cd32f8918041b5ae16e719ac29a33a879bf00102bcc1c9cf9373ae10260fa00d69051e4011c1b629f3b0d535885a1885e628b83270d270669f2ffe734139df81e6b9632 0x4405171b44128198469aafc420508bef55005b1c60506601023765d6d30150314ff00d714fb038b0c7b109be0c1e5f49bea1992501c2246883ca0b0f2a0de6040091531680e2b040980ca048e614e267a174d08c08f238708302825392022be538574d0ac6984c00314bec02288d75d560ca29eecd9490b8a175b944507c2098 0x990140511a2028b8c4a0669b284610a8584480700246a09b6316cb01442c0294b2080486a72f593641cb658236c530510849ac17381cf2bd0381980407e1e67c205f64c0a520afecd8cb02a0606f10240e010f010b03a53740b77beaf883406603813dc22f9a3087b43562988444f349210a0c76145fc1da8c0b7ab5286419c1 0x80cc54b02015fd9b1960605290ce9303ccf0073a921046d4648801f930605e86b203a9bc0200b8d0e5da814945f061d731a84553db23da802988d521858528197fb08303812bbd5fae99c44601fca00a5406c7310582a0e0e81bcda607c4a86c8f6a6986f03638001f0801712b2109981c135084680f40a12a71188c14a1cf41 0xbc9da60f23a4aa952000a1566826c00414ba8804ab58018c537500a88af31815e003ab93743aa09b7c1da84dd43032c6c9e9183b00256c98081f0a11b215cad40e5838f5932c05102e70369e608db1a5676d1a4aa54eba075e8826eaf30307806c8c12b2cc61e9032c4e26633fe1894a290461400199c7e2c81ed27c8af4050d 0xe91bc494190bb166036bc04062e79216593d65017722a54295c37a0a548c9165030b22e7e90af50565ea85d1a894c4e0cfec0a0eae09b637a031052a46457a45940c2c8b9fa404c8a5d2984306f18142f500819bca8586626e86619a8f62c681dc830c7304d42236e5e299d2ec591e1e643cc68202853675044a27b970b7a230) (l 0x34a246dba4900b76bb0886502151a5b740b84f20f76fca055378007e42d0014595c0a53559ec52d3c6316c581404052a4598890538003b003543bcd413024ab4a81b269984aa33f80619864220b9cdd10805a9195123616ed765c69662c81f81229bcf510a80d9141ee110168b408c4520284156062926018e7800d1b5c69f95 0x50053148ec02550ef260250f227f904033504980019856a90283c9a8c82345045bbd90042952a26079150f3f4078f10bf5c71f04f7a2b9e96c823456a86e93601e048b8ed33ab1cc28413297e81e1101900100850152055806a09be0b43f35e93781d016500bccc1859186e0d005080e524e383a62d3803d0d58381fa11c4652 0xcad583607002417590250d7616546d05634bc980be45fa10c74929243bc571a0b82aa6e83eed64056a722ec1f8fd14f4545c31ccf324c0dd0a2e42c8545f29b07183c8a83221ac26df07aa02e3f281557726f0573937cc295152f04d815503cb4c43253d2200477c3289001f22080a40c0c73d9601523385980338b064c023c6 0x683c6a90530515fa49a91952426c47428b38cb217aa4640aa0b80eef83508136fd541d5c157c90ac0ce01052a2a09c3d8f1ae68ebf3cbb97d6b20682a414c145068c9a458140103378c5b3cdf041580485d4a77c1687e6a2807422b00d402c1c50795d30402d13364f33918520dc1a00a1028a49c700abe00290793512157e88 0xe1827f83c4800928d43508aa4228aca8a6172a949307b28975ec2061f6354728b10511223248a12a06843acede05ab151ba0baf151f01a3550ca04726a15c1c00f006355946abaaa4229c03e221c05facae4164ce140ce78b9f8090878a82d4fd356232a482ec31133a1b169fa45c921964c4ca2d030a50cfe333c34015907b0 0xa5782165900327574cb78ec02f535fcf37c1e4a20905600ac2e9322180894e4d5aa248012f15235f5a4585ca290d495e0d0079136b1b4fd14f442a8980f226d3f42e86bbcfeab80aa8181acad2e63568a6038004da1458c59c72165938649821e5eca09b7ec2d5081aa217061731055f2222541c923af6019c5b4c5021a0680a 0xf335c86edcc649827f524a871a01be1e46d0a364c7259f1201a6012886182b6881050103af95e4e0cab0d95c3085568184988ce6332bacc7e174169e7aa2579c9462f88c1318ca818075b0741501ba18d0d3748c449275b808e0156549c70a0000809300c2f5521c9206db0d3b554568ca29ac94f543a1a6e0e834cc1d280870 0x2b8610609242e9262ab56d2248ad09d4196e9302970c0a86992f2b60c2166419ad6f2455450a5928cea1be001797c4704a902000bc759dbc36849ac4d300c4335019282fb618c417b293029490612e8360304a97d86310b42e8c9d66a910c927b08315f657b093070c8101b5a54b10566238076809bb694a317c0d3f7d681002) (l 0x49c9e8e12c04489c02b4fe8196c3867897979ea895e728c0bc25b9074150647c5def16856f1c70002624c8340d0e7f250fe984786ae00752481135dd5ac42040d3040a43a8c5f1fd33f40801799ae531fd492a1c6b13c15655803b57851c6ccf84980ea020520504f7208c9ea621e6064806491886aadaa47d49c9316d25682d 0xffb0068c5f6c1006c1f8952e515666bbc705b15b21ba856b999c0020643d01040db61a760a265686b253d5542a5e6696875d31d8004360306a1318252a070088855ad8c42d1ae4040836a042a275334b26017faab4e0306075b304a32a5f0351c350d701800337030b7d0518dfa525d6a454ad70019b80ad845e788106438713 0x9815630d21785830382b5810323c40498019db3de787498455c1265910313fe3304c7030f535b94a219477ca302d443749a4395a0d2388401a2cd4018630683e020809c15c08f310ba7094729eb42219b07e0c4238413cc5bc2a664c1292220700e076c3f0d964baa4c01f5cd12e9636ab690c603aea857cc0c8e6804705311b 0xce32cc8246698661e2a3ea4e3880eb62a6e0e54985108daa395b5b809f2c02032f007f850304606ac1a9635881178fad7d481035cad04953e94561b6409ac88e359420ed0e61d2cee88e2469502658099a4046d76622a36c96e5288672af082e68404c61b39440303867eba67bced949abc00d569d82fea1b042eaa74c5d11c0 0x64c4301005066f60d6ab4ec036085b186902024c00c30d72521517453d57006008263359065b0e0ad1a4785e44cc0218cdf49fbced8220b318905a15040bc26a01c09349a9806261ad14c0e80904171701168873ba5b26b928e6be29e7c962b02310ea41a61902041a38e857e1ab800049a0013fc0319c243d54081a87ac265c 0xa9ae4a8b0984080132f0196d5a12c691e16a1e440a9841c44860936e026690d945d1a15040d40184c7c9669c468e3870a4e7e4c7ffadad1e5a584b81d0a65c5ff4710c1a047601a74b9e0098a3e0805a088439c13716c1a0481d8ce973c013fb54fc98c1816706a1a96ab5188348970517811bb1b9f158119a584786ae082660 0x7609625c145e7e7feb6b49617e59e0aefa808ac4760d22fca712782808681843b04b12e4489c26702b091a631e16ad0384fe8a6048147ddafa359d55d768b8b9cc8f010a9621846293820369b196649844d30489eeae0004643f5388b62809d32b80ba9734c60404c61b0065679faf79db0423f0f37c038ecb35781930e38047 0xdf04059ec609fe8016a8e00dc500abccfd7858866915a070a6d033f350a4d0ef3cdf0415c2ea53ffd4fc98f6b4710ac4a024b0e623cb3b06912e6708cd498136eb800cec5e1c201fe560a9d9807d0388353ddd00545a3145181444c72f2fe8e218354b2d0b04763d64b0035177e46098a3e1aa711fd0034530135010d0308796) (l 0x166d062ce35b156a0259310fd30619104155818926ac2314f5ad0149221ad2b40cb65310acfcdc66a4c1785b102c06760eceb800cdcc03e8030b1c40e269e9273fa2881a9e90d774c514600151e6fe0084bcadac18d8f594c828698702f007fb80fe983263631452f1e95a8006bc308545de6d03559182685621a258449320d5 0xd0579c315a5a583cb85146a9228019d08ac2b49481dac880962c015829846293845d0810b38d7364d423818212991f9e00039a2d5a5a5fb4a840041e146a92c84523455c15a03771d08ac4a404d5338c9617867090a580398462128a4f31870e8e42c3ad5d75b54121155d44321517453d63681e53faae06b2b4b26d2b4531e 0x12823ab341e91d0f717a01e951495e00813dc0a1b6ad5c027490c34cb7587f0a318d5004c822030a818860188cbaa009786a5eda1aa6eb00ddc221d5c0124689fa22c3a913095a2983a1158948516881530850265e0383d59c64b262d9c2429600e60910c33008a6b7a88559508c445320f1b04537606d0920c58248cae431a9 0xfd033b1a200310c55c03cc5009b84a30cc1b52c84505229884854a7a2e8fd0735c0184c62aa3595a5870b002eac50ce0da1459b5e4418b8d5240709463138c332c87954845052ba2884cff24886c1c085795c5f48c4953f76cd13a787f4374300c71b805b55a2e0034338032b8c5082a943143b87f09a5647370931900e21a74 0xfca333836a196018a5e61217621b06318001a92a0a292bce19ed2e8b3b9eea32d2a00177696ad0e4f10503c01851b38228019581ed574e70181c007dc315a192880d9ac258ca2ac0670abaab0a4cbae6abaab0acd2991ebf2c66118a4eba2886198a511f81081d87516bc21a86c6d4c6b9c0c577c38136bda5696ad14c70c578 0xd0c0b1c019588289a5284555314022c3f3ea095a129bb1d0fdb7ab709319543385f83196500c9c0ede62869a05912a46164c007e1931049c6281dbcae20c912a100b5ac9851009bd00b0063b40c5fc3af92b86eb30c0810627f9fcec0398462e78ce2f4ad7a50435f90b022a7e30d00c0f1e60623ac3f8ef0a3089e0a91061a 0x20a1b502cdd0cb29a8a632681318a004badc0195d2894c0401413dd5c375bb428e44006f096220fe7601cc22190094f9b1434d37a91850c8dea3813148212b8816064510200a30c5d6b5bd00b3e832cbba13a300f0e63268c513adc01959474a25300dce14020cadc05ba98a02c0c36d53a2cee1f5b342690518a5e8ad009b80 0x9c283b79bd52718a2b8a6240b05ad82c1010424614e0407fc4aa4c2886684d20a03431dc058e00cac4154a11551fb698a2a965317000459eadc20313568628e1a1bf832636594020d0c20ab80e01c2568629f806d420a098d92b6b351031b26886b9fdb2a8e116678c1385ab1d5388cafc33b94a01600c70c317af9106d923b8))
(n (l 0xc33915abcb3473d2310c424cf89ca7134006f75b0d094b28a139749db03056841701337c31ca9d6fc108862c348d327e0b8bb4c28b2a10c2312952e5d0891918d574fc601ce0055142dae6306364d18ad9a41434809cb81085e0385f810df57127029b98a44a9b67cc3050846392e12b409ac6a4c2883b001fafca3992843011 0x8cd40a5f5426d44707a4742920c4af8eb0fe3bc540111a67bead8002f3fcaf424495c56c2d813469820a2dffef4702a645de2e026154f7280cd608de4e8172cd57540b77dd06a2aa0ae226840b8a79908831cc0f7c0347216e5c6cffdb7cf796169665552829f813ae9440e23b80b042d8643f9d4073595306a237826519a8b0 0x8bbc440b44a90204181b1b8721b7a32481b1ab7ed7aea1820351800127852220e6b2a60d70308c1e57c000a816309717d835418080362548006081ce2203caf80015038763040952b7841203b1b74d5081a08503c1c029a23fa322aa64815f28403c491254882222f173f28ade10457dc125a984c8b2045c5f1d7c1319bceb52 0x6ab1a873f3601b5115824df56f23b1074b61a13f35472c30dcadf80c3404dcff64c482ff02070b1aa492de1278516551107360d456046a1c8a0689a16f7be01058a1362978276c5a392c4fd865a1ae340e958a01b2788d3394002f1557030b758388aef89fe0107c69b15cc8c8040b4073f3603b1764df0456091eb34ede4f2a 0x564906cdde815ce4c53a4da628b87fb64c762200087b3800c4b2a905550ee61a0c0a02829865666acd51241f94de01300801c9414d5bc5dc86429ca2006442c3af6394bbdd4900b802ec035d8292819e570023d0e4ca00a6172483f281557ba00bd04ed2e4cc8c1c2eb1314c03011298a2b74a99d2bcaaeaac8a27aab8aaeab0 0x6e6217008342d12107f13ba13bbaf17d01778585f883aaee8c0a2777b1a3e501db0287c11205884de314d2315d7ac4940eeef5506e70d5b78e9ba1884653f4d5815a2abe3cb9215102e2ec9c801acc15950240bad7b286b03fe2ab63452602fd17cae3c626e934a1556a82393624a0e0078098c804aec00f3cd8d6a4749b1aa3 0x8611806a7d0f808c17d53200013d078528a9a5082a2060a046076a2f284c5a0f708b52d039d94684438c40c0151755934130194030da164f21700d2d64a20e53007faac6ed877b724118770882c411950851eb40cd30014531714ab380539485641abe77103882005252c38516d41d18ab1822b9031696c240e0d8010118f192 0xf026b77c099dc20bdf59f2040e19260ef63b805a170132dd411260c12010024c022110065128198c4a12bc770165f0171cea9cb4ed42082218099881df0ac3015461514905c734ccf911a82438e97ac5c04c60881d86022b98181405f968455ace9a107e0655759e4f24e505c04c608a71cc11a96226420c0a4a586aa358c81d) (l 0xb11e29088c32c1414408c52700081b8ae25152337ad4ee1866d9588caa2e1f74c12ec498a1592629820b87dd47a8c3bb10f582c34cbe4a5b22a9a0e6c984804c51f02d31584430081d86042ad0acb1915f6455bd4ba62b999082e50670225804a04450bbc0893dcd692076186490c26545dac14110603aa646350bbe0186e350 0x20a2d934407180403116428029a23e4c0b3e48062978c86f1391f94b313257393f0c1e1d001775f150157700bb1dc4c01dfc5fa2f90b288e0c9b9283801e0269159899f0d93b8c031d5c021402c89f21d5574e709da60b60c0400d726001362ae680bb508701d4256030ca714a23082c01c3e08900809fef5657393b8d9c606c 0x2e33cdf5c9aa4820696a6c7cf1031d1764d86e9e3a929eaa0ee6017608eeb34655446cdc37383bb98675805dea88bb1026206b3973818aefbf4bcdc3f1a0710b90d88803f0647262628d5c15f87b234bc0bac34cd3fa155157b2602f94f5b749a50ec671818baa42c64dcd86183812440f013147e4b5e1dc6793d8a9380011f7 0x9b0ee83aa60513bbf1d0d5b0fc3a57c40a061ed089eaebec680a1f28682a5810038692356c7016152d422012b0517a6f31eae23670a51eac4ad2642d0b30d8081e543d000086a88b81db658a98a03e00a0a208cb8c23e4d2caf82d07f0f70361480582a02ac0009ea49886beaa0b9544c0081bb93782b9cf393d8fd225582725 0xba1a189800a7164c6c5441c0bb07e11c221e978d122cc13ffd2494021c02c022c6450a04aa8031d1c762202c8062548032858448070b233a06d01c36057239d1fdfeba160022854b5004ec145e9a2038b1d8f3196294521a9b38d510a005051023149f930022314d7d5717d9a5447d3e43aa36016ecc2c0aa09f106b398042e7 0x8ea2c154171bc250b282453d52402e2a01c0bb27211c22001003063d6625082d4910b8a801550ba5091fb9682713b47e3da6b9332004c4e5313dcae2969aae000a6500b20a5f9408e37440d0e0160742d33ab18d7283f44653741552068c40b0c60b517654468d21006d78083b986473c0b509c0290e01cf0b661b121ae41990 0xc6d535e21484b475d0dbb1ad660c1d776d27482a2064d7f0233fcf952124549b0500f2808f5215926677813833fd74770e52ae85726094b41d527caba7384ed30589c43867b8381a0a96cb09ad4823c20029c461964cfd9480a03af3828065b500ea96873a0b08919c01cd4ca34718a60410009fe076d4a1f0050512e3b0cc30 0x6a510464a6051ee04c8412d07f153422039a90070829900810627f8640dfe1eb34d9a5199c00dfc763a32bab1a970024b41f6e0a0442cd03b0df313d56310d410518cbe012af2a0d84200e0d054c46002b561332cc7a088e4886a000a2eaa5891dc24d8286b7b6243628217177527710b1b28baaac15b121b11a4ae2ddc5c962) (l 0xd971883bfa6943568aa0710b2b1c551064dfd41c00f1f34051ec190a90a000634285b34aa81e08aa5fa23109c0f140802680e14411833289c0201da81c1180b0647246455ec231157f7283b97c262b058442105331ee04c60c0304f240bfc020408394c4a1e4a00b930350297884a110c81bfc2adca91e89213210462272d407 0xca99888000b53ca7230e21a000049b228160641901c0dc92f63066008c40b2f448cf38680c04cc62b220314036c1ccc841077b1f5bdc098290c8c72b584c232c2ff02041ca600b866c7465635701a46072ad5e2213364c66f3dd408f92d07dbb8c540558442cc545121433128019a688b804e380b64425906a5f4a0634ae6ca 0x117fb92016a44b07105ca89391762cc13fc7e02422c99ec00da2337a34923bb92a00553785d87e2073657284316b939a11d05a80f26c494b8f1c5511b3712801810fd1be72160133217c40514014f8048c388680930016b0320041c904982d5e690c96b00210400130199d16544d039b62d79c340fe2a681930f56b0885e8308 0x18314d96230a230cb1ad4ac18d83b6a02ee47a72d1a34b31765440b5188071232aa27d49a100633fda63607011c1f80908d083108cafa94223a2d43a9f955752360c95d93575111003428b57bd92bb31c57ba920172722ec648eae9da56fc6c5a6b93131380503bf8700d8bdd034ad9374e314d28700d84ca2a95e71650c9bb7 0xf815d86114029d20a824aa05624771d752d1d54a4113e21dc4082c150cff5d9042ec308a0103b67c00cfef0cb2b20ea93b53e23c51c238b52133182d3e40d6b504e26633fd789150f28d817c199ee34c1168080052f32b80414a135f260735440a0a26061184433048c622e91b15db4692f4e5a3ae81c21ca0d4a00892b5208f 0xd0e294520f9a3c67111b2c461065933e01b8da25b8810ef9c574029fb182c2c29ce7121c0a8256f560e6e843169f32b88f14a32c46172771b38c0c4a06580563748cde0a0a2046190cd11f08bc632391b553b571021d8eaaea49f23614218ad4823c0a8cb118511865895b26021c3b12b050b1b54d7885212d134435bc362b8b 0xed865d221a80006b11099b26161cf426a38879a7311081e8498540455a251cd0583b9146bf66f438b0c8b103c26420c7a4784901e252e4f40e00a5e627bc0608a80048d5ef44d039b62d1d59358f8050510b358ca40cee23032333f2781846198aea25a810e91755778ac8a43c4574028801dc30aae7a0b12d3f61ce81c5084c 0x28f5245003d0846293a26b997c64c02097c88637ab279969142310f42012824a818f5804d31b94e231b0c1158f01421e8b53da808004057512d552c5e4073a20c6160ee5bd0735fb0a347161920334822a003be30605193388018c9320b0e622103d093000e604351ae6b0cd208aad5e599d5aa61501408c4cc67fb8c4a49683) (l 0xcffb8d2c8191033805151101c59ec03166454850052f12b00b006e2cc055b481bb14f6806711d06196098bbc72e12337a26b997c023c22191c54754c0af881bac5ea2210c672380281d65983096666609c012424d41729204bd45212ee5796e072400ed2a260e197b2a1e4136fd85882e0f5405c40d57c0ed025f6d01e22c8b3 0x74082a6604ec2a4f838bb883e1b23f5a900376598e5c46196c4a8508140bc80e0a4e02a8a719619827e511165e00b3015412c16017c4f5d022a01d8d51061d77d47ca198c1ec60200a0540c0f31b25c44e10283e0d128f42f203971847c1822a172a200bb00ec7a92861022b017c185ca8802eed2c5d45716a644e4ef0326050 0x14aa2123262d018b8048b23d8010b3818a90a06e412504d4f3b5033a14873a070c5aa66151e65c4f00d900dddc6ce072e230cb6bd5895d4c7c16607a8281405103308c52744d732f8298cce022846d7ab12a173831712d40a55c880bce178abd64d7ab12ac98cee04ed640c801962a5e00eb38b3d80120666478d521405cda7d 0x46246091cd506152a0542b25a1cea48479254b53851a08e3328091804a91c505215c14c02392b254e6c61504ac01b99c3cc76bf017127c0a02883e0b303d6e31cc0dd8509fac72e230cb8495ce4c1460619a261197c74ac8057607fc2ceee448c81edb168ac38505e0122c8b3dc95ce4e064543d801072c0d4b9aa4280018a5e 0x43ab21028200c000278a394098112508440c8ef2d64864c35a4018241955abc020cde1120c0a1482ce138cd1cf48c323aaec8f514a84501b1ca41c8f1c50842260c28042904181440c223a2a287290738a4ee88402eb8d1034c8d73084b0dde26405d4843983ab588990320007e1c5067792d487df233473c024180854f5384c 0x474a85102884f40021e9073f2e540200d830ac0028f0dc793ca0cf44420002a60a01b517901ce88401a2004423b2f1483999a2100108832a4181429081c2719c780d9c50840007e07161906e2c40f0211325874d60caad5e2307c0287281306e034b27a80041e836032aaf3958b39e98e50a35a064b582821200100314bfbe6b 0x7b401d534d032002f268807014744088c47851e91e1f541b2547c0f8543283639400200b370723c40087a086f2800f06069ef892ac051432be15f01403b5926a740228d77040faa469446877aa63baabaf59609ef7ad944a031750caf855e7f00d5447276b9500803641c8f043a54d231dd4067da00e2954048a5401269f2c11 0x1308f40261523b4246ca2da338fde242b3a467b62a013a82bd8465d15f7e717c408f6730ac7ab2ef320e0e1e67b3a2c04839249e9245f6d0606c040d42d239ed00796230c8f2b2103c18e67c483a02e35a01f18565b1565658288581c8bcc7a107071b20600498c133c0808a1e80b8d1e00398077554ed012c8aa51e867704dc) (l 0xa0335bf87ccd2d02c104759758b400ac68efb46ed006f19fcd38bbc7324f300ac07d44304a0611884823d29f8409b11dad3e0c88acb8ac986bbb0002fb0ab450aca2e8ab0badb66c890c860260d3c4c23594e0a80ab0ba1d290e40afca1834f12694012069d3e5c288fc1b2b4246101a51da04f6e1aebf12aeb0c4e4814e0175 0xcb27c869009b68c30414802d1b28b0c2282e9502a6466033a0c0d8d4163477cdae931688c0ba228041861fc540a984a2878b09c8294660b2d0d24588c0100beb065f61293e009b76d5630e54c215899847686141e1db31a7409c0c8034090ec4003c08ac1d29b8a7346a281d0b4b964fa9b662a892f1b7611ec011b6200a88af 0x4b64e63715aca3b13ae6c0a392d0340930524985909c5183705a220a33065e07066e5426360dcb3a04fa8d2d154a3102c5a2e5e04c55486090ad39bf4611980c28ac4481460b43c808aa6d60443be3b4568db309d4d3a04c6bf83b18d9f2b3e2b360790d5b9dd28c4610d21af60136183761b5ed1b28806f8d85c2e05b211602 0x77e01642f2011028a3c05e962c72c1a9b764e831fd93deb0cc67704b28b022348220104866706a8cb04ffae1a0d89472c085d74b360004120c6244d14851907ac3d154031c32544d14721a0791c094b23808609baf8518882da1dca1cc46fd011a88cde348c06724e42d1df08d40380c324130ffa90644615b43fac4a20b0216 0xc1041cd1044605a4e6030ad5886f04def041480267c1412d880628c168012753b41cc8c0fe91044ea01142004fdc4630061471e03c78000144ab9b9e601a9b534cb2084338270247030c46768d94421c784880229cc2f53983532441618520000b22002cbca58d8311af1f016c2701d3d4320592d8859015b4591f83181b7c8d 0xc6e2b59e612bb28806f008433890033c1048586c6e1fbe49c227955af7ad33460080c05702c111ecbc10520083d606a1411a68ebbc64984ea0198502412ce617a488852e40791814ad98a466c9d159609c202717f1ab4362d243e24361dec0c616c067d2ac0273cd69dba1ebef320e0e1a47d51b85b302055dc08ad78c64032c 0x1d2ac35552c48c04540a3397b031821a46bfa8b16dd21545b1221a08fc2380bd138f293e0d780b2bf881273065d8c5af3ca417a4887e2fc18c0115029ab438ecd04b022e777a22b6e24768d6b16dd21542e4dd1033443eb2c13def58cee11558d5a45d4308d55df215913827159c4ed73a013de0eb7ac581aeeab05816cdeb9c 0x60c20a15c940aecc358006266c6e8361d072480308c66b4edd420367ce03a585d7026030a330c6e59808fcc1041cd1303a03920e96c6158dc1501d3184571c3130941c8dc24c7b8fe002a8a290602450e50a454804a348a42662d02ad0e794fd45ad2141542b862b7e2b764988d26ad22ea185df2bcc5644e2b389dae740b0c) (l 0x3ca648550e155945d2a04b5c6651ac28d4486d18caab84e03e8033de6f891421e8bac901f401808aacc84728c981a59f85654b59b4a4617450103afa705701951f40c7d020208a3e09f6a14ace60cb9740e91184194e61d248803019fce815ef33559501d81afe1eec48019e0100d2340a011356bd818c46b58b8551668e01e6 0x49a64572c80efe34480fa00c7681e2c612c2d0d8f04ce805d62400cf008dc3b811044064a6b10c094a921d4061f4498482b39d104440c2b500d02a12196361700186328291b5e7cbc08c00208036180832dc7adc83a0ca8542d86990dc2419f0b653e8031da078b3e6fe0102a2a380b40ab34d0e710c2201947301261528c503 0x8b0f039ae8778dc062d424400403249364a1b580a5510f09f531ca9d72cdf8db162266a1b430a24009b4eb66150a5c066910f34b40b3b8193f24220fe0e6861a310fd2118a4ef98c64a000586018466021cc62d40e319c0a8230ca0cfcbbc90202cc7af30366219a61b1b871100002d5717dc308ac4885728130e4034b15cf12 0xfc2d03403d126116a5a148cc81e1c602643121d1002078488423855d34219f68033e364cb0230d0c4f8d4dc1b06306e1dc9d9078248041208d6ba162dc3778dc2447440cd0ef0c804a7cc630c1552b578a42201b248b5f093c6c12718452834b04c729520e4090008995c912ab021b2630d7c68624dc318370ee1460311acc35 0x15d5418a7b0751f02000a29ac134318dc3b8256192806896b96c91aa7716254824354b4520d2264bd982f0aa24802921083fd90888f10027cb6095358268630cd0780c5562d123160e46e3184220c25c81fc2445451808104e7f964178c0066024e5a116b3238c498da00e5f1ac2d40e9075e730adfc4e606e1dc04805821849 0x3c0f400d20962477252c2232ab2c95304d135d874d7d10800bc81401c58be6118c61a2865f543d23c020fcb5cda0259306e34cc2a2a63d747a2000a3a20bc80e2c400047b40d30ce605a9c62c97491ea418388f0b129a0642ba617b604d0dc00b848e55017a10d479a86529086d348b6611e81c1c8028f9641866a3c2c4a6819 0xc8296131681a01e89308b52d33238c2901e0481c8008418e69a0046e19ee156433ed000c1ab90c40b6e9a02e81c1c808179bf008864200a5bf00c8b10335002340437ca5d20962477042cb219d5632cd5326be884005e40a00e063e09fd874d6110365439d220934db2f924545746333233a9f81c586478920a19172d62374a 0x415d4dc018630c34372f4078f303111aca3910192d4d6618061186ca09b8e7391d388c13427edde3703f854216d6e06910c293350da240d3a04f664b80cd084249364a1b5dca31d31c07154e972f7e02bf4d5f2cd90db092f34b859346860065ccc06620b598ca07112452f1b97a0ee4258e64a044087e72463f8af40e462612) (l 0x838f0370b660400907a2a981122148441c0217cc17ac290264e1f06bc0594e60cb9a6198062979d05a9f5013f4cb58cb3508661249aa1de498000d4604ba526088c089100229878f18cef86e2c042f41e0aeb9742c08c354321883627642dacc82ba008041214d7370c60dcbd01986ca67ba35c8800c5e4b16ba16042daa1966 0x3c006004db00e248c340240aa1480ab15099f4484925e3d20b493042d96622142190515d811854a208824e6577cb0230d2d8471ee27680330a5fea20e3c0dc0096c48831112c19f04ca35f801949b2bb6057e90c17d85fe89ac097920a803ab306c8710f345b06af02154708f82002f205031acb020e9e3881aa5b10319554b0 0xd4a5a0050070804a4975f8907830d2b02c70d6b492a3e280f884f2b008aa714516113c3b2998d91483666aa19d62e8ae4a03e25606c163e280661411b22bbef32f308c035a1d92c301b7e3e002365d8ea08b66e7e7c02cf0e84150bc5b147020014b402903d547a179028038401a248496508865084aab04aba15ca5a128a072 0x1cd35ca6924daa9054d21aa90538a5891a480ac5719d54122c2b5c0d6d04a64b9082f10555d136020b3b844c6b1be054d60104b86076c0a038a0934a22a479440c0ddf4a3e3ccf10d90b411ca8f40a0f35014f0b3715047410a95fd601ae63a233392655b20e595e7130beba6f17c2a194578c0aec33abccae4293e22806d7 0x30f82cd330a88e7c768be7f5c5ce4d68d25001e5d8f29ab0b370022f8018a711a1ce1981452947a2714cff179028688982081798a45c8070806e71964198d479c4816c3c981d5c9629ec1dd9a49c4f06b670515ef412a1a11eaba0357218a420bc4d8ee12acaf586afa52d6240e1cc1c802979a26a50ee0a42f82f20507c00e1 0x36454d0ec84e1c82bf6a0b68caa018e57a70d485b70e57dcb610338879a7715d01c300a82caa36466039a10cb2202c4a9052724354b41b469095d0743b838863af8022a57dd92c5e26c08c03265c0cf520a9a4e97460d6d04a909f027153048d25e22714c9663a4150bc2a80e14878801dcf35ad622a18c6cf9184366cdc795f 0xc98c2d06158da70debbc0a49e4e283a18b03a7c02cf0de8223863d91ea4f46df800a438f849a50082a661410a94d90740f85cc1c03be31265d03471cbe1f0033c6cb822db1d4dcfc7086cf8b5db86b76230bc019a8f35a52335290f00a9a54fc7658c3c0044f284553cb01b5755ba41515ff3f5972f0d2d291e687c36ca0e148 0xa5a29054d0da3725cb4798a4153538a43552096240561cac0d208f6692ac0e27820b035b412be05212ba3b8715d92d055fd6076c5e51cb40091f059a661503d44cb8f81883810a66feac058c5636580a20c02c13310da86d97174a021941e6d8fa1bd5a0c2b289ddac7c065a37ef3223075db2330880a021958ba0f36c7d7c06) (l 0x8e5a0c2b00d35c929e60adb43404ae06be1d02f0e3871455a2014d0e39aae238bf47a3e00503d47709c58bbc3ace424ebe25041d081bb8a09f12ba300869191cf93d505843b1f0b98c41c09c68caa08602ed47a6390cb6cb6a042ed6aeb825e629088c7c267100b30a857219d3cc13b7f9629f89581b6508b8aa90486a58949c 0x7b08e8513350082708e3ea5c2804da2e99c5b00b05a062d800979d06c24f2a32bea4749cb3ca1a0257470a3c5bb22ac1af8300bc28b2a50e85cc1af97347871a1c46106582db8817a0b314c1ac99fb89de1184872b22907f1035721885e51cb4185601a6b2715c5705765010ca0f3eb510da881de01d5591483f881ab90c42f2 0x723a34a1485c7438fea2e7512060340eb0c9c6593a34592e742022af3c16802cb313dd194719646e9d1b5e8cb55105c5f516a0b04cc67f4693e711b8bf720cd4a111657817390b869238f0300d4b99c7342fa95101c4f987599eea5a049ec00999003870a91014500538cb109a6b37928567205c68d2508a050784e2fe05c339 0x181880308c3828029de73252ab78bbe5512184522c65fa0a55637419f60eeefcb5b1d62064e8a882c0d77618211483714b5f523a65028b4691c711a200c8040310060187050053b4e24a359201705c5f523a0265a6644f52968220100d401c65c3828029d870251285c9202e2fa91d00206a9689eaa89f501e6503a8370527a7 0x5dc850833a68d1aa9174d5ac000976b04e633922eb1f58001e72580bb1710c7a985cb9119625380884c0c5798a68df8ac8620121c2a4281a129955ac6342aac1d1d4160dd3002cc148dd3ea0b05a9f96b62061aa9174d5a1592d40780c2ccc060ce88a346b00008bcc02a4789ef0177201305a28b46944000b38d1044629008b 0xc614a3a83705222eb1f46720b9ec288706a10294010315e627bc543d9030b22e66d7a062145d63e8ce4172e422e9ab46aa19d346818580022ed609cd09895f798ac8c158191517304852b832c8170122e25a833fa203d8598188428e7a34a2300c9a7018390090e1521403e82928c6599fe5f0534ce275253a99a815de0004c0 0x5e6646005d8b88cb481ee4a955419505c40f3330185194000a8762542dc8e4b0f3e0d169a119c86d58185802185f1a38c0d48800c5798a4f60370720121c14014944ee4658660b4016b1de031905a8c40d80780c2558dd058047ea03c008cee583cb6083cf0c15c1d0aa99832710058374c00b305209ff0177220b4016516b19 0x683142314c02195cf24ab5155200ab1c6c0616542305c273019318a9ef0c642aad501701842e2ca80985ab3310d52025e0104b748a9ee2f78632018331cb72dc4545cd2dced8aca96b6e8affa07b8614058aa82e03085c45c172204ca80f29182f939832e011c0095484d383cb6851914281118456201f04aa503d6449cc065a))
(n (l 0x707cd012150c2287892394d8aac1a4153f009a59c8bcc5227c3cc02f2a5d16118a61ea0c8c5638ebf095cb383dd436bc1e6d8fa241f02055b53b256af54b6c21c0c037a24d080943390a0312046290be02442c16c5560d21d12b1442b80078b1383a475a30b410a231623161f22c6fd428e586cdba2c2ec25139b9609f1a32c2 0x485034f10c04c984ab1161742c5e07907473f470fcd6439a866d382ab4e04390fbb08f63a55040b766428818027202fb52858ac16aca911d062b112c9af049b2023717cb2533fc720910c3d429945e2002a18bf93a8380526067203ddb47f1395060139e9485126b6c280c4910a32100235629b576e126c3c1f000320b265c30 0xa95595210134a84e475a90e166e3940d20a89f1407c408f616ee583b5d0410b0f1152a78560c4851661030426a9f2586884197fa1c0273331b4e0755602990f876b80bf754e01b5ef851aa893d9208150747026f209bf808320b41900b18b35b66037abae35dcd9b9a5de6290f35cc19f8d50aea3a0daf05964581d002d3e060 0xd7422a79d5a69536683013c0f0eca9902e68d1ab0a3a40ced28120165c7ddc72863d859b10b1010453e005bb5a800690788a953c15df9f145a08f616ecfc4132a65b3585405f7803ab4d2a6cd060c8113c561474819df344a01e1c48039bbd05422167c1999c1420208f3882654602d0b19839ba84429a79d5a8e9120165c199 0x304f126dc3a52c01cc6055891052e0b92d05a209152c13e0602c868e97f4aae08732b08b1f8b1d940560d104f36c2c050e1e10c2e8942ec26c3c05166dba0409945a4e6d8ae69b50c210590ca4d72030b2a3e42402176ba2018021478312184418191f0114f80162cfe660c2a4c82d606241c0319609f213546dcb1b85236cc6 0x3cb278b25b3958006d583e4c723e43686d993340d21b6ea2d047b2c8e24d14ca425629dc642a9e0044042f1a549b1ca4e4a1b6ed097341cb5818909340d250011ef485606c503a8d2ce3369c34183cfa707baa1b4482206542912a6e131c272f314809bc798d3b5c514a91340b3b85f01ac23a6ba8b2c95c5705f73902a19690 0x6ae8b2d8c757d22791574f0121e20c0370c61143c48d2a30ca953c03aca2c02cb306b5cc7438be1140b9ab10cbe0a77a0ee004b2f90054b3506beb8945a2caea784f0021e21d0b99c71568705e34a8a650e29ab40b735075a2008c6dd83c991e03a86df8b29881d8afb207720a1b7e4310dbb079323c8ab439d521cf42469271 0xd446f067c42798c80aa59ac0e6d0d2013635ec9f0306660332a11428001806a0bee7205432d2063a00d45a28c2a9b409add52d6120bbaa5166721c18c2334903d3470a8b5ac204de2cc6431165f0d3b4794d6041cb1ae66dfe42a9e025a542029082709e738179893d245323cd362e291372939280d452a63896208c6a2d0dc7) (l 0xd5630a0d4e0f46a112588b2463abe90808c26241394f16a55ba0a85322ce62cde30368160128b0ea686153e6928b24962a2d03d31a4a384c33842718e9985100c002cdbb02a18450f1256040e1854f909d3cd20d8a713e5846a86e58644a326af122861513e6ec3c0b18078354dc521e6110cb558862cf8257336bc625f0532d 0x965a1c87036538c601b4e5a0c8c04ad0159cfdc43801e00c28c8a63882318553692c488229531c1b8e2cfe08c68f1441fc9663a1cb0d95244870a653568177a01ac6e5864474a32d28c9c93560becb3d90e0244f9b222006ca30002d6308ccff10ce30496777ee8059ab741521859f0110ca7c50d42c914430f260a9f2086696 0x7af1b43e000c9c2e0010290f3008840a520011e660332a11400cf31480202208bc5a2da414255896a48baee65c1735c96d0b95b70200b8654b4111400ce220c278611432b155e8861e4dd8b19643c04632a11400c026df8dcf2dcb705c01e2e4b681e9c1e8c519182c8450231d7c224606e788a2dc45557210c50e762e480f56 0x8daf691048d64a32f4076b5a59ac03d0b2a767468104048583c491118ca8398a6862e448c3228019441053096e80d83a9371b860403d4c1542d0c46e1810b4783218e81746702202c20a1ce120130394c05e993fe96e1658f48e80b8840524758a80730c51e03f8dc06451eb28c0d52fd45658b2dfe44d2fc0c40c50f1eba0c5 0x303d007b16fe2d366d0401701a60b2a21e000935a9d2b591a18ff95a4067654db62b69f424ca1aafa07a0001278ca1b556a45a5cd7a80c80485966118f59a6dcf82412532155b5b994c68158635a9280414c656610d83380a403e80605a4dcb1b60240ec6054e04cd207a067ec88220c2033c9403e58f230d4ba2acae0f52061 0xc541653317743e80c1e7f97bcba0038816007e447d7dd6f198eac3f99810320e0ad00480d582ea2026419532d4c545969d0307b743e85f9ed002d60d347a18e1f448830a65298a8b2fdf420a4482ea355dce15243c2403e83057cce58db0424b863836aab6b731a2e7d1f40e2005b6033b5a4ed51c40d5340063e56d7e449977 0x23dd87813623beb9b059310d20368c892c511f1d95c267f88de6d7819ec906d41f534540653a8b900e6e650233585346798a406541d508904c0007100fdac4ce5a39634ef8a916d568b49302334201f4772be80f0f1950096e2b481b183263293a19cc81462bb0033b231ee053dc095a090a1069568f0587f2c375039e448131 0x6e5c325b961e5c5c2405aa510c14d281e04d8180a2f4f8c15cdb46448be2c5632ce12d4856d8be32e28c1a7efad02f30d0302648aca12b683d58f550f2bfd6d01cc9358cd34014ac5a522d3e6c500b30b83310170e54dd420753366ed6c212855aab748df86a70604f93e16028592288643c3c8b9478a1c7eb160865d5846941) (l 0xef14348b30f4eef119c2710d25a92e6592200a080346fd52114870a1447e1a113b307601ddfbaab5250add6ec9f0a167916a501c82a3c47163a18e07ca7a53ca6cd49885324cb2c06793a1f8e5a9c96a8b05a8c562ec123c9091f39c43a98e0e80f92742cb3ad60299a86927236dc4057609e286790862501794f1233c09b3a3 0x7060c76520fe86471000126b53a38331375826996bd06423959d4d0fb683a17f016493013f30c032cc1971201b7c0c2fc03532d41617f01649301352754701d972201ea736966d7660da0c5e388c348009bb260104819fea9d4cd300fd11738c467c1159836b0a53265c1b41eaa1e43b2a063d6b19a61e8c202dc17036b48189 0x38e0110e80b899a2a042d3701d9462f980c444160434f3304d0eff05146030c308c13718c83011d03de43566701c41906e99f8049b0f66dc50faa1ebcfea0116903b3a3341aa388c600f4200001260cfc8823f86d1121e9c0984428dff4b71d63229ac74c8c54596ae226891bf018af90f819b5af016075b62ba68c8a30031b 0x87061c40509606e97b6b2158d21e02c225942c9cc30581fb608210260ecab11af4191162a71e14d5e8a05d7443cc185339718465d7472e618d062c225ef2099d003200007102e8ce02c089810baf987bcba00640710d582e8ce02c0887940b343a1f502ddc8841b61a7d61d3581fb1d9402049b34ca27b388e789000c52f1d95 0x38638c428e168178782b881cade9b8be6950b580a19e4218167d08e8d12c1a390a84130a34475235809df680f42ca2185aac375d54ae8ca2f7cc62c0a0a4d90799c4cf790bcf11e44a0366c9226e3c53447d9310db41c7912065c5c4a828408044bc893b06eb80f56978e20784e313423be2a09c9941666a667004033f21680a 0xb2dfe44d0324f9619a0e10002b11c4f68c403cbb661588e2088e610931d94862bce211af4190684790a3d9ae030c24059e5fecb3368517c259a667bbf48d122c049b20e24c23580990c03d0b29600e7910600b4f70676a6a1009369031d220157664a80d1ac63852256fe044b9203d3e44bd7733a9256972026c4242344a3e7 0x8b598b578326203157b83d1b80fa2d88422930c52f03f6126dd40e64a231561d458eca8961d9c1aab4919a388c600f420019f91048728a4a498003153587f93e86c90c4d34d4af7d02097e031f031bf9886ff75fb83d1b80fac326203e8b62108a7e665c6a80b2f45ba80fda90adb39fcb0dd40901d956af00c8213204ccc50d 0xe8a6803566723148184830c031d956af34ece09014bd6202018674409971aa1f45f0a31bf4351df906356908c76abb940ba4550307d00c6c07a78d7c740fa12316c41dad1c0c36dbc1352484ea5214931d95033080635fc192060352c093b33c8b80b2611582939b418b2cb4e90d03e58f26385623c84104c51f4308ea66d124) (l 0x6854c730c1026064588e51f8478039d10aa3059064a103b0c765265f03149e3358534688b80846d446f1e02c2c6912cb21478a4c16d0730c16186d714c10224130765f491267d70b20891c97144a322561fa48765e8b34c9007af3fa92300fcb30c864728fc0f3a39634059810baf98000768030d340d1c190175f301604cc09 0x6d108142c5098ef0cf41828075a5619546492063b2846141661954541eb0f47aa34c935a9c325ac049060209842781b465adc01a36a67a73161b040983b2ac48f0190185728fc08304808c0d5368c0e7442a88da84629381c1485020361a228260eca49e1e8230a0b30c8a0b6854c00e164750435089d6a000931194b30cdfeb 0xa174d8c103f81756a81533680e6237c667aa58500068c22119a68f280412e107942253515fc54c445128728fe1823985890320c8f96fc3f6407182c94206100aa6d0e8809fb9833d3040893f80c8e51f800840c0e1544755b2233c66b0ab0c6368c12118f0a01075421534d41952603fefbe047036d00100a3262569997bb0e7 0x948f64c436d009da0399e669844339805619fe000935a9c23188a60211284ca6c2c0c8325b5a14ae0878214518d0ba6c6081fc002300a8b5d90b7f89256fea5585d67aae6000042499a602032f10914d6580140cb90020458a6a20f9800854c807443cc3211807301a6117483ea11a9aab002819720041b1f7c06d553e888a31 0x6098a3e193f2486094586b8a20001fa06f99e6318faa237887134097c62265d77454940eb145201d235816936ce5801ac8c130082443730c11fc1759e6196a1b407308820d8d021d1221eac2d26d801a04c020836e17448157582417526ca4c23d009974db06ca2187902cf458db33a17456554096b047e1e40c10217063135c 0x89643c31a4e63214c12f85f22f6d745a2c0c8a6a6e93f0e89718449fc7a2883338021037cc801e6318faa982c690f016112c982f215edae88b8af49745861b730112608fe0bae430c8dd27e0418087f94342cb2681927cb81908401041a9a9c85d98709701e45497389850f0900e90c142d26d9cb18e0862112b4e1b6800d64 0x801fc7202577e8a1ab4250f0551089ed182d026cd20a16c716c31d46b50f0425334af84186c6c78225f22e807706adfc19c0581b2844649358040d3e3015358480b3c86510b6e1d45d9c04ff3320c0600884c03730f5334c46712019009481819f61be64028c60192422418c84aa14a9b6b200c14d122d7ecb94a2c38751658b 0x600ce0dd30f02d9e4294dc0f66319b8a0f5e21d6ce0087c0cdad781d6d8ae9a02c6451807fd74c96e2b89ac18a9c218a8281b8c5964d2fc21490ef2d966eb04dd2c1bd0993f500b2065d26364da07b33500c960880994609b9c606a6d0cd0e82168620308130176852e40a802214685a188852e40110ce0b975f4068e0580b0d) (l 0x465c6a5020816606af5409b488ea6815a3fa218aa92b54c0d76cbfa1a698a4cda821528cb8d4a0412fc06377aaf708ea680d60c545968116964e86622da66c96e834d1249bac5a47d6216c7ff3d1b8168f06b6186e2d5016126d12c00d920289c8347d031f76891886ea1c36d1b401300fc244628e372535030c736692129914 0x5ad8f0f1950096e2b481b1b205d8019d9182cb10508ae51ee05a3fe442d26802279dc058030671913ed3e447d7ba0925b80d348628b49a018abdf4d63dc6e06a9ed0d357aac0d165dbaa9465c058d4acb96ea063e041024ee1a6683a3abfa5a4169568437c4474096d7364b741a89022fcdc07d6a92861e216cf412082176ca9 0xa4aaed01a38061a68163f82eb05169ac5a4d00ce59cb4809ad04625ac5a43c0115802082875364832787860284153964621d4d92bf022b9a895251e1e32a012dc569134ec02026014640bee0435c7878ca804b715a40d8c9d3205d8019d918f707ebcc09cb569064f0828034021e0aa2639ba0d444d0b2c8c033bc8103634c48 0x95025aca2482946aca2e95025acda036a5511a4132827e13ab26520eac4b78ccd46b4850b0a68d14175974558067e34ef81b242f63168081175b382a0b3c68f708adfc2a2b901808a2dc7f303d51060000324cd30086404126421529b8a67a7f01b2874a4c0a2551924192134453f8a99b4046fe41ad240c09441c66021614d1 0x6bc2dce545086893f2dc6a1d1a08b6f81657f036985824c008308d8810b83189ae4c9ec62d0100006d001e6034c422938d242f53856b84e02e887a55801eb5026d842008c044e2952a40369410b952042ea3593d487f4693086272a298553805d46b228b2db638cf0062b3d48863b0559b6092184ca4942966621629bcaaca2e 0x4317da5065707ab46c475da80069f3085224136e3ccc4ad2ba8da049986003301a696a8e601b508e06d2fc2149e85ea126027e0930d126988ce311c9442d540d6431538d7f20c69a00745b965c41920816903130304082a0945f6b7492f224e28435fa04707cc5a35040a58a79a8860a7128264e21076e831586c582f4672f29 0xd1c848b09847523588205d42ca5c955881354df2284ab90b810c1ced04b036402dbbcc522043cc5859c900229100be244534b962300a26c21929c8bd6a0cbb00ebe419020816f43d1247608321099480ff55819eb50850645d2b84e038fc3a59d24d45bbc344d9f0fa030408900575d8c5a02410004b7598a597114500b08481 0x43c18a13050d151df2e16d01e13801961c2875300825337133fc2273283c89b40aacfd31b431a10d7018b0604da0ca6f693f4c6d6c667b9dcf7543a88240d15ef35920838c8c1d4ad2cd60ba85953b2dc080ca85c073b680f0134082ca93801561c4402f8994bd4031182523690cd4e551aa6eb1eda0e507b7030ae11a2068f) (l 0xa6431335088a563890dd4e9504be1750bc67d4e00f6eae0d4201466c9d62992885521b2a858067900210a010880522a4539f07986543790d55506c7aa006501770e2760801755a583081e138870a16cfc02098d90170c2d4905cd5002ec184202dc0a6b80baa76080209b428b18b9d82ea1016960c2d50a43f8623060041cb1a 0xd510da9410b806fb5002f1a854436a1ac0146203791a3c51707c90223a94f0b6809a27c569b26f54704ef9c0100521e77100d929aa88472c10e54eb54b5774500c1501411886d42dee1bb695d6b95163ba0bc500d8aa20c41066d46890c48b79803b9100ddb507572fb4f16a1886da0f243c245115eac20800219361c8c035c8 0x17a9a0f913c6391f24273850b50d28498a8e1e4219c57618a2fa2004f41f73d29e5505b349d2ae760a1a43a9335272278a1cb6bb62c33c84321e545a509313948f026c1ab111e9310970dcb181763523e8321bc04014477cb343bc200a43cc436d17900c3d45f0534d94cf714b4403f20b27421d29d8a7523c510c50fba734c8 0x487513c4cd2867908643c4a12627291e04d895a2c9406a70101bd206b0a45b9ae46cd4f4a7952da965a7498bd4d07ca82c723e250931484a38c71a249b31e4c402372e1b97ce09e286790860a2e227d87516e2b835be8b408302b4498e26cc79310909ce143218b90135b739c101a2036c70d62569b353d29e54b6a597414e93 0x6805edc350c861e4878098e73820347526c078a0cc089103e4dccf0042972027161b03448b42208713105011f3ba3600f6e44157262cd95cd05e250a3811f8e84415722c367413ba23c5003d6c934b996fb0bc4a09b15f715773e36c13c50b50f233c84321e059fb60860e83c0356223cf4a795416cd274ab9d8296d4b86e5c3 0xbc4a0a1d1ce2b045c82c861e4878098e60208671eb40e83f80017b1889f0d089da13b30769d04346200ee1890086ce9e250ab90e23c90f02148815ef5cd13875266a4e50d3b051f24255c78b9e94f28b2db35414e9570b7f9ca526217763f5f9c587516846ffa4d9aab944055da3c051436a2f1c5fa78941360e5848b13c50b3 0x9310a380950c8660ab7300df69e2c55f83ddadc170043701a8f93819f4028c2f1a854436a646a0453c1b03e4dcc214b9013a31170355c6c11605e250cd1715d10da95ca2a51686c18ea6210e21bbea380904d650c91402011f2190f05172e0086cfd70294f28c5571b02504b51649b158f213bc231f140360ee95728c51629e0 0xbb24050c2043c3c8430915c9ee6f2290f310db40c000d365145c7ad970709fb1790e2440e6aa38c40b40bc579ca55160860059f41ded731781eed91ab70780330224083cefe000596741c947c9b9e90c50b911014aa880afb08517000376d013147e2b42d3f20b294a53593c1724340bfe2a56c6356020c26464321e059e1168) (l 0xbecc20742e1610ce00ce6e7c5303deae0de763a803380402ca61053419a2148f6cc6252d2b084a02f0c202ca833445729b034486f1a886d43081d2eadc3f0c1c56c406e1b1d454a1bbe4d90e29bd6688560a62778de3572a883104d90e2cd1510ab95ca6cc6252d28bc611cd12809cf15aaeb1682bec3d45f000ddd58a687387 0x101660065700465068ea6d19e7818a4708080bfc0231ec7cdfc01bd62e1e171e05b60162cafc86b0031f2034d832354436a0deb7c000b113c6070e82cafc86b0165419a2148f9e16e0b83e4529773ccd3928f008779e46da042b054098ac181756da0521e69b28a6018de763a803383a18414f9a280ee91f1b0646a88170da81 0x2185a9280bd50170ce6009c9 0 0 0 0 0) z))
open T8 in private def allData : T8 := n ad0 z z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem replay_checked :
    (checkRange allData 55 0 (BR.at allData 0 0) = true) ∧
    (checkRange allData 36 55 (BR.at allData 28 431) = true) ∧
    (checkRange allData 42 91 (BR.at allData 56 516) = true) ∧
    (checkRange allData 35 133 (BR.at allData 84 362) = true) ∧
    (checkRange allData 33 168 (BR.at allData 111 758) = true) ∧
    (checkRange allData 45 201 (BR.at allData 140 182) = true) ∧
    (checkRange allData 29 246 (BR.at allData 168 743) = true) ∧
    (checkRange allData 35 275 (BR.at allData 192 982) = true) ∧
    (checkRange allData 30 310 (BR.at allData 218 349) = true) ∧
    (checkRange allData 42 340 (BR.at allData 247 559) = true) ∧
    (checkRange allData 27 382 (BR.at allData 273 285) = true) ∧
    (checkRange allData 28 409 (BR.at allData 301 307) = true) ∧
    (checkRange allData 30 437 (BR.at allData 330 326) = true) ∧
    (checkRange allData 44 467 (BR.at allData 358 793) = true) ∧
    (checkRange allData 39 511 (BR.at allData 384 909) = true) ∧
    (checkRange allData 39 550 (BR.at allData 412 631) = true) ∧
    (checkRange allData 53 589 (BR.at allData 436 518) = true) ∧
    (checkRange allData 27 642 (BR.at allData 462 742) = true) ∧
    (checkRange allData 1 669 (BR.at allData 490 77) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 55 0 0 0 h replay_checked.1
  have h := step 36 55 28 431 h replay_checked.2.1
  have h := step 42 91 56 516 h replay_checked.2.2.1
  have h := step 35 133 84 362 h replay_checked.2.2.2.1
  have h := step 33 168 111 758 h replay_checked.2.2.2.2.1
  have h := step 45 201 140 182 h replay_checked.2.2.2.2.2.1
  have h := step 29 246 168 743 h replay_checked.2.2.2.2.2.2.1
  have h := step 35 275 192 982 h replay_checked.2.2.2.2.2.2.2.1
  have h := step 30 310 218 349 h replay_checked.2.2.2.2.2.2.2.2.1
  have h := step 42 340 247 559 h replay_checked.2.2.2.2.2.2.2.2.2.1
  have h := step 27 382 273 285 h replay_checked.2.2.2.2.2.2.2.2.2.2.1
  have h := step 28 409 301 307 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 30 437 330 326 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 44 467 358 793 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 39 511 384 909 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 39 550 412 631 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 53 589 436 518 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 27 642 462 742 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := step 1 669 490 77 h replay_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlast := h 669 (by omega)
  have hzero : multiLits.get 9 669 = 0 := by decide +kernel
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


end OMA.E107H2R1H2R1H3

open OMA.E107H2R1H2R1H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3]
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
