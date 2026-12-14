import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107CH4R1H4R1H1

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
  g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false ∧ g 6 9 10 = false ∧ g 8 9 10 = false ∧ g 6 7 10 = false ∧ g 5 6 7 = false ∧ g 3 4 5 = true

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
private def origPacked : T8 := (n (n (l 0x4abbe5ca68b9faa2f64ba56967ebb3516452367eaf797dab9c048d2bd0514235f6ae327facdea7eb37a9fabde576b1a10645129faaf357ead9c9f6a2f15cab6892e95e64ba5895f6b26d7eab9d9feaf7a7fa9de9faa6f445adef5fab2760541239faa7367da9bc 0x9faa3365da68c49d14d9294738abf2f7aafbcde00492bd9facde9fea37a4ca56b116b37a4ca58b9729a6c124aef5fab66eafebcd67ab2f41234ae67eb73a4ca68babf6f399eabcd092b7be9eabcd9369e7045abde56de5a24ca79b414904e4ca57993a9e759eadbc 0x4a55ce25ca79b936a6f24da79b2af37bc01237a004ab784acdef0492b784abdef0492af54b795893695e445bdef116af365da68b00492ac012ace02af37a4ca59b9769e717eadbc9fea739174526092b379394758048d2b40124ae052b37814adef048d2ac01234a 0x936962e4da56902b37be4fa9de5b5ee320a123793295ee4ea9cd532ada24fa7de00ab7bc45acef93295a44abcde0d2b7bd3b4a89571eda24da59b93a9ef64da68c45c90d8568bcd4ed25a14cab5802af7bd7faecd576ada17dac8b93695ac12adef048d2b1071423 0x97a9e74124adf86908d67fa9be82904955c796800492b60651230492af17ead8b82848d24ca69b0492b3a4facde93eaf7917342652de55801234f461188c45cdef531ed615ead685fab6324da7bc00492b27ea9bc531e56024abde08d2bbe4ca5890492afa4ea7cd 0x492b3d4dac688f291e40123ae4ed299e4ea79b67ebaf40124ef461588e5da7bc052af34123aef41c4c94014ade82e849004adef575e5a0123ade116afbc45bcde9769e6e4eabcd52de5a0124acd93695ec1abcde93a9e70012adf45c94d92947580516b797fbcde 0x15a2f7a0a112400d2af034acde08d2b78457bde4a51cda4da6bc15e77be2ba47997a9ef64ea9bd06af7be1ba2349fea7340123af5faae725da69c5fab26d3b4a694a514e001bdef0aaf7bc234acd4ed6a257fbdce04eb7bd29375893a9af57fcebd9369a717fbecd 0x5726da0145def0116af18e9bcd0516af25ca78b08d2b3d394658006f3784bcdef4215849084512115ef364db5794f129e53b4a799369624125abf0516b7e1ba2570516afa4da68b004aaf66da8bc41c904d4cab7963a72f64fa7ce5baf2362ca469004ab341234be) (l 0x93a9a7401245a5febaf52b793800737bc569bcd004933c568cde421184845abcf5ff36f93c4a8b4ad1ce24ea56d536b1612b4a394e51d597fdebc8ae915c125ade93296ad5c796b8ee91e507231545c90d401239a00ab37a2ca46b5b9f234012abc5b5f22d7fabde 0x9769af22ba37967ef37845acdf115e6f1294638535e5613b475808d2af24cb5794ed2558134acd0516af54c796806f37bc134aef536ad613b678997ade753d678c575eda25da78c8285a260a156786e891d2946584651c999fadbe8f691e40123ad67ebaf0012abe 0x4f19e2d7fae9b08d2b397fadce5faae364da58c116af7d2b4a890aaf3797ebd9c04916ae4dc579115e734145ace05337bd7eacbd15e737a2ca479531eda01acdef92e9a254dab68004ebbc014acd8b291656e9d8c8ee91a64fa7be8fa9e762ba45997b5e723c467b 0x8b2926c125abd87288d1173425531e558123ace4f1256d6e7d8ca7eaf3a4da69b532ad598fdebc93695b27fabce5fab2357fabce5feb3781234df0916b7c5acdef8f116ac125abe976a2f12a45390916bbe2c467b9769e2c245ade0916b3c45abce09337bc2acdef 0x5feba7404acde16af7bc1234bd00492fe4ed5ab93f2f78125adf0048d3001234e5766da10615124f12de4569bde93ad6b65da69b4ad29a57ecd9b4ad9e264ea57d4ed2560234adf08d2afc134abd04d2b794d7c580516afe3da79c86e8d1c15acde82c4928579bcd 0x4ad5e24134ace93a9b34124abf872c928145acd575f1a0134abc4ed295d2b4a384ad5ce12b47585b5ee70145acf97b1e7414abde976a6f22da49b0496bbd2c793887291e63ca79b0052af16e7d8b93e9e724fa79d9fea6f58e9dbc0048ead5cab78976de713c475b 0x5ba72364ea59d0048eb24fa79e4b125ae4ea7bc531e5ae2da4790916afe4fbade93f2b7801234b4f12d9e3d467b0116b793c4a69420d84a3e45ac5faf2740124de469149e4ec5ab9396b3404cdef8b28d1d3c5a8b115f3792937564ed5e250856234b59cf17fde9c 0x8ae8d1c1245ae82c4d292b4638052b3bc14bcde42c68d22cb45a04ab37a2da47b92e959e3ca46b461148c014aef418508e0ba14787689e54d7c685bf36f99facbe63e737a2ca45b9fea6f0123abd5b9ee756e7b8d4a558e13c7958575e5b24fa79b004d2ad4d7956) (l 0x976da700bcdef8fd16b001234d87289e65facde4f531e62ca37909177bd2c673b93b56b17facbe05173781234ef008d33a0a112700516ac2479bc4ad9ce52c4b6793fab3401245e0916b392c5a8b4f59e2d6d9c8b4ed1e251b5728092af342bcdef0d2af352d678c 0x4f125ae0ca124004ab3d6fbdce93696f22da459571e62e2da45b8b691716e9b8d5befb364da78c535e5723da68c976de318f9bde576adb15d7b6c536b1e4012abf4ede5616e7c9d93a95e56fcebd4ed1a257fae8b4f11e2e2ea46c5feb67815adef4f529e41234bf 0x5faaf360a12395feba30234abd08eb7be1ba47904d2af8479cde4ad24d93c4b68052f7bc134adf04d2afd3c47899771e6e1ba4571159eb412bdef9769a2424567a04916b64ca78b4b5e4e03479de048eb7e3da46c4a4d1623da46b536ade55cab79115e6f64fa7cd 0x91e7361ba45900537bc12cdef004937d3c4a9b8fd16ba3e45ad810448c15abde04916b0024abc08eb37a4dc5ab4a914dc1245ef82c84d024bcde0916af80145ef4b1e8ed2c4a89419144c0124be4ad299e5ec69d0d2b3bd3c5a9b535ed614dab568f2d1e424bdef 0x8fe9f782459cd63e77382479bd09166f64ea56b8ae91a43abdef535edb20a51244ad25a24da59c41d144a1b234a67eaf3a0ba4575feba340134ae93a95b14e9c6d63e7b352b478993a9a354d796b091f3796fce9d8ba91b424acef4b11e24024aef15e2f353d4a69 0x1159eae1a456796e9a24125ace051ef3412457a9295a265eabcd04d19e845689a87289253cab4687689251946280052b391936280052af4234def46d1c9a4da57c86e89e61ba379016b37a3ca47b5bef3798fcdbe5ba762c0134ac00496b18facde63ef37a0a4126 0x916af25eb69d8b919f64fe5ad5feb6f00124ce0d337bd3d5c67872891d2c678b4f16a254ead68115e7792b5a8908d2af813bdef052af7e5fabde04916bc134acf15a26b13d4b794f52a6e0a1579872cd2927345683449281479cd872915c4567af1159eb0145bef 0x8b28d263ea7bd4251449192638056af364d5abc0916af64fd5ab4b52d9e4fc5ab8fd2b7a2dc47987291655d9c6887509e8125acd576ada65dc69b8b2915d1b4a280496fbc12abde572ada65ea9bd976da317fce9d004917d2d7a3c04933bc245bef93b56b52c4a3b) (l 0x52b7d6ebd9c8b691ad4c9b5863ef7396fdebc93e9ef60a213400496b52b37895b66e314dab5c4ad255a0ba12782e848d3dab6897a9a74024ade41c905802abde091677a5ea8bd93a96362ba35746494e15d9b6c4b2ad1519245663f3af56e9cbd5366d61192435 0x491ef54d7b6886e89164ca6898e9159c23567a048eafa3ea46d86908da3ca49b004eaf21cb247048eb363da49b004d2bd3c496845d148e1ca25904977be1db279575e5ae3ca68b53a75ad4ead6b5b5f26d4ead9c575e62d5dac7b8b68de60a41230116af4045acd 0x493352c4a8b82848d53d4c684b16a263da68b4f56a2e2cb34a4655ca034abde0eaf37a1ba2498284d1d3c4a5705159e814579a8284d9c12367a4a55cd812567a5b1ee257dac89932959c1457af0516bbc1457ae93e9b7a0d134a5f6ae257cab8904aaf362ca47b 0x4f52d9d2d4c6793156ac0124bc932d6ae3f45ad04d37be3d467c048d33e5ed69c12af3bc1247bc04937bd2d4a6982d048e0a124500516b22cb37997fab360a113941d144c245acd93b2af401245c93aeb361c427a4b5e8ee4fe5ac5feb2f4245cef4b129a53b6a89 0x4b52da62da59c00496ae0a2137829049c045abf4f5e5624ea68c8b28e6c123acf8faa7352c4968536b16d4d795b46491622ea7cd00d2b38034ade8fa9f34247bde012b3bd2c478b0049174045def096b7bc02bdef8fd16ae4fbcde93f6f3a4fb5ac008d33d3d4a67 0x8f691ed6f9dce4a118d56e7d9c5b9f6f19fbdce0092af42379bd00916b4034abd82e84de3ea79b5baae360ba1348ee96252cab46a3eb3797fae9c828c4927d98bc4f525b119273682e891d6f9bde4a51d5857bcde016af7a5ea9cd97a9e362ea45d93a96f447bdef 0x82e8514125abc4b15ced7fcd9e4b19ce61cb279876d1e402acef576b26e5ea6bd8b28ded4dac56536b1ed6ead8b531e56e3ca58b57ab62d5dac6b576722d5e9d8b832915d5d7c6b82904a58faebc936a2f14e7c6b8f69e6d6fcd9e8b691b14ead5853a75b19fdebc 0x4e515a20a13574e9162425abcd9729a262cb47904af3784689ad048de6a4ea9bc9369a24013ace008eaf81279de46cd8a11b46288f291a53c4956531ed58013ade8f695b13c578b87689a4123abf876891e1da379048d378014abf46d1ca13d4a8b832851c0145ae) (l 0x86908dd3c6789115af7824abce86ccd2a0c124a8304d2939476841c50d412479a8284d2414789a4f129ec5689ab15a26b813479a8a8d59d6d7c8986e919d2b4938828491e0a12490515eb014abcf937159c4689ab0515eae2a43670559ef62a4389052afbc4567ae 0x97f9e6e4eb5ac8b919ed7fabcd15a7378014cef93b16b65dc68b8b919f21c4235831049434acdf87291ed2d5a8904de6f13c579b46d58e12c5a3b4712a6d3d578b8f6d1e57fad8e4f1e5a23cb5790d2f37a1cb3478346af13d4a8c4ed699c34abdf4ad68e12d5a8b 0x57af5a24edabc04de7340234cd8f516b13d4b6808de7353c596b87711e402cdef93f577a4fdace8b519f24fd5ac15a77bd0846238f516ad2c3b798f52af23e467c828448e3e4acd8f91e7506452393faaf22c45ab096af792b7a394a914e24e5abd00af378015cde 0x8ba91f54d7c5b8ba9274034aef4acdd619fcebd4ed19656fde9b8b691a4034adf8ba9af51b26380092b3801abde4b11e6e2ca69b012af7801acde97b5e6c0145de4611c8d2d4a8b4b52a264f5ade16f37be3f4bde4f12d692d4a674f56d9d2b6a894f5699d2d5c67 0x91e7792b49358ae8d6403abde4f2ada15d7b8c57a7630012bde576ae315dac69832cd28034abf832c4aa2cb45963eaf794d7c6b539edb42379bc4ed5a262ba3695b9f2f54c786b93a9e353b46584b11dad2b47364248c562c749b4b0e5a02347de4f12a253c4689 0x8fa9e70012367531eda63ea47b5b9ef359fbecd5ba6f352dac468f69ef16fde9c11a2f7a6ea8bd4ace5a12b39568f6a6f23ea6bd8b68d1d3c4b588feaf7a0ba347876cde60ba234539f5b0045aef0116af906241397a9b340125ae4b12da22ea45c579ee34034abe 0x4b51e24045acf091737a1c234a4b525a005adef8b28d5d5fcdbe832849c2459bc57aada0045adf08d1f340134ad67eb6f17fadbe9feaf342347bd8b68d254ead6c8fa91f53b47598b68e6d19243697b5e313d497b8768d262ed45c004b7bd2d495b00d2b354e7c6d 0x83285153d496800516b41479bd00516bd2d573b872895c579bef41c48d95e7c6b0495f361ba2590495ef61ba26786d092a3ea4798fe9f394d9b680116b392c495b57ab2357fde9b57a72362ca35993e9ef14e7d6b63eb6fa2da47c8b692713c465b5bb362d9fcdbe) (l 0x12af37e1ca3794f531592b7958049e7354d796c0d1e6f0013acf004eafc013acd8f29a6c013abd004eb7e3da49c4a4d9614cab69115f7be4d7569535ed591937264b1e5601279bc0052b3c1234bc87709e52c693b0052af93c4a674f125615eac68424508d194526 0x11a26b01567bc1159f384567bc0515eb64b56898e91a24567aef932d59d3b5968048d66812389a05167781459bc08da2693d4b568284d641247ad8a9159c4689ae93ea73812349a048d1eaaebbcd4f1ed1a1ca27b87289ae3ea49d4b558f12b4659935daf12b5639 0x46ce9e60a112986948e60a123646d689d3d6a8c04d1ef63db5795fab6256d798b4e55da05689ad0499ebc12357a049166812467a01159ea3c45798728d1c13567a872d16a0b123a052af396dbc890519eac15689a828519d6d7b8982849660a125705173bd5dac78 0x4917391c5a7987149ea5dc78b828449825acde93faf362d467b4b1299e4fe5ab0093378579bde93715ee3c44ab0d2af391b5a89421584d1c5a9b055e6f11b578946d2a24149bcd4f52de013bcde4f16d9c0235be83446f22cb5790d2f7bd2b573946d28e12d5a9b 0x82844dd2c893b051e6f22dc45a15b37be4dc5ac11e77be0b12348f916ae3e4bcd8f919f40234de008d3bc1234ce4b0e9ed2c3a794ace99d06152386c896a1b425a4f565b0014bdf0053378014bef86d09e825abce93d6b392c6a8b08eaf7a5fe79c00916f52c5a67 0x97f5e7a1a52364b5aa2e064123876d16a2db45a4f5319d7eadcdaffb3783bcdef872c8d004bdef4b4ede62db3798b50dea1cb25a832c4900124bd936d6ad1a352683104d40134bc4b5699e3d479c831048d2d3c798fd33795dab780915ef55dbc6887289160c2134 0x5366d593b47685be7b352c495693a95a66ea9bd46499624c758b4f66d611b27364b0de252c3768531e16e4fa9cd93aa3353d495b536716d2c378b46098d53c895b8b692252b47398b28d9d3d465942090d404abef012af3824abcf4b16a6c457cdf4b12a6c1245df 0x916f7802bcef00916b8012bcf57a6e364ea5ad97aa3352c4b6963efb353dab6c575e6313d796c4f561b12d4b584b52de22db459004afbc235abf0092b36afdbde86e8d5e0b245a00916ac01236a82e89140245af832d1684579ce08d1ef00234ac006b3bd3d6958) (l 0x97662f15e7d8c4b0eda66ea9cd4649d600234ae8ba9e764ea68b4b12d592c4b364f2ade62da68c4f519714d9b5c46490e12d67394f55a313d685c4f625714d785c8ba92362ba3494f5e570024abf536adf12d3b694ace91d3d786c936de700234ab008d2bd072415 0x4b531a51927358b29e6d2b5a37012af364da5ab8fea778247bcd008d2b4024adf532ade14e7b6c63eb7394c9b684f26d614d79684b51d6e2da69b4b51e2d2d479b4a51cd53d576b9fa62f12d596b82884e50924138b6966d19253609277bd5e9d7c4b525ad5d79bc 0x4b11d6e3da47c00eb7be3fa7cd832848e3facde9fe63794ead7b0092b3d2dab46536b1ac3acdef53ab5a56ecd9b931d6253c486b9fea2fa2da36b53ab5e52d4c569beb3796f9cde5b9f66c457cef93b55f00457bc57ab5ac0245ac8768d655d9c7b536b1e15d7c8b 0x4f125ed3c498b4ad65a15eab7d876c9293d496b05277be5fa7bd4b59ced2d593b97ea77a1da2590516f792d4a3c0492fbd5e7c6d4b5e4da1cb25757a75b13d7b6853ab1b54d7c5657ab1f55fcd8b08d6bbd5fcebd01173bd5e79bd579f2355d9c6b57af2360ca347 0x8f5d1b21da2378f695a53c479b4f51e252c568b4f15e250913254f56a6d2c563b8b28e2e2ca58b5b6ae313d7b56876c91e1ba237877116a4ec57d048d6f20cb14a0491f361db4ac936d6b24e57bd4f12da61ca39b4f531a447cdef4f51e6e1da457876926d3d4b58 0x4b5196e3ea48d0491f792d465c4b55a2e6da9bc4b55a312b568986e88e22ba5894ad18e62ba3890d2af3c347bcd46cdc9a3dc47904f37bc3479cd4b1e16d2c36584f5255a1ba349535eda54d7c698f1d1ac3479bd4b1196d1945238f69a6e3da69c8768e6e7fa8ce 0x559ef93d598b0491ebc1247ae055e734468bcd11a26be4fabce06af3bd09345792a559e4a75670d2afbc013abe86e89292d7b384b5e5613c79468fa91ac13acde8fa91b013acef04de77a6ea8cd4f12d592d6b394f11d661a4239049a6f24ea57b049e6f92c5638 0x5166801457a004de6801367a004d26801347a004a26801279a00499e801259a00495e801249a00491e95dab7957aae761cb56704d33790714254f529ee1b43798f695e60d123a42c695d3cab584b124e01467af0519eb92d465805737be1c45670559f7a1b4567) (l 0x495eb41257ab0495e6812489a048da6812358a015a26804589a0115ebc0457ae0115eb40457ac0115eac03567a00d1eb403479a00d19e802689a0095e6802567a0091eb002479a00919e802459a00915e802367a008d26802347a0055e6801567a0051e6801467a 0x9162682457af0915eb82457ad0915eb02457ab0915e6823789a08d9ebc2367ae08d9eb42367ac08d9eac23589a08d5e6823489a08d1e6823467a051a2681467ad0519eb014589a04d226812789a049a2681267ae0499eb41267ac0499eac12589a0495ebc1257ae 0x159eaf4567abc119ebbc467adf119eb78467acf119eb38467abf119eaf845789a115abbc456ade115ab38456acd115aaf8456abc1159f784567cd1159ef84567bd0d5a2683567cd0d59ef034789a0d1a26825789a095a26824789a091a2682467ad0919eb02467ab 0x4a8d59d2a34674a8d15d2967384a55da12947684a515a129376846892251a24674688e251a23674659ce117245645c8d590a1289414d04856adef15ab378568ade15a2b34568abf15a2af05689de15a27345689bd15a26f05689af159eb78567acf159eb34567abf 0x828499e0a1169828459e0a1159828455e0a11475feba257ebd895fab2257dbc895baf6256e7d895b9e6f56dab895b5e6f16d798c5b1e62d6b79895ade2255cab674f515b13d456b4f115ad3c45684ed15a13a45674e9151d3946684e515e12a45894a9159d2a3589 0x86909a61a4267869095e1a3567868ca261a3267868c9661a3257868c91e1a268986896261a256786891661a24578688e261a23678688d5e1a23498688d1e0a5467829451e0a4567829055e0a35678289a260a25678288d9e0a23498288d1e0a2157828515e0a1389 0x8e915e62ea6898b919ea2da6898b6959e2d467a8b29a262c467a8ae9a262ba5678ad19ea2a57898a95a262a54678a94d9e2a47898a91a262a43698a90d662a435786e9a261a5689869519e1a53898694d9e1a53578694a261a52678691a261a43678690d5e1a4289 0x972d9ea5b768993a9a264ea67a93959f64e567c9369e264da56793559f24d567b93559ea4ca7899329aae4ca67b93159ea4ba78992d59ea4a57898fd19ea3ea56a8f919ea3da6898f519ea3ca6898f2959e3c467a8ee9a263b467a8ea559e3a75678e95a263a4789)) (n (l 0x4f5ea712c67384b19cea1a42344f5ae310b5a364712de4234bcd4b5ae311b5a264716c9d1b5a234b5ecf20a11364716d9c4689bd051f3792c47389faa2767da89c9f6a26e7ca89b9b6a2725fe68997b5a265dc6ab9771a265dc67a976da265db67a97699f25cb689 0x47165ec459cde051a6f0134bde42d5c541347cd539f1623da59b4ad25610e5a1d42d28550b4a1446d699e1ba5795bf7a3023bcde8345ef22b434a876d5e63d59bc8f526f20d523492dd624147bde42d68a11d5b794756a6d0b5a38095e7351d5a7b8f695ec23abcd 0x5feb2750867128b10dee1a75674b572ad0b2a894756d9e2c4567831056d1b6a8946d68a13c5aab4ad68e53c7a9b4b168e50b5a8946d2898357cef4715e2d3d5a890559f3414acdf87115e62c457986948d0357bde8284a251d7a394716a251b4a398285e251c579b 0x42c68911b2a6746ca9e61b467a0919eb91c3a79470e9ed0a158987119e92b693847115692d5a3c096b3bc246abc011737c5abcde8b916ae4e5abc93159ee5fe79d8b10de99dacbc93faaf64e55cd0049eb11c4a7947129ed2c6a894211c4847bcde4b568ed1b4a79 0x93f6af17ecd9d0499ef0125acf93696b025cdef8b159e91c2a694f1162c045bde872cde404bcde8f919ee4eb5ab4b5ee311b3a2704d9f38015cef87148d21a52694f1166e7fe9cd939d9ea2a35794716a2d1c5a7b46d69e63e4abd4b0ea6d1a4567872d1e415abce 0x93ed6ad1a3527004d6f12b7a8946896263d469b93f59e91d3a9b4ace9e51d3a7b57b35a12c678983048d21dc3798f115ed5d799c05166f65fa8de048d6bd1d3a79474e5ec239def8a8cd9c58cdef051673413689a872916e1dc4598b10de62dc37982844d11b4a69 0x4f6259d3d895b5feb62424abef4ad699d7fbc9d115ef7d2c57899fea26d2c579b4ad5da61ca68946914e0568abd868919d3a45784f5162c0245de4ada8e24d56ab435a8a12d6a8915e37bd296736428499e3cb67a4b4e9e51d4a791e337be0a1125872c99e2cb67a 0x4f5ae24237cde931d66d1d9b698ba9a761ca68b5fab3362ea4798ba9ef62ca3699bb26f52c39465b1e22d6fcd9b091b37a4d75894f5e56d3d475b4f1216d2c47684f1e16d3d468b8b1da6e2da38b4b15e2c01238a9faa2712c4758535e16e2ba3678ae92251b2639) (l 0x4f55db078bdef4f165a20ba4598bad1662db45c5766e327fb9de93e95eeafebde82e84952dac4508d1f382479ce08de7393d7968006b7bc01abef006af7c01abcd428d224247cef8728da54eac6b8fa96f67ea8bc4f66da13d9b56931d5a61ca79b4f11da22ca36b 0x8b6cd1d8fabce4b52da00467ab93ed6f8045bef0056afa0b445a012f3be3b45790115e695fab6815e337a075123015e26a5ea68b08d6af95f9bcd57aae367e98bd09166f95fbecd8ba916d2c4b784b12d622eb45d93ada74235bef04d2fbd4dab6c4ad15e13d5b6c 0x935da324ea69c8b69a721a4389095e7793d495c4f51d713e679c4ad1da64ea5674f62d623fa78d8e9da263a9689935e2f14d9b6c8b91e362ea37953eba753e496c4f521b13d476c8b6d1e53c47588b69e712d4b564b4eda23fa79b828c55e0ba12a4f52df20b224a 0x8d2fbc024abe535b1612c3b58464dd612c3b684b0ed1a3fa7be4649d592c3b569b9e3363eabcd8fa959c256aef4b1e51a2ea79b8ba91ae2ea79c4b1ed182469de67eaf342379be63aaf368eabcd8b2d1a62ea47b8baaf354fae684f5b1613cab47832c9296fabde 0x4688c915fdebc00da26a5da67b08d66f55fadce57ab6302457cd9355e7005abcd0926f365ea69b67ebb7a1d234a57a76f02579bd08d5ef52d498b4b525ec459def8b68d5e0a212400d1ebd5ebd8c57ef73803bcde82ccd28034bde82e855e0b234a41cd0564eb68d 0x4f5196d3d485b0959f7a4d769b8b69a2e3da78c8fe9e752d396b4b4de2d2d379b4acdda63fa7bd8ee959e3da567454908c0247bd93655ae2da7bc4ede15824abdf5beb6793c4659091f7bc247bdf8b69af13c9b568b68ded4d786c4f5e16d4fad584ad1a253c6958 0x83289152d4c584f1e5ad2d7c458b69e6d2dab454b5ed140127bc57ef3782357af0915ef03579cd8ee95e403abcd82904a004abdf4b52a6d2b4a364b4e9ed2d3a9b8f51e6e3d46ab9fb66f25ea69c93f56ba5ed69b159f7bd3d6aab4a914da3ea78d8f695ac023ade 0x8b70d2a0c212a93715a96dac8b5beb3792d7c4683288d20ca2478b29a2c24acdf4f1a56d3c685b53a76316e798b4b525592d4c688b295a53c795b4f15a2e5fc7de8308d2a0c245a57ab5ee2c445a57f3a2d5e9c8b8b711655d786b4b531e20ca4598b10d662da359) (l 0x93f17381357ac4b6b16d1b25388688da401369a0115f780347ae8b2966e3dc57900f37be0c334a00d2b3e0c445a4b4ed680123bc8fe9ef13dac794f6b1a12d3c688fe9e70347def4b4e5a12d3c694b4de263fa47997b1e6e4fa5ce83112ac04abcf012b37e2dc347 0x4b0de6e2ea68c092337a4ea8bd63e72f52d6a37008d6692c469b4a518d63c479b8bb1174012cef57f7a2c2459ce576b19d5dac8b536b26e0a21670926f793d596b93e96752c498b4ed5da27e98cd049173e5fc79b159eb392c497b97a9e712c495897a9a264fcabd 0x4a519a12d593c8768a252b576804d6b7c235adf57ab5b15e7b6c4b1ace12c8b3615af7bd2b45686366ef02467af04d5e692c7936579f5b22db357576ae723ea7bc97b2af51a4526096b37c235abc4f6b26e6ea8bc8fe9e792c396b4b0e56e3ea9bd828848c03acde 0x57ab1b52d793b575f26d2b5938a3eaf797ecd8b4b1e4ed2c783b57a75ad2c593b4b160ed2c4a394b128e0235def93ad9f65eb67d0496f797ecd8916af37c1245bd049177a1ba25a93ad6741357be5ff7a312d573c4b5e4f12d583c8b5526e4ed67c4ada0d93b8967 0x51f7bd5e7d684f52da51dab4a876895d0745234b5e1ae5ea7cd4b55dad2b57344f531e2afdcde4b165ad2c576b93e95e53c4b784b561b13b49784b55db12d596c4f5262d07142657a75e21da47b87691665fa8bc4f529ad2c5968576adf05abcef0495f395e9c6d 0x41c49590912358768ab048cdef430e128467abd97b5a312c683b8b54ef0578bde87291a53c4a6b4ed159e1da689011a2681457cd9355ef13d6a8b97f5f3a1ba45a0515ef64da67b8754928015def00d9eae4eb79d872926c13589a4f531621db25a57a71a24ed79c 0x8768a6e0ba237575eda52a3689464dd5a1b323a8714928015ade005173a5ec68d4b5a0ec1257ac93b1e752d7a399371e6d4dab5941c50d812abef04d9eb15e7d8b0515ef15e7b6d0495ef12b7936579f5ae1dc25787691f15eac8b048d3355fac8d15af379071235 0x8df364fa6ce4f11a2d6fadbe5b9ee301379bd5bef6393d679b5326d592934568f5d5a53c9b688f5da2e0ba3575bab6301279bd4b118e23ea69b464d4a13d475987688d13d57898768eb11934264f55e6d0945234b0e62d3d5a9c4655c8c4569bd4b26ce12c9b36) (l 0x4b1a56d4c798b8f691a63ca5694b1e56d6f9d8e0d1e77e2da5bc4ad25e01279cf87689ed2c7b3887289296e9dbc4ad1de13d7946049e6fd3d7c4687288de0ca137536b19c1237bc4f5ed193dab46048eaf01347bc4f6b11a1cb23a832c4e93cab565feb66c347cef 0x4f51d621ba2394b158e4347bcf006af3e0c14ab87691e63b4589536f1e61a423886d15a61ba5698b6cd9e1ca3498f651ee1da37b04e77bd1b39269365ef11b4926877091e1dc23a83048ea1dc34a476b12a0c414a870c92a0ca1344acd9613d4c6b4ede5592c685b 0x4b525714d7b5c53625712d56894ed1da53d578c93e95f53d6789049a6f62b73898add624127bde5febaf12b3a894a8d2260c11ab87712ae1c44ab936d59d5dbc6708eaf3d2c4658869091e1da26b4b1ad652c46595bab670346bcd8f69af11b56284f51dad3d478b 0x491efa4ea5cd464d9611956284b519656d9c89464d0954d9c584b5ed613c476b872899d2d4a394b59e2d3c4a5b46514a21ca269420508e1ca239872922412348a4f52a263ea56c4f11a6e1a323493a95f12d563b4b528ed2d9b388728a6d2d485b8a8d6252d485c 0x53ab1e61cb249008def96fbe8d04eafbe1ca37b4b51d70689cde9faa26d2d795b8fa9a34023aef049e73a4c956b8e916264fabcd5b5e6702347be4b5e1712d795c46cd9657fab9d4b5ad661a34670d1af781247ce008df38347cde53a71ad4e9b6d048defa4cb569 0xd59ef92d7956048ef362a3689 0 0) z z z z) z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x9cde5bcd5abd025a245824575abc9acd579b1235017a14ab156823580123135a123424ac7abc24ab368b7bcd9ade368ccdef024a145a034a7acdacde34ab4abd045a4acdabde79bd9bcd015a79cd8bcd0145013a346889bdabcd2347056845ad4abc124a236879bc124589cd245a356889bc012abcde256845ab45ac234a014a 0x8bde568b34ae236714ac23469abd389d01ad23ab2369acef589d579d389b12689bde019a018a02455678468969bc346b578c58bd67cd6bcd1236bdef69bd01564ace67bcabef036879ce0125023a479c24ad2389368dbcef79de246834ad579c58cd67bd01247abd5acd69cd568c125a134a479d69de479b7ade235645ae2349 0x5ade57bd89de268b01356abc45ce79be45cd9abc08ad06ad015d4bcd3457678b568979ad258b013449bc235a4ade58bc578b247b59bd357934ac126945de7ace145725ab346c45bd45be3bcd056d679b12ab345a4569678d9cdf235b257869be49cd123a578d68cd68bc356939ab01ab0236016a79af78bd79ab256969ce589c 0x13ab238b47bc8bef47cd3abd47bd57ce67de258c57cd57de235959bc59de59cd15792469379c4568569d7cde2379bcdf237838ab1379035a389c058d0abd01bd028a468c689d689c689b679d679c2467467879ac02464579247845af13463acd25ad369b2459457c7bde234b68bd89ce245b589b78cd24793479136824ae389e 0x1256368e234d126c01460158026a8acd1246012637ab7abe45bc39cd358b367b15ab05ad1469015707ad5abe358c38ac367c457b0268023889ab789d789c57ab47ad47ac47ab389a3689367a36793678357a3567347a345b3459289a26892567247a189a1345067a468b678c79ae3589456a467a3456456703454abe1abd1247 0x578956ab47af47ae46af46ae46ad46ac46ab467d467c4679457a369a3467345c3458267a26792678246a2345167a147a146a1467057a046a468d145615ac2bcd469a468a0347125749bd347c69bf1267145c89be459b278b347b38bd2acd8adeadef3578379d12ad57bc4789123858ce59ce8cde04ab3478126b9bdf6abd4abf 0x357d35ab8bcf58de13568cef01ac23ae3abe6bce129b478cacdf89bf13483789368a4aef037a56ad9abe12ac27ab023447ef169a0168238a18ab047a147c26ab13470178089a134b1bcd38bc1ade04ad124b08ab17bd17ab07ab12bc135d014b015b567b37bc0bcd01cd01bc78af78ae78ad78ac78ab789b67ac679e678e57ad 0x15bcabce268d48ac14ad45df1369237b236b236c14595bde35bd369c246b257b28ab248a128b258d7bce9cef567d2abc3abc39bc58be49ac49ad02ac38be247c23ac469d234c57ac45cf249a59be269a67ad379b37bd349a78bc9adf257914688abc02354578478dabcf2357568d13578bdf49ef9ace089c03ab02ab0138abdf) (l 0x246d49ce9aef49ae245c47be39bd68de238c7bdf25892348459c569c13ac348d6ade36ab246c125c125b1abc 0 0 0 0 0 0 0) z z z z z z)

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

private def initPktList : List Nat := [0x567a, 0x569a, 0x678a, 0x679a, 0x568a]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 6 7 9) true) fun s =>
  bindOpt (addLit s (tri 6 8 9) false) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 6 9 10) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) false) fun s =>
  bindOpt (addLit s (tri 6 7 10) false) fun s =>
  bindOpt (addLit s (tri 5 6 7) false) fun s =>
  bindOpt (addLit s (tri 3 4 5) true) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 7 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 8 9 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 9 10 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 7 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 3 4 5 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0xf0 0x148 0x136 0x138 0x11a 0x126 0x144 0xcaa80d721c678a591e9a44243742e1a3) (l 0x20260f803010 0x6e 0x118 0x124 0x132 0x142 0x782767cb651eb8f 0x2640790354c7fdc7460) (l 0xbf8650b8b655daa0 0x13203cbf9012068ed5f98254c644ff8650be37c2e2d9 0x11300f2fe40d5f8650b88dd9e38d 0x7f8294c98651beb6230a1c 0x1806087902 0x264078595b27fd1eb8f 0x2640785958318541b8d 0x1e41682209901e40c2c9ae474b063089a) (l 0xf20b40302209901e40d0885935cb651d1ff 0x1e40308780f206805531fe 0x13203c819a352a889a123b32231c62460 0x3fe26cd723c 0x7fc85aaa13606dc7460 0x2b8591eeaa96c9824771855d97f 0x5a322a0c2c8f7216aa91334613606c6ead857e8dcc0c60 0x164dc0dd5b2545ae38f) (l 0xff9b4444d087b90b55409c1281b422a556cc60 0x790bc0307fd41b1f326a98da222684fe07b90b04e2ec1281b3468454aad9 0x17864541a226843dc85aaa17626c0d9a352ab611dc60 0x10f247c05408a651ba26a30a1035c691609a3 0xf2066911d8dd58288a309a3 0x2d01b04e37ccfaaa3fe164da2226843dc85aa247a848d52d9 0x212001810825476e2474897 0x16c8470831803638f) (l 0x608264e301020d88e9699a4 0x1055306c348dd560b8a 0xf8688470828e23086c474a4dc71a4 0x4a845c7ad5 0x10f0c4b6412b8952ae3e22a3d 0x31b821e098312d91360951c3892048e9c79a4 0x2641309b04ae254a9a5 0x4b1854ab89) (l 0x26c12c61506b0432b8d 0x5b2094d1a3b 0xc45b011c6390171e1b15f1a4 0x1323116c0470831843638f 0x1a243c12a3b346339c6a1c 0x9904c06c4d825477181c79a319ca154a991 0x3109b04a692309a3506b05c7865 0x21e0983109b04a6911dc61346a0d60b8f) (l 0xf25b318560b8f 0x7f1184c138e474af9079a4 0x43c91f0060220e82c0577f00d56c98f13423c63c615026b95023a 0x87914c47c0180880d0aea99fc0355b263c4d08f18f18540903 0x727fd00ad91371803638f 0x398c21b160b8d 0x790060b40e8c9b425b011c47c6035c8719e23a 0x21e41605d035134e3d6921c678849c486d)) (n (l 0x8600c64c809b4444d096c08f8c04094aa3a 0x10154c23e309a3710690768e8 0x645a109b04b181c5a1c19c68d1d90f 0x212e3d0e10e 0x994c00eb64468143fae3cbf843 0x4c792d90cad0880905540a59c78601ba6910e23d 0x4d38971e1810e35c 0x26b64ffa8320a26630b8f) (l 0x101347c01cff8140a43b56a843 0x130ca3ecdc06320b1856a8601ba408d1aa0 0x131e4b6432aa6470ff082c615aa180bfa3b 0x26a0dfc0998c216d60b8d 0x5b226c1290421e148ffb8971e605091ae 0x5b226c1290f5067fe30b8f 0x26c1290421ea0e30ad5422b04cdaa0 0xb644d825208578879ff0a31846d9a3) (l 0xb648210f0a46055daa0 0x2d871e26c1290421e14813283322e351b9a2 0x4d6c19144c4144cb8e 0x80280b0f200eb623089a 0x23089b04a41087a227f0099419a45828ecd1b8f 0x16c09b04a43cc8b8e 0x10f213410447ad900c046301ae438cf0ceb8f 0x87923e13405408c6135ca8160a65348b54d18dd) (l 0x8050161e48f84d2d900c046309ae438a8081899 0x103c0140587914c3748f84d2d900c04630905 0x82fe007ad98c24101ab8f 0x4d2d90c4848d723d348e2a201a3 0x6536803e308625aa6bcad903 0x2a25aa0981a864 0x7909b5b226407827 0xc2c80f) (l 0xc5d80f 0xc3081b 0xc6181b 0x1ac0182f 0xc6c84d 0xc73877 0x9004 0x142d813) (l 0x145e813 0x1436833 0x146d851 0x2c32825 0x2c63825 0x5839 0x2c6e857 0x20817) (l 0x5c6f85f 0x3402a 0xa006 0x1c2d815 0x1c5e815 0x1c36835 0x3432827 0x3463827) (l 0x683b 0x346e859 0x3511859 0x21819 0x37c0c861 0x3502c 0x4a82d 0xe810)) (n (l 0x23010 0x883d 0x16c088dd 0x455385b 0x2281d 0x36030 0x23823 0x8cda865) (l 0x19411a23 0x19553823 0x19411b43 0x195fc823 0x3b41188f 0x1b8fe 0x4d83f 0x8305d) (l 0xd1066 0x108066 0x14a066 0x8e067 0xa008 0x540485b 0x54048bd 0x8404863) (l 0x2446821 0x84048c5 0xd436809 0xd467809 0x14c048db 0x1f474809 0x3c32827 0x3c63827) (l 0x783b 0x3c6e859 0x3ac07883 0x2181b 0x6c6f861 0x6cda861 0x6d53861 0x6da1861) (l 0x6dfc861 0x3b40d88b 0x3502e 0x3502e 0x1ac179b5 0x1ac17a23 0x1ac17aa7 0x1ac17b43) (l 0x1ac17bf9 0x4a82f 0x5084d 0xf812 0x23012 0x47012 0x63012 0x983d) (l 0x4c6e85b 0x4c75885 0x2281f 0x36032 0x23825 0x946f865 0x94da865 0x9511865)) (n (l 0x9553865 0x95a1865 0x95fc865 0x3b447825 0x2b039 0x1c9b5 0x1ca23 0x1caa7) (l 0x4c839 0x80039 0x52857 0x80057 0x1055d983 0x4d841 0xc9068 0xd1068) (l 0x108068 0x14a068 0x8f069 0x9e0e5 0x9e12d 0x10814 0x23014 0x47014) (l 0x63014 0xb4014 0xeb014 0xa83d 0x546e85b 0x5475885 0x22821 0x846f863) (l 0x3b41088d 0x36034 0xd4da86d 0xd51186d 0xd55386d 0xd5a186d 0xd5fc86d 0x4b835) (l 0x51853 0x23827 0x9c6f865 0x6d432827 0x88c32827 0xa9c32827 0xd0c32827 0xfe432827) (l 0x3b41388f 0x2c03b 0x35059 0xda83b 0x11183b 0x15383b 0x4c83b 0x8103b) (l 0x52859 0x81059 0x90103 0x35043 0x35061 0x4d843 0x53861 0x50894)) (n (l 0xc906a 0x6686a 0xd106a 0x10806a 0x14a06a 0x19806a 0x9006b 0x73095) (l 0x730cd 0x9f0e7 0x9f12f 0x2203d 0x4d046 0xba046 0xf1046 0x133046) (l 0x3105b 0x3205b 0x53064 0x6f064 0xc0064 0xf7064 0x139064 0x4708d) (l 0xc708e 0xfe08e 0x14008e 0x620bd 0x630bd 0xcf0c6 0x1060c6 0x1480c6) (l 0x86105 0x87105 0xd810e 0x10f10e 0x15110e 0xb4167 0x119168 0x15b168) (l 0x1a9168 0xeb1d5 0x1661d6 0x1b41d6 0x1c025a 0x2d03d 0x4c83d 0x5285b) (l 0x8205b 0x91105 0x36045 0x36063 0x1151b983 0x115689f1 0x4d845 0x86063) (l 0x4b86c 0x51896 0xc906c 0x10006c 0x14206c 0x6786c 0x6d86c 0xd106c)) (n (l 0x10806c 0x14a06c 0x19806c 0x8b06d 0x9106d 0x74097 0x740cf 0xa0117) (l 0xa00e9 0xa0131 0xda847 0x111847 0x153847 0x1a1847 0x1fc847 0x11d1b983) (l 0x11d5d983 0x11dab983 0x11d689f1 0x11db69f1 0x11dc2a75 0x4d847 0x87047 0x11d1e9b3) (l 0x11dae9b3 0x11d6ba21 0x11db9a21 0x11dc5aa5 0x11e2db41 0x53865 0x87065 0x52898) (l 0x6e8d0 0x1ae9b5 0x2099b5 0x1b9a23 0x214a23 0x1c5aa7 0x220aa7 0x22db43) (l 0xf69e0 0x138a64 0x68099 0x75099 0x750d1 0xd99ae 0x110a1c 0x152aa0) (l 0x1a0b3c 0x1fbbf2 0xd797e 0xda9ae 0x10e9ec 0x111a1c 0x150a70 0x153aa0) (l 0x1a1b3c 0x1fcbf2 0x5389a 0x11e9b5 0x1609b5 0x2099b5 0x16ba23 0x214a23)) (n (l 0x1c5aa7 0x22db43 0x6909b 0x7609b 0xdc89b 0x11389b 0x15589b 0x1a389b) (l 0x1fe89b 0x26d1d9a5 0x26d5f9a5 0x26d6aa13 0x26dc4a97 0x26d1e9b7 0x26e099b7 0x26d6ba25) (l 0x26dc5aa9 0xd99b0 0xe3d6ba21 0x1185c5aa5 0x6f0a7 0xd8980 0xda9b0 0x153aa2) (l 0xc9191 0x11c192 0x15e192 0x1ac192 0x207192 0x1001ff 0x169200 0x1b7200) (l 0x212200 0x142283 0x1c3284 0x19031f 0xd0183 0xd1183 0xd11a1 0x11d1a2) (l 0x15f1a2 0x1ad1a2 0x1071f1 0x1081f1 0x10820f 0x16a210 0x1b8210 0x149275) (l 0x14a275 0x14a293 0x1c4294 0x21f294 0x19832f 0x22c330 0x111a20 0xd2990) (l 0xd29a0 0x1079fe 0x109a0e 0x149a82 0x14ba92 0xd1992 0x108a00 0x109a10)) (n (l 0x14aa84 0x14ba94 0xdb9b4 0x112a22 0x154aa6 0x1a2b42 0x1fdbf8 0xdc9b4) (l 0x113a22 0x155aa6 0x1a3b42 0x1febf8 0xdb9a4 0xc0d810 0x87b0e3 0x10404052) (l 0x1042c00e 0x3a43407b 0x1a4040fc 0x394040fc 0x1a48100e 0x4087280e 0x502d043 0x1484a8da) (l 0x984a8c6 0x1606e095 0x1806f095 0x1f47486a 0x41030814 0x41035814 0x1ac1010c 0x39c1010c) (l 0x43835826 0x43873826 0x63097 0x630a3 0xf068097 0x1686e097 0x25c6f062 0x8705b) (l 0x8706d 0x870e9 0x644b4097 0x25cff9d6 0x8d4b89d6 0x968b8ab9 0x77d67a5a 0x6c11e1f1) (l 0xd2992 0xd29a2 0x6451ca10 0x8d8c1213 0x6454a2bd 0x7fd4a2d3 0xb654a235 0x6094baba) (l 0x7c168297 0x6c960297 0xb614ba34 0xe35982b9 0x9d199b84 0xe3199ab8 0x6d11e213 0x6d160297)))
open T8 in private def ml1 : T8 := (n (n (l 0x8896b297 0xb614ba36 0x889b9333 0xa99c5333 0xe315d333 0xd0a2d3e9 0x2c2b8f2 0x5c2f8f2) (l 0x5c608f2 0xac348f2 0xac658f2 0x3c82c80d 0x3c85d80d 0x3c830819 0x3c861819 0x3c83582d) (l 0x3c80885b 0x3c8088bd 0x3c83181d 0x3c86281d 0x3c836831 0x3c874879 0x3c832823 0x79037) (l 0x1f8f2 0x3c86f85d 0x488f2 0x5c2f8f4 0x3d00885b 0x3d0088bd 0x3d036831 0x1f8f4) (l 0x488f4 0x1f8f8 0x5c2f8fe 0x1f8fe 0x2c2b906 0x83037 0x4c2d8f6 0x4c5e8f6) (l 0x7c318f6 0xcc368f6 0x3a43d8f6 0x94328f6 0x94638f6 0x208f6 0x3b4448f6 0x498f6) (l 0x3c2c8fa 0x6c308fa 0x6c618fa 0x1ac7d02f 0x39c7d077 0x208fa 0x6c30900 0x1ac8002f) (l 0x3348002f 0x39c80077 0x7c31900 0xcc36900 0x20900 0x49900 0x1ac8402f 0x39c84077)) (n (l 0x7c31908 0xcc36908 0x3a48407b 0x1c908 0x49908 0x694d4093 0x218fc 0x8481063) (l 0x84810c5 0xd48106d 0xd4810cf 0x4087487d 0x21902 0x4a902 0x50902 0xd43690a) (l 0x8503b 0x4a90a 0x5090a 0x1acda95c 0x10cd5183 0x694d5095 0x1ad119ca 0x86109895) (l 0x1ad53a4e 0x10d4e275 0x2554e297 0x1ada1aea 0x25599b38 0x22904 0x4106f863 0x4b904) (l 0x51904 0x4b90c 0x91045 0xa0045 0x1b4da95e 0x6b0d2897 0x1b5119cc 0x1150d1f1) (l 0x8684ba13 0x1b553a50 0xa784ba97 0x1b5a1aec 0x115a0b3a 0x1b5fcba2 0x4c90e 0x5290e) (l 0xda968 0x11cd7183 0x264d71a5 0x6b8529a5 0x1119d6 0x11d0e1f1 0x8711b983 0x2650e213) (l 0x8711e9b3 0x87052a13 0x11d181f1 0x153a5a 0x968c1abb 0x969689f1 0x11d50275 0x26550297)) (n (l 0xa8052a97 0x11d3aaca 0x7c5b6af6 0xe153aaf6 0x1a1b3c 0x2659e333 0x26cd2980 0x26cd29b0) (l 0x26d0f213 0x111a32 0x26d19213 0xa89689f1 0x26d51297 0x153ab6 0x26d5b297 0x153acc) (l 0x26d4bacc 0xb31609b3 0x26d99b80 0x26df4c50 0xa916aa13 0x8891d9a5 0xa995f9a5 0xa996aa13) (l 0xd09c4a97 0x5b28f8a61bb 0x7909a5b2530dd0411331800300c 0x7909a5b28f8a604113318003105 0x1e42696ca3e2981044cc60 0x3c84d2d947c5300b099 0x7909a5b21042b8588c00d4d738f 0xf21340280a807) (l 0x11cff8655b21780a905024e25c79ae 0x987f10012c07c1a86d 0x7909a5b2420b14600d85a4d7b8f 0x11e3006c35eb05ba903 0x472111803623a5a60111b9a4 0x3c84d2d92111800306c5a640873a37 0xf2134b640bc6000c07c361ae 0xf2134b640bc6000c1b169ac9424408f5002) (l 0x9a1fc40003903 0x1e42696c8172c518003b8f 0x47211181698020d48dd1d1a4 0x4d2d92101788005c8c025169ad55823a4d7802 0x3c84d2d902e588ad460 0x2e41817002 0x2696c8fe2011840338f 0x239008c26b91ba3a71867c76903) (l 0x3c84d2d902f184031ae 0x8f185c71af2181b15d212 0x239935b241a30b8e35e430362ba 0x1e411c84461474e311b9a4 0x3c84d2d902e58a30806 0x7909a02e01cc1236 0x790475b205e3081b35c8dc76905 0x8eb66309af42457c3538d) (l 0x1e42696c8178c201cd7983 0xf2134b651f14c 0x3c84d22a0048b0099af71ee240a905 0x7909a5b28f820c60 0x1e42691521200456c0988f35f1840a905 0xf2134b651f016 0x8eb015d42b4246c5c486c 0x11d6cac042405c830fe2006c4d7b8f712d580d905)) (n (l 0x269c69af8c20546f905 0x4d2d95808482f0fe2006be30806 0x1e42696ca3e 0x11cffc604ce04c82c25 0x1e42696cc60082018d7105 0x1938c010403035348b4d1d102 0x11c32a015b31802080f35e0d43138f 0xf2134b6630016) (l 0xf2134b6630006 0xf2134b66301ae 0x1e42696cc60 0xf2134b64d701600c41509045 0x134b66309ae02a415091a40c48f4d1aa1 0x3c84d2d935c05803105 0x1e42696c9ae 0x1e42696c806) (l 0x3c84d2d9 0x323181c58060040102d0bc20a3b51d845 0x3c84d1ae8c00180b105 0x11c32ad871e17c8080f18e0d4310c4348e2508b8d 0x1f0473221956c46000c17c8080a01e410310c4424691c4a11 0xf21348de3000211e0d431210 0x8608e194c9ad88c017c8080f11e31c1a862188845099a4 0x7909a35d18003016) (l 0x7909a35d18003105 0x269c79080bc1b15d9a46e68ec552be 0xf2134e3c8405e0d8aedc69a4 0x131ae20066c04002 0x7c26909a2f43c0214b10a 0xf21346ba30006 0x6441122254cd0887ad88c01f05a1082140848638c 0x7902200e6b010803) (l 0x8e1956c4602181895e06a576af8cd9a4 0x11110f5b11802f10a20a23c011a31bcb5076b8c 0x1e4268d7460 0x478c21b16bb8f 0x7909a8c20180b81f0d8d5dc61a4 0x645132d802a4144cb8e 0xf21346b803017 0x790478c21051dabf06ae3cf69a3) (l 0xf21351840b23b57e0d43138f 0x2a63051840304101e6901aad747268c74a1d 0x1e4268d7006 0x478c21a96bb8f 0x8f184d20e921868dc40e6 0x3c84d4613484143185e0d4d5d6ba1d 0x3c84d1ae 0xf2135180d2006) (l 0x1e426a301a4 0x1e426a30006 0x3c84d460 0x3c84d006 0x7909a 0x26dc7ad71280991c82e 0x7910634800c1302f 0xd19c783543911466902) (l 0x11db8d43cafc139a3 0x1e5180492d643a87d5e80e 0x1a4006b590fb8901e68d4a9f10d6aec87a22 0x348e34d190e 0x792d6712dc86b222 0x7910006a6b96b21f71ae241390f 0x1b1a4006bdc1d10e 0xf28c0418d22d806a00d0ead7)) (n (l 0x9b71eb58c99d701a1acc8abd 0x1a40068756b21f46e1b0f890f01e1adc4a22 0x26d6c38f2000d40110a2048456b90f 0x26e301a42000d40110a20468d6b10f 0x3c884101 0x34d6ca1247a8dd07b8f 0x9b8c0b640190f05c408362123430acfc9ae 0x1a600c8782e2043394a80f4245a4c19b171287168ad4) (l 0x9b8c06916cad700643c1710219c1b0d7b8f 0xd38c0a980190f0d61b0079a185662d2738c 0x2d904ea89c7a37 0x3c953108348b64111fe 0x27712d71a9295 0x6916c90e 0x1aad921e00c35c455a087d08a121cae2511102 0xf28c00180b9a4) (l 0x234601fc0d429a3a362e351e90f 0xe3e22a1f01e09d0ead7 0x23023d1d037d4a80f04e6bcc1a96 0x1b8580845c7ad5 0x9b8c06c56c90f5804086706c0060b96bb8f 0x4db8b21eb010080f0061acffad3 0x26e3010806a6c56c90f044b0081003 0x26d6c9695808447438f) (l 0x26cd8ad91d037d08b8f 0x1b1a571a43900ad356e84881003 0x3654c05c8310034ae348700b40202169ac956e849c2902 0x1e518003017 0x226346e356b2bf 0x7946000c43d6c102 0x3c9c582a21e40d5e803 0x1e51800310f5b025884b8c) (l 0x3ca3001621eb60818353486c1c6803 0x10f71aafc1380f 0x4621e8f4819b1 0xf28c001887ad8 0x1371800b10f01e0d4361a18561f0c5b8c 0x7946000c43c811b0 0x1371800b07221eb648100f06a6c560003 0x3c815169886b4cad80b) (l 0xf28c001887902 0xd321eb64d838904a849c786c 0x87ad971e8f41380f 0xf28c0018879b0 0x3896b8d4812a95 0x3c9c582a21e40d69803 0x1e51801510f2066c44b38e 0x4dc6021c8041cb8f) (l 0x3ca30006 0x1e401c87835 0x4da830a4e3d1d8fc5d8d09110ae21ae25c6a95 0x3ca3010f360e3d6c003 0x4dc6000e43c3699171eb60d1b8c 0x26c8210f068e3d6c0cc346845c6abf 0x26e3000721e1b4c8b8f5b00bdc4b8c 0x26c8210f068e3d6c23b05ee355f9a3) (l 0x1e441087826068149c7ad84760bdc6abf 0xd32080d160b8971a75cd0b66 0x4db8b00e43c36993348e3d69297 0xf28c043cda2d92bc8881786b 0x1571625804830348a8c11003 0x1e5180879b0 0x1e518087ad8 0xa90f0da024d8ad9856849c4a950d460e229b4)) (n (l 0x79460 0x3c88786c476e3c01b89 0xf221e6903623b71e00d6082e 0x3c88786c5a917c01389 0x21e690d1b8e44400c35a1f88803dab9f1 0xf221e6900306c476e391c803 0x3c887ad871c2501786b 0x7910f360018362d8) (l 0xf23603396cb8f 0xd81adbaa1247ae28812a6 0x1e46c04923c 0xf23488456a82558268541aa2 0x21104ae29c0371 0x790350040bc74824 0xf221e6c00306c 0x1e43d819105) (l 0x46121e691112c104ee3cd1a1f 0x7910f3600196c003 0x3c91db8f04a68d41a1e 0x8c243cd238f04ab04d1a1f 0xf221e6911db8f506b04129a3 0x1e41b40200b 0xf221e6c0032d8 0xf2360b64feb8f) (l 0x1e443cd8006 0xf221e6c16c003 0x2309a42081b5609a30d4b59b9222 0xf221e6c16c38f 0x3481b435444714d5d09a50 0x1e443cd82d8 0xf221e6c001a3b 0x1e443cd8003) (l 0x26c8206d012b651c22205e8ec679a3 0x1e443cd823b 0x1040da8f509375714844352a6 0x3c8879b0 0x3c887a3d0d88dc01ab6 0x4613628f407b8f1ca00ce9acb 0x1e443d6c06c 0x231b147a08804803) (l 0xf221eb611bab6 0x1e443d6c23b 0x1e443d6c38b 0x3c887ad8 0x7910f0d81ac01b8b 0x43cd8b750d81ac019b442403cae24f 0x8c43cd8a3c6ea1b035803714e38c1ac1 0xf221e1b035803) (l 0x1366c56ca110d6009c72a2 0xf221e1ac012c1 0x1e443c3606b 0x1e443c17803 0xf221e1b16038f 0x1e443c362a2 0x3c88786c 0xf221ea0dc7827) (l 0xf221e00d5138f 0x150da00c4b1b5 0x1e443c01b8b 0x1e443c01b8f 0x2310f3621b4018f412c08873ac1 0x3c887803 0x1e443dc7835 0x3c887b8f)) (n (l 0x3c887b8b 0x3c88786b 0xdae283518388484968a50 0x7910f 0x7938f 0x3c9c586b 0x3c9c5803 0x439c080d2041a96c9b471866ca08b5) (l 0x3c9c5ac1 0x792c0 0x3c813b5b 0x79003 0x3c812b33 0xf2 0x21e2680182e71e1b0741a4 0x43c4d00371eb603607d71a62481297) (l 0x10f13400dc7ad8360b043607d34ae343b102 0x6e3d6c07d71a62481abb13116d6880d 0x43e3009a0d600dc7ad80101b0749a4 0xc17077 0x10f08e1b1c6aba856849c49b1 0x21ea9a3009a0d600dc786c 0x15309a0061b474102 0x4d00371e3a08180657aadcd22391ce3dd0e296) (l 0x11801300371e40c1e23b34904473a1c538a4c412d1130a4509b38 0xda04c19a354206481d00e 0x46008e00c1738f0dab6074103010e34d2a96 0x38b8c02680182e71e1b56c0e8 0x4081a008 0x38b8c02680187671e1b56c102 0x9a0061b48181512d16c0633d 0x6e3c81a39148b44c4858) (l 0x9a00640c04a1d 0x38b8c02680182e71e1b56c38c 0x74b8d0788704783b670860d2213 0x13400c0437331e038bf23b1b4af86285a 0x2694183501c8ed5f0c56e0860f4044 0x4d0030dab61c68085768704b18f8b6164060dd 0x2680186d2060562db3d 0x9a0061b56c38d010aed0e05931f16c4b0dd) (l 0x460134e3d6b899476cf03180657c17c5a8f6 0x460134e3d6b899476cf03180657c3042f8f6 0x8c02680182e71e1b56c0e9206e34042d1 0x8ee342c1ed678fc90e2ce4225d0d2044 0xcf10e21147710e2f0dd 0x475b0e34040353da2e99e3f2438b391c19c 0x2300470061d9c7ad81d240dc68085a026003058 0x9a0061b4088960188750cb73) (l 0x23009a006e3c36ad8206e340889650a1640621d 0x1341b5c681312c0180621c47663c768f6 0x9a0061b56c38d0102582ca1c88a63c7babf 0x13400c3690302a8722fb3d 0x46013400c3b38f0dab607490371a02168098 0x9a0061b481b8d02a8744b2bf 0x23009a010264073890b03786d33c 0x9a0061b48181543a25871b73) (l 0x808fe 0xb106 0xb108 0xd394c 0xd494c 0xb651e9a9 0xe35609a9 0x110d609a9)) (n (l 0xd762e9a9 0x10b9ba 0xe3d6ba17 0xdce2fa17 0xe2e30a9b 0x11804d00371e1b56c10371a0204ca1d 0x10e23b3401601aabe 0x4d0030da40c0421c4251142c053344038c7b3d) (l 0x9a0061b4818155a0871090592e6afcd133d 0x308c8f081809 0x61b40402f 0xc4dc6171e8f16910f0da87813896 0x1ad91371862eb8f 0x371a26e3090f204024291ff368b5435a3c 0x35b2e36309a321e410048523028716aa3d 0xd6cb8d13718436902) (l 0x230923206840062951ba0148238b 0x1c68468c268c368965aa698d52a21b46042d00e 0x6b65c689b8c21b44b21e 0x465ae43c81a1f 0xdc689b8c243c6390521a7f969827 0x2d335c6c140ac0 0x334625c109ae34c6a826981 0x1a365a6ae845180) (l 0x1b8d137185c710f20625c1723c 0x1ad971a26e3086d 0xd5f1031321f46e00f 0x38d13718508a1e5aa7fc13a3c 0x2d971a00c4dc61 0x35b2e344d90321e1b5c7097 0x371a26d6aacf34809da11910f66a94e065 0x6b644dc6020643dc7897360d74d700f) (l 0x13c452d3171b4b38 0x5b2e3cd18c736069013864 0x71e68c4b3f8348b39ac1fe 0x626dc79a312c160d733c460e25491ff302698ae065 0x642c36b8f12c7f5a11fe 0x640d08abe6e22643e80f 0x4671640c87aa3 0x16c89b21ea55c4b8f3fe09cc0865) (l 0x5b226c87a3a3feb522d1ae 0x35b2e344d903 0x189b8c040887ad506aa555f1fe 0x1ad971a26c87b8e 0x180930269831065 0x184621e024d8b5d 0x301237c31065 0x1ad971a26c8786d) (l 0x189b8c04088783519ca555f1fe 0x6b644dc6020443c19835362b003d35d 0x5b200dc689b 0x6e3481c6112a2654180f 0x68c468152fe164769aa 0x371a6d230ad36de7887a8f702a784521ab 0xe344d1038c2038d78061b617d4a858 0x1b8d13440dc746146c25cff808) (l 0x313468c47814358378fea10 0x6e344d1038c2050d32d519a5fd0880f 0x6b65c690371d18491897 0xdc69038c2af84b07d12a264d200f 0x371a26881b8e8c21b44b1fe 0x9a010a806f0da5aa7f407058 0x1ad971a40dc7461 0x3684b3cefb8584a3dc2c85a)))
open T8 in private def ml2 : T8 := (n (n (l 0x6b65c690371c25d60808 0x35b22680a058174a80d61fe 0x1ad971a40dc7097 0x6b65c690371c0216080f 0x3684b36128f70b2755c285a 0x6b65c690371c021609fe 0x1698964e83d83d004 0x1ad971a40dc7008) (l 0x35b2e3481b8e 0x308e40d1e2111dab38fb80f 0x1ad913440dc7c61 0x9a71e68c2c1ae6780b81e1fe 0x35b2e3c079ae460054ff897 0xc4d38f3461605d1ae678ae8222d5 0x1a138f3471802c33c7e45fcc12d25062346d2d5 0xe35a138f3471802c33c7e43dc7c97f3048482d2d20a6a0c46ac1) (l 0x9a71e68c1d05835ccf0171fe 0x313468d9e0de712050d60dd 0x35b2269c7c6001e6b99e38900a0516903c 0x35b2e348180f 0x71e645699e21327862e33c 0x1ad913440dc780e35c020ff844 0x11e6b8291ac5a484476a3c 0x35b2e34819ae) (l 0x6b65c6903 0x35b2e35c71ae 0x2d9368e3908ac0 0x6b65c6b8e 0x6b65c69ae 0x2d908ee3c36461 0xd6cb8d 0xb6551296304af5c4064) (l 0x1b55f80e04e68cff058 0x1c61fd3fd109b4ab6 0x1aaa8c2dc4ff2a61ea3dd00a9d 0x1b8c137185082bf01cb34d19fe 0x230ad304e7f5c4865 0x555185b890f47009d1daa3 0x6b648189b35c02230a10 0x2d91366b8839a5) (l 0x35b240c4d9ae0108456a80f 0x2d91366b8071a5 0x230a115aa0381388e57e68cff0dd 0x16c9038c28455f9a31a2339b8aa6 0x2d913609cd22bb3467fdc5065 0x16c89b04e688ff865 0x6b648189b35c02230ad5 0x1ad920626cd71a5) (l 0x6b648189b 0xb645d3f28c20b95ca94 0x1c62a00b46b0d1897 0xb65c72a030468d088dd 0x5b22695003c1787fcce097 0x6b644d058174a80049fe 0x718160d73f25409d15dc6111e7fcd1a10 0xd6c89a5406000a05a) (l 0x35b240c07c61 0x6b648180f 0xd6c9038c2055501fe 0x2d971826807461010a8100858 0xd6c9038c2021501a3 0x37182680701553ae29ad1fe 0x1ad92060554aaba 0x26807008714dd11b9fe)) (n (l 0x1c629e354148d1895 0xe314f0523468e8459a4 0x6b6481c61 0xc4d02e716af4c89fe 0x35b240c0a9a3 0x6b6481815 0x5b2e31531a453c148459a3 0xd6c903) (l 0x35b226c042a0 0x71826cd0aa2 0xd6c89b8c202007aa6 0x6250230968c2805539fe 0x4082300e 0x6b644dc61 0xd6c89b 0x6b64042a0) (l 0x35b2022309a4 0x35b202230b8b 0xd6c808 0xd6caa0 0x1ad9 0x602069903476af88780f 0x11844d9a4476e35c79b004e2581a86d 0xe3080813640cd238d) (l 0x38c20204d90334843d4b1a03463703280f 0x5b11844db8b04ee200d21e1d225836b8e 0x38c20204d903716690879a3 0xb6230aa07e43745e29c4245c429b8e 0xe30808136a81c61a201efc87ba1c538848b8865 0x8c226dc61a204e31dc7865 0x11844db8c34409dc7865 0x1184879a201c09c4b05371e8446ead7) (l 0x38c240dc590e 0x1c6101026c81b8b 0x38c20204d903 0x71840409b348a89ba38e 0xe3089b21ee350f82f 0x1c6136803cd890f8541acc1b85 0x71840409b 0x38c202007bf25408714e034) (l 0x8c2020239033488ec078587e4a801aa395a25d160abf4340b8739a3 0x4d2394660186d210 0x1c6101040cd200f538e390d06d 0x23080808e6911d858678fc90e0355a8b39680dc 0x118423a1c84c68133044 0xe3080820669007b8b 0x134a810e38e4726806e844 0x1c6101040cd200f) (l 0x23089a3480381723957ee2d5021c12ce2036844 0xf00738e472870c72b93c31114e191 0x1c610108e5c5a1c12c1b482a9d 0x3c134039c7239466a690e2b906a64d08b880da59d4e2d5 0x7147fc4c9732e8d66222a0 0xc1e09a3480391ca355aee290e1a3 0x1c6101040cd238e 0x2308151348ec172d04388604b9a3) (l 0x60544d2184282586e0d80b233c699ed 0x71840423b5a0a810e2184282586e0d80b23b541899 0x7184041a401ce3d5021c 0x11840a89a47a875c6897 0x8c20991e90343ae340281f 0x38c202081a1d71a1b44ca83 0x46102a2690ea82 0xe3089a20623d0eb8671a1b44b044)) (n (l 0xe30808206691501a3 0x8c20544d00e7166895d88d00ca542f98f 0xa89a20687402c29 0x60544d10343a1b44b429 0x1c61134e2c2fa9d 0x1c6101040cd238b 0x7184041a401ce3d6b21c 0x1c6101040cd22a0) (l 0x38c2020819a4 0x38c202081a1c 0x2a8f4d2897 0x46102a8f5131a543aa5847905 0x718404103 0x38c2020d221c 0x7184041a4 0xe30808) (l 0x718481a3b4386c88789b 0x62684a190 0x38c22682c0ba7e4a78d1190 0x7184d221c1349d00d1a3 0x16c4614382693a03416823cb485b05ca790d3f06b636dc638e 0x602481a1d 0xe30903 0x71851da1c) (l 0xe30a3d13687dc690a 0x71851e89b506a890fb8d 0xe309a4 0x1c61 0x347626db98dc57c09dba097 0xd088dc42440c3e80f 0x19a4136020d1ad7 0xd1d89b01068d6b21c) (l 0x23009b04ee25b9065 0x68ec4d808346b5887903 0x313643ceb902886685c4b5d50717d1182e 0x1a3b136084d12124381605d33c7e48614a0de 0x63b4d121e4242e99e0bc1be1904bb8d 0x2036902 0x66904d808 0xcd209b) (l 0x19a40108450e0dc206e355f00f 0x3348020d1ad7 0x31340216838d1d21d90e903 0xcd2008 0xcd21a3 0xb457e0b9c69f07e0d00cd1eb6e0639c3991 0x19a4 0x626c0421c) (l 0x626d0e903 0x626c042d7 0x11811e99b01014c8100f5ac1a887222 0x189b 0xc0421c 0xc04103 0x1808 0x3) (l 0xf4 0xf6 0x87ad58c2e3407827 0x26c042d9206e396ac6171a03c069b40ca135581af 0x4d8085b243c81b8e5ab185c68e931203c4c86d 0x4d8085b243d0f1035ab185c680e 0x9b010b64d221e206e3a30b8d 0x3e40e30abf18e8e948b8b)) (n (l 0x78c1081f34840e30abf54c31cd1a3a71060086b6b 0x26c0f9038c2afd530c7474dd4c01ff 0x26c042d934884881c6157e6c0d70990da3a4131a3 0x2aa5b240e308654766095d981 0x360216c89554c298c00df 0x1196c90f20718473a392e01ddc438b 0x2d921eafc07827 0xd9a443c84885c6157e6c0360df) (l 0x1b5b2691091038c2afc6886219c68d08861 0x4240d6980f3466d0328df 0x4d80820642d6aad3592b3d5138901ee34d18e96846d221826 0x26c042d934887881b8e 0x1362596c9b643c42dc7c61 0x37087081b8f34603c328df 0x9b5b242dc7b420ae804322d5 0x4da225b242dc7c606846d0138253fe15d0b064) (l 0x4d8965b242dc7b890c48054a861 0x9b4380216c9a4 0x4da1c010b648186d 0x26d988e804e37c07a5b 0x4d8b55b2af8d8903422a5598b8e1d009c128df3fe03c17c61 0x4da1c010b6481b8e 0x4d8ce71e87a09461 0x9b4380216c903) (l 0x9b5b26c47421121ee3a30b8d 0x13614d6c9a136203c7421121edc5c7461 0x26c042d9342af8d880f1d00bc26a1121edc613b8e 0xb64d8a1171cade30b8d 0x3700216cabe3624080690e71caddb8c61 0x136870042d9 0x207185acaa65a2188f7865 0x9b01040e30a2f21eb55ac970888e2063b8b) (l 0x9b43802081b8e 0x3fc438021c786d47660a308df 0x4db8f43cb4030ab9 0x4da1c01040c36c61 0x4da1c01040c368df 0x26d112d871e42da121e4771806f027 0x9b4380208186d 0x9b5b068c6fa1e) (l 0x438e3e30a1f 0x9b43802081c61 0x1573471806f90e04e03c351a4 0x26d0e008 0x87c6171a6981280b 0x9b01240c368df8c2e396a9a43468406e9b0 0x4d80920643d090df8c2b55baa11 0xba90f068b65c62370ac0bc822a0) (l 0x13602487ad98c28ec32097 0x26c04ad98c28ec5398163e01c12aa2 0x9b4381b46fad98c2b551da11 0x358c73201902b02f 0x4da1c2061b46fad9 0x1368708783421637d6c461 0x9b43840c368df 0x4d80921e41c6f46171cb556c897) (l 0x9b0b443c32c6171cb556ca8300e0bd089041b8a891d2a0534674cf8cd 0x80c61542e2957b8d 0x1a60d10902f422411c54407006b8d223a 0x150128451e097 0x9b43840c36c61 0x1360241a10b1bd181c4b8e 0x9b4383f5090de8c0e25c7897 0x1368703289650601c17a1647668067abe)) (n (l 0x1368708186d 0x26c04a1171d181500df 0x13687081b8e 0x13687081c61 0x13687081ad9 0x26d0e103 0x37e3090134868d4a865 0x21c208b663090f0688406e9a314e095c69b0) (l 0x8a1c208b663090f0688406e9a352a29c12b8d 0x230df20268e09865 0x4da1c5b237e3090f068840d21a3 0x9b438b646fc6121e0d1081a2 0x1501237e30a1242296db6a51 0x1b51d38a7181a9281a4 0x26c048df8c243d0906d3e0b4508a3a4b6e296086a 0x12b6630aa31303a01aa3804ae30a0b8b) (l 0x48981d0845c5212 0x4da1c71cb646fc61 0xa8098c0a9887aa30db0ad3aa37 0x9b438e396c8df 0x1368706f210 0x4d82f71cb656aa118c2a0dc538d 0x4da1c5b21b4d1a3b 0x9b438e396cc61) (l 0x136871c72d9 0x122591ca10 0x1368711c86d 0x26d0e38e 0x9b438b6436c61 0x231a31bed7480865 0x9b438b6436a10 0x4da1c5b21b46f86a) (l 0x9b438b64368df 0x17b8952a02cd786b 0x1368716c86d 0x26d0e2d9 0x13687036824 0x26d0e06d 0x4da1c 0x136b65c706d04837e309b0) (l 0x4dad971c1b4120df 0x26d6c90421e0d0661a38c2b056ab8b 0x4dad95ae1b41223b 0x26d6cb8e0da092309b0 0x9b5b2e3836824 0x136b65c706d 0x136b65c710f 0x9b06a438a0824) (l 0x26d6cb8e 0x136b6487c61 0x8756cb8f01e034d7903 0xb5d4d219 0xb651e9ab 0x5004c 0x4a02e 0x1d00e) (l 0x407c 0x804c400cd9ae 0x81900 0x3140e8ae 0x73076 0x3b1f6 0xc4076 0x2603f)) (n (l 0x743184c 0x2101a 0x4501a 0x6101a 0xd164 0xd1d2 0x2c00e 0x1300e) (l 0x1a008 0x4020 0x40b4 0x41c4 0x4156 0x580c 0x7e8fa 0x4dad9) (l 0x4db8e 0x4d90f0da09230808 0x54ce28d006a 0x4d90f0db18404b1f3621a91bab6 0x9b21e1b412461 0x26e30035444195b9428348a511b9a3 0x9b21e1b412008 0x13643c36824) (l 0x9b21e09630834 0x1361b4129b046f1841ab8d 0x4da815acdc84b21e 0x13643c36c61 0x13643c36834 0x26c8786d 0x13643c12461 0x13643c12388) (l 0x13643c042d7 0x13643c12222 0x43aa540787d7121622f8e9 0x26c87824 0x4d90f 0x4d824 0x4dad7 0x9b) (l 0x46 0x64 0x23 0x25 0x27 0x1b5 0x223 0x2a7) (l 0x343 0x3f9 0x10e 0xe 0x1b9 0x227 0x2a9 0x2ab) (l 0x345 0x347 0x3fb 0x3fd 0x3b 0xa55c74615b23b5c68de71625d1e01b 0x347185418091dae344b843116a784cac1 0x14d45e3c2e106e210)) (n (l 0xa54d1c610123b5c689708622d4f0dd 0x8c2a0dc6897478a782cac1 0x2309a352ae3876b8d01225dc5a3c 0x46152ae3404905580840d68dd 0x8c2690d1a9571caf804897 0x12370fea10 0x1184d21a352ae395f034 0x8c2e39c686c) (l 0x1c42bf534860220ed5403711c88b 0x8c2690d1b8871cafdc5808 0x8c2690d1b8871cafdc5aa1 0x230abf012a80c023a424dd41a044 0x1185c42bf7168e8ff85b11e2c861842 0x11855f8095403711d3750681142105a 0x3885aea695023911464476897 0x1185c438e012a811c8420f83a403821) (l 0x461348e21c738b012a806e2394765d01a042 0xd21a371cafdc5008 0x1c52a0028788fe45e 0xd21a3582e2804ad9068a8480844 0x2309a4346b5cc10e98ba024c5a398be87417844 0x46134868d4ab8e 0x230b8f08840d3a2d9 0x230b8f0f8b641a044) (l 0x8c2e21c338f1da0243e2d9 0x1185c68090f88f51b844 0x57c3b404a3b5701146e015 0x46170ce351ea3720a23c2d842 0x8c2690d1a95 0x8c2690d1808 0x3461ae098090f80d108044 0x8c268d4a38e20a3740a1ae) (l 0xd704c829af 0x8c2690d1b8e 0x8c2690d1844 0x104c049ff59c6b80a23c 0x1184d21a3 0x8c2645c7abd 0x1184d2008 0x461348a556b844) (l 0x2309a452a1146ea105b2e2d50238 0x8c26914a8451ba8416c903 0xd100920a37508ad5 0x461348a55c70dd 0x1184d13881b8050fe238 0xe20ba2d9472264b9aa0 0x2309a27103700a238 0x3adc41740288e5502d9) (l 0x8c26914ab8e 0x2309a452a37422815 0x461348a546eaa0 0x1184d2295 0x461348e386e815 0x1184d238e 0x8c26906e815 0x2309a4) (l 0xd18dd71cb6508aa0 0x230808084b0550905 0x11840438e05e84550b8b 0x694222c154241199103 0x8c2021c7ad9 0x11846e808 0x461012b6417ac1542085c638b 0x4ad935e4c5b807d)) (n (l 0x69404b8e52ab044b02135edc074901 0x8c23740ab8e 0x1185c7a97 0x11840487c5b01115d182 0x8c2025c7ad812c0841c00a 0x4610123a473a3d05e08550b8b 0x11846e815 0xd28dd028b654a9ae) (l 0x20a6bc7dac1 0x11846eb8e 0x2308dd 0x46171ce20d7008 0x8c2e384a00931ea80d407d 0x34ae38c120f0c4a80f70e9 0x1184c10d2540fc91a2123c45fd6a842 0x46171ca540a9ae) (l 0x8c2e394a815 0x8c2e394a9ae 0x8c2e394aaa0 0x230b8e 0x2309ae 0x118474808 0x8c2a540aaa0 0x461) (l 0x38a 0x2a5 0x35ca55c7008 0x5b2024d207d 0x691c6b88 0x2d305e9d073900 0xc12d301205550abf4750ac73834 0x9542258109a2) (l 0x6094ab8e012055509a4 0x35ca55c7015 0x52ab6569814540e24d1042 0x6b94ab8e 0x1c78081b03762d2d5 0xd738f5b20342c9e3 0x348021c6902 0xd200871adcd1d9a3) (l 0xd729502a69150008 0xa8090684062db3d 0x6b94a815348025c6a3a 0x540482f57d16d9e9a0 0x304054d20095b00bd5e2be8b6cf466034 0x6094ab8f02a6915000971a8ec211a3 0x14a8151bc025c49a2 0x71e0555000952e84d688e9) (l 0xe3c0a9a45400255eb88 0x1ae52a054d22a0 0x71e69081008 0xc11a40420bc31009578af96c100 0xe3cd22a10423b56ba13 0x2f57a39d3a100 0x35ca540a9a4 0x18271e8e95f02f5402d56a388) (l 0x35c694049a8438b60f745b1d05d03b821 0xd701534a025c4821 0x6b94a815 0x71ed00fe042 0xe3c0a1a457ccf0f11fe 0x52a05082b894201859e8dd 0x1ae11eb651b2d288acec2d842 0x146e6af95e23b5a88702d842)))
open T8 in private def ml3 : T8 := (n (n (l 0xa540a105712688308dd 0x71a639a0042 0x51c6b896e6afd08ad43fe3711ab3c 0x1c7814348a80cf388 0xe3c0a1a457a8e4c723b5a8b5d0e042 0x1c78c720a6906106a5768edb9abe 0xd7295 0x6b80ab8e) (l 0x29434868d4184d340d743eb5a 0x14a38f34868d4184d340b546e808 0x14a01550a4146c21d 0x1ae02a6915f042 0x5281f541b7341c84426b70 0xa516c0dd0128719e18071a0bc03844 0xd7015 0xd738e) (l 0x141bad74d1843 0xd705242c8dcc033c17ae342105a 0x6b82c38c 0x35c374d22d5 0x1ae1ba8459e2d9 0x35c3751d9a3 0x35c374d233c 0x35c374d21a3) (l 0xd70dd 0x6b8d1842 0x1ae346cf0d22d5 0x35c68d6a2d9 0xd71a34228ec4ca1c 0xd71a3 0x1ae 0xa845) (l 0x8868cd233c 0x2a68cd238e 0x111c7ad5 0x1429a467ae3d08808 0x210128f1aec5d 0x221a3348e3d4aad9 0x110d2b8e 0x4748f5b9901) (l 0x110d2808 0x15 0x8e 0x1d6 0x44 0x104 0x15e 0x1ac) (l 0xd238e 0x38f528b650902e 0x7db5d 0x38f5287c017a2e0c2db10e042 0x5287c11722a422361b6043 0x160295 0x2c0 0) z) z z z z z z z)

open T8 in private def multiLits : T8 := n ml0 ml1 ml2 ml3 z z z z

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
    else let (x, br) := br.read t 12; (1088 + x, br)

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

open T8 in private def ad0 : T8 := (n (n (l 0x80084804836f0a06cc1b59f8596206ce440a70d815c4f517094c13fb0893db0488db0488db0088bb11377d1245307dd3502e8d21a62447dd1e0528d201b181afa2ef1205c0d0f06b6cad0887d90042d727769e2160be2961dca50faa360ea32a594a0b82e0c21042289da4e954596e81ab81a98b64226c43d96c10827016090 0xa8d681b1aa5385017dc0f0110bc42f0a0430100623ec17687c4300ceb2c18130498050063a87d515c7e14a82e9206570b64892504a425825a2e916c8024108a66770b959721ce96184940a43709fa00e5ebea555ca054bcb952c2ca7ca4e01c6980ddc51a692701e29806e62496cb2d44984c1102523c8930da0bc1682013c1 0xcc760245f8a8048660bf22446985c1454a220b89da4e93fc8164a056bfb97f02217880a00c28026a860113f00e87f5141b13906050d3b8bf15d60c14242b1da0384506235c12c7612b00834c038e9b8be3997a8b6266fe2477c0c00400034dcb86b13127cd683021a2829fb40c0bc4eb00602037826a0080f2180644c4fd27e5 0x2d2054602040eb0bd59d2819172a5a40a8c04081d60660c00341c0487304c08b394098a093e03c51d67086029851953c008c10fc108008601ccbf427a2f94069c3250e9c45c069438704d60e1d2c202500a600083374a1a5097e8d80b501c1bea037f00414c1e17ea0045f206f6cd966ab34599acc93feb3145b0424b1ac6bc2 0xb01c7b64143b2f00194e9818681205014a90a095a0aa91b134055206617880a6f5909e03146504a0c7c8604601280a979fa94c4d4a11f845ca5190142f094023501042cf952c9700181d0245295442180e2ca4a0a1032305555aa597c80c184aa067a984467fb0861306e3f3c461982b3b5800004ac14101c698a425210186b9 0x36689ca4940a4a83501c6980e6d99758081fd451a848182988352047e03cd1d0397145bd196460c4a720905d000366013f862ac080aef45505a829455da6f389da80716c68894b4246c14004381b8535107a1ad09025a988c44b15100a14b48801c9b68089e0b1139492815afea20623ecfe0265e5e76601c1cda616c14c5143 0x5a10507a3192988b75f11d0be053463a3b9310b60880402a15ae1acbf430260004f483a702c530b501e0e628049d83a3298d2960c83d18cb0456581419850023509bd6421de0c4019fb1435b00f3d250d0219b614a4700140266b38746ce1ac443fc8421e01e00e7c9d238b53929ea522b5ff06182921a036100690a0e41d014 0xc8c2460a2fd2a2aa2f82d5acb7489ca494004a8b09a0a3a0d8d51e24268860780895215042f04a196a11529ad8076e40cca42aa0c9852660305a80eccf0212529ba4961929032f54cc1d01130a6968184c42d9017cedc7802821158313e4d300e0801682a2389c9a98642b0b090001b3dcb0c829a075e058c504e610990c401d) (l 0x3d897b54b8ab8553e65e2a286e184aa2d139492800a503144e664564b1fc8aa2938a60d0146a5a5503f01e5c513948256e5040084c4a9afa8052878dd065a04843232a92e2bdc8e10a129d501c00efc662d397e41dda1446328412a41d8090cc44334d54c0482f8435f0c050343c260069452cdc09513b5a621b91560b6c2c17 0x1e8f2055418032154de10d60e05602c000ad627a1d1bc37640881e18284c42d8e954c17d80413511432bfa2a2b504262069c1627a1b8612a8b44e524a015d1a40905d2184d90020004f4a9a343e0a505a0194c850ba56bcfd658a145617c173521645d1527e61e004002a68d0f58bd3d18284f4262015c3818c608d813c54b0a 0x443043f06ea21ec21d821b8219821782e50856084e0b94211820f820d820b8265082609d4207820582038201823507fe07f607ee07e607de06941f581b507ce07c607be07b607ae07a604941e781354f519c9a62ac0796d789ea33934c03d5331f07714f48101e393e7f87fd2acd78e1f97a84d466ad4517484b5550932e512c 0x63f284b704b30faa12bc3e2e8e87b529b63d284ab29094659da82540a9504a8ad3104a74208b7436a89bb0946093ed4d049b04970493048f048b04870483047f047b04772988239a165a8215975145d2cd13ee823794e59aa08d6d496548485ca5092a266ca5d8467149b1094231822f822d822b82298227b4f4112c111c1ba8 0xd65d658a7b14f657ef8af8ac45d8a5b14b628ec51d95db2b76566c28d828b850d8a1b13f657289fb2b542898abd958a143c142c55a8507154a140c54a831b2a1418d94ea13fc13ec13dc13cc13bc13ac139c26209c6cc504df04db04d704d304cf04cb04c72748261825f825d89152ab6276c4ed953bd194068a8d8feb0a229f 0x3ea5aed1e50aee47542b991c50ade46d42b591a50ace46542b191850abe45d4b4d82fb2cf6892855b05570553054f054b0547054308fb42d4b6414fd9ea0a760a6e0a66cf1184a00427a30517e85cd8b9b2cb62dec5bd8b5b16b62cec59d8b1b16362bec29782958293856d8adb157672a8abb3914291828f8b1d9c6a586c54d 0xd6c19d833b067761761761660eea2c4adf05981b1836306cbfd85bb05b717db0b660b5e0b560b4e0b460b3e0b360b2e0b268456a88cb5092debdebce1058f058b05870583057f057b2b597bb4b54bcda58a2fed2b517f69528bdb4a545eda50a2eed2751776932977b4994bada4aa5ced2452e3691a96fb489552d52d52cb6da 0x36ac94b418fc18ec18dc18cc18bc18ac189c188c187cfea0c360c2e66d75550c20c260c1e7fd060b0607060305ff05fb05f705f305ef05eb05e705e318c82ef82ed82eb82e982e782e582e382e182df863dc55893bdcb05b70d664ecc8d98fb31b662ec62d8c5b187630ecc4d83bb07760e6c1cd837b06f661ecc2d835b06b60) (l 0x6d706d306cf06cb06c706c306bf06bb3b2a1adced286b33b6a1abcec286ab06a706a3069f069b0697069339ea1a3ce82868b4a43214a0d1539aa1a1c1a0ca7acbd3fca154e1aaa69c450cfed0d684a0a4df2c169bf50cf60cee0ce60cde0cd66e943338331b574197c196ca5250d284832b83298327b484192d072d110647064 0x6e0f660f5e0f560f4e0f460f3e0f360f2e0f260f1e0f160f0e0f06ce5077f27683bd83bb83b983b783b583b383b183af83ad83ab83a983a783a5a0650e8e0e860e7ecb5404839da0441cdc1ccd07a0e5e0e560e4e7e54391838f838d838b838983878be41c2c1c1c1c0c1bfc1bec1bdc1bcc1bbc1bac1b9c1b8c1b7cf2286db0 0x2cdf574d50f5075570524150d5945441558c24518c2c5333665eccad88370833082f082b08270823081f081b08170813080f080b09a8403840183ff9fb45ea0ff60fee0fe68e943f7a3950fd68e160741f9cfaa0fc60fbe8cd43eda3250fae8c573741f4c1f3d16aa7883e5a2c552507c7454a1f0d4b3ea07bf44ca1eec5ca0f 0x5058280d8466527728209a88a195fd0e054394905435571500c1e56794495949442558c25518c2d513d40209fd1360100a881922ee81343109bd0640c0fc8a6073a580124450580f6c5011ea8629ace23af861742c263d57b51812228b8190820161a080d6195fd00367545011ea2428fc2f150c544c3f5207da25724a591556 0xd8e4b019c1bc7be08602db437c4e585d69a03c360e1c38953e2d0a858d8149108657be3350a80023450494020c01900b21c58d1450484d83864c586918ab02122a3185cab928a0a27a8242224afc480ff080511530d4be5009d13105443538559f544150e524950f500c1f558c26585d083f0b0878083b2f8a3005c0c8115604 0x442aa953a3f90b0c62ac19e9a6214a1819364145e5b4d6a687518c940c00004941358017439498aa04592d4c850b254900aba69e084408a9e2fa802bd2c54b359d50094bf9203e025f4c06b2a2834311432d2a9e4a013805131094445759512544150e525151153894630bd573558c27500c20568170642caa60ee5245950aac 0x692981e0680e2c6a570d44951f80f236514089886a60288aa49aa20a31860a01842ad0ad84941c4d651b8a8d66115c4018000348bac2341060a4e1b5880e252c84d75846820c10dac40a52601d58ac0586b38c4a4c544712135345e12592d41619084e7d4315604203e1af72c1a45596ea5350b1c51513944f558b851653340f 0x502326338d7c5203ce20f34289896a26aa30afb2b4601ae6efa80046575a4212c0ca8077e3cc3a9509526d400230a2ba830b2c10f508561c224b69a1087122ea211d196c015a212a080a34414635390011580fc0788baa28a85a892a23263095417541830042004ff95706c5058772e2280955a680f112561140154a8161a251) (l 0xc5512506d41a5001ca35ab1a94e400802d64332b26d4630a95555b906d5b40a66b3ab019b63f01e1dca8da996a28294ca8f2bb2ad1838a0100d73789421532b2ce6338d7e5e08892adce00326c122604298427b5b46bba2ca66ed105469c2f57dd5a300d7378142a238a272832a0c2f0444545655b9c01e80cbb19360a002090 0xb5310c60402a2133451c82c9b0b0b6c0eb3c54a45641481f609515506869a804e882a2628aa42a6728a6a512a3ea322806b9bcaaee2b478181aac700145100369b1c55d606217c06a885b43a95642611a533b65cba34f53000066a782a40a8f2a28a00245542a58700200b525564332b26d4634554a2d802b445d41000410ae0 0x55cde957815a31486e09402838d8554894c2072820a3a158589081fcc8507b00122d8c22a3ea0daf86697ae2d6900803140e590c9e50080884c0e590ccac9e518c4398141c0048000d17a20039acea10a81107941f50cf0808144378d2421ad0ea1308da9e58c5ea087c307d467d905428ca8549cc92198a4001440c50394433 0xd0ac0718a05b4a7044384e7fc148c91d3717d07fd4d9d529170353d51a7f4f04a251106641218261d67aa94caca2824a75491481fd792caa0fec637a910192b7024510fe87d6baa1e4932887b0d1b3efc43b91d516d40e5460023ae1303d4130e14e308c00a09001fe2c32a42a8ca95aa92a83435d523544c55515d467500c69 0xd737b5444b972c0833ea4a1265471444986d5638560a226639a8e60188b49d51b506892ad64630c72ac158479430326932a34ae18108810d8be1ed8ac011a9fc149b0a1b14460066338c80f8790e60436044a3c3ac011a80508747540e546000e2082824a2d0946283888804479935000710941b8471c0e546222c04024080d7 0x1a2b0962a50a0003e50890414150b21875a52ad1806b9bdea072a349d40402ea512c8665653a8c6390d95a30a14c201ae6f72c408081287a910a5b9b12970e900f8633284ea01a288f32d303891a8240024703051416511360c0523530c83aae241714dc345158a40f86619149f2ac52a52a92aa3aa0d0db516d52758115a300 0x8bcaf9029cfe57c952a54894b654b941a1c0a302a58a227c39a9a48ac1444cc7951cd8c5581014a292a80864eb2446a0255eb149588fd7d2141ec0601014a2020f4252aafbe060ba830a0d2a4aac619388955814c02202944aa584e43207dc3349508788b49d52d548541a1bea2faa56be1856a7900d737c55a30a1e1e4b0c1b 0xace0023e580c8449ea1807300068b85eb1eac3cb0fa8dcd80151ac594542f52ed6044194004a0a17a98a87800031114c89129ee0a21241ab4466506d4d670285f06b510834ee603bc114e9c1b405d4228c532127b2b4106ad13f803aa88bfa256a342903f17bb246d554d1956cb82aec2806b18c61e2886a25ab78ac7a9aea89) (l 0xe94459800239e68ec385c0c1b503800a79951da61900ab28044040755011819c006d4fe1c40110eaa55a846430eb207f7e0e6590e9404000115e1488ab1c006d423b0a421c0e3cca8c3203aa262f29ace35a8bc92f50b1503c20426134360199fbe6b1c55a35cd8c55833d476a93286064dac51e94bb4b51065d5d1080511f29 0x154c559251b896a9b4a898c2a31a948b1321b570c468a2faad863a16503aad90b1b228d14100a8dd88103151a141b507540259ab22a013ca6a6ca8f6a319a5baeb1357654b188aa680030f95be50a810ec20da60a6eaa263028c4b12a90b048cebb2266d63350402a0c74410594592a5eaaca0110101d540470cdf8292c8080 0xa9aab005680803008ea890114b1589d48709a68a9429b5a54a516c015a258a08030266a93a8dea22dd1a28600c829a8d541f53d0e90b019a86088162251a941d507d402972ecab4364d4027049a071540358c63101447513d50257014b551f9625415021d841b90b0ca64a6faa263128c8b0fa8d2a3a19d588863a20829a04d 0xa60a1aac18a6164c0422509162840805460668a5855075207c4619b2cae518f1387d17c34d060085413129474538d4269683a800ecc2ad59adb2fd40270cab035766a6cba50a87228d2a412866d1a56b17b8063d2ae62120d445f821dc4a8d3d841b90b20bf6a9babe421508d40218122cba972a9b2bc80c8302c4822ec82a97 0x4bca9c297cba190eab504954ed65c50ed49051c544e34aa3c24e0c05308305c1a08b54160a04254b9566947351c967b518c5659a099cbc08b7d565fa828421c1e56800e1c44c6954d96cafa2d2852e953756eb048d6ab189ca0188eae3a824b302240ba846393553954926100eceb664c006adab40401804a550808089424508 0xa1903fd96b501e126b792b85303d51e03da89c8914eea57012002a63cca83f922a300020c88c1446583d55304325f51405e28eaa99b8de0a02751d1429508a10e0aaa72a6b3cfca7729d2a318b2acea804ee7a806b1894a28aa18ae5297ea9e2845beab3095131b16cafa2d2b52f553a56eb108dcb360100a840851878bfa07e 0xe03c14d0d54e94c0520143371be13310a142a56d8cf2a7aa98a9d4a0d0ef51bd632fa2d2c52f953b568cd8d806b98060156eb148f2a5828c2a2853936840805443685943cac82b212e0c90b9a0a609a2667701459788b01e272a6b380ea6c03387029573167216302092a9b002a00474509d429530bf29ee10ea153107f435f7 0x53674c03664ad06ad8200082928080a942c51014a25928c4c270ada08b5509c880ab01f80f05343d53c5309446d8d9d86699ab8de010f143d584f0804806366c82568d7308c65f45a5cb01aa7ea7628e2a602ea635edbac729eab8446b84698035cc13012898119e4dd622f520233ee43814d542a4e6519244c3682254e44a47) (l 0xef530d6545421e6827ca0d0f455015131c94220da806282ba0a998c4acaf9aca2f62b46a3e2d08a3a2ac62ba8c62fac60b8a0e27e4da5244698f729700e114a1385d18205c228f82e2c230f815856b15d053a541a1e4a9f2ba6a3d28f2b412ac62aa8c62eaa26382ca4a312b2be6b208e4a0101016296eb21995978a31bc7221 0x7351d560754dd56afaadbacb264aa82a19fe0d80fe00a8c61082ed11ea44a81ca8c1354104ca8e62d040628388532a61a0448013886e0001a1e070f612ebb5211be20146ddbd0b3dac84b130160e6af5abe4a702be4b3aa902a3c07f52f81ef81c37027002002a63aaa68023da0fe6d6c75530541320d6871e547a5048284494 0xb441281ca8ce002806941b52694730509e04458c96645210d924e07018d34c0392a29b8138a7b800a9868b845b0b947b51e9430538b8316d488151b773e2c4c1d14c4f058f62be6a2228f2a70a8eca3ea85ca3da860a83ba10e017b54631815a45009dd65955462401ac765628a8b0bcd689aba2a612a7ea0d0f55029c1c544c 0x550141ff451608569554454e14f651d97531af6dd6615094420113d6020200005aa182ed69727a08a525020a81060ca46ed806e968d7305921a900a5babaab3208052dd447580008e75701591520702a23883fa88e3710c21212800628a91821a884e29ee220ea506166826683f8e67a0ee036a15aba6b710b07f08444c2294b 0x90a192bb0a48a9b9bc08585a9a1806b18a6a2d28eeae9a990a0ff80412295abeab6eb34a2ab04aa8aa9ca996aa1aa7cae1b4e0617a862a2e234920a511e64046fd88ef006d11b3643ab46b9b18ab09e299e8ac384ac986011563258d147c50bd43156506ded23fd31018ea40fd0ca482da6b534300d6318c5251654615749543 0xa31f9507f1fd483008283254c7508147e1e8a402826843e1c44c77545d54655114f9504990aa2a8062aabaaaf8ab50a40ad12ab18b8a3ca8c6322b505691a41206105c2b8230fb2abcad92baca098b0a002220236c47a02f50c9494118a00a020f32d31bb601b4572442b46b9904a5cac569e44c834108f30640c1098a6b104 0xcc218032320c180402290aa329f6aebabe6a1a2a4c11024a8bc4984c0495019302814db528aa687994aa3aca6b301b8118a48af84160bc0186437c4d0410ef0c951d7c7f554c1a57dd4c22bead9ab6ca10fcfeb3022606c7c1478560df756cc9f51784eaef82982222c58c260014af03c08651204c2ba4eea0336d409a9a1e01 0x48f500d7300c22b2c28c82192b2922a4b282c05000a94aa010882828c7e210e0920d48450dd43951090cb472beca01ac6318b4a30a8d2a898f8a8e2bb4ad6aa98aa5aa92a7f28fca12a8c4226409552188214a5a0946444c0d8f9a8f6ac1bf4a25ab66850a254694cc55254ca51f8213dd547544c7a51f15ab59d023dc2c2281) (l 0x9904a422c2cad9aaa2aa82a9eaa32985ea2b6a2e5100e35cb37764e3804920514c5a80a72a8aac238a1d01206db923caa1282c178032ba040a2f2ba08805916aae80300a0dceb96e228045294255421cda20c0d9a988ff376b02288fb2142954cd51f8a52a263eaa0ee0c2ba86d81d63faa3aa67aa98a1328e4ce552d5bc5241 0x603ab6682aa08238718a0a216010114489b53dbd1bdb5b86aa191090f7181a9696c18240195b311931c5e86c0d023871810bc3db0282900ef50123509c5dbd385a94eb704858e000ea110e8386c2b5717e6314544600e80a0654855cb26b018e4a9c01694a31f815a804421fb38187aa1fa884032555a35ce2d514890709be8 0x160d4ba135170390c3ad815e30350a150111c0c68096d00506a5d08443a064615c0e1311154b51792b0bc20df555d4817f0c555e48064ca934ad1ae70daa12a0578851321d489549d5e55559554536155550c1512aba4100426e035183048a62b083a1c50645182018a1aa8aa4a99580818c5e50100423550c88020d42ad4c83 0x16add2ab0aabaa9aa998d15a300d7387540c2aaa16a9600a0aa2ef80184c276126a4a2c629881bfb319298820f0d9300da0882514cb5160791e95df05405e0143654d7557bdd41e808942f5c381fabd4a01285800d6318c6551b147451a0dc0a15011091b0740515800b55394d64c20654245c1cf930a800503a0050c004345c 0x1c70485806e0090d0f0a0130da555d55ef00866bb1e0721891f075b0aa52a8476b40828240e01801144651215bc555d4345205c9f500c9d52795a35cd2b523561f537555a554866a7a865ca5160c81ea464a2e5e18aeab71de0a438c80f16b020312631182c2d7c5455938a98e15159e10f2355211e30ae0639f8041222644a9 0xa68b80636a8651323d49157b555e556d59239125e8a95f0620bea2ea90854024acf18d8b540705445f8249c2205e500e180a0130df55714dc51b8acaa2646a91ea96a8c63d2b7ca018d6af5a8f0410716a7253d41c82804c44e524a08ab35d0900c569810c048adaab0a318f2adea806352bd4af90980ecaa0382c23e4124611 0x3c8bf060525d44a513152f5205c6343b00e0a63c26851c760608c18889e54103404a45bacd095d6fa2b8a9824888907285c3084bab96a0900dc95540d4c45a1542268785004dc6f5402206051e04f2c501602400334281870cd0f2dd4124ba894a262a5ea40babaa88a9c2b04a932b50aac63a2abde1c28c63e2b80b2f06e210 0x48441208581c030706c715127e1d940338aba80e534e13139450589d556558d43c5e104aa902e19345ca6568e5a500d631c547850c814e590cd33558955f555d5d2ad2893b45428b126e5ab188960e24689e32514e8558150c2bea09708101266188afaaaaa1aa9600a0ae2868a430b152a542802805163354c22250aaf9013) (l 0xb60c122855f50086181aa126c0329d5a35ce3f58a1561556140af26d49c513d45159b889928a9a2be4ae2aa2ca4b29ccab1a9e6015915e21c29602d54ad503014016030a5e289433bc388aba188af22600108824038060160eca0029c0a30a80ab2180652aae713aac2a1e2a2649a92aa9515d4c6ac54c713c15b50211ac86e5 0x5571402536b010740f4714018c20e82b8a0307850094047141a87a108f191094b4609430281d11237ae0627a8a4ab1a8bc9665e1076a902eb028049d861a6aab22ac4aacaa264aa92ea542f866878c6a03a806d1ae714a815e017cd5f2b2a825a2c12b9783218018c6392902a0b28e5b488947786b706351894645c608e0d4b4 0xacea1919d67054b8018c63a2906b620e86e08062d5960a0427a8253d10a5b9e1b1c19144c11c1a8998745abc0f5093601b46b9c82b152ab4a76a9e60d2ac8a29a815e28acdc44c9657d15c7558d5185261602b328441b500acaa292ee00b001ac639a8f4a02052537564332b389463009471518b1e155640129c4e256e895078 0xda8e7b0cd5c53cc52502bc9f514d45559b889930a4d2becae4aaceab22c4568510804545dc01600358c7551f14060f4a32a0114b153915b86e29ba00c1e94e8008a022c431c3d058a8957244d25c604a984c0d44cc3a036ab2aac8a8caf86b57e0628a8a8aadaf082654817195409500da35ce2b53cc1c504acca057805f5584 0x4da815e0104c6417dd52b3faa80cf9410a5c02452940e8865445251c3b0a00602af07546210880e0143163a6d63530d665345c6954b9a980631897311ce3b290aa25bc25ad1aa18ca40cea259d718963041e257d61390062aa0232d6358b0256d2e18e7270fa2c95181600a00ea81c38ac6a619a2e060115093601b46b9c58aa 0x4565205e7a458d716e0b6c4b025ab2cd5181600794120c40e2c8a618f8a0329ccaaea6e8c9ac54c70b0acf035901087451c8181f1406512ee1d76afa50808003d64578c0e0241f14065010b229e830cb004c3a15c6fc0c5351594eb5f0cb3205d655345c67502d4032b15a35cd3958b54f055a155c51cf619abaa798a5695e10 0xc11ba59130858d1d0018090c8388a24a894ae62d9412fe2b94af51992c48a0058b642c60128234cd532521bca8558d442e4a8142f09aa86c00836a8d8ab0a12f635144cd865ef9c658401db6b028246a078351660500d631dd47e55fd5400f8bb9a0c940653651ccaaeadc937464d6365510d84192a8059171a0f8a032808151 0x7496651ca59509870bc57d4120eea1a2535b553d550953c51c154050d80107658b9072a1a06a4a6b62a74b660da47d631019baaeeb1a563846406355c00500b4c18cc0804908038aa37e498d47cc023aa8e8ae3af2423853aad2a9e2944dc502945c13d7623a0aeca8044c196242f009411a6ea1d6b3a90753019ba234555c55)) (n (l 0x2b4190ca35a8758c575558bb6ab601e2e03751b880759021c1b6b784b3286015001ddd47abc2d7001695a0200c03a28d0967486f89828c18460390262c29a86a49ae4a399a81e955550ce3d4b81806ec95a4788100e6a342b6b3792c29701ba8dc52c07c0061c1b6b1e0ce94554fd478524d705180aeac7681e0aab29806402c 0x38c69440a98aa1e04651a8f990de5fab0582cf140e2dd86a14fa78a8dfc5a80a0e6ab806601686a306772b2582052215484520579211c437cb4551d56af359d4a52295025003c8b55add49553953e55214c7500c6f51b943aca2d1af2ad15c1bca8dd0188dac6851f23a0030f852117001c6a722adcaf028209687ca8001a518 0x4e319d0ccb1e7959b485e0f0ab5aa8423573c203e6992154845201d43133e7217755dd63c2c708805205425760ad085a532042ab7854abbf1986cb38266cd535379163b5589c6b9132e4a94660401a8f9ae59caafd2b159c7b60c4c984c7aa3512916679ab077b43bee6b51a9378a783f2ef48e5539946055c14023c0a7eabe8 0x106b3192ea35610a800e190d0f9ca6095956faa4040911a6f893272a8c0ab829646c5cb3920d68e056968d23f49939546055c14c2a82ad5e718f8a4ba8efbf0c21534b4c9be9cad082a4e316944d18126f89029939557055a57283690f0a69040a19c42012611be6a9a987c1902b1990de42abaea5ba900e793cd32732a2 0x4064828095f806e5619c601115558066518e63c6c4d5b838cd33d4e3b508efc8e242a06d4198c0b380113e2d6a1a11aaf4a8c0b384b13e4341a506ae2123167c55c140a3aa3be3e04251196c82d48e33752e026b134e50f2437c148601ed7980d08e15912580f8189048c52e547300034a3504990aa422902a403a94ab578c61 0x1314121156001080a8aaaaaa7a866442916a462926c028d08815c881507c187775c0260026fcad01047a88055c034202d2ce86a21be0128c4955611814f50cc62d5355354935f948655c54300a8e6826ec26dd642a35e382dfd09b36c41c17245b51c6b9409af020018432cc6740d0537d588130aa2f2793025d8de96c446aa4 0x15335abc1fd9c9b8b831a9aa007918af1aabeb256be2a34201cf153c946c528f26ab2806a8ab7c48d56b714d55052c8f4a3da875ac497568cc3573d5a4532958555695545988d88565e59c10e44512858a0122d78247829e2abda8549090d0a052e051eeb5822e3c2a352ab019d44d536569e09c3098a19560a928e63328c4b5 0x58671f10b2270e979539109d30540c91ebe19a58849152315f3201c340980cca24a6ab292ca43780c139e385786522a1396b414d8f2295e6538e405bea1294da520924f391101aa205a028d42d5e151cc8061b4a2c28cca72a0292d084e386651294200e28f953e941278cd5e5b639248480a5c221e76136e4347d2824fc1a52) (l 0xead66ab0a0562aa100364e088601e0a013ea3fb89d73843c4e4b3ca069707a801ec1aacae2b984aefa91ea49924a6bbaaeab0aa10a816093114935345c7c51f541361d5585a0af0a0905e48a82a114af3a9c601e0021a9ce8228d0f153c946b51b157c59050de96e5930540dc825dad887c6a64ca9a2b23a9c4e242728daac8 0xa6b23210b3690c7ca01009e3106e48a9baa01131c4a13be38dc724091c571a81a3937d90b280ca9d6a42de834122aa18070437c13b627d4030d0edaae486d62d55d540a178198aaaa1cf8f0664b4af2b38d0bc21957956c846112335c005a205652050664e7042aaab57a86651be0edbca107aab8aab29860078a8b820c8122b 0x6afb381b1aa09eb09e72c6faa96ca250735390f01100949da8bcc90ac2abde840ca286582825bc0c6ad2ea706aa05ae5c16a3d6d133154c7553d559504d8a5acbf0a3c056534d70419090161f52e0572b35b28f42994b59806500e38602160131d5e156255585a8a05864c6524c12502c815cade06362169201985f60aaaa92a 0xd92fe0902f0333ee11cc10b57a8643063572b4aa86bd88bb50131f2940128a821283d012738b02924299cafeaab6b898acb0c13e50d7f24196aaeaabde019c6216110cbcaa6929a2a3924dfb5067c5b5008a4c855795d7563555c56b16e23a237d066742ff120aec42d94b4558d62401875c44094118442d14038b5178239821 0x78e5085d400f26b50dbe004185064ca99ea398baab0293aad72926882a05924cc506865280026d412b22abca4d290aa09b1eb8168f30ca01a1421c2b2042cac72ac2ab1aabaa31d78a5b28c6a01e1c90d5320d50056756c050393d8a27bcd07bdcacb33243aaca811248533961c5ab54060ea8bc4331a558601ab80de6bac88a 0x489857547c574aa10343245e508919ab07ca4728434ab128e6007a86df04c155d06192714d252815b150680016752754a21a2e198449e522149304d6356495615cc8f5b44ccd540b3099ea2139d5c5952bc5200f22b928c224662da8b8a9144ab040e508615615581565557d498526d49c50cc7c56eaa10341baa582e091d1c8 0xf8aca8e6e37940b4913a806718bca2170c3131816713e00481561a1bc13f613ee80d5c1403e0180e76418350cbb530b7818d635d4e185003e03534d5ed559d56a540b3c9a4a4984419f18d4d0577d4da565556456d176239b6d7fc1d2abc5af55ab56d568a58a55420044f98ac70a95ca81e834556a4e29462eaa0542ac1c6f0 0xaf18ad4430bf0017c159855a55675e4867796498f8b205eab7818d975e0c5ab2d0100acbf209ff298b3d5543f0e2d2e8a316515170412c4518f3345f28d6a01e1c90eead05554c8b54215a5574b8eb1e06fa89c00168a95c3595f45a0ece5b154023d0504ec14c1d48181943799501e0149414d658154122816355515345f4b9) (l 0x47b9812aa5a0a1900ca33ad1c62a063510bb51c6a8605184641437a5b964c0976b6231963271215036a6f0319a46e561b87fa9c3aa0078caaac012db2c10a6aabe4ab5aad2a61bcb24c720cf8662121bd02d426ba9beacd2f67f600c59545018ee504955ad64b8216a5415480578d5b8541962558a14ab5049b2a75a188c2b68 0x6738018050e853a5414fe3d0a130208a00ccaf628f0b5e4100043d0af9918a43a806b1e5c4719639e4968631dd6266c2adaab5aac4ab629bca7a1ae55854ca0249354a81167546b5f88a0f494822014e70032494d1be7c72921446acdaf84764b2a85488804ac58a95731416045c8052054c3518c0320921920a86adf58a070f 0xd49857d564750481430c901a69420944054a00256f5e8005a145639f61e0124350895144ebad585760814c90b7ab3ea4aa91aa0901143523941e0a0306cf2adaa3ca6a81b3915c829290440f1ce05e0a2305ffafa5780110b1e53540d8287c286dbf2e702f0945142e579b72029ce006492949f20dd72f5339b64ebc40a72ec6 0xe15c6f0603aaaccabbaaf8abb29d0a13ecd32c93aa4e2a5430b4ea042a38a3c20119639e3c40402a1d60305a9572bf68860d4c99fa006687520227069999696a73780f07c09a942424b5452980725a986a4daa5469540653d0db2924a26409351a808a1c56394518daaa1b48acc0664b4af2b00cc05a99402a9ae48689575500 0x9099a981406a0cf4f00c55147ef6b610741634b220497383eb217c065002594114198cc6a0cc7ed6a40440184300393d4c550d3f93526259130858d5000451d03eb018cc0664b4a1476146ee4912caccaa21f19cf0198146f5b428cc32f97cad1815e618a2f1d4e3d217936aab5aa93e2118ae08e8d99424ad6e118c0baa9e86 0xc651ca3cb6b00465ce78007987c18d4e4d785345d7155f54d33a557057e9620037d8e1fc6060957955dd56553093ca950d2d42812a01e55726a1c1b88db5d20004291c61a800148604805633054039357289c074450870ac883e17e5661b9078fda8253e0f2b6e0c03780201e0047cc91500d1c6581dd001ef01762fcbf90733 0xfa865818c775cf000f18b28c4c0eaa3b28a6ac2302f6a4fa9e86ed43371bca202422b129d6a699c57a55fd579528152a10de7939d4e858c95aa57d15c9502d7a6478b795bb20493009310a4f2eae6d6516e015a0a4b0205cd44c064fe5e49728a000839a18ca8f2dac0119739e001eb5631626092862822a80728040316260 0x4d0a5b3461a1300d8a37a8e2aba2aeabc72921165ca0916545d49156854c150ce07d2069558e4f4260c450a801936bca2701d11421c2b225a63e181514ae150f71d6730842b180729a998a642f4059d04437947cadadc0136a01b0bfcaeb01000729a990a1a780c527d714294d272c982a01072e92050410083a76f9936bcb2) (l 0xfa956ab2b8ec14ce3a1d9d598c675632a00ec2b0091ac5441ce80440a076a8496633e9403029502c7bd978198298d6c0b05803a54ea56b157f55e94262f2ab5781ab3982463519402e2296004804acc6330201d08454ea5018c0ab5c03128a1c0d5aafcabdaaf2a062b86b39804633b1484852f91bf1b1200a47ace5be764bc5 0xa4b529e02d60407851890ba9b4ade06945ba9dcb598782f0331cc571d463439c4261b0ca5bacc61e21553b945ac0835c03149afca2118dc3f5fd41678dd5af504179802aa534cd31c0f6a5352928a80a28b7c7a51e0743a30181a25a560d5ae5a6bcca030381ad55f542302a81ca29add51725192631890aa9dc8514392b58ab 0x6a1a2cf55c102bb559ce2b416cf51f101c1f3601caca29dc67a9eea61f36834f1450ec46029cc11978b4140338c42cb552e5449f3bd296a197cda30819404277a14c72a007ce6130ef582557e574d5c9571bdb156095815188fea092d60a0199ca7b2b60a08abe6d1840ca05628c45cd02a8b95c0baf801b30afa4c8040537b9 0xf0a33a5d512807074a0985b18555fd41351c8fa8f140aa188cd06b495a868021ba05af9e466a8061a24651880407a54ad7e2eb30f05e0660fcae72b92a8738041643da8689594080a7b5aea062936015c3f81d4ba4ba23ed52e25abcea8416fac030f05e1a338cf042165aa972a77aba0a7b2c12a24f825885460118eca3f2a5 0x2b01756d31e2ec853fa5543da1585aab4ea2198c12740c082a1f31e3c2b10f2a15b5c03128a70fc735854a887b42d26300e205668200b5569d5a8520db8b8023400061d58f562151cf4cc1670c9bca31c80adc2801e2918ba0b082b16a695dd486506553153554030d0dba830b25ad040716d2e40258c4282ca518cb0600aaa 0x804402a92a64a1a25d5b7940c370ae1f8601ccd45e797c58b4350992ed400c403cc0d133acbead3ab50ac129876e2e00000d9b70ac3aa39e74a158097f198103020115496dc5b7943000642a9c678210b2f14c056e15885127df368c206505496dd500c0e434879506540b6f18f05419921586707aa8fef90096281f102d0407 0xf5081412014cca6a28a0483b1186c808ed8050dc927a986a981780880eaa243c2d48195d02b092b2151e15163b55802f011002687ee40a160022030ac60181c128a70fc26310a812c162d58a979f4e62b8dede0ca18ea58a824e7518dbb562d4fc508912a0e28ec049632d81c4a9628062a1d21b72a0d29d2856025fc3b440c0 0xf4490e796144a0247c4019941f366f2c2ca19235423732ddea381c3f098c6adf5b25cae8549a3643493d51d51e88700f8b64046756c22034ba1466a4f54f354e2985805abcf241318d51b7cca5debf560eed4af501c0338c42cc453214e2cfb5861449fe6d20aaa98eb2395c6fc4c42e02b20aefa842a80a8e4b5536564300db) (l 0x6cd8f5473d760e601a6f1cfa5b12c66a055387d78c563353394b752e14b626641349dca74282086374d5d0575161158eb003c1281a9261a565159256455075709572c0a920a11a83015462d87e2844ab19614f8a2a7c99ac5ca2a6c0c791abba2c05009842d947a0ea8f44383640473dac704ad41b42a5d4c03c044098c6a 0xa9c59fab732a39f5caf48a5a43f2fc8911a665457fd5045c055db5542adda920b85d0d2430a15569103acb949852824e451d2d532e163058315e1512bc8f5dd0cca80442e53951423898ac0716d00812c2506f0527468c952b21a01c648e2f863ef005a5b41008a05b42accb605578080aab526e1fea72ca0a7716ad08a25024 0x9964a55a806b1f3ccb88e01c43bac4d9354114ca172a951c353d0ea2ce40248a848a2b01c3b4020d62f25ae5677501bef6558b15864d13caa02b2d2a0ca18fd085c10abf5ceacb07a1c59faa093a829fe2fea0c0ca4faa642c62b192c66a3fa16825a768201147d89e156c6bc3100402431eab9ac68713c7a4b4b39a8943513e 0xe75ea83108047725dd0ec1c05a2b6ca0122d5181d008ed87402c03302221ce7129c6a018c506532849ace668784c655592568974a7a1d65049a65daa547154265a4845765402b00903c4b6ba75c83a640ca1c00ea088581e20ec0480eab605e00e0249585805639525b9028061e619a1fd2a098c82b05c6f041424b81840010f 0x622568e163c4cb450f979e212a4b2f1e8203e6018eea4b526a071030b097ca95052e42852a013592f09933757030700196d166a0a26692920555b85e533ca93fd0058e5c439021cd29e02d61e2c75588ad702432cbab8495534cbd54a8e3a850b5910af08569a2a0c42c94567a3603285658706c8a88111dac86006b1bc438d4 0xfbfb710f28802d967156e9400186ccab94b1a19d5158bd20708a2566dc0385605718961ea8083c472256b1e2658aae5c96ae278adf0041050c28400fd5f393516aa01f3c4700e292d0ee90a5060399a804da4bf54a83172549750a945a2f484022815b65b07aa020e27ea7d422fd68a512812000366cbab2aae93d0eca8e66a0 0xac33015d61f765d67529c63fbb38310042228729941ccd41644ad54526d5c4f41fc1219149e8060ef29a661ae252a145cd50b95754bb01c128168ed040228211682cc6b2ea00d633a54ed5128015f14244686cd9a5661602602a18a7a1dc5689533060399a82654921912b049a660aa5472d42c5bc907a04a899a12415cec595 0xf5006a6fa3195ba342a19845d050c54577a355232e40afa3dd400cc87b28c9663f2e5f5196395a855f11be97b4101fa1aca00a805ce50bd56a3c03ad5982eca5e5856bca1585cab78a018854563b40712ea0c129ee832d5aaa01ac73a29d6a77ab18a6128bc9db5645434f88a1ca399a826d5034516a290800c5e4edab22ab50) (l 0x6b15135ea92457b4782804de504990add0337e86d280aa01bec68d442e92866aa42dac0800232e6648c8bf21c90066047ba06b021192465993a947ba50009f4d5075f10401fb66d292aa4b2a309e835a69d5181e289651883ea0219a3d33af6e56c180c64a402420354a61801ece2b40a6c29aea8e78689214a5f63f48b0bda5 0x14dd56e8042afa97b5163937e8fb1af56995d550d96a2198e58156b3aa4c29804a0013e9810a4c583c9422702864ca56e819bf4371407500df634aa3175143551885faaf295a6681d374025c4392020523d300986cfad05ad53c54126fa844c956e819bf436d406500df6348a2974d43455fd400cc87b25dd500fcb97d4e5925 0x25630220e83615c95cd8062eb82bfd0005f46cbdbc2895c1f7594024f6140feb0b92cd931c80a190d857254963380c0eb2b52a31d90ab4fab444b2857e3f4c08222ad3a86eb5920805ee515f6b582bdcc0a98d664291d62ead5ac989720971132a3923612bfebfa06b008af3134a4daa309e8093cd433d52549c2a2100ccb537 0xb41a92c0c052afc7e9c64a0fa29141c7c650a94800da6d82b0897e59b3af406206bfc1198441606443e237b00120792e6b49b50ae37845d956b15a95b886651032596a943a57c558c03894d6f08d5500b27d724bd6b21f2bad4d8a818ae030699e6683e17301ed35ca192b62e0a110747e0eb9d626459b1bc00de0620ab79b18 0x7e3f4ca856c14405d0a2492b8205768ea82422bc2dccb31c0838a2c3d3984c4655ab50fd73219a0482fb280412f9f862c2c1006377547fdccaa1f283e8a75071f1948a5200204012110747609dc2eca702dc45838286a6816f9cc264c46a5634571bc22d7ab5aa1eae2433388c5f453e540337d6fc4cc76d4d319a878aaaad14 0x514414630cbc8a22af5035165650883a2654c2aea08e0041dcb31805ec6e5426148d5f390d633616828728c60978944350883a3f075c1095320122cec41f455a838f8ca85290b9aec5668070cf2829baccc6e54a23eea022831bcb141cf088655ff04dfaae3781000bf0ad9ab62a20aea43348946721927657496d750c0012a9 0xdb856d95e751217c251112c97e146327a57141c4020f2598cf9532a56d7a80083c57760440cc46f62627452657ce4358d141d9b547d50700a78a0936d6b288a885e551194a21e572c1685a8c6390c82c5cc2a3d5238010656782864eb82c4c291bc075ea651080f0c0092bd7e3f4c0836abc9589c410519a8c5f390d63009b4b 0xb4edd1b2e2c6c887f6c9c4f41d403bc54d337d7b544100258a94828cb4514c263d898933a4915b657a544a5f8866d94ca54a41048441d1d82770772cacad14a547201901449598891f4ae2bb45d9a3294ccba82381bd1949864302ec9586f1679a8660cf86000826934f9422197cceddc86b18208dd58d96d2c1689aa1aa4918) (l 0x900900bac0408321b6aeeaa540c08d71d62c8c0cfc7ca1930a0428840068429e834ce052095507a760a09432545343b8c4cf05b29658590952f5067cc40b1f0f4e790cd42fda84434f6705ba8b5fa6041bb57a97f2e14ad492016e944b5081308ba6772bb840d76f1804c12eb01102043a0da57715805003ac101b08174c17d2 0x802c9e705116b275a9c657b56936f16d37115bd52888d6f166157fe4150484432b90cdf2e02b7ca272804ac601c2f0ba41b0bcc265178af768302c601d28a86aa12a7a1141a67029c2a4107a7749e40c09142680c161cbca7bacb2a272aeb5c94b25a4dba5067cb65f8ca41e5eb5001433ecb288a974b78a262bf8a962944320 0xaca9aabe0a5bab5c5755e75571451504b64a02aff58440240a9a9376bb62039a56749a128aa72a351582f81432ee3ad06559153554a94d554d15ef52d95ae2b8af32ab6a2828050053cd66300c4050891e8ac3a0114d650499eaa1aa30b6059ab5c56d5e5500d55a50089ea0fa2e141c7c65aa948e98c1ab80cf0f859a2dc2f2 0xd04598c0310d42247bab0e8075365422092053d2a6c2a6eaf92b7aa1d2cd88ca5e580b21ad4d6b1c37ca6c2abcaafab92a197097fad04536567c510d422411049eaac3a01d56b7108a6aa42d583e9194a2ced6822001a95d55797bd42cdd9d05998d8f20528ca6aab78b7162cbcc4216561e761037b5de28b831a5ca6ba8b271 0x83e95fc40fedbb57155c1500ac2a3104bccf59b15040702d3ca62ac2af62b9ca2d2c6d7a3ae2d1c0dff78a2e0c699abeaa2b2814a6e28b430a1eb128e4220905d19cb36a18804abd6ab0a8c412013614a4292ae22974ad716057a9408557d4522a29d88fa42cfcaefcd883477c91a1658064ac81de7472d5c3557955f56d17fa 0x2520e1b50090028053c04685268af80bbf401e596824452820036010d09aabeea2cbb84ae1ada09410458ad355345cfb4a72b86a0e0234f2a1cab629f6a1a79f4a7e29e081221ce8e8286482b1aac8b15a9bcaf729240c57195c7593d45857f0682972aa428aea05a86422c4233d4b8508038a5a556a5ac0a3a9f48cf562537 0xb12c28d8b575406d005136700b3c57c8a035183048e2bde0a83282682abaea403c04a61d96b342c0cb022ddcb2970a2c3eac5289978aa00368412b6166f49b2b01a480281a8748095366780212bcb6a3687fd46a29aaa72ba8b01addaa8129069005dca4124106c291c4d99e06a480a900eada60b16a6123e6e4352bc0249916 0x216ce3bb67d635216c6ac1bf082de7c01859de6a294215da5a6145afa07f81943a024bf5825480746b2f946378aad6eab28e6e01207563560a51304aac96ac1776aa009c55e4a4123f51303715fe56111990888e21bf1d2a00149c13843f124ea232d959d0942be1cc37148e3060900238ae9b3c34c5a3a0c21fe5f090b5b782) (l 0xb00601e324d8067acaa0104051aaca720e3580d604507829a6c42145b7bc550e2b11cd153538d60559701146bbc556b738d41e1c80f893aceaa2f53a21a0230326606c1beb35a9c4a0a15459cd11c9ad50dfa80386ce35420c1687ace483a17eb04a9063988944c78885b58e35815462d5b57f555f75d573439940ab1ba5c1e1 0x70a73ad862e2c2e1c8228b834084c16f0500b62dfce17382c16ac92c1eaa9cfcb0a28745a560c518c26ad9988b072d40bd92605359e422154f0bc753bab7d498208be1483480001ddeea41a40082001d87c0099f2022c8ab129073c28b7b4dab04a9c2a6b2cec8133e145bba1f7b51404310a69a18a842a12b67ac20a2dcc842 0x9e50c9759caa592e20b8f4c4ae166b09c2b4a872e323886fa62a9e2805b38b60cc456cee5554dc579fd67158554d201b884f0d8a1eed2da8b082c1eb06a8e61653bf64bbc2eb720864e302450403e4f2b3e350be3a66b71170a828721da3ca4390885f4a037a55dc821938c0914107109173aa2087c33151acff033c944e2e23 0x56d4021d0c555a955f5ee1db0725f4b7da824f01fca8303e06cf315b8b3229fab3e28643a2d0a0127a4e408341d0725f6b031c2571071a8b9736fed02b68a05108fb8fc944e1c2d3153096b300b678ec5e2f5b15b24ac82dcaaa99a2e8005c98885f6b91cf8ae21b453315e03e0447e37ab053f33f06daac4be5a40155a53095 0x36dab1eb7d2df6a89aa20b31abc4b6b2b24b07ab2ab0929f8a09cf6bce47f26352f045158d5b654142c4ab1a9caa74287420105a91c4207eaab2aad2ab6a6229680102e6c8029641a1e6a9d14eaa7950403e384bc544974c567004aaf35118016c18763110e814124cc2c4ab1a9caa73a9d0a8aac16a471084e4959558155a5 0xe004320b72ad8ae42896ecb2a94e09d0ab3bac2ab09a8a4037f8d833295e05b6961c586561d50c9a5195ee859e35a1c9d950250116ca910400c521189a287c401401da0c9d167c41b0da088b6940a1303c873ab1ea7600c178ca2c22adc3db4a8027c4050cc130173ecf1c523384564359fcdd57507529d6ac726e8099fea020 0x8ff4c8af3d004991422e02ba005d990020c0f91dac59e3f05d7a78582881ad04ac8aa66b78aa82a340e95160472330b36b3fd06afaaa00629110c0550467c330132175621507c3f10ba73209c40ba307c7085903df4dd6825d00232f95007c2bdf7808dd0a43ac0547804a84220020924615bc02b75aaa6730065167c043ad48 0xd8a9ad0a74ad028f85a011cea75a94639a239f9ac0a642b48ac829109a154a57809934586c0610bbf7a4994421072600ac3ab20b3faf4520c0f899ac59e2eedc720a446c9a9f90bb7476a81ad04ac8aa82a796d2ace9516075ad08ac9201934293864153357214c821cb8c8e21be441905401342e80a1150a004330132f414fa)) (n (l 0x787744695935b7d60157e144b79f92f0635234beaa28d935b7d588004a18b72ad8beaaf5131a978234ac9adbeae1f8fc1602f3c7fb8fcf517a698d518aaf062951a531dc6811c8ce15584d567f20081ac182d00227745905e593a5178e77829221d602a0933013220f9683e16417864e9682580a8a4883480106055b8b3dc856 0xa0a512a44a53153f54e941376a8e506520920c1b0b4afac85f185ef83e276a232865c01670009ba2167b5631202bbe50885ed900529641cf4b7f09c20093a5a11403dce0c8b17ae09138841140269d48854317a2d0acaaa0d7a28f4dbd5c62abc1964c4ab14a8d29e7b160c9a3ad403192af464950c655312a2f4d0116853e55 0x9014c4b17e642b579c2947aed6e520f743a1b145ace2a8653808a46d1000e422184aa46f7ac14b06a856e66028412224881214b7102fbcf83d943909d4108281f13c552963a66689fb08875852804288beb2eeb2d7052a37f402ac54a71f81d1cc5745553a3944b7420471339b95462f9d19c3cb0e2c36ae1a150053b5f5d32e 0x8059b46fd23a315fe50add28130aab3dd5ff59cd49c0c03286a2ffc2926188010619838013a3514a350d6f5b90432718122820e228041f09c335a86a1c01404e8054d8aa02a844e302edc107c1442abd452c820f84e302550d4624910c05bb17f621370528bf71a2ed9986050a8086f1563110eb0a5f757b8bdb5dc0c2f085f6 0x45a8a421764132e83e13804b55833e49060782fd8c0b218028a92645ecb46acb2a3102801ec23ef2631058e19330c1a069984c30326609200499146a8fca293940e8f962c068059b3c951bf21d614b38ad0ca874301cc30da2000c99812f6c1916805dadcbdc2874c828e4bad62bfd0144a400722910a2d59957eb0e8f962c06 0x8768a310702292500a9364720241f648e7b50009f8a8dbaeaad967c2c08de8870e31c84409e61ab02aa47112b4cb11a827072aa61d1d55a4962053db6e408d545aa3946c62c15d0059eeb3d2528240e6294f690140a1390235516a1d57e94f552311febdf542241132e860ba8540fbb2083e13800a08afe77c3fd118bd74304d 0x551d6875118892b745194144086b00729c8cd7710060bc00adeb7191c69d62456a16255c416865118a2aa22a4e18f542ab458c2304e8d85230241720d095968f508b46a68b9d587c3e367bec6c7c082a5031c851eb462a351b0adaa8145100972103132c680c1f4acbb1d1eb59a844d171b0ce38c1b2f6b2d747afc082a5031c 0x636ae4910c186090880db711df1f01240a12242441f23a0e5c10271711465ccd32c020d060565ac3a3b6a8df930989a2e812a55af6a799fca19bed714514dfcae92aa7452c50b132c4aad62c52b4c2b45984faca21b14054e29552705405e0146a5626569d6245c4968854014f36a96275120d408c62c239226b49288c52554a) (l 0x856a66e5a13e77991876c88c37626725811866bcc85dc642ed2d1d85a3ac80751185e1cd749cd5c74bac1c66508422534aa29ae939a4202f1cadad58a95ac58a56e30f8122cf84327096e438c7110409c28cb7133366b6cc3802809d1bcadda8c2b52ab44294b820309ddf1c6618b860f57f85138c0bbf8e102eda02a22054a0 0x1cab64120a149565451d14dc44968f40a2f8d7806680720182f1f2574495414547a7c9f1a9517c0334018690391e44a730cd17a3144624aa93a8e8a6e224b0828e53b06218060bcae9f124956a65838cca0186923d3c4e34729d87992d6375ccde35129e0a56d14d173594da856ec22f068708e378b1cab7ab1d2d1ca30fdb1f 0xb86b09e6e0a0c04a748e07512fe9a518a60c763a032058905549a0c36b2ad249a656a5402fd2cb160750afc23a016555435c80f0d7da2528d0154095ec4ce80240f22d813236582560350883a2915d71c8506008ac6aaf168d793293c20179d20862791e0c4b2e40d8a184b7ab1d2a24b542c1c0ad7c8862383626603062b78b 0x17a84cc91c46eb4b21d1d707f53897e02796f17e4c1261166c031040f950448cc7401882066c17d334880dc1cb047955f5e9b655015305faa403ab4dc141849cb29a8086b57e5532a0885800430a99a40407444686b8beba62b40497a8238060962de41350953e500fe04b169548709e6e0a16a1d0192944e61a654b157c0e8e 0x93964d508807e672f9d7cc9ce1ac6b04b21a1d4ec0ce273810a14801a053c683a92c010f9edc780b00080e6561d341d53353fca20602b0090d3d905475e5601c4854155cb88e0b425eb9104d4558e55b309103284512e4a5699404120896010db8f00ce3a679a67d9a66d2e2885df688ca4191ae5010c2a669411e180ac03082 0x85481719b61724192d0b942d06b5a3297d486f4c32ee922804f8451949a9f5ba054914192a75ac97ae7d29340c083010dbb0c9e33ab3a1ceb76506106a9267f7948e4e86506171c5475d095b1163c56cc24412a2944b08cb6a399616a303955a866566b0a85281c5d837aa48a8709e1051c100bccb47d0a3c56cc24412a2944b 0xc162941e8dc2c78cc940340a803bfad07c0b91f7b5a1408dd06d904e0c630c5f02c67d0f4488b123c0e4cc940340aa108de1fdece27c0a4020c9062d8ce3a601a50a660b07809c9382a2fb120fe3d19e483a18aea1003ec12f338c93eb462132e985e91f50cd3ae93551950ab3a82f41509e15883949335be9953581509e1589 0xbe51c84f33850c860ab1534325fe0a9841909244f3ee54e2df1418536a13590cfef291c9da61220f586550f510c24adaaa6caa9d18b5ba9004e164259856145cd569a40b0934d7a8c73210b736cd69752f091443ee99431bdf8218d6fbd530832124bee419d2e99250818ce1eba8d610583d424416a8964023e59757ed4b5208) (l 0x437846af5d08180a4674061c9a4ea3c09e674b4ea18ee7f818a058d9284508409fc97e283048800e78808b4890fab7eab1072672a214dd6b8500d222a3b299c290196cfe72510a4648e9a6601389004e55b6518a20a2924b60b312c86ad98488414c289709a862816362a09421007f25f8a588c90ce044305e21a049112550cd 0xd557fe17524e4655a7d8318f609109a9e512e63597940e558b0d096010648e9a6601080cfa2412c4338ce00c01c0c19f2a069122258a163c2641c84f006f039562c340489c2582900832474d330c0c92b0586809138291126844394a472769a3af41d20b32a84884d61d598d53061aa7f3a26a419194f28970b2cd0b2f2901e 0xd2a07f9aaf1619550b57fdae5bab3608eaa45b61006e15534ed53d5ad56185a45666591d616500a56a5219c54355ae6746c963d50cca4228bf18e688af58cd8b92521420628a0e34203e90e50c85223950cc3001c95988292082010dbcf947c338c78040ce15874d0d50c85219a59d22cdd145541420507482ccaaa729fce983 0xbf64322db9c84a101f2402daa86aa914fddb44834dca8a2d5a241f0fcdc8402762500a20ca8421897656015b75a7d074fd5747572d64a18fbdab6902bda16b255ab150a4321c84a6854a8190602774f23498c1a8670a31fc8320a775ead3a833dfe8bc63dabc5a1092023e778618056016e1ac7838c88678b9ea80dee9c2aad 0x2ac329d512588056c9a0ac8180ca310562134d10d1adcc162c4268327c682a159eaa109c456e146e798b3f9e883f05d0116dcac80de8aa00ad2338c72110cf973f51410bad7cb0dadd59004fd6495add69359a1517567920ea8420c80a678a253a3acd64850d367feebd5f18f6a8c9b120a325df7a1926191e3fb649284c9e54 0x64b5d1547a025bc58f84717fa51e132110d217495aad406f4855083a62615ff0bd4b2e338a712a9261afe34b29ac4cb122c50b11290de611cc60240bc628660c06d557010434aed50e56410352851220a32a55a91275ff287e6dc010401b2084579fc20081013412081648ab26ac54b51afdd2707e141e887e1570657a846e63 0xfc0d7682a3303003e10488d945a70fed5083b5218a0a2f2ac42cc5e558fc0289d75cad74b25aa667f38e50b55c2925215420e989857fd034a55b610054d4755255c65a75672514110a895e9d7552d70aa309e416acea0cc2a05ea5452ea51ac14b2480358bfae7eb41da4b0d47c590ae16f325517419660a502cb257c608473d 0xc51986a9503c48562f5fe92a802b8c14338f03908813cd2541a3d6a28221501bc2f59bd6b657ab3570a29e4882e925fe2150492197ee3541856caf566ae14598b20ba49147fe2150492a8107caf04119764e1fda415508900bca8cb7572b5d28e69754a13650ccd673f9eb857302a1c35248669193cd25406ff4d33ab9420183) (l 0x7059d55ce3f496e5ff25ad64cfa90de8a67519552d2eb5b15e4d5d7cb25a863ecf0100a81b57d299d4372060d52d86721ce1ac6b1f3a4f85c2b38301ce28c6b1522ff53488022d3f552d2eb3e21a5081ceae13448578d50cdfe0a08854d6737821b0d49e54716c8570b79bc0200332c9f066382df1e8295884d0de03018a1e91 0x9a60c6d4964ac2b4aa454151385ffd062890524dbf57015c154e553a592946d40c0e247203300d9c4f92d29e0249e514ac44f887a0784d154015c60bc6a910279a4a80df5d286466787e506f7ad3ab3929fce3e0a3200b22fca90a898a990200a9992d74b5eaca80cd64b41d3ab392c3ab399fcee33a38a11c900001a2609ad6 0x68f8a8a00cc4eb172a4628553d41314cb2a02066b810f9415ce501010397553acb00209052729baa582e026b3712bea806d4319a648d44c12aa103a20f800e486f80001a2609b5404098e883c20a83e20d5cb018aac2a1afe38b1529c624557554b504c9304caaa082a75912a44ba62a3abd115e508141c46aae2a94a09ca8a4 0xe60c12a535dc31f04e484c13a2845be0347d14500c493c8d62d58a963158ad552504e5c521beb8520aa48a519ce40764d28d2aa7449cb6a297d964e449a5c50ce30cdf64c008cdb33c57808054025af56c144c5880103caaa127c088c4026dc7804d0e42860c12754706f01e1aefcb250d7a86582d01aaacab3528a7152b7c0 0x48f929186b1ff1620cf719c4894a07213c6950606314679ba85367c98589943144ca948ae42b92aa12ca6aaf2e6c08033bc33ad2d010004a3227693aaccaac099513019840aa127c19d124e42860c12a535dda654f0a350891993aa1032a5040012ab227651acca93aa50a4d293caac04c0660f0de64ea48208055aacca4d0e4 0xf015e342c81ecd27b69432214f21890005ac33d951041802a528488341d552000e8413e3c83cca27022e8a9b0ff80b1445148c90ce21074e3c5090f5aabfe056d624b48ce244a503909e00de37005dd344fd541554d905b6b342bdeb362bdcb35aaaeb4fa9070cab0cbb24340d0800019e55aa50cff30c867da0005440b61626 0xc7ea4015a557fc6e00bb51141952d011871511467068b91041821a26ab52a8af12b40d185a052b22886c157a5462370009897568add5dbcaf52da4ac62806fab2ae6b5f2b34a2567f3d44a41da0b37ab66121ee5a8c0e4d6a397ad5a75562001e67d244588393595030c9cd4af0aeacb0910a78421375f2806ab4ca3b2c4a8d0 0xdd6d45a8c35f03829ce6b37a966de5839e404e7fc1892eac35358a4a8049e00de150974393580152559221057fec55c117585c857525cdd6c0563959c5a0c4ae715090f8281c9b54305e2073011c85993c5cd4d068c4410544cc00db8855ab08340910005c5989c0081864c128b35653d9c02aa8a88a058a428a426119c420e9) (l 0x1a841c2df51a46f10312003e48c7213cd79611501bcf3019505dc24a18104db7ea151331a3e310d5265143808cb7d5124851a95996496b001458346cd42d717c429a9b2070b7d6ae5c96cfa02b6911620e4d79406f80bd987b1ca59f00b14c5148c90ce21074e4356cf33422abffa42becafaace4a121f2500de20504866795c 0xf4613c84cd01e6151330036e2156ac20d02440017166060422719314a2cd99ad29ec72951140b14c51484c2338841d390d4243e4aaff90058140403aa5a1605f08caab28a349d4c20c95d61621ebd9450b108c0c8afabc83f564351bbf445b15472193c86243f55605b7d4323c8004611907243503bcd6056f70ad8630242868 0x28002eacd0f7bd469fae835897020db44d1a42e834edada87c0a773e069b801386999ab421002de65221afaec0a004d6ba80de5910c4f82b24ba82b40a34bd712a80aa6a9b09515b05ccad0a0aaa6a16db2e45d8f52faace4afb2ce6b39826d85a1d5605c156e15aa148334a100f82ea9fd0d2b58cadfa86087115853157752c 0x60a120669cb5a18f5280330649575a495a02f0911c1ad795eb55ed6c652cdf455ed7405570192ec94034e26b5264d85762501bc804182d009b6146a789071a9627dd5ffb8d4835896da59dd5f859d54f2192e84aa8480d1e75a4575d57a96c559d1401783e5d01a8e908a911e55eae350087c9f54746ad12e80158b2c8a1a860 0x678b3aa8d5b30fea22b689214da1ec5454d0fad139abd9abeca0c53e06ab80139fac42112878003b0037286b722d0625744a9fce7529494e34c8443625d8d4534b966757e5676540ce62100dcea84114509e8c20172a844334f8a820279201144d974c2feca74500dd6852c8bdab28b122b84a1506a99ac483eeb35592ac55 0x8e835ac4ba005640804b0140006878047003736000765a956b56d85910c4a92d9cbadaaceb492dccba02be8acbab4ab41895bf4b3babf6b3c28c42374aa10d856c952cc136daa443e4fe85d4359d65a8845eb7a00a37e254be50021843960358d632d8ebc1d7d401fae45890156f807828645260817a82ce357c1c1154116050 0xc5a12b32ad3a90799a270160a154550dc370e08aa0e805000412a992ce66878d734b067540008c1ade4236590001969550d64175a1c9b656a97354d4344fb2daaba02c98a15bce4a05ee62dd153d914a827635b2d4b30caaaa842dd57f166b5bad55ff9f167957f567a550904432c19c50795864840276a911e5d0a010f93ea 0xaa5935d55a570c5665629571d42a10a802783e213b909e6a4cb00a60e8591d045cbafab40a35fd4122a14fa5eb8f8f80205a516e85d3944608c08150e435ec6c25c512fc0ef00c74671414666cca87c6b910a80279f05d0ba129f88140d3b11841842e15635dd0d2932b4e53615a0bacea45907af0f842a6b956ca1a5f211329) (l 0xbfcb3da900ac54d05d4a1b6d445d47304f3695000c42862868b2ad07f222b0d1578488d915815b314b30008b25115ba9181a2c88d915815b315fa5d196b41b4ee1532110da1406f3d8ab2a100e8151d252d040352559556a5a5540462601a3945299acd8a49d056de59f567a57f967b554dd4a19a088207d94d144f11454eaad 0x55d0fc1f1556158861800ae1b16d185a1f355b1712450b48a1b83a2226245612d8a3a001186c3bc208cc5940ef66d5a05ae106fb5f1000745c6162a4d0f5f61af81d1891584a9ad4a257b84f5c21b061d149a0b1338ad82ba87725c5359eee581d409f60d4b300ec8a956a7ab96a491ec00481e45b273098d7a0a1702cfeb01a 0xa4409e6e6b992cb0ba6283c141042d0aa4128c06ac5022b4e802011923d644aa8d7f09b24b109a2aaa3e1dc0592baaa8db95605079b92e62a282075a1176f57e9442424a85443e62883329740846c511800cf8a711d49d75369443cc5749740f5f90009ee2ae50705d1b5aecc3c00127f556d4164a4a4d1621dc02b6a98acaf0 0x8c58156a55d454027b022401755011899185282128b9f144240798ad92f0335dade8b4403555da0e1e714d544371528b00be00b65884d08d4490281fa906b338a49a5b929e5842f39aa9ab7150e0017d7a28d8f112802daa34b109a6f48f87701edcd0a25fd32a313d83948ef75a214721c6d6a550efa806fb7abb6a6d0162c2 0x9c68a5a01642c4002b8d00d9f354bce00670d9b0d9707c180d5a80444908c6b1997ae2ceab071ac004180172806707c6a9356a2311241c1ac352b32c6c981e58f844a9f0856e6a5675c164b4a25fe0cab84d14c1a045990a9062820a52ceeb5a2167e5be54a31f91babc2ab1a83ca1d4a3fbade8018d453ce34eabc4095e1a31 0x64720c14035a10554a7c55c842040aaa19d7f6bcce06588ffc42f75709a2c8b4d0ee02c28f5256d8bcac1aa25fdf0a091f91ca92ea3a06c4181188a707e1201645b815795be160656a546d38a312ba216145a314fe7bed46d1a1153cb00dde35595750507805050418b44acb8badab20bb9ad24b47ad26a20adb6a59866ed530 0x30dcf30fef57002b405e1a32f3af9168830023130d8372d167a141b8e0d50dc32700d913286dfa4007c0d8d828f5a1400e6151442c1eb462b3ee0125e3669d2480ef836ec01bc1f11243d63009a57a916360bfe0db71a8e296d828db31187c134a946b4b8589a951b5eccdcc1a0ab8d620f5a3146df9dd59236ad08136518075 0xfb35bf7e2c20a212db8b45abb2a7206e561bb0a8428d5349e403700b22a598865d5bb965237dd5daaf10df322cef95fa00ee1bdef650f59fae37ac379cdaa44513400f981bc6ae90f5b68a83485195401169f1bbe9390ddb0077224911401332c9a6f48f93229a1dc07b7362897e375cfc1b44b8abfea7f3bbeb092a753f90dd) (l 0xb45a886b3acfaa01bba72f2ea4b06ad14b6faeeebb4a9a5eaeb05ab18a0184168d598c26fdae8cbcec05132b855ee5c006d50cdc6cb89343ad953ae18b7d2915b147fc04e4249770b6faadcbfe4cca1c16840381c380d03adcca15b8dff426002cbd2df2bdc2d75c1c6bd40efbed46df679360100a8118bc2af4ad729a2a400d 0x63d43330ad25e4064008541c266d9528a135f540450cb2c09ad8f550cd24f514654d8dbacfeb37a2b0e98980080064543e5a3968450e946a806e09981754584d6905de560d58f558e508d05db50c09989c1c1e05956233807024304360b0ad8298e409af6a021e8028df9e5258288a1c284502f6da00e014000c72b1ea1e2d18 0x70f89b5b9bfabd19acd20b62ca52a87403c810450870d854528870baa04c028081055945601e324d8f72820125403462804a1d5b403c0d5ca377d4e40247e046105df1591514c2cb482d26babacc6b595895ec050a3949209cf8b6e0c0bce261fa80464949a16c7a15e45058b529678faeb4b0728fc14108ab6807801a3977a5 0x119ca60c4ec6980cbc1555959f8e1bd3c895506a97490547c170bb081cd8b1e07159320e4e1578658e56da5149406f98965e524d68f5794337f56a15e0963a514c732fad20b57a8b41016d008018fd55e8b7ca8243841ba00917b4ebd28066dbc57194713bd757eff5f5b454c2c9c4119716f25a3565f530c5a2245207507118 0x161a5206208cdb6ca86a0e96dcb01adfca6b02b764b0cb8aadb2f600e50944ebe8ef85bed68850c7f0951b7eda53f9dce1389b84a32d5580960356dd22e8721871f89b43e1341bc7f81130cd0f70dc371ebbd54041b065e1168855b049a0c5f59500fe6b10e3b0e375848f80181c66d204ea3f95a003d87178ea5dc1016925d5 0x10300b8f09907270aa037daab832a6860cea390a1c2348fdaa8cfcbb2973a82783503765d35e046415b483e0729ace0a4fcaf58e4f52761ab110e4b3f4ac32871b350a32e75168202da22e9030217da8f84d0391c1d20e10643949d6416997832819b6fd5c95d896d45b554c2d520b41016d0084a82055dab6220e36fca8b410 0x6dd5ac97202066d2805b200080944e4e0a91a64259710a49a497cb51cb65d155f5b6d6b053a9f619c4e72c65bea9d47214374691fa512bc04781554611a4b151d408543a4196022d7725d570dd46706a395db7281bb101af16c0064056e139c80960353584da6dd138b7355868786bbb9d6fb53e0021c5305743d0d21749f85c 0xfba471d5d15d70622c84e228e67007b82142c7c8133aaa0fc62e94000398dd1dfcb802cd2a18f8f5866fd59a9435f8d16e25add62f53f9d68f9796625069668514dc33cb26687926702884534c28e65ac1a094cebbfd7025a3d6fc59a54941bc001d1abf96ec0a4070002c7558aa1bb2482e87f4397d15abf89985f355765585) (l 0x4d8049b5c009759294d76abac160b5b4949b439bd9019c714aff05200ebc62de2a00013bbaf47802d6ea18fd48a346fd25159410bc0241756d1030203e3d25b1d02eb0055c9423582d6aaa31175042ca8bbd6dc54153a40e36df2d701588901c5b4020024d05ab3c89e4196cc21c20dd167e82a15839ac890ea367ea40b2a6 0x59cd9c5c8b5ca80df3f0a0012a099b166959a15b300dce2500d04bb0a9acf302cd4b35ad34a29a24964291cb9c6dd1ac2592ca82960b51fd13c882edc500c16aa309e48ba20b95177a874a994621be5bb82001a6e62533ac93802e06b482cceb32adfab352863e299e62f53f9e820ac05d5b440cbc12c325009f2309c4531075 0xe55f159cd5c476415d221fb80f105864f1b9401a64540151280039f58305a2a85aad58653252ec641532038880260bcc3e344a420e7b065b0e1404a5909e4e02c1aa39dc0bfda4bfd509574003fbf34b62ca0f4c2150edee6a02ac029d8c0295492863fc6a80a377885d7105f19c62c80a2123e4781c910e4170f51ce6303d63 0x5d255aa01bee2babaf30bcba8e438d4e30ca4f1933ea8e53272aa88220580bbc0dd20507611941961165c236570fd035cb99aa9562401975011b72b066c0d22a6ffaa2008b1385c20c563140438f83f4b640e25280aca8a49bd41c5f4b032c0eac0a9f28186883e538cac0a9fce0c1121f293af025a456925bfd66c50c7ee45a 0x2085ef01d86c08ca0e763a1c4521cbee60a5ac6b442ad3e3a0d781ba47611958ca865845c96a83ba21ba3107061556158fd40598ec3768fd46e0c621580af632ad908c170345c520601a3860023a514eab5343c9d5a434c0181892a91345d0b8076a1e5b4979455e15855c656fc53f9db2c02d23c71473fa2c5aa578a51ab5e5 0xa4244728a3a2cd3a6c56fb54477caaa8837039d52a026cd17108241a0008e9453aad5795343c224019a501102addc360c1e85876b165a4b8cab7c9bb47e2055085ef01d8d301977306263122c574196082739452e8d9ca2af4005b8fe1d87ed62637a800d80aaca5e524410228877e2828e515e8305c059246c5632a1e2318de 0xd8d28f02305c0002c4a919a1ee82035fa56e8404b44a1090fa8341d1ee557105750bcae34b7eac52a919fce0178ea91031801b96400af4b44af16a71a641abe61799514da3b92c5eb56290463232442269b158a9775500f28a5d0ec00b73f6bb408a4dfa191644728ad8adf8b152eeca0a18553b0de20166b9189602ed761bf4 0x900308f006195263ab381d47d85c8348c16ad502360e6d08f73177550b1f5c59a8ea382acc48da750c8a0300d34a3860023c5ab54d0f1b8d80749b0155e95875c0d6295e295da512b14eab500e3cac42c0757a925b365a5e002fcd92c56bbba8768fe3a02001a266d4029be9596d4320231a5c587e1c04210ba4a4a8d289000f)) (n (l 0x6df063aa802171ece5c42c549c24a40c46b84013a6b8ea807b23016385fbc8bd28dc22e06e0538c9703548c0002ca0540c38756a9a2e0d23e5abd7985c014b3c497205a3157d5629603ac54032f2824225974c201d2ee1966a720a5d3d3ed67538a58385c0d44efab604401a261d58158a9709578eaf514d4e312b01d60b402e 0x47538751910073b2fbe7958ea988739474fa2f53a23187f1fe57e1448d88c20c217e0d414312ab2ac86ad82158df2458896c942903101e270d00c70e9b59291d4a6bba47555e057394ea2902506dad714d006584bfa307e14aeec3e0c754c4128d708b11c5460fc3a6b29641842e016752c9542a7814063894208a9a1b0bb017 0xadd8b2e0ca89ef0858bd62e5449592e46ac62ac3a8b55a88c64d9e56815ff57482e21d666e50069a95631453acd5f2598871453480d35a0ace4033cd3ab50b822a90749832c58ae7aa2412bac96385ac17995c054b3c4d72151d5e7e154816470d3888755acf5042ac8a8f27f951d429d5aaa6b9329d23aab6526e9405de0821 0x18ba165432553a8f1288044e702207995d453a862040234f06ace0ec1f614d7c8d62a4e1252059075fbd64023c3aed05af60fb0a6bbb0a23083e2179d5013610b834538c82c0784a8c66452e8163cb6a291c876a92553df265ad9638500dc53ad56b758cc6cb59ad0eadda8dcbcf2e0ca5990718544b1071538a9aa58a168a43 0xba4118038d61b72a8f57615480ac1183b0c0e0941388733400a0d6720c217c255b85083c8038158035cc7a82c621406fb140b8990348b91a9ac11969b728034e3288c47d00db128e9947301ae63d4d6783841ae7bda842f99c62b882856e163a2499144231000175bfca687d62b5186693149462774a42ee5a29d03b6a060d84 0x58e038d84ac2096554c16815a16199c62b882856f242d14037d8a190348b91abb0aa405a08ce2147f42d006daa608c8386b02b72a00d269520cbac21708ad4a201b326549aae90234eda82863d64956c13a482b74d4560b4a695ea458f80941a2e4a116028115f140b8ace568a84688c358748ea2fb5da4b14348b91ae8eaec2 0x7230771a0b501ce030e1fd64b085629b31dbe27d40ab3da4590286f113eae40edb0e668be258ed771045b75ba6e90285ad4037809f43b4c8aed1641ca8d38241a0009114d0f6fd076a0c1681d9e303c8ad14dfe8a4fbda0a3b2c9cfc26e922b589551ada0488f413963b1d79d7071903899185acd2a0d11e150b4d64aa0d2700 0x98fd7a152cf275a6165e53187f39fc0ed474b5ba9645398d52b94aa9ee01c6d4231dad70aa1870ed28ef7383fe9118ecab48ad3296443936c2eb4752959641de67555f050488c3a82e07f1855ca154f70680024652cca38d2c74a29adab5bad66a0994a64b20eef3aaa0d2ee0eeb5e04285409d5a41975acd1fce4fa1dce237) (l 0x56f946b500ba070150c0c9422b740785a105a180d1ac50c8f07662a59272c019ad758c14fe7009fcad05a08aed5546b5e03c0d152825705aad443d1ab80b85a966698f56ba5c7568c5588a74110800118edab4aad3a96443936c2eb46910a91d43bfc1f0b23aebc02e6641c847406c03e002f390ae83601df671d61cbc02baea 0x441009b5b4ca2304a4da8303014940e668b869f4228a6437838819426df7a8a0521a1e268b83c3d14ac40acda8103956f8b3b2cd0960389e017cd60336a10112624ade2b54a7f380006946ad0ab596a5413ad15bf570146d508825815c81e9d0cb422ed89a945c7894e0405955c80819f4a68b80006901d20b41ad2413ac95bd 0x8bd2b10b8350804fac1ca5118551e461e3ec787562b25e56aa0604fa8e7cc0d171e369550f69b458b16905059fae501d4eac4a6454128e38f17383e8bed397a99422dfad1cae12b86a01befcb442d0cb43a8a7716b541300d6ea29675493c516c74c42e0542031eb100fa505ab12a7f5003638a8814560306095815485240ad 0x93429440011a1b3ecb2a941830aac22ac04852409f3081d4a8085e95a88560300708a07999c949123d52c0713c79787361540445ca90a93d1afe8c6c9e71e56059d85532500eb29ef062c55b2551c72d06a2245b215a354700e24c0b0a9510b41ed1a86d1420706acd0793b00468003768223548530aa2b0182428733fd4d17a 0xa51a8fd46e079f80038caaf798c53805ec79da036416945e217ad5b117020d2c25ccf9f534b00b8aa096392b84a39011d107843e0205cb0981045081d11c252800001a730d2b70d5c4514824037401577574e8d500b5ca09d0eb5c2efea29de4620217a56a2168201140f372d866d2448081ea960389fde283cad72f50b06512 0x79b52d174c6222584d47a180779367a6a83d82af337e56014e975aed7b05d8db1504c72f0710728041221b8aae22f16b63ac9ab17f8007214755cc946c550cc42a204c7352dea26c7b57d3580042ba5b197220d2785b1176308b88a49048076049b1c94b0008128afd706570f12e1ad72a001c651cd48361a82402f40fe4d4b6 0xed558e42d07a98400000702b07a79a151e966d9592b21a24ccfa4534b471fb2592941a4f6b63ad32ace2827c92d82ac8514f533b2711c02db280804c8cbc6a8a5c7530f20a001b2a70dc632b4c2d8cbd82b42ad02827c8ab6c9b5501001e316c85915442e329674203aaf561c38cb60aaf6a03bc0a21351e8e7a109a94458140 0xd0e0e4ee1433612b86013bd0ec1c1630665b2a011ed60c763b07007a87b387b187af807dbd400f718685bc087c17af58c540e5e900e7463d6cfdfe45e55ee76b28d144af049e8a8da84814e915a396c15a497365b81693508944ac61943156560f5714283c17830d0e7f48072525cbd732550c2451aa2728cc8bd44804691a1c) (l 0xe3780fb063b73107487b79c21887cd7b259caa6dd2c6eb4a2e72b71a832ec8a88cbdc28181b8093a35e8f2a5cb5729504c45aac30cb83872e2e7cb4b28a414875ba5545b409b1ab3aaa04335b11422cf20e920e8c475eaf7ab98ab30f1942d2aac8284001fe72d07c9ca47d0282480f15981db1e0d90120188c9423a8969e548 0xf4b01b9807335b01470c839a84a675e60b992d7eb962d32a132945020e3203dec040c1f2b651f4708b57f74a253d6088d389202804c0091dbaf947349ae76b72ad30a91f78a017ddad44b532a468f80f774f589c0fd074804b8c420e9ef5a99646ae62acc3c004ed5b92c005071bf325b6106e9a27a88b55345b5d0f731f40a0 0x996da8502703c38ce371c20f9339c84361a8f4ce55f40f8f126b365eb07c587c3b4e07c80858fa248098c963e0c7c25853d64a20fd38ce922109308f9402c19766142331153ac78438718e4f017c15ba97bd501bedc518cf8ab90e9493a6d698514849345cfe500d96b4e2985cf525930eada4d8a83487bfbe64e70d6030a9c1 0x559b2e60b4ea863f9429ac0f026ab28ae33e74af179ca8f973258f8adc438023b18922b0147082c32131f15435164ca143741aedf461eb6c27310708374043c621fa5ee540c3441fd24aa1474798ae6ca2e2a65863f2c29d94944ce1a951355e38d153b5ea55c6754dc158f97455d016ea5cc169d5065ed94221ca4140261f02 0x92234b19a28782f0272cc8ae33b84f50fdac78b11a33b271024189d1e6ab9a2ee64da8fd44af343d264273b644616aef9492ab0b832aac1343d995022e08d0348d0e264f057c2501bc93a7166152890de68bd2601b3169b5a754d2ccaf603a8e719c410a29128c1c051a08c089ac6248813912e1ea11098fa30f51c818efd52 0xb9628c44c91c2c72b802b66a0ca5ad7409c251f5e1f5695973887d3946584f6051a08c7d1ac6680b23588c323e7c2d2c443e6d1aad8689e4466e3f5ce95f2535886a03f76d1b7594ab9e9f4620b6c20e106e94810fb7c964813c9a20384b10a373cebcc97345cdd6c450c7d32c3c332a272e62b4f2b8cf3e28a2add59aab5aa 0x55674023198ed2848a756aa5cb15de5bbd73e59cdc5f08a18a9140811fba795c4fa8151ad80c68b9eec2bb6a6190df4fa9a2eee2b248950cd42b682a26325983d92808003b0a34fd2de43fec206acb672d3ea79031cbabaea102b30f0076d560b5b245338d9ab4eabaaaec2bb2a4328059656b5518442ac8ac70b119feacd2d3 0xa8800c7db150488c22371bd5f5dd6310ee4cb2acaf193325983dd2f88120d7ad611062e2374c240a74ead54ae2fcd4a81d27193aa39eab920803839d5b0541205072d734b94a840f0952e53e8582735abd563866443ecdd511bdc64b3009b311902075402363287b2800562320ceacc4c8820011b29ee18fd4ca3b2a00c5ab9e) (l 0x5b1546112ab2aad723c5b1d7324641c92fc8c059811ee8032e19559e88c0204585f53f4aa9486f5f11e76c39367969c5625354b680624d08e5534a91162e400b6d26dd5c4f6b8c571e2d8ea311cd5e60ed282ab02ebe1c2b66020240a783e8a9d46239aa517cc0091808f8e15b301012053c11cd9ecfce28401881e06621cf53 0xf548fca500bf256f05d0942299072368a3610e4c4b6fa8a6a970930adbca1938f4a51f768d97501d8b7d2701e09c1d04463495f6973009387db8217d407604041dec2546279f86c9272818003d70edc5b655236a543e48eecfa2b897c7acd38920264aeaa0a9665e5b6d5c676bd641554dc7548e96b2dadb0a0148fc7500bf19 0x81d8030011a41d7cbe9422086c53e996e059956e256b945b409b8cf79ae8aa29311a8ad64b322dc2b30adbcac1f357cc5220990e3aed47236ea8706204ac7312743fae98a3608c1cc52b030d92dc548e3256d574b5bc93d71ba9f064dd05a5aea0b810fbf3a4a20230b13801f214ec065a468a655ead5ad06aa4f824965ed145 0xcccb71aa46017e72b72ad97020e3b9141326d464506b6c153238ce486e9304d7aa87072110f3d75359a96655b896635b81482d11387323b5b6d7ac6d563850ad69ca010610fc707a8f80181c015a809a728fc3013307c9454416cfa23dbd3016a48d7d5a488d15c37f2d424250d38242cc5048c4a22028012f04cb7d3d0fad47 0x11b0bc962ab8d2528023bc9504779e2813f5660902761a1a4ae96b712f31336b732b44b9151842c20858114ea164d594b3ed2e148ea70d0b001763107e281944676ea7e0a54ef0580e3b20c6868ca1954c2d4be223ee1012f04c6dd44e0fcb18fe9327415e4d4140204dd24288518c904a1285f841975202147f6e106c0a733a 0x4419b893b0baba8a4715d39678530c4806bfe92e74a599a1ee1b8648a643f3c94ab355e4b8d3229a2018ec8442d657405c88ea01434cabe32c2cbac2d94aa16e5aa549cd554c12cb304360cb8d81a0e02bc62da14973a826e27dcca29c275a5d316e959b56ea53c8c608505b844a10328b07c0960624eeb742c0468696a5324a 0x35acae7ab32aa581b0e02aa0adf2b2050b54dd65b9d6715065f63a02e447535759956165d655d1520ab26061c437ca94ab355e42995c68d867eb6421fae10b0408b44b890fd3013b185234f17e02ad3e48ec32ec2eaea29f494b31c574e5a3d5c24e0a0b53f108cef55de1f816041d7cbe170350296710e1a028e6f942248eee 0x1a908a2a1458c48314463b0ae11905c7f6a1fb6719570b4d5ca81c67aaa409c50476df2e7eb32ac10b59d3aa96208552199c909b15ab7008d07016715435cbada20249c50476df2e7ea961a2085c4290709042e672420ac1c3a4858486b3628d031fc0a7a8f5008d878db75b196e7506b53df4e5719570b9562804b44071d92d) (l 0xbc729c520a6951b095296b5712481fce000e84134a830a9c0568a83f5b06ed29068db84808a858153032e7d2c07aca59b5ea73571144457eab57d96baf2ea0a142ea530c264dcb75aca532013f1ad2918e38061287b80186b396ea54888c6a95aea1e0fe3241be39a72c458fdf14286e7b8e3928a890f493cadd0aa9eb6b8177 0xc8024f493e2ddca687ea4a1211e0469c07aa6958314a24055cbe142d539d96ee5f5973e52cc197889c729054e34359a56023e5eb6b0729c0568a818de12072c0e41080837222c022c1c2512fc684b5825c424eb0c6b6a07072e885040036ba1fd600def718601253a52b465c06d942bd2236e03dc2427c56ed4d0f0613c5ea4 0xc3d502215508907aaade8b51b8df23c0a5129e96f251d96187aa04426a0177d6940ec7c937081fd4d6e304de4b41588ec02be1d1148846710b4a0a243b1f24dc54ddb5d7d6775bbd75d59c05406e0ff3530b59925b7eb02ae2ab5f1a1a897ee9a0902c29852850dc02b61fde1d81ea29d410ae1216f0220b55f177ab84e39607 0x5f84810960288a4da56ca59f16f9554eb6b7aa986130e33cadecb8178c50b0b29d42c90ca8043d571bc8a231f2015f6b0bf60c44e0b09a9d448d44ab0800af9c1b228568a86aea056d02037dc32b6f0761187c8f12ec2a010395c0a111081c049b22de8b7aaeacb782986132745acb82a5806e53ca09149250378ab265e0ecb0 0x4250b3512a7afaa0625781637b07c831dad67e5bed75d5bdd4c30993dadf0b91a4e7d5be947fb951fb09718062304ae503012cbc601ec0530a80e032009ab1553b956e6557a479d81d46cca198386b3cf531be7450adc02533d85bc1c009abd698a7527458956e64ad2320f9619299ec2de0e07c9f1220de5512bf4e516d0262 0xa827f3aefc2d547e53c8ebad9ca037bacb2829e6e9aedabafadfca141b3500dfaba1be9623070f44f5290030fff4aca2c5869522d8ffb1bae091ea59b84180cc2e9dfab99d79490dd06ae32835b8bf68a806a8584b8c1311d261144b06cd5bf167e5bed612540f443e27495b8ab348761e6d2843f6cd45a82897ef96e7a0f369 0x4141af5208c148b98e89405f8b1128c5c06233d355017e2cb838cf480e84512ffc44a7bc3cb022c305041bdca0104b94b24ad8492d484571a1c2c0119cdb650cf8abb12dfeb80aee6835c01652380143e49b8ebacdc54dea5db949950221b5a5d7330300a03e47d00999d4453a1b146ada95b14d973d2045ce9241148e31c9f4 0xd554237bae00b812e06b822da8b41e8a6c56d10074f08a8c9df6b5f2025189012c64b8c6a5bd44d91528b5ac0020096061e3713c02b528240397f2987c9c097015bfd6f75805673022962a098c945c4d9dfaac07a134a778a7b81018900a9c08584501e978cb802deca0981810e0055a540e5faa61dfcb80ac06a58280663c18) (l 0xaeaaa021cb4405c404ca92789b901a47d0284e61303c025b8305a1e251e93e0a393085f9970b5470402f34c163adf4be0af67130084730228146a8807b9039aa0d749ea5273f1600798a049b160010be14b3d955ee504eff59709b0805a2c28080dd05be16ff5970a7bb89f5826248c00cdc9cab5a8506e54020620552c96025 0x4e01ce97d7505c09eb502e60b778409f4e8a237723149f1b802efd34343055779724502de20463e911127407063405ac141880d001b7a809f4407c9c18818ce063884f6baa30457754b43e0ad00a85dd20c59f14803eaa023cc50cbc2a79d0cbf12fd7ef5d5d6db47c00b3880da46644ad027b582d4803e8a023cb508fdcbf6 0x5f514580840bfbee502f60300aa89070c680a6687b8ce086d6af02ee810d6a38c727eabfb2a49b048d44bedb57914f3260037c182d0403ec5af93e4af9abf0b91ad14a021e0575d7075db17cf514ea713713ddd5a256e65b79523d8246aa9e68bc1eb2230052cc8ac4dd823e3eeef32eb4c8a7fdc0a010054637fade65a2a1c2 0xeb83a8a7e844033452d10601ae933e805bc40dc40cdeb1ed580854081797a016b0500980909011681dd2447e4b3fac1ebad2967b41d35fa2c0409019fcd54402412068788888919f073fafe8abd007f9275c400e510a0600c18a85aa0481a1e223f250f91f4490140262f41294c6b5ea866df440ac612ea0fc954424bbd69688 0xd2230981e20c0465a1e951e93eeb87acdcb892a38200982ce5c057c85ba144cf009473aeac14a0168040fd07acf4459510a0a3d45309480168fc95e4578d5f8515f6483cbaa79850010221e05c1d70b5f3d6db59b5616118a981ce5c017c75133db370162304903b340ee92227f583d7f45091f9a8c4089a1ff92d14a4c0a63a 0x14090075802111e340c63d9b7ea7bc182d1892be6afd2ce2b8aae2cb9711c1489305a6b6a2e08be5ae262678468d50154a306a864761940755acd8ca34014719730352483a8760083c14763f4b79021e8e30259bd530792a41120060c220281f40982c0137e57d55a2d404512bfaae10be82db8a021cb4ab1524f13720100a07 0x40451ab882fa8b392bf43cd5303a6b6b2e0abe62899e0183944259019412105b0ec20ae1c0414cdd0827ac14fe2d22a0228c5fe170e5f4d6df5d4b48903a81d40219b4f9810211d600e0a4fa6449ae9d104b720065293e35ae9c84a024208e00826664e2f904324dbe95044e0c041e4a90296d0782c00e25abc045bc81d43802 0x55028e2fdd2b2a5d0a9d5a12809b59099757f0cdf4a363d2461009f468bf720a217e4903c3558250c6dcbb7afcebb6ae40b8aa810aa1e4eaaf3a4fb1cd0eea09d22b6bac46407978198eaa8d412043798686b844095c216db50097228f0221fea824085f50061c4e32af2a46ab6b29d9679500e0cbb5adb0af42b7404dfd5f65) (l 0xd05029022a60ac20bb32e78e484706a44b28b94f23858354a95bd29d15ef5bfd4075092a53b4e7c0a00420cef4d4202ccab42dacb08282cf7528515b212660aec8ac72a38062c4e3fe50091baa46418c0a5ad07856b3daa9eeff2d1c20be27083a8cd5cd5fe2804a99747b7afcebb6a806b3b697675d497275129ca011076556 0x89809451a8dd6015270c7abad646a110665c7b82dbaa873db6a49ba8aaf38b58f4a8730b5b6945209579710064d5ee6bbaae04bb7adb8a41ddea083989c106f0f4e41ac00f8782ab0881875d6bfd5431d1ee0bb7297808833009508f3d5048640485d2a052867095b716db5a8560255c00500b4c1ad0a100663e63515f584d7 0x5f281ea057dc08b4064c422d7623c10a14a2149ca018f3902d958a41ca1a0aebd3c9a85b2800752b4af04a0e40e5c357825b7d4cf5ffd4843998f02b9e971e108319419972820fe36946482d4155c317745145024738072519b13625d3d403472c9d6e2107b221f3573d2b25ee7950a4485ab59402b3f2e54bb82dbaa257ac48 0x578fea498067d5213eb40f8aee2a426c0918ae7c57dd7075559eeaf44080b2a82cea4a824d89eea81970400c80c080b22dda884b910f6e3caac100cc869543ba9699530f7e586d61c5325633b9555e71ab0656185108475428c486f1c9a1e08ae5eb712dc0b882dbea5186d4c85212624d1e0f5d484790a4e51f41a46a8d4083 0xc804ed5d70c360110b41cad0bdcc4a6ecbbbaf47bdadbcbbaa863e042c782e841fa216648b0490af506a3d1d65ab2715fb632885741d085580558853aed5df944afd6b3c0428c14a11049edd54476f181e4c214d25e19431f08d6ca2109c47c02b00b48e3c1c639088002e8036f0aa005b5faeb4b11bbaa037bb2b6028d4238b 0x519e7755216f6f2e42ae2fe58ae6a0d94703e1388d940d190d56eadb55a253cacf0a9176527153491b2c90a42ec0a7fdc8296ea9e540d1836019f2149f44f6a417ea28e408a85b90b701bb717c34dd6cac9615efee542d506bbf2dbcb11eeaa257917bd9d75458fd7ee51ca7d39a9254066c492e95ea28e544a0a07c8d964555 0x38a3082df46cea4900cdae95473d454489c07c8d9572685894dd977b5b79431f2186003d0377baa82444045ca138528210954016718e422000ba00daeea80de2f1d74e720881190bf00168b5a1afc1bb2bb6a9acb285003659c788d52134ce24610788f16475fb9050360787380c2a7083fa8cff559ca9139c359f72a808e84d 0xbb57380889a2b929224322cf03507a4b57ebaa0300a264a436cfdac00b9720c63eb91a9a1e962c60b394b44fcb912c0eb96080260c4c03702dc2b88afb0a59049486b8869a785b7110cf40cbbf2d942802f1460128a344222196034e75d10c7273eeeaa1ce417b3ac0ca6418f42533ac53bcaef6b842863fbaaa1c8f949c1a4a) (l 0x5435c6a624b522e1ab8e280430f1b5049a41452f177a4e288718fd44c389521be1b09414ac8c2460928e4220011be3afc2b88a804c694026104d40450eb76ae70110360f29aa72080472299b4f9a44b3c0081e555083635478909a435d7159290d4b7d51c1a71e2f3d816c151e16085128b578bc9c975e5925001ed80a022875 0xb4430cf82a1c531d4d35005ddd95e801471069bd459d0012a401011d42e68f548d32110009df2158301bfe3bf87fa411118bdc01ab71c2705fafeab0f2fe138bb92008c050cf6439c017f14a07f96aa491280b0dc94b452f942fde459a6a00bbbb293000801e874029bfae34b55aa189d9772c47aa073409b8be24080f7cd7e2 0x927ccb25a81af250160be37458885b2845f55751090e0550c190ab550d7005d9a941246609c6d4c3c514d0fe3d4165c716a25c7d71e53cd40b8ea864b552914d45db94b3438710557805c75713501d014c5161d572510eb6bca50256d7869363d434d64558214330e2e786e0471e82081a943aa03a0284c0fd4af3e28a156c01 0x11000ad20c06f50b82d7835000d755168aec293d7fa5ed06d0a351615aacce9a5359dc08b537ab28bb67a494a7d8ae505817aa2ba6a0f2a8e4220015a037e62a253a46957392beaa791f953cea35c816f050addf35dd14025b2f1aa6028bcbf94cf53254d7514803ed88a50262d308c4171750186aa8a4027fabf84627612088 0x402868f548799ca0747cb270a0290d7de5c729a454962a98fec31a8144bc1a8fca2912440d1a2acc23fbc11db940e8f965ca970a036ff15e395520b03cea35c817f5531fd86144afaa894e017bb92baa9d8527ac20fd940d98d2768368d43e4508036146a5ba988a01accef8b0ad56674d2e9c3c043bddb0d24d4618d4002c72 0x2d6105ced404046a55c857225f9d6f3518a44195bbd40c9e9566ab4400da090ce56e065a8b0fa969e5dc15a2011bdd2b0665281421febbd054b12e70494068138019c41886a8681dd272c0236255dbd40275432d104aa189d978abeca4c15e7c7948021ae0bae40b8faa07395839404007e5510a0689210fb7640f843ddc72ae 0x8ad06888d8a8255bbc1111707c9c94361113110f32aaa35c81672da14f5759241de86110b402b051a02f0ee8441d4bac4ea598066d2eabd0441e09c97b65e0978226a97589d40334da7d6b502fe2a89aed93928528f2590a377806eb50411c8819ad444003b406fe1157ad6af7e15822f0d053314da500ad04c182d04020a58 0x9ae5737598846ec507146ac245008271b521100ce194deb0faef6b43ac02a8708e29aaa1c696e657a141375a836bb615e44b28b924ac3ca54a224e380fe29e772af26df2e454cd6eba729123670b752834af3a806165728012a15fa805488f89c2f4680bc3ba4e5d2eb13a806688888919f070b2b9400ce42a15fa5e816ec8b5)) (n (l 0x20007ef0a8e640327257c15fe50292d08e55492d12a81040030e84e6a262c42fab93895486f8cef25bb14d20b382426508866ed5ba56e855cdeeb9cad040377ad6ee5c757e45079442afa81aa200e29c2e71530d10b89af08826d912b486875dc5ca41471436292d687580955f5e48b6a2a50d4b796e75e4de95bd55be5ccaa 0xbbcb94282462c900bd038d4686d4012d380219c41389d4bf53254d853814de5010de055e80d03896261b433021cb8de14a95010d3154c953617fe53794e05a482ce4406ac0535de5ca15fe501be015801480f3c9012c2c3cef95fb571d5ca541f50e8eeae4eac1c9940341a8a68a57e89810b5225e1c501972d09fe5c3d402fd 0xf0d18027b182ef6b54afeaa0a205581160153cde15af9688a5a2145435c80432a0200395ae58bf8286482d90896045f15257b62d140b1b5019912ceab19b1c395752dea26c94944c6784cddf504b8a56b2b579c0a8100825a394ae3eb95a842af02e54a111c980a57a9b4a70a9bea023bbca9673a2c668708e040bc5ae52b8f2 0x6e4d5a75ec61b6d2cd874f8f28f4a8c0e732bcaafa4bbf2df0bca2848bcd4139328848a1889f8914962227665003db000320c0b812f15bc0aa5ecb92a864bb5226e4f519cbda533555418ceb5048c675280414374aa54439d962a56e06b2dde8899a0622c99ae7e59ed79c8fe405cd5187478172a5ca5686559fe11538d5a02 0xaa8c40ff4ab5dad49652a9026699c74d4145faa66ecadad594064e494c157709a085d83028541876f85e1151d73795181ce1948a59fbf1abc9d77f5dc57465e55713e5149398c245e8a1914886830b91bc7605f297c7605ea85c82f54197c3b819a3ae0b0022724b77456451c9a007f46150a978a2a8ec0bd52f94a0161acf2b 0x1e1485d297eb79218d5d8180a5f018b4160444e441ec8af8e7452095d9bc7f8094c365f02e40b2c322b64bf64a6d2ed838e92ce61b8f4e017725d1d5b348b22aeca1596066a30d7c0e79abe8aefca0cfb5228dc18d44e7aabec28a42f80e342680af828241f45208a9832497eeadf6bc02fc5893e01a8948a79430917aaf2caf 0x3a0896a15807ef30084956178559af3e75f9944b5a427e117713ca60283422e6f7d7a45e714c22005229c799980a00ac46d038d2942209036e6d3c08dd060122de2802d11b4090237419dcbed51d7bcd17c0300d0415a51c3001622e58bb1f08bcd2927cdaf3aacb07a144124a32acde3fcb41116b11670c40081b711631b802 0x80148184ad129b0697aaacc4a0c47351dcaa41a2bcb5783524b4c776328e7e3d3a65e91435f22fe19dc16710954fa9790501befc18706544c5ff822e06bbfaea8b9aafc2bc6ae0ebd1ac04a49a6464474ef017222f67617a232d42f56a01078c2f801658059bc62a0c80a668a910a8553a9505995adc81714005e6bdf5f855c) (l 0x4aa6d60b3a000225f2740e7e19d3575757f9452522decab8490071982144fc100e238184ad5ea88c3be2c4a0101005001a6d4f997ab51bbc7351dcaa49bcd17c20b2c10500070f63343f2d51e9d32f48a1aff16becad60a110ce9ababac28070200083fca063c60c472996c0ed847b230662bd1172d5bd9570b95278070d8214 0x6ef4aa2100fc6bf62de8a5f2ec234a4b25469aa465c55a4f866285ebec5ff155002052f75d42f4aa1afd5ea000d0fc296d157f94ae38bfca2cfc232629141bb46551fd2d8de541b745d54f94563b4de55140bca6212d5ae08c7b6e526d3fc059d2711a1f06a303ccd53500c3925e5146ac164462c7bf8fa85a0803c57b8b922e 0x2924f095ea56c45203e08508d835c29592692bb00616a07e03c041f42fd4bc92b075603768077d5c217915bc5552b934145a5a22d400415184af20a283065df15622a102088058110745229dc03028cb604cc0d78e580d542321095742425a41ceb3280321094e427ebb49598941918c05d4467c466df32f56b96a8ddf62a81 0x6f28e9e17c00ebaaaf0a95e99412672844379cc2f34a598d5ff2b442ccbfe2aa740a3d00e1ae001bf0206796a1dc01bb3b48183dc34d4d457606f0a38e8067c172a950c800c60d8572d06b3391a3785bf0d65534004d8d69f2f819a2bccd70c5ced7e75ea940a063e03783ceb97ab5e4d7855d6971b50d7c42a1b7c1cc5314 0xa0f4e0144401c315581bb2bccf146e7b80cf0103dc15029075de6d542083c610562272a2bcd17e85c3962ff1e95533c50cc06fc2d7865d6d5c6735569258256cf5e355a823567717e023ebd6425aa570d5e517aa5a8160a500b445a080ca972b50007029156b3cd282a68d5b2cff0071c812c32a175a11a7325e18bc9a8c5e9f 0xb21c10f4bc03825122ffeb09539d00643591165324eab589973653c1047c12e55fa14de4192ba52f9a120653ad7dea46fc3d2de5da87717e0938317125c4150e7c3d7975e2575e5c2960d50c9c61174b65dc446eccc7c2caedac216175ab0dbf81aa555236e3ed03c6e742a83cac46a46cd02a8326807bf5002f8088d781cb6a 0xa5233a7108c04471c121ad3b91c3350fc13875f6ae70a3fa898391632bc0003a22e2ab89a867115cd668ec50386780431c513d4038a29440c99aac12a3ea94813189a866bf2d5ab9c297c96831009d68a360d57f5bcbb50ee20e51304986611e24bccaf5ebb1aeb2a29be486f048860f514d2c8320e8c4d7115e092b2c22a3 0x988ed8944290b853697495edd48ebbf55e8571b59ca58148562d0158255912ca9c6b3ba8ec9a54412c58a073dcb0e44072d8e2f0000e22a18a61162e5cf944c30aa298461450cc23b9164f521bc8e988e7a515dcc9ca2985571252ce30b8b2ca41c108fb5664580d1458812578fa80454d95de99ec8e5a4e5a099eaec6431529) (l 0xd8a5ca83884d4a64045c6c330278bd95709218cac3ee8901c005965ea8be000e8e7e25a1e84b0440dde061a2327ef00eb8db573d000699a84b5d7a8f404bbabfb5f0148f3a145e8b8e2a0ee478df6adeebbb5ee5435fff5496df52b5987885d49385811e94bd2a8a6a9f70bca2ed2a437e2cbd128471b5a094c87c11df53280e 0x8598f28a423ae97205a8d66f946fab949ce5d22e98b5106919aba1420a9bca9220903d38f51105e3b9508eb850994998542240b24b1112c48a0bac7136abe149cb141de449d6cb5bad70bbf2c60ba0a811f0fa9dd478afe57df5188063f75775426a092e571f5713cdac02061a2258fdd7f956585f073f001d04f647ac25260e 0x7e8f185f486404c83a078bcd76a1a68f268ca3d3be5049f935ffd7c452f1d32f78b2a2dfea3321c58598fa8463185d4bd5c756bb5d394036182876a75d11f7098acb0984465e28243c925c8e0523e67eb0485003c74aaa83894acca141e3d265423de0916e2b8bfa6a804be19ce090a01331a5cb57bb508f78b0d2dfca3321b5 0x144302503c5a4c7f28eb31290a00a0046cd69fc7979a5dbd7be5717c9832cea17bf58654bf5c7d4be0e7e01048446643cb0eac2c08fc059596bd5d41730520e42a29b8f10b470f24105b050022bc0882513475ca00db8f2f4ebccaedcb59b0da6f740da38548fd8a03489d749f1825004dff010bbd6ae3cb8e2f30bb6ad4406 0xa3942f5ab9aa901e799a7265c8d7331328e080efa3f57526b96c0542b188180a03300034be442a09e4e2050084cc997205ead4b39229076b508e27865b6011c3ea5e393c8961400403b7afaf7803b6190972330062c010e3585019739245b948cc2e440d3ac9985ad064459e481c490dadca28759dd09d84480c47fc5564932a 0xabed652a1b002444a11e98b6c3744191bbf215b4b88070297d405577506ce28007ba1ab26013bc01db10492e4cb00a0a6bc004003d2f849c3ca622e48baaa9d0a09073f19911ac44b0b023d3149058e65cd2285aa56a31c1468ab6a035642a019b146adfd52a51e0abda833e92760af12b1e2846191bbc13917b62edabbba884 0x5090d9e4ea485c56a9f88810315855282269b4b511403f798103d084b3295ec16f3d61493d8dfa8c025e9e049aa452fc4ab0b81548c06c5804901a7b9a862b694484c182f109112f4480a405c2510fc895dc9ab652b4812bef442d24f077299cfb175eba9717caa120f49ca0a1a412f140b031fc596f3d5d404b773c054ce4ef 0x9be731c56a11d96a01fbdb2f87b248ac08da4800076fd4600903c434c8a0244e188896088017d2f011d92a039a31d717a363203ce300489c488c9aec113490f8ec5450b635e00de80d6eb6b862c68cb9424367942e1aa97afb16c64486c7c0905b286916c01e317440c12dc60a4502e2a7282e58bd22ef2a033bad2e16b1a32d) (l 0xf4a8aca055419082604e313b8bf0198c7a3049c5203da68b8b4101980cd508920350698645a0804f02904207ac7c0ad53f0a622040c8a05c01dd207cd41a648bc7c0d20342985d33c522817254501dd12bc117703fb2eacb87a8480c7c05b76d5049788d003da8e7ca671f45c67cad62ffcbd72d5cb173e5bcc13d7940674824 0x6014ad59431f3485d30e524048cc3f2bd11eaa0b0815dccd0ff4182285ebbc0848f8056198b82092a2da2a4b19c04bece7d42efaa015b98280f680eecfc719e2753354ae0e8208ee03310904c2d86000f4480214eca03de79069b281810a6545e8cf750c8412c3aa837eddc5f8288462c58b5506207a300480214f20d376501e 0x815aa8098d17041007b481fa780cfb29980170f0202b6910fc8f65fbd4263652810900026803e8a8c5950773c54221a6d1a98b4bd12430ac87e4d20f3503e67e1822ae88f8056aa08c50cc5c104b396cf59516d15ea177d501ed12bf8ac30f6994c77314169109448fcd1aba048ec02fbfa24db601fa556c4a8002d246e014ec 0x7f23e0059c492c491c562299aba863f85292884e304228172555b4943c00f68086e1cbd4aefca027b79b8ce1232c5edd62c5c3d4d21180feebebe940808021f7a3d59213000800f56a1df45c2301ad019f4601344080c2d546bb854e480013401f40e39025876d6056bb25a27c0d1de218077d6ac2419324e3484f85c22687b2 0xa57031f8a54cf50080c6edea029b87ae20a7104e5eb798106ec0a037a5108c93b357e20d2bfd5f68c03c40b86001957fa03ae06924804b6fc39e68901a6495d6500fbbd601e369c490096d2f44802e1e68984aab692895e972d597d3301f4a60494c92220b11013004580e98f053e195a4994f587e8927937d827ea57d0007b 0x349723c954a1059e0029d24d642935424ce003d08a71bfad43edb4680fd9f44c59a403fe4c16b5a08e069c1eef05524c6a957781080562e0984acb69ae64bdc280fec5aa25787e8ad46d0f03ac8646b40d85003c1a61d092f80fd80134d2260b5ac7e6303c19ea8b8959758512bc11f492db0553c8533f8511197280fe808ef7 0x634c065b86e120ba094a6902033b0aa91f0a670e1548818268178808b2e0687a689f82710323d43301fd8dd48a05c209682da2aa9caeb972f56bc02806ef72b99a810e8106ec2bf9064d3002e1e040567423cd6ac3c91808cd024e81ff1e06a8742191ad03665cbdc280fead3eca29e6a480221400f069b947d0028c07dc480f 0x4a1a834c43df29c6f9cc601a804ab5fb8cf9bae66ba328136810e92719a84769a80ee8a6f340ecca022b982096aacb6a04bbdc2b3000bd070bb21587e2927332874f014081c0d3a10fa099bf00ce01c371802007d045cca460aa3ac94ed976250017d05b5692a01063e1cca275568d201ca00f624de3c96ee080c59982a36e7) (l 0x8a5a894580fde60355503de019198064804ff0f7514800114338c91409755071584a2954250e2854941a5755cd6704f05d6003c27048029b1b7f014083c081c49fc49ec117a082d7d60a1b802370392c94f8049dc6700e244717c1173dd5fe348450ce0000183f94a1513881e88ba128506928ba429140b8410097481f4d0af 0x6e6cbdfa813eecea02abc2819f428005ec94ee97a005c78549430d6e4042e03014124684afc3df43e87c28903281115e60484a1a6041c640f950206251ebe55f4429c247ac0426129a7124012698589001ad0b96aadacb2e28096f7ca2578cc8d16160e8cb54225e4025b16bf9cc2609c2296b2cb8b0a03c2b6b1a0124a2954 0x5d9500a3533b4a818f3a0af947d2b90728a50c2fb811680c9af2606894980efdab3c01ca85083bde817825048542aae4ec1a4200a11a853b0c0d1faa78054672ab4fd107e0ba01e2a81419b2e8aab5fabc4ad0848e164b5026d0b82e0825aeb6c2aa72f2e70bd92f0ea029be02e74a051a04fa91da140651082e2d759757c605 0xa67ca4d102535d61302ad359fbe5660021a810024768542d3e081024b6a6bab801902c2253610836ffc0928282043e378d210f40f00213440955408402bd1d429345c10402ad207c50670be12de6af1342d7e7ea844280250d304846335365432498dd49308c0976d75ced739550827b52810a086c9cef015b160a7b8022604a 0x5b8e6ea49db0bd02ca6b1d2c2c4cc72a1190df9eaa359a806f663b8dde121b31f1cb832f08a04aad7e125b17fe76be22f6cbc5ade7c4a86804ed8ab102947653ea94ca8d2505cd96e2db35b5d652540f4212ccd545c476ac42814008cc8e1616740ef94de4027a4a7c0bf9d68105e5a04b0fe0494141021f1bc55087a0783235 0xc52f0aa1a023b6aae403f100937f95a0e3a50a5dbf053a926007a0adbb1a8042434ae0126c84a293e2258fe56b306cd001d056dd8d42243127e591951a5c493b61653508d563446efce1453255e250e19b6a3c2934a123a550a757cc007400f7635440f1a2556303ebd578953aa4a9c8d0951a7e54214fb44d29542cb98da633 0x5e4dd31e2c5078d022337c1c149cb502c62b9d2d86a54a2cb468caa9276daf46b2b28477981aa87780412133a110d1c3af18a21dbd7405cf97b95e39592eb010334b1bac76a6ea84600bbb2ab56b6d2980833758cd2cb48dd63b5375423cfd486f1bbc340676e560824039eab6423376383a9dea3b524f0a668a127b6168f1eb 0x4018b848c957445d094d44d6a0981aeeeaa892d26b3ea8a413508e14240010c8e1bc030079dfab442acbf14cc049200ce58b352a93fa2a826069bba2d24b3e288412579102c00bd30155a765328d8b42d40f44acc0199d6685300d17802d233879a12bd22d1192ae52b33a8aab4379020a059f13fc5acc20b400f4167409f63d) (l 0xf38069a93f24a8c4534caa0ef822036d04e8352c832a1afc90a1190dfa6281deca77b5008d0708d095f9e356daca4a4aed652d54a5968d1fc6babbe545aff5db482259da82eaa5ad64c692328041c4c8a09de15d3e90e192898d495ba82275bc2bb7057220b378d9538b029305cd1682011f4420a6293e01ba2d0403b4020c92 0x3df5685534ea4ba62836a437e8ea099c8248dc5caa36d4387f12aac7cb66aa34a354fb569280413257aa2ea64256b81a0815a32b86b73add0b30acc4bb928ac109492b332823f85c81040fbb4ed253259800341e6b1109492afe1da4cc240112d966c5ce17160410378e84258220906141c8649984124057a1553c8013dd0c31 0x4c23272847bc28657558d1b02d10a6a00ef6a33b282681e0141e5071e9a83ea475028de4974a651d3d4940e753450674504ce3bf2970a3b2a3d403751a690ae2add2b752cc8a002009609981c03ced3d10260f35d9d20c0f2e170052eb3729a7e8aac87001a0903cab22284d2b258891118a2ac8508818f8038da6d673541dc1 0xf859a2dc15c9545a7d4af5590f21c093d6505b80cf0f859a2dc15c8934fa95e818615b847d48fa4ef6051b4facaaadc3866d5dc157450d1cf3477cd17c111a7ad2809e010481040c805d60204192725dd14bc52b0cc08d57889c2114f2820ea24a081aff065f000ce11467eaa8389403cdd4968959dd4134483ea1aff02b596 0xdf8801fb282d07e98f82f554200ce83668000d0002149609984a2a799e4b4c4c0303cfa42ec303cbd5a7d6a05a716735590e01e55910e14a1103048f812807bb452840a1afeaea010cef2a21d457cc5e856c33c282691e096b80387680408d50a6dc6d4bc52586016d018d0a7d0a5d0d1ccaf46a79b841849eafe2663b4b80cf 0xd83c4284655508ef5509970540b007f45f5522ab4791030d79423b7b745b07451ca01bcd7044083b819f141358f0ca12284492c52ea027a8d2f8578acd8bbe292cb01eea2ca963e20f7b01ad06fd012d258e06bdf4042e847e7af48b3da855e86821bc03a8ac5008de41354f0aa1e02303fdbc56e33d2826a1e1140fb6e6503a 0xcc506b0b4f11df240067a01111f32d24a8ea864a38c008bba1a014432ba8477babc404826d1e29428567d67a5060e00e45b5aec259e2cde5a044a38c0089b999fd41364f12ad32dcc506aea146e9e06656508ef657813488c0048e8fc85a479a40ba21d612000ee75328a84d1aca8246d20aff0506aca0928e30021ee467e504 0x1bc7580f0100106811edb59bc9c04fabd01a25f81402e728980cc185a6cc1dc5f8159821ea4a08402bf81f20f950780100cb6aa504cd2681a7aec3cc506b4a8efebabb62d28a190a9404f578091494718259508c11f6f95d8d04a09b878c514c62083054069b54a980d580800f4eb0183be8c06ac2e128e82cf4601343ce815d) (l 0x9d646d00afe406c098530f20885900eba482ac5a157c3ae28276c46bb0f31bbf5b5fa96965485684560c93d00664b8b0b35f5008477da824ef041378f1ca162b94b7caf08adcae148f1050020d30d0126cb4301018aeb30a0665b1b951091aefaf2f4aa377cacb2d2a8408e234815d3d7a85be868e357724378047291a8a08ca 0xf64bd4290de175a1a002112882701e8f20a172814090d94811e8116894d58600363c094746023340f1ad50e84cf3849e834aff57da301ab1e21f409917f813efa75d5d71413f5761e6377804664baac1c2c24c23288256df8bb7af26975a15413e3d522524ec0a99825f216a850785019ec94f894fa04c6b14484844a12d315a 0x560b4d2aa02cfea5a41c928276250c14dac5634780564b08a890204b0731094bea81bc620ad56b43ab20c0157ad32aa80b3fa5690722a01d8542f58a0f1a044625b61b14deb292eb6b722d82a8d06a5512952ad80516df8b3baf0eb59fc40a3d25ae0a0330093408f41eb4c34091b2f2fc65d585811fb4bd7ad0cb11a46bb0a 0xb5ad40a6a2ae5a29590564b4e2aa02cfec5a41ca28643252b0cc09f5670000086d0bb32f48b4c4c1440490f0a47511a5d8a900155ca212981767535dccd5a0d5c06447950f8d2bce141a82275d2b2fa9b5b069b36e3a62caac9ac99c00c5b8b021a1096327ae2a0619ec6b69ad3e5100317fe00d85769578eff51096ac5a2159 0x6bd318357019e1f0b345b82b92d2b9c2b2407b7aac6875345420411eb1512d66ae27b27b02eceaf335655a7ca20062ff04866b4511969e5ac15505202cf655fb95e3a315906cca29e5970350d17032f2c2be114ae4c42ba552091cc1819498d50378ea1535157ad16ac82b25acd69d554059fdab483955108076550cd58958d1 0x2b20da1473cc2f60a010d95507ecb51a8f8508602fc413bad02880fd98123519c014b44750854037995666407997f0423685ef150378e645dd008adb1748253a3162ff00e08bb32fc2bdb2d1aac8367518f2ea1aaf487982635650490f0a47511a5d8c9001564a0c2645dad4d773456875701911e543e34af3850ea089d76acc 0x1178c45bfaf897d6446c977bf75025da0e540f89855420ac9994e94ed266148ad0ae85fc108da55038bfd930456a409aaccaa179b29ee802ad04d6665d8d4006c4bb6a92eb5dea0aa944051666525ce4b512e312df0b410011ef875e217625000d9a39fb4ac5ff512d3eb502aa00d059fe0a08b847b52ecebf12f6ebbcabc747 0x6c099b62ed0bcdaa79b0e4d3f1ca201a40eaaa34b295355ab15a543b235567f5039e391068e5808bf00d914315b7abf89d165d5bb151a558a7dabc55f3013e95e2a0e2da088009a806e0192bdcd41459855ae6d6a40a8bfd5053ab4faecaa7827897065a057915048479a5da97695fc94921c2da00d059f32bf8a86ea3c02ff4) (l 0xa3562aa8a8a29a8a4a28a8a0a27a89ca26a898a25a894a24a9303090a4bfc23a88ca22a888a4bec21a9c6202c3aa20a880a1fa87ca1eaa8283a525ee0e55ee604dd9f561930a051edbcee53049844102e98113b541a2b954f7752ad46b5baeec04662cff350426df14395045c18522b782cccb33ad2a89798b03d898933a0791 0x50ffe111cf5aa96d75700431674b57bf6b892416ba8a84d083b947182af560d8aa34a82760ab86845a1555834c84c06651379566104adacb6bada6abb0b147213ed830b551a757a8683080c078da6647009f469500dc73a1d457535df8a5df978850d7cb3141c3a8a6e9045c23e2d789534808e801efb0bdcad0486f78ce58a8 0x58290dfefaf0caf1b20e4578a5388096f74bcdad2403c5abecb92ae4cbd82d86abf173f100f44c2c031a08da0c0aac2255eba5a5613dc7e52a4aa0ee8455037c1a669fec7afe376b2184bec13529825ed86afbab844c06603126586bac2a87e9743aefaa4c1c6bbe4858868f455c0554b1f273d4065aeb360902bcfd0033432c 0xb1c5f0abd5af958adde5932e4eb502f62ae1ad8ca93182c5a2626019da1d4842aeafe3744a6175a099b43aaec81558563ea3c50c4021422b34c718320590d6ac450cae4343276b2a24d64311785532acfed9a82899a4a481556e0ae493f8109e02d74003c130f58ca1afdaeb6c2b459360ad84aa829016608ba07c628026fb2b 0x3df2c005fd1ecb322eea807e5cbeb975c211e619e396c3deaefaa3100437d81323024263e26361d85f3074652a83668ae8958d8512b78382c2766ba6abdcb0d25f9718f402dd029d1ad58241e2d419f78d504f18a599e404f433dda960a0151800423a886416535ab61498b884296a962925a515fc0646b41a396022ed164cda 0x128000fa6041c4f9e9c529dc812040a47a60130c26716a68bdb0b6e2ea48b019d50129510123b5920066db7141277274e9320175432957743b07055abd7ab72b6dadb8a252a80242400cda025a4023294760e0a88423094ed63ff810e394e80449cdc4f329462f1aa580d7774f448d3ad143418408d06b422a3010f1ea1908ed 0xb2847905f05703cda8e792518df481c752b42f00208edb2a9860328e538d7078aabe6abf2e34984707a01968e0a4934f20be02de463c8a8a4b35080c68249958993814406fd3b19a614bbf514be68afb7506bd4c80bef22bd62ead5ac989720365504a392cd16d60237302a635990a42feb08479b8be6c206b6055acea930a60 0x42a574381c45580b7ad9065114604ab85308105a79e497c2557d69057d841e4d7f64e608fd1b072ab2bb5ca789045500e51cd01062ea316261e25b7d7525880cc12526259130858d1d0019402b058cc114351dd519861bc2a02bb3b15e0bc01858a2400d3b6faf22a1a7bc0aee2994a3d423df96301aef0134eb750d061003c)) (n (l 0xafb3975308068b504d084b211ea43cdb9e9142acaa13d10ea87a004e9333094041605dd0c7ede7d5d14a09a1f1285b25f611b2407754c7f6038364004120240df40cf42208fdfb2364e60afbcbaab2aed661d26afb39652cf06432530c94743caadd68224ac289132f2fc1e88930940e6448348a9240c76cf5032dd5540d74c0 0x5650a6416f42f00604409b65211126548011df996d356e3d62d6099d8635353c75407cc3d002f473b62ec8668030221e0845522d3543006fa6435f56e3cc3a555f6730a69e0cd0f039d035d008268c521809a94c167453ccaf2ea6108f626039d403099b910f8c56c58bc5bd5480891c2aed6bc530810da99e597c6521929d28 0xce757985e4a04f2119ca656658f2d278950e28ceab57da0ab23bae18270a81934b51cb492ba40874f27108f82a10d1e4a8279e500f30b4aa9d0b494062fce794700f00a3d268e0483b2965b084d0c9717e3f6b71b2cb494e3ccaca5fc0a5828d546011b86f3984ce617955dc9a4b3708106ca434790a01052d00bd267e05fd49 0xb6b493575a8b6aa823b2ac38d278b71935df489a982ff203d655032846b1e8979c508b85f2ca2157bc02151bdfa8241006583510d059f9abceac240977c3d3aa679e5149c689a7ae31e16b2d883a14caf2eb4c2daaa93006024e8a279c52cdf2047b4104f06010d1e5a8679b50d9dc2e0c802476ae75a4d2eb6a2da4a3508611 0xa25029de7156d51fa1b1006cc2808e433927e562a9cf17c75cf5412018a579b5595748a581832561a353cb3cf5e7d79e5f8a873c5bcda4aef200c6409f553d02ec4d050326f80a332a400c048883ba0a77aa59526a09a70de9c5218fb25300fcca3108fa15e797d2a1e7d532b32b4c74ad4591172880169b5e6563a5e56b3226 0xf483b7a92773520edca41dc9473b6a8e771518ed8a31db14635918fb6a49f89483f128e7e2518fc4a29f89442085a1906ed08851e827ae504804745e7549b383c59015d0b682b2526c668b849af973468fbaec40f7da4c27dd64a09ac99696552bc0209c0da8b6aadacaef2cf573e5cfd6b75ae17c8508ac572002ca7a05e857 0xe8485110493a805440255c5f6bf9108dce0540ab483298712e25149a542c168a069b4255a1d6c426910d024822a7b4a8096c8c1b9bfadc0ac138d529e757b0b2b1969244690173675848a2049f57f50eb76f294520784918b318a214799612b14a978151225261536b9f5019443093d099d1b9be2af0b6ea812e906795496426 0x218984670f36195330494c78ce2000a8c7360d430366038d138b89e059a41dc8a37383514cf2811cb8562d950a44d0515a26d6db16fc5f08b3120556a2b4ca0d04c3287fbd0c0c5c4570c510db2103a46410434143af23635099e5920f3a027a11800159bef098d84600104a50a1ec8a53b5c16734b22940af5f541b70c91229) (l 0x58a85c4f03d7a8534c13e914de2e160857ea14aa51229e8402bb7ea8247328e9958750a81fef1350aed4297b0028824a55d306b3d8853080a5882b80056fd50a0d26de6d56104298318a0c6b1055ccf601ab253e00c683801aa027887af2b0420710ad0cab80056fd50a0d488080cd924c52ccbe021840e5528482706dfb4941 0x752b0672a303839b06a1a4592affdd0a11513615daf32f21e1012784349000636e8508bd918c502bb7125f71432cd872101fab1ab872a56a99e609223649314f3226f604960ab26eeba15d80516806a15db85a1384230e54807b043361202cb514984c3a9583395181c57fc7360d4326e6229fde302a08284fb00cd1b7c0c000 0x5fb2e3800188a824b7eadf6a420ae2a54ff20c1ab7c2082fe4005d280aab08ab964c25338722953ceaec28804a693041a84b3012b16aaa58a2981c78b255309846e850aed10d07ea01c3942a256ae98042a256b27116288ecc0350a2d6d560c0496878163e061ab0c52502acfc07068840f84002c5084624b8729ec10cdb5158 0x61d64387a273e6f1139b55586ee9b8b901602c742cf483b31602c97cc649cb800139334402d55744e3c097d2ea9aab2754e987aadcc356ec5210b00e208285ac08005a2c188a8573012716f294169c2e1573012d82974065008d804ae0001e2b984e1c4e0c6309bfa8c01ab87252b79d5d83703c27432c54985c28e397078c16 0xd678716b55a5084b0b83421e11593af118b456da5bc9642163804122c0d310d8b523f6f1d05a25926084ead87a3f0082ea029507db0e1d7a902670580b7db414ac56cabc7298cce5938ca81ebb56ef06813a701b6a5488378e62761bb4083c631aad0ae12c2e43cb396ef590a3893244e8d46039358a3d281318155c65612c43 0x105d600e0414893b35a4ce62e74f04efc1e2b313da93f43c0c6170d28893b353cb000d70e92f953dc940e60001a726a551cad92e15afd504e8c1541cb418501d462505d2a184b649dd8b0409dd491ec41cdb8da94a896d822bb56131aef06805d6bd6bda026b080811504e62c913b7022a4ecc09bc09ac761eb4049c052c12ba 0x87e01456082701d346df148c8281c1cd8350e74389fdba83b689ca0e2816a0d285d6e16a69388a739acabcfcba81860ca61369b0be633352ae6162904549e0003bc613a638b091fdc0919ea4179a41c064361a0d443df51f457a0b04502ef41f74831cc1a72ab599cc6408f6cc44f1df12aa682c6c25082bc415d41682b09e18 0xd414184acfe7e5943c422204fea31321c148da026d279e3f9cb3409ec09dc992715314bb017fb92285eea95985dec3cf50ba5041483bb20aa707306941ac832e002d655afedf52e0f1944b212292c9713c0135c3650cc2a588ab5ac01450a89d2ba7ac02a274acaac9cc35055e1cbde3ce840db041e06709e582a534b58518f7) (l 0x149a52c9f1808b42e742eb60ac13f89200cb23889ef93254609ed82ff49eb88c027b028f028b64788a44d7b3570092e1ca163a8e2551005d187a50287425904dc05fe8e443107701081c1e534d1c49920c908a95c024b872858e90414382ff40f74dc13d36dea41ee4a25783b6924b3499270508a82ff40bb809b76f50d9dcc 0x43cbaca9ee175a4a0730000d1cade2e9a0c056bf0b7d0ca581898c2889e85befcc5b8290f5c2c776320ebe0116a3585d6a509314169c2e1423211105feea03b09c03bd85cd004602c716059abb1252b12422a026d027e0bfdbb16ea5dbd52a4257d25829702536477baa6695c020a092825e1ca163a210855905b5941971b06e 0x7b75079443081c8a5eebbf282593eb2ccf200e1cc0b4159177da4b100a8af7509ad04a244818eaf6ea0f288620aac840e0a6c36f8ac11d16884654d20ad12038e5943c42321111a891b4ad28a5095ee2a11d0b441dc228b1ed417fa053c9fa23126144647d9fa004970e50b1d70913e705fe98c1c88610385ee9254e2508b869 0x622b234cd024b872858ebd6bda08089fd847412a27ee0b80985fe869e8d027e610c2070bdd7a915882eb46c0b0b7d4b83c76b2fcaa0d75953dca2c532d11dc82b158033c2d009b406989f7a2e7458f6aaf527e88a5a0a4c288ecef754f0553d0024a097842e1ca163a682131598a2c4d6b291603822b22879bdd412893215c75 0xcde6521bedd45000746f0ba9bb0b64c44ab0a169a0c4643f4099de2a858140762295008e9334092e10b872858e80fec54c857164500d8d71a29a1ec21a00f28861039159140badbdd408b4031401e52286983fe90610b80fec54c0b48032a8d14d0bdd4020f2e0ea2404c3414da63011b7c14f89ffa82c2ff58862a88c254b54 0x70e87a1055968815193449a2f70299a25fc98510504c0aae22a169b11074635e2e8a07a2658632452816085443081c2d34155c8eea118208185a04fa400854443443e054820156b9818535ebb64e91b7efa5079d00a55dbaa17baf60b64c4079274a143f36cc8663811d008ccf22c7d42c040a698048307916c4abb715ec050a 0xaa85c6804123b0434662dc090025510f85530824319436fdfca111cb00cd30c3217da07003f9cabce143f3188dc031cdabe68369a8e865e4263b13558c22a1141b0c6b27509144300bd03999a4e446c05b6a9582eb91c3c23061031341ef6fc5c48ecc25184d4990a9e40b01129a6183a107a4185f6804e81cbcda71339c0941 0x10b860e85f685581ab1f835d0a41e00fba5b2846a092806fb1aa4eb54090b994fa01534f0accac46581b3048a2ec62440ed2e0026942f6ec14cc45afdd388f10507dd0ab054ec352e887809be88686df30d2e0a6dd51493a310507dd038e27846a092ea8e218c228561d8509c508c149a1569f2054e5d1498510507c06a832b8) (l 0x2c04ea698636907a1c8ec7c014e8487a418eb064ff3719c624d426754a1f8ab435f838a360386cea0b17e6f007ed2dd424504d7ab50c838072fac570c0359ccea69339a0943b055fb80546286e35d3105100ca85c69433618b4d44d6f0c1cc095443081c10b92443c0b97d031b6fe5027de152502c04aa18da730d3086d20f02 0xda662065b8d23d8197b7b1b2096a10700bdd0794159b6b56ad5fc9ee41829eb055ef107c02e0656f5ebc9027c6dfbbd40381a84593fcc32061eb8618da1910c878361cb1717414ae24a29ade109d84d00544cc9850900bf53147c16615481559a05be0007dc42ee42c7058bd6e1f66ac9fe61169185eee26b34979164ca0b0 0x46a381b8fc6ef52c1010c8798a143c3b1cc94e8a21be8142aee42c04bf4d96a865963aa1b220840e943d216c00afc0ced06ad0cbbe1c6a9988c263284816c7300b3a236fde4a19c19412296131af41118a7044b1cb50c7006470fb25ecd7a251cde6e349a0f87b381c8ce5e845a2c714ee5d49898641288626b8618fa211484c 0xf847010366279f8148512c201b9f0bd492d5223c8e18da0c164825804f69e0ae0948f75dcd63863684004aa5704e54c1682013c15c440511c12a860a8813c44c168202ee518d611c0fc7bc148d0ab89e12f944a83b8340c4df0ad7e187bfca8dbe73150032be6aec692e33818d0a93e41843e980a16a838a0eaf80bdfa84804e 0xe9ecfe7c01f2a189a516d13025509541b4d1aba68bef21142604aa515c514c882864189a8f0c66dea095c192ee0aa73c2e33c705f8291a151c149ee2ad22c6c06d60e82552114255c1d5508d9611a45b8ca27bc286fc7000fe77313c7b49210560e12c5cc04b6f68185a11a94a9d2f4a0c9452342ae27e0c9a26e6a0d3b2636b 0xc1eeca0d002290ea160aa6f818dcb89fe1a8842385a863e802bc9c4ea5be47e03134255c7104aa189b85a6ed5dc6e7deb578122cec6980b9350d258a92048c6299a2fbc0c54325255145f0480cdd04e14bdda9669a350cbba54ba064005d0d845a6e8a2004423e884520cbd4a60580c14d30cfd20c327408343337c0508806f3 0x32b5f864e806bd9dca0ee1963110e1aa19d4da49665f0975726a919140576a982703234025001763c9281ceeeca0d05a2782284ead300adc1702450c5d0d15d0a073ac1eeca0d0a358a339c24df2d30f720b81a5a04f9f80c5d099768236e16da58a84af996881265de2a9ee2009d5a60a3182e048ba439250c5d0d15d0a073a 0x4a85e703a1011782bd1335ca2e48b8b29a19ba94731cc0d1443f114035081c8a6a0b811d810105c1a0bd3b34cd050b922863ede2b79a9ccbd55e3bb17c4530b1cfe37100954f700a4c9304450353794503bd448961a65f7851bc0adc13285c6863e856a28aef0b89a1510b410011580d92e66ae27e6ebbc2868a09e3ab8f2827) (l 0x81da27d07bd62c82e3439524b5499fa800680412007be4a98ffd8a810aa7bda2b135d908ac22a36c2db41074a3db7d50cba2aa2007a373af50d2d029d0d5df2573f541dc1178a85f4aa8036b41db51e0871252096492060005ccf07c203af47e209040d0b5d740e3affd72209d0b2a0d83485dab460a3b98a5dc100a93c55ced 0xada51308dcec140200fa19789a812bf9d4d707195f0a083bebaa589200e13c1c43ed5122528b34532bb11b0c4976c2e14b672cd62482fb5c14520d782e9ca0a0c257db29fcec51ab50d5dcfd422c02007be4ab89ed102b5be141074333446423af69241d25ed0a542327a53146ad5c4f28fe052e0ad72950ccd7493e4430d5d0 0x6686c6f98a03a813e0102546df0a0111b9d9284838987d2022fe76200a816bb902c60586057ef60525cbf02d511c8c571cdae56a524c7d1243a693145224812318a2cc0ed740510c243cc9ad548c343762103b89e010dad299e629a4b209f0fc40a50214a4782e529160cdd2c948763a95c40cabe8d72a8a92405a82e1840901 0x6bc93527ac9bd9f00b94978b285ea0961a1a1b3bf986eeb4834883b6bd424707f21079e69300818be1b997b0b78bf0a5797c46c6c15b1535d7b8044d349500ddd079d4791b0a558a53b2c5be0528c0b0d1b015f9b1551f6527da0ae78a067d50365635821b88c8ace272abc82a8149b676a1603c50dbd34cb389a8248a06ae81 0x58eadd085694c705e694c32cc10cd4409014e058e52fc52ec632b145d37e5629a0af04a1f2886d829c4e5d523081c021a7be7ad27e4a81aa02a802be91b7d93fcc24204e209e0818bc9cf148407aa52dc56a03ce105d0dcd29660b1350c627ea5d37d5e0543d50d9d64ff3098d0ddd34a9c091e72810bc102954f710f7d503d 0x8f640e5e8facc356fe5c0ae2c26f7a70f805cc8f185659066a09797a8696888c250580dedc597185055e0ded0256d387c0e60880b8613cf5207f3e50fd44303140a5081da406fe8480dbd3c8e01076d8ad261172b4484c0081cbd10057e20028236efea4420dfdbca3c069c02817f6d002f66fd022eab80c14325e7972e50d1d 0x2f5c4cc25007c24b4315b9142208a818a05281aa05a846bc45f29baa8709d91c46d9780a0910143e7426b42f50254115c19544580d5d503d40a5e0941234a8110838751e2f4659740b982e3097a05f6a628f82ccc7914cb368a2217c198920024e985f32a9186ae806a163e86a20288607a840e011c01301200a8dbe19408484 0xaa07035d7d05f7d562c47507dd0495077119443b9944450c94207b9d48303540f50555c67030072820a05aa93e13da19af88a2905140950214a6784e462294ee6b2ca427743254e5c530092bca19a826be328468381c04f0553c2502d412501d409f5dc4edac7d6f6b712eeab5600a740d4202e472e5d0973e5148422e351054) (l 0x2ef8a0a3b34b81d2e60a1b3a1c0745e533151b0583825df154afc815cea222864ab1609282aa103804286f2a0a0ae15410ac4b85a4b1078aca02a0906b80a550a6b8a698147a0bdeafbea09aa0efd9874a69662a815f98286ce880ebb680ab74557712d4c7d6fcb72ac40cc54d750483874f7950886442b12eb04b13280a9810 0x1dc4a510c135039417504540a5081c0c06fe845dd6a0ca828a07a824a06aa93fe42f1ea490ead0c808a0c2818ac600bf65c016e872eb261638152bd19e96a5d4a0ba828a092822bc02ad429b60e1d04556c00880b7559420aef2a597adab1c5b89d3465d057d358042008034e354620b2816a072870de06ba864f2d70752c1c2 0x871e81d6b262961cdbf9864f3d54a5681712a41c0941461cb87a85c228413235ecf630f9437740bb58c327c12d64288061ac713a692a01799c30120e37d5089585651d893a108020222efaa596d029ad712a2d270d4e061ab87a834e414d670e9dc8572352284159978a4f20af41603a77215c8d7432081c039b7495f5141554 0xd4d33ed4165079411507142170e2d10d72329c6c2114df5a43a3407346e065818f154320a2a93e13043782845f28a712083aa05282eaa026151600d758e6344dd274d35484010581016e9a412507143a745435730b01d5a0e2830b4903970c52c1c4af02a14019504d410505666ad07ca1bbbc5aa91b3e01c30e50b841323588 0x94b65ce9cc628a17082650b79229de7e14d3f13d42269dc48304541e5085c3a340ff43af67a387ea2e3aafa386aa2a49016a0b86132858d9544361608a9bad396574183b1b01253ada91cd51ffc1ac027008a4585009d34e5d480980f145036d08860e94e7382a04dca70a660ebc303bb413553dd18293b0efd0536b0202ed13 0x4e61300396285a686422ef454882aa0c281ca112836b410c949630071b8d355514944300c44bb25070b7282bb0a4baaae76a012a802aabef0982aa83b9c401560340c26a7b81b6b27c5280281379a832a0da834aa4ff2ea89cad42cf4220a2842b8a2c4109ea6b8a20596a2819fa282925886b135c517155f39409b422f95502 0xcb8d5318d8016b80e726a0b4c2b2a3c80e6cc3193a3105c62fa5818e82aa8ebe32a292832aa7bae0bef2b7a82b344051056f45bd54387a4a2a2925e30a9907941b507540e508941c5e594a7981462cb8c2d267a0645000abb8d35654d5610a29a9b2b3c5dc1b92059e84d2e028c48dc031e4aa95b0e7d22b63a38e4165527c92 0x629ce416d3475cac58cae20a170c21140f7d095481f0ebdd8c83069cf28b0aba2846a13a842a10b87ce86492c38638b8eafacb7c2886f955c8180b3d0754265049420507d43c48f246501c319b301c5d98a70133b86008a7f03c7416fbe61a6102a2439f4f2242c40ecc143a7c3aa06e614f7388839f6cf4242f2eb79a82db23) (l 0xab6044013a0150e7e218dcf3941a73ca13a840ed205a57456f01d824809bc68014766262875e806ea720be976981ae844a10a832a8ebe20a6985c2281e9b98a82e6858686a6828f99c5aa05b03e084874c6058e455e24111494b2ca7d94f7039cbaba2a703214f82319162e4544874ec61e80e0581497925e5d4b2c121174576 0xbb680f775857712d4c7d722b7c2838e315522cae88ba1295480d75505fd4b16b01036ca02a2eabfd05c4221bf92858e88ca0da903e22a8aea01b804537d2b04225075426508141950714285085492405de0e6d4ec2200e77652039cba867b05b612d44c50ebd125d7c51507150314ff722a7600e0a4bc92f2ea59773002297cd 0xe6dffdc52a26a29912f4026ae94a1dbac535b52a1e2a167c518c1517935e354fe297b10c1a740a14a840e043b7da893e86ceba5df4a112a9ee073995e4545a524b0518f2e3ebec2b240c004620a2842a0fa846a14281eeb1864f915ac85100ff58e274d615e61e7862041c718a8916574250f8d2b0552035d57325ea948207d6 0x2004103593e5141658014041a09062d08dfaa11a83ea12a848aa4ffb4ad92082ca15283ca07afe8bf90a848ac4dec03179255dd603030e9709f26a00a00df8ad1048e4245075429508d41550817dc508d51411d7a0d29443e3548ace208c8474e2208d71aae22e4d4464548cae1cc5713ca8f8a8dacf5ceadf2a2225708f22a2 0x62fa3a2b8ea75107e694eb865ce8f20d849002a308173b21fda2daf9405c60f0d1457b3050701139128dcfc942c50a9427570dc38642bedadfcae1249249cc2600417508942b506142552a5614171a41dfbceadec0e1902b2791062dfcc327c2ac6010b41c6bea133a2e2e8aa5188915426541238a9387f75e15d301cd717ce 0xf395ec5482080e85058101fe84ea16a813e970f3f887ce8246e018f595f2a10c812685ea11a84aaa4f844c2112e98a161406a48214585009d35e5788bea69846a3fbf8603c5d52e7a43e346e7aabd8288069673852080103099088242a508542e509142254b9a4ab045c50480421508143fb68a094a54bc16bba6ae20be259e8 0xa9426500864a07ba18280420500ec419b4320316a80c69b1aa6ab15536502cf6e02a9618149ad9547102e183a09e92a1eecd849ba8d93b5d44c556361543412a6e3953f5e4b5f50d3ea2153b6e6b5f5c69c303ff4c070fcd2a6e4e7c2c0aab5268608dd31a2a66461d375afa8fee520330ad4245717c1ad1201460302819b34 0x9191afb56b641eda2ba8702ab62aae051f0a8841912101a762464690607b6955c8415d492de38881f8e0c10384e84550140000ea9a1ef9250c3a040a68b95530c8890553c8d2c8d7f00f6d6c07962baf66630fe023e83aa16ab8ae3228bea09ec0e58345fe29ec0f7d54c2fb429553ddd0106177a2728c2a282e50b81285ca11) (l 0x3450d942c5717c42211ae80f600000e84ba0291420860a1c28c42c2c8104dd9d4685d454ae066a310ad48b504be00a74d995640586ab2abe0b0b2365533df405cf948a0ceba8295c0b942b5188a43250a9436517d4005b1aecaaa1af58844034001a60aba1fba15aac8d89782028045d870000635d3976c1e8ba6295cf90d728 0x5c106dd0d41bb430b439b44cf4b241606355377122133d2c905818d41738ab5a2415670b80b840fb040ab53361c1154a18140001d03f74f60046884eec610b94c0c14375717c5268b885e848aa7be5eb84a8c43550e5431524870a097a03a26b105d04c3804bd2ac6105d04a95f6d2ae616164044d34097a1902f634aea4a570 0x20cac41c3e850dd42173d8497972e14a31282ef16083f762409be8bca15791828f2159180010f0423808fe3bcecc5e50fdd89055cc8d205d6081dd01f8c8543451cb86eae05c027a1a837686168736e301711627893a0109dc8943751c842e63017386358905820ab0fdd137d1794ab7b234651183d80500043ceed4420845c0 0x551546c036d8879222afe1152d017575c50ffd127d083e3a288918ae3cc5d71449f64e157b1ec571d544012c052b43c8a8e388069577614a31717c3b5922ba5852a4953df3150dd43b50bd4d174510248385a864a5909943351211500d10026ba010c821d2fcc0507000241e86a4500546d0d317020dba1a8376fcc05099109d 0x3a77214e3a074d56906482a512bc17b817f8ac58484ae0545f3175c5127d00b80b32e1b880681b682eb00052b111304571260ac387d775039a38e630fe29db4e15249089961d03af5d00056ad005f67213f5b8eb214a901d351e02f7054a25f95005e62b061210a8a2eaf98bae287fe80400028b1609ec4273a1d7bb7287019 0x6940984e86580510c0dca191a2eaa4c009e42a50e943650cd43f5029ad2a00a36a86aa4d1a95751ed40f03c50d175806c1610d6a3f001b431745a50a943350f15682709ae55b2fd968a02f37a017575c50ffd10c92c14660bf5282768a61c2c8000b9edebb6a8d8af62d554ae115e1c469270968088a422a47400bed491c8574 0x902107849c7a95161a0ecc655104d180191902107835289a03be93490606a83627014bae50303044780c0730194182106df3cbcd943805ca1b2903ef923f0b164e6fca17c0f54207d7141e0e60803b50e951c70181d0b25303e5717c7e0056807e906193a2da8dea2f28843454086ea15a872a2029593158f3c6ae306c0d6a85 0x2212840e21fa0f00a670a31114d34872a20a858d2574b5f902e03d51056240c82b369e1578104d1956744984a0003a730064011e3ed54acb8c830629e3886557c908268cea46a0a10a5924008812418b93b55077d4791c2382e419021041b46df7c90e4a151a218a03989303650b942073f0003a01048cea0c1c191610c03ab1)) (n (l 0x80a6c14b46df1401d00534193443554872a19ac59e0510c00c408eca21882a22a888a1e287cb65aa74dd15aac22229ba728b8109542222827725d8146406ea2108c0b8c8f4c519d412c41b402016a3034c5008b8a21e7282c2e43cd317e049426975038576bce030b058112d10143e5085fc452690843cb675f7251cd4431cce 0xa2e04208b688c688ca1634d5d3d4c216286c0896eeaa3971d1a2ecc54e9baa83130bd6fc81ffc44b445740202bc0c3c167ba7a824640b82b560a1390de809cc569cd5749212e8b4170ad1a1e024ba7a8796825959f46082a40a4d5564c044f445740ffcdd4fac34748c08beb3ae2f5a9ba112d00830f02444f74f578c5c09010 0xfbb0157096730ae1a0200c87a510c4551254207ced5e37b94022fca090b818611c6140309fc79c18314c8c090c8d266c6372ec8a21ba19028111880c50e7ea1eab8be237a4129869121440510959223a95bf0a16a3462b00c04ce94add8adb9e37b5472d947982f5ebf995b30d1e883e23a866a20ab05000b814915af08ceea0 0x9d377513147f70495c1a8242b644151016d254e9bda83130356892ad912977a503be2180bba702ba95a582414f6652ca18a32a8f2a3daec8a24ab44435808202a6b0b822dba00ae588c03eed25e47b18d8a372886e8a1e96487250b01f6e814f12d4d45c058370287a571c5921490e4a0bbc12a062e8908019d7410227bf303d 0x464a8cc778bdf283c2bae05aef0d5f4500862ba653f651f6cb9c2886a232874a242be44e58a0160862c800830e93588c69460960c120a6237a307a0dba1ab858590111400503a167445db5407743c5717c0202c588676e51fd483da17565d614ae36c10a444a574bc447511544c513944251d94ae7b7b5df550410c5906aa5b8 0x7a902a382906a24289aa272806ea986f6908a09ef46524b13143d553dc3a070d1d7235c917c95001d0ce90ab111d44b588892a292c2446514544a50616171c30e07cc051e704874483436b74750e0001b90289ea26a890a282fc83b130c7c10a568587a90d005bef981ef890688fe86ce874c857c75131447580890ac3018d86 0xc300200a82742134457cd1a62e0c205c04c47f75c5087d0082001990abe2854342540c5c576c20234c2e08feeb8a10fa1ffa091f54b2c6c144cc714efd7c15079a22f8caf1bf6a186ca3ee57ba508fe641a8a0ae1b892690c88d5721c62458d8f9058ac81100a0f33e78cae17e5045b4775ecc1400cc854220100375bd41b7a3 0xa2aa91c9665f0064ef9952312108de8aaa24ab4ea9c02375f828625287ea2a2832308629af184687624e81e1a430126638a782a363445efd4505435c6a772a011bd62003cf19402006e8fab581fb5381ae295c80db60eea577c22db0302a5932720fb287bbed00c7ce00354a86e88134bce08b68eeb91b62bc655500f16bf368) (l 0x4f7a093d24881a729a52b309527d06188f05a52e3ef46f6a0114b8f80a3a037a541260646814121450511544e51456b44218b2a4725997c0193be9548c42090847b45851314131810d855f4af3802d3645aa40515e377c06567ed4920d0399c62c25886860c326025ace44d515d44e5a4983060400a8b0d0714a43a887a628ac 0x240174a6098ae2fa9ee2929a2ee965988ea8a2a2892a2aa8bca2c2dc457515941c758446632a6e04c05c51594afb856b71540ccc2a9a219bc7a95f31cc21550400c8586d5886e962e288eab413855e2784039a57bcf7a7d16f8a28fbc6a88799885ec46ef0af59067d0d7c25fcc525ac88ca2da8a8a0cbcb40284b9092204806 0x71678a5c7c930a21f3441aefea245a580de730c55e2a18daaa4983093d8c0269042f24a8b0d011ea2182aeaa8081c4233ae51a7c8f615ff1988e847a3ab190199a85082b403606a819d819ba86338e9c0365452640323125f35bfa9447aef62142bf61080aba033acebb2601169ff494f2c1e68ea0816bf50c3c355e701996ad 0x61038396b0848047a8861def7c0ca9e3fbd44809086df7ab2d5160f404a491380b02c161b1f408c45aa097d80949238c465d0ad015efa4a09b293022abd041aefea245a311087d6ceba186cf274581cd7a9dc4ab180660ead683e6b7f51ca4023d660086303ef57302421b7deacb447706064e81219880d86c10b4302255a075 0xd41200469a1fe7a008e8a1497029836f80ccb5423f19fc60cdc0a7ee0cc016ea080e8586d9f08f4b91a2c64067505498199a8f0a80a47e004007d097dec9e9aa3c2a04110836fa0ee2800a029f16175dc899db104a09b2af047a68bd51af2c9811524c5a17a0835de577f5122d072d611c92be88b09b1af7c0ca814748f51888 0xf4972afc55fcdc3715cd10ed23d492c146a6b97ae60a01ba34012c1b70048050020310437028fc5552bc1e004e49793523d4437b16f0bbca95c22bc38820cc67c5a1922b094fc881535d16ab7f5122d80d412c9a498199a116b42bc27082ae4c3de80659225a022a09969caea04bfb0902ff5e820577f5122d14ad0496a9e380 0xa58dc58cca8ec5c0faa570815114dda543a377a5123d21d7d15f414037917d45351696e2432065eb90e3122fe8560b22458bc0f3d2500e6a298ba7d152414ade41455b41a7443ccf3e162b33580ccb544459122c4e570412efea245b490b1187c7ac13e09f14340b0f88951082e3034e840e363254663cd5f2d7505078dc2035 0x303541b1380441818925bd822ad729ee4ba0f00b8133d134d048dbe010547aaa218a2a2ca8acab4f814e8b4a40f87027361942b019d0582115d45c518d462518573224ab8848aa4c30809e445b51595235191211610aaaba01838024828a8151449455a81d436581a25358ae81a49a85d1c38214ab4af3892ea288334259a261) (l 0xb916bc0a8956844160b4aaf38b8a2a28cca3229a2e31d7140334073473b1195461514545d517d46c15abd1536814a15ed0b026ba30a8caa24a06d410bdf00477423006446574334a6b08824925133de0d76d509ad249449426bae30480d800e1490c031f348133d249422ba15420c18106ae50a52b177506055afc52e9ac9a48 0x514565931a41643420a99a08121918b83081704cf44db4322430a4ba1060a46065096bf0e0059a46a877e92aa422806ee629aca3f30982a203d6fc3034ba0f06462e02e099e89b689be8843811aa1dfa422963f20de01bad3e1161e3a259a6568aa8f6fc3af6640f83c459312c76b89e600b37d850edd0efd21144e367276636 0xa4b2255305a42cd404b12ad501dc5fd6b3c001169f130d087d3c82e0c205c133d137d5c8832382942c9e0491aa2201a1b264e308d52c963c0c33b41b4419133f806cf6d60b5009c1ad3e790e6574179eca877e92aa42289668b4a01b82640f8c4a2c28dbe281c323d0c85d00cfc292ad07002cd23572383d4b23845fdc15be54 0x72ee0b05a8369934596c03ec89512ad2397d958855c840cf655ca0b0d5944bf4cb68562c01f791912a45a8956a048e6040f351a86b0a616a51c5f136d11044ad258258956de4f8fd952cae2ca60d85a2a6587eaf2342b1652580fbc8e6a112a45a8258956f70f757a4af729a801f6d1a4f6d497510c207ee1e92916be30fd5e4 0x50efdf615c30e1ada965f359f9c2fb8a02ba46a0a10a5924418011024b90394732ba7f0a804421cbf654830efd2554845138d09dd4780a6fe406c008883c9140b15cb285825d4d3136d133d5c83223829406d0248d51100d0d93271846a8d8ed06d1860c8899fc0367b6a010f22d3f05a9cc4993925544b345a500dc5e7b2bb 0x462516545d517d46a55a0132b2d00bf051691abfdaf16a25dbeea810e9643230a8d4bd12cd65982d1a6d120144224d288634ac244e57f2bc4ad241755968b33845b427f4895fe144af799512dd0cd7b2a03da41008bca2da8cebb9ed0e43da530b80bae91663211eb4fd10f310319ac146b0bd98b83081704e348b521144ab77 0x44300835a840ef57f02874da05420a3d1cd120bfe2f18a25fa360163bd753f95e0a920b46950846b4121b0199b9f5f8149c510d238414f23703c01038041ad59d7140e191c9202cc84855255542aa683dd527144308c242cde481cfa938aca20556551424afc0f02e808b675c16366918a81ad45e5579f83d854c2210c8044c7 0xd78f55e82106568494e6748a4a281269e523528793645081c441f5b5017801048e432269a111b146051894a44b32f87fca2423158ca05891899e8c4e236a8d6a30ab649665f00ccd884855230d542aab2844d21650782148c4cb452697303628d4a31a8c0a1d3682e42a1051ead01cd120bfe2f18a25fb4926006ce7d7e05271) (l 0x39002511cb70d23b3a8cea32a8d0a38a802ad9a1cb35870051b2afcca03fabd2f4000ef22afa25e823fab331e50aa8885f0472df09002ab42c7e914a1510d23048e0a1038bc008845226da3128c8a68b835680b68136a24920028b6a37adf0980c11800f095518824160e4a3015da6b40b980c885b7ab009046651b557a5e8ff 0x147355a0da21801b22d15142cee4e564e9b35e60ee0e2e8cea25f83c06ddda5672044c3ca28269aca3019d14b029d508bca3528e6a01a8e4a1aa06764e00cdcda20d92d0a281b2647c8ae9bd885139401054014694672024b2396e1a67685e4d4022ea8d0a3028e2a34a8caa01296731349380c80d911e83801be88604fa1bfb 0xa06c0086918d569f68bbd09319a1d58c810b77a3e85c4718077a0a2668bf0fac0347a0aedf00ba212fd0c02423390055675d395451b35b528126837e815ece40154d1fe59432396e1ed6a710e3d10ac46c51a546e518147452d511893650c2924bd006bc2c3c0065b861d007b59241954f2aa1143015ba691a146a51ad474501 0x9a8e2a3cac46af71da424a4b9a194ea4faf30bd2a8a46f25cd89d83b28dde2a010006a152b6406216f4ac10b40fb46b51b1412392810a03a8f0a410955e05440340215fa442fa55720c86c8fc00803fa15fbf5af6441dc5e0a02a08f0021c9ac92149c4f2b918546451a947651b546851d54065fa001430090aedf9d71a57b10 0x46238a8eea3da8e8a3eaa7456900a1c545259fc026f76167b3458928103dc5536032aa7b89959e56cf9146403472042a897302552aa5b1d5d651c6f51d540b51a546e510e0a82c754a55af30bca2a040082a0830c8eca3728e2a36a8f4a119a4d601a808bb0024340052a14aa5e5579352a901854fad400021e8242204a8daa3 0x41ce294684393aa3baa93e57a8236ea4ba8a8a4123f2820a3d28e6a3a29247851e54805fd9a4a3cc82c716e274e00123bc1016989a52b54037eb94af5ea579853a9258a6a7898d805534e50a8091ba7a8fca39a8e47251d9478503942c736a61a849ef85805020206d00429c814c1e10629ba572886283bb18242221043d1e5 0xd4f643a01414fd4b8133a61b8be798647a5527cb2510c5174547763148c47241047d345c0af47d51fd47850454795343c83249447551d1481529d5da424a7b93622b51b956c068eb0d0225c5094e64129abaae695184c6b680356c4bb05ec54020334f5c9544aa0c6df6afceae1bc3a8b15c81738aa12f34bcdaa5c391f4aa04 0x58fd1a1cd814edec54e8588e4d8e2dc4e9d6282406008b8c158be32b68c68b713a762bd6284ce8d49bd6c0f9d7e85fa547b552bd8004be98eb9128585cc047095d36b28b1082028db47d4a7201e0f6ab5fea6a3b28f4aa4f964a218a2e8a8eec601188443a6a4bfa3439b13b3b15094d26bcc947a121809203e7d46db42c2c8) (l 0x614f70b4385400d6e949b2d394aaec432d061f5d3954bdcba514148351f541951f147239009c123a2912a910c860680ce8a76866bfa50a9d1a8296a040a8080135527d565de2972bd1284fe84ea5507b5715ed30050c47c52214424128451240a830b09a0413099e403c7a804845116d0881fe0900812aa1ac06971cafb2f52 0x815601bd2c4ebf65dc57340a3d0c0d009e0a824f786a5f2f4ebd428441a790204e69a68100c5feaa3121d48051cac48242283aa46a902a45a90aa18bb6028189a2067e185162a5a2c03ba2a1a511dd480507156663cbc224048e3051850a8ec449c903054007bf5509247f520836a45a8fca0d2c2ca08a6443602b809a2f00cf 0x20d58249235473b0290ea0faaac9824900b8beaf39a3fe1a85ca49608047cf3017a952a8c120d402407893e0b3869fe12a6a8bf5ea177025c1852404d118e820742209b80cf26c3b49ee0a88e57684190ff7e12931b10ef6bfbac4e8e40aaa18da03fa2a9a19a0a8001a612394a20f2b8ce442918a46a8e56bf008c482b92094 0x312033c454d5024fd94b550a7d6e1d4af54a61ee03cd2e168f034b785f52a2ca069e4080801a514c1e14489521956bf189a462722141f52394825 0 0 0 0) z z z) z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 64 64 (BR.at allData 6 262) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 64 128 (BR.at allData 10 981) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 192 (BR.at allData 11 820) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 256 (BR.at allData 12 825) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 320 (BR.at allData 13 301) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 384 (BR.at allData 14 523) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 64 448 (BR.at allData 15 200) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 64 512 (BR.at allData 16 156) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 64 576 (BR.at allData 17 286) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 61 640 (BR.at allData 18 369) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 33 701 (BR.at allData 34 113) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 50 734 (BR.at allData 49 979) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 46 784 (BR.at allData 69 73) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 33 830 (BR.at allData 85 592) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 45 863 (BR.at allData 101 290) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c16_ok : checkRange allData 31 908 (BR.at allData 117 165) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c17_ok : checkRange allData 53 939 (BR.at allData 133 256) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c18_ok : checkRange allData 36 992 (BR.at allData 148 984) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c19_ok : checkRange allData 35 1028 (BR.at allData 165 387) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c20_ok : checkRange allData 28 1063 (BR.at allData 182 732) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c21_ok : checkRange allData 36 1091 (BR.at allData 199 177) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c22_ok : checkRange allData 42 1127 (BR.at allData 216 1022) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c23_ok : checkRange allData 24 1169 (BR.at allData 232 1005) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c24_ok : checkRange allData 35 1193 (BR.at allData 248 872) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c25_ok : checkRange allData 41 1228 (BR.at allData 266 313) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c26_ok : checkRange allData 35 1269 (BR.at allData 283 552) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c27_ok : checkRange allData 57 1304 (BR.at allData 300 318) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c28_ok : checkRange allData 59 1361 (BR.at allData 316 227) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c29_ok : checkRange allData 27 1420 (BR.at allData 331 1001) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c30_ok : checkRange allData 32 1447 (BR.at allData 348 998) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c31_ok : checkRange allData 29 1479 (BR.at allData 364 1018) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c32_ok : checkRange allData 35 1508 (BR.at allData 381 510) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c33_ok : checkRange allData 34 1543 (BR.at allData 398 737) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c34_ok : checkRange allData 15 1577 (BR.at allData 414 568) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 64 64 6 262 h c1_ok
  have h := step 64 128 10 981 h c2_ok
  have h := step 64 192 11 820 h c3_ok
  have h := step 64 256 12 825 h c4_ok
  have h := step 64 320 13 301 h c5_ok
  have h := step 64 384 14 523 h c6_ok
  have h := step 64 448 15 200 h c7_ok
  have h := step 64 512 16 156 h c8_ok
  have h := step 64 576 17 286 h c9_ok
  have h := step 61 640 18 369 h c10_ok
  have h := step 33 701 34 113 h c11_ok
  have h := step 50 734 49 979 h c12_ok
  have h := step 46 784 69 73 h c13_ok
  have h := step 33 830 85 592 h c14_ok
  have h := step 45 863 101 290 h c15_ok
  have h := step 31 908 117 165 h c16_ok
  have h := step 53 939 133 256 h c17_ok
  have h := step 36 992 148 984 h c18_ok
  have h := step 35 1028 165 387 h c19_ok
  have h := step 28 1063 182 732 h c20_ok
  have h := step 36 1091 199 177 h c21_ok
  have h := step 42 1127 216 1022 h c22_ok
  have h := step 24 1169 232 1005 h c23_ok
  have h := step 35 1193 248 872 h c24_ok
  have h := step 41 1228 266 313 h c25_ok
  have h := step 35 1269 283 552 h c26_ok
  have h := step 57 1304 300 318 h c27_ok
  have h := step 59 1361 316 227 h c28_ok
  have h := step 27 1420 331 1001 h c29_ok
  have h := step 32 1447 348 998 h c30_ok
  have h := step 29 1479 364 1018 h c31_ok
  have h := step 35 1508 381 510 h c32_ok
  have h := step 34 1543 398 737 h c33_ok
  have h := step 15 1577 414 568 h c34_ok
  have hlast := h 1591 (by omega)
  have hzero : multiLits.get 9 1591 = 0 := by decide +kernel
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

end OMA.E107CH4R1H4R1H1

open OMA.E107CH4R1H4R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro g hp hno5 hno6 hj44 hj53 hy0 hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8
  exact core_false hp hno5 hno6 hj44 hj53 ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩
