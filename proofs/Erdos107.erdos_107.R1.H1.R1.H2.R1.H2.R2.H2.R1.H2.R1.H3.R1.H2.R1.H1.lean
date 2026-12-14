import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H1.
The case split it closes is the reduction by skhakim.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S95H1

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true ∧ g 4 5 7 = false ∧ g 8 10 11 = true ∧ g 4 7 10 = true ∧ g 4 9 11 = true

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
private def origPacked : T8 := (n (n (l 0xa3aa6f401acde8f1da28017acd861c8d519783481c515a087123048df34178ace4e5e1598ead9b048e2b25c769a05eb3795c8a6b636b26d9faecd67eb37939784641c4d165c768a6bf36f95c7a9b63ab2f63874566bf3af56c7a9b67ab2f54978564e5e116afcbde 0x41c4c918fcebd05e3378178acd1eb37bc1378ac8f1d62a6e79bd821c4940127ac0df37bc07acde005f3781237ac8e9d1603568ac8f1d1616d8a9ba3ea77a3a7468048de2801237c0048dfc0137ef0deb37a3a7568571e9ac017def048d59c178acf5b5f26e8facde 0x48dfa7fcade9ffab365e7acd465e0d40acdef006b7bd6e8c9d5ba366e07123581c48da3c769a89cd15817adef01eb7bc013cde9b9eb361a7236869c8d54c7a6b41c4d5929384563f36f93c684b8f1d6696d8c9ba3aa7343458ac0048f360a71235b9f66e187246 0x465e08d29784557a366c01cdef008df3c12357c04de2bc1378ae4f2292c3acdef0049f340127cf01f37bc0137ac0deb7bd3c5a4b8f1d1a15d7c9b005e2b00237ce4a4dd141237ae5b6b26d5d8c9b8e9d158178cef04deb34178ade5b22a6c0127ef0049f780127ce 0x4f6292c123ace63b366c123cde829c49437acef861c9153c594b9bdeb783468ac861c8da1a73580d159f01378bc048df393c7a694a5e118178def41c4d195c8a9b971da6c123cef048e2b8123acd8b0de280123cf97deb7a6f78ac9b9e3366e78ac04df7bd3c7a4b 0x971da2d3b8a59576b26e3ca79b0048f3a2a7368829c49801237a8b1d66a7fe8cd9bde2b8013def004f3be5f78ac979e2b25f78ae4f1a92c34567d465e0d906134500eb378137ace8284de0178cdf57631ad4c8a5b4f1e9641378ad63eb66e2a7458575f1a417cdef 0x575e9a63ec89d048e2f21ca23806b37be3dc89b41c8d5a2c348a0048fbd5c8a698b1d62a3f78ac0de33792938565bab66d5d7c6b4f1e12c017ace008df363c756a4ede9658eac9d8a9d5a24c769a81c4d1929384604deb7d5e8c9d8f1d66e3c758b8a8d1625d768c 0x49f7c012cde0048df40127ae8f9eb3427cdef1e337bd2d8a4b9bdf37a7fcbde9bdeb393c584b9bde33834567e8b1d5aa0a1237048debe2874565b9f2761a7368871de281278ac04da2b01358ac04d22b00237df53229ad3b8a69531e96c1389bc571e26c027cde) (l 0x4a4dd18037ace5fb36ad5d8a6b048da328ec9bd055a2b23c769b53161ae3c768b048dfbc12357e536296d5c6a9b52de95a3e759a979e6f402378a81c49161ca3788f9d6301379bc979da68178aef05eb3bd5c7a69048eb3c1238af8f2a26e3ed89b41c8d140123de 0x5ba2a74378cef9ff237a1c728a4f5f12c037acd63eb3798facbd5b9f26e6f79de4b1a12d0612459ff6b3a3a7569464e115193745979e3365d78ac979da2a6f78cd9b5e2b23c748a8f9da295d8a9b9feb378017ade005e2ba7ecabd861cd5a1a7238872a26d8eac9b 0x576b1ae5dc69a975da696eac9d05eaf7a173245048dab012357d049eb353d7c6957a2a6d4d7c6b53629ad4d7a69535e96d4c7a698a8d1660a127805eb37d6d8c9a8fb2af4389bde00ab3780123ac8fdeb7807acef4b0e9a68fabde01e337801259a0de37be5dc69b 0x4b2292e1a74588fb5eb12c384b82848e20c1237830515d6d7c8a5fb366d6fadbe57ab66c568acd9fea3793d7c5b87288dd6e7dac4f1a96c1237ad465e1595e7dac4f169ae0ca178005e2bd3c8a9b465e090017abc0d5a6f00378ac8f29e280238af008e2ba1da379 0x4f1a52d2d3a5901e37bc27acde004b3bd2c6a594b0e9640127af4b1e9662c738a4588d152d3c690d166b23d768a8b0d1a16e8a9b9ff2af93d584b979e2b59fcebd9b9e2b56e7c8d67f36fa6e79cd63eb2fa3d768c004df7d6f7e8a4b5a12e1a7268975da28023def 0x531a16e3d748a8f5d62889cdef52e295a3e748a04deb794d7a6b83048e90813458a8d5a22a34685b5ea6e2c7468048eaf14c785b41c8d18123cdf048f7be3fcbde8b0d628023cde08deb3519274600ab7bd2b7a56095a2b027acef004b7bc27adef08deb7a2d738a 0x8768da013456763f7a6d6d7a8c008d5f50615235b9f2280278ac4eda96402357c09159f01279bc575e9ad09184504da6f21ca3698728de55b7a6904d1a321dc78a048da34023acd56e29a56c789b63eb6f81358cd008f37e8fe9cd4f2296e3d759a8f5d1613d7c59 0x97dda2a3d758c875ca2a0a71358f9d62a5e76bd4b1612e1a7258004deb9193846464dd18013acd8a8d1a4013ace004eb3e18745697deb3a3c745a0d159fe1c7238871ce2a3d74688305e2a3e769a63ebaf4023cef830626c017cdf4b1692c78adef1e2b37a7ec8ad) (l 0x4e2b14d7c5b00f37bd4d8c6b871c920378cdf009f7bc3456ac4ede95a2c748a8fb1e355e7c8d97a1a721c725887708de5f7cde8fb1eb43569ac004df7a0c7136008df796eac9b9ff63392a35495bdfa6c37acdf5bdf6b14c6a5b869c91a3e768d4b5216d163425 0x8b715aa1c2468095ab352d7b5808eb7be2d758c4b4e9a4078cdf829cd60258ace4b4f1663f78ae4b0e9262a735809e33782358ac4f5592c078cef8f9e3353d694b8b9da3407acdf049f378237cde4f5a12d2d7c59831c49a2c768a831ce2a3f7cde831c48e3c746a 0x4d62f13dab5604d22b41358ad8f2915e07124685cc9195d9c6b0e273794c7a59048da281238ad04eb7bd5c786b8b4d22a3da89b8b0de6e1a32788f295ae2c368a8ff9eb00123bc8b0d1622c369a832848d092714008e2b11a2348008eb38237ace8b68de5052314 0x8288de16e7acd4144c918fae9b57a2a766e7abd048daf21c768a05a2b3824567e63aae74017cef0562b3a1c758a4f5ad656e7cbd005e2f21a756800de2f00238ad008eb3c023abc04da6b013468d04d26b28fc9de04d66b013457c5b5e26c12367e0d15f381356ac 0x83448f10712458f5d5aa7fd8ac9f722b27ed8ac875c9695eac9b4a5e15a3dc56a9ff22b53d7c6b871cd68158acd00d159d3d784b531e99e1d76ac05ab3796e7a8d4f5a16d3c685b4f1e96c0178ad531e95c1358ae0562f7815acde4184c900378ad00de2b80378af 0x4b5e52e3ea79d87289e4013aef464e095193856004e2b92c794b004e2be1a3249868d5a106133400d62b25f78ce975da6e5d76ac4f5e92e5e768c465e09a1d738a8f1d1593d8c5b049159c0236ae04da2b90917248729e6c0389bc8304da9097834425e0922c346a 0xd5a6b53d7a594f5b1656fcdbe5beb2fa3c756b57a31ac358acd57ab5ae3d75ac8a9d5a4027acd4f5ed616f7eac97deb366f7acd9faa3353d6a8c5b9f6323e759c4b1216e1a72484b2296e5e79cd005ebbc0137cd458d4912d584b979da70358cde53169ad193724 0x53ab5ae1d724a4b1296d2b4669931d62a1c3268935da6a18725604922b20c11375ff36f8245cdf97de3365f78de9bde3797fcebd0d173be5ec69b091737a1c34685bebaf56fcebd5beb2f55d8c9a5bab2f47abdef5bdf2ae2c74560d1a6b23dc45857a35ae1c328a) (l 0x8fdda2a3f78de4b169242358ae8b9d62a3f7ace0048e290635120048e68235cde8b9d6b62c735a8b716292d6a59821c4994d9c5b095a6b8258cde08d6338137cef57629a4238ade8fde33a2c73588b9d66a2d759a8f9e2b40137ce4b5b1640137cf820c4993d6a59 0x4649d163dc79b4f5e52e2ea79d8b28de4012aef82884e012adef4f1e52e2da79c86891a423acde4188c516e8c9b4ade964012cdf8b1d5ac237acf095a2bc2568ad418d04a1d238a8bb5e302358ad09e37bd3d5a6b08da2b40127ad8b5cd6a2d759c8fdd6293d7a69 0x868d15a2d378c0d1a2f13d8c4604eb3790a23684288d623ca69b4b4eda23fc7ae8fb1e2e3ec7ab8ff1eae3ec7ac0def7bc0123df8ff5eb23dc7ac828c4a11928468b0d66a3fcade830c49e3feacd0048eba3dc78c8feb3780123af4f66d195e9c6d4248c51093714 0x4d73781349ad8770d6413458d04d163013457e8f21a681238ce57269ac12458c04da2f01358ce04da2b4136acd531a56c1369ae4f1e9ae3ca59b57a366a0c135a931d5a01368cd04da33a0c127a424dc90127ace04962f20c1468055a3381235ac0d162f10a2348 0x8768da50813378728d5a3ca46b8768d661a337804debbe1a737805a2b3d6e7cab0562b3c0236ce8f1966c0236bc56de9a13b7a584244c921ca39b008eb7a1ca78a876a26c18cdef83048e23ca45942460921ca3594f631653dab798770da413467c8f7166a5c869a 0x4ace9143459bc8304dea0c17ab4308ce96e7cad4f5a96c1237df5beb26c156acd871d5a8135acd8f715ac1467cf0519f3a1dc35a0115f34135ace871c8e93dac9b4f5b12e1c7236005e37812369a4188d153c785b875d6b21a7369869d5a53c7a9b8f2116e1da38c 0x41c4c5a1c739a875ce321a6238005ab353b694505a2b34168bde830462812468c5366d655d7a6c82855a50a2389434deb107132582855a14d9b6941c8c9412458d83055a812458a8345eb14c786b8f5dab20d12378f71a6e0d137c0da6f7a0d127c8f1d5a20c148a 0x1e2b78078acf01e2b38078acd0115fbc0358bc0091fbc013abc004de2801367f004d5fc01357e004d5f401357c004d59c0127bc0049e2801257f00495f801257d00495f0012567004919c0124570048d9c012357875cd6804567c01159fc04567e4f1a26d197846) (l 0x915f3c2457ce0915f3424567f09159f42389bc08de6f02378bc08de2bc2378ae08de2b42378ac0515f3c1457ce0515f3414567f05159f814567c049e2bc1278ae0491f781247ce0491f3412467f04919f812467d04915fc12457e04915f412457c048d5fc078aef 0x4a5e0d9297835465e11519782545c8d59172345425e04907231441c4c55071256226f7bc78acef1e2b37c457cde0de2bbc378ade0de2b3c378ace0de2b343568bc0d1f3783457ef0d15f783457cd09e2bbc278ade09e2b3c278ace09e2b342569bc095a2f02457de 0x81cc49a07312581cc49207245681c851a07214581c84d607112463f3a758fce9b63f36798fcd9b63eb26d8fabde5b9ea756e7a9b579eda55d7b69575ea715d7a9b575e1a55c689b535e9654d785b4f5f1253d7a494f569253c7a494f16a6d3c5a494b0ea6d2c389b 0x8f7126a3d74ac8f5d26a3c878a8f1de2a3c749a8b8de2a2dc78a8b28e6e2c758b8b0e26e2c378b8b0da2e2c358b8b0d15e2a3378870de2a1c3457870c91e1c2457869c9e21a237885cc95a17323585c915a172356831de2a0a7348828c9e20a317882889e2073145 0x5366d593c589b008d6693d5a6997de7795d7a8c829d5a00568bc41c485402367e471e9a4017adf048d6b80157cea3fa6f68fd9bea3f26fa8fa9cd9ffa2b27fc8ae9b9e6f24a75688ff9e2a3f748a8fb5e2a3ec78a8fb12363ea78a8fa1e2a3e749c8f9d26a3dc78a 0x874ca28158cde868d1a0389cdf85cd15a3ed79c874de312c784b464dd581278de571e9a12b594687689e63da79c004eb781278ad83284e21d37ac8fb1ef61c37ab868d1601278bc46cdde5091745868d1661c379b41c4c5107121405159f61c736a4f631ac1235bc 0xabfb37a1a72694b1e9ae1ca2684b1e92e1a723787689a14c6a594b1a1253c6a594b1a16e3ed48c8f5d2323e748d0d2337a3a74698a9d1a52c694b57dfa2a19824663ebb361ca2780d166ba3ed58c4f56a323e758d67ebaf61a724500915f60a724553229a43458ad 0x4b5692e3e75ad4f571a61c7235821c4d90712468fb15b52d564b0de2b7d2d7a4b8f715a41268ac8f5d5b0356acd049637e5d869c57ab1ac1258cd15a6b363d769a575a26d3c6a490d5a33a0a7139869d1a01237bc005eb3d1956240d5a3362a74560d1a6b96e7a9c) (l 0x4923bd4d8c5b931da28067cde048d9f13d6c498b5d1a00135ac874d1a21d7458571a26a3ec56a8f9d5b0356ade871c8de1c74580d5ab3e5dc68b0d737be3c5467871c9a22c769b575b26c0137bc575e1ac1258ac8fb1634125cde00963bc3458ef8f9d6b21c725a 0x464e0914d7c9a53561ad3d7c9a535f1661c3257575f2293d78494f571260c71354b6296e3dc469535f1a64e76bd8f9d2b52d4a5b871c9294dac6b0d5a3794d685b04959f001367e875c9214e8d6b539f5ae3dc48a877091e0c3247830491c0247cf535e1ae4e869c 0x8debe8fc9bd08da2b13d7c454b5e9652d3c9a575b26a3e78ac5bdf2293d7a5b831cdaa1d3268004f37e1d378a874c9623d746a8f5d2723ed4ac53a31ad4eac6b8f5da700248cd8fb52712c495b8f5d16802467d11a2b3402467c0d19f397fde9b8f711a92b4969 0x8b715a52d5c69831c4960831258b1de292c78699fea33401268a8b28da02368ae8b1cda12c78590d2b3795d8a9c8b9d6362ec58d8bb1e355e7c6d08d63bd5e8c6d08e33bc238ace8708e28258ade57ab2762e768a8b9da752c7a494f1a1253d684983288de0ca127 0x975da722d768c8b5d6b02358cd0962b354e9d5b4b4e9252c3a5b4b0e92e3f7acd4b4e2692c385a8fde3363d78ac00496ba5e869a004a2b801258e0962bbd09351253671ac01258c4f5692e2e759d4f5652d5d8c69576b1a423cdef4708d5d5d789b8770d622dc359 0x8f5d66d2d5a9b575aa6e2a73598f69a6e0a7129829c8e0457def821c4912d4a69829c49034adef00492694c9a6b00491f22ed7ac009e2b62ed58c579f6315e8a9c8bb4e29295836049eb3d5f7d9b579f6723da45715ab7be0a11274b5a8e62c736b4b569a53c5849 0xd17378027cef8b1d66e6f7abe8b1d1615e8c9b4b16128027cdf09e337e2d756c4f1592e28735608e2b361d24688bb5e2a2d756a8b5cd622d758a0d19f363e768c8f9dab12d7a58869d158137abc53a6d9c2568ce97de6fa2e758c4b16a6c27acdf0915f7e072136 0x8b28d5812acde08de7796e8acd08d5a6801358a004ab3c2568ae0095a291723250d1a2bc2379cd83288e001459a004ab7e2da3598b28da63ca4698b68da63da4695b5ea70237aef8b28de02acdef095ab3d5e7c9b8bb15a8256ace8b9d5b0256ade09e33be2ec78a) (l 0x4b4ed622e37ac8b8d6300379bc0e2f7be3fc7ac4b4ede12b37588b4d1ae2d358c00eb7be2d378a8a8d5a62d358a8b4d1623fc7ad8f71e2e2e359a00deb7a2d369a4b5e9a52d7c698b8da692c7a698328de11723465b66eb28fa9cea3ea6fa8ea9bc004ab362ca79b 0x22c369b5ba2e752b3a684ace9a62e368c8b4da3037abde579ea755e8b9d4ace9652b3a58 0 0 0 0 0 0) z) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x7ade568a37ab78ef38ab347c567c278aacef045689ac02343acd14597cde6acd017a7abc357c69bd135769be89bd13462357238a7ace137a78ae35696bcd68ac459b58ab245678cf456901240237456b8acd378cbcef49bd68ab237c34563789123778ce012778cd78ac0123045937ac569bacde0137bcde7acd178a378a469b 0x235357e568912474689034523ac04896bde38cfabef146914569ade078c37cd7acf245b58ac278912340156013689cd567e127801ac1acd35acabde134513784589245923cd9bde235a9cde38ac236a127a23560135569d17cd369b69bc05691347013a012a9abd023a469d046936792378bdef127c237acdef9acd01342469 0x37ae2578037a267c359b158a237937ad018c469a468a568c456c356a37ce346902470468045823ad46bd048b038a037837cf38ef38af569a69cd49cd27cd78df345958ad68ad79cd235b237d69bf135858cd01250145adef58ae9bce0126016767ac68ae69de078d367e078a7aef59bd567d679b017c4bcd23676ace7adf7cef 0x167c235c123c9adf17ac9ace457e567f25692369246b256b5acd1458123a1238379b014a034a356b59cd035612369abe89de89ce78af78ad789c69ab5bcd457c39bc367f25892489234b2346234514891257035701570147456d15681368459d03670146168a013801680158469c056c023c015c012c7cdf017d7def37de378e 0x3acf378b38bc389b3cde1267379a6bef6bce0245689a468b67bc357836ac38ad245a56ad368a8bde8ade8ace3568289a127d359d246a49be1259367c12582359359a259a23682acd67ad47ac578c368b689b5bde137d457d458b678d 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x3457, 0x457a, 0x467a, 0x478a, 0x489b, 0x48ab, 0x578a, 0x6789, 0x789a, 0x89ab, 0x4789, 0x478b, 0x5789, 0x457b, 0x467b]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) true) fun s =>
  bindOpt (addLit s (tri 5 6 7) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) false) fun s =>
  bindOpt (addLit s (tri 2 3 4) true) fun s =>
  bindOpt (addLit s (tri 11 12 13) true) fun s =>
  bindOpt (addLit s (tri 4 5 7) false) fun s =>
  bindOpt (addLit s (tri 8 10 11) true) fun s =>
  bindOpt (addLit s (tri 4 7 10) true) fun s =>
  bindOpt (addLit s (tri 4 9 11) true) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 7 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 9 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0x14a 0x1a4 0x212 0x296 0x66 0x68 0x6a 0x6c) (l 0x6e 0x70 0xe1 0xef 0x1b9 0x23c 0x138 0x148) (l 0x127 0x129 0xa5 0xdd 0xa7 0x5a 0x54 0x56) (l 0x58 0xeb 0x5c 0x5e 0x60 0x62 0xed 0x84) (l 0x18d 0x1af 0x23a 0xbc 0x17f 0x238 0x104 0x181) (l 0x236 0x1103e19e1151aa1a 0x48a157eb25bead6 0x913e018508a310e2450dabf 0x10a143668dc7ad7 0x1201851a1a 0x40284f8e200c284518f8 0x91fa8915ea1b) (l 0x24030c657eb5898022 0x13e57ca3a01260e30ff460 0x8f8d0688b5c2338f 0x47c681ee551185498d3 0x23e0f44d99071b10cd0a235a448820a24 0x7b82331028eafdb938d 0x13e6e8af84b3dc1186803b57f0a0f3a01260265c638f 0x923e018289ee4e41102309b1a01f55f931) (l 0x27cafb0e08c34098224 0x21e4af86888b44886c7e0a1 0x8af82700d 0x9f3740815f0a20967a9850d3 0x47c4bb8d886488c81a1082b4819a24 0x423eafc5187c5ae34463b8d 0x423e28c3e2d71a231dc638f 0x21ba00e48d122d711e8d423223)) (n (l 0x108fabf146b5c6338d 0x409028c3e2d71a2319c638f 0x437401c91a245ae1191aa23 0x108fabf146b5c6838d 0x834007850 0x4010240a35ae341c6026 0x2008120dd00757e28c3e224 0x9f040afc51122614b5cb9b8d) (l 0x23e080511225ae5cdc638f 0x40289372241a0e28231a0 0x812010097144489371ee3208916ba201a118519a23 0x4f82057e288f5372850804f393211e26c68b8f 0x13e6e8102bf1447a9372d66e50a1009e72684c84d8d1 0x40288f508f5a46815c846 0x4f932554e30b4c60 0x9f0400d15f8a23d4dca142013ce4c80808f136340ff38f) (l 0x40284f8f21c40195f8a3 0x90900195f85118c3403ea24 0x90a67aa2fb0b 0xa28ac6d106234 0x957e018511305ac1188d845 0x95f8070f88956b0500180f9ae8d1 0x489f57e080511225ae5ccbab8f 0x201448d423222) (l 0x211f040288911ee448b5c68046 0x209f068288912d71a00401138f 0x847c512245ae340080d2045185199a0 0x90081215f807144488f5224 0x10f257c86c5084511634533a24 0x240b11f57c018d0a235a44884da24 0x240212304e88c9ab73 0x402c1215f02012e28891224) (l 0x100413eaf8100a2244281128d1 0x208d144894d08d3 0x847d5f12244adca140d01a410422846 0x42468996b80708c31d1aa23 0x108f8a344cb5c0387c1a2e30230c7 0x848d122d700e11863223 0x20481468916b8070f8345c6046 0x913eafc5184e43624443806) (l 0x484857e28912006 0x4f95f260e3155460 0x12058241e757e28912806 0x209f37679d5f8a244a01c100d1 0x37651c6981f714b14eab8f 0x120100b09f376afc5122500e08068046 0x1227d5f85344a0d0a3b8d 0x209f376afd128341a0041c6028) (l 0x48f557c28d12006 0x120115f12308c88c9ab73 0x9008af851a2400e11863ad6 0x120100b04857c28891224 0x24242be14480512806 0x91ea28d6b806 0x900847d5f8a35ae31c68b8d 0x798525aee302880c688a9868c60) (l 0x12010240f31468916b80708c319c60d1 0x4146890690d1 0x240204857e28912223 0x24020481e6afc51224 0x100402c12079872 0x24020f3146b5c0384618ee303eb8f 0x4804092af86c0a3 0x90080588f1223424d49b89b)) (n (l 0x24b8d1448911189f 0x12124741220404c4cf806 0x92e35122232442344711f 0x100402c1255f224 0x123a11289e33e6844d806 0x900805824b8d886a38740a244a67cd0846 0x24248e824467c10006 0x8e3429a2518c67cf808d2e045803935) (l 0x100402c24c24abe 0x9008145132d71463cdfd34455001dc6046 0x120100504f0a2afd120a3 0x94480183e91e 0x1212428abf44828823006 0x20495ae119c603c 0x120100b049448b5c5104600e3408f1a0 0x120100b04957e89051046) (l 0x2424abf44828823806 0x2402049448b5c2391e1a0318899a0 0xb5dc62232bec408b38f 0x48040928916b8a208ee311111f 0x120104484957e89423006 0x2444abf44a278299475ac07c67b8d 0x804a3ad61a6d6c11b8e 0x121255fa250a651c038d36b607cba97157287dc7820) (l 0x480444a288d08d3 0x121255f853072118d08d255246cf3b8f 0x2008125128465ae080869a0 0x40100b04957e8941c846 0x957e14ca29f026edc862b8d 0x4804092afc4f05318c11c9bad66e4884f39a0 0x20080280b02a 0x1201024a2457e2882389f) (l 0x9008125122bf14411c1a917 0x401015a2457e288239a0 0x222423c7a84699f 0x90081251285319c3483d8c657e11c9b9a0 0x90081251287b57ec40101ff5a2adcfe38f 0x401005016 0x4002 0x2401821) (l 0x2401835 0xc1380f 0xc1d80f 0xc2181b 0xcf781b 0xd3981b 0xd8781b 0xde281b) (l 0xc5084d 0xcbd84d 0x142281f 0x14f781f 0x153981f 0x158781f 0x15e281f 0x15e3833) (l 0x1451851 0x14d68fb 0x2400b 0x24017 0x4f048 0x1251289f 0x1255489f 0x125a289f)) (n (l 0x125fd89f 0x14006 0x1d39821 0x28c03853 0x362ab0d 0x5d00c 0x5004a 0x12d128a1) (l 0x2701d 0x744698f 0x5104e 0x13c51a25 0x13c51aa9 0x13c51b45 0x13c51bfb 0x74879) (l 0x8e2ab0f 0x1ad0b6 0x4d03e 0x8e09d 0x8944ead7 0x8944eb73 0x8944ec29 0xe2d5489d) (l 0xd144ec5b 0x7808 0x9808 0x14008 0x1e008 0xaf008 0x2422821 0x24f7821) (l 0x2539821 0x2587821 0x25e2821 0x2451853 0x11c07827 0x9c079ef 0x9c07a73 0x9c07b0f) (l 0x9c07bc5 0xec07a75 0xed8880f 0xec07bc7 0x2600f 0xb44079ed 0xdb4079ed 0xe1407a71) (l 0x4100e 0x5d00e 0x8100e 0x2601b 0x4501a 0x4a02e 0x5004c 0x135128a1) (l 0x135a28a1 0x13450bfb 0x134d18d9 0x9f0ae 0x2801f 0x4601e 0x4b032 0x51050)) (n (l 0x14451a25 0x94239f1 0x9423b11 0x9423bc7 0x95689ef 0x95b69ef 0x96119ef 0x47024) (l 0x5c880 0x15f0b8 0x1ad0b8 0x4d040 0x8f09f 0x8944fad7 0x14027 0x23028) (l 0xb4028 0x1e03b 0x6803c 0xb903c 0xaf15d 0x29021 0x46020 0x4b034) (l 0x51052 0x28d12853 0x28d54853 0x28da2853 0x28dfd853 0x28cc9853 0x68c6d853 0x7487d) (l 0x9807c 0xa00b4 0x11c139f1 0x11c13a75 0x11c13b11 0x11c13bc7 0x9d689ef 0x9db69ef) (l 0x9e119ef 0x9dc2a73 0x47026 0x4c03a 0x5d882 0x99082 0xa10ba 0x15f0ba) (l 0x1ad0ba 0x2080ba 0x4d042 0x26c21991 0x68469843 0x6188a 0x9a08a 0xa20c2) (l 0x9b094 0x738a0 0x738d8 0x900a1 0x970a1 0x89450ad7 0x89450b73 0x89450c29)) (n (l 0xe2c50aa9 0xd1450c5b 0xa4239f1 0xa423a75 0xa423b11 0xa423bc7 0xa5689ef 0xa5c2a73) (l 0xa62ab0f 0xf69ea 0xb45c79ed 0x26c22991 0xf59d4 0xf79ea 0x9a08c 0x188b0a) (l 0x1e3bc0 0x9b096 0x748a2 0x910a3 0x980a3 0x89451ad7 0x89451b73 0x89451c29) (l 0x28dc5aa9 0x28e2db45 0xafdc68e9 0x3a5c7ad5 0x11719b 0x4d046 0xf79d6 0xe3cf7ad1) (l 0x9a08e 0xa20c6 0xb48c6 0x119168 0x68898 0x9b098 0xa30d0 0xb98d0) (l 0xd08d1 0xd0973 0x11a172 0x15e192 0x1601b4 0x16b222 0x1c52a6 0x160132) (l 0x1ae132 0x15f28f 0x1c62be 0x2212be 0x22e35a 0x15aa30 0x1c7230 0x222230) (l 0xf89ee 0x13aa72 0x188b0e 0x6989a 0x9b09a 0xa30d2 0x11a174 0xd8934)) (n (l 0xd898e 0x160134 0x1ae134 0x15ba32 0x1c7232 0x222232 0x15e192 0x169200) (l 0xd11a1 0x15f1a2 0x1ad1a2 0x16a210 0x1c4294 0x1101f1 0xd9936 0xd9990) (l 0x160136 0x1ae136 0xd99a0 0x1071a1 0x11a1a1 0x15ca34 0x1c7234 0x222234) (l 0x108201 0x112a00 0x112a22 0x895c7ad7 0x89622ad7 0x8962fb73 0x153a84 0x1185c5aa9) (l 0x1a2b20 0x1a2b42 0x1fdbf8 0x113a24 0x15fabc 0xafe30b8d 0x16aad2 0xe3e30ad5) (l 0x1b8b6e 0x1c4b86 0x1ae35b 0x1b8b5a 0x1bab5a 0x1c7375 0x1c738d 0x23038e) (l 0x826023 0x82603f 0x1028017 0x1028023 0x1805852 0xc5789c 0x2029025 0x2029041) (l 0x245a89e 0x2785d80f 0x6c4f0c3 0xbc4f0cd 0x4f013 0x7c4f0c5 0xcc4f0cf 0x944f0c7)) (n (l 0x280108c5 0x28067835 0x28063827 0x2806883b 0x28069843 0x1f0fc199 0x868cc8fc 0x288148c7) (l 0x2881e8d1 0x288228d3 0x8788620b 0x66d0f10c 0x4891120b 0x4315128f 0x4895328f 0x7a96828f) (l 0x69847 0x1111ef 0x88863a0d 0x88919969 0x88868a0f 0x8d511173 0xa10b4ab7 0x31d53291) (l 0xa98b4ab7 0x5cd532b9 0x684da0d3 0x4d0d08d3 0x268cf9fe 0x468cfa20 0x10019f 0x88869a0f) (l 0x8891a975 0x11119f 0x890cf934 0x34d49a84 0x34d49aa6 0x5d55caa6 0xafd5319f 0x835532d5) (l 0x34d49aba 0x34d97b56 0x1001a1 0x1111a1 0x890d0936 0xafd421a1 0x7fd69aa6 0xafd531a1) (l 0xe1d41b42 0x685a135b 0xa4dc4b42 0x8915fad6 0x1ae389 0x891b935b 0x891b9389 0xd6dc52a8) (l 0xe39adad2 0x118609387 0x89214411 0x1045a245a 0xb4a08c44 0x111169459 0x1045b745e 0xdba2f43f)))
open T8 in private def ml1 : T8 := (n (n (l 0x104630386 0xc07848 0x1201380d 0x12023823 0x140f84a 0x2c1284a 0x2c1c84a 0x12823823) (l 0xc2700f 0xc2701b 0xc2702f 0x2c1284e 0x12c508f4 0x13c7a0a3 0x1244f8f8 0x12c7c0a1) (l 0x47008933 0x8944e9e4 0x1140f84c 0x11c26025 0x2428021 0x1401380f 0x1400783b 0x1402181b) (l 0x144518f6 0x134508fa 0x1345091e 0x94f79be 0x3cf69c2 0x94f79c2 0x8944f9c2 0x14823827) (l 0x28c7e053 0x9cf79c4 0x22cc79c4 0x254c89c4 0x894509c4 0x64c509c4 0x68ce20d9 0x739c4) (l 0x22cf418f 0x860cd8b5 0x28554ac6 0xd1450ae4 0x894f5133 0x7a913943 0x234f518f 0x7a8cf8c5) (l 0x7a84b991 0x684f50cf 0x28d129ea 0x894519f8 0x89451a1a 0x868d18db 0x10d0e9 0x9b954933) (l 0x9b8a1aab 0xb5d3721d 0xb20a1aab 0x28d642a9 0xafd640e9 0xd1499b0a 0x50d85347 0x82db8b0a)) (n (l 0x28da2b18 0x28da2b3a 0xe1db227f 0x28da2b64 0xe2474b64 0x28da2b7c 0xd6c74b7c 0xfec99bc0) (l 0x28dfdc4c 0x11c9b89b 0x26cf7191 0x7b8d08d3 0xc40d0b75 0x8956bad0 0xe2d54b6c 0x895b9b84) (l 0xaa620c22 0xd161145b 0x89614c3a 0x89614c54 0xafda238d 0xd11c7ad5 0xafdc6b6e 0xfea22ad5) (l 0xfea30b89 0xd6e1245d 0x109230b89 0xd6e1e45d 0xafe21c56 0x115a22ad5 0x1f092891c6a2326a4884708d 0x944910c4da23130085b9ad6) (l 0x480402e8915f8a2136118d038d 0x1256b8461a63420889f 0x1f0928916b8a208c1111a820 0x121256b85308ce306815f7884d5c791f 0x1201024ad70a611865b8c1a027810b8f 0x120100ba2457e28819846 0x401005224 0x1207d1289e0a60f5c6c4351c66c69046) (l 0x480403a07c12a25144278612be 0x1004 0x2a24246af90d8fb 0x4890242be 0x2448120d0223 0x28a371f1850a07b 0x58c28c56a8db6b6134ae8a1 0x489024046) (l 0x912048 0x4890d02d6 0x209a2ec6891e 0x1049340b5c232be 0x22423c03e089732eae3c12c44 0x4a2413c8d422134 0x5446a9c3bb5b6e718497923 0x244868023223) (l 0x4644516861026 0x4971f1850a09f 0x4890d0046 0x122434088dc7050 0x2448681118d1 0x25ae11d5fc1133c081b9a2323c281c780e 0x25ae11d5fc1133c081b9a2323c2801db8f 0x29a04440f4078c713cb55a2851)) (n (l 0x9121a0 0x891c735b230f1937169 0x4891c7047 0x91238e 0x4481251191f 0x1224 0x44a09d6b847 0x96b821) (l 0x8072d7 0x256b0533e0314a2b8e 0x218a3189bc2871f185672d1 0x628c6851185681ea 0x4038d0047 0x14128d371e11568293 0x271e7acf3ad1 0x201c681c7845) (l 0x44a680232d2144ae4f5020 0x201c681c7c61 0x100ad6340119c70d0 0x8071a0 0x100e71e28a30847 0x100e71e34851461 0x100e71e34851047 0x680d3845091c6c61) (l 0x80738f 0x807047 0xa6841cc61146e189b35b 0x100e 0x138f6b628a30937 0x138f57e314298492d31809bad1 0x3d5f8d141e20e2f443 0x4e3cd00d2) (l 0xf18c27954134 0x271e34e308a2 0x4e3c69c61 0x51804f13244ce2cb9827 0x4e3cd00a2 0x9c79a0 0x4e3c51461 0x11a113ce2cf7027) (l 0xa271611d54829 0x138f 0x44a0356b937 0x10a2 0x2 0xa208e30d12ad68c248862b8b3d07a8f2029 0x144681c78d244b18402b8b 0xa208eaa568029) (l 0x187184f813728b0a026b89 0x44a02585373 0x511a0024e3c69225 0x511a071e3496bc61 0xa6681c78d25ae3189b809 0x2edc7c115aee1d8804d51e82c8a896 0x1c7c1162057c4b444 0x14c2695f19ce25112b5) (l 0x53340e3d5fc11186b5e3031078c3189b84d2be0d5c4896 0x28a895691e80840855c8c3 0x69a258c2b406801b 0x511a071e118222258c07a960809 0x7438f44ab44f515f71622d5a935 0x34d12c600fa3411338b4ce4d0fe131 0x34c10abf41f17846c43 0xe2c0daa9)) (n (l 0x144681c784608889630009 0x28869a258c0b40af8211a10441288b0347adc5b8c 0x41a08091222 0x288d038f1a609d12461 0xe3c69a241a08040d134 0x1c795f0430456bb8756a22c9aa23 0x69a241a0aa106934 0xa271e34d1215f1a0d140d134) (l 0x1c795f82222c46444 0x38f5aec2622a23 0x1446800738f 0x129b912ad7 0x25e020143eb4c85c45 0xa271c02467a25 0x1ce3804bc05ae88dacad2 0x14468007009) (l 0xb5d12935 0x14468007225 0x46146257d69ad14484dc2483371645536223 0x46146257d69ad14484dc26849066e2c8aa23 0x1a071c34168a241a6e2d3911509a4d40fa0f 0x288d000e 0x511a0 0xa2448e380438b) (l 0x5138e0fa31898b8a18a11d3a35b 0x2891238e 0x111b8f6e6f188d461 0xa2010db4239eb 0x342891c78086e63484dabd0420d630120 0x1448900435b 0x1a104b185c68d3 0x9b89b8c2e3469098) (l 0x28912008 0x51224 0x144e380435b 0x5138e 0xa201011cf52bf 0x14402023b5b 0x28804047 0x288042bf) (l 0x144021ad937 0x2880435b 0x51008 0x512bf 0xa2 0x8c 0x122 0x130) (l 0x5ae14dc7c61 0x41a057ed6d12047 0xe2e3082518a0194880b 0x40461a6130f8147242fe9c5b8e 0x216b8467f4e3c3ec61 0x8916bb7308c34c261f026c02090c61 0x222f88108c8916ba23 0x81a68916bb733e0e3c4cc61) (l 0x808c8916bb72 0x857e10869a24 0x20d02bf 0xd184c5ae31c6d025 0x834089050b5b 0x41a0 0x8 0x4)) (n (l 0x53 0x7d 0xb5 0x1ad826448b5dc7223 0x1a01a48916bb8e 0x71f1850a04f 0x1a01a4b5dc7c61 0xa3b5b402b5866b8e) (l 0x6815f8d2 0x15f8468c0e2d0704f 0xafc69c60444068138a0 0x57aa9e2e9c5 0x2bd44a09e30b8e 0x2bf3f27ac0d0fc8c2d6c631c5 0x57e89413c61 0x2bf8c0d6cba9c5) (l 0xd02bf 0xe363084f 0x68112461 0x681b984f 0xd0224 0xd0461 0x1a0 0x200) (l 0x222 0xd1 0x21a 0xfd 0x157 0x15fa24 0xafdc51c5 0x2bf) (l 0x38c 0x442 0xba 0x28f 0x38e 0x82 0x3a 0x224) (l 0x2f 0x94 0x388 0x1c5 0 0 0 0) z z) z z z)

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

open T8 in private def ad0 : T8 := (n (n (l 0x80f1cad100fbedc1b6080d6b0f9041124262181821739a18fa96e17a1a66aea6c81f3847c1c04d782b34ac136e0ae2100db1bac3e41044909866062f020c13809af1b2085ce62b04f42724e0adaccc12408d70016d01308821c0794a0ec4261000418c1e0e2bab4959531a206c8b57f0609c04159ad0ead3821c0780204d4ac2 0x830040221143214c13e0f45893c6be17a2c29d2c0e03c4f08800a228438162962c09bc228000051cae0a278d883ef81c4f131b740981ef82452c4ac4350c22dc04036c6eb0f90411242621818bc1b2085ce6863ee5ed59d884c040940201115f429a1496c00a0af21456b44e8e33a33e19810da2944c7ad1386c5c086d028209 0xc11175a10f4618081c21e5804010f5611a8621da6c22142ce87e2cc80e2ca9e2e9e304da9b437acc34e38310ddac04007a983883109008420088293b811924600480280aa8581483294d05c6cc021118645a0841e4104482a2098bf3643802302114203450021090b2233dc7a726120060e01f10716340705818c0a0521be22c 0x207c10c16044ca4306d82037031871079102d8a434058a30c802018c220460982c0407802207c10c20304db80b07e106650f012c2280221836c100792131f8250940b08ec6d815d40c71039f9f58ac8227a80110030104b07e5403c04a02207ca50218f8838b4a0383902001b103302f00a0001c80a0440588383e00e42c5108 0xc61101c440009bb14a130dd10802243c0f821846f962d1be6e44c8503c87814802c02008032d994c0084403630e2102e1a02c260080322114b67520a40b40a07914812c010e20946d8128313eb089c724100c62f19fc1e04609c3816938c020650030c1b6080a887918a0b491a28c3200406308811b8de098b287e2340207802 0x8180480c2a14c08c0f400cc844c5381505e554840091507085b57041780100423830d902d886300f46f1b08500642a854c018542982d6b76008e00a001a00c2386814e0bc008c1844e3d3a3e0b061120ce0045a9124df82c0286f8a0d4c026e1904c22c31801089ca40674d0236381037a0540a001804de11114a4264c0105 0x82a05033dca4066110020185412804023e1a948a9199c43e094041719a422047020125478a368438c611e56801001d64348e4392c2a004e2111202e2a715b258289c50ac02319255c170041d22d1e21916e4e9608383c820890545c31fadf303dc5b50908e933cfb36e921220302022d7096c90127364e222b15252756140034 0x22c3d026022086001940bca0a278d891150f8e415b980a0815cd2e48581488c063366010008243200808b1c0a05205d4198447284c0730104938c0508b8520620b8a9a066100980850ad8361011383000c67f07811958b4d338b055028148175066a61c60041cc1c420228b8a5c1240008b7a0200802204601898458630200b8) (l 0x41211827a9a30609ca0160fc20cca388251b604a006527d609aeea9e7280583f083328302ae0cb00056c4ce32366a1ba0e48151882ec8cc32c3cb000052b63a0008e702a0084780c00308d430b0220b388aeaa831881904c0441e863003021c820e0f8038ba21883d1180207082fa008150040d1e11886c101627855041d057e 0x80c31952fa86647c1c33d86814e3e47a755b8de32a878031c5fe8b5f12f69d0215af486440139ad8311059844ee70180f00b057012238541c1231cb23639018d4645080d140006ba048ac07a02a0d1e312d0af28614bc238c06468717c3272426030008818f00b0220b34f8641620c002207d964d8c38840b8680b09802000c8 0x4607a38dfcd0684e91ce304a831e0220b31705403a2443207180c44b8d0316160b36591d13a3029381f071bcc348d9a0c09987303202e1333491938c30093a0051af9819078ebe4707402fa2c8541a3c5c04805030a3207180c44b8d0316161c5f6cc780c82cc03af07c17f5cc2a61f07080c5f90cebb2d83dd8020fa024470a 0xf2314518a4016020488271f39e6e02281e1127043e0268805ac0758d80a0b01e8331ce00a000ad81917c39024c2603000811a8681858110992a8561523d03202070849830008118860138006110d686a54f07e2486500700241a8609ea7b148c78000ca3d38289e3620b5804aa18ac2b80911c2a030c694c1a0687c069501a60 0x44e591ab15888b826287a8611abce45233e806a03c4241831ca0dc61300091103200800c1846632c32229199a80f19171bcd4467210f821b8bfc9a158c898308ef30080eb958089c08020b8c02551220f1e2170ca0660f1122d2a4114628a32a01e43c0a415412c900018264c04030aa3e370b009165905a00513398ac868780 0xc4a914b67498c5e67bea61138c41e04635688b8ac04c50f2c06639a014000e93a239ca0c0212619192d16c9542b0397502202c10464166020024840f0040100868839e68a10e3783f04a00a000010416440932580b07e0f584c1d02202c01c55092372018102980200e2482882c46008093358c3a5e121156078248e58863178 0xd0420741cd26018008610c8c7183349c403409542b095689758c620094cb29b998a84880c02588d0160fcacc7ac265901d1630786c7821129802182b10204562d00950cb7c628a30f21e05200b0102c7b25918b4143a4546251636e0c520f0e37f75894101d2163908c4a4abb106e3f489082c22281e22f7621106062cc76106 0x8904999cea87e2d008c44c3459c3f899611190630030204560200e32299c5980c8b03188f03459c4cb088c846008002044e81c2810f5034c0e32099c598b30cb24401c670118de8f422c4a0372130c7a0106b18e41e008020550073cac6d5640562a404c4385029f3c3580b3a6080f0b58d8d4dc08a0c61e056584b1131826c) (l 0x507a40104d641e53a41e132e8775120462b0339d50764ee022019268f0fc068b38323b01b42cc424940e1475050cd314c75438a6590e0bae1b01c8e817c085da0e88000146550e687248b0147261b3ac490360cb18648c8c91903dc026d0641660a0f42545f0e40260e29940e0a12cd83289863269924941d8004123115823 0x165905a106ba05440f04522f7dc814102530040040807c86b328a167910488144021583fa54809ea60f05a02cacea1f574c1f907844b388402263ea860cda48bcccb20a685a334a2ff8f939b3287c5cf03c114b005905a45fe3678cfedf18a050518592c0050359518941685990b663178ac661020020650131ed7641d175c00 0x3456811086425020768b68150030601a2d0224009cfe20667b9088d43c72523321507c10e93717c1e090b60d2a2115ac269db1a44943d2c20768900d1a0a801da81005a2131281c023b481a183119a13f809ab44814505164304c90f8a15805b40e2f66dd293085c38004030600f103b407f244046d0a68108020d5070c19f49 0xc6fbcc8f404004030261112e388b5784f076090b804722355bc270ad0b62b090039808570231130d011be65a2d47744e87f08c5dc08b445224b15535083e34e9121a8b71c31a6444a0200803808c7cc42061130080f1030102d01b52296924a110ada4180089402043a3cfc6630021c064221e0183004844f3f1844318042d61 0x6c1cd00c2a0911e338c8551a2932ccb63900a8950365d0249267f9180120661e4dc7b59e82d80c03435a9ac47f3b36e810bad4e130da2063a053ef8480b25ccee061bbcb70cf1002b0e0818ef048a7189d1ab4d521f949c198ef0d42b4b9044a560f98042d81a2d40802d1de0904d4aa89dd22f7b48277dc49301e063118081 0xb1c90cc6801b3ac064435f052ad3b46c76d02a0060c0cf7190598c56a70081a0da0e814c481348995750985e31b445b08012e82a76034c180683683a053ba1e23c22e7761a236689649c0f412abc0247c9b649b15f16210665867a1166c4d87802515d46c1546d36804a2711c664559269e3940e80b61b46bd1861213a35c97a 0x5f562d617ab26182aa404fca0a1e21804ee16a1abce6e38f0e11846e4706605c360dd2b90142f02ceedca00d6424b5685b1580e67f1f3010930462261a12211cec80303e37089d44e2688dba619231b641100f880d81713378c9b5e12e82e649220824012135f908ebed9d6196474bb8cd19848c087c12daa17099c64089a48c 0x8f0245db8ea08327902024e967980288702c37ea9e048bb70162f08512166b1be4317fe5c3813fc0400611aaa419fc13143caa1585f0130295118bf0b046c0006601404c1101602952c0662360000280a0260b00b951178289e10cf88d7e766dd02176f50f445979032020708498300088184c650de114000028de28289e1bb) (l 0x10cf0a153ae2808c1890e070d04eaf11c24e338547eb4cd7e01ee0a2f20640b55d43ac2cc440581e01300c53cd030600100d5d0fca004e8f396070546008940b53300000a0747011662202c042a3d230720f383108648c24ac02454feb08942a008610347887161117bd0f0193038aa1240e84680404ac0e2a84903a0105683f 0x80220e00f821cb5b8bec7003249c61ca46602a0082852a614252ca46f87255340cdc84e509802aa2182ca8f01800633fb8e984707888ba67161845a7d1d387195e8780c993e8a04e2a3484fa6d08718c23cad00200319fd331802164b11a0fcacc740f005d6f60262879542b013a8242b8a83961bc47111b888c309013af66dd 0x2c0f00980629e68183000806ae87e5002700f6570122385406195028d01cbea0de022a5129501d0727a4758598880b03c0026c01e81938828585406025098014a9014a0100417184400b7e1c540076006fbc054480e310009402009a804899ba032114de015120190128040100c6111c6fd800607a03850b0a9e81200949490 0xa348e00e5378470fa3988fc0082850240136c811c0ce9cc022a092a3c061d18cff3165121c92a03a7a4758598880b03c00254ce2c5a74e2f43c064ca67240654085220300962340583f2b31eb1d03c0175bd90e013143caa1580485715072c3791185c090e5a47013a850a9d71400954cc142fcbc819262c2d5751e91d616622 0xacd244d5b28039f973d106e725a9c04006218cfe88b846b7b21c2a404c50f2a8562360282c07a046198e700000a56c5f0e40260880b00028c81e81901038424c1800440dbc2280000506004c11016001501041625649b64d79011cd539b261828ac548098a1e03ec43009d43579d2ae2ac06d80bb1a10182b8cc0122a02a0120 0x5b32980c2834b523f3168141021e45204b01f5010d9ee42050755c5f00c67fbd8881d2418281aa013ba281e222e2b152026287960331cd000014749d11ce506010930c9d9f0fa4b3110163e34e1e0327e61bc21c2507e000014010416300932580b2b31d02202c01c5509211a01012b0c55781f8358080221f8005493058e82 0x242530041ac2990205e052a1a0ab03c24805807093b0d656a71cbbcc43089ed23562b111704c50f291019b579c0bd815b84b341081d073498060025c6f2c1864c0b1c00f22550ac6643366841804af03520f11172996501950217624412c12c4680b07e5663d61307458c1e0ea2dc815a8500276046cf0290830e9a058040107 0x205a37c62815aa8c3c87814802c02008253c10754b25800a06b0165462505a4048344131d881b16e4039cb8bed98c5e113d041e0d5a22e2b013143cb0198759000028e93a239ca0cfc004755126193b3e100bf49542b0ea2922202c544641660200214a83c01004021a20e798082504164992c0583f0260e8038aa124032a04) (l 0x2392bc2c938761180c206ec463c8030ae0022260c03405c08c330e0887950ade14e8b62b09cb890f988c3380600222646a0d06a13392919bb083e08749b8be6938a641e222ea914d9a0840e839a4c030012e2c186463979c0807912a8561d75997591129965019502146012c4680b07e567b10996407458c1e00c2834b21298 0x3958ae1043c80d06d12830c460eeabe0241dc49d2e03b689e5bc00952b863b48b64801183983c40c042b452b008ae1e406804d0587c30ce58702a1138078790301a002590e01f0239280f0121041212a09afc80cc0b8210023c280c774eca4980615c044020300d06d0740040d06108ca20c0984440213d771b0c4a0412e009 0x609ede44f1a7893c2812d823b043649b85433f8320b3579df300801db47812b42b506840cda0e82b10900a0410229730357877122212ad3b00b81c0460841c004032933da3c8030ae00206814aa503078d18481fb445ddf5416a96076d4ae8ac62552f605b3d61a0198830da1549067b02d8317797ac149258e67f1f3498232 0xfd3fc9fd4fe294b7ed148880440a2095907e902dbec0fca871db2d24942211b405760a6df84fba7d93ea9f44f9a7c93e29f04f7a7b93da9ec4f5a7a93d29e84f3a799104120f2a0492c08e7b818c022f1e31c8c225405c108380132b203118933da3c8030ae11324a44178ed188145bcceb80000a0f49d2f1ac8230794841044 0x5aed3b4e2c515ae8e2a514a8a17b4790ae12644ea26512a891446b83e0d62d62c1ddc44a2140e6e2050fa87943aa1c43b286d754869432a1850ba85942aa14539837b06b60cec780460c6e135092845420a0f50721d159f508354189d402fb82d414a094f1704281d40ca05502280d4048a942b2015142b01e8118ad6ad70027 0x41501800490548089748f0fc47ea3e51ea5685b03415aa3c5670fe476a3a51ca8e102c8dd46c89e421887497496146c27d84dbde0a171aaa4f53097719c67e2024dc68a335e10b32cc23dc26456456116d334ce7ae32c21dbc6f1bd5a75c75f27116a180601806ed6f9c64820d83fb15d5288c5460a2f51728b502609a060f6e 0x729b54d8a6b42729a94d285955a268533a9994caa64531a9890fea61530297d4bca5d52e296d4b4a5941921a4b0bba4aea5652aa9510f8a5352924e8141944801d503c9454a088c5b33b80c68c6010e4127a93949aa4c5d31be496918020129061c2448929724e71b82a2492a4844c2a038c15910e80448ea46522a911486a42 0x51fd492591c54aad6450b149a7bc8383e0ae4b9a7aa9e2a853f566d528710a45520866547a1694728d04503e51a89c5462255134bc0136a8b48b17e514a89544281143a6f1432a15508a835412a056e86d14029fd4fca7d5be2062f0b193e29ed4608b0c31844f4a544f2a7853ba9d94ea84f53a243939a9c94e2a7045326f53) (l 0x8552cb450d5c6f4a8b128cca342844325ea8b8acba8b6a2133dd9852ab5a54315a550f8a3b06850a765729c0b584d0025c0bc519d542550543615eaa2cd42c020564c3e0a31a500801c1ca520878b4a27b954643eeb02ac2ab12a28a30adaca4d254a6b2e12d03627cabeab8ea07b970a2baa44a491ede3128c6a6a0e358147e 0x72a391a94695188321a5510d4445179698463f8eea113d15aa593416959c1701881c6ca88aa328e458072a2ea8daa34a8c4190d2a886a2228bcbb18eea0f3b4ea95ad65d2e8257579eaad6a51cd55d52ab6015925578380b044e2964c3fac4a342845185761f18980e03203850e549056004802c5115592527079008254250d 0xbc270ec0700d2a55ac4658a2c1232aa22d3a9635f8c380643950e949152b105ca2410a5b0a711c02681c10053692a5b80af64829a4a93d75b007a0980ee05aa090d8a1aac6a191a1469510860a5f28baacc28a4d3533dc5e566542adec6a960a3b36a192b46a94062086aa3aa2635a8d2a321a552f543a515546207068532858 0x47a98ca60a99ef230605089c0234a8d6a3728d8a6b2ad6a9428447655b56aacaaeb2d835011d220bc768c41e600002851659a42082149512d7e024ca922a4ab4fa4cbc02c7a96ca37a8d4a2fa8d6a910de3b42c0592000051642c4a791fae0a0ae50d8a22a8aaa3ac8c60d54750b81c042074bf006854915845619402a56c9aa 0xb68d6e520809048135cb024d308a2f0a850b921659a57d4422f4615656406a52c47f012754955265a8d273e2c29041200909afc831eb5123489525c0b826944215ea0a0b050d8a42a92b11b20bec3d60cc68150a0b36352cbc7cd59254a8b125c2d595ca0a0365409475521549564559255e8c9ab1ca352950b616afa96581ee 0x729954c86af280342e66ff2ea660092a2707c55abd7055bd643479422764c5328c12000335f4fe47c45c14b85e801e1325a215561ac19f5155af5245027ec4a8b0a192d1332acdab3ea42aa842270f543806aa2c28c2a1ea88ead52b384b940e2bce37a323d6855a556a55ad51c50bb636285bb1f9f43009ea5413bd48825702 0x915358a1cb0d953450516b04a9f88058cb7557a3617e616c8365be8b41107d0ab910611088590c5308a3ea1c280402c14530940b51694425ab52cc0d16534956ac4703fa6f91414b54013094830001a2fa617efe47c45c56605568937ed6aa4647fcc19d41553cb0001a2fa754af91f11715aa154e862f1e94875043c83b0ccf 0x832a1628fcb51d6e84e51654ba42729a6a5ca7f14c7506558c4c40c3609e09683b05fa2f917a8bc41e04b50cd5923975b24d941551ad42e506542c5b2b1f97ea09ca2ca932b17b89aa33fb8de27ad6a8fef08d688bb4272832ad20ba53104d54485ca138d13514805717cda55d14cf75cd64314c52912876a192e1566ab245) (l 0xe6a08faf4a35a8a2ace00231908a4934c6e51e14175495477547d5b051606ea8c483243fe616c831d8f8e66287aa39235403f42bd441886a63a888a5bafb0c1af10e7e2da8b4a2e2864db51cdf333bebb408f8bea67b832a0828043c510c86c9a46a29aeaa518c6325aa3a17e806641884a21aad0ae95728b855c21ad562c6bf 0x2e0c47281003e5305170b0929ea31020142a3407638de31020047720e373580a72a64b05727830f0501dca5d06f588c43e442b8bec18dcbf717e5b0107ea100e209c38d421509de53105442698cfe9528661c0d219148c6bf41f2ad03897d036040978a62c5c0cb7172fc57c820087e1baaacf4848a6021e55a3559e90916600 0x70140772c53e622fc891286ca71a982a56ffe004cc81a03b04e0e4a0e29a6e37cb453d48018681c6e63629c0581090b81345515555580c02d8abf6424fd0280ee55554c25fa3f2074ad12e9e1c52e71a973ff823363de534894adf04cc81391122147250714d3717dd31054cf5fc87ea8110a5b00cf660aaebb1129cb61a4e3e 0x11016a178507164a1954575159469526885142f10fd4c55ff3020daabf2aa0aa729001f54205fc1f90136420e17003c8b6973303857310b1847ff0519fbffd03f5120852d858e8e01346015825115cc65320e3500df0910772fe244a7ea8e4a0e29a656f87cb09968362970fe0a7a9001f54c54aaa984a5e074a5d09a1c0b191 0xc25d5de0daa402804b40c0b7107156054bb46100d4b41d819d4545091427790ca450767c3070f3299086451b54715fb8c0aaa4a1228247f52014c74bd2930a4cadc66cfb43ee9d988be45fa2f117aacb42023e48652ab2d94940550542051c547654a1406790838f8aaa1e24c5e63191dee378c467f16945851a14228134c924 0xa0d8b032c250a4844257897fe4b4c08c0a900aa9aaa2aa92848a402ce4b01575108e0a70283884878af864cab86428bb8fca1a6c7554cb165582d99a4a598f83b2848aab2b02a38ad463228b2a122c8633a8dab21ec8a007166a5811114b0699151554946d51c5472590d815049c0a12284eed0f8fea3aa8e41f54b546a584c9 0xadac9e163f822681b4a3d2a2ea8c2bb84a153329a60a1e28ec3a544e5a883d5c01332d2dcc5a6936732d19494c00087351d1583500886a00a9cda493eff88a02e968a32d07eb10b9949ca00083b5b411d0a3b04e0e6e37d9e9b328d222328d6a09ab8698fea97a8702c944c942139d42354488aa3528043340542050e0699449 0xaa21eb0a8e637a8a4e279140002e10071395a835aaa6aaa29001dd47656194855f8838dcff2b5050524ba174a0221d96d844f0034422aa4aa9a9005654027528ec138a14c540242809c60c92b6a94415a08383314401405d2d75351064a4270282d645d04052595687dcd6a13c687c825c19410094a41405d0405270832de5aa) (l 0xa8f0ab96adadb2ae64d09a8590c314559e0f0a062dc3bc780be2a0008152b528c0671b144755891e8f7f719c6a50214485c2897005581a980110f0a01a559554556d4ce49709c090bfd30c0904098630a4cc27020aabc3355c0705e6a608be1342441dc1f551a57708e2dfc4ad506511d406761d442090c84aa1c16269894a22 0x3c5e717f8cea3c2b0eab193001a8c8639a8d6a432ad2f6f2b75175a66ab1239cd318c27f56d450440c200e282a51001a85a84f2d66dc58304f533d1a867857a329559f0fd7804e64e13aaef14a130b17fdc40f1262f38802801c6105a941a8a94b6d5b48bac8e79a03c28185f151a546d42054c552b528d62698c6033850ac3 0xff4c3024102092a411acf9a982036ddf004d4105910170f33b83fadc491c54794225bf896ab464a2d5c09d489558d4d95019f82c1155507551d4b9534c334d543822456504892a970095c0d4c00881c1ccb511b1572ee1435a86bb0a142951cd4865fb80160149e5ac8e0b399384eabbc1cd4865b8136fe3131d1682616df571 0x2893604c096b81038dbc5e7215c556942d5b91124129406571a130490d142529c06004d18c563942179a8972e080df6c92ae1a7c12b7f727e28dc803618661c094564a4457515942264a2c9dca1528bea3107a500a04208ac2aaca01a160721895365427f131488557570a7f8015124c38682bf0f3064517d55333925c270252 0x70335abc8c5b9d260a6da9a6a723d85eb3d80b281c34d44e51455ea13c51033a8c4aa9c5434942c9c03e1ea2885cc5151c8cea4f16af0595224dc13d52256b3cbad1f5b9917bfc148147d56054a33383216650955134d9422f68c0670a953850082458537145952c544269a85b2000d2514144d50e172a671660d9f1d57f8214 0xb32a72a09958ee122542146375a1304d07a50091700e76c37938140c02dd488a701d13cc40ad2f2444516078a9caa3b04e06627a8a2a45abd817144e594d3e54fd792073a32964546870389a04c1f2a10faa64c28f84d174a131c9e8a3ab2994c4f514d5736b3cd3514547019ea3ca9c02e0652ff063d79374213072a8d01d82 0x1c39835202210b8472f3585212f525529b88db4a9816b824ea02934428dacf3695e4bc378abc1587123980251ac8d9577a2b95a9fbb91b080841d6eed5320d544caf186ba359010a5c5d891e512081153e0954b320d549513a56e3cd44702908a852ce82b54cf72e54020a01254298c92152697a255a958ab99e4af108cb80d8 0x8d40007bac5fe131633e159653e946010aa51ca4b55248c5a30885ea50182c664848217a9405097aa9e0331f04ecc5891314708c1806a12d4bc0a8a6f2bc18970cf600412f70b251908422ff08b5eb7a241134112514d5450304229e6c42adaa39a52a932a4ea942858a3da9471118a6ea9eaa74a19068473801ba80c40d03a1)) (n (l 0xdf698ac2402839878a8d4198c9a8a655aacfe74a910a51a7eaf905079c96ea5910b46091c9012814598052bf2ad209d5be9035eada87bb55d42a5598702be53e0be15ee953f0f360300e46fa14b22948b545544f7048043bdacc38101e9f05ec8f6501807237d22aae12eb61d4d35094fb5239d57527548b57e541a01c867704 0x8b3f91ca8ca8a4ac5ab2aa75ab2629914a5d2a7ca28382432e378c4a3a4972a6968d41528b76bb182aa2ca94038819a8d6ad00ab53a548d556555d52cb1a81e2aa8ab1b30a7ea9c48e15bd05955c54bc4f45083628daa08ad8ee4f827070ef42467b1640340d8b728485080140d593514cab53d1c1a2c8bf5020afc41b16e500 0xaadaabea5961f2aaca7e2b34b8e01441b1735c19188a3860a80f70116bc228c117845450fb671a466c10655881b171504d606b186c4720440f72d54060483713b10552614c33d1ee2df000cc68b10362e2a09ac09630d88a0c052d8af8a715bf2d570057faaf97f2801406370e0921c804203dc12eba0484a567805c3cd71319 0x74a4e2b2ea29d64f269a1695ec1ca8f611009d40008400184a39102c892fa1a157b8b3fa105d54ce0184c552e544ca3509402462a8ab8422f7ce4544b9538bfaa130a156694fe556d4e3445291ea0129167c014f08a8ab30e305506aaa6ae0e9417680adfbe03e94065749e0121295109e6b89ac6b3f8a4a316afb9d6a47aa32 0x9c8a742c598827c13c0720cc0b82107020c57bd04406d1aaeea0613354c1531544d445088a6720bb5239547568d1c563959328ec281009ce817587a399000315460212b6938d5bb517062a8c0c3961a9755c311d2e6e287fb3c9c42160a762b464630b4632828c290cbe7aa8d4500fa0c057c85daacfeaf7804b7506b50d4e41 0x2e80a00cb2425348cf61b0c4d0a03a9008a5d29d2ab83303691e8f81e24a7e190a3010c5c09cca316aa79183792f02e2d58840506fa86c6895a45c453306f945c190a3010c534810fabde090893eacd29c814ca33c986a283dc46872f9522d1a92a77a8846e5f0bd86598f0a2dda4dc3d86c1883cc1780502651c814a9e8e30a 0x452b9903164240fa1040492c05e1e2aeac8e0e40b171541705303048a9e6caab4cabd283093654cd53550e551328ef2d1a94aa3a8a46300a046f51614f0477a3b963c18d402732d0070ce33b52a2aa929f2a0628faa43aacc3b1028a5827e4f8028000e652800e29d885c11857bc60070aadab4c40150155d159f53ad6289140 0x82a512b3ca29e4562011c54f542ea987770f44ab29f8b4000f5c89ae01a4090020fa8c0579682344b8ca06515c208090f34792379796171e81c2a0a0366309a456995a752595d8d70090174052c74bb8919ec668cc0cb518087a94672021f67545351956352a94507c48c6911b5468704958a113c94d251cb4660aaa56862e81) (l 0x5282e42a8388965200112e55f245fe52ab42a2992ea51986ac028a0ebd28e7a931559219c8163eb18002ae02e3c9044b006d2e2ab9285ea182e3a86605c44971c47bf982a51ab3ea0980d738dabc19206452f046a82280153e0e19ec8f621069141a05ca1d08c53d1c1a634946f420f700c4d2285ca1d0e60d459fca33094e41 0x4b632f40e2cb938ae0da0c95900cc0b88a2acfe0967ca5bd6dac96510369cfe5a8f844032c58a12c6568f7f0010028f75130105071514048a302810a9c0e348cd820801995261fc1e418a8744554f4704944a4d78bcb94a121942c9d64c898fc9526fe02a83a8f84f42f0e1e488df7c8d1b8f912843ea8064a0da1a8a0167fc8 0xc02146055987182a84255c148850792b5f9aa4194061f2a783205bd5028a2e2692aaceab92ac6b3f8bca11a94019d4425389540855280212e68b3340d0e340ef8d42e550b541d5638bfd72c475121508569940147ba0716a622818140850414e348cd8182a01019542e4062a192a2aa7a3b34ab633240e200982a03331428330 0xa3516332144e70004404c507d214ad4aa1aa01e0b846248a9f4e099ca4c8bda825e34a9789e8492e70941704500ca7c1c33d91ec5909917850686e033524551353d1cd0264049034cdd28deb201059b25e147211039819a8d4267d40138ab4aae8af9167f29d5a3539029932a51ee4c753195b2292415324a029957056407180 0x6c09b5009003700a0365cf106ea8b2956a7a3fb838d57a083b31bc024da9000ad43650dd41401a82e208b89990ab3f8c6a552b4ca29938a51f44ca578904935048840654c5898d1322f6ae92a54732826204ca12a94069d443569173b46e33a47b788aa5c2940a08132986a0d326114a09388612b89e53a950a4eaad4abaaa1c 0x24be43314fd5d010cbe562b50a29f86025100acc0814465cfd156a050f359413102950a14a0354a232b4ea242e7c8a0052a86280cc991c042a9b954a55aac72600c340a70aa52ad4124793b4c28156d55e156332d44e757bc8809ea0fa4395ac544140211251453d97c9249b52019ea0510285f94880641550a540d54e071a46 0x68aa561403e905aa4605c25800b3f10a4ad31b054b02e01a5d11039fa1a6d7c421003694b37d630b804b250adf58c2e411707da47955370484082e212a690cd52c5085b4e3d79559fc30503568482257ab56a299c0a2839fea802867f267ac64d38b00c246a2e31a0284c8bfab04b092b54b3a0a688500c652007d21706ba918 0x41b50290168205a826888129fe8fe5890fd5a7a5a7c31510f6b40ff47f23f509054f4e486f836a66ae9a80f5025605b98c49a62d2d062a9b3e9483e54a8dc3e929b7f2f55bd7d211f08733394a2533dc9a537140b40dae8e8985753dc146a75aa6436146413f200010f542e196a61ae6392962ad6a8a651802a68aca4f209d19) (l 0x69aacfe642b76a39825005aaa068b71080744b8670a5503093aad0d5104ca5732025800b3f1204a81acc40956aa04ca091686a6b524913860a4409b530d7e51cd5901a4a343b62a26ab5cab435141329f4aa9930b1529d49b53ed3205f94c31cd4b2534957455fd44e707d22ea2b299ef410cd518c5554595b35008450331009 0xbc91aca7b855a2a940c258a8131304fcbc562b398350d856fd567f1e943200fc5fe6b2b8ca398a4306b099b5109d05b9aba0680ba866f00184b143035065d41a150ab02905438abab22f056aa0485437ab11169508216a5328184a14e41a6a09fe5040503408d3502a01d0224180214291c5500b159cc1a8fa1c253514d25390 0x5af2883f5d58a1c3ca88224090a8b90e4a889b0184703a6b88f472c55bf536150f5705401f179504154a0612f54b5413f1c556770950488e63e8088f4a740bc04cb5b412a10adc0911cc1a8fa167f08b1b0e27a068122f2a107b85528184bd52c564bf41560be0a872542394101411a64b0e9ad20890600850a47254dd406264 0x4bb0a2ad760413217d462706964e1a0a901ca5d7d156b9832e0bea313bf7e5a0cb51d8e3a8e6313082f2a0c8aa57254a8025860415334b13006004a817c72540627c5b9961c950a508db17950407424954a0612d504fc455117663fb89e142c4c0603c8a80052852f82a1c953018a12309d4ec300b73b200c0755c5f748ac08b 0x2847295cd534a1094e354a10a1a984c420eb0803808172e3f05a86b2846a01cd0b901c6cc96a046ab90c2f6544802c48128cbef2ab8ae83a3105d06813c443c125b2b8ea597e0116422a000b1202a514184807950ad1885c85d02a5b221e15f820c21176347f3ec49407209081a19912003cb291f617c5c0e5ab90a398e6ac39 0x80a10241ece4820bd16ea73a900aa10e821150ebaa646e63469d5d0548826b6d58c0215db10a5ed690b4852da9195ed29fc0eea9f30adc06d09aa0e43c86032b0b921291ad886ce84b502884a86032ba1816a46b340bd03020aa86470a880ce10471fa0c3e6faabde2f0fa51c82629245217c74d4b353854e237164346a0d024 0xa5d3383850e4f408b5070a2aa1e8c2567811080d611f5dc93582e8620885dc521cb1c3d00c9292b9c10f5608628bf5375420358471476146a47a974aa206c5100ed48f51d8011514520a85c079bb6ab100fcdb52ed4b25528502ee0b36638209430471978bb7acd91c08250c950d423ecfd7265c6555ed50c4a12edc8bc514b6 0x2a093b547c76554866910d546c14e974224cf4fc3754ba143ba2cd189669644a93c70dcc85ca8a90a53b2a3b2acfe6128185195445515430362a1a207090068038a281a2445060210db291aea604c59484203343411049003550d15a17f40fb05217c5c0f0a826eb112367afee690df259572ef28e6ad60478d0e9baba4c429a) (l 0x82a1e2500fce4530955ef6a018052182a0005e29c6a80d1646fc8105bea1b8ed2819e12122530541a06a88e1a0179be208d3501c81120c010a148f12807e722984af906a18abbda13fd5ef4450f0a0a01647312a57d0b3fc5fe782a23e602972bbd2de56f08345cc1bba12f7bb25d0a1c4b4491a5a24895129c4ade159847657 0x10aa2a44a096307ec75d024182a71050a1285092a5c4cc253b9567f0c0d41b350002ea8a415060a9c491347d09257f1c229e85e06e5e0d1c2ec1a9b828d7824a0ba94a62a834090d0161570c2f5e051c29135c02dfd124a1829f07f13d0bc387790dc71b9583550852a94cae1b99ce79d8d9ad2253054303506cd7e26e13c514 0x3d085514c254896e2cf15183d9acc15249a04352d86e543650f006066bc4a4552288c43805b06814951792810a534af4567c6e2c46d140627c28e580a53b6acb2819eb61b9540fe82cb803154364a5a9d8a030c42d8e2120787415664a98aa3314954f9102984bc54552288c43805b1c3252550b5c2a70dc5e1a42f4266dc57a 0xb15bf18c9657cb61bd5ef45d09bb42545b51485f0541e6f12984a01f8c596537060162538c335051180775596520818f8e0304614f81238a45177548217a265c895715ebc22c9234f55620dc76d5b450186e0244ec4f14f4752d406048300b129c619a906bc22c9234f55025930062a86c94b53b14e301819a8489d89e29867a 0xd4a8510818e194c0276c31462a9c6a54a954a2114d085515225183d0a47719e228a6128c6acf928a44a92ca60ac2c1f14628606e8d45e31186a4211a54607c42c0b5188a65fa329440d824d6d012ee2d294ea542956a8c299881c6e6181b150d1459f10020358fd90f035530568a71683341a2a308847ec0dd0d008054a9e8af 0xc552f14a80bea0918cc31c8d91814f357e85f0520a1b3dfcea1e68628bcaf2a8a880860e51070b934f90c1c926d95e20e0c35b9f8c4752c02e1093914ed2bb6a012a14128da031d1c54d60e2fe362bc82e3d0dce3909fb08b58265d0f40e0a952a94020947171a91b411a10aa2984a9128c1e1aa8d04d85529b59c032117076 0x98aa5f298ebcd2e65678e61108288902cce8e06ca4baa42b7a07297210828947036511d45750cc53da982ed40d52884212059e28e06ca8fac90ee0cc504bd3e5265de351cd703bca343824605148fd0541e6f32bcea2188908e5d054b96449052db4fe4aac24121f40e16741b9caa0c08f2ce87d01200451d818eb70035e082f 0x43398f3c8902e47605100d50ce5201ba891a3806ba48d624380912183f9d46ca02506ab81620abfc3089aff3886e222ade29e8a980d05265ccc554d42418ea602adc3a83eabcaa0528e63439e2ab9992a94aa94a61930a642b3c18825e25e6d4b88ca308374510840728a251c197e45531962e7f80086ca90a5101006c0671ba) (l 0xf9844de4803be114ae61642997305e7a1022e43243fa342a6c0f74b84b299aa66200240ff0c2045a4ab4024889d5711e6c635e7c24b3911a6bd123a8f22922b9508157a540c2a2aa7a8e6343cc64fa9dc0c9864e2b3c3314cd514945425a0f4290a26c79143a4b90c27408fd74a0513f334b03d433e7d168a4da9a739309f980 0x60d181166a2bfc3082aed244f22e80097c9d52c14eb5d1093a56552646d6851363cabd52067f3e074802f40324ff0a2752ba84572966a93236b4289b1e5548918428869af4e8ad5cf801339ce2980d4579152d539949a53d5425f30b579d324e3f030ed74a9c4fc8b32d7be1202c9730a65e91660d0997100260049a8a892309 0x251ccc552cd46219cab81ec504fc62040a66298abdb24ad10abdaa289da253fc9e50f55895ecd09ca2f2822a19f649ca180bd8a3d7d703f4148f629e4ae3397c3355eb5445c543daa4a2b78a01a496aa762f609295a312a4482a50b4625492956167628406b04cbf5e824f5655e75eb975a9e8250bac4d609972596667569002 0xa92e3d6a67151574d8a5290ada845e983bc46168020ca5c9b04f2aa2a33a8afb6294a42b6a07b9205d0c17ddaee9772bb849c7a040ed688289f9d8674299eaf628b0328972954a25aaa0a19956a0115b64f3cc67714453194e603454908adfa8d0a66298abdba8c9b8a6ca8d2aec29068a25684052154840b0a341ca180afb0a 0xe0a1923a86a23410c421549157985da978a5b2e4649aa7e022194194611255a0002410a156b3cb2ded533806155554d51374d4653a89190aa34ae460155544c28ca07b9dc08bc1226aaa4a68a9d6a01bbdca2c2c3328199d4a56aa60a562846c2422f7e8c2204d00410a05049d2b59ef92144d8f3a93cac01920649e5cd181f7 0xe03416af2b9120709517f13d52157b15ed5648ba0b052bd487502b30082248dc0534d5ea0ec06bcf04228e1442854d157b54bc5df98604c1466c09ab92068552154b5148fd0543e0af8ab0016364934878493623a8d14152248792bd2ac00903245d047bf82938f82be38a9942af5aa58b022a7f118981395fe07480544930e0 0x18597eaaf06813c5abd061205d0360c67300310ba522548a544c2572fd4703d449d450545dc2b4b90274ba334188ce03409e112a4e280e870152a36ae20425461f1ad412117c54ce2aeaac2ba61178a2a2c17558f12994ea55a962a9a2960a310c9aaae1af868e654d8e428e0f794612654d9ef28c0f850d59f2a14dace026c2 0x161960012e5e42367c58004125628ec8bfd3752cd44cf2f572324d5334bf1d30fe79a9e8a113615c652d14927e28c68825a96b5a21ff05457bd5f25c8819e032b86cba8a4a59aa6aa3e3c64b9952ad4ae90ce036003e2a7b5432d92152ba4076035c5ff118981494745311e223490f89c0f5062152a13a0ad188271407438172) (l 0xaa1aafaa827fe5a2f82dedf651302aaaa6afca95ab4407645fe8fa1485aab71e3828b0150b81f85008e4b454e14a3a13a0f607750f10b5b1676562df85cc637b941b5419e529c85e17ace80eea0712e52a54ac57a84f0c25f255f81b00daab4ae9b89e462938afa2986a096191b9455515150c4bc2898161a42538f054aa5ca7 0xc207abd0437112e6aac8ab578b9bc8089a8283e9e7a41979c81944d292678a2383a2dd59047d94620da81857955c574cda572166e79a8f7f08bda20aca812ab6ab9ddc2a551954e54025a29e6a592b540e0c64211a54607c7989732b54702208da50cd1d6a421cd57d8343102a2a86aad5efb0840d0cc8863986a670d95c40a8 0xa5014135eff0505f591b68dc497a0f57aabd44370ea18ea8a2af8187d23743d342aaa0cae72acaaa82ad5f2c10840908e354059246750c657dd48f507140c2c0aaeaba6117b45e460136d5c952dd40372d54f452e153a53082763796370f259d0ae7a84084112857c95f45788753d25a30ae138be8a6f1d274ed289fe2928148 0xf371080137156154b00613b5348445ed8604796742b8091622eeddc3f0acc3d41bca4010244d46315d43a0e4ab91d955557c94523f415079bf4afda8dcf650708f35ec2d90b43be6afb2b3cb1d0575321468fbb01fad3098214963a0559d03a8361e2041e1f24c10f0beba13fc120b84514b953d514aa7a2a0061becacf2a88b 0x162ff4d146a065824420e008abde36092527972324d53008309084062cabf4a061635581561574cd552e94f22154d4de57317db4d53da474091579901791814008f0a499b87157d56257e55d33755cb580d040180cac0a48293aa751c027cc5881a0951cc9b0f722ff3a11a0178d532c04895155795f85729506407618e057d4 0x87f02b2e3c0ab3a01fa688fe05850ab300d678d80f93f823050a8f8a18a77d4bc54f944ff7883716ae864bc2306f02842112e57e15fa52f153e5033fdf4a42d0016d468f1708c2d003b53f4aa42e940506fab9aa4d79a440a16a1914804a2d314ed2487bc87b5eea183daa1e6eb51aafdc458a958a1e23953d83a04432c0007d 0x159202ea99ca3479d6be55a63360aeb2400a0559d0301f22788620555f8d1d28ea497a30085acdcae08daa28a716ba2e07f1243545287b8d82f551a508841e1f24c966cf85014f81360eb52b4589ff900028967f297ca39501522e7a824e152fd4a853c11de8ee471bf6ac02a92ba501417aa9faa2462702b9ca0900dd80fd69 0x92f88da8f4a6f03a404a4915001509543f11b8b01d159f80006e2c874d613f6ab7e94140bca5aae3c2c99eafeab02a7b7cfc000b42ad4b3f05853a0001e27ceb4c1cc8e755c10f71b08d2aeca12fb55e945d550c554cfd5083c0391a70a110c9c4ae82a64823702e4592028371623a6afd2b71e992d9060173f99525f957f158) (l 0x8aa54cd67cfb17d6906f37543b42c2b28a6f2b8ce6cafd4b4213aa5aa8b8a5cac00a482b2aacb2875bdaa9723e54b651cce052f542221fa57d0840326a19569422ad282460d804303507554001603994301eca84a0b9182a053a25f1b6f4e94026f03a0fea3d28a415101a824a2a1aaa7f26561802d54305fd918348602a1ea3 0x17d44d97e8907fd41f619550eb06fd3019aba20126fa9a8a6aa8b8ba180ffa919856695f153f948208fbb6a31719c527fafe69633f54325a0400e403f924dd0829365f8ad409aa06fdef54c07e2996a6ea9a4a69a99ca19e88a8b169722c62522e9cfc10808a6514d242917ef4552a6682c45f29b0a01fb926885b5d38522fda 0xf10d208ac102009a9025fd9019ed1ab8aa6c2c10ba903aca2610a3ddf5467c0262aa08a812d84675464557949261717ce856bd412612fea822093cc805388313b07328c641e5080a8888ff54d1a90831cd884014027f28fca213b08028869820848830806a2882a6069c29d5fc508952a05680a938a9ca4e169c10526e89c54e 0x9a8a6aa8c8bfe219574233cafb2a06aefa8c66d2823e27042bf2ff6bfa420202b4f527893b49d2fe56a04d5037e5f2becb65681a9c8a6caa48a29c6b20d4da54d10c8a27063a180fe32a8c9b3097f85fba4b5324da9f1a58863d944ef029849af4b160950f51eaa413114c6549d4b288bb59e1079a4a20918b625ba46a30ecf7 0x8a79b40ab22b72a013a55055e280913e481a92aa961a055914845249d8365432632a22e1967aa9d2aaaab62aa99c5d4686ae003abd5039a8faa22a4154e95255502540d4f36815b954156c233ca32aabea9229b2bffaa48dea958b00a8808ae502b4194a154e57fca9227693d450aa74bea278bfd4a4fea0fb0cd2875837e702 0xab0aa5a844f30eb13dcd28141d443482a88884244192aa232d50562a0eaab33321950552496922868ae55092829404cd60119b6004cdbf8cbb001e8b7c0059b9f67559f56815f853a54da53c851e6da89c4356c382d56af3195b353ad41269000e289400190b79809fa0394e239ae00048757c53540faa22a41546012aa81ab4 0x6541d752194a68aa22e343a055ef5554d25009e5123c2f98115210a0500020ca4c2a5868d565559945e40006a46af8d690854195a7567d66ac0e18ca2224d04192ca232d5056aa10aab33321d506524d5435490af55092829404096795f953a94db51381478a62ff4bd442005c872c18a88aad5ea9a20a01b0db4538a22e762 0x6a22a285da8044748f29d82d0b106547220000f9f6560d483886628d6afbabeaa5dac32a782804a455482ea1914529832d6001c42e96fa0673a0cd5059442a145d0cfb4c93ee0aa86519489051422b811209a824a3049402070424d02b48a006c143b45860842712b12b65021f4b94184b92a0ca83a9a47d55a455a15f251d15) (l 0x18a8608629281d400ad9401a0908e171b035025f5c14945255690126b17f804bf52f557155c95fc54b968a0d4aa42ccb6b8a3a271486521d47351a360b7b5c004e1fd41c0e0a008c5eabf07e956e54994735097d4453d147253cd5fa52fd61d501bc12270326a2b251172a141b5248e48628c8484672834a4168e501b5545595 0xc6992aeca612986b002be41f5e38010c00fc47aa18218e17883ca616b800ec40a8381c972e3f05c152851d553453a550754154e850754b2e987d4ef538d58c3f2a39a8e8a00dda16fda838a3968b856f58980300198484d82002ec1a7678a8e6a0aa2115b1731d4394a521b54d056cb23150c10c28d401786d52f0682b65e759 0xc80c442254090c4f9152a6b10b52b14226e0e7533bc94122a0121854a83a94941aa09903452d1b82b140285a89eebb2934a622c04b48099530b59e3501294a936a10a9e4d309cf0732a9487252f06aab65e75922a860864042053883484940935636000c002194023aaa1f45b8751095d5853a90c30d46469a9a5acfa0896a8 0xca7400c8831491fee77a84054ea353500572988d8500a654fca85009e80043110112a49a8a094e7265593569085a988ac1804b1b0b000e25f40ccef50806d2973e632a18b0fabb8b1329d6a711a41f4a77a9b0b0028eeb3a2035d0b805426f6b3c436e7d2a5467d12718bfcdc584a22e7fa8e63211a9d2a07a1e948b524d5761 0x8114c45531005f29aa002ac5d148955d54995690e9b26a542b48231582c93548d7610c3c9c3e7f2a24e3519deb990725521665b5c51d148a47291ea4a07b55d553a5449c51971498ea6328c4f053b94631381aa1dd5455956a22cc84a0c753194a223a2654ee54a14b41d8138a8253d005b124c38c10ad521863a98ca8827c29 0x5230d2cc53213fc84941e0a356c73f4d001bc070ac59c801ac019c5a35808e90c09497554c9e4e1f9c81e25eb5451d000c62a540e2881b09a0ef53c1620543d4c854489ee64a8041ad235405412818c84ab4406d4647c04b210cb38b69049a80486156aa5a0186814e092b560050d542d57956989b289ee6329c512d67824c75 0x9a4ce429536d403f9535ac10c1106c0001a8541144a4bc28857d532d609500cc428558d052279292854911eabb0c451192ac27953f46b0f256b825a00f6443e7015aa572b30b11ab5c00ee12d0f89c058aa881b09a1a61e2a7929eaa88a89ee652a64e1732d4026ea82562540d432919484eaa935878a980a3c00730d9e81284 0x2e54861a8a6929a6a19a9ca7400c84e1d2a782860af110dc41219188949d217a8d7b58ef2213edd167a40e10b940241d6412b82844ec5049d8a016213e131424a028024c361135d58d80b15f38ab2555008f340e022c021c020d4b0942a8891524950c2eca4050a9c2aa15c9c3e013354cc55fd60a54ed53c504a0aad4aac8a2)) (n (l 0x81f4a1d2d04e3c114865a6744f2115a3cb2014080598432dc28453550cae2a1908824039104c407a00aec3bd70301387c8c34c0480d2230222e4453d4a042626c05da804e25043c54ef5348c4abe70317f9aca6a2c26a09208e722290c94e65289522431395c4862af91caa094f4025d870926fc64ed42455b652f55c2097ed0 0x40538051804fa962a88a75430bb093e1f880422093ca84a27b2805ad70f96c2313c15574a9ad608612c3600006900f64921ead65020eb84442c92fa42309fc5fe0137543b58717b20109bdae009b09687c4e030d5761b8aa928f09a0f059c8aba01d46ddeb03f950c2a28c351b36070f054d06e2835aa4a23130f44d2118bff6 0x2c0090c80ab2a40232fa90f3e143f9028516557f2216e3db0084620157de2e76dbf2200452262108440225b9fdfe71564aaa3e1 0 0 0 0 0) z z z z z z z) z z z z z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 64 64 (BR.at allData 3 706) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 31 128 (BR.at allData 15 450) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 159 (BR.at allData 33 422) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 223 (BR.at allData 36 52) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 287 (BR.at allData 36 595) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 351 (BR.at allData 37 166) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 64 415 (BR.at allData 37 514) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 64 479 (BR.at allData 38 250) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 64 543 (BR.at allData 39 18) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 31 607 (BR.at allData 39 816) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 30 638 (BR.at allData 55 470) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 47 668 (BR.at allData 71 948) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 28 715 (BR.at allData 93 641) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 42 743 (BR.at allData 109 278) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 28 785 (BR.at allData 125 312) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 64 64 3 706 h c1_ok
  have h := step 31 128 15 450 h c2_ok
  have h := step 64 159 33 422 h c3_ok
  have h := step 64 223 36 52 h c4_ok
  have h := step 64 287 36 595 h c5_ok
  have h := step 64 351 37 166 h c6_ok
  have h := step 64 415 37 514 h c7_ok
  have h := step 64 479 38 250 h c8_ok
  have h := step 64 543 39 18 h c9_ok
  have h := step 31 607 39 816 h c10_ok
  have h := step 30 638 55 470 h c11_ok
  have h := step 47 668 71 948 h c12_ok
  have h := step 28 715 93 641 h c13_ok
  have h := step 42 743 109 278 h c14_ok
  have h := step 28 785 125 312 h c15_ok
  have hlast := h 812 (by omega)
  have hzero : multiLits.get 9 812 = 0 := by decide +kernel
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

end OMA.E107S95H1

open OMA.E107S95H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H1]
  intro g hp hno5 _ hno6 hy0 hy1 hy2 hy3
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
  have hanc : Anchors g := ⟨hy0.1, hy0.2, hy1.1, hy1.2.1, hy1.2.2.1, hy1.2.2.2, hy2.1, hy2.2, hy3.1, hy3.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

