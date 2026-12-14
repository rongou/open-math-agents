import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.
The case split it closes is the reduction by skhakim.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S95H4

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true ∧ g 4 5 7 = false ∧ g 8 10 11 = true ∧ g 4 7 10 = false ∧ g 6 9 11 = false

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
private def origPacked : T8 := (n (n (l 0xd2af7834cdef56de1a63ba4598f291ad6c7a8b49cd1598fbcde00737bc1237ac92e95a58facde63ab2f43acdef048d5e8123abc0d1eaf15b7a690048dea3ba45852de1658faecd4ede1255b7a680d159ea3ca78b0d15e2a7facde5b9eaf67ea8bd006b3796c7a9b 0x5bdeb7a7ea8cd9729a6d5c7a6b04de2f18dac9b0d1e2b12b7849004eaf27fa8de006af781237bc004ebbc013acd8ee915e3ba4565b5ea6e2734569fea3397dac8b8ee95a18ebc9d8728de23ca4780048ebc34acde9faa2f00acdef5b9ea7412378a0d1e2f00123ac 0x5feb3797dac9b87288dd4d7c690d16b363ca568006b3bd397846048deb813467a92e95a0134abc41c4c940127ac00495ea7fabde8ee91e15d7c699329e6e4ba5678f711e013acde8ee91a23874560491eb10713454a8d19e3a45688729e2c013acf8f291a003acde 0xa3eaf7803cdef868d15e2a345793715a61a437804f37be3ca47b06b37bd3978458edd1623ba5694688d5c012aef414d04a7fabce83285e012457a4acdd255dab69115a6f10714258e915e04acdef115a6f54b78690d1eb38347acd41c4d5834568a0d22f7812478a 0x828c4917faecd5ba32761a3257004eb7801378a011eaf14978560492af15d8b6904d15e96c789b4f62d260a145781c51581378ac828491e8facde048d59c2acdef004b37a2ba5680048f3a2ca56b00ab3780123ae0eaf7beafcbde048debe4ca69b012af798eac9d 0x48d9e96d8c9b87289e003abde86e8d2013567a575eda412467a0d1ebbe1ca37b5b22a6c1378ae93a9ef64ca59b048deb434568b41c8d150713264a8d1a52a346804d1eb20c147a0d1eb3c13abde5ba2af53b78594e5e15a3facde832848c012ace81d0496073125 0x83046ae3ca59b8770de034567c04de2bc34567b8edd158345abc115e2b84568bc8ee91e4134ace93295e04578ac9329e2d4d7b590d15a6a3ca47905e2f7823cdef0048fbe7fa8bc8fa9ef58faebd5b9eb3401357a004f37a1732454f6b1e23ca49b63eb27a3ca56b 0x8de2f20a312708eaf7a2ca37b0048e292b38568b295a023acde6bf3af478bdef5fab2356fbcde0d1ef78013ace004d339173425004deb03457af5bdeaf10712459fea3344567af45cd1596fcdbe872891c0247ac571ea2c04578a5b9eaf00378af8f2915a173456) (l 0x8ee959c01adef571e9a01568bc04d22f01345670d16b381358bc5fab2f63b756886e8de20712450d1f3783457bc051ebbe07124605eb378134aef93295ee0c13ab536b1e41247ae8f11e295b8a69115e2f20a14784ad21661a32480048f3e3fa7bc0049ebc0123bc 0x93295a24ecabd0051eb001457a83284dc34adef45cd0980134ac0d15eb0347ade4f5f1156e8d9b8f2922c0137af004deba3da78c1159ef21732564f6b1ee1a35678f712ad7ead9b861c9193d7c4685cc9184567ad539f5a56ebc9d4f5f1623ca69b8728d62187235 0x8f715e04568ac8f11e2c14cdef04def393d8b59048e2f20c312400b37be3fabde832849e2dc378004ab3c012acd0048eb62ca3788b28e2e2c378b8faa2f62ca36b8ffab363ecabd0d2f7bd5dac6902af7be1ca2790d2337a3ea8cd8fa9ef01247bc5bf3af63ea78c 0x8d9e81247af57af275197835861cd580378ac4f5f1593b5849861cd194b6859005e2f0124acd048eb352b78460492b393b7846048eb38178bce9faa6f401abcf006af3a1ba358122f7bc247abc8770ded6d7c9b04eaf3c13abce8a8d16107132404d2b343479bc 0x1159eb80147af004d1e8013cef6bf36f823adef049e2b23dc47a4ace9240137bc8ae91a55e7d698f6915a1a32475feb6fa3da78b0de337a4dc5784ad1d661a34788f691b0013adf877091c01467a0052af0034acd92e95e4034abc115a2be07135600d62f23ca457 0x4b4f1580127ae4f5e1262da5684588d140124bc8a8d5a12c486b4ad296034acef4f5ed163ea58c8f2916c12acde0de2f795d7a684b62d253dac498328ded3dac46048ebbe3ea47846d209a1ca24853a31b54dac6963eba763c457a01337be3c447a85d09140134cd 0x41cd0964da79b87291e4134acf115e2be4dc7ab8e915a4458bde4a8d160134cde052af78137abc636f26c137bde04e2f783478ae0d1e2be2a34788fb12b64da569575e1a423acef8f6d1e10734124b531e0012cef82e848d2d3b6812af7be0ca3784b4f1a22ca78b 0x8728d6d5e8c9d8728e2e1ca36b8ee91a40378ae57631a61ca58b4f5f1a13b6849830c5e21ca34b536316d1978340491eb58ead9b5362da60712368a8d19d3d7b59008eaf23c856b4acdd1a0a137887711e61dc3ab8edd1641578ac051e6f0479bde82848e03458bc) (l 0x49e2be1dc2788ae915e3da468464d8923ca567004d9e94dac59870d2ad1a347887712ae1a3568830c4e907145687711e21ba24800d1eb003457a00d159e3ca57b4acd1a4014aef8284d1c024abc0091eb802478a115eb34457acf115eb3a0c117b86dcd213d6b59 0x9329a2d3dac565f6b2692a3457004d2294dbc6993715e91735268f11eac0134bc1159eb107125611eb37802457a828c51e0ca1478a9159e3c44ab8a8d59e1a32675b9ea6e3da5680d15eb61c347a861c9161ca4578728aad29584687709621dc457049159e1ba237 0x8f3be17323557ef3795e8c6d8b291623ca58b8fa96f52b354982904d53d7b5604aaf78378bce4b5ed261ca27b8728a2c1278bc4b5e1254d7b694b52d661ca24b8fa92f54d8b565362d664ca56b4ace9652d7b59870c9ec347bce5ba32f51b372663f3a74124aef 0x82e8de20871258329e2eafecde0de37bd2d7c565be337a3fa78c4b0e95a2ea56c08de33a2ea378535e1653d6b498b8def22e37bd8fb2b363ca4694b0e1ad3d7b498ba9ef51b27464ace9212b475600de2f0034ace418d04a3ca5784b129ad2b48560495eb23ec78d 0x11e737a1c357883055ea1a435804d1e2a1c437b115aaf20a156704d1ef21c337a4284d1e18325682849225ea68c8b2962d5dab688ff2f792d3b78468915d2d4b788bb1e362dc78b8ff2b78012def004b37d2b3a580048d692d7b588ae8d620ca27b0aaf7bd2c3a68 0x4ede1597eac9d04e3378357ace93a95f50d57ac82855e04568de04d22bd0a2337571e99c137cde4284d5e1c337b8304d293dbc474288d610a23784288d5c12458a0d1e6f50723564288d1c148bde8284d212b38494ace11a0a12378710de0134ade051e6f60a1257 0x53af2754d8c9b8728d221ca3478729a2e0ca3ab830cead3e7d698770da21dc23763ef279071426012b37a1c44ab8769e3013568a81c48d61ca35687295ae1ca56805e337a1dc358008eb341378cd9b9e6f434567e04de338023ace4f6ada14dab5986e91e54dab69 0x83285ae1b635886e91640479bd011e6f00178af465e11404567b01159e804567c41c51151968478770d1c017def63ef67a0ca17b005ef7d06134546de15a0c137800def3905132486dcd58017bde4184c928ea9bd048def61da36c5bb366d2c364b4f5f16401acdf) (l 0x86cd1a20ca13b86e8d180347af00d1eba0a134581c4d1402479a86e89a20a437887295e012578a86909a21dc34846da0d12b3459535f1640247af0091eb61a424700de2b50c137a00d2b78137acf04deb361a425846de09919782500d5a300178cd575f22c123acf 0x4f5f1ad2b364982e91a15d7c680d5a2be1a34674ada1261ca2684f5f1a61ba2398770aad0a14674b1196d093425004deb61ca47846cdca24b75680d1a2f12b375987711ee3ba48942851a51c34780deb3798fadbe5fab630124ade9369a6d3d7c480492b3d4dac68 0x93715ed2b576983104d445cdef8a915a61c327a4ade9662a4568868c9a24dc568830c92a4dc79b93f2b7a4dc78a004d33e3da45800eb7be0ba2490052b7837adef93eb3780134af83284d17dac8a8fb1e2e3ed47a008f7bc013cdf8b4d1ea3da56c8f71e2d3dac58 0x4aaf001278a00499e8012567004922801247a004919c0124570048d9e4ea68c535e1a4456ade8fa91b14b785693fab340134ef46ce09a3e48bd8f91e2a0a413893aa2f40134ae8ed15a0378acd471196d0934158f1d26e1da27c00d19ea3ca68b0052b3402467a 0x45c8d150a1267226f7bc569bde11eb3bc45acde116af78457ade115eaf034abcf0d2af38345aef0d15eb82567af0959eb82567ad091eb382467ae0919eb02457af0915eb024567a08eaf382378af08de2b82378ac04959e81245ac011e2b003478a008de280147ae 0x8b0d2ae2c347a8ae95a62a357887711ea1c247a868c9e21a3245868919e1a245785d095a17245683091ea0a3148828915e0a214781d049a07312681c91596e78bd5b9e2754dbc594ad21a52b47694ace9a52a3478468959d1a24674688d1d17245645c8d59172346 0x8fa95b21ba2464f5ed193d7b4886e891c1abdef4f6ad1a4ea69d8fa9a3116342587289194d6c5946cd0a16e7a8c46ce8992c3a6946d1c9a4c856b0d1e33a8fa9dea3aa7364dc579932959e3ec47a8f292ae3ca47a8f2919e3c747a8ee919e2dc47a8b2915e2c35ab 0x97a9a7412acef870caad2d34694b6ada63a7457428495e1ca25b4b56d255dbc6982e85e13dab564b1592e8ea9bc424d48c1278ef8b2926c2467af00d59ea1c328b868c9e61a3237049e2b906124587289ad2d6b490d15af20a31374ede1161ba249049e338345ade) (l 0x959ea2b45674ad29592c4a685ba2b360a33780122f7a4ba578828c4992b4a6800d2bbc03acdf8b8d5e8489def091eb3e4ec7ab63aae760a31358a8d5a4123ade8f715a0023cde870c92a4ca57967eb378023acf4f6ad143578bc936d5e64b856963eb274145aef 0x4ab78256ade5be3b352c38568fe9e3a3ea56863f3af63fa7ce5b9f2752c379b4ace1a63ea78d8a1d1592b7839579b2760a24565bdeb3a2c347b571e1ae0a31574ade1590623140051e292734458fa9f352c3748828919c3467ae932a26e3ea48d93a96740124ae 0x8acd59c034acf536b1ec278bce8b28d5a0a21454148c511b2a468688de20a213846ce118238bde8708e2e0a21378ff91ea2e347a5bdeb34247aef46ca11a2e38bd8b8d22a0a31454688d162ca47b8b8eb35072415828c9220a3128828c4961ca49b46cdd262ba379 0x8bb4dea1d237a4188d160ba23822737bd2c3a6b008e2bc38bdef4b6b1592dab568ae919e2d735883284953d7c4982e8d255e7acd1e337be0ba4798ae915a7fa8be8ad91612d7c6b4b5f1622ca3688b695b18fcdbe8fe9f358ecd9b8b2959c012adf00ab7bd3dac79 0x8b70eac0124ac8acd5a23cb47a4ace9e22ec47a8ae8de22ecabd8f711651c234709e2f783478bd870d5e92d3a7845c8c962a75688bb5e2e1d247a0d1a6f12b3a560d22b3d2d3a568ff11e92d4c680048f34047acd8bb0de91c23670d15ab11c234545c91162c337a 0x575eda22ea68c4f6b2262ea58d4f5612402abde08de3793d8b469729a2e2ea5bd4f56d222ca35b576f1a23fc4ab63eaf7a3cb4ab00eaf3d07231408ef7bc23abcf8b28ead1b23694b4ed6003bdef536f1e04569be9371e2d2d3c580d16b3e3dc4574308d5c02357a 0x11eaf3837abde4ade9a22c37ab4689da19fbcde11eafbc47abcf11e2f790735128290d6003abce0d1e3792b4a57 0) z z z) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x15a045a79bd3479679d57ab13781357037a89ac235634ab7abc1abc8acd2457acef014568bd014a045747ac678b4abc013578bc3abc137a01230124014734ac0134013701ac3478345625692357378b378a4789247a78bd567937898bcd78afacde8bde234767ab4569237abcde9bde9bcd013a234578ac347a567a57893457 0x17a679c037c78ab1acd13ac02349acd134723ab124557bd67de59bd345a6acdabcd24590abc56de68be37ac68ce0347134a678a035a147a78ad378c347b79bc58ab37bc23ac237849bd67bd3acd4abd123a2349012a78cd67be478b035758bd047acdef68cd3578013c37ab03451457015703ac178a8abd68ab12572456034a 0x1348023789ad79ad17ac135801560456045c13680146013617bd2367056c7ade1abd04ac056907ac7abd678d014c578b58bc058b14784acd568a38ab0467047c257a02acabde23cd23ae278b12672478123c469d5689348a2346123478ae4679457cbcef58de59be347c68de47bc0247578a0125034c146848bd015c79ac1237 0x28bd03ab9abdabcf8abe38af27cd25cd1235145937af12ac2acd027a13672458248a125a245a69bc1269369d369b37ae14679cde0478478c256a5abc246757de35ac34cd569b23598cef345856bd56ad348b368bbcdf4568124789de367a2abc2789237c2479134c8ade567b023a6bde357c236969bd468b7acd12481345468d 0x258a3acf1689234abdef256823581456258b 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x457a, 0x467a, 0x478a, 0x489a, 0x6789, 0x679b, 0x789a, 0x89ab, 0x69ab]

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
  bindOpt (addLit s (tri 4 7 10) false) fun s =>
  bindOpt (addLit s (tri 6 9 11) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 9 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0x14a 0x1a4 0x212 0x296 0x332 0x66 0x68 0x6a) (l 0x6c 0x6e 0x70 0xe1 0xef 0x1b9 0x23c 0x138) (l 0x148 0x132 0x10e 0x1a2 0x146 0x10520441145280e 0x1227c030a2444a98be022 0x5b5aee3c52c61) (l 0x200847c7902910a8e51b83d08e098bea22 0x10dd1230528e423a23 0x2da383870a852c61 0x41e428c14238 0xa318e04d1c85b 0x20a308e04d1c8a5084e3d12193 0x4050e355e8d3 0x86e851847026109c7a25) (l 0x2381371ee31110d3 0x4dc7a240be18c53c61 0xa02c3c8238200263742121171e891c6222 0x41460a1c7a0126f185c40d3 0x3c803853 0x107c08c4991107b0b20ed5eb8d 0x98dd52adcd112d6 0x1427c7905a032e355e861) (l 0x80200a02c120791ba 0x12010791bb1460a4230d3 0x2376854291eb0b614493059448e315db8f 0x108f82908e23dc6a38 0x215250e31c7a22 0x8542d9283e070407b8c 0x20a30508e5c68d3 0x41468e40c993) (l 0x1c908e04dc60d3 0x146ec098dd718a540c85f0c6e3d6b224 0x828c0ca25 0x90903c8dd8a2 0x1004014058240f2 0x208d3506b04da38 0x1004090e34148a342c6a0d6046 0x90083cdc68291466ec23238) (l 0x24020291461191c8d3 0x900818cda0ec35826cd4238 0x1201079b8d0522884da38 0xe34632222f8a5462b72 0x120104f8f371a0a451046 0x83cc7fb8d08e04c51a38 0x200a1e6e34140a3 0x3cdc68c702625cd7085358114be238)) (n (l 0x100401412079b8d 0x7c8fb582e3e309ad 0x1201079b8c05226c51a38 0x718299fd200 0x21e6e302d85204e1442ca245767ad0bb8f 0x40100b0f37180a4230a3 0x90083cdc60291366b0be238 0x40100b0481e6e3014846) (l 0x20f37180a051a38 0x10171811c098d3 0x10050161e6e30140a3 0x1c60c74442915ead6 0xc702688852192 0x100401405824028 0x20080280b048 0x248f312631cb481301ee306905b206888523427f021500a39) (l 0x923cc0980f206889a10d23262155e239 0x40100b0491e60a5c60a3 0x12010798297182891c847 0x493680a5c622268480423013 0x121247988971814d112a67f08051c84617ae3c69128 0x247ea24136b4822abf 0x40100b0493683cc14b8c 0x20081247c8f3052e351c8a3) (l 0x80a5c6a39144889a1047 0x480409e144da0f3052e351c0a3 0x800805016 0x401005028 0x2008029c6047 0x903e1247982971811829a0117a3411c928 0x40100538c 0x401005047) (l 0x4010050a3 0x80200a 0x201308ee305184203688cdd8a6 0x8b8c1ba41555460 0x1009b8c1e628c6ea95444415fd0190c617e30b8f 0x71887494222 0x40101438c 0x4011c68a388a8591b8d208a18cc0048) (l 0x802c238c771a28c290f388a8591b849 0x1004 0xae30050c701e888798a371e3482d928 0xf371eb5a30ac5 0x718e3dfd200 0x38c02411c6380f4443cc2c8a43586b9c7ad6 0x38c18e03d1104954cfe0520d24022155db8f3507a8f6128 0x2d2434a804cabf) (l 0x12e300904718e03d110f30a61247caa6684fe0521ac4026b842b8f 0xaa987da010746781e9fe6ab111acb8a 0x57180282381644629491b8f 0x4e3005028 0x4e300538f4443cc692d6 0x38c14c858268a1 0x138c052e3d1121654c2894f047 0x718e3d112a6092fe0f503d5a426c1380f) (l 0x27180a5c7a221e634c128a3 0x2718029c7a22 0x9c600a 0x12d620aa546905a 0x44a4690fa 0x138c71e888142d6 0x2b8f42841630813 0x43480905a)) (n (l 0x2718e3d11028 0x4e31c7a22 0x25ac29451a951a41163085a 0x2718e3c238d2 0x9c638f 0x9c6222 0x138c 0x24443481005a) (l 0x12240b63ed008a5 0x14238c708aaf81d0fb402d10520a3438e250d09b 0x14142be0743edfc2016887845221a144e24ff192 0x12221a40a2302d6 0x4002 0x2401835 0xc1380f 0xc1d80f) (l 0xc2c80f 0xc4180f 0xc2181b 0xc9482f 0xc5084d 0xcd58f7 0x1451851 0x14d68fb) (l 0x2c93825 0x2d11857 0x2da1857 0x1c51853 0x49c14811 0x16c52811 0x414089af 0x5104e) (l 0x28c27a25 0x52054 0x2942aa25 0x7f055 0xda855 0x4d03e 0x5305c 0x10a1a7) (l 0x7808 0x980e 0x14008 0x1e008 0x2d008 0x5e008 0x2451853 0x24d68fd) (l 0x3c93827 0x3d0f827 0x3c9483b 0x3c2c8a5 0x3d11859 0x3c2cb43 0x3c2cbf9 0x4a40d843) (l 0x4a02e 0x5004c 0x51050 0x2b025 0x52056 0x116c2bb43 0x4d040 0x5305e)) (n (l 0x13021 0x14021 0x14027 0x23028 0x63028 0x1e03b 0x6803c 0x13203c) (l 0x2c053 0x2d053 0x5205a 0x6e05a 0xbf05a 0x75084 0xc6084 0x5e0bb) (l 0xd7104 0x10e104 0x51052 0x89451853 0x28da2853 0xfec51853 0x6b5ba8fd 0x4a413847) (l 0x2c027 0x88c13927 0x49c13bf9 0x88c1d929 0x4a41db43 0x4c03a 0x52058 0x90059) (l 0x90103 0xda859 0x88c2cb73 0x4a421aa7 0x4a421b43 0x4a421bf9 0x4d042 0x53060) (l 0x11a16e 0x738d8 0x10c1ab 0x11c94829 0x34c14847 0x2d029 0x31029 0x3105b) (l 0x53829 0x88c14927 0x49c14b43 0x49c14bf9 0x82029 0x86105 0xd8829 0xa5b9a1f) (l 0xa62db3f 0x2942da25 0x16c52b45 0x16c52bfb 0x8205b 0x9105b 0x91105 0xda85b)) (n (l 0x88c2dad7 0x88c2db73 0x88c2dc29 0x16dc5aa7 0x16e2db43 0x98105 0x414d7b75 0x414d7c2b) (l 0x94922 0x748a2 0x910a3 0x10d1ad 0x88c23929 0x11c94bf9 0x4d046 0x8ec238d3) (l 0x11c69abf 0x1128a7 0x1fd8a7 0x8e453993 0xda927 0x88d6b927 0x88db9927 0xe2c93aa7) (l 0xe35609b1 0xe3d6ba1f 0x6e8d0 0x11a172 0x758a4 0x758dc 0x1119ec 0x111a1c) (l 0xe3d11ad7 0x88e2fb73 0x11c18c 0x11d19c 0x10e1af 0x6f8d2 0x9391a 0x94926) (l 0x6989a 0x768d2 0xe3469abf 0x11a174 0x768a6 0x930a7 0x11b180 0x11c18e) (l 0x11d19e 0xc9183 0x15e192 0x1ac192 0x1002d2 0x1c3284 0x16a210 0x14a293) (l 0x1c4294 0x11b182 0xc8936 0x160136 0x11c190 0x1c7234 0xda992 0x112a22)) (n (l 0x1a2b42 0x1fdbf8 0x113a22 0x11ba10 0x15da94 0x1111b5 0xe3630abf 0x1c4b86) (l 0x1602bd 0x1c62c0 0x15ea38 0x169abc 0x1c7238 0x222238 0x15fa3a 0x16aa3a) (l 0x16aabe 0x1c723a 0x22223a 0x16bac0 0x1c6375 0x1c738d 0x23038e 0x826023) (l 0x82603f 0x8948f6 0x2029025 0x2029039 0x2029041 0x10407058 0x7817862 0x202b8fc) (l 0x4a407102 0x4a48501a 0x2d043 0x41030927 0x94904 0x25482137 0x820cd 0x820a1) (l 0x6b07e0cd 0x160bf0cd 0x630410cd 0xa4510c7 0x2886883d 0x34c238a4 0x290c90d1 0x31d48a30) (l 0x34c53192 0x6d069926 0x11da00 0x8891d928 0xa98942bf 0x7c15fad0 0xe2549b20 0xe355cb20) (l 0xa09c335b 0x8896b2bf 0x8916b2bf 0x891b9389 0xe25ba238 0xd122d43f 0x10fdb745e 0x11c1184a)) (n (l 0xc1784e 0xc17854 0x2c2b8f4 0x49c118f4 0x2c408f8 0x88c2a9ba 0x88c2a9bc 0x11c1284c) (l 0x1400d843 0x1580d843 0x94938f6 0x4a41c8f6 0x3c7d027 0x3c2c8fa 0x3c7d083 0x1347d0a1) (l 0x49c7d025 0x2947d057 0x15d119be 0x15d622a7 0x11c29027 0x49c7e027 0x4a47e03b 0x1647e0a5) (l 0x4a47e043 0x3f0308a7 0x4a421902 0x6a813981 0x6a86883b 0x34cd5043 0x88c2c9c4 0x40cd79c4) (l 0x710859b1 0x9d0c1ef 0x16553ac6 0x18c820a7 0xa4d6181 0x6b01e983 0x6b06883d 0x114d6183) (l 0x34cd6045 0x88c2d9cc 0x414d79cc 0x28d129cc 0x48cda9cc 0x88c2d9ea 0xa50d1ef 0x8681e9f1) (l 0x88c2da1a 0x414d7a1a 0x16d53ac8 0x16da1b64 0x11cd7183 0x34c239ae 0x11d0e1f1 0x871008a7) (l 0x8711b981 0x87068a3b 0xb2853a85 0xa546faca 0x49d652a7 0x8ec69a1e 0xe35a12bf 0xe3da22d5)) (n (l 0x1185fd389 0x48902285b5ae8dc5285825067e228fb 0x12221a40a2300a5 0x38d18f1811b97e434ce8c98a3 0x244434814460 0x488869028 0x557c3ec230456880ec5d9e34342822f192 0x244434a302d6) (l 0x4888692d701e4a10d0fb 0x244434a3000f 0x891c601764a149a1a42c1dcc9a39 0x488869460 0x24443489400f 0x1234831a1a35826cc98a3 0x71a88a308463581153a428 0x9110d2) (l 0x488894047 0x1a60a5a12bc35886a30026 0x34c0da168c02ed5b388 0x911128 0x488a30047 0x488a3000f 0xf7684fe0c9abc11a09d33a1a474e0db9a39 0x34da10253dd115c4a93) (l 0x911460 0x1222 0x10d208aa555ea24 0x21a41614aabd 0x10d208aa549b85a 0x86900f 0x4348ce992 0xa300d2) (l 0x21a64a082927 0x21a606c94105 0x111929 0x434d4980f 0x86980e 0x1460 0x2 0xd20c649c7c05a) (l 0x34841127250e34812e405c870c601a 0x49c0801b 0x1a418c93ad788a8ddc685a 0x3491146001e49d53128 0x11246008e29494b8c 0x6922404ca4c93905050e34cf85a 0xd244809893905050e355f05a 0x1a488a3000f) (l 0xd244518093b8c 0x3480705a 0x389381b 0xa53588682602907aae063047 0x23012371a67d1b8a4106868bf028 0x1c7ad70ae31823a350a60e4b88a3 0x262e3421a372ea0941ca18670a3d9d192 0xd244518093928) (l 0x23005b71a10c7e82e57c86841828 0x349c78632464c5c68431fa86823009 0x38f262e3421b421fa8682302546e3dc7a83917a14c3ea8f 0x1a488a30127 0x1a488a30042 0x6d02d9261f8148c9808 0x1a488a3021b 0x3b0d60473260a4298a3)))
open T8 in private def ml1 : T8 := (n (n (l 0x3b11146001c16c942d746e10d0d047 0x349c785b251115c684343416423009 0x71e48d6ba390a23a03e98b 0x34911460 0x1124610c6aed0d97f38204453b8f 0x71818d0d0a7 0xd2444e309380f 0xd2444e3093a1b) (l 0x6922271849cc92d6 0x9199243067500853 0x1185530f71ead5cce29d 0xd2444e3093992 0x10cc9a14430e0968046 0x2221164a10a218010b41c302708eae4ff825 0x1a4889c6127 0x1a4e305319d43064813808) (l 0x1a5185c612814c1856b99d33ee3c91992 0xda46124ce3d0a21832648421846 0x3491138c 0x1a488893992 0x1a488893808 0x34911127 0x34911192 0x69222) (l 0x9419217a48d6b4610a6164dfb8e 0x11185b8c2e3c51853 0x348c9008 0x348da2d7 0x2230128955385b 0x348c938e 0x16b38f8c216e141eb1f8b28218a5 0x348c9461) (l 0x348c92bf 0x69192 0xd28c216c0438e 0x6905a 0x69461 0x6938c 0x69008 0x69059) (l 0xd2 0x9a 0x134 0xe3111192 0x88814b8e 0x71888a30808 0x11138e 0x1c6222) (l 0x111829 0x4471849bacb 0x38c 0x38e 0x2ab 0x230992 0x23085b242ad007a85 0xda461) (l 0x4440a404386 0x111123052021b98d00fa14474239 0x11112305202142ac1 0x2222460a404285 0x11105b 0x2d192 0x111239 0x222)) (n (l 0x129 0x29 0x46 0x8 0x23b 0x1ae 0x461 0x5b) (l 0x127 0xa7 0x1b4 0x2c1 0x8a 0x292 0 0) z z z z z z) z z z z z z)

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

open T8 in private def ad0 : T8 := (n (n (l 0xb0f212c82818c098620740841c8aa152194320018140e129a3c2504aa8307809474890cc606c250300a6128a43e88a8312cd5f828a70c233c0786204cf009268c24100904a19c00ae60042740c2b00c0a0e614b80003879628024238e781101c1dc178000863340395a14c294468762b224610f9d412b078098143a01005c738 0xc471db0d2114340542830a86701c7682984eaeb15e21224069021938bb27542a015210045f6014ca8054eb9916533ac026d1076574838560001980583b1561369baeb81ecea82a0f4750ad84d257061ab4560450881328a86359540c8d03a41dc1504c2ad84ba2a84c052150558dd619f4c0b3c1acfad8344d7314c960603c84 0xacebccb58061208048f004a160188463cac409884e101aa156ac01801c855245bd221c0000b803874020152954053eaf19372b02814383c0cc0272a114eb2afbe1a86a0452164282990f029500c681fa200008c332911a651aae0ae0f62b05685402a778289004d21dcee850a2811a80bfd3304b85ec64faaf8140f277027934 0xe01d84349e40d4134f19df06258a2203a21e5462920b8df0e0142cc6990d164350348d7002130a241f1049b8bed1a662110cd00a4832494483418543386b068f40ba4dac0642c984530ab04dfc22e619498cd0ee10c048232b20bc0000e01004692122224680c4861b9a4657162058110582300612080840904a01015e8ae456 0x839a3c2cc0002007011b6ce4d544184909108c5660f0d82a0348a8b29641d2d1e1f40404b1433c8aa1501282c9486632242c06d007022fb18102530607d6c1f4c44c767061d0f85880803b0421d00701d222028018281021b11e440250b41b279414b42b1ccf2000e22e00e386117b67a17e0021f12b46fc13078d800a055820 0x8ad2b815020c2a19c3585307641ce0c7641cec8540f21507211c320000960503f0392cc44c23951aa400b8de2407300063243540b001801c07801d9c0b86d07411c3216604816a91072d105cf300c0e28f0d80a8b18a82ca5900800c1b0420717d133e0100e823ce0c420ec0e88df96692403816b07801826050521dc470111d 0x3441c829101317011781400c26178bc8185e2c42998a4144382ed34c5905d2130690b94d70d3a96612e13469984c38d525bab487f22ff5888649f88441c530c8b960826ee9ae6221c5f00e959642ad9a24c18824ac8170463b58000400e023490911c2340620402b8b102c16c833b407134d2374ca62406906a3ce1e42e0e83d 0x92605062d93110018c41596a0885845a84d21e04512883a66e37ec6f97d9824322e432c114c622e1b801c32000093b1f4611a40c0d2411828bd5fa06c005022700c5add311009f8ec328130e2aef820f08903938a181a48578460b32883c0982107211c3280a22200c1401b11e440250b41b279414b42b6c80070c0e366da09) (l 0xfd817ca2e2e42c1ad62a0222541a96b22c0200083c04c0a0d0188100a30cc03088080327c0201d0b11c18841d81d01c03c00c0a7ac1587c15e386c40a8361632c8594540100181186e81802e1b0150352d85ac8a813f8c6d80130282d67d6347820078c988800c062e05b80a0da7a82f57a44a0b60522d0e4e281182cc3a10c0 0xd40d41829020d409811749964e2d6032424f201b0cc04560540041a8ab2b62d88a8190c61540a84c15c7505604510215035bc1ad835cc060f008c2200c5d05fa087ee02986f0592de005740440096e086126647f66598f42c9191002588c0582dc3342181112a074070a501e026050431a3c12162da15c3b03406204028c3300 0x84a0001940983b16824009fc602857818e9b31709119e18c80e168315188bda62659002124ca2f01a813022c762408a0af08c1663920b26113c44050030522d0880e003806c000301b317007092d5032f62e1837c74dfacdc71103183c143c130cc0a00615649827e180c34612150352d85ac8b0bb21c028598d31ae434268 0xb6c4811c303578460c21164c44006052ce1b40b86e074324023a68e0734a0dd02e1186f8410600138d1318c1e006098140b9e62180002b00b0cc2082c9711007bc2b0012dc33421849886647c6c008d00804c1301469716330047153f0cd348c13ee053218091420100046848807032160386d598c7000316e02888029036070 0x4fe04783453782d068208811dcc000b50121581d02c0023a667a33902453066a5f0357720cc44317a214e65a8e0e37c502cc7a0042d82c2300442180e03a294078098d1e011a0310321010346b82b10ca3418b102c4059d8048140cc0332905c088df0e3041160ea1851307801826050f8192a3a1683200114864244b04ec749 0xb9bd6df2d81c71617622656000208ba001012432360051bf1a04c12e2c66008e7c454fc334d2308867dc0a76198582000ac02c3300b0740b010ec22b05a8b9351134f18192d2e9ee5b0616504733504d3ba1a68022d5eb94cc5340bf4e936b0192d2e3782403619a4982151be05c8a9670c647c1583190835b062a11318c931 0xfc812975236086560002082e1772ec01020cde5f30dd46e236d0041f1f21c6fba019ba91b022430120043a800068058288a46d86338adc2065ba70184b16b288a46d8e0038000d0ba66e3c04da46ca357c5c430060dd0c605c50d60227120dcf46dc440c6dc050f8d0911b401c04c331881400c0269649b0b82cd746b2355478 0x580229140cae38de193b08d6b111bf188100a34181604219806098142d17317c0e8bc9202f00fc021f80ba1bc00939178002ee1bc1f1312cc0047407011a541b1f71430205d3ec0240082f0000682411a00e0585888306204028c3300e326f3ea1a5b801c171c9b882c88878c030281a2ee1582c8823e85c437d200f790d633f) (l 0x6e599cebf800c5b80a05206c0e0010800001703000e127c96117fec328bc1b30981161d2933993263b3f45e8110f1806050ba0049180711a01038cea1e5133951c8a3c1c6be03783892e8370112440f45f811dcc2d800083fc839c841e8010b60b08c01103a0385285d0e1470216004072d4c106015d01102304c7010c6871f0 0x49085812c5f0129318080889503a0385297b240568010230ed4030687fe9f800200041891926ee9048d01881004328cae0583b01146fc930c8261981400c13f7ebdcd22d320f5c26f19640e4246a1d8a2a226090040000d04823401c2c8b60eb46d1bc5bc3707c174047e90ea43c0e94030dc2dc3a1028368b60520040004992 0x91b664a1e68ac05c3c95a4f14012e6b3c11de801489945624c1034b8b18c5df88506008e2a7e1b2669a46813cb8ae29891e002fe02a2d41dc9c60041a8032e23000e2340805195c0b0f93b0012c83d3fe464be880082d2c460be0250040745295a3fa4902c8c01bc5a76f04a00878a98bd9d9c7048eda0d0e5802225408ffc0b 0x6e20440a1fe568d3c2db36e0da00e1180eb22bace7304dc87e7f1dc6090cc0300800238699fa86a3842e79c3f11f6ad3e99bc5c9f49c5784b8abeeb3e51f08f747b212b14e737207aa4c81d759fe7f1dc6015d81a323bb0010005fc559117d96b1f55f459e8afe0d45d8d1248d0010100981a530146971638506008e2a7e19a6 0x3108660186403f92420f8008418e63d0b60b00e9810222e808c02b92c0340a2311a21010328d0615c0b0c940d607498a444b4094a6e2d164db3c9de871022232c8c1158a1e099cd32075d6609b90fcfe3b8c321980611f4b20de027080ac00041004418001781a16205841851866019feaf27f26c816068126e26f3ea3045c72 0x9604a0080e9810b00444a811a0a8043463c1ca038900113fc0b42c09604a00898d2a0740712130201ee010060004c9599268310451963102014649b8877b2f815c0b1319080412110cc0314fe609fc6e42e39cc6231209184c81d645759fe6957f1dc7398a442091895c0b039b503511a36607132075d6609b90fcd2afe3b8e7 0xce711148db0a6008a9980aa0107310c0a700049b846f5f1330a00129e41d080005402200d6c71d6d2032e9a14bdac43dce435cc63443fd3a4dac0640255d22878a63c7be711884d00e60000256e8170287708585e0023a6290a640452710fbc2129ba05c0a08421d083ad8ca65e5064c184005b826b99641e9ff2325f4400416 0x37805134156ae1e33d1e815a1140c801600a812ac3449001b0b801238caa00291358c45e2044506858a2097621e9ce646040830082f000126ffd64c22281b8408509ac631603a01921c9cc21a90c4a9c85f86c99a7f9691e1826809e0c23851c3873eacf42169c43c78609a0242339e08c28e1c209d7f178308a4984cbc1002a) (l 0xa2b845d1e8c39d10a809031266343816be8495a85c26012000106a1860033324dc440868838c6690a6267d10c87a002c0d50255863c3ae6498a1e1114e2304ddf31cacc02902802d6a2b60521e8fd08b278df38700a16622a8d22289ae0149660285b0290f42d02982938649cd42f04426f98a444267995a86b032032b48878e 0x1cfd261800cce4e26894aa4060f0475646010b30008183808d1c48da03d03c03901a91a48ca02801dfc1a8bb292341820202013070a6084ca30212c603a01939890bb40a9a30804534d582b806b3d1870a87442a016a132b2d4002c886c46870c90f15654721804130d09a0046a001284cecc0b50c8062854261852b384002c8 0xe9f310d52f1662874093252b95092a46b941296363ee17050c0802c20c02b817e025ce174c8d244400021e6111f0a9a602604117c246aec0689480829403612245c1431f8040161066f05e002a0024a3042f890a4816242485501271ae08497810d534c039a384a0e985c76b47d23c8f2cb8010030c1b9cbf00b024024a41804 0x23121809698d12c43079068dfa568721e25ac03d97810c4447c5a9c02da549aa0dc40e583a820b86e90931a1dc6f9389a050f0cd22c02c7aec312b1e3d107b8c01d8a6f99252940ba3d87903c4ac20c2a19c1c80a27480ffa50816409284f1841818c620aa0a867014409a0491f804512c0a0311d0391521947480ffd863c7a4 0x1d0ef29816354c6e206316e1f8669c8732262262b7322b50b78d23c892a31426c26b9801b0822c8411018c8961260001ac4a12f072680155418543385c0081241519000c1043300b17c63c3f9cc8773898218a6c190010f3928c10be6242112d092125a5e828108c710185021008a80e7297268c5270614b892896a6085f2724 0x20fa5e84225a0503682201e4090700b02cb1583701d46e1d81f44d51042201c2f05100c0a004432ab1c8641d21ac00ae66991c960000d6036ae90730a84d2831307901752b02a4b04d11785a9f1838de0b284e0c64818f162669d02649844c5cd007126c04ab5bac1b01b082145836804da0859122266034970032ae80c80001 0x2a0730301320950f4190010b60488234c432804498217c0606121071b0c1605e04350c626a6740222d4e9a09304caac3a014770370fa038078019c6500fc021290de0bc02963a0466e1033a818034272938410a01b6b172313753507e0104d900bb7688d05e000c98d9090366070130285d0205918f824a07322621843300f1 0x8bf0236ca7aaf20d89409e250c7e0101c0b562f00c500003ecb2c937048447c18536065032cc2045d0a390e02e644c478cec0e0030be31e168158611903713b49d24cb159298180903805e00024dc32c41d8166717002e00e045ec9a68110287e47360021e6210cc4348bb0c6872ab078098141e3e333c80629ca8c409c01006) (l 0x5808bc1c046ef1524dc0081471bc1e066018c633409267d00e0479232e4a610a8481780026c1e649b9f4038b53813b18c2759526ae464d42706f06c010120418e65d026412a1e8010b66506085f0244420234a023701123a86938c5817810f533a19616a778c02a18c4308dc40cfa0447700e03a33c02377913f40413e51908 0x49c0d1c2c0c8891c0a3acc99c1d8020bcc2b42e14659b1454a22f88a1acc0390f30701185082c3bc3286426e295a8485a3a09cb9a0152c892a31466853bc6c3ac26b28b6105965a1806001907c0dc1f4630ee02943d00e0465b00025002b7121107b000f20b8aa0286641c02f14159818a0509883b0acc42c100e48e5c6e005c 0x758c63710313019930ea33e6202280609249c9d8892e0042630c167884c162c61428041391ca6a623b81203320c7304d5a261800ccc93758c46293cc68708b473903229694a4a4ac709c00bdce80f017a1b86161724b9a1854258c50283a590814079d0c5171b9898879d06300824831a1c8a2908bc2662308b4616a0b1175ce 0x2e8a821cc0c26c1e8010641e65b0582860c0620c637138015864a783b80e80e19e4f003811cec620499709a0a2e1022f470a7a40d72cb30c567884c384a6c702953b81214e4b716aef31780a280024e6c1e601926e3438260500399ae623189a0a0cce054248060b81e43050982c58c285008100489020d023e14d499a0c642 0x34606e80cd81681350d93464ad7334dcc2b8a7ac53d08047ab68c2d2e19c0a8019781aa88f33a8c22f10b9e81124ab48344aca5614b855d2ac9a3081d55409a3c87e0960780a0393442a4078015516800cc241c83a15efa8c33429e849e89a192a96b99a6e622320fa72f33304aa69524a8ad010908804462191833573506c01 0x86a314f421a6e62231a1e7a00412592d83d0d62ceb162cc9d02caa62c0edcd05914c00714784d89956b7583603610458d14581bb06d208268b22442c481a4b0a1909d631c98750070829408a0329b2b029e0bf3100a619208c00446511a1c020e01e4dc00c3941e01c4e8d100f0330f0afa80d5e4ad1e04e40b1c385a415d40e 0x79d03229c26822e685a0cc4e81b1902e48cc02ca003313a3203300b00c4fc158370263c827828012371e2b8a5c12d41e0b7a5b929c5b52eaf5d03c4b627888127c1a4220b5a688b5213049876881f5eb22859ecd6a75a506c9730e9347416390c869ba40221a661d04201400cd61109c0b506219168464072067d3978216b53b 0xe8c20c1203930298053d2780dc4d0bfa5f92fa97c4bda5e92f29784bbad41a70b20b42c122036490d30a47da60204a4cc00cfc15820a380bb21502020fd694011a60cc104131c6650cd282a00c306baa33041012c3050f06107cae23c86808022e370f4215308ac6d523e305d158c6371744ea33e1c5702fc08f132f01ea1088) (l 0x98401a01532ea0e76c690670d63a80d54a6b9a4608ed964caaa8b5b9361521943200f0330cc33e79d0072328a3236062b62b770c9a9b80500300c0367807010d81fb6493229904c7ab40a9aa6c7263531898b581b149894c4261d30c8b2cd334e9ac5314c53888216c2abf10a08e1805c0c2237010044525d25ad5a641eb60d5 0x669543649b14d826bd35c9ad420ad282a1000e82f1341ac4d5ab302f0002500701d1aa4661301603b0d4a6a134e9a64ad1581140f10646953489a341c26893429a04cfa6790689d812649af58e6398e689a26116096d9d599fa681705681d15886f160d7d9d271d609b38aaaeaac2308d33a0d9b419aa8ea358d63a0b6693329 0xe53d94fb52154fa53017d4084a88324019c11983e282805d71a1e03e1464056a7d290ca752b868bab989cb56d07a0729ca58e104434698e4a0a84c1c85981c74e3271560071106ea1205cb441d08f9fb1c34310d23849c14e026fd37c9bd59501d417a6f105ab9c7b43e02e1bb4dd2c607d1b95043243709b74db26d54b86d13 0xa18c900c3062420294425aa192194a3301463406140f53c07ca8c841544840307d5e4ba281408e9d0428076511908ab9214a9540155a20889e6125984351e9799a91cf4e720183ea828a29a90787a5381a810d39a8a27ffcfce482eb0509399c098aec50cac80219e5d60103942249b9d6ae190ea672a30a21297ea260d21f02 0xc02c158d1840f42050f34557e033e02a9c001d4463ac88209a9d54262751028aa3f8969d341a1d240bae9c1182d3504a4129092aea0949982b014d899ef180438598c0402c198c70105ce8047d0826968c027b1014937738010640c67628a4435d899aa672aa64038cea093c87c1301829f0a8d29faa60a90ea7e2984ad00065 0x71311556a700910a7ea984a61aa36a17a9fca5c13c00ca02abb09d742021991679c001d44b426a1982624f01d245dcb8386e0bec16d87e882198a1b0a22d0175d389d1b67d4025212509499969cfc158267870b318081ab3e55d6104057710b822ac960aa82c321cb81244f0032eac030013e971e104045592c155058643d640 0x508c8c7c4c0d50f52a9e8eaa00a23a930a0977d504198c81800e0b90ca1e806c248692820830068769291de43f011524dddd4ee2379ad1e32492701cf0307728a1e27234b3f88e0425004353395db4811a15da48503e2daa24024062af40366b0210eca66b4205f21376504904e5420d2cfe085d27e294010d4ed51dd5085349 0x86008b803c1ca00c3c54101a4ac4027735d4af5010481e3478afe419d80c6386928c4d45147c34030180e10214097b662428bca4d2986b96f121a811780418d1e540544252cc380f8a0a2845805a6250040045a3c293a6b82d0f2050427a7a805a84c6e1cb7560b35942f50a90ac0636232a6c3bd5e04a87926a4a2b1826d50a) (l 0x8753cc9d524dc121ba86521541149c514ebc01023262018145240a81a9b0a4ea8c2aa70c4000a3008e511d787b3219758047d511908abf2182ac00315a20889e61259847956a401154e1a831000283cb05098579118afb923941adb14f0f47b29566563208023ea2fab1590ae260945433cc3055502510d48b526d49370c84e8 0xaad90c60ae527d50e50c54635d79241ec43c18a0a88caed3d883fa8e0285760020cb9d97ad0d7fd17a9175b180402b00229a6482306610ca0a0da1b8af4a687d7a0241c05da990e50a8a4a8c004190319e6a618f9e19abd09e74f323a8072868718021b200c008090900d02b8b329debb18cc6152ed4c308bc3b505d44552354 0x8c98183797e219090ba28049e51886ca82ac90601af2d3128021f342134d45a2f47c9373e0c2839b7c5298048c83565006100c2d0c1980a01bdbe097a1b41c08e39b8a287a740514663240506d0dc55e8090703de8dac534a37c665dae85ee4fdf894af6a037cb40a48c87145142b460563e5a0ee19a804bc984b3190319e6a2 0x12947650e950951596587a0c000c10800b2834b3f82b2735128026a9eea4dab1828d512519d5ca020900c605643f0a03eaa646b478c12f601f47f070190e1ba8300c01a2463d8768040121202e8830f35e8a3403fc60367198caa770bf508bc234710a09009061836a1ca892a48a942a49b864a0524a4aa842be899ad0817c15 0x680301710b685a5658b484a1051bf1650b0b627128241f57e9120e023640f898c66140b5108854ad1800831825884a342c5ef212107daa70d48aa9f9428a844a332c482ffc9f528942261a52a1eaa18a10a8644d57e13ee9f648c3eccbe825082d2c0301914a050e00eecce7b0862a2ba0b142954081f0ce568946a93283ca01 0xe5289433510c0093c3fe89c0b885b4ff21682d2128252832af212c064181faa9c00ace4538952b51554123428080914a454394a2500846a2913d58a03db7f51c0e7b1fc493bbf681850b102dfb60fc5d0c8d50f837abc48454a950d515144217a874a01da9ad05d4061946cc060712ec5a2c9c090489400200a29c0059446007 0x2a19e010d145224284ea3729245354bd4435449768032a70018036a330120d2d658075627816513814b86e010f3da00ca9c00600da82466034a0e2d20d61ae16a7161346920fed7245c80543def20846650cfd4ef231e471274280ea6429a4a012c461102226280815d42751ad4a452954a752a5432972a22a2c284ca4114943 0x4544d76a658175018651b30181d0a69ae4582d164e0a001015d4285d0d44a552a14131d7e330421bbe730191aab92075a1c89408191d2a69a97ca01a9acb02a0836d16840be68484202a9c0a014aa54281586078c0893840686efa4880afc583690915d0d2e101f83202462bc647054cb269cd8508bce8539943c406037c662b) (l 0x13133e00290aa3aa4f052e7c3c400a42a8eae24a3504d76e4128aa6700f94a042136a4ea940a011f5473502d5055445cd5f04842a51a936a1d28caaa4b924a4829b8a6a2988a742a66a3e2864475459488240a1ca8f6a1111951559f0f111f546d6f250a8045254c547a50488aa8a29a4a6d2984a4411e50dd49850983ca8044 0xa58292aa3d2bc028542f51cd403381375205473510f8572916a8ca8c403b11ee0beab2233380c09ee09e850590003062cb9b11ee0e017d01eb4a1075357cdaebac47551bc1041682a502945e5610b0ef20a450a986a62a800a5e297aa8fa9eaa098cd355461453990323805e4ef13452b9446519940950b0502a3ca7a288402f 0x2a30a1094ab524d511f239492f26960f4d6b9b8a093c1402294ed4b2192994a612947f22228ae86148108a50f14315048a5930a5aaea74d60cf93ce89c4a6d2843b073c4458396905e0452862bb1d013900873d81e294ca572824e252614da5835041e79a9abe78a9dca9ca80426118a48a862a1928c8a643d2020949226aa38 0x32152b2cdcd3e52c5e04faa04a6af86ca6186ea32aa36a8ca9d4a8e290aa712a34a210510aa5983220195ae343e0623885121441111d4bc50c970a710a204463403062509a209403500b3885104452e54030920fd6a2c41f10d4a650d144229207c224142108a84fcc4547d42bf00864c2f01e2084b0826c9f8252a866a3ba85 0x190ea34a9cca493a3aa8f2a40a8328dea4100b4625a8456469819904ce0c308c8f4394e214424944a53b1487518c4c0d949a0dbfa9130126c31517553f511d46a527946541b00614cbb8014514140116590ba4f94b080204a11ec22d9afe48a908a8678c48c20244c13c2c15c34354ae500b44308118590243e09870d0d52b94 0xa0f00a04302021e460782ca2970d11504b2590611dd01fa986a8da894a1925d5c2c26d8d8ae1b9003c09f06850ea19506c018552ee005145050028dc8552a9c0190e20b94635b9a7c2002004c219e8fab868cfb842010da8690f6e621401c447140cf0f85a2a22a592c3283b420f84bb19d3c0508a0010098b19858e302876bd 0x714a0abc360c00ad7036ab288596ab1396284097c4ea2648601a7cc3114d857c88722543cb874a4100055f07f3be01f0510195891341fc1d8c46874f13025a94ea1e287aa1aa8c2a382804930521ac3c58890a027910a430200ff588143e80bf059414514b8688a8070211cf8d07986a2528649753cc33519d7705140dd4685a 0x8c0b151e517162d4191b9070319406164a36a7d00329a051ba20861f6007e0a2cac16f1404f12257c0fd2c2c1f52f1451f8b1100798ce05950adcd65f889819d4c310d48d51c54b952c54ba514920a31108e502fc06c42da8d69f60d49f4242b4d22b4880f34c10e45483250b5520538b4654e234a431810300d016150a6909f)) (n (l 0x856a81801001b6b45072144242a2302c54794b301119a8c9244a17a855b0d118a1181d28e4829d8cdf4c10e6ec8c10300d0020121200496ff17a06811286c718e1060366117842a03038186a622844f0156ad003a51c50e0a9c5a582c8b932c4487302657f018a013e960de9f0128200216173a19e4d28d886b4fc06a4721440 0xda996a5ea96aa5f2924b2a1109474419b6b3900a2a00240109329e21c611ae0dac795eca284915331ea8f1510119680476843420abe8a69592d11d2d4c4e2187d80d12b52b55231ca8e15008dd46c84551cd0646d5440405d5028051f0af71aa197df4468a9a1c7a13c02710c3ec06801a802a5d2964b0180ca5daa252653c06 0x683e11048484850b368cb8283903a21480924148e3804a083b2390881905c00482d0754c1789ad4e643a747e0f9144088a1fa805231cfe4043678c0a0945092a86ea9207870c152252cc16533d4224eab382bd77a3fc7a81fa84cde08a14447e9255181430533d4401d5a19fd98f97847a549d42253554d6535d4324128928a3 0xf18142653080b0c870a57a32655c328c22f9113f82014b06f4f807851bd44a52594dd50bf64b389808982a6138a56a09251572080420c0a2eaa4ca780d0b25030022e40f0118030b3200a200af7c24eab9721a0bb6d56096081a31d94be51b5448525142dd908e6da8980097ea5130aa5105a62d04a00898c764722823201ab1 0x64e40a006184500a3e18ec18f4a55f30e152b53ad4e2c1206c06815a8c06cc0d403fd958e52b50a16c2c1607018bcc8730947151314df513061a968a780a256703e2b241806ea952bfc38b60c9a87849894e53892d343ecb112061b929009f24a00df720202cc4151c50c0b24268055070523a51fe9c32c44801b4b91948a805 0x72b01fd2759511c5b40e7728248e86438d0a0941d4100459c084627128fea3a289813d7a326d47262a98ca894c932a3eab865348b252419ed0e53c6cb2c94544af2825c5e4f4c70774393454c352ed4c4568886a1a10e5300cb7bb04050601a072403146f718020385df092ab41e480020d02b51801c07ac8d72c93c2880c495 0xae128819655abc463521942c7100114d5505528155cf94d167609450194a31a94400a6aa82a940a863a6ea8ea900af95614525191164a1425e55f25d47e024040b2e2bcf7c20aa93046008681c025cabfc1d5028bcd05596d7068712c59690f2f2ca7cc825572c236148c4ae827f9596c843885fcaa81bf1e02300631c2f54b3 0x69110a1531865400483ca2d01f21e16a62701a274a01f87aa6e2af8a2826058989ca44288562a90480483525961298a878a8a0db51001728b0aa08b028069ba98362878a090db53ab10017289aa43a990e1203c536d6a41d5d440b94cac535719c32a100c05c293a8c2b2fa083c11530e0004814942d570a50b8600c504844) (l 0x880b3329954c89acf44b980272a20340586fa9e6a1178d828b06d4e5539d432514008a8aea2c28f2b7e0f094828c138382be40d94120b055561d408112a72a864bbf14828c13838286ca0961d47e112a1aa9aea0b057524de6347bfb66a8c0480a4db571bc224ca8e476533558301864ce5648864391254359f3129854641254 0xaaef09b10655ac9ad842203a95c677c9c02a40b045036138550c4a510d42850a54e253a558a52314e8500dc3554e9493f08960ad506df20984a313414de56cb8472522910a511e56721a26b5f626a534a9a1554dd822a8b2bc02aa0f49141c2b29169396a56292ba01496674787ef000b089815101a007eeb09adf2220a9023a 0xa301a0053f56380b0cb56e146d50903e2083d18250a242921d28e8ac5a9f2b50028f048a438209c1a509aa3dae100600055180d2763e73500248162ce39303959b50246c0101f99a038262a6d29e671aa3000dc7c28731992a242f330c5a5e08a3148090968718180015830997206a6272a203450147a52975506ac480101f02 0xdf739a04b0413920213b33c3f7ef986db108d80210104a5047c902446007aa014fd48320d5184e2838252add2841f38228ccd52a147c401bcde94398c1295298ca69a890090b628bcbd1948a5528648c538d64420407e404e00080a95a8f0863141a11ca018089fa9e0a0b1b859b90dbe096a11406fc1f8a4035d89c1dd076a 0xe0c0ada0c0f3a15e82209dd54c9d933580aa840be426ef41100e5180905abd941a5a286cb9d5181e9f2892a05604022704d4e61402494e050a52a5e71ac252b52a948e51f95ec00412810582fa9aea62ac84f8537d4915e187f08a524d48c5009e54809ce0840214547b43fa0115460349d10fcaf0073b1b03ea7281c6e02554 0x407568e214120120d01869bae0615fd64a2078bc40304008107975600750b540c09c495440282ac183433148546fa95ea3efcc4fd53a540751009ea87ea222c660d0cc52151bea57a844e38292aa472927e012255ec024ab523d5123fa846e242220d1048300a8a1a3d86d4240fc142ed03f558bc98300386682052144602407 0xdca7b4b4f844e030a334943825ca56ade6396241180c6a57a806e45abd8009b0b4710a048341d182481510a64915c0cf48061a2afa07355002aab8809bc4e3ec06820aabc043d0059e50240e096aa14241462500dc3adcf08fe15cb798e584835d4d053400120143291bc860e21022ac09c2190a8a03af08030c19440686b2f1 0x56e3faa3cb3d6753823f17f976a6cab8ae6ba9b0a6e2a62bb908922a292d5caa04b02833041568046da9aca15a9fd66c22110ea7e41aa8244114f30ef6d6be24307108115604e10085651fd012a06183069c50301089da140001404a6041213d67d42ba9d49f10b4a1a1c612033554457e0b902b1802128fc87d4e5078020148) (l 0x493cbb10f5687414a9c4ba95083c298ab4320a7cda50ce868542338c3dc1494dac120dca8328fca5204755014f9519546b53594e050f8842eac2622c11d6e2e84470b84ea7028c8a32a8beb130e050586204551f5402090645898091f54475a0d1c0b6006df30c9b5719db81efe142a820ca09065509d5163300488eb412a050 0x454b47547c54554f153886200272a896a35285c16554e5058677f8451712968a444a1f944a7efc12c3c581852116080a7fa898a832a46a76af842270f02002c06aa18a85ca6e281e807f38542cf2e54bf52b563310864a05e0b8ae5ea8e58e496504d1085d5ac0f567e0805259b90281c8a232ee542274a3d2804cb53cfa2110 0x90b46a19fc421e6013854e25fc9e0a515089f299ea3322201311173888fa8fca79a8e684c51180328c43c28c082d5a508904255415400c0aa029cea67a88009816030537d4e35f8930a3138c2cf0082452512982a49e8a844f547d50c99ca35a8cabe9208a44250af268b56910804c2213813e5780a01a266ac55944d204979c 0x304ba453e6ef05c51e14a4144a321d4c41149160a2a521285a41020089d56011e792841e4522915710451754ea52a549a7049e6a732806ea1879b853cc30e943650cd4e3508fa5c573854e4500802a615114881542a15400ce8cf546fce2242a402a32a7aa827c22d28201d968f4ff33610ca43a2904420fd5025a39240e27aa 0xde82308b54d2683f8c3dc041b005e51e95125d8045ade82f2d32a9854bae30352dc5a2ca5918ea88b914a1fabf421945355314e45049c4b7574aa29082aa7aa1f05173d14427429cca01a9c4028b05251094705a51004a690c82403f142008293429725442112a924282c0c29017045541145e5145c2950f0393cdc67100520a 0x21629cc2ad4f953f14fe52b547b529d4425b02e50c85ea28a802a1e040298b0190cac2a98ca6d286aa6da94ca7d28f4a5ca8f2a52a808a11840093014025508a5a7953ab6e2aaa5f2990b000134e2459c015083c4221ea010f8113a14eb5108c405540d36a94224290242a0ea2939d4045048800086ca193c800a51d05fa13c 0xf8258af28b2a201861c62c14854884e1c6432060522a8c03071a89009061280aaa92ad5e1e25aefac081f6a8129fca3ea952a0d0f1504827e792859e042c5fe010c8c4de5048a72817c60915fd46a13fa89271f481983e0a8507ca4e2a04232888ad96352de5d5c2594fa06071b301603129d5a3055d502504a00a6029a9e040 0x181ba850371404509f9b6a702900a40a966a69a9a4a05a990e70a824224922d46f580f02c3c68c3494d153854020529047e53c14fe540947218a9aaa5028b0ac1c708e513d43c7206607e0e311155059582c08a5340c4a994a1caa02bc72b011cafe04f50cb0f0cc0fc06075d442088b2b0e750f54ca52054395e38fe2b00659) (l 0xaa652ab4a81aa14a8329f2a09f9f4a16782485504144219349c5fc11883edee8aa154e9177e484f16550081ea193894fe108a113087bb3254b20957bc9d500900b3a08b50d54f601ea6161e29075326b3c92fed06cf804b750f15d2a5453a9c4aaefa50a1aa878201674090a7929eaa07a9c4a6161e2859e4628e0b01e05878d 0x2a9f2af43df9dea180028509e0845994615810180525030c304e28ea2007dfa488560d030724109572bcb1d16ae550e48181fe051e362ac2b56af58017d58a14f6cbaad216f5522a9c8a514145b52052e4360a479cc539500500dc18060810062a955638a0341384728a0a4e052512168e21409051aad5e1b2df581aa040a016 0x7203014d44f57e8206eb348c3920882c3fd960a0140540420aa43a996a072ab6a7310752194b2553d50b5149e4e30329c564830562a08715d48d50337411e88c4472a0d177507c5d50ed692078e4006ac00101a1898aac29deb582459c4550d94925c19c3041542548d42ba8043c5aeba481e1dc50c0213431314ef50f844a88 0x55fa0450652e54cd504155d52b940420ea44a9cc42548852d1551543543c54095ea02502891c844a48a16d6a62c6a36aeb0a4011292285b5a90b1a8dca20ed3a5709266c45a15aa412b74b57f28bcc4a025055010832910a66281eaae29cc42148752cd550543143b5405502313915b24f15aa2715a215943a55108028dab171 0x2884b65055532491cd7c8e40faa3e28dea700920a8a2b2a48a3f2824545af50e7ec30ef5e502503d540d5ea0457ad6af46fcd800432822a0ea5d295ea021085229443d99ca08aabca7310a52254b5548a248280a92487c51ed4e0044a3ea9c8af1278aed13870dc58520d288ae90dea3b2924060013c16b94216d9314d455514 0x54f550f86ba88ca762a7cdb96121efcf551fd79658293e58097807cafd120940f7984f042125ad6a3328feab928632415d40c2185314403063ef83440d49243f28faa700920aaa2baa4aa3fa844f2515540c1e0bca04a07ca822900a8dff2c009cc4214bb52c1404212a01b824a45a99eaafaa1ea82aa16a7f2827e7fa978a45 0x41201408241d500a2417979a1b0e604ea82aa412ac0a7c2934a3eaab6a4caa040f86229855ff00892a88a8447246a972a0c2ac4a3cb08257a9b609a5b4c544d60ea52f948c518970a9a29dca6ca890a882d8a8020954a84b3622b0d0b2a4aaa040f9d80b4523153b511d50f50595225150a2416d79a1b0e60402934bb6012557 0x5432283920e012616120936d40365a3d14a410cab22948a502a040f879a94402643842a4154844721f1075429462a10491c82811e847dc0cb291c2f64ae40236c48759d600140a7b253459d435e054510022ec81746147df2116c8563a6b7d0655856c650a7f0c38889b4c83ea1100865d272aad5e31708244f570844f456c82) (l 0x4485109d79a32472e23f5c8c824817e61292c8054f76c5c6d5123611259c124239b094844026bb9c2e312454eb534906cd4116e7e2e76e3ebc464a209269d11f70fcdf508a8459d41214f84aa110bdc0cfb3130500550 0 0 0 0 0 0 0) z z z) z z z z z z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 42 64 (BR.at allData 10 181) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 64 106 (BR.at allData 25 952) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 170 (BR.at allData 40 75) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 234 (BR.at allData 40 511) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 298 (BR.at allData 41 170) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 362 (BR.at allData 41 684) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 58 426 (BR.at allData 42 426) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 43 484 (BR.at allData 58 750) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 41 527 (BR.at allData 74 741) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 23 568 (BR.at allData 90 657) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 42 64 10 181 h c1_ok
  have h := step 64 106 25 952 h c2_ok
  have h := step 64 170 40 75 h c3_ok
  have h := step 64 234 40 511 h c4_ok
  have h := step 64 298 41 170 h c5_ok
  have h := step 64 362 41 684 h c6_ok
  have h := step 58 426 42 426 h c7_ok
  have h := step 43 484 58 750 h c8_ok
  have h := step 41 527 74 741 h c9_ok
  have h := step 23 568 90 657 h c10_ok
  have hlast := h 590 (by omega)
  have hzero : multiLits.get 9 590 = 0 := by decide +kernel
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

end OMA.E107S95H4

open OMA.E107S95H4 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H4]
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

