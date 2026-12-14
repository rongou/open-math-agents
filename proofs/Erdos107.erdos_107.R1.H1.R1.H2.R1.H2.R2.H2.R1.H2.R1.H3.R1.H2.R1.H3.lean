import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H3.
The case split it closes is the reduction by skhakim.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S95H3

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true ∧ g 4 5 7 = false ∧ g 8 10 11 = true ∧ g 4 7 10 = false ∧ g 6 9 11 = true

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
private def origPacked : T8 := (n (n (l 0x45cd0940acdef048deb98eac9d8f2a26c03adef571e9a54c785b04eb37a27345663ab2f401adef63f3af6afcbde41cd0498ecd9b8f29e6e4ca56b048de29273456006b37a8fa9dea3eb37834578a0d2b3795c7a6b571e1ae8ea9cd525e15a8ea9bd63ab66d8dac9b 0x932a26c12478aa3eaf795c8a6b81cc4940123ae868c91c37acde11626f21ca3788e915e23ca45885cc958013ade575e9a41237ad4a4e11a0a1238828491e3ca4788e61158013aef004de28013acd048deb23ca78b85cc9164ca79b8f2916d8fcdbe0d1e2f001238a 0x571ea6d2a346804d337813478a04de2b90713250d1e3355d8c6b0de337813adef0d226f03478ad0d1e2b001257a63eba6e7facde4a4dd19397845048debc3acdef868d1e01378af0d2b7bc3478ce8f291ac3478af004ab340123ef0d2b3bc03acde115e6f1071345 0xd1e2b9053412575e9ac01478a868c9e11938269fea37a7ea8cd83285e01247ae4f6ad58123abc0d162f12938564a4e11412acde0d1eb363da78c535e16d0714254a5215907135604eb3be3ca56b048eb340123ac0048f3402acde828c4900123af4e5e1184acdef 0x4d2b3d2c346b868c9222ca3784b0e9e1071245004d3361a325785cc91804acde004d229197834571e26c123cde04de2f24dc89b8f11e284578ac828515e1a43780d1e6f21ca34804d15e9afcebd8f691a41378ad63f7a6c4578ad8f291a62a34588a8d15c347abc 0x41c8d140123cf0048f3823adef08eb37a3feacd868c8dd297846868d5e04568ac4a51d591734268f1226c378acf0de2b36387456571e1a53c784b005e3341235678f295a412357a4e5e15801acef41c4c901238ac04e26f1afcdbe93295e414acde04d2b354dab79 0xd159c1247af5b5ea300378bc00de2b80378af5b9eb351978358728de55d7c6b8f2915e3dc89b0491eb0347ade93b626c1378ac4288d1c489bde82851e0378cefa3aa6f089bdef0d15af034567a115e2b81348af06b37bc1348ae8690d60134abc8e5d15813458a 0x464a1150634120049eba0a312781d04940137af4a5e15a2ca569868d15e173456004eb3e4ca5678fa9e318faebd464dc94013ace0d2b37c04adef87289e14c78694a8d15c01347a4b5e16d2937568f291e64ca56945cd49a0a413801226f15d8a6b93695ac014acd) (l 0xa3ea6f95d7c9b8768de41378cd4a4dd141457ae04915e8123def8b0d1e907145687288e01238ae8284de0479bce8f2926e4ec89d93695e44578af052b7bd2a3458051e6f207124683051e8023acd868d1603458af0d15eb0123ace0049eb02378cd828c4a1072314 0x4f378378ace464dd152c694b8fa9f358facde004eaf18fadbe576326e0a31474b1e16e3da47c4b11d6e3d47ac115e2f00138ad8f11e2e2ca89b0051ebc378ade8fa9e3507125682104d52a346993295ed4d8c5b8768da40189bc4204cde1983564f1e1661ca237 0xd15a2834579a004ab78012cde004ab3a3fcade00d33bd4dac560048f7d3c694b0049eb5192846464e11a0a213808de3395e7c9d4b0e9642acdef4b0e9a438cdef8feb37a0ca12341cd44a0a4358115ab361a35699fea3356e7a8d8a8d5a59facde67ab2f63dc47a 0x491a2a3ed89b8fb227607124582848dc1238af04d37bc134cdf04d22b03568ac05e2b3c178ace05e2b3414acef42851a23c479b04eaf7a3ba4564284d1e1a24784f6b11a0d147a05226f0134ace41c50981379bc049162a0c123a04eb37c023ace0d162ba2a3478 0xd2af23c456b00de2b003478a8f2959c1247ad4a8d11d3c684b00de2b506132404e3378134567465e0954d8c9b005f3791978364184d14017def579f5ae3da4578728d661da5698728da61da78c8728d60178cde8f295e50713260515eb61ca39b8b29e6c1378ce 0x4b5e52e3ca47b464dd593dab78004eb7d5e8cbd531e26e4dc78a0051eb44578cd004d37e4da89b828c9223da4798e915a1194725932966c0134ce535f1ac0178de468d0a1197826470e9e11a3478828c5211948268fa91f52d475b4651c99193856122737a0a1245 0x575e1ae4ca56857a35ae7fabde8fa91715fcebd9fea3397faebd41849162ca4564f5f1254d7c9b458d0940457cd971da6a1da2798f69e70347ace4b5a52c3569ac4f6ade58eab9da3b26f61c348a8b0de6d297845049e2be3da569575e5ad9faecd0de2bbe3ea79d 0x8b4de322da56904ab7bc02adef0deb7bd2d38698fea37a3da4784b529a52d3a690915af00123ad008f37a2e378c004abbd1927464148c500128ae8fe9f391927458328de10623144b0e1a52c4a6908de37a3ea8cd4b0e1e63fe8cd00d337a0ca348424dc4a3ca578) (l 0xe26f7a0a12498b2926d5e8c6d04d33be0a157804d22b61a33478284d2107342504de37834569a051eb3c147ace051eb360714565762da4123acf41c8d58012def8748dea7fa9de095a6b22dc37a8708de91928364f5a52d1623450049ebc23acef9371e6c4568af 0x4b0d52d5ecd6b008eb7d7fad9b81c48da0712359369e721da47b53631ad3c786904d2b790b264a04df37c137cde4244c921ca49b9faa6f1071346048f37c123cef4284d5d3d8b45048e2f10d45ac8f6a26d4dab56049eb353d8c7b4acdd1909374553631590c1a56 0x1159e812368a048d9ea1da46b465e11a1da479428491c1589bc42054dd0a14478f211a401acdf4144c912c385b87688e13e8d6b4184c961872364f1a16e1da68c8768e313c785b471e1a54d6c5b872891802367a4f5f16d3b7845005e2f21ca2364f5b16e1d735c 0x52bbd1c4a69936959e0a4257004d1e20a13478284d158fac9d12337be1ca5790052b78178ade1226f38178aef87295e23a45798660d140347ac00d15e905133481ccd1607134553a366e1da34893a9734034aef86611590913350115e290a14454284d161da359 0x4b229ad5c9a6b004d378017acd93f62fa4ed56b00537be1d47ac57a32743459bc0051eb11a3468115e3384abdef004d2b14dac8993695a4348cef8e915a519382593b22f60ca14752de1592c3a5b828c5e00178af005e2b80147ae0d1e3792d8a6b82905e24ea78d 0x515eb22ca56b8f215ad2c596b0d67378389cde868c9661ca4578b291ad19384583284e21ca45887209e4018cef8fa9e718faecd87291e03569ae004e2ba1ca27987291a61ca2478f6959e1ca4790deb3bc3458ad464dc923da4590d633bd2c586b86909621a4259 0x11ab37845acde0d15ebc3457ae0d15eb4248ace09159e82378bc08de2bc2378ae08de2b42378ac049159c0348ae00d22b002378a004def001278a004959c01247a004915e1a32694b1e56c1278ad4b1e52c0138af464dc98347acf868c8e23dc569004e2b02468ac 0x93295e23ea48a8fa122a2e348a8b2966e2c389b8b0de2e2c378a8a8d5e22a3378868915e1a237885c915a0a4378828d1e20a3378828915e0a214781cc4998fcd9b63ab26d2c3a9b4b0ea252a34784a5e0d91a23474688d1519782445c915917235645c8d1489cdef) (l 0x57a366e3da4588f2962d2d584b8fa96361ca258a3ea6f61ca25987689a12c684b04919e94c685b861c9192c485b87689214e8d6b8f692313d7c594b5a12e1ca268535a16c12567a861c9592d485b871c9214d7c5b8fa92368fe9cda3f277a5ca89b93b226e4ca78b 0xd22be2e378a4b0e9e62e379c4b1ea6e0a41274b4f1e63e478d8f91e280134ef93fab352d3a684b0e9a20741264b1e1ae4fd89b82844e208313553b35ae0a11344a0d158348cde460d1592a34565feb3793d7b450d16b7a1d72584b1612e3da58c8f691715fcdbe 0x57a71b5092314a3ea7394c78598f2966c237cef8f291a0123aef08df37801238f45c8d1a3f848a4b4f1a61a3378a3ea7363fe48a8b28da52c3a49536716d2c78694651d5a2e347a8b8de352c7a694b0e92107241500492292c389b424d0494d9b564b12a6d094712 0x8a60d580289bc81c85162da36982885196d7a9c8f291662a3567011e3363ca56808df37c04abef8f695e401578a8fe9f360a31454288d152c4a588ba9e753d794b8b28de62ca356575e1a40123574b0e1640128af83288e12d3c590df37bc289bce4f66d1a2ca39b 0x4b0d1aa3dc78a93715aa3ec4ad00d2b7a4ec79b8ff92b8034ace115a2ba2d347a0e277bc2389bc4608d598fce9b8ff6b3a3ed78c004f7be2d348a874d22a3fdade091e33423acdf4688d5c03acdf4b129a04568ad00d2b362d358a8fb52b13c794b8b69e722da379 0x48de8023acf008eaf002acef4688da61c347a4ace9655e7a9d8fb2af63ec47a8b711ea1c247a4b4e9655d7a9b00eb3be3dc48a8fb1e34034cdf4b4ede23fcbde00d2b3c0123bc4ace9e64ec79d8ff2afa3fc4ce009e2b0034def00d22b434cdef4b4e9e62a3568 0x8b715a4248acf579e9ae2ed37a004b37c248acd8bb5e315d7a6c4f1592e2da58c4f1612e2da358575f1a62ca45709233be2dc89b004deb00128ac095a6b80137ae0922bbc289bde09e33793d584b8b28d622ea58d4b5f1660ca1278b68da12d78598b28da13d684b 0) z z z z) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x2478015a01450157047a357889bd1378138a5bcd345638ac123a0137237a3789012a014a2457456834ac034a2456247a469b178a125778cd017a04560147567bbcef347978adbcde378c01340124256b135769be456b145778af4acd23578acd3acd0123013a5789234578ac569b347a234778aeacde69bd6bcd378a34783457 0x134a8ace13ac347c3abc248a89cd69bf69cd0127012634adacef037a2379238a015d568912370347268b068b345934681478348a356b38cf38ce38af016a17ac16ac347b9abd23ac235659bc48ac02470135045a0178037823672346459b45794689035769de023a57bd478c478904573678456934cd1347268989ac02342378 0x15ac57de5acd79ad89be58ce58be58cd234b9bce89ce89ad789c56ab568b567c4bcd457b345a245a1267123479ac6abe1245013812389bcd245b2589147a1278016702560156348c578a0578015813581345023701460136178c579b67bd134614ac145923cd01ac8abd056d03456bde04590479137a127a9bde578c146738ef 0x9abe469c789d14563acfbdef6acd34ce4ace3ace256725683adf027837ac8abe01250478128acdef14792479457813678cde246846782467234a567a038a467b69ac145a8bcd 0 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x457a, 0x467a, 0x478a, 0x489a, 0x6789, 0x679b, 0x689b, 0x68ab, 0x789a, 0x89ab]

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
  bindOpt (addLit s (tri 6 9 11) true) fun s =>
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

open T8 in private def ml0 : T8 := (n (n (l 0x14a 0x1a4 0x212 0x296 0x68 0x6a 0x6c 0x6e) (l 0x70 0xe1 0xef 0x1b9 0x23c 0x138 0x148 0x132) (l 0x118 0x10e 0x191 0x1b3 0x23a 0x183 0x238 0x236) (l 0x9448af47ea1b 0x4018290a5 0x246998e1fa89160a1b 0x120630d2 0x5215d12223 0xf200e28d1a8462ea0d847a241f60f493c60 0x2d8a64023ed6b8a5 0x10040143c8dd0071460891a846) (l 0x8e89014ad6 0x408e0a4ba2be 0x108f80f2e8184750fa 0x204814611c130295aeafc7dc60 0x100509f2628d423a240263b046975 0x8e04cba2be 0x28c23969026afe3005b 0x509f1e41680c861) (l 0x51ad78c2145fd38f 0x28c23969026b5e3085b 0x4f8f214611cb48132e802831ad7 0x8028240f247c25c51a3508e09807a24 0xdca141cd026b0475abe 0x1051a240520953383646823db9ad6 0x8020f20f80882305771eaf96b8bd 0x4052071110bc) (l 0x16c5338f5af1847d8a5 0x468afd6b8e9 0x107907c44811d1a2bf 0x50472eae34d1829 0x1051b8f34604d0ead7 0x80200a0903c91f0970a41f112047 0xa30a2b5dc6234 0x20f209caf911023) (l 0x10040143c8dd23444828d5f046 0x827cdd225 0x1e428d1a2bf5ae3ec2300f 0x48a3468afd6b83b 0x90903c9120a2 0x10040144b4791ba44828c23234 0x20080287922414694c23a34 0x204814611c1300f46aafd6b829)) (n (l 0x10050481e48905184704c03d1aabf 0x408e8d55f029 0x80200a02c120791ba 0x4010050481e485512046 0x80200a02c12079224 0x12d66e50a11187c1a2b05ae859 0x8022255acdca140a3 0x40104fa25) (l 0x8907dabe0b6299008a5 0x20080284f8f3146af82fa35 0x24022241e628d5f05f46811812ad6 0x240200a02c890798f7146af91a046 0x80200a02c12051abe 0x24020fb146afd6ba3508c0942c975 0x1f6b5dc5a1b 0x1e61496b8516880ed0738f) (l 0x28d5fad708e5a40985b 0x828c0caa9 0x41fe04c318192dce2d0d050 0x1e6404292d71ba145a238f 0x3ed5fad7570e3c148a5 0x83ec51abf5ae8d007846 0x8289112be 0x9f1e6b5c0f9754022355cb8f) (l 0x480413e3cc512d74341191a975 0x1228823174 0x284f8f3144d116b8d257204c67b8f 0x20080280b048 0x24020491e62882309f 0x10040923cc51046 0x120105104713ce3d0b029 0x80200a0922884fb8f) (l 0x1004014124150a2 0x20e408c0801d174 0x144798a36b2b5dc7201 0x40a23ec808f31461483dbfa68811dc7ad7 0x20080280b0a3 0x401005016 0x4010050a2 0x80200a) (l 0x8020a2 0x120100781102628c7d846 0x10518521e611dc7849 0x44340646f050 0x802c5184711a8d56b975 0x402204cb70190c6e2d0d050 0x1004 0x113111ab5dc7a2257e0a852813) (l 0x429409345 0x4048ba05a 0x411c2b21c5a85d06e042 0x20248706f05a 0x428c23ad771e15852858024415c60fb 0x8058475aee3c2b21c5a816cba042 0x428c058475aee3d5f848 0x22622356bb8f444afc24813) (l 0x202416908a1c 0x4b5dc7aa80eeafc0905a 0x85180b08eb5dc7abf0b628230344 0x2c2db45 0x38f0b71850d0a5 0x214602c23ad771e8583babf 0x2262b5dc7a2257c18d5e813 0x10c757c1582c21c)) (n (l 0x8798a301611d6bb8f 0x29318c226c69aa12083a017845 0x2d7449185ba05b10a41452a1d 0x402c23c610b641475056550e20ba042 0xd8c216c7505855010d4f8d3 0xb5ae89230b740b621482a1d 0x5146b59c7813 0x12d60244150885a) (l 0x25ace3c0905a 0x2c2da25 0x2ea16c5301b5aee3dc60a5 0x5197514ce3cfe2b9 0x2c2d8a6036b5d5f0a5 0x145182605206da222457c8047db89 0x43cc5180b 0xab5d0b0a50b08446d857) (l 0x500f1d4294218fa 0x10a30144156b84771e8582dabf 0x4140051055ae8902380f71c16c428a5 0x21e628d6b847 0x285271e858268fb57e0ecaec1141d181c4b44 0x10a31a63a01d95d08a83817b45 0x21e628d6bb8f 0x2c611f6d655429f) (l 0x55ac16c7d8a5 0x5014b582d8a5 0x20a4b5852047 0x10a35ace3c2d8810b2094baabf 0x21460296b38f 0x8798a3 0x4002 0xc1380f) (l 0xc2c80f 0xc2181b 0xc5084d 0x142d813 0x1442813 0x1451851 0x14be851 0x2c52857) (l 0x4f048 0x8806 0x14006 0x2d006 0x1c51853 0x16c52811 0x89442811 0x21408b45) (l 0x5104e 0x28c27a25 0x28c27b45 0x28c27bfb 0x68036 0x7f055 0x7808 0x14008) (l 0x1e008 0x2d008 0xaf008 0x2451853 0x11c07827 0x49c07827 0x2602f 0x4a02e)) (n (l 0x6602e 0x5004c 0x51050 0x2b025 0x2f025 0x68038 0x52056 0x69040) (l 0x5305e 0x15f0ca 0x13021 0x14021 0x14027 0x23028 0xb4028 0x1e03b) (l 0x2c053 0x2d053 0x5205a 0x6e05a 0x75084 0xce0bc 0x10e104 0x51052) (l 0x89451853 0x28d54853 0x28da2853 0x28dfd853 0x28cc9853 0x11c13929 0x2c027 0x30027) (l 0x81027 0x6803a 0x52058 0x81059 0x90059 0x97103 0x20db9a25 0x4d042) (l 0x69042 0x53060 0x66894 0x1ad0cc 0x11c14929 0x2d029 0x31029 0x3105b) (l 0x53829 0x88c14927 0xa553927 0xa5a1927 0xa5fc927 0x82029 0x8942d8a5 0x16c52aa9) (l 0x16c52b45 0x16c52bfb 0x16c52993 0x16cd18dd 0x8205b 0x9105b 0xda85b 0x16d6ba23)) (n (l 0x16db9a23 0x16dc5aa7 0x75885 0x82085 0x6d8a2 0x910a3 0x980a3 0x28d6ba25) (l 0x28db9a25 0x28e14a25 0x28dc5aa9 0x10d1ad 0x69046 0x1128a7 0x1548a7 0x6f8dc) (l 0xd18df 0xc097e 0x7688f 0xb5dc7a1f 0xa30d0 0xa30d0 0xb98d0 0x15f0d0) (l 0x1ad0d0 0x2080d0 0xb5dc7a21 0x758dc 0x3ad5fb8d 0x15aa30 0x1c7230 0xc0974) (l 0xf89ee 0x6989a 0xba89a 0xba8d2 0xcf8d2 0x15f0d2 0x1ad0d2 0x2080d2) (l 0xba91a 0x768de 0x11919f 0x11920d 0x15ba32 0x1c7232 0x222232 0x15e192) (l 0x1ac192 0x169200 0x1b7200 0x1c3284 0x15f1a2 0x1ad1a2 0x16a210 0x1c4294) (l 0x160136 0x15f293 0x15f2b9 0x1c62be 0x2212be 0x1ad355 0x22e35a 0x15ca34)) (n (l 0x1c7234 0x222234 0x108201 0x112a22 0x154aa6 0x1a2b42 0x1fdbf8 0x113a24) (l 0x155aa8 0x16aad2 0xe3e30ad5 0x1b8b6e 0x1bab5a 0x1c7375 0x1c738d 0x23038e) (l 0x826023 0x82603f 0x1028023 0x2012852 0x2029041 0x10407058 0x482d02f 0x3c4f0bb) (l 0x20128fc 0x202b8fc 0x488209f 0x2d043 0x28067835 0x2801d8d1 0x34c218a0 0x41030927) (l 0x4109a88b 0x25482137 0x33482147 0x820a1 0x8d4b79cc 0x3f10d0e7 0x3f10d199 0x288148c7) (l 0x2886883d 0x28869845 0x290238d3 0x2910019d 0x2990019f 0x8889319f 0x8916b2bf 0x891b935b) (l 0x891b9389 0xaa1c535b 0xd6dc72d2 0xd1208c5a 0x104569444 0x104630386 0xc1784e 0x2c2b8f4) (l 0x8c7a127 0x15c058f8 0x28c278f8 0x2942a8f8 0x28c278fe 0x11c1284c 0x1400783b 0x14023825)) (n (l 0x28c288f6 0x94938f6 0x164078fa 0x1347d0a1 0x94938fa 0x2942b8fa 0x14823827 0x28c7e053) (l 0x9c938fc 0x164528fc 0x1847e0a7 0x165119c4 0x894509c4 0x284c99c4 0x739c4 0x860cf8c3) (l 0x860d18d9 0x10c0e7 0x20da2ae4 0x41053863 0x28d129cc 0x749cc 0x868149ef 0x16d0d17f) (l 0x8685e99d 0x28d0d193 0x68d0d0db 0x10d0e9 0xafd640e9 0x215a2b18 0x215a2b3a 0x8050e0a7) (l 0x871088df 0x87052993 0x8706e9a3 0x10e0eb 0x29554aca 0x3adadb66 0x10f0ed 0x1bab44) (l 0xd115fb8d 0xd11c7ad5 0xafdb738d 0xfe9adc5d 0xfea30b89 0x1185c4c24 0xb5622c56 0x43cd6b847) (l 0x889533442eb18061126 0x10a243434c1497571e85807c60 0x879ad7 0x10f3 0x428d6bb8f08e8055fa1a 0x428d6bb8f08eafc3ba16 0x851ad771e11d5fa1a 0x2146b5dc7847) (l 0x428d6bb8f 0x16bb8e402875100a7 0x898b8e1a65d02285a 0x823127 0x851ad7 0x851b8f 0x2 0x146b5dc78470b4804ba8fb)) (n (l 0x8895408d2ea4107f2b9 0x28d6bb8f0b45d63021d 0x2d771e06c31a1d 0xa35aee3c2385a 0x16bb8f4382955f21b 0xa35aee3c23975 0x8e3a8ba05f1f83e0218d3 0x51ad771e11e30201) (l 0x988472e834c080e8 0x262b5dc78470b63a8ba0d3 0x13171e11c2d8d28c08010d0a5 0x146b5dc7847 0x28d6bb8f4345d6300a5 0x51ad771e868bac60 0xa35aee3d0d461 0x988464345d16a009) (l 0xa35aee3d0d201 0x51b8f08c868ba009 0x146b5dc7a1a 0x28d6bb8f 0x28dc7359402b447e809 0x4610aed6d4f80b 0x514a1680d861 0x1318c2868ba04700a18c5285a) (l 0x466800130a4 0x51c611d05d0698610be0ec9087c 0x28d6ba1a 0xa35ae8745285b 0x28d6b975 0x2e80143085a 0x51ad708e8042d8a5 0xa35ae11c04a01) (l 0x146b5c23809 0x28d6b847 0x51ad7 0xa300a2940921a 0xb5804847136d6d0d85a40287482a24 0x14601452a1a 0xa301211cbab5b 0x2d66b4e250ea24) (l 0xa301211cbab89 0xd69c4460 0x5ac014ba05a 0x28c04847 0x14602630224 0x51809 0x51847 0x2da018863f5b98a5) (l 0xa3 0x50 0x52 0xdb 0x58 0x5a 0xdd 0x60) (l 0x120 0xf 0x62 0x122 0x56 0xdf 0x12e 0xa7)))
open T8 in private def ml1 : T8 := (n (n (l 0x5e 0x9 0xed 0x82 0x28 0x15e 0xc7 0xd1) (l 0x26 0x146 0x173 0x2be 0x35a 0x410 0x234 0x23c60) (l 0x47 0xd2 0x24 0x45 0x20 0x230224 0x460 0x2b8) (l 0x112175 0x11238f 0x224 0x222 0x2d7 0x1be 0x42 0x227) z z z z) z z z z z z z)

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

open T8 in private def ad0 : T8 := (n (n (l 0x20c0f017011a8605111730c10007118880816302e164160210b00d00b80200004c2402105a204b106908e07010c03579cae0140416107804810c3800082809a04902290000608224c2401e8380240e5040040240cc1e1a016001b01699580b89d0f30d81605657c2a806a2a01178842307f0a6015d785f8898200a80020819c 0x100318817008b04c1817001821c34510c306a2102f06c2ce275da4860996a1123000a00240704f96818417848cba278b380d70b1c310d5e72e00307803824e1408c419b18100105b0d40ac0d8173533586a0b42748ab351661820860a2000097090a61461b05e4204116505a004000b44096404211c1e821abce0903011838c 0x80014c06311b83618a0241190a10e158050010942183502b0361500096a1f32b0690f3378867b86ca0724124944aa285b2464008003d4e6304fc232ce1e090248a10140041a90e1082c61106001120a31420101a80d2638110601910c5ee6e030040009580080318c03281845c022c131b0c50125a44eb05d1b005902a8da214 0x70048440608649ab5aa5866490b1701181745109192cb788b1005b86400180c24d8833801010a0488a18c0fc081485980628ca22ff3902b0020003324c9803e83606609112460be22452b0b91109603c85a4759c48881b02e5b40751c08cbb603e19a42c147ed304bc10038ad60d06606919641c601611038800da4401204300 0x630102d04a06492ca01045fe1980639ac5c2468979148055de02e8900c3772ec14c350b9c24478d011c5d4ba173050f28cea3a4e833c078f13982d1025901096b02a300288d592492510e009b87e2e02388c430cc101064ac02f00b651350c038980d0c32081122f96611a100348664a1400480e0c213e5c82f171003120481 0x4306a0ac04e8a857c15803172c031a3db2e12a8a16c90106a7318758480990704f8c22e4178b89296498b11204842c2e0512c8b89080c10c9356b54b0cc2306811dcc1259000210500406206446911865c049c266319340e8302f604a800107418e6b577b0831ccc20cfe1228a80918a008bd11405e04682306819ce6493b07f 0x42e222e252a1805e2130d1304001cc6113af59d43a139678730d05057e16c200040140bc168a9a9418806032128e0ed433446840042c5c342f1194a860179868982000d621603ac22fa08b801861248b8158611c8c7734080098d5ef24c3ad197479c1a0462920be5922a6036c8dc0080008cb38502310e1e6560142c402128 0x5a447210ad23402806078173e2e02300bc00726898060d15ef079510a90b860b0a505094275282741040b45cd22084130151527316a788cb241dcc7289000af78460d13239601a32f3130d4304131c4c18ba5c20130c8202432598583a874272cf0e61a0a0afc0500406234817801163168a9a940301909416c431c1b3446840) (l 0x8478d002328d1c5f88c0a426ac2d4921a85f40b122009021abce2f22e34c7cbc4c3208110c8b8a89c4062f5926290eb465cb30b001068118e662c1329b79511e92d675282741040b45cd2208439864791c838c020c0181e11196443a8b3c341495f80a0080c46902f0022940c84a0b6218e0ef8234200b1aa61b05e420411650 0x1986410030416950e43192cc721605e4542381b01605c3a9713a0820e629c200b9a441303561503803c8204f10204c3498012211c5397f2320f580dedc78f026bc028900c36761028a182000cd310dc3089c121183430c821a4098150421201604189c1cc0251dd4ba1731a25e4520157780ba24064ddc29801bb06a02e4b9a9 0x681aa11c13022238244538010ac20433879d8c0b886780818dd34491a3063660600a020378018485009f1840702f0a827ad73120481706080c008441ac8238621de7718e44218a0c146c9cb4998206c31583cc080b02e1c00082034c1a1045403602a03c130752f2741041cc53840173488356150381a4433c2f4098d0819a62 0x6270600c61d133268418e6a931005008001008470c22a84480600a74601986416f1e06e98c0010091383187420c735485830e6180585f09c224018610131cd4e0947880818cec00433011193f8018206b82400802c5100a00843c0d5614870c703440f0b46102d086108526624f1ae010058560f30b82202006683251c1736b0 0x9052c04228620c60060ac148fc058a20937cd24338786c03941c20510d0280e49416c20aac3080424ac7456c183028c07b11b8d92cc2c784d20509e6288e81401416556184021282d8862f810058d5344cb9704001844e11834467c001c4d3b8c50f58a643754178631206c91402c020256f1e063982802061062064550a980 0x8900c014e8c0318061905bc781a6600032d8152233e016a84e09a00818c3a008bc98c713a0ca3138418e6770120780cc3299934000020630e801af2629c4e8328c4e10639847100600a0100021da270013f24980c0e962c8f0500c202c021398661104b54270a9003268113804a020007262118dd30e83004e62609907418e6 0xce03022098e719f67099dc0481e048423a6c8496232109679104554d72131608889c086813f9000b0082664d0001460204e0c61d0835604980c04c67d982639884b20082b1e115b64270c800409c18c3a106d8158126030131cc8ad28478280612730cc4041fac701f22c1870f002c71bf1a6308c81ea8f949878a92c8e18455 0xd023f0eda0ac992f238cfb384c825c05600c48e58c482aa118c135304ff63010af7e546b8363a20b0f21714a1358580202205441006c47014d48854f28060570ad02000452593051428213d64013909a8f209884b521894828040c908a128024f009281601012b78c630e8000a3138e37b60c0c023a63015847c4cc9a1064989) (l 0x24d3318dd30184d03a0c0138099075575163988472018cfb384c92010282c62d2061f94ce58439250460680a0a90082b35304fda20a002a802a0d86880040db832c5a9cb30b04f23a6280a001163088140482838b040a04542af06c02c16538ded1648005a9d1304001b709205565161138b094a135f06db32e36815d48c6800 0xc6b83601601071bdd2e1000a1f06b53c8844c634dc02279205564d6516db32e368918d001a007e31cbf0c62430a200596217e99758249c0601812b40a00a0200c5b02b024d330184d060026418be87320975f86217f1965fa601568940300bcb302c0ca009fb741754e72505c4140140404a1398c45b40b052000a371bc02008 0x94cc881bd4902ab2f851689e701b95758da86c435a1a90060d0694940f20d095a48618028040d8c120603b81e128498c90780fff45033a058021c6fcd833203d4a2004001c9b7c74ca3018998c651c4e1312bcd0d307c3783b02d332506616f18e759781b46056c98064a050050190080006558f00a087040081916058ac0a24 0x31c1c9343f9507145a203cf0b10ccb9faccc03381f88a052c6c02c3ffc180a6af7a88619272daed2c72ecafc32eb02bec2c3605c1b8df0b30b0b57825cc562e130cb8de2134c1a0f1e118a40ada364c62382a8c12d11a85a186230860e01420381e0371be346b10b403c5401302a0d8c000010318a306d8dc1b448cce9919a6d 0x7203dcd3c027b2b30ba0a7c998d2371bcbc4c46e61006059e468c2a31703d21e568089971ce5640a71d0483800508c094004283e4023856360e0304830748dc6f8598585abdc3090a00380f0ad027ccf824250086000487258c0ee8123451804476501b0c1d51a0710e10332e7c040100583a28bdf3c0e68b42e7716cd65b188 0x3500c4c2efae131b961a5c2cc4a3262907238023d384234c39c7301160c7e024161a5054690288331d00241e39c7082901a0faa2f768b190280522991800a8c020190381f048030d18e618360d680300f80c0fe31c1f1064bcb1a87a1ca5d5e884f0b30337205d0c025803929120338d083f1c60304a83da008d42d101824021 0x11cb014c120b02304223f831cac7482a0a2214198390061069d22141986b043f99f0147c1c066020080a42cb265501303841846412d586000e0040401020ad0518210c8eb3540d42053944b007252355e841f8e30720c12a3a820ea40484c1d210087f47b07e4850a24a81986b0020e0331f89d22f70491808a8c0100405207 0x208119700b0e00e0bcc232cc4a065a5c64c52227602d4121af0be3ac2312cc7203535c25803845a1200c12a3a83ceb44185008a52d0894030022603c1300880802009c0b3b80903c3a4769ac1d8214198030885998cc208e47c1f0d8c1c06607083147c0810821d45ee02086442a13bc32296cb188dcb0d2e16625193148711c) (l 0x6adfb4814c954530a32512380087c020d56b95a00c02610c24d05400081cc44701f0e20c09252811e6b88805e01ac438bdcba23c4800015ef24512092a615845c00040d08b3662d43581a36469cd19a608f4490022c6c19642390887cc0212477891995950108ee1c84c03d046ad892f0ba0243e0301a841a46070023e0f800c 0x96163b44d504ea98e6413880c1849b44d2da84ca9904c2030ee1c84c0d11b10b97f0e3308ddd60d47289e1664bc4c8a1252240da03f1c60304a8ea008f70cd2b106e58659ad5e19697022f128c9846291f24ba7984b2150f21e203c1a0261e0070148618204c016a97c499b00f81bc4585700a1600ccd24c02b54c0050fa06 0xa10c098712402107c1f001800103109061678603718d632002040198e98e4db8030f64d41905900204024cd0998330a20a08c1501f07c051f070f4082d967b26a0c82c8010204a824cd0998330a20e1e8164141182a061709846e5508304f6c1468443e6010923bcd5931108144b12ca145027009193e83e0f027903870ad006 0x112cde0122743d41303d0033907214e82a26009802a92010828f88706000207380026ec0d06e06809834c502602990180283c37408c798697b90543c878852a0783404c1081c936012522c987726e0280481e022340641084cc724d896909864040a6af7b8de6f16af30c429104001d269937007c5b08f11c0a6291cb8de0c02 0x48cc360b70966c8078320500f9e01163de81038387a1270141e48c1501f119f4dec386552766b46cdd81568540080205106324caa47607200c151a50a26905a854a50b9c19028002330dad426916e06631070b70d838413bd0b97939e9bd8658103808021011f0d1966298fc03828fa5c0b00d0524462c1ac2589d01e0a02a 0xc28608051f058702f31480d1a39c84473c20ae53c0f40bc2b5450e093108f806fc278562150510040101906e00204074f340e40c003002099045b8011080a086959a461f01c42418058ef116a0647c00c459916094cb2422c730b1f5e4b8960070161c014ef371bfd37b016052034a8ee368c4321588010d21a2686f8998698a 0xe08609048ed38a2e002001e20ab1c2d839d8d605414401031ae08d0ed1b3030050b845cf96e81a52d916a9b39b80903c144041688634ccec3781286180de320530d8af7898140b10100f9f29a866f11300c2074d059adf9c30b2402332f2acb140f3800bc2783e27a0c6d30adc541609bac362bc49812a8a002057a2592900eb 0x4fc2fd72053051ac89f0000eaec211a0000051b4c0181611612c00001298f005805400081884299380026ec0d069834a5f2e389a0e2cf6666094d0090bd4d9834b152f4450391c401e06c1902802314cdad1300dd00941f3df23e0a4c025e20305da0205d20694b94b838c0642f87b1ee0e4208f418d333b0de04a24c278f101) (l 0x1a183128002ca920c451739c0e47b861adcf33e687a284504e60c19c80595a8184b42e7e72030529828d644f8008003abe5812016530129828c387281eb70fdea3c00784f0439c8af3ef00913a1ea0981e87110c0020631a66519d86f0d333ac4a0a49c80378f9e090895444d0002601a6423068d1da598220e49399f4055680 0x43280153a56a60a359029b8601329306b81f24f03d89a0720180c84b1ee740325050e780a0020a78a1909d03e460fa018e82873c050010526329807a0c540b7cf0128ab1342c62974cdc60c028060b9f1284968306804072b30d6871301b0500a4040898f9e31378a1806495abea3b8da33883408ee3cd2845043d1cc1836a00 0xb9b9641082d0823876b960b227c2c408c23c0d32caa348e706f10010641a2c108460fe150299b566ea3711b6a0a02000c0300d900359b49d2e83a0f62ed3b4cd946c235d1ac8d546a21cc7324b2ccb32cd4350f5ae321a681a6a5f66da1b66743491a2b381a080acf819e8522547506723351988cb521f48081d122305d60a04 0x60963dc3d8390f547a27b0970f347923c51e0a6c1de8ee476a428762288100020703ad0002f89337200c5486109c1d48e949e0e85280bc430758f91701ce8186a03991ca8e44b40e347123851009509a1c370fb2faace04e57d16096998c6e9947cd619ac621887b19a59a5987c9649927c56b97c1701ef5b3812b37d4e66f21 0x996a29abc63528c4547657245ee03a964b91bc580df200520b0e05e6142852a1d15801fee37fa44a57a07bf808a09be840142a518038a93ab5999cc4c8a5cc840b93ca68aa0890340a23e724020021962049015b807e09040128c3fd1fc8fd4d403603c1311137c3545988f06a1f8a5c6043ed1f48f947c28b87bab00810f641 0x4ae1ba2c001d7bacae72454a256e88aa24fd14489a019512488a44174c075cf2486ad03000ea592e4665a86428512d50f429abc63528c85c8037850f0a1c8a00450d544392318bdd0c54524275c6c8b000752457ac144a0baf543b9d40121400887842d5fca20032a14893f42574c42120ea4c1e0c89ac03020c8da084a82ae4 0xcdc6f1455b2052810a8c2844ce6478991aa50af4641289c5c82428c4af18daa15abe840d42d5180510b143a0e8a5029a8a410c540a008b213b6768151d93b06e8f0b9b82d6340b3500a3081257687816ac5f53cb3295f4204a270602e411d461578c6c511822a9fffd1902a390ad43a0e6a4fa812a393e80129e445d75c90d16 0x29aaa822a48b1c246bba634c609c7a448da5fc8c7dadab723804a944a5a2fa5a42bb22409f347d23ca8a1b4be5634046024e8ea31bcdacf22a890c0a018471236bc25011a4d60b02a83c02a1f0064579f124a32a20f16d409528945afb8168a022f5022bea80d29dc048500521e0023029e5996af172004608ca037904161c0b) (l 0x2432f43c1c09a61934550852ed402082bd58c59a61138d07538d47853ed5a33dd50651a94533d96130397523d58c59c6cd029fc4da4b8534d05500a4e9ea7e588c4990b5f70151db3b076816b54009118f03eac0254952a1e1d3e2d54f1801ca870b17b890a5aa816a51a810a052808a010bd57209c7d030a8263aa9e5942a66 0x67d609a0a483cc022e28d8a29a0463557bc00dabae3d281c4154f755454d81cca3a2adc14bd294802a0ebf1c66857fd68167d609a0a483cc222e2a0463515d55ef9787c2a640f9194a1041e3d2a460706653dd4375070070e20e2a0ca83ac668568167d609a0a483cc222e2a0463557bc4e52e7cfff1c14700e2a562899f17be 0x875ae4693d4f2487501bd520d2d18d084ebf1818007641ba78b7964cf276a8feb49ea44a025fc9229487501bc62ce31c0392abde070825009a62134950952f14027ba9303007e29f6b9906d62c008e12a8aaa1f12b41079f0b191e952a4070cacfc71994f753600e1621ba9cca991ed4e2690387eaa0ca0e2a00a83ac6685681 0x4c11e8da9320175988184c86baa600f81028eca97a0b1c2291d1c07029a973e2d29ffe3a285ca9d040fd8a5c8695b0fd258a809b1d5468fe4ea4d65301422f0c9a641435693c8a6018b34c7271a18a452c85321f0a96a4b130601ecb8742141e542d4622c2bbc059444005b01942f5db0b47cc4323d2471c385cf3d0ba41a527 0xf714c2f5008245c0eea718a1e699450f52181502612020940e540ee300d4f352014e053d14f6534c928728041e5e0d18f8f4000be15a965904ea9818008f8a472cd42c9c1025466019e102854a7c29ac3c8f2a74a904a4228263fa8240a57cc9210c72898aa0830a40b8daa918140705cfbe5f783e54b20263fa824f9504c7f5 0xb643c1804d81107419eb0158b8470b65a2c0e78490ac692520f00e23be2b7e9c24dd343e9b24d5268933499205bc02532541854b0fd60da80db1f7c7452cd4915608d6a57081719029c5ee28078538c52c02402958ac9721f4859fc0b5e8911a70a43a8fea02ec93f241422c94c81f16c044a43a9c6a612d2470508bc74528cf 0x2007c5089e213d5017c878260601741104d89e2088cc0d3560b4443580838731de1f2092b917be6619101452cfff2e7ce32dd4275255442fb0cc5b8a5803819f097006cf1914029da32ffc6274822008a0ea8faa91a580383807b51d94532d54935688daa11b0d24081690018710202838a094e5246962259884d8113c452870 0x8305d9802fa8a806ff09ac06d472842930708e8f300f2a888fb750d585424e80401b0a7e2dc544580f2a011f94d7518abce46288aa0d283818540e110a0950518c501010bd1210bb21229c28c90f8420d353796a380be4027e06350889fa01ffca024a60d164f9450f9080b2209f25c5c221a6b29687c435808387c824c021be) (l 0x200fc0ac24802ab42a9681c590898af15d09b0880e804943257e8a525c5ca250714ac5a091ca20a82641687cda7a549418a910318fc1747a0521022a092864a011d8082800a062fe4842ec1d12b14746d24c000a19281ea04a990368722a70f38016147822a732838a2c10c71c040a908a0987aa4156be725700e114a1904a8c 0x9bca180744ac5391b4535008a1b2850e2f2bb088c240ad83ead0b9d4a01431c320708e58bdc12292214131c908a6182b38950608cf31e907408000fc0c539d54c404eff341873abf832d408d896e0b7a0c7f003ec1cf00169a0fae2eac26026e2922a5908fc49857d87e0a206781aa421765a403417c9b6a48283ca0708c5390 0x480a2aac955401b9aea57aaa89e67a60091d82a69e34b112cc4534a501b2828a9c3d61ffe872d380f04c0405e091088f901794301d4a08afa03181aac24015249451f051436502d410500d552413f9085d8173435455340c0a827f3c74110051436502d78287a9b0a58296c09fec205ed4f4640e55f5009ab4606a9d0a70a805 0x523da7a41f5098451e646ccccc42b08d1500fc7ac4b7c8bc890886a47872a3a2762ae8683582c0adfd3c709c4011582f123eb90ca380875988f2a45aec732d9886a571a172a14fff29d4ec52a540229938a4528264fa824e3d9f60450e95b603d39c8bf981db03779952b8cb9c40141f5888d016049a819b119c9e526d40269f 0x7810d48751c0442940a4ea844f2f180ba78ff0880e85890e5e1ca8ec66be8fb84454da52c96e379e09167914f0818bec27a2c2960466799057d2bc8155045d5d4dbf962a7029d4a2023671813dce22b8b23219490cb890855a1740540a040b0963a136072afd11152c96e223aab6a7a2e75000c505555a4450c8270a88acaa80 0x528175291a995203d50c807a82ea0c29143209c03c50088ca5708951c0452e85533314220910a25560bc5a1080281732a99dea8159d0807f81d28ec968027acc8da52c94475a60090215800b2a0e963c2c887a4269622598808169e00aa3eb9c4a5020003f1d8212ac69387ac660d9e4773a103f676a9ffe542954be144569c0 0x4900a3e57070122a2985cb08fea7ff81c275490504ca552605cf8ec0614841e6bb0025128e5421fa822b5208a190f88b6a0436b62aa0b5a00150b7f81531735a91903b17de034ad199ca7429caadd6027ad281e5a4d04ef5f385ba80587ca01578092b141c52c55c2e07715d553108676245a942a314c8ec379672720122008a 0x96ce21daf6582e3011d9e2afb03e2e434046a282836bb7152f11010aae28dc188fa0d9aa6a84040114ad5f99431704027964ab7a009d530e95fe54400501148819400fe023a592cec99c6a20caa2ea027ae841d40a04cb0961cafc8221417f802299400fd741f409540c4040395f815aa57295ea0caadc8c61602d168204a9c) (l 0x3a6c14e6c3dfccf504d4de50014fff00fc8e524ccef08bc4404eabaa810898a41153e54583660500352a54ac50a15744ee19245a86aa1d290ea67ad6691d87f501c045e6800c096a0a6c13db5ae002973ff1251493518b66c2310e55aa8520764a62f0e4344f750c0c95cd6843454759d442555c905de01ac387f3c885008b2a 0x507144553dd402c460ac2b57f47e436d7f01883dd50250417f30515136925d5933b14a05289402504ff47e47f0873f0188fa1f702353180fa8687f0873ec29ce0828fae49028544da4ec52814a2500949d582b06fcf25013c220933d41351006f29c60028f4a1a1f855437013aaf0893f2d542f5160bba7d8bb20f97c00f4a16 0xe07851e01178f2a4a289ca413cc12e94614132794935135473fd0185ff0310475a900caff0fe8c1260530094d7f8153067f5fd2fc872f5cc15d9e8bef17d4123b46782809ffb15e5a42858105f2980a76aca62329eea20002c025aa84ea7d2976a2e2952a55aaa7fc17c4bda1e5fd45585e921c5e1fb1795690a14be53014ed 0x8189472ab108c608861d052a593a28b29f6a0ba826a280ce1c601f82fb15d4a952900600a1863af938a0994ca55a95ca4303957cc2a5a494800850e15dc124713c5352355f2c0a55cff80b6c444e003958641108630a9de076a297cd844152c60248c1a0ed45214a858ad67c468e0e6a719ffe0132844a9a2a91862b61b24fa8 0x594a35275413cc94cae278aea542844e31c8045273554195338722984f314900a1984ca7f34701221ab249914c82ab8c7a639246ec6a489c2d5ff9571f8318834389e490b142f53f94ba50d14024e28264ba9e6210b3cb21138e02e602b51514b2044a2311054444082fd60008862d74451f45941a50a948a17aabc0e2d8a50 0x65482650ce08026d4c2537550252f54c352f14c15309bcaa9c6403f191402293cc72716513268560fea31a85ea63aaf0069447520b444c50656530d0bc0fe50bd7f32a54b052794ea5147c4c50d9604044fff0b94d2798c5acf008843405cb518c4a7e018d841e06282aa57a922b4306250b94c67dc1295923b0295095434124 0xb93aa09acd10112b590115275422000ae204551094a25205eb0126b61894a063a064dab89e27a8faa163a3eb17b864835d0c9f5330010ed482538e728f282422443e43328263c80594222f466110c06b60ced9741a286ab290016b30d15fad0a5d0c9c500860a642af01394495aa1010340c46592a5f182fc37aecaa70fc1350 0x46841f0880ca99414c2ada24d0ae0d6848b5f00ca8443dd401490074f00556470b1c242d804549c5e4c358008375445c86560098481a047e0365615437540cf852ad4af52a5422032be33e633e8e576792c6e81b3a81cd888a0901949853c832abd02233899b5d9669235837b5e80ca844441590005da0af79eea03fb845b0a7)) (n (l 0xacf86b780fe3d0495001078ad5276b459d117021488514980a163824222110148752e7c2b529148282a9c7610ed49c51bd4c22728deb0d60eeeb02d43f00161d4ac53e94b156a53509a74d325f00dab4a824f089102b21f2a03f826a010155f316d79435ae1638a41e53301138c3d504d248608aa1b2be62d2978a57ab446913 0x9866090162a3138cb65147ca4156a1da960ad98e4a1eaa064910052a97ca5da806d35a3ec072ad8254ffd2650da35e83558bdc00546b48b5e8be01f51014cc068a90a968ba19f2a33ad1844944051c143c518d511704c023d03c52c54b052d141e5088651ae415600a5201216c02ca50ab5aa7435881edaf8075422048500d5 0xc02156d11bcec99981d85daa46a5b2e867da8d2a572973e016cd568389f96c9020b40152f48b328be024042ac99981d85daa46a5b2e867da946a34a826a3d0cc0cca122970a862b20a3d0b352c9451f0f94a288b95cb17f978a5fa824401c6532dc6a0038bed0261c4ad8f301550494105cccc40e833011aa16a630863628225 0xd75091cb1be4dea357e000b8a69a96aa0b28c43f510142a04ca8869ac000b96b60048e2ec4070a172b78ab604c4e151015505950c70095ea81b71edda105468534a22e090884c0091201605a2886a2ca96ea6aab1aa5900820b3f0e43748e071c947616ca7da8d2adca388dc2be839fb6e80251887d1b64d07a35b6a952f5e95 0x458ad106c82caac001100682652255fa7582291170305152a95821c4af1048c562416c864d219148843259a8441271048bcab11483ae2f2aa4121908924a75308e9e4c2885bf40129c452b99c453d19c4426c29b4a49201cad518845944625ea8a4ca510a30bd1109a6a19b4c22f18042271a844e350495ca11048045c54994 0x42997cab3e956e4271d38c8b07c418542c52287808f514d4a41c2a0600a0bea014884462a92e7db851994f26950b8416540b2632b14492412c148804695888241fd9441b704805ba6601755c54e222801e20638dee1a3c8e1208d4035d089588baa801a4b54044292a5ca55ad26b01821c6a1924ae4e2397c965c3451c14ae1c 0x492d9309859416402e2f80aa8200c80949567d1d148802b532b3f1cead5f72cab6e311d04397810a53ae1030e4501d39e9ce477a924a0140944c21168c65520baba513215ca478439aaac00ca530c8fd0e157317b872d459e47ab94872f0b14a40c40150eca3c29901715f006422d653725264a21041c4ff5705ba9a6a29ba6 0x52396ac043b0c9fe2ba0d0a052255458529072a9cea106d49790c6751cc4492f75d2b800a55825bd50cbc52231a4b0552e9290f803253823946a56f14020d2c24728908b8542697593aa8655751140ee8e9aae8e923dbc2c519948a122a49a8148f20aca520e3539578677c03034ab76a910c82462690654f281548a532d100b) (l 0x1df40938d7008842a1900b8ceb17b06843bc9c22984fc920170fd4870251a5520194dd30301f59484425f7752907713b680c404202d1f44c9d8ac908925e116d12d6b826235907d40239b08c4b9f01d5661209769304124ba8040c405a7653b087d 0 0 0 0 0 0 0) z z z z z z) z z z z z z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 53 64 (BR.at allData 6 96) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 64 117 (BR.at allData 21 779) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 181 (BR.at allData 34 289) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 245 (BR.at allData 34 709) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 309 (BR.at allData 35 197) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 373 (BR.at allData 35 813) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 38 437 (BR.at allData 40 724) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 64 475 (BR.at allData 58 821) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 6 539 (BR.at allData 72 62) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 53 64 6 96 h c1_ok
  have h := step 64 117 21 779 h c2_ok
  have h := step 64 181 34 289 h c3_ok
  have h := step 64 245 34 709 h c4_ok
  have h := step 64 309 35 197 h c5_ok
  have h := step 64 373 35 813 h c6_ok
  have h := step 38 437 40 724 h c7_ok
  have h := step 64 475 58 821 h c8_ok
  have h := step 6 539 72 62 h c9_ok
  have hlast := h 544 (by omega)
  have hzero : multiLits.get 9 544 = 0 := by decide +kernel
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

end OMA.E107S95H3

open OMA.E107S95H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H3]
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

