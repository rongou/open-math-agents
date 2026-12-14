import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.
The case split it closes is the reduction by skhakim.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S95H2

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
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true ∧ g 4 5 7 = false ∧ g 8 10 11 = true ∧ g 4 7 10 = true ∧ g 4 9 11 = false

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
private def origPacked : T8 := (n (n (l 0x56e29a55b7a69a3eb37a18724663ef3798facde63ebb35497856829c48c0137cd9fb2af401cdef6bf3af417acde5b22a6c01237c4ee29241237ac4ede924013cde861cd1a3a756863ab2f55d7c698e9d161afcdbe8e1d1583458ac531ea6eafcbde005f37a3a7468 0x48df3c013cef869c8d4017abc048df355dab69869c8da1872455b5f2ad4b7a5983048dd5d7c688f1d62d3b6a4905e2b361a7246004dfbd071345971da6e7fcade4e5e1154b8a69636b26c12378a0d1a2b25c768a8f1d26d8eac9d1eb37be3a7456971da2c134567 0x63f3af50713240048f3837adef0deaf791634259b9eaf63dc7ab9ff2f781237ce008f3797ecdab04d22b03568ac4ede1263c768b5ba2af4178ace8a8d1623ca49b0048eb001237f0048df807cdef01eb378017acd931da6d6e7abd048d59d4b8a59048eb361a7248 0x5bebb358fcdbe8a9d5a0137aef4f6ad26273456821c48e1c7248869c9140137cf004def26f7cde004deb21a7568048deb80378ac56de9a0178acf05eaf795dac694ed6925397846048e2b037acde048eaf00127ac0df37be5e7abd9ffab34017def005f3bc01acde 0x8a9cd623e78bd575eda66f7ace04d15f0017ace5b5f26e1c734a4184d161a7238048def00acdef576326c178def52de9a54c8a9b04de2f22a346805f37bd397856048f3bd5c8a6b829c4953d7c498f1d1a837acef005e2b21a73480d159f16d8c9b05e337a071235 0x55a2b02458ac05eb3be071456049e2b24a756841c8d1407abde4689d222c758b5bab2f54b586997df3793b7a469feb379051324005f37d6e7cad869cda15e8d9b81c49164c759b8728de0137acd931da6817abce06b37be1ca78b04922b22c378a0048f3c0123cd 0x4f37c023def8b0d628378cde869c9600137de0de37bd4b6a598f9eb363e7abd0de2f794d7b69861cd1478cdef005ebbc017acf04d19f23b7456869cd612b37465b9eb367ea8bd82848de3c768a05e337e0a13785ba2b360a1238571e9ad4d7a9b5beb3781378ac 0x831c4d437bdef829c4d54dab691eaf7be1a726841849156e8a9d9b9eb36187356575f22e1c738a1e2b3793d6b5900deaf16d7c8a008dfbd6e8d9b535e26e3e768c536ad641378ae4ace124137abc5362a6c12357c05e2f781238bc8f7126c01237d09eaf7a2a7368) (l 0x9bde2b26e78ac4184c913d7c595b9f66c0236bc04d62b15c8a9b04d1a300237cd008df3e0b12378f1d6293d8b495b9ea753d7c5852de9595c7a6883048e96e8cbd57a3276173245048eb392b3a488fdeb3807acef829c49802cdef004b3bc0127ce8f1d16a1c328a 0x8ee95a50723568b0da2a2c345808debbe0c71230048e2916234546894e00127bc0049f3c0136ac53a3274037def9ff2af42568ac9ff2afa5e769d004df392c485b049f3783568bc8a8d5a23ec7ad829c4e27feabd4ede9152a36488f71e2e5e78bd979eb366e78cd 0x4a8d5218facbd0d337be5f78de535f1a61c724a8a9d158378cef8fb1ef55d7cab579f66e5f7ace531e26c0378ae869cde13b58495b9f2f40238ac8edd5a21ca3564ede9654dac9b4ace9263c748a4f5f1a01378af04deb3a4d769a5b6b26e3c756a4f62d64123acf 0x63b366d8ebc9d4eda124127abc05eaf3d4b7a5863ab66d6e8c9d535f26d07135605e33be5d769b8edd1620c137a048f37801237a8b0d62c037ace4ace9a027cdef004b37e5e768b004962a2c736a004df7e3ed7ac931da2a3d746a9371a6e7fc8de0d162f14b5a69 0x8d5f20ca3789ffa3340378af04e2b3a1c75ab871ce2e187235005e2f13d6b4987288dc1237af08deaf01237ef571aa6d6e7c9d465e0d034567e871da296e7cab8728dec12acde87708dc1356ac8771eac1568bc971daac1237ad04d16364d75684ace95a071236 0x5ff3af51a354857ab5a62a7569a3eaf783468bc979da300135ac46ce09a3e768a536b1a52b485952da1652dab499b9e2f61c72365bdfb361a34588a8d1a4013acd8fb1e340348ac975e2b25e76bd829c5625e768a048d5fa6d78ac536326e6e7abc579f2755d7c9b 0x8fb526e2d349b04de6f23ecabd8ee91622c348a8b28de21c237a830c49c03cdef0048fbc0123bc8ff2f7a2c368b4b0e9ae3f7cde4ace918012cde0049f360a71284188d14378cdf5ff36f98facbe004f7be4c758a9bde33a1dc24804933796d8a9b861c95a1c728a 0x67ef3794ead9b1e2b7be1ba5678b28ded29385604d16301359bc8b0d1a24dc69a04da2b00237ce4e959264c756863eb6fa3c759b8f1d1620d12374f6ad594c689b4f1e95817acdf531626d4b7859531e9ac137acf4ace11817adef85cc9193d7c56871de293d6849) (l 0x87289e21ca27b8f29e2e1a3468004eb3a5f7acd465e0d65e78cd979e2b013457e04d19f61c734b871cd221c723a871cead3dac59049159c13457d871d62a3e756a8304de2afecde571ea2c0178ae8728dad6c7a8b8728e2d2b38458f9d6f53d7c8b5b5f26a8fc9de 0x4b5216e5f7bde4b569265e76ac871c8d64e76bd535ad654d6a5957a2af55e6abd4b529663ec4ad87709294ead694ad29623dc4ab8f9daf66f7bde869d1a12d6a499bde37a2874564b62d243acdef004deb80137af4f5ed623e746a8f9d1695faecd4b5ed263ea7bd 0x8b716ac25abde4b5ed613d7b498b9e2f40127ef01eafbe2c735809e2f7a2c7368095a2f17ecd8b0deb37c3456ac870c9612938468f5d1695d8a6b8f9d1b16fcebd8f1d1ad5eacbd875c9214d7c594f5711a5f76de97deb7a5f78ac4b6296d6f7cab458d4923c745b 0x8bb5e2c012def8b4d228037acd00de2f12c3a69832849c0127af00ab37a2ca36b00ab37d2d3c5608de2f0037acf0049eb823cdef08deb3e3ec7ab46ca1190523144b0e9623e76ad939eb352d3c688f9d2b23e75ac00df3792b3a585b5f22d1a23488f9dab12d7c58 0x5ef7bd4c7a6885cd1583469bc8f711a2071246870cdea3a746905e2b793b7a568f1d5a12978460496af12978568304dee3ba45742ce9a54c7a598fb2274123def048f37e2c349b4288d614c7a5b4288da1063412821c4922c35688ff1eb8078cdf01e37bc078cde 0x937159c134cde8771e295d8a9b63eb2781348bc04d26f23ba56804d1a341358ad008df7c0237de8305e2a3d74588f71e6d07124583448f00278ac8304eae3c769b8f5d6323c75ab56de1a41358ce04d62f16dac8b048da281236ac8add5a20c14578f1d2ad3d7b68 0x9fb22b61dc36a4f5e9653d7b5905a2b3a7ed8ac53ab26c12467d04919f0168acf4f5a9658eab9d871daac0236ac87295ae1c837b5b1e26e0c17ab83046ae1ca78a8f215ad3b785986e95a15c8a69008eb3c023abc008eb383457cd04d6af01347cd5fb366d6d8c9a 0x53ab2754d8c5904d19fc13467e53629661c72370d159fe1a6358008d9fe1a63685315a6e1b7568871caae1c856b4ee29663e74bd82845e13b7846471e15a0ca178005e2bc1568ae005e3393d7c695b9eaf27ea8cd5bdeaf14c7a5605ab3793b7a4804915f0023567) (l 0x4f5f11803abde0d15ab93d7c4583284dd2d6b494f1e9193c7a45870c9e8013aef87709e23dc568004eb3e1a35684b5e12403456700d22f10713144ed69193dac69979eaf14e8abd46d60d11c7a3453a2b3413457f0056af25f768a46d58d012357f539eaf64fabde 0x4ade9655d7b68869c8dd4d7c6897de2b93c5a4697ddab94e6abd4f1692d1b58245baf2763ca56b871ca2d3d5b68004d6f13d5c6897ddab24c756b8edd1a078bdef939da313c6a45004daba6f78ae4ad29664c768b0491af23ca68b004daf22a7469871c9aa1dc26a 0x576b26e7ec8bd5beb2f66f7ade937162e4d769b975da2d6fadbe8f5d62857cdef4f5b1156f7cde8f1d66a3e74ad4b5296e4c756a004d2b23dc46a869c9591a352804916f25dc69b005ef7a3ec5ad871c96a1dc25a091a6f19eacbd975da2a4dc68b1e737be183256 0x8b70d6a1c73584f5b1652d6c588b1d5a22c735a97deaf8027cde09eb7bd3d5a494f5a92427abef0962f791a23388bb1eac3459ac8fb5e303458cd0d162b55e7b698b4d5a14e7b698f71a2e3d74ac8fb5e2c0138ac57631ac37abef57a2a755d8a6957eb6fa3dc458 0x8b8d5a812cdef8b71e2e2ec78d4f5e1252d3b684689d603468af0eaf7be3fe7ac8fb1eb20c237a08deb78237ace4b4ed623c756b08eb37a3f78ae821c4992b3a698fddab93c7a68004d62a3f74ac418d4492d3c588fddab20c21374ace9653b7a684ace9163e758c 0x8708e28238acd8b1ce28238acf08e2b3a3d78ac8fde37a3f78cd4b4e26801238d8f9e2b12c384a8f9e3361d237c8ff5eb00123df0048f7807adef01eb37e3f7acd939e7352d7c56821c4962ca3798ba9ef51b2746004abbc012acd8b29e2d2c3a5600debbe0a3127 0x4a958e0178bce83049ec13cdef04df37812468a04e2f781348ad056b3bc12357d048d6b15c7a6904e26f21832464288d21072346095a6b10b586904eb37a1a3248049eb363ba4590d15a292c4a6b4ad295801248c8ff1eb63fc7ab8b0d5a98faebd08d62b22c338a 0x9729a6e1dc35804deb781378ad8770de13d7a568f5da281237de8770da14e8d698770d20134abc5362d660c149b8711e2a3ca78a8b0d1ae2c778a8345eb014cdef5ff7a281347de53e2a6c1368ce04da33413468a05e2bbc1356ae4f1e9663d758b81c4d58156abc) (l 0x8771a2a1dc34a04d1f3a6e79bc875cd28134acd05a2b341348cd9321a6a1d768a04daaf016acef05aaf3a0c118a8ee919e1c83ab008e3361ca7ab8328dec18cdef04e337a1ba2384306aad0c14ab8f7166c1457bc4f6ad18356def41c4d181358cd04d62f4135acd 0x562b34158acf0562b39061523465e15a5ecabd4ed69a415abce008d5fe1c748a04e2bbd3c78494f159250b164983045ee0c1379871d5a10a16378ae91621ba35600633781238ae0d159ed0d4b1c87291ae1ca5ab05b37be1ba3588728da21ca6ab8770e2c3467ce 0x830452919784586949225ea8bd0056bbd1c5a348694da11a563841c4c551b7a3453ab2f401567c579f2f61ba346055a2b4138acf869d159197846869d1a61c756b871cde21c737b005b37a0c636b83045a004567c0d26f3a1c838b006b3bc02367e008d9f21c6568 0x1e2b38078acd0115fbc0457cf0115f38036abc009eaf00279bc0091fbc02467e008de28014567004eaf001378a004d9f801357f004d5f801357c004d59c01348a004d1f00134570049e2801257f00495f801257c004959c0123670048d5c01467d00519f14c8a5b 0xd15fbc3457cf0d15f383457bc09eaf382457ef0915f382457bc09159fc24567e09159f02378af08de2b82378ac0515f34126abc04959f0124abc04926f01247ef0491f781247cf0491f381247cd0491ef012467f04919f812457f04915f812457d01eaf3c07abce 0x4ada9252b68494ad69252b58494acdd252b36494acd5252a37494a8d52529784546ca125197825465e09117235645c8d15072314226f7bc7abcef1e2b3bc78acdf115f37837abcf0deaf38378aef0de2b78378acf0de2b38378acd0d26f78348bde0d1f3783467ef 0x63f366d8fbe9d63ef6798fbc9d63eaf798eac9b636b2697fce9b5bdeb796c7aab576f1a55d7a6953a366d4e8c9b535e9654d6a9b5356a6d4c7a69531e66d4c6a9b5316a6d4b8a5652de9a14b78694f5ed213d6c484f571213b5a484ae29652b8a494ade9252b7849 0x8f1d22e2ca49b8b1d6ae2c73ab8b0deae1dc247870deae1c378a870caae1c3257870c91e1c24578708eae1a7278869c9261a327885cc95a172456830915e0a734881cc55a07314581cc49a07312581c915a07214681c851607213581c44d58fde9b63f3a758fcd9e) (l 0x51f351b6834829c5a003457e532295e8fa9dea3aa6f67feabc9ffa2b27fd8ac9ff22ba7fc8ad9fb26f67dc8ac9bdeaf25f7abc939e6f63f7abc8fdd22a3ed78a8fb1e2a3e7abc8f9d2363e748c8f9d22a3dc78a8f7126a3dc48a8f5d2323d748a8f1daae3c749a 0x828c5e21ca28b87289e53b7845579eaf55f7ade86e89267fabde86e89612d6b5987289ad3b68458ed91613d7c6b4f5f16e7fa8de9fea3394c7a67579eb360c117a049e2bc1278ae870de2c127aef055a2be1dc78b83044e81278bc00d15f003457d931d6680157cd 0x871c92d2d4b59536f1a52b486952da9623ca46b4f1aa2d1b38258f2916d3c8a4557a2b360871340d59fbd3d6b48468d96034abde0da2f394dac68830491e1c32378f7122e1c726b8f9daf13d6b58468d920126ace9b9e2f12634454f5b1621ca2460de2f38123aef 0x428d51a3d75ab0d1a3380246af0091f3c348cde9ffa6f40138ae9fb66f56f7eac979dab67edacd8b1d26c249cde8f5d15812adef4f1e92d2c7aab46de8911b7a264b1e9a54d7b680d5a2f52dab594b5e9263e758a53a32f53c5a488f9e2f02467ef579f2b64e769d 0x8b215aa7fe8ad04a337a4dc56a8fb123412567e8f716ae3dc58b8770a28128ace8fb162e3ec4570d163394d7b580d16af14d7c588f1dead5f7eac53169ad3c8a4686dc9193d5b48468d0a25e76cd869d160125cde8b1526d2d5b49871c96e1b746815aaf7a0c735b 0x8f7115e5e769b0091ab26e78ad004d9fc0246bc5bebaf63ec46a93b1a764ec68b00933bd3b6a459771a2a4dc59b579b6ae1dc256935d66812367e87709e91978238f151a93d5a46831cd693d7a464f5e9155d7c8a5bdf2295facde57e2b7812567f531a26a6e79ad 0x531a16e3ed48c63f3a6e7fdace8fb1e2d1a3748464e0961c3568535f228346aef4ade1654d7c568f711597fde9b8f711ac3469ad870c9a01249bd870d22a1c34579ff22b05abdef8f9d1715fcebd57eb2f65f78ce979e6f55faebd8fb116a3dc45b936162c1248de 0x515f3c3569bc5ba2a6d4ecd69049337e3d746c4b1196d1934255bf36f96facbe5bab66d6eac9b0091f341246ac004d19d2c4a5b875c92a7fd8ce04923366f78cd874ca292c8a5b0d1a3352c685b868c9a03468ad8694918015acd975dab16f7dac9bdeb354c6a5b) (l 0x8b9d6b62ec7ad004aaf0037cef4f5e9267feabe0049f7a2ec3ab874c9615e8a9b539f26d5eac9b57ab66e3d745c4b115ad5facbe57f36f91978260d16b365f78cd535626e3dc45a579f6b12c586b869c9a61a32584b121ad5f7dac464d0982468ac57b35a4245cdf 0x4f6b1252b5a4800496b12b3859829c51801457e00515f11a254808d6af024567d008e2f0349bef09ef7bc27abcf57aada66f7abe4b5f22d9fbede871cd692d588b4f571252d5c68831c4960c712646899222c76ab4ad68e12b5a4697ddaf22dc7ab8b70daa1c236a 0x829c8e027acde8fdda28078aef8f9d5b12c3a46829cd610623144b0e9224d759b531a1652c3a684b0e9668ea9cd4b0e96d3c7a5b575aa6d3d5c69829c4da0c71364ada9212d3c48831cd623f758a8b70d623f75ac536b1663e75bc468d518027cdf8f9d2761c745a 0x8b70de22c737a575e9a22c35ab575e1a52d7b6893715ed2d7c6882e8de00abdef8b0d2ae2e368c0159ef22dc36881cc5180278bc08df37e2c337a008deb20871458b1ce2d3d5b498b28d6e5ea68c8b9d6f62e735a8b9daf22e76bd8b1da2e2c736b8b9ce2a2e7acd 0x8baa3361a246808d5a28238bde8708e2c278bce82884de2ca38b82085195e7a9d8aa0de23ca468004da283568af0048ebe3facde832848e3fe78a5be2b343568ae8b0de2e2e38bd8b8de2a0a31284b229592c7a568ffab363ecacd00eb37a3ea8bd0048eba0c213a 0x8f71eb14c586b8f5dab12d3a698fdeb792938458f5da311a23694a8dd222e358c4b0ea6c35acde0048e6a0ca78b8ae8d612d7c6b46c99220ca1265b5ea2e0ca36b08da2bc0238af83288e22ca3680ab37be2ca3568288de11b2a4682884e21a237846ce11a2c856b 0x8b70e2a2dc457579f5a62dc58b8bb16b62ec45797b1a2c145cef08df3bd2c389a971da695d8c6953631a401238c4ee29593b6a484689cd82368ac4b4f1a51924468f9e2b4078ade8fde2b0078acf8fde3392c389b01e33bc023acd08deb362d358c8b4d1f22d368c 0x491f801247d00491f0012467004915d2d7c4a8b0da694e8a9b4b4e95a3fcade5be2b7a3fc78a8b4d1615e8c9b4ade9a52b7a56539ea763ec49d8f71164369def008f37d0723150d15a31172346008f3be3dc4698bb0de94d7a688b70de91c23374f5f228037cdf) (l 0x24d76ac0049eb64f79de935da2c01247b831cd2a4f768a00492340378ce8ee9158037ade00de2b63d749b414d0492b4a68829c4924e7abd004922a07112481cc49001247f 0 0 0 0 0 0 0)) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x89bc1257278a78cd127a456b13783569347c5abc569b137a017a8abc7cde1357bcde9bde24692459128a01ac59bd238a02342456237a013478bd68ab68ac469d2357012412373456acdecdef01277acf023737ab48ab7abd568a237c78bc17ac7abc69bd7ace459b8acd7acd78ac3789469b4569378a178a013737ac01239bcd 0x46bd569a58ac035701461368156801366acd168a013a014c7cef37ce023a89bd357c689b235a258a34591245256968bd015749bc0156158a2367abcd34ac134637cd3479178b358a05691247bdef235878ceabde17cd138a78cf468a234513565689346917bc037a348a357b46898bde0135459dabce6abc07ac47ab1abc017c 0x58ad68bc127813ac9abd8abd58ab457c3abc3468278923461234146801470347567c014549bd4acf69bc136a167c17ad13456bcd156c016a016c356babcf078c18ac178c017857ac018c012a015a57ab1acd078d3acd347d357d17ab1347157a23ac12491246358b137c23cd23591235348c9acd248a237d9bdf368a56cd8bcd 0x34513481358035645bd458b78af168c056a036a16ac167a57ce16bc68cd156a679c678c037c12380378045b9abc08ac05ac018a01bc0abc01ab049d7adf7ade37ad017d014d2379024747cd02350458069b05680689048938ac9ade2378027a3acf246a245a236a7bef238c7bde568c13cd123c2acd156968ad56bd56ad58bd 0x235c236c7bce27cd568b8ade237b23ab257c127c689a235678ad456abcef2489013cadef5acd59bc8cde67cd234c6abd48cd457d458a569c37bc68af27ad35685abd348b68ae1589378b01258abe89ac79bc78ab69ab67ac67ab5bcd567f567e567b457b367e367c357e357a348d347e347b347a2abc249a247c2349078a134a 0x467e457e35cd35ac12cd89be89cd39bc349a368c468b028a456838af37af37ae027c3ace258b268bacef367f59cd468d38ab368b36ac9bef 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x3457, 0x457a, 0x467a, 0x478a, 0x578a, 0x6789, 0x789a, 0x89ab, 0x4789, 0x479b, 0x49ab, 0x5789]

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
  bindOpt (addLit s (tri 4 9 11) false) fun s =>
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

open T8 in private def ml0 : T8 := (n (n (l 0x14a 0x1a4 0x212 0x296 0x332 0x68 0x6a 0x6c) (l 0x6e 0x70 0xe1 0xef 0x1b9 0x23c 0x138 0x127) (l 0x129 0xa5 0xdd 0xa7 0x5a 0x54 0x56 0x58) (l 0xeb 0x5c 0x5e 0x60 0x62 0xed 0x84 0x1a2) (l 0x142 0x4806146890640fd 0x100624228c3f086 0x11f2ea4d111a24 0x24d6ac1340715b92be 0x427c030db10e34cba8fc 0x12b04d037285071474abe 0x122f5ae9a05ac7145dabf) (l 0x109f00c284518f8 0xdd02909e89047ad6 0x90906e80304f18c64c3e847 0x88f806140288f38d3 0x47c5e9e735826cf738f12c6d55e28f 0x100444a34c50050 0x27d12ac13407f148abe 0x413e6e803a251a410422846) (l 0x100444a348238a3 0x13eb58f38d23d84c9381a0 0x9f6e50a100ac13fc67949abe 0x811807850 0x200847d1204634028c7e38d 0x10dd00708c4d4da923 0x423e890691a0 0x82303b0a21ec91b440f8af51138d) (l 0x46e803a2408c0ecf70510f628c3e2be 0x8e48e22851688ae4ff38d 0x401005048448684238a3 0x8f8974487a95f22313431db723b 0x27c4b97c3d4268639ae36a64dc438d 0x811c91222 0x413e6e84ba2408e23c2797c3d4c2911abe 0x427c03225)) (n (l 0x80200a090018690a3 0x4848374019120d208213cc984d0fa118f3a23 0x23e2351201f11caf9b71a0 0x27c46a241a67a80f980446238d82be 0x46a241a6488f526e03e27cba980 0x1004014120791ba00e890690a3 0x104fa241a411491046 0x423e25d121a13d411d11a3b) (l 0x40108f9ba00e34d120a3 0x9f1a4b58e49e73d84c8099a0 0x4010050160903c8a61ba 0x213e79c030d3 0x482944814c47ad6 0x4010050160906ed0b806 0x1122be18e631b9460 0x48040906ec038d20a6488be224) (l 0x847cdd92244a11c47a3a 0x2402048376724038d214448912847 0x827c229226e48042319f132b048db8d 0x200708a14c912d633ed748db8e 0x104f9bb08a48a1404626c67dc7c61 0x6ed0b8a344814630b8f 0x24689028b8e 0x4014120dda171a40085187c) (l 0x489f37685c0388d1a614c9101f2ea67cc0224 0x24020d32464d4229a1 0x100423e6ed0aa1700e34c51a24 0x9008120dd8071a414c91224 0x12981 0x1004014058240f2 0x401005016090348dd806 0x10240a242c5f014847) (l 0x24020481e63dc69041376724038a2 0x3ccdd8a34481455ea17 0x80200a0903cc691bb3ea11451a24 0x900812069041428858d422433ee3c148a2 0x47c69a16 0x1004014120798d3 0x20080280b048 0x123a08f006) (l 0x485317a7c1ba45e 0x90081245111e2445f11211311a11dc7ad6 0x4144479120c7 0x111284711aaf86311a36adb154460 0x3a2511a114f80bd26e8856801f 0x1263484f22502667a30abe 0x48040a611dc7029 0x100409224c6905313c89423b8e) (l 0x10248931a46ec5109e244804be00744a02423b8f 0x100409224c691bb144278912012f801d12847 0x121242983d17a79dba36d 0x8020493762884f00744a09c680990f8e315eb8f 0x204944811c9111f 0x9008124690a21e644d12047 0x4944826c1e92271e47cf7223 0x4988adbe2d09f) (l 0x248411360f48f8133fd1155cb8d 0x4971f1850a09f 0x2008124690413b61ec799094481189138f 0x2484144826cd0b8e 0x8020491a4104ed8a21e642489a24 0x8144dd8a30a43cdfd3444486d01c847 0x204908226cff03d71eb5d5cb43244afa2291f 0x1004014058150d2)) (n (l 0x900812469a2403ee3c8f09e00e4244b8d0 0x240204944814cbab8e 0x1234c29923 0x10248d3448e3c9111f 0x812469a2318c489c791f 0x24020491a6895c7812 0x10698a271c47803812 0x2008058248d3) (l 0x200812469041448289c791f 0x242485371e0f45e9b33e0dd15c9e7 0x2008224248d20820ad120a271e3411b8bd 0x20491a41041583944828c2923a 0x20080280b224 0x812420a251a0489c791f 0x249a171e7c160a936e50a0cf1e7 0x401005016) (l 0x24b8f23eb5cff2be88aae55a89f 0x40100ba2471e2886911f 0x5109e89051a3b 0x903e8944f0bd1a44796809b 0x4933ee3cf72c16e46815b9e7 0x480402e8946338f 0x80200a 0x802016) (l 0x4002 0x2401821 0x2401835 0xc2181b 0xcf781b 0xd8781b 0xde281b 0xc5084d) (l 0x1414813 0x14f6813 0x1499813 0x142281f 0x14f781f 0x158781f 0x15e281f 0x1588833) (l 0x1451851 0x14d68fb 0x2c23825 0x2400b 0x4000a 0x24017 0x44016 0x4f048) (l 0x1251289f 0x124da91f 0x6806 0x8806 0x1c109ef 0x1c51853 0x1cd68fd 0x341db11) (l 0x362ab0d 0x4100c 0x12d128a1 0x12d1d8d9 0x12c909b5 0x2701d 0x4b030 0x45c189b3)) (n (l 0x5104e 0x13c51a25 0x13c51b45 0x13c51bfb 0x13c919b5 0x8db69ef 0x8e119ef 0x8e2ab0f) (l 0x47022 0x8e09d 0x8944ead7 0x8944eb73 0x6d48eb75 0x6d48ec2b 0x980e 0x14008) (l 0x1e008 0x5e008 0x2422821 0x24d68fd 0x3c23827 0x3c139ef 0x3c13a73 0x3c13b0f) (l 0x3c13bc5 0x3cf883b 0x3c1da75 0x3c1db11 0x3c1dbc7 0x2600f 0x3d1b97f 0x3d689ed) (l 0x3db69ed 0x3e119ed 0x3dc2a71 0x3e2ab0d 0x4100e 0x3d1d8bb 0x3c819af 0x6c219f1) (l 0x2601b 0x4501a 0x6c859b1 0x4a02e 0xbcd9915 0x5004c 0x135128a1 0x2801f) (l 0x4601e 0x7c869b1 0x4b032 0x51050 0x95689ef 0x47024 0x4c038 0x4d040) (l 0x8f09f 0x10b1a9 0x13021 0x14027 0x23028 0x63028 0x1e03b 0x4c03c)) (n (l 0x6803c 0xb903c 0x5e0bb 0x1470bc 0xd7104 0x15a15e 0x29021 0x46020) (l 0x4b034 0x51052 0x89451853 0x28da2853 0xfec51853 0x14cda923 0x9807c 0x11c139f1) (l 0x11c13b11 0x11c13bc7 0x8dc13981 0x9db69ef 0x9e2ab0f 0x47026 0x4c03a 0xf69ca) (l 0x99082 0x9f103 0x11815c 0x4d042 0x9a08a 0xa20c2 0x9b094 0x11a16e) (l 0x738a0 0x738d8 0x900a1 0x6d490b75 0x16012e 0x10c1ab 0xa4239f1 0xa423b11) (l 0xa423bc7 0x8dc14981 0xa5689ef 0xa5b69ef 0xa6119ef 0xa62ab0f 0xf62ab11 0x4c896) (l 0x91904 0xbf97c 0xf69ea 0xe3d689ed 0x138a6e 0x186b0a 0x98904 0x99904) (l 0x99930 0xe355e98d 0x13fa7c 0x2f55fb8d 0x4d044 0x9190c 0xf79ea 0x187b0a)) (n (l 0xf89ea 0x188b0a 0x748a2 0x748da 0x910a3 0x98123 0x89451ad7 0x89451b73) (l 0x89451c29 0x28dc5aa9 0x28e2db45 0x48dba9b5 0x48e159b5 0x10d1ad 0x11721b 0x4d046) (l 0xc097e 0xf79d6 0xe3d689ef 0x9a08e 0xa20c6 0xcf0c6 0x119168 0x68898) (l 0x9b098 0xa30d0 0xb90d1 0xd00d0 0xd0172 0x11a172 0x15e192 0x1ac192) (l 0x169200 0xda17f 0xda1af 0x1601b4 0x16b222 0x11b17e 0xd7932 0x160132) (l 0x1ae132 0x11c18c 0x11da0a 0xc1980 0xf89ee 0x188b0e 0x1e3bc4 0x6989a) (l 0x9b09a 0xa30d2 0x11a174 0xda1b1 0x11b180 0xd8934 0xd898e 0x160134) (l 0x1ae134 0x11c18e 0x11d19e 0x11921f 0x15ba32 0x1c7232 0x222232 0x15e192)) (n (l 0x169200 0x1c3284 0x16a210 0xda1b3 0x111221 0xd0191 0xc8936 0xd9936) (l 0xd9990 0x160136 0x1ae136 0x11c190 0xd0946 0x11d1a0 0x1c7234 0xda992) (l 0x112a00 0x112a22 0xe3d12ad7 0x89622ad7 0x8962fb73 0x1185c5aa9 0x11da36 0x1111b5) (l 0x11b1b5 0x11b223 0x6d62fb75 0x1c7236 0x113a24 0x11da38 0x15fabc 0x11855fb8d) (l 0x11c225 0x1602bd 0x1c62c0 0x2212c0 0x1ae359 0x22e35c 0x169abc 0x1c7238) (l 0x15f2ab 0x15fa3a 0x16aa3a 0x16aabe 0x1c723a 0x22223a 0x16bac0 0x1bab72) (l 0x1c738d 0x23038e 0x81184c 0x1011850 0x2c03052 0x2012852 0x2029041 0x3c4f0bb) (l 0x6c4f0c3 0x6205c876 0x280138c7 0x28069843 0x805d90c 0x488290bb 0x805d966 0xd05d970)) (n (l 0x148be0bb 0x1f0c50bb 0x6b05d8fc 0x638450bb 0x6c05d90a 0x6405d894 0x6c88a0bb 0x280c90bb) (l 0x6d0900bb 0x970bb 0x67c970c3 0x288148c7 0x2881e8d1 0x28869845 0x1105e91a 0x2f44618e) (l 0x6c08618d 0x2f4d810c 0x2f4c8096 0x2f4d9116 0x288c90bd 0x488da18d 0x6d0910bd 0x980bd) (l 0xb313f9d4 0xb38ef27f 0x5f15d27f 0x69847 0x31cc919f 0x344d0992 0x6d023975 0x6d04798f) (l 0x6d06399f 0x6d04c991 0x684da0d1 0x4c823975 0x31c9919f 0x4c8689a1 0x8ec471fc 0x8ec8721e) (l 0x8ec4c1fe 0x8ec8c220 0x11da00 0x11da10 0x11d111e3 0x265111ff 0x3451120f 0x8d511173) (l 0x11da22 0x8ed12132 0x4395faa2 0xafc8c2a4 0x15fa84 0x31d53291 0x15faa6 0xafcf62d0) (l 0x4c9542bf 0xafd691fa 0xb595fa1c 0x7e9adb6e 0x9f9c335b 0xe29adaa0 0x68469992 0x6d04d991)))
open T8 in private def ml1 : T8 := (n (n (l 0x684da0d3 0x68469934 0x26d111ff 0x8d4baa22 0x8e51118f 0xa4c69aa6 0x34d19293 0x8e511191) (l 0x1111b3 0xa4da1389 0x8d5a1375 0xd095cb8d 0x8d5fc42b 0x1185fc383 0xe39adad0 0x1045b645e) (l 0x8916b2ab 0x8916b2bf 0x1ae389 0x891b935b 0x891b9389 0xaa1c535b 0xdd11c389 0xe396935b) (l 0x118609387 0x89214459 0x10a91c43f 0xaf221459 0xd622e43f 0x111208ad2 0x111169459 0xdba2f43f) (l 0x118208b86 0x140f848 0x140f84a 0x2c1284a 0x2c1c84a 0x12823823 0xc0d84e 0xc1784e) (l 0x2c1284e 0x5c2084e 0x449991c 0x8cde1ef 0x942384c 0x9c2800f 0x1400783b 0x1402181b) (l 0x9423850 0x134508fa 0x3c8f0bb 0x1345091e 0x3ecd69be 0x94f79be 0x3cf69c2 0x6cf79c2) (l 0x3dcd59c2 0x8944f9c2 0x47cda9c2 0x3dcf31ab 0x3d62271 0x14823827 0x8ec5d9c4 0x894509c4)) (n (l 0x484da9c4 0x7a0d68fd 0x7a0859b1 0x8ed0c0bb 0x894f5133 0x8e4f518d 0x2f4f5227 0x8ec5e9ea) (l 0x414f51af 0x7a8869b1 0x45cf51b3 0x8ec5ea1a 0x4cd372a9 0x9b9699fb 0x4cd642a9 0x2f5642ab) (l 0x2f55fac8 0x28d54ac8 0x4cda2b0a 0xc28fdb6f 0xe1d8527f 0xc29ba9ad 0x28da2b64 0x3a5c4b64) (l 0x28da2b7c 0x4cdfdbc0 0xf02159ad 0x11c9b89b 0xafd8638d 0x7b88d9b3 0xc39ba9b1 0xf12159b1) (l 0xc40d9b75 0xf18d9c2b 0x8956bad0 0xdb1c5aa9 0xdb15fb8d 0x895b9b84 0x108954c41 0x108a2db45) (l 0x89614c3a 0x89614c54 0x6d62a42b 0xd115fb8d 0x1185fd389 0x118612389 0x26125c7224 0x1004) (l 0x1120a309a2ed5f3725048e5b2460 0x15c7a240903484d84d1765f55f2d6 0x271e890240d0 0x8281231a234c129a1 0x1d1221b71aa49608fd 0x9120501a20950d93528ee35492c1 0x4e3d12048 0x4e3d1211f07a0a511922) (l 0x10c626e14029047 0x271e890692be23e3181ea23 0x38f092b5cf000f1367f9e2461 0x88a0f49109b3fcc3a2d137 0x138f4483491d11f 0x4e3c2485132277d1cad1 0x271e14c5d9f023423560c6154e0bd40ad0 0x138f448af88f22314411c0738c)) (n (l 0x891118bb3e0468dab8d05f181c5b6c 0x44888cbe08d71a23a30c22 0x138f44851d1d11e4462882380e 0x9c799f2444dc4d01210431d1c990 0x9c784933e4782880f719184410c74728d4c883b 0x271e124cf91e0a203d60c6126231d3f83b 0x138f4483491185301eb0630aa731e344459eb 0x271e8906923a44648823b8c) (l 0x71e12407ad61a27b081a93 0x94483491185301e4163038b1a230d601eb 0x8911197c71a20a30c22 0x2a3a24411c1338d614880879b4 0x4e3d120d247488c91047 0x12e3d120491a4479119221360f407bc43dc0bc8dc61 0x2a241a44789109b07a03d8710e2366c9c6ad6 0x9c7a241a48e911922) (l 0x2aaa24048c7b8bb8bee2160460 0x571eaf8919eb14603cc00991346d4c9b8c 0x2aaa2463dc63c5f186e2160460 0x271e8906923a 0x138f4483489100e 0x971e89024a230a6e304791f 0x1c7a3b01e4796b83b 0x21a48ec091221051815bad73d89b84c89a) (l 0x138f4483489138c 0x971e89024a23244e344791f 0x48906923b0a603dc6c60342e2c2183c 0x271e89069122 0x4e3d120d2 0x9c7a2401c4895f38c 0x4890698bb0a66d46801b71b181c59eb 0x144d98f71a260f5239) (l 0x29b50a23415f1ff12e8e160a92 0x9c7a2401c4895f2d6 0x271e89007122 0xd3246af96438c 0x71e0091200e 0x89024a2371aa496091f 0x9c7a24 0x944a2785e91e5a03489b89b) (l 0x5d8291a06d46981b31eb021108d21b181c5b64 0x6006836c6dc34e21c5e 0x4e3c9100e 0xf174afd68027 0x488da2bf02406d68043 0x1c789e01e8ed69827 0x1c7a2513c06d69843 0x8945100f57eb415403d) (l 0xa8945100f1a51815fab72cab41652a8 0xae3d128a201e348d946057eadcb2ad0 0x9c79221a4e30da460 0x151285113c03cd846105206d2d043 0x11289e01eb41c5027 0x48949100f1a46c0d946107a0a40dad0 0x2a255ac278079b28c20f4f71ea3c8479c5827 0x9c79223606ca30829036798f5047) (l 0x138f244349c61b4 0x4b8f44a27807a3b3d403569918 0x16b0a257e7a88c83d 0x138f244349c6460 0x5119f714b2023936 0x138f244349c62d0 0x271e4886938c 0x44a4884f00f71a0f5b6027)) (n (l 0x2a2513c03dc683d3d46c0d9027 0x244e34f502621e6d1b9029 0x71a7a8d902621edc88b029 0x24078d28c00f2111c57166d56010501a64461c5f 0x138f24434a302d0 0x1512ad614403dc6c603d49b9609fa07a6c8b902651e11c87abe 0x544a27807b8d3d4b041e827 0x1512ad614403dc6c603d49b9609fa07a11c87abe) (l 0x4e3c910d2 0x271e489c603d 0x271e489c6460 0x4e3c9138c 0x22501e26c14ac0 0x9c7922 0x12e3c5dabf 0x4e3c0738c) (l 0x9c780e 0x271eafc9b0d0 0x38f01eafc689a1 0x4e3dc6460 0x15c780f5a011c14a67 0x9c7b8c 0x2a01146dca300d257c4d94999e 0x138f) (l 0x434807224 0x86900e 0x11da243d84884799f 0x10d244814cfd9a0 0x869224 0x71c03c249ff78cb4441c45 0x869122 0x10d2) (l 0x8071a1 0x100e 0x11a1 0x912137 0x1224 0x1137 0x8912d6 0x891027) (l 0x1122 0x1445 0x2 0xdab8d6ba7c08d36c 0x912d626e0185e82911c0956846071ad74e2847 0x11193717ab423009b5260d4f481b 0x9b8bd36a2607dc6071ad744d843 0x489119370102f4060981f67fd6846071ad7469046) (l 0x9a8bd0fa3404c2d08b826c6981b 0x326e34f4abd 0x1122d617a0a4da9931023404c0fd04e095684606ba26c699e9 0x4464dc040bd5a1181499e9136110210d2 0x890912d60082f4050291a026168460 0x244b5a2280417a0a4128235a118560847 0x1c7aa836a26011ad08c2b044d921 0x137010b41c609b088480c78d2) (l 0x44888c474612f4e3445c22 0x36a2601dad08c26444d81b 0x38f244b58030bd0522387e9ff5a3181c6847 0x3e9b571a06cc5ac1 0x38f26a2f43e9b51303f568c6071a26e2e01b 0xe3c998bd36a2047dad18c0b011c1e9 0x1c793517a1f4da8981fab463038d1371758701b 0x922471e4896b004)) (n (l 0x8c02f43e8fd6e8b00c5807 0x1120535ad1805ead01a07fc22009 0x4dc029b51361100d0d2 0xe448684912d600b1805ead0 0x20d12053266e34f508e23488445809 0x8916b0091a4f01b7292 0x391238f3424896b460 0x1121225ad185e010d71034d410d0) (l 0x8915f0c7134261b9190 0x22471e4896b0058c2020139eb 0x722471e684912d6 0x1ce3cd09225ae0263009a 0x40c600c11c1c834 0xe448e3cd0922 0x1230126d4c8b89 0xe44868491ad61f826dc69b4) (l 0x44886cab08e8c222dc6c1a 0x11238f246b580409a 0x91935010118139b5 0x71a484c9abd 0x448039c79a1 0x1011803052 0x391238f 0x448e38049224dcf00f61ee320481101a1) (l 0x46154e025e02a8710680668d2 0x1c89004922 0x89111809246d64cf249 0x3912009 0x7224 0x201012c28819fe5ac685c7abf 0x225012c29e02c147666621b6f 0x44a025e0429) (l 0x12c2954b8b 0x1c28823809 0xbd2347c0da8318c0e2dc6b6c 0x3891047 0x44a025372d7 0x8947413138ae3ce1ac9 0x8944d8291a10a230b8d 0x44a26c69137) (l 0x3d318553b8b 0x7122 0x1c0a4238a2 0x3804460 0x7008 0xe8c009c699b5 0x746004e34cba8bd 0x1cd0c9b1c5) (l 0x1d181539c5 0x3a30046 0x7460 0x38230d3 0x7046 0x71c5 0xe 0x8) (l 0x4c 0x27 0x3b 0x1ed 0x271 0x30d 0x3c3 0x4e)) (n (l 0x4 0x21 0x8e 0x98 0x230225 0x89091046 0x1180912c0 0x460) (l 0x225 0x29bc1 0x88c91ad7 0x16b136 0x88dc7ad7 0xf00802f 0x4d91d9a1 0x15fad6) (l 0x214387 0xe3d69bfa 0x91046 0x122 0x1b5 0xa2 0x3fb 0x1a1) z z z z z) z z)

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

open T8 in private def ad0 : T8 := (n (n (l 0xe4141df08c40608b5713bc38c23522c098020e3ef846203045ab89de1c60049c0c404914a147740181f0894218609cd1604cee0121140241490908213073976c0099c7353989cb4696442463c9a10ea731f5c820a42613f0ce1345d00aee737ce7c08ee041720a00536e520887a1c941e0820a426067bac667273078b927c0a0 0x3134824004024e300c289eba01090827742601808f46d73983c9f031f99c74d1087491e81506d6110c0347ba2a839ce7c3a0818d8fae69048008049c6018513d740212104ee84c08f467022180dac8e47a0d00061f0222280c00beccf721d112862e32e207c73d1e8f8d462ec020a2062223e6d60b6c63714ce60f27c07cfe9a 0x37049f848597502600838c9c1b824c9443987c850be05c1780c08d0681b4f007b0f61b4468080483aeb63ba02d0d63ac9cc2d5a987302d0d80907552f435849a090a61d4449200d1c7213c3c230a0b1ccd41a4339419060f14a0064c082005ca504520e42e610c70d781a42451208ce5060f00e5c80087c3d0696bb008288188 0x8d10f7514611e1bc740298643e0ed22204f186794748eca870031d85793c8130950048bb029184240018399341705e21a3a008cf30494511e0051c048bcd72c060958e629c282f1782ea04c01149a3425d29ca20e72ee0e62a3c628cbb05e0f43001404b28606d3c430446917fdd4a19420954352e430088c5c2fc10c62138 0x9c400d8068030f328113e8361407586d1ca5eca4b10d7a17c048501547e7b9dd85d0a802200c14801aa40e8a50024f2a30ea09a44eaf383621e00c3cc9c5e30bc5158485404da2693b88340d80488f2f4244265798a28e82ec2e85e0b53886887abce7a0500a6190f82e82204f152074528010181a0683b691c024869e628a2a 0xa286fc0842995ec5317d0a540016a7291706321e14f020676efa090019302087d16a7520ef272051a083ddd5e9df0069720432892264823394183c5c8291404900886b96087c3d0696041762885c8b98a0380419a43704e06203c0914711a2488cc122417a298f4036022ec0a14ba05ad42598a5a06b5388620154094bcf7371 0x951fc628f22f58f1a0900184488c140c621aa00182900330b1014f9317051255831944e221878018799f8bf855af50121e25e92e80a460b00c025520387170110c30535a21e2d2f30911011a2488ce2006c46853a1d06d1ca5ec717c482f45302d03c1528025422cd035a9c435eb29d2f42f8090062bbeb964c0820481a01b11 0x356f93ab74ca20ac20c93e9bc6f80d58783ab1cdd32886a0041c624052500848f6a260033da4fc2b50c5b15c25722e6f9b1814018050f1a3ca2013a3ce21bd89eb4f5206b6a71e957717239a443c07c2682e0bc2a0148998692108fa30183999ee298603f17f3d4048148597a13ce9547b07990805d05008a15884a044fcf737) (l 0xc33dc530c02878d1eee124018638811043b45cc062a1822508412a80a608a8b64148373f7035192d15609200c31c408931da367e0164bde07c899480c3f703505630070ca43e6042c54345f00e6c232c17c69195e81bdae6bb1ee4a20ae427f8601a3fc21266e09c0c4447f00200890e514a390521110e20066f01a00c3cc82 0x224394528e4148444388019bc068030f3208d5be4eadd32882b08324fa6f1be03561e0eac7374ca21a8010718a412140082424261ed27e15a98ae12b91737cc50060143c68f28804e0f6c1dda981b0cd70164b778120b201844c2bc0323522832410a6452297ee06a4506488c1421e03e3de96257a340a82aac522a61a046398 0x1725ba80c5400422dbe48847c8028c82906e635193596d12cd7847c51266e09c0c4447fe25e42d901c16833114043bc4c20d96a8b440fecfac52bd629635228324460095609200c31c408931b3833e0094f781f22652030c6a0ac88ca43e5245f0521441e5ac5c22e0bc6070d1803e0850facb2cd1264e062223e18068fc0080 0x995ec5317d01a14a81c2d4e522191853e6706e60863280a1412badc8444610030e26100705c21881ee21844e672832882b083308241e1a402c0e0380f17c073f4dd3350f9010718a412140082424261ed27e19c62b88ae45cdf3140590c0287886a606c335c0592dde0482c8061130af00c8d48a0c9042997709200c31c40882 0x3698701a01c10001827e391d8518481cb7dd3ec9f541a028004bb4c19a7153e81748b9439fcc343065028a84fa48e1c0a0eb0da45ee2417a525a98f403611c77d12e816b088a45a9d12bc082c110f002007cd024120a500326041002e5282390ed8431c35e1121c8444388e50de0343cd4a04800c981041a01b11a5f880e182 0xe961508b188284620ba94b21845c25903470db67368219848c1439030c71dc16ea2e7d440b15067fa487e545c7e17d830117e8be41410212e8bd4e37a15b9c210a994c8b0f004a17880e01410083056027f4a1da45cfa8f140b80c840a82e514c0a1160da61c1280d00e08041809f938370af380578086017800621265308405 0x4123d414700a8c00305230860b00e004ffa38b45179b061a22a265fe5890b21414a38de1e0061b40908963a0481b434c3c7d054a84a8461a38b2c966b53c5eeaf38861805c4c5803fa98402403451f2091c5f4786f1d03a87f17262e1560c6e18088629a22ea8006068f30fda0a0a50530a0c13103f4bc852cc385ea10e23585 0x8188698a0c9050768b1a1d001e6a34894ae219e7032b0b3cd2a3a4b2a14008a09a1041705e024046a80060a400c02642c0c3379a5081500831d18c89a40880301a1705e303a2b10846b538780186d024225e06e80021e04818aa527199ee11ad4f17b806af386014c9a0b82f0671d04fc0f0180fc5e4809790169e90c44070b6) (l 0x502124a3119860a1560c65924cdc138188096482838d0e800f212ee095042093611ef63fa3521f3e35f0521762883cba4de45c178c0d801b827031022c40535609200c31c408931da5c7067e4351f80730f9190931882114b30e283241588c05070c03d62962029c0e8aa7dcc408228610502124a311986bf1560c65924cdc13 0xc226499b827031323329290a6064a008d802bfd98a0c032c018096493880e1e2085117400a40a25cc100bc20a4a408302b288e940ec7f46a43e7c6be0a42ec51079749bc8b82f181b003704e062310088a6ac124018638811263b4b8e0cfc86a3f00e61f2321263104261b241588c0507008601eb6202914dc6154fb91710410 0x8e0cfc86a3f00e61f232126310c01c41c18511730c56230141d0032503a8c02410c03d62187801907240d961c4a60e1400652288a40c94198357f02207c0cb41920c505a00d9800cc58a910300a3c37859740ea3931702955831ce6b2218a628012514148593005114dc6154fb91710416502184d311986bf29a2ac18ce29501 0xbcb558a0445c5314a001cb45da59b9f756440f819683207483d330b4aa4c59461d47262e1563e759948a014c2236122006032e2ff8051b06b09f667233554671a706620c8a62940039b6b68bb4b373ecac26d870e01ccc8221fc7f47a43e7c6be0a42ec51079789dc8b82f181b003704e062538288a6ac124018638811263b4d 0x550aa4b86a2c6119008054570830842404202b1e453c120612144011b8010d3509a1911a0d24ad12e384443384182b10833404906250ac258078440d147c03a064660682a30ea05c2acac8a014c223600333d244fe179c0b33919aa12551db59c69c1988881a28f80640e8cc0d05461d40062e1564228cf431c20afaef2eb219 0x638418398c6f30de4970640dc020570584548e06ea371067fe05010bc03080130af1a1ac8db40d044014100831e6053b00d1c7189c0f73110da3697f83650a80590d28655fc86142e85402c030af2360e66c235d18812b859125935e9816a7fe8e701242153298456011283b04020c0586b20102a0a60c83490dcfa919082cd 0x2a03d40e070a1c0e91c615448c28004a2146278047a00b0832498488100412e19159c085402cff10fafe8e70230f20a0cf0015f60df50eabb8010be49810adce5283081331a1b6b2002c679018a8a4f1e2bcef322f7210a994c158970de4320080dc160570dd46e20a000210935865e02648a9160c26341280d0730e21100504 0xa448a2351c0e84b13fe00e92e658bd17e0064ca0881cea2f73992265100a0802183632a0159ca8c032c6107220190f012de3940e26100719306202a0115cc00d625c744b8ad32418c1c8018c8c8911211871a3005920cc3110ce12a1e7b92189601e0800000506371bca201241c044a46c080148712068d01341181e1b18c8b0) (l 0x8a500cb0c3b9144cb80304ef015654025180888cb184438379a1e503898401c64c0480463189067208c044018b00383d87483d12c1ac07802a899180059119c810da41da8160062549401201b0c870030329b1640341e04778c61d0ec475a0c8752058016890c0880643a5010812068000340520046809a08c2066f07800caf 0x156e2851d12e1e095a648318391880001900f00a57584580601322146230e34a9110e3788041811790c087f5318cc350b65a45df5a22eb94a8499e63160d7519deb331e1c83c6b141cdcf0cd82290290346883c00751d0881f01b01903a006032274a91036ca3cbd10f0f4544988a68d6ca1625048e0f63305402880b0e6476a 0xbab7ce82f12a2057b38152338318140298ec128540b2150c2156691e866c0680f0166185f8318348a910c1e05101e452902051c3158b934a5444c22f07085093c8c239176563b04a1502c85430855bd0cd8c401a03c0598617e0c669c8f341ac0085182c0887207a3a4cc81c1880043c5146b00225347b072076094cc8022b98 0xd4740157ce0d800c530f2a605dba8cf4235d05e25c8e4ea401698c0a014c9399c5c862f32008a2d401ac4b8e89715a0e4c90320f34630461a6ab300d2c2a4003658940784310205040386ce0634a8a13cca200a85bb0b3641920e283845e88b805b305811623c91103e115a0c81d003018a9316015a06e94786f01291012c085 0xe943cc150794c00b33adec03c7a19815320f1a01aa364850e0330580792a60441961f00c8018747cef2ea6548ce028053cf0062c907f33a46aa34519a0780b18a1c810c0319200ce2065b3d532cccb6eb0c7795611141ea35801c1ec3a41e8960d603c058720ef5998f0f993341e8830d90648a8c5460a130c85fb88c5e86301 0x308e91ac0cf62104c3d41e99f2a03344887c00815639bd0cd86a01e6468c1d201088ac0c04990670033d0861026008041a01360658040681e1a026840c7806030c040906809a01026c148010c02060d03c3c478060ccc060780719304a0ec420460a3480c30162b43591ca120082a8004cd1b1c7085a1afe3d23759f19a07c1c 0x80d42d00e4d30a626c00be40c55457862342c0e49b1b30681e1032303c08efd0861026008150083400040591f28f501a832c4c34cc7853136025c6f30c422b08342870093b0d47f188ae75118c0a0188a848b480d31082458c4a2cd403c021e3c51da7c88619108a75330c5623020c50764d1170c019b34cf81f0738b06a04a2 0x346882183231c20c70c22cf65a967934980d2b40cf2fa48092045005e402084801e9381f0bd3a21ee4683dd484a41443022dcafe60c83d936586fb0db79169563c38869512c24594583c471cf3068e17a1c448330df2091ce9e0dc58804249c400d96665b759eaa4041aef2ad221652208ae661a6e82c78554310060aad5e47e) (l 0x26494017a56c611e1bc3cbc11544c90aa391d635c3c34b18e4dd2dc2d1ac22f00f385487cd2254404b78829866f2002cd0640901c91a08648c8d33e97d05687200e09408922ad6b8c01c1d2488960071b7b07a2390e567904952404101e8483344e1e97b9a2022c646a59f2b1c33850822822f1e86b3340d5bc812121a3e1006 0xd0a1c024c22ed6791c86741c8061026008a4d32004c80610260083ed0d8100bf1e02646780b0a64060101a3404d0818f024d0a0e75102d2a4479533f300b181402507621028c8c2400187204002c04de64d50910c32e378a0e19bb59844329660b024c54c08832c3e01903a20725a92930c220cc0f80640e8b02982a440f165 0x19181e0477a00b62cff47f2d180a24c009a00a659081012017e47c8f109c06a9b3c3f51f881663c298f20520021904d6392344462a4644a3a5bc04c843052f20640e48d1ff2231974b780431e6615ca0803471de2ce10649e80a3642a6183906902277080400b0ab30de866c1580d01e385a5444f239c82408771bc730712722 0x33281c4c200e1014d10320744116980580140d30c00e1c00c590d1241ea0012b30038cb80d0a20bbe812d28e60de105a4420834b998f00eb4eb860940e947624053440c81d008475a5a3e36108310060aad5e0804c0bf3482a6cf01540b0a61c82a1162022501a010f395502000c46c578612945188d0b6780aa058531b30688 0x3d11778b4ebdcb0eb189840981501452b2dab95568c4c009a00877b567d32d022a0630580c21300ba7ab0eb6a997484034c05926c2994184c864a8812010781a47a00d01e1e483021f234289d60e0e03c58759266198409929ad00012ac1ac1303d1cc3d8c081695223ca99f9b180581d002441034c3252405660039db088700 0xb1e8812d28e619a07c1cca2cd403c20df2c087d4cc310c56245321807ad0a484a97169c96d08c2392d242120e8426985680d200d202a6201a602c41902c9362109654841c882ad8c641acc283d34a3989611059c09cac3dd9652af937107fc1e1062eff0631832ab22188468771bd2aca24161e6d220780cbe6f10500a72ba14 0xf15f0587db90c03550c40182ab5782a13002cd48261536980724d8530f2111d83c0d20940680f08307049810f39009872f24287004a0ec42051918480031094fd72235069c43502c1184707a1e7b18a80f02119a034803480a9b4c41902c936210a48092045004975020431474120ad000550b4c841c882a42d6c6320d6614de 0x6a6a534a9a14cea66532a9914c6a36188030556af1306901ce62530a12b739c9739211aa10a1c0420462604442445d5343d5e72faa5129e4b150256802d8b3fd1fcb460289300268832023e478f600b19e1fa8fc5018e78f132c67710360e12a10854d13799aa10a1c024f23b0d44108d8388f023bd0e488bbc6e3787fb3cee5) (l 0x65530a9754b2a5564ca51526a924f9885be8b22b22b02b10e91461ac0d765208935f1d1ea8e546aa31516a8a544aa2150e8d2e86542a3611aea84541aa091c280f467086735d02a8053fa9f9083b9f54f8a7b4f13385483813d278b9e54f08ae53ba9d918ca7559f2739cc782144ebe2b9d14e6a72538a9c14dea6e536a9b14d 0x13cc24c9315b62aee2388e235cb153629ec52dec7e57e576163d628ec50def589fb4cb54c12c12c731cc7312b30eab5e16276fbafbaeaa554aaa154eaa6552aa910a6299064189bb133625ed7ac4add46849dd4485ac5ac5ac48dd45d42b7311f6236fb2ea054faa7953a8c454e23e563841822ee9b5e9f55f55889b10f74d2a 0x679cb3913c8e4566aa99662f6165af482a08459492259286c5e8879642f40182c75632b1503c068712288322fa1acb11540f988c0d40acb0d584ac15602afd57cabd55e2a48e92bb55d2ae5570ab74492ad956aab4559aac9562ab042e0b0579855a2580601807ed70162cefd2f23abd305fe62c6eae4799e6798afbfe956aab 0xbf55f8afb4a208a47a2fa479abe55f0af757b2bd55e8af35792bc55e089d577af190a2ee576abb15d6aea574aba15ceae6572ab915c6ae2570ab815beade56eab71176adb57f2fc5e41216d23510a4b655b08c156ba39511039d444b5900cad556a202530c8701f03c1bc2a57f8b4d5a4a9468c739771845a29da5a0acf49000 0x847108483ad30ed60b102c420a800f1c4882c6d24054d08388a21b56ad62b3aa4778a0e872445dc6f0eb16b6cbaf0584cec1ac86cc2a102301e287aa002c69632b1858bac5962ab1446d2c4d1beb12588ad1188242d614c3d2e8c3961ab0c446ac2d614b095842c1d60c9c660ab04581ac09130c051548a142530057faa417f2 0xd7e2d12411a07a18669c2b06a07ae489115ab012036b550c40182ab578983521b2ad332347b7e44938f18d4535e0c495e8b067f21420013fd202632047b7e3e8f5f058cf0f7f055273e0ef832861f1d9754131ebf2adaa0154cd6f43d18be4562b0840329995d50850e0346a9568164169103c3e6f119c514029a14b1e58ea11 0x6ab3008578428204142a2cb2841903a03e81e4352980075355eb0c9d1d491244d78d2a192934a68002442b08a8e38e2a0228fea00aae6098d0f9d6eaa82406d040a0e25884612022082a2828a2a0e26214242c64d29b3e01ae857304d865045cd650417430cc229ca8d2a8aac990500d0020023e11445c258c1864a91340da61 0xab1f64ea527549e515551c7e08c6b98263439b6a19d0d3d50cd8a518932a02020544d036b5c00ebad002098a40403ea63a31500abae35a312aafaac618a8a0a53286506516869a74ab80ea8f85e9177960060b1ee4e65269431500840a12041508504091641d1f0000b95a7f3f2a4d0f83e86a55200f2ca50301a96aac005f8b) (l 0x88220e0e029d04a065a8e2a8aa9181403400820a2887c03045d0e0a05a872a0152541c1cc04e589a026824b26c3a844085b0dc3d170156155895345038302b0aa9a002042eb8d68c62ac4ab1804e309142309022a847a31696ae3501f0580215060698b7bfcaaaa29a8b0a45024555d42413ea22ab50ab810a9601f0bd0182ae 0x198258919b8ae272e5e9130bd431502833ae503899512a30ca3eaa72bf104cda5cb91efeb4ab86033898a27aa26a2ea970aa12845e1221787f35e07000b88ad1218060a093395635591439508d04485e344d7996a681e0ac4f54515675321422f0e153954652309640caa5c2920e600222da8b2b99b14a6114924a1934c0000e 0xa64d427ff10172ac446d04c81d43a2e60fab70942849422ff1b1539536973e48d2e7a99324545cf0dd43950f14fe344475060a06281aac9a814cf167695af65013a64d40c5131d1c59d26ffd6204c91b40629d04a117f868a2e2d86b3ae7285cf09506cce166e91a59b2cd53e417142550d1594060a1a2e68a8e666b32598a88 0x4a7404628697aa5ab590765ecd9c1d43c94aa15202d59320ad8ae1a86a9020a02c06a0fc1dd6200dc04ce250360058008691c0ca32e1dc83850c151f5a120b95620262ffca813a099326ab1a81cb782b00529aa6829131d17eac2141020c97404d103203e87951d151e59733f43db8109a1f07909de3daba614a6501928cea13 0x6573d42b52c9091ed492573d746490a227c1216255542d557015138158199a2a46fe2f7d883e2be87c8faa9663cad66b7aad4e1120152c05a86a56709faa4482a55913054c55325d1103aea32bc64c2f6690a81cac9964ea244a850950682b8c185895350ad55c05434f43240785d8090a0b001003a1a0ad2858f2afa1f23e 0x5c94428129443341920c506082c50a055058306351231f809ac50f5119097d1d80160020dc1ad5b01d0180b42ad6aa91a946215a1b8a16d80e80c04952ceab52830d316969637f4ed02d000366264fe5d293e446976c0ad42f5a4a491104a3913c35c6b03728bc008590c608c28c935d21246b4741b372330ec006021727d9b2 0x793a883ab84b254a92528225b612841ba0d949408d01c0289128881a950651bd43415c60d6250d53f00d122c0d14d348cac004ad15b36a56800818aa39f100968d3900045d412217016aef866832493a0c105aa140180b060f4d46e3820ab2a96849900008867f2da41267fba37ea18cca401a45050882bf4a231728127554c5 0xf5073c06500d4ec024b154b13ec68d2b4c9a858b092c543150d55f83ac00d42295a64d42c593058ac3586aa190c52d6ba820a8affacaa1aa7e01a20dd51605434d232b1a7a01951bf4497681680008e295857001a8709d606ea9c0b2565b00c05bd57255c141cf2895a9505059c5ee37a8d6a4011557fd56a710aa2abba92552) (l 0x82792739240113519d40a0704910e4d65278d6149cd5d6ac8375aaa311d2a494a0896d81776942687c234072c36c03016f50000a09af0195535b4c7f506551bf077c03211ae218af70b26a8808f5a145e6a6987f46142c0046094c608c28c8e13aafc00006aba9248d06cd45002a2e6c4370e506ea92aa8a7008b465c2e43016 0x1a856a954acfa0284cc46766e2b91aa96077553152e506d593019c63089d44295f252aaaca912d547d50486403c4303701000000a0020768680e8a1a12f4300803e80000a16608c0b14b15d8106abafad796ba917770dcb47069a14aa782019512517b6573a5c8b46dc4f1b435c462bc9c20089a874866518096ad6d6b4b6e27 0x8271299da6bca9dc1c00e2aecabbaa6a82949a2d8d26682f54d08f51c83d07b51f54b21904f0d73624c3fa74a2f00218c11851940a9920d81f230809aec2b6407aa2f70e1442262872112a641645bce0763461c7b57d03eae247a350ad4ab54aa567d01426659f6759ad4e9820ed570009fd6392ac0bfb1ed5f40faab33123d 0xb298f44554067accd00469ead0c325cac64aa52a5532507d510fecd62c9b847c032b2836842e2a7881a56c80c2333285807c02eb283646ce9fa5341f953b47f18a2749fa6dc4d1278279270666cc8e2c60d843e1220e099dc89cad9527093749b2d911f9fa72440c07e87200002826bc42237ed705e058321210c6146470a050 0x4160ace86e292a55f9422f88b1877b826ce2ff7ebdbd2329185192a555a519176e46a7eda8635db16d68a85241d3f44528e4a672976a1b3746d49a83f800b542d8090f950c046ab1a0ca83a8eca392ee5a2812848a12aae8a9f20d8fe0225b01b51a00c0ca16010b715e546d288d57d01f2a1852b948832a0ea492914aa0282a 0x406850cacdcd1e6e01a954055583715cd30b540ea3f0ac6288cb0315c243ad67b92041551555555858ab78c132dd4b653a546351895325661593749d443d6425ea8050853f8c511d4d1199423509553d5a184885e1fcd789da0e04f1384301394b90004d79caa3817a55ed4505d78ef20ac7295aafca332dc5a1de117b057a51 0x28c63bc0e9403502943f52c14041130478402096d0baac9c4917744470a336d44651854138bdc8025808b06a5d28daa362a3eadaa8ccb4144d422f848ceab9286442631de072a012812a1b287ea581142d0000139c8cca8929b4a362bdc180bd28e8b042886a121a3567d4420284ca458157c8a2288870c7d508bc1233ea3401 0x72c8010afea39280000fe422164aaf3a44b17b90004b0cb211a54ea22ca622845e1118d64bd51a947215102bcaa4ea3ba9142d034aa44adba8d0b51829404418aa2220d4243404d0d3a978a8a28c8a303754514cd43400202112d360958155fd580518d125a1425ba12554ca875d1542847758eb395fc3ad705a88cad204628)) (n (l 0x2230aac1a8c69c17e5df10c5b001bb0121140554ec6f68f5f2ed502231a3960a02de91f9e1121303543d5960010c800fcb70a4d798cde5441eda1a25de12f4a212cbddd382ff1bcec4495f6b57dc384232ab834cac02aa5ca80ea5f05e27093106282aad825a1640a8aff8bc01d77645f2bc27083147a52154d97180bf2b02b 0xaad2cc45b52415185579402d40ae12447534cb62f4abda8f2a450be218da0091225dd1bea077c800241e9534354a4779447f51ed5c570b140058ca16a16a85cabeac8c25142859505502d51118c1d55152baa0f2bc609ad8a033d66252896a599a008c1c1cc00a74ad028d4a62a8d6a5f2906c2c9ca442613b8692a660023221 0x288432ec05e080b260c5586b125644372a21066240aa4228543d4d4aae6a0807422c12542a1a6919581d809dc4c654c1570598ff1b65df009a930aa3a1c8006c900042254107e44048f2a8c8985de9bf2281712086ad42850160c18201a83f0760267a78003602b288c50ee3b4902af198aa47291ea4cab6cde0d02b26d5a90c 0xc02dfd6f82400ba8201d02d28e4129403504a44a9d04c52b8698fc2b07a798cafb1a3178ec36220a88cbbe1bb505d65c0e8523cc651294255009b2010386e011474080d80049c5d295f0c802ea6bfabfe091c846a806a912846b350142d52e14b38bdc0062604578c85524949352755b66f06915936bd48a55796a24a2a38ab1 0xb03abc6442946addabc2a39d0abce091894b00054a58a38640f2f0a8e87e11706a5c0b6a09e09006866146a3d09052ed4721904f0472a9294d517801033c0a50cc608c28db32cd402212e1722652926a4a2bc6502a5822949e56d8302a38f59a82bbc02e54195a556c1495522d51d564eb22958d55f526143626480150f9374b 0xe368a66a99ca3228caac9930ba98c9b2e951c7579d1052695215241c12452926f3b1010282b404d06807351494ba54e95711609ea69b3ca2d1225c3a69d5b25b89c631a9b2e012a868018509547354cbf82d8162820060650b038ae9d2b313d5435431bc030569d5b254614cc5c08c6a6ba934a31ecbb5471c1331d593b4ac2 0x8c8e16ebc524c506c531040a0e29d86c87c82c03aa081f8291e28ad5091003280ea641685800004aa8243201e2dc020a1800e79d4a403894e2ab1aa042b20af96b53ea07f846aa9881c5ae04802c001bab0b42c00684bd11aaff041430090020000f9633ba968ea5200b30465c6c6ab20ae2bf108ee31caa2a866a192adaa750 0xc2311807551514bc51455b2698fc2b0102988a5f2a8024a1028a2a2f25a4980a8fb15ff1f94ee1006d141251785f38e5542bc0241f94ee10000920a6cb9c62d0184c82b1aac728fea070ea4601d14cf51d54c854f03336e0f4939c6a4e971892d41c1364314dd12aba71fadfa075f16841425bda76014942f02c19050e4218c2) (l 0x8e8970a47a90b955ca261bdd352906807551514bc56d8d51b453594be218e4d0246d80138c655365cd0370b083aa8f6a642f248363f8145474584431c8a35fdb630ea32edaa16c6d156346551a53354ce5191467519551c76c9c828cdb61940bd5436d178f47a38301914675195422e2babcf31870adeabc6a3f2c843b8c7281 0x9d8acbe4ac8ad2cc030bacb04aa6a050daaa4094d451a8dc1087ea9ece522be852b2c540cf0216205828719944bcba0a00cac20e5429a42495c576e55ad51a1c1a52eb060fba80400b2e95b85801c0396449aa1ca502acea4a219fd6b55b943314b2ffcea2266ca992aa4ab5eab9a4aa09f44329d0495df92f04b515543d4bea 0xa3c289c65578426444d4a2584e40734987fe0843283087032aa87aac84c85a1845d008aab2ab61a742b9e104c5ee3e00256a935b6aa3f04c04aa1537a28c8a551397995cc22b54584c46d55a3504014143b8c195715ca656d80406852b94fa509515c14542c4ae22f715d44258c17d57c95915a565d4223f00804aa150024122 0x92713f9d43c29e05450869b431ea16ad68e0189a7ca160020064ae42d50543032211e14f005aa9f2858008072f08e7102ca2918f0c64555a51e956772e94c8553d019e3ba9c2a6fab82a19aa2adbaae696a8260129647287a9dcaa7265d7ec00280d500830e181d2b20aaca8f2a3e39b4d8b8c0a27ad8c0087e9460eeac7a872 0x9280ea8130b04ead7549fe75283844c1110981151dc1c0ceab42af000a29ca04002c110e23e8ec75095442c21070e02221308428e067d59c5028091f82c11c5d3a4b3dc4f7114334c14055e990981c0cf2b3ea7620274aba45d1a0211f19e5e893c5ec5af04e854800e0cb2d90a21196dd2d90e8173e94e2a6b3a73ca1ff778a 0xa25d5dc608028592fd40cfeb5076b89028030b102c06a082acb2a8aa6120141374cc0571d483520554f55d10ac7d5395515559dc7e511d3fc119003b55d070598093b83819f51300199081920c4c2c0045590464ac975a584aa9cabd62167dc754114f45579da40a4e754486699a810a69d80aaa640193a00514e5110e328669 0x1524b0b146e1e6a5124f5e95454c80baa3ea592b96c6168075cc2566959852fd273e7930d40cf061c30445765563520d56772014d1504cea53a15ca50cd36502d54281a188f2a1c2b54381e2b09c803c14a0382bd72067d87f36143353c0160027100a547b51896c62b0ac80f6bc419e54c814a822a8e290564156a7a283be9f 0x46e558121278a9f2a94a37073d8a6c1d825510c0361d95513810a80482140aa0b01a8918fc3d3cc45033d5c570957372d41dfb8d5e704cc5548b98a19a87199daa213a89c281aa899b8ad2012762ac49750b540a3bcce8a9253944002095451850e1e4b4315a4aca98c66da71e1039a48153c08a2b30a1b2d68c4d4750b0011a) (l 0xcd5d570d5734e541303957299e20172900a33ad8cec9100b2f3882aca9902e54854d258283be14018588160352ba08cacdaa94b1d672ba2485520d432419a49d0c2aa122d1c90854304010a00c0584c41a95d14628aa232bb6acdaa94bb99cae4bad6c18f72272c40b00b947e0305181c2c003c512ee4c2964b25761aa5c858e 0x6adc01c22602e9eac4c0e06a15ab55055640540e14f04c224ad4ab54a002aaa8f55288c4e820ea05155556d08e9fe070119003b55d7669335987707034aad4a825e346c62ae241d555526955b499840a391c0d4a825e75aaac9c4f2cd4995261484519f678049462264072a99ae00483130b001002d2022e628a4dd53b55cd50 0xaaa8a8e2b8c03954f3ba4301aa5fcb13909810518151d250717b944f3b8427116354a131f5528d402dd3c928aea94aa09fc06b20ad54014d307d5833c94d97109f49231f8560f4f2dd5d350cc1df5494ea27ea0a2a2679a9c6ae9648a65e0cca38286a99c5edd3f0523c345db2459daa1a76723894bb450104a5252022d44388 0x54c50a853293ca50a9b6a0fa975a463f0ac0c67a789a85e098a4c13ea77a8145a88704e4cce28780263eaa24227d41301960b3419047c8f03003834ead429e2be1839ee928bc135034a262575146a77a8145a88704e4cce28780263eaa24228d4231f23c07069d5a85f0c1cf80cad5365c4b45028646e5581ab646287eaa1aa8 0x10327aa86717b9255653a8a1a830a899eea73ac25d21fa944a090287fa824b352c9341df564109935e0175943312d146a2128a4b21904615ae517826a06d44c4aea3c156a375940a872c80140e1c526604c3ed36008f78a3c4d0eed3c5eeea925b2084cb2c9af75143310149e523143f55455a80c8bbf0025a028557928c785 0x54b54bc5761433065622f1d4d3352f54ad5511402d401a52b84d63f043528956a21c0e07ba8f8c809af590021f6164565443566b3b02126b946f5ef509c84d4615aa020ae307083826eba86679a83be742b46d22e740ad48e528954e1c6b41a48e52354de500a24bc6012ebab68c4f802ceae6aae609a42a0ef9e010d55450b0 0x9e9e7b2b4868c02093e964219836b014d54bf52bd422a32a26be0af013846bd920a4729e000845092580822aaaea27a0995b409c9145021dfa4e3caa3c5232b03b0d25d4cf4f57d1c0a6567babb2a19834b197ca68a5f295ca095154021da89823a0b0010100701192ccb8c02d898ba1df26cd5b256c15b1552d21aa041eac87 0x68255458b1a0992502a2c488b5feb020b026dd432cb65d08150100983d9c2953914aa050a69a463f0ac0ec04cf4f3e9537530562f704962a8ea88622ee2866a4283ab316d944c0103c0fb2922b4994aa232a98ab0a13d048a8aaab0020b02f090b0b10f9a4c9452595622c00828644a914a67fe240a05506a2463f0761a6aed2) (l 0x801230c755b95a053716541dcac4298aa343994b8ce603ea11bc628a838049fab4100dc413d43d539158b52c888870368a0979d8f2d420fe52010fb0027c2b462f3c9411af90bc747c289486ddabea0222ea040f0184999a13c6413017471f8a9f2381b456d5412f0cb10108aa366ca7502045aa62a3130141df12154e5f1178 0xfea802d47ce42e78053a0faa9c2ac884e148010fe0cac7c4c6725d6e4ab94a9c28981393000879a8ee59a5450428a91ea5b15ff4453e0d581ca8f80988ba6a863a990a5b1a1500f66ea948950a328d0e102aa4a6914a5625548578ce7504c5ee0133d59155f5452544cff53bd54757495ce5070113f9693e620400c2b20da830 0x1c0cea21398390955035b88baa0c3d45e9a06020a8a284e4b2a0206ba96ead92936a41a9f58f8061000434a4ad106c17560c6be92705c72500886a00292a31a830f457a089c49c28244e0c8a74a83be11ae4a4f28d0edc01c204ad22b6aa32a844e60a42354056c2bd2f0c229630e850601faf9eb84208b4d3550855b80380c9 0x54194f65c084ebec21f17803f5ac0f8026009ba4c4350602f297027549e524d408172aad21382c28fea1404351bf60c05e52e04ea93ca0c05e52c15b0b25f5d0bca0c0b816050cb052d15820a486553296000306082921957d64376fd55230435020b1b8054c55d15a656dd50d504ff7409c3d141dfb8d5e719946873280908c 0xde51450baa3e0b65f652c683f51015b17ac01314f5579d624a6a96596c2554081b6a5daa4ea29539651b65511064ad40775df8996e8d502a175972a5a28ceaa31b556d9492eca09c0ed46755a8292081ec32d94025a2970a5b10f5269cee559955e753d46875992a2b17b8257656a146851a55b856e5462a729cc0704944d05 0x6007db7c34544756a94e65290d9ca854945b564941c62572579d4a80ece4cc2555159d5145566460ab2ca48380406d8b4a14a950a093417db48b066547072aca8b30de05a5f69350bad252c76058209ac005d94653282614294eaf18b2a2a28a0a262b2aa016a05da908b5707c2c89631380420000832b68d5acbc4ada96cb0b 0xa04e5b39f12e29c80fc0e3b13d66410cb1b1acf5717c28a85f810c06fd5c15f7d280a00072ef36e7c54515942c18659b9d6a0ef8287e5480154a972685412e3a845f2c38200422346a400aa5269c8c066aba920ede2946162956a386c72f6d942221f797ba9b676f1ee288b2d509aa41a90ea09856a5528640e2a88c0b3ae380 0x68462264070b671685f7236521ae59ab70e512fdab8226ea5028b2b6514e210a161be52cc8f521954655094cf77b543356542e518884127815e7d8beb5f52e396606c52194885fa51f8fa17ce88651b17e64aa2d3101423522811126467feb01b546e52e029a08c1c48abf2af91164a000b45f8d1dc71562054cc63228019605) (l 0x3ff4bf95670355fe17eebf65322c8070bfaafd1359e852a1c12d0aca1614e4df15840603755907625ac8f52a01daacee842f082a1f9a59fcbd55506778140e08b28928c4142b1b00c004b9580815a4a1403d8b2bc602c37cad98e5bd211e3f24e0ab86ae22b84a2721326bc985f8a023c1df2cd4ed56fd5a35725422ffc17de9 0xb0c0c0debca1505f21bf50305f2b7c1a157852414a809aab3ba2eab5220179237c2c1e19502f146856fd6ca09c3b95c051c149af04cb451c54e605ead9073da82ed999feac283800844525728e50e070d488b2858130381c8571d4635a97241fd4825ff12d2bfb4df221f051310545e195019d5bc56f958652ed48a180bd9625 0x8abba8b42814b152898ca1100cf2aad2800b2382082aad986f1de123704c3155714b05445cd455255455008c4acf2b44a7829256c5c9081521140039694000cdf006d8c2aa72cc4ffd421e77a8e9bff93d6a09860a270a32bd454450ac43fe19506ad54542d09f52d5576520bc6622805bf524154e286ade16b4232bb8ff52a8 0xc57d43452cd4b25241c028a023d1a8ea642884ad5049e6a6100465b91f8003e230fba91aab6ad7161000db580eaa29a2e011c98a2aad9c002e00263f1c8000788d51150348b052ed4ee10050d0b6a2ea9187315ca50b01981c57960252c54a3241c75d944e19a964a5629e4b31da6a3ab7aa09451d1a8ca0131d4325902051b9 0x4beca19ac4a1ba8440297ad8431024aaa854a818006620a6ea5fac43f5c001793f71c0e7ab9aa210c9eaa015414da57d5433185412f80816161400acdf00c07eb2513253b12d6543a24bab80a210c9eaad98056770d94e26528c5615020e7aa66260c951486402b6a1d94b849aa2bacc81150027162a5e29dc230e6ab96a1981 0x7301c024422998cb55b4d4e51cb88a413394a25ca9f2a910e94514df39417cb31da6a6ab86a2ba9702c94627c28641c0101ed4e60043952e151239335492212d1084a27a00a6009e0096b38011c1fa8043003f003b02de297dd43345144041604556b1c01b9325038014494b304aa4a6e2ac6a09870a8133148219d48381d051 0xd4554862ae29c2314a7d033e03203801a0a02c08331082b88a1125544b53615102d8b4091c0800ec43655c0420af7a888e58cdab38b318fea4329aaafca9c0ab3a82718054e38017c28aab000b65c11e2a382adeb8e00fb1f05fa8b0a5c0b3564b00ae6d5dca526d45852e059aacee11811b5b9124a7078180081058d5b20f8a 0x9baa6fac02b16b96651a944a8d2ae481328b5c54e855bd40e12453c1b3ca210d326d49d5819bf07c56194102741ca91eb8a708c72adc00c63d90309d50a8698edb81039097c02c42a30a502c0815d2bc8636a1ea126a702985820b49092c26a293a95120a0af12930a210dc5f002b21a009845612500f060a0d851e54f640c25) (l 0x4ae15a08869152e402a1178b480bd813b1710f3b9b1d9adc00f681801dc3d780730e4a3fa8f1b44001bc7b0b2ca150ab6e3c9d51088ca928a2da3e94106e410a201ca46056c5a53516e30cbcc18755d1006b0b2a5e402a6eab5bef62892b6a099525d56c2e68e450402c21df67b7824320a0427d7116019c3921d409db14a117 0xb60f61641657621cca73ada01590f0b0f2af084472c6a566325160753b957553c809322416540479eb50d821068434b0e28f7b388ba83415c60c42c683d48695c07067d068114a3d6e082ee8045943160021d352d65a0010638546e088e58d2aa5c221602504ce955c15433794a201fcbb29b8e12c2ea3a010004fa0287d1575 0x477acac3b553e2dc17938457fe6e0450316b828108fbbc4d2558bdd6c53a1572409945af8a070b350acfe000f2590d7a52b55122f2859455a9ec088849107728f8a6172b2d243eaeaaad6a993d8532910accaf385b83e6f9a245120baaf7a94aa7b002212d44883b147a530b9596921e574d5695448097224320b821d540946a 0xb0bf20d8bea5f10fdb0146013e0136227c5d52a94eb54e1680e8446a2239635ab31c18a79a845e056f98035a48a482d823468c9f54914a851d07b07c55ed0faa091088eaa48a4fa950a6c16c2f48ef595876aa7c5b8811793842cb57fe6e00772322a05edf751516d4148a5128e81f14122111d56456d449828961acd82e697a 0xfc82aa2048e6a2dce60c92ae885952f1adf3b557f42fade96b058112ac92cdc040711c9dea9f0820a092a1901b017632b8b5d24568cb35f14e8565552553cd40e418a09a85ac7289b0016e3b54a851f156c4dc1081b0059905517d6b81daa02bcb5602ac3fed66224014eb49102819f050ef50336bf23ad46155ed0284ccef55 0x4fa85c839060a152b14103b0440c1292824810226589d56254a9ec01ae8254cac069a2dfb8cae324a9d01027c83600cf00cb429e2aa28d1f4083c52031c2fa2956d64dc60c89588959251a03920885b8ae0a0362d81814d4188bab11acd8248886b5663249422f2b151a53e957948922050405428843e8030c49110d6a845e02 0x626589d40cf0a92d123440e1b8c48b153b943ff048284cd5c4b43554702c15621198b1b83129dea31a9a0782b801894e02b9461488248124081142807e9f0fadb443eb032c30a221c36c9406d939f6cd49d56014b152c9422f0007b2a00a1706d57d94ac5198880e8449020452ab4072c1d70387ba96609fafca762b060553e8 0x49229564a00a1706d57d94ac528001201e64403dac7054b9c849020450a33aab5b8ea03bcfb28788ac52b95233ca20040e1b8847a879aa7c3e903293ea03acc3780e71edefaa950afd02353c54f352014584810400101c63c55fa0c8afb2958a11a9feb69242e255033d104b46bd4d32b94b05df0037c42fc3ca3a010004101e) (l 0x2994b154486c04202401f619900f721de067800250c32b0086771f16be1248b1403f1a1414267316292c832aec43c94f352cda07003129c00988962a53312b21b5110e18146d5663265422f0387d2b06ab9a8040cc13f1f547e5195044ef518beea2efb02a59968ac7ab642e41c83052a960ad119135825809081d8c28795920 0xb082775258d606748627e1b5072c1d700bb02504922b51a94ea556bdc8cc294ca2daa56a55a95ea132a48a9f1fa3845c0affa7c709b80741b0523cf4528d4087808587c5179106a6bfac586472498a140cfa0c001f2a81a85c1c15f952bd40838d801030ccb00b402e41c830532cb82c546440909635819900ff0e8360e1bc18 0xa0248ab81f952f94b18246cbc18237c61458ac209dd42e0ce9ac2e0395408b9d6526a3fbb054b1a95ca560505c1c140899f952bd662c662d080c66024840170664d61701b01d03e2d7c523cc5505009111152898e070fa504fc7d59204a0920408ad62c58401707057e54af5e784b1ac0208394eb147f0bd105b281b30001f2 0x68e44062d4c9559dc144e8240c328801a18542222e5131c0e1fca402d7c04fc5d51fd7a001234902501022f58c159357c807ed1864a25c2966fdab0aa047d1228d00507aa8dc9a0817006626c4e0110dca938b16aa5ea263868820c1b088ec19461140e000049b3034011b1b00005013c0e0a41ecc472f8c1ab686abc1c82817 0x886e149d589944c762d40297a9eaa79a8003f540e1fcac420d1b5084d8001a106c1bd60a420025e2800912de0e05c025606b9d04806f50d96d0a00260e4140b81b1fc5280c1204c18237d8540003456ca38cbaacee3729dca1b186437ac2044806ec665805a0111a130e82e0127035ce82401706f57f15f606c10b198f516804 0x6147f0c80718b41ba0d9014730286b41708e06c98b4050c1924a3149335441f22013f2eaa220ff58c54942faa3527b8c4ab67b6013f8bd630566142035c1a532aa491865808ac809d9663fc88d409b81ac584482d80207a87d2a05894391a1d6770a952c459adc6e1f9eca3628284cc9001334705f516aa9c13e3803a0662700 0x1c9c80a13384ba6b4e3dc431aa4d78144054200d49b304fc12bfab5c1a532ea1166c7bdc62d49245ee436de2f251192c66a01fa3ca1162958858881634e03a94da54cd48e05c000712bb0229331834842815f2faa3eb87480074402b602ae02a6c08053c1720a11c03b6472441c38442ed965710bea8d49ee312ad9814b2d3fb 0xb29eaa80287402ee029eb0ec533158a46e2a6aa74046744c084f20a05c1e940edae03a15b01d8a91a84454b1c54f157454f231c80b984df3f8c53d60188cc55c04709a196ab406302de3f843ec0c4c72279a83a273c02d663541cf6351e40b901a91ae331235088a32f944f0b43a20cc61d318a10016705cd40471355ba06628) (l 0x819047fa81ee7ea81af2d8278a3281ab01a74b831953252b54b65521c0d180cfa02d68f2276b60fd503364f87d0000284cc9af0285b2e58032e03262236063c7d2b8003160080067080a898e8920a2d5819b3ed4f95030e03063205905a4cfab3cabc2318912a46ab1f3002fe80d5aa52054235fd4a323805ec2318f49aad067 0x29940aea830daa3aa4d11c5711563820ca20396038e099c427f28c68f0526d0080d03822b14ef5038636d4123268c052f1592517b9e2a522998037e70d46f52981bb01b7354a8d297ea11b2283474c03f6092dc2382a14cf53b14ce5949212e9d206e45ba976ac1294cb04ac645b436a89006ccf811419093e0b686d54106c4f 0x2332c0a2297eee2b954a562ac707ab0eb6d0b2562b2e9985082958b6d00ef9974076dbb11c3f8e79a9e2a6cba183295d1a32e92800eb8e173795d60a5aa16c5117aa01d332c8be578e905d0ac5655218b705fad2679a9e8a59946a73013365cc358bdc965039e303e2ad0ada35131fa812c080612a74ac2a807e11d256a7188e 0xfe01275c1812dc24d5b275850119860aa22b8ae55a95aab1c1eac3a8681c90d047056ac6ea78a9a6a6cba18328d197403e6385e500e83394525fa81ef291e456f56174b78a1663bac595aad50b641eaa22884c358bdd685268d52ca41e140f5a6c06c66574824d5423f8669068e9807ee0c7048079dd700f1999449ab64eb0a0 0xb075020712c9c8c729a8a3ef996ae2f9a2a4b2dc08e952a5a4807e79aa52a78a9a6a71aa78a681b30710203240a340b05ec0542917b67941003fe820cea6511fea2838080d06606f52981fb23ca65206338bb0336873407dca078242fd5934c923308f2ca62130d4c258bdcd453c54d35048f0a111754d80d8b72de126aa1032 0xe88e012589af048e2b573c0e883a18ca090c476c8ddb1cafbbb12a08fc142029250ea8cfa0476895cfe02373448ad58455895278d0a0c856aa3894808cc4d7990a682f3c619411781159a0468293c044e687c6d4088cd02043e30dc10d98953f8c5166f67d4a42ad4ad5ea85d062c10b810981078d45433cd05f28082c642919 0x97c3904b670fe761c8a53ac68a4f012b896772161e53d542a447ec7850284b2845e6a28649d8642825315ea086c774391d9190b3b03276487950b7049e90ca758d15c8504767fa80501533172c17aa3b23254c851d50e2810d94eb380ae53d151b739158f5299eaa88201fd1d5131d8e54a957258bdc3a6788414ad56893140 0xe9a4485f828734ca34506fcd057c0c509e34e9a642e2050604fe3294c856954ec0c9d93f662804f604ee6250d8a434cc04f4114cf57ad63453214d059d819091d896e68a935e09cd102b90a08ec7350f2c484d5026f026b0267738ecc77402eda446528e2a24346813190b7341542c03a19feac8a8a0f29a3ca3b21d56582436)) (n (l 0x883ca1e102c714eaf20f450b917aa0b0cb1015f87943c2057629d62955f11e8a2160adcaef9d0715ccc505664054720abc0aaccc20e839054e054624b67329fdec82b5084af3256761eaad5ac70a8eab1cad72898f299700a1014928029f029b0ea9e45052e1e5e2b51b1156b21b4e9a542e20526fd8d72a40a0a3c0a2c13f8e 0x985f1804070c153e94e33114b32503316a79cb6ad3a6b35641ab40a44a91ca282248e2020326ac8aaf2ab5ac55ce46756be478a483c5ee0b3c752927b27dd9e53916b201f9caabd2aa0a094e5520547d43a76471d4ff56a918cab107943c26a502cb3468c8f30b6415a848f2874ec8e3a814259422f4114cf53514360c08c755 0x515925b0d781cd0de80230a86417187a538c426229a064548a54255425bc1495ea3da26809096218b8011eec1f146612808007016fa3c5241cfa5ea04a6cc45118d1a82baa02db32c8be578b785d0af5655218b704d0c153e94e33114b3258680230382723bd7a31ad0d4a7d2a2405ae1e901bb0b8772b5c2380b4c1720e4189 0x95b15661b04d7abc85c1e935a9ac47e0c152576b4f956817d80e228e8cfd500cd58a097c55f54123628fea0bdc4629981985019a569949438874c2032caca2946742ce468163f59211f29cea11b882f305c05de6b9184b690b835a6b53588fc7872256405d604bcbf58ed41738ee50500005a114088732c7ab3919e539563c56 0x544159758354ea56c54a3251490724140275a8a4fc18aa0c2c3eae4063ab62acc3609af491fca4168110cff3d149a460b0db051f5004c5525b6d5bea6de0183923759d1143f551c1f8315418187d401d98792896e3fa84404e845e9059a93ab700cff3fd422fb784e2968aa00961701f10a6817f823049d2a519d4a21c0f2031 0xaf3958950591d4cff5e9672dde526556a73f17047c8028d62b202715ae5250491c404091944282aec4f2032f032b09bfa93c80c9c0c8c26fe8426031f36a818d8f204c062e84954d5137f32da23c8d9a2011c4a823224d11403130c422100a802845e92aa4ca0c3c2aa2bd47f4001f351681107e521f346015b241612341d50f 0x6cb21c08968014c800a19520ea7a7b76ac3aa2cb17ba20a0cecb113923ab7ca9c37a9bc4dda43150b56f140a08845d4130a2a84a3168159e5e0aeaa22533d55c6c4f2374a1659d00cdc483a0025b00cd59d0a74ad105380cccc2abb8030dca6e136e9b44060e452091029a653c8db20f7d534d9864e65410762de008808a4c12 0x8e202049cb27aa90aac2b26a8eafc403f14b4cad22985c559a8bba161e992944c4c0f0a741e14ae135c92adca898980021bc544d5555157b2dfae712960c3a2791ba50caf26432d942c73426d6d3342c20343114e3706356c1a371bc5d465295c1094d49b05b281001089aa4ae2f833f21eb021c216400a72b1964da938a4f29) (l 0x40a6b94f236c83df06ae16942042412cfc36a50e8b02e74120f10c12841cea933a034871bc0442c28835324c6cd027b85851069e3bd48051d67e79e4069663543df9cb7997e0142ba9b20b9e2d4258daa04f6b521d5068e2e7cf21a40f7dac5082ca06a73aaaca67fc5ee046dcf52c97bc581582589849280522b50ad5292824 0x8c0871942a3844fd4a152914262c4ba99805209af0fd42a175b7aa2d068f33165e4b83595f755d90e870dc1b781b5986f58b06ce818e0a06c62cd64c56f15975131300a409c0201501afa2efdc930a4ca8665ac654dfaa26ac2a90b41b8093956ed1e9f17bb7c9bd4de2451512544551c5560061b94dc26dd035b0183b14824 0xcb0daab0a6900fe6d8144a0e1c3fa1f90186c903837342a0dfa61133ca0838de7a7837f2c4a095b17243296d6037b2c4e66aab281bb9387139313c3151150c4cb356f15be5168096c995de8bfa335517506e617d41058b2f55195988e0a9315bc50408dad076c148f1c13809c6f02073ab1ab19afaadfaa26ac2a90a34780543 0x1d580270eb074e2ad44e0108b54ad54d15d3074606fd3556e0d1ac52af028050f5073e24d426039b16295ef63d4aa1d2a55aaf82914e152e9a6aaf22b46af02b368e15671039740c0982ba0726503c9a5071e0c99814f383ad4ea563d65307162657608996dc22ca8f2b50a11ab2a283b4aa113ab4a710497aa6624394ce623 0x1602d873a9b4b2806e45d3b47a5aa7eafb98cb15ab70571420004230cab6a8100947040edcb8207662b1404d95ca9aaba68d60cfb4aaf0a825105ef8061bc03af4a5936a020ea52b157c14858ba69b2bcaad1ab4aaf0a8fe87e406097ddac6751983b145329f6089d47c439245d51f5569422283844e013ca14a0a296041055 0x4a865abcecdaab5847a36514f050c8d1e652c5eadc16050802108c72afaa840659404f297450010032118c55e54c80aa41a2615421740801108c52aeaa440459e0dd1654a009d56c96164f00cb4cd4af56e8572a56a0eed64a97425870fd6009871b4ca76a8055e731d62c56e0aea840048462157151201aa4c9e161b7407954 0x441a290742be06315b4ee088a8dc8df53f149b504a842e84b2585387c136a94b45579d16500b705854cb532963050802908c82b02aa4075211005041f4a0f0c6616a3868b15c0872af700497425870f96c6a55695717c933c1ba005261f4b3c1ba025c2432220d134b662a842e80427a2664b0c9526be1603bf340f580261c6d 0x40956f00f3cb7a5600f2c0639424c9e0cea9e2a9c2b742cd67a7c45291baae2a9184ceca15508a0098db6aaaa29703f14e1f6c87f28083c55ba4f43695c44041915d300409eaa11407506914e1f6a955e75894136b14cc532d63150803108c92b0aac4020429809a852111f2bda27a024fb5078e06d4cc16c4357b4164b3d1c2) (l 0x4864ce56b55af58d14201242330ac8ac902d7e21beae2a2e1230fe55595145451404358aaf39602906e2b349c45d33a834ca66ac66a263a32b2daabee51aa84500112dd402100821196563560814bd63ae0e89aa4651823868b4507be07b607ae07a67f3ca25508a00961c3eb6298402d6ab56a66ac64a10072119456255c82 0x318e55c56425e30b92ae6a690c9441953088482091c9048333a82ca4904c155208407028a41080604d4720ffc0928c41fd81151483f7020a2107e603d4320fbc0728461a504f35807ae03eb7583280f9c7c2b785ad13aaee01f19a17031ca1042caa099088cf56c880a99fe5229703f54ff501088ab1ebda0b659e8012e151a5 0x432050000524d79b8a5a290a820ba3d508264091ae590c804000937b61fc9adb0deaf3a56a09248da1c25248c4a2483844726134864420e29e40051f54b252f5400040f39ea59a25ad5e1009212870552a500824e2102c11b9e4a21106d42a540d5395038e02924b290a878a942884ab810a5201470b1d2b8c88545fa8406d07 0xdc42a8c986ae2020300b652465e30bba8041d544a04d2611090452191a1410cc7dac3045d4217906549951954596dc024479220a10ac3da084e54fe44549d642518bb80110000e5868a4324083ae3d20b86e291c6ad35c45551650846177cf555754220f6a0010e248ab81c74e42083e1a501463513c19d024721041b38e83a4 0x285387f6a1202c9e3fd00b2b1f8c6b62e5677228b9473d2452994b2e1fbb8a0a0001e41df0876509e5fcf84b9e142856c894e4bba2421759d49af579c92e21b2142a6de9ba805ce5309243a12434104727ea8c4220a486411288c108447c4512508907940c244a85a904881487289aa89a81441952350114125071579dc6410 0x87959fc724b984fc2338b8ceb538043226384652558806e03a42a504c9eaa1009d0ad72237c527eaa8cbd16c8cbedbaf64a2d95cf85ae4f6f33fc22996287f98ca4967922dc62113cd10a148ff089650965c3f088e3cac4c7f4854a24c3a44a1947176ad4675d156953cc221828570a34e9928c40a08472342088a588410fd3a 0xd22149d4028e3a20e41dd881048f6982114e15521946dd5d700abceb53e785c8a5281e509f0082482592ed5d2113a2ca294a55327f7a4ca614f1265b23132 0) z z z z z) z z z z z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 46 64 (BR.at allData 5 493) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 40 110 (BR.at allData 21 132) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 150 (BR.at allData 36 947) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 214 (BR.at allData 40 527) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 278 (BR.at allData 41 17) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 342 (BR.at allData 41 668) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 64 406 (BR.at allData 42 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 64 470 (BR.at allData 42 709) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 64 534 (BR.at allData 43 451) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 62 598 (BR.at allData 44 239) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 36 660 (BR.at allData 61 494) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 32 696 (BR.at allData 77 120) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 40 728 (BR.at allData 93 212) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 21 768 (BR.at allData 109 778) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 34 789 (BR.at allData 129 382) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c16_ok : checkRange allData 34 823 (BR.at allData 145 446) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 46 64 5 493 h c1_ok
  have h := step 40 110 21 132 h c2_ok
  have h := step 64 150 36 947 h c3_ok
  have h := step 64 214 40 527 h c4_ok
  have h := step 64 278 41 17 h c5_ok
  have h := step 64 342 41 668 h c6_ok
  have h := step 64 406 42 32 h c7_ok
  have h := step 64 470 42 709 h c8_ok
  have h := step 64 534 43 451 h c9_ok
  have h := step 62 598 44 239 h c10_ok
  have h := step 36 660 61 494 h c11_ok
  have h := step 32 696 77 120 h c12_ok
  have h := step 40 728 93 212 h c13_ok
  have h := step 21 768 109 778 h c14_ok
  have h := step 34 789 129 382 h c15_ok
  have h := step 34 823 145 446 h c16_ok
  have hlast := h 856 (by omega)
  have hzero : multiLits.get 9 856 = 0 := by decide +kernel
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

end OMA.E107S95H2

open OMA.E107S95H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2]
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

