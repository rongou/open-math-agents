import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H2.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107CH3R1H2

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
  g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false ∧ g 6 9 10 = false ∧ g 8 9 10 = true ∧ g 4 6 7 = true ∧ g 5 6 7 = false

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
private def origPacked : T8 := (n (n (l 0x8ed59ea0651239feeb7a7ebacd464952002367b08d77bc01235e0048d7c0125ef4ed9d28125def46558a11926484a55ce11957244a4dd2129563400577bd0625134a4d5226d79bc418548e6e79bd418d4492936484a55d2129563846558913956484a55921395748 0x15eb7be5c769b0049739192748008d7bd1935244ed5d29afbdce464d8a23e567d8f159ee7feacd15ab7bc569bde421584a7fcade5ff3ab629734815a6f3405bdef9faaf3456bdef15b37bd28563415ef7bd295734008f7be7fdace15f37bc57abcd4615891195623 0xd6b7bc0125de81d4499192638004b7bd19364815a73780123ef0048d6c02367c01f37bc57bcde4ed5d257ebdac04973787abdef9fb2af407adef8f159e80125cd15af37805cdef0048d5c7abcde9729a6c17abcd004977d7fcdae0048d7435cdef4ed59294c6b9a 0x464d8901235ef006f378357def461588c01235c46559214c6a9b6befb3415adef8b159e805adef095f7bd19263400d77bc135def01ef37a7febcd056f7bd7fdeac9bdeb7801257d8f559f14c6b8a4ad5d25095623016f37919253400495f056acde8a54d205acdef 0xd5f3790856230df37be1752369bdf37a7facde9feaf7837bcde6bf36faafebcd6bf7af007abcd9bdef78013def8f559ed091523055ef7a0b123500499ed0935120048df17fdeab05737be2a536797b5ead4c6a8b00495e92a356716af3793b5a6900499f4569def 0x6b7bd4d6a9babf6f390923148ad51e80125bf096f7bc0235df865c92119563482d448e3e567c4f15e2437abcd09f37bdafbcde0d6b37807acde016b37857abde9769a701257de424944c0125bc006f7bc015bcd4f1ad297fbdae4e95d241235ce00573bc25cdef 0x81d44da1b53678b159ed4d6c9a4244c923b549a97f9af63c549a005f37802357b5faf2b401267c8edd6680123cd008ef7909561200495fa075236015f378057bde4ed5e240235bc16f37be3d759b4f19d2a5da69b9ff2f7857acde9b9ef365f7ade9b9eb3417adef 0x424d84a3c759b00df3792b36490048dec01237e00496f801257b0048d9d3c5b676bf3af54c6b89abf2f78125bde4ed592415bcde9ff6f3837adef056b3797fceab8688d5c0125ae00499e80125ad048d5ea3d569b8f559e8012cde00496f4017def0048f7c0235bd) (l 0xd6f3792b37490048ef10835120055f7817acde04df7bc25bcde08d9f780acdef0495f357ecdab975e6f20a7125869c8d65ea69d004d5ea5d769b4ed69262c5347420944d172536004973d1935488ad4d1c237def0048df62c367a97b5af002367d45cd49856bcef 0xd737a6d7abc535b224257bde1ef37be1b526709eb7be3c569b829c48e0a2137096b7be1a7259048d9e94d7a8c8b559f0012bde424984d18263400495fe2c5367049f7bc025def048d9f412367b464dca035bdef048d77c0235cd04df3794d6b9c4f16d29183624 0x48d7360b21358ad5268012bcd42448d0037def008d5f65ed69c055ef365db69c008d6fc025bde8f951f41235de04d6f7812367e5fef6b14d6b9a5316e2a3b547a0057378157cde048d6f908152382c48da2b367a008f3791835248f959ec057bcd46094d1185634 0x97b1a760b53678f1d66801237f0048ef80123ce4b0de6909561381d448d085613535ae253d6b4a05f37bd3a57488add66827bdef0da6f7812367c535f22c02adef8f1522d2b3a690048d6a0a12570495eb80abcde006af7a2d567a869491e1a53678b959f62d549a 0x4ab7be2b734909eb37a3c769b006b37a5dc7ab531ea2d2a57494ed65225d769c8a9cd6519374809eaf360a51274a95d225e769d048d6b815abcd04d5f781257ef048f7bd4d6c9b97b5ef23d549a5fef2b80123de04d9f792b564a048d6fe1b5247048d5f92b674a 0x56f78125cef04d66ac235cde00737bd3d5b8904def79071325004f3bd2c564a871491d185724008d6f94d7b8a004d7bc357bde42494512b3549979daf52c3b89539b2764c59ab9b9e7352b358a02f37be5dc69b055f7bd3b678a535ae313d674a048d73c1257af 0x8b15a6c1257df0048dea2d367a00496bd2b5a488a94d1e7feabc82948de5d7abc0495eb412357d04d6b781357ad97b6af02357de00499f8235bde8b951f51957288f5d6682367cd00b37bd195638009f7bd2b673a975daf25fdbce04d6f354d6a8c535ee300236bd 0x4b0de253c579a5316e693c5b89535b22802367e04d737a1a735606af3781abdef42494d017bcde871499c1acdef048d5fe7fbcde869499c1267ad095ef341259ab049f37837acde04eb37813adef829c49a6e7abd01eaf7a5e79bd979eb365dc68b5ff36ae5ca68b) (l 0x4d66b437bdef0499ef413bdef82d499d4e6d9c67ef7392d478c5356e323d549b04def340235de5ff7af107152367ef37a6e79bc42454914e7c9d4ed9e694e7a9d0056f3d4e7b9d67af2b607123667efb352d674a82d48d802357c97ada74023bcd82cc4953d6c9a 0x8288d5c02acde05eaf78025cde4b1a4ec357abd828c95c0127de829cd6403adef82944dc05abcd4ed692002357a9769a325eabcd829c8d45abdef2af37bd2a3547048d6b4027cde08df37a5fe6ad0499f7a2c549b8b1626c2357ef424d4512c5b49008d5fc1267cd 0xd6f7a6f79de8f2d66a0b712346c9924037bde4ad5e2403bcde8f95ef54c5b894ed9d252b35474f5722403cdef420d4921a73598b5d66c17bdef04b37bc2acdef1eb37bc27bcde0496fbe2b567a04af7be2b53490496f363ec7bd04ef378356bce048f37a1a3257 0x42454d22b53898ff5f3a2d549b01ef7bd9fcdbe4f55e6a5fbade8f55af23f5bde9bf67393c7b4a5366e322e367d976da323d57bc9bfa6f0015cdf0095eae6fb9de4ad59252b374a4b5592a3c549b539ae765fb6ce539aa761c756b97faf340236be97aeb365eb7cd 0x8f151e801259a9ff6afa0a3127004abbe0ba125829cd582357ad829448d0957120496bbc015aef86e88d41235af0496b7a7fdabc004b3bc0127ef08def78257cde4f5a5312d693c8b1d66c02bdef00496ae7fdade81c84d61b23678ad4e682367ad8ad4d2801267f 0x8f96f353b579a009ef78056bde008daf001357c83159ec0359ab8fd59ee097238004d9f20a12378714d9e071235535aa2c1267ac0499ebc1267bc04ab3781259ad06f37bc1257ab8a9cd5825acde8ae95a403acde4f16a6d1927348b152692c594b00496b01257ac 0x56fbd2b364a4b5ad292c674a9bfa7365ec7bd67f3af40235ab5fef2b40123bf4f5ed29073512420d84802367f0048f3d2c5b894acd6252b574a008efbc369cde8fadf363c756b4ad9d2607312583148d92b379a4f5ae6a3e57cd4f1ae693c679a82d48dd3b5689 0x97f5af001bcdf97edb354d5b9a004d5ed1934285366a3001357d00def34027bcd67f7af12b678a87159ed0916238acd22401367f9bf277904122397ef379193724004f379081324424d4901237ef4acd52801367b86d48d81235bc8f151ed3c5b498ed926a5eb6cd) (l 0xd6af365feabc15aaf341367ad82848d60a715609a6f7a1c2357095af7802bcde4b169260b51265356a7012367f41c944d1b3749015f7bc235bcd08d9eae2d547b8a58d2219723497f5f3801367d4f569262d367c4b1ad28356bcd86549225fb7de4b4ee6a1d5247 0x49f340157ac4f1652012357c04d5f352c59484f169265ed6ac4ad65214e6c9b97f5b3a4d59bc4649ce00123ae0aaf3780257de97b5a6e3e567a00d5f7a3fe5ad8ae8da42357af0048ebe0a536700d5eb60a52674ad69243abcde004d9e92b5a674ad69a60a7135 0x8f9ef350825148b1d5ae0731264f15a692c3b9a4acde260b72364b15d254d7c8a4f16e693c8b4a42158523c59ababef37a3f567c42558903acdef04d5eb13d579b4f19e2a4d59ab872895c1259ac0aaf7be1a7256829c9593c594b0deaf7a5feacd97f9b365c768b 0x464d4a001367e86cc99d4d9b8a93967363b647a0056f393c5a674f1a91c02357e8f95af13c67494f15d2a5fe7cd0499f3a3c589b008dbbe1c527b97b1af61cb26708d6fbe2b348a4b0e99c0357ab0048ead1b27494b5722435bcef4b15e691923485ff3af63b756a 0x8f562723f567d935627057bcef97f5ef94d5b9c8ff56f23b548997f6f794e7d9a531ee6a3d547b535aa727fbace4f56e68056bdf008db7e1d527b0d5ef34013bcd5fefab01237de0055eae0b516704f37be5fc6bd4f55e265f7cde97f2f786bcdef86dc924017bde 0x4f51e320b712682dc958012bef4b56d252d5c494b569265f79de4f572691b364981c84d80127df4208c513c564a095af3508123408def365e76bc9b5e2f02367df0096f7e2b5367831c95a2d567b0049af62c547a4ed26292b893a86dc8da2d359b8f5d5ac025bcd 0x8b8d5f402367a82944992d3a9b015a6f62d547a825c48e0a71360d5a6f62d569b86948de1a72398284d5e6ea9bd4ed699d3b5a4715aaf780abdef97eaf794d7a8b8f5522e0a5167055a6f63da59b4f56a6e3d547a0055fbc235cef4f559293d9a4c08ef3793d594c 0x8b1da6c27abde4f5652c3569bc975da2d3c694b97f9eac23adef4b0d59d2c37698b5d6723ed7ab08d5f7e3f7ade08d5eb0012acd4b1a52c67adef08d9ebc01357f4f1a5201235ac97eb37a3da5694f269214e7d9b829c5651b5924935a6f02357ae08d6bbc235ade) (l 0x8def13d679a825c8d17fbecd4215c5005bcef8314d9e3b548a831d5ac1357ae4245c8d3d678a93566b21ba5690499eb8127bde8b1d6681256bc8b2d66812bcde0496f7c259abd85c8d5a2a736908d9eb0123cef0d5a6b023acde8e9d5a62a356708d59f22ed69b 0x4f15d261b759a9bae7363e59ad4f1a9261cb236008daae5fb6ae9feeb364e59ab8f95af61c726b82dc8d40235ce9bfa6f53b67894f1ae252b359a8ff1f792d37898fb1a74356cde0d5b3bd1b23498ff9f360c7236831448d2d3c898fd73792c57898fd59f93d7b9a 0x4ff79223d548c8f6d2312d594c00566ae3db69c0048dae2b548915a6f3e1b52490495ef918372404d5ead081623049737e3dc56b83048d65fc7de048daf13d6b8942054923ec7cd8fb15b4013bef86588d001bcef008d73d7fbead97f9af13a6749535ae2a1b739a 0x4d66f4017bcd04966f66fd9be4b126281257bf04d6f7c12489b4b4e9a423bdef8f6d66a2d347b00d6f361d526b8b4d9ec35bcdf048ef7c013bdf876c99d2c674900ef7bd2d3b89539ee725fd6be93162ae4c589b8f551f25fb6de87559f00568cd87559ec0237bd 0x831c4950835148748d5c127bcd04d5fbd1b26488b54d9c1237bc41c94522d539b468a4e22c537b8b55af22d534708d1ef62b548a08d66f52b493a4a99ce24d689b4b19cea1d52674b1ecea3d76bc8f5d6f0156bcd0d5f3be3ed56c874c95e3ed7bc97def78359abd 0x5356a6c0157ad095af38027cef9b9e2f4025cdf9b9e2f0569bce00973bc2367bc08d9f38235bce8b151ec123bde08d66ac236bde8b952724e59ad0495f3c25bcef8adce263d759c8f2d2262b739a9ff6f782357ab832c4962e549d08f37bd082613831499e0c2135 0x8f5eaf001236a8ae8d5c0357af8f5d5a80123ad8fd6b780257ad4b4de6e0a31570d5a77803abcd8ee95a63da69b004eb797eadbc8b69a721ba25704d5ebe1ba35704d6bbe4e59bd01eaf3a0ba15786e89246abdef004d778015adf4b51e2e1a5347535ea6c015ade 0x8754a692c9a3b4f19e2e3da59c468d59e1a32678b54e693d5a4883284960ca2571ab37be5fcade5b6b26d2d3c9a4b0d66a3c756a8f716694c5a8b8fb56b00357cd8f5da6d2c5a698fb5672197238825c490359acd4688d9d2b3a678b9d67425abcd8b8d9e80357ae) (l 0x869c8d81237cd829c8da2d359a8f9eb363ca69b8f295a52d594b8f2966d3c6a9b4f15e6d2c379b4b0ea6d3c5a4b975da312d693b0495f3a5ecabd4f59e2e4e59ac0048eb00127ad004ab793c5a48458948d3c7a4808d5f341267df4b1a9262c539a87689a52c6938 0x9b5e6b22b769a0d59fbc3567ae08da6ac23589b08d59fa2c359b8f2da6a1b35670d59efa3b769a0d59eae7edabc52d5a24369bce8b0d59e3dc5670d5a6b4123ade9b1e6ac569abc0da6af22da59b828855c269bcd8b29a6e2ca569095a77a2c739a8b5da712a3756 0x42558512b3689008f3bd3dbc694ad5e6a3eb69d81cc8d803bcef9b9e334359abe8f9daf60b73564ed5a693d7c9a015af3a0b715682dc8d00259bc015b3780156bc821c48e0872344215890135cef055b3793c498a0499f3d07123586dc95a2dc59a86889662db59a 0x4daf7a1c7389871d66e1c356b870c95e0b7136008dfbe3eb56d86dcd5815bcef97f1afa3e547c9baeb353c6b495febb354e5b9d87149ac0257ef4f19e265e7bcd4b5ed280236ce4b0e9a4035bce4b0ed1e3ebacd8b8def62c367b4b55e260c31258fdf37a0c7123 0x976def23fe5bd8f6d2241267ab8f566ae19523486d4d1c0237de8acd66a3d589b00966ac0136ef4655ce00236de8f5a26e0c51674f15da40157bc86d59e8135bef0495ef0135cdf4b16d9d3d6c494f56d253d5c49877099d3d5c6b87148d93d6c89832c8d4359abc 0x8feeb780123bd4b4de681357bd004d73e3f5bcd016f37e3d548986d49293d5b678f6d5b12d5b898fedf794e7d9c539ea700157bd539ae68015bdf5326e294c7b8a97f5af456bcdf4655cd0056def5356e253c57484f59e240236cd4f1ee6a1b539a97f9eb25fb6ad 0x931a26d2a4938935626c1235bd8fdef793d6b5c00d66f61d356b4b16d2a1d725b8b4d26d1b56490da6f361d726b0095f7e5fd7de0095efa1d52378754e6d7ecdbd875d66e1d739b0055af63d649c418544a3ed5bc874d9ed09164886cd9e81367cd04d9ef415bcdf 0x8b95af22d536b4b1ae262d537b4655c8c1237bd08d5ef4235bdf08d9ef62d548908d26ae0c71269bde3793c498b8b1cd592d6c4983144993c5b8a096f37d3c9b4a8b5ce6c0126df8b552714e6b9c0495ef41279ab8754a6e2d735b4b26ce92b483a935a270156def) (l 0x4b59ce82357cf08d6f3d1b253682dc4940357ef8f1d22a2b73560af37bc12357b048d6ae2e589d4f5262e4e689d41c8c551b574908ef3bd0923488ad4d20568bcd8708d9e2c73894b9f33508153486c8d251b254908daf342356bd4b22ce90825348b1cd222b7348 0x8b70d280126bc8b1cd6d3d5b4a08d5af21c236b8bb15b53d8b4a4b62cea2e56bd8b14dac1237ce8b94d9e2c539b4b66ce81259bc08d5ef00135ce08d1ef22e547c004af38156bce4b5ece8256cde8b6da712d9a3c08d5ef93c5a6915a337a2cb49a8b9526c1267be 0xeaf7be1ba269828499c12348986e899e3ea59d8f9d6763d5abc86e8d653b7a4897e9afa6eabcd935aaf00157ae5396a754d5a8c4eda9261ba3690055ebd1b5a69535aef00235af9356af23e56ad4f5aa6e5fa6de97f5ab94e6a9c8bb1f342349bc08d66f0017cef 0xd5a3363ea67a8ba967402abcd004aaf51a25474ad691e0ba569015a77a3d769c4655d20035ade82e895c0257af4ad68d20ba12382e8d5e6fa9de8fd59ea0a31254b56a6d2d579b424dc4a3edabc46894d8012adf8754d1c056adf8fd5f7823abcd04eaf363da69c 0x8b28d5e1c567a8b1522e2ca48b876896412359a8754e680357ac08d9f3d2d5c9a539b66e7fcabe97f1b7a1c739a5357268035cdf8f2922d4e5d9b539ea6d2d5a698f9d6712c69480055f3a1d359a5326a2d1b56244f5692e5fdace08d9eb80257ae8ae8d9c01259b 0x97f1aba2e549a9ff2af54d7c9a4f51e2e2da59c8b68d651a2548096b3bc0237ad4b4e9a22ed59c08d66b52d3a6b00966b22ca3690095eb22ca348829c9642347ad4b269212d5a4b049eaf52c5a670049abc56acef4f11e2e2d547c015a7352b6938049a7366f79cd 0x97b1ab63e549a048ebbd4d5c8b04d5f3a1c539a048df7e6ec9bd004d5f80357ce4b0d51d5fde684b1aa6e3e767a8f96b363ecabd8f299e80359bc4b15e6d2c5a9b8ff97353d9a4b0495ab40159cd005eaf13d5a6c4f2692e0971284ed65a0125acd53972765fa6ce 0x491a801245d0048d142369ac8b2966c2569bc82884d52d9a3b009f37d0927134ad64e00269cd095abbc12abcd8b695a62dc69b4a8dd212a3759095a6f62d759a8fb5a6c0237df8b0da6e3ca56b4f5a52c259cde08d5f382359ac8f71eae2c359a468959c1256ac) (l 0xd59fc03567e00d59f403567c00d59ec03567a009e6f00269ab00959fc02567e00959f402567c00959ec02567a008d59c02346c008d1ac02345b005e7780179ab005a6ac01567f00559f801567d00559f001567b00559e80135670049e6801256700491b001246b 0x4916fc1245be04916bc1245ae048d59c12346c048d1ac12346a048d174079bcd015e7780579bd015e6f00569ad015a6b00569ab0159fbc0567df0159f780567cf0159f380567cd0159efc0567be0159ef40567bc0159ebc0567ae0159eb40567ac0159eac03569a 0x4d59e81346de049e7781269ad049a6b01269ab049626c12569a04959fc12567e04959f412567c04959ec12567a0491b7c1246de0491b381246cd0491afc1246be0491af41246bc0491abc1246ae0491ab41246ac0491aac1245ef049177c1245de049173c1245ce 0x8d16f4179bcd055e7341579bc055a6b41569ac055a6ac1567ef0559f7c1567de0559f3c1567ce0559f341567bf0559ef81567bd0559ef01567af0559eb81567ad0559eb01567ab04de7781369ad04da6b01369ab04d626c13567f04d59f813567d04d59f013567b 0x959ef82567bd0959ef02567af0959eb82567ad0959eb02567ab08de7782379cd08de6f02369ad08d59fc23567d08d59ec23567a08d1bbc2346de08d1b3c2346ce08d1b342346bf08d1af82346bd08d1af02346ac08d1aac2345ef08d177c2345de08d173c2345ce 0xd59f7c3567de0d59f3c3567ce0d59f343567bf0d59ef43567bc0d59ebc3567ad0d59eb0279bde09e6f34269abd09626f42589bc095e7782579cd095e6f42579bc095e6b42579ab095a6b02569ab095a26c2567ef0959f7c2567de0959f3c2567ce0959f342567bf 0x159f7bc567cef159f37c567cde159efbc567bdf159ef78567bcf159ef38567bcd159ebbc567adf159eb78567acf159eb38567acd159eaf8567abd159eaf0379bde0de6f34369acd0da6af43589ce0d627343589bd0d626f03579de0d5e7343579bd0d5e6f03569ab 0x4148c5105132441448d079cdef1e6f7bc79bcde1e337bc69adef1a6b37869abde1a6af3c69abce1a6af34579def15e7378579bde15e6f38579bcd15e6b38579abd15a6b7c569ade15a6b3c569ace15a6b34569abf15a6af8569abd15a2b78568acd15a26f45689bc)) (n (l 0x4acd5192a57694a8dda52967484a59ce12967344a55da12956784a559a12936584a4d56128673449cd5591967484659ca11967244619c9118672345c8d5916352445894d11623244219c49063524418d451062534418945106231441854d10615244184c91061234 0x5355e694d578c5355e2d4d57895355a6d4d569a531a62d4c67ab5319e6d4c679a5319e2d4c678a5319e254c579b5315e2d4c578a5315e254c569a5315a2d4c568a52d9e694b678a52d9e254b579a52d5e294b578952d5a693fde794e95da53967484e559e1395668 0x5faf2757ebc9a5fab66d7ead8c5fab62d7eac9d5f6f2697dbc8a5f6f2257dac9b5bf7a696fce9a5befa696ecd9a5baf6696ebc9a5b6f2696dac8a57f79e54d698c535a62d4d67bc5359e714d679b5359e694d678c5359e2d4d678a5359e254d57bc5355e714d579b 0x81cc55a07235681c895a07215681c4d5a07125681c455a06523481944d206512481848d205312481484d205123463e6b798e9acd63a6af58d9abc5ff7a6d7fde9a5ff3a697fcd9a5fefa717fbe9a5feba6d7ecd9b5fb36697ecd8b5fb36297ebd9c5faf6697ebd8a 0x869c9a61a5567869491a1a3567868c91a1a2569868959e19625885cc95a17225685948d216223485488d20cb567832959e0c5567830d59e0c2567830559e0ba56782d559e0b356782c959e0b156782c4d1a0a7569829559e0a3567828959e0a156781ccd5a073256 0x877159e1db567876c91a1da79b874d59e1d269a874959e1cb567872c91a1ca567871559e1c5246870d6261c356787096261c256786e959e1ba24686e89161b758986d5e6a1b569a86d5a2a1b556786d491a1b324686cc9161b256786c8d1a1b2345869d5a61a7369 0x8b2d59e2cb3468b29e6e2ca5678b1da6a2c75898b15e6e2c569a8b15a2a2c55678b14d1a2c379b8b0da6a2c35898ae959e2ba3468add6262b75678ad5e6a2b569a8ad5a2a2b56898ad559e2b53468acda6a2b35898acd59e2a75698a9559e2a53468a54d62273356 0x8edd6263b75678ed5e6a3b578a8ed5a6a3b568a8ed559e3a55678e5d5a22ed79b8bb5a6a2ed68a8ba9e762dc69a8b71a2a2dc5898b7159e2db69a8b6d6262db5678b69e722da79b8b6959e2d579c8b55e6e2d569a8b4de6e2d369a8b4d6262d35678b2da6a2cb589) (l 0x8f71e6e3dc69a8f71a2a3dc5898f6de723db69a8f6d6263db5678f69e723da79b8f6959e3d75898f5d59e3d579c8f55e6e3d579a8f55a6a3cb68a8f2d6263cb5678f29e6e3ca5678f1da6a3c75898f1d59e3c579b8f15e6a3c569a8f15a2a3c55678ee959e3b768a 0x976da6a5db67c976d9ee5db67a9769e725da79b97699f25da67b97699ea5d789b975da6a5d767c975d9ea5cb69a972da2a5cb689972d9ee5cb67a9729e6e5ca67b971e26e5c769a971d9ee5c669a96e9a6a5b969a96dda6a5b669a8fb5a6a3ed68a8fa9e763e7567 0x97b5e725ed79b97b5a6a5ed67d97b59f25ed67b97b59ea5ec79d97b1e6e5ec67d97b19f25ec67b97b19ea5eb79d97ad9f65eb67c97ad9ea5ea79d97a99f65ea67c97a99ee5ea67a979da6a5e767a97999f65dc79b9771a6a5dc68997719f25dc67b97719ea5db79c 0x9fb26ae7eb9cd9fae6b67ea9cd9faa6f67dc9ac9f726ae7db9ac9f6e2b27da9bc9f6a2b26ec9ad9bae6b66e79ad9b726ae6db9ac9b5e6ae6d78ac9b5e26e6c789b97f9a6a5fe67d97f99f25fe67b97f59f65fd67b97f59ea5fc67b97ed9fa5fb67b97e99ea5f769a 0x86955a61ca26797f1ead2dbc7b9bdeaf21c72560496f3c259abc04ab37c12bcef8b2d228259bdf976da2a5b76899ffa7367fe9bc9ff673a7fd9be9ff66f27fd9ae9ff277a7fc9bd9fee77a7fb9ce9fee7367fa9de9fea73a7ed9bc9fb66b27ed9ab9fb26f67ec9ad 0x4b15cd20b71394f52628056cef4f16d1e0b712882dca2478bcde01e6f7802345c82d491c02589c420d85108271401a6f7a09623400d9fbe5dc78a424d8910867148314d6c035bcf831c9203bcdef831cd5a0c7156871cd5a3ca56804d66b0156bde055ab78167ade 0x4b16d180239bc00df37e3b968a8f1da290b37564f1ad623b65898b8e2722e36bd8b8df3508372481cc490036bde00d5af10836248edda252c5689832c8d908341293963363f5bce4b16cdd3c7b894ad5a253c6b8a82d45193c4b8a4f532294e6bcd015afbd4c579a 0x5a2b218623404d9ef21cb3678f9a2712b894a05626f23c689b4f169a00579ab9771a292b35488acde6a3cb69b8b8d9f23fe5bc8fad9f23cb67a4f2ad9c0357be00d73bc0357bc00d6fbd0967234b0d62401238c831c8e4368cde0def3bd1c23490daf3792c5b9a) (l 0x4b15d292d678a576f1e8159abc4f9b2695ebc9d5399e763c649b8f992714d7a9c0566b7a3e549b97fa6b63e649b97ae3361cb2350491eae3cb49a4f5b2297fbc8a5fef2693c6b47872d6693c5b4604d9fbe3e59bd4ace5280256bc056273a5e667b872d6263e689b 0x4ad5a2a0c314553572263dc489870c99d3d6b49004daf0567abf4ed5a2a1c758987716261dc56b831c8d53c568904ef3bc013bce0de6f381359bc0566f3a1c359b871ce6d071324871c96d2d5b4a8f9d6f52c374a0d5af792d7c4a46958923e756d4b0ed2a1b3257 0x4b526323d69ab4f59e320722364acde2a3e689d4b625300267de8f152261c568a04d6f3d0867238714e6e1c538904d5efa5eb69a0055ef8247bde8fade740237ab4f1e9a41357bc04d9f38135bce97aef351c5b67099ef38123bce8fb19f61c327b831c4d93d6c5a 0x8dafe5fb67d0055efd3d6a49876d66a1db56c004916c056cdf15a2af13c6b484f19d217fbd9c055a3361db389876d6260511248f192ad2c7b4a015a26e5db78c8b4d2323db59c008defa3eb59d004ef792d3b4c97f9ef00367de86cd668017bce8fada723e649d 0x8b0de6a1d523c8f719ed2c5b4700ef37d2c3b8a82d44de3db67c9f6e6f002359b46558951956584f56db13d576c4b0d92a5febde97edf3a3f57ce4b0dd267db89c4b4d6252b3567055af7e5fd67e5399e713e5d9a04917341247bd8f5926c1245bd004d6fd3d6b9c 0x86d8e26197258005af340159bd9ff66b27fc9be97f59f217523493562b2185234875ca261d75894b1262d1a3428876d5f21b369a46c959c1357bf04ef37c0357bf00d5ef63ed79c4b56e68035bdf0dab7be3db67a976deb14d569c8fad268123bef8f716f21b5489 0x9626d9ebdac8f566f10857234255c8c0259bd01e6af00249bd825c920079abd86d4e261d53898755ef13d5b8a86dce24136bcd04d5af61b324905e6bbd081724874d6261d359b0d5efbe3ed78a875d5ac1589cd055f3bc1589bd0566af4139abd8658920169acd 0x5677bd2b593a875ca6e0c1267877095d2b573a4ad58ea0c1346931a2ae2d53ac8f5d5b208512382dd6254d677c8b4def22d369b8b4daf22d356b8b5d26c01589d8f9daf22d389b4b2252a7ed89c0e26f362d39ab4b2252e3c58ab46559a002349b4a15cd00256bd) (l 0x46c96280257bd63a76b12d6c488308d18256def5faf6b62c59ab08d17355dbc6708d26f61d259b08e6af4279abd00af37e1b2389095af7c012bdf979e2b23d749b46c9a262d647c4b1ad254e7b9a57af6692c9b4a5359d6c279abc04af37d07235600491b5042312 0x8da2ae2d738b46c95222d75bc8748dae2d756b8bb55b22b63498ad96261d728b861c8d00178ce9bdef3a2d75890495af42589cd8b5cdae07212597f9f7a5f7bce048daf63c54ab4f9f66a5c667b8b5a26d2c678997599ed2d6c89576f1a57ebd8c08d2735092318 0xde6af4269abc871c8da1c72394f67168123bcd0d5e6ac23bcdf048e6ae2c53898b54e2e1d237b8754a2e3d57894f5f2261c52378308d5e2dc56b4f5719e1c76894ed652a2d589c4f2252e7dc89b977226e2dc367871c8d62c768986c96262b768a8b2da282389cd 0x82d4d1d3d6b8a4b5ad251b27358b5d5b22db56c9fee6ba1cb2379ffaf7a2db367531662a3db79a4b5ad222eb69a8b2d6282367bf0095efc2357bf8b6d26a2db3464b120ea0b53464b56d9d3d5a674f6252e2d589b8f562ae3d54ab8f5e2ae4d68bc8b566ad2d893b 0x8f5e6b21b529a97adef58d9bac4f526322d59ac4b624f21b52378b2cd9e2e567b0049afa2e589b8bad6761b23574f56d30025bef46c951a5eb6ad4f5aa322b536a5ff7a712d5b3c5fefa30126bde46490e24e589b97adaf64e689b00d9f3c025bcf4b5ae265fb67c 0x4917a4e689c9fb22f40257bc0099ef10926340096f391b258946cd6264c69ab0496f396fcd9a8b9d5b51b273682dc4d62eb56d4b1ad200127bd009efbe6e79ab86c966a2eb7bd0966af93c6b5a8fb5eb21b729a8b2d2262cb79a4f625321b723886dc8d468bcde 0xaf3bc23489b8b9d6f51b25388b9cef11b354842c8d213dbc4a4f9f1763c75ab63a72b53d9b4a8b1ce6e6f79ce8edd228269bce85c88d8127cef46c98e22e57bd8ed5a261c528b15a2f7a1c237b97b1a6a3b57898b962722c736b08d9fbe3c79ab8714a6e4e589c 0x4ad69a13b5a68008d6b61a52498755a6e0a523687559ea3e54ad4b52a311a5724876966e1da39b875d5a80156ad876891a7fabce5febaf01249bd9b9eaf02589ce08e27382389bc009e6ae1c259b0966f38239abc8a5cd621c729b9b9e2b61c728b86dc8e4127cdf) (l 0x97a9e72afebde049ab78248ade4ada9212a56488f55e325d78bc15ef37e1ba259004ebbd3b7a5904d677a5f7abd4b4e5313c5b488f69230123adf0491f7a1ba368869cda23e579c16af3bd4d7b9c9bfaaf01246ef939a6f53c5b6946d699d2b5a4642458911b5a24 0x8ae8d663ed5ad8ff99f424abcd979da6d2c5b6900d6bbe3e579d015abbd0916344659cd12d3b698feaf792d5b694acd5a52d6a9b8b6926e2da34697e99f62d534a8b552b14e5d9c08d1ab63e769d004dfbd4e678a004df7a1a32450496778125adf86e89201248cd 0xd5f7e3d59ac9f726f25da6bc4f569ad3d5a69869c9213d574b0055f7c1357df5315a6e4d58bc0d26b34159acd04e6b361a23670096bbc025adf97f5e725fa79c9baa7365e7abc8b952b53d4a8c4a95cd023abef0d5a6fa2d379c8b8d6b52c3b698faaf363fe57d 0x4fb35222d347a42849181237ad04926b40137ad8754da61da36c97b5a2c156acd82849181579bd87695a25fdabe004d77c0135ad8f562b00359ad4f56a712c39480055f351a372897f5ead0a1756875ce68017acd8fb5a712c478b539f26c35acef4ed5da12d5a6b 0x491720a124805e77bc12489c04922f21d569a8f5d9f00159ad0491f363d649a87548da1d53679719eae3fc57a4b571a60ca3575316a6d4d5c9b87289160ca23500d5f3d2d579a87709193d569a877166a1c569a04d9f3c0157cf04d5f3e1c759a870c9155ecd68 0x8b70d1a5ec7ab875526a5fd6ac8b14d2a2c647a8b191ec0126cd935a6b14e7dac4f12a2d2a67348b54d1a1da5694f1a62c1569cd048da6a1d5257875492d2c57694b15d213957688728da60ca15787288d61ca3574a8d5a21da35c868cd641359cd4b0d52001245a 0x41c945a1d257c15a737e3fdace8f699f23dc67c08d737e3dc67a8ff577a2c73690095f3d1c25368b14d222a53488748d9c0259ad0095f352c7a484ad64d22a534997599ea2a734997f19ea5fa67c97299ea0ca1260049b3d2d6a498b192680126ac08d1abe2ca346 0x8ff9eb23ed67d08d23363d569c4f15da00127af4b1e9a60c75688f695a12c36484b4f1a63facde832848e3fcade00de6f65da78b8ff59ea3ed79b97b5e2e2da3698f5d9e92d356b4b4d5a23f75de97ddb392d3a6c976a6f11c694815a37be3ed57c8b4d5f23d769a) (l 0x4b169a21953684b19e2e19736800d6b353d5a8b4a4d5a12c364b4b56a2d2d5a68829c8e52d694c4ad65a25d79ac97de6f13d4a8b829c4914e67bd4b1692d3c5aab4b169214e57ad0496b392d694b015ab3a2e567c5f6b22e2ca49b8b28d154d7c9b4f51e2a2d357a 0x870d66a1c756a9ffaaf4159ace8714d1e1c5249536722e3c548a4b0d62c359bde8f1d2263ec59d8f1d26a1733564f169ad4e57bd535b22d3c5a8b979eaf4057abd4ed5920348cde8b959e91d57235356a2c056ade015a6f12c5a6b8b1522a2d548b015a6b92c5a8b 0x46495a0259def4f565ad3d586b0966f352d678b0d5a6b8356ade872966e1ca2468f2926d3c569b97999e81236ac5366a2c1367ac53632252a35468715a6e1a523697b2b341569bc008dab92a35484acd1221ca3689faa3361ca2594b0e92e1ca79b0d66b3a3dc69b 0x97deb3407acdf979e7365e78cd4f1612c02359a008d6262ec59d00d66b12c3a688f9da692b3a688f9eaf40359cd4fb35e40379bc8f695ac25abef08d6b362da3684f1a12e7fa8de4ace9213b69488fdda6a5da68b8bb5a725f78de63a6af13c596b4689cd4368def 0x9faa6f13c6a598b8d59e3c77ab8b1d5a8023cdf0de73793c6a4b08d5ab23e769c4f5a970169bcd46494e21d259a4a8dd60259acd4f5a92e3d768b0049f382356cd095eaf62d739a095a6b63feacd8fb19f23ec79d0d5a2f4235ace5fab2f61a23598b28d652c3a6b 0x4b2692e5e767c8b5da692d5a484b565201279bc8b5da6d0a275608e6b34249acd4b5aa711c2938829c4a606213487492680234898f1d5a63ea7cd8edd5a52937588fe9f792937568f695b0123abf048eb351a35238f69a30023ade8ee95a27da8bc8ba9a762ea69b 0x8aa559e1ca26987295a57fde8b4f19e6e5fe67e08d22f4012ace08d22761a23454b120ec0179bd4f66a2d3c9a8b055eaf61c729a979e6b54d578a4a95ce21c529a97b1f358eacbd8709668259ace08e6b380257ce8b71eae1c23468708d160c2157875ca681269bc 0x157aef095a6ba1a2346095ab36192348) z z) z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x235b57cd89be248b9abd4acd23684abd67bc5acd8abd89cd67ac267a0234348c7cef012457bd23696bcd357a9abc489c48accdef5ade7ade2359248a234a5bcd67cd234967bd367b89bd7cde348bacde57bc12348bcd256923483569348a7acd2357abcd367aabde12567bde013589bc0235bcde7bcd9bcd1235012501232356 0x1bcd67de367dabef57cf67bf56bf015725687ace59ab49ab56be9bce0257367c357b8abc59ac6acd257a136956ab569b3bcd7bdf57de23587adf015babdf57ce1368359a3489125b69bd56bc134967be9acd37cd37bc35bc02360256256a259a135635de1248235d235c35bd248c235a035667ad23674abcbdef8acd48bc37de 0x59bd12496cde69bc489b7bce5bde5cef569c56cf7abc15697aef48ab35cd49ad59bc89ad69ad69ac579c567c567b356725674bcdadef349b357c234757ef37af46ab67af256b7def236bbcef349a0156135757bf7abdacef47bc57beacdfbcdf56ef367f357989ac89ab025a12590134257c357d57df25bd03489bde12571237 0x237d49bc56cd356b37bf37ababce1258013689cf3bde5bcfabcf2489249a238a35ce359b35be35ef368c01267bef057b79be79bd78ad69ab579d579b569a567e567d567a5679489a469b468c467d467c467b458c457c35893468345a1567056727bc79ac79ab126989ce234b68cd59ad356a257d25cd235e357837bd27cd5cde 0x279b279a27892689267924782468245b245a23462345179a147912461245079b079a024602450145148b67ae56ce37ef8acf5abc67ce0357123637df157c2acd015a59cd8cde35ae35ad12676ade013a159a56ae59ae5abd5aef26bc357e125c13597cdf257b2bcd25de2cde56df49ac27de148a267b389b389a23bd1268267d 0x289a6abc015c237c459d156b37be36ab35bf359c03673789345e367e02380248238b1238079c078c356878ab035889ae79de79ce79cd79bc79ae79ad78cd78bd78ac689d689c689b679d679c579a57895689567f478c469d469c468f468b467a457b456d456c456b456a379c379a368936783479346b346a3467345d345b3458 0x269b249b459c156c468e15ad135d28ac67df379b246a237a56af057a056a125a8ade78ae358a1579369d234c457d69de57af45ab012725ce13485bce26789ade5bef346c347b0368458a69cd389c256c369a25bc125d057c49ae279d25896bdf279c47bd078b0789179b17897abe135834699ace56bd5bdf246902689cde0346 0x129a89bf25ac34783acd38ab259c127d89de0359123a035a269a57ad345c69ae157a59de156a0345678c8ace8bcf459b47cd239a36cd37cf39ac369c357f5ace68ac267c67cf47ab) z z z z z z z)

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

private def initPktList : List Nat := [0x4567, 0x4678, 0x4679, 0x689a, 0x456, 0x1456, 0x2456, 0x3456, 0x4568, 0x4569]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 6 7 9) true) fun s =>
  bindOpt (addLit s (tri 6 8 9) false) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 6 9 10) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) true) fun s =>
  bindOpt (addLit s (tri 4 6 7) true) fun s =>
  bindOpt (addLit s (tri 5 6 7) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 6 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0xf0 0x148 0x136 0x138 0x36 0x38 0x3a 0x3c) (l 0x99 0xa5 0x192 0x200 0x284 0xd1 0xdd 0x1a2) (l 0x210 0x294 0x330 0x3e6 0x47 0x65 0x8f 0xc7) (l 0x22 0x24 0x26 0x28 0xec 0x10060381b4dca3d 0x51840486125249dc5a9f 0x8c2115538d3) (l 0x9c786125249d6ba1b 0x71e115118d3 0x60f8b8f44e0253a845 0x3ac67ad846a114d0b75 0x7086d51d1b8 0x16c84571e6e4208cf 0x38f43eb51c4226 0x919e684bea3b8be30d5db8d) (l 0x6d06ae3d0f929 0x6ae3d118cf 0x2171e88c22ad7 0x402a0856c22d71e1145ea3a 0x2401815 0xd2d80f 0xc8c80f 0xcb980f) (l 0xcf080f 0xc2181b 0xc6c84d 0x142281f 0xb00b 0x2b00a 0x5c94841 0x5cc1841) (l 0x5cf8841 0x5d3a841 0x5d88841 0x5de3841 0x3402a 0xacdc8cb 0x124dc8d7 0x125c48d7)) (n (l 0x1cb4815 0x1cb9815 0x1cf0815 0x1c22821 0xc00d 0x1600d 0x2c00c 0x6494843) (l 0x64c1843 0x64f8843 0x653a843 0x6588843 0x65e3843 0x3502c 0xb4dc8cd 0x12d1d8d9) (l 0x2d010 0x7494845 0x60c0e845 0x74f8845 0x9d40e845 0x7588845 0x75e3845 0x7469845) (l 0x36030 0x74078 0x7507e 0x2e03f 0x4a4da83f 0x4a41fa23 0x4a41faa7 0x4a41fb43) (l 0x4a41fbf9 0x8dc1f983 0x60c1fabb 0x60c1fb57 0xfcc1c0d 0xb441f9f1 0x7c5b683f 0x7c41fc23) (l 0xe141fa75 0xfd3ac3b 0xfe2ab11 0x6e41f8d3 0x89c6983f 0x34c1faab 0x8ec2e8df 0xafc2e8df) (l 0x175c48df 0x8e0d5 0xbb0d5 0xb646aa3b 0x252d815 0x248c815 0x24b9815 0x24f0815) (l 0x2410845 0xd00f 0xcfc8780f 0xfd48780f 0xd4cb480f 0x1024b480f 0xda4eb80f 0x107ceb80f)) (n (l 0xe052d80f 0x96e1b80f 0xbde2880f 0x1700f 0x6cc8c80f 0x8848c80f 0xa948c80f 0xd048c80f) (l 0xfdc8c80f 0x8d4b980f 0xae4b980f 0xd54b980f 0x102cb980f 0xb3cf080f 0xdacf080f 0xe0d3280f) (l 0x9961c80f 0x2c00e 0x10c9481b 0x10cc181b 0x10cf881b 0x10d3a81b 0x10d8881b 0x10c0dbc7) (l 0x34c2181b 0x6940d88b 0x3502e 0x3502e 0xbcdc8cd 0xbd138cd 0xbd558cd 0xe24268d9) (l 0x73076 0x4dc1a65 0x2d012 0x1149481f 0x1140f983 0x1140f9f1 0x1140fa75 0x1140fb11) (l 0x1140fbc7 0x2340f9a5 0x36032 0x33cdc833 0x33c19a27 0x33c19aab 0x145c48db 0x7407a) (l 0x5c856 0x75080 0x2f041 0x104949b5 0x10494a23 0x10494aa7 0x10494b43 0x10494bf9) (l 0x1051b983 0x1055d983 0x104c1b57 0x104c1c0d 0x105689f1 0x104f8b6d 0x104f8c23 0x1053ab85)) (n (l 0x1053ac3b 0x10588c55 0x6e469841 0x89c69841 0x34d55841 0x8ec6f85f 0x37c2fad5 0x8f0d7) (l 0xb651d8d7 0x1a30e4 0x10015 0x555b969 0x55b49d7 0x560f9d7 0x55c0a5b 0x552dc37) (l 0x557bc51 0x1a015 0x54d9919 0x5510919 0x551a973 0x555c973 0x55aa973 0x5605973) (l 0x55679e1 0x55b59e1 0x56109e1 0x55c1a65 0x5629b01 0x2d014 0x8494845 0x84c1845) (l 0x84f8845 0x853a845 0x8588845 0x8422bc7 0x84d288d 0x36034 0x36034 0xd4dc8cf) (l 0xd5558cf 0x8ec298db 0x14d6a8db 0x14dc48db 0x7407c 0x8790a 0xb4964 0x4a882) (l 0x41858 0x75082 0x30043 0x35043 0x35061 0x10c949b5 0x10c94a23 0x10c94aa7) (l 0x10c94b43 0x10c94bf9 0x10d1b983 0x10cc1abb 0x10cc1b57 0x10cc1c0d 0x10d689f1 0x10cf8b6d)) (n (l 0x10cf8c23 0x10d3ab85 0x10d3ac3b 0x10d88c55 0x6944d843 0x6e469843 0x89c69843 0x37cdc861) (l 0x37d55861 0x8ec6f861 0x37d5f861 0x37d6a861 0x37dc4861 0x8ec459a5 0x22cd2abf 0x6c8cc) (l 0x66095 0x6e466ac1 0x6c0a1 0x900d9 0xbd0d9 0xb651d8d9 0x365c6abf 0x1130e6) (l 0x1550e6 0x1a30e6 0x46884 0x8790c 0xb4966 0x12da58 0x3685a 0x4b884) (l 0x8c916 0xb9970 0x5e85a 0x75084 0x31045 0x36045 0x36063 0x114949b5) (l 0x11494a23 0x11494aa7 0x11494b43 0x11494bf9 0x1151b983 0x114c1abb 0x114c1b57 0x114c1c0d) (l 0x115689f1 0x114f8b6d 0x114f8c23 0x1153ab85 0x1153ac3b 0x11588c55 0x114dc8d3 0x115558d3) (l 0x18d1d8df 0x18d5f8df 0x18d6a8df 0x18dc48df 0x6208d 0x2351d9a5 0x234d2abf 0x2356aa13)) (n (l 0x235b8a13 0x5186c 0x67097 0x33d1e9b9 0x33cdcac1 0x33d13ad7 0x910db 0xb651d8db) (l 0xe346dabf 0xf50db 0x1130e8 0x1550e8 0x1a30e8 0x1fe0e8 0xd00d2 0x1070d2) (l 0x1490d2 0x8c10f 0xd911a 0x11011a 0x15211a 0xb9169 0x11a174 0x15c174) (l 0xf01d7 0x1671e2 0x13225b 0xda126 0x111126 0x153126 0xbf169 0x11b180) (l 0x15d180 0xf61d7 0xf71d7 0x1681ee 0x1b61ee 0x1c2272 0xfd1d7 0xdc144) (l 0x113144 0x155144 0x1a3144 0x11d19e 0x15f19e 0x1ad19e 0x16a20c 0x1c4290) (l 0x94119 0xda128 0x111128 0x153128 0x1a1128 0xbf173 0xc1173 0x11b182) (l 0x15d182 0x1ab182 0xf81e1 0x1681f0 0x1b61f0 0x13a265 0x13a271 0x1c2274)) (n (l 0x21d274 0x22a310 0xc818d 0x11c190 0x15e190 0xfd1e1 0xff1fb 0x1691fe) (l 0x1c3282 0x1ea3d1 0xce173 0xd019d 0x11d1a0 0x15f1a0 0x1ad1a0 0x2081a0) (l 0x10720b 0x16a20e 0x1b820e 0x21320e 0x14928f 0x1c4292 0xfd1ed 0x998ea) (l 0xa18ea 0xdc0ea 0x1130ea 0x1550ea 0x1a30ea 0x1fe0ea 0x6f8d2 0x6f8d2) (l 0x9491a 0x94926 0x8f4949b5 0xb04949b5 0xd74949b5 0x4a56ba23 0x4a5b9a23 0x4a614a23) (l 0x4a5c5aa7 0x4a620aa7 0x4a62db43 0xc0974 0xc1974 0xc1980 0xb64c1a37 0xdd51b983) (l 0x8de15983 0xe34c1abb 0x110d5d983 0x1174c1b57 0xf89e2 0xf89ee 0xe3cf8ad1 0xb46229f1) (l 0x117db69f1 0x13aa66 0x13aa72 0x1185c2a75 0x188b02 0x188b0e 0x1e3bc4 0x6909b)) (n (l 0x8ec4d9a5 0x26cd2abf 0x26d6ba25 0x26d54b8b 0x8d0d3 0xa20d3 0x34d1e9b9 0x6e469ac1) (l 0x6e469b5d 0x6e469c13 0x34d13ad7 0x89c69b73 0x89c69c29 0x34dc5aab 0x34d55c41 0x6f0a7) (l 0x930df 0x37cdcac1 0x37d13b73 0xc00df 0xcf0df 0xb651d8df 0x37d1db75 0x37dc6abf) (l 0xf70df 0xe3c6fad5 0x1480df 0x37e30b89 0x1071f1 0x149275 0xd0990 0x1079fe) (l 0x149a82 0xdc9a0 0xdc9b2 0xb64dca3d 0xdd51e9b9 0x10ad1e9b9 0x6e5c6ac1 0x110a0e) (l 0x113a0e 0x113a20 0xe3d13ad7 0x152a92 0x155a92 0x155aa4 0x118555b8b 0x112a22) (l 0x154aa6 0x15eaba 0x169ad0 0xe3e30ad3 0xdc9b4 0x113a22 0x155aa6 0x1a3b42) (l 0x11da36 0xb65c7a3b 0x15faba 0x1185c6abf 0x1adb56 0x1adb56 0x16aad0 0xe3e30ad5)))
open T8 in private def ml1 : T8 := (n (n (l 0x1b8b6c 0x1c4b84 0xdc1a5 0x11e1b8 0x1601b8 0x112213 0x113213 0x113225) (l 0x16b226 0x1b9226 0x214226 0x154297 0x155297 0x1552a9 0x1c52aa 0x2202aa) (l 0x1a3345 0x22d346 0x80d011 0x100f00d 0x1805820 0x817011 0x101900d 0x582000d) (l 0x5820011 0x1805834 0x2c21018 0x6021011 0x2c2201c 0x342201c 0xc3b866 0x201a00f) (l 0x4c2101a 0x3c2201e 0x10404052 0x243e868 0x3c41868 0x3c5d868 0x39c3b868 0x3ac40868) (l 0x18821820 0x544286a 0x31045820 0x33845834 0x25469042 0x28469042 0x2546f060 0x545e86a) (l 0x1f47486a 0x3ac35083 0x48866852 0x33493060 0x5ccb3020 0x25c69044 0x34851844 0x3ac36085) (l 0x33c93062 0x36e3037c 0x6e4ba143 0x600d28eb 0x6dcc0133 0x6e4c0143 0x608d28eb 0x6dcc1133)) (n (l 0x6e4c1143 0x4ccf1225 0x8e4c69e2 0x89cf1143 0x3acf7213 0x4ccf7225 0x8e4f718d 0x8ecf719d) (l 0x3acf8213 0x4ccf8225 0x8e4f818d 0x89cf8143 0x8ecf819d 0x8f4f81af 0x8e4c6a0e 0xaaca1a66) (l 0xafccea66 0x3ad39297 0x9c8c6abd 0x9c8fdad3 0x9c955943 0xafd3919d 0x9c96aa0b 0xb6518a72) (l 0x3ad3a297 0x9d099aa9 0x9d0c6abd 0x9d0fdad3 0x9d155943 0x9d15f99d 0x9d16aa0b 0xb6518a74) (l 0x635492bd 0x7ed69a92 0x37dc0460 0xb5954a20 0xb6155a34 0xdd11a347 0xe31a3ab8 0xe39a3ace) (l 0xff62e354 0xff62f36a 0x1181feb82 0xb595fa22 0xb611b297 0xb611b2a9 0xb611b2ab 0x889c4b72) (l 0xa99acb8a 0xa99c536f 0xa99adb8a 0x8d9ba347 0x8d9ba389 0xe315d345 0xe315d347 0xe315d371) (l 0xe3968345 0xe3968359 0xe3968347 0xe396835b 0xd0a08c5a 0xd5a2e3fd 0xd5a13c5c 0xb42223fd)) (n (l 0xdb22f3fd 0xff630384 0x104630384 0xb6555239 0xe35a32bd 0xe3da32d3 0x1185fe387 0x5803815) (l 0x1409818 0xc0781c 0xa803815 0xf80180f 0x141f013 0x1c1f015 0x5c20848 0x1200c843) (l 0x1202281d 0x5c2084a 0x642184a 0x1282281d 0x5c2084e 0x642184e 0x742284e 0x3c81f929) (l 0x3d01f929 0x3e01f929 0x4181f929 0x4701f8d3 0x530b9811 0x5301f983 0x5381f983 0x5481f983) (l 0xfcc1960 0x6981f983 0x6e81f9f1 0x6f01f9f1 0x7001f9f1 0xfcf89ce 0xfd0a1f1 0x8a01f9f1) (l 0x240a81a 0x2417015 0x2420015 0x10c2601b 0x1140f84c 0x10c2801b 0x6c458ca 0x104948f6) (l 0x34c7b041 0x4647d00f 0x104948fa 0x4648400f 0x10494908 0xbc8f0cd 0x33c1991e 0x34c8f041) (l 0x5a409950 0x4cb9950 0x104c1950 0x5a4aa00f 0x5ccaa00f 0x104c1954 0x5ccb100f 0x104c1962)) (n (l 0x6dc49962 0x6e465962 0x6e46b962 0x694bc089 0x6a0b480f 0x6a0b980f 0x6a0c1841 0x104f89be) (l 0x84c449be 0x104f89c2 0x84c449c2 0x784e800f 0x104f89d0 0x1050b1f1 0x8a8f080f 0x104f8a2a) (l 0x1053aa42 0xaac65a42 0x1053aa46 0xafd4d0d7 0x9955700f 0x1053aaae 0x1053aac4 0x8422852) (l 0x846108d 0x10c948fc 0x548c90a 0x10c9490a 0xd467920 0x34c90043 0x10cc1956 0x69445956) (l 0x6e4ab0cd 0x54b9964 0x10cc1964 0x6944a964 0x6dc4a964 0x6e466964 0x6e46c964 0x10cc197a) (l 0x694bd08b 0x6e4bd0cd 0x54b99aa 0x10cc19aa 0x10cf89c4 0x22ce2213 0x89ce20cd 0x8ece20d9) (l 0x54f09d2 0x10cf89d2 0x894e9095 0x89c669d2 0x8ec6c9d2 0x7a045a13 0x89cf40cd 0x10d0c1f1) (l 0x8ed0c0d9 0x55161e1 0x10cf8a2c 0x8b10988b 0x89d160cd 0x10d3aa48 0x22d24297 0xaac66a48)) (n (l 0xafc6ca48 0xaac66a56 0x3655fa56 0xb546ca56 0x10d3aa9c 0x3655fa9c 0xb554e0d9 0x10d3aab0) (l 0x22d4bab0 0xaac66ab0 0x10d3aac6 0x22d4bac6 0xaa563095 0xaad630cd 0x365c4b38 0xd144ab7a) (l 0xd1c66b7a 0x365adb7a 0x1146d09b 0x4a486045 0x114910d3 0x60c22966 0x25cb31b7 0x598679b9) (l 0x598db8a3 0x6e4b30db 0x114c197c 0x234be1a5 0x25cdb97c 0x33cdc97c 0x114d6183 0x7c4229d4) (l 0x25d129d4 0x33d139d4 0x89c6d9d4 0x8ecea0db 0x114f89ea 0x234f5213 0x33d139ea 0x114f8a1a) (l 0x8691d8db 0x115171f1 0x23517213 0x25d17225 0x8b867a27 0xaac67a58 0x36d55a58 0xafd2c0db) (l 0xb552c0db 0x1153aa6e 0x23537297 0x1153aa9e 0xafc6da9e 0xb554f0db 0x1153aab2 0x2354bab2) (l 0x33d55ab2 0xb55590db 0x1153aac8 0x2354bac8 0xb204baa9 0xb2067aab 0xb215f8db 0x11588b0a)) (n (l 0x36dc4b3a 0x25dbe345 0xdf067b47 0x6e4ba0d3 0x6e469980 0x6e46999e 0x6e4699b0 0x89cf10d3) (l 0x8dcf7183 0x89c699ee 0x8ecf71a5 0x8dd0f183 0x8ec6fa1e 0x4a519223 0x8dd19183 0x26d19213) (l 0x26d19225 0x89c69a32 0x4a553a72 0xb45391f1 0x34d55a72 0x9c8d2abf 0x4a553aa2 0xa895d983) (l 0xb45511f1 0x37d5faa2 0x37d6aaa2 0x4a55b2a7 0x60d5dab6 0xad9689f1 0x34d55ab6 0x37d6aab6) (l 0xb3094aa7 0xb315d983 0xb31689f1 0x26d4bacc 0xb3069aab 0x37d5facc 0xe153ab02 0x4a5a1b0e) (l 0x34da3b0e 0x4a5a1b3e 0xcf8c1b57 0xdb59f1f1 0xcf9c2a75 0x37d9f389 0x4a5a9343 0xdb4f8b52) (l 0xe153ab52 0x37da9389 0x4a5b4343 0xda0c1b57 0xdb4f8b68 0xe15b4275 0x37db435b 0x37db4389) (l 0xe0094b43 0x60dc0357 0xe01b69f1 0xe01c2a75 0x34dc0347 0x37dc035b 0x37dc0371 0x34dfebc4)) (n (l 0x4a5fcbf4 0x60e06c08 0x115588c08 0x1078c1c0d 0x4a61b3f9 0x60e1b40d 0x10ed3ac36 0x60e2840d) (l 0x7c628423 0x10ed3ac50 0x34e283fd 0x8ecf81a5 0x7c11e9b9 0x9d0d2abf 0x9d16ba25 0x9d0dcac1) (l 0x9d113ad7 0xae113ad7 0xb38dcac1 0xc4155b8b 0xaadc5b54 0xaadc5b6a 0xa996ba25 0xb655323b) (l 0xae912ad7 0xae913ad7 0xb40dcac1 0xb416ba27 0xd09c6abf 0xe3da12d5 0xd59c5aab 0xe3dab2d5) (l 0x6e5b635d 0xdb1c5aab 0xe35b62bf 0x6e5c235d 0x89dc2373 0x8edc2375 0xfe1b8c5f 0xfe230b89) (l 0x1116062d5 0x1031b8c5f 0x118606389 0xafe11443 0x118611389 0x10e9a3c5b 0x8ee1d42b 0xd6e1d45d) (l 0xdc61d45f 0x8ee2a42b 0x11156ac54 0xe0e8 0x104402a6e475885 0x1b41ab8e4467ee14c60 0x25b2594c0a37 0x2d947a06c8d843) (l 0x6b8c24a55182f 0x58210e30b8d 0x41ad6c8150366945ea258c2aa55f09b 0x1c70434467ed12460 0x8630c20aa78c2514bdb8d 0x418c2ac5c238d 0x80804471c054dca3a08630c209a4 0x871816b8ea)) (n (l 0x10c458412f71847538d 0x835ad971e34cc18ea 0x301ad6cb8f36a06c69b5c42510dc4929 0x835ad971e6e4c1a33 0x16cb8f08622c208ea 0x5b2e3cdc8c30824ce30182 0x71e6e4218c31061056c933 0x4318442809266a9d51b8b) (l 0x11847594557e06c0a885 0x80301f0883ac21814 0xe3c0d9451d68ec0a885 0x80445b010d1d01b 0xb6116c6008610553983 0x8286622929 0x5b1180219823729d061933 0x100602007c222d871f18021982372105c69a4) (l 0x410d1d9a5 0x11846981b4788cdc6965 0x41adc7c611a606d1db8d 0xc38f8c206d1dad7 0x41adc7c6103689cf8acd 0x71f1842181b 0x71f18421ad7 0xe3e3084318610553945) (l 0x1b086b6615a3d 0x3610d6cb8f 0x82d93721b02188b18610441b8f 0x17b086ae861841446a9e30a26 0x21c612e4aec0dab8 0x11184371d18042010 0x12d9086104d0b8e0886e4080c302a3ac99982 0x16c8433428f1b8a3b) (l 0x8030431d607c10814 0x10165b010c458108c01100ea3a 0xc2744d88e808abf 0x82184154e515c7c61 0x106b71e4a4302d5 0x604304d1db8f2501b4048df 0x406c359a4476e3e308df 0x6b71f18417929) (l 0x8359b971e60519ad9 0x10061d61781a814 0x8359b971eb65138d3 0x406c35c6171e89d558d3 0x6b8c20bd6018206a414049f1 0x349b88c21056c8d3 0x47ae3c20ad9 0x71f180c69180822f11d929) (l 0x71f18420929 0x6088e3c362d908234a30014 0x41826e38fdc60 0x1051e9438c28e1b9aab 0x82b0630b8d 0x411791816b942 0x30412e4968211b9178211c7460 0x18210d2178e3a30abb34889d6ab8d) (l 0x1b11e1823e10e9b9131 0xc104b91e00846e45e0eb71f180362d9 0x82e3e30ad9 0x102400737017e30abf1a4b64daa3a 0x160b8f1a649c1001f88687dc49d5 0x12704007d5fb8d 0x14571e88c0f8c5 0x38f13634e30845)))
open T8 in private def ml2 : T8 := (n (n (l 0x8e3c698348c2afcf88ce 0x3c8038eb0184a46d18c 0x71e105118d3 0x71f1842281f 0x2ee3e30841 0x71f1842281d 0x46108aa9d6c183 0x71f18422ad9) (l 0xe3c06c61080348418eb 0x37200dc780d8c210069045 0xe00c108963e2b314b86d 0x1c01b8f0331842009a0886e41f8ea 0xdac615b07c4c183f 0xda8038c2b60f88092cc751d5183 0x1b5007184108845b07c560014 0x380371e066308d20426e475884) (l 0x37201c0a0c44667c475883 0x36a01c01c6158005119ad836e7c499821 0xe3e308d347807519967 0x6e403817006e3c06c61 0x140cc6013407c7503f580600201f1 0x1c7a0f06311436ad5 0x6e40380371e066300d2088b607503f0ba0c4bd040 0x8c0b6099a3307edb1539b7) (l 0xdcc605b07c5601331687511983f 0xd25b03ac420420100fd5f132 0x1b900e05c01b8f01a348222d8 0xc4d02108084d19009 0xe05c01b8f0331804d01f0422596cac01d40fc2e9f1 0x1c7803134084751a507e7b820009 0xf1815583f4e80d482983 0x3b8f006268108960331816c8ea0ea0fcf7040) (l 0x71e05d6c841 0x3b8f0063482200d8c0b65600ea 0x1dc78031a4112302d91d60fd119f1 0xe3d119ee168189c5b56 0x1b971e00c028d20431816c8401080fcf8014 0x6e403b8f0063482200d 0x38f00626810ad908039d09809 0x1c7803134084752d90800f874809) (l 0x771e00c69044029180752d9 0x30423a91b83e1ce7c5c6809 0x37201dc78031a4112300ea 0xe3c018092ccbd16c8ae0da88dc59f1 0x38c0025d52d8466a9db6236 0x6e403b8f00634822460 0x1dc780304225a308ea07c39c74809 0xdc80771e00c69044) (l 0x38f08a0fd6c9f1 0x38f08ab64bb01d 0x3038148d297c 0x372e3c018d208a078100ea71ab60c0009 0xee3c22c60556020219f1 0x34201c368ea71a8d446835 0x37201dc78031a51801f8ea 0x6e5c780308ab6404a376ae890db311) (l 0x1dc79ff0dab6446835 0x11553c6007eb60f8983 0xc694601d60241a1f101c9d1b52ab 0xdc8030381495517c 0x1a100ee3c368c55a2e351d835 0x6e403b8f00634a3003f 0x63481a0eb01260d13883 0x38f00634822a238c02b8070341d602568983)) (n (l 0x1b971e00c690458c02b80701c0683ac04ad9 0x1c78031a411511aa78c02b8070341d60256c183 0x3b8f52611553c6001033c219f1 0x1b900ee3c018d2 0xee3c0184459a1b51b983 0x1b900ee3c018ea 0x36a00c22009253174b3b53 0x1b900e00ca2844028038758093e289d19932) (l 0x604101d546f17dc481d 0x71e00c699816b8111091835ae08066223 0xe6e5c7803 0x1dc78091347c56c87d 0x37201dc78d28c0110751f1 0x38f01283c108ea5b2600b30e9 0x701221512815 0x6e403b8f1a5180220ea) (l 0x771f18010ad93e24cd55841 0x1e60dc48170b2a3da9c5d 0x771e0256c815 0x1b90281b0ce982 0x71f1811238a 0xdcb8f012084078143e01b1c481717450cc1c45 0x1dc78d25b2e2c311450827b911983 0x6e403b8f1a5180222d9) (l 0x9042e342d93346e5c8c1aa9 0x6e4048214461b0a18bd 0x1c048215b0b40078350b605cbab8b8828cd53a36 0x1c1085b2eb105c4a8f54e8ddaab56 0xb60078177128cc2ca36 0x6e403809042b60f8ad001e0d42d817306ae9c5c41282e2547966 0x7042b6020a2b54ee2e2f983 0xe024f8815) (l 0x24109752e2dd615a35 0xda80904288c36929 0xdc80771e34a30044 0x6e403b8f1a51816c9f1 0xdcb8f00434a300455b27c007983 0x38f08ab64bc01f 0x23a01e5f00f0ea 0xdc80771e34a302d9) (l 0x1a100ee3d078451d48d5c688b 0x6e403b8f1a5180070ea 0xdc80771e34a3000e 0x34822ad801e3a9c69f1 0x684010d208a03d09445264e34ce040 0x71e11568a3c4761045a00d0ee2ec73abe 0x1b900ee3c69460 0x771e0254989a8c2084752d9) (l 0xee3c04c610423a91ba351d2b38b3183 0x2308ea1d2aec3138d 0xdc80771e3482200e 0xdc80771e348220ea 0x36ae3e30ad7 0x1dc78095271851382101e0505d2d9 0x46144603d108175b060dc5a34 0x230a2301e05d6c38b466dd092236) (l 0xdcb8f8c2104999f1 0x1b900ee3c69044 0x372e3c010d28c21140a040 0x37201dc78d2 0xee3c010d3581180819055b28d0c18ea 0x6e403b8f8c07c4072d9 0x34c0dad888a1acc1aab 0xdc80771f180f880e)) (n (l 0x3b8f1a6b016a00f5b28d0c18ea 0x1b971e008698148c0b5007ad93063ac412ab 0x37201dc780f5b260d55227 0xdc80771f180f8ad9 0x6e403b8f3e203d6c38b88239dc4a36 0x1b900ee3e301f1 0x1b900ee3e3000e 0xdc80771f1816caab) (l 0x3720515f1f05b06084286c 0x37201dc7c60 0xe3c69c615b060c36aab 0x34201dc78021a60f82123c6b91851380e 0x6e403b8f 0x5ae348071830da0d075a27 0x1b58c10a53a83f 0x1b58c10a53a845) (l 0xda8078c0b656bad35aa34807183 0xdc8078c03480706c 0x1a100f1816cad7478348072375762ec368ea 0xdc8078c034807035 0x2302d7478348071820da3ac1a227 0x1b900f1806900e 0x4605ae268078ea 0x3c605aedd46900f0d860d1d227) (l 0x1b58c0b4c0786c1090a43e003 0xdc8078c034836183 0x1b900f1806906c 0x4605aedd46900f0da60c04a27 0x6d46900f1d61b4c181485239db89fa 0x4606ea8dcd2384 0x6e5ba8eb46e5145d9fa08a080a081f 0xdcad91a403c75a3728a2ecfd01e) (l 0x37201e300d2 0x3e0283ac0706c 0x1b900f180c197d10602440803 0xdcacb71a3acc186b00a204e5956 0xdc8078c0038c1a74 0x1d6a9811d6214b3821 0xdc8078c0038c19fa 0x36b1821486d4ea00c04821) (l 0x1b900f18007183 0x37201e3000e 0x3731816997544ce342d80f0040255d02102e7ecce966 0x1b900f1815d06c 0x1b95b239cc186d0401dc0b966 0x1b900f180c19fa 0x6e403c60 0x78c21b168b8d46c8740a008) (l 0xf184362d171a8d10e905 0x771d184c186c5a20387538d 0x6e5c71833a889cbe141 0x37201cc18a23a889d5d808 0x23097568eaec0b90309a8751aa36 0x1dc74613060d4ef1d41d4aecb835c6e440c268e9 0xdc8073061b0fd00e 0x1b900e60c361fa) (l 0x1b900e60c360ea 0x70d83ac0703e 0x1b900e60c3600e 0x1c703f686b3c99a25 0xdc8073061b1c683f 0x1dc746106a03dc6aba4684cc0ba27 0xdc80704203dc6ab8028b54a1ab7 0x11848b0145aa2e9c5c0c)) (n (l 0xdac6130205dc585f 0x1b900e60c3638d 0xda80771c5d4360eb01ee300ba270282d05d2ba 0xf184ba86c01e89c0a133174aee211722e0dc892236 0x6e4039830d805d13814 0x1b500e60dc6015 0xda80704203dc605b02edcd092ba 0x46103e03c2d81746caed38b81) (l 0x3c6130607c1080f0b605e14a36576504a1b47 0xdc98304203c2d8096e68495d94341716dab128 0x1184c180f02eaedb88bb 0x37201cc186c 0x23086d042b45b69f1 0x4613061b5c6a1d01c0844b0940123a8f82b7 0xf184c197d71a268440450c6a5c04803 0xe60c1a2d944a26810008) (l 0x4613060d113b8d5b2894070d208a02475803 0x71d184c186d71a87512aab01cadc290941b43384b021 0x1b900e60dc6a1d44aaac070d3 0x6e40398302e89dc680e 0x4001e110428d2 0xdc80730605d13b8d 0x1184c186d71808469b47 0xdc80730605d13821) (l 0xdc80730605d1380f 0x6d403b8e3060d020227718080070d2 0x1b93061b40b8205b26dda3166 0x1b900e60c0ba27 0x37201cc181701e50c10abb 0xdc80730605c078d2 0x1b900e60d1300f1a6085c68ce 0x37260c368176e68496c8d303a0815d38c) (l 0x1b900e60c0b80f 0xdac613061b41a22601c084220d2 0x1b900e60c0b821 0x46144c1140e2ab006024292b2 0xdac613060d0be81744c038100d2 0xdc9830da05c73a245b2080db966 0xf184c18eb576149b8883 0xf184c18444b2aec01b81) (l 0x1b98c260c36a2601c081c6966 0x37201cc1817 0x1b900e60c07a27 0x1b500f184c181601e898a08d2 0x1b900e60c07b8c 0x37201cc180f 0x381602434875821 0x1b500ee38c186d02c039c60d2) (l 0x1b900e60dc6021 0x60c0b00e35e1a410166 0x1b900e60dc6227 0x37201cc1b8c 0xda80771d184c186d02c039c68d2 0x37201cc1ad6 0x6e403983 0xdc80701e349c60171081b112814) (l 0x6e40380f1a4e300ba27108afc36002 0x6e40380f1a4e300b821 0xc143a3e0dc91e133 0x6e40380f1a405c100eb57e008991f0 0xe38a100f1a405c229f1 0xdc80701e349c6017 0xdc8071a4e300b021 0x46146e50807b8c106b64c001e48e065a29a5)) (n (l 0x1b900e03c6938c 0x46171a5d80b841 0x1b900e348bc2743e00840b0eb 0x46171a5d82281d 0x46171a5e02281f 0x37201c078d2 0x37201c07821 0x6e40380f) (l 0x6ae2ed5f81b8ba00c3019d 0xdc807718084690eb 0x7042d1d6ca3c3de5c5b6b74 0x6e40382119c3480b88544ed1ccea75 0x46146e084752bf33860474a3a 0x1e3098201c0846f0ea57e9d4ce0145b28f1b6981 0x1c0709a1d4e10200620288f0c0002 0x608072d11987c4d7802) (l 0x215a27c404803 0x38ce0b8214418eb 0x37201dc6021 0x6e403b8c1a43ad6ca75 0x230a372e4508070453c0b653ab7202e67430802 0x11bb6d4789bc0e1a5006925be009 0x1e30a3708a7816cb84874dc874abf33840c211a5 0xc63a9b6a3c300e121d01c57eb5401860) (l 0x3c6146e5c8070bb1a4115a39e05b29d5b904133a18536802 0x5a05dab90401156cb8533aa5c01b7c 0x37201dc60d2 0x6e403b8c 0xdc807 0x3acba9f16ea5c874380 0x6e4108eb080adcc1809 0x6e4108eb4ea1015b809) (l 0x1b968e1056c38e 0x372e32308211d603c01275 0x1a17191853a26c57e3480a8fd0222bd6b2d9 0x1b907ed1d6c38e 0xdcb8c8c20847580f 0x71918435843446a9da18c355610499983 0x372e32308211d600869275 0x30211d600821814) (l 0x1b98c210d6c01b 0x6e5c64610423ac010d2 0x719184758831a66056001b56eb64b4165 0xdcb8c8c208475802 0x2308590365d51b227576dd4b9143 0x2c803036054c1a3644f16ca1abb 0x1ad971c06c0aa238b67c4f1965 0x11842c803036054c1c29576d549217f) (l 0xdab8c8c21640181b02ae10c1a36852514a1b47 0xdcc6101c00c0d815306b01b9c2942450dab2bb 0xe32308eb01c00d6c81b2666e40a8bc 0x372e32308211d63496c81b 0x8c23ac22b852643105ca6d 0x6856ca3c086691090e8 0x461006348218e90264c1a3a75 0x6e5c64610423ac692d9) (l 0x38c8c203801ad80364cc0a8531ce6e45e183 0x1b98c20856c045 0x1b9718b60219b6 0x1b95b010da3b8e 0xc219300263a4663c7 0xdcb8c8c2084758d2 0x6e5c64610423ad6c81b 0x38c8c2084698420d660c02b47)) (n (l 0x2c00b660c0ab56416849b9abb 0x1b5084b64028358b6594f8a33 0x8c2108c0ac003460c028354ae849b9abb 0x1b9719184108eb 0x8c2b354b9e300639c17b8f 0x373184108ea576ae469183 0xdcb8c8c23a8691825b211082809 0x11855cad920a0d40186b70a874ba82f) (l 0x6e5c64610423496c842 0x684752d947810c45a3b 0x6e5c64610423496c802 0x8c22144d0034ea0b9a2813 0x7501a02a694ce96e 0xdcb8c8c2084692d9 0x230abb46e0d40d80370a1b5c7981 0x3a91ba1302a674171e8) (l 0x1b9719184108d2 0x214a11b702a67417164 0x14b8535a074034009 0x372e3230821 0xdcb8c8c2b6475802 0x71811462843446d0d6c983 0x372e3230ad9 0x6e5c6461) (l 0xdcb8c 0x3ad5c38802a1f4d2964 0x1b98c28f07582100406c69a75 0x23081b1a66043eb89 0x6e630ad91d610810802 0x2d900606c0aaba468e3899a27 0x3731840181530650d6aab7 0x1b98c200c0d8151789d5c7226) (l 0x61d6108018d2108e215c132 0x1b98c2b647584200634842275 0x46171e8a0c183f 0x6e630ad91d6108108d2 0x1b98c260c36ab7 0xdcc615b23ac108d301ce39c2014 0x6e630ad91d600c69b8e71005442227 0x3731856c8eb084085c7275) (l 0x373184758211a60396a814 0x1b98c2b6475842 0x38d8c210cc101b 0x71b18410845 0x8c2b6421b8f 0x1b98c2b6475821 0x3731856c8eb 0x1b98c2b65c70210360501a983) (l 0x1b98c2b65c7042 0x38d8c269421844114048d7974 0x1913aab71e101151831a414c1a809 0x6e630ad9 0xdcc613e22100107c 0x16c18357000c071602e474947aab 0xb600a964248dd1c5a36 0xcae04d03546aaa420009) (l 0x1b98c2108c18d2 0x37318421183 0x373184210eb 0x2be5b0068c11ee3d04c80c0eb 0xdcc61 0x372b64211831d621069002 0x37260c0a81b03200d69c292867e4fdaab 0x6e42118310834801b8e)) (n (l 0x1b93063ac0a81b17800dc7a3428710dc4972 0x4608538f712d50073566a502105ad7 0x6e56c8423063ac420d2 0xdc98302a34c01ad344c4cc0daab 0x8c060c758841a60f801b8f468330b938a 0xdcad93062106980371e59155227 0x1b95b260c758841a600dc781b 0x84604670d371e06802ad5) (l 0x30423063ac428d2 0x1b93061b410964 0x37260c758851a600d122ab 0x1b95b2108c18eb 0x372b6421183 0x1b95b2108758d2 0x1b91d6181198ce0061b417081 0x372b64210eb) (l 0x6e56c842 0x1b95b23acc1802 0x307e83d084 0xdc8431d660c01b8e 0x372b6475983 0x37210c75b8900451442821 0x372b6475802 0xdc8431d660801b8e) (l 0x8c0b6421a3771eb5955a24 0x2d9086e3cbb019 0x2d971e5e822821 0x6e56c8eb 0x16c8431a43a9c7802 0x16c8431343a9c7813 0x6e56c983 0x196c84344ae3cd297a2ec1100f805) (l 0xdcad9 0xdc98300406c69815 0x1b90843acc1802 0xdc9755a000c0d81588250dc4a36 0x18300606c0ac4146e491aa97f 0x1b90843acc18d2 0x1b90845d56800346608442236 0x37210875983) (l 0x1b90843ac6936c 0x1b90843ac69002 0x372108758d2 0x37210875802 0x6e4210eb 0x6e55590506a60804b6c 0x6e47501b0424142205306a60801b75 0x1b955606c1090506a60801b6c) (l 0x6e4210d2 0x6e421183 0x6e421002 0xc204a11a503467474964 0xdc842 0x6e442983 0x1b90121b51db75 0xb60c10eb0c60609901a8be1355f36d) (l 0x372050010eb 0x6e40a002 0x37205075b75 0x37205075821 0x6e40a0eb 0x1b902867410b75 0x6e40a06304317d50b6c 0x372050ce8ce8bea8568844)) (n (l 0x71aaec409a51181140c00b 0x6e40a23a 0xdc814 0x6e4d28eb 0x6e51d36c 0x6e51d002 0x4d085284128440bc 0xdca3a) (l 0x6e4011f1 0xdc802 0xdc8eb 0x1b9 0x23c 0x2c0 0x35c 0x412) (l 0xe6 0xe8 0xea 0x1a5 0x1b7 0x144 0x134 0xdd55f8218c2674860bd) (l 0x23a0b601c0782125316d05aab 0x8e820817 0x47405004abf00e03c0f9051a40840ec61 0x21580f7169d4a1aab 0x8e80380f20a085c5ad34ea7dc2f1b5 0xafc0791b547184ceb8b 0x11d0440280255f80701e34e3099d 0x11d00f1a71845d9b5) (l 0x11d09600e03c698408c22ec0eaab 0x11d0440280255f89600e03c69c61 0x8e80100701e4148d8404e6e2d69a75882e1410928 0x8561104b01f4ea431c2820 0x11d002088051c6084 0x23a4e7184869b5 0x11d2bf10aaf41a258 0x11d00957e21551a7357ae2dc281f) (l 0x11d0020361100a38c 0x28026309b05aa49cb4021174598ceab6 0x23a08805004b8d12c01c07c61 0x23a00416dc58073f603e300d2042415c29b1 0x5b27ee30041 0x4740080d81471a01cfd80f03f18069821 0xf820544e3c93ad5 0x11d0020361100a084) (l 0x23a71a2140fc61 0xdd40488571201c86821 0x11d0020361100a00f 0x11d01b71a21441c61 0x2d903649dc7861 0x23a00406c22014 0x4740080a807 0x424740080ab8c) (l 0x71b1843582f 0x11d002036055c6c61 0x1091d01500ce3630009 0x23a037180e287d1a6e24179b5 0x4247406c0ab8d8c07143e80f 0x11d002036056301c50fa34dc49b5 0x848e801015 0x8e95f8d201e4a5510fa)))
open T8 in private def ml3 : T8 := (n (n (l 0x848e80138c 0x115c6c61 0x5b2115a138f 0x1091d002 0x8e801c6157e1100a1b5 0x14252960072a7 0x357e6749480f 0x375424b5c01c6157e0540d94333a6d081aab) (l 0x11d46157e055399b5 0x848ea30abf 0x46171a431d506d 0x1185c683f 0xb54d82a401c054ce90a 0x210038c2b555f0d2 0x1091d461 0x10a401c600283493a9b5) (l 0x424740515e8d2 0xdc5abd088a8e2085970aa981018d 0x47400dc581457eaf4222a34e6e058786d882165c281b 0x5b30a401c60028348411b5 0x5b3181c29293f6bd08606d 0x2148038c0050daad31bc1b410809 0x606dc2c3b5a6110319fb 0x1c60716af8220093f64346fb8e) (l 0x16cc6054c0800710c 0x424740500dabe 0x848e80a2bf 0x11d389042435510df 0x11d460034e244d82110a4a4939fb 0x11d460034e241088525249cfd10c 0x2123a08849c919fa21618c6d1ab 0x848e80a021) (l 0xdc2c3b0c218c04a73 0x6856cc2b0071800d0d305ce14101b5 0x6856ca12007181c5abe03426c6982e0401b4949fb 0x1091d014 0x848e80d928 0x5b24a5c783f 0x16ca1202a4a620b8971e038ce90a 0x1091d01b) (l 0x1091d128 0x848e8fdad3 0x848e8fd860 0x2123a 0x516ba2324c0246927501e10a2f8bd 0x2d901e8e5b698d 0x10a308145b24a0010d2 0x141bc498d00404e603c0fc3b) (l 0xe309311c340100af80f4e467803862 0x47606d6c9b5266e14c6883 0x8ec0a2d924c00c6900f 0x11dc610284a5b9b7401207c8c0212186345d259 0x211fb8c206c0a2d9 0xb66d511ad101203c109f13c650ccec5f 0x8c216dba23936a88d6880901e084f89e302e624a199d 0x10a308144460246900f08a4990918c17ab5c20a75) (l 0x461250348229415ae0353a01f 0x108fdc61028e39ba23957e4a0010d2 0x2d101e1006f1ef3e2338038bb 0x23b8c2051ba23936a88d688021a603c0f8824ea9cd55926 0xfdc61036e38940091a620c428de 0x8c20511caa75a200c6900f 0x8c2a9c6983f 0xfdc61036e3953ad100634c41861)) (n (l 0x4771840a3744724a40480f04207c0e98d54e05c5d444 0x8c20515f9291a400c2000f 0x71c4a4f8845 0x21461036051c7374472afc948d2 0x23b8c2e391c9291a600841045 0x23092910ad6c0eaa7 0x10a3092903e25953820 0x423ff1840a38e6e88e55f9291a603c01082) (l 0x477184948d300402441845 0x8ec9480910648c0faa7 0x11dc610364a46980201220c86aa7 0x8c2e391c91b0046350cb8b 0x11851c9291a6164c680904087d53ad7 0x851840d81471c8e55f9291a603801882 0x30c4360c601c 0x6900f3c6b39559d0) (l 0x1401c7c5d5423 0x230b8f25034807845 0x46171e89c6900f04201c5e9f0 0x11840a38f54e4615fa271a61102000f 0x21461036051c7928 0x8c2e3c94845 0x8ee3081471e82c311f0 0x230b8f174750860bd) (l 0x11840a38f25203c5d02100eb315fad7 0x8ee3081471e4a4078d2 0x14252039d53f9 0x21461036e3c9480e1a67c4f7820 0x423f71840d814 0x8ee3081571c6850787c178a9cf8009 0x11dc6102ae38079a141e1f05e128 0x71c4a4f8841) (l 0x2146102ae38078d2 0x8c234d53841 0x23b8c206dc700f1a66d5538840fa55cf81a1 0x23081b54e1f539b8b 0x8ee3081b71c0bc69a2354e2103e9573e068057a0f 0x8ee3081b71c0bc69a2354e0084207d2ae7c0d020f 0xfdc6171c0bc8daa72301f50738b 0x23b71c03c699295aa2100407c) (l 0x851840d81571c03c949f0 0x23081b01c00ca19b53e29ccf0257 0x4771840d81571c038d0803316634a1928 0x6c0ab8e0b200c94ad0 0x8ee3081b02ae38070bc006634949f1 0x11840d81536ab44f88bd 0x23b8c206c0ab8e01c46c941f1 0x8ec0db8e01c34d6883e1087c0019a1) (l 0x8ec0db8e36a88c999f06e620c3e98d 0x8c206c69aa757e0083e93f172045ad9a1 0x23b03649c3ead9 0x851840d81571e038f8928 0x6c0ab8f59c4a4a1aab 0x23b8c2055c7ace2526855219d 0x46171eb38948035262f105aa65482ed5f82f 0x11840d9e325200d498bc7162ec35a23) (l 0x6c0ab8f59c4a469b8a 0x4202a7c0f7227 0x21461036055c780e 0x4610361080ab8f 0x3f610a3081b 0x10a3081a06ae38f89b5 0x10a3081a02ae38da2ab 0x21461034055c71f1)) (n (l 0x47634c0902171c7c06f1a1 0x21461034055c7128 0x423f71840ab8e 0x10a3081a06ae3c94a27 0x847ee30815 0x2308030889252cb81 0x23080e1a600c3581471c4a4222d6 0x21461034051c71f1) (l 0x8c20686980371c7c15fad6 0x10a3081a028e38da884 0x8ee308d3024e38f80441bc184319a1 0x10a308bd0da5055585c7020c8c6035 0x8edc71f010a9c86218d 0x230b8610ae2c8e063068084c6080 0x423f7185c7128 0x10a3081a028e3894884) (l 0x423f7185c7035 0x476069c71f06e64cdc0060 0x428c20680a38e2664a491aa7 0x11dc610341adc71f06e64cc94923068e2cc6060 0x46100649c91b8b0c611028a9d 0x23b8c200d5f921246e2cc608359218c10044 0x1185c79f144e1b4042cd 0x23081a1a60b80181471e110f8928) (l 0x11dc611a6e3d660df 0x21461034051c79f1 0x108fdc61 0x476b642003e0c0499c1815 0xb445301b3e2e040a003 0x23b5b21000d83e0c0aadc0815 0x46054e9cc0d861 0x476b653980370a11066020) (l 0x11dc605b210139a750282f4079b5 0x11dc605b2b5568c5e0809cd3a81b 0x6f273088e140a008 0x108fdb8e 0x2ab400400e57a7493806a 0x8c0e3c0a81b1087c401928 0x153e24a4a180e3a4a99c4a27 0xd8032522f105c4571a0396b99c) (l 0x23b71e0540d9f10064a45e274712e352b00e 0x477181c78150367c4018de 0x23038f02a4cd680192529582caa7 0x8edc78153e24a40711854ce24e919d 0x2a7c49480e54ce24e9227 0x2300155a00206f80e3a46713806a 0x8ee3038f02a06cf8803 0x15004e1417a75) (l 0x11800a9f10046d53a07c 0x211fb02a06cf8928 0xa81b0044a46f2a7 0xa81b0044a46f223 0x847ec0d80225237c35a27 0x423f60540d9f1 0x2138f02a7c06f227 0x108fd81503600d118de) (l 0x368ed68ad58c0b662f129 0x14036e3821460 0xa01b21487918808 0xa01b71c10894003 0x6d1da230c2dcd18273 0x10a30aa701218c07883 0x4210b185538090c6208068d334007c8f38b 0x14036e3821128)) (n (l 0xa01b71c1096b803 0xa01b71c108010de 0x368ecfd2bf8c24a49180201234d5180e 0x14036e38211f0 0x2806dc7042 0x3610e30b8b 0x500db8e 0x500dc61) (l 0xa01b5b000d118d310a8cc418de 0x500da3b0064a0699fa 0x500da3b0064a069883 0x1b71f1811d80325034c3198d2ea0811aad7 0x46036adc8f8abe 0x118001b851a6634049d588a3315f82e 0x71e88c6983f 0x36e3e3023b0066d5119183421143198d) (l 0x1470abd007275 0x1b71f1811d8032521b40718c 0x6e3000325234c3684432218d24223 0x11b8032521b422181886e24e9223 0x38f47600c04abe5ae0c07e021 0x500da3b0064a469885 0x1403600c948d3012645ea84401c29939a23 0x1c7a3b0064a46980971ab5c1086d) (l 0x23b25234dc683f 0x11811d80325234cc680f 0xa01b47600c948d3 0x1425275007223 0x2806c21003 0x1c7ad801234c42b8d23c18d6b821 0x71e88c8c3851a607c42abf4720801a2d7 0x1b501e6355e9f13c6da622c50) (l 0x1471eb602000f00ee348e10c46ab5d5fb0e 0x71e8ec6980f1bcb44ce2be 0x123481080f24c2f62ab11 0xa00908834807b8d44eafe22840 0x71e8ed118450680343bad7 0xe3d1d8452820351381f 0x2806c21128 0x38f47602493ad77122149188357ead4af821) (l 0x47602493b8910a33dc6821 0x500d84208834d6b98c 0x71eb616ba2070a63407abd 0xa01b08411069ad7 0x1b71f1802100225289db9083 0x2db8f0126d11180f3da0840bacd 0x1ee262fb6c02e7582ca8f 0x71f1816c11b01e6355ead7) (l 0x500d842 0x36e3c21ad7 0xa01b 0x54f184108c5 0x13634dc72d554f1855e8212be0d431b8b 0x691db8e3f421553c613e06341a021 0x14084e39c6128 0x1084d8030d6e38429298c2110af835) (l 0x28109c738c 0x502138e 0x2810894461 0x3426c1700371e6d5118440400d11c98c 0x5021128 0x1a47634c01b8f252084220852bf181c618c 0x1a47626c6980371e4a41084410a57e3038c 0x11d8d324e085c6863)) (n (l 0x5021021 0x5021461 0x1c8ec0186b71e4a486c6057e0242218c 0x682138f2520823038c 0x23b1a64a5c6845 0xa042 0x86a9e308d3 0x461188114033854e402ca0aab) (l 0x2a704318422b8b 0x284a1c7021 0x35aa76db184d080347620485b8b 0x10e3080b00eaad37b85 0x14250e3a30808 0x6d5c6b6c 0x10e30b8d 0x6d630b8d) (l 0xc41c69b3 0x6d5c6923 0x6d5c6927 0x6d5c6921 0x21523a 0x16c23a 0x1557f1840d885 0x1c7c61086a9c01041) (l 0x6d56c91d 0x6d5c72d0 0x6d630384 0x6d56c91f 0x6d56c921 0x6d56c923 0x6d5c691d 0x6d5c7ad9) (l 0x3782f07b 0x20c6f060 0x37842862 0xfd20b 0x546c085 0x23b02a06dc7885 0x1086907d 0x3507d) (l 0x3783007d 0x85138c5 0x315139ea 0x21469044 0x4286c 0x30d55a6c 0x2046c04c 0x3602607b) (l 0x204170cc 0x3301707b 0x6190a 0x68408c2 0x3482007b 0x34820081 0xa00b2 0x2046d050) (l 0x3610d6cc2b 0x1181c781503610d1d810 0xb64d58f5 0x30d13819 0x6d62f36c 0x1c62be 0xe3d6c9ab 0x1ad359)) (n (l 0x15f2bd 0x6d51d384 0x30d6ba27 0x6d138c3 0x30d139e8 0x30ce2227 0x13a297 0xfd213) (l 0xf8213 0xb653a1b3 0x8c210cd08d3 0xa10b8 0x5e142 0x40132 0x42132 0x30c91052) (l 0x22c91052 0x20c6d052 0x20c1a0ce 0x7862081 0x9f0ae 0x6c8f0c3 0xaad210c1 0x683d8c2) (l 0x509438e 0x71f18422821 0x10cdaaa771e02042c61 0x8688dc78d3 0x680184544eb4462081 0xd223230e3c0195f8c09d022821 0xe3c690033e20b95f881 0x5094008) (l 0x5094461 0xa128 0x28021c7461 0x14006e2469081 0x500438e 0xa008 0x14 0x20) (l 0x34 0x54f184178cd 0x2a771c184f80038c23491d885 0x438c2e2c8e019 0x250e3821803 0x1a407d1d885 0x4a00438e 0x54ee3e30842) (l 0x3480facc5566f01f005 0x25002001c61 0x4a1c78038c010869885 0x250e3c01c601a40693a085 0x4a004003 0x88dc7ad80041f4abc6003634cf818c 0x4a004042 0x153b8f00410c69461) (l 0x94008 0x94042 0x942d9 0x128 0x11a 0x126 0x45 0x1c7042)) (n (l 0x71d18401885 0xe3a30803 0x1c7461 0xe3801885 0x38e 0x21461 0x10801885 0x606cce2d701d115c68bc) (l 0x21003 0x8c507c 0x1086998c 0x42 0x60 0x1b 0x19 0x223) (l 0x343 0x2d5 0x2d6 0x20e 0x444 0x461 0x341 0x388) (l 0xdf 0x275 0x864c6084 0x18d3 0x198c 0x57c8ec09a18 0x23a 0x3) (l 0x17 0x5 0xd3 0x85 0 0 0 0) z z z) z)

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

open T8 in private def ad0 : T8 := (n (n (l 0x8217821582138211820f820d820b86cd8413040f040b0407040303ff03fb03f7412bd601fbce9678805152982674ce567482103f315080eda2081d670a064222b79a198098bcdd08683866cb35498334599a037799296bcc5084b30597a10565ca055ea203502a809080a045e91dc406b2d42028097a0cb15b8805656b2a594a 0x170e5b0a260a1e0a160a0e0a0609fe09f609ee09e61c7613bc13ac139c138c137c136c386c6fd84d704d304cf04cb04c704c304bf04bb04b704b304af04ab04a704a3049f049b04970493048f048b0487021b090608fe08f608ee08e608de08d608ce08c608be08b608ae08a6089e08961bb636ec2238221821f821d821b8219 0x607060305ff0ebb0bf61d3617dc17cc17bc17ac179c178c177c176c175c174c173c172c171c170c16fc16ec16dc16cc16bc16ac08ec73d85a705a3059f059b05970593058f058b05870583057f057b05770573056f056b05670563055f055b05570553054f054b05470543053f053b05370533052f052b05270523051f051b05 0x3fec7ed8fbb0d961f363dec3638361835f835d835b83598357835583538351834f834d834b83498347834583438341833f833d833b83398337833583338331b3af3af3ac7ad8f3b1e363bec32f832d832b8329b3b59d20c9ece5064b40283238321831f831d831b83198317831583138311830f830d830b876d8613060f060b0 0x1bd925b06b60d6c91d833b06760c6c17d82fb24360b6c15d82bb23f6476c8dd919b22f6456c3998397889d872b0727652888d90fb0e460e3e0e360e2e05361c4c1c3c1c2c1c1d96a0e06cf506ff06fb06f706f306ef06eb66a83738371836fb3c41b6c1b5d99ad0bd0bd0b21b642ec84d827b20f6416c81d825b20361b4c1b3c 0x8f61f1dad61f0c1efc1eec116c22d87b707b3133b26361ebc1eac1e9c1e8c1e7c1e6c1e5c1e4d952087610ec3c783c583c383c1897d92db0836106c3bf81fd83fb0ef60eee0ee6d4bd4b0ede0ed60ece0ec60ebe0eb6d2bd2bd2b0eae0ea60e9e0e960e8e0e860e7e0e760e6e07b60f6c1dd83bb07360e6c95d929b24f60dec 0x12c211c210c20fc20ec20dc20cc20bc20ac209c208c207c206c205c204c203c202c201c200c1ffc1fec1fdc546f72f72f72e62e62e62e5aca7d94db0fe6297613ec27d87ef04db0fd6293651eca2d81db03761f9c50eca0d84bb27f61f8db57b57b561f7db17b17b161f6c1f5c1f4c1f3c126c24d93db27764e6c9bd935b0f96 0x52c251c250c24fc24ec24dc24cc24bc24ac249c248c247c246c245c244c243c242c241c240c23fc23ec23dc23cc23bc23ac239c238c237c236c235c234c233c232c231c230c22fc22ec22dc22cc22bc22ac229c228c227c226c225c224c223c222c221c220c21fc21ec21dc21cc21bc21ac219c218c217c216c215c214c213c2) (l 0x92c291c290c28fc28ec28dc28cc28bc28ac289c288c287c286c285c284c283c282c281c280c27fc27ec27dc27cc27bc27ac279c278c277c276c275c274c273c272c271c270c26fc26ec26dc26cc26bc26ac269c268c267c266c265c264c263c262c261c260c25fc25ec25dc25cc25bc25ac259c258c257c256c255c254c253c2 0xfc2cec2cdc2ccc2cbc2cac2c9c2c8c2c7c2c6c2c5c2c4d042161e16168090b070b030aff0afb0af70af30aef0aeb0ae70ae30adf0adb0ad70ad30acf0acb0ac70ac30abf0abb0ab70ab30aaf0aab0aa70aa30a9f66c854d854b85498547854585438541853f853d853b85398537853585338531852fa094296c295c294c293c2 0xc30bc30ac309c308c307c306c305c304c303c302c301d9a2180617fe17f617ee17e617de17d617ce80d0be30bdf0bdb0bd70bd30bcf0bcb0bc70bc30bbf0bbb0bb70bb30baf0bab0ba70ba30b9f0b9b0b970b930b8f0b8b0b870b830b7f0b7b0b770b730b6f0b6b0b670b630b5f0b5b0b570b530b4f0b4b65e85a385a1b3e42c 0x2b0d270d230d1f0d1b0d170d130d0f0d0b0d070d030cff0cfb0cf70cf30cef0ceb0ce70ce30cdf0cdb0cd70cd30ccf0ccb0cc70cc30cbf0cbb0cb70cb30caf0cab0ca70ca30c9f0c9b0c970c930c8f0c8b0c870c830c7f0c7b0c770c7365c8637863586338631862f862d862b86298627862586238621861fb37430ec30dc30c 0x388c387c386c385c384c383c382c381c380c37fc37ec37dc37cc37bc37ac379c378c377c376c375c374c373c372c371c370d9fa1b7e1b761b6ecad0db30daf0dab0da70da30d9f0d9b0d970d930d8f0d8b0d870d830d7f0d7b0d770d730d6f0d6b0d670d630d5f0d5b0d570d530d4f0d4b0d470d430d3f0d3b0d370d330d2f0d 0x19ed67c51d968254f94a304dc4b4dc539708a68b3faafea4920e8856254c2511d147a0211d07430567e5b80b13613caa3eb31ce83682704644b288a872795a70a547258bf74c93fa91aa501474761815f79ee08c28cae451152e7ed22e232a6c3d84dcad7298401054ec14d88be391c390c38fc38ec38dc38cc38bc38ac389c 0x62170613e25c86103f3e0510a5b2cec2ad4e412c72ba0d50620e065ad12a01a4159158bdcdc586acd2e26e26a6b962525155a1567946322160c5213256875129136ac52ce82755e04603b824a04143058c055208960b45525a7c484f02ce82755e04600bd58751dd4474a93156825b813ea9fab7164c149de27cb4128e53306a 0x56289c0089aae5abcc7154c011c6595995deb6494325580f20733afb5a09404570932beb0025b3568f5041619e15a2010cda22953d410004b7c2df4a067b5ab46a94761a39473180154d154e51cbe65d4dd5b61472d85e22eb462a3aa8fa8a668ada6af120e4a52c28b7bab10a56a2455485a0a170612f050cc0467c20974145) (l 0x328e73170ba222990829e0b02a84b8554d56a556cd97a7159e596b369c43ab9515fc9d56371e4d38b4ea828a717820a1f2af2abeadd2c25535a7944e5a1a78948589532a9d0d7d0619812e0ab011cdec01742426a18067ad2cab120f4014d14e293ca26212d0e6b5cc4d97eae00bf30a054485113468052508cbf20c00968ae4 0x83895ba54d17dadf0a0929e02c51881d0e6e56f95be96f858394565eea73afdc241f62124c601553b03a0c462e851cfe20dcf556a942a314b71a2a5888c1194615048b0a32aa705c5642543e40e7b362a9a0b0457a101513bfa88c4cb94a2cab9ab032b4ca41ae844e0c4073badf57516114baa80cae52964d3f504f4a228a65 0x6fe5bdd42553710a252d0105e94c070c870bf956d55e14a0fbe55a35c15bf53ddef65c155c45778a5ad21a325614265020fda946ddae07a30080e8b42694a4bda806f35bd542454cd4ed5bf1532140573fec090cc95e4afbadfaaab2b78a12eefc5699514360b792aaca6e18e5e6b7b2ddea07a824a0eae88bc552f57194047c 0x2a89b36e5dc5474d8aa26ce2178b51d2eb989b31d5c696345fca8529a65a262541e6268934c16694e43a4d02a44bdcb58d03a3c2828593caa102888ba427a8a6a7c15c65d8ff27e02c92989904f8d29191ff5e5956442aaf35231f02fe53a94ab53b21440badf2a041b75200f427a56681b74ba3abed602581161440401a5065 0xd815002c501e50c14940a0d8d614549578155984934b44134a50ba2b3626f88c2a81f29eefb4aaccaae2957b72d56b714d1e83eb2b05aa04c8d50714525b0aa48a9d0a35008a2b494c502e5d8561250f154f4c4ab10a11a855d45263c129fa865c9582577e52a8010753b8353c8ea2fc0a5d49d51d469d81d1575a5969951d3e 0x30560b856615942660b0b741e02e282bb52fc07b01e0ae282a93a9efec927669ce895132d931ebb995bb1a7c532a8c32884ba4008314089423b3acf42b0a0af44bc62dfaa010d1452430bc2ac34aed29efee7aad6e1e3665541314639402170f415c5794600d454107c0f0015754606d4bb22edebf0366548d67669c14d1e83 0xedaaaa2ee8a3afc112ea43d83919670618a864a280ba5b6af14b0f29081d76595c6a6a05eb1510040304b26a356110f01521943adc58a972a7e12859146e51d660c9e3a51d1c4632422548152e136caa8a51d5455a7160b582548e583176758354320207251d25081e4984d78e51a1ce2ef2dc636a9285803abc3aad0c208b28 0x555ad4767a1b4a9a1d969056e3b1d6ca5e2d794586960a58ed5a451d1f95518b34a0437755ad5130081b2aa4b5300ee2bbdabc6b0d2178b12ad0ab52eeaa146d97566977b51294763b3c0ec3046bb5aacc0407b04a50a82aaabd6e8178882084bfa0bb4f7166124e4c1970086bed02ae2a04bb341254134001385963d5660232) (l 0xd3eaf7a98bd6ab1aa89b34acdaee6718a6c8a89abaa038508fec0086eba6adcd77d5130a62f5abcba8edb1d5fccac3485e2caa3b5cb5aadaa3516807c66543c29caa7a048603d057040012e6303f588d7905e8562458955e558ed4f7f011d42d04140f108f51da6113fe3041a9236698b9f5e8572750c97a84a5dc5778556157 0x261b4a9a2c3708ac84ad5a8e710adc60124c13d411bc619d2af50a6f3965d3d0a0dd144b5371d1aa88afd95db1dd61dce378011dc646fc81f04d007955f455fd776557574407ea1a37a5de543d55cd962cc2487b0ac688009940a361d2bbaa28073baac4abc92f46a09ee6aad2ff02b87b0c8750ba720084ebb7a96c8100edf0 0x2b46ce28478851ce2557ad4420f78080cbfca319451371be0a498266e37951415f951df62f91bca11c028058a56694920807a978757bd59a710bbdab47fe04450e03bddab0779808080b750565fd01c76abcfaf40bd0a880aab25550eef15c10004b9945056b378550314de35d356f6b15af30b16a8e71128249304c04334108 0x92926098e7142cd5a4724aaccb4304752a0cb0021e0301247b54622d4d60650bf4510c03c5c650807f40e01f28612cb215a456a943c0602b8acaa9e9575de94515370c5abf4a3c4c89c3a8b65a7adc94de34cad228f0f0f0b08ca3c1c3c0c5078108712ae877f9f007011541c702bce2c6eb1c2b34e254c0fee17a3500b0abbe 0x5d7af62b9baa64bd42d2b15f10bc0a875f1ca49ca2ab4283dec2aaf6a0904db451ce2a59ab48e4b5c4c42aca15d08ca8b06a2d060b0f0180f41bc56106830d184802f907751e4e879194d491583050247919e95dce3153dfc960f1f5d81884966615843c6c6f351460224963b289059a1677f5e31650518ce37f541ef1cbdcad 0xcc4907978b3daf5eb5f85c0c07a0ae00808bf0a49827898e56a0f2b43485e2eeabeaafeaad25a824a99440d683d88d14bf5112668cf19c6b43152842a1042ed135ffc7d01ba965b885020661771962b28d1f15d18883c05c0c049003f38f731756385d211022b10fa0089eb19aca4a7bfa78bb031092ccc13ebf1bc40411b34c 0x26dcaa4609ca0b17ac4a894448a3220aaa08464469660780b8491ee56b55d31b029b46302896a632d4c574d6a8d400a2c149582d6846ca7bf87c0f0d01b055cd9a0c0aa114944046cbda29effc8a83de6e22142cac04a5f22a17903809cafb2863866079889a3504b26a3603e078681780a241e4141ef7ad7431003130c5aa3c 0xbd729a3f63280be332d6ab1c0ce0b28c620cb7a0444015a55160a0bcfa99cb60ac7ab6329efef72335b3565a56396382b28d65619aa2e6d55051610a6632c72a5602a11aa4a0aa0a831d44c8c551020016a68bb50fa008b8a29079d892d8a560145200095b43cdc99649a716bfbb0310cc465f202074fa8bdea09c4c93356399) (l 0xd1414950752b1612d9ca5822743d7dff238564ac96202de6fa2bd52cd79d50402da1eb65792baaaea1eae2c0ae232144e85a45571e35546527d08b028f44d63a1459929f819cd7033ad3ab3e2d8ca68f99aafd04051450f5357abcea969b143c10554a642338aea8f4f0b487a59f80f470a2a880f431aea3cfc25797ae33ae04 0xa2c152dd5300a4de45095e48428d4ab02b44a282d22f54b85b78662365402090cc22cc2c9564558753294584ab28684c06d2eb0d48afa2d95f42b2a380845c46d29bc4c065abd9ff35847032d45842b2bec5597a35b1d4db514981e01fbf8b05aad7e332d84aba2cbab2f2c6cb682f84a09f64a31e694100f631a3ffa0bb45ba 0xb22e25811bea6f1305ec32d2b4af22301750bcad1a8183414584b9a8707d8aeaf54b6729c4a607bdc8696d55821403f6916c9568db4530ad7e31e8563d5b5d7c9504fb9534bf8040fd3f46b291818c9a63482f150d5030011a0519175842f184562958c55656cc5b1d4cf55610f671bc619abafd01a1186aca0c5319053b370f 0xf4040b32f4eab9a80ded82b7cb432b80ab9d9ea71b3414c705ae55fe19cb5b46311052d777a05a422204f05846294b0ab254a3660df2b78a191695735458312f52a6c2d96b232c8eb242daab042821b0c9cf7f7b801f99aa1c48f2d9ca9835a466237d44219abe9f42b4af22307e8d307b59820d2ac3052deab46ad9aae6a060 0x6c2c16a902dec7c065a58d5e41815a55008707d96829c8b28ac7ea9f2da5b2d5a38e868aa3ea060026bcce12c49675a283dec3ddc5976f07b98cc71ede3d1c02d82b7cae02ae767a9c6cd0531c175d42221786fa8c4a88286482562cb59196d558214f7f0cf5e0484717d5559d55c51d05a56f35c5eca9bea061cb50083a1fc3 0xd581554d4d4b35a8e8e4d61d6660536f2c5ef6daf7ebe7adbaa9990d60e504e2b5aea178faaa2aa69b414014912ac8b5851d05e318a6bad9eac92b28a093ad6d4557d3e85690846c5608416995c056d940c0b896047129bc4c001b315a31797f60f830f7f1dfe00a0091f12153a945851d10314e2a46b2d9cb24ac96a7bfc3ab 0x3d4605d8051a2c1a14de5b4564c593564e53dfead571168c504845a02eea01f8f8f248b1421f161dd6c25689450e265298ab6f0cc4732867b02d653cb28bac3522be8c357d02e2409bc4c0922dec32d3e0ff911218d5f65a8a742caaa9f0c0f0051a092450090b0a045dccd9593163e19e8f7f1f0ed79412a3116bf00fc735b3 0x458a2451c0c7532145248b056557941ef38d4de5b4162442f2d854e5df0ff91c0dd5d812742a8b3ffa403f85166b51d1c4b501aebe9c656d95734c0e2299aa1c4922da8a607eb4b434f8dd2806de198abe53956bf51f265890661235f4912c740ab76f35c44960600238cab99c69f1b651d95165bd0630445ada1c906294b0ab) (l 0x8f94c058f56ce55dd799504ec8a8a01ce2b9f83500049b2264692be86e28f972742a862ad141808b2958b414f7f2db61981870d4dc54e83b2b483155165030011c35628300685b4164c53dfdee2f2be9f0f6403f31968a22ca5613a1baa19c5a8d15f02a2ca4966429f01496c6b624632de5033e2c4b2a188421160acb16a345 0xae02cd86015d47814cbf43b35819e8d357e16a1dca650a847c5afeee3344f83caacc8d44f42eca85f45835c059b0c02bad80018f0cb297e8766b033d1a6afc2d43b94ca0a71f16bf911582b41b2e90b9b10620f9b057b131d16305c9ca099efe3226c55e54a651e962f70f10d2964871403f28163752f54bb52cd66d588d7425 0xc3c42ab222c86b202c84abf2807e215f16d3530d4c55e794625900e0fb31dc95558807024147d787d582424cb1d1ea51751709a86c5d55a317b00e05bb1f4e1f462e505400115831d128148231923380a8cc253535570717b99465d4c150fa2f7ced53ad5940f9f2c4d35c99c8b0ca4494841285002316646a27a176542fa2c1 0x66d51a728b2b9b23500a89d2b406a05c0c07a00ff0f85938d5ad492957496fb1f7e1f7628b2ab3595ec8e8557cb0ae1b94a118b906078c78a180bf42a2d9d6c85592a7eff3937e16a1e4a176cca47c31145394d56bf2e16145d995ec5a5518038b422614325703e1dcd0d0380d617594d512759d1641f6e8b564153dfe2858bd 0x294adec038b42da50c080341c06a50b765cef664d3395c70cb2f7f563c560c30188a2e5791fe478b7e0f253291f012cb8587d5f6386897b80a121295bd85ca996a3e15cb014f254680f00c3b0afb1c3261d6745c6c9615089d4c659055c155afc2fdde8bf9b220380929965a5149601f8e1f861786baa30073684b2265559d5 0xcdaaeb28e67d13b55b54f627814e545185170bb31941e4a3f7d152b388c147ed82df0006c26b0e92cb2ad516051829563a108038b2228bdc8fd70a46ac7e98545a80b27e4be0b94a11118c90c052e15515318f01f9e1afcd44f6ac7417d0fcb1e4a061ca572d6d3d812c28a618286004385861f0f253b8198c14604b42039460 0xae9ca34ac60830da78f4d4f65201fce10fd960d2acc3a55ec141efd202aa508b725b56d6ae80d4b29aed487f19a258b9e1310908aa7897175359697aa597d4c0f2ed34eacea884019136ab624f156b5fc0fa0eead1a99401551c18945e8024b25f514d8a55afe0d59d167350d5c503bcaa18e2a022f09655595941304c98b1e2 0x7ae0465909ab2c1a551e69cbb404228462d7e62e28da48f3000e484c80f181570441ac648fc12eab406a5e0da2cd671a940644b2a05a88900350ae43fdcc52981ecea80ca400eeab621fe626d59acfa524471fc00643528d85a021076175b18d3c012158c514d18f301424ac52c1aab5ff265616f43fbd18a3650feb04c10929) (l 0x680843f13d7430805980736d0deab31735430760e0ab92e8c2659086e2437f660c08f6f84c80fe4dac0689854fa1007228eb8ad204f0b306f5a51aa2faebb4042426c7080196f403a36d6da93c4b6bd5a8e0bd1a1af74286ae2803550ccc0f85556bf38c82508c48b3b2ceea098864f58fd670576547ff87fd9835fe1a936c52 0x3680843750f6b1a2d6928ab5cc085921c804a20d4dd4406cbaa8d56de87652c5c97c6b9da68f0bff202e379587ad0dd5b728d119c87b56b88f3f4010938033ea1901310484d231cc80fa40b30807843f1716f3f5174d50414a0835da0210554ba284ee850a92ea86ae016a9453b8d203d80952d6335f40de15059837ad28d517 0x40331910e1adaea77151c22997065240cee0a985f0a5938caa7455d10701d566153b91ba23579259c16364d6fc40bc82c64ae4a825b062aa749712b3ab14a6fac100529757f610231dfe8e07157807d3475aaaaa0aa02cb6a29cb2ab305c55d9101f4a2a081ae0c88b2460265868ff26622bc41910206b9fa00840cfd2847920 0x894964d4a8978800190c283ef4168570529c0881ba924748ca1f4209405547062440ccfe7902f3fbfb92200312e2d48253817ece695485a687d00b54715852056340ab204b891553f0190a788018975cc4a5995d6185259352aa9f1ca8d1419f14e605361355c3aa7bf88402460a1ea8c7112cf0a1982661010393e8409cbc2a 0x245215ec1f45e5225904aac2f16af40634f60fc6cc5a053a8eaa702fd94914857b07d00b4896ac29a004b891553fa0b887c63312c30a4b26a5553d784661554bcaa386cb7807d359555d5475d8d4ee0a4a85031103f47697746227259d950384145e0cc8a75d59ccaf34aa42ff4325481d8fa01684354715855694c344022159 0x1629f8209e8f1515c58ab7a209636d00ea6355d17f404b5a9e21f461e6559a9432200060c488259b9620507dc8351e14825208ee2d79a5b054b3f553ef0587543570882db3f5dce57355ec2387807d157551d4062064015850f8f01940bc1996ac32562156c0a42904314ea30a3e9832922387b1312a30e4b26a5283e0a53815 0x29c486e518d396ab5391ea7e2864cab352981f0ea8b8fb32c35d9335f16b50259596966e520948351e1620548d54f4811f2fa006a00d28d8ec6bb22f28a46aa35af69b8520b63852f486251ea048640603ef052a4020ae8b14dc01ab555d717627e1b24788c554f22c501d10532e88760c69cb55a9e635a78d90fc5388f1716b 0xbc90d400c1072a5e51ae9aa1c88cb56d1212510b6a38d482b644d6b332a408f9480be835800cd2a6079959274a363b1a840018f1c708655b8a2a163f41c37351ea181525b35e0ca49222374d908f53f1c5ad0c30b0e0da03e3aca593b5872d5dc576579258d145c742b82962c52f9150371aaaeb8a030a61507595b2538a7916) (l 0x18a38bc4af0a980e200064dab11a83ee1ab8462c538c0210ea022f6166b59b162d5a0d5231ccf7f2880848826b93911a6a1f0fc4869755f32ae8acbaa389196ec9aa2bcbb2aed403928499166d500954b3d2ed40392849914e34a928c9152a0919d726b36aee6119c1552f0315308a15795821a759151c6b7540529116e88760 0x2017537895e35785480540b510491a8607f30adeab66aaa7d8656120107301a9e250c8bc5f11c76952015b35553c7f5d915525db97e958e9106f48c8665cd62f09f52c948358d45c19490e448e042419cc3b977b51dc830aaf30baa0831ba35da915ab34a918a04a20149313ace4a5c3b7aad9aaa9f3829b2882fa6955bd0feb 0x490314e2453e56f159b158331adfcb7da8062e504123af9d7e455dd59756695d557895e35dcce314c9550808f1e1517819d91552519d0c4ae56d0a2194730a35173dcd535d592321990bc2c954660c37d107748880b4896616b1af2ca0935d4daad6aa34e031c307dcc0f0097cb5350aa80cd91476526546847e2324b40ad5 0xe16ff58c94c0f91d7015f8d640518eac5aa56f3568c0670cb8442852d10619beaeee8434b328ba8060e82154f2ed2ffca370261cca10588efe5261ddb500821a5994f95109440747761438108b7aaefeb322df8b17a894bd52907b5dea131a152057fa0ac8062cea21006577ab42a40a804019d7d51f14455eb59554252ab10d 0xf04c0180fb8066f1095581488a0104d5eb55e8500c5aaaa7827e826079942291626adc4020188a96d837178a926a6e37951522116db03521a5747c1a9fe26aa7cb1e2c5aa2521d1d0954c00125214fa500806378434a33509aa421c21a7ed5695001dde14908694420def292611f04a057907f746d4a910a9f30251d1c38068b 0xe2f28bb906a5b80bcdedc8194928694103abeb24adb834aded7bea49847c1a815e6722126e0da8521d4ac5eeb392e06a7bfec02656f55bf15be569d5c456e9413c114620978a74b450ea53313f8b9148bc097e451d0d30746aca3c50a766e2f1524d522f3abbaac337a4bf22d109a930ff9280cb78a9b824d522eeac471e2908 0x54bd79552b17c2ce6b812c6aa7bf82c008017ce08bf328e422212c2179f24b79a92aad708538084428cfc084fb554742379484da460208392f6bc92f471f2ee0db9232495be23290848695840207c0d6d35ac953e1cebe5553fc0249ac528dd51a2212e1091a5b5cc20e16dd659b15af4a11f45cd2a0fb99c89c53ad5fd5a289 0x67f074a6715ae10b710b36fa80f5fcab6c5fd10af3f86b8fd19e566140af1e56f65098082230182126c5339b80855b6e088b725daa87ad102215aa55857965e156f95ec56925ce94424d6a8f2fe56f17684b6b4628016af8bb9001b50c5031697ad6b45bf14e3a6b14c9d506367af80168bc7ad45d53b150c5a281181823d53d)) (n (l 0x2324a5be232919c1ad1c6a082f85bce2ef479b425e5a3d42072cb3ad210ab1ac96a1a51ed4515f9af0cb7c2fb0ab1a9d68b2e1a5421784514533aac025a964b4752fe977e4396b82d267d599502bce35041a91877017d3e142a1148b1493cb80aedcad62b92adfa884a5566e5c2570851d1fb450c8c7ea52cc676e432b252217 0x6962375148c5553efa528def57b5486385e3546fd5c055c17015303d64588dd45098462df4a18eca37bd5ed55c548618424d51c05c056815303c930180fb916a010935e657da5e215045bf16775c2170658e54f7f0213009f8302b7f47f0e3541d646020839300bcbaa10b232880f6a762e196f85217e1b3c10435a1096e0db9 0xdcab92b22a5c1158a08a21546a48aa4d4c1a9316e815141aa95f1a2cfeae2f8a686c476a72bc19fc0f67028345648c12d3917a806238cc163f891808352300bcba8dc5f9434a3daf0cb7c2820b790d2afcb8653f8082de00432d8b9f11c6601143c21420704bc2af7abdcb8029c629bcaa50af009ee51d11029e0a370eb45aa8 0x9041915cc295784527a3796ec1154869b0010472d51231425d5655dcd67b53dff79514d0bc984539afc4598433c230aa49cb4270ab845bb0de45eec455f982eada780072396a010114f8a7bf8259413ea6962908658f6464a0fbb9aae1a846130087729c954317143304c3339658272355e0d70486a45ca890844e8a672ba6 0x4016960354eab3a143a0169d2d602eebd4a97db0e8e96dc3a85148401f15e190d88ed4e57830e251aa8bbe73aaccbc0a648c122ad4ecd391fa90e32a284b5bf2a40437c436c21f8c8ae614cbbb086b961764169027857177649eb4a0a6985439fa242194044b32ee8b3ea9efe4985cae72ed01081904e8339acc6b4a2c66a21 0x506ba9c686a1d2f1bacfaae9f5ebc3a3bd306bb2f4210eb10e702286843523d5a214e975b14e19475eab98a8717dd457296425180ed7dcad2cbaa160510a09a60ca2001a5845547a3166390d7b45959452508a60793ca022a0968353dfc320318e504ee2219114620fb808149458a3f0bbfab92a3009d5de568150f5784590d7 0x86465c0be2a1304210ff6103292742b5452443ec6fb90f710f31e40982122361d4a08877b08600203dfa5210c508d527d51a5c1d68356eb62d7a2cf7f1914239e963a5b0d4335c45644514c8aa192bf2a7828a6230ac500b62a1a287cafca9e0a2988c2b14a609c8f55f957e1548384ac323614d75d09bc1b871096d531d2242 0x873a019747c19948f8dd2962b3729d4b28a8f4a9b0f04441d13a9680088aad101d1f08006440c9b226469210b83d64c51954575083dfb5329228a9d0aa15cb13a96a8b40043fd6880e8f84065583d65047eab0e98a0c02394a052b0115c57085a114f7f006d0d9403622dd2a1a2ee0b652866a1bafeeb8aae24a099154631da9) (l 0x6023cc01b73f2110f0d404837222165b96d6806547ad1aa572303d5855655e437aae829b4a702ce2bbe2e10a3a39daa718267959e14fa56c57d35ce57433ba865ba4a29cf53654cb502824a1b50f4a77282f430cf681f12a3651e5452582d4024b0539214f959d967459d573752c9302c94b432c27916bd7d15048d80150ec52 0x7926f0c423f90e290060d58054a95e01948f878292c3f9462371bc412b119a07a0c12bc04a54ef5a89612eb38967359e561f5c294961faa02a8bd3789494805fd588494abc03291f0ee586d6a855696023c8d816998ebbe00a374222ee2d1e288899ca591951a78c94026078bab7a05cb06aee41a9238a09224f8a4372809f33 0xf2538e7c520b68875713c6a223e5e52eeb68401ac4d5cb1da37d1a2a446c1021d5173d894bba461c1247283acd15e310c2b662f08d8407f87c94d06be770c42071e2806365049f4470f616c505a82c0c961154cc40f0892c14c6398164e5e0cfca7faf00a7e2cf4b3dab6abebad18a592665efd77a442a19c3167d51c9868054 0xface5b43c7d1a395940079fa8b8fc720480cf912b52aa018e176441aa71a1a9f91d653816775553c120d41b97e43cd3aca702c40a3a3d26bc12a00a6079e6a718277a446a299fd67e5c395b75f6567d52491270bc24f76405a6156326ba0f9af29cd2412033f4c12c533d112339eb25ac9ebc940178156d97d85a356225c354 0x8899a8c112f07029969258b7e3959e15830302da86885160e57f5492540964a2a812cfaa99ad7f09cfea80ab70bed2e80bd99f94a2010d163753814b343729645ab11c1ab032868b1e012516a8dc8b3589dc9422c8095108481151e258a9728e8fd1e094644c6a96ad44b4d005597e0554b55945fc33574843514219aa79a081 0x2545a0156bfce17ac589d7c5508864644cebf1e1968254116815c495bb5f754d25e2e861055b8c228a462f00b21eab2f2b073caf867f56e57db50092c40d4a8204a59dbd1ba94202486a53c2aea85751aa1d8060e74972d448086f258159c2e49e4054c01682ae7b01981b4ad34794a2913b0a72aa028532cd8a77089b81e19a 0xa9d4a564452dbf296015edf37217ab2025443a3f2761b3800a64a982a62b513e38255fd566169a3ca5d45310ce3a4898a91474f2a450cd439642a566f578b3b9c7a00d0c0b8c529a0f81c0a95a5562df0d070a080312ae1489f8c2cb2152b37ae64df46baf1a820446a2e7b1283852aa77221f04801e86a1abc00a318f141254 0xeaaa7d300e5412075cc4b2b286ae842f12b31c54b8aa981e01118c9052204a7d2f75ae64c508b7cb422d06a83ad0aba32fc0a8100566a595d402454c5ca250d17995dc5399438500c3ae135149dd725a86af8005f59614ae879558061aa8e99b7aac90f951a8421db53955b637c229e1b94b23157f1623031052c00b1e012518) (l 0xc097007d1cf2a5a416a350d5e575a854d8636b93a9b0f957f152189131f503059ae0ea457c37240166a525c82e0944ea63a851435722b6123d2b54a95121082507a240073a8c0a6d66189c8316d55efd5754e96d503a0ec33d07cf0b22ae0d374dacae960025c350c00a6d552b03885132b703cd300a63a4484a1003baa73acb 0xc1330046083c726a361e893c19822c6fa17915a5974839ea602d72b592d22a4d63a38e606acad66d58414022197143e1b01b0180ae246017d15a24b49715d5140c004103c235212ad22644b4aab9ca5b2e14a5fa8e8e1a3461788027daa281c2500edd185e2cb943c4b28020082d943c004011c92e453caa3a3a78fb569e5573 0x6c640a09a85140c61ca61a810e9903b900800fd058d32e20043095f753dd1eca046b288b9802098494232f2cdea31e590de8262658d4a3c116f190b3d6382d88180144c52e4c6c6143ad4d65e4971e58b8f5712aba0b862982a492d74a64007f7954772008602beaa1e1c35fa1413508a804006d4e7e195e51116b0de8f54459 0x4b80408026605f156aa59916639d57df588542219a654c2057a45dcfe2925cc530d3aab0312ac16509a0517acadff9987254067e8bcead4abc029c52f54c553197315aa979657514c551081821e5e610d814bd5bf2baf03672e9bf569d5a21ee81552d2c41537526540c004935440f360010484433d570a28866059c5482180 0x85fc541c398a460dca222fe1bd1ea9ce55b0130067e2bcd297fb1c9c1350d280ca04bf88b3b2a73f0ca806225f8143221a694d2043ad72ba2af966c392461645ed5aaf0006ba9d704530df9510fd59a17a559354d84aebb11b254ca780c2911ccac10cd2efc6d14c0175b33dc5098030e85e656ac5707f82666aae399828bfaa 0xa886405e394344d6a6078a493f32946a0598e7c54c918f31880f525a8047295b153dd15582a9a60e8f95406118b4809cd56d874a059bd00ab41345bac9088c399e51b8130e64e92b16a485009dcb57b75cd1404095804f217e25200ecac0c4aba9003122742b96afa0b502982a64a994b572826051bcd20712da7494c957f95d 0x8784ce29504f9a405db2da070ec280804c66039a10f806045e814067b0e394a611970dea7ae205d887c2010030c0d80ff9628d8c287caf40a464d52a8bbf0231a533d512f08c42b0faa08b5126f50f95e2ca8a6c25e5d18d0ab64df94f12273683e02eb62028b667c6a3630a1c8a77af40b59ad87e1afb8a91b83e818114332c 0x940c468a90ae5eb4f286870deac1221a6d592ec2ff4a294154003806b0822c6ab5406d4242e7111ab11a703c62d254a66a443da20048d1a5c5ec01323a970b7a02c3c94006cc6b007fa98a06232582d60859bd75e547d72d5a7143438611a65572eb2ff0a195f5119f04823366095a2250ac0a83c090fb11a534b182d2ea0954) (l 0x98188d94b00e4b9e46c29e518038d105f429638a151004b00e4b9e46c29e5180382fa1c50a895050c1f981fe396d125f52ea979083f86035d8465d4a8291af26606040f9cd43370af04ad9400f9cc121a1235a7d7315a81660518d3aad97697fc51c9b00f8360ae060e614c8a0f12c5e7534408dc7bd24952e106400f0580153 0x4801c66b532a4ebb2af50b502bc464546b44afccb442bbeab1825dd5ffd4a20c2a987e0fa4d91b41b0a79a32565ccac10d5aefc05d530d356755e09a9d36b14a9f2a73090c42c98b011a20beaa20a5aa2a062375cc958d5cfa6714212451cbb6bfea9f8f142806a1598569e520b86484beade8b5261d4163440d76119752a0a9 0xaf128e6b847d2b45a81ff73a805c308d78b3ca981fe8aac7262fd4a210cf6321e05a8d7375a995295ead400b4d3452d18b099597c153ed558236614bea200655512b059bf1bc4aaa7f00c21aada1555000396b141bbea07ff54b512c05e15001dde925a867365a9d434026bb5a954c2de14c0dc5517a04862d5470001e1039a0 0x39d31964c4019b2ca3d81e01f708e13140051a39e96a263806b335d6c2515027275518ec45b0d45800a9125528c7058222a60a6383a2cb57a25bf1b64acb092818b0f0a37c4e039a06963650d5cfe2acb5101354239f55722d5d891aadfd742b46472a1f17ad565a8838ae8121eb551c0614360498643e2acb092964f54aa54 0x4f0010f0113454d250495d2809ef78bc01d37fd60f5108e7345d99409f49aedf5e915e0b2430f5a48063a3816e8e61d7a82b1eb9143aa06545ea000054a21bf00acf8b632d82b3c291bf2e096b7b2168c5b09412776b09bcea025a0d18e50308dda0051d1588b542d58a6600330298bcaa021b61af4695241e21378d48db81ef 0x53950b0530091000e29265239eadd54e2382396dd049998a6d00ff7bb56dd53c084131e9011c7087fd2a68540ff4cc553821004b5d9598903de898c6b337545409ca41463b256e05b7d68a5a5d68e504c424c480ff5eb52386029e975a39400fa8b8bf29280474720d94a05da39875ea2af428056c7ca0101a1f2b30aad96525 0xd51642504ae5eb53ed41a570b31a10929a91df278b25432110f0476c21e0100ac22a31b2d7365da140a749ae73012de91490f8fa65a8a807a929a6a6a2d78af9dc0a033824eed5fd523aeac92402042ea3208cc573148e9a207014d012d00bd03fd0db6f4abdea06bb81d071fa9f4b5ba834108092615deac00b2929313109b6 0x8564479c59f801e0300434d1507ddad580da757eb0e82c14e3b6a02faef280fed0ea067a39875eacb2228641231de44e59ca2a0d367a91080148f1805763958c56594071ac8252101a8043a14fc54d01c01ce9c0b4d1915aea8802b801f821684701874160011d95015d18ed22a0b2e2f80be80ee8076806855b3540c74730eb) (l 0x969a815ef9a886b315031d18ba148da8b24a9043a31288fb88f99934332de50e86a2ebcb221bf56d06d1c01e4fd4441ae58097ff57eb47d69a25eaa70da298a38df2eb6a6823b58cd4e35a1d46348047bc752c6cb0f2d4b3dbdf4569948f5811341a5d4208962c56491d4b3b2805d1504c13f54b519280b69c4a0427d53f174e 0x252a9c6ad68e43c8c5477aa9ca38fd7afab62a682375447c3a198f157cd5ef941212071feada013d4a08001bc15215ab0912f448f241bed8852da920337ea02a089b416001ab5e70a91047fdfa2ba58241a4d62a9c121212a3932223f6873c00f5255315462b1229f8a8a5553c22030cc024e8d0f3d28647af5b58e553ca3113 0xebd7964c52c924238720f53fd40c5c01909099944401954ca2eb11c081900090798f40ca1d56e48d0232f07a8f5d14a503807aead34aa41864005b6faccc970756a65444148608531d525afe9a2f4880658bc03f756cd4fe47ea2209228026920b2b5ffd1345531471c35fe155b7b254c24adaa8b3a14a4416b43a807ae2d18b 0x304530eb93804a968f51c0619488396aad4841cac82022d028d7dd410f6d8500da2a0978e56472a71569875a85a5aaaa6386570a992d72b5ead0cb6828d0a675aa2d5500af48df5381490b8eaf921c03f95b215225b455d30480c3307f28e911001ed20c70a752c1aa030087408b5e65027d07bc1334687a8968f5dcaa6d751 0x538500470586bd8a1c1702dcea09b5d5e2c2270a01866014f40a34e755e90d0fc02cf5b615d310db8b49d08a31708f5807b2aa040af1492653548d2cbf1b7941a216b30a081322f60adc5928ca22446869e694487cc3b803ea9490351c0c928bbf9aed6562d21eb3425c0872921b005965d7aa416db5b317fd574d004ca20687 0xf2519757e058002a6b4d8aa75c74e855665a692328a2b01c985e95b050092c6a19f688620029ee59ad6c68f84705595575561df076695758b11ac9a235ea1c6c0c77d970281dec985e16741b88e259a916e8764b502e1a6afc001e6d0580644454d21fc888376be72d1c90549138f15520522145f497d15f5d412066b0764afa 0x8c919969f598847c56b0c2b58e4c74799954397552300c13f40ffbd15c305bd173ed3500a85dccb58a8681c8c6c19f2a272e559080ca48bc7100c1a680e1a039d122b4baa015ed57a55e15ad53055f8f2b930b90582004cd75b50d0e18c6b315119b95422d72eae518c055a95616534880a1d948eaff16a05c0786921650c8e8 0xb58614929843f3a176351d1c32b536742c13ae033483b27b124a85c218570024da94e20491c554249e249637112471d0a5badd0170ae001e2918d24b36a5388124715526c43baee84d56039a90ec96a05c30b73a01b53625a03b0da12430b056be125247eaa9ba13550b93a091da6c469091ba4a1828da32e8582b5f177983bf) (l 0xa88838cafd75521a5538f60931912d4c0389d657614d04a6b25a931e19a828ed40ae182ee845d50ac1ceaa07f82572eb33ed492f91cfac545409c18c08598dd0b73af86a1a092210045a8a110cf6c812571f64d5cbaa91925b027eb877a281ff1b2df4bc12987b197fff5008118441c4beaed56d850fff524ae371047b128862 0xc067053da8940a5a0dd4a1a1c32c82fed42a090c891119587d598541900683502fcade1d65e18a627358255435d7940a75d850715d4e7504c88e4b5a68ecac38ac62d9156b53dfe033c905ac983a9493042d5fd7655fc14425aaa0bba343c9cee112674472024a2fcabeaaf6bdba6f0cba16072253104aa004d95435029d009f 0xcf154687008447470d56775d60b53ba5dca2214c29a40b84324d50305a28650087c5fd5bc328530a2ad98b682eb05a9dd2ee5110a6162057b069089548926a9e80b8430ae0d5812a010f27f0e2076ac2ca51e206e290886f83aa1388d51151a8792ae0218e02485b6a9113a54d55d388161c5f15543e4e6151d1c35548c031a1 0x8805701fe87746830e3b0b742a06a8655312da00a8ab662da0b68ae1c3fd446a712201c4206373e76aa22a350f255c019248380b6d52226aa62ec03350653f55055c3911a9fea060d4340b803249000cd4889aaba6e429fc8fd4442aa32844b4e546a7768774c32341251bc3b0a626fae4ad7a908815239356555571c2288f80 0xda6b6a2824221914d4ab53281ca1a0f20c7b69d4144a80289398937a70444368524d66e964f55a94de892b129e4098a40ff528e2358896aad835db176b5dc56d953889111b58856b3a8093e193b2c18aa32ec2b682da2a059aedacdc8d02c2aa41044499fca51c44b10afe6bb5aed4bb82884b616eb5060d1a1ea3502d692610 0x64700994889fad4eb69f296955bb1439dd273e2d87ffa80c68684080433022d708832665110c390400e34894556a4012250e9c1145ce6894180312ac48b502e1c6653848213a2038b229cd005a436aa0ea1154d2a11800f517314154e480e4e2893f86bf12849ec3967101a23cae9b45e91093bacf5573eec5530a4ada0bb22 0x8a8a8bcde2a0e27815665a712028a80e85236d5dbd775541d32687844a7d532929b1a6f9720283491a5519cd61d19244a5c49bcc889499327069128f18db68bdc851b129cacb72b25166888e2aa7e6cd26d1c02964ef11500d6b1009b09ac5deaa57e5ad2ca08280c6d74b3ea8684481fe032a85b8de0a0cba0948a44ada03e 0x550564c6203f8711bc0fc911e56a626b50f8bd6c428a82c9c0290a9c41c1de248976aab9e83a1e11eaa102b2d4055055895551c04ceac4298fb175c12c9548e00cddaaae79b09ac295de6b5ea81fe49cfcbb4adb0a11aad713792f9ca1a14349d32a2104d47012a30862758a1540530ed65b5d4fe3787c9b4ab1e6286848d2ea) (l 0x15c559ad4ec958f010d00811800f2603a148051d6397745dd977c53597669015dea4613aa5b14ae267e14050747f83b22dd2d4bf0170585580301f18a52c9d2210c2900603e314ae0143530ed95715c020bdb56ae66f45f414342c69b51882aa094053405a90028b06450ec83a1482dd2440f81708615cb0d2300801d75be540 0x581408c00780baeba0a92b5614a593001039460f1537a1c052231524d5ca4abc0712a5ac0097217be4111c1302bd955cf14b0ca94a61d42b49dc0b70ab8afb928846241a894d20e2f46fb50d01d6dc374d68aff2fc0b005917264142eda85df6b632ce284a01c1cb3882509559bd79c503c9d175070402fb16b5254e00534081 0x1a2c66b57ab8ae00ba021855a526057695d457eb5388e004534dd1c6a964f019b47b08e3c047f2220ed2fdab302cf0a3458cd6af5715dac033681fe1d0ff54417f15fb95ec57a97f05fd970b5bf17d85075d016d030d1a1eb550757b201e4f99500dd026d0d0f19dd1fcbdfa0ef66b2a3007168407276525667701d152f59d41 0x3bf96a55b8d6e4524e8a5dd540361807e814686880827d35ba8464e51d0ba28036baaaa710243ca471551ac01ff3aa6450388da074291f7abdaaf5afe2bfbadfab302f848884f0a3458cd4da780aaf56f1e0a0f8c92927c3203a215585b7d7735b8d5725a214b29cc8b40041d3e60560153ad71507112b71106017ed59816785 0xd0a8a98773a804223190846b5da82678a9b94de97857c804215520520a38e16b45fd95f15fd57fb5bbd563f754341260207306ad0e84aed29a53554e59e5378368caa964e09ec075001d6554e207f83580493a2d776504d4ca11b0c04340a76b850817e37fa86884867bc51a2a5aa700700a5cf29c0148f0507c6514b275354c 0x4c3b0bdf16eb5ba9411f4335f284cb39248a5240e5f8a93558ed5064e13c74cca9a170e1103c5478b1dad6eae11995870f153a28f97c64923c54ae7f88874ff0d12c30c9ec620094e08a2f862c0b73afdeb81a8b4bad6d05ded452c0209b0b046dba9553530ee950888483310956bd508c95f8e75f9818661423700c91cc0150 0x412392cd24285b01502fb00c244a041bb6252646d7c5031352d10a01fbdaace558a54eb18d6a7061d5388e09639735ba239546949314a45ac0e60e1ab1fc4a270da3e8bc9ee2a07faf6a1d10950717f0afb28006de8b8aa86870c5460eb3729e57868701488ed5d25ac1df20ab659308e0981600ae1ab9f56280452c1211551 0xc7706a80c45141fb6fc52eb49d40959dd412b5782615ab1ebc853e21e94f69135bed6ff501893aa38a0fdb36aceea31a810b3b280677485af7e83bd9ac9d5559d78e83a154a7a40500075596ac2aeb260d2082b3ca0609308c7358fe450d007fd5eb75a806c2f7f5fcd7b0504ad0484482610eb6e1d47085b05429501d622c18) (l 0x7ff3ca80cf9d51454556b203fec08bf56fe547552855abf1a500fc35f9e942c50294c9dd88a07fa89780804c21f496d8503c44ad41412d712d3087ee212c51790406c54a0fba0ffbe4a108356162814a07fb7cae84a3a383aecf0a110512d2c8e92b507ed07ad16160d58b54024b3de42b5158f53e2259644942a4f0ab606450 0x27e8a2b3a814f413f41ff6fd52eb475528508bd5abc21f62d5088d0082896d52c5071020ac043ed32a0982891d4b6a96283dec0816562e5f9d49758973a10f5c08c29a4b094c0188f2808820367359bd6795025d9b4b81185349618f966f59e542012e371cb9a52ffcd24944b153254255135298ce24b14d212df494037d66d1 0xba328e8ec6a4c1402190c167c518e3cb7eac82a0338b5083d087d1d0db190794ab438889962c540d466030979a7d40a25d5429515509911804081d025de196ff54e7e7254b942e5031410767c510bbc9c167a54a541ff679501958aa10a89a827edfaa0a27054b1414f408480a898466fa41289aa10a0420e504980a96292ef4 0x2359f94cac041e474f07ad0c540f5d1d71f58d967d51ccfaa96a82420f4741708227633504c00f0183a1905680512fac4ca0d1a113b19a82739a8250c545d426446119d15185083de217015260e4b14981864f5abc007039512fa054ea44bfcc0a089d48b4bd456525f6113c97b8f753f207ed051142d85c5ca107be4a108087 0x22f681544bd335a0d499380224ab222c8ea057bc7ad02a7bf8e9fcd28242219a822ba4acfea49046dc854ce6e0aad524132337af2a2055700ad1ad10710592263e298f1130505148098d843f5984c5c86aa30b480989843f65868f88653132eb27fab812e06a9cfd5c4c5400764354804c3c8ca865315ff57025001d26164b95 0xb25a07bd017e12d32505087af00a21a34a01a20892bdaa033a055bc5ae08a9cfd5c4cd78f5915728508142159ce8354c16805a010e8008033a055a9cfc67ec039dd5cae1632424ac800202c491562805cfe9901d2a2f5711e5a265603d00bf41acc4a0a13055f54b424842155eb5628a402236af6a80ce8156f16b822a73f570 0x474f4d140603ef19a1cc207414b40ff7cf09532f6357b4ea21f988a31ed09c81e564a8c6210e14165a114e2933774037a9335440d9a9023e498acf0b20232b010990d541fb63a5a054b293350410bbb8212563102a8aac59526861eb267e03bdf8010a7e44cecc0a33801266e8b3c05b4cad8d4e28a26668bd67e44cbc913bf8 0x1c282d6a0036bd3d40af1ce855003dab82d2e45a196fe51380bab58bc31736054f37fa872b522f1ea019ed526079b3c16f48b4562bcfa930eb7134517947434c449c02121b3da999426268b3e2d0ca2f280c24c331da815e092696a057c4268e14d690402b6b2e5aa1158c938f543381098d44e7b41326652d94f8b4328089ed)) (n (l 0xd82a45b75f6cb19a86055a087a01f82ba823b505bd02bc020faa1d7860b4a954c3138b9f20b7fadfcac12e00a009b80a826e550e94185a1950382283c8f00aa04955ca4993537267526f8ce0725605134f034c115495900211b602cbcd41901a37cb0f120dc671472adca1d474f88fb7501aa98ed540a7410b63a5a10d72b5eb 0xf097d26c626be008772c4e8952186902758ed418f53c509d59e40bfaef1245e6d05c2182021d491aae5935b0d3e8eb804d400449541fb423f70d5c3953954b941a5289b4f4528080f1413442a4421747366d1143383e2c154166b8abd75c1d49be135760ab201b602cbcd47101a37cc483716e510a3a7c08aa6093a111cab5ea 0x205801285658392133d8cf247143c05c67d13772e08106f20a909901e84a08a4ea0126e626de071da10b9dfab88a886193965890204430774019957124781c179c8320346ffdf82e749c087ab2983421dd6480a050e805640f76101a123b882e22a0e28e785aca0b31a87ca64a0cd14aa15c084a1dd4c8a6409b5815749b391d 0xa0d2716141c014a124e28531e2012fc51054413d25099dc8007710f42b859ecbd14c5667272482a1dd5dc7e11e19c0e087e5068b8143270e4abf411383508f3d5a7932e04b99a97fea2aa86af98c49bf844f26f6ecc23b78f5c4973a5579e57520a646876e95c00e778288aa11a946915df175b56cb380314ca9a40f04301ab4 0xcb87a491284c08825704186d3c198c6941b355244e4ca2a8780c81a84202ac080a843022cfaf4bb455b574f06601b343c33c81a3521567d05c219a5a1c8666c4df05ed4b15de31c068d4211ecbb07d6cb11c704c32214b54f7710eee5ccd6b2138f091e2816bf920a1a5ca1eec6210fa131b8b2e30bc7ae24b9d2cd4a9cfd040 0xa8a83407da11dc7cfa84d692605baeaa804129412a4d7d35c72b6aa2528244e6c6324614024b958349ac14030333c0807ede795a15c5d42452cf5ab4a2ddebd128a6e1008340494e490543babb8fc19c4781f953c620a29335c704191555c1d402f62d24ad02169572842e7222e14ac6ae16a0cda0a14555115f35c0cfa52d49 0x28289f154a518d36a057ad7e3a7f68b9da89aa15aa46995e1176358c8e5f813af3dca1d3429a6500becd75c32ab562894769410b41551e37007fb490252845b61de50c86b4103f46b023b25815638444b975499685498ac70165730a68f8942756a1113a76d82746423dde07db273e1f55049c2155944b0536c5089de2089247 0xe366a0238410449a2fc58641134234994007108a44a736a673d55ed666f886cc28844a3b8a6a0526715e7276610fed8502bd2c54d5604042ef4aad42e3cb8d2e84a9cfb1a94d5d7d7a9597d69a50309fa958ea579655355a241b04a458a017191900040594d28285294634da852eebc6891e4129222c8aa0175a1900040594d) (l 0xd25eb2710e16dd7056081a11800f8d2815e296670c95ae212d8453e0a4a828ff83ea3e9534510c141076e11023b8acbab94bf2aa482d811826cbad5ca251dc5044dc208224d17e2c32103a4ca0038844a0279b5339eaa276ef6b337c4310bb8acbaa4808c1304881b33864a579e0758257fe0fa8fa54d15c20860a32ea251dc5 0xa2e7d22b2cb8a2804837ca89ca162f0abb22a669a590d68a212b89f80b69ee13bf450842dfb084a24800826eda8948b1402e320109c43f0f59510bd7491743a68534ea9b3800e92370005c64f6134286b4103852ebdc7e14426f96b41ee95e5ea29116455099ddb5277612801ad0d0a3210d682078b146b519104543a4157aeb 0x76aa5f21004921d4a5ad24a99b440432426369b52d953aa0d3a07fdf2a2726f977a527963d7c74fd855f3c81597510ef85f311477007b40f21397028c60150ecab290b544f53512cc89e39fa5129012be50090e5f0c9cd1458a5992b5c632aaf284827861295f2c04f197b2a7f4e1ad52a0b00c538a01faab4dae26a3a7b1a85 0x9d5c75f71468a11941532b8cbee28cd412f42dc5818b12cd485e5eda9cbbe02e22a563824c3fd411376c13d74181a9000ec1ed546a52484f4d09d02a030854841c840fc66b4a466ec4df279e10bc0ff08b7cd5c0552d4c6480af6d1ac9cbbe02e20a3d1834c52d6925031ed24986925613dc067d26079b34934680c000ec1581 0x62b8ce0e01776df530f3552ffc0200848d645069682d90b452e302e01350acf47c16b05148a00f55068c72b2156459a961ac26d83a87e55828e7f44a115664a31ad7eccab1eb8b2948e7103aab05449c5c047ce5b7d71a55f14c0f609719501edf45411341774c31a3d3d504bd03adc957265bfd44219833e811eaa6b32aca4a 0x2503289ed99d45d6b57b1c81a4a8012d0c8101000adb9728126cdab3d2cd4b332abcf65744a639034800192000ada049b36acf4b352ccca0408050c81ab636500fca0f4f1512f29004fa05ba0d5b1b2810050da310ea819545a0202001d5972813ecd4b6574aaa78b4c2a25e7bbdd0b992f9cbe8a8226dd4a607dfaba12ad7f7 0x7a4d4a042365028d303c521a5a8cb3e2ce4ad18c7702b3a826650a023a3d2b4b66d1e8b8c51a8080800810126e52b332d95d44b502b4882665ab722c464f7defa053d9e568d40423652b90146981f9f2df6aaa284c6914469dad42a043de51b284002edab9512d40b1b2812681040c04b7dd41902020015b409366d59e96665a 0x7be24d22e304fadf0a1e95c0a0a1b94ae50b3e2b4b5196fb55514d5709943269113e75faab5f84dec47522a76bf16226c43d92fe0400834ab144f45197eada300a60a9da8103a153c5020d675012688629dfaab5ffc0a52034e8366c6cb93adbea01f838a956a35ccd7855c637613e31b8e0d3b3d00822750ad40aa01f055fd6) (l 0xd7f593fb010008a19bea8728641369aaaaa033f2e8e42e009769b54dd40821cb72286414052eca8a85207080aa38f69ac72a8980806bd00fc6877316865f915eeb52ad48bc2aba66199db95851d16aaa2ecaa11f457d45047d001c18341ab7025bbd4720fbaab2cd0ae2252527ee071f1a3fd4140c7422eec27e600d2ca1309f 0xd4085c8a01695028a2d5545a1940834ab144f45257eada300a66a9f28103ad7e140fda218a7802ad7e9fa855dc4bd4207ad409942e54a502c143a73f52ad46aa426d5641040ee6ea607838087d078d0b2d9614a03931f0b3d0b4d2806f8d0b4f957e59f0a0d28e559aaaab6e2d96b1ca8b83e952af4a31ea8031d5021d27fe03 0xca0104c12be659f217085a4a96d6518d6c5694c24ac9f547ab45a819f09a10b47a05031827060f3029a52d54a792e35afea95fb14a3565422010c22156d414f51250cd06541d452d1c1494b5a9940369a84602243050d004dca94935a2fe0a0101378a910f994a07a9b5835296a31a12b372cecb152fd2a22ec0b341f369b54d 0x98b574f405bdd59541420621888032a8ff538fe54506c0d2b65a4aae2a6ca80ad1aadead20a58419002957a50a0b8b3f5b941a5a4b6d2d14a90502a80407f53652ca73e2d063c254e2051ad32f68ac62b2cab5f98791ae44b922fcaa09ae5462053e74b5ace4a380564cc2850115416a22d620046941323be67ecf374d145c5a 0xc600e6b2ab9facfcb45acf6ad17a9ab7e28c6897f677da986af3a85e86ba2ae20b7ea981ea729a8cd97375c39539f04cd2be855d17638c01bd1c0ca2ba79f2df8a141765a4914230057675e9c600d6b2c8a0fa8959e558b53425d548a050431522b4253f53e8a442b8320ad02ae838b718a830e1fe9a644008a130017d431522 0x20a0a9a08ab818450280f88537cab73ea6aa25ee300737facdaef75838bb20b4cb28e02913d28073e578b04dd6bd5a228a4293450bc403ea450ac686c88290ea910005be0e2ec84143221ce55955572d4cb51738af105dd48a050e253509a741410c4bbaf58a715284e0654008bbcb6714f10228112fa5032aa85a996a953ddd 0xf0286e11b61b0d1d889e27a08d1eab752866091418ae14142cea029a02fa02ba00004344f3d614097001d0ce26b812a44b39ba96c8955e55e405c26d5408157a005a8aa846a104c0b23af1c9580107002002006183ab1388e6b2574ca358954c5a4d64b59ad62bf421213428ab022d52969ca01cf95e2eba026eb510cfca112e 0x2bbf0a9a5b4d5ca2b8040b83ab28a61fd16c995447df1c13d2d83214ca82800dcca89882e095487220a4a92f845c204fd142b373b5289ef954a2586bf59d6b75003d263eae578ff8514eb85ad96bc7dc8a23bed4441fc5fe163d5ab54a218a1f8a1d95d5520f7a948a056805bf14a30110a2ff6bfd280bee94a31981ff62fad2) (l 0xc0d5d8ca02002006a180819e29cf5708560a24b84e6a4020afd008dff156e5a017fb55b555f5fc526c588b6280ae80c6946e9ea8148132c51fb05234aa675a22df6a66bc0ebf826e1f7a1484a025503ab74347ca2f8eaf260c3252109294540ab2eacb2acaf44aaec8594c334b540aa2deca516c8c3e78b81ae96a9cfd1e8220 0xd155056a0167bfe29709d17f44d4a28e64d9f9a00c0ca55162568b7ea9eef5228c4eae7a146f1dfff57c9062f92946b686b7dae82a2eba73e09bb1513af54220203349f675f2d78b47294670016800e981e00fa013bf4a229f925d947a4a6ad2a8a318265382b4056549804bee82acd2e8aba32ae0ab6aac4b5ead7cb5e28841 0xfbad3d488728435030fb5340a694382915a6a830950d420a15825a217ec461296451dcbc0e40481f17ec8ba050b3159c58928457cb5fad7aa5c11a4e2b2c2b31513123799a9c8eb523411959cbfaa2c8c640a263ec656a90496981ef32fe70c2b8cf610964a473856e5736567d500622a61e6aa2d31c50089aa3557bd7901709 0x5048306ad104870148a2d4039c29487572b5d29eef11640a34f7faa290620d147f356870030a2d79404503159362a09060d5a2090e029145a846b75ae94f772c7ccaef25d3d5e2c5d70c81befc6b8628c620b931ed22966607dc4a2116990aad7e8019e5c594c3ced73a56f973c5ff55bf5097d14ae5e33160d654147b0301c1 0x854d4d88c148420942805ccd2e94538ca47a9652a17852e814b552cb402ca140647ad6cb5c488725cfda586b622d84bfc21c0cc229166dbf0856114320001c0913f95a82ab9f39df6b7e29682113d6b5c10e5032b62a897848bc942c5b2d4007f29845a2d4700646cd5b1514b4397f0a184d5a1c00c28b5e500140c48d8ac9b1 0x8b8228e8bfc41434c56295b5f3410eab88093b228d42fa9149f0ea8194526c0ead49416f638525c9939eeee3062746bfb5fd200fe915c3175856a15605469ff75d825857035d25450247672b46a145a097ae9804e812eeaeb41d9974552926fbd0a42505c0ba4ecb68ae90b0d4a259da6b68ab74303e7a424b65acb083d5e057 0x2a31db6b68aa4789edea4c203fcdc6764bc8a86be0914001d6748508d42b48a887245e28a510f56d65d1a74ef1615045dd294402eca11606a0a84138a294d28bb2e7e96af4e1290630d7ca57a9f5c89523a4e0eba8a84a8a55802dd05ac980c4068006fce429294a757cfed530803f29463c1f5656a111469d710ff51a0a0050 0x9351894c3252a218c416504f6b389de2c4ab1a9a8d3174d55e1422c2a14bf294e38d722976a6d19c1c9ffa5282daff90580a10da296ec49422d32ffca59b8a4b48cb3383929354d2229e826715a65ffc5de01908bd29045dd41435a9785831717a62ab2a2ca1c884ac48b997fe799140a020ecd4358a994811c179601579c2ed) (l 0x1ad108c794ae07755dd174d51cd4cb4b29268214e314df089fb9a96c8e95fb5a012e25d5a7114cd11538bfb5037e2157b94037ba800f14db14d738829a613be7a500166c114cf00076780006091d78804baf8a00eca65844f9594e21792f2a0a1ad52f2839683a694c7656a318a606782769dc57265f68d7a3cc05f41221a8d6 0xbea81002b430b40af7525019d29fe12bd39f4cc1436c9b554f29e56605e38da26cd14fb001b14f748429e6f91163e9abafeaf8a9a3e005c004c53bc5b0854a5047df1c6c514eb104085d5443902a2f8ad6a5f54b653a8a73872364822ea35778411b14dcbad0a015a057ba8aea4a9cff6ebcb2903e1b7a116bd012efb43cc030 0xa81ab807e283ba5e654207b69523aad5621128ea0b99a656a9530e7897007eca89849fdd96584241192725ced36d9001753c9b553ca80131ec85559e0f6442acf05300ef00469ed400f8a87843f3d95702a162f1ca839157a012e008f69d005f156dd4e62f8a0a0a81a160652d5ff96164609961f5a10835f347c432987c204a 0x3e8aa37098452d0c61e639012f9b06b542b8cffd654bc4102a300a54ac450a939895188b028f4b5850aad020baab06a310254155a4c18452a4659dca8f9657347f480542f15835e514ba895b2d8b129abb6b1151b532835f5b17545de1539f100dba6110c88a8bbe25cc208392d3d28c1ab00a9c2dc4a4053d100baab06a06a0 0x807ea6c6a5061ec2ca090d2eda8aa2c4d65567f80d5c84b8005e3eb61516a8ba400fac6ad4003f5363528f050b0fae821533091e00ad0d2dcc2a8b1167f0d7ce60a6aa0576042a026c58eb5897920027347872a0400dd81575454e7d33c85778501cdc41481781144d4b1ac90a01fab121a508f105001d433901dd188b2a85d5 0x5be5205c5a0c79a2e62bbd2d38b562b9ea01bae72b68a552c287ad7ef2abc8a1910032cad72b96ae4ab82ba42e96ba62847265ded4f3b12a8ebb94aa1a5c08ca2c52a7e589c915d454ec390825a6731805a81002f15370545011d6baa89ab92002734702aea8a9cf89aa48580d6804b8e49362c08b76216003fd2a58d5a80636 0x5d36b52941d1102b6450a83a2a65273fff2ff1445a2291050a3da0e082a15530e8933b2296c12f659981fa8adf0b2a028255e8824455f0b792b40950024ba0342a9ebe95b0400dcac2800f2b8b342800e016d0f47320c3a688a4417b41c1266f85bc95a04a80128101a514afa58b55585115000e9cfea2a00cd74a8a0c914143 0x558c00fc2eaa8b2914f2c6ca035bf3ab44b164cca017191905aaa02fa51828b8da8a00ec557de7a9afb27ddd25c5921ca485941fb7585fb97ec5c7d40834234e7c73f75403b938de8a013cd1729ba054205544a5c7cca85155b5d2a99902f2c220535b7a1a24250a004663eb522b668aab85b54d22ca700ab0a8aa2a4d55c615) (l 0x9474f00fc0a39867a3eb2a6ca21804700435e6ad7af5d5fa5347c138d966852ad6055155bf4a0a1d35c592921854e7ff05001ef353c9061905aca0a1865698d7abcd4b640ab22a84868bcf2500971506d6d65263d02009eeb4a045a02fa29a73f6ba826091d3fda5aaa01cc97015f7d7ee5c854ab386ef1cc23c9016d221e96 0xa55fc36781ff318c79a2f658855afd7d500bb6b51a5a962a5f9153a3e2b8bab66095090e41a849ea6c6d367e888041222052a8b1167f6cf2c830256cabd91df2d8122465409062a73f7a2826eca882adc454a0024d855dc8922ae67c16e627459fcab7b1750f9dfc57285f157a65001e93eccf25b0a047b6bab85105fbd7225c 0x2b6ba8f894a45e012759e5c6d4801b0818f9756a824e81e6fbaa8c468fe3eb462ed2a16bbb5a835ee8b91a8216981e0e002040f82a8416a74a560c012dcc00ef46f47aa3d1718a350448d8aa0275c11e95225b656d75088dab568c41131f5f9d72769505edda9402181e0e3465d75401b4207dd17235001c0401b68e9fac2ea0 0x2b46e880575c4be96abc794097401af2e78b92a82be8a875944e3aaa09ba83f28dd58b5d854e31e97d95f917ea500a60b0567cc728105a54f54566c565c564c316310bc158f3148f6007e0b1a15face28a0a595585e0147a5b65405b40736a44013c1618e5a552d2a7aa1f1158b5b0a561d462b402f00eda15face2d5aa3d2db 0xab4d1a42b45a6f966d42c14e15ab15ef3fadd4a85582586b020c12d38d1948802043205bd068d7a17527150a5d00fd43719eb3151b7a9478d2ec0a01139f07002123fc8879028d0f93a86738500c2265cb3d2400b82e7ea52ab90a552088dd2c8789ab76ae42ae4719d485368569d3a2e9500c68b8f2962f37a8f0b0676c9bb5 0xeaa8a6f17155088e528742a94f482ff80dbd59d11b29b45c8ad7dd6a019c5706204a04508f69c3800940016d722fe4097b0d41227352575d41674834916765bab6da8226bd01b10109c55215c714ad7ac056094d9d81060954b55fa8100e8b8a83068346ca09c5403fb4d5f368c0238cf59ba761a981f3d052010d9d64d59c54 0x904d66e33804546e8a51e3ebb2ae58a41070022dd40201e1a89804a4d430b5b9489a1e14860d2649077eb86a56dd4e3285553cad9931f99156588e9741c58616c8749a9f899a55d00c34b1700e30b952818e90e9aaf235d9571d5151b92947b1a8c69259113ead748f14582e4151b8a8a6a256fd6e2e323b534169adb6ac1ae4 0xe8097a402c65283e97500baab96ad4ab4e3049924ec2b972354ad6e45b8946c4dca72b1e12e8ae94ba8740bed0c6d07bec651485f6af0b4ba84402130fb9ba7bb290e9aaf275b114c0fb695f368ca2e338241c008cb9406500c63f027a50bdd3b52e86e90449b84874aa8a474d6795db172b589d6a54017da71a3648562e42a1) (l 0x900da20d482a2c17238ea8d04c5eeaf18e5f0019f90280500692a07fa20b82ae8276b5cc969b50bbd2889c789432712e08d2f45a65513341752445901572406ea2b18b4d285d6d662a1e25138f0a9a40038ab532c7964374d60371940241ae60a04285ce89c7814c3062b54a4c2e401d4b2bc2d65ae83b52e86e928de11274b0 0x21d355e5aa067b92b561ca59787201b48d2f9520d486a51160b915af4006d6c23a02a25ef1d94a083a20b82be806e057cda304d3aa17ba61138f22a05c6714e68a07f818a1d0addaa64001c85725432432e66a05a85e689c78d4f28d6e42b5890d411bbd46d40c24371d6ac390ab90834f1cbc06d10458482a58b967832cbc3 0x4c50b3d0fbd53971a50896721adc013915c7099b64d44746dec9975456725c69423099d915439340c74c0f012d037dce14130414007105c12a1027d00867e00176c62a017d3b0031ae024c047d04bd498a6a8496f66bf928e6ebab242d143a394a86a2b8610de2a1d0adf86d40c308569d5742fcb5d1740f09bb4dca51bc4c3e 0x2af003ce7da5c14c82d8023ce65a0a7e25b13a2b22abc5e0007e8e55bd4885302255dc5539f64d5bc539295cb34ae5c390638b522a2771a8176b476a2d78010d9cd69a1a0e41d3a9d16a0544c987a3956f52214c089577154e7c1ad1a01ceb04a88fc06b903a362a455929439340bf40c777f5e0140eb4c0f0417315037dce17 0x7b42720792e62988ea2459cd4241e4468575c4c7d549945831282a953aa2ba61b3df757d553ae7641d24f5030d000d028d038dce54c0f80e4c0046e32a0c7a010481d688411554808498dea0e0d548642e2338b71a970a915be4dea2b9e499f9ac0a264c3d509e302ad90d40bb6a757007b429ddcb762e80952110a8e51e50f 0x8116cfaee8a5195df0f684e42700228123dc146300c687d314139a2ae40ff04d4aed9025301741c5fe6c72423a2b01cc46384511445165d0b056bfe35cd1e6f81d15368c70e5528003fb6b52959b2aa2a37c5e05782506b58d68a010496ead2637c8805ed2498d1a449007e12003399d52cb830057b222b4c8417cb528ea7570 0xf64b594143ab40d740df410340bb40d36b85303c12f47201e9eb65a816e81fe11cdd5a2e33e88ba32f36a2105977b53096a48af18404a08581c9a93082180bf951cea252e01b53a07e440ac1953300e652801025cb3262c30a117598b0368b910e4270543a2aef2ecaaf5abd8b01c84a057e72d00379a34a51ae401ac799041c 0x12ad69c4ad58249c2b249d999ae7eafdacec988595140d741e50bad56a162672b0af98af7a42364881f80d7237aaeac12116d12d04030d9294a3a9d5c01ed105725a09400885152d28b0b2ec30a8fb400f9ccdd15e2ec528a4429cc56a8d00ff539faf04222214c02bd6908d9263840fae4a11800f01ae42bce8b3d885665427) (l 0x42406ad95958342c263ab155af2c5eea0576da6befa04502ee9de9c3fe1d6c9502019ced7845008003838011a129c7a8aa64a318e9e91c6639a87bc2836b9e28a8e2d52b514f85506b7c8874352bf69351ec838d5114457dcdd29c58ca5dad12a898c6016c82eab2a1b11da9cad741a086254a802281e2540a477e2bc2a0963 0x6b314c5470cbc62838a0d6318a603090254da282298d5ed11607228811412a6e90918342c15af540310020ffbc3abd2b69ad92ba4a8a0e814605a6a580d0879a5bd4aba1504246d14264c6a822b8756ed592aed63001ab75472aab0387504d388012b2cc6507aecab14115c3a84cac352bfe83803bb54e1d5606a808aec51be0 0x6120eae34ba1c3d6625ca6e879afdd494280448800ae57516ca5d31598401dd2ba580572e02a4d3bb40c1aa160b0077069be215603b4b8c2d589722a016184ab740ca80400ea2d94ba6295eeed2f10ab0022e27c005d92bad5aa962962ea92e10a111f226eee0574aceaf110800f31e86a20beaebb92bcea71ea4a005a3a780 0x7882f22cd77d57c57865968630353462360a2ca33817b8c884373126224803d805741f778550a8583cd829ec3736530ca5fe54307d357a4500ff131400900f7c58795f756285183c84e5f6be2a84420718c83a02e8ea0fac675e06cbcd48957e299cab96ad4290d2dbc96ed50200e2fb50119f28c6f95628faa89c00e1c50790 0x545a0106e25786567573e56a1403f9cc55b10928fa5a8b502cb6a0cdaf42f45aed508f68d61ac08286b28031769250c6d01dd00fc9628cb4928636864681068d5c6700f20ba12f16b2150c1c040a510096824a6b1028043bf5265f8aaea588231af503bd6297001e5e2a874b3540fb41074c0f04d411b4622caa1754fa2a8c22 0x29dc5ed2ec8d957406fdad15f23642f116174e55bf200f43ea5d2d792521d295ebaa1639a3646fd68c8392eabe473973d542bcc940359a960b71af04c0c0834aba52eb0a11e4978d5988380894d839aaf12be47192e28586c9cd29e1b06fd2ec8395401754e3e85e45782718b29ac94af5d254b87d1d4137129613030680e8db 0xa0b0d9282c80350a0e3ad92ae54f3995d2d512756fed2eb657c9c7286f6b35b46ad6a9daba3aa22ef439052e1c022a9e4b02243a10838d6d6922952be5541bf4255d7d638432ad255d254550c28386e69154d028c2b705496f92374dc2837ef36b1b23b9c62c1c0290706a9e442ecae858bd68a1c0373438f41ef8380520e1c6 0x65b014822f0232839b217c5a9f95bc8791775518ea2ba42f22b51add435f4231996ac178e92be8a022d7f2decba62806485ae0ba0e2df22a08f5185cc0a225a0d7a0942bcd57f61c0a485c016b81daa716f91ad5981444b41af5a250201bdb5b2a26680043807557a2c36071d347c2c044999518d374b13bb50b4e0074021d57)) (n (l 0x6283468e60201879e8b234ebb6a89810ba8ad32e72acd7496f3abe8aba1f238c8c0c40485baae2ca260522eb8050af395de1413322cc0ba8aebeb6925858bbe021d12798552be6541cf4295d8d6ba50dad9787208348d01b4f1e2aa651f352004b398597d66350a151a170c496b752c889eb8a682e0560cef5ae15e8084b0fab 0x3d8af20c2e695074dcc96ef5df813a9d058ad32a80688a424a0aed2c4e8b5f35595504405d3d6af20b1fd2573e52c469956414f21ec5df5554ffd55b25e65445de34a5c3f00b91719f9e5a8142234007e094820c7a057a20beaca1729c79d52d04228614c08c975388be70f5aef8a69d617985c480404f42d5c4963156a97e61 0x8216376067df96334cabb42962fa4ae7ca397c1c32d7ea1bfa067feaa5c3b64bc02f32b91719e304d2afcabd0d117715088772555cbabb2a11049436a6214ee0706ad5aa70e0020c2429954b1758171a542bcf977d5c694b22c0bb1adceac19ecae23ec8b91421c960576e6aa45200d5eea24a551662962f382e1133e57ad6ac 0xa8da8b2181821a83872ea77033a1bf6afcac6014b10df54622422c7e2e3c4ddccaa1bfa4b0b17011ef114b3ca9442caaa1a8185501c5788b952f0802858ecf5abe4718397c00f1bb42f0cb5fa86fe819f34a83070ea85608dddc1cd180bae099528147ad4174e32ef5b095f2858e85170de944848d022634bcd1bf41620e050b 0x18f4e6401a37b6777ad697adbc4593c592c1b210662a0c7a45a00d2d68b239c0558a397ecc5012e001e22d587ad47145a08447ca981982b688cd622ea873856bf3e500e54af21eb500079be0033db25e65722756e33fe609659400718500935247e563357ad603000162ca000b600ae52be797685088d00fc053782508e26aec 0x2288dfd994b6b76d642294d11d1b5ab672b54e160b299c4501d346a3118e730a1d1bcaab58ba6aad3ed52fccb173cdf01ca8c348967d0403255a594001fa461f3a01ee7358cc73141be2a87c62f5aa34392cb295b2500ea2bcd2f3ea17ae64f2eca8005ad54c83e070e5d4ee00970006ad77155a7f3e500e86b54a7e55c15180 0x28f43f92855edc4ae33ed2beb2a4719a86003838010018e601030540e18a29e1ca01a894b806d2341f9644a99d840b08a200e6b6b529a2081fc894d54598cf000976296325001fa39a14231a2c6032887270577e57e940574604597cb9ad11d1b5ab5c1db5a4b38b7c9caab1cb314634160b2d8b2b8d05fea1886161d1b6102c 0x12a09c4176d50c952387294611d8aa085134296809160a99c0e2dc61c7a9b86e54f85c0d513021b12f2ca543535a910582cde70d532f415a556a786ab40b056c050e4d2cd66f1766528f425e3f250abdb895c676e56a01f0aa9ae06b512a26043d25e5975352cce00960980e1a37a84b3d1718021ef209d00ca895bc55597665) (l 0xeea91c66a1807e398a0e414335db17b85da57723438043299308e1220d702b543954bc29757aa804ba45c0ab8b979a9f9f8bacd2af20e465ca7cae057532e987ae3ebb42882e59ec026c6facd96b6702b87a8e697c4232a914c27b0661565508cde1951e1677000e13da59cdc22c6eb1aaf385cca84f0661698b4190031b052f 0x11e7ca1a2825e82deeb8b39282a686be85ee804a870ab05a9b80e5d18811667216533ce495bc5679b623ce420e4e8f8353fff300ded954de150d59402982c168f38ca706c08265f07a402a0c48b81cfadfa94691c66a1b8ceb1b78bd1d405512bca5a2c7b10252d0efa0540b418400486967f37eab57b148a300c03df00bd8ac 0xd5442f5b15d3a86d68606aa9e0e9a073b182715105db4570507000a340882beceaa1baf65720c1a09da0bda19d7d660009f530a120f267ca0e7a0200330004fa9852e1c803cf65d5ba56e5436558826e82eeebca0afa215a8d017f6c95c0e500b82d261afe245831314abb2b828384b4ab252801c7404632ab9af0542e33d2ca 0x4a5a654241e4be95b55051d17509dbcfd62a5074daa5008fe8b629b5a656b8610a72259595d51575555e0af15aaa2c952184a0d52caa2ae217a00fe10a72259595d6b8108a5954595782312aabfc2a59f68e640c3a00f808ec4ea1afd70a694b4b9e84c092969952e1c8073fb2d513af14daa2cab801becb2b4d30a5263cff56 0xfc4130e944974b51986346aa01e0a2e00438aac82af6b71023d0d43736385041d5f15307d0129564842df2e8b4faa8500b7b908d4d3002026c5a6c85260108bed8cae12fd4f6017fb7e2d6cd0d578571d441771576f5bf55c6704c3956482868026fcaa0c1bb0ae2aa0a9a51827d229aa142d745c56282d504c38501009fb302 0xc29538a9bc4c02520c8841674a314c621f2804af1055d28b0c00c6077d618dea10dd054d370e22a06b2161b313b882e0b5d8493448f6aa52d6eaa1586abc02358ba89fb8418b281ce5accd6f83a6d62b3453c846a699a1281ee020b5787f4de2b154b558bd45a9d713175320b601877625c594417bed5c857195a20a3a0aba51 0x3da803e0fdb19ac62adf2dc0adfab82818767f51056f3505cdb714120167961211e7941634d2cc2d04a00c1ab2ea11b04a019c117294245d5b0c6f973c067d05bda668ca01010a90e45c4dc179e045c75320a92e22a8f88ae02a5afcc33574df2e785c2d2544c987aa13c60cfbbda84ab89282e6e38bbba870e894ee34a09105 0xc9ade4bd7aaa9f5b2c87b3509ede6960f538c03bd2810a028cd922da6599cdc02e691c8b678b659c35741174e62b0c01d6f550cc84ac3b804532229bc4c0252048476656817c8510f40a0b5a7910d633f728c175755a30142c2d8e9d9452de22d86211386b4422ca625afd6165d898d5164462af0b33f8035e8e7e7da115d8c1) (l 0x280610502bde6d5aa054e80ab64ea15dbb6a8516d6ea1d7bb02810d5540538094b729994cc9421cfe12ba01fce02bd8a816d9bdc0a042b752b9054ef64b79aeceaa1e68aaa783864ca46871154e3ded453ec1409504bd2bbe022374e2d762a3f22daebb17685469f305d5156e54b0053b30586bd217375029ce1d89fe712bf8b 0xc8b6d87a045ea05f58a04a73d5c35713ed95103ded56f65dcd423553c4c18c70804f197705121683dc2ed4a29f66a06288423222dd53e0b0907a566805bbb75b61440b7514267b6ba858016690d0bc35d4005d9072815541ab0664022d34a8bc015e7cd5741c5be485576d538f7c50297ae5461f6e5019eee508c96b6e0e4595 0xf74a29f6aa20bc2aa061bd0282443dca894b5138c63c0281ca2f2b544d005d8185588b738b71b45511904550019e5b7d5a238b778adf2b7baedab49dc14e314efea06a8236892bd6281ca186a81e8131af8a81480233a5d95d2d95540121a207bdaac2cbb9827585143759a9052da902e674a102635b3f090dc014e7fd91a984 0x96f72bbe07ad67295070020031cc4b5c9d402f7ac06ae22de00006a00bf76eb5a2bc959857d2edca8d3aa074e5eaf7ad6e8b799ba0302cf4652ddecdd4b75aba705c301e811bf807219d7a4a125bb9a8debb081540aaa0b6d43ef7ae5033f5a5d9002dda32ec8cd56b347428f4033c00dc04bccadb6a1f7aaa7d6cbb7500823e 0xc0209070020031cc0209abc1a822b69ca572b508924b7d82334d9518ae30042be55c5760a157bb52b8abab50a7d04179d1cabe508016da173e38aee2f64ad1d87ca559ff8c57cab8a0abdaf9429f5b65f8963cb9029eee226c0822794a820b8456e7f82504172a5049040224719a860e00400639898a0144f285d4c0838cae2a 0xa21e2944f504d4b35b0b838063b1e5f99ceaa84ce975d5d496855b01406185c184107de4302b710a8dae11b491e0c8e2572c5cad7a4528ca6bce2d389943209281a68044e50b157a7854d94df2e54a132b7947a6d6a207bd8abeabd9adbca1ffa082f3ca971d57754f776dd40807fe97035bca5bfcbd7a27952820992f8556e7 0x690541c9c19e6631cd5e214165c8d72a9a4033dffa0b0b922e8b9b301c879b3cad5055b5c82a104f4be2578f5e314155c254d3c1854b70e5af0ca0a2e04065952eb74df17852ea42c2ef4e3dba46859a29d5970a196a85beba82a2620b974ce96e0500ca8ae22e71962cf06606d2b4eb843200d76275e95440341202db96afea 0xafaeb85addca7bb804122002cb4b859e35d68122ba03911e3b8a9c2a05e61508249a91d701a608b8a9385406b900ab054209c5ab73f85a807e3d0254fda8129ce51e8fd2d28b441aa94ff189102a6108000ff755ad9087685beee7e02f7cb80addca607a4601807ba5d6331cc50740aa1f60be8a8a6bc4a82ea79cc8647a4b03) (l 0xbdf3555308f2003d6cbc15efd70258314b8f9b37ea9503d1ae84b8d850f191c7acaeb2caf388494420c281d68045450b0f3a9717388a6ca0950f41881537157ed7b75109dad5772a5c4c00eee800bb5b5001b2e82da66039153428ec06db5a178804ddd00b0035de163d1b3f2f0f2280aebb8a083f252e1e0ab8b979854208f1 0x8a5cbc257903e099e0cc08d41196979c42ab1128c803dd8bd433edafb8a39e49457538d33c6a836ad9a1f9001b52c2e56d655b059e006fbb152e4e006eb1d4502700a804bc20a8b5791c9afb2a15fb06af56a89191c82f48ba996979c426a2903bd15551e0062d504832a0c2ba5a82b743c97475355172311e8181c9bae95288 0x2800e5941f55c8386842e864222daf668545ced500105982e51459592d401f8040bc6a80ebb8328a74b283d683cea841bf41ff403c02a209115acaea6b54150044bd9a974141a52a209115acad50009f5f66b0a2ab4d9a2e6e16d00e300db5769e85ba0033c5ccd2c006b82c144e5570f583d5e95e997725d02ac0cf0a9d6acb 0x2f2b4402123655ce979e04be8208ba1b955086d00808074d14e76a211755920ebb79820759422016eb252ead32a68f8ade829e8e619cbaa201bb91a856b55e950e3d085c10596a598716b07c3dca839ee2606780797508144219171402082a05b82e7e150d96d419704bf8918082ca50e1d0e3dec819f9c28ad68e6282e72ba0 0x44683b6826113d3f8059e2b5aa295a11263f675008273d5e695b2055a017a10dbc3af2aa043bff283d69463117d42351cfe4bab8ba98362f02e9e0d95e2ba14ccfd39046a105ceb672854833f9f8fa01460001cf42235fc05280b72e962e8e04046acb973257b9425f42636a3509adf89c7ca2844a293a090100eba31cf1452 0x75885447a0a95d001ce57522e9c34f101e740235e2003a0fba51804a292993c092119a51099462523d00e72309c3413ba0f1a001a0f9a5190461509549200a8848e5682976f176b176717635729e9509ad7895a2af573cbcda800a41027d006d1c8c0ae10c8041003c6de6fe0baf8bada6e5720122b456a0d3029446ad654f2 0xf5b5703fc0229e8146550a561202a9a4023b5e500862354cabb6284f6da8adaa39765ddc03cc47201ee5995788bd4127b6c80203dc03cd5e2aa1772817e5dcc692c5c071abb5d12815e8a7ea5aa139b58201de00ad61dc12103a110250642674030114425300ff8083dee80b3c0b211da610a14131c8c8a5eaa5d6ec557953c8 0xc3750a3d0efd789407507ed0b9d04fd6b8facf03880632123a790ad6c95af05dfd562af500af0462f1aa510a107b442b6ca0ffe28a29851e877ed40a111a10fb98a2e5cbbdb4450196220fba11ba71e3942e3402e7acb8a14a7d541fb420b4103bea073a089a41027f5174080dadf657d5420b472067837817015e6d67818423) (l 0x537c75081d4885e685ae886f450046a00d1a8ace8a5b08f7250e1406f8bc58bc3808198057aa800b360ab9421ec9ffcf0000c00ac5e0df321cfe104f8ad7683af6d950eede994434ccf210ba01033c131a1408507fd4085d6847ec5c81413217208c201fe298530ba440bb909dd6bc5971403c45023c07d9a2508f71513ad001 0xc37d255fc5008e9edc2827d3a8d8a182d040c50bed188476f20a0950b70a11eeaa14fa1e7a35a85eb3902d420b42f745211bbc7ab6ea9900d609b64daa1880ef0adedd001d602557a917442a78813fa53278001f4c0133610b8aa8035f2b15b900a9003b0dd407d852d874a2aba09087d08e44a89fb9432145a2185cb3102942 0xf8b612970e4089e60b80abd0ad4025b45d7140d79d5e3110dd255b57158dd2d4417035692109a17fa39088d28c23f791508862aa900b72bbb29661e5a14da5e5c22f820465039681075b8a1d3a8cacc8b842d00808f765018e2f2642901030a56df2a5e3ce27d6cfa844a42d7ac0410200ecdb7543cb4b3cf140cf083d6ce12d 0x7925098d159d347ea212fa10bab104a6610b80432181a410c97a9584011a020eb756f65157d2f4e093d194dda810b0b842d1840107563fa2f46be148f4152021e225179f1905b05c301575d79e09f6843682046504b6abde89e94b9eae82afea8456aa42f36321a52b76bbe2b909f16c25390b617c4f42b50096d0216553dc84 0x2f6e162d15ed308a57a2e0719011776280899b7ffb944477a15ea9483fdd7ed52c887a20648680b228824932d641e414723114884321104804103fea151a155b0b0bd9844f2f5e64b7614825e6ff2cb8e7827fa10fa117a0f5a8ba040f42a328dad184e407200ff7070b1e95a08283a117a5eac0fbaffac80bd2281cb3c0243 0x5a7c7bca2eba1c9bd1af58a7134aa9e100066240c85301645f1c0d25f8046c8da11ed71d2268be18ec5e5dcca223abe0662009c640d032442acb22f7e04b4cbd1ad26aa790621e92bfca8baefbcb9e2a09f732af83b0330121134542b52128706fd6b49f3ebfca8baefbcb9e2981f591e3b2bd114bdd9a2ce266fff6a3146925 0xa024401394719064885596429413c2b4e4a68b03fd7a748f3d7a75008bcefc4ba02907be2fb2ac612251ba557c1d81985f8c3b0befa1252fb62410883c90490508a88c6fe4b572e914e2bf11b4e3a7211d8f40662e55b9d439370251e1d2017d717d3298ee219e5175d389b3e903ca5e5a4d1ccac932ad402cf2b8824cbe78be 0x506c23c803588a79846c048048c3b3d150a10880cb4752a4e27f1cc5883807625324d1c401ea9554f00cf245fbc047c0d0bf58125883f8e61ca4190ec1d01992980473f7177b503fc1211dfd5c94c611c449824885420034af9015ebd0bf3bd15ea5483de94029930840f3974a43817ad2801778884ca44b2e50e043ea018c41) (l 0xbd100938e6d825b21bc12588b0a17f31fc73185093049622a9961a1d81423e92f8b0958cbc14837b057f6a090590e666f828803d12f2ea7cae9929facba4aa5408c38630e4af7d4185532c60ecb05050bfa5003d1caf8bc16c055fa129d8dd636744bcba9042600cd4574956c552a12582a11a1c63084de09481f4cd7281d898 0x2b206607faf4f657b1520f765553c02f26b7bd5be50e1d2080040f500ad62714aaf4e905fddecaf62a823a24a670082e601974923120f86500bc4934eac06f8bfe1c3180101910fc956ca4543c82858ac4398b1c02cb1554800ffca9c0440706faca0031a74c9fd10621edeb29b4532061cb4e608348d467c0440c06b2512247 0x976b9a802c9abd961a1d8e98a8792680636ab72a8ccb190d0ff602e45002d441987c42b85d2b18054e7d924b8750d19a45ffc8fa8087960dba0b00a6ecbc3286601551d32f36a48af6952a1c0e88e60bfd9be50e1d001d402b40989c692ca051cc00db18b058140f2e532f914a8140a1d52c8044f2c163983804b2c52a271a00 0xf4c94c91441fbebd5aaa1e61b9ebe857cae4cdf00b6632202c96f55b957cb8400b66458c38830a3654c099a7a8ec6e151e58e3ac20c6cbc57204ed0f15649ea5f003027624c12264b21013739c80af080ab24f5300e026630067291d83a1c22aa1e49273543400d8eae5524d19be39b6aa04bd22054285dc8a07fc3444d012b0 0x17a46d63c0484a2b19430760188560a7b002d4b04800a4051c89a0286741434091d20c54d90ae092c45632860ec0310ac14f6005a960900148fa40c2b0958cb01024990009a362a6144763642c9ab2c88d39542c073569f74143430162e3cfa40c2b0958c99004fc009a048c51a99c235151d97caa3cb1c7584186bf81270966 0x97c181b451e259a99127d302eb296a2ae9268b8cabdec9337c223438878d5028d4cc23f48330c63116cc26165082ca6a090c09ac8507a8ac08121a860a2047eb8f02047eb642251024301e7450ac002d4b0052c090207a6a5920f55a7d04107c3aa0c215c935663ee1201cd1c4830507a8016d8e8935a5a80c6d92aca4401576 0x300ab8675d929c4a44502a60c1422a2b00136c7449aba57535b25594909455d8adb0bd23689258f007dd8c0310ac2510026a58240051c89a0286741434093d215ec6018856128801352c120006d991631220c2a98bda1d8259b1b2c0512a84c4cb3046d6175055a7dd050d04bb653e98a878640a7847f4e8df5aad98508c0f 0xb1d82103fec4004e815b088b918d11e5d131c068bac20c304e0cd754b49cc485720c40712ed00bfb0504f20bbd2b66323e450101130c932970c85e219200164a90d42f58f1e32174574c1392aafb8a00132598acd5f60a0061e1720b510661ef0b118cb86cc520a8acb2d0026a5800fdc24018ae99a9aa0c2c90ae09eb55b319) (l 0x83101cc1d80b1aa41d3b4b3cc1bb13103d0795d65a2b29222815f596816007ba541108a34c0c63802111815f62e5a1d5a81a5b9c02d98a44515965a007d4b019fb8480c19aca736ae9a879cdaa408c17818f4a0460d9fe5140af43152bab8ce01807a649ca05435562ae6d44af9b50b158aa644bc8fcf9381aae6d4c1586cf12 0x41a2419a92a08000060325330d341075ef20184b18476040853a8800384be45230220901b3e0b0f2f7d5215c83e0d402f049d5bc4ee308b67f3a8c80102930cc34184ce45659cace7dc9ca64b396800292c297c08fd80b91400b510661ca662f9c79222a08000e72666382302bec3ab5034b703058f0c21833449a419f70c1f8 0xe72661a600ec19ad857ac18632a83601f3ba880a384be4523022090755d2749367f7d5215d2244aa30be4b123afc2a051d0500a4289150125a507ad0292e202d630b630aeb282c6fbd510159c0bfdc67de5016703c9710376cd0ec0b208c120367d1f420da0f2bacb44614d653da5230057c613c28203bc160641e508bd7014 0x28bd3aa7d0be02ca6141d64ff2e4439822064b6b26cff0ab17f986f23aa1c31830d600809a09d03ab865c3141341efa1fba0ffeb8bacaff6ab9192d7f958c70ca04059dfc097c6ccae1a8387250a0ee18b49807f598bfc4cf7bc501bcc24fa86320ea3118cb870b5cb94137380008c48eb1131e18673aaaa4638419a92a0800 0x36cc64010b8de68351c818c08a4113055fa97b0118110482e339b416508c424b0250201139e50f3dc0cd2e5a883e817361eb61b4cc53259cb4001430fe1bbc95490ab3d09ae807885cf9872b88aa3afb017230f628016a20cc3acd8652990af405bdf60a054403b664764111913a1555061dddaa962adc5ead491461cc952385 0x1680955d42f44be32ed4b6715ad54778a17f80ae98781719c83e3541201c4882ed98c802019108c47351b0ed2aaa0c2044e9d6687d8a0923022090776b39c0d240a4c2b683a053116b29da0c438c41a2012888a5d1a817b424aca01770bb6ec0a13aee97c45101c0b78567dc71bf1c7bc8450045c08e68b5b138d20f8b5fb94c 0x8ac819bdd09b3ec81c8476ec20f76253f9462da4ad14012f891ab4104b6d58a239ac80c4b8741d8bf06c4b3e01e7401356411819bdd09b3e135a22bd262ff008125aebaf1548328826c369afd00c312621bf0c582b3b37f1a88f6c95988f0b83084aa4b12828147657b4125064c8ec9d42fbcc71da091531a81402f622959488 0x61cb202ffb4d55caebab450183620a37026246baf512bd9d402131a23fa628c627c3724e3b0baf512bd9d41f37f07604a0b208c120367e7c047ef82bdba9dfbec19eacf1189b1ddb687c02776b4980661ee46870484427b4d221d8de6a35158922d4a64095da8940bf8a06642337655489403e80be5a0825b4ec5b5283cec646) (l 0xe7aa4a88a49cbd1062c320136a57ebd1d000ee98a7117fc16046fd05f6543f342300bdda5403d1c4819379eabe059f465f73a5025d48d5ca0b36e46d74063d7702e12c80021e8f8438b5d5dc25921e94c4063ceca0b8490040a96a501a1ff3511033fbc1c0f30b59756a257b0a814b55043ee20a061d6a24912c86cc404062c0 0xf55db57d68ea0f3d36b351e1553eee5741002819e01870c6001341a462fc62ec98fbbc03360236316e873e7153c37db1d05dcabe066024237d68ea028d1a4d00ddde176b5070419c61e7a6d7e91a1c3df73204ff9ca29d4898da97f75398019a22068f7c3a1ec901970f89da462cc62bc0d02824a8c55ba237ee153a045c044d 0x40eda630ee26804ba3c76742d95e92866e2e3aded44005c219690b85011e5285a80a34687bc847e1033c4241842f2f1d652a008f818019f1844404169329a9299d0199252ca8b61030e4557a5902097f4be92907e1553cb3ea165e1c84993a4a59732af1bac8282f894ce80cc0a1252d90131cca824e3f48baebd3fa5f49483c 0x346128bd3b87f4be92db485bd97c42019f8441749d5db4c60b314fde881910439810b0cdfe3983186388eea038841dc4ff2d94e602e10c03fd2844ba2f9299d0198072c81c40a1252af4729fd2fa4aaa7db29dc41709655192e8f2d97c3a0142b059048501c47d24eaa3218bd1ca7f4be92aa9ffca8dce051a01fa2049d73d57 0x550d901b31f0035e03560d965eae426808c056f2f968242813fb5aa8bbe81af17c4616da6415a00d58c84069c133932bac4f8890105a7c003741635282c81a4d026df49b3e137aeba00c2935cc2200c9352539294000645e84c2729fd2fa4be1553eb05a81cb0346128bd3b87f4be92db485bd97c42019827e100feb05a81cb0 0x37eb7101be822d23bc9d21981feab27350b819410880be3a0543c9a40679a69629840bf8097150a1601d09422ecaa8e9ce4172281d98842d441947a2012802adda66901bb39a8f3df6c008380885cb4895a8082c812e1bda4d20b939c86658cbb3d05413c90057f2c9a4955e2a99329516ad739140f4a64036e74505c8a07869 0xbaa80420e9330a5404f8404549d52d5d0d404280a9faf853201cf01cb030748f5aac9cd66a75ab132b76a4d573576c048989cd5ca4636c635c19b81330240e38ec1d0740a87a142690ccb19019f22009792b571a87e698d344ca633d81694a03864c8952b750000cc0ffb50ab27359a859c4cb816632c94a9316a0c6380e2640 0x17825de9779500096a9240095d142b1066f0a3612e403a932804692bbbacf80ca50240032c04097da8f40a1200eb8023637750c15973031607fa20029d4b501c01376106c6eea1600a615800ef601106a0055367e363ac8bc3a008c8310fe23922c00712c4074c1627316eca1806c25cba22808167d09cdf397c45f7d409f403)) (n (l 0x228496f60241250590220901b3fbeaac74f50aed187d0a5dcdd456598e10171a064c2f3b6f247d44232a31be8681a2f8573e5179d018355ba6a80df69030008ecc0e34217148041a1fd756cc83a4d2a147f211aa40550354164c841816202d4fcf3cb01540251c916003896203a6ded67c5ecfd556cc03502d6c201c0b096a93 0x2aa16d55c901a24187a6d04016322010b18b7505e26b5dd94d3001d0a8b46ddc0280f2cc6eea078c077c8fa884fcf31c61b3ed206004c03f1cd434001660344089a2d1a078d9f281df0beeda4d3556301bcf303fd0a5a8038076d6fa0dd4140300b01e04442c0322d208c81d602458d00006442c33008d4dd40ffd3573d58916 0xae07280cbbea81458e9ea13ba15da30fa14ba169a63ad1dac400c14deaea12c01768ac558912158912b851604b12a1e90a211c0e1348565c080df80dfb30079dc11d0265862822b47829681409dd090e93b474ea90a038639c9124b0543ff5049f9eea26b50c1d1f401168d8782fbbdbae9aa0980dfd98186842fdfaf5c1e12f 0xe4021385d3942bf45eb4620123d519149ac4b2d12c301b0c7d908104b40668c5f41171203d6f015cc40a2cc86c440416423c280cdd001d01e041988607f818edc8e80580c7bb7f511b63c0385dfa80db4c13be831b49059304418f31ebb201d1d46cf96639f617cd54e174e531de4bd0066bb6a1c31875d1241ac8358a542cb8 0xd43300d2a36681148840b50497284d8f0d652dd601f301ef34411504140a5ab14145d73c350d888082c3457120ccd301d50616841019a20cd77851bd28686800a8fa550414095b750ac4c53c4800062802f0203d6f096640ec4408f2b8920c1c866ba45033d215c0ac1574834a9ed281ea042a58a015e1536a90607280ea1812 0xc0ad9a10039416500fc16f6df5052d403ccb1c6a8066e598a135a4824a0b2044120167d05140e52c0640cefa26d3ac03ee8401b3c557012568c7f832445a1596ea00c407857cea1e7af123cc00065e0421609089a6472b8d0f00d9e2a85e904604a45ac81c5af58091740000e02ca8197a01dbd812864c110483dd50254d9fe9 0x6a2b50644c35faaca217232c0643c962543d1f4843b3c31d4a82eab4fa64aa253db65eb83cee8698b4e807e010480619f854b324b664120df2951420b2828a07abe40ff82df620190b0b9b320e4c95c885601bea58b5099203f62c9222ad3e070d6612445812c4efa0c571cab478536dc893245412442e6ca33a285ee860fd9f 0xc42b00ef52c0508457592bda5a7d254079c08ba830195159a1a8c2ed980617b4192b6b0acf348508804303324e3246029e0b1ac2844323e108d96945ef4d40b3be217905e107e7c48013d2412501104806ff41cf52a2a46df4c202034040241830a082822be42f76a1cab955a88c8d829f6d34645d7224c09221e1e429388395) (l 0xdfab09cd02c050b84764c3175b57502fdb3d2f16b323f053f3d224ea0a84f2a027a263b750890296c92a1828813eaba800934acc6b6a09175c0ab8675f52cf8a11215864bc054c1829f5456df6c750010717e2a6289a56635b5048d0e833f0571bfe55f6d7f6542807da08ba08da11308080c41a54608dd6866320d2826bd900 0xa953c954ad262846346283002d90883aa0b283032768b9d90315c6acc8117d01bdf9d4103418b4c208fa0111ed14fbaa04ba951a3e428241c5055418260b9458c945c06a6e4c11048293116d10f8ebf32fb8a049a014a8c905141c5c9099a0d1768d696e3518bd163d229db05db72374864dd0d399333f2e113b650db781f6ca 0x38cac481faa257a365a0309ff518023a8006063a07f840a650d1012b44da785184007e6a79b7141079e05518858b8ecd4d20c00e781038560206a58060082c5924d54ad2d3e01b3098a049c4833f3c1274221ffbefae25813ef94a2e3a1900c4674483472951c339079417506064fc081c9627c52a0312906690488fefbca04d 0x2457953c8812196376ea0d2995f040048a300076ca656c0c7a11a838bed2a10851f46e76ca023c300bb004a6c89d49aa3df62d9a2bba655c783a689e340d283ea66f9c62202158bbe485160d032d051e9a00959fe4a2183be81fefeaa1107541b5079672516cde894ca9874194f5cc84805be8a2e994b090480257a365a030ca 0x9266a928a36fbaa7c2949723bc51889010fa4a659cd96037c872728566cd0ba1095eb82f39fd8bf6aeb0b9e28ea6814e8b414ff0a2183ee822eff6a107a4600074a1930441c60f284ea49bcb8a03da410855394084d262a183c1372a70a4a1c0052d248a30677534573ada1471356317ed050132c4c5509bac882226811806d4 0x121d4a997b1c6a4302e3b28040068c2e64b1aa15090ea5430f467f42ff40f704c9ca6a00e340e7414004180d32ee59dc2851a1e2402432e6795021b3c8810b8cb79840428331132e44c008d108a09e54f22048085c65acc20214198899722653ea21141291fe928440af945038db8bba502cc58243a807fbef1721eac1e6444e 0x2097bff282769c615a0a145c7071d001d205b77d25051d13ed09d400793940a01c6f540cad195d0cba75414b6261f0cb97232a066660c070be06eb8a7588994fa9f0249dda878fe144307dd045dfed403f02be5140e37bb532fe12015607102021f660c89e029a893941a35c179cd525da17ec5d61475340a745a2a4acf218ad 0x14a22a1a37ba1a3a01024533269952008320347994f6aec2d2c02075af9844a1328b9ecdcb09a27525c92932a4d5198f26c9acf6cb03cd03dd167d7cc26508540013088649ab37a914ba9590331603893aa8c019bfe504ed38c1c7427503dc5a10c48c687440a92dc7685740661d5711c4159bfda926092be410134588035b40) (l 0x954027c6c5dd9f0e75412133c3eb97af5eb17b058cc3a4191a01869e86a6c94334ec40a30232180c09807ba279af9a76bb65eb97b2501010b80450cd31402d508d428509942b509142a5fc06b180736a74a07d746bb3a99a31ac600e279ac333efc0e20ccd823f6d8a7a3e01a7a389a2e78a7e858a5a0ccb9084923e351c2dc9 0xc54eaaa2e2dc1f9cde75fa2f6eb592c54028002280ee684ca14a85abcc042089c091d80a53644ea4d5455c947606912e509d435f51801f09400276bb85ec17b4514dd1f1f22a768f85292e4786a13298ae055a2dbaf989b685ea093c2466bc7f020748a07a0446d9152456800be586b0f04ec21b975a8c866ac4e1dc389ebfaf 0x56aa95044d0cbaf94fa858a1a2866a08cd1201159b84c209c65817b7552f74a139b2d0d44544e913c82c50a549c6c4a321a3a0cddba852651ac27034dae279f01c9d1a8d000023b25197d04f715dcd56305ed0c542750a95245d293a40fa2b109005941aef1d4243336e8891a282c045e33664e91d09d45343c95600ee0115b2 0xce8306aa5fdc2808b495a286e6a0a91a099f7af87dc286968026ffaa027a019a1b5a1b3a2bfa1bba192843e0c5a003804020b90c142e50c57fc5003d012d0d1d0d9d41d1d0b49c72cb2bb328d068d168d7e80ce8eeabbbaac6802068f3204764b80b5b9931038c838b411b92e13e816b5b00056d0ea6138895f82ee82be8bce8 0x98aff2a845b20cda672c671c670d4429c047139400eaf5e900c9a1ba864b43a9c4000e512740c7be6a864bf62dacb515e601b2f40f42f0fb95971432f412199a1b1a1bfa0c5a19ab0666fdfea8066fa40134861e4a02003dc2824733423aa94ec0026e9ea863fd558b9b1466306019bb509f437204bda2b08d7c0195128a6e82 0xa119bf8286aac41d03b1272ad5b8d40057c0c97e0a1aab10740ec55aa679c3e3f0597d6ec50f2dc4187c9c0696ba99e37e0abf02bdc3c17f67d6ccefa89594cf9d9c44affef55f8e9a33b6865450b450f74f533ae22fcce986ef84945534787339e0ed41fff81409d81ee15db899a7333cf5e59413f4afa61b2866a77bf1abe1 0x3ab173828cc60c04376a0dc92e13e903e2d52e512a079a0d010fa63467bdf0a84018827ef78a0bdb5f259fc1219eb1d880475324d1ca056ab05171d1c4698c06865dc6a1afd7c1cc02497ee2a65151d064d183d0e7d03cd4b89c2a2550c1c0001c52180d729d22a650cb065df3d6d6023f083e1c2866a1d2aa5fdc2be62f3 0xf9439554bf633406f00d20f419ff5ac08ad3ef6c7394441ff097be500fd0a035eddab160588cfdb320336820e99f7218cf8b16306c6630697251407fbdf2ed5462d7ab8b028014ee1643dc754aa541a37d850ed43650dd6be02cb9541f40f0cf9aa85060d0d943357a10f4e814981433f43434373438f419b43553b0ab353543) (l 0xab38a22aadcaa821a8d0f55b800cd0d4fcd886a3c3f15351074e876a4c2a7516b0016b0f30cc2c45f0fc555801db99001f419f676560c05b68f54b871012180e13482001bb562c017dee10400e54693a0c3eee43116b11fd218b5a93074003a8d76d58b5b29443950f9552f0eddcc8162067d2f8c180b6a5c04861c81c820010 0x8f25c1a8a54b35c823f9f6ab701877a3a9a1b0c9f78a928449f92ae5048685c684c7f02028cf694002f8341e042d1983007e389fc3afe2ab18276a8452775809e88cb25447510141258cad20246b06a80c3416b99e3288ca1fa878a3a2fa274f15587577ad1d47400c61d1a071c0f6b28247768a50790818178a86f69eff06 0x25b02ae90896978a58d230bc15f4a7d2742a82320e559fc03087e0f508d4600c04aecf54d13931f04a6dd9272049e76b93d6846dd6684483ca344610a788521a1f240dd907aee2a200cc0b3e0bda0bfa09f1d4f774f128c0182aba3007e060e0bda09ed94163643713c040456301bc0250468767d4a0051e890a20a880a2328 0x72ea55340766874e826a20ac4682e5e4af14ff2254062195792cb0250420a255ea173db5870070f81a2f061ff0281404be0cd5a810f6431803f1c4f5c9402232ca554c22a3e5b79268112adb949436e860064467f888d1e80b849040008318292dbd6ef4d01185b2a292d891f004b634560efd27bc840c0bd1438760e50bdcd6 0x1c75e620e8ef57a2ecbd08d817c3d4864f56aef34011980f1a26aabde0e3a047af30c0628347e04812b0ceee9aaf4a448420522cbe045a494495c283868a454bc19342279808018041a033b1428644936315195d12d44551196705a5d4925c324e51a3b1a371d5e68cdf222c18058c0634c02729b000be896b1fa119e4addaaa 0x101ffa51fcd01be22003c500abd14144d524dc639cb8cf8112544851396735349634502334100385f0a14098d51814d315aad6ca421e61342810276ad5812ece6b81694a348e5a51080397bac6b34860297b2239672c8eb1614e46016af34c03bc83ce8a448511d44d51155785036e1b9d11d5325e58c86d9aa780c05ea808f4 0xa2a9bf229a5f20696e266257b2934b6fd57f6598d1a57034048019a4b59e8a9a530dc069f228026f8662bf15ddca700d2790e40455f7e390db637c04ce1b80d3105dca009a7005a747e53ca2ada35bb72000308be13d8920400bbb2a938600f5acb163ae340c3de75f22fa60a3be1fa2be92fa6a2eedf3ef97c05060d11d5c1f 0x7ff52fb58b5df4a1993a92f4316dc24c441901cbb17d0b1510b500fd3848700e4c4388141bff260699dca0d27c6863d15f55415f4c5f5e9563e415d23f9a85a8080ebdf455e201068708e021c0bb971a5030141380fc4381c5a2ada097af9f91533fa941257728644e0870027156d078002f85ea15f0161a6303eac75600175) (l 0x6bb47034713413350621bcd3f8eafe41792550c34a69ecf42b9d5ce2fcf413980002cdb05408d9a77387fa42960afa531a9a731a6f2dc4cfea5198d119440f58c257406f6083d6aa5df29be2f090b4294245dca69ac327d80c694320340a05d07e21c1add04bd028e10cfff5388122ee5c694281741f88706b7412f40c3e43c0 0xfea538a14352eaf889f715ba812ea06d60273026f2fc2894e8a2c6efc5a004043fba05005b6c25a154be30604ba898417da078eaabe14ec57cb0945ed8004f539c04d65f90d29a935cebe80fdd9d5e6a3c6a2c6a1c0b00f7016da15583025d489a7f2288ca077fe8a99315d33fa96e307bd001c005dca1e6c67406b77fa5e054 0x6012e9046575030cb073d141552f065d07bd11955efad94843cc53513404fd026d4d06a6d66ab3d4c07c85abc2d4018a0a07b8137024081c7ae9947e87c021ed9a846268f3d40734f7708ff4b15a8c406f07ad1c8f0002dc91d70e8752ab1079382f8516b059eca3481844009dd93aba026069d84b5b28716823efc8b918144c 0xaf0a2c0fae80e6a24f3a2a68049e80b969004004188d0e09fa601e611c41d4deb7a276bd08210809f216fd86d4121260539aab095e002b65fd9413d842890842cbebe1ea432dab56065bd829aa702424cd518200644210092430ede9489165f090d0fcd353e23967a800b3d44b420ffc88b060007356af58cf3127d8d1466346 0xa43c3bcaadfa8140ae6938219389e8d2e554d6138fc9780bdf2828050694889214bd0d7f725f517d1514544a53d00000a56ca4209a3cc5e954d450204fd1afd026db48bc25e9400014bd96eaa09fd67ac90b1604c46016af0cc036e20b807063dbda97a53566355e1f009d00377a2313400e68c567f5e949a0df68136af4bbaa 0x4281cb2c6403eaa82befb0a29a8a0a26a8a8ac0369515cd01ad021d030d1bad1c2de51775500d10beaa8e0eb27ca2dfab985a2147a742333375514ed00ff22fd353ddc120e0086844e5019d020d02fd162d16ade4977351b8d161d1213c28da68316828f4d593e49403917e92fa2a2929eef1404f5e556fd43c7b14af80a6b11 0xe2eba6afc337efaa2ada2e2807f2fa887efaf8469347210da2b28a4a2aad1ebec2828f0e46b27cdae00b846e0a331801ffb0082877b8becac35805edfeafe40d2a6504ed08958048034ef06aec17f815e010516050ecb011f6d41677da513d422778052d2190fc1454fed9ab75fe81a0fc438013a0a3ac9844bf97aeb1507c0b 0xe6b5c6b4c0e5a2b2a37f602621acf263e0190c54741bb6d657ccd466006fd1100a3df5f7545d53dde280b6a9b24d513a9d86608abab950e1140a00e9a6301cf45551694595b40bf003370141daf75422500b482aacb39408d95ebdc4deae93f7500da0088019abf0d658d63bdd5a017a058e9458b45c34d61858f47c7411d866) (l 0x25c35d61614cdf086d0a09c2769664036d441c0d74662c5a1840366b9c6b8c0e9a11844e82de4c2c9546ff515a195d00386da6af9819e845e80460569943026165281a6b06096077a04ba059a071a111a2f2bc6814ba9240a4c9aa15ad76008ed57a83ae8b4adfbbcc9364970d6f81d745a55abc14ba9240a4d57a9adb365b71 0xde8940a7faac9fc8b153be0f81684c035b42d345d50a0872c06440c8516ffabfe2d809882158eda5155d003c0233162e2a3e79983c6c509954a00c4a2ca8b6a2c28b4a302a1c0a00b9b3104c7fab1501df45e5228084d60115478014d80db40af420f421b41cf694538cd7980db48a1d4988860a340d2b35032e79902371aef 0x402000ecbc39150ac0967ea4a0a259aad404c001ebc7eaa83bee6090c7e02571aff263f98012784d46bec094d09050d8f44077a128ac6b70f8d45203f6aa9e50798c28033a8caa007b7cb34280eab183ee8c2a2fa8c0a2eaf540894d282e68c0b5b0d7baff40d0d297a870031a79195448778a294227c416b7e551794ba1701c 0x3328d0a33a9efe07281d6838bbd7ed51b540234ea144f3143369af66c18d8adca3bd5e8bb2e121428ea1b1f21ce06ec0a7df823636c0d458bd5794a77a362e3626361e3616ccd031a9510f4c97966c1cfd7dd2a780c05ea80ff42375e6098af346c0c85b8b0ee285f0af781e68cea30a944d0d6d356e007bb56a1801124c591d 0xe8151a2c180f395dae8d584875022887829b146b03509014f8d93a0e7bcba4943237282de073a103b31bdc86604ce8bae15da015a51a3a85134c3cc06dd044d3002123833026746e51b14cff04d1aadd23646843de95db2f740a8d160c079ca110c884663dc8520e00e74207663099d1b94687318290217400f098d188426ac6 0x8c093d7454015bd7af20be18e15c6524de2c79ebca28eeef5ea29019c828cc929426b411346037017cd1c3de414603701d3d20adebd400f54bc1c01003d45204368dea3439efe36fa011a544c2aeb4038aa01061d1189a3ed5f91e72a928a0411267594d4020046e8ca427a512ed5b51417b5d209800ada495ba55cabd2bb65e 0x214b2e08820343b5efa8ceeaa562242965c110406fc0a1dac010ceee00b8653e530004dd713d73f966cacf182a70b5b177d920e3bf9283be865ece6a50070519d46e53ddc02f791568f60be98a036a926ed91b8d01bc1051a946851a54665719df3d7a8056f20a3b5b29ac94ae32824462688b1ca28e76f5ea015bc82ca6b252 0xf916e759686a04c02ab308f916e759686a322f301b33141f12128088066d2790e0a37aad7e61f48daa007838efe4bf7a9a6735280197a0efa33a8dca49baae875484a1276452c052ca101a6cbc993849e828a917f15fbd4f285026b5120e0020101c1468758fc05630102a0d443500bd035d1cfdec15429987afc8ab85321021) (l 0x506b81017728a631a60139813b8631680efa015a36a98bfe9d7ca1400a4c48a9e0284368056b59e9fa4cd205bebd402b593cc80cda753b209800cd119d3ca1474171a98bfa3a930b65475b4c22049e40079efe135a33baa97bd2c4a3e98136815964157ae3ce94281741f95f28e6ef5eb9100a78402b593fc541559841b3744c 0x1400734b3087d1b946a500afcc055a07bd044a517c9555971295ebdc506a04da041be9fe2a4900adc90741335e4ad90ebd4280f06d7cb7128e6efa6050d9d802b593fc5557545aa12a2ac8a52cb600203432ee95093d13152283368e0a8dbe8ea4c10a667f7a871e860e801f39a887f9a9840186096dcc89701598117409b428 0x4db4b4000c1531cfdd6f751b156a7158dbb17f3510c745553c155020d176d16fdfe141235a8dca003f55c150f816836a83095000fb29cc4e50ab010340e76a857b93060104831680f69662dba362d7492e1d4098dcc96028346db0a54030006db200acc412b65411f412501dd2cc5b346f51a946b54392a0d9f818002ecc4e51 0xacd8ca0eb009f4004a5dd0b6c26a3e0b3c5c191b4b02bb0b8fdd6aa57b94e681ed11f0ce6613fa141a0110ff9508810e8062efa2b1b896391a2905946f51d562602b7030fc972c0b839801d9144b741c367213890c7e16ccbd4da385c004e890f457eca0c041700d36a7304e3409b4b41b43428308013bfb2835e85ee0edb0a0 0x6916080eceb06149a3928eea39ab8436be0c8072c0c1cf536b6000e1f05158823134030bd902c302bb11cbdd62c0988c00041800669b57025f0c01f800236a697950ad416581b4f1285016fa8f0aaa7b9ea598a41c5493708ed3dfc1134122e5a0c2811e8e415f8185baaa0002f5e61d481d03b6826e8116966143a37a8e0a3a 0xa3a28f2a39ace0711209bb256fa50004c25a51b735b49c2007e0a1b58253049a436dee50d2aa0c956028f0246820683e68040450a5d07cd4e1348d6170540012f564aa5eb5856902504174b839aad4e0936d634883208fd227d24c50ccc247478524dc1ab41b51cdd2cc745b2152e00036ce7c5348009b637707284d2e1504fd 0x1128c492891ed6f84c202f410a033d8999700076f952a1780186e202d01919c0b168063fa8f0a250dc58dc38923e01659f25c5232cdc1954fbe105005b66e0b44a0b201cf433c1d7fca59826e886001a17dbfe28241d51f144f74dbf80ebbc446dedbb296ccd947827e8163a0f41b008352e1b777fcb7f282fe975ffea3aa8e4 0x13890c8643f1dc69abf9209c4c8140c04400f61421c078d114d1dfd143d07dd01bd7d14141285b37c505a637260d958000f44801a6a7a9f3559016780ff20e9ca19ac0241eb4191ac42cba01833f542c659cc0017ca8dced6281ea3a9af3a083d1fd554f109176816e9666e3c04ec34f431f414b430f400767308bd1488600ba) (l 0x42452096532091f55f643eaa79462dd52ae10e602db770bf14dd78d31695ba83cee0e801342352cc73c514046eac6e9c6e8d7c1b44faa1e01b002094f565413ad03fd405030dcf816b81658dcd9f2482eef84dc6d13ea87806c372ecb8007a62fa7a80d372a05e84eb40ffc216c729b7efb8a80debd6b2c7c6193997201f7672 0xdf8ddd86cf80b70825016d8724c2037d0016c2149d00d58a61096dc2977013144a3432c2a7476340c7421f49221804e84ca510b0dc8cb301ad088fea0b8c0b7c00db692e08a0f7a6edcd5f80468fcb9426c01aeca5bacb6184a37667ad0005597b2802ecd4aa16b85059d166d440f6a2090558065980c6e0c802155a3910c01f 0x3022f48c770b5bc941f3416348a5211403d860000bc56f25008126bb8d317929087dd22c0cc03f60b6d541857894a00eee850e908a41a912b2c33455004207813880e34364326f205378e09bf655078d23ba104b361d65b0c2575c078073b91a86405c64207426a17c3786541c123b3a0afa218056900afb21f5556a00fb940d 0xeb06451c8c2d34b33984be847ea24430276023a1bfa91719d52598f06ba42e50d3d21d400027f618a26230000002f8a08831e810ea25e6f5d58a9bd3605a528de796944722c29c8c04eeaac5d306f2c846cd1585a79904107d8466831ede8a42a916a89790841b6c1669bee833c1d0a4059d00fc2df412147a16a9672ca90caf 0x407062cd24c46e94bc7a0a14da257a3eda44ae60f3d5e342ffa263b0508810ba47a912a95237de80b7b51beb3ec8df384b4f2ab70a6f8c3e31054e85504626800cb4a0b5bb52b481e0b1203fd27107290ad86c9f846f7c214f502eb02e70a72806cac9410345c352a41923cc0303fc000a768c509d9bdb007ed84a0c7a3924bc 0xcd52000268ba40f0681fe88433742834ee5585c684caa30000146bc693b43a3a07fa2114dcaaf96221141b3e0522a0fde8986855e8426848e9efe117b64a92aa4728248d82d02000c51800009f71a01f68966888450115a4a291aa49a920a0712d42d023f42275142a8ea8472d802f1e8aa68863b44c764a11021f491522d6ec 0x7fc598f4e82401f403f6cb508dd9c16630dd4373482482926a003a011eb1b2bb508009005b710394a91742800069de9007fb95626fa171a01048c5ebeb5da978ba1405b41a745b5f5572ac4df480b42e34000603cc12361bf5f5540b747e344b7444228367c00f0b8d1101914dcaaf963f1bef2898027c0a0440534265c406f 0x801c89e36afcd30c41606536db546b058d380ee695720b0329b0c14140bccdc3c26e8aaa78f4f656ef51fcd0b0d241539f24545c764c4c0443184ca8dce81a28193d0aed08c8e3493525549758600bbd6d00cf40cb49252454e018dff80c370c16080b009bfb382a0c22e1bf70c8e8216a60809f0e13bebe0501b6131a2d2624)) (n (l 0xa1428653412b560fda4e2a25e0d3a196276c2c742c284817d9154ea02f36fd5b2949b50add7a807286160a69905fe94681c3430f49852494995f6170d4015a5c2c235000f34dc56580580f17b2afcacd0ac07e342534317734130cc051a194db7170c40bdcf53140c5efb2a32ec7fb42b349e0056be6702cf5005982b34177a1 0x6fc5bb5480341bf41ab5a650c03c58429c17220e0960f1a312b660bba85efe65067d076d0c6d2555c1708c2cb49d54e7d931301108f34c6059e86468669e5259497524d41838e098e078eaf183602ec7a2c28181afc5c717b63a82856ace354f004c802b41bf42cf77752514e870098819502ff24a81c36c55bd570e48170907 0x5402f47ff44241241d08ea3506fd0b7d265498526d425740f7482079a750520eda502988109e068b0cad27d6182ac83c4ed20c1dc25431f49d53c0707d662ff2a413a417a475beea804bc087680768086875e9c1b05877558caa1256981a4552a6860f0188062d0882ee83c6c3005e676906068636aa5fc728f47505e3dd5bcd 0x4e11807b6fe6f8278ec007f63af0f4aa00a004019c6e740d1454ca175a1134ac445527d4a3528549b527970d44f06cb6dc420be2a8cf6944a07dbe2284e86bf49d5979df025b6da4302910a5e804f7c2a29a915844cd0baf921265918079a0585092b4067d0480cb3c611de547a5eca0d9a0c5a0fba19e4d7e25285178212dc8 0xc42fb5a3552a2449528d49f528977c5f8af53105c395baca21d42c1050e83f6b2502532940a113c852810df6868e942a113c75ea8379a1a1a50282c6d2c016df9813a040ddf54a278cb9a1584dca141a1a3b882bf9be09e3b0f19571537282068100080c68270d44f06c746cf6115f19422475cb019fd3a1c74f47b7416f474f 0x2894a1529144c118bc2055a55284eeb98bb277c05fd289ef3637680c2c818041137ca51c2dca146bf6d85f104700bbad01c2766c288ad76714951d6301ac9d0ab0aa8ffef94a2602205ee0ffa09069d084d088c2e80d6db0a0b3b842da02380e7a4aacd9b192281a741f741ff421355aece1409495d500a004103c34f46e70c8 0x416464c230011b0db85428f663135438b683041d54946a532958ab10cbc95470b6e05388604004213f6d6e7470fdf5a9c3b012680ce70dc071c70cc70bc336ce1594fff18173acf0d402020cdf6d4687d6aa98166e6064c4c0442ad42f710b89040baae1880046b3622502ddab15c2866cb3f02ad0483eea644b524ad2954aa5 0xe7e1949808a687dba0d7227a824a652bd4ac5c490858660731141ba18d79c5061e38ae22d384b2a2c483300dd3759019e630b1d7201c5326ebc35001f2e0a0815f56e00de713dfaaec8b922828389689804fa17dad1388e7b10a090dd831682befeabe12ec8a157a03fa0a182373a17da8a0a954e7c030287980029142f79a09) (l 0x938059d401f5942b0005bd1b5d25dd5b8010aa529d4485acbde15403170576df2867dce6bc1695091a6a974388093a162d80de540ac287dea3f10e078a14ba285a419a155a1b7a070375e001612400feea717dda01898e2db631537120827584138fd16fb5c99496f40203fe8866a25a0140f544850f17ef501bc3a400039346 0x898119a174223036da922e9451207d158816090a0d750ef121831b308889f10e3380f7045e2891c631d0a68744a099be4ab00770fd27bd658ca94f85c5b83e8bfe6aa0a9d1520ac97f40ad8140081f3a107a2180ce0003a346e70c8a6b41823eb645259a95ca582958ac21204f62067df1d403fdd6f857f2d6cb113e2152a07f 0x41a37c8500831f0f800dc2d3b479833e82ee815886b6ca847bc2a8ca94020c7ce160cfa0bba3e03a4876e7382b8a855285fe0ea92fef30044603d248fa9402eb472c02ad3587827610dcbad464938271a4e1dc389e7c01af57f423288ea05719806130505010a18861d29ccaa51a1c4ac129ba38d6611113e23f6bfb5ca955df 0x3835c516b421919c6f01804ed0c5510015fe8a50a224dc9573350aad147d211d0e0d05ed878451a0987cbfb28667981400085037b49274231b9f8b5260233a21d062a28c4d3008246b84ad56f8db06e0267620d4541a1c0067d05dd12b381a8ac0403009ba207d87bea8504e03f10e03aa4bfa28da373a421a15da1bfa7c2ca9 0xcbe045edf683750e1552f05adb8caf538e6eb541ab57e43c74d02fe831e878a1ca83c2d1698abf098b7ad50e140a2dc103c3d518ee9508ad05fde902afaa97826f2fc2894feb7e2d3140afd05b2a202d0174a845682c0e140a06ca012e3019dce54600043a0c5551c86fe9a73301275d2092b94780336e48eb874003743a5079 0x5be9fe143243da007dbca191a0232b57cd0fd9fce20a804d3109444304cda0c3b76022c2962a1aa06cd938740e3d818fd4d404343d50646389822fa60d7a0cba05ec3b538ee051db2947ff4020562bda3a1b9428566856e8a568deeeb5a0ae1c7a0999811ccc43a0c575249a61904bd7c964a57a960a0f35257551c0bed1d894 0x6aa5ba856ae71346804280000a726a5109836e39d2855e843e8b6a377848203da7d40202ae872e814a127a192968b58a806ad505026a8e803cd05919906e80803bd9f00c9dcb00c74ac4018c83e3bec288ae8f9e92a6aa8193d2c54ba52cd4b058bfc7b747c34125ca964aa32358c007b747cb414b43c508110068576824220a 0x2885e0ba310cd0ac009f4547486f42e7413bd69d24cc163432d8442434324f20096aa5f296ca5e2968a721c007bfea848e554a26865d1886680afd21ad0b8d0082bed06255b4d61e5a121a11fa5b2976a2078440e06e94040b0921a732c00f4e41bb41c7f03130cdb89042dbe315c0016e7cb8fa98c6780000a00499b4125929) (l 0x58d0d06782b3a1a3ac3f986a2b3a7c044d148d8902bbaa1af284f00d34257456f514182a5faab8fc948874724065a5801978646980d3d7a84f0be52e140e02be806b33c0381ba3926d69e43c616aac338d054c7c2188909f0c42b840c247446b49a743a45eae04819582f357846aabc29c8f6d0b3f024076a51ae594e45b875 0x403435eab7f3c463ea10db7a0980f40a1d820753b801cc2d0263033f1e68503c34c45077deb80f0786dab923786c6ad016033b04de884a7539c51e98cafec89a34bc688a05da2b1a179b9181405fd4281dfa6997caf728d8227d2f55181329fc7980417d1180d0239d159d2e5587f7e8069d7827e8af0c8403ec19b8199bcc02 0x3a840ea01c9f83176b0a2396953cbd4bc0196b8af3805ac7a05eee3aae5aee10c58665e00cb403726cdd2143076e251a36582ea570a038ea2e040d2d95adf0aa9f80238af027f4238625f479d460000a214112d1b9c32139a137a1e9a60a80ce1e7a10b82ee9c4d2612e269fe03474e00c07a00e494a2d6f50ea1340ecd3156d 0x21a373850e8506a643e74c65085c0221489628e4d802475a4d5a01ba1f1b7da9c9711c6844974942568472fa54b9060c303960d4c198cb3d04d1f45238d38986a069b6aa0cdf0a111a017a2bba2d5a487afe200044db0f08e7413073d009d58dfe4e0069e9f8eea038840024ba4a16c6ad0c42bc09fd048f4c755b30bdd57805 0xe07fa49098d08939e85269340c07a00ff7e148fb74d50c0d22bd0c6db9d70ac2c5d48e5380e3a8b81660b992dfabe008e2bca8c22fc28242934f40e49a1ca33f0a194f911e68468879c9f110a359a181d40d8880131b6f25dd686620bac2535030a4d0aad0cdb40a7d2c81c7a097a09fa07fa073aa9823eb8ae195a1f1a22fa2 0x3c80f8cb86319e024ec6679f243327918ca01bcbe8e57aaac3a40006e73956107c44b40434d28927ad0a2d45066299ca64a8d1e257a49baa542382bf2a4d08f74c85039db555faa11ba2c5a2dfafe27f93801a7a7e3ba80e2104a16c6af15a1880a4d188f4c895b30c2d57805da840ea01c9f80d5d6d038f413f4a22a79a2b8a 0x9b0e5db0836014741075530b0fcacd0ac032f7145770964cd0640f8311031ead05604f010746c0607b837393c049d06b64b501c389e41a37c263598c4f9a928686a0449b50c45e01a9892074aaac30f7e940e4fcb096b01075530b0fcacd0ac032f412749e25a81ad80e1c4f20d1be131acc627cd49434350224db3a2c3049 0x4bb84b2669fe0c44eca22ad7e956811ae9effe509e020e9659a12cb154081fa5885118eb0fe3401075d940a3a462e26a6e1156872e83472b840c2c7428b42e2d5e1800672488a0d053394cc503fc745f4050d26530457048dab57bf4005d248d012d30934682619806000040043414c65325441f0ccd0dcd0fdd9f80d5c072da) (l 0x14da157a025a2e7a2e5a2e3bc4292568bb6a728f02b43117f28536800e91e691f680c26dd010dbfd7164479b6f27e94724ba4a12b42955feaa9697248d06be62029b402083a5909ad090d0abd2597a2cf410c0c009880019ed20080fbd265d08cc95085c128503eb4c2a32e7409fa455a46bbe509e020e9cb3119e92068086de 0xcc083c1a1c9a6b2d280803e0126b4795021b3c8b124731de33c81cc32b3e65290868cbb397e760a0af0b33d7c624081af821f7e758718d10c1885711a18806ce82ca7d4c9532d4c8539760cd00c6f8c396ecd1702444ba10eae99ea65a94cb174005a8c1a06e8a5324f806cc0cdc0ccc2efa65fdfea083a2d1a135aaf02434a2 0xc0ada67022ae40671a3c2b344d74d25085d143e5e23d2924da53414d853454d353595b6024b35c059d399e3a548ca994163510d80fe3fba403a029a11b938e8ffe9ccb04ee6ca8486bb0bf0304090d5f90fe6b0fe3733848c9382bbaae2347a840ca0b4d35220d505594b1436056d00c100429aa2069d873682006c635d54600 0x8f839aec3d036700d32358000280f0357457f66806c6ab050d07a89e187d92944809a028b6e81439a6db8ec015377b587a01d42ffc616b8aa421a0742aa901670367235944b1840f02676680afe86c684fec68f50c185dead5f53a82ce115945921602e80a46fa0013c5ae2f8cc098920011103576343105abc0ffccb074d715 0x60e114e6fad67e4cbd7405237d08fd1f9d053d8705d2c69ae2861e1b5a398cc160060dacdb29637c08ed3f8061b0708ae5ab0e48548671602e80a087a46fa0013c4411bae2e1080837c667ab8116e0008883bda1abb1a1882d5e445a07faa60d751a9d58376b8ae20fd4ea109a512aa90d0c619ea810ea809374736c0b083ae2 0x80e2a0492127150244e00dbb8106406be29108d0430780c4207e522207aafadcf41c3ab5786aeab02787d26c161a39de39d6da8a10123b0dd10d8a987e062739d6d3c22882c86203bf7305057d063d4300b7a097aa9870eabbf51a81fe30da3429b5e4072019075c51f00dbc00035755807a89e36c06d66f8a106e04769ce33 0x32bdfbea6b890215452a76888ed1a4033cc0200c8d005bd059d0efd40d6af8883bdaac3ca07a89e586aa66d43f14b0620dcd6d3c2113e84c0efdcc1479b418f416f412f553577c0400450c41f69b4343c802feeb8a3e01b795813cd88fcac283631a025e829eabbe0188416759232020022728c048235a0dba67ba78b5c50dad 0x209099e1825e9a4ae2bd8601143172d284d00ffc164a154d70e7da94798080030320b3b862223d0198ea8f46b2417b8f7f39ee39e648179984879349af47a3422b96447aa0ab296286c0033c20f46877e831e82dea37e1029402d6e286c0a0a3f0033c22d01e8d0efd3dfd5b5fe2c3a818103a3435f51034ec3a7485f410036) (l 0x1a60e3a3ea98441f42214fa139a1b7ac1c46126c29acb38144660a1a1a001ce1aaa0f1d55bbabb4a91ad2a25b000fea73809ac6a29a2a3a0e83816b416f468027c3315c2b356afbcc7fb45c35fc0e8919f80ec5e601030ee0b9a0b3a2bfa2e9aa1a0f513c3a061b875a2d57b8a73fc07a3ad008e965bf405ad3ddefa2fe824b4 0x9b024b5fb4745cb47ba6a1e634859061e1aa092d939623795768ad2a46b8a08da001ce01fe117ad9843ef87862d9c0284735c5578840038c23a2602d6cd80ddd53a9d0f700b85a81669446d9c0284735c55780b1080240addc799615fa6aab8ae5a27380f000700bae2e6cf48ed0e8590a7be97bc5b844ba037818077d103e66 0x9a0a832e86088f440347d374351ab623fa0030e51901a7ae70df557bc0ff00844ee1cb67153029e008e6bcaaf0e918321103fc0c4cc02b6073d3a3e4cc42344a3792cd65379440f04854e84f686ee98860e32163a3fac84e2215a213a213754d75bb93b422fdfd973d543009faa986aa4e0496f0ab6227e3b4569a1aeb8a746d 0x54d426d4060e0396d427d52caf9be1ea668ba329d3f144dc9d40280f5a5020b6d10ad0b9d0f5dccc30b4de53614d953f8782c41d3b117f381da2bcab948e00756a9e48e9b94262c8121d33582b621ca47f021750c1e09c1fbaa27b510ed15a1d2f11c3a56ae16159f8be141bd820014b4768121d2700935f0aa12c2b3f0972c7 0x2003510d833a502dd124d3a8ed31a5a8441203c6ca406fed3d5444902684d60cb960870341576da07cee6658a22ad0c6d03fc4b77395e6002ec9f2f4c26742637c3268750c0f1a6fa98ae3d9ae2ba9a823b4321c9ab56175a211a3c4374e253714da538d421710fd24a642db4845a4d04dd50add0a3d108259880bcd0f8d064d 0x342e742ff441f4c306fe231d06e6d3d42258a1fbd22ad044dbcd006da07ce832eaa6e2b80800959a934ac940327d02544118edfc11bd027e50809ed9c284568404f90b9e0901e34ea5a66208c395fc5104d01970f7d7a89f2080091b01345119ea8926800c4d46406c69c8aaf7bd487b37330c6d73d01fe147a1c5a61fe4269e 0x1ea43f7a213a455ab56175a18db456819d5f66c480031a4f3a6604066c46d7c4a52a7694a3fb51fdd06065856acd114ead8eff2491288eabb3614ab645f482fedda229b68bffe5ff148a34f0031e80c0b7d07dcea9b154e70ccf4e51b694253d67e01bd90c1e00198f08a3441747e774653a9e601dd2589a9c8aaf79885abc29 0x1edf498baff547400cf49ff2f10a78018f4cdfc4d403e931a5fea8dc09891a09cdf0cc570096b2e60131a75ac0abb7d2ff571352997a4081d0298ca7f16328a3f4eb382ff177d18bdc4945f342bb429342ff468f58b3ac60bad187d186d185d20cd18ad048d089f48aeceaf19502ff4340b8dc3967aba11441d3e1efaf50c203) (l 0xf966281b4d623fa17ba62b94b685ca74ac5fe452824a479a1938d4e6509bd0d9590eb78285cb8090001bfa0d5a7128186bf4b2c3f6bd757cd4e4219062ece4ca80b3c6ea82bef98308e80591991ce808219db614a0354857d2460026833690ee9cca6fa9b8a6f298ae0e0c01141d21bd21cd21fd04d46b2722a8c98246821ad2 0x453b1e689c1878ec5b7adf541c20d8761c142ce42700c6c8b6c3602d316c120139b4ea7cd564d85436105850b3509c389ea878b268a2ea0be760c1aba0fbbc429c01f8870e7524bc37d9d7f091ef623af66e11d77300c450656826a0010006d685a68a2e8c7b70fc4c340ef3ae6179d089c4a0cb866b183f6875e85aa21d0607 0x8943260b76835e84ce833b04850df44107a2520a76cbcb016b80bf5f24767cfefdf03b369b8107a5f09c3b8713cf2ce75381465f0300b0031cdd1eb7e91d9716c121882d3a9f347c0737761503bc121aa8000a9418ba140fc4381c1a48fa357a1cba73a8ddfc428641f99c2850a4e36153b26ac810a0c3fd309cd840122d3570 0x952261061e47da21d06d979998ae010cc0303fc305142da6b121d0bfd34c2034e358bff23116d04918a598a41453954273652f285b00894ed98ed7800062b5c59a98fa86069dab385e39ba4127b5055a2022d68304d44574d307fd39160a026b196065afdad8553870000f3a350e0d16ed4516fa3b4e82937003eca9da303c16 0x3883941b2180dc290f00c1d09bd089421719362ffa21861fe42b48e094ee396373b8609bc1e774090d09ddb950729f841b217fd3b7e180d00de8305847da62be40a1106dd090d070e9a8122860e9dbb208070e090dce943204aae50edbb6b53a54e4554bf5d51add000a2205ce05d608d72806c09ed1cedc4172050c1d0c91e6 0x742ee0a2324550894b3298d1c804ee9b114773d3709857d0472b8d0f0c1d626058bb2ab80ba06540cc68b612c2f75fe407ff9446b110d035d0000f3a65c8543af438745c34a318cc30088629d06245a0aa91fe966310c0d2354eb539947804dea4eb0a4003a55c81438b45c3468b720509541b7792cee5b5ad0571a547804ee9 0x50f0ca8351b9d02d748f48c23bc6761081fd40e5c0e4db92a25e1b03ff8700d5bd0163ccb0c3e1a5b492169e0a74298aea9b8ae199d2a73281fe8a012535a297a5992430b4224829dca762ab83bbe0dd04f6838f0446b484580e2d7d0eed80d771b4775cd17be8f00111b3715e7a8570b578480d879676a87fe06016120e9caa 0x51686c292d07367e92888b20d00912ecb535037d50103be98afb928f8106d072e0019503af5fe4ac09e6f0f116b04e770241e25e0143aa96d52968e695b06f0850c4356524dd1b1d0ebd0000d7d9007ac1cf8a4b428b708417a3bfe3bf6dc941df4efb8ef9944477bc0225d90428ef58ef3845f00be42c6811c81cdae34a227f) (l 0xa100c2f9403607fe0e7d101e14163a0a3a3a7b8fa862e86668649f1479bc4898551861e237a199a610ba7529cea74adc42276f28b28af1ad3e5e2b7250f0d3c06d698da1476fa022747c27c40d6af0098ae8bec9e79b97d61ddaac1435e51cf5a9832f160f083927dd082ef88061d071d139d00aa6aef8061221a1e432e038e8 0xee50edd7a9b1b88b784e0297dd2143a37735000010b3d0f2d30c120012a41cfa9a04604cb17f844686601928a691888f6864f253b14ed5238784c783d912be2805f9e25518636ef0f116b04ef402a98626851e86ceb8416ad0a840a3a4d3995de0529babaee0a0003e40b0c1fa0a3d0a0d9b0782c1f27c11e0713680fb9d63fa 0xe8c5683a34a0866b467b40304015f4414af38adf75e03c403c68a0698be151a137a1cab9514ca044281a0afa315a0e8c785c335a01baa759924e864e92ea243b91a102ccf053bd478052e938918d94c815b608782a20ac31c1a8446f32a0f323ee95189069deafb24e9dd02404eb60a84ca183a19ba39a8d08004b33888fe884 0xc033d3c5608d2f0072d3ed6727d0a789caa7ed2b1253c461a369922c00d2c07ed70aca17c011c57819fb6a2fe644a0d0c17ecf0fb0b57a019fa9304333443c50b41d38245e83c366c5db307811ee951891e9e2a62b8042e343df4c304865080062120865e964b3265492f5227bae4eafe2199d1e0151a4e20e57a6a53210502b 0x376805d6810fd3fd4d6115900bce0487fd1e370f01b6d271390f752a50089f1f5a8e3ee4c4516da9f00913f652ba0c8d216529b2b00735f550803607fea22086d58c93f4fd55adc03d020c0283142e9e330f3e8f2e80808aa4563453b4203472b6281e60003e34f17875b4fb53e962ff0cd62193d94fc53e54a946b2720f26f1 0x82aab0411543481af984094a0202b8a2a00a4f0ff5830b2190153e890c994727472b414040e83af094811e72807961e3f1acc751a48f1d81d589c10c9dc389fe985be8d7b1a5d0edd315ee64105b0022d81209d5fdaa041c9d831cb012416153a1b0f232476343ff1cdd8a0293dd51cf08e24a314014f853f971c5af04a01ae8 0x66d49952b548d71f54ad728248a9529e4489790244a1b120520b4714b823ea1211d54cd23aa3c11b5076645d42d351950108c2df445141c991350888b285b6a2aa041145c6950f544945c222b41a20a0010f5028872f2690e5240892f94441564220b9310f5230872a28429628214a9410b5bcd5015c35503540150154015fe4 0x1a7d8bfc030394f2433bf129ed09541253c9e5154f2594059a09faa90b0814050309fa83c4f94f23939507764e553954e154054fd54740edc53a107d4f967c278a17fa9aad069a2856ea66a0e2c97ac1e92e552125aa790c96296e6a6aad9a58be9a56a98a4c5529576096282c724aa07cc96aa8cbcc07a827b72e5263d262d2) (l 0x1292a487e2cc71284a91bf2c50953673cae3598fa4490a73863c872c01dc389e2d61dbb7907d42400cdc14709b92a04f994857406b485b4f29814066e818aee006b41dfb0c22c075ebad670f4c0c026a22a86a62be2c7d163881dd91601ab9c082c0c06c1ab0ffdee1126a98aa4a801e37fa33ba3e3a1dfa08aa39e05ab44095 0x6fd5c906839d00f748536ef4a22d46860016e90cea74bc806e2427a235a347d4abf8a5889b08d748e3452796d8fa3a101db63a81d5840f7214da29cd243fff3801bf6052d629700d407de4088ac1405e69c40eb4813485b7f3d1ecf87d331bb89f257c26e49589eadb52b18a5017902388ae6fe7a2b10ecdce12931e43900b7d 0xb7e814a21bd04034031343535821e637e8c7508568d7b315d5c3f8d0e700254f4722b609e739e5c5ff5eb302417aae33a684295610fcdacd240950ffd63f93ddc139921dd011443910b148af46bb432310655c803c302b6da68391206560a9712a113b642af008d069e9e402185a062a24f2fb321a3a5b3a475a479a5e5a9fa0 0xfe80ca011fad0f8d0cc122902d401520953e85ca0da810a119664afbd4818b5038f2a4a487a2c34554686017eeff6a067a5ada43fb792359b0a9cbbe1790b3257b023cde6ca742a8b107e743df46bf567f0cc0355a801e16a884720d2db8a56042b402189a08ab5021fd649e6b6bc10ad4c869e8626fa80354f33969f089d2c 0xb69e431b7e25458d20135ff140d3488741053cee61ff2045800f589d063686b6ebc54b643577d403bf264c5708bdbd0fd24a43408774105e430863686b6c95a24f38a23ce6551490f1d7d3d1f1358da4604cabc13f89b8082820009431b4e3f0ae707d014a0a3f020e9cae2bd0fd22b59c0e235645ba1ff8d86bdc3ddc00f689 0x54124da3d06072dc4d8435f44375de479fcdcfef6b6927215f89e84487a1afa20ba1faa8f14b6c08d5078e5cec4d3fc90b6917efdaa10bc85f85bd2826a451a091a257a455a255a453ae908bb752447a247a239a265a457a0107162b50320f5d90db8034d221d6cfa8105204b2f1e4b3f9e7b63e9826a48d1500e3b1ce07a387 0x5a72f0ea01e09166825e88ce89a6916e897e91768641f53d2e3d26779087e804f47ad3561107d9b01fa07967599320859da005e9245a29d64688e378279922e80669802a431a23da269a45ba463a07f864691168916818b2aea6af9e8b237fc6282412b446344cf44b748b34220f2ee49b47a1c0e7b91b4895e9156ba422fd07 0x386af400ffc1448344db401f4f519565357dc67999ff2fe4a3ffb518061fba0ddc7a7d9623d364676198041e784bb44c344bf413348b748bf48bb46134617442465a1029566866a195a221aef2e2171a58ba0481eb8ca48942550995085b4cd8108d0fd3ac0f93e0b244473bc93cc91b432534c025218d232d03fc88f448f604)) (n (l 0x49ac51516f6844aaf293ee731628d6c37f41f7425b4215248d2f7d2dadc997c405542d2aea32b9ec32aea01786ca110cb00073d28ad256d0492e6805d258a20336197bdd1d22672558d23d7e0414f5d92352b569ebc429babc729eb77f480c18f5982870fadb5d504f578175e3940cdd9e832b438f4f55943dd00cd9294e90f5 0x6f4b734863773e12d89fa3d96007e004ffa07a6197cb6400816f7a3b9665502170ecacf89488c83e433f4d6115900bce727a2a16654024e1c4f21cd1fd3e5527b1d390bdf4863426b7c3b96654b6125f1c0e140081e9b2140428cbe9cb9f8f6164cc570e2d74825e30dfd239d238d473ee212a83aa565a5f5b17fc648b741251 0x6a07a822aa90e409ebeb47b9ca622155e03dc629171c0e11528429aff9c515115bc603ac44863435b435745c3413503d5235a8aa4391a97c9edf1edb5244870ca8108a74b8748ab41464c83877a2147a810b876567c4a4464033f4d61ed779c2011ed374428f4f678024e1c4f055e0d0de6d487353971fd3e55219fa135b3901 0x50206d020b9e97443d1ef70cbfecab083de6969123221381f8e27a37b0e14e4f77829f5b85d72cb4031454b49e4ac28c1ee1fa72ff12f94bf50a1d0a2d3bd45a7407501940e77037c93005d4ac5051471f44302962ff003c8a540942071c84069eeb04be00a810a310e1642bc3d16657ce28a88ac0750d0d88827690c6915682 0x8ccb5168243885c110b968556fb2a9820d3d4e5d6e081feca85568e2af7a2f540670154997456343b40a2c64283ca2133dd92c587420405ec67d88c68896ce6f905d41459888605280cb17f80ea155a5eafb2a7bec7bf85169a8678125a02a80ea21bb39e06f9025712431a0aa8ac6cc6059a25ed0e2beadfb96cc888e6cca53 0x26a27a959a90456c20ca8900e3dac88def10a457a531a459a0a1c41f0704f6d6cfa80eccb12816f7f295873034779d5298d1a1446f438f48ef56b721ed0e3d118dc991f030cbe1c9af900a39f810e9427507d48bf41458bfc1304e30c81be291481e341eb82ab44636267b2a1b9aa5791ea04ab04055218d04945634bc53dfeb 0x909f0f1d5fd4a009f0b046ef24721acaab6a0ff83c3286b950007fa49197c6000a3350230d17cd4d8d4a2e4d549d1c8919078ec3212a8b1039743934adf4f77227d5897feaa48f748fb413990856bc506d411508f25b75782a05e52ce4500437a8eec0a5ec966a55289de897e90446f776558540cf025434b642435a459a08a8 0xe51c2d07541352c9848a340f58508c22d0afa830ef1117dd8fd0a1afae433a03ca7c5cb22ac4e43db1700c50354c22bea30380aa0e2824a0baa46019846924b2517207c4c6f38136b700d4d909c800846ef24026d549a1256d460fe8f241e5046e9ccbc1d15b03ca909cc0d4d079cba59629269cbae4b9f54001fe92401f048e) (l 0x9d46c745a3444f50321545f745fb7c86dc815b860f0603407c11887d5163d085415554c3a7444f40b56782b5be5ae8615db81974390209a1d3a1d1a081aa9944d0d886685602b5a58ba2c7a3e2ad0ab32abca7e7819f593ddc12615a0f2828a591a3c03349842070654222908d4e439f56204ab2613fa4a5a611aa92e3d01d40 0x2355151746817e441a10282aa1b3bc1320157a047ce43a3452742a444a07b654852a05be22b040082608461a34036743a742af58228a8ba340bf4811106ab8309dce861449c5d348c4483af1873e83ca575a00f8756828b293ddc02465a605ac1240dc0c7c502140d5195d0601e28b90c3c406cedb40607c6c3202150995c5f1 0x7a83ea712fbdfc97fe855eb261b3aa90995a8175691a686ce840a3fa220d3e4e57945ff0a2d29111e81ef93f4043d793e465795b8f5b0642721d1beb08945223200808c346806ce874eb26456c13ce73c0095ff5eb00150115c21e79106ab8ce81cfa0f2ad5e152bc83db2a4f49528235230d2155e60f7d9123e3eff06127fc 0xc32112830a4908c1f5d85450f480517fd54fc86301a03e22a0fea0f5c7cdc2cbb0108d43d4b4291de8f6d61525ddc5f0ebd008c40f53ddc10508141651c824f27ccc0f8d5b1421f2f1f2b074efd6a2d3a1da2c834318798a161a34318164c801dac41275ab1e06283fe8b26c6862161128d5abc473447f7325167db8143af662 0xa0e012524e6ca0ca828081d22541d50794d8535d5638bfdc674354c33423f45a34fa396b524bca1b423b40291238d0a948d34100d0225667d6076e9eee12286ee81ca61ba51031441f125d3e8607c66b8151a13ad6cfa87cfcb12aa9e0e0da10ecdc607ceca9fd24995f8824a232950e951e8e3e922e819e46da0ea805c20904 0x9ab04324bfab1088cde82466f402157a5f7bf510a571dc877e802a24aecabf503c342af4fa9823f4295c4193837b4ac4b2a8c1fe91d542b51cad02e65a1441f719c25500e84a974a9b412125a115084aa0a00152a4d2a1d00848e825324efa080681f4f1f4b3a882c758217f6a3480af5711a322c8250ecd22143734895b083c 0x65094d096d58d7e602ad007681d5e5d43375567c8a57af71c32894e891e9f57050a662830a0ba80ea249b36252ed801c6a2034c95744750694125c4b3014b311ed2c5dc907400f50cddb20165a140b8f7c15f914b4372364b059417502f6095b81930428142ee40cf1d8d588046735725367c00f10c1201bc5fe0da8d46936a8 0x9d0486db0cf80f1dcca923e8d1e10281ea171ac987b6f52a5f3a46ba49da485a285a277a2a3a495ae9093751cf00cd4065d14ad249d00d4325048a411f848f7a8502143f455adb0076e039d34c1d505141b504d48d3495744eb45434f324dd009431547f6fc2066d149d248d249d00824222164b0447b41a521948a766337d4d) (l 0x137d152d24bd0c80442291cb85b2125b9f3285b9ea943df73e3ac03bd07d41d5236d04c2675b219107c2312fd00808a19a957e8a5e9256921e8a1e89e68a96925e844639f0fad87a703cdafd071ee7c091dca12d832055da2ef81e6db007ce398e3a5315b0ca10546aa4bc05f3a2c7c3c24ed08803fb17c1048ee4a80c5128dc 0x42a0c2898e82784a094db3d01ea257b93a093d02540f797651ebca7411a8d1e092b62a017484a1a5f9a29ba007874692168a16f58a09238d13ed138d154d153d09bd24dd24cd2b1d251d108c452e920816b36049b43f4eb008526d14e80d34d30814175079416514bd24ad237d258d13dd153d24cd3cc9437ab50e7d241d141d 0xd0fbdccd0a132bc928819ef91a3c12637a29da8e2844c3090c82fb0583ed689df94519cd1ab7d5293ebd12c81cb360fb384af5d608cac561f208d4fb1bf95150d25cd04dd2f6d31dd81d1a7896102842a7d7cb9aa95e0caa41b0b1d1a500be4724178825d25104cd131040a60a992a6028a8ea32a0178b84920f2cbbabac29d0 0x18260a2e07ae876eabbe28da277a2f5b9562a1a0c010581079a0f56b2885fe023c383a59893ef7c1e8723d05170d748260463402a987ee8dca0c2e48045d5685e3fb50e5dc8c1f5081407564cc57979df12647dbdbe15a18fefa0a2e1bfda8b8e898118d0bbd1bd5530fdd2d9d07d4bb342ef593315c01f13bd17adbcd5030fe 0xdcce0b8842ff7681bdbef0b04112804095134d64c24504a3ca2938c64c4b4307427b4d3110bcd2e8d00f56aa987eea06c987dee664ca8380856b74f517a58b9cea0be68a96cbcef98b20f124c80cfb63568542310b57fa0ad9ae8aa57ae8b103f64cc890ecea2a61e2f8945c355ef06063fbfda82bf0a968302a118fe91cead4 0xbef1da77cdf1e9a92ca2e7ba1aa641aeea84792aa056201a8df846a141a531bff28b8e8ba6942e91c06160f8deb955459c57bd5af5b52d5d0a0d13011285ee293a27fa2b5a2aba4c292ea691b9c022a3a34784aa1114a3ea7918c84215ff5427f71047dec7ddd1033612a83377ad5eb16d02b5d9c12ed48b6bb2c0ee01a934a7 0xca0fac0e294e845558a38f91ac910a4a2790c8e4395c9d068e8a0eb27c6287c812e12c8e552297892be9a455f412e0b925e96402297a2cda4bfad92caa5ea9f8241e78a2c915ed14c58fbf2a049211088a768b2688511f423c122b9a11ecd4c201257d5088496353219306d48844aeb51209259d00eb6ac996ae85068241c048 0x5bc3c2a1041ea6484743be1200f866ae92104d08864fc393287f985a31928904922980804485072d1580faa4592695afcc8088683ef032e9e512152e4a834f48362151c764c12e90305009a5d301268d40868e11acd813ed0fd1a62ea9f83310a047870a17287c923d95a89bf4f30a1c6cf70e656269089f7f13ce410087d6f7) (l 0x53271109d288a8eac44201315d5df715c621100810e29e594f3410c8241f742fd5e70dd642011c87ea203aeb0ad47e4de2abfc8fc79a2f084d07d66515c5fc8d648893190081cf21309e5d2195892412173944e20985c6f453201f8242348804f01f8b117eb60ad5c8a824a557801f3831b43e58aa2312a407de067d48a05328 0xf1d 0 0 0 0 0 0) z z z z) z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 64 64 (BR.at allData 1 30) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 64 128 (BR.at allData 1 952) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 192 (BR.at allData 2 821) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 256 (BR.at allData 3 694) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 320 (BR.at allData 4 588) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 384 (BR.at allData 4 951) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 64 448 (BR.at allData 5 606) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 64 512 (BR.at allData 6 548) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 64 576 (BR.at allData 7 389) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 64 640 (BR.at allData 8 389) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 64 704 (BR.at allData 9 383) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 64 768 (BR.at allData 10 371) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 64 832 (BR.at allData 11 359) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 64 896 (BR.at allData 12 359) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 64 960 (BR.at allData 14 129) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c16_ok : checkRange allData 62 1024 (BR.at allData 19 710) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c17_ok : checkRange allData 26 1086 (BR.at allData 36 699) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c18_ok : checkRange allData 36 1112 (BR.at allData 55 791) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c19_ok : checkRange allData 41 1148 (BR.at allData 71 869) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c20_ok : checkRange allData 47 1189 (BR.at allData 87 793) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c21_ok : checkRange allData 37 1236 (BR.at allData 104 425) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c22_ok : checkRange allData 34 1273 (BR.at allData 120 288) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c23_ok : checkRange allData 35 1307 (BR.at allData 137 847) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c24_ok : checkRange allData 26 1342 (BR.at allData 154 67) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c25_ok : checkRange allData 33 1368 (BR.at allData 169 883) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c26_ok : checkRange allData 24 1401 (BR.at allData 185 909) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c27_ok : checkRange allData 34 1425 (BR.at allData 201 870) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c28_ok : checkRange allData 53 1459 (BR.at allData 217 663) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c29_ok : checkRange allData 32 1512 (BR.at allData 233 413) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c30_ok : checkRange allData 32 1544 (BR.at allData 249 212) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c31_ok : checkRange allData 40 1576 (BR.at allData 265 292) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c32_ok : checkRange allData 29 1616 (BR.at allData 280 934) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c33_ok : checkRange allData 36 1645 (BR.at allData 297 356) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c34_ok : checkRange allData 46 1681 (BR.at allData 313 393) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c35_ok : checkRange allData 30 1727 (BR.at allData 329 181) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c36_ok : checkRange allData 26 1757 (BR.at allData 345 279) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c37_ok : checkRange allData 64 1783 (BR.at allData 363 282) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c38_ok : checkRange allData 59 1847 (BR.at allData 374 917) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c39_ok : checkRange allData 42 1906 (BR.at allData 391 504) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c40_ok : checkRange allData 9 1948 (BR.at allData 407 361) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 64 64 1 30 h c1_ok
  have h := step 64 128 1 952 h c2_ok
  have h := step 64 192 2 821 h c3_ok
  have h := step 64 256 3 694 h c4_ok
  have h := step 64 320 4 588 h c5_ok
  have h := step 64 384 4 951 h c6_ok
  have h := step 64 448 5 606 h c7_ok
  have h := step 64 512 6 548 h c8_ok
  have h := step 64 576 7 389 h c9_ok
  have h := step 64 640 8 389 h c10_ok
  have h := step 64 704 9 383 h c11_ok
  have h := step 64 768 10 371 h c12_ok
  have h := step 64 832 11 359 h c13_ok
  have h := step 64 896 12 359 h c14_ok
  have h := step 64 960 14 129 h c15_ok
  have h := step 62 1024 19 710 h c16_ok
  have h := step 26 1086 36 699 h c17_ok
  have h := step 36 1112 55 791 h c18_ok
  have h := step 41 1148 71 869 h c19_ok
  have h := step 47 1189 87 793 h c20_ok
  have h := step 37 1236 104 425 h c21_ok
  have h := step 34 1273 120 288 h c22_ok
  have h := step 35 1307 137 847 h c23_ok
  have h := step 26 1342 154 67 h c24_ok
  have h := step 33 1368 169 883 h c25_ok
  have h := step 24 1401 185 909 h c26_ok
  have h := step 34 1425 201 870 h c27_ok
  have h := step 53 1459 217 663 h c28_ok
  have h := step 32 1512 233 413 h c29_ok
  have h := step 32 1544 249 212 h c30_ok
  have h := step 40 1576 265 292 h c31_ok
  have h := step 29 1616 280 934 h c32_ok
  have h := step 36 1645 297 356 h c33_ok
  have h := step 46 1681 313 393 h c34_ok
  have h := step 30 1727 329 181 h c35_ok
  have h := step 26 1757 345 279 h c36_ok
  have h := step 64 1783 363 282 h c37_ok
  have h := step 59 1847 374 917 h c38_ok
  have h := step 42 1906 391 504 h c39_ok
  have h := step 9 1948 407 361 h c40_ok
  have hlast := h 1956 (by omega)
  have hzero : multiLits.get 9 1956 = 0 := by decide +kernel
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

end OMA.E107CH3R1H2

open OMA.E107CH3R1H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro g hp hno5 hno6 hj44 hj53 hy0 hy1 hy2 hy3 hy4 hy5 hy6 hy7
  exact core_false hp hno5 hno6 hj44 hj53 ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩
