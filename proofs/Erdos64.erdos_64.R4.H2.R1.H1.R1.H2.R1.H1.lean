import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1
import Mathlib
/-
# Erdős 64, girth ten

By @janusnode. The proof uses the cubic degree, vertex transitivity,
short-cycle exclusions, one decagon, and the two-edge overlap property.
The main case split is in Decagon.TenClosure.dyadic at the end.

* If an edge lies on no decagon, vertex transitivity gives such an
  edge at every vertex. The other edges form a spanning decagon factor.
* If every edge is covered but a two-edge path is missed, the missed
  turns give a perfect matching. Count decagons on the other edges.
  Multiplicity one gives a ring of decagons with adjustable arc lengths.
  Multiplicity two gives four disjoint detours and a 32-cycle.
* If every two-edge path is covered, unique turns give a 32-cycle.
  For repeated turns, analyze which edges determine the continuation
  of a decagon. The possibilities give a 16-cycle, a spanning factor
  allowing alternating decagons, or invariant edge labels. The latter
  case is ruled out by a kernel-checked finite calculation on words.

The spanning argument generalizes our unique-support decagon theorem
https://github.com/lefttosolve2/open-math-agents/pull/202097
and uses the mixed-arc principle credited to Jonas Jakob Gebendorfer.
The basic geometry and incidence lemmas adapt @longvvy's dodecagon
proof under Apache 2.0, as noted below.
-/

section
/-
# A finite test for ten-letter relators

There are three directed labels, with either three self-inverse labels
or one self-inverse label and a mutually inverse pair. The functions here
only manipulate finite lists. Their graph interpretation is proved separately.
-/

namespace Decagon.Labels
abbrev Letter := Fin 3
abbrev Word := List Letter

def back (d : Bool) (i : Letter) : Letter :=
  if d then (if i=0 then 0 else if i=1 then 2 else 1) else i

def next (d : Bool) (i : Letter) (b : Bool) : Letter :=
  let j := back d i
  if b then (if j = 2 then 1 else 2) else (if j = 0 then 1 else 0)

/-- After the first letter, each nonbacktracking step needs only one bit. -/
def spell (d : Bool) : Letter → ℕ → ℕ → Word
  | i,0,_ => [i]
  | i,n+1,k => i :: spell d (next d i (decide (k%2=1))) n (k/2)

def inverse (d : Bool) (w : Word) := w.reverse.map (back d)

def free (d : Bool) : Word → Word
  | [] => []
  | i::w => match free d w with
    | [] => [i]
    | j::t => if back d i = j then t else i::j::t

def norm (d : Bool) (w : Word) : Word :=
  let u := free d w
  free d (u.rotate (u.length/2))

/-- A positive opcode chooses rotations of the accumulated relation and
of the original relation or its inverse. Opcode zero leaves the relation unchanged. -/
def applyOp (d : Bool) (seed current : Word) (op : ℕ) : Word :=
  if op = 0 then current else
    let q := op-1
    let v := if q%20 < 10 then seed else inverse d seed
    norm d (current.rotate (q/20) ++ v.rotate (q%10))

def straight (d : Bool) : Word → Bool
  | [] | [_] => true
  | i::j::t => decide (back d i ≠ j) && straight d (j::t)

def cyclic (d : Bool) (w : Word) := straight d (w ++ w.take 1)

def bad (d : Bool) (w : Word) : Bool :=
  if w.length = 16 then cyclic d w
  else decide (0 < w.length ∧ w.length < 10) && straight d w

def thin (w : Word) : Word :=
  List.flatten (List.replicate 5 [w.headD 0,w.getLastD 0])

def result (d : Bool) (w : Word) (z : ℕ) : Word :=
  applyOp d w (applyOp d w w (z%512)) (z/512)

def verify (d : Bool) (w : Word) (z : ℕ) : Bool :=
  (!cyclic d w) || decide (w = thin w) || bad d (result d w z)

end Decagon.Labels
end

section
/-
# Checked certificate table

Each row covers 32 nonbacktracking words. Each 18-bit field consists
of two nine-bit opcodes, with the first opcode in the low nine bits.
The kernel checks all 3072 words, including the cyclic boundary test.
-/
namespace Decagon.Labels

private def rows : Bool → ℕ → List ℕ
  | false, 0 => [
    0x28280a06000200a020000c0a060003c0002000200004050641002000140005000100004000000000000000000000000000000000000018200004030200006000000000000180000,
    0x0,
    0x6c000f0006c000200048000f01810000f0006c00040006c04430000c00050002810020001400070001400050500c00070003800070082800040002800060000c000e000100004,
    0x8b8022e000980c0a0000c000a0003402040186400040009000020000c000502028100200014000a0001400050000c0c0200034020400018000400018000600034001a000180002,
    0x0,
    0x0,
    0x0,
    0x0,
    0x3c001b0003c060400014000300008001b00010020a0001000040003c001200018000a00010000303808001a0000800050004c002100010001b04008000a0110c001a0110c001b,
    0x10000300010000400814000e00014000500808080304810000602818001200018001c0001000030001c040700014000500038000700038000e00044000e00008000e0004c0024,
    0x28180a0a00008000f000140005028080008000100608000000006028180003000180c0800028000500810000d00068000d000140005000100008000100004030080003040081419,
    0x8b8022e00810000d0001400030302800260001000060000800060002800030001800060001c00050001c000e00038000300014000500010061904008080a0001c1403000080024,
    0x1400020001400050004804020302000080000c06080506400130281400250101000110000c00040001c000e0003800020101c00070000c0006000180006000140005000180006,
    0xc0004000140005000480a0600010000400038000e0009000130003802050003800110000c0004000840013000680443000680e020200c0202000700006000140002000181204,
    0x80005000200c08000940a0500014000500018000300018000601008001200018000600010000d00010000400014000500034000d01820000300044040400034000d0004c1419,
    0x1000040281804060003c000f010180a060000800030481000060003c000f00018080800034000400034000d00034000d0001000040000c0002020200006000140005000181204]
  | false, 1 => [
    0x30200a060182000060003c0a060000c0002000000000000000000000180004000000000,
    0x50640c0200020100200034000a0000c0204000200005028280a0200010000400014000400018000a00018000600034022e0000c020400014001a000140005000180004000340002,
    0x0,
    0x0,
    0x9000020003800130101c00040003800070001402050000c000500038000e0003800110001804020000c00060302000020004800080001c00050000c000e000180006000140006,
    0x5064000d0000c001300010000400034000400014002500014000501010060802814001102020000f0000c00060101800040003c0a0600034000500034000d000180002000141204,
    0x9000070186400020003800070500c0007000980005008b80c0a0202800040000c100200028000f00828000601810000f00048000f00014000e0001400050001000040000c0004,
    0x6c04430006c0443000680004000680e020006c00050006c00020002800040000c1002000700a060200c00060001000040004800040008400020000c0013000180202000141204,
    0x481000050080800060004c000300008002100010001200010000400018080302818001c04008000300010000a00008001b00014001b03808001a00010001a0110c001b0110c001b,
    0x1000030001000040001400050003800050003c00120003c060400018020a0003c000a04008000300010080a03028022e0001400260001c14030001c000e0000806190001c0024,
    0x4810000500008000600034000d00014000d02818000f0001004060001800030003c0808000440a0501820040400014000500094000500010000d0001000040004c0003000341419,
    0x180005000180006000380003000140007000200012000080c0800018000301008000600044000e00038000e0001400030081400050001c000e0001004070004c000e000080024,
    0x0,
    0x0,
    0x8000d000100006000140005000680005008100003008b8000d000180006000280006000100005000100004028080a0a00014000800810000300028000d040080008030081419,
    0x10000600000000000000000000008000302818000f000180608028180c08000000000000000000000000000000000000000000000000000000000000000000000000]
  | false, 2 => [
    0x4810000600014000500018080800008000300010000400034000d00034000d00010000d0202000060003c000f0001812040000c00020281804060003c000f010180a06000100004,
    0x5064001300034000d0101000110000c060800034000d0001400050001000040003400040001800060004804020001800060000c0006000140005028140025030200008000140002,
    0x4810000600008000500018001c00808080303808001a0110c001a0004c002100010000300044000e00814000e0004c002400038000e000100004028180012000140005000100003,
    0x1800060001400050001800060001800030001c040700008000e000380007000100003000440404000940a050004c1419018200003000200c08010080012000140005000080005,
    0x9000020500c00070202810020186400040001400050000c000e0003800070001400070001800060000c000a000180002000180004000980c0a0000c0005000340204008b8022e,
    0x506410020000c0c0200010000400020000400014000500034001a00034020400014000a0302000060000c0a06000180000018200004000200a020001400050003c0002028280a06,
    0x90001300038000200038001100038000e0001c000e0001400050101c00070000c0004000700006000480a060001812040200c02020001400050003802050001000040000c0004,
    0x6c04430006804430002810020006c0004000840013000140002000680e020000c000400028000600048000f0001000040082800040006c00020000c000501810000f0006c000f,
    0x0,
    0x0,
    0x0,
    0x0,
    0x8000600068000d00018000600010000600810000d03008000300014000500028000504008080a00014000300008002400010061900810000d000280003030280026008b8022e,
    0x10000400038000300018000a00010020a0001c000e0001c14030001400050001c000504008000a0001400030110c001b00010001b0003c06040003c001200008001b0003c001b,
    0x0,
    0x6000000000000180c0800010060800000000000000000000000000000000000000010000400014000504008141900010000800008000f028180003028080008028180a0a]
  | true, 0 => [
    0x1800380000800040001400050003c000d0001000110000800040000c001200018000d00000000000000000000000000000000000000010000d00008000d000000000000340000,
    0x0,
    0x18000f0001000040000c000500008000f00010000800098000600808000f00008000800014003900010000400034000e00034000e0001000130001000040000c020d000080013,
    0xd800360001000040000c000500034005e0001000060001800060000c00370000800060001400070001000040000c00120081c000700010000f00008000f00808000700034000d,
    0x0,
    0x0,
    0x0,
    0x0,
    0x3c00060003c00020003c02020001000040004c00040004c00020001400030001000040000c0011000380013000140005000381c0e00020000400020000200008000e000180026,
    0xc000f0001400050000800730003c000f00018000600010000400008000e0100800060000c00070001c0013000080005010080007000e8000e0001000040381c000700044000e,
    0xe0000600034000f00048000300010000200034000400000000d0001400050003400020001c00050001c02070001c0202000100004000440004000340006000480003000100002,
    0xd8003600178000d000dc00030001000040003c000400034000d0001400030003c0002000e4000500038000d00834000300010000400018000400018000200038000d000180006,
    0x8000c00010000400030000c00030000c00008000600010000400030000c0001800060001c00030001c04020001c0e070004c000700008000c00010000400014000200030000c,
    0x3c00030003c000f00038000200014000500038003a000380011001cc000200010000400044000307038000e0003800020004c000e000180006000180402000140005000100004,
    0x30000200030000c00030000c00010000400030000200030000c00030000c00010000400010000d00034000d00014000500034000d00018000200018000600034000d000100004,
    0x30000c00030000c0003c000f00030000c00038000200038000e0003c000f00010000400034000400034000d00034000d00034000d00008000e00010000400014000500038000e]
  | true, 1 => [
    0x40000500014001100034000d00040000d0001800060001000060004c000300018080d0009400020000c000d00018000200048000d00048000400010001200034000d000340000,
    0x8c00020000c004b00010000400090000400014000200034000500044001100014000d0002000020000c000f00018000400020000600098000200014002500020000202834000d,
    0x4000050001400110004c00030004000120001800040001000060004c080300018001200044004d00050000e0001400050003800050003c120800010000f0004c00030003c000e,
    0x38000500014000f0001800030003800070001c00040001000860003800030001c000f00044000800050000800014000300050000500038000400010000e000400a03000380008,
    0x90000700180004c00010000200038000400014000e0000c000500038000200014000e0003c00060502800020001800060000c00020009800050000c1e0e0003c0004000380013,
    0x8c00080003400020002000080000c000800034000500014000200010000400034000400020000600018000200018000d0000c0008000141405028140002000200004000140002,
    0x9000070002800130009c00070002800020001c000500014000e00010020a0000c00020003c000200018000f0001000020004800040001402050301400050003c00020000c0013,
    0x8400490006800490002800110008800020006c00050001400130004400020000c007100028000600018000200018000f0026400020008400050000c004a000100004000880002,
    0x30000300014000c00048000c00044000c00000000000000000000048000c00000000c,
    0x30000300010000c0001400050003800050001c000c0001c000c00038000c0001c000c00030000300014000c00048000c00044000c0003c000c0003c000c00048000c0003c000c,
    0x0,
    0x0,
    0x30000600010000d0001400050003c000500030000300084000d0003c000d00084000d00000000000000000000000000000000000000030000300084000d000000000000840000,
    0x0,
    0x30000400010000e00030000e00040000e00000000000000000000030000e00000000e,
    0xc00000000000030000000000000000000000000030000c00000000c00000000000000000000000000000000000000030000300030000f000000000000300000]
  | true, 2 => [
    0x2000020000c000600020000200018000400000000000000000000018000800000000d,
    0x8c00020000c00080001000040003400040001400020001414050002000080281400080003c00020000c00060003c0013050280004000340002000340005000180002000140006,
    0x0,
    0x0,
    0x90001300028000700010000200028020a0001400050000c02050009c000203014000700020000f00020000200020000d0000c00020001c000e0000c0005000180006000140004,
    0x8c004b00090000200044000d0000c001100098002502834000200010000400014000400094000d0004800020003400000000c000d00014000500014000200018000d000340002,
    0x90004c00038000700038000e001800002000981e0e0003800050001000040000c000200028000200264000600010000200018000400014000500014000e0001800020000c000f,
    0x84004900088004900044007100068000200084004a0008800050002800020000c00110003c000f0004800020003c00130001800020006c00130000c0005000100004000140002,
    0x4000110004000050004c00120001408030003c000f0003c12080004c0012000100003000000000000000000000000000000000000000180006000180004000000000000100000,
    0x0,
    0x4000110004000050004c080d00014000300048001200034000400034000d00010000d000440008000500008000400008000500a03000180006000180006000140005000100003,
    0x38000f00038000500038000f00014000300038000e00038000400018000700010000300044000e00038004d0004c000e0005000030001c00860001c0004000140005000100005,
    0x30000c00044000300048000c00014000c00000000000000000000048000c00000000c,
    0x30000c00038000300038000c00010000c0003c000c0003c000c0001400050003c000500030000c00044000300048000c00014000c0001c000c0001c000c00048000c0001c000c,
    0x30000d0003c00060003c000d00010000d00030000d00084000300014000500084000500000000000000000000000000000000000000030000d000840003000000000000840000,
    0xc00030000000030000c00000000c00030000f00030000300000000000030000000030000e00040000400030000e00010000e00000000000000000000030000e00000000e]

  | _,_ => []

def certificate (d : Bool) (a : Letter) (k : ℕ) : ℕ :=
  let r := ((rows d a.val)[k/32]?).getD 0
  (r >>> (18*(k%32))) % 262144


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checked_false0 : ∀ k : Fin 512,
    verify false (spell false 0 9 k.val) (certificate false 0 k.val) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checked_false1 : ∀ k : Fin 512,
    verify false (spell false 1 9 k.val) (certificate false 1 k.val) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checked_false2 : ∀ k : Fin 512,
    verify false (spell false 2 9 k.val) (certificate false 2 k.val) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checked_true0 : ∀ k : Fin 512,
    verify true (spell true 0 9 k.val) (certificate true 0 k.val) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checked_true1 : ∀ k : Fin 512,
    verify true (spell true 1 9 k.val) (certificate true 1 k.val) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checked_true2 : ∀ k : Fin 512,
    verify true (spell true 2 9 k.val) (certificate true 2 k.val) = true := by decide +kernel

theorem table_checked : ∀ (d : Bool) (a : Letter) (k : Fin 512),
    verify d (spell d a 9 k.val) (certificate d a k.val) = true := by
  intro d a
  cases d <;> fin_cases a
  · exact checked_false0
  · exact checked_false1
  · exact checked_false2
  · exact checked_true0
  · exact checked_true1
  · exact checked_true2

end Decagon.Labels
end

section
/-
# Interpreting the certificate

A label word now acts on vertices. All certificate operations preserve
the property of acting as the identity on every vertex.
-/
namespace Decagon.Labels

variable {V : Type} {d : Bool} {f : Letter → V → V} {w : Word}

def Inverts (d : Bool) (f : Letter → V → V) := ∀ i x, f (back d i) (f i x) = x

def follow (f : Letter → V → V) : Word → V → V
  | [], x => x
  | i::v, x => follow f v (f i x)

def Closed (f : Letter → V → V) (w : Word) := ∀ x, follow f w x = x

lemma follow_append (f : Letter → V → V) (u v : Word) (x : V) :
    follow f (u++v) x = follow f v (follow f u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons i t ih => exact ih (f i x)

lemma follow_inverse (hi : Inverts d f) (w : Word) (x : V) :
    follow f (inverse d w) (follow f w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [show inverse d (i::t) = inverse d t ++ [back d i] by simp [inverse],
      follow_append,show follow f (i::t) x = follow f t (f i x) from rfl,ih]
    exact hi i x

lemma Closed.inverse (hi : Inverts d f) (h : Closed f w) :
    Closed f (Labels.inverse d w) := by
  intro x
  simpa only [h x] using follow_inverse hi w x

lemma Closed.append {u v : Word} (hu : Closed f u) (hv : Closed f v) :
    Closed f (u++v) := by
  intro x
  rw [follow_append,hu x,hv x]

lemma Closed.rotate (hi : Inverts d f) (h : Closed f w) (k : ℕ) :
    Closed f (w.rotate k) := by
  suffices hswap : ∀ a b : Word, Closed f (a++b) → Closed f (b++a) by
    rw [List.rotate_eq_drop_append_take_mod]
    apply hswap
    rwa [List.take_append_drop]
  intro a b hab x
  have hj : Function.Injective (follow f b) :=
    Function.LeftInverse.injective (follow_inverse hi b)
  apply hj
  rw [follow_append]
  simpa only [follow_append] using hab (follow f b x)

lemma follow_free (hi : Inverts d f) (w : Word) (x : V) :
    follow f (free d w) x = follow f w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i t ih =>
    rw [follow,← ih,free]
    cases free d t with
    | nil => rfl
    | cons j s =>
      by_cases hj : back d i = j
      · subst j
        simp only [if_true,follow,hi i x]
      · simp only [if_neg hj,follow]

lemma Closed.free (hi : Inverts d f) (h : Closed f w) :
    Closed f (Labels.free d w) := by
  intro x
  rw [follow_free hi,h x]

lemma Closed.norm (hi : Inverts d f) (h : Closed f w) :
    Closed f (Labels.norm d w) :=
  (((h.free hi).rotate hi _).free hi)

lemma Closed.applyOp {u : Word} (hi : Inverts d f) (h : Closed f w)
    (hu : Closed f u) (k : ℕ) : Closed f (Labels.applyOp d w u k) := by
  unfold Labels.applyOp
  split
  · exact hu
  · apply Closed.norm hi
    refine Closed.append (hu.rotate hi _) (Closed.rotate hi ?_ _)
    split
    · exact h
    · exact h.inverse hi

lemma Closed.result (hi : Inverts d f) (h : Closed f w) (z : ℕ) :
    Closed f (Labels.result d w z) :=
  h.applyOp hi (h.applyOp hi h _) _

lemma next_choices : ∀ (d : Bool) (i j : Letter), back d i ≠ j →
    next d i false = j ∨ next d i true = j := by decide

lemma spelled (a : Letter) (w : Word) (h : straight d (a::w) = true) :
    ∃ k : ℕ, k < 2^w.length ∧ spell d a w.length k = a::w := by
  induction w generalizing a with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons i t ih =>
    rw [straight,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨k,hk,hspell⟩ := ih i h.2
    simp only [List.length_cons,pow_succ]
    rcases next_choices _ _ _ h.1 with hl|hl
    · refine ⟨2*k,by omega,?_⟩
      rw [spell,show 2*k%2=0 by omega,show 2*k/2=k by omega,
        show decide (0=1) = false by decide,hl,hspell]
    · refine ⟨2*k+1,by omega,?_⟩
      rw [spell,show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega,
        show decide (1=1) = true by decide,hl,hspell]

end Decagon.Labels
end

section
/-
# Decagon geometry, incidence and transport

Adapted for decagons by @janusnode from the dodecagon code by @longvvy.
Source: https://github.com/lefttosolve2/open-math-agents/pull/272625
Original head 0895210aa5ccb06d2943a73f623c0ea1ba27fa75. Apache 2.0.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon
variable {V : Type} {G : SimpleGraph V}

abbrev Ring (V : Type) := Fin 10 → V

structure Good (G : SimpleGraph V) (c : Ring V) : Prop where
  inj : Injective c
  step : ∀ i, G.Adj (c i) (c (i+1))

def Girth (G : SimpleGraph V) := ∀ n : ℕ, 3 ≤ n → n < 10 → ¬cycleGraph n ⊑ G

lemma makeCycle {n : ℕ} [NeZero n] (c : Fin n → V) (hi : Injective c)
    (hs : ∀ i, G.Adj (c i) (c (i+1))) : cycleGraph n ⊑ G := by
  refine ⟨{ toHom := {toFun := c, map_rel' := ?_}, injective' := hi }⟩
  intro i j hij
  obtain _|_|n := n
  · exact (NeZero.ne 0 rfl).elim
  · exact (hij.ne (Fin.ext (by omega : i.val=j.val))).elim
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hs j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hs i

structure Path (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop where
  step : ∀ i, i < n → G.Adj (p i) (p (i+1))
  nb : ∀ i, i+1 < n → p i ≠ p (i+2)

lemma Path.ne (hg : Girth G) {n : ℕ} {p : ℕ → V} (hp : Path G p n)
    (hn : 0 < n) (h : n < 10) : p 0 ≠ p n := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    intro he
    have h3 : 3 ≤ n := by
      by_contra! hh
      interval_cases n
      · exact (hp.step 0 (by decide)).ne he
      · exact hp.nb 0 (by decide) he
    have : NeZero n := ⟨by omega⟩
    have hdiff (i j : Fin n) (hij : i.val < j.val) : p i.val ≠ p j.val := by
      have hq : Path G (fun k => p (i.val+k)) (j.val-i.val) := by
        constructor
        · intro k hk
          exact hp.step (i.val+k) (by omega)
        · intro k hk
          exact hp.nb (i.val+k) (by omega)
      simpa only [Nat.add_zero, Nat.add_sub_of_le hij.le] using
        ih _ (by omega) hq (by omega) (by omega)
    apply hg n h3 h
    apply makeCycle (fun i => p i.val)
    · intro i j hij
      rcases lt_trichotomy i.val j.val with hlt|heq|hgt
      · exact (hdiff i j hlt hij).elim
      · exact Fin.ext heq
      · exact (hdiff j i hgt hij.symm).elim
    · intro i
      have ht := hp.step i.val i.isLt
      rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)]
      by_cases hc : i.val + 1 < n
      · rwa [Nat.mod_eq_of_lt hc]
      · have hh : i.val+1=n := by omega
        rw [hh, Nat.mod_self, he]
        rwa [hh] at ht

lemma Path.fork (hg : Girth G) {p q : ℕ → V} {m n : ℕ}
    (hp : Path G p m) (hq : Path G q n) (h0 : p 0 = q 0)
    (hd : p 1 ≠ q 1) (hm : 0 < m) (hn : 0 < n) (hl : m+n < 10) : p m ≠ q n := by
  let f := fun i => if i < m then p (m-i) else q (i-m)
  have h1 (i) (hi : i ≤ m) : f i = p (m-i) := by
    rcases hi.eq_or_lt with rfl|hh
    · simp [f,h0]
    · simp [f,hh]
  have h2 (i) (hi : m ≤ i) : f i = q (i-m) := by simp [f, not_lt.mpr hi]
  have hf : Path G f (m+n) := by
    constructor
    · intro i hi
      by_cases h : i < m
      · rw [h1 i h.le, h1 (i+1) h, show m-i = m-(i+1)+1 by omega]
        exact (hp.step _ (by omega)).symm
      · rw [h2 i (by omega), h2 (i+1) (by omega), show i+1-m=i-m+1 by omega]
        exact hq.step _ (by omega)
    · intro i hi
      by_cases h : i+2 ≤ m
      · rw [h1 i (by omega), h1 (i+2) h, show m-i = m-(i+2)+2 by omega]
        exact (hp.nb _ (by omega)).symm
      by_cases h' : m ≤ i
      · rw [h2 i h', h2 (i+2) (by omega), show i+2-m=i-m+2 by omega]
        exact hq.nb _ (by omega)
      rw [h1 i (by omega), h2 (i+2) (by omega), show m-i=1 by omega, show i+2-m=1 by omega]
      exact hd
  simpa only [h1 0 (by omega), h2 (m+n) (by omega), Nat.sub_zero, Nat.add_sub_cancel_left]
    using hf.ne hg (by omega) hl

def flip (c : Ring V) : Ring V := fun i => c (-i)
def shift (c : Ring V) : Ring V := fun i => c (i+1)
def rev (c : Ring V) : Ring V := fun i => c (1-i)
lemma Good.flip {c : Ring V} (h : Good G c) : Good G (flip c) := by
  refine ⟨h.inj.comp neg_injective, fun i => ?_⟩
  simpa [Decagon.flip, neg_add, add_comm, add_left_comm, add_assoc] using (h.step (-(i+1))).symm
lemma Good.shift {c : Ring V} (h : Good G c) : Good G (shift c) :=
  ⟨h.inj.comp (add_left_injective 1), fun i => h.step (i+1)⟩
lemma Good.rev {c : Ring V} (h : Good G c) : Good G (rev c) := by
  unfold Decagon.rev
  simp_rw [sub_eq_neg_add]
  exact h.shift.flip
lemma Good.path {c : Ring V} (h : Good G c) (n : ℕ) :
    Path G (fun i => c (i : Fin 10)) n := by
  constructor
  · intro i _
    simpa using h.step (i : Fin 10)
  · intro i _ he
    have := h.inj he
    simp at this

variable {a b c : Ring V}

lemma Good.apart (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 ≠ b 1) (i j : Fin 10)
    (hi : i ≠ 0) (hj : j ≠ 0) (hl : i.val+j.val < 10) : a i ≠ b j := by
  have h := Path.fork hg (ha.path i.val) (hb.path j.val) (by simpa) (by simpa)
    (by omega) (by omega) hl
  simpa using h

lemma Good.separate (ha : Good G a) (hb : Good G b) (hg : Girth G)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 ≠ b 2) (h9 : a 9 ≠ b 9)
    (i j : Fin 10) (he : a i = b j) : i = 0 ∨ i = 1 := by
  by_contra! hi
  have hj : j ≠ 0 ∧ j ≠ 1 := by
    constructor
    · rintro rfl
      exact hi.1 (ha.inj (he.trans h0.symm))
    · rintro rfl
      exact hi.2 (ha.inj (he.trans h1.symm))
  by_cases h : i.val + j.val < 12
  · have hh : ∀ i j : Fin 10, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → i.val+j.val < 12 →
        i-1 ≠ 0 ∧ j-1 ≠ 0 ∧ (i-1).val+(j-1).val < 10 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hi.2 hj.1 hj.2 h
    exact ha.shift.apart hb.shift hg h1 h2 (i-1) (j-1) h3 h4 h5 (by simpa [Decagon.shift] using he)
  · have hh : ∀ i j : Fin 10, i ≠ 0 → j ≠ 0 → 12 ≤ i.val+j.val →
        -i ≠ 0 ∧ -j ≠ 0 ∧ (-i).val+(-j).val < 10 := by decide
    obtain ⟨h3,h4,h5⟩ := hh i j hi.1 hj.1 (by omega)
    exact ha.flip.apart hb.flip hg h0 h9 (-i) (-j) h3 h4 h5 (by simpa [Decagon.flip] using he)

lemma shortRing {n : ℕ} [NeZero n] (hg : Girth G) (f : Fin n → V)
    (hs : ∀ i, G.Adj (f i) (f (i+1))) (ht : ∀ i, f i ≠ f (i+2))
    (hl : ∀ i j : Fin n, i ≠ j → (j-i).val < 10 ∨ (i-j).val < 10) : Injective f := by
  have aux (i j : Fin n) (hne : i ≠ j) (h : (j-i).val < 10) : f i ≠ f j := by
    have hp : Path G (fun k => f (i + (k : Fin n))) (j-i).val := by
      constructor
      · intro k _
        simpa [add_assoc] using hs (i+k)
      · intro k _
        simpa [add_assoc] using ht (i+k)
    have hpos : 0 < (j-i).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
    simpa [add_comm i] using hp.ne hg hpos h
  intro i j he
  by_contra hn
  rcases hl i j hn with h|h
  · exact aux i j hn h he
  · exact aux j i (Ne.symm hn) h he.symm

section LocalDegree
variable [Fintype V] [DecidableRel G.Adj]

lemma three (hd : ∀ v, G.degree v = 3) {x u v w z : V}
    (hu : G.Adj x u) (hv : G.Adj x v) (hw : G.Adj x w) (hz : G.Adj x z)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : z = u ∨ z = v ∨ z = w := by
  have h : ({u,v,w} : Finset V) = G.neighborFinset x := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hu, hv, hw]
    · rw [G.card_neighborFinset_eq_degree, hd]
      simp [huv, huw, hvw]
  have hh : z ∈ ({u,v,w} : Finset V) := h.symm ▸ (G.mem_neighborFinset x z).mpr hz
  simpa using hh

lemma fourth (hd : ∀ v, G.degree v = 3) {x u v : V}
    (_hu : G.Adj x u) (_hv : G.Adj x v) (hne : u ≠ v) :
    ∃ w, G.Adj x w ∧ u ≠ w ∧ v ≠ w := by
  by_contra! hn
  have h : G.neighborFinset x ⊆ ({u,v} : Finset V) := by
    intro z hz
    by_cases hh : u = z
    · simp [hh]
    · simp [hn z ((G.mem_neighborFinset x z).mp hz) hh]
  have := card_le_card h
  rw [G.card_neighborFinset_eq_degree, hd] at this
  simp [hne] at this

end LocalDegree

variable [Fintype V]

-- Oriented decagons based at x, with successively one and two ports fixed.
variable (G) in
noncomputable def base (x : V) : Finset (Ring V) :=
  univ.filter fun c => Good G c ∧ c 0 = x
variable (G) in
noncomputable def side (x u : V) := (base G x).filter fun c => c 1 = u
variable (G) in
noncomputable def turn (x u v : V) := (side G x u).filter fun c => c 9 = v

variable {x y u v w : V}
lemma mb : c ∈ base G x ↔ Good G c ∧ c 0 = x := by simp [base]
lemma ms : c ∈ side G x u ↔ Good G c ∧ c 0 = x ∧ c 1 = u := by
  simp [side,mb,and_assoc]
lemma mt : c ∈ turn G x u v ↔ Good G c ∧ c 0 = x ∧ c 1 = u ∧ c 9 = v := by
  simp [turn,ms,and_assoc]

lemma symmetricTurn (x u v : V) : (turn G x u v).card = (turn G x v u).card := by
  have aux (r s : V) : (turn G x r s).card ≤ (turn G x s r).card := by
    apply card_le_card_of_injOn flip
    · intro c hc
      obtain ⟨h,h0,h1,h9⟩ := mt.mp hc
      exact mt.mpr ⟨h.flip,h0,h9,h1⟩
    · intro a _ b _ he
      funext i
      simpa [flip] using congrFun he (-i)
  exact le_antisymm (aux u v) (aux v u)

lemma symmetricSide (x u : V) : (side G x u).card = (side G u x).card := by
  have aux (r s : V) : (side G r s).card ≤ (side G s r).card := by
    apply card_le_card_of_injOn rev
    · intro c hc
      obtain ⟨h,h0,h1⟩ := ms.mp hc
      exact ms.mpr ⟨h.rev,h1,h0⟩
    · intro a _ b _ he
      funext i
      simpa [rev] using congrFun he (1-i)
  exact le_antisymm (aux x u) (aux u x)

lemma uniform (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (x y : V) :
    (base G x).card = (base G y).card := by
  have aux (x y : V) : (base G x).card ≤ (base G y).card := by
    obtain ⟨g,rfl⟩ := ht x y
    apply card_le_card_of_injOn (fun c => g ∘ c)
    · intro c hc
      obtain ⟨h,he⟩ := mb.mp hc
      exact mb.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
        congrArg g he⟩
    · intro a _ b _ he
      exact funext fun i => g.injective (congrFun he i)
  exact le_antisymm (aux x y) (aux y x)

structure Star (G : SimpleGraph V) (x y u v : V) : Prop where
  e : G.Adj x y
  f : G.Adj x u
  g : G.Adj x v
  ne1 : y ≠ u
  ne2 : y ≠ v
  ne3 : u ≠ v

omit [Fintype V] in
lemma Star.sw (h : Star G x y u v) : Star G x y v u :=
  ⟨h.e,h.g,h.f,h.ne2,h.ne1,h.ne3.symm⟩
omit [Fintype V] in
lemma Star.tr (h : Star G x y u v) : Star G x u y v :=
  ⟨h.f,h.e,h.g,h.ne1.symm,h.ne3,h.ne2⟩

section Counts
variable [DecidableRel G.Adj]

lemma Star.split (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (side G x y).card = (turn G x y u).card + (turn G x y v).card := by
  have he : side G x y = turn G x y u ∪ turn G x y v := by
    ext c
    rw [ms, mem_union, mt, mt]
    constructor
    · rintro ⟨hc,h0,h1⟩
      have adj : G.Adj x (c 9) := by rw [← h0]; exact (hc.step 9).symm
      rcases three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3 with hy|hu|hv
      · exact (hc.inj.ne (by decide : (9 : Fin 10) ≠ 1) (hy.trans h1.symm)).elim
      · exact Or.inl ⟨hc,h0,h1,hu⟩
      · exact Or.inr ⟨hc,h0,h1,hv⟩
    · tauto
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb =>
    h.ne3 ((mt.mp ha).2.2.2.symm.trans (mt.mp hb).2.2.2)

lemma Star.total (h : Star G x y u v) (hd : ∀ v, G.degree v = 3) :
    (base G x).card = 2 * ((side G x y).card + (turn G x u v).card) := by
  have he : base G x = side G x y ∪ (side G x u ∪ side G x v) := by
    ext c
    simp only [mb, mem_union, ms]
    constructor
    · rintro ⟨hc,h0⟩
      have adj : G.Adj x (c 1) := by rw [← h0]; exact hc.step 0
      have := three hd h.e h.f h.g adj h.ne1 h.ne2 h.ne3
      tauto
    · tauto
  have dd (r s : V) (hne : r ≠ s) : Disjoint (side G x r) (side G x s) :=
    disjoint_left.mpr fun _ ha hb => hne ((ms.mp ha).2.2.symm.trans (ms.mp hb).2.2)
  rw [he,card_union_of_disjoint (disjoint_union_right.mpr ⟨dd y u h.ne1,dd y v h.ne2⟩),
    card_union_of_disjoint (dd u v h.ne3),h.tr.split hd,h.sw.tr.split hd,h.split hd,
    symmetricTurn x u y, symmetricTurn x v y, symmetricTurn x v u]
  omega

end Counts

lemma side_le_of_map {x y : V} (g : G ≃g G) :
    (side G x y).card ≤ (side G (g x) (g y)).card := by
  apply card_le_card_of_injOn (fun c => g ∘ c)
  · intro c hc
    obtain ⟨h,h0,h1⟩ := ms.mp hc
    exact ms.mpr ⟨⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩,
      congrArg g h0,congrArg g h1⟩
  · intro a _ b _ he
    exact funext fun i => g.injective (congrFun he i)

omit [Fintype V] in
lemma goodCopy (C : (cycleGraph 10).Copy G) : Good G C := by
  exact ⟨C.injective, fun i => C.toHom.map_rel'
    ((by decide : ∀ i : Fin 10, (cycleGraph 10).Adj i (i+1)) i)⟩

-- At the end of the common path, all three incident edges lie on decagons.
variable [DecidableRel G.Adj] in
lemma covered (hd : ∀ v, G.degree v = 3) (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (ha : Good G a) (hb : Good G b)
    (h0 : a 0 = b 0) (h9 : a 9 = b 9) (hne : a 1 ≠ b 1) :
    ∀ x y, G.Adj x y → (side G x y).Nonempty := by
  have h1 : G.Adj (a 0) (a 1) := ha.step 0
  have h2 : G.Adj (a 0) (a 9) := (ha.step 9).symm
  have h3 : G.Adj (a 0) (b 1) := by rw [h0]; exact hb.step 0
  have hu (z : V) (hz : G.Adj (a 0) z) : (side G (a 0) z).Nonempty := by
    rcases three hd h1 h2 h3 hz (ha.inj.ne (by decide)) hne
      (by rw [h9]; exact hb.inj.ne (by decide)) with rfl|rfl|rfl
    · exact ⟨a,ms.mpr ⟨ha,rfl,rfl⟩⟩
    · exact ⟨flip a,ms.mpr ⟨ha.flip,rfl,rfl⟩⟩
    · exact ⟨b,ms.mpr ⟨hb,h0.symm,rfl⟩⟩
  intro x y hy
  obtain ⟨g,hg⟩ := ht x (a 0)
  have hz : G.Adj (a 0) (g y) := by rw [← hg]; exact g.map_rel_iff.mpr hy
  have hh := hu _ hz
  rw [← hg] at hh
  have hp := (card_pos.mpr hh).trans_le (side_le_of_map (x := g x) (y := g y) g.symm)
  simpa using card_pos.mp hp


end Decagon
end

section
/-
# A missing turn determines an invariant perfect matching

In a cubic vertex-transitive graph with a decagon on every edge, an
uncovered two-edge path determines a distinguished edge at every vertex.
These edges form a perfect matching. Every decagon alternates between
matching edges and the two remaining neighbors.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V}

def atIndex (c : Ring V) (i : Fin 10) : Ring V := fun j => c (j+i)

lemma Good.atIndex (h : Good G c) (i : Fin 10) : Good G (Decagon.atIndex c i) :=
  ⟨h.inj.comp (add_left_injective i), fun j => by
    simpa only [Decagon.atIndex, add_right_comm j 1 i] using h.step (j+i)⟩

lemma Good.map (h : Good G c) (g : G ≃g G) : Good G (g ∘ c) :=
  ⟨g.injective.comp h.inj, fun i => g.map_rel_iff.mpr (h.step i)⟩

variable [Fintype V]

def Forced (G : SimpleGraph V) (x y : V) :=
  G.Adj x y ∧ (base G x).card = 2 * (side G x y).card

lemma side_map (g : G ≃g G) (x y : V) :
    (side G (g x) (g y)).card = (side G x y).card := by
  apply le_antisymm _ (side_le_of_map g)
  simpa using side_le_of_map (x := g x) (y := g y) g.symm

structure Setup (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  cubic : ∀ v, G.degree v = 3
  vt : ∀ x y, ∃ g : G ≃g G, g x = y
  girth : Girth G
  used : ∀ x y, G.Adj x y → (side G x y).Nonempty
  missing : ∃ x y u v, Star G x y u v ∧ (turn G x u v).card = 0

variable [DecidableRel G.Adj]

lemma Forced.symm (h : Forced G x y) (S : Setup G) : Forced G y x := by
  refine ⟨h.1.symm, ?_⟩
  rw [uniform S.vt y x, symmetricSide y x]
  exact h.2

lemma Forced.map (h : Forced G x y) (S : Setup G) (g : G ≃g G) :
    Forced G (g x) (g y) := by
  refine ⟨g.map_rel_iff.mpr h.1, ?_⟩
  rw [side_map, uniform S.vt (g x) x]
  exact h.2

lemma Setup.exists_forced (S : Setup G) (x : V) : ∃ y, Forced G x y := by
  obtain ⟨t,z,p,q,h,he⟩ := S.missing
  have hF : Forced G t z := ⟨h.e, by rw [h.total S.cubic, he, add_zero]⟩
  obtain ⟨g,hg⟩ := S.vt t x
  exact ⟨g z,hg ▸ hF.map S g⟩

lemma Forced.miss (h : Forced G x y) (S : Setup G) (t : Star G x y u v) :
    (turn G x u v).card = 0 := by
  have hh := h.2
  rw [t.total S.cubic] at hh
  omega

lemma Forced.contains (h : Forced G x y) (S : Setup G) (hc : Good G c)
    (h0 : c 0 = x) : c 1 = y ∨ c 9 = y := by
  by_contra! hn
  have hs : Star G x y (c 1) (c 9) :=
    ⟨h.1, by rw [← h0]; exact hc.step 0, by rw [← h0]; exact (hc.step 9).symm,
      hn.1.symm,hn.2.symm,hc.inj.ne (by decide)⟩
  have he := h.miss S hs
  have hp := card_pos.mpr (show (turn G x (c 1) (c 9)).Nonempty from
    ⟨c,mt.mpr ⟨hc,h0,rfl,rfl⟩⟩)
  omega

lemma Forced.unique (h : Forced G x y) (S : Setup G) (h' : Forced G x u) : y = u := by
  by_contra hn
  obtain ⟨v,hv,hyv,huv⟩ := fourth S.cubic h.1 h'.1 hn
  obtain ⟨c,hc⟩ := S.used x v hv
  obtain ⟨hc',h0,h1⟩ := ms.mp hc
  have h9 := (h.contains S hc' h0).resolve_left (by rw [h1]; exact hyv.symm)
  have h9' := (h'.contains S hc' h0).resolve_left (by rw [h1]; exact huv.symm)
  exact hn (h9.symm.trans h9')

lemma Setup.either (S : Setup G) (hc : Good G c) :
    Forced G (c 0) (c 1) ∨ Forced G (c 0) (c 9) := by
  obtain ⟨w,hw⟩ := S.exists_forced (c 0)
  rcases hw.contains S hc rfl with h1|h9
  · exact Or.inl (h1.symm ▸ hw)
  · exact Or.inr (h9.symm ▸ hw)

lemma Setup.not_next (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    ¬ Forced G (c 1) (c 2) := fun hh =>
  hc.inj.ne (by decide : (0 : Fin 10) ≠ 2) ((h.symm S).unique S hh)

lemma Setup.next (S : Setup G) (hc : Good G c) (h : ¬ Forced G (c 0) (c 1)) :
    Forced G (c 1) (c 2) := by
  rcases S.either hc.shift with hh|hh
  · exact hh
  · exact (h (hh.symm S)).elim

lemma Setup.two (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    Forced G (c 2) (c 3) := S.next hc.shift (S.not_next hc h)

lemma Setup.alternating (S : Setup G) (hc : Good G c) (h : Forced G (c 0) (c 1)) :
    ∀ i : Fin 10, Forced G (c i) (c (i+1)) ↔ i.val % 2 = 0 := by
  have h2 := S.two hc h
  have h4 : Forced G (c 4) (c 5) := S.two (hc.atIndex 2) h2
  have h6 : Forced G (c 6) (c 7) := S.two (hc.atIndex 4) h4
  have h8 : Forced G (c 8) (c 9) := S.two (hc.atIndex 6) h6
  intro i
  fin_cases i
  · exact iff_of_true h (by decide)
  · exact iff_of_false (S.not_next hc h) (by decide)
  · exact iff_of_true h2 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 2) h2) (by decide)
  · exact iff_of_true h4 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 4) h4) (by decide)
  · exact iff_of_true h6 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 6) h6) (by decide)
  · exact iff_of_true h8 (by decide)
  · exact iff_of_false (S.not_next (hc.atIndex 8) h8) (by decide)

end Decagon
end

section
/-
# Determination of an alternating decagon by three edges

Two nonmatching edges flanking a specified matching edge determine the
entire decagon. The two outer endpoints after five steps are determined
by the matching. A second possible five-step return path would produce
a decagon avoiding a forced edge.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V}

/-- Two five-step arms beginning with the same edge and ending at the same
vertex agree everywhere by the girth bound. -/
lemma arm_eq (hg : Girth G) (ha : Good G a) (hb : Good G b)
    (h1 : a 1 = b 1) (h5 : a 5 = b 5) :
    a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 := by
  have h2 : a 2 = b 2 := by
    by_contra hn
    exact ha.shift.apart hb.shift hg h1 hn 4 4 (by decide) (by decide) (by decide) h5
  have h3 : a 3 = b 3 := by
    by_contra hn
    exact ha.shift.shift.apart hb.shift.shift hg h2 hn 3 3 (by decide) (by decide) (by decide) h5
  have h4 : a 4 = b 4 := by
    by_contra hn
    exact ha.shift.shift.shift.apart hb.shift.shift.shift hg h3 hn 2 2 (by decide) (by decide)
      (by decide) h5
  exact ⟨h2,h3,h4⟩

lemma two_arms (hg : Girth G) (ha : Good G a) (hb : Good G b)
    (h0 : a 0 = b 0) (h5 : a 5 = b 5) (h1 : a 1 ≠ b 1) :
    ∃ c : Ring V, Good G c ∧ c 0 = a 0 ∧ c 1 = a 1 ∧ c 9 = b 1 := by
  let f : Ring V := ![a 0,a 1,a 2,a 3,a 4,a 5,b 4,b 3,b 2,b 1]
  have hs : ∀ i, G.Adj (f i) (f (i+1)) := by
    intro i
    fin_cases i
    · exact ha.step 0
    · exact ha.step 1
    · exact ha.step 2
    · exact ha.step 3
    · exact ha.step 4
    · change G.Adj (a 5) (b 4)
      rw [h5]
      exact (hb.step 4).symm
    · exact (hb.step 3).symm
    · exact (hb.step 2).symm
    · exact (hb.step 1).symm
    · change G.Adj (b 1) (a 0)
      rw [h0]
      exact (hb.step 0).symm
  refine ⟨f, ⟨shortRing hg _ hs ?_ (by decide),hs⟩,rfl,rfl,rfl⟩
  intro i
  fin_cases i
  · exact ha.inj.ne (by decide : (0 : Fin 10) ≠ 2)
  · exact ha.inj.ne (by decide : (1 : Fin 10) ≠ 3)
  · exact ha.inj.ne (by decide : (2 : Fin 10) ≠ 4)
  · exact ha.inj.ne (by decide : (3 : Fin 10) ≠ 5)
  · exact ha.apart hb hg h0 h1 4 4 (by decide) (by decide) (by decide)
  · change a 5 ≠ b 3
    rw [h5]
    exact hb.inj.ne (by decide)
  · exact hb.inj.ne (by decide : (4 : Fin 10) ≠ 2)
  · exact hb.inj.ne (by decide : (3 : Fin 10) ≠ 1)
  · change b 2 ≠ a 0
    rw [h0]
    exact hb.inj.ne (by decide)
  · exact h1.symm

variable [Fintype V] [DecidableRel G.Adj]

lemma Setup.arm_unique (S : Setup G) (ha : Good G a) (hb : Good G b)
    (h0 : a 0 = b 0) (h5 : a 5 = b 5) (h9 : a 9 = b 9)
    (hf : Forced G (a 0) (a 9)) :
    a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 := by
  have h1 : a 1 = b 1 := by
    by_contra hn
    obtain ⟨d,hd,d0,d1,d9⟩ := two_arms S.girth ha hb h0 h5 hn
    rcases hf.contains S hd d0 with he|he
    · exact ha.inj.ne (by decide : (1 : Fin 10) ≠ 9) (d1.symm.trans he)
    · exact hb.inj.ne (by decide : (1 : Fin 10) ≠ 9) (d9.symm.trans (he.trans h9))
  exact ⟨h1,arm_eq S.girth ha hb h1 h5⟩

/-- Specify the oriented middle matching edge and the nonmatching edges
immediately before and after it. Then there is at most one decagon. -/
lemma Setup.by_pair (S : Setup G) (ha : Good G a) (hb : Good G b)
    (h : Forced G (a 0) (a 1)) (h0 : a 0 = b 0)
    (h9 : a 9 = b 9) (h2 : a 2 = b 2) (h1 : a 1 = b 1) : a = b := by
  have h' : Forced G (b 0) (b 1) := by rw [← h0, ← h1]; exact h
  have h3 : a 3 = b 3 := (S.two ha h).unique S (by rw [h2]; exact S.two hb h')
  have h8a := (S.alternating ha h 8).mpr (by decide)
  have h8b := (S.alternating hb h' 8).mpr (by decide)
  have h8 : a 8 = b 8 := (h8a.symm S).unique S
    (by change Forced G (a 9) (b 8); rw [h9]; exact h8b.symm S)
  have hrest : a 7 = b 7 ∧ a 6 = b 6 ∧ a 5 = b 5 ∧ a 4 = b 4 :=
    S.arm_unique (ha.atIndex 8).flip (hb.atIndex 8).flip h8 h3 h9 h8a
  obtain ⟨h7,h6,h5,h4⟩ := hrest
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

lemma Setup.by_private (S : Setup G) (ha : Good G a) (hb : Good G b)
    (h : ¬ Forced G (a 0) (a 1)) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h3 : a 3 = b 3) : a = b := by
  have h' : ¬ Forced G (b 0) (b 1) := by rw [← h0,← h1]; exact h
  have h2 : a 2 = b 2 := (S.next ha h).unique S (by rw [h1]; exact S.next hb h')
  have hs := S.by_pair ha.shift hb.shift (S.next ha h) h1 h0 h3 h2
  funext i
  simpa [shift] using congrFun hs (i-1)

lemma Setup.private_le_two (S : Setup G) (h : ¬ Forced G x y) :
    (side G x y).card ≤ 2 := by
  obtain ⟨z,hz⟩ := S.exists_forced y
  have hh (a) (ha : a ∈ side G x y) : a 2 = z := by
    obtain ⟨ha',h0,h1⟩ := ms.mp ha
    exact (S.next ha' (by rw [h0,h1]; exact h)).unique S (by rw [h1]; exact hz)
  have ht : ((G.neighborFinset z).erase y).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset z y).mpr hz.1.symm),
      G.card_neighborFinset_eq_degree,S.cubic]
  rw [← ht]
  apply card_le_card_of_injOn (fun c => c 3)
  · intro a ha
    obtain ⟨ha',_,h1⟩ := ms.mp ha
    refine mem_erase.mpr ⟨by rw [← h1]; exact ha'.inj.ne (by decide), ?_⟩
    rw [← hh a ha]
    exact (G.mem_neighborFinset _ _).mpr (ha'.step 2)
  · intro a ha b hb he
    obtain ⟨ha',ha0,ha1⟩ := ms.mp ha
    obtain ⟨hb',hb0,hb1⟩ := ms.mp hb
    exact S.by_private ha' hb' (by rw [ha0,ha1]; exact h)
      (ha0.trans hb0.symm) (ha1.trans hb1.symm) he

end Decagon
end

section
/-
# Two nonmatching colors cannot distinguish the local directions

Write the labels of the five nonmatching edges in cyclic order, using the
number of decagons incident with that edge. There are at most two labels.
If they distinguish the two nonmatching directions at one vertex, then
they do so everywhere. Two consecutive labels now determine the next one
by transitivity and three-edge uniqueness. Every cyclic word satisfying
this condition on five positions is constant. This contradicts the
existence of two different decagons through any nonmatching edge.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon

/- Deterministic binary two-letter continuations have no orbit of length five. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma five_letters (w : Fin 5 → Bool)
    (h : ∀ i j, w i = w j → w (i+1) = w (j+1) → w (i+2) = w (j+2)) :
    w 0 = w 1 := by
  have aux : ∀ a b c d e : Bool,
      let v : Fin 5 → Bool := ![a,b,c,d,e]
      (∀ i j, v i = v j → v (i+1) = v (j+1) → v (i+2) = v (j+2)) → v 0 = v 1 :=
    by decide +kernel
  have he : w = ![w 0,w 1,w 2,w 3,w 4] := by funext i; fin_cases i <;> rfl
  rw [he] at h ⊢
  exact aux _ _ _ _ _ h

variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V} [Fintype V]

noncomputable def mark (G : SimpleGraph V) (x y : V) : Bool :=
  decide ((side G x y).card = 1)

lemma mark_map (g : G ≃g G) (x y : V) : mark G (g x) (g y) = mark G x y := by
  unfold mark
  rw [side_map]

lemma mark_symm (G : SimpleGraph V) (x y : V) : mark G x y = mark G y x := by
  unfold mark
  rw [symmetricSide x y]

def Distinct (G : SimpleGraph V) :=
  ∀ x y p q, Forced G x y → G.Adj x p → G.Adj x q →
    p ≠ y → q ≠ y → mark G x p = mark G x q → p = q

section Incidence
variable [DecidableRel G.Adj]

lemma Setup.distinct (S : Setup G) (hs : Star G x y u v)
    (hf : Forced G x y) (hm : mark G x u ≠ mark G x v) : Distinct G := by
  intro z f p q hz hp hq hpf hqf he
  obtain ⟨g,hg⟩ := S.vt z x
  have hy : g f = y := (hz.map S g).unique S (by rw [hg]; exact hf)
  have hport (t : V) (ht : G.Adj z t) (htf : t ≠ f) : g t = u ∨ g t = v := by
    apply (three S.cubic hs.e hs.f hs.g (z := g t) (by rw [← hg]; exact g.map_rel_iff.mpr ht)
      hs.ne1 hs.ne2 hs.ne3).resolve_left
    rw [← hy]
    exact g.injective.ne htf
  have he' : mark G x (g p) = mark G x (g q) := by rw [← hg,mark_map,mark_map]; exact he
  apply g.injective
  rcases hport p hp hpf with hpu|hpv <;> rcases hport q hq hqf with hqu|hqv
  · exact hpu.trans hqu.symm
  · exact (hm (by rw [hpu,hqv] at he'; exact he')).elim
  · exact (hm (by rw [hpv,hqu] at he'; exact he'.symm)).elim
  · exact hpv.trans hqv.symm

/-- Knowing the label before and after a matching edge uniquely specifies
the adjacent nonmatching edges once the root of that edge is fixed. -/
lemma Setup.by_marks (S : Setup G) (hd : Distinct G)
    (ha : Good G a) (hb : Good G b)
    (hf : Forced G (a 0) (a 1)) (hf' : Forced G (b 0) (b 1)) (h0 : a 0 = b 0)
    (hp : mark G (a 0) (a 9) = mark G (b 0) (b 9))
    (hq : mark G (a 1) (a 2) = mark G (b 1) (b 2)) : a = b := by
  have h1 := hf.unique S (u := b 1) (by rw [h0]; exact hf')
  refine S.by_pair ha hb hf h0 ?_ ?_ h1
  · refine hd _ _ _ _ hf (ha.step 9).symm ?_ (ha.inj.ne (by decide)) ?_ ?_
    · rw [h0]; exact (hb.step 9).symm
    · rw [h1]; exact hb.inj.ne (by decide)
    · rw [hp,h0]
  · refine hd _ _ _ _ (hf.symm S) (ha.step 1) ?_ (ha.inj.ne (by decide)) ?_ ?_
    · rw [h1]; exact hb.step 1
    · rw [h0]; exact hb.inj.ne (by decide)
    · rw [hq,h1]

lemma Setup.next_mark (S : Setup G) (hd : Distinct G)
    (ha : Good G a) (hb : Good G b)
    (hf : Forced G (a 0) (a 1)) (hf' : Forced G (b 0) (b 1))
    (hp : mark G (a 0) (a 9) = mark G (b 0) (b 9))
    (hq : mark G (a 1) (a 2) = mark G (b 1) (b 2)) :
    mark G (a 3) (a 4) = mark G (b 3) (b 4) := by
  obtain ⟨g,hg⟩ := S.vt (a 0) (b 0)
  have he : g ∘ a = b := by
    refine S.by_marks hd (ha.map g) hb (hf.map S g) hf' hg ?_ ?_
    · simpa only [comp_apply,mark_map] using hp
    · simpa only [comp_apply,mark_map] using hq
  rw [← he,comp_apply,comp_apply,mark_map]

end Incidence

/-- A matching root at position 2i exposes the ordered pair of preceding
and following marks at i and i+1 in the five-letter word. -/
def slot (i : Fin 5) : Fin 10 := ⟨2*i.val,by omega⟩

noncomputable def word (G : SimpleGraph V) (c : Ring V) (i : Fin 5) : Bool :=
  mark G (c (slot i)) (c (9 + slot i))

lemma word_next (G : SimpleGraph V) (c : Ring V) (i : Fin 5) :
    word G c (i+1) = mark G (c (1+slot i)) (c (2+slot i)) := by
  rw [mark_symm]
  fin_cases i <;> rfl

lemma word_second (G : SimpleGraph V) (c : Ring V) (i : Fin 5) :
    word G c (i+2) = mark G (c (3+slot i)) (c (4+slot i)) := by
  rw [mark_symm]
  fin_cases i <;> rfl

variable [DecidableRel G.Adj] in
lemma Setup.constant_mark (S : Setup G) (hd : Distinct G)
    (hc : Good G c) (hf : Forced G (c 0) (c 1)) :
    mark G (c 0) (c 9) = mark G (c 1) (c 2) := by
  have rot (i : Fin 5) : Forced G (atIndex c (slot i) 0) (atIndex c (slot i) 1) := by
    unfold atIndex
    rw [zero_add,add_comm 1]
    exact (S.alternating hc hf _).mpr (by fin_cases i <;> decide)
  have hw : word G c 0 = word G c 1 := by
    apply five_letters
    intro i j hi hj
    rw [word_next,word_next] at hj
    rw [word_second,word_second]
    apply S.next_mark hd (hc.atIndex (slot i)) (hc.atIndex (slot j)) (rot i) (rot j) _ hj
    simpa only [atIndex,zero_add,word] using hi
  rw [show (1 : Fin 5) = 0 + 1 from rfl,word_next] at hw
  exact hw

end Decagon
end

section
/-
# The two possible multiplicities for alternating decagons

Every nonmatching edge belongs to one decagon, or every nonmatching edge
belongs to two. In the latter case every pair of nonmatching edges on
the two sides of a matching edge extends to a unique decagon.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V} [Fintype V] [DecidableRel G.Adj]

lemma Setup.distinct_one (S : Setup G) (hd : Distinct G)
    (hx : G.Adj x y) (hn : ¬ Forced G x y) : (side G x y).card = 1 := by
  have hle : (side G x y).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha',ha0,ha1⟩ := ms.mp ha
    obtain ⟨hb',hb0,hb1⟩ := ms.mp hb
    have hfa := S.next ha' (by rw [ha0,ha1]; exact hn)
    have hfb := S.next hb' (by rw [hb0,hb1]; exact hn)
    have hp : mark G (shift a 0) (shift a 9) = mark G (shift b 0) (shift b 9) := by
      change mark G (a 1) (a 0) = mark G (b 1) (b 0)
      rw [ha0,hb0,ha1,hb1]
    have hq := (S.constant_mark hd ha'.shift hfa).symm.trans
      (hp.trans (S.constant_mark hd hb'.shift hfb))
    have he := S.by_marks hd ha'.shift hb'.shift hfa hfb (ha1.trans hb1.symm) hp hq
    funext i
    simpa [shift] using congrFun he (i-1)
  exact le_antisymm hle (card_pos.mpr (S.used _ _ hx))

/-- The private-edge multiplicity is uniform, and is one or two. -/
theorem Setup.private_dichotomy (S : Setup G) :
    (∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 1) ∨
    (∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 2) := by
  by_cases h : ∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 1
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨x,y,hxy,hn,hc⟩ := h
  intro u v huv hnv
  have hle := S.private_le_two hnv
  have hp := card_pos.mpr (S.used _ _ huv)
  by_contra hn2
  have ho : (side G u v).card = 1 := by omega
  obtain ⟨g,hg⟩ := S.vt x u
  obtain ⟨f,hf⟩ := S.exists_forced u
  have hgy : G.Adj u (g y) := by rw [← hg]; exact g.map_rel_iff.mpr hxy
  have hne : (side G u (g y)).card ≠ 1 := by rw [← hg,side_map]; exact hc
  have hfg : f ≠ g y := by
    intro he
    rw [he,← hg] at hf
    apply hn
    simpa using hf.map S g.symm
  have hfv : f ≠ v := fun he => hnv (he ▸ hf)
  have hgv : g y ≠ v := fun he => hne (by rw [he]; exact ho)
  have hs : Star G u f (g y) v := ⟨hf.1,hgy,huv,hfg,hfv,hgv⟩
  have hd := S.distinct hs hf (by simp [mark,hne,ho])
  exact hc (S.distinct_one hd hxy hn)

/-- In the double-multiplicity case all two-sided choices through a
matching edge occur. -/
lemma Setup.all_pairs (S : Setup G)
    (hq : ∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 2)
    (hf : Forced G x y) (hx : G.Adj x u) (hy : G.Adj y v)
    (hu : u ≠ y) (hv : v ≠ x) :
    ∃ c : Ring V, Good G c ∧ c 0 = x ∧ c 1 = y ∧ c 9 = u ∧ c 2 = v := by
  have hn : ¬ Forced G u x := fun hh => hu ((hh.symm S).unique S hf)
  have hm (a) (ha : a ∈ side G u x) : a 2 = y := by
    obtain ⟨ha',h0,h1⟩ := ms.mp ha
    exact (S.next ha' (by rw [h0,h1]; exact hn)).unique S (by rw [h1]; exact hf)
  have he : (side G u x).image (fun c => c 3) = (G.neighborFinset y).erase x := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨ha',_,h1⟩ := ms.mp ha
      refine mem_erase.mpr ⟨by rw [← h1]; exact ha'.inj.ne (by decide),?_⟩
      rw [← hm a ha]
      exact (G.mem_neighborFinset _ _).mpr (ha'.step 2)
    · have hin : Set.InjOn (fun c : Ring V => c 3) (side G u x) := by
        intro a ha b hb heq
        obtain ⟨ha',ha0,ha1⟩ := ms.mp ha
        obtain ⟨hb',hb0,hb1⟩ := ms.mp hb
        exact S.by_private ha' hb' (by rw [ha0,ha1]; exact hn)
          (ha0.trans hb0.symm) (ha1.trans hb1.symm) heq
      rw [card_image_of_injOn hin,hq _ _ hx.symm hn,
        card_erase_of_mem ((G.mem_neighborFinset y x).mpr hf.1.symm),
        G.card_neighborFinset_eq_degree,S.cubic]
  have hv' : v ∈ (G.neighborFinset y).erase x :=
    mem_erase.mpr ⟨hv,(G.mem_neighborFinset _ _).mpr hy⟩
  rw [← he] at hv'
  obtain ⟨a,ha,h3⟩ := mem_image.mp hv'
  obtain ⟨ha',h0,h1⟩ := ms.mp ha
  exact ⟨shift a,ha'.shift,h1,hm a ha,h0,h3⟩

end Decagon
end

section
/-
# Exterior paths along a decagon

A detour replaces a three-edge segment of a central decagon by the
complementary seven-edge arc of another decagon. At each endpoint
the complementary arc must leave via the third edge.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon
namespace Exterior
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {i j : Fin 10}

/-- An oriented arm leaves the central decagon at position i. -/
structure Arm (G : SimpleGraph V) (c a : Ring V) (i : Fin 10) : Prop where
  good : Good G a
  origin : a 0 = c i
  forward : a 1 ≠ c (1+i)
  backward : a 1 ≠ c (9+i)

structure Detour (G : SimpleGraph V) (c a : Ring V) (i : Fin 10) : Prop where
  left : Arm G c (flip a) i
  right : Arm G c (atIndex a 3) (3+i)

def interior (a : Ring V) (u : Fin 6) : V := a ⟨4+u.val,by omega⟩

def fromLeft (u : Fin 6) : Fin 10 := ⟨6-u.val,by omega⟩
def fromRight (u : Fin 6) : Fin 10 := ⟨1+u.val,by omega⟩

lemma at_left (a : Ring V) (u : Fin 6) : flip a (fromLeft u) = interior a u := by
  fin_cases u <;> rfl

lemma at_right (a : Ring V) (u : Fin 6) :
    atIndex a 3 (fromRight u) = interior a u := by
  fin_cases u <;> rfl

lemma Arm.avoids (hg : Girth G) (hc : Good G c) (h : Arm G c a i)
    (k : Fin 10) (hl : 0 < k.val) (hu : k.val ≤ 4) (j : Fin 10) :
    a k ≠ c j := by
  by_cases he : j = i
  · subst j
    rw [← h.origin]
    exact h.good.inj.ne (by omega)
  have hh : ∀ i j : Fin 10, j ≠ i →
      (j-i ≠ 0 ∧ (j-i).val ≤ 5) ∨ (i-j ≠ 0 ∧ (i-j).val ≤ 5) := by decide
  rcases hh i j he with hd|hd
  · have ha := h.good.apart (hc.atIndex i) hg (by simpa [atIndex] using h.origin)
      h.forward k (j-i) (by omega) hd.1 (by omega)
    simpa only [atIndex, sub_add_cancel] using ha
  · have ha := h.good.apart (hc.atIndex i).flip hg
      (by simpa [flip,atIndex] using h.origin) h.backward k (i-j)
      (by omega) hd.1 (by omega)
    simpa only [flip,atIndex,neg_sub,sub_add_cancel] using ha

lemma Detour.avoids (hg : Girth G) (hc : Good G c) (h : Detour G c a i)
    (u : Fin 6) (j : Fin 10) : interior a u ≠ c j := by
  by_cases he : u.val < 3
  · rw [← at_right]
    exact h.right.avoids hg hc _ (by simp [fromRight]) (by simp [fromRight]; omega) j
  · rw [← at_left]
    exact h.left.avoids hg hc _ (by simp [fromLeft]) (by simp [fromLeft]; omega) j

lemma Detour.inj (h : Detour G c a i) : Injective (interior a) := by
  intro u v he
  rw [← at_right, ← at_right] at he
  have hh := h.right.good.inj he
  apply Fin.ext
  simpa [fromRight] using congrArg Fin.val hh

lemma join {p q : ℕ → V} {m n : ℕ} (hp : Path G p m) (hq : Path G q n)
    (hm : 0 < m) (he : p m = q 0) (hn : p (m-1) ≠ q 1) :
    ∃ f : ℕ → V, Path G f (m+n) ∧ f 0 = p 0 ∧ f 1 = p 1 ∧ f (m+n) = q n := by
  let f := fun i => if i < m then p i else q (i-m)
  have h1 (i) (hi : i ≤ m) : f i = p i := by
    rcases hi.eq_or_lt with rfl|hh
    · simp [f,he]
    · simp [f,hh]
  have h2 (i) (hi : m ≤ i) : f i = q (i-m) := by simp [f, not_lt.mpr hi]
  refine ⟨f,?_,h1 0 (by omega),h1 1 hm,by rw [h2 _ (by omega),Nat.add_sub_cancel_left]⟩
  constructor
  · intro i hi
    by_cases h : i < m
    · rw [h1 _ h.le,h1 _ h]
      exact hp.step _ h
    · rw [h2 _ (by omega), h2 _ (by omega), show i+1-m=i-m+1 by omega]
      exact hq.step _ (by omega)
  · intro i hi
    by_cases h : i+2 ≤ m
    · rw [h1 _ (by omega),h1 _ h]
      exact hp.nb _ (by omega)
    by_cases h' : m ≤ i
    · rw [h2 _ h',h2 _ (by omega),show i+2-m=i-m+2 by omega]
      exact hq.nb _ (by omega)
    rw [h1 _ (by omega), h2 _ (by omega),show i+2-m=1 by omega,
      show i=m-1 by omega]
    exact hn

/-- If two exterior vertices were identified, the two arms and a short
intervening arc on the central decagon would violate the girth bound. -/
lemma Arm.apart_forward (hg : Girth G) (hc : Good G c)
    (ha : Arm G c a i) (hb : Arm G c b j) (k l : Fin 10)
    (hk : 0 < k.val) (hl : 0 < l.val) (hij : i ≠ j)
    (h : k.val + l.val + (j-i).val < 10) : a k ≠ b l := by
  have hd : 0 < (j-i).val := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hij.symm)
  have hor : atIndex c i (↑(j-i).val) = b 0 := by
    simpa [atIndex] using hb.origin.symm
  have hpre : atIndex c i (↑((j-i).val-1)) ≠ b 1 := by
    have ht : ∀ i j : Fin 10, i ≠ j →
        (↑((j-i).val-1) : Fin 10)+i = 9+j := by decide
    unfold atIndex
    rw [ht i j hij]
    exact hb.backward.symm
  obtain ⟨p,hp,h0,h1,he⟩ := join ((hc.atIndex i).path (j-i).val) (hb.good.path l.val)
    hd hor (by simpa using hpre)
  have hx := Path.fork hg (ha.good.path k.val) hp
    (by simpa [atIndex] using ha.origin.trans (by simpa [atIndex] using h0.symm))
    (by rw [h1]; simpa [atIndex] using ha.forward) hk (by omega) (by omega)
  rw [he] at hx
  simpa using hx

end Exterior
end Decagon
end

section
/-
# Any two detours across different private edges are disjoint

One route through the central decagon always connects two interior vertices
in at most nine steps. The route begins and ends along the chosen detours.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Exterior
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {i j : Fin 10}

def near (i j k l : Fin 10) : Prop := i ≠ j ∧
  (k.val + l.val + (j-i).val < 10 ∨ l.val + k.val + (i-j).val < 10)

instance (i j k l : Fin 10) : Decidable (near i j k l) := by
  unfold near
  infer_instance

lemma Arm.apart (hg : Girth G) (hc : Good G c)
    (ha : Arm G c a i) (hb : Arm G c b j) (k l : Fin 10)
    (hk : 0 < k.val) (hl : 0 < l.val) (h : near i j k l) : a k ≠ b l := by
  rcases h with ⟨hn,h|h⟩
  · exact ha.apart_forward hg hc hb _ _ hk hl hn h
  · exact (hb.apart_forward hg hc ha _ _ hl hk hn.symm h).symm

def start : Fin 4 → Fin 10 := ![0,2,6,8]

/- Four possible pairs of endpoints and two possible orientations of
the intervening central arc suffice for every pair of interior points. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma close_enough : ∀ m n : Fin 4, m ≠ n → ∀ u v : Fin 6,
    near (start m) (start n) (fromLeft u) (fromLeft v) ∨
    near (start m) (3+start n) (fromLeft u) (fromRight v) ∨
    near (3+start m) (start n) (fromRight u) (fromLeft v) ∨
    near (3+start m) (3+start n) (fromRight u) (fromRight v) :=
  by decide +kernel

lemma Detour.apart (hg : Girth G) (hc : Good G c)
    {m n : Fin 4} (hm : m ≠ n) (ha : Detour G c a (start m))
    (hb : Detour G c b (start n)) (u v : Fin 6) :
    interior a u ≠ interior b v := by
  have hL : ∀ u : Fin 6, 0 < (fromLeft u).val := by decide
  have hR : ∀ u : Fin 6, 0 < (fromRight u).val := by decide
  rcases close_enough m n hm u v with h|h|h|h
  · rw [← at_left,← at_left]
    exact ha.left.apart hg hc hb.left _ _ (hL _) (hL _) h
  · rw [← at_left,← at_right]
    exact ha.left.apart hg hc hb.right _ _ (hL _) (hR _) h
  · rw [← at_right,← at_left]
    exact ha.right.apart hg hc hb.left _ _ (hR _) (hL _) h
  · rw [← at_right,← at_right]
    exact ha.right.apart hg hc hb.right _ _ (hR _) (hR _) h

abbrev Tag := Fin 10 ⊕ (Fin 4 × Fin 6)

def put (c : Ring V) (A : Fin 4 → Ring V) : Tag → V
  | .inl i => c i
  | .inr (m,u) => interior (A m) u

lemma put_inj (hg : Girth G) (hc : Good G c) {A : Fin 4 → Ring V}
    (ha : ∀ m, Detour G c (A m) (start m)) : Injective (put c A) := by
  rintro (i|⟨m,u⟩) (j|⟨n,v⟩) he
  · exact congrArg Sum.inl (hc.inj he)
  · exact ((ha n).avoids hg hc v i he.symm).elim
  · exact ((ha m).avoids hg hc u j he).elim
  · by_cases hm : m = n
    · subst n
      exact congrArg (fun z => Sum.inr (m,z)) ((ha m).inj he)
    · exact ((ha m).apart hg hc hm (ha n) u v he).elim

end Decagon.Exterior
end

section
/-
# Four decagon detours force a 32-cycle

Fix a decagon with matching edges at even positions. For each private
edge there is another decagon agreeing on the surrounding three-edge
segment. Replace the segments beginning at 0, 2, 6, 8 by their seven-edge
detours and join them using four edges of the central decagon. The two
overlapping segments at either end are joined in reverse order.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

namespace Exterior
variable {i : Fin 10}

lemma Detour.enter (h : Detour G c a i) : G.Adj (c i) (interior a 5) := by
  rw [← h.left.origin]
  exact h.left.good.step 0

lemma Detour.exit (h : Detour G c a i) : G.Adj (interior a 0) (c (3+i)) := by
  rw [← h.right.origin]
  exact (h.right.good.step 0).symm

def order : Fin 32 → Tag :=
  ![.inl 0, .inr (0,5), .inr (0,4), .inr (0,3), .inr (0,2), .inr (0,1), .inr (0,0), .inl 3,
    .inl 2, .inr (1,5), .inr (1,4), .inr (1,3), .inr (1,2), .inr (1,1), .inr (1,0), .inl 5,
    .inl 6, .inr (2,5), .inr (2,4), .inr (2,3), .inr (2,2), .inr (2,1), .inr (2,0), .inl 9,
    .inl 8, .inr (3,5), .inr (3,4), .inr (3,3), .inr (3,2), .inr (3,1), .inr (3,0), .inl 1]

set_option maxRecDepth 20000 in
lemma order_inj : Injective order := by decide

lemma cycle32 (hg : Girth G) (hc : Good G c) {A : Fin 4 → Ring V}
    (ha : ∀ m, Detour G c (A m) (start m)) : cycleGraph 32 ⊑ G := by
  apply makeCycle _ ((put_inj hg hc ha).comp order_inj)
  intro i
  fin_cases i
  · exact (ha 0).enter
  · exact (ha 0).left.good.step 1
  · exact (ha 0).left.good.step 2
  · exact (ha 0).left.good.step 3
  · exact (ha 0).left.good.step 4
  · exact (ha 0).left.good.step 5
  · exact (ha 0).exit
  · exact (hc.step 2).symm
  · exact (ha 1).enter
  · exact (ha 1).left.good.step 1
  · exact (ha 1).left.good.step 2
  · exact (ha 1).left.good.step 3
  · exact (ha 1).left.good.step 4
  · exact (ha 1).left.good.step 5
  · exact (ha 1).exit
  · exact hc.step 5
  · exact (ha 2).enter
  · exact (ha 2).left.good.step 1
  · exact (ha 2).left.good.step 2
  · exact (ha 2).left.good.step 3
  · exact (ha 2).left.good.step 4
  · exact (ha 2).left.good.step 5
  · exact (ha 2).exit
  · exact (hc.step 8).symm
  · exact (ha 3).enter
  · exact (ha 3).left.good.step 1
  · exact (ha 3).left.good.step 2
  · exact (ha 3).left.good.step 3
  · exact (ha 3).left.good.step 4
  · exact (ha 3).left.good.step 5
  · exact (ha 3).exit
  · exact (hc.step 0).symm

end Exterior

open Exterior
variable [Fintype V] [DecidableRel G.Adj]

lemma Setup.other (S : Setup G)
    (hq : ∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 2)
    (hc : Good G c) (hf : Forced G (c 0) (c 1)) :
    ∃ a : Ring V, Good G a ∧ a 0 = c 0 ∧ a 1 = c 1 ∧ a 2 = c 2 ∧ a 3 = c 3 ∧
      a 9 ≠ c 9 ∧ a 4 ≠ c 4 := by
  obtain ⟨w,hw,hw1,hw9⟩ := fourth S.cubic (hc.step 0) (hc.step 9).symm
    (hc.inj.ne (by decide))
  obtain ⟨a,ha,h0,h1,h9,h2⟩ := S.all_pairs hq hf hw (hc.step 1) hw1.symm
    (hc.inj.ne (by decide))
  have hfa : Forced G (a 0) (a 1) := by rw [h0,h1]; exact hf
  have h3 := (S.two ha hfa).unique S (u := c 3) (by rw [h2]; exact S.two hc hf)
  have h9' : a 9 ≠ c 9 := by rw [h9]; exact hw9.symm
  refine ⟨a,ha,h0,h1,h2,h3,h9',?_⟩
  intro h4
  have he := S.by_pair (ha.atIndex 2) (hc.atIndex 2) (S.two ha hfa) h2 h1 h4 h3
  exact h9' (congrFun he 7)

lemma Setup.detour (S : Setup G)
    (hq : ∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 2)
    (hc : Good G c) (hf : Forced G (c 0) (c 1)) (m : Fin 4) :
    ∃ a : Ring V, Detour G c a (start m) := by
  have hff : Forced G (atIndex c (start m) 0) (atIndex c (start m) 1) := by
    unfold atIndex
    rw [zero_add, add_comm 1]
    exact (S.alternating hc hf _).mpr (by fin_cases m <;> decide)
  obtain ⟨a,ha,h0,h1,h2,h3,h9,h4⟩ := S.other hq (hc.atIndex _) hff
  refine ⟨a, ⟨ha.flip, ?_, ?_, h9⟩, ⟨ha.atIndex 3, ?_, ?_, ?_⟩⟩
  · simpa [flip,atIndex] using h0
  · change a 9 ≠ atIndex c (start m) 1
    rw [← h1]
    exact ha.inj.ne (by decide)
  · exact h3
  · rw [← add_assoc]
    exact h4
  · rw [← add_assoc]
    change a 4 ≠ atIndex c (start m) 2
    rw [← h2]
    exact ha.inj.ne (by decide)

/-- In the double-multiplicity branch the explicit patch forces C32. -/
theorem Setup.double_cycle32 (S : Setup G)
    (hq : ∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 2) :
    cycleGraph 32 ⊑ G := by
  obtain ⟨x,_⟩ := S.missing
  obtain ⟨y,hf⟩ := S.exists_forced x
  obtain ⟨c,hc⟩ := S.used x y hf.1
  obtain ⟨hc',h0,h1⟩ := ms.mp hc
  have hff : Forced G (c 0) (c 1) := by rw [h0,h1]; exact hf
  choose A hA using S.detour hq hc' hff
  exact Exterior.cycle32 S.girth hc' hA

theorem Setup.single_or_cycle32 (S : Setup G) :
    (∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 1) ∨ cycleGraph 32 ⊑ G :=
  S.private_dichotomy.imp_right (S.double_cycle32)

end Decagon
end

section
/-
# Length choices on a ring of decagons

Consecutive decagons share a single matching edge. A path through one
decagon takes the short or the long arc between the two matching edges,
excluding those edges. Switching the arc changes both ends. The shared
edge is traversed precisely when the chosen ends disagree.

The two end decagons have short lengths 1 or 3. Between them are m ≥ 1
decagons with short length 1, and all junctions between these m decagons
traverse the shared edge in the all-short configuration. The three other
junctions are unrestricted. This module proves the arithmetic alone.
-/

namespace DecagonDyadic

/-- A true gap has short length 3. A true choice takes the complementary arc. -/
def arc (gap choice : Bool) : ℕ :=
  if gap then (if choice then 5 else 3) else (if choice then 7 else 1)

/-- The sign records whether the two short arcs need the shared edge. -/
def seam (sign x y : Bool) : ℕ :=
  if x = y then sign.toNat else (!sign).toNat

/-- Traverse remaining inner decagons and the last junction, excluding the right end arc. -/
def spine (right q : Bool) : Bool → List Bool → ℕ
  | x, [] => seam q x right
  | x, y :: ys => seam true x y + arc false y + spine right q y ys

/-- The complete length for end gaps a,b, junctions p,q,t and choices A,B,xs.
The empty inner list is excluded from the theorem. -/
def cost (a b p q t A B : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => arc a A + seam p A x + arc false x + spine B q x xs +
      arc b B + seam t B A

def base (m : ℕ) (a b p q t : Bool) : ℕ :=
  cost a b p q t false false (List.replicate m false)

private lemma spine_zero (B q : Bool) (m : ℕ) :
    spine B q false (List.replicate m false) = 2*m + seam q false B := by
  induction m with
  | zero => simp [spine]
  | succ m ih =>
    change 2 + spine B q false (List.replicate m false) = _
    rw [ih]
    omega

lemma base_formula {m : ℕ} (hm : 1 ≤ m) (a b p q t : Bool) :
    base m a b p q t = 2*m - 1 + arc a false + arc b false +
      seam p false false + seam q false false + seam t false false := by
  cases m with
  | zero => omega
  | succ n =>
    unfold base
    rw [List.replicate_succ, cost, spine_zero]
    change _ + _ + 1 + _ + _ + _ = _
    omega

lemma base_bound {m : ℕ} (hm : 1 ≤ m) (a b p q t : Bool) :
    base m a b p q t ≤ 2*m + 8 := by
  have ha : ∀ a, arc a false ≤ 3 := by decide
  have hs : ∀ p, seam p false false ≤ 1 := by decide
  rw [base_formula hm]
  have := ha a
  have := ha b
  have := hs p
  have := hs q
  have := hs t
  omega

/-- Isolated long arcs separated by one short arc each. -/
private def marks : ℕ → List Bool → List Bool
  | 0, xs => xs
  | j+1, xs => true :: false :: marks j xs

private lemma marks_length (j : ℕ) (xs : List Bool) :
    (marks j xs).length = 2*j + xs.length := by
  induction j with
  | zero => simp [marks]
  | succ j ih =>
    rw [marks, List.length_cons, List.length_cons, ih]
    omega

private lemma marks_cost (B q : Bool) (j : ℕ) (xs : List Bool) :
    spine B q false (marks j xs) = 8*j + spine B q false xs := by
  induction j with
  | zero => simp [marks]
  | succ j ih =>
    change 7 + (1 + spine B q false (marks j xs)) = _
    rw [ih]
    omega

private lemma run_cost (B q : Bool) (k z : ℕ) :
    spine B q true (List.replicate k true ++ (false :: List.replicate z false)) =
      8*k + 1 + (2*z + seam q false B) := by
  induction k with
  | zero =>
    change 1 + spine B q false (List.replicate z false) = _
    rw [spine_zero]
  | succ k ih =>
    change 8 + spine B q true (List.replicate k true ++ (false :: List.replicate z false)) = _
    rw [ih]
    omega

/-- A short arc, j isolated long arcs, one run of k+1 long arcs, and z+1 short arcs. -/
private def block (j k z : ℕ) :=
  false :: marks j (true :: (List.replicate k true ++ (false :: List.replicate z false)))

private lemma block_length (j k z : ℕ) :
    (block j k z).length = 2*j+k+3+z := by
  simp only [block, List.length_cons, marks_length, List.length_append, List.length_replicate]
  omega

private lemma block_cost {m j k z : ℕ} (hm : 2*j+k+3+z = m) (a b p q t : Bool) :
    cost a b p q t false false (block j k z) = base m a b p q t + 2*(2*j+3*k+2) := by
  rw [base_formula (by omega), block, cost, marks_cost, spine, run_cost]
  have h0 : arc false false = 1 := rfl
  have h1 : arc false true = 7 := rfl
  have h2 : seam true false true = 0 := rfl
  omega

private lemma fit {m d : ℕ} (lo : 4 ≤ d) (hi : d+13 ≤ 3*m) :
    ∃ j k z : ℕ, 2*j+k+3+z = m ∧ 2*j+3*k+2 = d := by
  by_cases h0 : d % 3 = 0
  · refine ⟨2, d/3-2, m-(d/3+5), ?_, ?_⟩ <;> omega
  by_cases h1 : d % 3 = 1
  · refine ⟨1, d/3-1, m-(d/3+4), ?_, ?_⟩ <;> omega
  · refine ⟨0, d/3, m-(d/3+3), ?_, ?_⟩ <;> omega

/-- Every even gain from 8 through 6m−26 can be attained without altering the end choices. -/
lemma fill {m d : ℕ} (a b p q t : Bool) (lo : 4 ≤ d) (hi : d+13 ≤ 3*m) :
    ∃ xs : List Bool, xs.length = m ∧
      cost a b p q t false false xs = base m a b p q t + 2*d := by
  obtain ⟨j,k,z,h,h'⟩ := fit lo hi
  exact ⟨block j k z, (block_length j k z).trans h, by rw [block_cost h, h']⟩

/-- For m ≥ 12 the interval of gains reaches the next power of two. -/
theorem large {m : ℕ} (hm : 12 ≤ m) (a b p q t : Bool)
    (he : base m a b p q t % 2 = 0) :
    ∃ xs : List Bool, xs.length = m ∧ ∃ e : ℕ, 2 ≤ e ∧
      cost a b p q t false false xs = 2^e := by
  let L := base m a b p q t
  let e := Nat.log 2 (L+7)
  have h1 : 1 ≤ e := Nat.le_log_of_pow_le (by decide) (by change 2 ≤ L+7; omega)
  have h2 : 2^e ≤ L+7 := Nat.pow_log_le_self 2 (by omega)
  have h3 : L+7 < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [Nat.pow_succ] at h3
  have h4 : L ≤ 2*m+8 := base_bound (by omega) a b p q t
  change L % 2 = 0 at he
  obtain ⟨xs,hlen,hcost⟩ := fill (m := m) (d := 2^e - L/2) a b p q t (by omega) (by omega)
  refine ⟨xs,hlen,e+1,by omega,?_⟩
  rw [hcost, Nat.pow_succ]
  change L + 2 * (2^e - L/2) = _
  omega


/- The finite table supplies choices for the eleven small values of m.
The key bits are a,b,p,q,t in increasing significance. The answer bits
are the two end choices followed by the inner choices in traversal order.
Every entry needed in the proof is verified by the kernel below. -/
private def masks : ℕ → List ℕ
  | 1 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
  | 3 => [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 3]
  | 4 => [0, 0, 0, 0, 0, 4, 2, 1, 0, 1, 8, 2, 0, 0, 0, 0, 0, 8, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 15, 15, 0]
  | 5 => [0, 0, 0, 0, 4, 1, 13, 0, 8, 14, 2, 0, 0, 0, 0, 0, 8, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 15]
  | 6 => [0, 0, 0, 0, 7, 0, 0, 13, 13, 0, 0, 13, 0, 0, 0, 0, 7, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 21, 13]
  | 7 => [0, 0, 0, 0, 0, 7, 7, 21, 0, 13, 14, 12, 0, 0, 0, 0, 0, 7, 7, 12, 0, 0, 0, 0, 0, 0, 0, 0, 11, 7, 7, 12]
  | 8 => [0, 0, 0, 0, 41, 6, 5, 7, 42, 6, 5, 20, 0, 0, 0, 0, 3, 6, 12, 7, 0, 0, 0, 0, 0, 0, 0, 0, 22, 11, 5, 7]
  | 9 => [0, 0, 0, 0, 3, 12, 9, 5, 3, 10, 20, 5, 0, 0, 0, 0, 6, 3, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 9, 5]
  | 10 => [0, 0, 0, 0, 9, 2, 3, 9, 10, 3, 1, 4, 0, 0, 0, 0, 5, 40, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3, 3, 4]
  | 11 => [0, 0, 0, 0, 2, 9, 1, 2, 1, 2, 4, 1, 0, 0, 0, 0, 40, 2, 1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 191, 2, 1, 3]
  | _ => []

private def mask (m : ℕ) (a b p q t : Bool) : ℕ :=
  ((masks m)[a.toNat + 2*b.toNat + 4*p.toNat + 8*q.toNat + 16*t.toNat]?).getD 0

private def bit (x : ℕ) : Bool := decide (x % 2 = 1)

private def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => bit n :: bits k (n/2)

private lemma bit_count (m n : ℕ) : (bits m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => rw [bits, List.length_cons, ih]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
private lemma small_table : ∀ m : Fin 12, ∀ a b p q t : Bool,
    1 ≤ m.val → base m.val a b p q t % 2 = 0 →
    let v := mask m.val a b p q t
    let z := cost a b p q t (bit v) (bit (v/2)) (bits m.val (v/4))
    z ≤ 10 ∨ z = 16 ∨ z = 32 ∨ z = 64 := by decide +kernel

/-- One concrete choice gives a length at most ten or a dyadic length.
No upper bound on the number of decagons is needed. -/
theorem select {m : ℕ} (hm : 1 ≤ m) (a b p q t : Bool)
    (he : base m a b p q t % 2 = 0) :
    ∃ (A B : Bool) (xs : List Bool), xs.length = m ∧
      (cost a b p q t A B xs ≤ 10 ∨
        ∃ e : ℕ, 2 ≤ e ∧ cost a b p q t A B xs = 2^e) := by
  by_cases h : 12 ≤ m
  · obtain ⟨xs,hlen,hex⟩ := large h a b p q t he
    exact ⟨false,false,xs,hlen,Or.inr hex⟩
  let v := mask m a b p q t
  refine ⟨bit v,bit (v/2),bits m (v/4),bit_count _ _,?_⟩
  rcases small_table ⟨m,by omega⟩ a b p q t hm he with h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨4,by decide,h⟩
  · exact Or.inr ⟨5,by decide,h⟩
  · exact Or.inr ⟨6,by decide,h⟩

end DecagonDyadic
end

section
/-
# An induced ring of decagon supports

Assume every nonmatching edge lies on exactly one decagon. Start with
a matching edge, follow a single nonmatching edge to the next matching
edge and traverse it. Then switch to the other decagon and repeat.
The earliest intersection, minimized over starting times, closes a ring
in which non-neighboring supports are disjoint.
-/

open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Two
variable {V : Type} {G : SimpleGraph V} [Fintype V]

def Single (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y → ¬ Forced G x y → (side G x y).card = 1

lemma Single.equal (Q : Single G) {a b : Ring V} (ha : Good G a) (hb : Good G b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (hm : ¬ Forced G (a 0) (a 1)) : a = b := by
  have ha' : a ∈ side G (a 0) (a 1) := ms.mpr ⟨ha,rfl,rfl⟩
  have hb' : b ∈ side G (a 0) (a 1) := ms.mpr ⟨hb,h0.symm,h1.symm⟩
  exact Finset.card_le_one_iff.mp (Q _ _ (ha.step 0) hm).le ha' hb'

/-- Oriented decagon whose first edge is in the perfect matching. -/
structure Face (G : SimpleGraph V) [Fintype V] where
  c : Ring V
  ok : Good G c
  first : Forced G (c 0) (c 1)

def Face.car (A : Face G) := Set.range A.c

lemma Face.mem (A : Face G) (i : Fin 10) : A.c i ∈ A.car := ⟨i,rfl⟩

omit [Fintype V] in
lemma rot_range (a : Ring V) (i : Fin 10) : Set.range (atIndex a i) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j+i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j-i,by simp [atIndex]⟩

omit [Fintype V] in
lemma flip_range (a : Ring V) : Set.range (flip a) = Set.range a := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨-j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨-j,by simp [flip]⟩

variable [DecidableRel G.Adj]

lemma orient (S : Setup G) (A : Face G) {x y : V} (hx : x ∈ A.car)
    (hf : Forced G x y) :
    ∃ B : Face G, B.car = A.car ∧ B.c 0 = x ∧ B.c 1 = y := by
  obtain ⟨i,rfl⟩ := hx
  have h0 : atIndex A.c i 0 = A.c i := by simp [atIndex]
  have h := A.ok.atIndex i
  rcases hf.contains S h h0 with h1|h9
  · exact ⟨⟨_,h,by rw [h0,h1]; exact hf⟩,rot_range A.c i,h0,h1⟩
  · have h1 : flip (atIndex A.c i) 1 = y := h9
    have hf' : Forced G (flip (atIndex A.c i) 0) (flip (atIndex A.c i) 1) := by
      change Forced G (atIndex A.c i 0) _
      rw [h0,h1]; exact hf
    exact ⟨⟨_,h.flip,hf'⟩,(flip_range _).trans (rot_range A.c i),h0,h1⟩

lemma paired (S : Setup G) (A : Face G) {x y : V} (hx : x ∈ A.car)
    (hf : Forced G x y) : y ∈ A.car := by
  obtain ⟨B,hB,_,h1⟩ := orient S A hx hf
  rw [← hB,← h1]
  exact B.mem 1

lemma separate (S : Setup G) (Q : Single G) (A B : Face G)
    (h0 : A.c 0 = B.c 0) (h1 : A.c 1 = B.c 1) (hd : A.c 2 ≠ B.c 2)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = A.c 0 ∨ x = A.c 1 := by
  have h9 : A.c 9 ≠ B.c 9 := by
    intro he
    have hm : ¬ Forced G (A.c 0) (A.c 9) :=
      fun hh => A.ok.inj.ne (by decide : (1 : Fin 10) ≠ 9) (A.first.unique S hh)
    have hf := Q.equal A.ok.flip B.ok.flip h0 he hm
    exact hd (congrFun hf 8)
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,hj⟩ := hb
  rcases A.ok.separate B.ok S.girth h0 h1 hd h9 i j hj.symm with h|h
  · exact Or.inl (congrArg A.c h)
  · exact Or.inr (congrArg A.c h)

lemma intersection (S : Setup G) (Q : Single G) (A B : Face G) (hd : A.car ≠ B.car)
    {x y : V} (hx : x ∈ A.car) (hx' : x ∈ B.car) (hf : Forced G x y)
    {z : V} (ha : z ∈ A.car) (hb : z ∈ B.car) : z = x ∨ z = y := by
  obtain ⟨C,hc,hc0,hc1⟩ := orient S A hx hf
  obtain ⟨D,hd',hd0,hd1⟩ := orient S B hx' hf
  have h0 := hc0.trans hd0.symm
  have h1 := hc1.trans hd1.symm
  have h2 : C.c 2 ≠ D.c 2 := by
    intro he
    have eq := Q.equal C.ok.shift D.ok.shift h1 he (S.not_next C.ok C.first)
    have ec : C.c = D.c := by
      funext i
      simpa [shift] using congrFun eq (i-1)
    apply hd
    rw [← hc,← hd']
    exact congrArg Set.range ec
  rw [← hc] at ha
  rw [← hd'] at hb
  rw [← hc0,← hc1]
  exact separate S Q C D h0 h1 h2 ha hb

/-- The c2–c3 port becomes the next c0–c1 port, with a new exit at c3. -/
structure Next (A B : Face G) : Prop where
  h0 : A.c 2 = B.c 0
  h1 : A.c 3 = B.c 1
  h2 : A.c 4 ≠ B.c 2

lemma next_exists (S : Setup G) (A : Face G) : ∃ B, Next A B := by
  have hf := S.two A.ok A.first
  obtain ⟨w,hw,h2w,h4w⟩ := fourth S.cubic hf.1.symm (A.ok.step 3) (A.ok.inj.ne (by decide))
  obtain ⟨d,hd⟩ := S.used _ _ hw
  obtain ⟨hd,h0,h1⟩ := ms.mp hd
  have h9 := ((hf.symm S).contains S hd h0).resolve_left (by rw [h1]; exact h2w.symm)
  have hf' : Forced G (atIndex d 9 0) (atIndex d 9 1) := by
    change Forced G (d 9) (d 0)
    rw [h9,h0]; exact hf
  exact ⟨⟨_,hd.atIndex 9,hf'⟩,h9.symm,h0.symm,fun he => h4w (he.trans h1)⟩

lemma Next.only {A B : Face G} (h : Next A B) (S : Setup G) (Q : Single G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = A.c 2 ∨ x = A.c 3 := by
  let A' : Face G := ⟨_,A.ok.atIndex 2,S.two A.ok A.first⟩
  have hh : A'.car = A.car := rot_range _ _
  rw [← hh] at ha
  exact separate S Q A' B h.h0 h.h1 h.h2 ha hb

lemma Next.only' {A B : Face G} (h : Next A B) (S : Setup G) (Q : Single G)
    {x : V} (ha : x ∈ A.car) (hb : x ∈ B.car) : x = B.c 0 ∨ x = B.c 1 := by
  rw [← h.h0,← h.h1]
  exact h.only S Q ha hb

lemma stream_exists (S : Setup G) : ∃ f : ℕ → Face G, ∀ i, Next (f i) (f (i+1)) := by
  obtain ⟨x,_,_,_,_,_⟩ := S.missing
  obtain ⟨y,hf⟩ := S.exists_forced x
  obtain ⟨a,ha⟩ := S.used x y hf.1
  obtain ⟨ha,h0,h1⟩ := ms.mp ha
  let A : Face G := ⟨a,ha,by rw [h0,h1]; exact hf⟩
  choose next hn using next_exists S
  exact ⟨fun i => Nat.rec A (fun _ B => next B) i,fun _ => hn _⟩

/-- The final index is m+1. Its support meets the first one, and all
strictly shorter non-neighbor pairs are disjoint. -/
structure Chord (f : ℕ → Face G) (m : ℕ) : Prop where
  pos : 1 ≤ m
  follows : ∀ i, Next (f i) (f (i+1))
  meet : ∃ x, x ∈ (f 0).car ∧ x ∈ (f (m+1)).car
  disjoint : ∀ i j, i+2 ≤ j → j ≤ i+m → ∀ x, x ∈ (f i).car → x ∉ (f j).car

lemma chord_exists (S : Setup G) : ∃ (f : ℕ → Face G) (m : ℕ), Chord f m := by
  obtain ⟨F,hF⟩ := stream_exists S
  let P (n : ℕ) := 2 ≤ n ∧ ∃ i x, x ∈ (F i).car ∧ x ∈ (F (i+n)).car
  have hp : ∃ n, P n := by
    have ne := not_injective_infinite_finite (fun i : ℕ => (F (2*i)).c 0)
    unfold Injective at ne
    push Not at ne
    obtain ⟨i,j,he,hij⟩ := ne
    have aux : ∀ s t : ℕ, s < t → (F (2*s)).c 0 = (F (2*t)).c 0 → ∃ n, P n := by
      intro s t h e
      refine ⟨2*t-2*s,by omega,2*s,_,(F _).mem 0,?_⟩
      rw [show 2*s + (2*t-2*s) = 2*t by omega,e]
      exact (F _).mem 0
    rcases hij.lt_or_gt with h|h
    · exact aux i j h he
    · exact aux j i h he.symm
  obtain ⟨h2,i,x,hx,hx'⟩ := Nat.find_spec hp
  refine ⟨fun j => F (i+j), Nat.find hp-1,by omega,fun j => hF (i+j),?_ ,?_⟩
  · refine ⟨x,hx,?_⟩
    rwa [show Nat.find hp - 1 + 1 = Nat.find hp by omega]
  · intro j k hj hk y hy hy'
    apply Nat.find_min hp (m := k-j) (by omega)
    refine ⟨by omega,i+j,y,hy,?_⟩
    rw [show i+j+(k-j) = i+k by omega]
    exact hy'

end Decagon.Two
end

section
/-
# Orienting both exceptional decagons

A tile is entered on c0–c1 and left on c2–c3 or c4–c5. Orientations of
successive shared edges specify exactly which joins need a crossing.
-/
open SimpleGraph Function
open Fin.NatCast
open scoped Classical
namespace Decagon.Two
variable {V : Type} {G : SimpleGraph V} [Fintype V]

structure Tile (G : SimpleGraph V) [Fintype V] where
  face : Face G
  gap : Bool

def Tile.entry (A : Tile G) (x : Bool) := A.face.c (if x then 0 else 1)
def Tile.exit (A : Tile G) (x : Bool) :=
  A.face.c (if A.gap then (if x then 5 else 4) else (if x then 3 else 2))

def turnBit (p x : Bool) := if p then !x else x

structure Join (A B : Tile G) (p : Bool) : Prop where
  align : ∀ x, A.exit x = B.entry (turnBit p x)
  only : ∀ z, z ∈ A.face.car → z ∈ B.face.car → z = A.exit false ∨ z = A.exit true

structure Circuit (G : SimpleGraph V) [Fintype V] (m : ℕ) where
  F : ℕ → Tile G
  p : Bool
  q : Bool
  t : Bool
  pos : 1 ≤ m
  left : Join (F 0) (F 1) p
  right : Join (F m) (F (m+1)) q
  close : Join (F (m+1)) (F 0) t
  inner : ∀ i, 1 ≤ i → i < m → Join (F i) (F (i+1)) true
  gap : ∀ i, 1 ≤ i → i ≤ m → (F i).gap = false
  far : ∀ i j, i+2 ≤ j → j ≤ i+m → j ≤ m+1 →
    ∀ x, x ∈ (F i).face.car → x ∉ (F j).face.car

variable [DecidableRel G.Adj]

lemma Tile.entry_pair (A : Tile G) (S : Setup G) : Forced G (A.entry false) (A.entry true) :=
  A.face.first.symm S

lemma Tile.exit_pair (A : Tile G) (S : Setup G) : Forced G (A.exit false) (A.exit true) := by
  cases A with
  | mk B d =>
    cases d
    · exact S.two B.ok B.first
    · exact (S.alternating B.ok B.first 4).mpr (by decide)

def Face.back (A : Face G) (S : Setup G) : Face G := ⟨_,A.ok.rev,A.first.symm S⟩

lemma Face.back_car (A : Face G) (S : Setup G) : (A.back S).car = A.car := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨1-i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨1-i,show A.c (1-(1-i)) = A.c i by simp⟩

lemma frame (S : Setup G) (A : Face G) (x u : V)
    (hx : x ∈ A.car) (hu : u ∈ A.car) (hne : x ≠ u) (hn : ¬ Forced G x u) :
    ∃ B : Tile G, B.face.car = A.car ∧
      (B.entry false = x ∨ B.entry true = x) ∧ (B.exit false = u ∨ B.exit true = u) := by
  obtain ⟨y,hf⟩ := S.exists_forced x
  obtain ⟨C,hc,h0,h1⟩ := orient S A hx hf
  rw [← hc] at hu
  obtain ⟨i,rfl⟩ := hu
  have hb := (C.back_car S).trans hc
  fin_cases i
  · exact (hne h0.symm).elim
  · exact (hn (show Forced G x (C.c 1) by rw [h1]; exact hf)).elim
  · exact ⟨⟨C,false⟩,hc,Or.inr h0,Or.inl rfl⟩
  · exact ⟨⟨C,false⟩,hc,Or.inr h0,Or.inr rfl⟩
  · exact ⟨⟨C,true⟩,hc,Or.inr h0,Or.inl rfl⟩
  · exact ⟨⟨C,true⟩,hc,Or.inr h0,Or.inr rfl⟩
  · exact ⟨⟨C.back S,true⟩,hb,Or.inl h0,Or.inr rfl⟩
  · exact ⟨⟨C.back S,true⟩,hb,Or.inl h0,Or.inl rfl⟩
  · exact ⟨⟨C.back S,false⟩,hb,Or.inl h0,Or.inr rfl⟩
  · exact ⟨⟨C.back S,false⟩,hb,Or.inl h0,Or.inl rfl⟩

lemma same_pair (S : Setup G) {a b c d x : V} (h : Forced G a b) (h' : Forced G c d)
    (ha : a=x ∨ b=x) (hb : c=x ∨ d=x) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact Or.inl ⟨rfl,h.unique S h'⟩
  · exact Or.inr ⟨rfl,h.unique S (h'.symm S)⟩
  · exact Or.inr ⟨(h.symm S).unique S h',rfl⟩
  · exact Or.inl ⟨(h.symm S).unique S (h'.symm S),rfl⟩

lemma join_of_point (S : Setup G) (Q : Single G) (A B : Tile G) (h : A.face.car ≠ B.face.car)
    (x : V) (ha : A.exit false = x ∨ A.exit true = x)
    (hb : B.entry false = x ∨ B.entry true = x) : ∃ p, Join A B p := by
  have he : ∃ p, ∀ y, A.exit y = B.entry (turnBit p y) := by
    rcases same_pair S (A.exit_pair S) (B.entry_pair S) ha hb with ⟨h0,h1⟩|⟨h0,h1⟩
    · refine ⟨false,?_⟩
      rintro (_|_) <;> assumption
    · refine ⟨true,?_⟩
      rintro (_|_) <;> assumption
  obtain ⟨p,hp⟩ := he
  refine ⟨p,hp,?_⟩
  have hh : A.exit false ∈ B.face.car := by
    rw [hp]
    exact B.face.mem _
  intro z hz hz'
  exact intersection S Q A.face B.face h (A.face.mem _) hh (A.exit_pair S) hz hz'

lemma Next.neq {A B : Face G} (h : Next A B) (S : Setup G) (Q : Single G) : A.car ≠ B.car := by
  intro he
  rcases h.only S Q (A.mem 0) (he ▸ A.mem 0) with he0|he0 <;>
    exact A.ok.inj.ne (by decide) he0

lemma Next.as_join {A B : Face G} (h : Next A B) (S : Setup G) (Q : Single G) :
    Join ⟨A,false⟩ ⟨B,false⟩ true := by
  constructor
  · rintro (_|_)
    · exact h.h0
    · exact h.h1
  · exact fun _ => h.only S Q

variable {f : ℕ → Face G} {m : ℕ}

lemma Chord.no_triple (h : Chord f m) (S : Setup G) (Q : Single G)
    {x : V} (hx : x ∈ (f 0).car) (hx' : x ∈ (f (m+1)).car) :
    x ∉ (f 1).car ∧ x ∉ (f m).car := by
  have hm := h.pos
  by_cases he : m = 1
  · subst m
    have hh : x ∉ (f 1).car := by
      intro h1
      rcases (h.follows 0).only' S Q hx h1 with h0|h0 <;>
        rcases (h.follows 1).only S Q h1 hx' with h2|h2 <;>
          exact (f 1).ok.inj.ne (by decide) (h0.symm.trans h2)
    exact ⟨hh,hh⟩
  exact ⟨fun h1 => h.disjoint 1 (m+1) (by omega) (by omega) x h1 hx',
    h.disjoint 0 m (by omega) (by omega) x hx⟩

lemma circuit_exists (S : Setup G) (Q : Single G) : ∃ m, Nonempty (Circuit G m) := by
  obtain ⟨f,m,h⟩ := chord_exists S
  obtain ⟨x,hx,hx'⟩ := h.meet
  have hm := h.pos
  obtain ⟨hl,hr⟩ := h.no_triple S Q hx hx'
  have hu : (f 1).c 0 ∈ (f 0).car := by
    rw [← (h.follows 0).h0]
    exact (f 0).mem 2
  have hv : (f m).c 2 ∈ (f (m+1)).car := by
    rw [(h.follows m).h0]
    exact (f _).mem _
  have hne : (f (m+1)).car ≠ (f 0).car := by
    intro he
    exact (h.no_triple S Q hu (he.symm ▸ hu)).1 ((f 1).mem 0)
  obtain ⟨L,hL,hL0,hL1⟩ := frame S (f 0) x ((f 1).c 0) hx hu
    (fun e => hl (e.symm ▸ (f 1).mem 0))
    (fun H => hl (paired S (f 1) ((f 1).mem 0) (H.symm S)))
  obtain ⟨R,hR,hR0,hR1⟩ := frame S (f (m+1)) ((f m).c 2) x hv hx'
    (fun e => hr (e ▸ (f m).mem 2))
    (fun H => hr (paired S (f m) ((f m).mem 2) H))
  obtain ⟨p,hp⟩ := join_of_point S Q L ⟨f 1,false⟩
    (by rw [hL];exact (h.follows 0).neq S Q) _ hL1 (Or.inr rfl)
  obtain ⟨q,hq⟩ := join_of_point S Q ⟨f m,false⟩ R
    (by rw [hR];exact (h.follows m).neq S Q) _ (Or.inl rfl) hR0
  obtain ⟨t,ht⟩ := join_of_point S Q R L (by rw [hR,hL];exact hne) x hR1 hL0
  let F := fun i => if i = 0 then L else if i = m+1 then R else (⟨f i,false⟩ : Tile G)
  have f0 : F 0 = L := by simp [F]
  have fm : F (m+1) = R := by simp [F]
  have fi (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) : F i = ⟨f i,false⟩ := by
    simp [F,show i ≠ 0 by omega,show i ≠ m+1 by omega]
  have fc (i : ℕ) (hi : i ≤ m+1) : (F i).face.car = (f i).car := by
    by_cases h0 : i = 0
    · rw [h0,f0,hL]
    by_cases he : i = m+1
    · rw [he,fm,hR]
    rw [fi i (by omega) (by omega)]
  refine ⟨m,⟨F,p,q,t,hm,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [f0,fi 1 le_rfl hm]
    exact hp
  · rw [fm,fi m hm le_rfl]
    exact hq
  · rw [f0,fm]
    exact ht
  · intro i hi hi'
    rw [fi i hi hi'.le,fi (i+1) (by omega) hi']
    exact (h.follows i).as_join S Q
  · intro i hi hi'
    rw [fi i hi hi']
  · intro i j hij hij' hj
    rw [fc i (by omega),fc j hj]
    exact h.disjoint i j hij hij'

end Decagon.Two
end

section
/-
# Gluing half-open simple paths

Every route owns its initial vertex and omits its terminal vertex from its
support. A circular list of routes with disjoint supports therefore yields
a simple cycle, whether or not a junction traverses a matching edge.
-/
open SimpleGraph Function Finset
open scoped Classical
namespace Decagon.Two
variable {V : Type} {G : SimpleGraph V}

structure Route (G : SimpleGraph V) where
  n : ℕ
  v : ℕ → V
  pos : 1 ≤ n
  step : ∀ i, i < n → G.Adj (v i) (v (i+1))
  inj : ∀ i j, i < n → j < n → v i = v j → i = j

def Route.sees (P : Route G) (x : V) : Prop := ∃ i, i < P.n ∧ P.v i = x
def Route.last (P : Route G) := P.v P.n

lemma Route.first (P : Route G) : P.sees (P.v 0) := ⟨0,P.pos,rfl⟩

lemma two_routes (A B : Route G) (h : A.last = B.v 0)
    (apart : ∀ x, A.sees x → ¬ B.sees x) :
    ∃ P : Route G, P.n = A.n+B.n ∧ P.v 0 = A.v 0 ∧ P.v 1 = A.v 1 ∧
      P.last = B.last ∧ ∀ x, P.sees x ↔ A.sees x ∨ B.sees x := by
  let v := fun i => if i < A.n then A.v i else B.v (i-A.n)
  have ha (i : ℕ) (hi : i ≤ A.n) : v i = A.v i := by
    rcases hi.eq_or_lt with rfl|hlt
    · simp [v,← h,Route.last]
    · simp [v,hlt]
  have hb (i : ℕ) (hi : A.n ≤ i) : v i = B.v (i-A.n) :=
    if_neg (not_lt.mpr hi)
  have hA := A.pos
  have hB := B.pos
  have hs (i : ℕ) (hi : i < A.n+B.n) : G.Adj (v i) (v (i+1)) := by
    by_cases h' : i < A.n
    · rw [ha i h'.le,ha _ h']
      exact A.step i h'
    rw [hb i (by omega),hb _ (by omega),show i+1-A.n=i-A.n+1 by omega]
    exact B.step _ (by omega)
  have hmix (i j : ℕ) (hi : i < A.n) (hj : A.n ≤ j) (he : j < A.n+B.n) : v i ≠ v j := by
    rw [ha _ hi.le,hb _ hj]
    exact fun eq => apart (A.v i) ⟨i,hi,rfl⟩ ⟨j-A.n,by omega,eq.symm⟩
  have hinj (i j : ℕ) (hi : i < A.n+B.n) (hj : j < A.n+B.n) (he : v i = v j) : i = j := by
    by_cases h1 : i < A.n <;> by_cases h2 : j < A.n
    · rw [ha _ h1.le,ha _ h2.le] at he
      exact A.inj i j h1 h2 he
    · exact (hmix i j h1 (by omega) hj he).elim
    · exact (hmix j i h2 (by omega) hi he.symm).elim
    · rw [hb i (by omega),hb j (by omega)] at he
      have := B.inj _ _ (by omega) (by omega) he
      omega
  let P : Route G := ⟨A.n+B.n,v,by omega,hs,hinj⟩
  refine ⟨P,rfl,ha 0 (by omega),ha 1 hA,?_,?_⟩
  · change v (A.n+B.n) = B.v B.n
    rw [hb _ (by omega),Nat.add_sub_cancel_left]
  · intro x
    change (∃ i, i < A.n+B.n ∧ v i = x) ↔ _
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases he : i < A.n
      · exact Or.inl ⟨i,he,(ha i he.le).symm⟩
      · exact Or.inr ⟨i-A.n,by omega,(hb i (by omega)).symm⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact ⟨i,by omega,ha i hi.le⟩
      · exact ⟨A.n+i,by omega,by rw [hb _ (by omega),Nat.add_sub_cancel_left]⟩

lemma join_routes (f : ℕ → Route G) (n : ℕ)
    (next : ∀ i, i < n → (f i).last = (f (i+1)).v 0)
    (apart : ∀ i j, i < j → j ≤ n → ∀ x, (f i).sees x → ¬ (f j).sees x) :
    ∃ P : Route G, P.n = ∑ i ∈ range (n+1), (f i).n ∧ P.v 0 = (f 0).v 0 ∧
      P.v 1 = (f 0).v 1 ∧ P.last = (f n).last ∧
      ∀ x, P.sees x ↔ ∃ i, i ≤ n ∧ (f i).sees x := by
  induction n with
  | zero => exact ⟨f 0,by simp,rfl,rfl,rfl,fun x => by simp⟩
  | succ n ih =>
    obtain ⟨A,hn,h0,h1,he,hv⟩ := ih (fun i hi => next i (by omega))
      (fun i j hij hj => apart i j hij (by omega))
    have hd (x : V) (hx : A.sees x) : ¬ (f (n+1)).sees x := by
      obtain ⟨i,hi,hx⟩ := (hv x).mp hx
      exact apart i _ (by omega) le_rfl x hx
    obtain ⟨P,hP,hP0,hP1,hPe,hPv⟩ :=
      two_routes A (f (n+1)) (he.trans (next n (Nat.lt_succ_self n))) hd
    refine ⟨P,by rw [sum_range_succ,hP,hn],hP0.trans h0,hP1.trans h1,hPe,?_⟩
    intro x
    rw [hPv,hv]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n+1,le_rfl,h⟩
    · rintro ⟨i,hi,h⟩
      rcases hi.eq_or_lt with rfl|hl
      · exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩

lemma Route.wrap (P : Route G) (h : P.last = P.v 0) {n : ℕ} [NeZero n]
    (eq : P.n = n) (hn : 2 ≤ n) :
    ∃ c : Fin n → V, Injective c ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧
      c 0 = P.v 0 ∧ c 1 = P.v 1 ∧ ∀ x, P.sees x → x ∈ Set.range c := by
  refine ⟨fun i => P.v i.val,?_,?_,rfl,?_,?_⟩
  · intro i j he
    exact Fin.ext (P.inj i.val j.val (by omega) (by omega) he)
  · intro i
    have hi := P.step i.val (by omega)
    change G.Adj (P.v i.val) (P.v (i+1).val)
    rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn]
    by_cases hc : i.val+1 < n
    · rwa [Nat.mod_eq_of_lt hc]
    · rw [show i.val+1 = n by omega,Nat.mod_self]
      rw [show i.val+1 = P.n by omega] at hi
      exact (show P.v P.n = P.v 0 from h) ▸ hi
  · exact congrArg P.v (show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn)
  · rintro x ⟨i,hi,rfl⟩
    exact ⟨⟨i,by omega⟩,rfl⟩

lemma Route.cycle (P : Route G) (h : P.last = P.v 0) (hn : 3 ≤ P.n) :
    cycleGraph P.n ⊑ G := by
  let : NeZero P.n := ⟨by omega⟩
  obtain ⟨c,hi,hs,_⟩ := P.wrap h rfl (by omega)
  exact makeCycle c hi hs

lemma Route.not_ten [Fintype V] (P : Route G) (h : P.last = P.v 0)
    (Q : Single G) {a : Ring V} (ha : Good G a)
    (h0 : a 0 = P.v 0) (h1 : a 1 = P.v 1) (hF : ¬ Forced G (a 0) (a 1))
    {x : V} (hx : P.sees x) (hxa : x ∉ Set.range a) : P.n ≠ 10 := by
  intro he
  obtain ⟨c,hi,hs,hc0,hc1,hc⟩ := P.wrap h he (by decide)
  have hgood : Good G c := ⟨hi,hs⟩
  have heq := Q.equal ha hgood (h0.trans hc0.symm) (h1.trans hc1.symm) hF
  apply hxa
  rw [heq]
  exact hc x hx

end Decagon.Two
end

section
/-
# Arcs within an alternating decagon

The forward arc begins 1,2 and the backward arc begins 0,9. When the
neighbor's chosen entry differs from the previous exit, simply extend
the same arc by one step across the exit matching edge.
-/
open SimpleGraph Function DecagonDyadic
open Fin.NatCast
open scoped Classical
namespace Decagon.Two
variable {V : Type} {G : SimpleGraph V} [Fintype V]

private def idx (x : Bool) (i : ℕ) : Fin 10 :=
  if x then -(i : Fin 10) else (i : Fin 10)+1

private lemma idx_inj (x : Bool) {i j : ℕ} (hi : i < 10) (hj : j < 10)
    (eq : idx x i = idx x j) : i = j := by
  have he : (i : Fin 10) = (j : Fin 10) := by
    cases x <;> simpa [idx] using eq
  have := congrArg Fin.val he
  simpa [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using this

private lemma idx_bounds : ∀ g x y s : Bool, 1 ≤ arc g x + seam s x y ∧
    arc g x + seam s x y < 10 := by decide

private lemma idx_last : ∀ g x y s : Bool,
    idx x (arc g x + seam s x y) =
      (if g then (if turnBit s y then 5 else 4) else (if turnBit s y then 3 else 2)) := by
  decide

private lemma idx_avoid : ∀ g x y s : Bool, ∀ i : Fin 10, i.val < arc g x + seam s x y →
    idx x i.val ≠ (if !x then 0 else 1) := by decide

def Tile.trace (A : Tile G) (x y s : Bool) : Route G where
  n := arc A.gap x + seam s x y
  v i := A.face.c (idx x i)
  pos := (idx_bounds _ _ _ _).1
  step i _ := by
    cases x
    · simpa [idx,shift] using A.face.ok.shift.step (i : Fin 10)
    · simpa [idx,flip] using A.face.ok.flip.step (i : Fin 10)
  inj i j hi hj he := idx_inj x (hi.trans (idx_bounds _ _ _ _).2)
    (hj.trans (idx_bounds _ _ _ _).2) (A.face.ok.inj he)

lemma Tile.trace_mem (A : Tile G) {x y s : Bool} {v : V} (h : (A.trace x y s).sees v) :
    v ∈ A.face.car := by
  obtain ⟨i,_,rfl⟩ := h
  exact A.face.mem _

lemma Tile.trace_zero (A : Tile G) (x y s : Bool) : (A.trace x y s).v 0 = A.entry x := by
  cases x <;> rfl

lemma Tile.trace_avoid (A : Tile G) (x y s : Bool) :
    ¬ (A.trace x y s).sees (A.entry (!x)) := by
  rintro ⟨i,hi,he⟩
  exact idx_avoid A.gap x y s ⟨i,hi.trans (idx_bounds _ _ _ _).2⟩ hi (A.face.ok.inj he)

lemma Tile.trace_end (A : Tile G) (x y s : Bool) : ¬ (A.trace x y s).sees (A.trace x y s).last := by
  rintro ⟨i,hi,he⟩
  have hb := (idx_bounds A.gap x y s).2
  exact hi.ne (idx_inj x (hi.trans hb) hb (A.face.ok.inj he))

lemma Tile.starts_private [DecidableRel G.Adj] (A : Tile G) (S : Setup G) (x y s : Bool) :
    ∃ a : Ring V, Good G a ∧ a 0 = (A.trace x y s).v 0 ∧ a 1 = (A.trace x y s).v 1 ∧
      ¬ Forced G (a 0) (a 1) ∧ Set.range a = A.face.car := by
  cases x
  · exact ⟨shift A.face.c,A.face.ok.shift,rfl,rfl,S.not_next A.face.ok A.face.first,
      rot_range A.face.c 1⟩
  · exact ⟨flip A.face.c,A.face.ok.flip,rfl,rfl,
      fun h => A.face.ok.inj.ne (by decide : (1 : Fin 10) ≠ 9) (A.face.first.unique S h),
      flip_range A.face.c⟩

variable {A B : Tile G} {s : Bool}

lemma Join.endpoint (h : Join A B s) (x y : Bool) :
    (A.trace x y s).last = B.entry y := by
  change A.face.c (idx x (arc A.gap x + seam s x y)) = _
  rw [idx_last]
  change A.exit (turnBit s y) = _
  rw [h.align, (by decide : ∀ p i, turnBit p (turnBit p i) = i) s y]

lemma Join.apart (h : Join A B s) (x y z t : Bool) {v : V}
    (ha : (A.trace x y s).sees v) (hb : (B.trace y z t).sees v) : False := by
  have ne : v ≠ B.entry y := by
    intro he
    rw [← h.endpoint x y] at he
    exact A.trace_end x y s (he ▸ ha)
  have ne' : v ≠ B.entry (!y) := fun he => B.trace_avoid y z t (he ▸ hb)
  have aux (w : Bool) : v ≠ A.exit w := by
    rw [h.align]
    rcases (by decide : ∀ i j : Bool, i = j ∨ i = !j) (turnBit s w) y with hw|hw
    · rwa [hw]
    · rwa [hw]
  exact (h.only v (A.trace_mem ha) (B.trace_mem hb)).elim (aux false) (aux true)

end Decagon.Two
end

section
/-
# From an induced ring to a mixed simple cycle

Every list of independent arc choices is realized. The intervening
matching-edge crossings are determined by the signs of the joins.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Two
open DecagonDyadic

private def readBit (xs : List Bool) (i : ℕ) (b : Bool) : Bool := (xs[i]?).getD b

private def innerTerm (xs : List Bool) (B q : Bool) (i : ℕ) : ℕ :=
  arc false (readBit xs i B) +
    seam (if i+1 = xs.length then q else true) (readBit xs i B) (readBit xs (i+1) B)

private lemma sum_spine (B q x : Bool) (xs : List Bool) :
    (∑ i ∈ range (x::xs).length, innerTerm (x::xs) B q i) =
      arc false x + spine B q x xs := by
  induction xs generalizing x with
  | nil =>
    rw [List.length_cons,List.length_nil,sum_range_one]
    rfl
  | cons y ys ih =>
    rw [List.length_cons, sum_range_succ']
    have hh (i : ℕ) : innerTerm (x::y::ys) B q (i+1) = innerTerm (y::ys) B q i := by
      simp only [innerTerm,readBit,List.length_cons,List.getElem?_cons_succ,Nat.succ.injEq]
    simp_rw [hh]
    rw [ih y,spine]
    have h0 : innerTerm (x::y::ys) B q 0 = arc false x + seam true x y := by
      unfold innerTerm
      rw [if_neg (show 0+1 ≠ (x::y::ys).length by simp)]
      rfl
    rw [h0]
    omega

variable {V : Type} {G : SimpleGraph V} [Fintype V] {m : ℕ}

namespace Circuit
def next (m i : ℕ) := if i = m+1 then 0 else i+1

def sign (R : Circuit G m) (i : ℕ) :=
  if i = 0 then R.p else if i = m+1 then R.t else if i = m then R.q else true

lemma along (R : Circuit G m) (i : ℕ) (hi : i ≤ m+1) :
    Join (R.F i) (R.F (next m i)) (R.sign i) := by
  have hm := R.pos
  by_cases h : i = 0
  · subst i
    simpa [next,sign] using R.left
  by_cases he : i = m+1
  · subst i
    simpa [next,sign] using R.close
  by_cases he' : i = m
  · subst i
    simpa [next,sign,h] using R.right
  simpa [next,sign,h,he,he'] using R.inner i (by omega) (by omega)

def choice (A B : Bool) (xs : List Bool) : ℕ → Bool
  | 0 => A
  | i+1 => readBit xs i B

def piece (R : Circuit G m) (f : ℕ → Bool) (i : ℕ) :=
  (R.F i).trace (f i) (f (next m i)) (R.sign i)

lemma total (R : Circuit G m) (A B : Bool) {xs : List Bool} (hl : xs.length=m) :
    (∑ i ∈ range (m+2), (R.piece (choice A B xs) i).n) =
      cost (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t A B xs := by
  have hm := R.pos
  have hB : choice A B xs (m+1) = B := by
    rw [choice,readBit,List.getElem?_eq_none (by omega)]
    rfl
  have hR : (R.piece (choice A B xs) (m+1)).n =
      arc (R.F (m+1)).gap B + seam R.t B A := by
    simp [piece,Tile.trace,hB,next,sign,show choice A B xs 0 = A from rfl]
  have hmid (i : ℕ) (hi : i ∈ range m) :
      (R.piece (choice A B xs) (i+1)).n = innerTerm xs B R.q i := by
    rw [mem_range] at hi
    change arc (R.F (i+1)).gap _ + seam (R.sign (i+1)) _ _ = _
    rw [R.gap _ (by omega) hi]
    simp only [innerTerm,hl,sign,next,show i+1 ≠ m+1 by omega,Nat.succ_ne_zero,if_false,choice]
  rw [sum_range_succ,sum_range_succ',hR,sum_congr rfl hmid]
  cases xs with
  | nil => simp at hl; omega
  | cons x ys =>
    have hs := sum_spine B R.q x ys
    rw [hl] at hs
    rw [hs,cost]
    have hL : (R.piece (choice A B (x::ys)) 0).n = arc (R.F 0).gap A + seam R.p A x := by
      simp [piece,Tile.trace,next,sign,choice,readBit]
    rw [hL]
    omega

lemma piece_connect (R : Circuit G m) (f : ℕ → Bool) (i : ℕ) (hi : i ≤ m+1) :
    (R.piece f i).last = (R.piece f (next m i)).v 0 := by
  unfold piece
  rw [Tile.trace_zero]
  exact (R.along i hi).endpoint _ _

lemma piece_apart (R : Circuit G m) (f : ℕ → Bool) (i j : ℕ) (hij : i < j) (hj : j ≤ m+1)
    (x : V) (hx : (R.piece f i).sees x) (hx' : (R.piece f j).sees x) : False := by
  by_cases he : j = i+1
  · have hh : next m i = j := by simp [next,show i ≠ m+1 by omega,he]
    unfold piece at hx hx'
    rw [← hh] at hx'
    exact (R.along i (by omega)).apart _ _ _ _ hx hx'
  by_cases h : j ≤ i+m
  · exact R.far i j (by omega) h hj x ((R.F i).trace_mem hx) ((R.F j).trace_mem hx')
  have hi : next m j = i := by simp [next,show j = m+1 by omega,show i = 0 by omega]
  unfold piece at hx hx'
  rw [← hi] at hx
  exact (R.along j hj).apart _ _ _ _ hx' hx

lemma route (R : Circuit G m) (f : ℕ → Bool) :
    ∃ P : Route G, P.n = ∑ i ∈ range (m+2), (R.piece f i).n ∧
      3 ≤ P.n ∧ P.v 0 = (R.piece f 0).v 0 ∧ P.v 1 = (R.piece f 0).v 1 ∧
      P.last = P.v 0 ∧ P.sees ((R.piece f 2).v 0) ∧
      (R.piece f 2).v 0 ∉ (R.F 0).face.car := by
  have hm := R.pos
  have hn (i : ℕ) (hi : i < m+1) : (R.piece f i).last = (R.piece f (i+1)).v 0 := by
    simpa [next,hi.ne] using R.piece_connect f i hi.le
  obtain ⟨P,hP,h0,h1,hl,hx⟩ := join_routes (R.piece f) (m+1) hn (R.piece_apart f)
  have low : m+2 ≤ P.n := by
    rw [hP]
    calc
      _ = ∑ _i ∈ range (m+2), (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => (R.piece f i).pos
  have h_end := R.piece_connect f (m+1) le_rfl
  rw [show next m (m+1) = 0 by simp [next]] at h_end
  refine ⟨P,hP,by omega,h0,h1,hl.trans (h_end.trans h0.symm),
    (hx _).mpr ⟨2,by omega,(R.piece f 2).first⟩,?_⟩
  have h2 : (R.piece f 2).v 0 = (R.F 2).entry (f 2) := Tile.trace_zero _ _ _ _
  rw [h2]
  have he := R.along 1 (by omega)
  rw [show next m 1 = 2 by simp only [next,if_neg (show 1 ≠ m+1 by omega)]] at he
  let w := turnBit (R.sign 1) (f 2)
  have hw : (R.F 1).exit w = (R.F 2).entry (f 2) := by
    rw [he.align]
    exact congrArg _ ((by decide : ∀ p i, turnBit p (turnBit p i) = i) _ _)
  rw [← hw]
  intro hbad
  have hh := R.left.only _ hbad ((R.F 1).face.mem _)
  have hdiff (u : Bool) : (R.F 1).exit w ≠ (R.F 1).entry u := by
    apply (R.F 1).face.ok.inj.ne
    exact (by decide : ∀ g x y : Bool,
      (if g then (if x then 5 else 4) else (if x then 3 else 2) : Fin 10) ≠
        (if y then 0 else 1)) _ _ _
  rw [R.left.align,R.left.align] at hh
  exact hh.elim (hdiff _) (hdiff _)

end Circuit
end Decagon.Two
end

section
/-
# The single-multiplicity case of a missing decagon turn

A finite cubic vertex-transitive graph of girth at least ten with no odd
cycles, a decagon on every edge and a missing turn contains a dyadic
cycle if each nonmatching edge lies on a unique decagon.
-/
open SimpleGraph
open scoped Classical
namespace Decagon.Two
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Every independent choice gives a genuine cycle. It leaves the first
decagon despite traversing its initial nonmatching edge, so by uniqueness
and girth its length is greater than ten. -/
theorem Circuit.realize {m : ℕ} (R : Circuit G m) (S : Setup G) (Q : Single G)
    (A B : Bool) {xs : List Bool} (hl : xs.length = m) :
    let n := DecagonDyadic.cost (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t A B xs
    10 < n ∧ cycleGraph n ⊑ G := by
  let f := Circuit.choice A B xs
  obtain ⟨P,hP,h3,h0,h1,he,hx,hout⟩ := R.route f
  obtain ⟨a,ha,ha0,ha1,hf,hr⟩ :=
    (R.F 0).starts_private S (f 0) (f (Circuit.next m 0)) (R.sign 0)
  rw [← hr] at hout
  have hn := P.not_ten he Q ha (ha0.trans h0.symm) (ha1.trans h1.symm) hf hx hout
  have hc := P.cycle he h3
  have ht : 10 < P.n := by
    by_contra! h
    exact S.girth P.n h3 (by omega) hc
  have hcost := hP.trans (R.total A B hl)
  dsimp only
  rw [← hcost]
  exact ⟨ht,hc⟩

/-- The first intersection in the induced ring suffices, of whatever size. -/
theorem dyadic (S : Setup G) (Q : Single G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨m,⟨R⟩⟩ := circuit_exists S Q
  let n := DecagonDyadic.base m (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t
  have he : n % 2 = 0 := by
    have h : 10 < n ∧ cycleGraph n ⊑ G :=
      R.realize S Q false false (List.length_replicate (a := false) (n := m))
    by_contra hn
    have hh := h.1
    exact odd (n/2) (by omega) ((show n = 2*(n/2)+1 by omega) ▸ h.2)
  obtain ⟨A,B,xs,hlen,h⟩ :=
    DecagonDyadic.select R.pos (R.F 0).gap (R.F (m+1)).gap R.p R.q R.t he
  obtain ⟨hl,hc⟩ := R.realize S Q A B hlen
  rcases h with hshort|⟨k,hk,hpow⟩
  · exact (hl.not_ge hshort).elim
  · exact ⟨k,hk,hpow ▸ hc⟩

end Decagon.Two
end

section
/-
# A missing decagon turn forces a dyadic cycle

A missing ordered turn gives the matching. Private-edge multiplicity
one gives a ring with independent arc choices. Multiplicity two gives
four disjoint detours on one decagon.
-/
open SimpleGraph Finset
open Fin.NatCast
open scoped Classical
namespace Decagon
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

theorem Setup.missing_dyadic (S : Setup G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  rcases S.single_or_cycle32 with h|h
  · exact Two.dyadic S h odd
  · exact ⟨5,by decide,h⟩

/-- Literal ordered-turn formulation, without counting hypotheses. -/
theorem missing_turn_dyadic (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (hg : Girth G)
    (odd : ∀ k : ℕ, 1 ≤ k → ¬cycleGraph (2*k+1) ⊑ G)
    (hu : ∀ x y, G.Adj x y → (side G x y).Nonempty)
    (hm : ¬ ∀ x v y, G.Adj x v → G.Adj v y → x ≠ y →
      ∃ c : (cycleGraph 10).Copy G, c 0 = x ∧ c 1 = v ∧ c 2 = y) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  apply Setup.missing_dyadic _ odd
  refine ⟨hd,ht,hg,hu,?_⟩
  push Not at hm
  obtain ⟨x,v,y,hx,hy,hne,h⟩ := hm
  obtain ⟨z,hz,hxz,hyz⟩ := fourth hd hy hx.symm hne.symm
  refine ⟨v,z,y,x,⟨hz,hy,hx.symm,hxz.symm,hyz.symm,hne.symm⟩,?_⟩
  by_contra hn
  obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hc,h0,h1,h9⟩ := mt.mp hc
  let C := atIndex c 9
  have hC : Good G C := hc.atIndex 9
  have map : ∀ ⦃i j : Fin 10⦄, (cycleGraph 10).Adj i j → G.Adj (C i) (C j) := by
    intro i j hij
    rcases (by decide : ∀ i j : Fin 10, (cycleGraph 10).Adj i j →
      i = j+1 ∨ j = i+1) i j hij with rfl|rfl
    · exact (hC.step _).symm
    · exact hC.step _
  let D : (cycleGraph 10).Copy G :=
    { toHom := {toFun := C, map_rel' := fun hij => map hij}, injective' := hC.inj }
  exact h D h9 h0 h1

end Decagon
end

section
/-
# Deterministic decagon continuations

An edge is rigid if every incoming direction determines the outgoing
direction of a decagon through that edge. In a cubic graph with all
turns covered, the property is symmetric. The exclusion of a clean
two-edge overlap makes one side of any maximal turn rigid.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Rigidity
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V}

def Sends (G : SimpleGraph V) (x y u : V) : Prop :=
  ∀ a b : Ring V, Good G a → Good G b →
    a 0=x → a 1=y → a 9=u → b 0=x → b 1=y → b 9=u → a 2=b 2

def Rigid (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ u, Sends G x y u

def NoTwo (G : SimpleGraph V) :=
  ∀ a b : Ring V, Good G a → Good G b → a 0=b 0 → a 1=b 1 → a 9=b 9 →
    a 2=b 2 ∨ a 8=b 8

lemma Rigid.map (h : Rigid G x y) (g : G ≃g G) : Rigid G (g x) (g y) := by
  refine ⟨g.map_rel_iff.mpr h.1,?_⟩
  intro z a b ha hb h0 h1 h9 h0' h1' h9'
  apply g.symm.injective
  exact h.2 (g.symm z) _ _ (ha.map g.symm) (hb.map g.symm)
    (by simp [h0]) (by simp [h1]) (congrArg g.symm h9)
    (by simp [h0']) (by simp [h1']) (congrArg g.symm h9')

lemma Rigid.iff_map (g : G ≃g G) : Rigid G (g x) (g y) ↔ Rigid G x y :=
  ⟨fun h => by simpa using h.map g.symm, fun h => h.map g⟩

variable [Fintype V]

structure Full (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  cubic : ∀ x, G.degree x = 3
  vt : ∀ x y, ∃ g : G ≃g G, g x = y
  allTurns : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (Decagon.turn G x u v).Nonempty
  overlap : NoTwo G

lemma Sends.exists (s : Sends G x y u) (h : (turn G x y u).Nonempty) :
    ∃ v, ∀ a ∈ turn G x y u, a 2 = v := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨hb,hb0,hb1,hb9⟩ := mt.mp hb
  refine ⟨b 2,?_⟩
  intro a ha
  obtain ⟨ha,ha0,ha1,ha9⟩ := mt.mp ha
  exact s _ _ ha hb ha0 ha1 ha9 hb0 hb1 hb9

variable [DecidableRel G.Adj]

lemma Full.sends (S : Full G) (x y u : V) :
    Sends G x y u ∨ Sends G x u y := by
  by_cases h : Sends G x y u
  · exact Or.inl h
  right
  unfold Sends at h
  push Not at h
  obtain ⟨a,b,ha,hb,ha0,ha1,ha9,hb0,hb1,hb9,hne⟩ := h
  have eq8 := (S.overlap a b ha hb (ha0.trans hb0.symm) (ha1.trans hb1.symm)
    (ha9.trans hb9.symm)).resolve_left hne
  have fixed (c : Ring V) (hc : Good G c) (h0 : c 0=x) (h1 : c 1=u) (h9 : c 9=y) :
      c 2 = a 8 := by
    rcases S.overlap a _ ha hc.flip (ha0.trans h0.symm) (ha1.trans h9.symm)
      (ha9.trans h1.symm) with e|e
    · have hg := (S.overlap b _ hb hc.flip (hb0.trans h0.symm) (hb1.trans h9.symm)
        (hb9.trans h1.symm)).resolve_left (fun ew => hne (e.trans ew.symm))
      exact hg.symm.trans eq8.symm
    · exact e.symm
  intro p q hp hq hp0 hp1 hp9 hq0 hq1 hq9
  exact (fixed _ hp hp0 hp1 hp9).trans (fixed _ hq hq0 hq1 hq9).symm

lemma Full.one_row (S : Full G) (hc : Good G c)
    (he : ∀ a : Ring V, Good G a → a 0 = c 0 → a 1 = c 1 →
      (a 9 = c 9 ↔ a 2 = c 2)) : Rigid G (c 0) (c 1) := by
  refine ⟨hc.step 0,?_⟩
  intro z a b ha hb ha0 ha1 ha9 hb0 hb1 hb9
  by_cases h : a 2 = c 2
  · exact h.trans ((he b hb hb0 hb1).mp
      ((hb9.trans ha9.symm).trans ((he a ha ha0 ha1).mpr h))).symm
  have hbb : b 2 ≠ c 2 := fun heq =>
    h ((he a ha ha0 ha1).mp ((ha9.trans hb9.symm).trans ((he b hb hb0 hb1).mpr heq)))
  have hm : G.Adj (c 1) (a 2) := by rw [← ha1]; exact ha.step 1
  have hn : G.Adj (c 1) (b 2) := by rw [← hb1]; exact hb.step 1
  have h0 : c 0 ≠ a 2 := by rw [← ha0]; exact ha.inj.ne (by decide)
  have h0' : c 0 ≠ b 2 := by rw [← hb0]; exact hb.inj.ne (by decide)
  exact (((three S.cubic (hc.step 0).symm (hc.step 1) hm hn (hc.inj.ne (by decide)) h0
    (Ne.symm h)).resolve_left h0'.symm).resolve_left hbb).symm

lemma Rigid.symm (h : Rigid G x y) (S : Full G) : Rigid G y x := by
  refine ⟨h.1.symm,?_⟩
  intro z a b ha hb ha0 ha1 ha9 hb0 hb1 hb9
  obtain ⟨w',hw',hxw',hzw'⟩ := fourth S.cubic h.1.symm
    (show G.Adj y z by rw [← ha0,← ha9]; exact (ha.step 9).symm)
    (show x ≠ z by rw [← ha1,← ha9]; exact ha.inj.ne (by decide))
  obtain ⟨c,hc⟩ := S.allTurns y x w' h.1.symm hw' hxw'
  obtain ⟨hc,hc0,hc1,hc9⟩ := mt.mp hc
  have aux (p q : Ring V) (hp : Good G p) (hq : Good G q)
      (hp0 : p 0=y) (hp1 : p 1=x) (hq0 : q 0=y) (hq1 : q 1=x)
      (he : p 2 = q 2) : p 9 = q 9 :=
    h.2 (q 2) _ _ hp.rev hq.rev hp1 hp0 he hq1 hq0 rfl
  have hca : c 2 ≠ a 2 := fun e =>
    hzw' (ha9.symm.trans ((aux c a hc ha hc0 hc1 ha0 ha1 e).symm.trans hc9))
  have hcb : c 2 ≠ b 2 := fun e =>
    hzw' (hb9.symm.trans ((aux c b hc hb hc0 hc1 hb0 hb1 e).symm.trans hc9))
  have hca' : G.Adj x (a 2) := by rw [← ha1]; exact ha.step 1
  have hcb' : G.Adj x (b 2) := by rw [← hb1]; exact hb.step 1
  have hcc' : G.Adj x (c 2) := by rw [← hc1]; exact hc.step 1
  have hya : y ≠ a 2 := by rw [← ha0]; exact ha.inj.ne (by decide)
  have hyb : y ≠ b 2 := by rw [← hb0]; exact hb.inj.ne (by decide)
  have hyc : y ≠ c 2 := by rw [← hc0]; exact hc.inj.ne (by decide)
  exact (((three S.cubic h.1 hcc' hca' hcb' hyc hya hca).resolve_left hyb.symm).resolve_left
    hcb.symm).symm

lemma Full.rigid_of_max (S : Full G) (hc : Good G c)
    (h : Sends G (c 0) (c 1) (c 9))
    (hmax : (turn G (c 1) (c 0) (c 2)).card ≤ (turn G (c 0) (c 1) (c 9)).card) :
    Rigid G (c 0) (c 1) := by
  have hsub : (turn G (c 0) (c 1) (c 9)).image rev ⊆ turn G (c 1) (c 0) (c 2) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨ha,ha0,ha1,ha9⟩ := mt.mp ha
    exact mt.mpr ⟨ha.rev,ha1,ha0,h _ _ ha hc ha0 ha1 ha9 rfl rfl rfl⟩
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn]
    · exact hmax
    · intro a _ b _ he
      funext i
      simpa [rev] using congrFun he (1-i))
  apply S.one_row hc
  intro a ha h0 h1
  refine ⟨fun h9 => h _ _ ha hc h0 h1 h9 rfl rfl rfl,?_⟩
  intro h2
  have hr : rev a ∈ turn G (c 1) (c 0) (c 2) := mt.mpr ⟨ha.rev,h1,h0,h2⟩
  rw [← heq] at hr
  obtain ⟨b,hb,hh⟩ := mem_image.mp hr
  exact (congrFun hh 2).symm.trans (mt.mp hb).2.2.2

end Decagon.Rigidity
end

section
/-
# Neighbor orbits in a vertex-transitive graph with repeated turns

Some edge is rigid, by maximizing a turn count. Some edge is not rigid,
since otherwise an ordered turn determines the whole decagon. Either
every local action is trivial or the rigid and nonrigid edges specify
the two neighbor orbits, of sizes one and two.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Rigidity
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v w : V}

def Loose (G : SimpleGraph V) (x y : V) := G.Adj x y ∧ ¬ Rigid G x y

def Fixed (G : SimpleGraph V) := ∀ x y, G.Adj x y → ∀ g : G ≃g G, g x = x → g y = y

def Stable (G : SimpleGraph V) (M : V → V → Prop) :=
  ∀ g : G ≃g G, ∀ x y, M x y → M (g x) (g y)

lemma rigid_stable : Stable G (Rigid G) := fun g _ _ h => h.map g
lemma loose_stable : Stable G (Loose G) :=
  fun g _ _ h => ⟨g.map_rel_iff.mpr h.1,fun e => h.2 ((Rigid.iff_map g).mp e)⟩

structure Paired (G : SimpleGraph V) (M N : V → V → Prop) : Prop where
  part : ∀ x y, G.Adj x y ↔ M x y ∨ N x y
  apart : ∀ x y, M x y → ¬ N x y
  ms : ∀ x y, M x y → M y x
  ns : ∀ x y, N x y → N y x
  stable : Stable G M
  stableN : Stable G N
  point : ∀ x, ∃ y u v, Star G x y u v ∧ M x y ∧ N x u ∧ N x v
  swap : ∀ x u v, N x u → N x v → ∃ g : G ≃g G, g x = x ∧ g u = v

variable {M N : V → V → Prop}

lemma Paired.mAdj (P : Paired G M N) (h : M x y) : G.Adj x y := (P.part x y).mpr (.inl h)
lemma Paired.nAdj (P : Paired G M N) (h : N x y) : G.Adj x y := (P.part x y).mpr (.inr h)

variable [Fintype V] [DecidableRel G.Adj]

lemma Paired.unique (P : Paired G M N) (S : Full G) (h : M x y) (h' : M x u) : y = u := by
  obtain ⟨z,r,s,hs,_,hr,hq⟩ := P.point x
  have hu (t) (ht : M x t) : t = z := by
    rcases three S.cubic hs.e hs.f hs.g (P.mAdj ht) hs.ne1 hs.ne2 hs.ne3 with e|e|e
    · exact e
    · exact (P.apart x r (e ▸ ht) hr).elim
    · exact (P.apart x s (e ▸ ht) hq).elim
  exact (hu _ h).trans (hu _ h').symm

lemma Paired.deg (P : Paired G M N) (S : Full G) (x : V) :
    ∃ u v, u ≠ v ∧ ∀ y, N x y ↔ y = u ∨ y = v := by
  obtain ⟨z,r,s,hs,hz,hr,hq⟩ := P.point x
  refine ⟨r,s,hs.ne3,?_⟩
  intro y
  constructor
  · intro h
    exact (three S.cubic hs.e hs.f hs.g (P.nAdj h) hs.ne1 hs.ne2 hs.ne3).resolve_left
      (fun he => P.apart x z hz (he ▸ h))
  · rintro (rfl|rfl)
    · exact hr
    · exact hq

lemma Paired.arc (P : Paired G M N) (S : Full G) (h : N x u) (h' : N y v) :
    ∃ g : G ≃g G, g x = y ∧ g u = v := by
  obtain ⟨g,rfl⟩ := S.vt x y
  obtain ⟨f,hf,he⟩ := P.swap _ _ _ (P.stableN g _ _ h) h'
  exact ⟨g.trans f,hf,he⟩

lemma Full.rigid_here (S : Full G) (x : V) : ∃ y, Rigid G x y := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [G.card_neighborFinset_eq_degree,S.cubic]; decide)
  have hxz := (G.mem_neighborFinset _ _).mp hz
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((G.neighborFinset x).erase z).card by
    rw [card_erase_of_mem hz,G.card_neighborFinset_eq_degree,S.cubic]; decide)
  obtain ⟨htz,ht'⟩ := mem_erase.mp ht
  let f : V × V × V → ℕ := fun p => (turn G p.1 p.2.1 p.2.2).card
  have hp : 0 < f (x,t,z) :=
    card_pos.mpr (S.allTurns _ _ _ ((G.mem_neighborFinset _ _).mp ht') hxz htz)
  have hne : (univ : Finset (V × V × V)).Nonempty := ⟨(x,t,z),mem_univ _⟩
  obtain ⟨⟨d,p,q⟩,_,hm⟩ := exists_max_image univ f hne
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < (turn G d p q).card from hp.trans_le (hm _ (mem_univ _)))
  obtain ⟨ha,h0,h1,h9⟩ := mt.mp ha
  have max (i j k : V) : (turn G i j k).card ≤ (turn G (a 0) (a 1) (a 9)).card := by
    rw [h0,h1,h9]; exact hm (i,j,k) (mem_univ _)
  obtain ⟨g,hg⟩ := S.vt (a 0) x
  rcases S.sends (a 0) (a 1) (a 9) with h|h
  · exact ⟨g (a 1),hg ▸ (S.rigid_of_max ha h (max _ _ _)).map g⟩
  · have hh : Rigid G (a 0) (a 9) := S.rigid_of_max ha.flip h (by
      change (turn G (a 9) (a 0) (a 8)).card ≤ (turn G (a 0) (a 9) (a 1)).card
      rw [symmetricTurn _ (a 9) (a 1)]
      exact max _ _ _)
    exact ⟨g (a 9),hg ▸ hh.map g⟩

omit [DecidableRel G.Adj] in
lemma rigid_unique (hr : ∀ x y, G.Adj x y → Rigid G x y) (x u v : V) :
    (turn G x u v).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha0,ha1,ha9⟩ := mt.mp ha
  obtain ⟨hb,hb0,hb1,hb9⟩ := mt.mp hb
  have step (i : Fin 10) (h0 : a i = b i) (h1 : a (1+i)=b (1+i))
      (h9 : a (9+i) = b (9+i)) : a (2+i) = b (2+i) := by
    apply (hr _ _ ((ha.atIndex i).step 0)).2 (a (9+i)) _ _ (ha.atIndex i) (hb.atIndex i)
      rfl rfl rfl _ h1.symm h9.symm
    simpa [atIndex] using h0.symm
  have e0 := ha0.trans hb0.symm
  have e1 := ha1.trans hb1.symm
  have e9 := ha9.trans hb9.symm
  have e2 := step 0 e0 e1 e9
  have e3 := step 1 e1 e2 e0
  have e4 := step 2 e2 e3 e1
  have e5 := step 3 e3 e4 e2
  have e6 := step 4 e4 e5 e3
  have e7 := step 5 e5 e6 e4
  have e8 := step 6 e6 e7 e5
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9

lemma Full.loose_here (S : Full G) (hrep : ∃ x u v, 1 < (turn G x u v).card)
    (x : V) : ∃ y, Loose G x y := by
  by_contra! hn
  have hall : ∀ d t, G.Adj d t → Rigid G d t := by
    intro d t hd
    obtain ⟨g,hg⟩ := S.vt d x
    exact (Rigid.iff_map g).mp (by
      rw [hg]
      exact Classical.byContradiction fun hh => hn _ ⟨by rw [← hg]; exact g.map_rel_iff.mpr hd,hh⟩)
  obtain ⟨z,r,s,h⟩ := hrep
  exact (not_lt_of_ge (rigid_unique hall z r s)) h

end Decagon.Rigidity
end

section
/-
# Splitting a repeated turn by the local action
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Rigidity
variable {V : Type} {G : SimpleGraph V} {x y u v : V}
variable {M N : V → V → Prop}
variable [Fintype V] [DecidableRel G.Adj]

lemma Full.pair (S : Full G)
    (part : ∀ z w, G.Adj z w ↔ M z w ∨ N z w)
    (apart : ∀ z w, M z w → ¬ N z w)
    (ms : ∀ z w, M z w → M w z) (ns : ∀ z w, N z w → N w z)
    (hM : Stable G M) (hN : Stable G N)
    (star : Star G x y u v) (ef : M x y) (eu : N x u) (ev : N x v)
    (g : G ≃g G) (hg : g x=x) (hu : g u=v) :
    Paired G M N := by
  have pt (z : V) : ∃ t p q, Star G z t p q ∧ M z t ∧ N z p ∧ N z q ∧
      ∃ j : G ≃g G, j z=z ∧ j p=q := by
    obtain ⟨k,rfl⟩ := S.vt x z
    refine ⟨k y,k u,k v,?_,hM k _ _ ef,hN k _ _ eu,hN k _ _ ev,(k.symm.trans g).trans k,?_,?_⟩
    · exact ⟨k.map_rel_iff.mpr star.e,k.map_rel_iff.mpr star.f,k.map_rel_iff.mpr star.g,
        k.injective.ne star.ne1,k.injective.ne star.ne2,k.injective.ne star.ne3⟩
    · change k (g (k.symm (k x))) = k x
      simp [hg]
    · change k (g (k.symm (k u))) = k v
      simp [hu]
  refine ⟨part,apart,ms,ns,hM,hN,?_,?_⟩
  · intro z
    obtain ⟨t,p,q,hz,ht,hp,hq,_⟩ := pt z
    exact ⟨t,p,q,hz,ht,hp,hq⟩
  · intro z r s hr hs
    obtain ⟨t,p,q,hz,ht,_,_,j,hj,hp⟩ := pt z
    have pick (a : V) (ha : N z a) : a=p ∨ a=q :=
      (three S.cubic hz.e hz.f hz.g ((part _ _).mpr (.inr ha)) hz.ne1 hz.ne2 hz.ne3).resolve_left
        (fun he => apart _ _ ht (he ▸ ha))
    rcases pick r hr with rfl|rfl <;> rcases pick s hs with he|he
    · exact ⟨1,rfl,he.symm⟩
    · exact ⟨j,hj,hp.trans he.symm⟩
    · exact ⟨j.symm,by simpa using congrArg j.symm hj.symm,by rw [he,← hp]; simp⟩
    · exact ⟨1,rfl,he.symm⟩

/-- These cases account for all possible local actions. The two paired
cases put the smaller orbit first. -/
theorem Full.split (S : Full G) (hrep : ∃ x u v, 1 < (turn G x u v).card) :
    Fixed G ∨ Paired G (Loose G) (Rigid G) ∨ Paired G (Rigid G) (Loose G) := by
  by_cases h : Fixed G
  · exact Or.inl h
  right
  unfold Fixed at h
  push Not at h
  obtain ⟨x,u,hu,g,hg,hne⟩ := h
  have hv : G.Adj x (g u) := by
    have he := g.map_rel_iff.mpr hu
    rwa [hg] at he
  obtain ⟨y,hy,huy,hvy⟩ := fourth S.cubic hu hv (Ne.symm hne)
  have hs : Star G x y u (g u) := ⟨hy,hu,hv,huy.symm,hvy.symm,Ne.symm hne⟩
  have part (z w : V) : G.Adj z w ↔ Loose G z w ∨ Rigid G z w := by
    constructor
    · intro e
      by_cases hr : Rigid G z w
      · exact Or.inr hr
      · exact Or.inl ⟨e,hr⟩
    · rintro (e|e) <;> exact e.1
  have ms (z w : V) (e : Loose G z w) : Loose G w z := ⟨e.1.symm,fun f => e.2 (f.symm S)⟩
  have ns (z w : V) (e : Rigid G z w) : Rigid G w z := e.symm S
  by_cases e : Rigid G x u
  · left
    have e' := e.map g
    rw [hg] at e'
    have ez : Loose G x y := by
      obtain ⟨z,hz⟩ := S.loose_here hrep x
      rcases three S.cubic hy hu hv hz.1 hs.ne1 hs.ne2 hs.ne3 with he|he|he
      · exact he ▸ hz
      · exact (hz.2 (by rw [he]; exact e)).elim
      · exact (hz.2 (by rw [he]; exact e')).elim
    exact S.pair part (fun _ _ h1 => h1.2) ms ns loose_stable rigid_stable hs ez e e' g hg rfl
  · right
    have el : Loose G x u := ⟨hu,e⟩
    have el' := loose_stable g _ _ el
    rw [hg] at el'
    have ez : Rigid G x y := by
      obtain ⟨z,hz⟩ := S.rigid_here x
      rcases three S.cubic hy hu hv hz.1 hs.ne1 hs.ne2 hs.ne3 with he|he|he
      · exact he ▸ hz
      · exact (e (he ▸ hz)).elim
      · exact (el'.2 (he ▸ hz)).elim
    exact S.pair (fun z w => (part z w).trans or_comm) (fun _ _ h1 h2 => h2.2 h1)
      ns ms rigid_stable loose_stable hs ez el el' g hg rfl

end Decagon.Rigidity
end

section
/-
# Invariant directed edge labels from a trivial local action

Transport a labeling at one vertex by arbitrary automorphisms. The
stabilizer assumption makes the labels independent of the choice of
transport. Reversal gives an involution on the three labels.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Rigidity
variable {V : Type} {G : SimpleGraph V}

def InverseType (f : Fin 3 → V → V) :=
  (∀ x i, f i (f i x) = x) ∨
    ((∀ x, f 0 (f 0 x) = x) ∧ (∀ x, f 1 (f 2 x) = x) ∧ ∀ x, f 2 (f 1 x) = x)

def Labeled (G : SimpleGraph V) :=
  ∃ f : Fin 3 → V → V,
    (∀ x, Injective (fun i => f i x)) ∧
    (∀ x i, G.Adj x (f i x)) ∧
    (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ i z, g (f i z) = f i (g z)) ∧
    InverseType f

lemma reorder (s : Fin 3 → Fin 3) (h : Involutive s) :
    (∀ i, s i=i) ∨ ∃ p : Fin 3 → Fin 3, Injective p ∧
      s (p 0) = p 0 ∧ s (p 1) = p 2 ∧ s (p 2) = p 1 := by
  by_cases hh : ∀ i, s i=i
  · exact Or.inl hh
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have third : ∀ i j : Fin 3, j ≠ i → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,hki,hkj⟩ := third i (s i) hi
  have hk : s k=k := by
    have tr : ∀ k i j t : Fin 3, k ≠ i → k ≠ j → j ≠ i →
        t ≠ i → t ≠ j → t=k := by decide
    exact tr k i (s i) (s k) hki hkj hi (fun he => hkj (by rw [← he,h k]))
      (h.injective.ne hki)
  have inj : ∀ a b c : Fin 3, a ≠ b → a ≠ c → c ≠ b → Injective ![a,b,c] := by decide
  exact Or.inr ⟨![k,i,s i],inj k i (s i) hki hkj hi,hk,rfl,h i⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma Full.enumerate (S : Full G) (x : V) :
    ∃ f : Fin 3 → V, Injective f ∧ ∀ y, G.Adj x y ↔ ∃ i, f i = y := by
  let e : (G.neighborFinset x) ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe,G.card_neighborFinset_eq_degree,S.cubic])
  refine ⟨fun i => (e.symm i).val,fun i j h => e.symm.injective (Subtype.ext h),?_⟩
  intro y
  rw [← G.mem_neighborFinset]
  constructor
  · intro h
    exact ⟨e ⟨y,h⟩,by simp⟩
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property

theorem Full.labeled (S : Full G) (x : V) (hfix : Fixed G) : Labeled G := by
  obtain ⟨l,hl,hne⟩ := S.enumerate x
  choose g hg using S.vt x
  let f := fun i z => g z (l i)
  have hf (z : V) : Injective (fun i => f i z) := (g z).injective.comp hl
  have adj (z w : V) : G.Adj z w ↔ ∃ i, f i z = w := by
    have hr : G.Adj x ((g z).symm w) ↔ G.Adj z w := by
      rw [← (g z).map_rel_iff]
      simp [hg]
    rw [← hr,hne]
    constructor
    · rintro ⟨i,he⟩
      exact ⟨i,by simp [f,he]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,by simp [f]⟩
  have ha (z : V) (i : Fin 3) : G.Adj z (f i z) := (adj _ _).mpr ⟨i,rfl⟩
  have comm (a : G ≃g G) (i : Fin 3) (z : V) : a (f i z) = f i (a z) := by
    let b := ((g z).trans a).trans (g (a z)).symm
    have hb : b x=x := by
      change (g (a z)).symm (a (g z x))=x
      rw [hg]
      exact (g (a z)).injective (by simp [hg])
    have he := hfix x (l i) ((hne _).mpr ⟨i,rfl⟩) b hb
    change (g (a z)).symm (a (g z (l i))) = l i at he
    simpa [f] using congrArg (g (a z)) he
  have inv (i : Fin 3) : ∃ j, ∀ z, f j (f i z) = z := by
    obtain ⟨j,hj⟩ := (adj (f i x) x).mp (ha x i).symm
    refine ⟨j,?_⟩
    intro z
    have he := congrArg (g z) hj
    rw [comm,comm,hg] at he
    exact he
  choose s hs using inv
  have hss : Involutive s := by
    intro i
    apply hf x
    have he := hs (s i) (f i x)
    rw [hs i x] at he
    exact he
  have equivariant (p : Fin 3 → Fin 3) (z w : V) :
      ∃ a : G ≃g G, a z=w ∧ ∀ i t, a (f (p i) t)=f (p i) (a t) := by
    obtain ⟨a,ha'⟩ := S.vt z w
    exact ⟨a,ha',fun i => comm a (p i)⟩
  rcases reorder s hss with hid|⟨p,hp,h0,h1,h2⟩
  · refine ⟨f,hf,ha,equivariant id,Or.inl ?_⟩
    intro z i
    simpa only [hid] using hs i z
  · refine ⟨fun i => f (p i),fun z => (hf z).comp hp,fun z i => ha z (p i),equivariant p,
      Or.inr ⟨?_,?_,?_⟩⟩
    · intro z
      simpa only [h0] using hs (p 0) z
    · intro z
      simpa only [h2] using hs (p 2) z
    · intro z
      simpa only [h1] using hs (p 1) z

end Decagon.Rigidity
end

section
/-
# Two rigid edges at each vertex give a decagon factor

For a rigid edge, transitivity on directed rigid edges makes the rule
for continuing a decagon uniform. If this rule exchanged the two types,
a decagon would have period three in its edge types. Thus it preserves
them. Each decagon then consists entirely of rigid edges or alternates.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Rigidity
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {M N : V → V → Prop} {x y u v : V}

def E (N : V → V → Prop) (a : Ring V) (i : Fin 10) := N (a i) (a (i+1))

lemma E.angle (N : V → V → Prop) (a : Ring V) (i j : Fin 10) :
    E N (atIndex a j) i ↔ E N a (i+j) := by
  simp only [E,atIndex,add_right_comm i 1 j]

lemma Paired.back (P : Paired G M N) (a : Ring V) : E N a 9 ↔ N (a 0) (a 9) :=
  ⟨fun h => P.ns _ _ h,fun h => P.ns _ _ h⟩

lemma Paired.miff (P : Paired G M N) (h : G.Adj x y) : M x y ↔ ¬ N x y :=
  ⟨P.apart x y,fun hn => ((P.part x y).mp h).resolve_right hn⟩

lemma Paired.Nmap (P : Paired G M N) (g : G ≃g G) (x y : V) : N (g x) (g y) ↔ N x y :=
  ⟨fun h => by simpa using P.stableN g.symm _ _ h,P.stableN g x y⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma Paired.consecutive (P : Paired G M N) (S : Full G) (ha : Good G a) :
    ¬ E N a 0 → E N a 1 := by
  intro h
  by_contra h'
  have hm := (P.miff (ha.step 0)).mpr h
  have hm' := (P.miff (ha.step 1)).mpr h'
  exact ha.inj.ne (by decide : (0 : Fin 10) ≠ 2) (P.unique S (P.ms _ _ hm) hm')

lemma Paired.any_NN (P : Paired G M N) (S : Full G) (x : V) :
    ∃ a : Ring V, Good G a ∧ a 0=x ∧ E N a 9 ∧ E N a 0 := by
  obtain ⟨y,u,v,hs,_,hu,hv⟩ := P.point x
  obtain ⟨a,ha⟩ := S.allTurns x u v hs.f hs.g hs.ne3
  obtain ⟨ha,h0,h1,h9⟩ := mt.mp ha
  refine ⟨a,ha,h0,(P.back a).mpr ?_,?_⟩
  · rw [h0,h9]; exact hv
  · change N (a 0) (a 1)
    rw [h0,h1]; exact hu

lemma Paired.other (P : Paired G M N) (S : Full G) (hy : N x y)
    (hu : N x u) (hv : N x v) (h1 : y ≠ u) (h2 : y ≠ v) : u=v := by
  obtain ⟨p,q,_,he⟩ := P.deg S x
  have hh := (he y).mp hy
  have hp := (he u).mp hu
  have hq := (he v).mp hv
  grind

lemma Full.local_color (S : Full G) (P : Paired G (Loose G) (Rigid G))
    (ha : Good G a) (hb : Good G b) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hr : E (Rigid G) a 0) (h9 : E (Rigid G) a 9) :
    (E (Rigid G) b 9 ↔ a 9 = b 9) ∧ (E (Rigid G) b 1 ↔ (E (Rigid G) a 1 ↔ a 2 = b 2)) := by
  have hr9 := (P.back a).mp h9
  constructor
  · rw [P.back,← h0]
    exact ⟨fun h => P.other S hr hr9 h (ha.inj.ne (by decide))
      (by change a 1 ≠ b 9; rw [h1]; exact hb.inj.ne (by decide)),fun h => h ▸ hr9⟩
  · change Rigid G (b 1) (b 2) ↔ (Rigid G (a 1) (a 2) ↔ a 2=b 2)
    rw [← h1]
    have hrr : Rigid G (a 1) (a 0) := P.ns _ _ hr
    have had : G.Adj (a 1) (b 2) := by rw [h1]; exact hb.step 1
    have hh : Rigid G (a 1) (a 2) → Rigid G (a 1) (b 2) → a 2 = b 2 := by
      intro hp hq
      exact P.other S hrr hp hq (ha.inj.ne (by decide))
        (by rw [h0]; exact hb.inj.ne (by decide))
    have hu : ¬Rigid G (a 1) (a 2) → ¬Rigid G (a 1) (b 2) → a 2 = b 2 :=
      fun hp hq => P.unique S ((P.miff (ha.step 1)).mpr hp) ((P.miff had).mpr hq)
    by_cases he : a 2=b 2
    · rw [he]
      tauto
    · tauto

lemma Full.transmit (S : Full G) (P : Paired G (Loose G) (Rigid G))
    (ha : Good G a) (hb : Good G b) (ha0 : E (Rigid G) a 0)
    (ha9 : E (Rigid G) a 9) (hb0 : E (Rigid G) b 0) :
    E (Rigid G) b 9 ↔ (E (Rigid G) a 1 ↔ E (Rigid G) b 1) := by
  obtain ⟨g,h0,h1⟩ := P.arc S (show Rigid G (a 0) (a 1) from ha0)
    (show Rigid G (b 0) (b 1) from hb0)
  have h0' : E (Rigid G) (g ∘ a) 0 := P.stableN _ _ _ ha0
  have h9' : E (Rigid G) (g ∘ a) 9 := P.stableN _ _ _ ha9
  have hx := S.local_color P (ha.map g) hb h0 h1 h0' h9'
  have he : g (a 9) = b 9 ↔ g (a 2) = b 2 := by
    have h : Rigid G (b 0) (b 1) := hb0
    exact ⟨fun e => h.2 (b 9) _ _ (ha.map g) hb h0 h1 e rfl rfl rfl,
      fun e => (h.symm S).2 (b 2) _ _ (ha.map g).rev hb.rev h1 h0 e rfl rfl rfl⟩
  have h1' : E (Rigid G) (g ∘ a) 1 ↔ E (Rigid G) a 1 := P.Nmap g _ _
  have ht := hx.2
  rw [h1'] at ht
  rw [hx.1]
  change g (a 9) = b 9 ↔ _
  rw [he]
  change E (Rigid G) b 1 ↔ (E (Rigid G) a 1 ↔ g (a 2) = b 2) at ht
  tauto

end Decagon.Rigidity
end

section
/-
# Rigid double-orbit factor and mixed decagon structure
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Rigidity
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

lemma no_period_three (p : Fin 10 → Prop)
    (h9 : p 9) (h0 : p 0)
    (hn : ∀ i, ¬p i → p (i+1))
    (hs : ∀ i, p i → (p (9+i) ↔ ¬ p (1+i))) : False := by
  have h1 : ¬p 1 := (hs 0 h0).mp h9
  have h2 := hn 1 h1
  have h3 : p 3 := Classical.byContradiction fun h => h1 ((hs 2 h2).mpr h)
  have h4 := (hs 3 h3).mp h2
  have h5 := hn 4 h4
  have h6 : p 6 := Classical.byContradiction fun h => h4 ((hs 5 h5).mpr h)
  have h7 := (hs 6 h6).mp h5
  have h8 := hn 7 h7
  exact (hs 9 h9).mp h8 h0

lemma propagate (p : Fin 10 → Prop)
    (hs : ∀ i, p i → (p (9+i) ↔ p (1+i))) (h9 : p 9) (h0 : p 0) :
    ∀ i, p i := by
  have h1 := (hs 0 h0).mp h9
  have h2 := (hs 1 h1).mp h0
  have h3 := (hs 2 h2).mp h1
  have h4 := (hs 3 h3).mp h2
  have h5 := (hs 4 h4).mp h3
  have h6 := (hs 5 h5).mp h4
  have h7 := (hs 6 h6).mp h5
  have h8 := (hs 7 h7).mp h6
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

variable [Fintype V] [DecidableRel G.Adj]

lemma Full.consecutive (S : Full G) (P : Paired G (Loose G) (Rigid G))
    (ha : Good G a) (i : Fin 10) :
    ¬ E (Rigid G) a i → E (Rigid G) a (i+1) := by
  simpa only [E.angle,zero_add,add_comm 1 i] using P.consecutive S (ha.atIndex i)

lemma Full.firstNN (S : Full G) (P : Paired G (Loose G) (Rigid G))
    (ha : Good G a) (ha9 : E (Rigid G) a 9) (ha0 : E (Rigid G) a 0) :
    E (Rigid G) a 1 := by
  by_contra hn
  apply no_period_three _ ha9 ha0 (S.consecutive P ha)
  intro i hi
  have h0 : E (Rigid G) (atIndex a i) 0 := by rw [E.angle,zero_add]; exact hi
  have h := S.transmit P ha (ha.atIndex i) ha0 ha9 h0
  rw [E.angle,E.angle] at h
  tauto

lemma Full.carries (S : Full G) (P : Paired G (Loose G) (Rigid G))
    (hb : Good G b) (i : Fin 10) (hi : E (Rigid G) b i) :
    E (Rigid G) b (9+i) ↔ E (Rigid G) b (1+i) := by
  obtain ⟨a,ha,_,h9,ha0⟩ := P.any_NN S (b 0)
  have h1 := S.firstNN P ha h9 ha0
  have h0 : E (Rigid G) (atIndex b i) 0 := by rw [E.angle,zero_add]; exact hi
  have h := S.transmit P ha (hb.atIndex i) ha0 h9 h0
  rw [E.angle,E.angle] at h
  tauto

lemma Full.tiles (S : Full G) (P : Paired G (Loose G) (Rigid G)) (x : V) :
    ∃ c : Ring V, Good G c ∧ c 0=x ∧ ∀ i, Rigid G (c i) (c (i+1)) := by
  obtain ⟨c,hc,h0,h9,hr⟩ := P.any_NN S x
  exact ⟨c,hc,h0,propagate _ (S.carries P hc) h9 hr⟩

lemma Full.mixed (S : Full G) (P : Paired G (Loose G) (Rigid G))
    (c : Ring V) (hc : Good G c) :
    (∀ i, Rigid G (c i) (c (i+1))) ∨ ∀ i, Rigid G (c i) (c (i+1)) ↔
      ¬ Rigid G (c (i+1)) (c (i+2)) := by
  by_cases h : ∀ i, E (Rigid G) c i
  · exact Or.inl h
  right
  intro i
  rw [show i+2=i+1+1 by abel]
  change E (Rigid G) c i ↔ ¬E (Rigid G) c (i+1)
  refine ⟨fun hi hi' => ?_,fun hn => Classical.byContradiction fun hi => hn (S.consecutive P hc i hi)⟩
  have h9 : E (Rigid G) (atIndex c (i+1)) 9 := by
    rw [E.angle,(by decide : ∀ j : Fin 10, 9+(j+1)=j) i]
    exact hi
  have h0 : E (Rigid G) (atIndex c (i+1)) 0 := by rw [E.angle,zero_add]; exact hi'
  apply h
  intro j
  have he := propagate _ (S.carries P (hc.atIndex (i+1))) h9 h0 (j-(i+1))
  rwa [E.angle,sub_add_cancel] at he

end Decagon.Rigidity
end

section
/-
# A decagon centered on the two nonrigid edges

Suppose every vertex has one rigid incident edge. An oriented decagon
using the other two edges at its initial vertex is called centered.
Its first continuation must use the rigid edge, and it is uniquely
determined by its orientation. Local symmetry reflects this decagon at
the center. Consequently the fourth edge is rigid as well.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Rigidity
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}
variable {x y u v : V}

structure Centered (G : SimpleGraph V) (a : Ring V) : Prop where
  good : Good G a
  right : Loose G (a 0) (a 1)
  left : Loose G (a 0) (a 9)

lemma Centered.flip (h : Centered G a) : Centered G (Decagon.flip a) :=
  ⟨h.good.flip,h.left,h.right⟩

lemma Centered.map (h : Centered G a) (g : G ≃g G) : Centered G (g ∘ a) :=
  ⟨h.good.map g,loose_stable g _ _ h.right,loose_stable g _ _ h.left⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma Paired.exchanges {M N : V → V → Prop} (P : Paired G M N) (S : Full G)
    (hy : N x y) (hu : N x u) (h : y ≠ u) :
    ∃ g : G ≃g G, g x=x ∧ g y=u ∧ g u=y := by
  obtain ⟨g,hg,he⟩ := P.swap _ _ _ hy hu
  refine ⟨g,hg,he,?_⟩
  exact P.other S hu (by rw [← hg]; exact P.stableN _ _ _ hu) hy
    (fun eq => g.injective.ne h (he.trans eq)) h.symm

lemma Centered.sends (ha : Centered G a) (S : Full G)
    (P : Paired G (Rigid G) (Loose G)) : Sends G (a 0) (a 1) (a 9) := by
  rcases S.sends (a 0) (a 1) (a 9) with h|h
  · exact h
  obtain ⟨g,h0,h1,h9⟩ := P.exchanges S ha.right ha.left (ha.good.inj.ne (by decide))
  intro p q hp hq p0 p1 p9 q0 q1 q9
  exact g.injective (h _ _ (hp.map g) (hq.map g)
    ((congrArg g p0).trans h0) ((congrArg g p1).trans h1) ((congrArg g p9).trans h9)
    ((congrArg g q0).trans h0) ((congrArg g q1).trans h1) ((congrArg g q9).trans h9))

lemma Centered.second (ha : Centered G a) (S : Full G)
    (P : Paired G (Rigid G) (Loose G)) : Rigid G (a 1) (a 2) := by
  rcases (P.part _ _).mp (ha.good.step 1) with h|h
  · exact h
  obtain ⟨g,h1,h0⟩ := P.arc S (P.ns _ _ ha.right) ha.right
  have h2 : g (a 2) = a 9 := P.other S ha.right
    (by rw [← h1]; exact P.stableN _ _ _ h) ha.left
    (by rw [← h0]; exact g.injective.ne (ha.good.inj.ne (by decide)))
    (ha.good.inj.ne (by decide))
  apply False.elim
  apply ha.right.2
  apply S.rigid_of_max ha.good (ha.sends S P)
  apply card_le_card_of_injOn (fun d => g ∘ d)
  · intro d hd
    obtain ⟨hd,d0,d1,d9⟩ := mt.mp hd
    exact mt.mpr ⟨hd.map g,(congrArg g d0).trans h1,(congrArg g d1).trans h0,
      (congrArg g d9).trans h2⟩
  · intro d _ f _ he
    exact funext fun i => g.injective (congrFun he i)

lemma Centered.third (ha : Centered G a) (S : Full G)
    (P : Paired G (Rigid G) (Loose G)) : Loose G (a 2) (a 3) := by
  rcases (P.part _ _).mp (ha.good.step 2) with h|h
  · exact (ha.good.inj.ne (by decide : (1 : Fin 10) ≠ 3)
      (P.unique S (P.ms _ _ (ha.second S P)) h)).elim
  exact h

lemma Centered.agree (ha : Centered G a) (S : Full G)
    (P : Paired G (Rigid G) (Loose G)) (hb : Centered G b)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (h9 : a 9=b 9) :
    a 2=b 2 ∧ a 3=b 3 := by
  have h2 := ha.sends S P a b ha.good hb.good rfl rfl rfl h0.symm h1.symm h9.symm
  exact ⟨h2,(ha.second S P).2 (a 0) _ _ ha.good.shift hb.good.shift
    rfl rfl rfl h1.symm h2.symm h0.symm⟩

lemma Centered.unique (ha : Centered G a) (S : Full G)
    (P : Paired G (Rigid G) (Loose G)) (hg : Girth G) (hb : Centered G b)
    (h0 : a 0=b 0) (h1 : a 1=b 1) (h9 : a 9=b 9) : a=b := by
  obtain ⟨h2,h3⟩ := ha.agree S P hb h0 h1 h9
  obtain ⟨h8,h7⟩ := ha.flip.agree S P hb.flip h0 h9 h1
  obtain ⟨h4,h5,h6⟩ := arm_eq hg (ha.good.atIndex 2) (hb.good.atIndex 2) h3 h7
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

lemma Centered.reflection (ha : Centered G a) (S : Full G)
    (P : Paired G (Rigid G) (Loose G)) (hg : Girth G) :
    ∃ g : G ≃g G, ∀ i, g (a i) = a (-i) := by
  obtain ⟨g,h0,h1,h9⟩ := P.exchanges S ha.right ha.left (ha.good.inj.ne (by decide))
  exact ⟨g,congrFun ((ha.map g).unique S P hg ha.flip h0 h1 h9)⟩

lemma Centered.fourth (ha : Centered G a) (S : Full G)
    (P : Paired G (Rigid G) (Loose G)) (hg : Girth G) :
    Rigid G (a 3) (a 4) := by
  rcases (P.part _ _).mp (ha.good.step 3) with h|h
  · exact h
  have h3 : Centered G (atIndex a 3) :=
    ⟨ha.good.atIndex 3,h,P.ns _ _ (ha.third S P)⟩
  have h45 : Rigid G (a 4) (a 5) := h3.second S P
  obtain ⟨g,he⟩ := ha.reflection S P hg
  have h65 : Rigid G (a 6) (a 5) := by
    have h' := h45.map g
    rw [he,he] at h'
    exact h'
  exact (ha.good.inj.ne (by decide : (4 : Fin 10) ≠ 6)
    (P.unique S (P.ms _ _ h45) (P.ms _ _ h65))).elim

end Decagon.Rigidity
end

section
/-
# A single rigid edge at each vertex forces a 16-cycle

Let c be the centered decagon at vertex 0. The centered decagons a,b at
positions 3 and 7 follow c back to 0 for three steps. Both continue along
the same rigid edge at 0, where they diverge. Their remaining six-step
arcs and the four-step arc of c give a nonbacktracking closed walk of
length 16. Girth ten ensures its simplicity.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Rigidity
variable {V : Type} {G : SimpleGraph V} {a b c : Ring V}

lemma close16 (hg : Girth G) (hc : Good G c) (ha : Good G a) (hb : Good G b)
    (ha0 : a 0=c 3) (hb0 : b 0=c 7) (h4 : a 4=b 4)
    (ha9 : a 9≠c 4) (hb9 : b 9≠c 6) (h5 : b 5≠a 5) : cycleGraph 16 ⊑ G := by
  let f : Fin 16 → V := ![c 3,c 4,c 5,c 6,c 7,b 9,b 8,b 7,b 6,b 5,b 4,a 5,a 6,a 7,a 8,a 9]
  have he : ∀ i, G.Adj (f i) (f (i+1)) := by
    intro i
    fin_cases i
    · exact hc.step 3
    · exact hc.step 4
    · exact hc.step 5
    · exact hc.step 6
    · change G.Adj (c 7) (b 9)
      rw [← hb0]
      exact (hb.step 9).symm
    · exact (hb.step 8).symm
    · exact (hb.step 7).symm
    · exact (hb.step 6).symm
    · exact (hb.step 5).symm
    · exact (hb.step 4).symm
    · change G.Adj (b 4) (a 5)
      rw [← h4]
      exact ha.step 4
    · exact ha.step 5
    · exact ha.step 6
    · exact ha.step 7
    · exact ha.step 8
    · change G.Adj (a 9) (c 3)
      rw [← ha0]
      exact ha.step 9
  refine makeCycle _ (shortRing hg _ he ?_ (by decide)) he
  intro i
  fin_cases i
  · exact hc.inj.ne (by decide : (3 : Fin 10) ≠ 5)
  · exact hc.inj.ne (by decide : (4 : Fin 10) ≠ 6)
  · exact hc.inj.ne (by decide : (5 : Fin 10) ≠ 7)
  · exact hb9.symm
  · change c 7 ≠ b 8
    rw [← hb0]
    exact hb.inj.ne (by decide)
  · exact hb.inj.ne (by decide : (9 : Fin 10) ≠ 7)
  · exact hb.inj.ne (by decide : (8 : Fin 10) ≠ 6)
  · exact hb.inj.ne (by decide : (7 : Fin 10) ≠ 5)
  · exact hb.inj.ne (by decide : (6 : Fin 10) ≠ 4)
  · exact h5
  · change b 4 ≠ a 6
    rw [← h4]
    exact ha.inj.ne (by decide)
  · exact ha.inj.ne (by decide : (5 : Fin 10) ≠ 7)
  · exact ha.inj.ne (by decide : (6 : Fin 10) ≠ 8)
  · exact ha.inj.ne (by decide : (7 : Fin 10) ≠ 9)
  · change a 8 ≠ c 3
    rw [← ha0]
    exact ha.inj.ne (by decide)
  · exact ha9

variable [Fintype V] [DecidableRel G.Adj]

lemma Centered.arm (hc : Centered G c) (S : Full G)
    (P : Paired G (Rigid G) (Loose G)) (hg : Girth G) :
    ∃ a : Ring V, Centered G a ∧ a 0=c 3 ∧ a 1=c 2 ∧ a 2=c 1 ∧ a 3=c 0 ∧ a 9≠c 4 := by
  have h32 := P.ns _ _ (hc.third S P)
  obtain ⟨p,q,hpq,he⟩ := P.deg S (c 3)
  obtain ⟨u,hu,hn⟩ : ∃ u, Loose G (c 3) u ∧ c 2 ≠ u := by
    by_cases h : c 2=p
    · exact ⟨q,(he _).mpr (.inr rfl),by rw [h]; exact hpq⟩
    · exact ⟨p,(he _).mpr (.inl rfl),h⟩
  obtain ⟨a,ha⟩ := S.allTurns _ _ _ h32.1 hu.1 hn
  obtain ⟨ha,h0,h1,h9⟩ := mt.mp ha
  have hca : Centered G a :=
    ⟨ha,by rw [h0,h1]; exact h32,by rw [h0,h9]; exact hu⟩
  have h21 := P.ms _ _ (hc.second S P)
  have h2 : a 2=c 1 := P.unique S (hca.second S P) (by rw [h1]; exact h21)
  have h3 : a 3=c 0 := h21.2 (c 3) _ _ ha.shift (hc.good.atIndex 2).flip h1 h2 h0 rfl rfl rfl
  have h9' : a 9≠c 4 := fun e => hu.2 (by rw [← h9,e]; exact hc.fourth S P hg)
  exact ⟨a,hca,h0,h1,h2,h3,h9'⟩

theorem Full.sixteen (S : Full G) (P : Paired G (Rigid G) (Loose G))
    (hg : Girth G) (x : V) : cycleGraph 16 ⊑ G := by
  obtain ⟨c,hc,_,h9,h0⟩ := P.any_NN S x
  have center : Centered G c := ⟨hc,h0,(P.back c).mp h9⟩
  obtain ⟨a,ha,ha0,_,ha2,ha3,ha9⟩ := center.arm S P hg
  obtain ⟨b,hb,hb0,_,hb2,hb3,hb9⟩ := center.flip.arm S P hg
  have h3 : b 3=a 3 := hb3.trans ha3.symm
  have h4 : b 4=a 4 := P.unique S (hb.fourth S P hg) (by rw [h3]; exact ha.fourth S P hg)
  refine close16 hg hc ha.good hb.good ha0 hb0 h4.symm ha9 hb9 ?_
  intro h5
  have hr := P.ms _ _ (ha.fourth S P hg)
  have h2 : b 2=a 2 := hr.2 (a 5) (flip (atIndex b 4)) (flip (atIndex a 4))
    (hb.good.atIndex 4).flip (ha.good.atIndex 4).flip h4 h3 h5 rfl rfl rfl
  exact hc.inj.ne (by decide : (9 : Fin 10) ≠ 1) (hb2.symm.trans (h2.trans ha2))

end Decagon.Rigidity
end

section
/-
# Forbidden relations

Straight relations shorter than the girth are impossible. A cyclically
straight relation of length sixteen gives a simple cycle, since the
shorter of the two arcs between a repeated vertex has length at most eight.
-/
namespace Decagon.Labels
open SimpleGraph Function

variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V} {w : Word}

lemma straight_pair (h : straight d w = true) (i : ℕ) (hi : i+1 < w.length) :
    back d w[i] ≠ w[i+1] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b u =>
      rw [straight,Bool.and_eq_true,decide_eq_true_eq] at h
      cases i with
      | zero => exact h.1
      | succ j =>
        exact ih h.2 j (by simpa using hi)

def seq (f : Letter → V → V) (w : Word) (x : V) (i : ℕ) :=
  follow f (w.take i) x

lemma seq_succ (f : Letter → V → V) (x : V) (i : ℕ) (h : i < w.length) :
    seq f w x (i+1) = f w[i] (seq f w x i) := by
  simp only [seq,List.take_succ_eq_append_getElem h,follow_append,follow]

lemma path_of_straight (hf : ∀ x, Injective (fun i => f i x))
    (adj : ∀ x i, G.Adj x (f i x)) (hi : Inverts d f)
    (x : V) (h : straight d w = true) : Path G (seq f w x) w.length := by
  constructor
  · intro i him
    rw [seq_succ f x i him]
    exact adj _ _
  · intro i him he
    apply straight_pair h i him
    apply hf (seq f w x (i+1))
    change f _ _ = f _ _
    rw [← seq_succ f x (i+1) him,seq_succ f x i (by omega),hi]
    exact he

lemma cycle_of_sixteen {p : ℕ → V} (hg : Girth G) (hp : Path G p 17)
    (h0 : p 16 = p 0) (h1 : p 17 = p 1) : cycleGraph 16 ⊑ G := by
  let c : Fin 16 → V := fun i => p i.val
  have reduce (k : ℕ) (hk : k < 18) : p (k%16) = p k := by
    by_cases h : k < 16
    · rw [Nat.mod_eq_of_lt h]
    rcases (show k=16 ∨ k=17 by omega) with rfl|rfl
    · exact h0.symm
    · exact h1.symm
  have hs (i : Fin 16) : G.Adj (c i) (c (i+1)) := by
    dsimp only [c]
    rw [Fin.val_add,show (1 : Fin 16).val = 1 by rfl,reduce _ (by omega)]
    exact hp.step i.val (by omega)
  have hn (i : Fin 16) : c i ≠ c (i+2) := by
    dsimp only [c]
    rw [Fin.val_add,show (2 : Fin 16).val = 2 by rfl,reduce _ (by omega)]
    exact hp.nb i.val (by omega)
  exact makeCycle c (shortRing hg c hs hn (by decide)) hs

lemma no_bad (hf : ∀ x, Injective (fun i => f i x))
    (adj : ∀ x i, G.Adj x (f i x)) (hi : Inverts d f)
    (hg : Girth G) (h16 : ¬ cycleGraph 16 ⊑ G) (x : V)
    (hw : Closed f w) : bad d w ≠ true := by
  intro h
  unfold bad at h
  split at h
  next hlen =>
    have hp := path_of_straight hf adj hi x h
    have h17 : (w ++ w.take 1).length = 17 := by simp [hlen]
    rw [h17] at hp
    apply h16
    apply cycle_of_sixteen hg hp
    · simp only [seq,← hlen,List.take_left,List.take_zero,follow]
      exact hw x
    · simp only [seq,← h17,List.take_length,follow_append,hw x,
        List.take_append_of_le_length (show 1 ≤ w.length by omega)]
  next =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have hp := path_of_straight hf adj hi x h.2
    apply hp.ne hg h.1.1 h.1.2
    simp only [seq,List.take_zero,List.take_length,follow,hw x]

lemma must_be_thin (hf : ∀ x, Injective (fun i => f i x))
    (adj : ∀ x i, G.Adj x (f i x)) (hi : Inverts d f)
    (hg : Girth G) (h16 : ¬ cycleGraph 16 ⊑ G) (x : V)
    (hw : Closed f w) (hl : w.length = 10)
    (hs : straight d w = true) (hc : cyclic d w = true) :
    w = thin w := by
  obtain _|⟨a,t⟩ := w
  · simp at hl
  have hn : t.length = 9 := by simpa using hl
  obtain ⟨k,hk,hspell⟩ := spelled a t hs
  rw [hn] at hk hspell
  have ht := table_checked d a ⟨k,hk⟩
  change verify d (spell d a 9 k) (certificate d a k) = true at ht
  rw [hspell] at ht
  have hb := no_bad hf adj hi hg h16 x (hw.result hi (certificate d a k))
  simpa only [verify,hc,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    decide_eq_true_eq, hb, Bool.false_eq_true, or_false] using ht

end Decagon.Labels
end

section
/-
# Repeated turns in a graph with invariant directed labels

The label word of a decagon acts as the identity everywhere by transitivity.
The finite test then implies that this word repeats two letters five times.
Its first and last letter can be read from just the prescribed turn.
-/

namespace Decagon.Labels
open SimpleGraph Function Finset
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V}
variable {d : Bool} {f : Letter → V → V} {w : Word}
variable {l m : Fin 10 → Letter} {a b : Ring V}

def letters (l : Fin 10 → Letter) : Word :=
  [l 0,l 1,l 2,l 3,l 4,l 5,l 6,l 7,l 8,l 9]

lemma transport (hs : ∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ i z, g (f i z) = f i (g z))
    (x : V) (h : follow f w x = x) : Closed f w := by
  intro y
  obtain ⟨g,rfl,hg⟩ := hs x y
  have comm (u : Word) (z : V) : g (follow f u z) = follow f u (g z) := by
    induction u generalizing z with
    | nil => rfl
    | cons i t ih => simp only [follow,ih,hg]
  rw [← comm,h]

lemma decagon_thin (hf : ∀ x, Injective (fun i => f i x))
    (adj : ∀ x i, G.Adj x (f i x))
    (hs : ∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ i z, g (f i z) = f i (g z))
    (hi : Inverts d f) (hg : Girth G) (h16 : ¬ cycleGraph 16 ⊑ G)
    (ha : Good G a) (hl : ∀ i, f (l i) (a i) = a (i+1)) :
    letters l = thin (letters l) := by
  have hn (i : Fin 10) : back d (l i) ≠ l (i+1) := by
    intro he
    have hh := hi (l i) (a i)
    rw [he,hl,hl] at hh
    exact (show ∀ j : Fin 10, j+1+1 ≠ j by decide) i (ha.inj hh)
  refine must_be_thin hf adj hi hg h16 (a 0) (transport hs (a 0) ?_) rfl ?_ ?_
  · simp only [letters,follow]
    rw [show f (l 0) (a 0) = a 1 from hl 0,show f (l 1) (a 1) = a 2 from hl 1,
        show f (l 2) (a 2) = a 3 from hl 2,show f (l 3) (a 3) = a 4 from hl 3,
        show f (l 4) (a 4) = a 5 from hl 4,show f (l 5) (a 5) = a 6 from hl 5,
        show f (l 6) (a 6) = a 7 from hl 6,show f (l 7) (a 7) = a 8 from hl 7,
        show f (l 8) (a 8) = a 9 from hl 8,show f (l 9) (a 9) = a 0 from hl 9]
  · simp only [letters,straight,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,True.intro⟩
  · simp only [cyclic,letters,List.take_succ_cons,List.take_zero,List.cons_append,
      List.nil_append,straight,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hn 0,hn 1,hn 2,hn 3,hn 4,hn 5,hn 6,hn 7,hn 8,hn 9,True.intro⟩

lemma equal_of_thin (hf : ∀ x, Injective (fun i => f i x))
    (hl : ∀ i, f (l i) (a i) = a (i+1)) (hm : ∀ i, f (m i) (b i) = b (i+1))
    (htl : letters l = thin (letters l)) (htm : letters m = thin (letters m))
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h9 : a 9 = b 9) : a = b := by
  have first : l 0 = m 0 := by
    apply hf (a 0)
    change f _ _ = f _ _
    rw [show f (l 0) (a 0) = a 1 from hl 0,h0,h1]
    exact (hm 0).symm
  have last : l 9 = m 9 := by
    apply hf (a 9)
    change f _ _ = f _ _
    rw [show f (l 9) (a 9) = a 0 from hl 9,h0,h9]
    exact (hm 9).symm
  have he : letters l = letters m := by
    rw [htl,htm]
    change List.flatten (List.replicate 5 [l 0,l 9]) = List.flatten (List.replicate 5 [m 0,m 9])
    rw [first,last]
  have hlm : l = m := by
    simp only [letters,List.cons.injEq] at he
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := he
    funext i
    fin_cases i <;> assumption
  subst m
  have hh (n : ℕ) : a (n : Fin 10) = b (n : Fin 10) := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using h0
    | succ n ih => rw [Nat.cast_succ,← hl,← hm,ih]
  funext i
  simpa using hh i.val

variable [Fintype V] [DecidableRel G.Adj]

lemma choose_labels (hd : ∀ x, G.degree x = 3)
    (hf : ∀ x, Injective (fun i => f i x)) (adj : ∀ x i, G.Adj x (f i x))
    (ha : Good G a) : ∃ l : Fin 10 → Letter, ∀ i, f (l i) (a i) = a (i+1) := by
  have exists_at (i : Fin 10) : ∃ j, f j (a i) = a (i+1) := by
    rcases three hd (adj _ 0) (adj _ 1) (adj _ 2) (ha.step i)
        ((hf _).ne (by decide)) ((hf _).ne (by decide)) ((hf _).ne (by decide)) with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  exact Classical.axiomOfChoice exists_at

theorem turn_le_one (hd : ∀ x, G.degree x = 3) (f : Fin 3 → V → V)
    (hf : ∀ x, Injective (fun i => f i x)) (adj : ∀ x i, G.Adj x (f i x))
    (hs : ∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ i z, g (f i z) = f i (g z))
    (hi : (∀ x i, f i (f i x) = x) ∨
      ((∀ x, f 0 (f 0 x) = x) ∧ (∀ x, f 1 (f 2 x) = x) ∧ ∀ x, f 2 (f 1 x) = x))
    (hg : Girth G) (h16 : ¬ cycleGraph 16 ⊑ G) (x u v : V) :
    (turn G x u v).card ≤ 1 := by
  obtain ⟨d,hinv⟩ : ∃ d : Bool, Inverts d f := by
    rcases hi with hi|⟨h0,h1,h2⟩
    · exact ⟨false,fun i z => hi z i⟩
    · refine ⟨true,fun i z => ?_⟩
      fin_cases i
      · exact h0 z
      · exact h2 z
      · exact h1 z
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha0,ha1,ha9⟩ := Decagon.mt.mp ha
  obtain ⟨hb,hb0,hb1,hb9⟩ := Decagon.mt.mp hb
  obtain ⟨l,hl⟩ := choose_labels hd hf adj ha
  obtain ⟨m,hm⟩ := choose_labels hd hf adj hb
  exact equal_of_thin hf hl hm (decagon_thin hf adj hs hinv hg h16 ha hl)
    (decagon_thin hf adj hs hinv hg h16 hb hm)
    (ha0.trans hb0.symm) (ha1.trans hb1.symm) (ha9.trans hb9.symm)

end Decagon.Labels
end

section
/- Spanning decagon factors with possibly alternating mixed decagons.
Adapted by @janusnode from the unique-support proof in PR 202097.
The first-return arithmetic mechanism follows Jonas Jakob Gebendorfer
for dodecagons. The period-three decagon gate is @janusnode's R5 result.
-/
namespace Decagon.Spanning
-- Source: CycleFactor.lean
/- Coordinates for a spanning family of equal-length cycles with unique supports.
This is a structural lemma, not an Erdős 64 conclusion. -/
namespace CycleFactor
open SimpleGraph Function
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable def support {n : Nat} {G : SimpleGraph V} (C : (cycleGraph n).Copy G) : Finset V :=
  Finset.univ.image C

noncomputable def supports (n : Nat) (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.image (fun C : (cycleGraph n).Copy G => support C)

abbrev Factor (n : Nat) (G : SimpleGraph V) := {S : Finset V // S ∈ supports n G}

omit [Fintype V] in
lemma mem_support {n : Nat} {G : SimpleGraph V} (C : (cycleGraph n).Copy G) (v : V) :
    v ∈ support C ↔ v ∈ Set.range C := by
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]

lemma mem_supports {n : Nat} {G : SimpleGraph V} (S : Finset V) :
    S ∈ supports n G ↔ ∃ C : (cycleGraph n).Copy G, support C = S := by
  simp only [supports, Finset.mem_image, Finset.mem_univ, true_and]

noncomputable def representative {n : Nat} {G : SimpleGraph V} (F : Factor n G) :
    (cycleGraph n).Copy G := Classical.choose ((mem_supports F.val).mp F.property)

lemma representative_support {n : Nat} {G : SimpleGraph V} (F : Factor n G) :
    support (representative F) = F.val :=
  Classical.choose_spec ((mem_supports F.val).mp F.property)

noncomputable def vertex {n : Nat} {G : SimpleGraph V} (p : Factor n G × Fin n) : V :=
  representative p.1 p.2

/-- Different cycle supports are disjoint whenever supports through a vertex are unique. -/
theorem factor_disjoint {n : Nat} {G : SimpleGraph V}
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D)
    (F H : Factor n G) (different : F ≠ H) : Disjoint F.val H.val := by
  apply Finset.disjoint_left.mpr
  intro v hvF hvH
  have same := unique (representative F) (representative H) v
    ((mem_support _ v).mp ((representative_support F).symm ▸ hvF))
    ((mem_support _ v).mp ((representative_support H).symm ▸ hvH))
  have supportsSame : F.val = H.val := by
    rw [← representative_support F, ← representative_support H]
    ext w
    exact (mem_support _ w).trans ((Set.ext_iff.mp same w).trans (mem_support _ w).symm)
  exact different (Subtype.ext supportsSame)

theorem vertex_injective {n : Nat} {G : SimpleGraph V}
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    Injective (vertex (n := n) (G := G)) := by
  rintro ⟨F, i⟩ ⟨H, j⟩ eq
  change representative F i = representative H j at eq
  have hvF : representative F i ∈ F.val := by
    rw [← representative_support F]; exact (mem_support _ _).mpr ⟨i, rfl⟩
  have hvH : representative H j ∈ H.val := by
    rw [← representative_support H]; exact (mem_support _ _).mpr ⟨j, rfl⟩
  have same : F = H := by
    by_contra diff
    exact Finset.disjoint_left.mp (factor_disjoint unique F H diff) hvF (eq.symm ▸ hvH)
  subst H
  have indices : i = j := (representative F).injective eq
  subst j
  rfl

theorem vertex_surjective {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C) :
    Surjective (vertex (n := n) (G := G)) := by
  intro v
  obtain ⟨C, hv⟩ := cover v
  let F : Factor n G := ⟨support C, (mem_supports _).mpr ⟨C, rfl⟩⟩
  have member : v ∈ support (representative F) := by
    rw [representative_support]; exact (mem_support C v).mpr hv
  obtain ⟨i, hi⟩ := (mem_support _ v).mp member
  exact ⟨(F, i), hi⟩

/-- Explicit product coordinates for the finite cycle factor. -/
noncomputable def coordinates {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C)
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    (Factor n G × Fin n) ≃ V :=
  Equiv.ofBijective vertex ⟨vertex_injective unique, vertex_surjective cover⟩

theorem card_eq {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C)
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    Fintype.card V = n * Fintype.card (Factor n G) := by
  have h := Fintype.card_congr (coordinates cover unique)
  simpa [Fintype.card_prod, mul_comm] using h.symm

end CycleFactor
namespace DecagonFactorMatching

open SimpleGraph Function Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

abbrev Cycle (G : SimpleGraph V) := (cycleGraph 10).Copy G
abbrev Cover (G : SimpleGraph V) := ∀ v : V, ∃ C : DecagonFactorMatching.Cycle G, v ∈ Set.range C
abbrev Unique (G : SimpleGraph V) := ∀ (C D : DecagonFactorMatching.Cycle G) (v : V),
  v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D

def GirthTen (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < 10 → ¬ cycleGraph n ⊑ G

theorem girth_of_forbidden
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (four : ¬ cycleGraph 4 ⊑ G) (six : ¬ cycleGraph 6 ⊑ G)
    (eight : ¬ cycleGraph 8 ⊑ G) : GirthTen G := by
  intro n three bound
  interval_cases n
  · exact odd 1 (by omega)
  · exact four
  · exact odd 2 (by omega)
  · exact six
  · exact odd 3 (by omega)
  · exact eight
  · exact odd 4 (by omega)

private def distance (i j : Fin 10) : ℕ := min (j - i).val (i - j).val
private def forward (i j : Fin 10) : List (Fin 10) :=
  List.ofFn fun k : Fin ((j - i).val + 1) => i + ⟨k.val % 10, Nat.mod_lt _ (by decide)⟩
private def arc (i j : Fin 10) : List (Fin 10) :=
  if (j - i).val ≤ 5 then forward i j else (forward j i).reverse

private theorem distance_bound : ∀ i j : Fin 10, distance i j ≤ 5 := by decide
private theorem arc_length : ∀ i j : Fin 10, (arc i j).length = distance i j + 1 := by decide
private theorem arc_head : ∀ i j : Fin 10, (arc i j).head? = some i := by decide
private theorem arc_last : ∀ i j : Fin 10, (arc i j).getLast? = some j := by decide
private theorem arc_nodup : ∀ i j : Fin 10, (arc i j).Nodup := by decide
private theorem arc_chain : ∀ i j : Fin 10, (arc i j).IsChain (cycleGraph 10).Adj := by decide

private theorem arc_path (C : DecagonFactorMatching.Cycle G) (i j : Fin 10) :
    ∃ p : G.Walk (C i) (C j), p.length = distance i j ∧ p.IsPath := by
  let A : List V := (arc i j).map C
  have live : A ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [A, List.length_map, arc_length, List.length_nil] at bad
    omega
  have head : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have last : A.getLast? = some (C j) := by
    simp only [A, List.getLast?_map, arc_last, Option.map_some]
  have hHead : A.head live = C i :=
    Option.some.inj ((List.head?_eq_some_head live).symm.trans head)
  have hLast : A.getLast live = C j :=
    Option.some.inj ((List.getLast?_eq_some_getLast live).symm.trans last)
  have chain : A.IsChain G.Adj := List.isChain_map_of_isChain C
    (fun _ _ h => C.toHom.map_rel' h) (arc_chain i j)
  let p := SimpleGraph.Walk.ofSupport A live chain
  refine ⟨p.copy hHead hLast, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_copy, p, SimpleGraph.Walk.length_ofSupport,
      A, List.length_map, arc_length, Nat.add_sub_cancel]
  · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def]
    simp only [p, SimpleGraph.Walk.support_ofSupport]
    exact (arc_nodup i j).map C.injective

/-- Every ten-cycle is induced under the girth-ten premise. -/
theorem copy_adj_index (girth : GirthTen G) (C : DecagonFactorMatching.Cycle G) (i j : Fin 10)
    (edge : G.Adj (C i) (C j)) : (cycleGraph 10).Adj i j := by
  obtain ⟨p, length, path⟩ := arc_path C i j
  have singlePath : edge.toWalk.IsPath := by
    simp [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.isPath_def, G.ne_of_adj edge]
  have equal : p = edge.toWalk := by
    by_contra different
    obtain ⟨w, _, _, c, hc, bound⟩ := path.exists_isCycle_length_le_add_of_ne singlePath different
    have limit := distance_bound i j
    have one : edge.toWalk.length = 1 := rfl
    exact girth c.length hc.three_le_length (by omega)
      ((cycleGraph_isContained_iff hc.three_le_length).mpr ⟨w, c, hc, rfl⟩)
  have same := congrArg SimpleGraph.Walk.length equal
  have one : edge.toWalk.length = 1 := rfl
  rw [length, one] at same
  have finite : ∀ i j : Fin 10, distance i j = 1 → (cycleGraph 10).Adj i j := by decide
  exact finite i j same

end DecagonFactorMatching
-- Source: DecagonRingLift.lean
/-
Simple lifts of rings of vertex-disjoint decagon factors.
The cyclic-list primitive follows the R4 cycle_of_ring construction, as retained in
the checked DecagonConnections helpers. No first-return or q=1 theorem is asserted here.
-/

namespace DecagonRingLift
open SimpleGraph Function
open Fin.NatCast

def distance (p q : Fin 10) : ℕ := min (q - p).val (p - q).val

def forward (p q : Fin 10) : List (Fin 10) :=
  List.ofFn fun k : Fin ((q - p).val + 1) => p + (k.val : Fin 10)

def arc (p q : Fin 10) (long : Bool) : List (Fin 10) :=
  if (q - p).val ≤ 5 then
    if long then (forward q p).reverse else forward p q
  else if long then forward p q else (forward q p).reverse

def arcLength (p q : Fin 10) (long : Bool) : ℕ :=
  if long then 10 - distance p q else distance p q

theorem distance_pos : ∀ p q : Fin 10, p ≠ q → 1 ≤ distance p q := by decide
theorem distance_le_five : ∀ p q : Fin 10, distance p q ≤ 5 := by decide
theorem arc_nonempty : ∀ p q : Fin 10, ∀ long, arc p q long ≠ [] := by decide
theorem arc_head : ∀ p q : Fin 10, ∀ long, (arc p q long).head? = some p := by decide
theorem arc_last : ∀ p q : Fin 10, ∀ long, (arc p q long).getLast? = some q := by decide
theorem arc_nodup : ∀ p q : Fin 10, ∀ long, (arc p q long).Nodup := by decide
theorem arc_chain : ∀ p q : Fin 10, ∀ long,
    (arc p q long).IsChain (cycleGraph 10).Adj := by decide
theorem arc_length : ∀ p q : Fin 10, p ≠ q → ∀ long,
    (arc p q long).length = arcLength p q long + 1 := by decide
theorem arc_mem_entry : ∀ p q : Fin 10, ∀ long, p ∈ arc p q long := by decide
theorem arc_mem_exit : ∀ p q : Fin 10, ∀ long, q ∈ arc p q long := by decide

/-- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
theorem cycle_of_circular_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i - j = 1 ∨ j - i = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

private theorem flatten_head {V : Type*} {n : ℕ} (B : Fin (n + 1) → List V)
    (hB : B 0 ≠ []) : (List.ofFn B).flatten.head? = (B 0).head? := by
  rw [List.ofFn_succ, List.flatten_cons, List.head?_append_of_ne_nil _ hB]

private theorem flatten_last {V : Type*} {n : ℕ} (B : Fin (n + 1) → List V)
    (hB : B (Fin.last n) ≠ []) :
    (List.ofFn B).flatten.getLast? = (B (Fin.last n)).getLast? := by
  rw [List.ofFn_succ_last, List.flatten_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [List.getLast?_append_of_ne_nil _ hB]

/-- Nonempty, disjoint path blocks with cyclic endpoint edges form a simple cycle.
The range statement retains every selected sector vertex for later mixed-cycle arguments. -/
theorem cycle_of_circular_blocks {V : Type*} (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    (B : Fin n → List V) (P Q : Fin n → V)
    (hB : ∀ i, B i ≠ []) (hN : ∀ i, (B i).Nodup)
    (hD : ∀ i j, i ≠ j → List.Disjoint (B i) (B j))
    (hC : ∀ i, (B i).IsChain G.Adj)
    (hP : ∀ i, (B i).head? = some (P i))
    (hQ : ∀ i, (B i).getLast? = some (Q i))
    (hcross : ∀ i, G.Adj (Q i) (P (finRotate n i)))
    (hlarge : 3 ≤ (List.ofFn B).flatten.length) :
    ∃ C : (cycleGraph (List.ofFn B).flatten.length).Copy G,
      ∀ v, v ∈ Set.range C ↔ ∃ i, v ∈ B i := by
  cases n with
  | zero => omega
  | succ n =>
    let L := (List.ofFn B).flatten
    have hnodup : L.Nodup := by
      apply List.nodup_flatten.mpr
      constructor
      · intro l hl
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        exact hN i
      · apply List.pairwise_ofFn.mpr
        intro i j hij
        exact hD i j (ne_of_lt hij)
    have hchain : L.IsChain G.Adj := by
      apply (List.isChain_flatten ?_).mpr
      · constructor
        · intro l hl
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          exact hC i
        · apply List.isChain_ofFn.mpr
          intro i hi x hx y hy
          rw [hQ ⟨i, by omega⟩] at hx
          rw [hP ⟨i + 1, hi⟩] at hy
          simp only [Option.mem_def, Option.some.injEq] at hx hy
          subst x
          subst y
          have hnxt : finRotate (n + 1) ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
            apply Fin.ext
            simp only [finRotate_apply, Fin.val_add, Fin.val_one']
            rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1), Nat.mod_eq_of_lt hi]
          simpa only [hnxt] using hcross ⟨i, by omega⟩
      · intro hmem
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
        exact hB i hi
    have hhead : L.head? = some (P 0) := (flatten_head B (hB 0)).trans (hP 0)
    have hlast : L.getLast? = some (Q (Fin.last n)) :=
      (flatten_last B (hB (Fin.last n))).trans (hQ (Fin.last n))
    have hclose (h : L ≠ []) : G.Adj (L.getLast h) (L.head h) := by
      have hq : L.getLast h = Q (Fin.last n) :=
        Option.some.inj ((List.getLast?_eq_some_getLast h).symm.trans hlast)
      have hp : L.head h = P 0 :=
        Option.some.inj ((List.head?_eq_some_head h).symm.trans hhead)
      rw [hq, hp]
      simpa only [finRotate_apply, Fin.last_add_one] using hcross (Fin.last n)
    obtain ⟨C, hRange⟩ := cycle_of_circular_list G L hlarge hnodup hchain hclose
    refine ⟨C, ?_⟩
    intro v
    rw [hRange]
    change v ∈ (List.ofFn B).flatten ↔ ∃ i, v ∈ B i
    simp only [List.mem_flatten, List.mem_ofFn]
    constructor
    · rintro ⟨l, ⟨i, rfl⟩, hv⟩
      exact ⟨i, hv⟩
    · rintro ⟨i, hv⟩
      exact ⟨B i, ⟨i, rfl⟩, hv⟩

/-- Any choice of the two arcs in every factor of an injective matching ring gives
an actual simple cycle. The copy contains every entry and has exactly the sector range.
No matching involution law is needed once the displayed cyclic matching edges are given. -/
theorem exists_cycle_of_factor_ring {F V : Type*} (G : SimpleGraph V)
    (vertex : F × Fin 10 ↪ V) (M : Equiv.Perm (F × Fin 10))
    (hfactor : ∀ s i j, (cycleGraph 10).Adj i j →
      G.Adj (vertex (s, i)) (vertex (s, j)))
    (hmatching : ∀ z, G.Adj (vertex z) (vertex (M z)))
    (r : ℕ) (hr : 2 ≤ r) (f : Fin r ↪ F) (p q : Fin r → Fin 10)
    (hport : ∀ i, p i ≠ q i)
    (hglue : ∀ i, M (f i, q i) = (f (finRotate r i), p (finRotate r i)))
    (long : Fin r → Bool)
    (hsize : 3 ≤ r + ∑ i, arcLength (p i) (q i) (long i)) :
    ∃ C : (cycleGraph (r + ∑ i, arcLength (p i) (q i) (long i))).Copy G,
      (∀ i, vertex (f i, p i) ∈ Set.range C) ∧
      (∀ v, v ∈ Set.range C ↔
        ∃ i, ∃ k ∈ arc (p i) (q i) (long i), v = vertex (f i, k)) := by
  let B : Fin r → List V := fun i =>
    (arc (p i) (q i) (long i)).map (fun k => vertex (f i, k))
  have hB : ∀ i, B i ≠ [] := by
    intro i he
    have hlen := congrArg List.length he
    simp only [B, List.length_map, List.length_nil] at hlen
    exact arc_nonempty (p i) (q i) (long i) (List.length_eq_zero_iff.mp hlen)
  have hN : ∀ i, (B i).Nodup := by
    intro i
    apply (arc_nodup (p i) (q i) (long i)).map
    intro a b h
    exact congrArg Prod.snd (vertex.injective h)
  have hD : ∀ i j, i ≠ j → List.Disjoint (B i) (B j) := by
    intro i j hne
    apply List.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hi
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hj
    exact hne (f.injective (congrArg Prod.fst (vertex.injective (ha.trans hb.symm))))
  have hC : ∀ i, (B i).IsChain G.Adj := by
    intro i
    exact List.isChain_map_of_isChain (fun k => vertex (f i, k))
      (fun a b h => hfactor (f i) a b h) (arc_chain (p i) (q i) (long i))
  have hP : ∀ i, (B i).head? = some (vertex (f i, p i)) := by
    intro i
    simp only [B, List.head?_map, arc_head, Option.map_some]
  have hQ : ∀ i, (B i).getLast? = some (vertex (f i, q i)) := by
    intro i
    simp only [B, List.getLast?_map, arc_last, Option.map_some]
  have hcross : ∀ i, G.Adj (vertex (f i, q i))
      (vertex (f (finRotate r i), p (finRotate r i))) := by
    intro i
    simpa only [hglue i] using hmatching (f i, q i)
  have hlength : (List.ofFn B).flatten.length = r + ∑ i, arcLength (p i) (q i) (long i) := by
    simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    have hlen : ∀ i, (B i).length = arcLength (p i) (q i) (long i) + 1 := by
      intro i
      simpa only [B, List.length_map] using arc_length (p i) (q i) (hport i) (long i)
    change (∑ i, (B i).length) = _
    simp_rw [hlen]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hlarge : 3 ≤ (List.ofFn B).flatten.length := by rw [hlength]; omega
  have h := cycle_of_circular_blocks G (by omega : 0 < r) B
    (fun i => vertex (f i, p i)) (fun i => vertex (f i, q i))
    hB hN hD hC hP hQ hcross hlarge
  rw [hlength] at h
  obtain ⟨C, hRange⟩ := h
  refine ⟨C, ?_, ?_⟩
  · intro i
    apply (hRange _).mpr
    refine ⟨i, ?_⟩
    exact List.mem_map.mpr ⟨p i, arc_mem_entry (p i) (q i) (long i), rfl⟩
  · intro v
    rw [hRange]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hi
      exact ⟨i, k, hk, he.symm⟩
    · rintro ⟨i, k, hk, rfl⟩
      exact ⟨i, List.mem_map.mpr ⟨k, hk, rfl⟩⟩

end DecagonRingLift
-- Source: DecagonFirstReturn.lean
/- A first return to a decagon factor using periodic turns one, two and three.
The closing turn is unrestricted. This is a structural ring theorem. -/
namespace DecagonFirstReturn
open Function
open scoped Classical

variable {H : Type*}

def turn (t : ℕ) : Fin 10 :=
  if t % 3 = 0 then 1 else if t % 3 = 1 then 2 else 3

theorem turn_cases (t : ℕ) : turn t = 1 ∨ turn t = 2 ∨ turn t = 3 := by
  by_cases zero : t % 3 = 0
  · exact Or.inl (by simp only [turn, if_pos zero])
  · by_cases one : t % 3 = 1
    · exact Or.inr (Or.inl (by simp only [turn, if_neg zero, if_pos one]))
    · exact Or.inr (Or.inr (by simp only [turn, if_neg zero, if_neg one]))

theorem port_ne_turn (p : Fin 10) (t : ℕ) : p ≠ p + turn t := by
  have finite : ∀ p : Fin 10, p ≠ p + 1 ∧ p ≠ p + 2 ∧ p ≠ p + 3 := by decide
  rcases turn_cases t with one | two | three
  · simpa only [one] using (finite p).1
  · simpa only [two] using (finite p).2.1
  · simpa only [three] using (finite p).2.2

theorem turn_ne_five (t : ℕ) : turn t ≠ 5 := by
  rcases turn_cases t with one | two | three
  · rw [one]; decide
  · rw [two]; decide
  · rw [three]; decide

def Parallel (M : Equiv.Perm (H × Fin 10)) : Prop :=
  ∀ (F J : H) (p a q b : Fin 10), M (F, p) = (J, q) → M (F, a) = (J, b) →
    p ≠ a → a = p + 5 ∧ b = q + 5

def walk (M : Equiv.Perm (H × Fin 10)) (z : H × Fin 10) : ℕ → H × Fin 10
  | 0 => z
  | t + 1 => M ((walk M z t).1, (walk M z t).2 + turn t)

theorem walk_succ (M : Equiv.Perm (H × Fin 10)) (z : H × Fin 10) (t : ℕ) :
    walk M z (t + 1) = M ((walk M z t).1, (walk M z t).2 + turn t) := rfl

theorem walk_back (M : Equiv.Perm (H × Fin 10)) (involutive : Function.Involutive M)
    (z : H × Fin 10) (t : ℕ) :
    M (walk M z (t + 1)) = ((walk M z t).1, (walk M z t).2 + turn t) := by
  rw [walk_succ]
  exact involutive _

theorem next_factor_ne (M : Equiv.Perm (H × Fin 10))
    (factorChange : ∀ p, (M p).1 ≠ p.1) (z : H × Fin 10) (t : ℕ) :
    (walk M z (t + 1)).1 ≠ (walk M z t).1 :=
  factorChange ((walk M z t).1, (walk M z t).2 + turn t)

theorem two_step_factor_ne (M : Equiv.Perm (H × Fin 10))
    (involutive : Function.Involutive M) (parallel : Parallel M)
    (z : H × Fin 10) (t : ℕ) : (walk M z (t + 2)).1 ≠ (walk M z t).1 := by
  intro repeated
  have back : M ((walk M z (t + 1)).1, (walk M z (t + 1)).2) =
      ((walk M z t).1, (walk M z t).2 + turn t) := walk_back M involutive z t
  have forth : M ((walk M z (t + 1)).1, (walk M z (t + 1)).2 + turn (t + 1)) =
      ((walk M z t).1, (walk M z (t + 2)).2) := by
    change walk M z (t + 2) = ((walk M z t).1, (walk M z (t + 2)).2)
    exact Prod.ext repeated rfl
  have antipodal := (parallel _ _ _ _ _ _ back forth
    (port_ne_turn (walk M z (t + 1)).2 (t + 1))).1
  have same : turn (t + 1) = 5 := add_left_cancel antipodal
  exact turn_ne_five (t + 1) same

theorem exists_repeat [Fintype H] (M : Equiv.Perm (H × Fin 10)) (z : H × Fin 10) :
    ∃ b : ℕ, ∃ a : ℕ, a < b ∧ (walk M z a).1 = (walk M z b).1 := by
  let f : Fin (Fintype.card H + 1) → H := fun i => (walk M z i.val).1
  have collision : ¬ Injective f := Fintype.not_injective_of_card_lt f (by simp)
  change ¬ ∀ i j, f i = f j → i = j at collision
  push Not at collision
  obtain ⟨i, j, same, different⟩ := collision
  have values : i.val ≠ j.val := fun eq => different (Fin.ext eq)
  rcases lt_or_gt_of_ne values with less | greater
  · exact ⟨j.val, i.val, less, same⟩
  · exact ⟨i.val, j.val, greater, same.symm⟩

/-- The ring uses `finRotate` so its statement needs no external `NeZero` instance. -/
theorem exists_ring [Fintype H] (M : Equiv.Perm (H × Fin 10))
    (involutive : Function.Involutive M) (factorChange : ∀ p, (M p).1 ≠ p.1)
    (parallel : Parallel M) (z : H × Fin 10) :
    ∃ r : ℕ, 3 ≤ r ∧ ∃ phase : ℕ, ∃ f : Fin r ↪ H, ∃ p q : Fin r → Fin 10,
      (∀ i, p i ≠ q i) ∧
      (∀ i, M (f i, q i) = (f (finRotate r i), p (finRotate r i))) ∧
      (∀ i, i.val ≠ 0 → q i = p i + turn (phase + i.val)) := by
  have repeats := exists_repeat M z
  let b := Nat.find repeats
  obtain ⟨a, earlier, close⟩ := Nat.find_spec repeats
  change a < b at earlier
  change (walk M z a).1 = (walk M z b).1 at close
  have earlyInjective : ∀ u v : ℕ, u < b → v < b →
      (walk M z u).1 = (walk M z v).1 → u = v := by
    intro u v hu hv same
    rcases lt_trichotomy u v with less | equal | greater
    · exact False.elim (Nat.find_min repeats hv ⟨u, less, same⟩)
    · exact equal
    · exact False.elim (Nat.find_min repeats hu ⟨v, greater, same.symm⟩)
  have size : 3 ≤ b - a := by
    by_contra bad
    have cases : b = a + 1 ∨ b = a + 2 := by omega
    rcases cases with one | two
    · rw [one] at close
      exact next_factor_ne M factorChange z a close.symm
    · rw [two] at close
      exact two_step_factor_ne M involutive parallel z a close.symm
  let r := b - a
  have length : a + r = b := by omega
  let f : Fin r ↪ H := {
    toFun := fun i => (walk M z (a + i.val)).1
    inj' := by
      intro i j same
      have indices := earlyInjective (a + i.val) (a + j.val) (by have := i.isLt; omega)
        (by have := j.isLt; omega) same
      exact Fin.ext (by omega) }
  let p : Fin r → Fin 10 := fun i => if i.val = 0 then (walk M z b).2 else (walk M z (a + i.val)).2
  let q : Fin r → Fin 10 := fun i => (walk M z (a + i.val)).2 + turn (a + i.val)
  have closingDifferent : (walk M z b).2 ≠ (walk M z a).2 + turn a := by
    intro same
    have state : walk M z b = ((walk M z a).1, (walk M z a).2 + turn a) :=
      Prod.ext close.symm same
    have mapped := congrArg M state
    have back := walk_back M involutive z (b - 1)
    rw [show b - 1 + 1 = b by omega] at back
    rw [back, ← walk_succ] at mapped
    have factors := congrArg Prod.fst mapped
    have indices := earlyInjective (b - 1) (a + 1) (by omega) (by omega) factors
    omega
  have ports : ∀ i, p i ≠ q i := by
    intro i
    by_cases zero : i.val = 0
    · simpa only [p, q, zero, Nat.add_zero, ↓reduceIte] using closingDifferent
    · simpa only [p, q, if_neg zero] using port_ne_turn (walk M z (a + i.val)).2 (a + i.val)
  let : NeZero r := ⟨by omega⟩
  have stepValue (i : Fin r) : (finRotate r i).val = (i.val + 1) % r := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r)]
  have glue : ∀ i, M (f i, q i) = (f (finRotate r i), p (finRotate r i)) := by
    intro i
    by_cases inside : i.val + 1 < r
    · have nextValue : (finRotate r i).val = i.val + 1 :=
        (stepValue i).trans (Nat.mod_eq_of_lt inside)
      have nextNonzero : (finRotate r i).val ≠ 0 := by omega
      change M ((walk M z (a + i.val)).1, (walk M z (a + i.val)).2 + turn (a + i.val)) = _
      rw [← walk_succ]
      change walk M z (a + i.val + 1) =
        ((walk M z (a + (finRotate r i).val)).1,
          if (finRotate r i).val = 0 then (walk M z b).2 else (walk M z (a + (finRotate r i).val)).2)
      rw [if_neg nextNonzero, nextValue, Nat.add_assoc]
    · have last : i.val + 1 = r := by have := i.isLt; omega
      have nextValue : (finRotate r i).val = 0 := by rw [stepValue, last, Nat.mod_self]
      change M ((walk M z (a + i.val)).1, (walk M z (a + i.val)).2 + turn (a + i.val)) = _
      rw [← walk_succ]
      change walk M z (a + i.val + 1) =
        ((walk M z (a + (finRotate r i).val)).1,
          if (finRotate r i).val = 0 then (walk M z b).2 else (walk M z (a + (finRotate r i).val)).2)
      rw [show a + i.val + 1 = b by omega, nextValue, Nat.add_zero, if_pos rfl]
      exact Prod.ext close.symm rfl
  refine ⟨r, size, a, f, p, q, ports, glue, ?_⟩
  intro i nonzero
  simp only [p, q, if_neg nonzero]

end DecagonFirstReturn
end Decagon.Spanning
end

section
/- Spanning decagon factors with possibly alternating mixed decagons.
Adapted by @janusnode from the unique-support proof in PR 202097.
The first-return arithmetic mechanism follows Jonas Jakob Gebendorfer
for dodecagons. The period-three decagon gate is @janusnode's R5 result.
-/
namespace Decagon.Spanning
-- Source: Decagon234.lean
/- A proposed arithmetic gate for first returns in unique-decagon factors.
This file asserts no graph existence or cycle theorem. -/

namespace Decagon234

def Bounded (a b d n : ℕ) : Prop :=
  ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ d, n = 2*x + 3*y + 4*z

theorem bounded_mono {a b d a' b' d' n : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hd : d ≤ d')
    (h : Bounded a b d n) : Bounded a' b' d' n := by
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := h
  exact ⟨x,hx.trans ha,y,hy.trans hb,z,hz.trans hd,he⟩

private theorem base_table : ∀ n : Fin 6,
    ∃ x : Fin 2, ∃ y : Fin 2, ∃ z : Fin 2,
      n.val + 2 = 2*x.val + 3*y.val + 4*z.val := by decide

/-- With at least one of each defect, only the two extreme unit gaps remain. -/
theorem bounded_interval (a b d n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hn : 2 ≤ n) (hn' : n + 2 ≤ 2*a+3*b+4*d) : Bounded a b d n := by
  have main : ∀ s : ℕ, ∀ a b d n : ℕ, a+b+d=s → 1≤a → 1≤b → 1≤d →
      2≤n → n+2≤2*a+3*b+4*d → Bounded a b d n := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b d n hs ha hb hd hn hn'
      by_cases hda : 2 ≤ a
      · by_cases hprev : n+2 ≤ 2*(a-1)+3*b+4*d
        · exact bounded_mono (by omega) le_rfl le_rfl
            (ih ((a-1)+b+d) (by omega) (a-1) b d n rfl (by omega) hb hd hn hprev)
        · obtain ⟨x,hx,y,hy,z,hz,he⟩ :=
            ih ((a-1)+b+d) (by omega) (a-1) b d (n-2) rfl (by omega) hb hd
              (by omega) (by omega)
          exact ⟨x+1,by omega,y,hy,z,hz,by omega⟩
      · have ha1 : a=1 := by omega
        subst a
        by_cases hdb : 2 ≤ b
        · by_cases hprev : n+2 ≤ 2+3*(b-1)+4*d
          · exact bounded_mono le_rfl (by omega) le_rfl
              (ih (1+(b-1)+d) (by omega) 1 (b-1) d n rfl (by omega) (by omega) hd hn hprev)
          · obtain ⟨x,hx,y,hy,z,hz,he⟩ :=
              ih (1+(b-1)+d) (by omega) 1 (b-1) d (n-3) rfl (by omega) (by omega) hd
                (by omega) (by omega)
            exact ⟨x,hx,y+1,by omega,z,hz,by omega⟩
        · have hb1 : b=1 := by omega
          subst b
          by_cases hdd : 2 ≤ d
          · by_cases hprev : n+2 ≤ 2+3+4*(d-1)
            · exact bounded_mono le_rfl le_rfl (by omega)
                (ih (1+1+(d-1)) (by omega) 1 1 (d-1) n rfl (by omega) (by omega)
                  (by omega) hn hprev)
            · obtain ⟨x,hx,y,hy,z,hz,he⟩ :=
                ih (1+1+(d-1)) (by omega) 1 1 (d-1) (n-4) rfl (by omega) (by omega)
                  (by omega) (by omega) (by omega)
              exact ⟨x,hx,y,hy,z+1,by omega,by omega⟩
          · have hd1 : d=1 := by omega
            subst d
            obtain ⟨x,y,z,he⟩ := base_table ⟨n-2,by omega⟩
            change n-2+2 = 2*x.val+3*y.val+4*z.val at he
            exact ⟨x.val,by omega,y.val,by omega,z.val,by omega,by omega⟩
  exact main (a+b+d) a b d n rfl ha hb hd hn hn'

/-- A power of two lies in every positive half-open doubling interval. -/
theorem dyadic_in_doubling_interval (n : ℕ) (hn : 0<n) :
    ∃ k : ℕ, n ≤ 2^k ∧ 2^k < 2*n := by
  by_cases hn1 : n=1
  · subst n; exact ⟨0,by decide,by decide⟩
  let k := Nat.clog 2 n
  have hk : 0<k := Nat.clog_pos (by decide) (by omega)
  have hlo : n≤2^k := Nat.le_pow_clog (by decide) n
  have hp : 2^(k-1)<n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨k,hlo,?_⟩
  have he : k=(k-1)+1 := by omega
  calc
    2^k = 2^(k-1)*2 := by rw [he,pow_succ,Nat.add_sub_cancel]
    _ < 2*n := by omega

def Lift (r a b d c P : ℕ) : Prop :=
  ∃ x≤a, ∃ y≤b, ∃ z≤d, ∃ e : Bool,
    P = 6*r-(2*a+3*b+4*d+c)+2*(2*x+3*y+4*z+(if e then c else 0))

/-- An unrestricted closing defect is harmless for a long balanced 2/3/4 block. -/
theorem large_gate (r a b d c : ℕ) (hr : 8≤r)
    (habd : a+b+d+1=r) (ha : 1≤a) (hb : 1≤b) (hd : 1≤d)
    (hD : 3*r-4 ≤ 2*a+3*b+4*d) (hc : c≤4)
    (heven : Even (6*r-(2*a+3*b+4*d+c))) :
    ∃ k : ℕ, 4≤k ∧ Lift r a b d c (2^k) := by
  let D := 2*a+3*b+4*d
  let m := 6*r-(D+c)
  have hDupper : D+c ≤ 6*r := by dsimp [D]; omega
  have hm : 6*r = m+(D+c) := by dsimp [m]; omega
  have hmlo : 2*r ≤ m := by dsimp [D] at *; omega
  obtain ⟨k,hlo,hhi⟩ := dyadic_in_doubling_interval (m+4) (by omega)
  have hk : 4≤k := by
    by_contra hn
    have hkp : k≤3 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hkp
    norm_num at hp
    omega
  have hpow2 : ∃ t : ℕ, 2^k=2*t := by
    refine ⟨2^(k-1),?_⟩
    have he : k=(k-1)+1 := by omega
    have hh := congrArg (fun n : ℕ => 2^n) he
    rw [pow_succ] at hh
    omega
  obtain ⟨t,ht⟩ := hpow2
  obtain ⟨u,hu⟩ := heven
  change m = u+u at hu
  have hbound : m+12≤2*D := by dsimp [D] at *; omega
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := bounded_interval a b d (t-u) ha hb hd
    (by omega) (by dsimp [D] at *; omega)
  refine ⟨k,hk,x,hx,y,hy,z,hz,false,?_⟩
  simp only [Bool.false_eq_true,if_false]
  dsimp [m,D] at *
  omega

def Balanced (a b d : ℕ) : Prop :=
  a≤b+1 ∧ b≤a+1 ∧ a≤d+1 ∧ d≤a+1 ∧ b≤d+1 ∧ d≤b+1

def SmallLift (r a b d c P : ℕ) : Prop :=
  ∃ x : Fin 3, x.val≤a ∧ ∃ y : Fin 3, y.val≤b ∧ ∃ z : Fin 3, z.val≤d ∧ ∃ e : Bool,
    P = 6*r-(2*a+3*b+4*d+c)+2*(2*x.val+3*y.val+4*z.val+(if e then c else 0))

instance (r a b d c P : ℕ) : Decidable (SmallLift r a b d c P) := by
  unfold SmallLift
  infer_instance

theorem SmallLift.to_lift {r a b d c P : ℕ} (h : SmallLift r a b d c P) :
    Lift r a b d c P := by
  obtain ⟨x,hx,y,hy,z,hz,e,he⟩ := h
  exact ⟨x.val,hx,y.val,hy,z.val,hz,e,he⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Every balanced small-return count and every closing defect is checked in the kernel. -/
theorem small_ledger : ∀ rr : Fin 5, ∀ a b d : Fin 3, ∀ c : Fin 5,
    let r := rr.val+3
    a.val+b.val+d.val+1=r →
    a.val≤b.val+1 → b.val≤a.val+1 →
    a.val≤d.val+1 → d.val≤a.val+1 →
    b.val≤d.val+1 → d.val≤b.val+1 →
    (6*r-(2*a.val+3*b.val+4*d.val+c.val))%2=0 →
      6*r-(2*a.val+3*b.val+4*d.val+c.val)≤10 ∨
      SmallLift r a.val b.val d.val c.val 16 ∨ SmallLift r a.val b.val d.val c.val 32 := by
  decide

/-- Complete numerical gate for balanced period-three decagon returns.
The left alternative contradicts the separate girth/unique-support mixed-cycle bound. -/
theorem numerical_gate (r a b d c : ℕ) (hr : 3≤r)
    (habd : a+b+d+1=r) (hbal : Balanced a b d) (hc : c≤4)
    (heven : Even (6*r-(2*a+3*b+4*d+c))) :
    6*r-(2*a+3*b+4*d+c)≤10 ∨ ∃ k : ℕ, 4≤k ∧ Lift r a b d c (2^k) := by
  obtain ⟨hab,hba,had,hda,hbd,hdb⟩ := hbal
  by_cases hlarge : 8≤r
  · right
    exact large_gate r a b d c hlarge habd (by omega) (by omega) (by omega)
      (by omega) hc heven
  · have ha : a<3 := by omega
    have hb : b<3 := by omega
    have hd : d<3 := by omega
    have hh := small_ledger ⟨r-3,by omega⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨d,hd⟩ ⟨c,by omega⟩
    dsimp only at hh
    rw [Nat.sub_add_cancel hr] at hh
    rcases hh habd hab hba had hda hbd hdb (Nat.even_iff.mp heven) with hshort | h16 | h32
    · exact Or.inl hshort
    · exact Or.inr ⟨4,by decide,by simpa using h16.to_lift⟩
    · exact Or.inr ⟨5,by decide,by simpa using h32.to_lift⟩


end Decagon234

-- Source: DecagonSectorCounts.lean
namespace DecagonSectorCounts
open Finset

def sectors (r phase residue : ℕ) : Finset (Fin r) :=
  univ.filter fun i => i.val ≠ 0 ∧ (phase+i.val)%3=residue

lemma sectors_disjoint (r phase j k : ℕ) (hne : j≠k) :
    Disjoint (sectors r phase j) (sectors r phase k) := by
  apply disjoint_left.mpr
  intro i hi hj
  simp only [sectors,mem_filter,mem_univ,true_and] at hi hj
  omega

lemma zero_not_mem (r phase residue : ℕ) [NeZero r] :
    (0 : Fin r) ∉ sectors r phase residue := by simp [sectors]

lemma sectors_union (r phase : ℕ) [NeZero r] :
    sectors r phase 2 ∪ sectors r phase 1 ∪ sectors r phase 0 = univ.erase 0 := by
  ext i
  have hz : i ≠ (0 : Fin r) ↔ i.val ≠ 0 := by
    constructor
    · intro hi he
      apply hi
      exact Fin.ext (by simpa only [Fin.val_zero] using he)
    · intro hi he
      exact hi (by simpa only [Fin.val_zero] using congrArg (fun k : Fin r => k.val) he)
  simp only [mem_union,sectors,mem_filter,mem_univ,true_and,mem_erase,and_true,hz]
  have hm := Nat.mod_lt (phase+i.val) (by decide : 0<3)
  omega

lemma counts_add (r phase : ℕ) [NeZero r] :
    (sectors r phase 2).card+(sectors r phase 1).card+(sectors r phase 0).card+1=r := by
  have hc := congrArg Finset.card (sectors_union r phase)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
        ⟨sectors_disjoint r phase 2 0 (by decide),sectors_disjoint r phase 1 0 (by decide)⟩),
      card_union_of_disjoint (sectors_disjoint r phase 2 1 (by decide)),
      card_erase_of_mem (mem_univ (0 : Fin r)),card_univ,Fintype.card_fin] at hc
  have hr := NeZero.pos r
  omega

/-- Each residue occurs either q or q+1 times in an interval of length 3q+s. -/
lemma count_bounds (r phase residue : ℕ) [NeZero r] (hres : residue<3) :
    (r-1)/3 ≤ (sectors r phase residue).card ∧
      (sectors r phase residue).card ≤ (r-1)/3+1 := by
  let S := sectors r phase residue
  let q := (r-1)/3
  have hr := NeZero.pos r
  have hoff : ∃ e : Fin 3, (phase+(e.val+1))%3=residue := by
    refine ⟨⟨(residue+3-(phase+1)%3)%3,Nat.mod_lt _ (by decide)⟩,?_⟩
    dsimp only
    omega
  obtain ⟨e,he⟩ := hoff
  let low : Fin q → {i : Fin r // i∈S} := fun j =>
    ⟨⟨3*j.val+e.val+1,by dsimp [q] at *; omega⟩,by
      simp only [S,sectors,mem_filter,mem_univ,true_and]
      constructor
      · omega
      · omega⟩
  have lowInj : Function.Injective low := by
    intro i j hij
    have hval := congrArg (fun k : {i : Fin r // i∈S} => k.val.val) hij
    dsimp only [low] at hval
    exact Fin.ext (by omega)
  have hlo := Fintype.card_le_of_injective low lowInj
  have lower : q≤S.card := by simpa only [Fintype.card_fin,Fintype.card_coe] using hlo
  let high : {i : Fin r // i∈S} → Fin (q+1) := fun i =>
    ⟨(i.val.val-1)/3,by
      have hival := i.val.isLt
      have himem := i.property
      simp only [S,sectors,mem_filter,mem_univ,true_and] at himem
      dsimp [q]
      omega⟩
  have highInj : Function.Injective high := by
    intro i j hij
    have hval := congrArg Fin.val hij
    have hi := i.property
    have hj := j.property
    simp only [S,sectors,mem_filter,mem_univ,true_and] at hi hj
    dsimp only [high] at hval
    apply Subtype.ext
    apply Fin.ext
    omega
  have hhi := Fintype.card_le_of_injective high highInj
  have upper : S.card≤q+1 := by simpa only [Fintype.card_fin,Fintype.card_coe] using hhi
  exact ⟨lower,upper⟩

lemma counts_balanced (r phase : ℕ) [NeZero r] :
    Decagon234.Balanced (sectors r phase 2).card (sectors r phase 1).card
      (sectors r phase 0).card := by
  have h2 := count_bounds r phase 2 (by decide)
  have h1 := count_bounds r phase 1 (by decide)
  have h0 := count_bounds r phase 0 (by decide)
  unfold Decagon234.Balanced
  omega

lemma sum_partition (r phase : ℕ) [NeZero r] (f : Fin r → ℕ) :
    ∑ i, f i = f 0+(∑ i∈sectors r phase 2,f i)+(∑ i∈sectors r phase 1,f i)+
      ∑ i∈sectors r phase 0,f i := by
  have hsplit : (univ : Finset (Fin r)) =
      insert 0 (sectors r phase 2 ∪ sectors r phase 1 ∪ sectors r phase 0) := by
    rw [sectors_union,insert_erase (mem_univ (0 : Fin r))]
  rw [hsplit,sum_insert (by simp [zero_not_mem]),
      sum_union (disjoint_union_left.mpr
        ⟨sectors_disjoint r phase 2 0 (by decide),sectors_disjoint r phase 1 0 (by decide)⟩),
      sum_union (sectors_disjoint r phase 2 1 (by decide))]
  omega

end DecagonSectorCounts

-- Source: DecagonFiniteSelections.lean
namespace DecagonFiniteSelections
open Finset

/-- Independent bounded selections from two disjoint sector classes, plus
an independent Boolean choice at a distinguished closing sector. -/
theorem exists_choice_two {I : Type*} (A B : Finset I) (z : I)
    (hzA : z ∉ A) (hzB : z ∉ B) (hAB : Disjoint A B)
    (x y : ℕ) (hx : x ≤ A.card) (hy : y ≤ B.card) (closing : Bool) :
    ∃ choice : I → Bool, choice z = closing ∧
      (A.filter fun i => choice i = true).card = x ∧
      (B.filter fun i => choice i = true).card = y := by
  classical
  obtain ⟨X, hXA, hX⟩ := exists_subset_card_eq hx
  obtain ⟨Y, hYB, hY⟩ := exists_subset_card_eq hy
  let choice : I → Bool := fun i => if i = z then closing else decide (i ∈ X ∨ i ∈ Y)
  have hAX : A.filter (fun i => choice i = true) = X := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiA, hiC⟩ := mem_filter.mp hi
      have hiz : i ≠ z := fun he => hzA (he ▸ hiA)
      have hiXY : i ∈ X ∨ i ∈ Y := by simpa only [choice, if_neg hiz, decide_eq_true_eq] using hiC
      rcases hiXY with hiX | hiY
      · exact hiX
      · exact False.elim (disjoint_left.mp hAB hiA (hYB hiY))
    · intro hiX
      have hiA := hXA hiX
      have hiz : i ≠ z := fun he => hzA (he ▸ hiA)
      exact mem_filter.mpr ⟨hiA, by simp [choice, hiz, hiX]⟩
  have hBY : B.filter (fun i => choice i = true) = Y := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiB, hiC⟩ := mem_filter.mp hi
      have hiz : i ≠ z := fun he => hzB (he ▸ hiB)
      have hiXY : i ∈ X ∨ i ∈ Y := by simpa only [choice, if_neg hiz, decide_eq_true_eq] using hiC
      rcases hiXY with hiX | hiY
      · exact False.elim (disjoint_left.mp hAB (hXA hiX) hiB)
      · exact hiY
    · intro hiY
      have hiB := hYB hiY
      have hiz : i ≠ z := fun he => hzB (he ▸ hiB)
      exact mem_filter.mpr ⟨hiB, by simp [choice, hiz, hiY]⟩
  refine ⟨choice, by simp [choice], ?_, ?_⟩
  · simpa only [hAX] using hX
  · simpa only [hBY] using hY

/-- Three disjoint defect classes can be selected independently, together with
one independent closing choice. -/
theorem exists_choice {I : Type*} (A B C : Finset I) (z : I)
    (hzA : z∉A) (hzB : z∉B) (hzC : z∉C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (x y w : ℕ) (hx : x≤A.card) (hy : y≤B.card) (hw : w≤C.card) (closing : Bool) :
    ∃ choice : I → Bool, choice z=closing ∧
      (A.filter fun i => choice i=true).card=x ∧
      (B.filter fun i => choice i=true).card=y ∧
      (C.filter fun i => choice i=true).card=w := by
  classical
  obtain ⟨old,hclose,hx',hy'⟩ := exists_choice_two A B z hzA hzB hAB x y hx hy closing
  obtain ⟨Z,hZC,hZ⟩ := exists_subset_card_eq hw
  let choice : I → Bool := fun i => if i∈C then decide (i∈Z) else old i
  have hA : A.filter (fun i => choice i=true) = A.filter (fun i => old i=true) := by
    apply filter_congr
    intro i hi
    have hn : i∉C := fun hc => disjoint_left.mp hAC hi hc
    simp only [choice,if_neg hn]
  have hB : B.filter (fun i => choice i=true) = B.filter (fun i => old i=true) := by
    apply filter_congr
    intro i hi
    have hn : i∉C := fun hc => disjoint_left.mp hBC hi hc
    simp only [choice,if_neg hn]
  have hC : C.filter (fun i => choice i=true) = Z := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiC,hic⟩ := mem_filter.mp hi
      simpa only [choice,if_pos hiC,decide_eq_true_eq] using hic
    · intro hiZ
      have hiC := hZC hiZ
      exact mem_filter.mpr ⟨hiC,by simp [choice,hiC,hiZ]⟩
  exact ⟨choice,by simpa only [choice,if_neg hzC] using hclose,
    hA ▸ hx',hB ▸ hy',hC ▸ hZ⟩

end DecagonFiniteSelections

-- Source: DecagonRingLength.lean
/- Exact lengths and independent arc selections for decagon-factor rings.
The period-three choice of turns is new to this decagon arithmetic port.
The first-return assembly follows the verified round-four dodecagon proof. -/

namespace DecagonRingLength
open Finset DecagonRingLift

def defect (p q : Fin 10) : ℕ := 5-distance p q
def baseLength {r : ℕ} (p q : Fin r → Fin 10) : ℕ := r+∑i,distance (p i) (q i)
def liftLength {r : ℕ} (p q : Fin r → Fin 10) (choice : Fin r → Bool) : ℕ :=
  r+∑i,arcLength (p i) (q i) (choice i)

lemma distance_one : ∀p : Fin 10,distance p (p+1)=1 := by decide
lemma distance_two : ∀p : Fin 10,distance p (p+2)=2 := by decide
lemma distance_three : ∀p : Fin 10,distance p (p+3)=3 := by decide
lemma arc_formula : ∀p q : Fin 10,∀choice : Bool,
    arcLength p q choice=distance p q+2*(if choice then defect p q else 0) := by decide

lemma defect_two {r phase : ℕ} (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    {i : Fin r} (hi : i∈DecagonSectorCounts.sectors r phase 2) : defect (p i) (q i)=2 := by
  obtain ⟨hn,hp⟩ := (mem_filter.mp hi).2
  have hp0 : (phase+i.val)%3≠0 := by omega
  have hp1 : (phase+i.val)%3≠1 := by omega
  rw [control i hn,DecagonFirstReturn.turn,if_neg hp0,if_neg hp1,defect,distance_three]

lemma defect_three {r phase : ℕ} (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    {i : Fin r} (hi : i∈DecagonSectorCounts.sectors r phase 1) : defect (p i) (q i)=3 := by
  obtain ⟨hn,hp⟩ := (mem_filter.mp hi).2
  have hp0 : (phase+i.val)%3≠0 := by omega
  rw [control i hn,DecagonFirstReturn.turn,if_neg hp0,if_pos hp,defect,distance_two]

lemma defect_four {r phase : ℕ} (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    {i : Fin r} (hi : i∈DecagonSectorCounts.sectors r phase 0) : defect (p i) (q i)=4 := by
  obtain ⟨hn,hp⟩ := (mem_filter.mp hi).2
  rw [control i hn,DecagonFirstReturn.turn,if_pos hp,defect,distance_one]

lemma closing_bound {r : ℕ} [NeZero r] (p q : Fin r → Fin 10) (ports : ∀i,p i≠q i) :
    defect (p 0) (q 0)≤4 := by
  have hp := distance_pos (p 0) (q 0) (ports 0)
  unfold defect
  omega

lemma defect_sum {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val)) :
    (∑i,defect (p i) (q i))=
      2*(DecagonSectorCounts.sectors r phase 2).card+
      3*(DecagonSectorCounts.sectors r phase 1).card+
      4*(DecagonSectorCounts.sectors r phase 0).card+defect (p 0) (q 0) := by
  rw [DecagonSectorCounts.sum_partition r phase]
  have htwo : (∑i∈DecagonSectorCounts.sectors r phase 2,defect (p i) (q i))=
      2*(DecagonSectorCounts.sectors r phase 2).card := by
    calc _=∑_i∈DecagonSectorCounts.sectors r phase 2,2 :=
        sum_congr rfl (fun i hi => defect_two p q control hi)
      _=_ := by simp [mul_comm]
  have hthree : (∑i∈DecagonSectorCounts.sectors r phase 1,defect (p i) (q i))=
      3*(DecagonSectorCounts.sectors r phase 1).card := by
    calc _=∑_i∈DecagonSectorCounts.sectors r phase 1,3 :=
        sum_congr rfl (fun i hi => defect_three p q control hi)
      _=_ := by simp [mul_comm]
  have hfour : (∑i∈DecagonSectorCounts.sectors r phase 0,defect (p i) (q i))=
      4*(DecagonSectorCounts.sectors r phase 0).card := by
    calc _=∑_i∈DecagonSectorCounts.sectors r phase 0,4 :=
        sum_congr rfl (fun i hi => defect_four p q control hi)
      _=_ := by simp [mul_comm]
  omega

lemma base_formula {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val)) :
    baseLength p q=6*r-(2*(DecagonSectorCounts.sectors r phase 2).card+
      3*(DecagonSectorCounts.sectors r phase 1).card+
      4*(DecagonSectorCounts.sectors r phase 0).card+defect (p 0) (q 0)) := by
  have hp : ∀i,distance (p i) (q i)+defect (p i) (q i)=5 := by
    intro i
    unfold defect
    have hd := distance_le_five (p i) (q i)
    omega
  have hs : (∑i,distance (p i) (q i))+(∑i,defect (p i) (q i))=5*r := by
    rw [←sum_add_distrib]
    simp only [hp,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  have hd := defect_sum p q control
  unfold baseLength
  omega

private lemma selected_const {I : Type*} [DecidableEq I] (A : Finset I)
    (f : I → ℕ) (choice : I → Bool) (k : ℕ) (hf : ∀i∈A,f i=k) :
    (∑i∈A,if choice i then f i else 0)=k*(A.filter fun i => choice i=true).card := by
  calc
    _=(∑i∈A,if choice i then k else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [hf i hi]
    _=_ := by simp [Finset.sum_ite,mul_comm]

lemma selected_defect_sum {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    (choice : Fin r → Bool) :
    (∑i,if choice i then defect (p i) (q i) else 0)=
      2*((DecagonSectorCounts.sectors r phase 2).filter fun i => choice i=true).card+
      3*((DecagonSectorCounts.sectors r phase 1).filter fun i => choice i=true).card+
      4*((DecagonSectorCounts.sectors r phase 0).filter fun i => choice i=true).card+
      (if choice 0 then defect (p 0) (q 0) else 0) := by
  rw [DecagonSectorCounts.sum_partition r phase]
  have htwo := selected_const (DecagonSectorCounts.sectors r phase 2)
    (fun i => defect (p i) (q i)) choice 2 (fun _ hi => defect_two p q control hi)
  have hthree := selected_const (DecagonSectorCounts.sectors r phase 1)
    (fun i => defect (p i) (q i)) choice 3 (fun _ hi => defect_three p q control hi)
  have hfour := selected_const (DecagonSectorCounts.sectors r phase 0)
    (fun i => defect (p i) (q i)) choice 4 (fun _ hi => defect_four p q control hi)
  omega

lemma choice_formula {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    (choice : Fin r → Bool) :
    liftLength p q choice=baseLength p q+
      2*(2*((DecagonSectorCounts.sectors r phase 2).filter fun i => choice i=true).card+
        3*((DecagonSectorCounts.sectors r phase 1).filter fun i => choice i=true).card+
        4*((DecagonSectorCounts.sectors r phase 0).filter fun i => choice i=true).card+
        (if choice 0 then defect (p 0) (q 0) else 0)) := by
  have hs : (∑i,arcLength (p i) (q i) (choice i))=
      (∑i,distance (p i) (q i))+2*(∑i,if choice i then defect (p i) (q i) else 0) := by
    simp_rw [arc_formula]
    rw [sum_add_distrib,←mul_sum]
  unfold liftLength baseLength
  rw [hs,selected_defect_sum p q control choice]
  omega

/-- Every bounded arithmetic lift has actual independent arc choices on the ring. -/
theorem realize_numerical_lift {r phase P : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    (hnum : Decagon234.Lift r (DecagonSectorCounts.sectors r phase 2).card
      (DecagonSectorCounts.sectors r phase 1).card (DecagonSectorCounts.sectors r phase 0).card
      (defect (p 0) (q 0)) P) : ∃choice : Fin r → Bool,liftLength p q choice=P := by
  obtain ⟨x,hx,y,hy,z,hz,e,he⟩ := hnum
  obtain ⟨choice,hclose,htwo,hthree,hfour⟩ := DecagonFiniteSelections.exists_choice
    (DecagonSectorCounts.sectors r phase 2) (DecagonSectorCounts.sectors r phase 1)
    (DecagonSectorCounts.sectors r phase 0) (0 : Fin r)
    (DecagonSectorCounts.zero_not_mem r phase 2) (DecagonSectorCounts.zero_not_mem r phase 1)
    (DecagonSectorCounts.zero_not_mem r phase 0)
    (DecagonSectorCounts.sectors_disjoint r phase 2 1 (by decide))
    (DecagonSectorCounts.sectors_disjoint r phase 2 0 (by decide))
    (DecagonSectorCounts.sectors_disjoint r phase 1 0 (by decide)) x y z hx hy hz e
  refine ⟨choice,?_⟩
  rw [choice_formula p q control choice,htwo,hthree,hfour,hclose,base_formula p q control]
  exact he.symm

end DecagonRingLength
namespace DecagonQ1Dyadic
open SimpleGraph DecagonFactorMatching

lemma even_of_copy {V : Type*} {G : SimpleGraph V}
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    {P : ℕ} (hP : 3 ≤ P) (C : (cycleGraph P).Copy G) : Even P := by
  by_contra hn
  obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hn
  have heq : P = 2*t+1 := by omega
  apply odd t (by omega)
  exact heq ▸ (show cycleGraph P ⊑ G from ⟨C⟩)
end DecagonQ1Dyadic
end Decagon.Spanning
end

section
/-
# A spanning family of decagons defined by its edge relation

The graph of chosen edges is two-regular, and every vertex lies on a
decagon in this graph. We use its supports as factors. Other decagons of
the ambient graph are allowed and do not enter the factor indexing.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Spanning

structure Model {V : Type} (G : SimpleGraph V) (R : V → V → Prop) (H : Type) where
  e : (H × Fin 10) ≃ V
  M : Equiv.Perm (H × Fin 10)
  hlift : ∀ h i j, (cycleGraph 10).Adj i j → R (e (h,i)) (e (h,j))
  same : ∀ x y, R x y → (e.symm x).1=(e.symm y).1
  matching : ∀ z, G.Adj (e z) (e (M z))
  external : ∀ z, (M z).1 ≠ z.1
  involutive : Function.Involutive M

variable {V : Type} {G : SimpleGraph V} {T : SimpleGraph V}
open DecagonFactorMatching

private theorem make_tile (c : Ring V) (hc : Good G c)
    (step : ∀ i, T.Adj (c i) (c (i+1))) : ∃ C : DecagonFactorMatching.Cycle T, ∀ i, C i=c i := by
  refine ⟨{ toHom := { toFun := c, map_rel' := ?_ }, injective' := hc.inj },fun _ => rfl⟩
  intro i j h
  have hs : ∀ i j : Fin 10, (cycleGraph 10).Adj i j → j=i+1 ∨ i=j+1 := by decide
  rcases hs _ _ h with rfl|rfl
  · exact step _
  · exact (step _).symm

private theorem tile_closed
    (deg : ∀ x, ∃ u v, u≠v ∧ ∀ y, T.Adj x y ↔ y=u ∨ y=v)
    (C : DecagonFactorMatching.Cycle T) {x y : V} (hx : x∈Set.range C) (h : T.Adj x y) :
    y∈Set.range C := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨u,v,_,hn⟩ := deg (C i)
  have left := (hn _).mp ((goodCopy C).step i)
  have he : T.Adj (C i) (C (i+9)) := C.toHom.map_rel'
    ((by decide : ∀ i : Fin 10, (cycleGraph 10).Adj i (i+9)) i)
  have right := (hn _).mp he
  have hy := (hn _).mp h
  have hne : C (i+1) ≠ C (i+9) := C.injective.ne
    ((by decide : ∀ i : Fin 10, i+1≠i+9) i)
  have hh : y=C (i+1) ∨ y=C (i+9) := by grind
  rcases hh with hh|hh
  · exact ⟨_,hh.symm⟩
  · exact ⟨_,hh.symm⟩

private theorem tile_unique
    (deg : ∀ x, ∃ u v, u≠v ∧ ∀ y, T.Adj x y ↔ y=u ∨ y=v) : Unique T := by
  have aux (C D : DecagonFactorMatching.Cycle T) (x : V)
      (hC : x∈Set.range C) (hD : x∈Set.range D) : Set.range D ⊆ Set.range C := by
    obtain ⟨i,rfl⟩ := hD
    have along (k : ℕ) : D (i+(k : Fin 10))∈Set.range C := by
      induction k with
      | zero => simpa using hC
      | succ k ih =>
        simp only [Nat.cast_succ,←add_assoc]
        exact tile_closed deg C ih ((goodCopy D).step _)
    rintro _ ⟨j,rfl⟩
    simpa [add_comm i] using along (j-i).val
  intro C D x hC hD
  exact Set.Subset.antisymm (aux D C x hD hC) (aux C D x hC hD)

variable [Fintype V] [DecidableRel G.Adj]

/-- A two-regular spanning relation has a complementary perfect matching
in a cubic graph. The girth bound forces every matching edge to change tile. -/
theorem model (hd : ∀ v, G.degree v=3) (hg : Decagon.Girth G)
    (R : V → V → Prop) (sub : ∀ x y, R x y → G.Adj x y)
    (symm : ∀ x y, R x y → R y x)
    (deg : ∀ x, ∃ u v, u ≠ v ∧ ∀ y, R x y ↔ y = u ∨ y = v)
    (tiles : ∀ x, ∃ c : Decagon.Ring V, Decagon.Good G c ∧ c 0 = x ∧
      ∀ i, R (c i) (c (i+1))) :
    ∃ (H : Type) (_ : Fintype H), Nonempty (Model G R H) := by
  let T : SimpleGraph V := {
    Adj := R
    symm := ⟨symm⟩
    loopless := ⟨fun x h => (sub x x h).ne rfl⟩ }
  have cover : Cover T := by
    intro x
    obtain ⟨c,hc,h0,hstep⟩ := tiles x
    obtain ⟨C,hC⟩ := make_tile (T := T) c hc hstep
    exact ⟨C,0,(hC 0).trans h0⟩
  have unique : Unique T := tile_unique (T := T) deg
  let H := CycleFactor.Factor 10 T
  let e : (H × Fin 10) ≃ V := CycleFactor.coordinates cover unique
  have inside (h : H) (i j : Fin 10) (ha : (cycleGraph 10).Adj i j) :
      R (e (h,i)) (e (h,j)) := (CycleFactor.representative h).toHom.map_rel' ha
  have same (x y : V) (h : R x y) : (e.symm x).1=(e.symm y).1 := by
    let C := CycleFactor.representative (e.symm x).1
    have hx : x∈Set.range C := ⟨(e.symm x).2,e.apply_symm_apply x⟩
    obtain ⟨i,hi⟩ := tile_closed (T := T) deg C hx h
    have he : e ((e.symm x).1,i)=y := hi
    have hp := congrArg Prod.fst (e.eq_symm_apply.mpr he)
    exact hp
  have outside (x : V) : ∃! y, G.Adj x y ∧ ¬R x y := by
    obtain ⟨u,v,hne,neighbors⟩ := deg x
    have hu := sub x u ((neighbors u).mpr (Or.inl rfl))
    have hv := sub x v ((neighbors v).mpr (Or.inr rfl))
    obtain ⟨w,hw,hu',hv'⟩ := fourth hd hu hv hne
    refine ⟨w,⟨hw,fun h => ((neighbors w).mp h).elim hu'.symm hv'.symm⟩,?_⟩
    rintro y ⟨hy,hn⟩
    rcases three hd hu hv hw hy hne hu' hv' with h|h|h
    · exact False.elim (hn ((neighbors _).mpr (Or.inl h)))
    · exact False.elim (hn ((neighbors _).mpr (Or.inr h)))
    · exact h
  let m : V → V := fun x => (outside x).choose
  have mm (x : V) : G.Adj x (m x) ∧ ¬R x (m x) := (outside x).choose_spec.1
  have mi : Function.Involutive m := by
    intro x
    exact ((outside (m x)).choose_spec.2 x
      ⟨(mm x).1.symm, fun h => (mm x).2 (symm _ _ h)⟩).symm
  let τ : H × Fin 10 → H × Fin 10 := fun z => e.symm (m (e z))
  have eq (z) : e (τ z)=m (e z) := e.apply_symm_apply _
  have inv : Function.Involutive τ := by
    intro z
    apply e.injective
    rw [eq,eq,mi]
  let M : Equiv.Perm (H × Fin 10) := ⟨τ,τ,inv,inv⟩
  refine ⟨H,inferInstance,⟨⟨e,M,inside,same,?_,?_,inv⟩⟩⟩
  · intro z
    change G.Adj (e z) (e (τ z))
    rw [eq]
    exact (mm _).1
  · intro z h
    let C : DecagonFactorMatching.Cycle G := {
      toHom := { toFun := fun i => e (z.1,i)
                 map_rel' := fun h => sub _ _ (inside _ _ _ h) }
      injective' := fun _ _ he => congrArg Prod.snd (e.injective he) }
    have hEq : C (M z).2 = m (e z) := by
      change e (z.1,(M z).2)=_
      rw [← h,Prod.mk.eta]
      exact eq z
    have hA : G.Adj (C z.2) (C (M z).2) := by rw [hEq]; exact (mm (e z)).1
    have hR : R (C z.2) (C (M z).2) :=
      inside _ _ _ (copy_adj_index hg C _ _ hA)
    rw [hEq] at hR
    exact (mm (e z)).2 hR

end Decagon.Spanning
end

section
/-
# Short mixed-ring exclusion

A mixed decagon must alternate. It cannot have a vertex joined to two
different vertices of its own range by factor edges, since the decagon
is induced. A lifted ring with one sector of distance at least two
contains exactly this obstruction. The argument also applies to a ring
of just two factors with two matching connections between them.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical

namespace Decagon.Spanning
open DecagonFactorMatching (Cycle copy_adj_index)
open DecagonRingLift
variable {V H : Type} {G : SimpleGraph V} {R : V → V → Prop}

def Rule (G : SimpleGraph V) (R : V → V → Prop) : Prop :=
  ∀ c : Decagon.Ring V, Decagon.Good G c → (∀ i, R (c i) (c (i+1))) ∨
    ∀ i, R (c i) (c (i+1)) ↔ ¬ R (c (i+1)) (c (i+2))

theorem all_edges (hg : Decagon.Girth G) (sub : ∀ x y, R x y → G.Adj x y)
    (symm : ∀ x y, R x y → R y x) (mixed : Rule G R) (C : DecagonFactorMatching.Cycle G)
    (x u v : V) (hx : x∈Set.range C) (hu : u∈Set.range C) (hv : v∈Set.range C)
    (h1 : R x u) (h2 : R x v) (hne : u≠v) :
    ∀ i, R (C i) (C (i+1)) := by
  rcases mixed C (goodCopy C) with h|h
  · exact h
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hu
  obtain ⟨k,rfl⟩ := hv
  have ha := copy_adj_index hg C i j (sub _ _ h1)
  have hb := copy_adj_index hg C i k (sub _ _ h2)
  have he : ∀ i j k : Fin 10, (cycleGraph 10).Adj i j → (cycleGraph 10).Adj i k →
      j≠k → (j=i+1 ∧ k=i+9) ∨ (j=i+9 ∧ k=i+1) := by decide
  have ht := h (i+9)
  rw [((by decide : ∀ i : Fin 10, i+9+1=i) i),
    ((by decide : ∀ i : Fin 10, i+9+2=i+1) i)] at ht
  rcases he i j k ha hb (fun eq => hne (congrArg C eq)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (ht.mp (symm _ _ h2) h1)
  · exact False.elim (ht.mp (symm _ _ h1) h2)

theorem Model.equal_factors (S : Model G R H) (C : DecagonFactorMatching.Cycle G) (h : ∀ i, R (C i) (C (i+1)))
    (x y : H × Fin 10) (hx : S.e x ∈ Set.range C) (hy : S.e y ∈ Set.range C) :
    x.1=y.1 := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have along (k : ℕ) :
      (S.e.symm (C i)).1=(S.e.symm (C (i+(k : Fin 10)))).1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Nat.cast_succ,←add_assoc]
      exact ih.trans (S.same _ _ (h _))
  have he : (S.e.symm (C i)).1=(S.e.symm (C j)).1 := by
    simpa [add_comm i] using along (j-i).val
  rw [hi,hj,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at he
  exact he

theorem three_vertices (p q : Fin 10) (h : 2 ≤ distance p q) :
    ∃ x y z : Fin 10, x∈arc p q false ∧ y∈arc p q false ∧ z∈arc p q false ∧
      (cycleGraph 10).Adj x y ∧ (cycleGraph 10).Adj x z ∧ y≠z := by
  have hleft : ∀ p q : Fin 10, 2 ≤ distance p q → (q-p).val ≤ 5 →
      p+1∈arc p q false ∧ p+2∈arc p q false := by decide
  have hright : ∀ p q : Fin 10, 2 ≤ distance p q → ¬ (q-p).val ≤ 5 →
      p+9∈arc p q false ∧ p+8∈arc p q false := by decide
  by_cases hq : (q-p).val ≤ 5
  · obtain ⟨h1,h2⟩ := hleft p q h hq
    refine ⟨p+1,p,p+2,h1,arc_mem_entry _ _ _,h2,?_⟩
    exact (by decide : ∀ p : Fin 10, (cycleGraph 10).Adj (p+1) p ∧
      (cycleGraph 10).Adj (p+1) (p+2) ∧ p≠p+2) p
  · obtain ⟨h1,h2⟩ := hright p q h hq
    refine ⟨p+9,p,p+8,h1,arc_mem_entry _ _ _,h2,?_⟩
    exact (by decide : ∀ p : Fin 10, (cycleGraph 10).Adj (p+9) p ∧
      (cycleGraph 10).Adj (p+9) (p+8) ∧ p≠p+8) p

theorem Model.short_lift (S : Model G R H) (hg : Decagon.Girth G)
    (sub : ∀ x y, R x y → G.Adj x y) (symm : ∀ x y, R x y → R y x)
    (mixed : Rule G R) (r : ℕ) (hr : 2 ≤ r)
    (f : Fin r ↪ H) (p q : Fin r → Fin 10) (ports : ∀ i, p i≠q i)
    (glue : ∀ i, S.M (f i,q i)=(f (finRotate r i),p (finRotate r i))) :
    let L := r+∑ i, distance (p i) (q i)
    cycleGraph L ⊑ G ∧ 10 ≤ L ∧ ((∃ i, 2 ≤ distance (p i) (q i)) → 10 < L) := by
  intro L
  have big : 3 ≤ L := by
    let i : Fin r := ⟨0,by omega⟩
    have h := distance_pos (p i) (q i) (ports i)
    have h' : distance (p i) (q i) ≤ ∑ j, distance (p j) (q j) :=
      single_le_sum (f := fun j => distance (p j) (q j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp [L]
    omega
  have lifts :
      ∃ C : (cycleGraph L).Copy G,
        (∀ i, S.e (f i,p i) ∈ Set.range C) ∧
        (∀ v, v∈Set.range C ↔
          ∃ i, ∃ k ∈ arc (p i) (q i) false, v=S.e (f i,k)) := by
    exact exists_cycle_of_factor_ring G S.e.toEmbedding S.M
      (fun h i j ha => sub _ _ (S.hlift h i j ha)) S.matching r hr f p q ports glue
      (fun _ => false) big
  have cyc : cycleGraph L ⊑ G := by obtain ⟨C,_⟩ := lifts; exact ⟨C⟩
  have hge : 10 ≤ L := le_of_not_gt (fun h => hg L big h cyc)
  refine ⟨cyc,hge,?_⟩
  rintro ⟨i,hi⟩
  by_contra! hle
  have he : L=10 := by omega
  rw [he] at lifts
  obtain ⟨C,hC,hset⟩ := lifts
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hneq⟩ := three_vertices (p i) (q i) hi
  have good := all_edges hg sub symm mixed C (S.e (f i,x)) (S.e (f i,y)) (S.e (f i,z))
    ((hset _).mpr ⟨i,x,hx,rfl⟩) ((hset _).mpr ⟨i,y,hy,rfl⟩)
    ((hset _).mpr ⟨i,z,hz,rfl⟩) (S.hlift _ _ _ hxy) (S.hlift _ _ _ hxz)
    (fun eq => hneq (congrArg Prod.snd (S.e.injective eq)))
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,by omega⟩
  have hf : f a=f b := S.equal_factors C good _ _ (hC a) (hC b)
  exact (show a≠b by simp [a,b]) (f.injective hf)

end Decagon.Spanning
end

section
/- First-return proof for a chosen spanning decagon factor. No condition
excludes the existence of additional alternating decagons. -/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Spanning
open DecagonRingLift
variable {V H : Type} {G : SimpleGraph V} {R : V → V → Prop}

theorem Model.parallel (S : Model G R H) (hg : Decagon.Girth G)
    (hodd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    (sub : ∀ x y, R x y → G.Adj x y) (symm : ∀ x y, R x y → R y x)
    (mixed : Rule G R) : DecagonFirstReturn.Parallel S.M := by
  intro F J u v w z h1 h2 huv
  have hne : F≠J := by
    intro eq
    exact S.external (F,u) ((congrArg Prod.fst h1).trans eq.symm)
  have hwz : w≠z := by
    intro eq
    subst z
    have h := S.M.injective (h1.trans h2.symm)
    exact huv (congrArg Prod.snd h)
  let f : Fin 2 ↪ H := {
    toFun := ![F,J]
    inj' := by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hne h)
      · exact False.elim (hne h.symm)
      · rfl }
  let p : Fin 2 → Fin 10 := ![u,z]
  let q : Fin 2 → Fin 10 := ![v,w]
  have ports (i) : p i≠q i := by
    fin_cases i
    · exact huv
    · exact hwz.symm
  have glue (i) : S.M (f i,q i)=(f (finRotate 2 i),p (finRotate 2 i)) := by
    rw [finRotate_apply]
    fin_cases i
    · exact h2
    · change S.M (J,w)=(F,u)
      rw [←h1,S.involutive]
  have lifted := S.short_lift hg sub symm mixed 2 (by decide) f p q ports glue
  dsimp only at lifted
  rw [Fin.sum_univ_two] at lifted
  obtain ⟨cyc,hge,hgt⟩ := lifted
  change cycleGraph (2+(distance u v+distance z w)) ⊑ G at cyc
  change 10 ≤ 2+(distance u v+distance z w) at hge
  change _ → 10 < 2+(distance u v+distance z w) at hgt
  have ha := distance_le_five u v
  have hb := distance_le_five z w
  have ht := hgt ⟨0,show 2 ≤ distance u v by omega⟩
  have h11 : 2+(distance u v+distance z w)≠11 := by
    intro eq
    apply hodd 5 (by decide)
    rw [eq] at cyc
    exact cyc
  have far : ∀ i j : Fin 10, distance i j=5 → j=i+5 ∧ i=j+5 := by decide
  exact ⟨(far u v (by omega)).1,(far z w (by omega)).2⟩

/-- In a first-return ring, two consecutive nonclosing turns cannot both
have distance one. This is independent of the closing turn. -/
theorem wide_turn {r phase : ℕ} (hr : 3≤r) (p q : Fin r → Fin 10)
    (ctrl : ∀ i, i.val ≠ 0 → q i=p i+DecagonFirstReturn.turn (phase+i.val)) :
    ∃ i, 2 ≤ distance (p i) (q i) := by
  have wide (i : Fin r) (hi : i.val≠0) (h : (phase+i.val)%3≠0) :
      2 ≤ distance (p i) (q i) := by
    rw [ctrl i hi,DecagonFirstReturn.turn,if_neg h]
    split
    · rw [DecagonRingLength.distance_two]
    · rw [DecagonRingLength.distance_three]; decide
  by_cases h : (phase+1)%3=0
  · exact ⟨⟨2,by omega⟩,wide _ (by change (2 : ℕ)≠0; decide) (show (phase+2)%3≠0 by omega)⟩
  · exact ⟨⟨1,by omega⟩,wide _ (by change (1 : ℕ)≠0; decide) h⟩

theorem Model.dyadic [Fintype H] (S : Model G R H) (hg : Decagon.Girth G)
    (hodd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G) (x0 : V)
    (sub : ∀ x y, R x y → G.Adj x y) (symm : ∀ x y, R x y → R y x)
    (mixed : Rule G R) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨r, hr, phase, f, p, q, hport, hglue, hcontrol⟩ :=
    DecagonFirstReturn.exists_ring S.M S.involutive S.external
      (S.parallel hg hodd sub symm mixed) (S.e.symm x0)
  let : NeZero r := ⟨by omega⟩
  let a := (DecagonSectorCounts.sectors r phase 2).card
  let b := (DecagonSectorCounts.sectors r phase 1).card
  let d := (DecagonSectorCounts.sectors r phase 0).card
  let c := DecagonRingLength.defect (p 0) (q 0)
  let m := 6*r-(2*a+3*b+4*d+c)
  have hbase : DecagonRingLength.baseLength p q = m :=
    DecagonRingLength.base_formula p q hcontrol
  have habd : a+b+d+1=r := DecagonSectorCounts.counts_add r phase
  have hbal : Decagon234.Balanced a b d := DecagonSectorCounts.counts_balanced r phase
  have hc : c ≤ 4 := DecagonRingLength.closing_bound p q hport
  obtain ⟨⟨C⟩,_,strict⟩ := S.short_lift hg sub symm mixed r (by omega) f p q hport hglue
  have hbig : 10 < DecagonRingLength.baseLength p q :=
    strict (wide_turn hr p q hcontrol)
  have heven : Even (DecagonRingLength.baseLength p q) :=
    DecagonQ1Dyadic.even_of_copy hodd (by unfold DecagonRingLength.baseLength; omega) C
  rw [hbase] at hbig heven
  rcases Decagon234.numerical_gate r a b d c hr habd hbal hc heven with hshort | hdyadic
  · change m ≤ 10 at hshort
    omega
  obtain ⟨k,hk,hnum⟩ := hdyadic
  obtain ⟨choice,hchoice⟩ := DecagonRingLength.realize_numerical_lift p q hcontrol hnum
  obtain ⟨C',_⟩ := exists_cycle_of_factor_ring G S.e.toEmbedding S.M
    (fun h i j ha => sub _ _ (S.hlift h i j ha)) S.matching r (by omega) f p q
    hport hglue choice (by omega)
  have hC : cycleGraph (DecagonRingLength.liftLength p q choice) ⊑ G := ⟨C'⟩
  exact ⟨k,by omega,hchoice ▸ hC⟩

theorem dyadic [Fintype V] [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v=3) (hg : Decagon.Girth G)
    (hodd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G) (x0 : V)
    (R : V → V → Prop) (sub : ∀ x y, R x y → G.Adj x y)
    (symm : ∀ x y, R x y → R y x)
    (deg : ∀ x, ∃ u v, u ≠ v ∧ ∀ y, R x y ↔ y = u ∨ y = v)
    (tiles : ∀ x, ∃ c : Decagon.Ring V, Decagon.Good G c ∧ c 0 = x ∧
      ∀ i, R (c i) (c (i+1)))
    (mixed : ∀ c : Decagon.Ring V, Decagon.Good G c → (∀ i, R (c i) (c (i+1))) ∨
      ∀ i, R (c i) (c (i+1)) ↔ ¬ R (c (i+1)) (c (i+2))) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨H,_,⟨S⟩⟩ := model hd hg R sub symm deg tiles
  exact S.dyadic hg hodd x0 sub symm mixed

end Decagon.Spanning
end

section
/-
# Local rigidity of a decagon with unique turns

An external nonbacktracking arm of length at most seven cannot return to a
decagon at cyclic distance m if the arm and that short arc total at most
eleven edges. This uses girth, absence of an eleven-cycle, and turn uniqueness.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.FullUnique
variable {V : Type} {G : SimpleGraph V}

private theorem closed_inj {f : ℕ → V} {n : ℕ} (hg : Girth G)
    (hp : Path G f n) (he : f n = f 0) (hl : n ≤ 11) :
    Injective (fun i : Fin n => f i.val) := by
  have differs (i j : Fin n) (hlt : i.val<j.val) : f i.val ≠ f j.val := by
    by_cases h : j.val-i.val < 10
    · have hq : Path G (fun k => f (i.val+k)) (j.val-i.val) := by
        constructor
        · intro k hk; exact hp.step _ (by omega)
        · intro k hk; exact hp.nb _ (by omega)
      simpa only [Nat.add_zero,Nat.add_sub_of_le hlt.le] using hq.ne hg (by omega) h
    · have hi : i.val=0 := by omega
      have hj : n=j.val+1 := by omega
      have hn := (hp.step j.val j.isLt).ne
      rw [←hj,he,←hi] at hn
      exact hn.symm
  intro i j heq
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (differs i j h heq)
  · exact Fin.ext h
  · exact False.elim (differs j i h heq.symm)

private theorem closed_step {f : ℕ → V} {n : ℕ} [NeZero n]
    (hp : Path G f n) (he : f n = f 0) (hn : 2 ≤ n) :
    ∀ i : Fin n, G.Adj (f i.val) (f (i+1).val) := by
  intro i
  have ht := hp.step i.val i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1<n)]
  by_cases hi : i.val+1<n
  · rwa [Nat.mod_eq_of_lt hi]
  · have h : i.val+1=n := by omega
    rw [h,Nat.mod_self,←he]
    rwa [h] at ht

variable [Fintype V] {a b : Ring V}

theorem uniq_of_turn (huniq : ∀ x u v, (turn G x u v).card ≤ 1)
    (ha : Good G a) (hb : Good G b) (h0 : a 0=b 0) (h1 : a 1=b 1)
    (h9 : a 9=b 9) : a=b := by
  exact card_le_one.mp (huniq (b 0) (b 1) (b 9)) a (mt.mpr ⟨ha,h0,h1,h9⟩)
    b (mt.mpr ⟨hb,rfl,rfl,rfl⟩)

private theorem forbidden_closed {f : ℕ → V} {n : ℕ}
    (hg : Girth G) (h11 : ¬cycleGraph 11 ⊑ G)
    (hu : ∀ x u v, (turn G x u v).card ≤ 1)
    (ha : Good G a) (hp : Path G f n) (he : f n=f 0)
    (hlo : 10 ≤ n) (hhi : n ≤ 11)
    (h0 : f 0=a 0) (h1 : f 1=a 1) (h2 : f 2=a 2)
    (hne : f (n-1)≠a 9) : False := by
  rcases (show n=10 ∨ n=11 by omega) with rfl|rfl
  · let b : Ring V := fun i => f i.val
    have hb : Good G b := ⟨closed_inj hg hp he hhi,closed_step hp he (by omega)⟩
    have heq := uniq_of_turn hu hb.shift ha.shift h1 h2 h0
    exact hne (congrFun heq 8)
  · exact h11 (makeCycle _ (closed_inj hg hp he hhi) (closed_step hp he (by omega)))

/-- For a point at forward distance at most five on a fixed decagon,
an external arm reaching that point must have total length at least twelve. -/
theorem fork11 (hg : Girth G) (h11 : ¬cycleGraph 11 ⊑ G)
    (hu : ∀ x u v, (turn G x u v).card ≤ 1)
    (ha : Good G a) {q : ℕ → V} {n : ℕ} (hq : Path G q n)
    (h0 : q 0=a 0) (h1 : q 1≠a 1) (h9 : q 1≠a 9) (hn : 0<n) (hn' : n≤7)
    (i : Fin 10) (hi : i.val≤5) (hs : i.val+n≤11) : a i≠q n := by
  intro he
  let m := i.val
  have hm : m ≤ 5 := hi
  have hp := ha.path m
  have hat : a (m : Fin 10) = q n := by simpa [m] using he
  have hor : a (↑(0 : ℕ) : Fin 10) = q 0 := by simpa using h0.symm
  have hdir : a (↑(1 : ℕ) : Fin 10) ≠ q 1 := by simpa using h1.symm
  have hpos : 0 < m := by
    by_contra h
    rw [show m=0 by omega] at hat
    exact hq.ne hg hn (by omega) (hor.symm.trans hat)
  have hbig : 10 ≤ m+n := by
    by_contra! h
    exact Path.fork hg hp hq hor hdir hpos hn h hat
  change m+n ≤ 11 at hs
  let f : ℕ → V := fun k => if k ≤ m then a (k : Fin 10) else q (m+n-k)
  have hleft (k : ℕ) (hk : k ≤ m) : f k=a (k : Fin 10) := if_pos hk
  have hright (k : ℕ) (hk : m≤k) : f k=q (m+n-k) := by
    rcases hk.eq_or_lt with rfl|hlt
    · rw [hleft _ le_rfl,Nat.add_sub_cancel_left]
      exact hat
    · exact if_neg (not_le.mpr hlt)
  have hf : Path G f (m+n) := by
    constructor
    · intro k hk
      by_cases h : k < m
      · rw [hleft k h.le,hleft _ h]
        exact hp.step _ h
      · rw [hright k (by omega),hright (k+1) (by omega),
          show m+n-k=m+n-(k+1)+1 by omega]
        exact (hq.step _ (by omega)).symm
    · intro k hk
      by_cases h : k+2 ≤ m
      · rw [hleft k (by omega),hleft _ h]
        exact hp.nb _ (by omega)
      by_cases h' : m≤k
      · rw [hright k h',hright (k+2) (by omega),
          show m+n-k=m+n-(k+2)+2 by omega]
        exact (hq.nb _ (by omega)).symm
      rw [hleft k (by omega),hright (k+2) (by omega),show k=m-1 by omega,
        show m+n-(m-1+2)=n-1 by omega]
      exact Path.fork hg (ha.path (m-1)) (show Path G q (n-1) from
        ⟨fun j hj => hq.step j (by omega),fun j hj => hq.nb j (by omega)⟩)
        hor hdir (by omega) (by omega) (by omega)
  have hclose : f (m+n)=f 0 := by
    rw [hright _ (by omega),hleft _ (by omega),Nat.sub_self]; exact hor.symm
  apply forbidden_closed hg h11 hu ha hf hclose hbig hs
  · exact hleft 0 (by omega)
  · exact hleft 1 (by omega)
  · exact hleft 2 (by omega)
  · rw [hright _ (by omega),show m+n-(m+n-1)=1 by omega]
    exact h9
end Decagon.FullUnique
end

section
/- Two decagons joined by a one- or two-edge outside path are disjoint.
The only contact not excluded immediately by the short fork lemma is between
both antipodes. Such a contact would have four distinct neighbors. -/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.FullUnique
variable {V : Type} {G : SimpleGraph V} {a b : Ring V}

def dist (i : Fin 10) : ℕ := min i.val (-i).val

private theorem orient (ha : Good G a) {x : V} (hx : x≠a 1) (hy : x≠a 9)
    (i : Fin 10) : ∃ d : Ring V, ∃ j : Fin 10, Good G d ∧ d 0=a 0 ∧
      x≠d 1 ∧ x≠d 9 ∧ d j=a i ∧ j.val=dist i := by
  rcases le_total i.val (-i).val with h|h
  · exact ⟨a,i,ha,rfl,hx,hy,rfl,(min_eq_left h).symm⟩
  · exact ⟨flip a,-i,ha.flip,rfl,hy,hx,congrArg a (neg_neg i),(min_eq_right h).symm⟩

variable [Fintype V]

theorem linked (hg : Girth G) (h11 : ¬cycleGraph 11 ⊑ G)
    (hu : ∀ x u v, (turn G x u v).card ≤ 1)
    [DecidableRel G.Adj] (hd : ∀ v, G.degree v=3)
    (ha : Good G a) (hb : Good G b) {q : ℕ → V} {n : ℕ} (hq : Path G q n)
    (hn : 0<n) (hn' : n≤2)
    (ha0 : q 0=a 0) (ha1 : q 1≠a 1) (ha9 : q 1≠a 9)
    (hb0 : q n=b 0) (hb1 : q (n-1)≠b 1) (hb9 : q (n-1)≠b 9) :
    ∀ i j, a i≠b j := by
  have bounds : ∀ i : Fin 10, dist i ≤ 5 ∧ (dist i=5 → i=5) := by decide
  have far (i j : Fin 10) (hs : dist i + dist j ≤ 9) : a i≠b j := by
    obtain ⟨A,k,hA,hA0,hA1,hA9,hAk,hk⟩ := orient ha ha1 ha9 i
    obtain ⟨B,l,hB,hB0,hB1,_,hBl,hl⟩ := orient hb hb1 hb9 j
    obtain ⟨p,hp,hp0,hp1,hpe⟩ := Exterior.join hq (hB.path l.val) hn
      (by simpa using hb0.trans hB0.symm) (by simpa using hB1)
    have hki := (bounds i).1
    have hlj := (bounds j).1
    have hf : A k ≠ p (n+l.val) := fork11 hg h11 hu hA hp
      (hp0.trans (ha0.trans hA0.symm)) (hp1 ▸ hA1) (hp1 ▸ hA9)
      (by omega) (by omega) k (by omega) (by omega)
    rw [hpe, hAk] at hf
    simpa only [Fin.cast_val_eq_self,hBl] using hf
  intro i j h
  have di := bounds i
  have dj := bounds j
  have ge : 10 ≤ dist i + dist j := by
    by_contra! hlt
    exact far i j (by omega) h
  have hi := di.2 (by omega)
  have hj := dj.2 (by omega)
  subst i
  subst j
  have h4 : G.Adj (a 5) (b 4) := by rw [h]; exact (hb.step 4).symm
  have h6 : G.Adj (a 5) (b 6) := by rw [h]; exact hb.step 5
  have hs := three hd (ha.step 4).symm (ha.step 5) h4 h6
    (ha.inj.ne (by decide)) (far 4 4 (by decide)) (far 6 4 (by decide))
  rcases hs with hs|hs|hs
  · exact far 4 6 (by decide) hs.symm
  · exact far 6 6 (by decide) hs.symm
  · exact hb.inj.ne (by decide : (6 : Fin 10)≠4) hs

/-- Decagons agree on a common edge and use distinct third vertices at one
end. Unique turns force divergence at the other end as well. -/
theorem shared (hg : Girth G) (hu : ∀ x u v, (turn G x u v).card ≤ 1)
    (ha : Good G a) (hb : Good G b) (h0 : a 0=b 0) (h1 : a 1=b 1) (h9 : a 9≠b 9)
    (i j : Fin 10) (hi : i≠0) (hi' : i≠1) : a i≠b j := by
  have h2 : a 2≠b 2 := by
    intro he
    exact h9 (congrFun (uniq_of_turn hu ha.shift hb.shift h1 he h0) 8)
  intro he
  exact (ha.separate hb hg h0 h1 h2 h9 i j he).elim hi hi'

end Decagon.FullUnique
end

section
/- An explicit 32-edge boundary. Three neighboring decagons are placed
across edges 01, 09, and 23 of the central decagon. The first pair share
the exterior edge at vertex 0. The last is disjoint from that pair. -/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.FullUnique
variable {V : Type} {G : SimpleGraph V} {c a b d : Ring V}

abbrev Tag := Fin 9 ⊕ Fin 8 ⊕ Fin 7 ⊕ Fin 8

def ix (i : Fin 9) : Fin 10 := ⟨i.val+1,by omega⟩
def iy (i : Fin 8) : Fin 10 := ⟨i.val+2,by omega⟩
def iz (i : Fin 7) : Fin 10 := ⟨i.val+2,by omega⟩

def put (c a b d : Ring V) : Tag → V
  | .inl i => c (ix i)
  | .inr (.inl i) => a (iy i)
  | .inr (.inr (.inl i)) => b (iz i)
  | .inr (.inr (.inr i)) => d (iy i)

def order : Fin 32 → Tag :=
  ![.inl 0,
    .inr (.inl 0),.inr (.inl 1),.inr (.inl 2),.inr (.inl 3),
    .inr (.inl 4),.inr (.inl 5),.inr (.inl 6),.inr (.inl 7),
    .inr (.inr (.inl 6)),.inr (.inr (.inl 5)),.inr (.inr (.inl 4)),
    .inr (.inr (.inl 3)),.inr (.inr (.inl 2)),.inr (.inr (.inl 1)),.inr (.inr (.inl 0)),
    .inl 8,.inl 7,.inl 6,.inl 5,.inl 4,.inl 3,.inl 2,
    .inr (.inr (.inr 0)),.inr (.inr (.inr 1)),.inr (.inr (.inr 2)),
    .inr (.inr (.inr 3)),.inr (.inr (.inr 4)),.inr (.inr (.inr 5)),
    .inr (.inr (.inr 6)),.inr (.inr (.inr 7)),.inl 1]

theorem order_inj : Injective order := by decide

structure Patch (G : SimpleGraph V) (c a b d : Ring V) : Prop where
  hc : Good G c
  ha : Good G a
  hb : Good G b
  hd : Good G d
  a0 : a 0=c 0
  a1 : a 1=c 1
  b0 : b 0=c 0
  b1 : b 1=c 9
  d0 : d 0=c 2
  d1 : d 1=c 3
  common : a 9=b 9
  a9 : a 9≠c 9
  b9 : b 9≠c 1
  d9 : d 9≠c 1

theorem Patch.adj (P : Patch G c a b d) (i : Fin 32) :
    G.Adj (put c a b d (order i)) (put c a b d (order (i+1))) := by
  fin_cases i
  · change G.Adj (c 1) (a 2)
    rw [← P.a1]
    exact P.ha.step 1
  · exact P.ha.step 2
  · exact P.ha.step 3
  · exact P.ha.step 4
  · exact P.ha.step 5
  · exact P.ha.step 6
  · exact P.ha.step 7
  · exact P.ha.step 8
  · change G.Adj (a 9) (b 8)
    rw [P.common]
    exact (P.hb.step 8).symm
  · exact (P.hb.step 7).symm
  · exact (P.hb.step 6).symm
  · exact (P.hb.step 5).symm
  · exact (P.hb.step 4).symm
  · exact (P.hb.step 3).symm
  · exact (P.hb.step 2).symm
  · change G.Adj (b 2) (c 9)
    rw [← P.b1]
    exact (P.hb.step 1).symm
  · exact (P.hc.step 8).symm
  · exact (P.hc.step 7).symm
  · exact (P.hc.step 6).symm
  · exact (P.hc.step 5).symm
  · exact (P.hc.step 4).symm
  · exact (P.hc.step 3).symm
  · change G.Adj (c 3) (d 2)
    rw [← P.d1]
    exact P.hd.step 1
  · exact P.hd.step 2
  · exact P.hd.step 3
  · exact P.hd.step 4
  · exact P.hd.step 5
  · exact P.hd.step 6
  · exact P.hd.step 7
  · exact P.hd.step 8
  · change G.Adj (d 9) (c 2)
    rw [← P.d0]
    exact P.hd.step 9
  · exact (P.hc.step 1).symm

variable [Fintype V] [DecidableRel G.Adj]

theorem Patch.put_inj (P : Patch G c a b d) (hg : Girth G) (h11 : ¬cycleGraph 11 ⊑ G)
    (hu : ∀ x u v, (turn G x u v).card ≤ 1)
    (hd : ∀ v, G.degree v=3) : Injective (put c a b d) := by
  have a_c (i : Fin 8) (j : Fin 9) : a (iy i) ≠ c (ix j) :=
    shared hg hu P.ha P.hc P.a0 P.a1 P.a9 _ _
      (by simp [iy]) (by simp [iy])
  have b_c (i : Fin 7) (j : Fin 9) : b (iz i) ≠ c (ix j) := by
    have h := shared hg hu P.hb P.hc.flip P.b0 P.b1 P.b9 (iz i) (-(ix j))
      (by simp [iz]) (by simp [iz])
    simpa [flip] using h
  have d_c (i : Fin 8) (j : Fin 9) : d (iy i) ≠ c (ix j) := by
    have h := shared hg hu P.hd (P.hc.atIndex 2) P.d0 P.d1 P.d9 (iy i) (ix j-2)
      (by simp [iy]) (by simp [iy])
    simpa [atIndex] using h
  have b_a (i : Fin 7) (j : Fin 8) : b (iz i) ≠ a (iy j) := by
    have h9 : flip b 9≠flip a 9 := by
      change b 1≠a 1
      rw [P.b1,P.a1]
      exact P.hc.inj.ne (by decide)
    have h := shared hg hu P.hb.flip P.ha.flip (P.b0.trans P.a0.symm)
      P.common.symm h9 (-(iz i)) (-(iy j))
      ((by decide : ∀ i, -(iz i)≠0) _) ((by decide : ∀ i, -(iz i)≠1) _)
    simpa [flip] using h
  have a_d (i : Fin 8) (j : Fin 8) : a (iy i) ≠ d (iy j) := by
    have hA2 : c 2 ≠ a 2 := (shared hg hu P.ha P.hc P.a0 P.a1 P.a9
      2 2 (by decide) (by decide)).symm
    have h := linked hg h11 hu hd P.ha.shift P.hd (P.hc.shift.path 1)
      (by decide) (by decide) P.a1.symm hA2
      (show c 2≠a 0 by rw [P.a0]; exact P.hc.inj.ne (by decide)) P.d0.symm
      (show c 1≠d 1 by rw [P.d1]; exact P.hc.inj.ne (by decide))
      P.d9.symm (iy i-1) (iy j)
    simpa [shift] using h
  have b_d (i : Fin 7) (j : Fin 8) : b (iz i) ≠ d (iy j) :=
    linked hg h11 hu hd P.hb P.hd (P.hc.path 2)
      (by decide) (by decide) P.b0.symm
      (show c 1≠b 1 by rw [P.b1]; exact P.hc.inj.ne (by decide)) P.b9.symm P.d0.symm
      (show c 1≠d 1 by rw [P.d1]; exact P.hc.inj.ne (by decide))
      P.d9.symm (iz i) (iy j)
  have xi : Injective ix := by decide
  have yi : Injective iy := by decide
  have zi : Injective iz := by decide
  rintro (i|i|i|i) (j|j|j|j) he
  · exact congrArg Sum.inl (xi (P.hc.inj he))
  · exact False.elim (a_c j i he.symm)
  · exact False.elim (b_c j i he.symm)
  · exact False.elim (d_c j i he.symm)
  · exact False.elim (a_c i j he)
  · exact congrArg (fun k => Sum.inr (Sum.inl k)) (yi (P.ha.inj he))
  · exact False.elim (b_a j i he.symm)
  · exact False.elim (a_d i j he)
  · exact False.elim (b_c i j he)
  · exact False.elim (b_a i j he)
  · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inl k))) (zi (P.hb.inj he))
  · exact False.elim (b_d i j he)
  · exact False.elim (d_c i j he)
  · exact False.elim (a_d j i he.symm)
  · exact False.elim (b_d j i he.symm)
  · exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (yi (P.hd.inj he))

theorem thirtyTwo (hd : ∀ v, G.degree v = 3) (hg : Girth G)
    (hodd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    (hfull : ∀ x u v, G.Adj x u → G.Adj x v → u ≠ v → (turn G x u v).Nonempty)
    (huniq : ∀ x u v, (turn G x u v).card ≤ 1) (C : (cycleGraph 10).Copy G) :
    cycleGraph 32 ⊑ G := by
  let c : Ring V := C
  have hc : Good G c := goodCopy C
  have h01 : G.Adj (c 0) (c 1) := hc.step 0
  have h09 : G.Adj (c 0) (c 9) := (hc.step 9).symm
  have h23 : G.Adj (c 2) (c 3) := hc.step 2
  have h21 : G.Adj (c 2) (c 1) := (hc.step 1).symm
  obtain ⟨u,hu,h1,h9⟩ := fourth hd h01 h09 (hc.inj.ne (by decide))
  obtain ⟨v,hv,h3,h1'⟩ := fourth hd h23 h21 (hc.inj.ne (by decide))
  obtain ⟨a,ha⟩ := hfull _ _ _ h01 hu h1
  obtain ⟨b,hb⟩ := hfull _ _ _ h09 hu h9
  obtain ⟨d,hd'⟩ := hfull _ _ _ h23 hv h3
  obtain ⟨hA,a0,a1,a9⟩ := mt.mp ha
  obtain ⟨hB,b0,b1,b9⟩ := mt.mp hb
  obtain ⟨hD,d0,d1,d9⟩ := mt.mp hd'
  have P : Patch G c a b d := ⟨hc,hA,hB,hD,a0,a1,b0,b1,d0,d1,a9.trans b9.symm,
    a9 ▸ h9.symm,b9 ▸ h1.symm,d9 ▸ h1'.symm⟩
  exact makeCycle (put c a b d ∘ order) ((P.put_inj hg (hodd 5 (by decide)) huniq hd).comp
    order_inj) P.adj

end Decagon.FullUnique
end

section
/-
# All ordered turns covered by decagons

The unique-turn case supplies an explicit 32-cycle. For repeated turns,
a trivial local action yields invariant directed labels, contradicting
the finite word theorem. Of the remaining local actions, the single
rigid direction produces a 16-cycle and the pair of rigid directions
produces a spanning decagon factor with alternating mixed decagons.
-/
open SimpleGraph Function Finset
open Fin.NatCast
open scoped Classical
namespace Decagon.Rigidity
variable {V : Type} {G : SimpleGraph V} {a : Ring V}

def copyOf (ha : Good G a) : (cycleGraph 10).Copy G where
  toHom := {
    toFun := a
    map_rel' := by
      intro i j h
      rcases (by decide : ∀ i j : Fin 10, (cycleGraph 10).Adj i j →
        i = j+1 ∨ j = i+1) i j h with rfl|rfl
      · exact (ha.step _).symm
      · exact ha.step _
  }
  injective' := ha.inj

lemma noTwo_of_copy (hover : ∀ c d : (cycleGraph 10).Copy G,
    c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → c 3 = d 3 ∨ c 9 = d 9) :
    NoTwo G := by
  intro c d hc hd h0 h1 h9
  exact hover (copyOf (hc.atIndex 9)) (copyOf (hd.atIndex 9)) h9 h0 h1

variable [Fintype V] [DecidableRel G.Adj]

theorem Full.dyadic (S : Full G) (hg : Girth G)
    (hodd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬cycleGraph 16 ⊑ G) (C : (cycleGraph 10).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases hu : ∀ x u v, (turn G x u v).card ≤ 1
  · exact ⟨5,by decide,FullUnique.thirtyTwo S.cubic hg hodd S.allTurns hu C⟩
  push Not at hu
  rcases S.split hu with hf|hp|hp
  · obtain ⟨f,hf,hadj,hs,hi⟩ := S.labeled (C 0) hf
    obtain ⟨x,u,v,hm⟩ := hu
    exact (not_lt_of_ge (Labels.turn_le_one S.cubic f hf hadj hs hi hg h16 x u v) hm).elim
  · exact Spanning.dyadic S.cubic hg hodd (C 0) (Rigid G) (fun _ _ h => h.1)
      hp.ns (hp.deg S) (S.tiles hp) (S.mixed hp)
  · exact (h16 (S.sixteen hp hg (C 0))).elim

/-- The all-ordered-turns case with the literal overlap and coverage conditions. -/
theorem full_dyadic (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x=y) (hg : Girth G)
    (hodd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (h16 : ¬cycleGraph 16 ⊑ G)
    (hover : ∀ c d : (cycleGraph 10).Copy G, c 0 = d 0 → c 1 = d 1 → c 2 = d 2 →
      c 3 = d 3 ∨ c 9 = d 9)
    (hfull : ∀ x v y, G.Adj x v → G.Adj v y → x ≠ y →
      ∃ c : (cycleGraph 10).Copy G, c 0=x ∧ c 1=v ∧ c 2=y)
    (C : (cycleGraph 10).Copy G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  apply Full.dyadic _ hg hodd h16 C
  refine ⟨hd,ht,?_,noTwo_of_copy hover⟩
  intro x u v hxu hxv hne
  obtain ⟨c,h0,h1,h2⟩ := hfull v x u hxv.symm hxu hne.symm
  exact ⟨_,mt.mpr ⟨(goodCopy c).shift,h1,h2,h0⟩⟩

end Decagon.Rigidity
end

open SimpleGraph Function Finset
namespace Decagon.TenClosure
variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- If one edge is unused, the used edges alone form a spanning decagon
factor. In this case the alternating exception in the factor theorem is
unnecessary, since all edges of every decagon belong to the factor. -/
theorem missed (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (hg : Girth G)
    (ho : ∀ k : ℕ, 1 ≤ k → ¬ cycleGraph (2*k+1) ⊑ G)
    (C : (cycleGraph 10).Copy G)
    (h : ¬ ∀ x y, G.Adj x y → (side G x y).Nonempty) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  let R := fun x y => (side G x y).Nonempty
  have sub (x y : V) (he : R x y) : G.Adj x y := by
    obtain ⟨a,ha⟩ := he
    obtain ⟨hgood,rfl,rfl⟩ := ms.mp ha
    exact hgood.step 0
  have sym (x y : V) (he : R x y) : R y x :=
    card_pos.mp (by rw [symmetricSide y x]; exact card_pos.mpr he)
  have all (a : Ring V) (ha : Good G a) (i : Fin 10) : R (a i) (a (i+1)) :=
    ⟨atIndex a i,ms.mpr ⟨ha.atIndex i,by simp [atIndex],by simp [atIndex,add_comm]⟩⟩
  have tiles (x : V) : ∃ a : Ring V, Good G a ∧ a 0=x ∧ ∀ i, R (a i) (a (i+1)) := by
    obtain ⟨g,he⟩ := ht (C 0) x
    have ha := (goodCopy C).map g
    exact ⟨_,ha,he,all _ ha⟩
  refine Spanning.dyadic hd hg ho (C 0) R sub sym ?_ tiles (fun a ha => .inl (all a ha))
  obtain ⟨x,hx⟩ := not_forall.mp h
  obtain ⟨y,hy⟩ := not_forall.mp hx
  obtain ⟨he,hn⟩ := Classical.not_imp.mp hy
  intro z
  obtain ⟨a,ha,h0,_⟩ := tiles z
  subst z
  obtain ⟨g,heq⟩ := ht x (a 0)
  have hedge : G.Adj (a 0) (g y) := heq ▸ g.map_rel_iff.mpr he
  have hmiss : ¬ R (a 0) (g y) := by
    intro hused
    apply hn
    apply card_pos.mp
    rw [← side_map g x y,heq]
    exact card_pos.mpr hused
  have h1 : R (a 0) (a 1) := all a ha 0
  have h9 : R (a 0) (a 9) := sym _ _ (all a ha 9)
  have h19 : a 1 ≠ a 9 := ha.inj.ne (by decide)
  have h1g : a 1 ≠ g y := fun e => hmiss (e ▸ h1)
  have h9g : a 9 ≠ g y := fun e => hmiss (e ▸ h9)
  refine ⟨a 1,a 9,h19,fun w => ⟨fun hw => ?_,?_⟩⟩
  · exact (three hd (sub _ _ h1) (sub _ _ h9) hedge (sub _ _ hw)
      h19 h1g h9g).imp_right (fun hh => hh.resolve_right (fun e => hmiss (e ▸ hw)))
  · rintro (rfl|rfl)
    · exact h1
    · exact h9

/-- In a vertex-transitive cubic graph of girth ten, assume odd cycles
and 16-cycles are absent and every shared two-edge path extends. -/
theorem dyadic (hd : ∀ x, G.degree x = 3)
    (ht : ∀ x y, ∃ g : G ≃g G, g x = y) (hg : Girth G)
    (ho : ∀ k : ℕ, 1 ≤ k → ¬ cycleGraph (2*k+1) ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hover : ∀ c d : (cycleGraph 10).Copy G, c 0 = d 0 → c 1 = d 1 → c 2 = d 2 →
      c 3 = d 3 ∨ c 9 = d 9)
    (C : (cycleGraph 10).Copy G) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_cases hu : ∀ x y, G.Adj x y → (side G x y).Nonempty
  · by_cases hf : ∀ x v y, G.Adj x v → G.Adj v y → x ≠ y →
        ∃ c : (cycleGraph 10).Copy G, c 0=x ∧ c 1=v ∧ c 2=y
    · exact Rigidity.full_dyadic hd ht hg ho h16 hover hf C
    · exact missing_turn_dyadic hd ht hg ho hu hf
  · exact missed hd ht hg ho C hu

end Decagon.TenClosure

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ _ _ hd ht _ ho h4 h6 h8 h10 h16 _ _ hover _ _ _ _ _
  obtain ⟨C⟩ := h10
  refine Decagon.TenClosure.dyadic hd ht ?_ ho h16 hover C
  intro n hn hn'
  interval_cases n
  · exact ho 1 (by decide)
  · exact h4
  · exact ho 2 (by decide)
  · exact h6
  · exact ho 3 (by decide)
  · exact h8
  · exact ho 4 (by decide)
