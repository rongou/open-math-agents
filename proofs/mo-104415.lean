import OMAStatements.S_mo_104415
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-
Counting triangles with pairwise coprime edge weights

The two weights compared at a corner belong to a single row. We construct
a separate family of pairwise coprime labels for each row. An edge can
have different labels at its two ends. Every label divides its weight,
every prime of the weight occurs in some label, and two labels in the row
that share a prime are equal. These facts suffice for inclusion-exclusion.
No part of the program has to find a prime.

Guide to the argument

1. Ex.sound translates structured code to the given step function, including
   the instruction count. For each available output register, Fast E k a
   gives one finite program for every input of E, with cost at most a
   constant times L^k given sufficient word size and storage. It tracks
   data sizes, preserved registers and new allocations.
   The loop in Fast.ledgerC builds indexed tables.
   Thus the high-level sums and functions below come with RAM constructions.

2. L is a power of two. Write N = L^2048 for the padded number of vertices.
   Scale.mm multiplies matrices of side L^(32t) in time O(L^(95t)) for
   1 ≤ t ≤ 64. It applies a tensor power of the seven-product identity to
   the block indices, then multiplies the smaller matrices directly.

3. In one row, group N positive numbers into b = L^1024 blocks of b entries.
   Compute each block product in b digits, in a base B larger than every
   entry. Multiplying the digit matrix by the matrix of powers of B modulo
   each entry gives every block product modulo every entry. Use b square
   tiles and t = 32. Scale.remF costs O(L^4064) per row. For any nontrivial
   divisor r of an entry, anchorBlock finds the first entry sharing a prime
   with r by two scans of length b. This uses gcd(r,P mod x) = gcd(r,P)
   when r divides x, even when the product P would overflow one word.

4. In a first pass, for a residual of x_i use that first index j, record
   gcd(x_i,x_j) in bucket j, and strip all primes of x_j from the residual.
   The bucket for the earliest occurrence of each prime of x_i gets the
   corresponding record by datum_covers. Each bucket contains at most L
   distinct divisors. In a second pass, refine gcd(r,x_j) by taking a gcd
   with each bucket item whenever the gcd exceeds one. Emit the result as
   a label and strip its primes. Short.pick_whole proves that every entry
   sharing a prime with the label is divisible by the entire label. This
   dichotomy persists through all the operations, giving Short.disjoint.

5. Short.expand gives the coprimality test as a signed sum over subset
   products of the labels. A product occurring more than L^2037 times is
   frequent. There are at most L^12 such keys per vertex. Split the three
   corner factors one at a time. For each term involving a rare key at the
   chosen corner, enumerate just its occurrence list. For the term with
   three frequent factors, use a trace for each triple of local ranks.
   The identity is answer_eq. All rows cost O(L^6112), the traces cost
   O(L^6116) using t = 64, and the rare terms cost O(L^6138).

6. The divisor bound tau_power and the padding in pad_hi give the required
   size conditions with N at most a constant times n+2 for each fixed C.
   Case.counted recovers the natural count from arithmetic modulo N^3+1.
   Case.width_exists supplies a uniform logarithmic word size. The final
   construction includes the input setup, transfer to register zero and
   explicit halt. The bound time_le uses 6138 < 3*2048-1.
-/

/- Assembly — Structured branches and loops, code offsets, and simulation by step -/

namespace CopTri
open OMA.S_mo_104415

abbrev Words := ℕ → ℕ

inductive Code where
  | cn (d v : ℕ)
  | op (o : WordOp) (d i j : ℕ)
  | rd (d i : ℕ)
  | wr (i j : ℕ)
  | seq (a b : Code)
  | branch (i j : ℕ) (a b : Code)
  | loop (i j : ℕ) (a : Code)

def Code.len : Code → ℕ
  | .seq a b => a.len + b.len
  | .branch _ _ a b => 1 + b.len + 1 + a.len
  | .loop _ _ a => 2 + a.len + 1
  | _ => 1

def Code.emit : Code → ℕ → List Instr
  | .cn d v, _ => [.const d v]
  | .op o d i j, _ => [.calc o d i j]
  | .rd d i, _ => [.load d i]
  | .wr i j, _ => [.store i j]
  | .seq a b, p => a.emit p ++ b.emit (p+a.len)
  | .branch i j a b, p =>
    [.jumpLT i j (p+1+b.len+1)] ++ b.emit (p+1) ++ [.jump (p+1+b.len+1+a.len)] ++
      a.emit (p+1+b.len+1)
  | .loop i j a, p =>
    [.jumpLT i j (p+2), .jump (p+2+a.len+1)] ++ a.emit (p+2) ++ [.jump p]

@[simp] theorem Code.elen (a : Code) (p : ℕ) : (a.emit p).length = a.len := by
  induction a generalizing p <;> simp [emit, len, *] <;> omega

inductive Ex (m : ℕ) : Code → Words → Words → Words → Words → ℕ → Prop where
  | cn {r h d v} (lt : v < m) :
    Ex m (.cn d v) r h (Function.update r d v) h 1
  | op {o r h d i j v} (eq : wordOp m o (r i) (r j) = v) :
    Ex m (.op o d i j) r h (Function.update r d v) h 1
  | rd {r h d i} : Ex m (.rd d i) r h (Function.update r d (h (r i))) h 1
  | wr {r h i j} : Ex m (.wr i j) r h r (Function.update h (r i) (r j)) 1
  | seq {a b r h s g t u k l} :
    Ex m a r h s g k → Ex m b s g t u l → Ex m (.seq a b) r h t u (k+l)
  | yes {i j a b r h s g k} :
    r i < r j → Ex m a r h s g k → Ex m (.branch i j a b) r h s g (k+2)
  | no {i j a b r h s g k} :
    r j ≤ r i → Ex m b r h s g k → Ex m (.branch i j a b) r h s g (k+2)
  | stop {i j a r h} : r j ≤ r i → Ex m (.loop i j a) r h r h 2
  | more {i j a r h s g t u k l} :
    r i < r j → Ex m a r h s g k → Ex m (.loop i j a) s g t u l →
      Ex m (.loop i j a) r h t u (k+2+l)
  | weaken {a r h s g k l} : Ex m a r h s g k → k ≤ l → Ex m a r h s g l

def AtCode (P : List Instr) (p : ℕ) (a : List Instr) :=
  ∀ i : ℕ, i < a.length → P[p+i]? = a[i]?

theorem AtCode.left {P p a b} (h : AtCode P p (a ++ b)) : AtCode P p a := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem AtCode.right {P p a b} (h : AtCode P p (a ++ b)) : AtCode P (p+a.length) b := by
  intro i hi
  rw [Nat.add_assoc, h (a.length+i) (by simp [hi]), List.getElem?_append_right (by omega)]
  simp

theorem AtCode.one {P p x} (h : AtCode P p [x]) : P[p]? = some x := h 0 (by simp)

def Reaches (P : List Instr) (m : ℕ) (s t : Config) (k : ℕ) :=
  ∃ l ≤ k, (step P m)^[l] s = t

theorem Reaches.seq {P m s t u k l}
    (x : Reaches P m s t k) (y : Reaches P m t u l) : Reaches P m s u (k+l) := by
  obtain ⟨a,ha,ea⟩ := x
  obtain ⟨b,hb,eb⟩ := y
  exact ⟨b+a, by omega, by rw [Function.iterate_add_apply, ea, eb]⟩

theorem Reaches.mono {P m s t k l} (x : Reaches P m s t k) (h : k ≤ l) :
    Reaches P m s t l := by
  obtain ⟨a,ha,ea⟩ := x
  exact ⟨a, le_trans ha h, ea⟩

theorem Reaches.first {P m s t} (h : step P m s = t) : Reaches P m s t 1 :=
  ⟨1,le_rfl,h⟩

theorem reach_jump {P : List Instr} {p q m r h} (e : P[p]? = some (.jump q)) :
    Reaches P m ⟨p,r,h,false⟩ ⟨q,r,h,false⟩ 1 :=
  .first (by simp [step,e])

theorem reach_test {P : List Instr} {p q m r h i j d}
    (e : P[p]? = some (.jumpLT i j q)) (f : (if r i < r j then q else p+1) = d) :
    Reaches P m ⟨p,r,h,false⟩ ⟨d,r,h,false⟩ 1 :=
  .first (by simp [step,e,f])

theorem Ex.sound {m a r h s g k} (x : Ex m a r h s g k) {P : List Instr} {p : ℕ}
    (H : AtCode P p (a.emit p)) :
    Reaches P m ⟨p,r,h,false⟩ ⟨p+a.len,s,g,false⟩ k := by
  induction x generalizing p with
  | cn lt => exact .first (by simp [step, AtCode.one H, writeReg, Nat.mod_eq_of_lt lt, Code.len])
  | op eq => exact .first (by simp [step, AtCode.one H, writeReg, eq, Code.len])
  | rd => exact .first (by simp [step, AtCode.one H, writeReg, Code.len])
  | wr => exact .first (by simp [step, AtCode.one H, Code.len])
  | seq _ _ ha hb =>
    rw [Code.emit] at H
    have h := H.right
    rw [Code.elen] at h
    rw [Code.len, ← Nat.add_assoc]
    exact (ha H.left).seq (hb h)
  | @yes i j a b r h s g k lt _ ha =>
    rw [Code.emit] at H
    have h1 := H.right
    simp only [List.length_append, Code.elen, List.length_cons, List.length_nil, ← Nat.add_assoc, Nat.add_zero] at h1
    rw [Code.len, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ((reach_test H.left.left.left.one (if_pos lt)).seq (ha h1)).mono (by omega)
  | @no i j a b r h s g k le _ hb =>
    rw [Code.emit] at H
    have h1 := H.left.right
    simp only [List.length_append, Code.elen, List.length_cons, List.length_nil, ← Nat.add_assoc, Nat.add_zero] at h1
    rw [Code.len, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact (((reach_test H.left.left.left.one (if_neg (not_lt.mpr le))).seq
      (hb H.left.left.right)).seq (reach_jump h1.one)).mono (by omega)
  | @stop i j a r h le =>
    rw [Code.emit] at H
    have H0 := H.left.left 0 (by simp)
    have H1 := H.left.left 1 (by simp)
    rw [Code.len, ← Nat.add_assoc, ← Nat.add_assoc]
    exact (reach_test H0 (if_neg (not_lt.mpr le))).seq (reach_jump H1)
  | @more i j a r h s g t u k l lt _ _ ha hr =>
    have endp := hr H
    rw [Code.emit] at H
    have H0 := H.left.left 0 (by simp)
    have h1 := H.right
    simp only [List.length_append, Code.elen, List.length_cons, List.length_nil, ← Nat.add_assoc, Nat.add_zero] at h1
    exact ((((reach_test H0 (if_pos lt)).seq (ha H.left.right)).seq
      (reach_jump h1.one)).seq endp).mono (by omega)
  | weaken _ le ha => exact (ha H).mono le

end CopTri

/- Heap — A disjoint address space for each table, with zero as the empty handle -/

namespace CopTri
open OMA.S_mo_104415

def zipN (i j : ℕ) := (i+j)*(i+j)+i

theorem zipN_inj {i j k l : ℕ} : zipN i j = zipN k l ↔ i = k ∧ j = l := by
  unfold zipN
  constructor
  · intro h
    have h' : i+j = k+l := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with a | a
      · have := Nat.mul_self_le_mul_self (show i+j+1 ≤ k+l from a)
        nlinarith
      · have := Nat.mul_self_le_mul_self (show k+l+1 ≤ i+j from a)
        nlinarith
    rw [h'] at h
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

structure Heap where
  cap : ℕ
  base : ℕ
  top : ℕ
  mem : Words
  mark : ℕ → Prop
  pos : 2 ≤ cap
  lt : base < cap
  tp : 0 < top
  empty : ∀ i j, top ≤ i ∨ i = 0 → mem (base + zipN i j) = 0

def Heap.cell (h : Heap) (i j : ℕ) := h.mem (h.base + zipN i j)

def Heap.ready (h : Heap) (i : ℕ) := i < h.top ∧ (i = 0 ∨ h.mark i)

structure ExtH (h g : Heap) : Prop where
  cap : g.cap = h.cap
  base : g.base = h.base
  top : h.top ≤ g.top
  low : ∀ i, i < h.base → g.mem i = h.mem i
  safe : ∀ i, h.ready i → g.ready i ∧ ∀ j, g.cell i j = h.cell i j

structure Grow (h g : Heap) (t : ℕ) : Prop extends ExtH h g where
  bound : g.top ≤ h.top + t
  old : ∀ i, i < h.top → ∀ j, g.cell i j = h.cell i j
  marks : ∀ i, i < h.top → (g.mark i ↔ h.mark i)

theorem ExtH.refl (h : Heap) : ExtH h h :=
  ⟨rfl,rfl,le_rfl,fun _ _ => rfl,fun _ e => ⟨e,fun _ => rfl⟩⟩

theorem ExtH.trans {h g f : Heap} (a : ExtH h g) (b : ExtH g f) : ExtH h f := by
  refine ⟨b.cap.trans a.cap, b.base.trans a.base, a.top.trans b.top, ?_, ?_⟩
  · intro i hi
    exact (b.low i (a.base.symm ▸ hi)).trans (a.low i hi)
  · intro i hi
    obtain ⟨hg,e⟩ := a.safe i hi
    exact ⟨(b.safe i hg).1,fun j => ((b.safe i hg).2 j).trans (e j)⟩

theorem Grow.refl (h : Heap) (t : ℕ) : Grow h h t :=
  ⟨.refl _,Nat.le_add_right _ _,fun _ _ _ => rfl,fun _ _ => Iff.rfl⟩

theorem Grow.trans {h g f : Heap} {t u : ℕ} (a : Grow h g t) (b : Grow g f u) :
    Grow h f (t+u) := by
  refine ⟨a.toExtH.trans b.toExtH, ?_, ?_, ?_⟩
  · have := a.bound
    have := b.bound
    omega
  · intro i hi j
    exact (b.old i (lt_of_lt_of_le hi a.top) j).trans (a.old i hi j)
  · intro i hi
    exact (b.marks i (lt_of_lt_of_le hi a.top)).trans (a.marks i hi)

theorem Grow.mono {h g t u} (a : Grow h g t) (e : t ≤ u) : Grow h g u :=
  {a with bound := a.bound.trans (Nat.add_le_add_left e _)}

def Heap.alloc (h : Heap) : Heap :=
  { h with
    top := h.top+1
    mark := fun i => i < h.top ∧ h.mark i
    tp := Nat.succ_pos _
    empty := by intro i j hi; apply h.empty; omega }

theorem Heap.allocG (h : Heap) : Grow h h.alloc 1 := by
  refine ⟨⟨rfl,rfl,Nat.le_succ _,fun _ _ => rfl,?_⟩,le_rfl,fun _ _ _ => rfl,?_⟩
  · rintro i ⟨hi,hm⟩
    exact ⟨⟨Nat.lt_succ_of_lt hi,hm.imp_right (fun e => ⟨hi,e⟩)⟩,fun _ => rfl⟩
  · intro i hi
    exact and_iff_right hi

def Heap.put (h : Heap) (p k v : ℕ) (hp : p ≠ 0) (ht : p < h.top) : Heap :=
  { h with
    mem := Function.update h.mem (h.base + zipN p k) v
    empty := by
      intro i j hi
      rw [Function.update_of_ne, h.empty i j hi]
      simp only [ne_eq, Nat.add_left_cancel_iff, zipN_inj]
      omega }

theorem Heap.put_cell (h : Heap) (p k v : ℕ) (hp ht) (i j : ℕ) :
    (h.put p k v hp ht).cell i j = if i = p ∧ j = k then v else h.cell i j := by
  simp [Heap.put, Heap.cell, Function.update_apply, zipN_inj]

theorem Heap.putExt (h : Heap) (p k v : ℕ) (hp ht) (hm : ¬ h.mark p) :
    ExtH h (h.put p k v hp ht) := by
  refine ⟨rfl,rfl,le_rfl,?_,?_⟩
  · intro i hi
    exact Function.update_of_ne (by omega : i ≠ h.base + zipN p k) _ _
  · intro i hi
    have ne : i ≠ p := by
      rintro rfl
      exact hi.2.elim hp hm
    exact ⟨hi,fun j => by rw [Heap.put_cell, if_neg (by simp [ne])]⟩

def Heap.freeze (h : Heap) (p : ℕ) : Heap := {h with mark := fun i => i = p ∨ h.mark i}

theorem Heap.freezeExt (h : Heap) (p : ℕ) : ExtH h (h.freeze p) :=
  ⟨rfl,rfl,le_rfl,fun _ _ => rfl,fun _ hi =>
    ⟨⟨hi.1,hi.2.imp_right Or.inr⟩,fun _ => rfl⟩⟩

class Spec (α : Type) [Zero α] where
  fit : α → ℕ → Prop
  fit0 : ∀ {z : ℕ}, 0 < z → fit 0 z
  up : ∀ {a b c}, fit a b → b ≤ c → fit a c
  read : Heap → ℕ → α → Prop
  zero : ∀ h, read h 0 0
  mono : ∀ {h g i a}, ExtH h g → read h i a → read g i a
  small : ∀ {h i a}, read h i a → i < h.cap

export Spec (read fit)

instance : Spec ℕ where
  fit a z := a < z
  fit0 e := e
  up e u := lt_of_lt_of_le e u
  read h i a := i = a ∧ i < h.cap
  zero h := ⟨rfl,lt_of_lt_of_le (by decide) h.pos⟩
  mono e a := ⟨a.1,by rw [e.cap]; exact a.2⟩
  small a := a.2

variable {α β : Type} [Zero α] [Zero β] [Spec α] [Spec β]

instance : Spec (ℕ → α) where
  fit a z := ∀ i, fit (a i) z
  fit0 e _ := Spec.fit0 e
  up e u i := Spec.up (e i) u
  read h p a := p < h.cap ∧ h.ready p ∧ ∀ j, read h (h.cell p j) (a j)
  zero h := by
    refine ⟨lt_of_lt_of_le (by decide) h.pos,⟨h.tp,Or.inl rfl⟩,?_⟩
    intro j
    rw [Heap.cell, h.empty 0 j (Or.inr rfl)]
    exact Spec.zero _
  mono e a := by
    refine ⟨by rw [e.cap]; exact a.1,(e.safe _ a.2.1).1,?_⟩
    intro j
    rw [(e.safe _ a.2.1).2 j]
    exact Spec.mono e (a.2.2 j)
  small a := a.1

instance : Spec (α × β) where
  fit a z := fit a.1 z ∧ fit a.2 z
  fit0 e := ⟨Spec.fit0 e,Spec.fit0 e⟩
  up e u := ⟨Spec.up e.1 u,Spec.up e.2 u⟩
  read h p a := p < h.cap ∧ h.ready p ∧ read h (h.cell p 0) a.1 ∧ read h (h.cell p 1) a.2
  zero h := by
    refine ⟨lt_of_lt_of_le (by decide) h.pos,⟨h.tp,Or.inl rfl⟩,?_⟩
    simp only [Heap.cell, h.empty 0 _ (Or.inr rfl)]
    exact ⟨Spec.zero _,Spec.zero _⟩
  mono e a := by
    refine ⟨by rw [e.cap]; exact a.1,(e.safe _ a.2.1).1,?_⟩
    rw [(e.safe _ a.2.1).2 0, (e.safe _ a.2.1).2 1]
    exact ⟨Spec.mono e a.2.2.1,Spec.mono e a.2.2.2⟩
  small a := a.1

end CopTri

/- Flow — Machine registers for heap metadata, scratch space and local variables -/

namespace CopTri
open OMA.S_mo_104415

def regs (h : Heap) (r : Words) (x : ℕ) : Words
  | 0 => h.top
  | 1 => h.base
  | 2 => 0
  | 3 => 1
  | 4 => x
  | i + 5 => r i

@[simp] theorem regs_hi (h r x i) : regs h r x (i+5) = r i := rfl

theorem regs_up (h r x i v) :
    Function.update (regs h r x) (i+5) v = regs h (Function.update r i v) x := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 => simp [regs]
  | t+5 => simp [Function.update_apply]

theorem regs_tmp (h r x v) : Function.update (regs h r x) 4 v = regs h r v := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp [regs]

theorem regs_alloc (h : Heap) (r) :
    Function.update (regs h r 0) 0 (h.top+1) = regs h.alloc r 0 := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp [regs,Heap.alloc]

def Big (h : Heap) (m : ℕ) := (2*h.cap+2)^2 + 2*h.cap < m
theorem Big.lt {h m} (a : Big h m) : h.cap < m := by unfold Big at a; omega
theorem Big.pos {h m} (a : Big h m) : 0 < m := Nat.zero_lt_of_lt a.lt
theorem Big.after {h m g} (a : Big h m) (e : ExtH h g) : Big g m := by
  unfold Big at *
  rw [e.cap]
  exact a

def Flow (m : ℕ) (a : Code) (h : Heap) (r : Words) (g : Heap) (s : Words) (k : ℕ) :=
  Ex m a (regs h r 0) h.mem (regs g s 0) g.mem k

namespace Flow
variable {m : ℕ} {a b : Code} {h g f : Heap} {r s t : Words} {k l i j : ℕ}

theorem seq (x : Flow m a h r g s k) (y : Flow m b g s f t l) :
    Flow m (.seq a b) h r f t (k+l) := Ex.seq x y

theorem mono (x : Flow m a h r g s k) (u : k ≤ l) : Flow m a h r g s l := Ex.weaken x u

theorem yes (e : r i < r j) (x : Flow m a h r g s k) :
    Flow m (.branch (i+5) (j+5) a b) h r g s (k+2) := Ex.yes e x

theorem no (e : r j ≤ r i) (x : Flow m b h r g s k) :
    Flow m (.branch (i+5) (j+5) a b) h r g s (k+2) := Ex.no e x

theorem stop (e : r j ≤ r i) : Flow m (.loop (i+5) (j+5) a) h r h r 2 := Ex.stop e

theorem more (e : r i < r j) (x : Flow m a h r g s k)
    (y : Flow m (.loop (i+5) (j+5) a) g s f t l) :
    Flow m (.loop (i+5) (j+5) a) h r f t (k+2+l) := Ex.more e x y

theorem cn {v} (d : ℕ) (e : v < m) :
    Flow m (.cn (d+5) v) h r h (Function.update r d v) 1 := by
  unfold Flow
  rw [← regs_up]
  exact .cn e

theorem op {o v} (d : ℕ) (e : wordOp m o (r i) (r j) = v) :
    Flow m (.op o (d+5) (i+5) (j+5)) h r h (Function.update r d v) 1 := by
  unfold Flow
  rw [← regs_up]
  exact .op e

theorem cp (d : ℕ) (e : r i < m) :
    Flow m (.op .add (d+5) (i+5) 2) h r h (Function.update r d (r i)) 1 := by
  unfold Flow
  rw [← regs_up]
  exact .op (Nat.mod_eq_of_lt e)

theorem inc (e : r i + 1 < m) :
    Flow m (.op .add (i+5) (i+5) 3) h r h (Function.update r i (r i+1)) 1 := by
  unfold Flow
  rw [← regs_up]
  exact .op (Nat.mod_eq_of_lt e)

theorem rd (d i : ℕ) :
    Flow m (.rd (d+5) (i+5)) h r h (Function.update r d (h.mem (r i))) 1 := by
  unfold Flow
  rw [← regs_up]
  exact .rd

def take (d : ℕ) := Code.seq (.op .add (d+5) 0 2) (.op .add 0 0 3)
theorem alloc (d : ℕ) (e : h.top+1 < m) :
    Flow m (take d) h r h.alloc (Function.update r d h.top) 2 := by
  unfold Flow take
  refine Ex.seq (l := 1) (Ex.op (v := h.top) (Nat.mod_eq_of_lt (by change h.top < m; omega))) ?_
  rw [regs_up, ← regs_alloc]
  exact .op (Nat.mod_eq_of_lt e)

def addr (p j : ℕ) :=
  Code.seq (.op .add 4 (p+5) (j+5))
    (.seq (.op .mul 4 4 4) (.seq (.op .add 4 4 (p+5)) (.op .add 4 4 1)))

theorem calcAddr {p} (hm : Big h m) (ep : r p < h.cap) (ej : r j < h.cap) :
    Ex m (addr p j) (regs h r 0) h.mem (regs h r (h.base + zipN (r p) (r j))) h.mem 4 := by
  have sq := Nat.mul_self_le_mul_self (show r p + r j ≤ 2*h.cap+2 by omega)
  unfold Big at hm
  rw [pow_two] at hm
  have lt := h.lt
  unfold addr
  refine Ex.seq (l := 3) (Ex.op (v := r p + r j) (Nat.mod_eq_of_lt (by
    change r p + r j < m; omega))) ?_
  rw [regs_tmp]
  refine Ex.seq (l := 2) (Ex.op (v := (r p+r j)*(r p+r j)) (Nat.mod_eq_of_lt (by
    change (r p+r j)*(r p+r j) < m; omega))) ?_
  rw [regs_tmp]
  refine Ex.seq (l := 1) (Ex.op (v := zipN (r p) (r j)) (Nat.mod_eq_of_lt (by
    change zipN (r p) (r j) < m; unfold zipN; omega))) ?_
  rw [regs_tmp, ← regs_tmp h r (zipN _ _) (h.base + _)]
  apply Ex.op
  change (zipN (r p) (r j) + h.base) % m = _
  rw [Nat.mod_eq_of_lt (by unfold zipN; omega), Nat.add_comm]

def load (d p j : ℕ) :=
  Code.seq (addr p j) (.seq (.rd (d+5) 4) (.cn 4 0))

theorem get {p} (d : ℕ) (hm : Big h m) (ep : r p < h.cap) (ej : r j < h.cap) :
    Flow m (load d p j) h r h (Function.update r d (h.cell (r p) (r j))) 6 := by
  unfold Flow load
  apply Ex.seq (l := 2) (calcAddr hm ep ej)
  apply Ex.seq (l := 1) Ex.rd
  rw [regs_up, ← regs_tmp h _ (h.base + zipN _ _) 0]
  exact .cn hm.pos

def store (p j v : ℕ) :=
  Code.seq (addr p j) (.seq (.wr 4 (v+5)) (.cn 4 0))

theorem set {p} (v : ℕ) (hm : Big h m) (ep : r p < h.cap) (ej : r j < h.cap) (nz ht) :
    Flow m (store p j v) h r (h.put (r p) (r j) (r v) nz ht) r 6 := by
  unfold Flow store
  apply Ex.seq (l := 2) (calcAddr hm ep ej)
  apply Ex.seq (l := 1) Ex.wr
  have e : regs (h.put (r p) (r j) (r v) nz ht) r 0 = regs h r 0 := by
    funext x
    match x with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
  rw [e, ← regs_tmp h r (h.base + zipN _ _) 0]
  exact .cn hm.pos

theorem freeze (p : ℕ) (x : Flow m a h r g s k) : Flow m a h r (g.freeze p) s k := by
  have e : regs (g.freeze p) s 0 = regs g s 0 := by
    funext j
    match j with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
  unfold Flow
  rw [e]
  exact x

end Flow
end CopTri

/- Fast — Uniform code and polynomial storage bounds in a context of inputs -/
namespace CopTri
open OMA.S_mo_104415

def Keep (z : ℕ) (r s : Words) := ∀ i, i < z → s i = r i

theorem Keep.refl (z r) : Keep z r r := fun _ _ => rfl
theorem Keep.trans {z r s t} (a : Keep z r s) (b : Keep z s t) : Keep z r t :=
  fun i hi => (b i hi).trans (a i hi)
theorem Keep.down {z w r s} (a : Keep z r s) (l : w ≤ z) : Keep w r s :=
  fun i hi => a i (lt_of_lt_of_le hi l)
theorem Keep.upd {z r s d} (a : Keep z r s) (l : z ≤ d) (v) :
    Keep z r (Function.update s d v) :=
  fun i hi => (Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hi l)) _ _).trans (a i hi)

structure Ctx (I : Type) where
  L : I → ℕ
  two : ∀ i, 2 ≤ L i
  depth : ℕ
  holds : I → Heap → Words → Prop
  stable : ∀ {i h g r s}, holds i h r → ExtH h g → Keep depth r s → holds i g s

variable {I J D : Type} {E : Ctx I} {F : Ctx J} {G : Ctx D}
  {α β : Type} [Zero α] [Zero β] [Spec α] [Spec β] {k l : ℕ}

theorem Ctx.pos (E : Ctx I) (i : I) : 0 < E.L i := lt_of_lt_of_le (by decide) (E.two i)
theorem Ctx.pow (E : Ctx I) (i : I) (e : k ≤ l) : E.L i ^ k ≤ E.L i ^ l :=
  Nat.pow_le_pow_right (E.pos i) e
theorem Ctx.unit (E : Ctx I) (i : I) (k : ℕ) : 1 ≤ E.L i ^ k := Nat.pow_pos (E.pos i)
theorem Ctx.stay (E : Ctx I) {i h g r s z}
    (v : E.holds i h r) (a : ExtH h g) (b : Keep z r s) (hz : E.depth ≤ z) :
    E.holds i g s := E.stable v a (b.down hz)

structure SubC (E : Ctx I) (F : Ctx J) (f : J → I) : Prop where
  scale : ∀ j, E.L (f j) = F.L j
  dep : E.depth ≤ F.depth
  imp : ∀ j h r, F.holds j h r → E.holds (f j) h r

theorem SubC.refl (E : Ctx I) : SubC E E id :=
  ⟨fun _ => rfl, le_rfl, fun _ _ _ x => x⟩
theorem SubC.trans {f : J → I} {g : D → J} (u : SubC E F f) (v : SubC F G g) :
    SubC E G (fun d => f (g d)) :=
  ⟨fun d => (u.scale (g d)).trans (v.scale d),u.dep.trans v.dep,
    fun d h r x => u.imp _ h r (v.imp d h r x)⟩

def Ctx.reindex (E : Ctx I) (f : J → I) : Ctx J where
  L j := E.L (f j)
  two j := E.two (f j)
  depth := E.depth
  holds j := E.holds (f j)
  stable v a b := E.stable v a b

theorem Ctx.sub (E : Ctx I) (f : J → I) : SubC E (E.reindex f) f :=
  ⟨fun _ => rfl,le_rfl,fun _ _ _ v => v⟩

def Ctx.bind (E : Ctx I) (z : ℕ) (a : I → α) : Ctx I where
  L := E.L
  two := E.two
  depth := max E.depth (z+1)
  holds i h r := E.holds i h r ∧ read h (r z) (a i)
  stable := by
    rintro i h g r s ⟨v,e⟩ u b
    refine ⟨E.stable v u (b.down (le_max_left _ _)),?_⟩
    rw [b z (by omega)]
    exact Spec.mono u e

theorem Ctx.bsub (E : Ctx I) (z : ℕ) (a : I → α) : SubC E (E.bind z a) id :=
  ⟨fun _ => rfl,le_max_left _ _,fun _ _ _ v => v.1⟩

def Poly (E : Ctx I) (a : I → α) : Prop := ∃ k : ℕ, ∀ i, fit (a i) (E.L i ^ k)

theorem Poly.nat {a : I → ℕ} (h : Poly E a) : ∃ k : ℕ, ∀ i, a i < E.L i ^ k := h

theorem Poly.sub {a : I → α} {f : J → I} (h : Poly E a) (u : SubC E F f) :
    Poly F (fun j => a (f j)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun j => by rw [← u.scale]; exact hk _⟩

theorem Poly.le {a b : I → ℕ} (h : Poly E a) (u : ∀ i, b i ≤ a i) : Poly E b := by
  obtain ⟨k,hk⟩ := h.nat
  exact ⟨k,fun i => lt_of_le_of_lt (u i) (hk i)⟩

theorem Poly.cst (E : Ctx I) (v : ℕ) : Poly E (fun _ => v) :=
  ⟨v,fun i => (Nat.lt_two_pow_self (n := v)).trans_le (Nat.pow_le_pow_left (E.two i) v)⟩

theorem Poly.bd {a : I → ℕ} {k : ℕ} (h : ∀ i, a i ≤ E.L i ^ k) : Poly E a := by
  refine ⟨k+1,fun i => lt_of_le_of_lt (h i) ?_⟩
  rw [pow_succ]
  have p := E.unit i k
  have q := E.two i
  nlinarith

theorem Poly.add {a b : I → ℕ} (x : Poly E a) (y : Poly E b) :
    Poly E (fun i => a i + b i) := by
  obtain ⟨k,hk⟩ := x.nat
  obtain ⟨l,hl⟩ := y.nat
  refine ⟨max k l + 1, fun i => ?_⟩
  change _ + _ < _
  rw [pow_succ]
  have u := (hk i).trans_le (E.pow i (le_max_left k l))
  have v := (hl i).trans_le (E.pow i (le_max_right k l))
  have := Nat.mul_le_mul_left (E.L i ^ max k l) (E.two i)
  omega

theorem Poly.mul {a b : I → ℕ} (x : Poly E a) (y : Poly E b) :
    Poly E (fun i => a i * b i) := by
  obtain ⟨k,hk⟩ := x.nat
  obtain ⟨l,hl⟩ := y.nat
  refine ⟨k+l, fun i => ?_⟩
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (hk i) (hl i)

theorem Poly.pair {a : I → α} {b : I → β} (x : Poly E a) (y : Poly E b) :
    Poly E (fun i => (a i,b i)) := by
  obtain ⟨k,hk⟩ := x
  obtain ⟨l,hl⟩ := y
  exact ⟨max k l,fun i => ⟨Spec.up (hk i) (E.pow i (le_max_left _ _)),
    Spec.up (hl i) (E.pow i (le_max_right _ _))⟩⟩

def Result (m : ℕ) (p : Code) (h : Heap) (r : Words) (z t : ℕ) (a : α) :=
  ∃ g s, Flow m p h r g s t ∧ Grow h g t ∧ Keep z r s ∧ read g (s z) a

theorem Result.mono {m p h r z t u} {a : α} (x : Result m p h r z t a) (e : t ≤ u) :
    Result m p h r z u a := by
  obtain ⟨g,s,w,f,k,b⟩ := x
  exact ⟨g,s,w.mono e,f.mono e,k,b⟩

structure Fast (E : Ctx I) (k : ℕ) (a : I → α) : Prop where
  poly : Poly E a
  code : ∀ z, E.depth ≤ z → ∃ (p : Code) (t e : ℕ),
    ∀ (i : I) (h : Heap) (r : Words) (m : ℕ),
      E.holds i h r → Big h m → E.L i ^ e ≤ h.cap → h.top + t * E.L i ^ k ≤ h.cap →
        Result m p h r z (t * E.L i ^ k) (a i)

namespace Fast

variable {a : I → α} {f : J → I}
theorem relax (x : Fast E k a) (e : k ≤ l) : Fast E l a := by
  refine ⟨x.poly,fun z hz => ?_⟩
  obtain ⟨p,t,d,w⟩ := x.code z hz
  refine ⟨p,t,d,fun i h r m v b c u => ?_⟩
  have e' := Nat.mul_le_mul_left t (E.pow i e)
  exact (w i h r m v b c (by omega)).mono e'

theorem sub (x : Fast E k a) (u : SubC E F f) :
    Fast F k (fun j => a (f j)) := by
  refine ⟨x.poly.sub u,fun z hz => ?_⟩
  obtain ⟨p,t,d,w⟩ := x.code z (u.dep.trans hz)
  refine ⟨p,t,d,fun j h r m v b c e => ?_⟩
  rw [← u.scale j] at c e ⊢
  exact w _ h r m (u.imp j h r v) b c e

theorem cong {b : I → α} (x : Fast E k a) (e : ∀ i, a i = b i) : Fast E k b :=
  (funext e : a = b) ▸ x

theorem varReg (u : Poly E a) (j : ℕ) (_hj : j < E.depth)
    (v : ∀ i h r, E.holds i h r → read h (r j) (a i)) : Fast E 0 a := by
  refine ⟨u,fun z hz => ⟨.op .add (z+5) (j+5) 2,1,0,?_⟩⟩
  intro i h r m s b _ _
  have e := v i h r s
  exact ⟨h,_,Flow.cp z (lt_trans (Spec.small e) b.lt),.refl _ _,
    (Keep.refl z r).upd le_rfl _,by simpa using e⟩

theorem here (z : ℕ) (u : Poly E a) : Fast (E.bind z a) 0 a :=
  varReg (u.sub (E.bsub z a)) z (by simp [Ctx.bind]) (fun _ _ _ v => v.2)

theorem const (E : Ctx I) (n : ℕ) : Fast E 0 (fun _ => n) := by
  obtain ⟨e,he⟩ := (Poly.cst E n).nat
  refine ⟨Poly.cst E n,fun z _ => ⟨.cn (z+5) n,1,e,?_⟩⟩
  intro i h r m _ b c _
  have l := (he i).trans_le c
  exact ⟨h,_,Flow.cn z (l.trans b.lt),.refl _ _,(Keep.refl z r).upd le_rfl _,
    by rw [Function.update_self]; exact ⟨rfl,l⟩⟩

end Fast
end CopTri

/- Combi — Composition, register use, scalar operations and pairs -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

theorem capL {i : I} {c k l : ℕ} (h : E.L i ^ max k l ≤ c) : E.L i ^ k ≤ c :=
  (E.pow i (le_max_left k l)).trans h
theorem capR {i : I} {c k l : ℕ} (h : E.L i ^ max k l ≤ c) : E.L i ^ l ≤ c :=
  (E.pow i (le_max_right k l)).trans h

theorem plusT {t u v L k : ℕ} (h : 1 ≤ L ^ k) :
    t * L^k + u * L^k + v ≤ (t+u+v)*L^k := by
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left v h) _

namespace Fast
variable {a : I → α} {b : I → β} {c : I → γ}

theorem bind {a : I → α} {b : I → β} (x : Fast E k a)
    (body : ∀ {F : Ctx I}, SubC E F id → Fast F 0 a → Fast F k b) :
    Fast E k b := by
  refine ⟨(body (E.bsub 0 a) (here 0 x.poly)).poly,fun z hz => ?_⟩
  obtain ⟨p,t,e,hp⟩ := x.code z hz
  obtain ⟨q,u,d,hq⟩ := (body (E.bsub z a) (here z x.poly)).code (z+1)
    (by simp [Ctx.bind, show E.depth ≤ z+1 by omega])
  refine ⟨.seq (.seq p q) (.op .add (z+5) (z+1+5) 2),t+u+1,max e d,?_⟩
  intro i h r m v hm cap gas
  have ht := plusT (t := t) (u := u) (v := 1) (E.unit i k)
  obtain ⟨g,s,w,f,j,o⟩ := hp i h r m v hm (capL cap) (by omega)
  have gg := f.bound
  have hg := hm.after f.toExtH
  obtain ⟨g',s',w',f',j',o'⟩ := hq i g s m ⟨E.stay v f.toExtH j hz,o⟩ hg
    (f.cap.symm ▸ capR cap) (by change _ + _ * E.L i ^ k ≤ _; rw [f.cap]; omega)
  change Grow g g' (u * E.L i ^ k) at f'
  change Flow m q g s g' s' (u * E.L i ^ k) at w'
  have cp := Flow.cp (r := s') (i := z+1) (h := g') z
    (lt_trans (Spec.small o') (hg.after f'.toExtH).lt)
  refine ⟨g',_,((w.seq w').seq cp).mono ht, (f.trans f').mono (by omega),
    (j.trans (j'.down (by omega))).upd le_rfl _,?_⟩
  rw [Function.update_self]
  exact o'

theorem cache {a : I → α} {b : I → β} (x : Fast E l a) (e : l ≤ k)
    (body : ∀ {F : Ctx I}, SubC E F id → Fast F 0 a → Fast F k b) : Fast E k b :=
  (x.relax e).bind body

theorem binary (x : Fast E k a) (y : Fast E k b) (u : Poly E c)
    (p : ℕ → Code) (v d : ℕ)
    (op : ∀ i (h : Heap) (r : Words) (z m : ℕ), E.holds i h r →
      Big h m → E.L i ^ d ≤ h.cap → h.top + v ≤ h.cap →
      read h (r z) (a i) → read h (r (z+1)) (b i) → Result m (p z) h r z v (c i)) :
    Fast E k c := by
  refine ⟨u,fun z hz => ?_⟩
  obtain ⟨p₁,t,e,hp⟩ := x.code z hz
  obtain ⟨p₂,t',e',hq⟩ := y.code (z+1) (by omega)
  refine ⟨.seq (.seq p₁ p₂) (p z),t+t'+v,max (max e e') d,?_⟩
  intro i h r m hv hm cap gas
  have ht := plusT (t := t) (u := t') (v := v) (E.unit i k)
  obtain ⟨g,s,w,f,j,o⟩ := hp i h r m hv hm (capL (capL cap)) (by omega)
  have gg := f.bound
  have hg := hm.after f.toExtH
  obtain ⟨g',s',w',f',j',o'⟩ := hq i g s m (E.stay hv f.toExtH j hz) hg
    (by rw [f.cap]; exact capR (capL cap)) (by rw [f.cap]; omega)
  have gg' := f'.bound
  have j0 := j.trans (j'.down (show z ≤ z+1 by omega))
  have f0 := f.trans f'
  obtain ⟨g'',s'',w'',f'',j'',o''⟩ := op i g' s' z m (E.stay hv f0.toExtH j0 hz)
    (hm.after f0.toExtH) (by rw [f0.cap]; exact capR cap)
    (by rw [f0.cap]; omega) (by rw [j' z (by omega)]; exact Spec.mono f'.toExtH o) o'
  exact ⟨g'',s'',((w.seq w').seq w'').mono ht,(f0.trans f'').mono ht,j0.trans j'',o''⟩

theorem arith {a b c : I → ℕ} (x : Fast E k a) (y : Fast E k b) (u : Poly E c)
    (o : WordOp) (op : ∀ i m, a i < m → b i < m → c i < m →
      wordOp m o (a i) (b i) = c i) : Fast E k c := by
  obtain ⟨d,hd⟩ := u.nat
  apply binary x y u (fun z => .op o (z+5) (z+5) (z+1+5)) 1 d
  intro i h r z m _ hm cap _ hx hy
  have l := lt_of_lt_of_le (hd i) cap
  have e := op i m (hx.1 ▸ (hx.2.trans hm.lt)) (hy.1 ▸ (hy.2.trans hm.lt)) (l.trans hm.lt)
  rw [← hx.1,← hy.1] at e
  exact ⟨h,_,Flow.op z e,.refl _ _,(Keep.refl z r).upd le_rfl _,
    by rw [Function.update_self]; exact ⟨rfl,l⟩⟩

theorem add {a b : I → ℕ} (x : Fast E k a) (y : Fast E k b) :
    Fast E k (fun i => a i + b i) :=
  arith x y (x.poly.add y.poly) .add (fun _ _ _ _ h => Nat.mod_eq_of_lt h)

theorem mul {a b : I → ℕ} (x : Fast E k a) (y : Fast E k b) :
    Fast E k (fun i => a i * b i) :=
  arith x y (x.poly.mul y.poly) .mul (fun _ _ _ _ h => Nat.mod_eq_of_lt h)

theorem div {a b : I → ℕ} (x : Fast E k a) (y : Fast E k b) :
    Fast E k (fun i => a i / b i) :=
  arith x y (x.poly.le (fun _ => Nat.div_le_self _ _)) .div (fun _ _ _ _ _ => rfl)

theorem mod {a b : I → ℕ} (x : Fast E k a) (y : Fast E k b) :
    Fast E k (fun i => a i % b i) :=
  arith x y (x.poly.le (fun _ => Nat.mod_le _ _)) .rem (fun _ _ _ _ _ => rfl)

theorem minus {a b : I → ℕ} (x : Fast E k a) (y : Fast E k b)
    (e : ∀ i, b i ≤ a i) : Fast E k (fun i => a i - b i) := by
  apply arith x y (x.poly.le (fun _ => Nat.sub_le _ _)) .sub
  intro i m _ _ l
  have := e i
  change (a i + m - b i) % m = _
  rw [show a i + m - b i = a i - b i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt l]

theorem num (E : Ctx I) (k n : ℕ) : Fast E k (fun _ => n) := (const E n).relax (Nat.zero_le _)

theorem pow {a : I → ℕ} (x : Fast E k a) (d : ℕ) : Fast E k (fun i => a i ^ d) := by
  induction d with
  | zero => simpa using num E k 1
  | succ d ih => simpa only [pow_succ] using ih.mul x

theorem zip {a b : I → ℕ} (x : Fast E k a) (y : Fast E k b) :
    Fast E k (fun i => zipN (a i) (b i)) :=
  ((x.add y).mul (x.add y)).add x

theorem fetch {b : I → ℕ} (x : Fast E k a) (y : Fast E k b) (u : Poly E c)
    (e : ∀ i h z, read h z (a i) → read h (h.cell z (b i)) (c i)) : Fast E k c := by
  apply binary x y u (fun z => Flow.load z z (z+1)) 6 0
  intro i h r z m _ hm _ _ hx hy
  refine ⟨h,_,Flow.get z hm (Spec.small hx) (Spec.small hy),.refl _ _,
    (Keep.refl z r).upd le_rfl _,?_⟩
  rw [Function.update_self,hy.1]
  exact e i h _ hx

theorem get {a : I → ℕ → α} {b : I → ℕ} (x : Fast E k a) (y : Fast E k b) :
    Fast E k (fun i => a i (b i)) := by
  obtain ⟨d,hd⟩ := x.poly
  exact fetch x y ⟨d,fun i => hd i (b i)⟩ (fun _ _ _ u => u.2.2 _)

theorem fst {a : I → α × β} (x : Fast E k a) : Fast E k (fun i => (a i).1) := by
  obtain ⟨d,hd⟩ := x.poly
  exact fetch x (num E k 0) ⟨d,fun i => (hd i).1⟩ (fun _ _ _ u => u.2.2.1)

theorem snd {a : I → α × β} (x : Fast E k a) : Fast E k (fun i => (a i).2) := by
  obtain ⟨d,hd⟩ := x.poly
  exact fetch x (num E k 1) ⟨d,fun i => (hd i).2⟩ (fun _ _ _ u => u.2.2.2)

end Fast
end CopTri

/- Condition — Conditionals whose two branches may assume different input facts -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

theorem grow_frame {h g : Heap} {t : ℕ} (u : ExtH h g) (b : g.top ≤ h.top + t)
    (o : ∀ i, i < h.top → ∀ j, g.cell i j = h.cell i j)
    (m : ∀ i, i < h.top → (g.mark i ↔ h.mark i)) :
    Grow h g t := ⟨u,b,o,m⟩

namespace Fast

def pairCode (z : ℕ) :=
  Code.seq (.seq (Flow.take (z+2)) (.cn (z+3+5) 0))
    (.seq (Flow.store (z+2) (z+3) z) (.seq (.cn (z+3+5) 1)
      (.seq (Flow.store (z+2) (z+3) (z+1)) (.op .add (z+5) (z+2+5) 2))))

set_option maxHeartbeats 800000 in
theorem pair {a : I → α} {b : I → β} (x : Fast E k a) (y : Fast E k b) :
    Fast E k (fun i => (a i,b i)) := by
  apply binary x y (x.poly.pair y.poly) pairCode 17 0
  intro i h r z m _ hm _ gas hx hy
  let p := h.top
  have lp : p < h.cap := by unfold p; omega
  have lt : p < h.alloc.top := Nat.lt_succ_self p
  have nz : p ≠ 0 := ne_of_gt h.tp
  have nm : ¬ h.alloc.mark p := fun e => lt_irrefl _ e.1
  let r₁ := Function.update (Function.update r (z+2) p) (z+3) 0
  let r₂ := Function.update r₁ (z+3) 1
  have mlt := hm.lt
  have m1 : 1 < m := lt_of_lt_of_le (show 1 < h.cap from h.pos) mlt.le
  have w₁ : Flow m _ h r h.alloc r₁ 3 := (Flow.alloc (z+2)
    (r := r) (h := h) (m := m) (by omega)).seq (Flow.cn (z+3) hm.pos)
  let g := h.alloc.put p 0 (r z) nz lt
  have e₁ := h.alloc.putExt p 0 (r z) nz lt nm
  have b₁ := hm.after h.allocG.toExtH
  have e2 : r₁ (z+2) = p := by simp [r₁]
  have e3 : r₁ (z+3) = 0 := by simp [r₁]
  have e0 : r₁ z = r z := by simp [r₁]
  have w₂ : Flow m (Flow.store (z+2) (z+3) z) h.alloc r₁ g r₁ 6 := by
    have w := Flow.set z b₁ (by rw [e2]; exact lp : r₁ (z+2) < h.alloc.cap)
      (by rw [e3]; exact lt_of_lt_of_le (by decide) h.pos : r₁ (z+3) < h.alloc.cap)
      (by rw [e2]; exact nz) (by rw [e2]; exact lt)
    simpa only [e2,e3,e0] using w
  have w₃ : Flow m _ g r₁ g r₂ 1 := Flow.cn (z+3) m1
  let f := g.put p 1 (r (z+1)) nz lt
  have e₂ := g.putExt p 1 (r (z+1)) nz lt nm
  have b₂ := b₁.after e₁
  have q2 : r₂ (z+2) = p := by simp [r₂,e2]
  have q3 : r₂ (z+3) = 1 := by simp [r₂]
  have q1 : r₂ (z+1) = r (z+1) := by simp [r₂,r₁]
  have w₄ : Flow m (Flow.store (z+2) (z+3) (z+1)) g r₂ f r₂ 6 := by
    have w := Flow.set (z+1) b₂ (by rw [q2]; exact lp : r₂ (z+2) < g.cap)
      (by rw [q3]; exact h.pos : r₂ (z+3) < g.cap)
      (by rw [q2]; exact nz) (by rw [q2]; exact lt)
    simpa only [q2,q3,q1] using w
  have w₅ := Flow.cp (h := f) z (by rw [q2]; exact lp.trans mlt : r₂ (z+2) < m)
  have w := ((w₁.seq (w₂.seq (w₃.seq (w₄.seq w₅))))).freeze p
  have ex := ((h.allocG.toExtH.trans e₁).trans e₂).trans (f.freezeExt p)
  refine ⟨f.freeze p,_,w,?_,?_,?_⟩
  · apply grow_frame ex (by change h.top+1 ≤ _; omega)
    · intro u hu v
      change f.cell u v = _
      have ne : u ≠ p := ne_of_lt hu
      rw [g.put_cell p 1 (r (z+1)) nz lt u v, if_neg (by simp [ne]),
        h.alloc.put_cell p 0 (r z) nz lt u v, if_neg (by simp [ne])]
      rfl
    · intro u hu
      change (u = p ∨ u < h.top ∧ h.mark u) ↔ h.mark u
      exact or_iff_right (ne_of_lt hu) |>.trans (and_iff_right hu)
  · exact ((((Keep.refl z r).upd (by omega : z ≤ z+2) p).upd
      (by omega : z ≤ z+3) 0).upd (by omega : z ≤ z+3) 1).upd le_rfl _
  · rw [Function.update_self,q2]
    refine ⟨lp,⟨lt,Or.inr (Or.inl rfl)⟩,?_,?_⟩
    · have h0 : (f.freeze p).cell p 0 = r z := by
        change f.cell p 0 = _
        rw [g.put_cell p 1 (r (z+1)) nz lt p 0, if_neg (by simp),
          h.alloc.put_cell p 0 (r z) nz lt p 0, if_pos ⟨rfl,rfl⟩]
      rw [h0]
      exact Spec.mono ex hx
    · have h1 : (f.freeze p).cell p 1 = r (z+1) := by
        change f.cell p 1 = _
        rw [g.put_cell p 1 (r (z+1)) nz lt p 1, if_pos ⟨rfl,rfl⟩]
      rw [h1]
      exact Spec.mono ex hy

theorem split {a b : I → ℕ} {c : I → α} (x : Fast E k a) (y : Fast E k b)
    (yes : ∀ {J : Type} {F : Ctx J} {f : J → I}, SubC E F f →
      (∀ j, a (f j) < b (f j)) → Fast F k (fun j => c (f j)))
    (no : ∀ {J : Type} {F : Ctx J} {f : J → I}, SubC E F f →
      (∀ j, b (f j) ≤ a (f j)) → Fast F k (fun j => c (f j))) :
    Fast E k c := by
  let Y := {i : I // a i < b i}
  let N := {i : I // b i ≤ a i}
  have Yc := yes (E.sub (fun y : Y => y.val)) (fun j => j.2)
  have Nc := no (E.sub (fun y : N => y.val)) (fun j => j.2)
  constructor
  · obtain ⟨t,ht⟩ := Yc.poly
    obtain ⟨u,hu⟩ := Nc.poly
    refine ⟨max t u,fun i => ?_⟩
    rcases lt_or_ge (a i) (b i) with e | e
    · exact Spec.up (ht ⟨i,e⟩) (E.pow i (le_max_left _ _))
    · exact Spec.up (hu ⟨i,e⟩) (E.pow i (le_max_right _ _))
  intro z hz
  obtain ⟨p,t,d,hp⟩ := x.code z hz
  obtain ⟨q,u,e,hq⟩ := y.code (z+1) (by omega)
  obtain ⟨r₁,v,l,hr⟩ := Yc.code z hz
  obtain ⟨r₂,w,g,hs⟩ := Nc.code z hz
  refine ⟨.seq (.seq p q) (.branch (z+5) (z+1+5) r₁ r₂),t+u+(v+w)+2,
    max (max d e) (max l g),?_⟩
  intro i h r m hv hm cap gas
  have ht := plusT (t := t+u) (u := v+w) (v := 2) (E.unit i k)
  rw [Nat.add_mul, Nat.add_mul] at ht
  obtain ⟨h₁,s₁,w₁,f₁,j₁,o₁⟩ := hp i h r m hv hm (capL (capL cap)) (by omega)
  have gg := f₁.bound
  obtain ⟨h₂,s₂,w₂,f₂,j₂,o₂⟩ := hq i h₁ s₁ m (E.stay hv f₁.toExtH j₁ hz)
    (hm.after f₁.toExtH) (by rw [f₁.cap]; exact capR (capL cap)) (by rw [f₁.cap]; omega)
  have f := f₁.trans f₂
  have fg := f.bound
  have j := j₁.trans (j₂.down (show z ≤ z+1 by omega))
  have h0 := E.stay hv f.toExtH j hz
  have a0 := (j₂ z (by omega)).trans o₁.1
  have b0 := o₂.1
  rcases lt_or_ge (a i) (b i) with lt | le
  · obtain ⟨h₃,s₃,w₃,f₃,j₃,o₃⟩ := hr ⟨i,lt⟩ h₂ s₂ m h0 (hm.after f.toExtH)
      (by rw [f.cap]; exact capL (capR cap))
      (by rw [f.cap]; change _ + v * E.L i ^ k ≤ _; omega)
    change Flow m r₁ h₂ s₂ h₃ s₃ (v * E.L i ^ k) at w₃
    change Grow h₂ h₃ (v * E.L i ^ k) at f₃
    have e₀ : s₂ z < s₂ (z+1) := by rw [a0,b0]; exact lt
    exact ⟨h₃,s₃,((w₁.seq w₂).seq (Flow.yes e₀ w₃)).mono (by omega),
      (f.trans f₃).mono (by omega),j.trans j₃,o₃⟩
  · obtain ⟨h₃,s₃,w₃,f₃,j₃,o₃⟩ := hs ⟨i,le⟩ h₂ s₂ m h0 (hm.after f.toExtH)
      (by rw [f.cap]; exact capR (capR cap))
      (by rw [f.cap]; change _ + w * E.L i ^ k ≤ _; omega)
    change Flow m r₂ h₂ s₂ h₃ s₃ (w * E.L i ^ k) at w₃
    change Grow h₂ h₃ (w * E.L i ^ k) at f₃
    have e₀ : s₂ (z+1) ≤ s₂ z := by rw [a0,b0]; exact le
    exact ⟨h₃,s₃,((w₁.seq w₂).seq (Flow.no e₀ w₃)).mono (by omega),
      (f.trans f₃).mono (by omega),j.trans j₃,o₃⟩

end Fast
end CopTri

/- Scatter — One table stores the results by index and the last result by key -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

def ledger (n : ℕ) (key : ℕ → ℕ) (val : ℕ → α) : ℕ → ℕ → α
  | 0 => 0
  | i+1 => Function.update (Function.update (ledger n key val i) (n+key i) (val i)) i (val i)

def beforeKey (n : ℕ) (key : ℕ → ℕ) (val : ℕ → α) (i : ℕ) :=
  ledger n key val i (n+key i)

theorem ledger_fit {n t d : ℕ} {key : ℕ → ℕ} {val : ℕ → α} (hd : 0 < d)
    (u : ∀ j < t, fit (val j) d) (i : ℕ) : fit (ledger n key val t i) d := by
  induction t with
  | zero => exact Spec.fit0 hd
  | succ t ih =>
    rw [ledger, Function.update_apply, Function.update_apply]
    split
    · exact u t (Nat.lt_succ_self _)
    · split
      · exact u t (Nat.lt_succ_self _)
      · exact ih fun j l => u j (Nat.lt_succ_of_lt l)

omit [Spec α] in
theorem ledger_get {n t j : ℕ} {key : ℕ → ℕ} {val : ℕ → α} (hj : j < t) (ht : t ≤ n) :
    ledger n key val t j = val j := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [ledger, Function.update_apply]
    split
    · subst j; rfl
    · rw [Function.update_of_ne (by omega)]
      exact ih (by omega) (by omega)

structure Writing (h g : Heap) (t : ℕ) (a : ℕ → α) : Prop extends Grow h g t where
  live : h.top < g.top
  clear : ¬ g.mark h.top
  data : ∀ j, read g (g.cell h.top j) (a j)

namespace Writing
variable {h g f : Heap} {t u : ℕ} {a : ℕ → α}

theorem beginW (h : Heap) : Writing h h.alloc 2 (0 : ℕ → α) := by
  refine ⟨h.allocG.mono (by decide),Nat.lt_succ_self _,fun e => lt_irrefl _ e.1,?_⟩
  intro j
  have eq : h.alloc.cell h.top j = 0 := h.empty h.top j (Or.inl le_rfl)
  rw [eq]
  exact Spec.zero _

theorem next (w : Writing h g t a) (b : Grow g f u) : Writing h f (t+u) a := by
  refine ⟨w.toGrow.trans b,lt_of_lt_of_le w.live b.top,mt (b.marks _ w.live).mp w.clear,?_⟩
  intro j
  rw [b.old _ w.live]
  exact Spec.mono b.toExtH (w.data j)

theorem mono (w : Writing h g t a) (b : t ≤ u) : Writing h g u a :=
  ⟨w.toGrow.mono b,w.live,w.clear,w.data⟩

theorem put (w : Writing h g t a) (j v : ℕ) {b : α} (e : read g v b) :
    Writing h (g.put h.top j v (ne_of_gt h.tp) w.live) t (Function.update a j b) := by
  have ex := g.putExt h.top j v (ne_of_gt h.tp) w.live w.clear
  refine ⟨grow_frame (w.toExtH.trans ex) w.bound ?_ w.marks,w.live,w.clear,?_⟩
  · intro p hp i
    rw [Heap.put_cell,if_neg (by simp [ne_of_lt hp])]
    exact w.old p hp i
  · intro i
    rw [Heap.put_cell,Function.update_apply]
    by_cases hi : i = j
    · rw [if_pos hi,if_pos ⟨rfl,hi⟩]
      exact Spec.mono ex e
    · rw [if_neg hi,if_neg (by simp [hi])]
      exact Spec.mono ex (w.data i)

theorem finish (w : Writing h g t a) (lt : h.top < h.cap) :
    Grow h (g.freeze h.top) t ∧ read (g.freeze h.top) h.top a := by
  have ex := g.freezeExt h.top
  refine ⟨grow_frame (w.toExtH.trans ex) w.bound w.old ?_,?_,⟨w.live,Or.inr (Or.inl rfl)⟩,?_⟩
  · intro p hp
    exact (or_iff_right (ne_of_lt hp)).trans (w.marks p hp)
  · rw [ex.cap,w.cap]
    exact lt
  · exact fun j => Spec.mono ex (w.data j)

end Writing

theorem loopFlow {m i j n t : ℕ} {a : Code} (P : ℕ → Heap → Words → Prop)
    (test : ∀ z h r, P z h r → r i = z ∧ r j = n)
    (body : ∀ z < n, ∀ h r, P z h r →
      ∃ g s, Flow m a h r g s t ∧ P (z+1) g s)
    {h r} (start : P 0 h r) :
    ∃ g s, Flow m (.loop (i+5) (j+5) a) h r g s (n*(t+2)+2) ∧ P n g s := by
  suffices ∀ b z, z + b = n → ∀ h r, P z h r →
      ∃ g s, Flow m (.loop (i+5) (j+5) a) h r g s (b*(t+2)+2) ∧ P n g s from
    this n 0 (by omega) h r start
  intro b
  induction b with
  | zero =>
    intro z hz h r u
    obtain ⟨e,f⟩ := test z h r u
    subst n
    exact ⟨h,r,(Flow.stop (i := i) (j := j) (r := r) (by omega)).mono (by omega),u⟩
  | succ b ih =>
    intro z hz h r u
    obtain ⟨e,f⟩ := test z h r u
    obtain ⟨g,s,w,v⟩ := body z (by omega) h r u
    obtain ⟨d,x,l,o⟩ := ih (z+1) (by omega) g s v
    exact ⟨d,x,(Flow.more (i := i) (j := j) (by omega) w l).mono
      (by rw [Nat.succ_mul]; omega),o⟩

def writeBoth (z : ℕ) :=
  Code.seq (Flow.store z (z+3) (z+5))
    (.seq (Flow.store z (z+2) (z+5)) (.op .add (z+2+5) (z+2+5) 3))

set_option maxHeartbeats 600000 in
theorem writeBoth_ok {h g : Heap} {r : Words} {m t z : ℕ} {a : ℕ → α} {b : α}
    (w : Writing h g t a) (hm : Big g m) (hp : r z = h.top) (lt : h.top < h.cap)
    (hi : r (z+2) < g.cap) (hj : r (z+3) < g.cap) (v : read g (r (z+5)) b) :
    ∃ f, Flow m (writeBoth z) g r f (Function.update r (z+2) (r (z+2)+1)) 13 ∧
      Writing h f t (Function.update (Function.update a (r (z+3)) b) (r (z+2)) b) := by
  have lp : r z < g.cap := by rw [hp,w.cap]; exact lt
  have nz : r z ≠ 0 := by rw [hp]; exact ne_of_gt h.tp
  have tp : r z < g.top := by rw [hp]; exact w.live
  let f := g.put (r z) (r (z+3)) (r (z+5)) nz tp
  have e : ExtH g f := g.putExt _ _ _ nz tp (by rw [hp]; exact w.clear)
  have x : Writing h f t (Function.update a (r (z+3)) b) := by
    unfold f
    have hp' := w.put (r (z+3)) (r (z+5)) v
    simpa only [hp] using hp'
  have q := Flow.set (z+5) hm lp hj nz tp
  have q' := Flow.set (z+5) (hm.after e) lp hi nz tp
  have fin := Flow.inc (r := r) (i := z+2) (m := m) (h := f.put (r z) (r (z+2)) (r (z+5)) nz tp)
    (lt_of_le_of_lt hi hm.lt)
  refine ⟨_,q.seq (q'.seq fin),?_⟩
  simpa only [hp] using x.put (r (z+2)) (r (z+5)) (Spec.mono e v)

end CopTri

/- Iter — The RAM loop that fills the table and leaves previous tables unchanged -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

def iterCode (z : ℕ) (p q : Code) :=
  Code.seq (.seq (Flow.take z) (.cn (z+2+5) 0))
    (.loop (z+2+5) (z+1+5)
      (.seq (.seq (.seq p (Flow.load (z+4) z (z+3))) q) (writeBoth z)))

set_option maxHeartbeats 2000000 in
theorem runIter {n : ℕ} {key : ℕ → ℕ} {val : ℕ → α} {z m x y : ℕ}
    {p q : Code} {h : Heap} {r : Words} (hm : Big h m) (hn : r (z+1) = n)
    (ln : n < h.cap)
    (gas : h.top + (3+n*(x+6+y+13+2)+2) ≤ h.cap)
    (goK : ∀ b < n, ∀ g s, ExtH h g → Keep z r s → s (z+2) = b →
      g.top + x ≤ g.cap → Result m p g s (z+3) x (n+key b))
    (goV : ∀ b < n, ∀ g s, ExtH h g → Keep z r s → s (z+2) = b →
      read g (s (z+4)) (beforeKey n key val b) →
      g.top + y ≤ g.cap → Result m q g s (z+5) y (val b)) :
    Result m (iterCode z p q) h r z (3+n*(x+6+y+13+2)+2) (ledger n key val n) := by
  let t := x+6+y+13+2
  let P (b : ℕ) (g : Heap) (s : Words) :=
    Writing h g (3+b*t) (ledger n key val b) ∧ Keep z r s ∧
    s z = h.top ∧ s (z+1) = n ∧ s (z+2) = b
  have lt : h.top < h.cap := by omega
  have init : P 0 h.alloc (Function.update (Function.update r z h.top) (z+2) 0) := by
    refine ⟨(Writing.beginW h).mono (by omega),((Keep.refl z r).upd le_rfl _).upd (by omega) _,
      by simp,by simpa using hn,by simp⟩
  let body := Code.seq (.seq (.seq p (Flow.load (z+4) z (z+3))) q) (writeBoth z)
  have stepW : ∀ b < n, ∀ g s, P b g s →
      ∃ f u, Flow m body g s f u (x+6+y+13) ∧ P (b+1) f u := by
    rintro b hb g s ⟨w,j,e0,e1,e2⟩
    have bd : h.top+(3+b*t)+t ≤ h.cap := by
      have := Nat.mul_le_mul_right t (show b+1 ≤ n from hb)
      rw [Nat.succ_mul] at this
      change h.top + (3+n*t+2) ≤ _ at gas
      omega
    have gt := w.bound
    obtain ⟨d,u,wk,fk,jk,ok⟩ := goK b hb g s w.toExtH j e2
      (by rw [w.cap]; unfold t at *; omega)
    have dw := w.next fk
    have d0 : u z = h.top := (jk z (by omega)).trans e0
    have d1 := (jk (z+1) (by omega)).trans e1
    have d2 := (jk (z+2) (by omega)).trans e2
    have d3 := ok.1
    have ld : u z < d.cap := by rw [d0,dw.cap]; exact lt
    have wl := Flow.get (z+4) (hm.after dw.toExtH) ld ok.2
    let u' := Function.update u (z+4) (d.cell (u z) (u (z+3)))
    have pr : read d (u' (z+4)) (beforeKey n key val b) := by
      unfold u'
      rw [Function.update_self,d0,d3]
      exact dw.data _
    have jd := (j.trans (jk.down (by omega))).upd
      (by omega : z ≤ z+4) (d.cell (u z) (u (z+3)))
    have dt := dw.bound
    obtain ⟨f,v,wv,fv,jv,ov⟩ := goV b hb d u' dw.toExtH jd
      (by simp [u',d2]) pr (by rw [dw.cap]; unfold t at *; omega)
    have fw := dw.next fv
    have f0 : v z = h.top := by rw [jv z (by omega)]; simp [u',d0]
    have f1 : v (z+1) = n := by rw [jv (z+1) (by omega)]; simp [u',d1]
    have f2 : v (z+2) = b := by rw [jv (z+2) (by omega)]; simp [u',d2]
    have f3 : v (z+3) = n+key b := by rw [jv (z+3) (by omega)]; simp [u',d3]
    obtain ⟨o,mv,ww⟩ := writeBoth_ok fw (hm.after fw.toExtH) f0 lt
      (by rw [f2,fw.cap]; omega) (by rw [f3,fw.cap,← dw.cap,← d3]; exact ok.2) ov
    rw [f2,f3] at ww
    refine ⟨o,_,((wk.seq wl).seq wv).seq mv,ww.mono ?_,
      (jd.trans (jv.down (by omega))).upd (by omega) _,?_,?_,?_⟩
    · rw [Nat.succ_mul]; unfold t; omega
    · simpa using f0
    · simpa using f1
    · simp [f2]
  obtain ⟨g,s,run,w,j,hz,_⟩ := loopFlow (i := z+2) (j := z+1) (n := n) P
    (fun _ _ _ v => ⟨v.2.2.2.2,v.2.2.2.1⟩) stepW init
  have en := w.finish lt
  have mlt := hm.lt
  have pre := (Flow.alloc (r := r) (h := h) (m := m) z (by omega)).seq (Flow.cn (z+2) hm.pos)
  refine ⟨g.freeze h.top,s,((pre.seq run).freeze h.top).mono (by omega),
    en.1.mono (by unfold t; omega),j,?_⟩
  rw [hz]
  exact en.2

def RPoly (E : Ctx I) (n : I → ℕ) (a : I → ℕ → α) :=
  ∃ d : ℕ, ∀ i, ∀ b < n i, fit (a i b) (E.L i ^ d)

def Each (E : Ctx I) (k : ℕ) (n : I → ℕ) (a : I → ℕ → α) :=
  ∀ {J : Type} {F : Ctx J} {f : J → I} {b : J → ℕ}, SubC E F f →
    Fast F 0 b → (∀ j, b j < n (f j)) → Fast F k (fun j => a (f j) (b j))

abbrev Span (n : I → ℕ) := Σ i : I, Fin (n i)

def Ctx.atIdx (E : Ctx I) (n : I → ℕ) (z : ℕ) :=
  (E.reindex (fun s : Span n => s.1)).bind z (fun s => s.2.val)

theorem Ctx.idxSub (E : Ctx I) (n : I → ℕ) (z : ℕ) :
    SubC E (E.atIdx n z) (fun s : Span n => s.1) :=
  (E.sub _).trans ((E.reindex (fun s : Span n => s.1)).bsub z (fun s => s.2.val))

theorem idxFast {n : I → ℕ} (u : Poly E n) (z : ℕ) :
    Fast (E.atIdx n z) 0 (fun s : Span n => s.2.val) :=
  Fast.here z ((u.sub (E.sub (fun s : Span n => s.1))).le (fun s => s.2.isLt.le))

theorem Each.poly {n : I → ℕ} {a : I → ℕ → α} (x : Each E k n a)
    (u : Poly E n) : RPoly E n a := by
  obtain ⟨d,hd⟩ := (x (E.idxSub n 0) (idxFast u 0) (fun s => s.2.isLt)).poly
  exact ⟨d,fun i b hb => hd ⟨i,⟨b,hb⟩⟩⟩

theorem RPoly.le {n : I → ℕ} {a b : I → ℕ → ℕ} (u : RPoly E n a)
    (v : ∀ i, ∀ j < n i, b i j ≤ a i j) : RPoly E n b := by
  obtain ⟨d,hd⟩ := u
  exact ⟨d,fun i j e => lt_of_le_of_lt (v i j e) (hd i j e)⟩

theorem RPoly.get {n : I → ℕ} {a : I → ℕ → α} (u : RPoly E n a)
    {f : J → I} {b : J → ℕ} (r : SubC E F f) (s : ∀ j, b j < n (f j)) :
    Poly F (fun j => a (f j) (b j)) := by
  obtain ⟨d,hd⟩ := u
  exact ⟨d,fun j => by rw [← r.scale]; exact hd _ _ (s j)⟩

end CopTri

/- Ledger — From the loop to tabulation and reuse of computed values -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

theorem total_bound {k l L n : ℕ} (t x y : ℕ) (hL : 0 < L) (hn : n ≤ L^l) :
    t*L^0 + (3+n*(x*L^k+6+y*L^k+13+2)+2) ≤ (t+x+y+26)*L^(l+k) := by
  rw [pow_zero,mul_one,pow_add]
  have a : 1 ≤ L^k := Nat.pow_pos hL
  have b : 1 ≤ L^l * L^k := Nat.mul_pos (Nat.pow_pos hL) a
  have c : x*L^k+6+y*L^k+13+2 ≤ (x+y+21)*L^k := by
    rw [Nat.add_mul,Nat.add_mul]; omega
  have d := Nat.mul_le_mul hn c
  rw [show L^l*((x+y+21)*L^k) = (x+y+21)*(L^l*L^k) by ring] at d
  have f := Nat.mul_le_mul_left (t+5) b
  rw [show t+x+y+26 = (t+5)+(x+y+21) by omega, Nat.add_mul]
  omega

theorem Fast.ledgerC {n : I → ℕ} {key : I → ℕ → ℕ} {val : I → ℕ → α}
    (hn : Fast E 0 n) (bn : ∀ i, n i ≤ E.L i ^ l)
    (hk : Each E k n key) (hv : RPoly E n val)
    (stepV : ∀ {J : Type} {F : Ctx J} {f : J → I} {b : J → ℕ}, SubC E F f →
      Fast F 0 b → (∀ j, b j < n (f j)) →
      Fast F 0 (fun j => beforeKey (n (f j)) (key (f j)) (val (f j)) (b j)) →
      Fast F k (fun j => val (f j) (b j))) :
    Fast E (l+k) (fun i => ledger (n i) (key i) (val i) (n i)) := by
  obtain ⟨d,hd⟩ := hv
  constructor
  · exact ⟨d,fun i j => ledger_fit (E.unit i d) (hd i) j⟩
  intro z hz
  let S := E.atIdx n (z+2)
  have u : SubC E S (fun a : Span n => a.1) := E.idxSub n (z+2)
  have hidx := idxFast hn.poly (z+2)
  have kf := ((hn.sub u).relax (Nat.zero_le k)).add (hk u hidx (fun a => a.2.isLt))
  let prev := fun a : Span n => beforeKey (n a.1) (key a.1) (val a.1) a.2.val
  have prevP : Poly S prev := by
    refine ⟨d,fun a => ?_⟩
    exact ledger_fit (E.unit a.1 d) (fun j hj => hd a.1 j (hj.trans a.2.isLt)) _
  have inV := S.bsub (z+4) prev
  have vf := stepV (u.trans inV) (hidx.sub inV) (fun a => a.2.isLt) (Fast.here (z+4) prevP)
  obtain ⟨p₀,t,e₀,h₀⟩ := hn.code (z+1) (by omega)
  obtain ⟨p,x,e₁,h₁⟩ := kf.code (z+3) (by
    change max E.depth (z+2+1) ≤ z+3; omega)
  obtain ⟨q,y,e₂,h₂⟩ := vf.code (z+5) (by
    change max (max E.depth (z+2+1)) (z+4+1) ≤ z+5; omega)
  refine ⟨.seq p₀ (iterCode z p q),t+x+y+26,max e₀ (max e₁ e₂),?_⟩
  intro i h r m v hm cap gas
  have tb := total_bound (k := k) t x y (E.pos i) (bn i)
  obtain ⟨g,s,w₀,f₀,j₀,o₀⟩ := h₀ i h r m v hm (capL cap) (by omega)
  have gg := f₀.bound
  have vg := E.stay v f₀.toExtH j₀ (by omega)
  have run : Result m (iterCode z p q) g s z
      (3+n i*(x*E.L i^k+6+y*E.L i^k+13+2)+2)
      (ledger (n i) (key i) (val i) (n i)) := by
    refine runIter (hm.after f₀.toExtH) o₀.1 (by rw [← o₀.1]; exact o₀.2)
      (by rw [f₀.cap]; omega) ?_ ?_
    · intro b hb g' s' e j idx room
      have lt : b < g'.cap := by rw [e.cap]; exact hb.trans (o₀.1 ▸ o₀.2)
      exact h₁ ⟨i,⟨b,hb⟩⟩ g' s' m ⟨E.stay vg e j hz,idx,idx.symm ▸ lt⟩
        (hm.after (f₀.toExtH.trans e)) (by rw [e.cap,f₀.cap]; exact capL (capR cap)) room
    · intro b hb g' s' e j idx rd room
      have lt : b < g'.cap := by rw [e.cap]; exact hb.trans (o₀.1 ▸ o₀.2)
      exact h₂ ⟨i,⟨b,hb⟩⟩ g' s' m ⟨⟨E.stay vg e j hz,idx,idx.symm ▸ lt⟩,rd⟩
        (hm.after (f₀.toExtH.trans e)) (by rw [e.cap,f₀.cap]; exact capR (capR cap)) room
  obtain ⟨g',s',w',f',j',o'⟩ := run
  exact ⟨g',s',(w₀.seq w').mono tb,(f₀.trans f').mono tb,
    (j₀.down (by omega)).trans j',o'⟩

theorem Fast.tab {n : I → ℕ} {a : I → ℕ → α}
    (hn : Fast E 0 n) (bn : ∀ i, n i ≤ E.L i ^ l)
    (ha : Each E k n a) :
    Fast E (l+k) (fun i => ledger (n i) (fun _ => 0) (a i) (n i)) :=
  hn.ledgerC bn (fun _ _ _ => Fast.num _ k 0) (ha.poly hn.poly)
    (fun r j b _ => ha r j b)

def clip (n : ℕ) (a : ℕ → α) (j : ℕ) := if j < n then a j else 0

theorem Fast.memo {n : I → ℕ} {a : I → ℕ → α} {b : I → β}
    (hn : Fast E 0 n) (bn : ∀ i, n i ≤ E.L i ^ l) (ha : Each E k n a)
    {t : ℕ} (u : l+k ≤ t)
    (body : ∀ {F : Ctx I}, SubC E F id → Each F 0 n a → Fast F t b) :
    Fast E t b := by
  apply (hn.tab bn ha).cache u
  intro F v hf
  apply body v
  intro J G f j w hj hlt
  exact ((hf.sub w).get hj).cong (fun i => ledger_get (hlt i) le_rfl)

theorem Each.sub {n : I → ℕ} {a : I → ℕ → α} {f : J → I}
    (ha : Each E k n a) (v : SubC E F f) :
    Each F k (fun i => n (f i)) (fun i => a (f i)) :=
  fun w hj hlt => ha (v.trans w) hj hlt

theorem Each.use {n : I → ℕ} {a : I → ℕ → α} {j : I → ℕ}
    (ha : Each E k n a) (hj : Fast E 0 j) (hlt : ∀ i, j i < n i) :
    Fast E k (fun i => a i (j i)) := ha (.refl _) hj hlt

theorem Each.relax {n : I → ℕ} {a : I → ℕ → α} (ha : Each E k n a) (u : k ≤ l) :
    Each E l n a := fun v hj hlt => (ha v hj hlt).relax u

end CopTri

/- Recurrence — Iteration using the previous value, including sums and products -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

namespace Fast

theorem zero (E : Ctx I) (k : ℕ) : Fast E k (fun _ => (0 : α)) := by
  refine ⟨⟨0,fun i => Spec.fit0 (E.unit i 0)⟩,fun z _ => ⟨.cn (z+5) 0,1,0,?_⟩⟩
  intro i h r m _ hm _ _
  apply Result.mono (u := 1 * E.L i^k) (t := 1) _ (by simpa using E.unit i k)
  exact ⟨h,_,Flow.cn z hm.pos,.refl _ _,(Keep.refl z r).upd le_rfl _,
    by rw [Function.update_self]; exact Spec.zero _⟩

theorem iteLT {x y : I → ℕ} {a b : I → α} (hx : Fast E k x) (hy : Fast E k y)
    (ha : Fast E k a) (hb : Fast E k b) :
    Fast E k (fun i => if x i < y i then a i else b i) := by
  apply hx.split hy
  · intro J F f u e
    exact (ha.sub u).cong fun j => (if_pos (e j)).symm
  · intro J F f u e
    exact (hb.sub u).cong fun j => (if_neg (not_lt.mpr (e j))).symm

theorem iteEQ {x y : I → ℕ} {a b : I → α} (hx : Fast E k x) (hy : Fast E k y)
    (ha : Fast E k a) (hb : Fast E k b) :
    Fast E k (fun i => if x i = y i then a i else b i) := by
  refine (hx.iteLT hy hb (hy.iteLT hx hb ha)).cong ?_
  intro i
  rcases lt_trichotomy (x i) (y i) with e | e | e
  · simp [e,ne_of_lt e]
  · simp [e]
  · simp [not_lt.mpr e.le,e,ne_of_gt e]

theorem minN {x y : I → ℕ} (hx : Fast E k x) (hy : Fast E k y) :
    Fast E k (fun i => min (x i) (y i)) := by
  refine (hx.iteLT hy hx hy).cong ?_
  intro i; split <;> omega

theorem maxN {x y : I → ℕ} (hx : Fast E k x) (hy : Fast E k y) :
    Fast E k (fun i => max (x i) (y i)) := by
  refine (hx.iteLT hy hy hx).cong ?_
  intro i; split <;> omega

theorem tsub {x y : I → ℕ} (hx : Fast E k x) (hy : Fast E k y) :
    Fast E k (fun i => x i - y i) := by
  refine (hx.minus (hx.minN hy) (fun i => min_le_left _ _)).cong ?_
  intro i; omega

theorem guardLT {x y : I → ℕ} {a : I → α} (hx : Fast E k x) (hy : Fast E k y)
    (ha : ∀ {J : Type} {F : Ctx J} {f : J → I}, SubC E F f →
      (∀ j, x (f j) < y (f j)) → Fast F k (fun j => a (f j))) :
    Fast E k (fun i => if x i < y i then a i else 0) := by
  apply hx.split hy
  · intro J F f u e
    exact (ha u e).cong fun j => (if_pos (e j)).symm
  · intro J F f u e
    exact (zero F k).cong fun j => (if_neg (not_lt.mpr (e j))).symm

theorem clipGet {n j : I → ℕ} {a : I → ℕ → α} (hn : Fast E 0 n) (hj : Fast E 0 j)
    (ha : Each E k n a) : Fast E k (fun i => clip (n i) (a i) (j i)) :=
  (hj.relax (Nat.zero_le _)).guardLT (hn.relax (Nat.zero_le _))
    (fun u e => ha u (hj.sub u) e)

end Fast

omit [Spec α] in
theorem prev_const {n i : ℕ} {v : ℕ → α} (lt : i < n) (hi : 0 < i) :
    beforeKey n (fun _ => 0) (fun j => v (j+1)) i = v i := by
  cases i with
  | zero => omega
  | succ i =>
    unfold beforeKey
    rw [ledger,Function.update_of_ne (by omega),Function.update_self]

theorem Fast.scan {n : I → ℕ} {a : I → ℕ → α} (hn : Fast E 0 n)
    (bn : ∀ i, n i ≤ E.L i ^ l) (ha : RPoly E n (fun i j => a i (j+1)))
    (init : Fast E k (fun i => a i 0))
    (body : ∀ {J : Type} {F : Ctx J} {f : J → I} {b : J → ℕ}, SubC E F f →
      Fast F 0 b → (∀ j, b j < n (f j)) → Fast F 0 (fun j => a (f j) (b j)) →
      Fast F k (fun j => a (f j) (b j+1))) :
    Fast E (l+k) (fun i => ledger (n i) (fun _ => 0) (fun j => a i (j+1)) (n i)) := by
  apply hn.ledgerC bn (fun _ _ _ => Fast.num _ k 0) ha
  intro J F f b u hj hlt hprev
  have h : Fast F k (fun j => a (f j) (b j)) := by
    apply (Fast.num F k 0).split (hj.relax (Nat.zero_le _))
    · intro D G g v e
      exact ((hprev.sub v).relax (Nat.zero_le k)).cong fun i => prev_const (hlt _) (e i)
    · intro D G g v e
      exact ((init.sub u).sub v).cong fun i => by rw [Nat.eq_zero_of_le_zero (e i)]
  apply h.bind
  intro G w hv
  exact body (u.trans w) (hj.sub w) hlt hv

theorem Fast.recur {n : I → ℕ} {a : I → ℕ → α} (hn : Fast E 0 n)
    (bn : ∀ i, n i ≤ E.L i ^ l) (ha : RPoly E n (fun i j => a i (j+1)))
    (init : Fast E k (fun i => a i 0))
    (body : ∀ {J : Type} {F : Ctx J} {f : J → I} {b : J → ℕ}, SubC E F f →
      Fast F 0 b → (∀ j, b j < n (f j)) → Fast F 0 (fun j => a (f j) (b j)) →
      Fast F k (fun j => a (f j) (b j+1))) :
    Fast E (l+k) (fun i => a i (n i)) := by
  have sc := hn.scan (a := a) bn ha init body
  apply (Fast.num E (l+k) 0).split (hn.relax (Nat.zero_le _))
  · intro J F f u e
    have idx := ((hn.sub u).tsub (Fast.const F 1)).relax (Nat.zero_le (l+k))
    refine ((sc.sub u).get idx).cong ?_
    intro j
    have := e j
    rw [ledger_get (by omega) le_rfl, Nat.sub_add_cancel (by omega)]
  · intro J F f u e
    exact ((init.sub u).relax (by omega : k ≤ l+k)).cong fun j =>
      by rw [Nat.eq_zero_of_le_zero (e j)]

end CopTri

/- ModRing — Arithmetic modulo R+1 with a natural number representing each residue -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset
abbrev ZR (r : ℕ) := ZMod (r+1)

structure ZF (E : Ctx I) (k : ℕ) (R : I → ℕ) (a : ∀ i, ZR (R i)) : Prop where
  base : Fast E 0 R
  val : Fast E k (fun i => (a i).val)

variable {R : I → ℕ} {a b : ∀ i, ZR (R i)}
namespace ZF
theorem sub {f : J → I} (h : ZF E k R a) (u : SubC E F f) :
    ZF F k (fun j => R (f j)) (fun j => a (f j)) := ⟨h.base.sub u,h.val.sub u⟩
theorem relax (h : ZF E k R a) (e : k ≤ l) : ZF E l R a := ⟨h.base,h.val.relax e⟩
theorem cong (h : ZF E k R a) (e : ∀ i, a i = b i) : ZF E k R b := (funext e : a=b) ▸ h
theorem nat {x : I → ℕ} (h : Fast E 0 R) (hx : Fast E k x) :
    ZF E k R (fun i => ↑(x i)) :=
  ⟨h,(hx.mod ((h.add (Fast.const _ 1)).relax (Nat.zero_le _))).cong
    (fun _ => (ZMod.val_natCast _ _).symm)⟩
theorem zero (h : Fast E 0 R) (k : ℕ) : ZF E k R (fun _ => 0) :=
  ⟨h, (Fast.num E k 0).cong (fun _ => ZMod.val_zero.symm)⟩
theorem one (h : Fast E 0 R) (k : ℕ) : ZF E k R (fun _ => 1) :=
  (nat h (Fast.num E k 1)).cong (fun _ => Nat.cast_one)
theorem minusOne (h : Fast E 0 R) (k : ℕ) : ZF E k R (fun _ => -1) := by
  apply (nat h (h.relax (Nat.zero_le k))).cong
  intro i
  rw [eq_neg_iff_add_eq_zero,← Nat.cast_succ,ZMod.natCast_self]
theorem add (x : ZF E k R a) (y : ZF E k R b) : ZF E k R (fun i => a i + b i) :=
  ⟨x.base,((x.val.add y.val).mod ((x.base.add (Fast.const _ 1)).relax (Nat.zero_le _))).cong
    (fun _ => (ZMod.val_add _ _).symm)⟩
theorem mul (x : ZF E k R a) (y : ZF E k R b) : ZF E k R (fun i => a i * b i) :=
  ⟨x.base,((x.val.mul y.val).mod ((x.base.add (Fast.const _ 1)).relax (Nat.zero_le _))).cong
    (fun _ => (ZMod.val_mul _ _).symm)⟩
theorem neg (x : ZF E k R a) : ZF E k R (fun i => - a i) :=
  ((minusOne x.base k).mul x).cong (fun _ => neg_one_mul _)

theorem iteLT {u v : I → ℕ} (hu : Fast E k u) (hv : Fast E k v)
    (x : ZF E k R a) (y : ZF E k R b) :
    ZF E k R (fun i => if u i < v i then a i else b i) :=
  ⟨x.base,(hu.iteLT hv x.val y.val).cong (fun i => by split <;> rfl)⟩
theorem iteEQ {u v : I → ℕ} (hu : Fast E k u) (hv : Fast E k v)
    (x : ZF E k R a) (y : ZF E k R b) :
    ZF E k R (fun i => if u i = v i then a i else b i) :=
  ⟨x.base,(hu.iteEQ hv x.val y.val).cong (fun i => by split <;> rfl)⟩

theorem pow {u : I → ℕ} (x : ZF E k R a) (hu : Fast E 0 u)
    (bu : ∀ i, u i ≤ E.L i ^ l) :
    ZF E (l+k) R (fun i => a i ^ u i) := by
  refine ⟨x.base,?_⟩
  apply hu.recur (a := fun i j => (a i ^ j).val) bu
  · obtain ⟨d,hd⟩ := x.base.poly.nat
    exact ⟨d,fun i j _ => lt_of_le_of_lt (Nat.le_of_lt_succ (ZMod.val_lt _)) (hd i)⟩
  · simpa using (one x.base k).val
  · intro J F f b v _ _ w
    have r : ZF F 0 (fun j => R (f j)) (fun j => a (f j) ^ b j) := ⟨x.base.sub v,w⟩
    exact ((r.relax (Nat.zero_le k)).mul (x.sub v)).val.cong (fun _ => by rw [pow_succ])

end ZF

def ZE (E : Ctx I) (k : ℕ) (R n : I → ℕ) (v : ∀ i, ℕ → ZR (R i)) :=
  ∀ {J : Type} {F : Ctx J} {f : J → I} {b : J → ℕ}, SubC E F f →
    Fast F 0 b → (∀ j, b j < n (f j)) →
      ZF F k (fun j => R (f j)) (fun j => v (f j) (b j))

theorem ZE.sub {f : J → I} {n : I → ℕ} {v : ∀ i, ℕ → ZR (R i)} (h : ZE E k R n v)
    (u : SubC E F f) :
    ZE F k (fun j => R (f j)) (fun j => n (f j)) (fun j => v (f j)) :=
  fun w hx lx => h (u.trans w) hx lx

theorem Fast.zsum {n : I → ℕ} {v : ∀ i, ℕ → ZR (R i)} (hn : Fast E 0 n)
    (bn : ∀ i, n i ≤ E.L i ^ l) (hr : Fast E 0 R) (hv : ZE E k R n v) :
    ZF E (l+k) R (fun i => ∑ j ∈ range (n i), v i j) := by
  refine ⟨hr,?_⟩
  apply hn.recur (a := fun i b => (∑ j ∈ range b, v i j).val) bn
  · obtain ⟨d,hd⟩ := hr.poly.nat
    exact ⟨d,fun i j _ => lt_of_le_of_lt (Nat.le_of_lt_succ (ZMod.val_lt _)) (hd i)⟩
  · simpa using (ZF.zero hr k).val
  · intro J F f b u hb lt w
    have r : ZF F 0 (fun j => R (f j))
        (fun j => ∑ a ∈ range (b j), v (f j) a) := ⟨hr.sub u,w⟩
    exact ((r.relax (Nat.zero_le k)).add (hv u hb lt)).val.cong
      (fun j => by rw [sum_range_succ])

theorem Fast.zprod {n : I → ℕ} {v : ∀ i, ℕ → ZR (R i)} (hn : Fast E 0 n)
    (bn : ∀ i, n i ≤ E.L i ^ l) (hr : Fast E 0 R) (hv : ZE E k R n v) :
    ZF E (l+k) R (fun i => ∏ j ∈ range (n i), v i j) := by
  refine ⟨hr,?_⟩
  apply hn.recur (a := fun i b => (∏ j ∈ range b, v i j).val) bn
  · obtain ⟨d,hd⟩ := hr.poly.nat
    exact ⟨d,fun i j _ => lt_of_le_of_lt (Nat.le_of_lt_succ (ZMod.val_lt _)) (hd i)⟩
  · simpa using (ZF.one hr k).val
  · intro J F f b u hb lt w
    have r : ZF F 0 (fun j => R (f j))
        (fun j => ∏ a ∈ range (b j), v (f j) a) := ⟨hr.sub u,w⟩
    exact ((r.relax (Nat.zero_le k)).mul (hv u hb lt)).val.cong
      (fun j => by rw [prod_range_succ])

end CopTri

/- Strassen — Seven products for two by two matrices and tensor powers of the identity -/
namespace CopTri
open Finset
variable {A : Type} [CommRing A]

theorem sumBlocks {B : Type} [AddCommMonoid B] (m n : ℕ) (f : ℕ → B) :
    (∑ x ∈ range (m*n), f x) = ∑ i ∈ range m, ∑ j ∈ range n, f (n*i+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ,Nat.mul_comm m n]

def strX : List ℕ := [1,0,0,1, 0,0,1,1, 1,0,0,0, 0,0,0,1, 1,1,0,0, 2,0,1,0, 0,1,0,2]
def strY : List ℕ := [1,0,0,1, 1,0,0,0, 0,1,0,2, 2,0,1,0, 0,0,0,1, 1,1,0,0, 0,0,1,1]
def strZ : List ℕ := [1,0,0,1, 0,0,1,2, 0,1,0,1, 1,0,1,0, 2,1,0,0, 0,0,0,1, 1,0,0,0]

def digit (D : List ℕ) (s i j : ℕ) : A :=
  let d := D.getD (4*s+2*i+j) 0
  if d = 0 then 0 else if d = 1 then 1 else -1

def lin2 (D : List ℕ) (s : ℕ) (a : ℕ → ℕ → A) :=
  ∑ i ∈ range 2, ∑ j ∈ range 2, digit D s i j * a i j

theorem sum2 {B : Type} [AddCommMonoid B] (f : ℕ → B) :
    ∑ i ∈ range 2, f i = f 0 + f 1 := by
  rw [sum_range_succ,sum_range_one]

theorem sum7 {B : Type} [AddCommMonoid B] (f : ℕ → B) :
    ∑ i ∈ range 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_succ,sum_range_succ,sum_range_one]

set_option maxHeartbeats 2000000 in
theorem rank2 (a b : ℕ → ℕ → A) (i j : ℕ) (hi : i < 2) (hj : j < 2) :
    (∑ s ∈ range 7, digit strZ s i j * (lin2 strX s a * lin2 strY s b)) =
      ∑ k ∈ range 2, a i k * b k j := by
  have e : i = 0 ∨ i = 1 := by omega
  have f : j = 0 ∨ j = 1 := by omega
  rcases e with rfl|rfl <;> rcases f with rfl|rfl <;>
    simp only [sum7,lin2,sum2,digit,strX,strY,strZ] <;>
    norm_num [List.getD] <;> ring

def tensor (D : List ℕ) (q s i j : ℕ) : A :=
  ∏ t ∈ range q, digit D (s/7^t%7) (i/2^t%2) (j/2^t%2)

theorem tensor_succ (D : List ℕ) (q s i j : ℕ) :
    tensor D (q+1) s i j =
      tensor D q (s/7) (i/2) (j/2) * (digit D (s%7) (i%2) (j%2) : A) := by
  unfold tensor
  rw [prod_range_succ']
  simp only [pow_succ',Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]

theorem divFlat {k d : ℕ} (h : k < d) (i : ℕ) : (d*i+k)/d = i := by
  rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,Nat.add_zero]

theorem modFlat {k d : ℕ} (h : k < d) (i : ℕ) : (d*i+k)%d = k := by
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem flatLt {k d i m : ℕ} (hi : i < m) (h : k < d) : d*i+k < m*d := by
  have w := Nat.mul_le_mul_left d (show i+1 ≤ m from hi)
  rw [Nat.mul_succ, Nat.mul_comm d m] at w
  omega

def lin (D : List ℕ) (q s : ℕ) (a : ℕ → ℕ → A) :=
  ∑ i ∈ range (2^q), ∑ j ∈ range (2^q), tensor D q s i j * a i j

def shrink (D : List ℕ) (s : ℕ) (a : ℕ → ℕ → A) (i j : ℕ) :=
  lin2 D s (fun x y => a (2*i+x) (2*j+y))

theorem lin_succ (D : List ℕ) (q s u : ℕ) (hu : u < 7) (a : ℕ → ℕ → A) :
    lin D (q+1) (7*s+u) a = lin D q s (shrink D u a) := by
  unfold lin
  rw [pow_succ,sumBlocks]
  apply sum_congr rfl
  intro i _
  simp only [sumBlocks (2^q) 2]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold shrink lin2
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [tensor_succ, divFlat hu,modFlat hu,divFlat (mem_range.mp hx),
    modFlat (mem_range.mp hx),divFlat (mem_range.mp hy),modFlat (mem_range.mp hy),mul_assoc]

theorem rankPower (q : ℕ) (a b : ℕ → ℕ → A) (i j : ℕ) (hi : i < 2^q) (hj : j < 2^q) :
    (∑ s ∈ range (7^q), tensor strZ q s i j * (lin strX q s a * lin strY q s b)) =
      ∑ k ∈ range (2^q), a i k * b k j := by
  induction q generalizing a b i j with
  | zero =>
    simp only [pow_zero] at hi hj
    have ei : i = 0 := by omega
    have ej : j = 0 := by omega
    simp [ei,ej,lin,tensor]
  | succ q ih =>
    rw [pow_succ] at hi hj
    rw [pow_succ, sumBlocks, sum_comm, pow_succ, sumBlocks]
    have t : (∑ u ∈ range 7, ∑ s ∈ range (7^q),
        tensor strZ (q+1) (7*s+u) i j *
          (lin strX (q+1) (7*s+u) a * lin strY (q+1) (7*s+u) b)) =
        ∑ u ∈ range 7, ∑ k ∈ range (2^q), digit strZ u (i%2) (j%2) *
          (shrink strX u a (i/2) k * shrink strY u b k (j/2)) := by
      apply sum_congr rfl
      intro u hu
      have h := mem_range.mp hu
      rw [← mul_sum, ← ih _ _ _ _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr hi)
        ((Nat.div_lt_iff_lt_mul (by decide)).mpr hj), mul_sum]
      apply sum_congr rfl
      intro s _
      rw [tensor_succ,divFlat h,modFlat h,lin_succ _ _ _ _ h,lin_succ _ _ _ _ h]
      ring
    rw [t,sum_comm]
    apply sum_congr rfl
    intro k _
    unfold shrink
    rw [rank2 _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    simp only [Nat.div_add_mod]

end CopTri

/- MatrixTools — Combining block transforms with ordinary multiplication inside blocks -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

abbrev Grid (A : Type) := ℕ → ℕ → A

def dot {A : Type} [CommRing A] (n : ℕ) (a b : Grid A) (i j : ℕ) :=
  ∑ x ∈ range n, a i x * b x j

def transB {A : Type} [CommRing A] (D : List ℕ) (q d : ℕ)
    (a : Grid A) (s i j : ℕ) :=
  lin D q s (fun x y => a (d*x+i) (d*y+j))

def mixed {A : Type} [CommRing A] (q d : ℕ) (a b : Grid A) (s : ℕ) :=
  dot d (transB strX q d a s) (transB strY q d b s)

theorem mixed_eq {A : Type} [CommRing A] (q d : ℕ) (a b : Grid A) (i j : ℕ)
    (hd : 0 < d) (hi : i < 2^q*d) (hj : j < 2^q*d) :
    (∑ s ∈ range (7^q), tensor strZ q s (i/d) (j/d) * mixed q d a b s (i%d) (j%d)) =
    dot (2^q*d) a b i j := by
  unfold mixed dot transB
  simp only [mul_sum]
  rw [sum_comm,sumBlocks,sum_comm (s := range (2^q))]
  apply sum_congr rfl
  intro u _
  rw [rankPower _ _ _ _ _ ((Nat.div_lt_iff_lt_mul hd).mpr hi)
    ((Nat.div_lt_iff_lt_mul hd).mpr hj)]
  simp only [Nat.div_add_mod]

theorem Fast.fixedTable {x : I → ℕ} (hx : Fast E k x) (D : List ℕ) :
    Fast E k (fun i => D.getD (x i) 0) := by
  induction D generalizing x with
  | nil => simpa [List.getD] using Fast.num E k 0
  | cons c D ih =>
    refine (hx.iteEQ (num E k 0) (num E k c) (ih (hx.tsub (num E k 1)))).cong ?_
    intro i
    cases x i <;> simp

theorem Fast.bpow {q : I → ℕ} (hq : Fast E 0 q) {l : ℕ} (b : ℕ) (hb : 0 < b)
    (bq : ∀ i, q i ≤ E.L i ^ l) (p : Poly E (fun i => b ^ (q i))) :
    Fast E l (fun i => b ^ (q i)) := by
  obtain ⟨d,hd⟩ := p.nat
  apply hq.recur (a := fun _ t => b ^ t) (k := 0) bq
  · exact ⟨d,fun i t ht => lt_of_le_of_lt (Nat.pow_le_pow_right hb ht) (hd i)⟩
  · simpa using const E 1
  · intro J F f t _ _ _ h
    exact (h.mul (const F b)).cong (fun _ => (pow_succ _ _).symm)

variable {R n m d : I → ℕ}

theorem digit_fast {s i j : I → ℕ} (D : List ℕ) (r : Fast E 0 R) (x : Fast E k s)
    (y : Fast E k i) (z : Fast E k j) : ZF E k R (fun t => digit D (s t) (i t) (j t)) := by
  have u := ((((Fast.num E k 4).mul x).add ((Fast.num E k 2).mul y)).add z).fixedTable D
  exact ZF.iteEQ u (Fast.num E k 0) (ZF.zero r k)
    (ZF.iteEQ u (Fast.num E k 1) (ZF.one r k) (ZF.minusOne r k))

theorem tensor_fast {q s i j : I → ℕ} (D : List ℕ) (r : Fast E 0 R)
    (t : Fast E 0 q) (bt : ∀ a, q a ≤ E.L a ^ 1)
    (pq : Poly E (fun a => 7 ^ q a)) (x : Fast E 0 s)
    (y : Fast E 0 i) (z : Fast E 0 j) :
    ZF E 2 R (fun a => tensor D (q a) (s a) (i a) (j a)) := by
  apply t.zprod (k := 1) bt r
  intro J F f b u hb lt
  have h := (pq.sub u).le (b := fun j => 7 ^ b j)
    (fun j => Nat.pow_le_pow_right (by decide) (lt j).le)
  have bp : ∀ j, b j ≤ F.L j ^ 1 := fun j => (lt j).le.trans (by rw [← u.scale]; exact bt _)
  have p := hb.bpow 7 (by decide) bp h
  have w := hb.bpow 2 (by decide) bp
    (h.le (fun j => Nat.pow_le_pow_left (by decide) (b j)))
  exact digit_fast D (r.sub u)
    ((((x.sub u).relax (by decide : 0 ≤ 1)).div p).mod (Fast.num F 1 7))
    ((((y.sub u).relax (by decide : 0 ≤ 1)).div w).mod (Fast.num F 1 2))
    ((((z.sub u).relax (by decide : 0 ≤ 1)).div w).mod (Fast.num F 1 2))

def Z2 (E : Ctx I) (k : ℕ) (R n m : I → ℕ) (v : ∀ i, Grid (ZR (R i))) :=
  ∀ {J : Type} {F : Ctx J} {f : J → I} {x y : J → ℕ}, SubC E F f →
    Fast F 0 x → Fast F 0 y → (∀ j, x j < n (f j)) → (∀ j, y j < m (f j)) →
      ZF F k (fun j => R (f j)) (fun j => v (f j) (x j) (y j))

def Z3 (E : Ctx I) (k : ℕ) (R n m d : I → ℕ) (v : ∀ i, ℕ → Grid (ZR (R i))) :=
  ∀ {J : Type} {F : Ctx J} {f : J → I} {s x y : J → ℕ}, SubC E F f →
    Fast F 0 s → Fast F 0 x → Fast F 0 y →
    (∀ j, s j < n (f j)) → (∀ j, x j < m (f j)) → (∀ j, y j < d (f j)) →
      ZF F k (fun j => R (f j)) (fun j => v (f j) (s j) (x j) (y j))

theorem Z2.sub {f : J → I} {v : ∀ i, Grid (ZR (R i))} (h : Z2 E k R n m v)
    (u : SubC E F f) :
    Z2 F k (fun j => R (f j)) (fun j => n (f j)) (fun j => m (f j)) (fun j => v (f j)) :=
  fun w x y bx by' => h (u.trans w) x y bx by'

theorem Z3.sub {f : J → I} {v : ∀ i, ℕ → Grid (ZR (R i))} (h : Z3 E k R n m d v)
    (u : SubC E F f) :
    Z3 F k (fun j => R (f j)) (fun j => n (f j)) (fun j => m (f j))
      (fun j => d (f j)) (fun j => v (f j)) :=
  fun w s x y bs bx by' => h (u.trans w) s x y bs bx by'

def vec (n : ℕ) (v : ℕ → α) := ledger n (fun _ => 0) v n
omit [Spec α] in
theorem vec_eq {i n : ℕ} (v : ℕ → α) (lt : i < n) : vec n v i = v i :=
  ledger_get lt le_rfl

def enc2 {R : ℕ} (n m : ℕ) (a : Grid (ZR R)) :=
  vec n fun i => vec m fun j => (a i j).val

theorem Z2.fast {v : ∀ i, Grid (ZR (R i))} {t : ℕ} (h : Z2 E k R n m v)
    (x : Fast E 0 n) (y : Fast E 0 m)
    (bx : ∀ i, n i ≤ E.L i ^ l) (by' : ∀ i, m i ≤ E.L i ^ t) :
    Fast E (l+(t+k)) (fun i => enc2 (n i) (m i) (v i)) := by
  unfold enc2 vec
  apply x.tab bx
  intro J F f b u hb lt
  apply (y.sub u).tab (fun j => by rw [← u.scale]; exact by' _)
  intro D G g c w hc lc
  exact (h (u.trans w) (hb.sub w) hc (fun j => lt _) lc).val

theorem Z2.memo {v : ∀ i, Grid (ZR (R i))} {t p : ℕ} {a : I → α}
    (h : Z2 E k R n m v) (r : Fast E 0 R) (x : Fast E 0 n) (y : Fast E 0 m)
    (bx : ∀ i, n i ≤ E.L i ^ l) (by' : ∀ i, m i ≤ E.L i ^ t)
    (e : l+(t+k) ≤ p)
    (body : ∀ {F : Ctx I}, SubC E F id → Z2 F 0 R n m v → Fast F p a) :
    Fast E p a := by
  apply (h.fast x y bx by').cache e
  intro F u c
  apply body u
  intro J G f b d w hb hd lb ld
  refine ⟨(r.sub u).sub w,(((c.sub w).get hb).get hd).cong ?_⟩
  intro j
  unfold enc2
  rw [vec_eq _ (lb j),vec_eq _ (ld j)]

theorem Z3.memo {v : ∀ i, ℕ → Grid (ZR (R i))} {s t p : ℕ} {a : I → α}
    (h : Z3 E k R n m d v) (r : Fast E 0 R) (x : Fast E 0 n) (y : Fast E 0 m)
    (z : Fast E 0 d) (bx : ∀ i, n i ≤ E.L i ^ l)
    (by' : ∀ i, m i ≤ E.L i ^ s) (bz : ∀ i, d i ≤ E.L i ^ t)
    (e : l+(s+(t+k)) ≤ p)
    (body : ∀ {F : Ctx I}, SubC E F id → Z3 F 0 R n m d v → Fast F p a) :
    Fast E p a := by
  have tabs : Each E (s+(t+k)) n (fun i j => enc2 (m i) (d i) (v i j)) := by
    intro J F f b u hb lb
    have z2 : Z2 F k (fun j => R (f j)) (fun j => m (f j)) (fun j => d (f j))
        (fun j => v (f j) (b j)) :=
      fun w x y lx ly => h (u.trans w) (hb.sub w) x y (fun j => lb _) lx ly
    exact z2.fast (y.sub u) (z.sub u) (fun j => by rw [← u.scale]; exact by' _)
      (fun j => by rw [← u.scale]; exact bz _)
  apply x.memo (a := fun i j => enc2 (m i) (d i) (v i j)) bx @tabs e
  intro F u c
  apply body u
  intro J G f b l' d' w hb hl hd lb ll ld
  refine ⟨(r.sub u).sub w,(((c w hb lb).get hl).get hd).cong ?_⟩
  intro j
  unfold enc2
  simp only [vec_eq _ (ll j),vec_eq _ (ld j)]

end CopTri

/- MatFast — Code and cost of the two input transforms, inner products and output transform -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

theorem SubC.bnd {f : J → I} {n : I → ℕ} (u : SubC E F f) (h : ∀ i, n i ≤ E.L i ^ k) :
    ∀ j, n (f j) ≤ F.L j ^ k := fun j => by rw [← u.scale]; exact h _

variable {R n q d : I → ℕ} {a b : ∀ i, Grid (ZR (R i))}

theorem transB_fast (D : List ℕ) (r : Fast E 0 R) (t : Fast E 0 q)
    (v : Fast E 0 (fun i => 2 ^ q i)) (y : Fast E 0 d)
    (bt : ∀ i, q i ≤ E.L i ^ 1) (pq : Poly E (fun i => 7 ^ q i))
    (bv : ∀ i, 2 ^ q i ≤ E.L i ^ l) (N : ∀ i, n i = 2 ^ q i * d i)
    (x : Z2 E 0 R n n a) :
    Z3 E (l+(l+2)) R (fun i => 7 ^ q i) d d
      (fun i => transB D (q i) (d i) (a i)) := by
  intro J F f s i j u hs hi hj _ li lj
  unfold transB lin
  apply (v.sub u).zsum (k := l+2) (u.bnd bv) (r.sub u)
  intro U G g z w hz lz
  have e := u.trans w
  apply (v.sub e).zsum (k := 2) (e.bnd bv) (r.sub e)
  intro V H h b o hb lb
  have a0 := e.trans o
  have w0 := w.trans o
  have zf := tensor_fast D (r.sub a0) (t.sub a0) (a0.bnd bt) (pq.sub a0)
    (hs.sub w0) (hz.sub o) hb
  have xx := x a0 (((y.sub a0).mul (hz.sub o)).add (hi.sub w0))
    (((y.sub a0).mul hb).add (hj.sub w0))
    (fun p => by rw [N]; exact flatLt (lz _) (li _))
    (fun p => by rw [N]; exact flatLt (lb _) (lj _))
  exact zf.mul (xx.relax (Nat.zero_le _))

theorem mixed_fast (r : Fast E 0 R) (y : Fast E 0 d)
    (by' : ∀ i, d i ≤ E.L i ^ l)
    (x : Z3 E 0 R (fun i => 7 ^ q i) d d (fun i => transB strX (q i) (d i) (a i)))
    (z : Z3 E 0 R (fun i => 7 ^ q i) d d (fun i => transB strY (q i) (d i) (b i))) :
    Z3 E l R (fun i => 7 ^ q i) d d (fun i => mixed (q i) (d i) (a i) (b i)) := by
  intro J F f s i j u hs hi hj ls li lj
  unfold mixed dot
  apply (y.sub u).zsum (k := 0) (u.bnd by') (r.sub u)
  intro D G g k w hk lk
  have e := u.trans w
  exact (x e (hs.sub w) (hi.sub w) hk (fun _ => ls _) (fun _ => li _) lk).mul
    (z e (hs.sub w) hk (hj.sub w) (fun _ => ls _) lk (fun _ => lj _))

theorem dot_fast (r : Fast E 0 R) (t : Fast E 0 q)
    (u7 : Fast E 0 (fun i => 7 ^ q i)) (y : Fast E 0 d)
    (bt : ∀ i, q i ≤ E.L i ^ 1) (bu : ∀ i, 7 ^ q i ≤ E.L i ^ l)
    (N : ∀ i, n i = 2 ^ q i * d i) (pd : ∀ i, 0 < d i)
    (x : Z3 E 0 R (fun i => 7 ^ q i) d d (fun i => mixed (q i) (d i) (a i) (b i))) :
    Z2 E (l+2) R n n (fun i => dot (n i) (a i) (b i)) := by
  intro J F f i j u hi hj li lj
  let term (p : J) (s : ℕ) : ZR (R (f p)) :=
    tensor strZ (q (f p)) s (i p / d (f p)) (j p / d (f p)) *
      mixed (q (f p)) (d (f p)) (a (f p)) (b (f p)) s (i p % d (f p)) (j p % d (f p))
  refine ZF.cong ((u7.sub u).zsum (v := term) (k := 2) (u.bnd bu) (r.sub u) ?_) ?_
  · intro T G g s w hs ls
    have e := u.trans w
    have zz := tensor_fast strZ (r.sub e) (t.sub e) (e.bnd bt) (u7.poly.sub e) hs
      ((hi.sub w).div (y.sub e)) ((hj.sub w).div (y.sub e))
    have xx := x e hs ((hi.sub w).mod (y.sub e)) ((hj.sub w).mod (y.sub e))
      ls (fun j => Nat.mod_lt _ (pd _)) (fun j => Nat.mod_lt _ (pd _))
    exact zz.mul (xx.relax (Nat.zero_le _))
  · intro p
    dsimp only
    rw [N]
    exact mixed_eq _ _ _ _ _ _ (pd _) (by rw [← N]; exact li p) (by rw [← N]; exact lj p)

set_option maxHeartbeats 1400000 in
theorem mm_ready {h t : ℕ} {goal : I → α} (r : Fast E 0 R) (e : Fast E 0 n)
    (tq : Fast E 0 q) (v : Fast E 0 (fun i => 2 ^ q i)) (u7 : Fast E 0 (fun i => 7 ^ q i))
    (y : Fast E 0 d) (bt : ∀ i, q i ≤ E.L i ^ 1)
    (N : ∀ i, n i = 2 ^ q i * d i) (pd : ∀ i, 0 < d i)
    (bv : ∀ i, 2 ^ q i ≤ E.L i ^ (8*t)) (bu : ∀ i, 7 ^ q i ≤ E.L i ^ (23*t))
    (by' : ∀ i, d i ≤ E.L i ^ (24*t)) (bn : ∀ i, n i ≤ E.L i ^ (32*t))
    (x : Z2 E 0 R n n a) (z : Z2 E 0 R n n b)
    (ht : 0 < t) (cost : 95*t ≤ h)
    (body : ∀ {F : Ctx I}, SubC E F id → Z2 F 0 R n n (fun i => dot (n i) (a i) (b i)) →
      Fast F h goal) : Fast E h goal := by
  have xx : Z3 E (8*t+(8*t+2)) R (fun i => 7^q i) d d (fun i => transB strX (q i) (d i) (a i)) := transB_fast strX r tq v y bt u7.poly bv N x
  have yy : Z3 E (8*t+(8*t+2)) R (fun i => 7^q i) d d (fun i => transB strY (q i) (d i) (b i)) := transB_fast strY r tq v y bt u7.poly bv N z
  apply xx.memo r u7 y y bu by' by' (by omega)
  intro F u X
  have yy' : Z3 F (8*t+(8*t+2)) R (fun i => 7^q i) d d (fun i => transB strY (q i) (d i) (b i)) := yy.sub u
  apply yy'.memo (r.sub u) (u7.sub u) (y.sub u) (y.sub u)
    (u.bnd bu) (u.bnd by') (u.bnd by') (by omega)
  intro G w Y
  have g := u.trans w
  have mm : Z3 G (24*t) R (fun i => 7^q i) d d (fun i => mixed (q i) (d i) (a i) (b i)) := mixed_fast (a := a) (b := b) (q := q) (r.sub g) (y.sub g) (g.bnd by') (X.sub w) Y
  apply mm.memo (r.sub g) (u7.sub g) (y.sub g) (y.sub g)
    (g.bnd bu) (g.bnd by') (g.bnd by') (by omega)
  intro H o M
  have j := g.trans o
  have out : Z2 H (23*t+2) R n n (fun i => dot (n i) (a i) (b i)) := dot_fast (n := n) (q := q) (a := a) (b := b)
    (r.sub j) (tq.sub j) (u7.sub j) (y.sub j) (j.bnd bt) (j.bnd bu) N pd M
  apply out.memo (r.sub j) (e.sub j) (e.sub j) (j.bnd bn) (j.bnd bn) (by omega)
  intro K s A
  exact body (j.trans s) A

end CopTri

/- Dyadic — With L = 2^r and q = 8tr, use 7^q ≤ L^(23t) from 7^8 ≤ 2^23 -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

structure Scale (E : Ctx I) (L r : I → ℕ) : Prop where
  get : Fast E 0 L
  lg : Fast E 0 r
  eq : ∀ i, L i = E.L i
  dy : ∀ i, 2 ^ r i = L i
  ample : ∀ i, 512*r i ≤ L i

variable {L r : I → ℕ}
namespace Scale

theorem sub {f : J → I} (s : Scale E L r) (u : SubC E F f) :
    Scale F (fun j => L (f j)) (fun j => r (f j)) :=
  ⟨s.get.sub u,s.lg.sub u,fun j => (s.eq _).trans (u.scale j),
    fun j => s.dy (f j),fun j => s.ample (f j)⟩

theorem bd (s : Scale E L r) (e : ℕ) : ∀ i, L i ^ e ≤ E.L i ^ e :=
  fun i => by rw [s.eq]
theorem pos (s : Scale E L r) (i : I) : 0 < L i := by rw [s.eq]; exact E.pos _
theorem two (s : Scale E L r) (i : I) : 2 ≤ L i := by rw [s.eq]; exact E.two _
theorem rb (s : Scale E L r) : ∀ i, r i ≤ E.L i ^ 1 :=
  fun i => by rw [pow_one,← s.eq]; have := s.ample i; omega

theorem mm {R : I → ℕ} {a b : ∀ i, Grid (ZR (R i))} {goal : I → α}
    (s : Scale E L r) (t : ℕ) (t0 : 0 < t) (t1 : t ≤ 64)
    (hr : Fast E 0 R)
    (x : Z2 E 0 R (fun i => L i ^ (32*t)) (fun i => L i ^ (32*t)) a)
    (y : Z2 E 0 R (fun i => L i ^ (32*t)) (fun i => L i ^ (32*t)) b)
    (hc : 95*t ≤ k)
    (body : ∀ {F : Ctx I}, SubC E F id →
      Z2 F 0 R (fun i => L i ^ (32*t)) (fun i => L i ^ (32*t))
        (fun i => dot (L i ^ (32*t)) (a i) (b i)) → Fast F k goal) :
    Fast E k goal := by
  let q (i : I) := (8*t)*r i
  have fq : Fast E 0 q := (Fast.const _ (8*t)).mul s.lg
  have bq : ∀ i, q i ≤ E.L i ^ 1 := by
    intro i
    rw [pow_one,← s.eq]
    exact (Nat.mul_le_mul_right _ (by omega : 8*t ≤ 512)).trans (s.ample i)
  have eq : ∀ i, 2 ^ q i = L i ^ (8*t) := by
    intro i
    unfold q
    rw [Nat.mul_comm, pow_mul, s.dy]
  have bu : ∀ i, 7 ^ q i ≤ E.L i ^ (23*t) := by
    intro i
    have low : 7^8 ≤ (2:ℕ)^23 := by decide
    calc
      7 ^ q i = (7^8)^(t*r i) := by unfold q; rw [← pow_mul,Nat.mul_assoc]
      _ ≤ ((2:ℕ)^23)^(t*r i) := Nat.pow_le_pow_left low _
      _ = E.L i ^ (23*t) := by
        rw [← pow_mul,← s.eq,← s.dy,← pow_mul,show 23*(t*r i)=r i*(23*t) by ring]
  have N : ∀ i, L i ^ (32*t) = 2 ^ q i * L i ^ (24*t) := fun i =>
    by rw [eq,← pow_add,show 8*t+24*t=32*t by omega]
  have fv : Fast E 0 (fun i => 2 ^ q i) := (s.get.pow _).cong (fun i => (eq i).symm)
  have uv := fq.bpow 7 (by decide) bq (Poly.bd bu)
  apply uv.cache (by omega : 1 ≤ k)
  intro F w fu
  refine mm_ready (n := fun i => L i ^ (32*t)) (d := fun i => L i ^ (24*t)) (q := q)
    (t := t) (a := a) (b := b) (hr.sub w) ((s.get.pow _).sub w) (fq.sub w) (fv.sub w)
    fu ((s.get.pow _).sub w) (w.bnd bq) N (fun i => Nat.pow_pos (s.pos i)) ?_
    (w.bnd bu) (w.bnd (s.bd _)) (w.bnd (s.bd _)) (x.sub w) (y.sub w) t0 hc ?_
  · intro i
    rw [eq]
    exact w.bnd (s.bd _) i
  · intro G u z
    exact body (w.trans u) z

end Scale
end CopTri

/- Buckets — Rank each occurrence by its earlier matches, then invert the ranks -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

def bucket (n : ℕ) (a : Words) (x : ℕ) : Finset ℕ := (range n).filter fun i => a i = x
def freq (n : ℕ) (a : Words) (x : ℕ) := (bucket n a x).card
def place (a : Words) (i : ℕ) := freq i a (a i)
def slots (a : Words) (i : ℕ) := zipN (a i) (place a i)
def tally (n : ℕ) (a : Words) := ledger n a (fun i => place a i + 1) n
def pool (n : ℕ) (a : Words) := ledger n (slots a) id n
def dict (n : ℕ) (a : Words) := (tally n a,pool n a)
def whichIdx (n : ℕ) (a : Words) (x b : ℕ) := pool n a (n+zipN x b)

section
variable {n x i j k : ℕ} {a : Words}

@[simp] theorem in_bucket : i ∈ bucket n a x ↔ i < n ∧ a i = x := by simp [bucket]

theorem freq_le (n : ℕ) (a : Words) (x : ℕ) : freq n a x ≤ n := by
  simpa [freq,bucket] using card_filter_le (range n) (fun i => a i = x)

theorem freq_mono (a : Words) (x : ℕ) (e : i ≤ j) : freq i a x ≤ freq j a x := by
  apply card_le_card
  intro b h
  obtain ⟨l,v⟩ := in_bucket.mp h
  exact in_bucket.mpr ⟨l.trans_le e,v⟩

theorem freq_step (n : ℕ) (a : Words) (x : ℕ) :
    freq (n+1) a x = if a n = x then freq n a x + 1 else freq n a x := by
  unfold freq bucket
  rw [range_add_one,filter_insert]
  split <;> simp

theorem freq_lt (a : Words) (hi : i < j) : place a i < freq j a (a i) := by
  have h := freq_mono a (a i) hi
  rw [freq_step,if_pos rfl] at h
  exact h

theorem freq_pos (hi : i < n) (e : a i = x) : 0 < freq n a x := by
  subst x
  exact Nat.zero_lt_of_lt (freq_lt a hi)

theorem freq_ex (h : 0 < freq n a x) : ∃ i < n, a i = x := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  exact ⟨i,in_bucket.mp hi⟩

theorem place_inj (w : a i = a j) (u : place a i = place a j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have e := freq_lt a h
    rw [w] at e
    exact False.elim (ne_of_lt e u)
  · exact h
  · have e := freq_lt a h
    rw [← w] at e
    exact False.elim (ne_of_lt e u.symm)

theorem slots_inj (a : Words) : Function.Injective (slots a) := by
  intro i j e
  obtain ⟨h,g⟩ := zipN_inj.mp e
  exact place_inj h g

theorem tally_eq (a : Words) (x : ℕ) (h : i ≤ n) :
    ledger n a (fun j => place a j + 1) i (n+x) = freq i a x := by
  induction i with
  | zero => simp [ledger,freq,bucket]
  | succ i ih =>
    rw [ledger,Function.update_of_ne (by omega),Function.update_apply,freq_step,
      ih (by omega)]
    by_cases e : a i = x
    · simp [e,place]
    · simp [e,Ne.symm e]

theorem ledger_inv {key v : Words} (inj : Function.Injective key) (hi : i < j) (h : j ≤ n) :
    ledger n key v j (n+key i) = v i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [ledger,Function.update_of_ne (by omega),Function.update_apply]
    by_cases e : i = j
    · subst i; simp
    · rw [if_neg (by simpa [inj.eq_iff]), ih (by omega) (by omega)]

theorem which_place (a : Words) (hi : i < n) :
    whichIdx n a (a i) (place a i) = i := ledger_inv (slots_inj a) hi le_rfl

theorem place_span (n : ℕ) (a : Words) (x : ℕ) :
    (bucket n a x).image (place a) = range (freq n a x) := by
  have e : Set.InjOn (place a) (↑(bucket n a x)) :=
    fun i hi j hj eq => place_inj ((in_bucket.mp hi).2.trans (in_bucket.mp hj).2.symm) eq
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨lt,rfl⟩ := in_bucket.mp hi
    exact mem_range.mpr (freq_lt a lt)
  · rw [card_range,card_image_iff.mpr e]
    exact le_rfl

theorem which_mem (h : k < freq n a x) :
    whichIdx n a x k < n ∧ a (whichIdx n a x k) = x ∧ place a (whichIdx n a x k) = k := by
  have h' := mem_range.mpr h
  rw [← place_span] at h'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
  obtain ⟨lt,rfl⟩ := in_bucket.mp hj
  rw [which_place a lt]
  exact ⟨lt,rfl,rfl⟩

theorem which_sum {A : Type} [AddCommMonoid A] (n : ℕ) (a : Words) (x : ℕ) (v : ℕ → A) :
    (∑ b ∈ range (freq n a x), v (whichIdx n a x b)) = ∑ i ∈ bucket n a x, v i := by
  rw [← place_span,sum_image]
  · apply sum_congr rfl
    intro i hi
    obtain ⟨lt,rfl⟩ := in_bucket.mp hi
    rw [which_place a lt]
  · exact fun i hi j hj eq =>
      place_inj ((in_bucket.mp hi).2.trans (in_bucket.mp hj).2.symm) eq

theorem first_occ (h : 0 < freq n a x) :
    ∃ i < n, a i = x ∧ place a i = 0 := ⟨_,which_mem h⟩

theorem freq_sum_le (n : ℕ) (a : Words) (t : Finset ℕ) :
    (∑ x ∈ t, freq n a x) ≤ n := by
  unfold freq bucket
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans_eq (card_range _)

end

variable {n : I → ℕ} {a : I → Words}

theorem Fast.tallyF (hn : Fast E 0 n) (bn : ∀ i, n i ≤ E.L i ^ l)
    (ha : Each E k n a) : Fast E (l+k) (fun i => tally (n i) (a i)) := by
  apply hn.ledgerC (val := fun i j => place (a i) j + 1) bn ha
  · obtain ⟨d,hd⟩ := hn.poly.nat
    refine ⟨d,fun i j lt => lt_of_le_of_lt ?_ (hd i)⟩
    exact Nat.succ_le_of_lt ((freq_le j (a i) (a i j)).trans_lt lt)
  · intro J F f b u hb lt hv
    refine ((hv.add (Fast.const _ 1)).relax (Nat.zero_le k)).cong ?_
    intro j
    unfold beforeKey place
    exact congrArg (· + 1) (tally_eq (a (f j)) (a (f j) (b j)) (lt j).le)

theorem Fast.dictF (hn : Fast E 0 n) (bn : ∀ i, n i ≤ E.L i ^ l)
    (ha : Each E k n a) : Fast E (l+k) (fun i => dict (n i) (a i)) := by
  apply (hn.tallyF bn ha).bind
  intro F u ht
  apply Fast.pair (ht.relax (Nat.zero_le _))
  apply (hn.sub u).ledgerC (key := fun i => slots (a i)) (val := fun _ => id) (u.bnd bn)
  · intro D G f j w hj lt
    have v := ((ht.sub w).get hj).tsub (Fast.const G 1)
    refine ((ha (u.trans w) hj lt).zip (v.relax (Nat.zero_le k))).cong ?_
    intro p
    unfold tally slots
    have ll : j p < n (f p) := lt p
    simp only [id_eq,ledger_get ll le_rfl, Nat.add_sub_cancel]
  · obtain ⟨d,hd⟩ := (hn.sub u).poly.nat
    exact ⟨d,fun i j lt => lt.trans (hd i)⟩
  · exact fun _ hj _ _ => hj.relax (Nat.zero_le _)

theorem Fast.freqF {x : I → ℕ} (hd : Fast E k (fun i => dict (n i) (a i)))
    (hn : Fast E k n) (hx : Fast E k x) :
    Fast E k (fun i => freq (n i) (a i) (x i)) :=
  (hd.fst.get (hn.add hx)).cong (fun _ => tally_eq _ _ le_rfl)

theorem Fast.whichF {x b : I → ℕ} (hd : Fast E k (fun i => dict (n i) (a i)))
    (hn : Fast E k n) (hx : Fast E k x) (hb : Fast E k b) :
    Fast E k (fun i => whichIdx (n i) (a i) (x i) (b i)) :=
  hd.snd.get (hn.add (hx.zip hb))

theorem Fast.placeF {j : I → ℕ} (hd : Fast E k (fun i => dict (n i) (a i)))
    (hj : Fast E k j) (lt : ∀ i, j i < n i) :
    Fast E k (fun i => place (a i) (j i)) := by
  refine ((hd.fst.get hj).tsub (Fast.num E k 1)).cong ?_
  intro i
  unfold dict tally
  simp only [ledger_get (lt i) le_rfl,Nat.add_sub_cancel]

end CopTri

/- Euclid — Two remainder steps halve the first entry. Repeated gcd division strips primes. -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

def eu (p : ℕ × ℕ) := if p.1 = 0 then p else (p.2 % p.1,p.1)
def eu2 (p : ℕ × ℕ) := eu (eu p)

theorem eu_gcd (p : ℕ × ℕ) : (eu p).1.gcd (eu p).2 = p.1.gcd p.2 := by
  unfold eu
  split
  · rfl
  · exact (Nat.gcd_rec _ _).symm

theorem eu_bounds (p : ℕ × ℕ) : (eu p).1 ≤ p.2 ∧ (eu p).2 ≤ max p.1 p.2 := by
  unfold eu
  split
  · constructor <;> omega
  · exact ⟨Nat.mod_le _ _,le_max_left _ _⟩

theorem eu_half (p : ℕ × ℕ) : 2 * (eu2 p).1 ≤ p.1 := by
  rcases p with ⟨a,b⟩
  by_cases h : a = 0
  · simp [eu2,eu,h]
  have ab := Nat.mod_lt b (Nat.pos_of_ne_zero h)
  by_cases h' : b % a = 0
  · simp [eu2,eu,h,h']
  have x := Nat.mod_lt a (Nat.pos_of_ne_zero h')
  have v := Nat.div_add_mod a (b%a)
  have w := Nat.mul_le_mul_left (b%a)
    (Nat.div_pos ab.le (Nat.pos_of_ne_zero h'))
  simp only [eu2,eu,if_neg h,if_neg h']
  omega

theorem eu_final (p : ℕ × ℕ) (n : ℕ) (h : p.1 < 2^n) :
    (eu2^[n] p).2 = p.1.gcd p.2 := by
  induction n generalizing p with
  | zero =>
    have z : p.1 = 0 := by simpa using h
    simp [z]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, eu2, eu_gcd,eu_gcd]
    rw [pow_succ] at h
    have := eu_half p
    omega

theorem eu_size (p : ℕ × ℕ) (n : ℕ) :
    max (eu2^[n] p).1 (eu2^[n] p).2 ≤ max p.1 p.2 := by
  have u (q : ℕ × ℕ) : max (eu q).1 (eu q).2 ≤ max q.1 q.2 :=
    max_le ((eu_bounds q).1.trans (le_max_right _ _)) (eu_bounds q).2
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',eu2]
    exact (u _).trans ((u _).trans ih)

theorem Fast.euF {a : I → ℕ × ℕ} (h : Fast E k a) : Fast E k (fun i => eu (a i)) :=
  h.fst.iteEQ (Fast.num E k 0) h ((h.snd.mod h.fst).pair h.fst)

theorem Fast.gcdF {a b u : I → ℕ} (x : Fast E 0 a) (y : Fast E 0 b)
    (hu : Fast E 0 u) (bu : ∀ i, u i ≤ E.L i ^ l)
    (e : ∀ i, a i < 2 ^ u i) : Fast E l (fun i => (a i).gcd (b i)) := by
  have p := (x.maxN y).poly.nat
  obtain ⟨d,hd⟩ := p
  have r : Fast E l (fun i => eu2^[u i] (a i,b i)) := by
    apply hu.recur (a := fun i j => eu2^[j] (a i,b i)) (k := 0) bu
    · refine ⟨d,fun i j _ => ?_⟩
      have v := lt_of_le_of_lt (eu_size (a i,b i) (j+1)) (hd i)
      exact ⟨lt_of_le_of_lt (le_max_left _ _) v,lt_of_le_of_lt (le_max_right _ _) v⟩
    · exact x.pair y
    · intro J F f j _ _ _ v
      exact v.euF.euF.cong fun p => (Function.iterate_succ_apply' eu2 _ _).symm
  exact r.snd.cong fun i => eu_final (a i,b i) _ (e i)

def stripOne (b a : ℕ) := a / (a.gcd b)
def strip (L a b : ℕ) := (stripOne b)^[L] a

section
variable {L a b d : ℕ}

theorem strip_dvd (L a b : ℕ) : strip L a b ∣ a := by
  induction L with
  | zero => exact dvd_refl _
  | succ L ih =>
    unfold strip at *
    rw [Function.iterate_succ_apply']
    exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans ih

theorem strip_le (L a b : ℕ) : strip L a b ≤ a := by
  induction L with
  | zero => exact le_rfl
  | succ L ih =>
    unfold strip at *
    rw [Function.iterate_succ_apply']
    exact (Nat.div_le_self _ _).trans ih

theorem strip_pos (L b : ℕ) (ha : 0 < a) : 0 < strip L a b :=
  Nat.pos_of_dvd_of_pos (strip_dvd _ _ _) ha

theorem strip_keep (L : ℕ) (ha : d ∣ a) (hb : d.Coprime b) : d ∣ strip L a b := by
  induction L with
  | zero => exact ha
  | succ L ih =>
    unfold strip at *
    rw [Function.iterate_succ_apply']
    exact (hb.of_dvd_right (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_left
      (by rw [stripOne,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]; exact ih)

theorem stripOne_half (ha : 0 < a) (h : ¬ a.Coprime b) : 2 * stripOne b a ≤ a := by
  have e := Nat.gcd_pos_of_pos_left b ha
  rw [Nat.coprime_iff_gcd_eq_one] at h
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ a.gcd b)).trans (Nat.mul_div_le _ _)

theorem strip_half (ha : 0 < a) (h : ¬ a.Coprime b) (l : 0 < L) :
    2 * strip L a b ≤ a := by
  cases L with
  | zero => omega
  | succ L =>
    unfold strip
    rw [Function.iterate_succ_apply]
    exact (Nat.mul_le_mul_left _ (strip_le _ _ _)).trans (stripOne_half ha h)

theorem strip_clean (ha : 0 < a) (e : a < 2^L) (b : ℕ) : (strip L a b).Coprime b := by
  induction L generalizing a with
  | zero => simp at e; omega
  | succ L ih =>
    by_cases h : a.Coprime b
    · exact h.of_dvd_left (strip_dvd _ _ _)
    unfold strip
    rw [Function.iterate_succ_apply]
    apply ih (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) ha)
    rw [pow_succ] at e
    have := stripOne_half ha h
    change stripOne b a < 2^L
    omega

theorem strip_prime (ha : 0 < a) (e : a < 2^L) (pp : d.Prime) :
    d ∣ strip L a b ↔ d ∣ a ∧ ¬ d ∣ b := by
  constructor
  · intro q
    exact ⟨q.trans (strip_dvd _ _ _), pp.coprime_iff_not_dvd.mp
      ((strip_clean ha e b).of_dvd_left q)⟩
  · rintro ⟨x,y⟩
    exact strip_keep L x (pp.coprime_iff_not_dvd.mpr y)

end

theorem Fast.stripF {a b L : I → ℕ} (x : Fast E 0 a) (y : Fast E 0 b) (l : Fast E 0 L)
    (bl : ∀ i, L i ≤ E.L i ^ 1) (e : ∀ i, a i < 2 ^ L i) :
    Fast E 2 (fun i => strip (L i) (a i) (b i)) := by
  apply l.recur (a := fun i j => strip j (a i) (b i)) (k := 1) bl
  · obtain ⟨d,hd⟩ := x.poly.nat
    exact ⟨d,fun i j _ => lt_of_le_of_lt (strip_le _ _ _) (hd i)⟩
  · exact x.relax (by decide)
  · intro J F f j u _ _ v
    have g := v.gcdF (y.sub u) (l.sub u) (u.bnd bl)
      (fun i => lt_of_le_of_lt (strip_le _ _ _) (e _))
    exact ((v.relax (by decide : 0 ≤ 1)).div g).cong
      fun i => (Function.iterate_succ_apply' (stripOne (b (f i))) _ _).symm

end CopTri

/- Search — Locate the first noncoprime entry by scanning blocks and one block interior -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

def seek (a : Words) : ℕ → ℕ
  | 0 => 0
  | j+1 => if seek a j < j then seek a j else if a j = 1 then j+1 else j

theorem seek_spec (a : Words) (n : ℕ) :
    seek a n ≤ n ∧ (seek a n < n → a (seek a n) ≠ 1) ∧
      ∀ j < n, a j ≠ 1 → seek a n ≤ j := by
  induction n with
  | zero => simp [seek]
  | succ n ih =>
    obtain ⟨le,get,lo⟩ := ih
    rw [seek]
    by_cases lt : seek a n < n
    · rw [if_pos lt]
      refine ⟨by omega,fun _ => get lt,?_⟩
      intro j lj e
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ lj) with h|h
      · exact lo j h e
      · omega
    · have eq : seek a n = n := by omega
      rw [if_neg lt]
      by_cases e : a n = 1
      · rw [if_pos e]
        refine ⟨le_rfl,by simp,?_⟩
        intro j lj h
        have ne : j ≠ n := fun r => h (r.symm ▸ e)
        have := lo j (by omega) h
        omega
      · rw [if_neg e]
        refine ⟨by omega,fun _ => e,?_⟩
        intro j lj h
        by_contra bad
        have := lo j (by omega) h
        omega

theorem Fast.seekF {n : I → ℕ} {a : I → Words} (hn : Fast E 0 n)
    (bn : ∀ i, n i ≤ E.L i ^ l) (ha : Each E k n a) :
    Fast E (l+k) (fun i => seek (a i) (n i)) := by
  apply hn.recur (a := fun i j => seek (a i) j) bn
  · obtain ⟨d,hd⟩ := hn.poly.nat
    exact ⟨d,fun i j b => lt_of_le_of_lt ((seek_spec (a i) (j+1)).1.trans b) (hd i)⟩
  · exact num E k 0
  · intro J F f j u hj lt w
    have z := w.relax (Nat.zero_le k)
    have t := hj.relax (Nat.zero_le k)
    have o := num F k 1
    refine (z.iteLT t z ((ha u hj lt).iteEQ o (t.add o) t)).cong ?_
    intro i
    rw [seek]

def anchor (n : ℕ) (x : Words) (r : ℕ) := seek (fun j => r.gcd (x j)) n

theorem anchor_le {x : Words} {n i r : ℕ} (hi : i < n) (h : ¬ r.Coprime (x i)) :
    anchor n x r ≤ i := (seek_spec _ _).2.2 i hi h

theorem anchor_hit {x : Words} {n r : ℕ} (h : anchor n x r < n) :
    ¬ r.Coprime (x (anchor n x r)) := (seek_spec (fun j => r.gcd (x j)) n).2.1 h

theorem anchor_lt {x : Words} {n i r : ℕ} (hi : i < n) (e : r ∣ x i)
    (h : 1 < r) : anchor n x r < n := by
  refine lt_of_le_of_lt (anchor_le hi ?_) hi
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_left e]
  omega

theorem anchor_mem {x : Words} {n r p : ℕ} (h : anchor n x r < n)
    (pp : p.Prime) (hr : p ∣ r) (hx : p ∣ x (anchor n x r)) :
    anchor n x p = anchor n x r := by
  have hp := anchor_le h (pp.coprime_iff_not_dvd.not.mpr (not_not.mpr hx))
  exact le_antisymm hp (anchor_le (hp.trans_lt h)
    (fun e => anchor_hit (hp.trans_lt h) (e.of_dvd_left hr)))

theorem cp_prod (r : ℕ) (f : Words) (n : ℕ) :
    r.Coprime (∏ i ∈ range n, f i) ↔ ∀ i < n, r.Coprime (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,Nat.coprime_mul_iff_right,ih]
    constructor
    · rintro ⟨g,h⟩ i l
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with v|rfl
      · exact g i v
      · exact h
    · intro v
      exact ⟨fun i hi => v i (by omega),v n (by omega)⟩

def block (b : ℕ) (x : Words) (s : ℕ) := ∏ j ∈ range b, x (b*s+j)
def remRow (b : ℕ) (x : Words) (i s : ℕ) := block b x s % x i

theorem gcd_rem_dvd {r d : ℕ} (x : ℕ) (h : r ∣ d) : r.gcd (x % d) = r.gcd x := by
  rw [Nat.gcd_rec r (x%d),Nat.gcd_rec r x,Nat.mod_mod_of_dvd _ h]

theorem anchorBlock {b : ℕ} {x : Words} {i r : ℕ} (hi : i < b*b)
    (e : r ∣ x i) (h : 1 < r) :
    let u := anchor b (remRow b x i) r
    u < b ∧ b * u + anchor b (fun j => x (b*u+j)) r = anchor (b*b) x r := by
  let a := anchor (b*b) x r
  let u := anchor b (remRow b x i) r
  let v := anchor b (fun j => x (b*u+j)) r
  have bp : 0 < b := by by_contra e; simp [show b = 0 by omega] at hi
  have la : a < b*b := anchor_lt hi e h
  have dl := (Nat.div_lt_iff_lt_mul bp).mpr la
  have cp (s : ℕ) :
      r.Coprime (remRow b x i s) ↔ ∀ j < b, r.Coprime (x (b*s+j)) := by
    rw [remRow, Nat.coprime_iff_gcd_eq_one,gcd_rem_dvd _ e,← Nat.coprime_iff_gcd_eq_one]
    exact cp_prod _ _ _
  have us : u ≤ a/b := by
    apply anchor_le dl
    intro hs
    have ck := (cp _).mp hs (a%b) (Nat.mod_lt _ bp)
    rw [Nat.div_add_mod] at ck
    exact anchor_hit la ck
  have ul := us.trans_lt dl
  have bad := anchor_hit ul
  rw [cp] at bad
  push Not at bad
  obtain ⟨j,lj,bj⟩ := bad
  have vl : v < b := (anchor_le (x := fun j => x (b*u+j)) lj bj).trans_lt lj
  have al : a ≤ b*u+v := anchor_le (flatLt ul vl) (anchor_hit vl)
  have eq : u = a/b := by
    apply le_antisymm us
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul bp).mpr
      (lt_of_le_of_lt al (flatLt (Nat.lt_succ_self _) vl)))
  have vv : v ≤ a%b := by
    apply anchor_le (Nat.mod_lt _ bp)
    rw [eq, Nat.div_add_mod]
    exact anchor_hit la
  refine ⟨ul, le_antisymm ?_ al⟩
  change b*u+v ≤ a
  exact (Nat.add_le_add_left vv _).trans_eq (by rw [eq,Nat.div_add_mod])

end CopTri

/- Digits — Exact base B digits using a carry recurrence and one small multiplier at a time -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

def digs (B P j : ℕ) := P / B^j % B
def carry (B P x j : ℕ) := (P % B^j * x) / B^j

section
variable {B : ℕ}

theorem carry_zero (B P x : ℕ) : carry B P x 0 = 0 := by simp [carry,Nat.mod_one]

theorem carry_le (h : 0 < B) (P x j : ℕ) : carry B P x j ≤ x := by
  unfold carry
  have h' := Nat.pow_pos h (n := j)
  have e := Nat.mul_le_mul_right x (Nat.mod_lt P h').le
  exact (Nat.div_le_div_right e).trans_eq (Nat.mul_div_cancel_left _ h')

theorem carry_succ (h : 0 < B) (P x j : ℕ) :
    carry B P x (j+1) = (carry B P x j + digs B P j * x) / B := by
  unfold carry digs
  rw [Nat.mod_pow_succ, pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul, Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.pow_pos h)]

theorem digs_mul (h : 0 < B) (P x j : ℕ) :
    digs B (P*x) j = (carry B P x j + digs B P j * x) % B := by
  have e : P*x / B^j = (P % B^j * x)/B^j + P / B^j * x := by
    calc
      P*x / B^j = (P%B^j + B^j*(P/B^j))*x/B^j := by rw [Nat.mod_add_div]
      _ = _ := by rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.pow_pos h)]
  unfold digs carry
  rw [e, Nat.add_mod _ (_ * x), Nat.add_mod _ (_ % _ * x), Nat.mod_mul_mod]

theorem digits_sum (B P n : ℕ) :
    (∑ j ∈ range n, digs B P j * B^j) = P % B^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mod_pow_succ,Nat.mul_comm]
    rfl

theorem digs_rem (B P n x : ℕ) (h : P < B^n) :
    (∑ j ∈ range n, digs B P j * (B^j % x)) % x = P % x := by
  have e : (∑ j ∈ range n, digs B P j * (B^j % x)) ≡
      (∑ j ∈ range n, digs B P j * B^j) [MOD x] := by
    clear h
    induction n with
    | zero => simp only [sum_range_zero]; exact Nat.ModEq.refl _
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      exact ih.add ((Nat.mod_modEq _ _).mul_left _)
  rw [digits_sum,Nat.mod_eq_of_lt h] at e
  exact e

theorem prod_bnd {x : Words} {n : ℕ} (hp : 0 < n) (h : ∀ i < n, x i < B) :
    (∏ i ∈ range n, x i) < B^n := by
  cases n with
  | zero => omega
  | succ n =>
    have e : (∏ i ∈ range n, x i) ≤ B^n := by
      simpa using (prod_le_prod' (s := range n) (f := x) (g := fun _ => B)
        (fun i hi => (h i (by have := mem_range.mp hi; omega)).le))
    have w := h n (Nat.lt_succ_self _)
    rw [prod_range_succ,pow_succ]
    exact (Nat.mul_le_mul_right _ e).trans_lt
      (Nat.mul_lt_mul_of_pos_left w (Nat.pow_pos (Nat.zero_lt_of_lt w)))

end

theorem fitVec {z n : ℕ} {a : ℕ → α} (hz : 0 < z)
    (h : ∀ i < n, fit (a i) z) : fit (vec n a) z := fun i => ledger_fit hz h i

theorem Fast.vget {n j : I → ℕ} {a : I → ℕ → α} (h : Fast E k (fun i => vec (n i) (a i)))
    (x : Fast E k j) (e : ∀ i, j i < n i) : Fast E k (fun i => a i (j i)) :=
  (h.get x).cong (fun i => vec_eq _ (e i))

theorem Fast.initDigits {B n : I → ℕ} (_b : Fast E 0 B) (hb : ∀ i, 1 < B i)
    (hn : Fast E 0 n) (bn : ∀ i, n i ≤ E.L i ^ l) :
    Fast E l (fun i => vec (n i) (digs (B i) 1)) := by
  unfold vec
  apply hn.tab (k := 0) bn
  intro J F f j u hj _
  have z := Fast.const F 0
  refine (hj.iteEQ z (Fast.const _ 1) z).cong ?_
  intro i
  change _ = 1 / B (f i) ^ j i % B (f i)
  by_cases e : j i = 0
  · rw [if_pos e,e,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (hb _)]
  · have t := Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hb (f i)))
      (show 1 ≤ j i by omega)
    rw [pow_one] at t
    rw [if_neg e,Nat.div_eq_of_lt ((hb _).trans_le t),Nat.zero_mod]

theorem Fast.mulDigits {B n P x : I → ℕ} (b : Fast E 0 B) (hb : ∀ i, 0 < B i)
    (hn : Fast E 0 n) (bn : ∀ i, n i ≤ E.L i ^ l)
    (p : Fast E 0 (fun i => vec (n i) (digs (B i) (P i)))) (hx : Fast E 0 x) :
    Fast E l (fun i => vec (n i) (digs (B i) (P i*x i))) := by
  have hc : Fast E l (fun i => vec (n i) (fun j => carry (B i) (P i) (x i) (j+1))) := by
    apply hn.scan (k := 0) (a := fun i => carry (B i) (P i) (x i)) bn
    · obtain ⟨d,hd⟩ := hx.poly.nat
      exact ⟨d,fun i j _ => lt_of_le_of_lt (carry_le (hb i) _ _ _) (hd i)⟩
    · simp only [carry_zero]; exact const _ 0
    · intro J F f j u hj lt v
      have d := (p.sub u).vget hj lt
      exact ((v.add (d.mul (hx.sub u))).div (b.sub u)).cong
        (fun i => (carry_succ (hb _) _ _ _).symm)
  apply hc.bind
  intro F u hf
  unfold vec
  apply (hn.sub u).tab (k := 0) (u.bnd bn)
  intro J G f j v hj lt
  have w := u.trans v
  have d := (p.sub w).vget hj lt
  have c : Fast G 0 (fun i => carry (B (f i)) (P (f i)) (x (f i)) (j i)) := by
    apply (Fast.const G 0).split hj
    · intro D H g e pos
      have h1 : ∀ i, j (g i)-1 < n (f (g i)) := by
        intro i; have q := lt (g i); simp only [id_eq] at q; omega
      refine ((hf.sub (v.trans e)).vget ((hj.sub e).tsub (Fast.const _ 1)) h1).cong ?_
      intro i
      rw [Nat.sub_add_cancel (pos i)]
    · intro D H g e neg
      exact (Fast.const _ 0).cong fun i => by rw [Nat.eq_zero_of_le_zero (neg i),carry_zero]
  exact ((c.add (d.mul (hx.sub w))).mod (b.sub w)).cong
    (fun i => (digs_mul (hb _) _ _ _).symm)

theorem Fast.prodDigits {B n : I → ℕ} {x : I → Words}
    (b : Fast E 0 B) (hb : ∀ i, 1 < B i) (hn : Fast E 0 n)
    (bn : ∀ i, n i ≤ E.L i ^ l) (hx : Each E 0 n x) :
    Fast E (l+l) (fun i => vec (n i) (digs (B i) (∏ j ∈ range (n i), x i j))) := by
  apply hn.recur (a := fun i t => vec (n i) (digs (B i) (∏ j ∈ range t, x i j))) bn
  · obtain ⟨d,hd⟩ := b.poly.nat
    exact ⟨d,fun i j _ => fitVec (E.unit i d)
      (fun t _ => (Nat.mod_lt _ (Nat.zero_lt_of_lt (hb i))).trans (hd i))⟩
  · simpa using b.initDigits hb hn bn
  · intro J F f j u hj lt v
    exact ((b.sub u).mulDigits (fun i => Nat.zero_lt_of_lt (hb _)) (hn.sub u)
      (u.bnd bn) v (hx u hj lt)).cong (fun i => by rw [prod_range_succ])

end CopTri

/- Batch — Recover a block product modulo each weight from a bounded dot product -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

def side (L : ℕ) := L^1024
def size (L : ℕ) := side L * side L

theorem size_pow (L : ℕ) : size L = L^2048 := by
  unfold size side
  rw [← pow_add,show (1024:ℕ)+1024 = 2048 by decide]

theorem side_pos {L : ℕ} (h : 0 < L) : 0 < side L := by
  unfold side
  exact pow_pos h 1024
theorem size_pos {L : ℕ} (h : 0 < L) : 0 < size L := Nat.mul_pos (side_pos h) (side_pos h)

structure Row (n B : ℕ) (x : Words) : Prop where
  gt : 1 < B
  pos : ∀ i < n, 0 < x i
  lt : ∀ i < n, x i < B

def remTile (b : ℕ) (x : Words) (u : ℕ) :=
  vec b (fun i => vec b (fun j => remRow b x (b*u+i) j))

def remTab (b : ℕ) (x : Words) := vec b (remTile b x)

def radixMod (b B : ℕ) := b * (B*B)

def digitGrid (b B : ℕ) (x : Words) (i j : ℕ) : ZR (radixMod b B) :=
  ↑(digs B (block b x i) j)
def powerGrid (b B : ℕ) (x : Words) (u i j : ℕ) : ZR (radixMod b B) :=
  ↑(B^i % x (b*u+j))

theorem batch_correct {b B : ℕ} {x : Words} {u i j : ℕ} (h : Row (b*b) B x)
    (hu : u < b) (hi : i < b) (hj : j < b) :
    (dot b (digitGrid b B x) (powerGrid b B x u) j i).val % x (b*u+i) =
    remRow b x (b*u+i) j := by
  let P := block b x j
  let y := x (b*u+i)
  have yp : 0 < y := h.pos _ (flatLt hu hi)
  have yb : y < B := h.lt _ (flatLt hu hi)
  have ep : P < B^b := prod_bnd (Nat.zero_lt_of_lt hi)
    (fun k hk => h.lt _ (flatLt hj hk))
  have ed : (∑ k ∈ range b, digs B P k * (B^k % y)) < radixMod b B + 1 := by
    apply Nat.lt_succ_of_le
    unfold radixMod
    calc
      _ ≤ ∑ _ ∈ range b, B*B := sum_le_sum fun k _ =>
        Nat.mul_le_mul (Nat.mod_lt _ (Nat.zero_lt_of_lt h.gt)).le
          ((Nat.mod_lt _ yp).trans yb).le
      _ = _ := by simp
  have ex : dot b (digitGrid b B x) (powerGrid b B x u) j i =
      (↑(∑ k ∈ range b, digs B P k * (B^k % y)) : ZR (radixMod b B)) := by
    simp only [Nat.cast_sum,Nat.cast_mul,dot,digitGrid,powerGrid,P,y]
  rw [ex,ZMod.val_natCast_of_lt ed]
  exact digs_rem _ _ _ _ ep

theorem Fast.powers {B n x : I → ℕ} (b : Fast E 0 B) (hn : Fast E 0 n)
    (bn : ∀ i, n i ≤ E.L i ^ l) (hx : Fast E 0 x) (px : ∀ i, 0 < x i) :
    Fast E l (fun i => vec (n i) (fun t => B i ^ t % x i)) := by
  let v (i : I) (t : ℕ) := B i ^ (t-1) % x i
  have h : Fast E l (fun i => vec (n i) (fun j => v i (j+1))) := by
    apply hn.scan (a := v) (k := 0) bn
    · obtain ⟨d,hd⟩ := hx.poly.nat
      exact ⟨d,fun i _ _ => (Nat.mod_lt _ (px i)).trans (hd i)⟩
    · simpa [v] using (const E 1).mod hx
    · intro J F f j u hj _ w
      refine (hj.iteEQ (const _ 0) w ((w.mul (b.sub u)).mod (hx.sub u))).cong ?_
      intro i
      cases j i with
      | zero => simp [v]
      | succ t => simp [v,pow_succ,Nat.mod_mul_mod]
  simpa only [v,Nat.add_sub_cancel] using h

variable {L r B : I → ℕ} {x : I → Words}

theorem Scale.sideF (s : Scale E L r) : Fast E 0 (fun i => side (L i)) := s.get.pow _
theorem Scale.sizeF (s : Scale E L r) : Fast E 0 (fun i => size (L i)) := s.sideF.mul s.sideF
theorem Scale.sb (s : Scale E L r) : ∀ i, size (L i) ≤ E.L i ^ 2048 :=
  fun i => by rw [size_pow,s.eq]

theorem Scale.ds (s : Scale E L r) : ∀ i, side (L i) ≤ E.L i ^ 1024 := s.bd _

theorem Scale.blockDF (s : Scale E L r) (b : Fast E 0 B)
    (h : ∀ i, Row (size (L i)) (B i) (x i))
    (a : Each E 0 (fun i => size (L i)) x) :
    Each E 2048 (fun i => side (L i)) (fun i j =>
      vec (side (L i)) (digs (B i) (block (side (L i)) (x i) j))) := by
  intro J F f j u hj lj
  apply (b.sub u).prodDigits (x := fun i t => x (f i) (side (L (f i))*j i + t))
    (fun i => (h _).gt) (s.sideF.sub u) (u.bnd s.ds)
  intro D G g t w ht lt
  exact a (u.trans w) (((s.sideF.sub (u.trans w)).mul (hj.sub w)).add ht)
    (fun i => flatLt (lj _) (lt i))

theorem Scale.blockPF {g : I → ℕ} (s : Scale E L r) (b : Fast E 0 B)
    (h : ∀ i, Row (size (L i)) (B i) (x i))
    (a : Each E 0 (fun i => size (L i)) x)
    (fg : Fast E 0 g) (bg : ∀ i, g i < side (L i)) :
    Each E 1024 (fun i => side (L i)) (fun i j =>
      vec (side (L i)) (fun t => B i ^ t % x i (side (L i)*g i+j))) := by
  intro J F f j u hj lj
  have w := a u (((s.sideF.sub u).mul (fg.sub u)).add hj) (fun i => flatLt (bg _) (lj i))
  exact (b.sub u).powers (s.sideF.sub u) (u.bnd s.ds) w
    (fun i => (h _).pos _ (flatLt (bg _) (lj i)))

end CopTri

/- BatchFast — Tabulate the remainders in square tiles and reuse them in later searches -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset
variable {L r B : I → ℕ} {x : I → Words}

def Digi (L B : ℕ) (x : Words) (j : ℕ) :=
  vec (side L) (digs B (block (side L) x j))

theorem Scale.tileF {g : I → ℕ} (s : Scale E L r) (b : Fast E 0 B)
    (h : ∀ i, Row (size (L i)) (B i) (x i))
    (a : Each E 0 (fun i => size (L i)) x)
    (d : Each E 0 (fun i => side (L i)) (fun i => Digi (L i) (B i) (x i)))
    (fg : Fast E 0 g) (bg : ∀ i, g i < side (L i)) :
    Fast E 3040 (fun i => remTile (side (L i)) (x i) (g i)) := by
  let R (i : I) := radixMod (side (L i)) (B i)
  let A (i : I) := digitGrid (side (L i)) (B i) (x i)
  let V (i : I) := powerGrid (side (L i)) (B i) (x i) (g i)
  let pv (i : I) (j : ℕ) := vec (side (L i))
    (fun t => B i ^ t % x i (side (L i)*g i+j))
  have pp : Each E 1024 (fun i => side (L i)) pv := s.blockPF b h a fg bg
  have hr : Fast E 0 R := s.sideF.mul (b.mul b)
  apply s.sideF.memo (a := pv) s.ds @pp (by decide : 1024+1024 ≤ 3040)
  intro F u p
  have X : Z2 F 0 R (fun i => side (L i)) (fun i => side (L i)) A := by
    intro J G f i j w fi fj li lj
    have z := d (u.trans w) fi li
    unfold Digi at z
    exact ZF.nat (hr.sub (u.trans w)) (z.vget fj lj)
  have Y : Z2 F 0 R (fun i => side (L i)) (fun i => side (L i)) V := by
    intro J G f i j w fi fj li lj
    have z := p w fj lj
    unfold pv at z
    exact ZF.nat (hr.sub (u.trans w)) (z.vget fi li)
  have eq (i : I) : L i ^ (32*32) = side (L i) := by
    rw [show (32:ℕ)*32 = 1024 by decide]
    rfl
  apply (s.sub u).mm (R := R) (a := A) (b := V) 32 (by decide) (by decide)
    (hr.sub u) (by simp only [eq]; exact X) (by simp only [eq]; exact Y) (by decide)
  intro G v H
  simp only [eq] at H
  have w := u.trans v
  unfold remTile vec
  apply Fast.relax (l := 3040) (k := 2048) _ (by decide)
  apply (s.sideF.sub w).tab (k := 1024) (w.bnd s.ds)
  intro J T f i o fi li
  have e := w.trans o
  have xi := a e (((s.sideF.sub e).mul (fg.sub e)).add fi) (fun t => flatLt (bg _) (li t))
  apply (s.sideF.sub e).tab (k := 0) (e.bnd s.ds)
  intro K U l' j q fj lj
  have dotp := H (o.trans q) fj (fi.sub q) lj (fun t => li _)
  exact (dotp.val.mod (xi.sub q)).cong (fun t => batch_correct (h _) (bg _) (li _) (lj _))

theorem Scale.remF (s : Scale E L r) (b : Fast E 0 B)
    (h : ∀ i, Row (size (L i)) (B i) (x i)) (a : Each E 0 (fun i => size (L i)) x) :
    Fast E 4064 (fun i => remTab (side (L i)) (x i)) := by
  apply s.sideF.memo (a := fun i => Digi (L i) (B i) (x i)) s.ds
    (k := 2048) (s.blockDF b h a) (by decide)
  intro F u d
  unfold remTab vec
  apply (s.sideF.sub u).tab (k := 3040) (u.bnd s.ds)
  intro J G f j v fj lj
  have e := u.trans v
  exact (s.sub e).tileF (x := fun i => x (f i)) (b.sub e) (fun i => h _) (a.sub e)
    (d.sub v) fj lj

theorem Fast.remAt {b i j : I → ℕ} (h : Fast E 0 (fun t => remTab (b t) (x t)))
    (fb : Fast E 0 b) (fi : Fast E 0 i) (fj : Fast E 0 j)
    (li : ∀ t, i t < b t * b t) (lj : ∀ t, j t < b t) :
    Fast E 0 (fun t => remRow (b t) (x t) (i t) (j t)) := by
  have bp (t : I) : 0 < b t := Nat.zero_lt_of_lt (lj t)
  unfold remTab at h
  have v := h.vget (fi.div fb) (fun t => (Nat.div_lt_iff_lt_mul (bp t)).mpr (li t))
  unfold remTile at v
  have w := v.vget (fi.mod fb) (fun t => Nat.mod_lt _ (bp t))
  exact (w.vget fj lj).cong (fun t => by simp only [Nat.div_add_mod])

theorem Scale.lb (s : Scale E L r) : ∀ i, L i ≤ E.L i ^ 1 :=
  fun i => by rw [pow_one,s.eq]

theorem Scale.anchorF {i u : I → ℕ} (s : Scale E L r)
    (a : Each E 0 (fun t => size (L t)) x)
    (h : Fast E 0 (fun t => remTab (side (L t)) (x t)))
    (fi : Fast E 0 i) (li : ∀ t, i t < size (L t))
    (fu : Fast E 0 u) (bu : ∀ t, u t < 2^L t)
    (e : ∀ t, u t ∣ x t (i t)) (p : ∀ t, 1 < u t) :
    Fast E 1025 (fun t => anchor (size (L t)) (x t) (u t)) := by
  let grp (t : I) := anchor (side (L t)) (remRow (side (L t)) (x t) (i t)) (u t)
  have G : Fast E 1025 grp := by
    apply s.sideF.seekF (a := fun t j => (u t).gcd (remRow (side (L t)) (x t) (i t) j))
      (k := 1) s.ds
    intro J F f j w fj lj
    have rj := (h.sub w).remAt (s.sideF.sub w) (fi.sub w) fj (fun t => li _) lj
    exact (fu.sub w).gcdF rj (s.get.sub w) (w.bnd s.lb) (fun t => bu _)
  have eq (t : I) := anchorBlock (b := side (L t)) (x := x t) (li t) (e t) (p t)
  have bg (t : I) : grp t < side (L t) := (eq t).1
  apply G.bind
  intro F w fg
  have ip := (s.sideF.sub w).mul fg
  have H : Fast F 1025 (fun t =>
      anchor (side (L t)) (fun j => x t (side (L t) * grp t + j)) (u t)) := by
    apply (s.sideF.sub w).seekF (a := fun t j => (u t).gcd (x t (side (L t)*grp t+j)))
      (k := 1) (w.bnd s.ds)
    intro J T f j o fj lj
    have v := w.trans o
    have xj := a v ((ip.sub o).add fj) (fun t => flatLt (bg _) (lj t))
    exact (fu.sub v).gcdF xj (s.get.sub v) (v.bnd s.lb) (fun t => bu _)
  exact ((ip.relax (Nat.zero_le _)).add H).cong (fun t => (eq t).2)

end CopTri

/- Peeling — Removing prime supports and recording all relevant gcds at their earliest index -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

def residual (L : ℕ) (pick : Words) (x t : ℕ) :=
  (fun r => strip L r (pick r))^[t] x

def partAt (L : ℕ) (pick : Words) (x t : ℕ) := pick (residual L pick x t)

theorem residual_step (L : ℕ) (pick : Words) (x t : ℕ) :
    residual L pick x (t+1) = strip L (residual L pick x t) (partAt L pick x t) :=
  Function.iterate_succ_apply' _ _ _

theorem residual_dvd {t u : ℕ} (L : ℕ) (pick : Words) (x : ℕ) (e : t ≤ u) :
    residual L pick x u ∣ residual L pick x t := by
  induction u, e using Nat.le_induction with
  | base => exact dvd_refl _
  | succ u _ ih =>
    rw [residual_step]
    exact (strip_dvd _ _ _).trans ih

theorem residual_start (L : ℕ) (pick : Words) (x t : ℕ) : residual L pick x t ∣ x :=
  residual_dvd L pick x (Nat.zero_le t)

structure Peels (L : ℕ) (pick : Words) (x : ℕ) : Prop where
  pos : 0 < x
  small : x < 2^L
  atOne : pick 1 = 1
  take : ∀ r, r ∣ x → 1 < r → 1 < pick r ∧ pick r ∣ r

namespace Peels
variable {x L t u p : ℕ} {pick : Words}

theorem rpos (v : Peels L pick x) (t : ℕ) : 0 < residual L pick x t :=
  Nat.pos_of_dvd_of_pos (residual_start _ _ _ _) v.pos

theorem rlt (v : Peels L pick x) (t : ℕ) : residual L pick x t < 2^L :=
  (Nat.le_of_dvd v.pos (residual_start _ _ _ _)).trans_lt v.small

theorem Lpos (v : Peels L pick x) : 0 < L := by
  have := v.pos
  have e := v.small
  cases L with
  | zero => simp at e; omega
  | succ => omega

theorem part_dvd (v : Peels L pick x) (t : ℕ) :
    partAt L pick x t ∣ residual L pick x t := by
  unfold partAt
  rcases eq_or_lt_of_le (show 1 ≤ residual L pick x t from v.rpos _) with e|e
  · rw [← e,v.atOne]
  · exact (v.take _ (residual_start _ _ _ _) e).2

theorem part_start (v : Peels L pick x) (t : ℕ) : partAt L pick x t ∣ x :=
  (v.part_dvd t).trans (residual_start _ _ _ _)

theorem nontriv (v : Peels L pick x) (t : ℕ) :
    1 < partAt L pick x t ↔ 1 < residual L pick x t :=
  ⟨fun h => h.trans_le (Nat.le_of_dvd (v.rpos _) (v.part_dvd _)),
    fun h => (v.take _ (residual_start _ _ _ _) h).1⟩

theorem early (v : Peels L pick x) (e : t ≤ u) (h : 1 < residual L pick x u) :
    1 < residual L pick x t :=
  h.trans_le (Nat.le_of_dvd (v.rpos _) (residual_dvd _ _ _ e))

theorem consumed (v : Peels L pick x) (h : 1 < residual L pick x t) :
    2 ^ t * residual L pick x t ≤ x := by
  induction t with
  | zero => simp [residual]
  | succ t ih =>
    have e := v.early (Nat.le_succ _) h
    have z : ¬ (residual L pick x t).Coprime (partAt L pick x t) := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_eq_left (v.part_dvd _)]
      exact ne_of_gt ((v.nontriv t).mpr e)
    rw [pow_succ,Nat.mul_assoc,residual_step]
    exact (Nat.mul_le_mul_left _ (strip_half (v.rpos _) z v.Lpos)).trans (ih e)

theorem finish (v : Peels L pick x) : residual L pick x L = 1 := by
  have hp := v.rpos L
  by_contra bad
  have g := v.consumed (show 1 < residual L pick x L by omega)
  have c := Nat.mul_le_mul_left (2^L) (show 1 ≤ residual L pick x L from hp)
  have := v.small
  omega

theorem covers (v : Peels L pick x) (pp : p.Prime) (hx : p ∣ x) :
    ∃ t < L, p ∣ partAt L pick x t := by
  by_contra! h
  have step : ∀ t ≤ L, p ∣ residual L pick x t := by
    intro t
    induction t with
    | zero => exact fun _ => hx
    | succ t ih =>
      intro lt
      rw [residual_step,strip_prime (v.rpos _) (v.rlt _) pp]
      exact ⟨ih (by omega),h t lt⟩
  have hd := step L le_rfl
  rw [v.finish] at hd
  exact pp.ne_one (Nat.dvd_one.mp hd)

theorem coprime (v : Peels L pick x) (h : t < u) :
    (partAt L pick x t).Coprime (partAt L pick x u) := by
  have e : (residual L pick x (t+1)).Coprime (partAt L pick x t) := by
    rw [residual_step]
    exact strip_clean (v.rpos _) (v.rlt _) _
  exact e.symm.of_dvd_right ((v.part_dvd _).trans (residual_dvd _ _ _ h))

end Peels

def seed (n : ℕ) (x : Words) (r : ℕ) :=
  if 1 < r then r.gcd (x (anchor n x r)) else 1

def visit (L n : ℕ) (x : Words) (m : ℕ) :=
  let i := m / L
  let r := residual L (seed n x) (x i) (m % L)
  if 1 < r then
    let j := anchor n x r
    (j,(x i).gcd (x j))
  else (n,0)

def marked (L n : ℕ) (x : Words) (m : ℕ) :=
  zipN (visit L n x m).1 (visit L n x m).2

def chosen (L n : ℕ) (x : Words) (m : ℕ) :=
  if place (marked L n x) m = 0 then (visit L n x m).1 else n

def degree (L n : ℕ) (x : Words) (j : ℕ) := freq (n*L) (chosen L n x) j

def datum (L n : ℕ) (x : Words) (j k : ℕ) :=
  (visit L n x (whichIdx (n*L) (chosen L n x) j k)).2

section
variable {n L i j p : ℕ} {x : Words}

theorem seed_peels (hi : i < n) (hp : 0 < x i) (hl : x i < 2^L) :
    Peels L (seed n x) (x i) := by
  refine ⟨hp,hl,by simp [seed],?_⟩
  intro r d e
  rw [seed,if_pos e]
  have ne := anchor_hit (anchor_lt hi d e)
  rw [Nat.coprime_iff_gcd_eq_one] at ne
  have pos := Nat.gcd_pos_of_pos_left (x (anchor n x r)) (Nat.zero_lt_of_lt e)
  exact ⟨by omega,Nat.gcd_dvd_left _ _⟩

theorem visit_exists (hi : i < n) (hp : 0 < x i) (hl : x i < 2^L)
    (pp : p.Prime) (d : p ∣ x i) :
    ∃ m < n*L, visit L n x m = (anchor n x p, (x i).gcd (x (anchor n x p))) := by
  have v := seed_peels hi hp hl
  obtain ⟨t,ht,hd⟩ := v.covers pp d
  have hp' := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (v.part_start t) hp) hd
  have e := (v.nontriv t).mp (pp.one_lt.trans_le hp')
  have la := anchor_lt hi (residual_start _ _ _ _) e
  have q := hd.trans (v.part_dvd t)
  unfold partAt at hd
  rw [seed,if_pos e] at hd
  have u := anchor_mem la pp q (hd.trans (Nat.gcd_dvd_right _ _))
  refine ⟨L*i+t,flatLt hi ht,?_⟩
  simp only [visit,divFlat ht,modFlat ht,if_pos e,u]

theorem unique_visit (L n : ℕ) (x : Words) {m : ℕ} (hm : m < n*L) :
    ∃ k < n*L, visit L n x k = visit L n x m ∧ place (marked L n x) k = 0 := by
  obtain ⟨k,lk,eq,z⟩ := first_occ (freq_pos hm (rfl : marked L n x m = _))
  obtain ⟨e,f⟩ := zipN_inj.mp eq
  exact ⟨k,lk,Prod.ext e f,z⟩

theorem datum_covers (hi : i < n) (hp : 0 < x i) (hl : x i < 2^L)
    (pp : p.Prime) (d : p ∣ x i) (e : anchor n x p = j) :
    ∃ t < degree L n x j, datum L n x j t = (x i).gcd (x j) := by
  obtain ⟨m,hm,vm⟩ := visit_exists hi hp hl pp d
  obtain ⟨k,lk,ek,z⟩ := unique_visit L n x hm
  have ch : chosen L n x k = j := by rw [chosen,if_pos z,ek,vm,e]
  refine ⟨place (chosen L n x) k,?_,?_⟩
  · unfold degree
    exact (freq_lt _ lk).trans_eq (congrArg (freq (n*L) (chosen L n x)) ch)
  · unfold datum
    rw [← ch,which_place _ lk,ek,vm,e,ch]

theorem chosen_visit {k : ℕ} (hj : j < n) (h : chosen L n x k = j) :
    (visit L n x k).1 = j ∧ place (marked L n x) k = 0 := by
  unfold chosen at h
  split at h
  · exact ⟨h,by assumption⟩
  · omega

theorem datum_spec {t : ℕ} (hj : j < n) (ht : t < degree L n x j) :
    ∃ i < n, datum L n x j t = (x i).gcd (x j) := by
  obtain ⟨lm,em,_⟩ := which_mem ht
  have eq := (chosen_visit hj em).1
  let m := whichIdx (n*L) (chosen L n x) j t
  have lp : 0 < L := by by_contra h; simp [show L = 0 by omega] at lm
  refine ⟨m/L,(Nat.div_lt_iff_lt_mul lp).mpr lm,?_⟩
  change (visit L n x m).1 = j at eq
  change (visit L n x m).2 = _
  unfold visit at eq ⊢
  dsimp only at eq ⊢
  split at eq
  · rename_i h
    rw [if_pos h]
    exact congrArg (fun a => (x (m/L)).gcd (x a)) eq
  · change n = j at eq
    omega

theorem datum_inj {a b : ℕ} (hj : j < n) (ha : a < degree L n x j)
    (hb : b < degree L n x j) (eq : datum L n x j a = datum L n x j b) : a = b := by
  obtain ⟨_,ea,pa⟩ := which_mem ha
  obtain ⟨_,eb,pb⟩ := which_mem hb
  obtain ⟨va,za⟩ := chosen_visit hj ea
  obtain ⟨vb,zb⟩ := chosen_visit hj eb
  have kk := place_inj (a := marked L n x) (zipN_inj.mpr ⟨va.trans vb.symm,eq⟩)
    (za.trans zb.symm)
  exact pa.symm.trans ((congrArg (place (chosen L n x)) kk).trans pb)

end
end CopTri

/- Uniform — A label must divide every entry it meets. Intersecting labels divide each other. -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

def Solid (c y : ℕ) := c.Coprime y ∨ c ∣ y
def Whole (n : ℕ) (x : Words) (c : ℕ) := ∀ i < n, Solid c (x i)

def sift (D : Words) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | t+1 =>
    let g := (sift D a t).gcd (D t)
    if g = 1 then sift D a t else g

def pick (L n : ℕ) (x : Words) (r : ℕ) :=
  if 1 < r then
    let j := anchor n x r
    sift (datum L n x j) (r.gcd (x j)) (degree L n x j)
  else 1

def label (L n : ℕ) (x : Words) (i t : ℕ) := partAt L (pick L n x) (x i) t

structure Short (L n : ℕ) (x : Words) : Prop where
  pos : ∀ i < n, 0 < x i
  lt : ∀ i < n, x i < 2^L
  dv : ∀ i < n, (x i).divisors.card ≤ L

section
variable {a b n c t m L i j p : ℕ} {D x : Words}

theorem Solid.gcd (u : Solid c a) (v : Solid c b) : Solid c (a.gcd b) := by
  rcases u with h|h
  · exact Or.inl (h.of_dvd_right (Nat.gcd_dvd_left _ _))
  rcases v with e|e
  · exact Or.inl (e.of_dvd_right (Nat.gcd_dvd_right _ _))
  · exact Or.inr (Nat.dvd_gcd h e)

theorem Solid.clean (u : Solid c a) (v : Solid c b) (pa : 0 < a) (la : a < 2^L) :
    Solid c (strip L a b) := by
  rcases v with e|e
  · exact u.imp (fun w => w.of_dvd_right (strip_dvd _ _ _)) (fun d => strip_keep _ d e)
  · exact Or.inl ((strip_clean pa la b).symm.of_dvd_left e)

theorem Solid.sift' (u : Solid c a) (v : ∀ j < t, Solid c (D j)) : Solid c (sift D a t) := by
  induction t with
  | zero => exact u
  | succ t ih =>
    have e := ih (fun j l => v j (by omega))
    simp only [sift]
    split
    · exact e
    · exact e.gcd (v t (by omega))

theorem sift_dvd (D : Words) (a t : ℕ) : sift D a (t+1) ∣ sift D a t := by
  simp only [sift]
  split
  · exact dvd_refl _
  · exact Nat.gcd_dvd_left _ _

theorem sift_start (D : Words) (a t : ℕ) : sift D a t ∣ a := by
  induction t with
  | zero => exact dvd_refl _
  | succ t ih => exact (sift_dvd _ _ _).trans ih

theorem sift_big (D : Words) (t : ℕ) (h : 1 < a) : 1 < sift D a t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have := Nat.gcd_pos_of_pos_left (D t) (Nat.zero_lt_of_lt ih)
    simp only [sift]
    split <;> omega

theorem sift_final (e : j < t) (pp : p.Prime) (d : p ∣ sift D a t) (v : p ∣ D j) :
    sift D a t ∣ D j := by
  induction t with
  | zero => omega
  | succ t ih =>
    have sd := sift_dvd D a t
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ e) with lt|rfl
    · exact sd.trans (ih lt (d.trans sd))
    · have ne : (sift D a j).gcd (D j) ≠ 1 := by
        intro eq
        have h := Nat.dvd_gcd (d.trans sd) v
        rw [eq] at h
        exact pp.ne_one (Nat.dvd_one.mp h)
      simp only [sift,if_neg ne]
      exact Nat.gcd_dvd_right _ _

theorem Short.degree_le (h : Short L n x) (hj : j < n) : degree L n x j ≤ L := by
  have v : (range (degree L n x j)).card ≤ (x j).divisors.card := by
    apply card_le_card_of_injOn (datum L n x j)
    · intro t ht
      obtain ⟨i,_,e⟩ := datum_spec hj (mem_range.mp ht)
      rw [e]
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,ne_of_gt (h.pos _ hj)⟩
    · exact fun a ha b hb e => datum_inj hj (mem_range.mp ha) (mem_range.mp hb) e
  rw [card_range] at v
  exact v.trans (h.dv _ hj)

theorem Short.peel (h : Short L n x) (hi : i < n) :
    Peels L (pick L n x) (x i) := by
  refine ⟨h.pos _ hi,h.lt _ hi,by simp [pick],?_⟩
  intro r dr lr
  have hit := anchor_hit (anchor_lt hi dr lr)
  rw [Nat.coprime_iff_gcd_eq_one] at hit
  have g := Nat.gcd_pos_of_pos_left (x (anchor n x r)) (Nat.zero_lt_of_lt lr)
  simp only [pick,if_pos lr]
  exact ⟨sift_big _ _ (by omega),(sift_start _ _ _).trans (Nat.gcd_dvd_left _ _)⟩

theorem Short.pick_whole (h : Short L n x) {r : ℕ} (hi : i < n) (dr : r ∣ x i) :
    Whole n x (pick L n x r) := by
  intro k hk
  by_cases lr : 1 < r
  · let j := anchor n x r
    have lj : j < n := anchor_lt hi dr lr
    let v := sift (datum L n x j) (r.gcd (x j)) (degree L n x j)
    have vs : v ∣ r.gcd (x j) := sift_start _ _ _
    simp only [pick,if_pos lr]
    change Solid v (x k)
    by_cases co : v.Coprime (x k)
    · exact Or.inl co
    obtain ⟨p,pp,dp,dk⟩ := Nat.Prime.not_coprime_iff_dvd.mp co
    have e : anchor n x p = j := anchor_mem lj pp (dp.trans (vs.trans (Nat.gcd_dvd_left _ _)))
      (dp.trans (vs.trans (Nat.gcd_dvd_right _ _)))
    obtain ⟨t,lt,et⟩ := datum_covers hk (h.pos k hk) (h.lt k hk) pp dk e
    have mem : p ∣ datum L n x j t := by
      rw [et]
      exact Nat.dvd_gcd dk (dp.trans (vs.trans (Nat.gcd_dvd_right _ _)))
    have ok := sift_final lt pp dp mem
    rw [et] at ok
    exact Or.inr (ok.trans (Nat.gcd_dvd_left _ _))
  · simp only [pick,if_neg lr]
    exact Or.inr (one_dvd _)

theorem Whole.pick_solid (v : Whole n x c) (hi : i < n) {r : ℕ} (dr : r ∣ x i)
    (s : Solid c r) (L : ℕ) : Solid c (pick L n x r) := by
  by_cases lr : 1 < r
  · have lj := anchor_lt hi dr lr
    simp only [pick,if_pos lr]
    apply (s.gcd (v _ lj)).sift'
    intro t lt
    obtain ⟨b,lb,eq⟩ := datum_spec lj lt
    rw [eq]
    exact (v _ lb).gcd (v _ lj)
  · simp only [pick,if_neg lr]
    exact Or.inl (Nat.coprime_one_right _)

theorem Short.label_whole (h : Short L n x) (hi : i < n) (t : ℕ) :
    Whole n x (label L n x i t) :=
  h.pick_whole hi (residual_start _ _ _ _)

theorem Short.label_solid (h : Short L n x) (hi : i < n) (v : Whole n x c) (t : ℕ) :
    Solid c (label L n x i t) := by
  have e : ∀ j, Solid c (residual L (pick L n x) (x i) j) := by
    intro j
    induction j with
    | zero => exact v _ hi
    | succ j ih =>
      rw [residual_step]
      exact ih.clean (v.pick_solid hi (residual_start _ _ _ _) ih L)
        ((h.peel hi).rpos j) ((h.peel hi).rlt j)
  exact v.pick_solid hi (residual_start _ _ _ _) (e t) L

theorem Short.disjoint (h : Short L n x) (hi : i < n) (hj : j < n) (t u : ℕ)
    (bad : ¬ (label L n x i t).Coprime (label L n x j u)) :
    label L n x i t = label L n x j u := by
  have e := (h.label_solid hj (h.label_whole hi t) u).resolve_left bad
  have f := (h.label_solid hi (h.label_whole hj u) t).resolve_left (fun c => bad c.symm)
  exact Nat.dvd_antisymm e f

end
end CopTri

/- RowSearch — Code for the first pass over a row, using its remainder table -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

structure Live (E : Ctx I) (L r : I → ℕ) (x : I → Words) : Prop extends Scale E L r where
  good : ∀ i, Short (L i) (size (L i)) (x i)
  atX : Each E 0 (fun i => size (L i)) x
  rem : Fast E 0 (fun i => remTab (side (L i)) (x i))

variable {L r : I → ℕ} {x P : I → Words} {i t : I → ℕ}

theorem Live.sub {f : J → I} (h : Live E L r x) (u : SubC E F f) :
    Live F (fun j => L (f j)) (fun j => r (f j)) (fun j => x (f j)) :=
  ⟨h.toScale.sub u,fun _ => h.good _,(fun w hj lt => h.atX (u.trans w) hj lt),h.rem.sub u⟩

def Picks (E : Ctx I) (L : I → ℕ) (x P : I → Words) :=
  ∀ {J : Type} {F : Ctx J} {f : J → I} {i a : J → ℕ}, SubC E F f →
    Fast F 0 i → (∀ j, i j < size (L (f j))) → Fast F 0 a →
    (∀ j, a j ∣ x (f j) (i j)) →
      Fast F 1025 (fun j => P (f j) (a j))

theorem Picks.sub {f : J → I} (p : Picks E L x P) (u : SubC E F f) :
    Picks F (fun j => L (f j)) (fun j => x (f j)) (fun j => P (f j)) :=
  fun v fi li fa e => p (u.trans v) fi li fa e

theorem Live.bound (h : Live E L r x) {a : I → ℕ} (li : ∀ j, i j < size (L j))
    (e : ∀ j, a j ∣ x j (i j)) : ∀ j, a j < 2 ^ L j :=
  fun j => (Nat.le_of_dvd ((h.good j).pos _ (li j)) (e j)).trans_lt ((h.good j).lt _ (li j))

theorem Live.find (h : Live E L r x) {a : I → ℕ} (fi : Fast E 0 i)
    (li : ∀ j, i j < size (L j)) (fa : Fast E 0 a) (e : ∀ j, a j ∣ x j (i j))
    (p : ∀ j, 1 < a j) :
    Fast E 1025 (fun j => anchor (size (L j)) (x j) (a j)) :=
  h.toScale.anchorF h.atX h.rem fi li fa (h.bound li e) e p

theorem Live.seeds (h : Live E L r x) :
    Picks E L x (fun j => seed (size (L j)) (x j)) := by
  intro J F f i a u fi li fa e
  have w := h.sub u
  apply (Fast.num F 1025 1).split (fa.relax (Nat.zero_le _))
  · intro D G g v p
    have z := w.sub v
    have fg := z.find (fi.sub v) (fun j => li _) (fa.sub v) (fun j => e _) p
    apply fg.bind
    intro H o k
    have a' := (fa.sub v).sub o
    have l (j : D) := anchor_lt (li (g j)) (e (g j)) (p j)
    have xj := z.atX o k l
    have m := a'.gcdF xj (z.get.sub o) (o.bnd z.toScale.lb)
      (fun j => w.bound li e (g j))
    exact (m.relax (by decide : 1 ≤ 1025)).cong (fun j => by simp only [seed,id_eq,if_pos (p j)])
  · intro D G g v p
    exact (Fast.num _ 1025 1).cong fun j => by simp only [seed,if_neg (not_lt.mpr (p j))]

theorem Live.res (h : Live E L r x) (p : Picks E L x P) (fi : Fast E 0 i)
    (li : ∀ j, i j < size (L j)) (ft : Fast E 0 t) (lt : ∀ j, t j ≤ L j) :
    Fast E 1026 (fun j => residual (L j) (P j) (x j (i j)) (t j)) := by
  have a := h.atX (.refl E) fi li
  have b : ∀ j, t j ≤ E.L j ^ 1 := fun j => (lt j).trans (h.toScale.lb j)
  apply ft.recur (a := fun j => residual (L j) (P j) (x j (i j))) (k := 1025) b
  · obtain ⟨d,hd⟩ := a.poly.nat
    exact ⟨d,fun j k _ => lt_of_le_of_lt
      (Nat.le_of_dvd ((h.good j).pos _ (li j)) (residual_start _ _ _ _)) (hd j)⟩
  · exact a.relax (Nat.zero_le _)
  · intro J F f b u _ _ hb
    have fp := p u (fi.sub u) (fun j => li _) hb (fun _ => residual_start _ _ _ _)
    apply fp.bind
    intro G v fv
    have o := u.trans v
    have s := (hb.sub v).stripF fv (h.get.sub o) (o.bnd h.toScale.lb)
      (fun j => lt_of_le_of_lt
        (Nat.le_of_dvd ((h.good (f j)).pos _ (li _)) (residual_start _ _ _ _)) ((h.good _).lt _ (li _)))
    exact (s.relax (by decide : 2 ≤ 1025)).cong (fun j => (residual_step _ _ _ _).symm)

theorem Scale.totalF (s : Scale E L r) : Fast E 0 (fun i => size (L i) * L i) :=
  s.sizeF.mul s.get

theorem Scale.totalB (s : Scale E L r) : ∀ i, size (L i) * L i ≤ E.L i ^ 2049 := by
  intro i
  rw [size_pow,s.eq]
  rw [← pow_succ,show (2048:ℕ)+1 = 2049 by decide]

theorem Live.visits (h : Live E L r x) :
    Each E 1026 (fun i => size (L i)*L i) (fun i => visit (L i) (size (L i)) (x i)) := by
  intro J F f m u fm lm
  have w := h.sub u
  have fi := fm.div w.get
  have li (j : J) := (Nat.div_lt_iff_lt_mul (w.toScale.pos j)).mpr (lm j)
  have ft := fm.mod w.get
  have lt (j : J) := (Nat.mod_lt (m j) (w.toScale.pos j)).le
  have rr := w.res (P := fun j => seed (size (L (f j))) (x (f j))) w.seeds fi li ft lt
  apply rr.bind
  intro G v fr
  have z := w.sub v
  let y (j : J) := residual (L (f j)) (seed (size (L (f j))) (x (f j)))
    (x (f j) (m j / L (f j))) (m j % L (f j))
  have r0 : Fast G 0 y := fr
  have dr (j : J) : y j ∣ x (f j) (m j / L (f j)) := residual_start _ _ _ _
  apply (Fast.num _ 1026 1).split (r0.relax (Nat.zero_le _))
  · intro D H g o p
    have zz := z.sub o
    have jj := (fi.sub v).sub o
    have fj := zz.find jj (fun j => li _) (r0.sub o) (fun j => dr _) p
    apply fj.cache (by decide : 1025 ≤ 1026)
    intro T e fk
    have l (j : D) := anchor_lt (li (g j)) (dr (g j)) (p j)
    have x1 := zz.atX e (jj.sub e) (fun _ => li _)
    have x2 := zz.atX e fk l
    have d := x1.gcdF x2 (zz.get.sub e) (e.bnd zz.toScale.lb)
      (fun t => (zz.good _).lt _ (li _))
    refine (((fk.relax (by decide : 0 ≤ 1)).pair d).relax (by decide : 1 ≤ 1026)).cong ?_
    intro j
    simp only [visit]
    exact (if_pos (p j)).symm
  · intro D H g o p
    refine ((((z.toScale.sizeF.sub o).pair (Fast.const _ 0))).relax (Nat.zero_le 1026)).cong ?_
    intro j
    simp only [visit]
    exact (if_neg (not_lt.mpr (p j))).symm

end CopTri

/- FactorFast — Retain one copy of each record, refine the labels and store them -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

structure Active (E : Ctx I) (L r : I → ℕ) (x : I → Words) : Prop extends Live E L r x where
  vs : Each E 0 (fun i => size (L i)*L i) (fun i => visit (L i) (size (L i)) (x i))
  index : Fast E 0 (fun i => dict (size (L i)*L i) (chosen (L i) (size (L i)) (x i)))

variable {L r : I → ℕ} {x : I → Words} {i t : I → ℕ}

theorem Active.sub {f : J → I} (h : Active E L r x) (u : SubC E F f) :
    Active F (fun j => L (f j)) (fun j => r (f j)) (fun j => x (f j)) :=
  ⟨h.toLive.sub u,(fun w hj lt => h.vs (u.trans w) hj lt),h.index.sub u⟩

theorem Live.prepare {a : I → α} (h : Live E L r x)
    (body : ∀ {F : Ctx I}, SubC E F id → Active F L r x → Fast F 4064 a) :
    Fast E 4064 a := by
  have s := h.toScale
  apply s.totalF.memo (a := fun i => visit (L i) (size (L i)) (x i)) s.totalB
    (k := 1026) h.visits (by decide)
  intro F u v
  have m : Each F 0 (fun i => size (L i)*L i) (fun i => marked (L i) (size (L i)) (x i)) := by
    intro J G f j o fj lj
    have z := v o fj lj
    exact z.fst.zip z.snd
  have m' := (s.totalF.sub u).dictF (a := fun i => marked (L i) (size (L i)) (x i))
    (u.bnd s.totalB) (k := 0) m
  apply m'.cache (by decide : 2049+0 ≤ 4064)
  intro G w md
  have e := u.trans w
  have c : Each G 0 (fun i => size (L i)*L i) (fun i => chosen (L i) (size (L i)) (x i)) := by
    intro J T f b z fb lb
    have p := (md.sub z).placeF fb lb
    have y := v (w.trans z) fb lb
    exact p.iteEQ (Fast.const _ 0) y.fst (s.sizeF.sub (e.trans z))
  have cf := (s.totalF.sub e).dictF (a := fun i => chosen (L i) (size (L i)) (x i))
    (e.bnd s.totalB) (k := 0) c
  apply cf.cache (by decide : 2049+0 ≤ 4064)
  intro H j fc
  exact body (e.trans j) ⟨h.sub (e.trans j),fun z fj lt => v ((w.trans j).trans z) fj lt,fc⟩

theorem Active.degF (h : Active E L r x) (fi : Fast E 0 i) :
    Fast E 0 (fun t => degree (L t) (size (L t)) (x t) (i t)) :=
  h.index.freqF h.toScale.totalF fi

theorem Active.dF (h : Active E L r x) (fi : Fast E 0 i) (ft : Fast E 0 t)
    (lt : ∀ j, t j < degree (L j) (size (L j)) (x j) (i j)) :
    Fast E 0 (fun j => datum (L j) (size (L j)) (x j) (i j) (t j)) := by
  have k := h.index.whichF h.toScale.totalF fi ft
  exact (h.vs (.refl E) k (fun j => (which_mem (lt j)).1)).snd

theorem Fast.siftF {n a : I → ℕ} {D : I → Words}
    (s : Scale E L r) (fn' : Fast E 0 n) (bn : ∀ j, n j ≤ L j)
    (fa : Fast E 0 a) (pa : ∀ j, 1 < a j) (ba : ∀ j, a j < 2 ^ L j)
    (v : Each E 0 n D) : Fast E 2 (fun j => sift (D j) (a j) (n j)) := by
  apply fn'.recur (a := fun j => sift (D j) (a j)) (k := 1)
    (fun j => (bn j).trans (s.lb j))
  · obtain ⟨d,hd⟩ := fa.poly.nat
    exact ⟨d,fun j k _ => (Nat.le_of_dvd (Nat.zero_lt_of_lt (pa j))
      (sift_start _ _ _)).trans_lt (hd j)⟩
  · exact fa.relax (by decide)
  · intro J F f b u hb lt w
    have hh := v u hb lt
    have g := w.gcdF hh (s.get.sub u) (u.bnd s.lb)
      (fun j => (Nat.le_of_dvd (Nat.zero_lt_of_lt (pa _)) (sift_start _ _ _)).trans_lt (ba _))
    exact (g.iteEQ (num _ _ 1) (w.relax (Nat.zero_le _)) g).cong (fun _ => by rw [sift])

theorem Active.select (h : Active E L r x) :
    Picks E L x (fun j => pick (L j) (size (L j)) (x j)) := by
  intro J F f j a u fj lj fa dr
  have w := h.sub u
  apply (Fast.num F 1025 1).split (fa.relax (Nat.zero_le _))
  · intro D G g o p
    have z := w.sub o
    have fk := z.toLive.find (fj.sub o) (fun i => lj _) (fa.sub o) (fun i => dr _) p
    apply fk.bind
    intro H v k
    have w' := z.sub v
    have lk (i : D) := anchor_lt (lj (g i)) (dr (g i)) (p i)
    have val := w'.atX (.refl H) k lk
    have start := (fa.sub (o.trans v)).gcdF val w'.get w'.toScale.lb
      (fun i => w.toLive.bound lj dr (g i))
    apply start.cache (by decide : 1 ≤ 1025)
    intro T e b
    have s := w'.sub e
    have bd (i : D) := (s.good i).degree_le (lk i)
    have ps (i : D) : 1 < (a (g i)).gcd
        (x (f (g i)) (anchor (size (L (f (g i)))) (x (f (g i))) (a (g i)))) := by
      have ne := anchor_hit (lk i)
      rw [Nat.coprime_iff_gcd_eq_one] at ne
      have hp := Nat.gcd_pos_of_pos_left
        (x (f (g i)) (anchor (size (L (f (g i)))) (x (f (g i))) (a (g i))))
        (Nat.zero_lt_of_lt (p i))
      omega
    have g0 := s.degF (k.sub e)
    have sf : Fast T 2 (fun i => sift
        (datum (L (f (g i))) (size (L (f (g i)))) (x (f (g i)))
          (anchor (size (L (f (g i)))) (x (f (g i))) (a (g i))))
        ((a (g i)).gcd (x (f (g i)) (anchor (size (L (f (g i)))) (x (f (g i))) (a (g i)))))
        (degree (L (f (g i))) (size (L (f (g i)))) (x (f (g i)))
          (anchor (size (L (f (g i)))) (x (f (g i))) (a (g i))))) := by
      apply Fast.siftF s.toScale g0 bd b ps
        (fun i => (Nat.gcd_le_left _ (Nat.zero_lt_of_lt (p i))).trans_lt
          (w.toLive.bound lj dr (g i)))
      intro U V l t y ft lt
      exact (s.sub y).dF ((k.sub e).sub y) ft lt
    exact (sf.relax (by decide : 2 ≤ 1025)).cong (fun i => by simp only [pick,if_pos (p i)])
  · intro D G g o p
    exact (Fast.num _ 1025 1).cong fun i => by simp only [pick,if_neg (not_lt.mpr (p i))]

theorem Active.lab (h : Active E L r x)
    (fi : Fast E 0 i) (li : ∀ j, i j < size (L j))
    (ft : Fast E 0 t) (lt : ∀ j, t j < L j) :
    Fast E 1026 (fun j => label (L j) (size (L j)) (x j) (i j) (t j)) := by
  have m := h.toLive.res (P := fun j => pick (L j) (size (L j)) (x j))
    h.select fi li ft (fun j => (lt j).le)
  apply m.bind
  intro F u hv
  exact (h.select u (fi.sub u) li hv (fun _ => residual_start _ _ _ _)).relax (by decide)

def allLab (L : ℕ) (x : Words) :=
  vec (size L) fun i => vec L (label L (size L) x i)

theorem Scale.labs {B : I → ℕ} (s : Scale E L r) (b : Fast E 0 B)
    (h : ∀ i, Row (size (L i)) (B i) (x i)) (a : Each E 0 (fun i => size (L i)) x)
    (q : ∀ i, Short (L i) (size (L i)) (x i)) :
    Fast E 4064 (fun i => allLab (L i) (x i)) := by
  apply (s.remF b h a).bind
  intro F v rem
  have w : Live F L r x := ⟨s.sub v,q,fun u hj lt => a (v.trans u) hj lt,rem⟩
  apply w.prepare
  intro G u z
  have e := v.trans u
  unfold allLab vec
  apply Fast.relax (k := 2048 + (1+1026)) _ (by decide)
  apply (s.sizeF.sub e).tab (k := 1+1026) (e.bnd s.sb)
  intro J H f i o fi li
  have d := e.trans o
  apply (s.get.sub d).tab (k := 1026) (d.bnd s.lb)
  intro D T g t l ft lt
  exact (z.sub (o.trans l)).lab (fi.sub l) (fun j => li _) ft lt

theorem Fast.labAt (h : Fast E 0 (fun j => allLab (L j) (x j))) (fi : Fast E 0 i)
    (li : ∀ j, i j < size (L j)) (ft : Fast E 0 t) (lt : ∀ j, t j < L j) :
    Fast E 0 (fun j => label (L j) (size (L j)) (x j) (i j) (t j)) := by
  unfold allLab at h
  exact (h.vget fi li).vget ft lt

end CopTri

/- Products — Binary masks give distinct divisors and the alternating sum for a subset -/
namespace CopTri
open Finset

def rest (f : Words) (i : ℕ) := f (i+1)
def bit (m i : ℕ) := m / 2^i % 2

def combo (f : Words) (t m : ℕ) :=
  ∏ i ∈ range t, if bit m i = 0 then 1 else f i

def parity {A : Type} [CommRing A] (t m : ℕ) : A :=
  ∏ i ∈ range t, if bit m i = 0 then 1 else -1

theorem bit_succ (m i : ℕ) : bit m (i+1) = bit (m/2) i := by
  rw [bit,bit,pow_succ',Nat.div_div_eq_div_mul]

theorem combo_step (f : Words) (t m : ℕ) :
    combo f (t+1) m = (if m%2 = 0 then 1 else f 0) * combo (rest f) t (m/2) := by
  unfold combo rest
  rw [prod_range_succ',Nat.mul_comm]
  simp only [bit_succ,show bit m 0 = m%2 by simp [bit]]

theorem combo_flat (f : Words) (t m : ℕ) {d : ℕ} (hd : d < 2) :
    combo f (t+1) (2*m+d) = (if d = 0 then 1 else f 0) * combo (rest f) t m := by
  rw [combo_step,divFlat hd,modFlat hd]

theorem parity_step {A : Type} [CommRing A] (t m : ℕ) {d : ℕ} (hd : d < 2) :
    parity (A := A) (t+1) (2*m+d) =
      (if d = 0 then 1 else -1) * parity (A := A) t m := by
  unfold parity
  rw [prod_range_succ',mul_comm]
  simp only [bit_succ,divFlat hd,show bit (2*m+d) 0 = d by
    simp only [bit,pow_zero,Nat.div_one,modFlat hd]]

structure Clean (f : Words) (t : ℕ) : Prop where
  gt : ∀ i < t, 1 < f i
  apart : ∀ i j, i < j → j < t → (f i).Coprime (f j)

variable {f g : Words} {t u m n a b : ℕ}

theorem Clean.tail (h : Clean f (t+1)) : Clean (rest f) t :=
  ⟨fun i l => h.gt (i+1) (Nat.succ_lt_succ l),
    fun i j l v => h.apart (i+1) (j+1) (Nat.succ_lt_succ l) (Nat.succ_lt_succ v)⟩

theorem Clean.avoid (h : Clean f (t+1)) (m : ℕ) : (f 0).Coprime (combo (rest f) t m) := by
  rw [combo,cp_prod]
  intro i li
  split
  · exact Nat.coprime_one_right _
  · exact h.apart _ _ (Nat.succ_pos _) (Nat.succ_lt_succ li)

theorem Clean.dvd (h : Clean f t) (e : ∀ i < t, f i ∣ a) (m : ℕ) :
    combo f t m ∣ a := by
  induction t generalizing f m with
  | zero => simp [combo]
  | succ t ih =>
    rw [combo_step]
    have v := ih h.tail (fun i l => e _ (Nat.succ_lt_succ l)) (m/2)
    split
    · rw [one_mul]; exact v
    · exact (h.avoid _).mul_dvd_of_dvd_of_dvd (e 0 (Nat.succ_pos _)) v

theorem Clean.inj (h : Clean f t) (lm : m < 2^t) (ln : n < 2^t)
    (e : combo f t m = combo f t n) : m = n := by
  induction t generalizing f m n with
  | zero => simp only [pow_zero] at lm ln; omega
  | succ t ih =>
    rw [pow_succ] at lm ln
    have r := ih h.tail ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr lm)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr ln)
    rw [combo_step,combo_step f] at e
    have big := h.gt 0 (Nat.succ_pos _)
    by_cases p : m%2 = 0 <;> by_cases q : n%2 = 0
    · rw [if_pos p,if_pos q,one_mul,one_mul] at e
      have := r e
      omega
    · rw [if_pos p,if_neg q,one_mul] at e
      have eq := (h.avoid (m/2)).eq_one_of_dvd (e.symm ▸ Nat.dvd_mul_right _ _)
      omega
    · rw [if_neg p,if_pos q,one_mul] at e
      have eq := (h.avoid (n/2)).eq_one_of_dvd (e ▸ Nat.dvd_mul_right _ _)
      omega
    · rw [if_neg p,if_neg q] at e
      have := r (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt big) e)
      omega

theorem Clean.count (h : Clean f t) (ha : 0 < a) (e : ∀ i < t, f i ∣ a) :
    2 ^ t ≤ a.divisors.card := by
  rw [← card_range (2^t)]
  exact card_le_card_of_injOn (combo f t)
    (fun i _ => Nat.mem_divisors.mpr ⟨h.dvd e i, ne_of_gt ha⟩)
    (fun i hi j hj eq => h.inj (mem_range.mp hi) (mem_range.mp hj) eq)

def Made (f : Words) (t s : ℕ) := ∃ m < 2^t, combo f t m = s

theorem Made.one (f : Words) (t : ℕ) : Made f t 1 :=
  ⟨0,Nat.pow_pos (by decide),by simp [combo,bit]⟩

theorem Made.front (f : Words) {d : ℕ} (hd : d < 2) (e : Made (rest f) t a) :
    Made f (t+1) ((if d = 0 then 1 else f 0)*a) := by
  obtain ⟨m,hm,rfl⟩ := e
  exact ⟨2*m+d,by rw [pow_succ]; exact flatLt hm hd,combo_flat _ _ _ hd⟩

theorem Made.times (e : Made f t b) (ha : 1 < a) (cp : a.Coprime b)
    (w : ∃ j < t, f j = a) : Made f t (a*b) := by
  induction t generalizing f b with
  | zero => obtain ⟨i,hi,_⟩ := w; omega
  | succ t ih =>
    obtain ⟨m,lm,rfl⟩ := e
    rw [pow_succ] at lm
    have ex : Made (rest f) t (combo (rest f) t (m/2)) :=
      ⟨_,(Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr lm,rfl⟩
    rw [combo_step] at cp ⊢
    obtain ⟨j,hj,ej⟩ := w
    rcases j with _|j
    · have z : m%2 = 0 := by
        by_contra ne
        rw [if_neg ne,ej] at cp
        have := cp.eq_one_of_dvd (Nat.dvd_mul_right _ _)
        omega
      rw [if_pos z,one_mul,← ej]
      simpa using Made.front f (by decide : 1 < 2) ex
    · have w' : ∃ j < t, rest f j = a := ⟨j,Nat.lt_of_succ_lt_succ hj,ej⟩
      have u := ih ex (Nat.coprime_mul_iff_right.mp cp).2 w'
      rw [mul_left_comm]
      exact Made.front f (Nat.mod_lt m (by decide : 0 < 2)) u

theorem Clean.move (h : Clean f t) (d : combo f t m ∣ b)
    (w : ∀ i < t, f i ∣ b → ∃ j < u, g j = f i) : Made g u (combo f t m) := by
  induction t generalizing f m with
  | zero => simpa [combo] using Made.one g u
  | succ t ih =>
    rw [combo_step] at d ⊢
    have e := ih h.tail ((Nat.dvd_mul_left _ _).trans d)
      (fun i l v => w _ (Nat.succ_lt_succ l) v)
    by_cases hm : m%2=0
    · simpa [hm] using e
    · rw [if_neg hm] at d ⊢
      exact e.times (h.gt _ (Nat.succ_pos _)) (h.avoid _)
        (w 0 (Nat.succ_pos _) ((Nat.dvd_mul_right _ _).trans d))

theorem gcd_pair_dvd {a b x : ℕ} (h : a.Coprime b) :
    a*b ∣ x ↔ a ∣ x ∧ b ∣ x :=
  ⟨fun d => ⟨(Nat.dvd_mul_right _ _).trans d,(Nat.dvd_mul_left _ _).trans d⟩,
    fun d => h.mul_dvd_of_dvd_of_dvd d.1 d.2⟩

theorem Clean.signSum {A : Type} [CommRing A] (h : Clean f t) (x : ℕ) :
    (∑ m ∈ range (2^t), if combo f t m ∣ x then (parity t m : A) else 0) =
      if (∀ i < t, ¬ f i ∣ x) then 1 else 0 := by
  induction t generalizing f with
  | zero => simp [combo,parity]
  | succ t ih =>
    rw [pow_succ,sumBlocks]
    have zz : (∀ i < t+1, ¬ f i ∣ x) ↔ (¬ f 0 ∣ x) ∧ ∀ i < t, ¬ rest f i ∣ x := by
      constructor
      · exact fun r => ⟨r 0 (Nat.succ_pos _),fun i l => r _ (Nat.succ_lt_succ l)⟩
      · rintro ⟨h0,h1⟩ (_|i) l
        · exact h0
        · exact h1 i (Nat.lt_of_succ_lt_succ l)
    rw [if_congr zz rfl rfl]
    by_cases e : f 0 ∣ x
    · rw [if_neg (by simp [e])]
      apply sum_eq_zero
      intro i _
      rw [sum2,combo_flat _ _ _ (by decide : 0<2),combo_flat _ _ _ (by decide : 1<2),
        parity_step _ _ (by decide : 0<2),parity_step _ _ (by decide : 1<2)]
      by_cases d : combo (rest f) t i ∣ x <;> simp [gcd_pair_dvd (h.avoid i),e,d]
    · simp only [not_false_eq_true,e,true_and]
      rw [← ih h.tail]
      apply sum_congr rfl
      intro i _
      rw [sum2,combo_flat _ _ _ (by decide : 0<2),combo_flat _ _ _ (by decide : 1<2),
        parity_step _ _ (by decide : 0<2),parity_step _ _ (by decide : 1<2)]
      simp [gcd_pair_dvd (h.avoid i),e]

end CopTri

/- Labels — Shared labels detect shared primes. A zero key contributes zero. -/
namespace CopTri
open Finset

def lenF (L n : ℕ) (x : Words) (i : ℕ) :=
  seek (fun t => if 1 < label L n x i t then 1 else 0) L

def masks (L n : ℕ) (x : Words) (i : ℕ) := 2 ^ lenF L n x i
def token (L n : ℕ) (x : Words) (i m : ℕ) :=
  if m < masks L n x i then combo (label L n x i) (lenF L n x i) m else 0

def keyAt (L n : ℕ) (x : Words) (t : ℕ) := token L n x (t/L) (t%L)

def chk {A : Type} [CommRing A] (s z : ℕ) : A :=
  if 0 < s then if s ∣ z then 1 else 0 else 0

def cop {A : Type} [CommRing A] (x : Words) (i j : ℕ) : A :=
  if (x i).Coprime (x j) then 1 else 0

def wing {A : Type} [CommRing A] (L n : ℕ) (x : Words) (i j m : ℕ) : A :=
  parity (lenF L n x i) m * chk (token L n x i m) (x j)

variable {L n i j m t : ℕ} {x : Words}

theorem len_le (L n : ℕ) (x : Words) (i : ℕ) : lenF L n x i ≤ L := (seek_spec _ _).1

theorem label_gt (lt : t < lenF L n x i) : 1 < label L n x i t := by
  by_contra h
  have w := (seek_spec (fun t => if 1 < label L n x i t then 1 else 0) L).2.2 t
    (lt.trans_le (len_le _ _ _ _)) (by simp [h])
  exact (not_le.mpr lt) w

theorem Short.label_early (h : Short L n x) (hi : i < n) (ht : t < L)
    (gt : 1 < label L n x i t) : t < lenF L n x i := by
  by_contra! bad
  have v := h.peel hi
  have e := (v.nontriv _).mpr (v.early bad ((v.nontriv _).mp gt))
  have f := (seek_spec (fun t => if 1 < label L n x i t then 1 else 0) L).2.1 (bad.trans_lt ht)
  exact f (if_pos e)

theorem Short.clean (h : Short L n x) (hi : i < n) :
    Clean (label L n x i) (lenF L n x i) :=
  ⟨fun _ lt => label_gt lt,fun _ _ e _ => (h.peel hi).coprime e⟩

theorem Short.mask_le (h : Short L n x) (hi : i < n) : masks L n x i ≤ L :=
  ((h.clean hi).count (h.pos _ hi) (fun t _ => (h.peel hi).part_start t)).trans (h.dv _ hi)

theorem Short.combo_dvd (h : Short L n x) (hi : i < n) (t m : ℕ) (lt : t ≤ lenF L n x i) :
    combo (label L n x i) t m ∣ x i := by
  have c := h.clean hi
  have d : Clean (label L n x i) t :=
    ⟨fun _ b => c.gt _ (b.trans_le lt),fun _ _ e b => c.apart _ _ e (b.trans_le lt)⟩
  exact d.dvd (fun j _ => (h.peel hi).part_start j) _

theorem Short.combo_pos (h : Short L n x) (hi : i < n) (m : ℕ) :
    0 < combo (label L n x i) (lenF L n x i) m :=
  Nat.pos_of_dvd_of_pos (h.combo_dvd hi _ _ le_rfl) (h.pos _ hi)

theorem Short.label_in (h : Short L n x) (hi : i < n) (hj : j < n)
    (ht : t < lenF L n x i) (d : label L n x i t ∣ x j) :
    ∃ u < lenF L n x j, label L n x j u = label L n x i t := by
  have gt := label_gt ht
  obtain ⟨p,pp,hp⟩ := Nat.exists_prime_and_dvd (ne_of_gt gt)
  obtain ⟨u,lt,hu⟩ := (h.peel hj).covers pp (hp.trans d)
  have gu := pp.one_lt.trans_le (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos ((h.peel hj).part_start u) (h.pos _ hj)) hu)
  exact ⟨u,h.label_early hj lt gu,h.disjoint hj hi u t
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,hu,hp⟩)⟩

theorem Short.none_iff (h : Short L n x) (hi : i < n) (hj : j < n) :
    (∀ t < lenF L n x i, ¬ label L n x i t ∣ x j) ↔ (x i).Coprime (x j) := by
  constructor
  · intro f
    by_contra bad
    obtain ⟨p,pp,pi,pj⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    obtain ⟨t,lt,pt⟩ := (h.peel hi).covers pp pi
    have gt := pp.one_lt.trans_le (Nat.le_of_dvd
      (Nat.pos_of_dvd_of_pos ((h.peel hi).part_start t) (h.pos _ hi)) pt)
    exact f t (h.label_early hi lt gt) ((h.label_whole hi t j hj).resolve_left
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pt,pj⟩))
  · intro c t lt d
    exact (ne_of_gt (label_gt lt)) (Nat.eq_one_of_dvd_coprimes c ((h.peel hi).part_start t) d)

theorem Short.token_dvd (h : Short L n x) (hi : i < n) (e : 0 < token L n x i m) :
    token L n x i m ∣ x i := by
  unfold token at e ⊢
  split
  · exact h.combo_dvd hi _ _ le_rfl
  · split at e <;> omega

theorem Short.token_move (h : Short L n x) (hi : i < n) (hj : j < n)
    (p : 0 < token L n x i m) (e : token L n x i m ∣ x j) :
    ∃ s < L, token L n x j s = token L n x i m := by
  by_cases b : m < masks L n x i
  · rw [token,if_pos b] at e ⊢
    obtain ⟨s,l,hs⟩ := (h.clean hi).move e (fun _ lt d => h.label_in hi hj lt d)
    have sl : s < masks L n x j := l
    exact ⟨s,sl.trans_le (h.mask_le hj),by rw [token,if_pos sl,hs]⟩
  · simp [token,b] at p

theorem Short.token_inj (h : Short L n x) (hi : i < n) {a b : ℕ}
    (p : 0 < token L n x i a) (e : token L n x i a = token L n x i b) : a = b := by
  have k (u : ℕ) (pos : 0 < token L n x i u) : u < masks L n x i := by
    by_contra w
    simp [token,w] at pos
  have fa := k _ p
  have fb := k b (e ▸ p)
  rw [token,token,if_pos fa,if_pos fb] at e
  exact (h.clean hi).inj fa fb e

theorem key_flat (x : Words) (i n : ℕ) (hm : m < L) :
    keyAt L n x (L*i+m) = token L n x i m := by rw [keyAt,divFlat hm,modFlat hm]

theorem Short.expand {A : Type} [CommRing A] (h : Short L n x) (hi : i < n) (hj : j < n) :
    (∑ m ∈ range L, wing L n x i j m) = (cop x i j : A) := by
  have b := h.mask_le hi
  have cp := (h.clean hi).signSum (A := A) (x j)
  rw [if_congr (h.none_iff hi hj) rfl rfl] at cp
  unfold cop
  rw [← cp]
  have ss : range (masks L n x i) ⊆ range L := range_mono b
  rw [← sum_subset ss (f := fun m => wing (A := A) L n x i j m)]
  · apply sum_congr rfl
    intro m hm
    rw [wing,token,if_pos (mem_range.mp hm),chk,if_pos (h.combo_pos hi _)]
    split <;> simp
  · intro m _ hm
    have e : ¬ m < masks L n x i := fun lt => hm (mem_range.mpr lt)
    simp [wing,token,e,chk]

end CopTri

/- Heavy — Rank frequent keys locally and separate the two arguments of each test -/
namespace CopTri
open Finset

def heads (M T : ℕ) (a : Words) (j : ℕ) :=
  if place a j = 0 then if T < freq M a (a j) then 1 else 0 else 0

def total (M T : ℕ) (a : Words) := freq M (heads M T a) 1

def representative (M T : ℕ) (a : Words) (u : ℕ) :=
  whichIdx M (heads M T a) 1 u

def ranked (M T : ℕ) (a : Words) (u : ℕ) := a (representative M T a u)

section
variable {M T H i s u v : ℕ} {a : Words}

theorem head_iff :
    heads M T a i = 1 ↔ place a i = 0 ∧ T < freq M a (a i) := by
  by_cases e : place a i = 0 <;> simp [heads,e]

theorem head_rep (h : u < total M T a) :
    representative M T a u < M ∧ place a (representative M T a u) = 0 ∧
      T < freq M a (ranked M T a u) := by
  obtain ⟨l,e,_⟩ := which_mem h
  exact ⟨l,head_iff.mp e⟩

theorem rank_unique (hu : u < total M T a) (hv : v < total M T a)
    (e : ranked M T a u = ranked M T a v) : u = v := by
  have h := place_inj (a := a) (i := representative M T a u) (j := representative M T a v) e ((head_rep hu).2.1.trans (head_rep hv).2.1.symm)
  exact (which_mem hu).2.2.symm.trans
    ((congrArg (place (heads M T a)) h).trans (which_mem hv).2.2)

theorem rank_present (h : T < freq M a s) : ∃ u < total M T a, ranked M T a u = s := by
  obtain ⟨j,lj,eq,z⟩ := first_occ (Nat.zero_lt_of_lt h)
  have jj : heads M T a j = 1 := head_iff.mpr ⟨z,by rw [eq]; exact h⟩
  have w := freq_lt (heads M T a) lj
  rw [jj] at w
  refine ⟨_,w,?_⟩
  unfold ranked representative
  have r := which_place (heads M T a) lj
  rw [jj] at r
  rw [r,eq]

theorem total_le (a : Words) (h : M ≤ H*T) (p : 0 < T) : total M T a ≤ H := by
  let v := total M T a
  have e : (∑ u ∈ range v, T) ≤ ∑ u ∈ range v, freq M a (ranked M T a u) :=
    sum_le_sum (fun u hu => (head_rep (mem_range.mp hu)).2.2.le)
  have inj : Set.InjOn (ranked M T a) (↑(range v)) :=
    fun _ hx _ hy => rank_unique (mem_range.mp hx) (mem_range.mp hy)
  have le := freq_sum_le M a ((range v).image (ranked M T a))
  rw [sum_image inj] at le
  have mul : v*T ≤ H*T := by simpa using (e.trans le).trans h
  exact Nat.le_of_mul_le_mul_right mul p

theorem select_rank {A : Type} [AddCommMonoid A] (y : A) (cap : total M T a ≤ H) (x : ℕ) :
    (∑ u ∈ range H, if u < total M T a then
      (if ranked M T a u = x then y else 0) else 0) =
    if T < freq M a x then y else 0 := by
  by_cases f : T < freq M a x
  · obtain ⟨u,l,e⟩ := rank_present f
    rw [if_pos f, sum_eq_single_of_mem u (mem_range.mpr (l.trans_le cap))]
    · rw [if_pos l,if_pos e]
    · intro v _ ne
      split
      · rename_i hv
        exact if_neg fun g => ne (rank_unique hv l (g.trans e.symm))
      · rfl
  · rw [if_neg f]
    apply sum_eq_zero
    intro u _
    split
    · rename_i hu
      apply if_neg
      intro eq
      apply f
      rw [← eq]
      exact (head_rep hu).2.2
    · rfl
end

def frequent {A : Type} [CommRing A] (L n T : ℕ) (x : Words) (i j : ℕ) : A :=
  ∑ m ∈ range L, if T < freq (n*L) (keyAt L n x) (token L n x i m)
    then wing L n x i j m else 0

def rare {A : Type} [CommRing A] (L n T : ℕ) (x : Words) (i j : ℕ) : A :=
  ∑ m ∈ range L, if T < freq (n*L) (keyAt L n x) (token L n x i m)
    then 0 else wing L n x i j m

def outW {A : Type} [CommRing A] (L n T : ℕ) (x : Words) (i u : ℕ) : A :=
  let a := keyAt L n x
  if u < total (n*L) T a then
    ∑ m ∈ range L, if ranked (n*L) T a u = token L n x i m
      then parity (lenF L n x i) m else 0
  else 0

def inW {A : Type} [CommRing A] (L n T : ℕ) (x : Words) (i u : ℕ) : A :=
  let a := keyAt L n x
  if u < total (n*L) T a then chk (ranked (n*L) T a u) (x i) else 0

variable {A : Type} [CommRing A] {L n T H i j : ℕ} {x : Words}

theorem Short.partition (h : Short L n x) (hi : i < n) (hj : j < n) (T : ℕ) :
    (cop x i j : A) = frequent L n T x i j + rare L n T x i j := by
  rw [← h.expand hi hj,frequent,rare,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  split <;> simp

theorem lowRank (L n T H : ℕ) (x : Words) (i j : ℕ)
    (c : n*L ≤ H*T) (pt : 0 < T) :
    (frequent L n T x i j : A) = ∑ u ∈ range H, outW L n T x i u * inW L n T x j u := by
  let a := keyAt L n x
  have b := total_le a c pt
  have f (u : ℕ) : (outW L n T x i u : A) * inW L n T x j u =
      ∑ m ∈ range L, if u < total (n*L) T a then
        (if ranked (n*L) T a u = token L n x i m then (wing L n x i j m : A) else 0)
        else 0 := by
    by_cases e : u < total (n*L) T a
    · simp only [outW,inW,show keyAt L n x = a from rfl,if_pos e,sum_mul]
      apply sum_congr rfl
      intro m _
      by_cases eq : ranked (n*L) T a u = token L n x i m
      · rw [if_pos eq,if_pos eq,wing,eq]
      · rw [if_neg eq,if_neg eq,zero_mul]
    · simp [outW,inW,show keyAt L n x = a from rfl,e]
  simp only [f]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => (select_rank (wing L n x i j m) b _).symm

def cutoff (L : ℕ) := L^2037
def ranks (L : ℕ) := L^12
theorem rank_capacity (L : ℕ) : size L * L ≤ ranks L * cutoff L := by
  rw [size_pow,ranks,cutoff,← pow_succ,← pow_add]
theorem cutoff_pos {L : ℕ} (e : 0 < L) : 0 < cutoff L := by
  unfold cutoff
  exact pow_pos e 2037

end CopTri

/- Light — Enumerate occurrences of rare keys with an exact multiplicity check -/
namespace CopTri
open Finset
variable {A : Type} [CommRing A]

def contributions (L n T : ℕ) (x : Words) (i m : ℕ) (g : ℕ → A) :=
  let s := token L n x i m
  let a := keyAt L n x
  let d := freq (n*L) a s
  ∑ e ∈ range T, if T < d then 0 else if e < d then
    let j := whichIdx (n*L) a s e / L
    wing L n x i j m * g j
  else 0

def gather (L n T : ℕ) (x : Words) (i : ℕ) (g : ℕ → A) :=
  ∑ m ∈ range L, contributions L n T x i m g

variable {L n T i : ℕ} {x : Words}

theorem Short.expand_bucket (h : Short L n x) (hi : i < n) (m : ℕ) (g : ℕ → A) :
    (∑ t ∈ bucket (n*L) (keyAt L n x) (token L n x i m),
      wing L n x i (t/L) m * g (t/L)) =
    ∑ j ∈ range n, wing L n x i j m * g j := by
  rw [bucket,sum_filter,sumBlocks]
  apply sum_congr rfl
  intro j hj
  have lj := mem_range.mp hj
  have e : (∑ k ∈ range L,
        if keyAt L n x (L*j+k) = token L n x i m then
          wing L n x i ((L*j+k)/L) m * g ((L*j+k)/L) else 0) =
      ∑ k ∈ range L, if token L n x j k = token L n x i m then
        wing L n x i j m * g j else 0 := by
    apply sum_congr rfl
    intro k hk
    rw [key_flat _ _ _ (mem_range.mp hk),divFlat (mem_range.mp hk)]
  rw [e]
  by_cases p : 0 < token L n x i m
  · by_cases d : token L n x i m ∣ x j
    · obtain ⟨k,hk,eq⟩ := h.token_move hi lj p d
      rw [sum_eq_single_of_mem k (mem_range.mpr hk),if_pos eq]
      intro b _ ne
      apply if_neg
      intro eb
      have q : 0 < token L n x j b := by rw [eb]; exact p
      exact ne (h.token_inj lj q (eb.trans eq.symm))
    · simp [wing,chk,p,d]
  · simp [wing,chk,p]

theorem Short.one_light (h : Short L n x) (hi : i < n) (m T : ℕ) (g : ℕ → A) :
    contributions L n T x i m g =
      ∑ j ∈ range n, (if T < freq (n*L) (keyAt L n x) (token L n x i m)
        then 0 else wing L n x i j m) * g j := by
  let a := keyAt L n x
  let s := token L n x i m
  let d := freq (n*L) a s
  let v := fun t => wing L n x i (t/L) m * g (t/L)
  by_cases e : T < d
  · unfold d a s at e
    simp [contributions,e]
  · have t : contributions L n T x i m g =
        ∑ b ∈ range d, v (whichIdx (n*L) a s b) := by
      change (∑ b ∈ range T, if T < d then 0 else
        if b < d then v (whichIdx (n*L) a s b) else 0) = _
      simp only [if_neg e]
      rw [← sum_subset (range_mono (not_lt.mp e)) (f := fun b =>
        if b < d then v (whichIdx (n*L) a s b) else 0)]
      · exact sum_congr rfl (fun _ l => if_pos (mem_range.mp l))
      · exact fun _ _ no => if_neg (fun h => no (mem_range.mpr h))
    rw [t,which_sum]
    unfold d a s at e
    simp only [if_neg e]
    exact h.expand_bucket hi m g

theorem Short.gather_eq (h : Short L n x) (hi : i < n) (T : ℕ) (g : ℕ → A) :
    gather L n T x i g = ∑ j ∈ range n, rare L n T x i j * g j := by
  unfold gather rare
  simp only [sum_mul,h.one_light hi]
  rw [sum_comm]

end CopTri

/- TokenFast — Build tables of subset products and compute their signs -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

structure LabView (E : Ctx I) (L r : I → ℕ) (x : I → Words) : Prop extends Scale E L r where
  short : ∀ i, Short (L i) (size (L i)) (x i)
  atX : Each E 0 (fun i => size (L i)) x
  labs : Fast E 0 (fun i => allLab (L i) (x i))

variable {L r : I → ℕ} {x : I → Words} {i m : I → ℕ}

theorem LabView.sub {f : J → I} (v : LabView E L r x) (u : SubC E F f) :
    LabView F (fun j => L (f j)) (fun j => r (f j)) (fun j => x (f j)) :=
  ⟨v.toScale.sub u,fun _ => v.short _,fun w h e => v.atX (u.trans w) h e,v.labs.sub u⟩

theorem LabView.len (v : LabView E L r x) (fi : Fast E 0 i)
    (li : ∀ j, i j < size (L j)) :
    Fast E 1 (fun j => lenF (L j) (size (L j)) (x j) (i j)) := by
  apply v.get.seekF (a := fun j t =>
    if 1 < label (L j) (size (L j)) (x j) (i j) t then 1 else 0) (k := 0) v.toScale.lb
  intro J F f t u ft lt
  have e := (v.labs.sub u).labAt (fi.sub u) (fun _ => li _) ft lt
  exact (Fast.const _ 1).iteLT e (Fast.const _ 1) (Fast.const _ 0)

theorem Scale.bitF {m j : I → ℕ} (v : Scale E L r) (fm : Fast E 0 m) (fj : Fast E 0 j)
    (lj : ∀ i, j i ≤ L i) (pb : ∀ i, 2 ^ j i ≤ L i) :
    Fast E 1 (fun i => bit (m i) (j i)) := by
  have p := fj.bpow 2 (by decide) (fun i => (lj i).trans (v.lb i)) (v.get.poly.le pb)
  exact ((fm.relax (Nat.zero_le 1)).div p).mod (Fast.num _ 1 2)

theorem LabView.comboF (v : LabView E L r x) (fi : Fast E 0 i)
    (li : ∀ j, i j < size (L j)) (fm : Fast E 0 m)
    (fl : Fast E 0 (fun j => lenF (L j) (size (L j)) (x j) (i j))) :
    Fast E 2 (fun j => combo (label (L j) (size (L j)) (x j) (i j))
      (lenF (L j) (size (L j)) (x j) (i j)) (m j)) := by
  have bound (j : I) := (len_le (L j) (size (L j)) (x j) (i j)).trans (v.toScale.lb j)
  apply fl.recur (a := fun j t =>
    combo (label (L j) (size (L j)) (x j) (i j)) t (m j)) (k := 1) bound
  · obtain ⟨d,hd⟩ := (v.atX (.refl E) fi li).poly.nat
    exact ⟨d,fun j t lt => lt_of_le_of_lt
      (Nat.le_of_dvd ((v.short _).pos _ (li _))
        ((v.short j).combo_dvd (li j) (t+1) (m j) lt)) (hd j)⟩
  · simp only [combo,range_zero,prod_empty]; exact Fast.num _ _ 1
  · intro J F f t u ft lt w
    have l (j : J) : t j < L (f j) := (lt j).trans_le (len_le _ _ _ _)
    have bd (j : J) : 2 ^ t j ≤ L (f j) :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (lt j).le).trans ((v.short _).mask_le (li _))
    have b := (v.toScale.sub u).bitF (fm.sub u) ft (fun j => (l j).le) bd
    have y := (v.labs.sub u).labAt (fi.sub u) (fun _ => li _) ft l
    refine ((w.relax (Nat.zero_le 1)).mul (b.iteEQ (Fast.num _ 1 0) (Fast.num _ 1 1)
      (y.relax (Nat.zero_le 1)))).cong ?_
    intro j
    unfold combo
    rw [prod_range_succ]

theorem LabView.tokenF (v : LabView E L r x) (fi : Fast E 0 i)
    (li : ∀ j, i j < size (L j)) (fm : Fast E 0 m) :
    Fast E 2 (fun j => token (L j) (size (L j)) (x j) (i j) (m j)) := by
  apply (v.len fi li).cache (by decide : 1 ≤ 2)
  intro F u fl
  have cm := (v.sub u).comboF (fi.sub u) li (fm.sub u) fl
  have mask := fl.bpow 2 (by decide)
    (fun j => (len_le _ _ _ _).trans (u.bnd v.toScale.lb j))
    ((v.get.sub u).poly.le (fun j => (v.short _).mask_le (li j)))
  exact ((fm.sub u).relax (Nat.zero_le 2)).iteLT (mask.relax (by decide)) cm (Fast.num _ 2 0)

theorem Scale.parityF {q R : I → ℕ} (s : Scale E L r) (hr : Fast E 0 R)
    (fm : Fast E 0 m) (fq : Fast E 0 q) (bq : ∀ i, q i ≤ L i) (pq : ∀ i, 2^q i ≤ L i) :
    ZF E 2 R (fun i => parity (q i) (m i)) := by
  apply fq.zprod (k := 1) (fun i => (bq i).trans (s.lb i)) hr
  intro J F f j u fj lj
  have y := (s.sub u).bitF (fm.sub u) fj
    (fun t => (lj t).le.trans (bq _))
    (fun t => (Nat.pow_le_pow_right (by decide : 0 < 2) (lj t).le).trans (pq _))
  exact ZF.iteEQ y (Fast.num _ 1 0) (ZF.one (hr.sub u) 1) (ZF.minusOne (hr.sub u) 1)

def lists (L : ℕ) (x : Words) :=
  vec (size L) fun j => (lenF L (size L) x j,vec L (token L (size L) x j))

theorem LabView.listF (v : LabView E L r x) :
    Fast E 2051 (fun i => lists (L i) (x i)) := by
  unfold lists vec
  apply v.toScale.sizeF.tab (k := 3) v.toScale.sb
  intro J F f j u fj lj
  apply ((v.sub u).len fj lj).relax (l := 3) (by decide) |>.pair
  apply (v.get.sub u).tab (k := 2) (u.bnd v.toScale.lb)
  intro D G g t w ft _
  exact (v.sub (u.trans w)).tokenF (fj.sub w) (fun i => lj _) ft

theorem Fast.listLen (h : Fast E 0 (fun j => lists (L j) (x j))) (fi : Fast E 0 i)
    (li : ∀ j, i j < size (L j)) :
    Fast E 0 (fun j => lenF (L j) (size (L j)) (x j) (i j)) := by
  unfold lists at h
  exact (h.vget fi li).fst

theorem Fast.listVal (h : Fast E 0 (fun j => lists (L j) (x j))) (fi : Fast E 0 i)
    (li : ∀ j, i j < size (L j)) (fm : Fast E 0 m) (lm : ∀ j, m j < L j) :
    Fast E 0 (fun j => token (L j) (size (L j)) (x j) (i j) (m j)) := by
  unfold lists at h
  exact (h.vget fi li).snd.vget fm lm

theorem Fast.keys (h : Fast E 0 (fun j => lists (L j) (x j))) (s : Scale E L r) :
    Each E 0 (fun i => size (L i) * L i) (fun i => keyAt (L i) (size (L i)) (x i)) := by
  intro J F f t u ft lt
  exact (h.sub u).listVal (ft.div (s.get.sub u))
    (fun j => (Nat.div_lt_iff_lt_mul (s.pos _)).mpr (lt j))
    (ft.mod (s.get.sub u)) (fun j => Nat.mod_lt _ (s.pos _))

end CopTri

/- Roster — The stored data for a vertex and constant-time lookups by key and rank -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

def roster (L : ℕ) (x : Words) :=
  let a := keyAt L (size L) x
  let M := size L * L
  (lists L x,dict M a,dict M (heads M (cutoff L) a))

structure Profile (E : Ctx I) (L r : I → ℕ) (x : I → Words) : Prop extends Scale E L r where
  short : ∀ i, Short (L i) (size (L i)) (x i)
  atX : Each E 0 (fun i => size (L i)) x
  data : Fast E 0 (fun i => roster (L i) (x i))

variable {L r : I → ℕ} {x : I → Words} {i j m R : I → ℕ}

theorem Scale.cutF (s : Scale E L r) : Fast E 0 (fun j => cutoff (L j)) := s.get.pow _
theorem Scale.rankF (s : Scale E L r) : Fast E 0 (fun j => ranks (L j)) := s.get.pow _
theorem Scale.cb (s : Scale E L r) : ∀ j, cutoff (L j) ≤ E.L j ^ 2037 := s.bd _
theorem Scale.hb (s : Scale E L r) : ∀ j, ranks (L j) ≤ E.L j ^ 12 := s.bd _

theorem Scale.rosterF {B : I → ℕ} (s : Scale E L r) (b : Fast E 0 B)
    (h : ∀ i, Row (size (L i)) (B i) (x i)) (a : Each E 0 (fun i => size (L i)) x)
    (q : ∀ i, Short (L i) (size (L i)) (x i)) :
    Fast E 4064 (fun i => roster (L i) (x i)) := by
  apply (s.labs b h a q).bind
  intro F v lab
  have w : LabView F L r x := ⟨s.sub v,q,fun u hj lt => a (v.trans u) hj lt,lab⟩
  apply w.listF.cache (by decide : 2051 ≤ 4064)
  intro G u lt
  have g := s.sub (v.trans u)
  let ks := fun i => keyAt (L i) (size (L i)) (x i)
  let N := fun i => size (L i) * L i
  have ke : Each G 0 N ks := lt.keys g
  apply (g.totalF.dictF (a := ks) (k := 0) g.totalB ke).cache (by decide : 2049+0 ≤ 4064)
  intro H o d
  have ho := g.sub o
  have kf : Each H 0 N (fun i => heads (N i) (cutoff (L i)) (ks i)) := by
    intro J K f j e fj lj
    have pl := (d.sub e).placeF fj lj
    have fr := (d.sub e).freqF (ho.totalF.sub e) (ke (o.trans e) fj lj)
    have z := Fast.const K 0
    exact pl.iteEQ z ((ho.cutF.sub e).iteLT fr (Fast.const _ 1) z) z
  have hd := ho.totalF.dictF (a := fun i => heads (N i) (cutoff (L i)) (ks i))
    (k := 0) ho.totalB kf
  exact ((lt.sub o).relax (Nat.zero_le _)).pair
    ((d.relax (Nat.zero_le _)).pair (hd.relax (by decide : 2049+0 ≤ 4064)))

theorem Profile.sub {f : J → I} (v : Profile E L r x) (u : SubC E F f) :
    Profile F (fun j => L (f j)) (fun j => r (f j)) (fun j => x (f j)) :=
  ⟨v.toScale.sub u,fun _ => v.short _,fun w h e => v.atX (u.trans w) h e,v.data.sub u⟩

namespace Profile

theorem fl (v : Profile E L r x) : Fast E 0 (fun j => lists (L j) (x j)) := v.data.fst
theorem fd (v : Profile E L r x) :
    Fast E 0 (fun j => dict (size (L j)*L j) (keyAt (L j) (size (L j)) (x j))) := v.data.snd.fst
theorem fh (v : Profile E L r x) :
    Fast E 0 (fun j => dict (size (L j)*L j)
      (heads (size (L j)*L j) (cutoff (L j)) (keyAt (L j) (size (L j)) (x j)))) :=
  v.data.snd.snd

theorem tot (v : Profile E L r x) :
    Fast E 0 (fun j => total (size (L j)*L j) (cutoff (L j))
      (keyAt (L j) (size (L j)) (x j))) :=
  v.fh.freqF v.toScale.totalF (Fast.const E 1)

theorem rk (v : Profile E L r x) (fm : Fast E 0 m)
    (lm : ∀ j, m j < total (size (L j)*L j) (cutoff (L j))
      (keyAt (L j) (size (L j)) (x j))) :
    Fast E 0 (fun j => ranked (size (L j)*L j) (cutoff (L j))
      (keyAt (L j) (size (L j)) (x j)) (m j)) := by
  have u := v.fh.whichF v.toScale.totalF (Fast.const E 1) fm
  exact v.fl.keys v.toScale (.refl E) u (fun j => (head_rep (lm j)).1)

theorem sign (v : Profile E L r x) (hr : Fast E 0 R) (fi : Fast E 0 i)
    (li : ∀ j, i j < size (L j)) (fm : Fast E 0 m) :
    ZF E 2 R (fun j => parity (lenF (L j) (size (L j)) (x j) (i j)) (m j)) :=
  v.toScale.parityF hr fm (v.fl.listLen fi li)
    (fun _ => len_le _ _ _ _) (fun j => (v.short _).mask_le (li j))

theorem cp (v : Profile E L r x) (hr : Fast E 0 R)
    (fi : Fast E 0 i) (li : ∀ j, i j < size (L j))
    (fj : Fast E 0 j) (lj : ∀ p, j p < size (L p)) :
    ZF E 1 R (fun t => cop (x t) (i t) (j t)) := by
  have g := (v.atX (.refl E) fi li).gcdF (v.atX (.refl E) fj lj) v.get v.toScale.lb
    (fun t => (v.short _).lt _ (li t))
  exact (ZF.iteEQ g (Fast.num _ 1 1) (ZF.one hr 1) (ZF.zero hr 1)).cong
    fun t => by simp only [cop,Nat.coprime_iff_gcd_eq_one,id_eq]

end Profile

theorem ZF.chkF {s y : I → ℕ} (hr : Fast E 0 R) (fs : Fast E 0 s) (fy : Fast E 0 y) :
    ZF E 0 R (fun t => chk (s t) (y t)) := by
  let z := Fast.const E 0
  refine (ZF.iteLT z fs (ZF.iteEQ (fy.mod fs) z (ZF.one hr 0) (ZF.zero hr 0))
    (ZF.zero hr 0)).cong ?_
  intro t
  simp only [chk,Nat.dvd_iff_mod_eq_zero]

theorem ZF.guard {a b : I → ℕ} {x : ∀ i, ZR (R i)}
    (hr : Fast E 0 R) (fa : Fast E 0 a) (fb : Fast E 0 b)
    (h : ∀ {J : Type} {F : Ctx J} {f : J → I}, SubC E F f →
      (∀ j, a (f j) < b (f j)) →
      ZF F k (fun j => R (f j)) (fun j => x (f j))) :
    ZF E k R (fun i => if a i < b i then x i else 0) := by
  refine ⟨hr,?_⟩
  apply (fa.relax (Nat.zero_le k)).split (fb.relax (Nat.zero_le k))
  · intro J F f u l
    exact (h u l).val.cong (fun j => by simp only [if_pos (l j)])
  · intro J F f u l
    exact (ZF.zero (hr.sub u) k).val.cong (fun j => by simp only [if_neg (not_lt.mpr (l j))])

end CopTri

/- WeightsFast — Evaluate the separated factors and the sums over rare occurrences -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset
variable {L r R : I → ℕ} {x : I → Words} {i j m : I → ℕ}
namespace Profile

theorem wF (v : Profile E L r x) (hr : Fast E 0 R)
    (fi : Fast E 0 i) (li : ∀ j, i j < size (L j))
    (fj : Fast E 0 j) (lj : ∀ t, j t < size (L t))
    (fm : Fast E 0 m) (lm : ∀ j, m j < L j) :
    ZF E 2 R (fun t => wing (L t) (size (L t)) (x t) (i t) (j t) (m t)) := by
  have a := v.fl.listVal fi li fm lm
  exact (v.sign hr fi li fm).mul
    ((ZF.chkF hr a (v.atX (.refl E) fj lj)).relax (Nat.zero_le _))

theorem hf (v : Profile E L r x) (hr : Fast E 0 R)
    (fi : Fast E 0 i) (li : ∀ j, i j < size (L j))
    (fj : Fast E 0 j) (lj : ∀ t, j t < size (L t)) :
    ZF E 3 R (fun t => frequent (L t) (size (L t)) (cutoff (L t)) (x t) (i t) (j t)) := by
  unfold frequent
  apply v.get.zsum (k := 2) v.toScale.lb hr
  intro J F f b u fb lb
  have w := v.sub u
  have a := w.fl.listVal (fi.sub u) (fun _ => li _) fb lb
  have d := w.fd.freqF w.toScale.totalF a
  exact ZF.iteLT (w.toScale.cutF.relax (Nat.zero_le _)) (d.relax (Nat.zero_le _))
    (w.wF (hr.sub u) (fi.sub u) (fun _ => li _) (fj.sub u) (fun _ => lj _) fb lb)
    (ZF.zero (hr.sub u) _)

theorem leftF (v : Profile E L r x) (hr : Fast E 0 R)
    (fi : Fast E 0 i) (li : ∀ j, i j < size (L j)) (fm : Fast E 0 m) :
    ZF E 3 R (fun t => outW (L t) (size (L t)) (cutoff (L t)) (x t) (i t) (m t)) := by
  unfold outW
  apply ZF.guard hr fm v.tot
  intro J F f u lm
  have w := v.sub u
  have z := w.rk (fm.sub u) lm
  apply w.get.zsum (k := 2) w.toScale.lb (hr.sub u)
  intro M G g b o fb lb
  have s := w.sub o
  have e := u.trans o
  have a := s.fl.listVal (fi.sub e) (fun _ => li _) fb lb
  exact ZF.iteEQ ((z.sub o).relax (Nat.zero_le _)) (a.relax (Nat.zero_le _))
    (s.sign (hr.sub e) (fi.sub e) (fun _ => li _) fb) (ZF.zero (hr.sub e) _)

theorem rightF (v : Profile E L r x) (hr : Fast E 0 R)
    (fi : Fast E 0 i) (li : ∀ j, i j < size (L j)) (fm : Fast E 0 m) :
    ZF E 0 R (fun t => inW (L t) (size (L t)) (cutoff (L t)) (x t) (i t) (m t)) := by
  unfold inW
  apply ZF.guard hr fm v.tot
  intro J F f u lm
  exact ZF.chkF (hr.sub u) ((v.sub u).rk (fm.sub u) lm) (v.atX u (fi.sub u) (fun _ => li _))

theorem conF {g : ∀ j, ℕ → ZR (R j)} (v : Profile E L r x) (hr : Fast E 0 R)
    (fi : Fast E 0 i) (li : ∀ j, i j < size (L j)) (fm : Fast E 0 m)
    (lm : ∀ j, m j < L j) (hg : ZE E 4 R (fun j => size (L j)) g) :
    ZF E 2041 R (fun t => contributions (L t) (size (L t)) (cutoff (L t))
      (x t) (i t) (m t) (g t)) := by
  have s := v.toScale
  have fs := v.fl.listVal fi li fm lm
  have fr := v.fd.freqF s.totalF fs
  unfold contributions
  apply s.cutF.zsum (k := 4) s.cb hr
  intro J F f e u fe _
  apply ZF.iteLT ((s.cutF.sub u).relax (Nat.zero_le _)) ((fr.sub u).relax (Nat.zero_le _))
    (ZF.zero (hr.sub u) _)
  apply ZF.guard (hr.sub u) fe (fr.sub u)
  intro D G k o le
  have d := u.trans o
  have w := v.sub d
  have idx := w.fd.whichF w.toScale.totalF (fs.sub d) (fe.sub o)
  have j := idx.div w.get
  have lb (l : D) := (Nat.div_lt_iff_lt_mul (w.toScale.pos l)).mpr (which_mem (le l)).1
  have fw := w.wF (hr.sub d) (fi.sub d) (fun _ => li _) j lb (fm.sub d) (fun _ => lm _)
  exact (fw.relax (by decide : 2 ≤ 4)).mul (hg d j lb)

theorem gatherF {g : ∀ j, ℕ → ZR (R j)} (v : Profile E L r x) (hr : Fast E 0 R)
    (fi : Fast E 0 i) (li : ∀ j, i j < size (L j))
    (hg : ZE E 4 R (fun j => size (L j)) g) :
    ZF E 2042 R (fun t => gather (L t) (size (L t)) (cutoff (L t)) (x t) (i t) (g t)) := by
  unfold gather
  apply v.get.zsum (k := 2041) v.toScale.lb hr
  intro J F f b u fb lb
  exact (v.sub u).conF (g := fun j => g (f j)) (hr.sub u) (fi.sub u)
    (fun _ => li _) fb lb (hg.sub u)

end Profile
end CopTri

/- Triangles — Split off one rare term at a time, then evaluate the frequent term by traces -/
namespace CopTri
open Finset

abbrev Three (A : Type) := ℕ → Grid A

variable {A : Type} [CommRing A]

def tri (n : ℕ) (a b c : Grid A) (f g h : Three A) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
    a i j * b j k * c k i * f i j k * g j k i * h k i j

def allC (x : Grid ℕ) : Three A := fun i => cop (x i)
def allH (L n T : ℕ) (x : Grid ℕ) : Three A := fun i => frequent L n T (x i)
def allR (L n T : ℕ) (x : Grid ℕ) : Three A := fun i => rare L n T (x i)

def lightTri (L n T : ℕ) (x : Grid ℕ) (a b c : Grid A) (g h : Three A) :=
  ∑ i ∈ range n, ∑ j ∈ range n, gather L n T (x i) j
    (fun k => a i j * b j k * c k i * g j k i * h k i j)

def trace3 (n : ℕ) (a b c : Grid A) :=
  ∑ i ∈ range n, ∑ k ∈ range n, dot n a b i k * c k i

def link (L n T : ℕ) (x : Grid ℕ) (a : Grid A) (u v : ℕ) : Grid A :=
  fun i j => a i j * outW L n T (x i) j u * inW L n T (x j) i v

def denseTri (L n T H : ℕ) (x : Grid ℕ) (a b c : Grid A) :=
  ∑ u ∈ range H, ∑ v ∈ range H, ∑ w ∈ range H,
    trace3 n (link L n T x a u v) (link L n T x b v w) (link L n T x c w u)

def facNode (L n T : ℕ) (x : Grid ℕ) (u : ℕ) : Three A :=
  fun i j k => outW L n T (x i) j u * inW L n T (x i) k u

theorem tri_rotate (n : ℕ) (a b c : Grid A) (f g h : Three A) :
    tri n a b c f g h = tri n b c a g h f := by
  unfold tri
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring

theorem tri_sum (n m : ℕ) (a b c : Grid A) (f : ℕ → Three A) (g h : Three A) :
    tri n a b c (fun i j k => ∑ u ∈ range m, f u i j k) g h =
      ∑ u ∈ range m, tri n a b c (f u) g h := by
  unfold tri
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s := range m)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := range m)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm (s := range m)]

theorem trace_eq (L n T : ℕ) (x : Grid ℕ) (a b c : Grid A) (u v w : ℕ) :
    trace3 n (link L n T x a u v) (link L n T x b v w) (link L n T x c w u) =
      tri n a b c (facNode L n T x u) (facNode L n T x v) (facNode L n T x w) := by
  unfold trace3 dot tri
  simp only [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  unfold link facNode
  ring

theorem dense_eq (L n T H : ℕ) (x : Grid ℕ) (a b c : Grid A)
    (cap : n*L ≤ H*T) (tp : 0 < T) :
    tri n a b c (allH L n T x) (allH L n T x) (allH L n T x) =
      denseTri L n T H x a b c := by
  have e : (allH L n T x : Three A) =
      fun i j k => ∑ u ∈ range H, facNode L n T x u i j k := by
    funext i j k
    exact lowRank L n T H _ _ _ cap tp
  rw [e,tri_sum,denseTri]
  apply sum_congr rfl
  intro u _
  rw [tri_rotate,tri_sum]
  apply sum_congr rfl
  intro v _
  rw [tri_rotate,tri_sum]
  apply sum_congr rfl
  intro w _
  rw [tri_rotate,trace_eq]

theorem light_eq {L n : ℕ} {x : Grid ℕ} (hx : ∀ i < n, Short L n (x i))
    (T : ℕ) (a b c : Grid A) (f g : Three A) :
    tri n a b c (allC x) f g =
      lightTri L n T x a b c f g + tri n a b c (allH L n T x) f g := by
  rw [lightTri,tri,tri,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hh := hx i (mem_range.mp hi)
  rw [hh.gather_eq (mem_range.mp hj),← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  unfold allC allH
  rw [hh.partition (mem_range.mp hj) (mem_range.mp hk) T]
  ring

def answer (L : ℕ) (x : Grid ℕ) (a b c : Grid A) :=
  let n := size L
  let T := cutoff L
  let h := allH L n T x
  lightTri L n T x a b c (allC x) (allC x) +
    (lightTri L n T x b c a (allC x) h +
      (lightTri L n T x c a b h h + denseTri L n T (ranks L) x a b c))

theorem answer_eq {L : ℕ} {x : Grid ℕ} (hl : 0 < L)
    (hx : ∀ i < size L, Short L (size L) (x i)) (a b c : Grid A) :
    answer L x a b c = tri (size L) a b c (allC x) (allC x) (allC x) := by
  symm
  rw [light_eq hx (cutoff L),tri_rotate,light_eq hx (cutoff L),tri_rotate,
      light_eq hx (cutoff L),tri_rotate,dense_eq L _ _ _ x a b c (rank_capacity L) (cutoff_pos hl)]
  rfl

end CopTri

/- TriFast — RAM costs for the three rare terms and the sum over triples of ranks -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

open Finset

structure Network (E : Ctx I) (L r : I → ℕ) (x : I → Grid ℕ) : Prop extends Scale E L r where
  row : ∀ {J : Type} {F : Ctx J} {f : J → I} {i : J → ℕ}, SubC E F f →
    Fast F 0 i → (∀ j, i j < size (L (f j))) →
    Profile F (fun j => L (f j)) (fun j => r (f j)) (fun j => x (f j) (i j))

abbrev dim (L : I → ℕ) := fun i => size (L i)
abbrev MatC (E : Ctx I) (k : ℕ) (R L : I → ℕ) (a : ∀ i, Grid (ZR (R i))) :=
  Z2 E k R (dim L) (dim L) a

def Corner (E : Ctx I) (R L : I → ℕ) (a : ∀ i, Three (ZR (R i))) :=
  Z3 E 4 R (dim L) (dim L) (dim L) a

variable {L r R : I → ℕ} {x : I → Grid ℕ}
  {a b c : ∀ i, Grid (ZR (R i))}

theorem Network.sub {f : J → I} (v : Network E L r x) (u : SubC E F f) :
    Network F (fun j => L (f j)) (fun j => r (f j)) (fun j => x (f j)) :=
  ⟨v.toScale.sub u,fun w fi li => v.row (u.trans w) fi li⟩

theorem Network.cornerC (v : Network E L r x) (hr : Fast E 0 R) :
    Corner E R L (fun i => allC (x i)) := by
  intro J F f i j b u fi fj fb li lj lb
  exact ((v.row u fi li).cp (hr.sub u) fj lj fb lb).relax (by decide)

theorem Network.cornerH (v : Network E L r x) (hr : Fast E 0 R) :
    Corner E R L (fun i => allH (L i) (size (L i)) (cutoff (L i)) (x i)) := by
  intro J F f i j b u fi fj fb li lj lb
  exact ((v.row u fi li).hf (hr.sub u) fj lj fb lb).relax (by decide)

theorem Network.lightF {p q : ∀ i, Three (ZR (R i))} (v : Network E L r x)
    (hr : Fast E 0 R) (A : MatC E 0 R L a) (B : MatC E 0 R L b) (C : MatC E 0 R L c)
    (P : Corner E R L p) (Q : Corner E R L q) :
    ZF E 6138 R (fun i => lightTri (L i) (size (L i)) (cutoff (L i)) (x i)
      (a i) (b i) (c i) (p i) (q i)) := by
  have s := v.toScale
  unfold lightTri
  apply s.sizeF.zsum (k := 4090) s.sb hr
  intro J F f i u fi li
  have w := v.row u fi li
  apply (s.sizeF.sub u).zsum (k := 2042) (u.bnd s.sb) (hr.sub u)
  intro D G g j o fj lj
  have e := u.trans o
  apply (w.sub o).gatherF (hr.sub e) fj lj
  intro M H h b' y fb lb
  have d := e.trans y
  have oi := o.trans y
  have ix := fi.sub oi
  have jx := fj.sub y
  have x1 := A d ix jx (fun _ => li _) (fun _ => lj _)
  have x2 := B d jx fb (fun _ => lj _) lb
  have x3 := C d fb ix lb (fun _ => li _)
  have p1 := P d jx fb ix (fun _ => lj _) lb (fun _ => li _)
  have p2 := Q d fb ix jx lb (fun _ => li _) (fun _ => lj _)
  exact ((((x1.mul x2).mul x3).relax (Nat.zero_le 4)).mul p1).mul p2

theorem Network.linkF {u w : I → ℕ} (v : Network E L r x) (hr : Fast E 0 R)
    (A : MatC E 0 R L a) (fu : Fast E 0 u) (fw : Fast E 0 w) :
    MatC E 3 R L (fun i => link (L i) (size (L i)) (cutoff (L i)) (x i)
      (a i) (u i) (w i)) := by
  intro J F f i j e fi fj li lj
  have y := (v.row e fi li).leftF (hr.sub e) fj lj (fu.sub e)
  have z := (v.row e fj lj).rightF (hr.sub e) fi li (fw.sub e)
  exact (((A e fi fj li lj).relax (Nat.zero_le 3)).mul y).mul (z.relax (Nat.zero_le _))

theorem Scale.mm64 {goal : I → α} (s : Scale E L r) (hr : Fast E 0 R)
    (A : MatC E 0 R L a) (B : MatC E 0 R L b)
    (body : ∀ {F : Ctx I}, SubC E F id →
      MatC F 0 R L (fun i => dot (size (L i)) (a i) (b i)) → Fast F 6080 goal) :
    Fast E 6080 goal := by
  have eq : dim L = (fun i => L i ^ (32*64)) := by
    rw [show (32:ℕ)*64 = 2048 by decide]
    exact funext fun i => size_pow (L i)
  unfold MatC at A B
  rw [eq] at A B
  apply s.mm (a := a) (b := b) 64 (by decide) (by decide) hr A B (by decide)
  intro F u m
  apply body u
  unfold MatC
  rw [eq]
  intro J G f i j w fi fj li lj
  have d (i : I) : size (L i) = L i ^ (32*64) := congrFun eq i
  simp only [d]
  exact m w fi fj li lj

set_option maxHeartbeats 1200000 in
theorem Scale.traceF (s : Scale E L r) (hr : Fast E 0 R)
    (A : MatC E 3 R L a) (B : MatC E 3 R L b) (C : MatC E 3 R L c) :
    ZF E 6080 R (fun i => trace3 (size (L i)) (a i) (b i) (c i)) := by
  refine ⟨hr,?_⟩
  unfold MatC at A B C
  have n := s.sizeF
  apply A.memo hr n n s.sb s.sb (by decide : 2048+(2048+3) ≤ 6080)
  intro F u A'
  have BF : MatC F 3 R L b := B.sub u
  unfold MatC at BF
  apply BF.memo (hr.sub u) (n.sub u) (n.sub u) (u.bnd s.sb) (u.bnd s.sb)
    (by decide : 2048+(2048+3) ≤ 6080)
  intro G o B'
  have e := u.trans o
  apply (s.sub e).mm64 (a := a) (b := b) (hr.sub e) (A'.sub o) B'
  intro H w D
  have y := e.trans w
  have z : ZF H 4099 R (fun i => trace3 (size (L i)) (a i) (b i) (c i)) := by
    unfold trace3
    apply (n.sub y).zsum (k := 2051) (y.bnd s.sb) (hr.sub y)
    intro J T f i p fi li
    have a0 := y.trans p
    apply (n.sub a0).zsum (k := 3) (a0.bnd s.sb) (hr.sub a0)
    intro K U g j q fj lj
    have m := D (p.trans q) (fi.sub q) fj (fun _ => li _) lj
    have c0 := C (a0.trans q) fj (fi.sub q) lj (fun _ => li _)
    exact (m.relax (Nat.zero_le 3)).mul c0
  exact z.val.relax (by decide)

set_option maxHeartbeats 1200000 in
theorem Network.denseF (v : Network E L r x) (hr : Fast E 0 R)
    (A : MatC E 0 R L a) (B : MatC E 0 R L b) (C : MatC E 0 R L c) :
    ZF E 6116 R (fun i => denseTri (L i) (size (L i)) (cutoff (L i)) (ranks (L i))
      (x i) (a i) (b i) (c i)) := by
  have s := v.toScale
  unfold denseTri
  apply s.rankF.zsum (k := 6104) s.hb hr
  intro J F f u o fu _
  apply (s.rankF.sub o).zsum (k := 6092) (o.bnd s.hb) (hr.sub o)
  intro D G g j p fj _
  have y := o.trans p
  apply (s.rankF.sub y).zsum (k := 6080) (y.bnd s.hb) (hr.sub y)
  intro K H h w q fw _
  have z := y.trans q
  have net := v.sub z
  have e := hr.sub z
  have u' := fu.sub (p.trans q)
  have j' := fj.sub q
  unfold MatC at A B C
  apply net.toScale.traceF e
  · exact net.linkF (a := fun i => a (f (g (h i)))) e (A.sub z) u' j'
  · exact net.linkF (a := fun i => b (f (g (h i)))) e (B.sub z) j' fw
  · exact net.linkF (a := fun i => c (f (g (h i)))) e (C.sub z) fw u'

theorem Network.answerF (v : Network E L r x) (hr : Fast E 0 R)
    (A : MatC E 0 R L a) (B : MatC E 0 R L b) (C : MatC E 0 R L c) :
    ZF E 6138 R (fun i => answer (L i) (x i) (a i) (b i) (c i)) := by
  have f : Corner E R L (fun i => allC (x i)) := v.cornerC hr
  have g : Corner E R L (fun i => allH (L i) (size (L i)) (cutoff (L i)) (x i)) := v.cornerH hr
  exact (v.lightF hr A B C f f).add ((v.lightF hr B C A f g).add
    ((v.lightF hr C A B g g).add ((v.denseF hr A B C).relax (by decide))))

end CopTri

/- Padding — An elementary divisor estimate and a power of two large enough for every row -/
namespace CopTri
open Finset

def loss (D : ℕ) := (D^D)^(2^D)

theorem per_factor {p D : ℕ} (hp : 2 ≤ p) (hd : 0 < D) (e : ℕ) :
    (e+1)^D ≤ (if p < 2^D then D^D else 1)*p^e := by
  by_cases h : p < 2^D
  · rw [if_pos h]
    have ee : e+1 ≤ D*(e/D+1) := Nat.lt_mul_div_succ e hd
    calc
      _ ≤ (D*(e/D+1))^D := Nat.pow_le_pow_left ee _
      _ ≤ (D*(2^(e/D)))^D :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left D (Nat.lt_two_pow_self (n := e/D))) _
      _ = D^D * 2^(D*(e/D)) := by rw [mul_pow,← pow_mul,Nat.mul_comm (e/D) D]
      _ ≤ D^D * p^e := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ _)))
  · rw [if_neg h,one_mul]
    calc
      _ ≤ (2^e)^D := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := e)) _
      _ = (2^D)^e := by rw [← pow_mul,← pow_mul,Nat.mul_comm e D]
      _ ≤ p^e := Nat.pow_le_pow_left (not_lt.mp h) _

theorem tau_power {D n : ℕ} (hd : 0 < D) (hn : 0 < n) :
    n.divisors.card ^ D ≤ loss D * n := by
  have h : (n.primeFactors.filter (fun p => p < 2^D)).card ≤ 2^D := by
    rw [← card_range (2^D)]
    exact card_le_card fun p hp => mem_range.mpr (by simpa using (mem_filter.mp hp).2)
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1)^D := by
      rw [Nat.card_divisors hn.ne',prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^D then D^D else 1)*p^n.factorization p :=
      prod_le_prod' fun _ hp => per_factor (Nat.prime_of_mem_primeFactors hp).two_le hd _
    _ ≤ loss D * n := by
      rw [prod_mul_distrib,← prod_filter (fun p => p < 2^D) (fun _ => D^D),prod_const,
        ← Nat.prod_primeFactors_pow_factorization hn.ne']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos hd) h)

theorem sq_pow {j : ℕ} (h : 5 ≤ j) : j*j < 2^j := by
  induction j, h using Nat.le_induction with
  | base => decide
  | succ j v ih =>
    rw [pow_succ]
    nlinarith

def dExp (C : ℕ) := 2048*C+1
def floorLog (C : ℕ) := loss (dExp C) + dExp C + 512
def basePad : ℕ := 2^2048
def rounds (n : ℕ) := Nat.clog basePad (n+2)
def depthAt (C n : ℕ) := floorLog C + rounds n
def pad (C n : ℕ) := 2 ^ depthAt C n
def radix (C L : ℕ) := size L ^ C + 1

theorem basePad_gt : 1 < basePad := by
  unfold basePad
  exact one_lt_pow₀ (by decide : (1:ℕ) < 2) (by decide : (2048:ℕ) ≠ 0)

theorem round_low {n j : ℕ} (e : j < rounds n) : basePad ^ j < n+2 :=
  (Nat.lt_clog_iff_pow_lt basePad_gt).mp e
theorem round_out (n : ℕ) : n+2 ≤ basePad ^ rounds n := Nat.le_pow_clog basePad_gt _
theorem round_pos (n : ℕ) : 0 < rounds n := Nat.clog_pos basePad_gt (by omega)
theorem round_high (n : ℕ) : basePad ^ rounds n ≤ basePad * (n+2) := by
  have e := round_pos n
  have l := round_low (n := n) (j := rounds n - 1) (by omega)
  simpa only [← pow_succ',Nat.sub_add_cancel e] using Nat.mul_le_mul_left basePad l.le

theorem pad_two (C n : ℕ) : 2 ≤ pad C n := by
  unfold pad depthAt floorLog
  exact Nat.one_lt_two_pow (by omega)

theorem pad_r (C n : ℕ) : 512 * depthAt C n ≤ pad C n := by
  have e : 512 ≤ depthAt C n := by unfold depthAt floorLog; omega
  exact (Nat.mul_le_mul_right _ e).trans (sq_pow (by omega)).le

theorem pad_lt (C n : ℕ) : size (pad C n) ^ C < 2 ^ pad C n := by
  have d : 2048*C ≤ depthAt C n := by unfold depthAt floorLog dExp; omega
  have e : 5 ≤ depthAt C n := by unfold depthAt floorLog; omega
  rw [size_pow,← pow_mul]
  unfold pad
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_le_mul_left _ d).trans_lt (sq_pow e))

theorem pad_tau (C n : ℕ) {x : ℕ} (hx : 0 < x) (bx : x ≤ size (pad C n) ^ C) :
    x.divisors.card ≤ pad C n := by
  have hl : loss (dExp C) ≤ pad C n := by
    have h : loss (dExp C) ≤ depthAt C n := by unfold depthAt floorLog; omega
    exact h.trans (Nat.lt_two_pow_self.le)
  have hd : 0 < dExp C := Nat.succ_pos _
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  refine (tau_power hd hx).trans ((Nat.mul_le_mul hl bx).trans_eq ?_)
  rw [size_pow,← pow_mul,dExp,pow_succ']

theorem pad_eq (C n : ℕ) :
    size (pad C n) = (2^floorLog C)^2048 * basePad^rounds n := by
  rw [size_pow,pad,depthAt,pow_add,mul_pow,← pow_mul 2 (rounds n),Nat.mul_comm (rounds n),pow_mul]
  rfl

theorem pad_lo (C n : ℕ) : n+2 ≤ size (pad C n) := by
  rw [pad_eq]
  exact (round_out n).trans (Nat.le_mul_of_pos_left _ (by positivity))

def padCost (C : ℕ) := (2^floorLog C)^2048 * basePad

theorem pad_hi (C n : ℕ) : size (pad C n) ≤ padCost C * (n+2) := by
  rw [pad_eq,padCost,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (round_high n)

theorem exp_big (C n : ℕ) : rounds n ≤ size (pad C n) := by
  have e : rounds n ≤ depthAt C n := Nat.le_add_left _ _
  have v : depthAt C n ≤ pad C n := Nat.lt_two_pow_self.le
  exact (e.trans v).trans (by
    rw [size_pow]
    exact le_self_pow₀ (Nat.zero_lt_of_lt (pad_two C n) : 1 ≤ pad C n) (by decide : (2048:ℕ) ≠ 0))

theorem radix_gt {L : ℕ} (C : ℕ) (h : 0 < L) : 1 < radix C L :=
  Nat.succ_lt_succ (Nat.pow_pos (size_pos h))

end CopTri

/- InputCount — Zero padding, positive stand-ins for arithmetic and the exact ordered count -/
namespace CopTri
open Finset OMA.S_mo_104415

structure Case (C : ℕ) where
  n : ℕ
  w : Fin n → Fin n → ℕ
  valid : ValidInput C w

variable {C : ℕ} {A : Type} [CommRing A]

namespace Case

def L (a : Case C) := pad C a.n
def r (a : Case C) := depthAt C a.n
def N (a : Case C) := size a.L
def R (a : Case C) := a.N ^ 3
def B (a : Case C) := radix C a.L

def raw (a : Case C) (i j : ℕ) : ℕ :=
  if hi : i < a.n then
    if hj : j < a.n then a.w ⟨i,hi⟩ ⟨j,hj⟩ else 0
  else 0
def vals (a : Case C) (i j : ℕ) := max 1 (a.raw i j)
def edge (a : Case C) (i j : ℕ) : A := if 0 < a.raw i j then 1 else 0
def up (a : Case C) (i j : ℕ) : A := if i < j then a.edge i j else 0
def term (a : Case C) (i j k : ℕ) : A :=
  a.up i j * a.up j k * a.edge k i * cop (a.vals i) j k *
    cop (a.vals j) k i * cop (a.vals k) i j

theorem NN (a : Case C) : a.n + 2 ≤ a.N := pad_lo C _
theorem large (a : Case C) : 2 ≤ a.L := pad_two _ _
theorem pos (a : Case C) : 0 < a.L := Nat.zero_lt_of_lt a.large
theorem Npos (a : Case C) : 0 < a.N := size_pos a.pos
theorem raw_le (a : Case C) (i j : ℕ) : a.raw i j ≤ a.N ^ C := by
  unfold raw
  split
  · split
    · exact (a.valid.2.2 _ _).trans (Nat.pow_le_pow_left
        (le_trans (Nat.le_add_right _ 2) a.NN) _)
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem val_le (a : Case C) (i j : ℕ) : a.vals i j ≤ a.N ^ C :=
  max_le (Nat.pow_pos a.Npos) (a.raw_le _ _)
theorem val_pos (a : Case C) (i j : ℕ) : 0 < a.vals i j :=
  le_max_left 1 (a.raw i j)
theorem row (a : Case C) (i : ℕ) : Row a.N a.B (a.vals i) :=
  ⟨radix_gt _ a.pos,fun j _ => a.val_pos i j,fun j _ => Nat.lt_succ_of_le (a.val_le i j)⟩
theorem short (a : Case C) (i : ℕ) : Short a.L a.N (a.vals i) :=
  ⟨fun j _ => a.val_pos i j,fun j _ => (a.val_le i j).trans_lt (pad_lt C a.n),
    fun j _ => pad_tau C a.n (a.val_pos i j) (a.val_le i j)⟩

theorem raw_fin (a : Case C) (i j : Fin a.n) : a.raw i j = a.w i j := by
  simp [raw,i.isLt,j.isLt]

theorem inRange (a : Case C) {i j : ℕ} (hi : i < a.n) (hj : j < a.n) :
    a.raw i j = inputMemory a.n a.w (a.n*i+j+1) := by
  simp only [inputMemory,divFlat hj,modFlat hj,raw,dif_pos hi,dif_pos hj]

theorem term_fin (a : Case C) (i j k : Fin a.n) :
    a.term i j k = (if i < j ∧ j < k ∧ 0 < a.w i j ∧ 0 < a.w j k ∧ 0 < a.w k i ∧
      (a.w i j).Coprime (a.w j k) ∧ (a.w j k).Coprime (a.w k i) ∧
      (a.w k i).Coprime (a.w i j) then (1 : A) else 0) := by
  have order (i j : Fin a.n) : i.val < j.val ↔ i < j := Iff.rfl
  simp only [term,up,edge,cop,vals,raw_fin,order]
  rw [a.valid.2.1 i k,a.valid.2.1 j i,a.valid.2.1 k j]
  by_cases p : i < j
  · by_cases q : j < k
    · by_cases x : 0 < a.w i j
      · by_cases y : 0 < a.w j k
        · by_cases z : 0 < a.w k i
          · simp only [p,q,x,y,z,if_true,true_and,one_mul,
              max_eq_right (show 1 ≤ a.w i j from x),max_eq_right (show 1 ≤ a.w j k from y),
              max_eq_right (show 1 ≤ a.w k i from z)]
            simp only [@Nat.coprime_comm (a.w i j) (a.w k i),@Nat.coprime_comm (a.w j k) (a.w i j),
              @Nat.coprime_comm (a.w k i) (a.w j k)]
            split_ifs <;> simp_all
          · simp [z]
        · simp [y]
      · simp [x]
    · simp [q]
  · simp [p]

theorem term_zero (a : Case C) (i j k : ℕ)
    (out : ¬i < a.n ∨ ¬j < a.n ∨ ¬k < a.n) : (a.term i j k : A) = 0 := by
  rcases out with e|e|e <;> simp [term,up,edge,raw,e]

theorem unpad (a : Case C) :
    (∑ i ∈ range a.N, ∑ j ∈ range a.N, ∑ k ∈ range a.N, (a.term i j k : A)) =
    ∑ i ∈ range a.n, ∑ j ∈ range a.n, ∑ k ∈ range a.n, a.term i j k := by
  have sub : range a.n ⊆ range a.N := range_mono ((Nat.le_add_right _ 2).trans a.NN)
  rw [← sum_subset sub]
  · apply sum_congr rfl
    intro i _
    rw [← sum_subset sub]
    · apply sum_congr rfl
      intro j _
      exact (sum_subset sub (fun k _ nk => a.term_zero i j k
        (Or.inr (Or.inr (fun l => nk (mem_range.mpr l)))))).symm
    · intro j _ nj
      exact sum_eq_zero fun k _ => a.term_zero i j k (Or.inr (Or.inl (fun l => nj (mem_range.mpr l))))
  · intro i _ ni
    exact sum_eq_zero fun j _ => sum_eq_zero fun k _ =>
      a.term_zero i j k (Or.inl (fun l => ni (mem_range.mpr l)))

theorem count_cast (a : Case C) :
    (tri a.N a.up a.up a.edge (allC a.vals) (allC a.vals) (allC a.vals) : A) =
      ↑(triangleCount a.w) := by
  change (∑ i ∈ range a.N, ∑ j ∈ range a.N, ∑ k ∈ range a.N, (a.term i j k : A)) = _
  rw [a.unpad,triangleCount,← sum_boole,Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range a.n, ∑ k ∈ range a.n, (a.term i j k : A))]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range (fun j =>
    ∑ k ∈ range a.n, (a.term i j k : A))]
  apply sum_congr rfl
  intro j _
  rw [← Fin.sum_univ_eq_sum_range (fun k => (a.term i j k : A))]
  exact sum_congr rfl fun k _ => a.term_fin _ _ _

theorem count_lt (a : Case C) : triangleCount a.w < a.R+1 := by
  have e : triangleCount a.w ≤ a.n ^ 3 := by
    unfold triangleCount
    exact (card_filter_le _ _).trans (by
      rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
      exact le_of_eq (by ring))
  exact Nat.lt_succ_of_le (e.trans (Nat.pow_le_pow_left
    ((Nat.le_add_right _ 2).trans a.NN) 3))

theorem counted (a : Case C) :
    (answer a.L a.vals a.up a.up a.edge : ZR a.R).val = triangleCount a.w := by
  rw [answer_eq a.pos (fun i _ => a.short i)]
  change (tri a.N a.up a.up a.edge (allC a.vals) (allC a.vals) (allC a.vals) : ZR a.R).val = _
  rw [a.count_cast,ZMod.val_natCast_of_lt a.count_lt]

end Case
end CopTri

/- Source — Row-major input access and the complete counting program given n, L and r -/
namespace CopTri
open OMA.S_mo_104415
variable {I J : Type} {E : Ctx I} {F : Ctx J}
  {α β γ : Type} [Zero α] [Zero β] [Zero γ] [Spec α] [Spec β] [Spec γ]
  {k l : ℕ}

theorem Fast.rom {a value : I → ℕ} (x : Fast E 0 a) (pv : Poly E value)
    (v : ∀ i h r, E.holds i h r → h.mem (a i) = value i) : Fast E 0 value := by
  obtain ⟨k,hk⟩ := pv.nat
  apply binary x (Fast.const E 0) pv (fun z => .rd (z+5) (z+5)) 1 k
  intro i h r z m w _ cap _ d _
  refine ⟨h,_,Flow.rd z z,.refl _ _,(Keep.refl z r).upd le_rfl _,?_⟩
  rw [Function.update_self,d.1,v _ _ _ w]
  exact ⟨rfl,(hk i).trans_le cap⟩

namespace Case
variable {C : ℕ}

def world (C : ℕ) : Ctx (Case C) where
  L := L
  two := large
  depth := 3
  holds a h t := h.base = a.n*a.n+1 ∧
      (∀ m, m < h.base → h.mem m = inputMemory a.n a.w m) ∧
      read h (t 0) a.n ∧ read h (t 1) a.L ∧ read h (t 2) a.r
  stable := by
    rintro a h g r s ⟨b,v,n,l,t⟩ e u
    refine ⟨e.base.trans b,?_,?_,?_,?_⟩
    · intro p hp
      rw [e.base] at hp
      exact (e.low _ hp).trans (v _ hp)
    · rw [u 0 (by decide)]; exact Spec.mono e n
    · rw [u 1 (by decide)]; exact Spec.mono e l
    · rw [u 2 (by decide)]; exact Spec.mono e t

theorem fastN (C : ℕ) : Fast (world C) 0 Case.n := by
  refine Fast.varReg (E := world C) (a := Case.n) ?_ 0 (by change 0 < 3; decide) (fun _ _ _ w => w.2.2.1)
  apply Poly.bd (k := 2048)
  intro a
  rw [← size_pow]
  exact (Nat.le_add_right _ _).trans a.NN

theorem scales (C : ℕ) : Scale (world C) Case.L Case.r := by
  have l : Fast (world C) 0 Case.L := Fast.varReg (Poly.bd (k := 1)
    (fun a => by rw [pow_one]; exact le_rfl)) 1 (by change 1 < 3; decide) (fun _ _ _ w => w.2.2.2.1)
  have u : Fast (world C) 0 Case.r := Fast.varReg
    (l.poly.le (fun _ => Nat.lt_two_pow_self.le)) 2 (by change 2 < 3; decide) (fun _ _ _ w => w.2.2.2.2)
  exact ⟨l,u,fun _ => rfl,fun _ => rfl,fun _ => pad_r _ _⟩

theorem fastB (C : ℕ) : Fast (world C) 0 Case.B :=
  ((scales C).sizeF.pow C).add (Fast.const _ 1)
theorem fastR (C : ℕ) : Fast (world C) 0 Case.R := (scales C).sizeF.pow 3

theorem rawF {f : I → Case C} {i j : I → ℕ}
    (v : SubC (world C) E f) (x : Fast E 0 i) (y : Fast E 0 j) :
    Fast E 0 (fun t => (f t).raw (i t) (j t)) := by
  have z := (fastN C).sub v
  apply x.split z
  · intro J F g u li
    apply (y.sub u).split (z.sub u)
    · intro K G b w lj
      have d := u.trans w
      have h := v.trans d
      have a := ((((z.sub d).mul (x.sub d)).add (y.sub d)).add (Fast.const _ 1))
      apply a.rom
      · exact (((scales C).sizeF.pow C).sub h).poly.le (fun _ => raw_le _ _ _)
      · intro t H s e
        have hyp := h.imp _ _ _ e
        have low : (f (g (b t))).n * i (g (b t)) + j (g (b t)) + 1 < H.base := by
          rw [hyp.1]
          exact Nat.succ_lt_succ (flatLt (li _) (lj _))
        exact (hyp.2.1 _ low).trans (inRange _ (li _) (lj _)).symm
    · intro K G b w lj
      exact (Fast.const G 0).cong fun t => by
        simp only [raw,dif_pos (li _),dif_neg (not_lt.mpr (lj t))]
  · intro J F g u li
    exact (Fast.const F 0).cong fun t => by simp only [raw,dif_neg (not_lt.mpr (li t))]

theorem edgeF (C : ℕ) :
    MatC (world C) 0 Case.R Case.L (fun a => a.edge) := by
  intro J F f i j u fi fj _ _
  have ht := (fastR C).sub u
  exact ZF.iteLT (Fast.const _ 0) (rawF u fi fj) (ZF.one ht 0) (ZF.zero ht 0)

theorem upF (C : ℕ) :
    MatC (world C) 0 Case.R Case.L (fun a => a.up) := by
  intro J F f i j u fi fj li lj
  exact ZF.iteLT fi fj (edgeF C u fi fj li lj) (ZF.zero ((fastR C).sub u) 0)

theorem rowsF (C : ℕ) :
    Each (world C) 4064 (dim Case.L) (fun a i => roster a.L (a.vals i)) := by
  intro J F f i u fi _
  apply ((scales C).sub u).rosterF (x := fun j => (f j).vals (i j))
    ((fastB C).sub u) (fun j => row _ _) _ (fun j => short _ _)
  intro K G g b w fb _
  exact (Fast.const _ 1).maxN (rawF (u.trans w) (fi.sub w) fb)

theorem solved (C : ℕ) : Fast (world C) 6138 (fun a => triangleCount a.w) := by
  have sc := scales C
  refine Fast.memo (E := world C) (n := dim Case.L)
    (a := fun a i => roster a.L (a.vals i)) (b := fun a => triangleCount a.w)
    (k := 4064) (l := 2048) (t := 6138) sc.sizeF sc.sb (rowsF C) (by decide) ?_
  intro F u computed
  have network : Network F Case.L Case.r Case.vals := by
    refine ⟨sc.sub u,?_⟩
    intro J G f i v fi li
    have w := u.trans v
    refine ⟨sc.sub w,fun _ => short _ _,?_,computed v fi li⟩
    intro D H g j d fj _
    exact (Fast.const _ 1).maxN (rawF (w.trans d) (fi.sub d) fj)
  have x : MatC F 0 Case.R Case.L (fun a => a.up) :=
    fun v fi fj li lj => upF C (u.trans v) fi fj li lj
  have y : MatC F 0 Case.R Case.L (fun a => a.edge) :=
    fun v fi fj li lj => edgeF C (u.trans v) fi fj li lj
  exact (network.answerF ((fastR C).sub u) x x y).val.cong counted

end Case
end CopTri

/- Boot — Construct the initial registers by iterating until the padded size suffices -/
namespace CopTri
open OMA.S_mo_104415

variable {C n m : ℕ}

structure Space (C n m : ℕ) : Prop where
  base : n*n+1 < m
  lim : n+2 < m
  padOK : pad C n < m
  span : basePad*(n+2) < m

theorem Space.two (h : Space C n m) : 2 < m := (Nat.le_add_left 2 n).trans_lt h.lim

theorem Space.bp (h : Space C n m) : basePad < m :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos (n+1))).trans_lt h.span

theorem Space.hi (h : Space C n m) {j : ℕ} (e : j ≤ rounds n) :
    basePad^j < m := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt basePad_gt) e).trans_lt
      ((round_high _).trans_lt h.span)

theorem Space.pw (h : Space C n m) {j : ℕ} (e : j ≤ rounds n) :
    2^(floorLog C+j) < m :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left e (floorLog C))).trans_lt
    h.padOK

theorem Space.dp (h : Space C n m) {j : ℕ} (e : j ≤ rounds n) :
    floorLog C+j < m := Nat.lt_two_pow_self.trans (h.pw e)

def cold (C n j : ℕ) : Words
  | 0 => 1
  | 1 => n*n+1
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => n
  | 6 => 2^(floorLog C + j)
  | 7 => floorLog C + j
  | 8 => basePad^j
  | 9 => n+2
  | 10 => basePad
  | 11 => 2
  | _+12 => 0

theorem Ex.out {a r h s g k} {s' : Words} (x : Ex m a r h s g k) (e : s = s') :
    Ex m a r h s' g k := e ▸ x

def warm (C : ℕ) : Code :=
  ((((((((((Code.rd 5 2).seq (.cn 0 1)).seq (.cn 3 1)).seq (.op .mul 1 5 5)).seq
    (.op .add 1 1 3)).seq (.cn 6 (2^(floorLog C+0)))).seq (.cn 7 (floorLog C+0))).seq
    (.cn 8 1)).seq (.cn 10 basePad)).seq (.cn 11 2)).seq (.op .add 9 5 11)

set_option maxHeartbeats 1000000 in
theorem warm_works (w : Fin n → Fin n → ℕ) (h : Space C n m) :
    Ex m (warm C) (fun _ => 0) (inputMemory n w) (cold C n 0) (inputMemory n w) 11 := by
  have h1 : 1 < m := lt_trans (by decide) h.two
  have a := (Ex.rd (m := m) (h := inputMemory n w) (r := fun _ => 0) (d := 5) (i := 2))
  have b := (a.seq (.cn (d := 0) h1)).seq (.cn (d := 3) h1)
  have c := b.seq (.op (o := .mul) (d := 1) (i := 5) (j := 5) (v := n*n)
    (Nat.mod_eq_of_lt (Nat.lt_of_succ_lt h.base)))
  have d := c.seq (.op (o := .add) (d := 1) (i := 1) (j := 3) (v := n*n+1)
    (Nat.mod_eq_of_lt h.base))
  have e := d.seq (.cn (d := 6) (h.pw (Nat.zero_le _)))
  have f := e.seq (.cn (d := 7) (h.dp (Nat.zero_le _)))
  have g := ((f.seq (.cn (d := 8) h1)).seq (.cn (d := 10) h.bp)).seq (.cn (d := 11) h.two)
  have a' := g.seq (.op (o := .add) (d := 9) (i := 5) (j := 11) (v := n+2)
    (Nat.mod_eq_of_lt h.lim))
  refine a'.out ?_
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | 8 => exact (pow_zero basePad).symm
  | 9 | 10 | 11 | _+12 => rfl

def spin : Code :=
  ((Code.op .mul 8 8 10).seq (.op .mul 6 6 11)).seq (.op .add 7 7 3)

theorem spin_works (v : Words) (h : Space C n m) {j : ℕ} (e : j < rounds n) :
    Ex m spin (cold C n j) v (cold C n (j+1)) v 3 := by
  have a := Ex.op (m := m) (o := .mul) (d := 8) (i := 8) (j := 10)
    (r := cold C n j) (h := v) (v := basePad^(j+1)) (by
      change (basePad^j * basePad) % m = _
      rw [← pow_succ,Nat.mod_eq_of_lt (h.hi e)])
  have b := a.seq (.op (o := .mul) (d := 6) (i := 6) (j := 11) (v := 2^(floorLog C+(j+1)))
    (by
      change (2^(floorLog C+j) * 2) % m = _
      rw [← pow_succ,Nat.add_assoc]
      exact Nat.mod_eq_of_lt (h.pw e)))
  have c := b.seq (.op (o := .add) (d := 7) (i := 7) (j := 3) (v := floorLog C+(j+1))
    (Nat.mod_eq_of_lt (h.dp e)))
  refine c.out ?_
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _+12 => rfl

theorem spin_loop (v : Words) (h : Space C n m) :
    Ex m (.loop 8 9 spin) (cold C n 0) v (cold C n (rounds n)) v (5*rounds n+2) := by
  suffices ∀ b j : ℕ, j+b = rounds n →
      Ex m (.loop 8 9 spin) (cold C n j) v (cold C n (rounds n)) v (5*b+2) by
    exact this _ _ (Nat.zero_add _)
  intro b
  induction b with
  | zero =>
    intro j e
    rw [Nat.add_zero] at e
    subst j
    exact .stop (round_out n)
  | succ b ih =>
    intro j e
    have lj : j < rounds n := by omega
    exact .weaken (.more (round_low lj) (spin_works v h lj) (ih (j+1) (by omega))) (by omega)

def boot (C : ℕ) : Code := (warm C).seq (.loop 8 9 spin)

theorem boot_works (w : Fin n → Fin n → ℕ) (h : Space C n m) :
    Ex m (boot C) (fun _ => 0) (inputMemory n w) (cold C n (rounds n)) (inputMemory n w)
      (11+(5*rounds n+2)) :=
  (warm_works w h).seq (spin_loop _ h)

end CopTri

/- Width — Bound all addresses and arithmetic by one uniform word size -/
namespace CopTri
open OMA.S_mo_104415

def wordM (width n : ℕ) := 2 ^ (width * ((n+2).log2+1))

theorem fits_P {x n width : ℕ} (hx : x < (n+2)^width) : x < wordM width n := by
  unfold wordM
  rw [Nat.mul_comm,pow_mul]
  exact hx.trans_le (Nat.pow_le_pow_left Nat.lt_log2_self.le _)

theorem pad_poly (C n : ℕ) : pad C n ≤ (n+2)^(padCost C+1) := by
  have e : padCost C ≤ (n+2)^(padCost C) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
  have u : pad C n ≤ size (pad C n) := by
    rw [size_pow]
    exact le_self_pow₀ (Nat.zero_lt_of_lt (pad_two C n) : 1 ≤ pad C n) (by decide : (2048:ℕ) ≠ 0)
  rw [pow_succ]
  exact u.trans ((pad_hi C n).trans (Nat.mul_le_mul_right _ e))

namespace Case
variable {C : ℕ}

def budget (t e : ℕ) (a : Case C) :=
  2 + (a.n*a.n+1) + (a.n+2) + a.L + basePad*(a.n+2) + a.L^e + t*a.L^6138

theorem space (a : Case C) (t e : ℕ) : Space C a.n (budget t e a) := by
  unfold budget L
  constructor <;> omega

theorem budget_poly (C t e : ℕ) : Poly (world C) (budget t e) := by
  have n := (fastN C).poly
  have nn := (n.mul n).add (Poly.cst _ 1)
  have w := n.add (Poly.cst _ 2)
  have v := (((Poly.cst _ 2).add nn).add w).add (scales C).get.poly
  have f := v.add ((Poly.cst _ basePad).mul w)
  exact (f.add ((scales C).get.pow e).poly).add
    ((Poly.cst _ t).mul ((scales C).get.pow 6138).poly)

theorem input_blank (a : Case C) (z : ℕ) :
    inputMemory a.n a.w (a.n*a.n+1+z) = 0 := by
  have h : ¬(a.n*a.n+z)/a.n < a.n := by
    by_cases e : a.n = 0
    · rw [e]
      exact Nat.not_lt_zero _
    · rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero e)]
      exact not_lt.mpr (Nat.le_add_right _ _)
  rw [show a.n*a.n+1+z = a.n*a.n+z+1 by omega,inputMemory,dif_neg h]

def init (t e : ℕ) (a : Case C) : Heap where
  cap := budget t e a
  base := a.n*a.n+1
  top := 1
  mem := inputMemory a.n a.w
  mark _ := False
  pos := (a.space t e).two.le
  lt := (a.space t e).base
  tp := Nat.zero_lt_one
  empty _ _ _ := input_blank a _

def seed (a : Case C) : Words := fun j => cold C a.n (rounds a.n) (j+5)

theorem seeded (t e : ℕ) (a : Case C) :
    (world C).holds a (a.init t e) a.seed := by
  have h := a.space t e
  have lt : a.n < budget t e a := lt_trans (by omega : a.n < a.n+2) h.lim
  exact ⟨rfl,fun _ _ => rfl,⟨rfl,lt⟩,⟨rfl,h.padOK⟩,⟨rfl,h.dp le_rfl⟩⟩

theorem match_boot (t e : ℕ) (a : Case C) :
    cold C a.n (rounds a.n) = regs (a.init t e) a.seed 0 := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem budget_exp (t e : ℕ) (a : Case C) :
    a.L^e ≤ (a.init t e).cap := by
  change _ ≤ budget _ _ _
  unfold budget
  omega

theorem budget_time (t e : ℕ) (a : Case C) :
    (a.init t e).top + t*a.L^6138 ≤ (a.init t e).cap := by
  change 1 + _ ≤ budget _ _ _
  unfold budget
  omega

theorem width_exists (C t e : ℕ) :
    ∃ w : ℕ, C+4 ≤ w ∧ ∀ a : Case C, Big (a.init t e) (wordM w a.n) := by
  have v := (Poly.cst _ 2).mul (budget_poly C t e)
  have u := v.add (Poly.cst _ 2)
  obtain ⟨k,hk⟩ := ((u.mul u).add v).nat
  let w := (padCost C+1)*k+(C+4)
  refine ⟨w,Nat.le_add_left _ _,fun a => ?_⟩
  change (2*budget t e a+2)^2+2*budget t e a < wordM w a.n
  rw [sq]
  apply fits_P
  refine (hk a).trans_le ?_
  calc
    _ ≤ ((a.n+2)^(padCost C+1))^k := Nat.pow_le_pow_left (pad_poly C _) _
    _ = (a.n+2)^((padCost C+1)*k) := (pow_mul _ _ _).symm
    _ ≤ (a.n+2)^w := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)

end Case
end CopTri

/- Finish — Count initialization, computation, the final copy and a halt instruction -/
namespace CopTri
open OMA.S_mo_104415

def finalCode (C : ℕ) (p : Code) : Code :=
  ((boot C).seq p).seq (.op .add 0 8 2)

def closedCode (a : Code) := a.emit 0 ++ [Instr.halt]

theorem Ex.finish {m a r h s g k} (x : Ex m a r h s g k) :
    Reaches (closedCode a) m ⟨0,r,h,false⟩ ⟨0+a.len,s,g,true⟩ (k+1) := by
  have incl : AtCode (closedCode a) 0 (a.emit 0 ++ [Instr.halt]) := by
    intro i _
    rw [Nat.zero_add]
    rfl
  have e := incl.right.one
  rw [Code.elen,Nat.zero_add] at e
  exact (x.sound incl.left).seq (.first (by simp [step,e]))

def ticks (C t n : ℕ) := (11+(5*rounds n+2)) + t * pad C n^6138 + 1 + 1

def timeK (C t : ℕ) := (t+20)^2048 * padCost C^6138

theorem ticks_le (C t n : ℕ) : ticks C t n ≤ (t+20)*pad C n^6138 := by
  have a := exp_big C n
  rw [size_pow] at a
  have h := Nat.zero_lt_of_lt (pad_two C n)
  have b := a.trans (pow_le_pow_right₀ (show 1 ≤ pad C n from h) (by decide : 2048 ≤ 6138))
  have c : 1 ≤ pad C n^6138 := pow_pos h 6138
  rw [Nat.add_mul]
  unfold ticks
  omega

theorem time_le {C t n u : ℕ} (h : u ≤ ticks C t n) :
    u^2048 ≤ timeK C t * (n+2)^6138 := by
  have e : (pad C n^6138)^2048 = (size (pad C n))^6138 := by
    rw [size_pow,← pow_mul,← pow_mul,Nat.mul_comm 6138]
  calc
    _ ≤ ((t+20)*pad C n^6138)^2048 := pow_le_pow_left₀ (Nat.zero_le _) (h.trans (ticks_le _ _ _)) 2048
    _ = (t+20)^2048 * (size (pad C n))^6138 := by rw [mul_pow,e]
    _ ≤ (t+20)^2048 * (padCost C*(n+2))^6138 :=
      Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) (pad_hi C n) 6138)
    _ = timeK C t * (n+2)^6138 := by rw [mul_pow,timeK,Nat.mul_assoc]

theorem full_bound {C t n u : ℕ} (h : u ≤ ticks C t n) :
    u^2048 ≤ timeK C t * (n+2)^(3*2048-1) :=
  (time_le h).trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by omega : 1 ≤ n+2) (by decide : 6138 ≤ 3*2048-1)))

namespace Case
variable {C t e w : ℕ} {p : Code}

theorem start (a : Case C) {m : ℕ} (h : Big (a.init t e) m) :
    Ex m (boot C) (fun _ => 0) (inputMemory a.n a.w)
      (regs (a.init t e) a.seed 0) (a.init t e).mem (11+(5*rounds a.n+2)) := by
  have b := a.space t e
  have f : budget t e a < m := h.lt
  have v : Space C a.n m :=
    ⟨b.base.trans f,b.lim.trans f,b.padOK.trans f,b.span.trans f⟩
  exact (boot_works _ v).out (match_boot t e a)

theorem finished (a : Case C)
    (h : Big (a.init t e) (wordM w a.n))
    (x : Result (wordM w a.n) p (a.init t e) a.seed 3 (t*a.L^6138) (triangleCount a.w)) :
    ∃ l ≤ ticks C t a.n,
      (run (closedCode (finalCode C p)) w a.n a.w l).halted = true ∧
      (run (closedCode (finalCode C p)) w a.n a.w l).reg 0 = triangleCount a.w := by
  obtain ⟨g,s,flow,grow,_,eq,lt⟩ := x
  have z : Ex (wordM w a.n) (.op .add 0 8 2) (regs g s 0) g.mem
      (Function.update (regs g s 0) 0 (s 3)) g.mem 1 :=
    .op (Nat.mod_eq_of_lt (lt.trans (h.after grow.toExtH).lt))
  have q := (((a.start h).seq flow).seq z).finish
  obtain ⟨l,hl,runEq⟩ := q
  unfold L at hl
  refine ⟨l,hl,?_⟩
  have v : run (closedCode (finalCode C p)) w a.n a.w l =
      ⟨0+(finalCode C p).len,Function.update (regs g s 0) 0 (s 3),g.mem,true⟩ := runEq
  rw [v]
  exact ⟨rfl,eq⟩

end Case
end CopTri

/- Final — Choose a single program and constants before quantifying over inputs -/
open CopTri OMA.S_mo_104415

theorem OMA.solution : type_of% @OMA.S_mo_104415.main := by
  intro C
  obtain ⟨p,t,e,exec⟩ := (Case.solved C).code 3 le_rfl
  obtain ⟨w,hw,width⟩ := Case.width_exists C t e
  refine ⟨closedCode (finalCode C p),w,timeK C t,2048,hw,by decide,?_⟩
  intro n x hx
  let a : Case C := ⟨n,x,hx⟩
  dsimp only [Case.world] at exec
  have z := exec a (a.init t e) a.seed (wordM w a.n)
    (a.seeded t e) (width a) (a.budget_exp t e) (a.budget_time t e)
  obtain ⟨l,hl,stop,out⟩ := a.finished (width a) z
  exact ⟨l,full_bound hl,stop,out⟩
