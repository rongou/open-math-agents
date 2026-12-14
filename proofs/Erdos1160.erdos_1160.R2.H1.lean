import OMAReductions.R_Erdos1160_erdos_1160_R2
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.SetLike.Fintype
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Atoms
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Choose.Factorization

-- Source module LargeRange
namespace Erdos1160Certificate

/-- Scaled integer comparison between the solvable-group upper exponent and the
square-map lower exponent, with no truncated subtraction in the inequality. -/
def LargeComparison (m d r : Nat) : Prop :=
  d + r = m ∧ r ≤ d * (d + 1) / 2 ∧
  10^10 * m^3 + (6 * 158496^2) * (2*m + d^2 + r^2) ≤
    (6 * 158496^2) * r * (d * (d+1) / 2)

instance (m d r : Nat) : Decidable (LargeComparison m d r) := by
  unfold LargeComparison
  infer_instance

end Erdos1160Certificate

namespace Erdos1160Certificate

/-- This exact power inequality gives the rational lower estimate on log₂ 3
used in the large-range comparison after taking logarithms. -/
theorem logThreeInput : 2^158496 < (3 : Nat)^100000 := by
  decide +kernel

end Erdos1160Certificate

-- Source module SquareRecovery
namespace Erdos1160Certificate.SquareRecovery

/-- Vectors over F₂, represented by their coordinate functions. -/
abbrev Vec (n : Nat) := Fin n → Bool

def plus {n : Nat} (x y : Vec n) : Vec n := fun t => x t ^^ y t

def basis {d : Nat} (i : Fin d) : Vec d := fun u => decide (u = i)

def xorSum {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => f a ^^ xorSum f as

private theorem shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sum_plus {α : Type} (xs : List α) (f g : α → Bool) :
    xorSum (fun a => f a ^^ g a) xs = (xorSum f xs ^^ xorSum g xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [xorSum, ih] using (shuffle (f x) (g x) (xorSum f xs) (xorSum g xs))

private theorem sum_if_eq {α : Type} [DecidableEq α] (xs : List α)
    (x : α) (f : α → Bool) (h : xs.Nodup) :
    xorSum (fun u => if u = x then f u else false) xs =
      if x ∈ xs then f x else false := by
  induction xs with
  | nil => simp [xorSum]
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    by_cases he : a = x
    · subst a
      simp only [xorSum, ih hs, if_neg ha, Bool.xor_false, List.mem_cons, true_or, if_true]
    · simp only [xorSum, ih hs, if_neg he, Bool.false_xor, List.mem_cons, Ne.symm he, false_or]

def gate (b v : Bool) : Bool := if b then v else false

def pairing {d r : Nat} (c : Fin d → Fin d → Vec r) (x y : Vec d) : Vec r :=
  fun s => xorSum (fun i => gate (x i)
    (xorSum (fun j => gate (y j) (if i ≤ j then c i j s else false))
      (List.finRange d))) (List.finRange d)

theorem pairing_basis {d r : Nat} (c : Fin d → Fin d → Vec r) (i j : Fin d) :
    pairing c (basis i) (basis j) = (fun s => if i ≤ j then c i j s else false) := by
  funext s
  simp only [pairing, gate, basis, decide_eq_true_eq]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp

private theorem gate_left (a b v : Bool) :
    gate (a ^^ b) v = (gate a v ^^ gate b v) := by
  cases a <;> cases b <;> cases v <;> decide

private theorem gate_right (a v w : Bool) :
    gate a (v ^^ w) = (gate a v ^^ gate a w) := by
  cases a <;> cases v <;> cases w <;> decide

theorem pairing_left {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c (plus x y) z = plus (pairing c x z) (pairing c y z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus]

theorem pairing_right {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c x (plus y z) = plus (pairing c x y) (pairing c x z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus, gate_right]

/-- The central coordinate of the square of any lift of x. -/
def squareMap {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) : Vec r :=
  pairing c x x

def mul {d r : Nat} (c : Fin d → Fin d → Vec r)
    (g h : Vec d × Vec r) : Vec d × Vec r :=
  (plus g.1 h.1, plus (plus g.2 h.2) (pairing c g.1 h.1))

theorem diagonal {d r : Nat} (c : Fin d → Fin d → Vec r) (i : Fin d) :
    squareMap c (basis i) = c i i := by
  funext s
  simp [squareMap, pairing_basis]

theorem offDiagonal {d r : Nat} (c : Fin d → Fin d → Vec r)
    (i j : Fin d) (h : i < j) :
    plus (plus (squareMap c (plus (basis i) (basis j))) (squareMap c (basis i)))
      (squareMap c (basis j)) = c i j := by
  funext s
  have hij : i ≤ j := Fin.le_of_lt h
  have hji : ¬j ≤ i := by omega
  simp only [squareMap, pairing_left, pairing_right, pairing_basis, plus,
    Fin.le_refl, hij, hji, if_true, if_false]
  cases c i i s <;> cases c i j s <;> cases c j j s <;> rfl

/-- Equality of square maps determines every used coefficient. -/
theorem coefficients_of_square {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : squareMap c = squareMap c') {i j : Fin d} (hij : i ≤ j) :
    c i j = c' i j := by
  by_cases he : i = j
  · subst j
    rw [← diagonal c i, ← diagonal c' i, h]
  · have lt : i < j := by omega
    rw [← offDiagonal c i j lt, ← offDiagonal c' i j lt, h]

end Erdos1160Certificate.SquareRecovery

-- Source module NormalizedOrbit
namespace Erdos1160Certificate.SquareRecovery

def zeroVec (r : Nat) : Vec r := fun _ => false

def Additive {r s : Nat} (B : Vec r → Vec s) : Prop :=
  ∀ x y, B (plus x y) = plus (B x) (B y)

theorem zero_of_additive {r s : Nat} {B : Vec r → Vec s} (h : Additive B) :
    B (zeroVec r) = zeroVec s := by
  have hx := h (zeroVec r) (zeroVec r)
  change B (zeroVec r) = _ at hx
  funext i
  simpa [plus, zeroVec] using congrFun hx i

/-- Keep the specified coordinates. -/
def mask {r : Nat} (xs : List (Fin r)) (x : Vec r) : Vec r :=
  fun i => if i ∈ xs then x i else false

theorem mask_cons {r : Nat} {xs : List (Fin r)} {i : Fin r}
    (h : i ∉ xs) (x : Vec r) : mask (i::xs) x =
      plus (if x i then basis i else zeroVec r) (mask xs x) := by
  funext j
  by_cases e : j = i
  · subst j
    cases hx : x i <;> simp [mask, plus, basis, zeroVec, hx, h]
  · cases x i <;> simp [mask, plus, basis, zeroVec, e]

theorem additive_eq_of_basis {r s : Nat} {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h : ∀ i, B (basis i) = B' (basis i)) : B = B' := by
  have agree (xs : List (Fin r)) (hx : xs.Nodup) (x : Vec r) :
      B (mask xs x) = B' (mask xs x) := by
    induction xs with
    | nil =>
      change B (zeroVec r) = B' (zeroVec r)
      rw [zero_of_additive hb, zero_of_additive hb']
    | cons i xs ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hx
      rw [mask_cons hi, hb, hb', ih ht]
      cases x i <;> simp [h, zero_of_additive hb, zero_of_additive hb']
  funext x
  have hm : mask (List.finRange r) x = x := by
    funext i; simp [mask]
  simpa only [hm] using agree (List.finRange r) (List.nodup_finRange r) x

/-- Probe a square map on the diagonal, or polarize it off the diagonal. -/
def probe {d r : Nat} (q : Vec d → Vec r) (i j : Fin d) : Vec r :=
  if i = j then q (basis i)
  else plus (plus (q (plus (basis i) (basis j))) (q (basis i))) (q (basis j))

theorem probe_square {d r : Nat} (c : Fin d → Fin d → Vec r) {i j : Fin d} (h : i ≤ j) :
    probe (squareMap c) i j = c i j := by
  by_cases e : i = j
  · subst j; simpa [probe] using diagonal c i
  · simpa [probe, e] using offDiagonal c i j (by omega)

theorem probe_comp {d r s : Nat} (q : Vec d → Vec r) {B : Vec r → Vec s}
    (h : Additive B) (i j : Fin d) : probe (B ∘ q) i j = B (probe q i j) := by
  by_cases e : i = j
  · simp [probe, e]
  · simp only [probe, if_neg e, Function.comp_apply]
    rw [h, h]

/-- The chosen slots have the fixed, ordered standard-basis coefficients. -/
def Normalized {d r : Nat} (slot : Fin r → Fin d × Fin d)
    (c : Fin d → Fin d → Vec r) : Prop :=
  ∀ z, c (slot z).1 (slot z).2 = basis z

/-- Both maps go FROM their normalized square data TO the same representative.
The common quotient change A identifies the two transported square maps.
No invertibility assumption on A is needed for this uniqueness lemma. -/
theorem target_change_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x)) : B = B' := by
  have heq : B ∘ squareMap c = B' ∘ squareMap c' :=
    funext fun x => (h1 x).trans (h2 x).symm
  apply additive_eq_of_basis hb hb'
  intro z
  have h := congrArg (fun u => probe u (slot z).1 (slot z).2) heq
  simpa only [probe_comp _ hb, probe_comp _ hb', probe_square _ (hs z), hc z, hc' z] using h

/-- Injectivity of either common target change yields equality of all entries
on and above the diagonal. Lower-triangle entries are unused by the form. -/
theorem normalized_coefficients_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x))
    (inj : ∀ x y, B x = B y → x = y) (i j : Fin d) (hij : i ≤ j) :
    c i j = c' i j := by
  have eqB := target_change_unique hs hc hc' A q hb hb' h1 h2
  subst B'
  apply coefficients_of_square _ hij
  exact funext fun x => inj _ _ ((h1 x).trans (h2 x).symm)

end Erdos1160Certificate.SquareRecovery

-- Source module BinaryGroup
namespace Erdos1160

/-- A bilinear map between binary vector spaces in bit-vector coordinates. -/
structure BinaryForm (d r : Nat) where
  eval : BitVec d → BitVec d → BitVec r
  left_add : ∀ x y z, eval (x ^^^ y) z = eval x z ^^^ eval y z
  right_add : ∀ x y z, eval x (y ^^^ z) = eval x y ^^^ eval x z

namespace BinaryForm
variable {d r : Nat} (B : BinaryForm d r)
abbrev Carrier (d r : Nat) := BitVec d × BitVec r

@[simp] theorem left_zero (z : BitVec d) : B.eval (0#d) z = 0 := by
  simpa using B.left_add 0 0 z
@[simp] theorem right_zero (x : BitVec d) : B.eval x (0#d) = 0 := by
  simpa using B.right_add x 0 0

def mul (a b : Carrier d r) : Carrier d r :=
  (a.1 ^^^ b.1, (a.2 ^^^ b.2) ^^^ B.eval a.1 b.1)

def inv (a : Carrier d r) : Carrier d r := (a.1, a.2 ^^^ B.eval a.1 a.1)

theorem mul_assoc (a b c : Carrier d r) :
    B.mul (B.mul a b) c = B.mul a (B.mul b c) := by
  apply Prod.ext
  · exact BitVec.xor_assoc _ _ _
  · simp only [mul, B.left_add, B.right_add]
    ac_rfl

@[simp] theorem one_mul (a : Carrier d r) : B.mul (0,0) a = a := by
  simp [mul]
@[simp] theorem mul_one (a : Carrier d r) : B.mul a (0,0) = a := by
  simp [mul]
@[simp] theorem inv_mul (a : Carrier d r) : B.mul (B.inv a) a = (0,0) := by
  apply Prod.ext
  · exact BitVec.xor_self
  · change ((a.2 ^^^ B.eval a.1 a.1) ^^^ a.2) ^^^ B.eval a.1 a.1 = 0
    calc
      _ = (a.2 ^^^ a.2) ^^^ (B.eval a.1 a.1 ^^^ B.eval a.1 a.1) := by ac_rfl
      _ = 0 := by simp
@[simp] theorem mul_inv (a : Carrier d r) : B.mul a (B.inv a) = (0,0) := by
  simp [inv,mul,← BitVec.xor_assoc]
theorem square (a : Carrier d r) : B.mul a a = (0,B.eval a.1 a.1) := by
  simp [mul]
theorem central (w : BitVec r) (a : Carrier d r) :
    B.mul (0,w) a = B.mul a (0,w) := by simp [mul,BitVec.xor_comm]

/-- Closure of the identity under right multiplication by a square. -/
inductive SquareProduct : Carrier d r → Prop
  | one : SquareProduct (0,0)
  | step {x} (hx : SquareProduct x) (y : Carrier d r) :
      SquareProduct (B.mul x (B.mul y y))

theorem squareProduct_fst {x : Carrier d r} (hx : B.SquareProduct x) : x.1 = 0 := by
  induction hx with
  | one => rfl
  | step hx y ih => simp [mul,ih]

/-- Every multiplicative identity-preserving map transports products of squares. -/
theorem map_squareProduct {d' r' : Nat} (C : BinaryForm d' r')
    (f : Carrier d r → Carrier d' r') (hf1 : f (0,0) = (0,0))
    (hfm : ∀ a b, f (B.mul a b) = C.mul (f a) (f b))
    {x : Carrier d r} (hx : B.SquareProduct x) : C.SquareProduct (f x) := by
  induction hx with
  | one => rw [hf1]; exact .one
  | step hx y ih => rw [hfm,hfm]; exact .step ih (f y)

end BinaryForm
end Erdos1160

-- Source module BinaryIso
namespace Erdos1160.BinaryForm
variable {d r e s : Nat} {B : BinaryForm d r} {C : BinaryForm e s}

structure ProductMap (B : BinaryForm d r) (C : BinaryForm e s) where
  toFun : Carrier d r → Carrier e s
  one : toFun (0,0) = (0,0)
  mul : ∀ a b, toFun (B.mul a b) = C.mul (toFun a) (toFun b)

namespace ProductMap
variable (f : ProductMap B C)
def base (x : BitVec d) : BitVec e := (f.toFun (x,0)).1
def fiber (w : BitVec r) : BitVec s := (f.toFun (0,w)).2

theorem on_fiber (h : ∀ w, B.SquareProduct (0,w)) (w : BitVec r) :
    f.toFun (0,w) = (0,f.fiber w) := by
  apply Prod.ext
  · exact C.squareProduct_fst (B.map_squareProduct C f.toFun f.one f.mul (h w))
  · rfl

theorem first_coord (h : ∀ w, B.SquareProduct (0,w)) (x : BitVec d) (w : BitVec r) :
    (f.toFun (x,w)).1 = f.base x := by
  have split : B.mul (x,0) (0,w) = (x,w) := by simp [BinaryForm.mul]
  rw [← split,f.mul,f.on_fiber h]
  simp [BinaryForm.mul,base]

theorem base_add (h : ∀ w, B.SquareProduct (0,w)) (x y : BitVec d) :
    f.base (x ^^^ y) = f.base x ^^^ f.base y := by
  have eq := congrArg Prod.fst (f.mul (x,0) (y,0))
  simpa only [BinaryForm.mul, BitVec.zero_xor, f.first_coord h] using eq

theorem fiber_add (h : ∀ w, B.SquareProduct (0,w)) (u v : BitVec r) :
    f.fiber (u ^^^ v) = f.fiber u ^^^ f.fiber v := by
  have eq := congrArg Prod.snd (f.mul (0,u) (0,v))
  rw [f.on_fiber h u, f.on_fiber h v] at eq
  simpa [BinaryForm.mul,fiber] using eq

theorem square_relation (x : BitVec d) :
    f.fiber (B.eval x x) = C.eval (f.base x) (f.base x) := by
  have eq := congrArg Prod.snd (f.mul (x,0) (x,0))
  simpa only [B.square,C.square,base,fiber] using eq

end ProductMap
end Erdos1160.BinaryForm

-- Source module TriangularForm
namespace Erdos1160Certificate.TriangularForm

open Erdos1160 SquareRecovery

def unpack {n : Nat} (w : BitVec n) : Vec n := fun i => w.getLsbD i.val

def pack {n : Nat} (v : Vec n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn v)).cast List.length_ofFn

@[simp] theorem unpack_pack {n : Nat} (v : Vec n) : unpack (pack v) = v := by
  funext i
  have hi : i.val < (List.ofFn v).length := by simp
  simp only [unpack, pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

@[simp] theorem pack_unpack {n : Nat} (w : BitVec n) : pack (unpack w) = w := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  exact congrFun (unpack_pack (unpack w)) ⟨i,hi⟩

@[simp] theorem unpack_xor {n : Nat} (x y : BitVec n) :
    unpack (x ^^^ y) = plus (unpack x) (unpack y) := by
  funext i; simp [unpack, plus]

@[simp] theorem pack_plus {n : Nat} (v w : Vec n) :
    pack (plus v w) = pack v ^^^ pack w := by
  rw [← pack_unpack (pack v ^^^ pack w)]
  simp only [unpack_xor, unpack_pack]

/-- The coefficient construction realizes the bilinear form used in the
twisted group product, with the triangular convention on i and j. -/
def form {d r : Nat} (c : Fin d → Fin d → Vec r) : BinaryForm d r where
  eval x y := pack (pairing c (unpack x) (unpack y))
  left_add x y z := by simp [pairing_left]
  right_add x y z := by simp [pairing_right]

theorem square_eval {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) :
    (form c).eval (pack x) (pack x) = pack (squareMap c x) := by
  simp [form, squareMap]

end Erdos1160Certificate.TriangularForm

-- Source module BasisTag
namespace Erdos1160Certificate.BasisTag

open SquareRecovery TriangularForm

private theorem posWidth {d e : Nat} (k : Fin (d*e)) : 0 < e := by
  cases e with
  | zero => simpa using k.isLt
  | succ n => omega

def row {d e : Nat} (k : Fin (d*e)) : Fin d :=
  ⟨k.val/e, (Nat.div_lt_iff_lt_mul (posWidth k)).mpr k.isLt⟩

def col {d e : Nat} (k : Fin (d*e)) : Fin e :=
  ⟨k.val%e, Nat.mod_lt _ (posWidth k)⟩

def cell {d e : Nat} (i : Fin d) (j : Fin e) : Fin (d*e) :=
  ⟨i.val*e + j.val, calc
    i.val*e + j.val < i.val*e + e := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*e := (Nat.succ_mul _ _).symm
    _ ≤ d*e := Nat.mul_le_mul_right _ i.isLt⟩

@[simp] theorem row_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    row (cell i j) = i := by
  apply Fin.ext
  change (i.val*e+j.val)/e = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] theorem col_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    col (cell i j) = j := Fin.ext (Nat.mul_add_mod_of_lt j.isLt)

/-- One stored bit for each coordinate of each basis image. -/
def tag {d e : Nat} (f : Vec d → Vec e) : BitVec (d*e) :=
  pack (fun k => f (basis (row k)) (col k))

@[simp] theorem decode_cell {d e : Nat} (f : Vec d → Vec e) (i : Fin d) (j : Fin e) :
    unpack (tag f) (cell i j) = f (basis i) j := by
  simp [tag]

theorem basis_images_of_tag {d e : Nat} {f g : Vec d → Vec e}
    (h : tag f = tag g) (i : Fin d) : f (basis i) = g (basis i) := by
  funext j
  simpa only [decode_cell] using congrArg (fun w => unpack w (cell i j)) h

def wordTag {d e : Nat} (f : BitVec d → BitVec e) : BitVec (d*e) :=
  tag (fun x => unpack (f (pack x)))

theorem word_basis_of_tag {d e : Nat} {f g : BitVec d → BitVec e}
    (h : wordTag f = wordTag g) (i : Fin d) :
    f (pack (basis i)) = g (pack (basis i)) := by
  have hi := basis_images_of_tag (f:=fun x => unpack (f (pack x)))
    (g:=fun x => unpack (g (pack x))) h i
  simpa only [pack_unpack] using congrArg pack hi

end Erdos1160Certificate.BasisTag

-- Source module SquareSubgroup
namespace Erdos1160.BinaryForm
variable {d r : Nat} (B : BinaryForm d r)

/-- The additive span of all values of the quadratic square map. -/
inductive SquareSpan : BitVec r → Prop
  | zero : SquareSpan 0
  | addValue {w} (hw : SquareSpan w) (x : BitVec d) :
      SquareSpan (w ^^^ B.eval x x)

theorem span_iff_product (w : BitVec r) : B.SquareSpan w ↔ B.SquareProduct (0,w) := by
  constructor
  · intro h
    induction h with
    | zero => exact .one
    | addValue hw x ih =>
      simpa [B.square,BinaryForm.mul] using SquareProduct.step ih (x,0)
  · intro h
    have gen : ∀ z, B.SquareProduct z → B.SquareSpan z.2 := by
      intro z hz
      induction hz with
      | one => exact .zero
      | step hx y ih =>
        rw [B.square]
        simpa [BinaryForm.mul] using SquareSpan.addValue ih y.1
    exact gen _ h

theorem span_add {x y} (hx : B.SquareSpan x) (hy : B.SquareSpan y) :
    B.SquareSpan (x ^^^ y) := by
  induction hy with
  | zero => simpa using hx
  | addValue h z ih => simpa only [BitVec.xor_assoc] using SquareSpan.addValue ih z

theorem span_value (x : BitVec d) : B.SquareSpan (B.eval x x) := by
  simpa using SquareSpan.addValue (B:=B) .zero x

theorem span_polarization (x y : BitVec d) :
    B.SquareSpan ((B.eval (x ^^^ y) (x ^^^ y) ^^^ B.eval x x) ^^^ B.eval y y) :=
  B.span_add (B.span_add (B.span_value _) (B.span_value _)) (B.span_value _)

def prefixValue (w : BitVec r) : Nat → BitVec r
  | 0 => 0
  | k+1 => if w.getLsbD k then prefixValue w k ^^^ BitVec.twoPow r k else prefixValue w k

private theorem prefix_bit (w : BitVec r) (k j : Nat) (hk : k ≤ r) :
    (prefixValue w k).getLsbD j = (if j<k then w.getLsbD j else false) := by
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    have h := ih (by omega)
    have hkr : k<r := by omega
    by_cases eq : k=j
    · subst j
      have h0 : (prefixValue w k).getLsbD k = false := by simpa only [Nat.lt_irrefl, if_false] using h
      rw [prefixValue]
      cases hb : w.getLsbD k <;> simp only [Bool.false_eq_true, if_false, if_true,
        BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, h0, hkr, decide_true, Bool.and_self,
        Bool.false_xor, Nat.lt_succ_self]
    · have hlt : (j<k+1) = (j<k) := propext (by omega)
      cases hb : w.getLsbD k <;> simp [prefixValue,h,hb,eq,hlt,BitVec.getLsbD_twoPow]

theorem span_all_of_basis (h : ∀ j : Fin r, B.SquareSpan (BitVec.twoPow r j.val))
    (w : BitVec r) : B.SquareSpan w := by
  have inside (k : Nat) (hk : k ≤ r) : B.SquareSpan (prefixValue w k) := by
    induction k with
    | zero => exact .zero
    | succ k ih =>
      simp only [prefixValue]
      split
      · exact B.span_add (ih (by omega)) (h ⟨k,by omega⟩)
      · exact ih (by omega)
  have he : prefixValue w r = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa [hj] using prefix_bit w r j (Nat.le_refl r)
  exact he ▸ inside r (Nat.le_refl r)

end Erdos1160.BinaryForm

-- Source module NormalizedSquares
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery

theorem pack_basis {r} (j : Fin r) : pack (basis j) = BitVec.twoPow r j.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrFun (unpack_pack (basis j)) ⟨i,hi⟩
  change (pack (basis j)).getLsbD i = decide ((⟨i,hi⟩ : Fin r) = j) at e
  rw [e,BitVec.getLsbD_twoPow]
  simp [j.isLt,Fin.ext_iff,eq_comm]

theorem coefficientInSpan {d r} (c : Fin d → Fin d → Vec r) (i j : Fin d)
    (h : i ≤ j) : (form c).SquareSpan (pack (c i j)) := by
  if eq : i=j then
    subst j
    rw [← diagonal c i,←square_eval]
    exact (form c).span_value _
  else
    have hlt : i<j := by omega
    rw [←offDiagonal c i j hlt,pack_plus,pack_plus,←square_eval,←square_eval,←square_eval,pack_plus]
    exact (form c).span_polarization _ _

theorem normalized_squares {d r} {c : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (w : BitVec r) : (form c).SquareProduct (0,w) := by
  apply ((form c).span_iff_product w).mp
  apply (form c).span_all_of_basis
  intro j
  rw [←pack_basis, ← hc j]
  exact coefficientInSpan c _ _ (hs j)

end Erdos1160Certificate.TriangularForm

-- Source module GroupOrbit
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery
variable {d r e s : Nat}

def change {u v : Nat} (f : BitVec u → BitVec v) (x : Vec u) : Vec v :=
  unpack (f (pack x))

theorem change_additive {u v : Nat} (f : BitVec u → BitVec v)
    (h : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : Additive (change f) := by
  intro x y
  simp [change, h]

/-- For two normalized group codes mapped isomorphically to one reference
group, giving the same base map on the d coordinate vectors is sufficient
to identify all used coefficients. -/
theorem coefficients_of_equal_base_tag {c c' : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (hc' : Normalized slot c')
    {C : BinaryForm e s} (f : (form c).ProductMap C) (g : (form c').ProductMap C)
    (hf : ∀ x y, f.toFun x = f.toFun y → x = y)
    (tag : ∀ i, f.base (pack (basis i)) = g.base (pack (basis i)))
    (i j : Fin d) (hij : i ≤ j) : c i j = c' i j := by
  have hsc := normalized_squares hs hc
  have hsg := normalized_squares hs hc'
  have eqA : change f.base = change g.base := by
    apply additive_eq_of_basis (change_additive _ (f.base_add hsc)) (change_additive _ (g.base_add hsg))
    intro k
    exact congrArg unpack (tag k)
  let q := fun y : Vec e => unpack (C.eval (pack y) (pack y))
  have rel {c₁ : Fin d → Fin d → Vec r} (F : (form c₁).ProductMap C) (x : Vec d) :
      change F.fiber (squareMap c₁ x) = q (change F.base x) := by
    have h := congrArg unpack (F.square_relation (pack x))
    simpa only [square_eval,change,q,pack_unpack] using h
  apply normalized_coefficients_unique hs hc hc' (change f.base) q
      (change_additive _ (f.fiber_add hsc)) (change_additive _ (g.fiber_add hsg))
      (rel f) (fun x => eqA ▸ rel g x) _ i j hij
  intro x y h
  have he : f.fiber (pack x) = f.fiber (pack y) := by
    simpa [change] using congrArg pack h
  have hpair : f.toFun (0,pack x) = f.toFun (0,pack y) := by
    rw [f.on_fiber hsc, f.on_fiber hsc, he]
  have ht := congrArg (fun z : BinaryForm.Carrier d r => unpack z.2) (hf _ _ hpair)
  simpa using ht

end Erdos1160Certificate.TriangularForm

-- Source module CountingBridge
namespace BinaryCounting

/-- Coordinates of a binary r-by-(r+s) matrix with a fixed identity block.
The free columns are packed into the bit vector in column-major order. -/
def entry {r s : Nat} (w : BitVec (s*r)) (row : Fin r) :
    (Fin r ⊕ Fin s) → Bool
  | .inl i => decide (row = i)
  | .inr j => w.getLsbD (j.val*r + row.val)

theorem recover_word {r s : Nat} {u v : BitVec (s*r)}
    (same : ∀ i j, entry u i j = entry v i j) : u = v := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro t ht
  have hr : 0 < r := by
    cases r with
    | zero => simp at ht
    | succ r => omega
  let i : Fin r := ⟨t % r, Nat.mod_lt _ hr⟩
  let j : Fin s := ⟨t / r, (Nat.div_lt_iff_lt_mul hr).mpr ht⟩
  have hid : j.val * r + i.val = t := by
    simpa [i, j, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div t r)
  simpa [entry, hid] using same i (.inr j)

/-- A finite cover by classes with at most slots possible decodings per
class can contain at most classes*slots different codes. -/
theorem covering_count (codes classes slots : Nat) (decode : Nat → Nat → Nat)
    (cover : ∀ x < codes, ∃ i < classes, ∃ j < slots, decode i j = x) :
    codes ≤ classes*slots := by
  let occupants := fun i => (List.range slots).map (decode i)
  have hlen (xs : List Nat) : (xs.flatMap occupants).length = xs.length*slots := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, occupants, ih, Nat.succ_mul, Nat.add_comm]
  have incl : List.range codes ⊆ (List.range classes).flatMap occupants := by
    intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := cover x (List.mem_range.mp hx)
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  simpa [hlen] using (List.nodup_range.length_le_of_subset incl)

/-- If a normal form for a class and a d-by-d change of coordinates
reconstruct every normalized coefficient matrix, then the classes are
numerous enough to support all the free coefficients. -/
theorem normalized_code_orbit_bound (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r) ≤ classes*2^(d*d) := by
  apply covering_count _ _ _ (fun c n => (restore c (BitVec.ofNat (d*d) n)).toNat)
  intro x hx
  obtain ⟨c,hc,change,hchange⟩ := h (BitVec.ofNat (s*r) x)
  refine ⟨c, hc, change.toNat, change.isLt, ?_⟩
  simpa [Nat.mod_eq_of_lt hx] using congrArg BitVec.toNat (recover_word hchange)

theorem class_count_lower (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r - d*d) ≤ classes := by
  by_cases hdim : d*d ≤ s*r
  · apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (d*d))).mp
    rw [← Nat.pow_add, Nat.sub_add_cancel hdim]
    exact normalized_code_orbit_bound r s d classes restore h
  · obtain ⟨c, hc, _⟩ := h 0
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.pow_zero]
    omega

/-- Reconstruction need not be explicit. It suffices to assign each code a class and
a basis word such that two codes with both tags equal agree in every coefficient. -/
theorem class_count_of_unique_tag (r s d classes : Nat)
    (label : BitVec (s*r) → Fin classes)
    (tag : BitVec (s*r) → BitVec (d*d))
    (unique : ∀ u v, label u = label v → tag u = tag v →
      ∀ i j, entry u i j = entry v i j) :
    2^(s*r - d*d) ≤ classes := by
  classical
  let restore := fun (c : Nat) (a : BitVec (d*d)) =>
    if h : ∃ w, (label w).val=c ∧ tag w=a then Classical.choose h else 0
  apply class_count_lower r s d classes restore
  intro w
  refine ⟨(label w).val, (label w).isLt, tag w, ?_⟩
  have existsWord : ∃ x, (label x).val = (label w).val ∧ tag x = tag w := ⟨w, rfl, rfl⟩
  dsimp only [restore]
  rw [dif_pos existsWord]
  obtain ⟨hlabel, htag⟩ := Classical.choose_spec existsWord
  exact unique _ _ (Fin.ext hlabel) htag

end BinaryCounting

-- Source module BinaryMathlib
namespace Erdos1160.BinaryForm

/-- The group carrier remembers which binary form twists its multiplication. -/
def GroupCarrier {d r : Nat} (_ : BinaryForm d r) := Carrier d r

instance groupCarrierGroup {d r : Nat} (B : BinaryForm d r) : Group (GroupCarrier B) where
  mul := B.mul
  mul_assoc := B.mul_assoc
  one := (0, 0)
  one_mul := B.one_mul
  mul_one := B.mul_one
  inv := B.inv
  inv_mul_cancel := B.inv_mul

end Erdos1160.BinaryForm

-- Source module MulEquivBridge
namespace Erdos1160.BinaryForm

variable {d r e s : ℕ} {B : BinaryForm d r} {C : BinaryForm e s}

/-- The coordinate map obtained by forgetting the inverse of a group isomorphism. -/
def productMapOfMulEquiv (f : B.GroupCarrier ≃* C.GroupCarrier) : ProductMap B C where
  toFun := f
  one := f.map_one
  mul := f.map_mul

@[simp] theorem inverse_productMap_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier d r) :
    (productMapOfMulEquiv f.symm).toFun ((productMapOfMulEquiv f).toFun x) = x :=
  f.symm_apply_apply x

@[simp] theorem productMap_inverse_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier e s) :
    (productMapOfMulEquiv f).toFun ((productMapOfMulEquiv f.symm).toFun x) = x :=
  f.apply_symm_apply x

end Erdos1160.BinaryForm

-- Source module CodeFamily
namespace Erdos1160Certificate.CodeFamily
open Erdos1160 SquareRecovery TriangularForm

abbrev Positions (d : ℕ) := {u : Fin d × Fin d // u.1 ≤ u.2}
abbrev Layout (d r t : ℕ) := (Fin r ⊕ Fin t) ≃ Positions d

variable {d r t : ℕ} (layout : Layout d r t)

def coefficients (word : BitVec (t*r)) (i j : Fin d) : Vec r :=
  fun k => if h : i ≤ j then BinaryCounting.entry word k (layout.symm ⟨(i,j),h⟩) else false

theorem at_position (w : BitVec (t*r)) (col : Fin r ⊕ Fin t) (k : Fin r) :
    coefficients layout w (layout col).val.1 (layout col).val.2 k = BinaryCounting.entry w k col := by
  unfold coefficients
  rw [dif_pos (layout col).property]
  have h : (⟨((layout col).val.1,(layout col).val.2),(layout col).property⟩ : Positions d) =
      layout col := rfl
  simp only [h,Equiv.symm_apply_apply]

def slot (k : Fin r) := (layout (.inl k)).val

theorem normalized (w : BitVec (t*r)) : Normalized (slot layout) (coefficients layout w) := by
  intro z
  funext k
  exact at_position layout w (.inl z) k

theorem recover_entries {u v : BitVec (t*r)}
    (h : ∀ i j : Fin d, i≤j → coefficients layout u i j = coefficients layout v i j)
    (row : Fin r) (col : Fin r ⊕ Fin t) :
    BinaryCounting.entry u row col = BinaryCounting.entry v row col := by
  rw [← at_position layout u col row,← at_position layout v col row]
  exact congrFun (h _ _ (layout col).property) row

theorem words_of_equivalences {u v : BitVec (t*r)} {C : BinaryForm d r}
    (f : (form (coefficients layout u)).GroupCarrier ≃* C.GroupCarrier)
    (g : (form (coefficients layout v)).GroupCarrier ≃* C.GroupCarrier)
    (hbase : ∀ i, (BinaryForm.productMapOfMulEquiv f).base (pack (basis i)) =
                   (BinaryForm.productMapOfMulEquiv g).base (pack (basis i))) :
    u=v := by
  apply BinaryCounting.recover_word
  apply recover_entries layout
  exact coefficients_of_equal_base_tag (fun z => (layout (.inl z)).property)
    (normalized layout u) (normalized layout v)
    (BinaryForm.productMapOfMulEquiv f) (BinaryForm.productMapOfMulEquiv g) f.injective hbase

/-- Any cover of the normalized family by these isomorphism-class
representatives needs at least the stated number of representatives. -/
theorem representative_count (classes : ℕ) (rep : Fin classes → BinaryForm d r)
    (label : BitVec (t*r) → Fin classes)
    (iso : ∀ w, (form (coefficients layout w)).GroupCarrier ≃* (rep (label w)).GroupCarrier) :
    2^(t*r-d*d) ≤ classes := by
  let tag := fun w => BasisTag.wordTag (BinaryForm.productMapOfMulEquiv (iso w)).base
  apply BinaryCounting.class_count_of_unique_tag r t d classes label tag
  intro u v hl ht
  have compare {k l : Fin classes} (he : k=l)
      (f : (form (coefficients layout u)).GroupCarrier ≃* (rep k).GroupCarrier)
      (g : (form (coefficients layout v)).GroupCarrier ≃* (rep l).GroupCarrier)
      (eqtag : BasisTag.wordTag (BinaryForm.productMapOfMulEquiv f).base =
               BasisTag.wordTag (BinaryForm.productMapOfMulEquiv g).base) : u=v := by
    subst l
    exact words_of_equivalences layout f g (BasisTag.word_basis_of_tag eqtag)
  have hv := compare hl (iso u) (iso v) ht
  subst v
  intro _ _
  rfl

end Erdos1160Certificate.CodeFamily

-- Source module TriangularSlots
namespace Erdos1160Certificate

abbrev TriSlot (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- Sorting unordered pairs counts each diagonal entry once. -/
theorem card_triSlot (d : ℕ) : Fintype.card (TriSlot d) = d*(d+1)/2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin d)), Sym2.card,
      Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- Partition the triangular coefficients into basis slots and free slots. -/
noncomputable def triangularSlotEquiv (d r s : ℕ) (h : r+s=d*(d+1)/2) :
    (Fin r ⊕ Fin s) ≃ TriSlot d :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_fin, card_triSlot] using h)

end Erdos1160Certificate

-- Source module OfficialCountBridge
namespace Erdos1160Certificate.OfficialCount

open CategoryTheory

-- These three lemmas are from the merged reduction Erdos1160.erdos_1160.R2
-- by @wojcik-kacper and establish finiteness without any external assumptions.
lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

lemma mulEquiv_of_finiteGrp_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

lemma finite_groups_of_order (k : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = k}).Finite := by
  classical
  let mkQ : (Fin k → Fin k → Fin k) → Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    fun m => if h : ∃ g : Group (Fin k), g.mul = m then
      {Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (@FiniteGrp.of (Fin k) h.choose _)}
    else ∅
  have hfin : (⋃ m : Fin k → Fin k → Fin k, mkQ m).Finite :=
    Set.finite_iUnion fun m => by
      dsimp only [mkQ]
      split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
  refine hfin.subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : G ≃ Fin k := Finite.equivFinOfCardEq hG
  let gFin : Group (Fin k) := e.symm.group
  have hex : ∃ g : Group (Fin k), g.mul = gFin.mul := ⟨gFin, rfl⟩
  refine Set.mem_iUnion.mpr ⟨gFin.mul, ?_⟩
  dsimp only [mkQ]
  rw [dif_pos hex, Set.mem_singleton_iff]
  apply Quotient.sound
  have iso : G ≃* @FiniteGrp.of (Fin k) hex.choose _ :=
    { toEquiv := e
      map_mul' := fun x y => by
        change e (x * y) = hex.choose.mul (e x) (e y)
        rw [hex.choose_spec]
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact finiteGrp_iso_of_mulEquiv iso

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def classOf (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def classesOfOrder (n : ℕ) : Set IsoClass := classOf '' {G | Nat.card G = n}

def familyClasses {ι : Type*} (F : ι → FiniteGrp.{0}) : Set IsoClass :=
  Set.range fun i => classOf (F i)

theorem family_count_le {ι : Type*} (F : ι → FiniteGrp.{0}) (n : ℕ)
    (hcard : ∀ i, Nat.card (F i) = n) :
    (familyClasses F).ncard ≤ (classesOfOrder n).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order n)
  rintro _ ⟨i, rfl⟩
  exact ⟨F i, hcard i, rfl⟩

noncomputable def classEnumeration {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    (familyClasses F) ≃ Fin (familyClasses F).ncard := by
  letI : Finite (familyClasses F) := Set.finite_range _
  exact Finite.equivFinOfCardEq rfl

noncomputable def label {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    Fin (familyClasses F).ncard := classEnumeration F ⟨classOf (F i), i, rfl⟩

theorem label_eq_iff {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i j : ι) :
    label F i = label F j ↔ Nonempty (F i ≅ F j) := by
  constructor
  · intro h
    have hs := (classEnumeration F).injective h
    exact Quotient.exact (congrArg Subtype.val hs)
  · intro h
    apply (classEnumeration F).congr_arg
    apply Subtype.ext
    exact Quotient.sound h

noncomputable def representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : ι :=
  ((classEnumeration F).symm c).property.choose

@[simp] theorem label_representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : label F (representative F c) = c := by
  have h := ((classEnumeration F).symm c).property.choose_spec
  apply (classEnumeration F).symm.injective
  rw [label, Equiv.symm_apply_apply]
  apply Subtype.ext
  exact h

noncomputable def toRepresentative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    F i ≃* F (representative F (label F i)) :=
  (mulEquiv_of_finiteGrp_iso ((label_eq_iff F _ _).1 (label_representative F _).symm).some).some

end Erdos1160Certificate.OfficialCount

-- Source module SquareMapLower
namespace Erdos1160Certificate
open Erdos1160 TriangularForm CodeFamily OfficialCount

private def bitsEquivFin (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private local instance bitsFinite (n : ℕ) : Finite (BitVec n) :=
  Finite.of_equiv (Fin (2^n)) (bitsEquivFin n).symm

private local instance groupFinite {d r : ℕ} (B : BinaryForm d r) :
    Finite B.GroupCarrier := by
  change Finite (BitVec d × BitVec r)
  infer_instance

private theorem groupCard {d r : ℕ} (B : BinaryForm d r) : Nat.card B.GroupCarrier = 2^(d+r) := by
  change Nat.card (BitVec d × BitVec r) = _
  rw [Nat.card_prod, Nat.card_congr (bitsEquivFin d), Nat.card_congr (bitsEquivFin r)]
  simp [Nat.pow_add]

/-- The right hand side is the explicit definition of the official finite-group count. -/
theorem normalized_square_lower (d r t : ℕ) (h : r+t=d*(d+1)/2) :
    2^(t*r-d*d) ≤ (classesOfOrder (2^(d+r))).ncard := by
  classical
  let layout := triangularSlotEquiv d r t h
  let family := fun w : BitVec (t*r) => form (coefficients layout w)
  let F := fun w : BitVec (t*r) => FiniteGrp.of (family w).GroupCarrier
  have orbitBound : 2^(t*r-d*d) ≤ (familyClasses F).ncard := by
    apply representative_count layout _ (fun j => family (representative F j)) (label F)
    intro w
    exact toRepresentative F w
  exact orbitBound.trans (family_count_le F _ (fun w => groupCard (family w)))

end Erdos1160Certificate

-- Source module SquareMax
namespace Erdos1160Certificate

open OfficialCount

/-- The range includes invalid square-space ranks. For those the truncated
exponent is zero, and the zero-center construction supplies one group. -/
theorem square_sup_lower (m : ℕ) :
    2 ^ ((Finset.range (m + 1)).sup fun d =>
      let r := m - d
      r * (d * (d + 1) / 2 - r) - d ^ 2) ≤
      (classesOfOrder (2^m)).ncard := by
  let f := fun d : ℕ => (m-d) * (d*(d+1)/2-(m-d)) - d^2
  change 2 ^ (Finset.range (m+1)).sup f ≤ _
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup (Finset.range (m+1))
    ⟨0, Finset.mem_range.mpr (by omega)⟩ f
  rw [heq]
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  let r := m-d
  let D := d*(d+1)/2
  change 2^(r*(D-r)-d^2) ≤ _
  by_cases hr : r ≤ D
  · have a := normalized_square_lower d r (D-r) (by change r+(D-r)=D; omega)
    have hdr : d + r = m := by dsimp [r]; omega
    simpa only [hdr, Nat.mul_comm (D-r) r, Nat.pow_two] using a
  · have hzero : D-r=0 := Nat.sub_eq_zero_of_le (by omega)
    simpa only [hzero, Nat.mul_zero, Nat.zero_sub, Nat.pow_zero] using
      (show 1 ≤ (classesOfOrder (2^m)).ncard from by
        simpa using normalized_square_lower m 0 (m*(m+1)/2) (by simp))

end Erdos1160Certificate

-- Source module HallAt
namespace Erdos1160Certificate.Hall

def HallAt {G : Type*} [Group G] (p : ℕ) (K : Subgroup G) : Prop :=
    Nat.Coprime p (Nat.card K) ∧ ∃ e : ℕ, K.index = p^e

end Erdos1160Certificate.Hall

-- Source module LiftAction
namespace Erdos1160Certificate.LiftAction

variable {G : Type*} [Group G]

def inner (K : Type*) [Group K] : Subgroup (MulAut K) := (MulAut.conj : K →* MulAut K).range

instance inner_normal (K : Type*) [Group K] : (inner K).Normal where
  conj_mem a ha b := by
    obtain ⟨k, rfl⟩ := ha
    refine ⟨b k, ?_⟩
    ext y
    change (b k) * y * (b k)⁻¹ = b (k * (b.symm y) * k⁻¹)
    simp

variable (H : Subgroup G) [H.Normal]

def action (x : G) : MulAut H := MulAut.conjNormal x

theorem commute (x : G) (h : H) : x * h.val = ((action H x h : H) : G) * x := by
  simp [action, MulAut.conjNormal_apply, mul_assoc]

theorem action_pow_inner (x : G) (l : ℕ) (hx : x^l ∈ H) :
    action H x ^ l = MulAut.conj (⟨x^l,hx⟩ : H) := by
  change MulAut.conjNormal x ^ l = _
  rw [← map_pow]
  exact MulAut.conjNormal_val (H := H) (h := ⟨x^l,hx⟩)

def outerAction : G ⧸ H →* (MulAut H ⧸ inner H) :=
  QuotientGroup.lift H ((QuotientGroup.mk' (inner H)).comp MulAut.conjNormal) (by
    intro x hx
    change ((action H x : MulAut H) : MulAut H ⧸ inner H) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨⟨x,hx⟩, MulAut.conjNormal_val.symm⟩)

@[simp] theorem outerAction_mk (x : G) :
    outerAction H (x : G ⧸ H) = (action H x : MulAut H ⧸ inner H) := rfl

end Erdos1160Certificate.LiftAction

-- Source module SylowRestrictions
namespace Erdos1160Certificate.SylowRestrictions
open Erdos1160Certificate.LiftAction

variable {H I : Type*} [Group H]

/-- Automorphisms preserving each component of a tuple, with the indices fixed. -/
def tupleStabilizer (S : I → Subgroup H) : Subgroup (MulAut H) where
  carrier := {a | ∀ i x, a x ∈ S i ↔ x ∈ S i}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {a b} ha hb i x := (ha i (b x)).trans (hb i x)
  inv_mem' {a} ha i x := by simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using (ha i (a.symm x)).symm

def restriction (S : I → Subgroup H) (a : tupleStabilizer S) (i : I) : MulAut (S i) where
  toFun x := ⟨a.val x, (a.property i x).mpr x.property⟩
  invFun x := ⟨a.val.symm x, (a.property i _).mp (by simp)⟩
  left_inv x := Subtype.ext (a.val.symm_apply_apply x)
  right_inv x := Subtype.ext (a.val.apply_symm_apply x)
  map_mul' x y := Subtype.ext (a.val.map_mul x y)

/-- Restrict each automorphism to the chosen tuple of subgroups. -/
def restrictionHom (S : I → Subgroup H) : tupleStabilizer S →* ((i : I) → MulAut (S i)) where
  toFun := restriction S
  map_one' := by funext i; ext x; rfl
  map_mul' a b := by funext i; ext x; rfl

theorem restriction_injective (S : I → Subgroup H)
    (gen : Subgroup.closure (⋃ i, (S i : Set H)) = ⊤) :
    Function.Injective (restrictionHom S) := by
  intro a b h
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  have hem : a.val.toMonoidHom = b.val.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense gen
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact congrArg (fun f : (j : I) → MulAut (S j) => ((f i ⟨y,hi⟩ : S i) : H)) h
  exact DFunLike.congr_fun hem x

def outerProjection (S : I → Subgroup H) : tupleStabilizer S →* (MulAut H ⧸ inner H) :=
  (QuotientGroup.mk' (inner H)).comp (tupleStabilizer S).subtype

/-- The Hall basis hypothesis is stated as simultaneous inner conjugacy
of all component images. -/
def InnerTransitive (S : I → Subgroup H) : Prop :=
  ∀ a : MulAut H, ∃ h : H, ∀ i, (S i).map a.toMonoidHom = (S i).map (MulAut.conj h).toMonoidHom

theorem projection_surjective (S : I → Subgroup H) (hall : InnerTransitive S) :
    Function.Surjective (outerProjection S) := by
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, hh⟩ := hall a
  let b := (MulAut.conj h)⁻¹ * a
  have hb : b ∈ tupleStabilizer S := by
    intro i y
    have heq : a y ∈ (S i).map a.toMonoidHom ↔ a y ∈ (S i).map (MulAut.conj h).toMonoidHom :=
      Iff.of_eq (congrArg (fun T : Subgroup H => a y ∈ T) (hh i))
    simpa only [b, MulAut.mul_apply, MulAut.inv_apply, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] using heq.symm
  refine ⟨⟨b,hb⟩,?_⟩
  change QuotientGroup.mk ((MulAut.conj h)⁻¹*a) = QuotientGroup.mk a
  have h1 : (QuotientGroup.mk (MulAut.conj h) : MulAut H ⧸ inner H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨h,rfl⟩
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, inv_one, one_mul]

/-- All outer automorphisms have tuple-preserving representatives. Lagrange
on the restriction map and on the quotient yields divisibility of orders. -/
theorem outer_card_dvd [Fintype I] (S : I → Subgroup H)
    (gen : Subgroup.closure (⋃ i, (S i : Set H)) = ⊤) (hall : InnerTransitive S) :
    Nat.card (MulAut H ⧸ inner H) ∣ ∏ i : I, Nat.card (MulAut (S i)) := by
  have h1 := Subgroup.card_dvd_of_surjective (outerProjection S) (projection_surjective S hall)
  have h2 := Subgroup.card_dvd_of_injective (restrictionHom S) (restriction_injective S gen)
  simpa only [Nat.card_pi] using h1.trans h2

/-- Representatives of the full Sylow orders generate a finite group; this
step does not require compatibility between the representatives. -/
theorem generating_of_primeParts [Finite H] (S : I → Subgroup H)
    (full : ∀ p : ℕ, p.Prime → p ∣ Nat.card H →
      ∃ i, p^(Nat.card H).factorization p ∣ Nat.card (S i)) :
    Subgroup.closure (⋃ i, (S i : Set H)) = ⊤ := by
  let K := Subgroup.closure (⋃ i, (S i : Set H))
  apply K.card_eq_iff_eq_top.mp
  apply Nat.dvd_antisymm K.card_subgroup_dvd_card
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  obtain ⟨i, hi⟩ := full p hp ((dvd_pow_self p hk).trans hd)
  have incl : S i ≤ K := fun x hx => Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i,hx⟩)
  exact (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd)).trans
    (hi.trans (Subgroup.card_dvd_of_le incl))

/-- The remaining Hall-system input for the actual Sylow tuple is
simultaneous inner conjugacy of its automorphism images. -/
theorem sylow_outer_card_dvd [Finite H]
    (S : (i : (Nat.card H).primeFactors) → Sylow i.val H)
    (hall : InnerTransitive (fun i => (S i).toSubgroup)) :
    Nat.card (MulAut H ⧸ inner H) ∣ ∏ i, Nat.card (MulAut ((S i).toSubgroup)) := by
  apply outer_card_dvd _ _ hall
  apply generating_of_primeParts
  intro p hp hd
  let i : (Nat.card H).primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩⟩
  have : Fact i.val.Prime := ⟨hp⟩
  exact ⟨i, (S i).card_eq_multiplicity ▸ dvd_rfl⟩

end Erdos1160Certificate.SylowRestrictions

-- Source module HallCRT
namespace Erdos1160Certificate.SylowRestrictions

variable {G I : Type*} [Group G] [Finite G] [Fintype I]

/-- Pairwise coprime indices multiply even for nonnormal subgroups. -/
theorem coprime_index_intersection (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) :
    (⨅ i, K i).index = ∏ i, (K i).index := by
  classical
  apply le_antisymm (Subgroup.index_iInf_le K)
  apply Nat.le_of_dvd (show 0 < (⨅ i, K i).index from Nat.card_pos)
  rw [← Finset.lcm_eq_prod (s := Finset.univ) (f := fun i => (K i).index)
    (fun i _ j _ hij => hc hij)]
  exact Finset.lcm_dvd fun i _ => Subgroup.index_dvd_of_le (iInf_le K i)

/-- Every tuple of left cosets has a shared representative, without normality. -/
theorem simultaneous_coset_representative (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index) (s : I → G) :
    ∃ g : G, ∀ i, (s i)⁻¹ * g ∈ K i := by
  classical
  let E := Subgroup.quotientiInfEmbedding K
  have heq : Nat.card (G ⧸ ⨅ i, K i) = Nat.card ((i : I) → G ⧸ K i) := by
    rw [Nat.card_pi]; exact coprime_index_intersection K hc
  have h := (Nat.bijective_iff_injective_and_card E).2 ⟨E.injective, heq⟩
  obtain ⟨z,hz⟩ := h.surjective (fun i => (QuotientGroup.mk (s i) : G ⧸ K i))
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  refine ⟨g, fun i => QuotientGroup.eq.mp ?_⟩
  exact (congrFun hz i).symm

theorem inner_of_coprime_indices (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (individual : ∀ a : MulAut G, ∀ i, ∃ g : G,
      (K i).map a.toMonoidHom = (K i).map (MulAut.conj g).toMonoidHom) :
    InnerTransitive K := by
  intro a
  choose s hs using individual a
  obtain ⟨g,hg⟩ := simultaneous_coset_representative K hc s
  refine ⟨g,fun i => ?_⟩
  rw [hs i]
  let u := (s i)⁻¹ * g
  have hfix := Subgroup.mem_normalizer_iff_map_conj_eq.mp
    (Subgroup.le_normalizer (hg i))
  have hg' : s i*u=g := by simp [u]
  have hcomp : (MulAut.conj (s i * u)).toMonoidHom =
      (MulAut.conj (s i)).toMonoidHom.comp (MulAut.conj u).toMonoidHom := by
    ext y; simp [MulAut.conj_apply, mul_assoc]
  rw [← hg', hcomp, ← Subgroup.map_map, show (K i).map (MulAut.conj u).toMonoidHom = _ from hfix]

/-- Intersect all complements other than the one labelled by the desired prime. -/
def rest (K : I → Subgroup G) (i : I) : Subgroup G := ⨅ j : {j : I // j ≠ i}, K j.val

theorem rest_card (K : I → Subgroup G)
    (hc : Pairwise fun i j => (K i).index.Coprime (K j).index)
    (full : Nat.card G = ∏ i, (K i).index) (i : I) :
    Nat.card (rest K i) = (K i).index := by
  classical
  have h := (rest K i).card_mul_index
  have hrest : (rest K i).index = ∏ j ∈ Finset.univ.erase i, (K j).index := by
    change (⨅ j : {j : I // j ≠ i}, K j.val).index = _
    rw [coprime_index_intersection (fun j : {j : I // j ≠ i} => K j.val)
      (fun j k hjk => hc (Subtype.coe_ne_coe.mpr hjk))]
    exact (Finset.prod_subtype (Finset.univ.erase i) (fun j => by simp) (fun j => (K j).index)).symm
  have hprod : (K i).index * (rest K i).index = Nat.card G := by
    rw [hrest, full]
    exact Finset.mul_prod_erase Finset.univ (fun j => (K j).index) (Finset.mem_univ i)
  exact Nat.eq_of_mul_eq_mul_right (show 0 < (rest K i).index from Nat.card_pos) (h.trans hprod.symm)

omit [Finite G] [Fintype I] in
theorem inner_rest (K : I → Subgroup G) (hK : InnerTransitive K) : InnerTransitive (rest K) := by
  intro a
  obtain ⟨g,hg⟩ := hK a
  refine ⟨g,fun i => ?_⟩
  ext x
  simp only [rest,Subgroup.mem_map_equiv,Subgroup.mem_iInf]
  apply forall_congr'
  intro j
  have h := SetLike.ext_iff.mp (hg j.val) x
  simpa only [Subgroup.mem_map_equiv] using h

/-- Ordinary per-prime Hall complement existence/conjugacy suffices to produce a single
simultaneously inner-transitive family of full-order Sylow components. -/
theorem sylows_from_individual_complements (K : (Nat.card G).primeFactors → Subgroup G)
    (hi : ∀ i, (K i).index = i.val ^ (Nat.card G).factorization i.val)
    (individual : ∀ a : MulAut G, ∀ i, ∃ g : G,
      (K i).map a.toMonoidHom = (K i).map (MulAut.conj g).toMonoidHom) :
    ∃ S : (i : (Nat.card G).primeFactors) → Sylow i.val G,
      InnerTransitive (fun i => (S i).toSubgroup) := by
  classical
  have hc : Pairwise fun i j => (K i).index.Coprime (K j).index := by
    intro i j h
    rw [hi i,hi j]
    exact Nat.pairwise_coprime_pow_primeFactors_factorization (n := Nat.card G) h
  have full : Nat.card G = ∏ i, (K i).index := by
    simp only [hi]
    exact Nat.prod_primeFactors_coe_pow_factorization Nat.card_pos.ne'
  let S (i : (Nat.card G).primeFactors) : Sylow i.val G :=
    let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    Sylow.ofCard (rest K i) ((rest_card K hc full i).trans (hi i))
  exact ⟨S,inner_rest K (inner_of_coprime_indices K hc individual)⟩

end Erdos1160Certificate.SylowRestrictions

-- Source module SylowPair
namespace Erdos1160Certificate.SylowRestrictions
open Subgroup

variable {H : Type*} [Group H] [Finite H] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

end Erdos1160Certificate.SylowRestrictions

-- Source module GLValuation
namespace Erdos1160Certificate.Upper

open Finset

noncomputable def glOrder (q d : ℕ) := Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod q))

theorem gl_order_product (q d : ℕ) [Fact q.Prime] :
    glOrder q d = ∏ i : Fin d, (q^d - q^i.val) := by
  simpa [glOrder, ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod q) d

theorem gl_order_zero (q : ℕ) [Fact q.Prime] : glOrder q 0 = 1 := by
  simp [gl_order_product]

theorem gl_order_next (q d : ℕ) [Fact q.Prime] :
    glOrder q (d+1) = (q^(d+1)-1) * (glOrder q d * q^d) := by
  rw [gl_order_product, Fin.prod_univ_succ, gl_order_product]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  congr 1
  simp_rw [pow_succ, ← Nat.sub_mul]
  simp [Finset.prod_mul_distrib]

theorem gl_valuation_next (q d p : ℕ) [hq : Fact q.Prime] :
    (glOrder q (d+1)).factorization p =
      (q^(d+1)-1).factorization p + (glOrder q d).factorization p + (q^d).factorization p := by
  have h1 : q^(d+1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq.out.one_lt (Nat.succ_ne_zero d))
  have h2 : glOrder q d ≠ 0 := by unfold glOrder; exact Nat.card_pos.ne'
  have h3 : q^d ≠ 0 := pow_ne_zero _ hq.out.ne_zero
  rw [gl_order_next, Nat.factorization_mul h1 (mul_ne_zero h2 h3), Nat.factorization_mul h2 h3]
  simp only [Finsupp.add_apply, Nat.add_assoc]

theorem gl_valuation_distinct (p q d : ℕ) [hq : Fact q.Prime] (hne : p ≠ q) :
    (glOrder q d).factorization p = ∑ i ∈ range d, (q^(i+1)-1).factorization p := by
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    rw [gl_valuation_next, Finset.sum_range_succ, ih, hq.out.factorization_pow]
    simp [hne.symm, Nat.add_comm]

theorem gl_valuation_same (q d : ℕ) [hq : Fact q.Prime] :
    (glOrder q d).factorization q = d*(d-1)/2 := by
  rw [← Finset.sum_range_id]
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    have hpow : q ∣ q^(d+1) := dvd_pow_self q (Nat.succ_ne_zero d)
    have hnot : ¬ q ∣ q^(d+1)-1 := by
      rw [Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hq.out.pos) hpow]
      exact hq.out.not_dvd_one
    rw [gl_valuation_next, Nat.factorization_eq_zero_of_not_dvd hnot,
      hq.out.factorization_pow, Finsupp.single_eq_same, zero_add, ih, Finset.sum_range_succ]

end Erdos1160Certificate.Upper

-- Source module AutValuation
namespace Erdos1160Certificate.Upper

/-- The order of this block upper triangular subgroup divides the order of the full matrix group.
The recurrence proof also works at dimension zero. -/
theorem gl_block_order_dvd (q : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a) :
    glOrder q d * q^(d*(a-d)) ∣ glOrder q a := by
  induction a, hda using Nat.le_induction with
  | base => simp
  | succ a hda ih =>
    have hadd : a+1-d = (a-d)+1 := by omega
    rw [hadd, Nat.mul_add, Nat.mul_one, pow_add, ← Nat.mul_assoc, gl_order_next]
    exact (Nat.mul_dvd_mul ih (Nat.pow_dvd_pow q hda)).trans (dvd_mul_left _ _)

theorem aut_dvd_gl_full (P : Type*) [Group P] (q : ℕ) [Fact q.Prime] {d a : ℕ}
    (hda : d ≤ a) (h : Nat.card (MulAut P) ∣ glOrder q d * q^(d*(a-d))) :
    Nat.card (MulAut P) ∣ glOrder q a := h.trans (gl_block_order_dvd q hda)

end Erdos1160Certificate.Upper

-- Source module OuterArithmetic
namespace Erdos1160Certificate.Upper
open SylowRestrictions

def localVal (p q e : ℕ) := if p=q then e*(e-1)/2 else
    ∑ i ∈ Finset.range e, (q^(i+1)-1).factorization p

theorem gl_localVal (p q e : ℕ) [Fact q.Prime] :
    (glOrder q e).factorization p = localVal p q e := by
  by_cases he : p=q
  · subst p
    simpa [localVal] using gl_valuation_same q e
  · simpa [localVal,he] using gl_valuation_distinct p q e he

theorem valuation_of_gl_product {k : ℕ} (hk : k ≠ 0) {I : Type*} [Fintype I]
    (prime dim : I → ℕ) (hp : ∀ i, (prime i).Prime)
    (hd : k ∣ ∏ i, glOrder (prime i) (dim i)) (s : ℕ) :
    k.factorization s ≤ ∑ i, localVal s (prime i) (dim i) := by
  have hn (i : I) : glOrder (prime i) (dim i) ≠ 0 := by
    let _ : Fact (prime i).Prime := ⟨hp i⟩
    exact Nat.card_pos.ne'
  have h := (Nat.factorization_le_iff_dvd hk (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))).mpr hd s
  rw [Nat.factorization_prod_apply (fun i _ => hn i)] at h
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  let _ : Fact (prime i).Prime := ⟨hp i⟩
  exact gl_localVal s (prime i) (dim i)

end Erdos1160Certificate.Upper

-- Source module PairOrders
namespace Erdos1160Certificate.Upper
open SylowRestrictions

end Erdos1160Certificate.Upper

-- Source module FrattiniAutomorphisms
namespace Erdos1160Certificate.FrattiniAutomorphisms

variable {P Q : Type*} [Group P] [Group Q] {d : ℕ}

/-- The image of a generating tuple modulo the Frattini subgroup still
controls every choice of lifts. -/
theorem lifts_generate [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (x : Fin d → P) (hx : ∀ i, π (x i) = b i) :
    Subgroup.closure (Set.range x) = ⊤ := by
  let K := Subgroup.closure (Set.range x)
  have im : π '' Set.range x = Set.range b := by
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,(hx i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨x i,⟨i,rfl⟩,hx i⟩
  have hmap : K.map π = ⊤ := by rw [← gb, ← im, ← MonoidHom.map_closure]
  have hker : K ⊔ π.ker = ⊤ := by rw [← Subgroup.comap_map_eq, hmap, Subgroup.comap_top]
  apply frattini_nongenerating
  exact top_unique (calc ⊤ = K ⊔ π.ker := hker.symm
                         _ ≤ K ⊔ frattini P := sup_le_sup_left hk K)

/-- Group of automorphisms acting trivially after projection. -/
def kernelAut (π : P →* Q) : Subgroup (MulAut P) where
  carrier := {a | ∀ x, π (a x) = π x}
  one_mem' _ := rfl
  mul_mem' ha hb x := (ha _).trans (hb x)
  inv_mem' {a} ha x := by simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using (ha (a.symm x)).symm

def Lifts (π : P →* Q) (b : Fin d → Q) := (i : Fin d) → {x : P // π x = b i}

instance (π : P →* Q) (b : Fin d → Q) : MulAction (kernelAut π) (Lifts π b) where
  smul a f i := ⟨a.val (f i).val, (a.property _).trans (f i).property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem trivial_stabilizer [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (f : Lifts π b) : MulAction.stabilizer (kernelAut π) f = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  have hfix := MulAction.mem_stabilizer_iff.mp ha
  let x : Fin d → P := fun i => (f i).val
  have heq : a.val.toMonoidHom = MonoidHom.id P := by
    apply MonoidHom.eq_of_eqOn_dense (lifts_generate π hk b gb x (fun i => (f i).property))
    rintro _ ⟨i,rfl⟩
    exact congrArg (fun g : Lifts π b => (g i).val) hfix
  apply Subtype.ext
  exact MulEquiv.ext fun z => DFunLike.congr_fun heq z

/-- A nonempty fiber is a translated copy of the kernel. -/
def fiberEquiv (π : P →* Q) (y : Q) (x : P) (h : π x = y) :
    {z : P // π z = y} ≃ π.ker where
  toFun z := ⟨z.val*x⁻¹, by change π (z.val*x⁻¹)=1; simp [z.property, h]⟩
  invFun k := ⟨k.val*x, by rw [map_mul, k.property, one_mul, h]⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

theorem kernelAut_card_dvd [Finite P] (π : P →* Q) (surj : Function.Surjective π)
    (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (kernelAut π) ∣ Nat.card π.ker ^ d := by
  classical
  have hfree := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd (trivial_stabilizer π hk b gb))
  have htotal : Nat.card (Lifts π b) = Nat.card π.ker ^ d := by
    unfold Lifts
    calc
      _ = Nat.card (Fin d → π.ker) := Nat.card_congr (Equiv.piCongrRight fun i =>
        fiberEquiv π (b i) (surj (b i)).choose (surj (b i)).choose_spec)
      _ = _ := by simp only [Nat.card_fun, Nat.card_fin]
  rw [htotal, Nat.card_prod] at hfree
  exact Dvd.intro_left _ hfree.symm

/-- Natural action on the characteristic quotient. -/
def onQuot (K : Subgroup P) [K.Characteristic] : MulAut P →* MulAut (P ⧸ K) where
  toFun a := QuotientGroup.congr K K a (Subgroup.characteristic_iff_map_eq.mp inferInstance a)
  map_one' := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_mul' a b := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl

theorem ker_onQuot (K : Subgroup P) [K.Characteristic] :
    (onQuot K).ker = kernelAut (QuotientGroup.mk' K) := by
  ext a
  constructor
  · intro ha x
    have he : onQuot K a = 1 := ha
    exact DFunLike.congr_fun he (QuotientGroup.mk x)
  · intro h
    change onQuot K a = 1
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    exact h u

/-- General Hall bound: the prime-to-kernel contribution can come only
from the quotient automorphisms. -/
theorem automorphism_card_dvd [Finite P] (K : Subgroup P) [K.Characteristic]
    (hk : K ≤ frattini P)
    (b : Fin d → P ⧸ K) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (MulAut P) ∣ (Nat.card K)^d * Nat.card (MulAut (P ⧸ K)) := by
  let θ := onQuot K
  have hker : Nat.card θ.ker ∣ (Nat.card K)^d := by
    change Nat.card (onQuot K).ker ∣ _
    rw [ker_onQuot]
    have h := kernelAut_card_dvd (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      (by rwa [QuotientGroup.ker_mk']) b gb
    simpa only [QuotientGroup.ker_mk'] using h
  have hr := θ.range.card_subgroup_dvd_card
  have eq := θ.ker.card_mul_index
  rw [Subgroup.index_ker] at eq
  rw [← eq]
  exact Nat.mul_dvd_mul hker hr

end Erdos1160Certificate.FrattiniAutomorphisms

-- Source module FrattiniGenerators
namespace Erdos1160Certificate.FrattiniGenerators

open Subgroup

variable {G : Type*} [Group G] [Finite G]

private theorem conditions_at_maximal {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (M : Subgroup G) (hm : IsCoatom M) :
    (∀ g : G, g^p ∈ M) ∧ (∀ x y : G, (x*y)/(y*x) ∈ M) := by
  let : Group.IsNilpotent G := hG.isNilpotent
  let : M.Normal := NormalizerCondition.normal_of_coatom M
    (Group.normalizerCondition_of_isNilpotent (G:=G)) hm
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective M
  let : Nontrivial (G ⧸ M) := not_subsingleton_iff_nontrivial.mp
    (fun h => hm.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h))
  let : IsSimpleGroup (G ⧸ M) := {
    eq_bot_or_eq_top_of_normal := by
      intro S _
      have hle : M ≤ S.comap q := QuotientGroup.le_comap_mk' M S
      by_cases h : S.comap q = M
      · left
        apply Subgroup.comap_injective hq
        simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk', q] using h
      · right
        apply Subgroup.comap_injective hq
        simpa only [Subgroup.comap_top] using (hm.ne_iff_eq_top hle).mp h }
  have hP := hG.to_quotient M
  let : Group.IsNilpotent (G ⧸ M) := hP.isNilpotent
  have hp : (Nat.card (G ⧸ M)).Prime := IsSimpleGroup.prime_card
  obtain ⟨k,hk⟩ := hP.exists_card_dvd_pow
  have hcard : Nat.card (G ⧸ M) = p :=
    (Nat.prime_dvd_prime_iff_eq hp Fact.out).mp (hp.dvd_of_dvd_pow hk)
  constructor
  · intro g
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow, ← hcard, pow_card_eq_one']
  · intro x y
    apply QuotientGroup.eq_iff_div_mem.mp
    simp only [QuotientGroup.mk_mul]
    exact IsMulCommutative.is_comm.comm _ _

theorem elementary_quotient {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    (∀ x : G ⧸ frattini G, x^p = 1) ∧
      (∀ x y : G ⧸ frattini G, x*y = y*x) := by
  have contain (z : G) (h : ∀ M : Subgroup G, IsCoatom M → z ∈ M) : z ∈ frattini G := by
    simpa only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq] using h
  constructor
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).1 g)
  · intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    apply QuotientGroup.eq_iff_div_mem.mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).2 a b)

end Erdos1160Certificate.FrattiniGenerators

-- Source module FrattiniLinear
namespace Erdos1160Certificate.FrattiniLinear

/-- Over the prime residue ring every additive map is already linear. -/
def addAutEquivLinear (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    (V ≃+ V) ≃ (V ≃ₗ[ZMod p] V) where
  toFun e := {e with map_smul' := ZMod.map_smul e}
  invFun e := e.toAddEquiv
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl

private theorem vector_structure (p : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] :
    ∃ d : ℕ, Nonempty (V ≃+ (Fin d → ZMod p)) ∧ Nat.card V = p^d ∧
      Nat.card (V ≃+ V) = ∏ i : Fin d, (p^d-p^i.val) := by
  classical
  let d := Module.finrank (ZMod p) V
  let b := Module.finBasis (ZMod p) V
  let e := b.equivFun
  have cardV : Nat.card V = p^d := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have gl : (V ≃+ V) ≃ Matrix.GeneralLinearGroup (Fin d) (ZMod p) :=
    (addAutEquivLinear p V).trans <|
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.toEquiv.trans
        (Matrix.GeneralLinearGroup.toLin' b).symm.toEquiv)
  refine ⟨d, ⟨e.toAddEquiv⟩, cardV, ?_⟩
  rw [Nat.card_congr gl]
  simpa only [ZMod.card] using Matrix.card_GL_field (𝔽:=ZMod p) d

/-- An elementary abelian group admits additive coordinates, and its full
automorphism count is the order of the general linear group. -/
theorem elementary_structure {p : ℕ} [Fact p.Prime] (Q : Type*) [Group Q] [Finite Q]
    (hpow : ∀ x : Q, x^p = 1) (hcomm : ∀ x y : Q, x*y = y*x) :
    ∃ d : ℕ, Nonempty (Q ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card Q = p^d ∧ Nat.card (MulAut Q) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hcomm }
  let : Module (ZMod p) (Additive Q) :=
    AddCommGroup.zmodModule (fun x => hpow x.toMul)
  obtain ⟨d, ⟨e⟩, hcard, haut⟩ := vector_structure p (Additive Q)
  refine ⟨d, ⟨(MulEquiv.toAdditiveLeft).symm e⟩, hcard, ?_⟩
  exact (Nat.card_congr (MulEquiv.toAdditive (G:=Q) (H:=Q))).trans haut

theorem frattini_structure {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    ∃ d : ℕ, Nonempty ((G ⧸ frattini G) ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card (G ⧸ frattini G) = p^d ∧ Nat.card (MulAut (G ⧸ frattini G)) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  obtain ⟨hp,hcomm⟩ := FrattiniGenerators.elementary_quotient hG
  exact elementary_structure (G ⧸ frattini G) hp hcomm

end Erdos1160Certificate.FrattiniLinear

-- Source module PGroupAutomorphism
namespace Erdos1160Certificate.Upper

def coordinateUnit (p d : ℕ) (i : Fin d) : Multiplicative (Fin d → ZMod p) :=
  Multiplicative.ofAdd (Pi.single i 1)

theorem coordinateUnits_generate (p d : ℕ) [Fact p.Prime] :
    Subgroup.closure (Set.range (coordinateUnit p d)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  have repr : x = ∏ i : Fin d, (coordinateUnit p d i)^(x.toAdd i).val := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    funext j
    rw [Finset.sum_apply]
    simp only [toAdd_pow, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp [coordinateUnit]
    · intro i _ h
      simp [coordinateUnit, Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  rw [repr]
  apply Subgroup.prod_mem
  intro i _
  apply Subgroup.pow_mem
  apply Subgroup.subset_closure
  exact Set.mem_range_self i

theorem pgroup_aut_aux {p a d : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = p^a)
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p))
    (cq : Nat.card (P ⧸ frattini P) = p^d)
    (au : Nat.card (MulAut (P ⧸ frattini P)) = ∏ i : Fin d, (p^d-p^i.val)) :
    Nat.card (MulAut P) ∣ glOrder p a := by
  have pg : IsPGroup p P := IsPGroup.of_card hP
  obtain ⟨c, hc⟩ := (pg.to_subgroup (frattini P)).exists_card_eq
  have size := (frattini P).card_eq_card_quotient_mul_card_subgroup
  rw [hP,cq,hc,← pow_add] at size
  have hd : a=d+c := Nat.pow_right_injective (Fact.out : p.Prime).two_le size
  let f := e.symm.toMonoidHom
  let b := f ∘ coordinateUnit p d
  have gen : Subgroup.closure (Set.range b) = ⊤ := by
    change Subgroup.closure (Set.range (f ∘ coordinateUnit p d)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, coordinateUnits_generate, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.symm.surjective
  have hu := FrattiniAutomorphisms.automorphism_card_dvd (frattini P) le_rfl b gen
  rw [hc, au, ← gl_order_product, ← pow_mul, Nat.mul_comm c d, Nat.mul_comm] at hu
  apply aut_dvd_gl_full P p (d := d) (a := a) (by omega)
  simpa only [show a-d=c by omega] using hu

/-- The full automorphism group of a finite group of prime-power order
has order dividing that of the general linear group in the order exponent. -/
theorem pgroup_aut_card_dvd_gl {p a : ℕ} [Fact p.Prime] (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = p^a) : Nat.card (MulAut P) ∣ glOrder p a := by
  obtain ⟨d, ⟨e⟩, cq, au⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hP)
  exact pgroup_aut_aux hP e cq au

end Erdos1160Certificate.Upper

-- Source module OuterGL
namespace Erdos1160Certificate.Upper
open SylowRestrictions Hall

variable (H : Type*) [Group H] [Finite H]

theorem outer_bound_of_tuple (S : (i : (Nat.card H).primeFactors) → Sylow i.val H)
    (h : InnerTransitive (fun i => (S i).toSubgroup)) (p : ℕ) :
    (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization p ≤
      ∑ i : (Nat.card H).primeFactors, localVal p i.val ((Nat.card H).factorization i.val) := by
  apply valuation_of_gl_product Nat.card_pos.ne' _ _ (fun i => Nat.prime_of_mem_primeFactors i.property)
  apply (sylow_outer_card_dvd S h).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  let _ : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  exact pgroup_aut_card_dvd_gl (S i) (S i).card_eq_multiplicity

end Erdos1160Certificate.Upper

-- Source module HallTransport
namespace Erdos1160Certificate.Hall

variable {G G' : Type*} [Group G] [Group G'] {p : ℕ}

theorem hall_map_surj {S : Subgroup G} (hp : p.Prime) (hS : HallAt p S)
    (f : G →* G') (hf : Function.Surjective f) : HallAt p (S.map f) := by
  refine ⟨hS.1.coprime_dvd_right (S.card_map_dvd f),?_⟩
  obtain ⟨e,he⟩ := hS.2
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (he ▸ S.index_map_dvd hf)
  exact ⟨k,hk⟩

theorem conj_map_commute (f : G →* G') (S : Subgroup G) (g : G) :
    (S.map (MulAut.conj g).toMonoidHom).map f =
      (S.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem conj_map_comp (S : Subgroup G) (x y : G) :
    (S.map (MulAut.conj x).toMonoidHom).map (MulAut.conj y).toMonoidHom =
      S.map (MulAut.conj (y*x)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext z
  simp [MulAut.conj_apply,mul_assoc]

end Erdos1160Certificate.Hall

-- Source module HallInductionBlock
namespace Erdos1160Certificate.HallInduction

/-- Take the last nontrivial member of the derived series. -/
theorem abelian_normal (G : Type*) [Group G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
  classical
  have h : ∃ n : ℕ, derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  have h0 : Nat.find h ≠ 0 := by
    intro he
    have eq := Nat.find_spec h
    rw [he,derivedSeries_zero] at eq
    exact top_ne_bot eq
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨derivedSeries G k, derivedSeries_normal G k, Nat.find_min h (by omega), ?_⟩
  apply Subgroup.commutator_self_eq_bot_iff.mp
  have eq := Nat.find_spec h
  rwa [hk, derivedSeries_succ] at eq

variable {G : Type*} [Group G]

/-- In an abelian normal subgroup, the elements killed by p form a
subgroup that is itself normal in the entire ambient group. -/
def abelianTorsion (p : ℕ) (A : Subgroup G) [IsMulCommutative A] : Subgroup G where
  carrier := {x | x ∈ A ∧ x^p=1}
  one_mem' := ⟨A.one_mem, one_pow _⟩
  mul_mem' {x y} hx hy := by
    have hxy : Commute x y := congrArg Subtype.val
      (IsMulCommutative.is_comm.comm (⟨x,hx.1⟩ : A) (⟨y,hy.1⟩ : A))
    exact ⟨A.mul_mem hx.1 hy.1, by rw [hxy.mul_pow, hx.2, hy.2, one_mul]⟩
  inv_mem' hx := ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

instance (p : ℕ) (A : Subgroup G) [IsMulCommutative A] [an : A.Normal] :
    (abelianTorsion p A).Normal where
  conj_mem x hx g := by
    refine ⟨an.conj_mem x hx.1 g, ?_⟩
    change (MulAut.conj g x)^p = 1
    rw [← map_pow, hx.2, map_one]

theorem torsion_comm (p : ℕ) (A : Subgroup G) [IsMulCommutative A] :
    IsMulCommutative (abelianTorsion p A) := by
  constructor
  constructor
  intro x y
  apply Subtype.ext
  exact congrArg (fun z : A => z.val)
    (IsMulCommutative.is_comm.comm (⟨x.val,x.property.1⟩ : A) (⟨y.val,y.property.1⟩ : A))

/-- A nontrivial finite solvable group has a nontrivial abelian normal
subgroup which is either a p-group of exponent dividing p or has order
coprime to p. -/
theorem normal_block (G : Type*) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G]
    (p : ℕ) [Fact p.Prime] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧
      ((IsPGroup p N ∧ ∀ x : N, x^p=1) ∨ p.Coprime (Nat.card N)) := by
  classical
  obtain ⟨A, hAn, hA, hAc⟩ := abelian_normal G
  let : A.Normal := hAn
  let : IsMulCommutative A := hAc
  by_cases hd : p ∣ Nat.card A
  · let N := abelianTorsion p A
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G:=A) p hd
    have xp : x.val ^ p = 1 := by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one, hx] using
        congrArg Subtype.val (pow_orderOf_eq_one x)
    have xm : x.val ∈ N := ⟨x.property, xp⟩
    have hN : N ≠ ⊥ := by
      intro eq
      rw [eq] at xm
      have h1 : x = 1 := Subtype.ext (Subgroup.mem_bot.mp xm)
      rw [h1, orderOf_one] at hx
      exact (Fact.out : p.Prime).ne_one hx.symm
    have killed : ∀ z : N, z^p = 1 := fun z => Subtype.ext z.property.2
    have pg : IsPGroup p N := fun z => ⟨1, by simpa only [pow_one] using killed z⟩
    exact ⟨N, inferInstanceAs (abelianTorsion p A).Normal, hN, torsion_comm p A,
      Or.inl ⟨pg,killed⟩⟩
  · exact ⟨A,hAn,hA,hAc, Or.inr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd)⟩

end Erdos1160Certificate.HallInduction

-- Source module AbelianHallComplements
namespace Erdos1160Certificate.Hall
open Subgroup MulAction MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

def complementPoint (K : Subgroup G) (h : IsComplement' N K) : N.QuotientDiff :=
  Quotient.mk'' (⟨K,h.symm⟩ : N.LeftTransversal)

theorem complement_stabilizes (K : Subgroup G) (h : IsComplement' N K) :
    K ≤ stabilizer G (complementPoint N K h) := by
  intro x hx
  change Quotient.mk'' (op x⁻¹ • (⟨K,h.symm⟩ : N.LeftTransversal)) =
    Quotient.mk'' (⟨K,h.symm⟩ : N.LeftTransversal)
  apply congrArg Quotient.mk''
  apply Subtype.ext
  change op x⁻¹ • (K : Set G) = K
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact K.mul_mem hz (K.inv_mem hx)
  · intro hy
    exact ⟨y*x,K.mul_mem hy hx,by change (y*x)*x⁻¹=y; group⟩

theorem complement_stabilizer (K : Subgroup G) (h : IsComplement' N K)
    (cop : Nat.Coprime (Nat.card N) N.index) :
    K = stabilizer G (complementPoint N K h) := by
  apply Subgroup.eq_of_le_of_card_ge (complement_stabilizes N K h)
  have hs := Subgroup.isComplement'_stabilizer_of_coprime (α:=complementPoint N K h) cop
  rw [← hs.symm.index_eq_card, ← h.symm.index_eq_card]

/-- Conjugacy of any two complements of a finite normal abelian Hall subgroup.
The conjugator is an element of that Hall subgroup. -/
theorem complement_conjugate (K L : Subgroup G) (hK : IsComplement' N K)
    (hL : IsComplement' N L) (cop : Nat.Coprime (Nat.card N) N.index) :
    ∃ n : N, K.map (MulAut.conj (n:G)).toMonoidHom = L := by
  obtain ⟨n,hn⟩ := Subgroup.exists_smul_eq cop (complementPoint N K hK) (complementPoint N L hL)
  refine ⟨n,?_⟩
  have he := stabilizer_smul_eq_stabilizer_map_conj (n:G) (complementPoint N K hK)
  change (n:G) • complementPoint N K hK = complementPoint N L hL at hn
  rw [hn, ← complement_stabilizer N K hK cop, ← complement_stabilizer N L hL cop] at he
  exact he.symm

end Erdos1160Certificate.Hall

-- Source module HallPBlockLift
namespace Erdos1160Certificate.Hall

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ}
variable (N : Subgroup G) [N.Normal]

omit [Finite G] in
/-- The kernel in the preimage of B has index equal to the order of B. -/
theorem restricted_kernel_index (B : Subgroup (G ⧸ N)) :
    (N.subgroupOf (B.comap (QuotientGroup.mk' N))).index = Nat.card B := by
  let q := QuotientGroup.mk' N
  change N.relIndex (B.comap q) = _
  have h := Subgroup.relIndex_ker (B.comap q) q
  simpa only [q,QuotientGroup.ker_mk',Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective N)] using h

omit [Finite G] in
/-- A subgroup of order coprime to the kernel maps injectively. -/
theorem coprime_quotient_map_card (K : Subgroup G) (hcop : (Nat.card N).Coprime (Nat.card K)) :
    Nat.card (K.map (QuotientGroup.mk' N)) = Nat.card K := by
  let q := QuotientGroup.mk' N
  apply Eq.symm
  apply Nat.card_congr (Equiv.ofBijective (q.subgroupMap K) ⟨?_,q.subgroupMap_surjective K⟩)
  apply (q.subgroupMap K).ker_eq_bot_iff.mp
  rw [Subgroup.ker_subgroupMap, QuotientGroup.ker_mk', Subgroup.subgroupOf_eq_bot]
  exact Subgroup.disjoint_of_coprime_natCard hcop

theorem p_kernel_exists {t : ℕ} (hN : Nat.card N = p^t)
    (B : Subgroup (G ⧸ N)) (hB : HallAt p B) :
    ∃ K : Subgroup G, HallAt p K ∧ K.map (QuotientGroup.mk' N) = B := by
  classical
  let q := QuotientGroup.mk' N
  let A := B.comap q
  let J := N.subgroupOf A
  have hNA : N ≤ A := QuotientGroup.le_comap_mk' N B
  have hcJ : Nat.card J = p^t := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNA).toEquiv).trans hN
  have hiJ : J.index = Nat.card B := restricted_kernel_index N B
  have hcop : (Nat.card J).Coprime J.index := by rw [hcJ,hiJ]; exact hB.1.pow_left t
  obtain ⟨U,hU⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  let K := U.map A.subtype
  have hKA : K ≤ A := by rintro y ⟨u,_,rfl⟩; exact u.property
  have hkB : Nat.card K = Nat.card B :=
    (Subgroup.card_subtype A U).trans (hU.symm.index_eq_card.symm.trans hiJ)
  have hKp : p.Coprime (Nat.card K) := hkB ▸ hB.1
  refine ⟨K,⟨hKp,?_⟩,?_⟩
  · obtain ⟨e,he⟩ := hB.2
    refine ⟨t+e,?_⟩
    have hr : K.relIndex A = U.index := by
      change ((U.map A.subtype).comap A.subtype).index = U.index
      rw [Subgroup.comap_map_eq_self_of_injective A.subtype_injective]
    rw [← Subgroup.relIndex_mul_index hKA, hr, hU.index_eq_card, hcJ,
      show A.index = B.index from B.index_comap_of_surjective (QuotientGroup.mk'_surjective N),
      he,pow_add]
  · apply Subgroup.eq_of_le_of_card_ge (Subgroup.map_le_iff_le_comap.mpr hKA)
    rw [coprime_quotient_map_card N K (hN ▸ hKp.pow_left t),hkB]

/-- With common quotient image, two Hall p-complements complement the same
normal abelian subgroup of the preimage; the conjugator lifts to G. -/
theorem p_kernel_conjugate [IsMulCommutative N] {t : ℕ} (hN : Nat.card N = p^t)
    (K L : Subgroup G) (hK : HallAt p K) (hL : HallAt p L)
    (heq : K.map (QuotientGroup.mk' N) = L.map (QuotientGroup.mk' N)) :
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L := by
  let q := QuotientGroup.mk' N
  let B := K.map q
  let A := B.comap q
  let J := N.subgroupOf A
  have hNA : N ≤ A := QuotientGroup.le_comap_mk' N B
  have hcJ : Nat.card J = p^t := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNA).toEquiv).trans hN
  have hiJ : J.index = Nat.card B := restricted_kernel_index N B
  have hKB : Nat.card B = Nat.card K :=
    coprime_quotient_map_card N K (hN ▸ hK.1.pow_left t)
  have hcop : (Nat.card J).Coprime J.index := by rw [hcJ,hiJ,hKB]; exact hK.1.pow_left t
  have inside (U : Subgroup G) (hu : U.map q = B) : U ≤ A :=
    Subgroup.map_le_iff_le_comap.mp hu.le
  have hinsideK := inside K rfl
  have hinsideL := inside L heq.symm
  have isCompl (U : Subgroup G) (hu : U.map q = B) (h : HallAt p U) :
      IsComplement' J (U.subgroupOf A) := by
    have hcardU : Nat.card (U.subgroupOf A) = J.index := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inside U hu)).toEquiv,hiJ,← hu]
      exact (coprime_quotient_map_card N U (hN ▸ h.1.pow_left t)).symm
    apply Subgroup.isComplement'_of_coprime
    · rw [hcardU, J.card_mul_index]
    · rwa [hcardU]
  obtain ⟨y,hy⟩ := complement_conjugate J (K.subgroupOf A) (L.subgroupOf A)
    (isCompl K rfl hK) (isCompl L heq.symm hL) hcop
  refine ⟨A.subtype y.val,?_⟩
  have hm := congrArg (fun R : Subgroup A => R.map A.subtype) hy
  change ((K.subgroupOf A).map (MulAut.conj y.val).toMonoidHom).map A.subtype =
    (L.subgroupOf A).map A.subtype at hm
  simpa only [conj_map_commute,Subgroup.map_subgroupOf_eq_of_le hinsideK,
    Subgroup.map_subgroupOf_eq_of_le hinsideL] using hm

end Erdos1160Certificate.Hall

-- Source module HallCoprimeLift
namespace Erdos1160Certificate.Hall
open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} (N : Subgroup G) [N.Normal]

omit [Finite G] in
private theorem card_rel {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  simpa only [Subgroup.relIndex_bot_left] using
    Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) A B bot_le h

theorem kernel_le_hall (hN : p.Coprime (Nat.card N)) {H : Subgroup G} (hH : HallAt p H) :
    N ≤ H := by
  obtain ⟨_,e,he⟩ := hH
  let S := H ⊔ N
  have d₁ : H.relIndex S ∣ p^e := he ▸ Subgroup.relIndex_dvd_index_of_le (H:=H) (K:=S) le_sup_left
  have d₂ : H.relIndex S ∣ Nat.card N := by
    have ha := card_rel (A:=H) (B:=S) le_sup_left
    have hb := card_rel (A:=N) (B:=S) le_sup_right
    change Nat.card N * N.relIndex (H ⊔ N) = Nat.card S at hb
    rw [Subgroup.relIndex_sup_right] at hb
    obtain ⟨u,hu⟩ := N.relIndex_dvd_card H
    have hn : N.relIndex H ≠ 0 := by
      intro h; rw [h, Nat.zero_mul] at hu
      exact Nat.card_pos.ne' hu
    refine ⟨u, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    calc
      N.relIndex H * Nat.card N = Nat.card S := (Nat.mul_comm ..).trans hb
      _ = Nat.card H * H.relIndex S := ha.symm
      _ = N.relIndex H * (H.relIndex S * u) := by rw [hu]; ac_rfl
  have one := Nat.eq_one_of_dvd_coprimes (hN.pow_left e) d₁ d₂
  exact le_sup_right.trans (Subgroup.relIndex_eq_one.mp one)

omit [Finite G] in
theorem hall_comap (hN : p.Coprime (Nat.card N)) {L : Subgroup (G ⧸ N)}
    (hL : HallAt p L) : HallAt p (L.comap (QuotientGroup.mk' N)) := by
  let q := QuotientGroup.mk' N
  let K := L.comap q
  have hle : N ≤ K := QuotientGroup.le_comap_mk' N L
  have count := card_rel hle
  have hi : N.relIndex K = Nat.card L := by
    have h := Subgroup.relIndex_ker (K:=K) q
    simpa only [q, QuotientGroup.ker_mk', K,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] using h
  rw [hi] at count
  refine ⟨?_, ?_⟩
  · change p.Coprime (Nat.card K)
    rw [← count]
    exact hN.mul_right hL.1
  · obtain ⟨e,he⟩ := hL.2
    refine ⟨e,?_⟩
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N),he]

theorem lift_hall_conjugacy (hN : p.Coprime (Nat.card N)) {K L : Subgroup G}
    (hK : HallAt p K) (hL : HallAt p L)
    (hc : ∃ a : G ⧸ N, (K.map (QuotientGroup.mk' N)).map (MulAut.conj a).toMonoidHom =
      L.map (QuotientGroup.mk' N)) :
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N a
  let q := QuotientGroup.mk' N
  let c := (MulAut.conj g).toMonoidHom
  have hcomp : q.comp c = (MulAut.conj (q g)).toMonoidHom.comp q := by
    ext x; simp [q,c,MulAut.conj_apply]
  have hNK : N ≤ K.map c := by
    have h := Subgroup.map_mono (f:=c) (kernel_le_hall N hN hK)
    have hnorm : N.map c = N := Subgroup.Normal.map_conj_eq _ _
    exact hnorm ▸ h
  refine ⟨g, ?_⟩
  change K.map c = L
  apply Subgroup.map_injective_of_ker_le q
  · rw [show q.ker=N from QuotientGroup.ker_mk' N]; exact hNK
  · rw [show q.ker=N from QuotientGroup.ker_mk' N]; exact kernel_le_hall N hN hL
  rw [Subgroup.map_map, hcomp, ←Subgroup.map_map]
  exact ha

end Erdos1160Certificate.Hall

-- Source module HallSynthesis
namespace Erdos1160Certificate.Hall

variable {G : Type*} [Group G]

def HallConclusion (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∃ K : Subgroup G, HallAt p K ∧ ∀ L : Subgroup G, HallAt p L →
    ∃ g : G, K.map (MulAut.conj g).toMonoidHom = L

theorem hall_step [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (typ : IsPGroup p N ∨ p.Coprime (Nat.card N))
    (ih : HallConclusion (G ⧸ N) p) : HallConclusion G p := by
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  obtain ⟨B,hB,hcon⟩ := ih
  rcases typ with hpN | hcN
  · obtain ⟨t,ht⟩ := hpN.exists_card_eq
    obtain ⟨K,hK,hKB⟩ := p_kernel_exists N ht B hB
    refine ⟨K,hK,?_⟩
    intro L hL
    obtain ⟨a,ha⟩ := hcon (L.map q) (hall_map_surj hp.out hL q hq)
    obtain ⟨g,rfl⟩ := hq a
    let S := K.map (MulAut.conj g).toMonoidHom
    have hS : HallAt p S := hall_map_surj hp.out hK _ (MulAut.conj g).surjective
    have eq : S.map q = L.map q := by
      change (K.map (MulAut.conj g).toMonoidHom).map q = L.map q
      rw [conj_map_commute,hKB]; exact ha
    obtain ⟨z,hz⟩ := p_kernel_conjugate N ht S L hS hL eq
    exact ⟨z*g,(conj_map_comp K g z).symm.trans hz⟩
  · let K := B.comap q
    have hK : HallAt p K := hall_comap N hcN hB
    refine ⟨K,hK,?_⟩
    intro L hL
    apply lift_hall_conjugacy N hcN hK hL
    change ∃ a, ((B.comap q).map q).map (MulAut.conj a).toMonoidHom = _
    rw [Subgroup.map_comap_eq_self_of_surjective hq]
    exact hcon (L.map q) (hall_map_surj hp.out hL q hq)

theorem hall_existence_conjugacy (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] (p : ℕ) [Fact p.Prime] : HallConclusion G p := by
  classical
  suffices h : ∀ n, ∀ (X : Type u) [Group X] [Finite X] [Group.IsSolvable X],
      Nat.card X = n → HallConclusion X p from h _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ _ _ hc
    cases subsingleton_or_nontrivial X with
    | inl hs =>
      let _ : Subsingleton X := hs
      refine ⟨⊤,⟨by simp,0,by simp⟩,?_⟩
      intro L _
      exact ⟨1,Subsingleton.elim _ _⟩
    | inr ht =>
      let _ : Nontrivial X := ht
      obtain ⟨N,hN,hnb,hab,hcases⟩ := HallInduction.normal_block X p
      let _ : N.Normal := hN
      let _ : IsMulCommutative N := hab
      have smaller : Nat.card (X ⧸ N)<n := by
        rw [←hc,Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hnb)
      exact hall_step N (hcases.imp_left And.left) (ih _ smaller _ rfl)

end Erdos1160Certificate.Hall

-- Source module OuterAll
namespace Erdos1160Certificate.Upper
open Hall SylowRestrictions

theorem hall_exact_index {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hp : p.Prime) (K : Subgroup H) (hK : HallAt p K) :
    K.index = p^(Nat.card H).factorization p := by
  obtain ⟨hc,e,he⟩ := hK
  have hn : ¬p ∣ Nat.card K := hp.coprime_iff_not_dvd.mp hc
  have v : (Nat.card H).factorization p=e := by
    rw [←K.card_mul_index, he, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero _ hp.ne_zero),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_pow_self hp, zero_add]
  rw [v,he]

theorem outer_valuation (H : Type*) [Group H] [Finite H] [Group.IsSolvable H] (p : ℕ) :
    (Nat.card (MulAut H ⧸ LiftAction.inner H)).factorization p ≤
      ∑ i : (Nat.card H).primeFactors, localVal p i.val ((Nat.card H).factorization i.val) := by
  classical
  have hall (i : (Nat.card H).primeFactors) : HallConclusion H i.val := by
    let _ : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    exact hall_existence_conjugacy H i.val
  let K := fun i => (hall i).choose
  have hK i : HallAt i.val (K i) := (hall i).choose_spec.1
  obtain ⟨S,hS⟩ := sylows_from_individual_complements K
    (fun i => hall_exact_index (Nat.prime_of_mem_primeFactors i.property) _ (hK i))
    (by
      intro a i
      have ha := hall_map_surj (Nat.prime_of_mem_primeFactors i.property) (hK i)
        a.toMonoidHom a.surjective
      obtain ⟨g,hg⟩ := (hall i).choose_spec.2 _ ha
      exact ⟨g,hg.symm⟩)
  exact outer_bound_of_tuple H S hS p

end Erdos1160Certificate.Upper

-- Source module CyclicCoordinates
namespace Erdos1160Certificate.CyclicCoordinates

variable {G : Type*} [Group G] {l : ℕ} [NeZero l]
variable (π : G →* Multiplicative (ZMod l)) (x : G)
variable (hx : π x = Multiplicative.ofAdd (1 : ZMod l))

omit [NeZero l] in
include hx in
theorem lift_power_image (i : ℕ) : π (x^i) = Multiplicative.ofAdd (i : ZMod l) := by
  rw [map_pow, hx, ← ofAdd_nsmul, nsmul_one]

def residue (g : G) : Fin l := ⟨(π g).toAdd.val, (π g).toAdd.val_lt⟩

include hx in
theorem image_residue (g : G) : π (x^(residue π g).val) = π g := by
  rw [lift_power_image π x hx]
  exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val (π g).toAdd)

include hx in
theorem residue_normal (h : π.ker) (i : Fin l) :
    residue π ((h : G) * x^i.val) = i := by
  apply Fin.ext
  change (π ((h : G) * x^i.val)).toAdd.val = i.val
  rw [map_mul, show π (h : G) = 1 from h.property, one_mul, lift_power_image π x hx]
  exact ZMod.val_natCast_of_lt i.isLt

def kernelPart (g : G) : π.ker :=
  ⟨g * (x^(residue π g).val)⁻¹, by
    change π (g * (x^(residue π g).val)⁻¹) = 1
    rw [map_mul, map_inv, image_residue π x hx, mul_inv_cancel]⟩

def coordinates : π.ker × Fin l ≃ G where
  toFun a := (a.1 : G) * x^a.2.val
  invFun g := (kernelPart π x hx g, residue π g)
  left_inv := by
    rintro ⟨h,i⟩
    apply Prod.ext
    · apply Subtype.ext
      change (h.val * x^i.val) * (x^(residue π (h.val * x^i.val)).val)⁻¹ = h.val
      rw [residue_normal π x hx]
      simp
    · exact residue_normal π x hx h i
  right_inv := by
    intro g
    change (g * (x^(residue π g).val)⁻¹) * x^(residue π g).val = g
    simp

@[simp] theorem coordinates_apply (h : π.ker) (i : Fin l) :
    coordinates π x hx (h,i) = (h : G) * x^i.val := rfl

end Erdos1160Certificate.CyclicCoordinates

-- Source module CyclicLift
namespace Erdos1160Certificate.CyclicLift

variable {H G : Type*} [Group H] [Group G]
variable (e : H →* G) (x : G) (act : H ≃* H)
variable (commute : ∀ h, x * e h = e (act h) * x)

include commute

theorem commute_pow (i : ℕ) (k : H) :
    x^i * e k = e (act^[i] k) * x^i := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_assoc, commute, ← mul_assoc, ih, mul_assoc, Function.iterate_succ_apply]

/-- The carry when adding two quotient indices is determined by the power of the lift.
This formula needs neither a split extension nor commutativity of H. -/
theorem normal_product (l : ℕ) (z : H) (power : x^l = e z)
    (h k : H) (i j : ℕ) :
    (e h * x^i) * (e k * x^j) =
      e (h * act^[i] k * z^((i+j)/l)) * x^((i+j)%l) := by
  have carry : x^(i+j) = (e z)^((i+j)/l) * x^((i+j)%l) := by
    rw [← power, ← pow_mul, ←pow_add]
    exact congrArg (fun k : ℕ => x^k) (by simpa [Nat.add_comm] using (Nat.mod_add_div (i+j) l).symm : i+j=l*((i+j)/l)+(i+j)%l)
  calc
    _ = e h * (x^i * e k) * x^j := by simp only [mul_assoc]
    _ = e (h * act^[i] k) * x^(i+j) := by
      rw [commute_pow e x act commute, e.map_mul, pow_add]
      simp only [mul_assoc]
    _ = _ := by simp only [carry,e.map_mul,e.map_pow,mul_assoc]

/-- Once the coset normal forms are bijective, equal action and carry data
determine the group up to multiplicative equivalence. -/
def same_data_equiv {G' : Type*} [Group G'] {l : ℕ} (hl : 0<l)
    (z : H) (power : x^l=e z) (enc : H × Fin l ≃ G)
    (hen : ∀ h i, enc (h,i) = e h*x^i.val)
    (e' : H →* G') (y : G') (comm' : ∀ h, y*e' h=e' (act h)*y) (power' : y^l=e' z)
    (enc' : H × Fin l ≃ G') (hen' : ∀ h i, enc' (h,i) = e' h*y^i.val) : G ≃* G' where
  toEquiv := enc.symm.trans enc'
  map_mul' := by
    intro g₁ g₂
    obtain ⟨⟨h,i⟩,rfl⟩ := enc.surjective g₁
    obtain ⟨⟨k,j⟩,rfl⟩ := enc.surjective g₂
    let c := h * act^[i.val] k * z^((i.val+j.val)/l)
    let s : Fin l := ⟨(i.val+j.val)%l,Nat.mod_lt _ hl⟩
    have prod1 : enc (h,i)*enc (k,j)=enc (c,s) := by
      simpa only [hen,c,s] using normal_product e x act commute l z power h k i.val j.val
    have prod2 : enc' (h,i)*enc' (k,j)=enc' (c,s) := by
      simpa only [hen',c,s] using normal_product e' y act comm' l z power' h k i.val j.val
    change enc' (enc.symm (enc (h,i)*enc (k,j))) = enc' (enc.symm (enc (h,i))) * enc' (enc.symm (enc (k,j)))
    simpa only [prod1,Equiv.symm_apply_apply] using prod2.symm

end Erdos1160Certificate.CyclicLift

-- Source module LiftTwist
namespace Erdos1160Certificate.CyclicLift

variable {H G G' : Type*} [Group H] [Group G] [Group G']

/-- The fixed part of the center under a prescribed lift action. -/
def fixedCenter (act : H ≃* H) : Subgroup H where
  carrier := {c | c ∈ Subgroup.center H ∧ act c = c}
  one_mem' := ⟨(Subgroup.center H).one_mem, act.map_one⟩
  mul_mem' := fun ha hb => ⟨(Subgroup.center H).mul_mem ha.1 hb.1,
    by rw [act.map_mul, ha.2, hb.2]⟩
  inv_mem' := fun ha => ⟨(Subgroup.center H).inv_mem ha.1,
    by rw [act.map_inv, ha.2]⟩

/-- The power in the kernel is fixed by the lift action and induces its
iterated conjugation, independently of which ambient group realizes it. -/
theorem power_properties (e : H →* G) (inj : Function.Injective e)
    (x : G) (act : H ≃* H) (action : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (power : x^l = e z) :
    act z = z ∧ ∀ h, z * h = act^[l] h * z := by
  constructor
  · apply inj
    apply mul_right_cancel (b := x)
    calc
      e (act z) * x = x * e z := (action z).symm
      _ = e z * x := by rw [← power]; exact (Commute.refl x).pow_right l
  · intro h
    apply inj
    simpa only [map_mul, ← power] using commute_pow e x act action l h

/-- Carry terms for the same action differ by a fixed central element, even
when measured in different extensions with a common identified kernel H. -/
theorem power_ratio_fixedCenter (e : H →* G) (ei : Function.Injective e)
    (e' : H →* G') (ei' : Function.Injective e')
    (x : G) (y : G') (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x) (ay : ∀ h, y * e' h = e' (act h) * y)
    (l : ℕ) (z z' : H) (px : x^l = e z) (py : y^l = e' z') :
    z⁻¹ * z' ∈ fixedCenter act := by
  obtain ⟨hz, inner⟩ := power_properties e ei x act ax l z px
  obtain ⟨hz', inner'⟩ := power_properties e' ei' y act ay l z' py
  refine ⟨Subgroup.mem_center_iff.mpr ?_, by rw [map_mul, map_inv, hz, hz']⟩
  intro h
  have hmove : z * h * z⁻¹ = act^[l] h := by rw [inner]; simp
  calc
    h * (z⁻¹ * z') = z⁻¹ * (z * h * z⁻¹) * z' := by simp [mul_assoc]
    _ = z⁻¹ * (act^[l] h * z') := by rw [hmove, mul_assoc]
    _ = (z⁻¹ * z') * h := by rw [← inner']; simp only [mul_assoc]

/-- Twisting a lift by a fixed central kernel element preserves its action
and multiplies its carry by the l-th power of that element. -/
theorem twist_preserves_action_power (e : H →* G) (x : G) (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (px : x^l = e z) (c : H) (hc : c ∈ fixedCenter act) :
    (∀ h, (e c * x) * e h = e (act h) * (e c * x)) ∧
    (e c * x)^l = e (c^l * z) := by
  have central : ∀ h, h*c=c*h := Subgroup.mem_center_iff.mp hc.1
  have fixed : act c = c := hc.2
  have commute : Commute (e c) x := by
    change e c * x = x * e c
    simpa only [fixed] using (ax c).symm
  constructor
  · intro h
    calc
      (e c * x) * e h = e c * (e (act h) * x) := by rw [mul_assoc, ax]
      _ = e (c * act h) * x := by rw [map_mul, mul_assoc]
      _ = e (act h) * (e c * x) := by rw [← central, map_mul, mul_assoc]
  · rw [commute.mul_pow, px, map_mul, map_pow]

end Erdos1160Certificate.CyclicLift

-- Source module PowerChoices
namespace Erdos1160Certificate.Upper

/-- For a finite abelian group C, possible power corrections modulo pth powers
are bounded by the p-part of any nonzero multiple of |C|. -/
theorem power_classes_le {C : Type*} [CommGroup C] [Finite C]
    (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hCn : Nat.card C ∣ n) :
    Nat.card (C ⧸ (powMonoidHom (α := C) p).range) ≤ p^(n.factorization p) := by
  let N := (powMonoidHom (α := C) p).range
  have hall : IsPGroup p (C ⧸ N) := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨1, ?_⟩
    rw [pow_one]
    change ((QuotientGroup.mk' N) x)^p = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := hall.exists_card_eq
  have hd : p^a ∣ n := ha ▸ N.card_quotient_dvd_card.trans hCn
  change Nat.card (C ⧸ N) ≤ _
  rw [ha]
  exact Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn).mp hd)

end Erdos1160Certificate.Upper

-- Source module CarryClassification
namespace Erdos1160Certificate.Upper
open CyclicLift CyclicCoordinates
variable {H : Type} [Group H] {l : ℕ} [NeZero l]

/-- A cyclic extension, with its kernel identified with H and its lift
normalized to act by the specified automorphism. -/
structure Marked (H : Type) [Group H] (l : ℕ) (α : H ≃* H) where
  grp : FiniteGrp.{0}
  proj : grp →* Multiplicative (ZMod l)
  ident : H ≃* proj.ker
  lift : grp
  generator : proj lift = Multiplicative.ofAdd 1
  action : ∀ h, lift * (ident h : grp) = (ident (α h) : grp) * lift
  carry : H
  power : lift^l = (ident carry : grp)

namespace Marked
variable {α : H ≃* H} (A B : Marked H l α)

def incl : H →* A.grp := A.proj.ker.subtype.comp A.ident.toMonoidHom

omit [NeZero l] in
theorem incl_injective : Function.Injective A.incl := Subtype.val_injective.comp A.ident.injective

def coords : H × Fin l ≃ A.grp :=
  (A.ident.toEquiv.prodCongr (Equiv.refl _)).trans (coordinates A.proj A.lift A.generator)

theorem coords_apply (h : H) (i : Fin l) : A.coords (h,i) = A.incl h * A.lift^i.val := rfl

def equivOfCarry (h : A.carry=B.carry) : A.grp ≃* B.grp :=
  same_data_equiv A.incl A.lift α A.action (NeZero.pos l) A.carry A.power A.coords A.coords_apply
    B.incl B.lift B.action (h.symm ▸ B.power) B.coords B.coords_apply

def twist (c : fixedCenter α) : Marked H l α where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl c * A.lift
  generator := by rw [map_mul]; change A.proj (A.ident c).val * _ = _; rw [(A.ident c).property,one_mul,A.generator]
  action := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).1
  carry := (c.val)^l * A.carry
  power := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).2

def ratio (R : Marked H l α) : fixedCenter α :=
  ⟨R.carry⁻¹*A.carry,power_ratio_fixedCenter R.incl R.incl_injective A.incl A.incl_injective
    R.lift A.lift α R.action A.action l R.carry A.carry R.power A.power⟩

instance fixedCenterComm (α : H ≃* H) : CommGroup (fixedCenter α) where
  __ := (inferInstance : Group (fixedCenter α))
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property.1 x.val)

abbrev CarryQuot (l : ℕ) (α : H ≃* H) := fixedCenter α ⧸ (powMonoidHom (α := fixedCenter α) l).range

def tag (R : Marked H l α) : CarryQuot l α := QuotientGroup.mk (A.ratio R)

theorem equiv_of_tag (R : Marked H l α) (h : A.tag R = B.tag R) : Nonempty (A.grp ≃* B.grp) := by
  have hmem : (A.ratio R)⁻¹ * (B.ratio R) ∈ (powMonoidHom (α := fixedCenter α) l).range :=
    by simpa only [div_eq_mul_inv,mul_comm] using QuotientGroup.eq_iff_div_mem.mp h.symm
  obtain ⟨c,hc⟩ := hmem
  have hv := congrArg Subtype.val hc
  change (c.val)^l = (R.carry⁻¹*A.carry)⁻¹*(R.carry⁻¹*B.carry) at hv
  have hz : (A.twist c).carry = B.carry := by
    change c.val^l * A.carry = _
    rw [(Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ c.property.1 l) A.carry).symm,hv]
    group
  exact ⟨(A.twist c).equivOfCarry B hz⟩

/-- Bound the number of actual isomorphism classes admitting the fixed
action, allowing the ambient groups and chosen lifts to vary. -/
theorem fixed_action_count [Finite H] (hp : l.Prime) :
    (Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp)).ncard ≤
      l ^ (Nat.card H).factorization l := by
  classical
  by_cases ne : Nonempty (Marked H l α)
  · let R := ne.some
    let dec : CarryQuot l α → OfficialCount.IsoClass := fun t =>
      if hw : ∃ A : Marked H l α, A.tag R=t then OfficialCount.classOf hw.choose.grp
      else OfficialCount.classOf R.grp
    have sub : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) ⊆
        dec '' Set.univ := by
      rintro _ ⟨A,rfl⟩
      refine ⟨A.tag R,Set.mem_univ _,?_⟩
      have h : ∃ T : Marked H l α, T.tag R=A.tag R := ⟨A,rfl⟩
      simp only [dec,dif_pos h]
      apply Quotient.sound
      exact OfficialCount.finiteGrp_iso_of_mulEquiv
        ((h.choose).equiv_of_tag A R h.choose_spec).some
    have hu : (dec '' Set.univ).ncard ≤ (Set.univ : Set (CarryQuot l α)).ncard :=
      Set.ncard_image_le
    have bound := power_classes_le (C:=fixedCenter α) l (Nat.card H) hp
      Nat.card_pos.ne' (fixedCenter α).card_subgroup_dvd_card
    exact (Set.ncard_le_ncard sub ((Set.finite_univ).image dec)).trans
      (hu.trans (by simpa only [Set.ncard_univ] using bound))
  · have emp : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) = ∅ := by
      ext x
      exact ⟨fun ⟨A,_⟩ => (ne ⟨A⟩).elim,fun h => h.elim⟩
    simp [emp]

end Marked
end Erdos1160Certificate.Upper

-- Source module MarkedNormalize
namespace Erdos1160Certificate.Upper.Marked
open Erdos1160Certificate.CyclicCoordinates
open Erdos1160Certificate.LiftAction

variable {H : Type} [Group H] {l : ℕ} [NeZero l] {α β : MulAut H}

/-- Change the kernel identification from h ↦ e(h) to h ↦ e(t⁻¹h).
The lift is unchanged and the marked action is conjugated by t. -/
def reidentify (A : Marked H l α) (t : MulAut H) : Marked H l (t * α * t⁻¹) where
  grp := A.grp
  proj := A.proj
  ident := t.symm.trans A.ident
  lift := A.lift
  generator := A.generator
  action h := by
    change A.lift * (A.ident (t.symm h) : A.grp) =
      (A.ident (t.symm (t (α (t.symm h)))) : A.grp) * A.lift
    simpa only [MulEquiv.symm_apply_apply] using A.action (t.symm h)
  carry := t A.carry
  power := by
    change A.lift^l = (A.ident (t.symm (t A.carry)) : A.grp)
    simpa only [MulEquiv.symm_apply_apply] using A.power

omit [NeZero l] in
theorem shifted_generator (A : Marked H l α) (h : H) :
    A.proj (A.incl h * A.lift) = Multiplicative.ofAdd 1 := by
  rw [map_mul]
  change A.proj (A.ident h).val * _ = _
  rw [(A.ident h).property, one_mul, A.generator]

def shiftedPower (A : Marked H l α) (h : H) : A.proj.ker :=
  ⟨(A.incl h * A.lift)^l, by
    change A.proj ((A.incl h * A.lift)^l) = 1
    rw [lift_power_image _ _ (shifted_generator A h)]
    simp⟩

/-- Left-translate the lift by an arbitrary kernel element; the projection
still gives the quotient generator, so its l-th power lies in the kernel. -/
def shift (A : Marked H l α) (h : H) : Marked H l (MulAut.conj h * α) where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl h * A.lift
  generator := shifted_generator A h
  action k := by
    change (A.incl h * A.lift) * A.incl k = A.incl (h * α k * h⁻¹) * (A.incl h * A.lift)
    have ha : A.lift * A.incl k = A.incl (α k) * A.lift := A.action k
    rw [mul_assoc, ha]
    simp [map_mul, mul_assoc]
  carry := A.ident.symm (shiftedPower A h)
  power := by
    rw [MulEquiv.apply_symm_apply]
    rfl

omit [NeZero l] in
/-- Conjugate quotient classes can be brought to the same action by first
changing the identification of H and then changing the lift. -/
theorem normalize_outer (A : Marked H l α)
    (hc : IsConj (α : MulAut H ⧸ inner H) (β : MulAut H ⧸ inner H)) :
    ∃ B : Marked H l β, B.grp = A.grp := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective u
  let γ := t * α * t⁻¹
  have hγ : (γ : MulAut H ⧸ inner H) = β := by
    change QuotientGroup.mk (t*α*t⁻¹) = QuotientGroup.mk β
    simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hu
  have eqin : β / γ ∈ inner H := QuotientGroup.eq_iff_div_mem.mp hγ.symm
  obtain ⟨h, eqh⟩ := eqin
  have eq : MulAut.conj h * γ = β := by rw [eqh, div_mul_cancel]
  subst β
  exact ⟨(A.reidentify t).shift h, rfl⟩

end Erdos1160Certificate.Upper.Marked

-- Source module MarkedFromQuotient
namespace Erdos1160Certificate.Upper

variable {H : Type} [Group H] {p : ℕ} [NeZero p] (G : FiniteGrp.{0})
    (π : G →* Multiplicative (ZMod p)) (ident : H ≃* π.ker)
    (x : G) (hx : π x = Multiplicative.ofAdd 1)

/-- Conjugation by the lift, expressed in the coordinates of the chosen kernel group. -/
def liftedAut : MulAut H := MulAut.congr ident.symm (LiftAction.action π.ker x)

omit [NeZero p] in
include hx in
theorem liftPowerInKernel : x ^ p ∈ π.ker := by
  change π (x ^ p) = 1
  rw [CyclicCoordinates.lift_power_image π x hx, ZMod.natCast_self]
  rfl

def markLift : Marked H p (liftedAut G π ident x) where
  grp := G
  proj := π
  ident := ident
  lift := x
  generator := hx
  action := by
    intro h
    have hc := LiftAction.commute π.ker x (ident h)
    simpa [liftedAut, MulAut.congr] using hc
  carry := ident.symm ⟨x^p, liftPowerInKernel G π x hx⟩
  power := by rw [MulEquiv.apply_symm_apply]

omit [NeZero p] in
include hx in
theorem lifted_outer_pow :
    ((liftedAut G π ident x : MulAut H) : MulAut H ⧸ LiftAction.inner H)^p = 1 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  let z : π.ker := ⟨x^p,liftPowerInKernel G π x hx⟩
  refine ⟨ident.symm z, ?_⟩
  unfold liftedAut
  rw [← map_pow, LiftAction.action_pow_inner π.ker x p z.property]
  ext h
  simp [MulAut.congr, MulAut.conj_apply, z]

omit [NeZero p] in
include ident in
theorem exists_marked (surj : Function.Surjective π) :
    ∃ α : MulAut H, ∃ A : Marked H p α, A.grp = G ∧
      ((α : MulAut H ⧸ LiftAction.inner H)^p = 1) := by
  obtain ⟨y,hy⟩ := surj (Multiplicative.ofAdd 1)
  exact ⟨liftedAut G π ident y, markLift G π ident y hy, rfl,
    lifted_outer_pow G π ident y hy⟩

end Erdos1160Certificate.Upper

-- Source module OuterChoices
namespace Erdos1160Certificate.OuterChoices

open scoped Pointwise
open Subgroup

variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

/-- Every class of p-torsion elements meets a single, arbitrarily chosen Sylow subgroup. -/
theorem class_has_rep (P : Sylow p K) {x : K} (hx : x ^ p = 1) :
    ∃ y ∈ (P : Set K), ConjClasses.mk y = ConjClasses.mk x := by
  have hpc : IsPGroup p (zpowers x) := IsPGroup.of_card_dvd_pow (n:=1) (by
    simpa only [Nat.card_zpowers, pow_one] using orderOf_dvd_of_pow_eq_one hx)
  obtain ⟨Q,hQ⟩ := hpc.exists_le_sylow
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq K Q P
  refine ⟨MulAut.conj a x, ?_, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
  · rw [← ha, Sylow.coe_smul]
    exact ⟨x,hQ (mem_zpowers x),rfl⟩
  · exact (isConj_iff.mpr ⟨a,rfl⟩).symm

end Erdos1160Certificate.OuterChoices

-- Source module ExtensionUpper
namespace Erdos1160Certificate.Upper
open OfficialCount LiftAction

/-- Isomorphism classes of finite groups with the specified kernel type and cyclic quotient. -/
def extensionsOf (H : Type) [Group H] (p : ℕ) : Set IsoClass :=
  classOf '' { X : FiniteGrp.{0} | ∃ π : X →* Multiplicative (ZMod p),
    Function.Surjective π ∧ Nonempty (H ≃* π.ker) }

/-- A prime cyclic extension costs at most the p-part of Out(H) times
the p-part of H. The count is over actual FiniteGrp isomorphism classes. -/
theorem cyclic_extension_upper (H : Type) [Group H] [Finite H] (p : ℕ) (hp : p.Prime) :
    (extensionsOf H p).ncard ≤
      p ^ (Nat.card (MulAut H ⧸ inner H)).factorization p *
      p ^ (Nat.card H).factorization p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let Out := MulAut H ⧸ inner H
  let S : Sylow p Out := default
  let rep (s : S) : MulAut H := (QuotientGroup.mk_surjective (s.val : Out)).choose
  have rep_spec (s : S) : (rep s : Out)=s.val := (QuotientGroup.mk_surjective (s.val : Out)).choose_spec
  let bucket (s : S) := Set.range (fun A : Marked H p (rep s) => classOf A.grp)
  have cover : extensionsOf H p ⊆ ⋃ s : S, bucket s := by
    rintro _ ⟨X,⟨π,hπ,⟨e⟩⟩,rfl⟩
    obtain ⟨α,A,hA,ha⟩ := exists_marked X π e hπ
    obtain ⟨y,hy,he⟩ := OuterChoices.class_has_rep S ha
    let s : S := ⟨y,hy⟩
    have hcon : IsConj (α : Out) ((rep s : MulAut H) : Out) := by
      rw [rep_spec]
      exact ConjClasses.mk_eq_mk_iff_isConj.mp he.symm
    obtain ⟨B,hB⟩ := A.normalize_outer hcon
    exact Set.mem_iUnion.mpr ⟨s,B,congrArg classOf (hB.trans hA)⟩
  have fin (s : S) : (bucket s).Finite := by
    apply (finite_groups_of_order (Nat.card H*p)).subset
    rintro _ ⟨A,rfl⟩
    refine ⟨A.grp,?_,rfl⟩
    simpa [Nat.card_prod] using (Nat.card_congr A.coords).symm
  let _ := Fintype.ofFinite S
  calc
    _ ≤ (⋃ s : S, bucket s).ncard := Set.ncard_le_ncard cover (Set.finite_iUnion fin)
    _ ≤ ∑ s : S, (bucket s).ncard := Set.ncard_iUnion_le_of_fintype bucket
    _ ≤ ∑ _s : S, p^(Nat.card H).factorization p :=
      Finset.sum_le_sum fun s _ => Marked.fixed_action_count (H:=H) (α:=rep s) hp
    _ = _ := by simp [← Nat.card_eq_fintype_card, S.card_eq_multiplicity, Out]

end Erdos1160Certificate.Upper

-- Source module ExtensionSum
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem extensions_finite (H : Type) [Group H] [Finite H] (p : ℕ) [NeZero p] :
    (extensionsOf H p).Finite := by
  apply (finite_groups_of_order (Nat.card H*p)).subset
  rintro _ ⟨X,⟨π,hπ,⟨e⟩⟩,rfl⟩
  obtain ⟨α,A,rfl,_⟩ := exists_marked X π e hπ
  exact ⟨A.grp,(by simpa [Nat.card_prod] using (Nat.card_congr A.coords).symm),rfl⟩

/-- Sum over the eligible kernel types without assuming disjointness of the
resulting extension families. -/
theorem cover_by_kernels {ι : Type*} [Fintype ι] (family : ι → FiniteGrp.{0})
    (p : ℕ) (hp : p.Prime) (S : Set IsoClass)
    (hcover : S ⊆ ⋃ i, extensionsOf (family i) p) :
    S.ncard ≤ ∑ i, p^((Nat.card (MulAut (family i) ⧸ LiftAction.inner (family i))).factorization p) *
      p^((Nat.card (family i)).factorization p) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact (Set.ncard_le_ncard hcover (Set.finite_iUnion (fun i => extensions_finite (family i) p))).trans
    ((Set.ncard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum (fun i _ => cyclic_extension_upper (family i) p hp)))

end Erdos1160Certificate.Upper

-- Source module SolvableRepresentatives
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- The exact set counted on the left of the odd-order comparison. -/
def solvableClasses (h : ℕ) : Set IsoClass :=
  classOf '' {G : FiniteGrp.{0} | Nat.card G = h ∧ Group.IsSolvable G}

theorem finite_solvableClasses (h : ℕ) : (solvableClasses h).Finite := by
  apply (finite_groups_of_order h).subset
  rintro q ⟨G,⟨hc,_⟩,rfl⟩
  exact ⟨G,hc,rfl⟩

instance instFiniteSolvableClasses (h : ℕ) : Finite (solvableClasses h) :=
  (finite_solvableClasses h).to_subtype

/-- One actual finite group for each solvable isomorphism class of order h. -/
noncomputable def solvableRep {h : ℕ} (q : solvableClasses h) : FiniteGrp.{0} :=
  q.property.choose

theorem solvableRep_spec {h : ℕ} (q : solvableClasses h) :
    (Nat.card (solvableRep q) = h ∧ Group.IsSolvable (solvableRep q)) ∧
      classOf (solvableRep q) = q.val := q.property.choose_spec

theorem class_eq_iff {J L : FiniteGrp.{0}} :
    classOf J = classOf L ↔ Nonempty (J ≃* L) := by
  constructor
  · intro h
    obtain ⟨e⟩ := (Quotient.exact h : Nonempty (J ≅ L))
    exact mulEquiv_of_finiteGrp_iso e
  · rintro ⟨e⟩
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv e)

theorem replace_kernel {P : Type} [Group P] (X J : FiniteGrp.{0}) (π : X →* P) :
    classOf J = classOf (FiniteGrp.of π.ker) ↔ Nonempty (J ≃* π.ker) :=
  class_eq_iff (J:=J) (L:=FiniteGrp.of π.ker)

theorem kernel_card_mul {p : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π) :
    Nat.card π.ker * p = Nat.card X := by
  have e : π.range ≃ Multiplicative (ZMod p) := Equiv.ofBijective (fun z => z.val)
    ⟨Subtype.val_injective, fun y => ⟨⟨y, hsurj y⟩, rfl⟩⟩
  have he : Nat.card π.range = p :=
    (Nat.card_congr e).trans (Nat.card_zmod p)
  simpa only [Subgroup.index_ker, he] using π.ker.card_mul_index

/-- Sends a group with a prime cyclic quotient to the correct finite union
bucket, without fixing an enumeration or presentation of the kernel. -/
theorem mem_extension_union {p h : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π)
    (hcard : Nat.card π.ker = h) (hsol : Group.IsSolvable π.ker) :
    classOf X ∈ ⋃ q : solvableClasses h, extensionsOf (solvableRep q) p := by
  let Y := FiniteGrp.of π.ker
  let q : solvableClasses h := ⟨classOf Y, Y, ⟨hcard,hsol⟩, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨q, X, ⟨π, hsurj, ?_⟩, rfl⟩
  exact (replace_kernel X (solvableRep q) π).mp (solvableRep_spec q).2

end Erdos1160Certificate.Upper

-- Source module SolvableRecurrence
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- One step of the recurrence, prior to substituting an estimate on outer
automorphisms. Kernel isomorphism types are counted only once per prime. -/
theorem recurrence_from_cover (n : ℕ) (cost : ℕ → ℕ)
    (cover : solvableClasses n ⊆ ⋃ (p : n.primeFactors), ⋃ j : solvableClasses (n/p.val),
      extensionsOf (solvableRep j) p.val)
    (bound : ∀ p : n.primeFactors, ∀ j : solvableClasses (n/p.val),
      p.val^((Nat.card (MulAut (solvableRep j) ⧸ LiftAction.inner (solvableRep j))).factorization p.val) *
      p.val^((Nat.card (solvableRep j)).factorization p.val) ≤ cost p.val) :
    (solvableClasses n).ncard ≤
      ∑ p : n.primeFactors, (solvableClasses (n/p.val)).ncard * cost p.val := by
  classical
  let slice (p : n.primeFactors) :=
    ⋃ j : solvableClasses (n/p.val), extensionsOf (solvableRep j) p.val
  have finiteSlice (p : n.primeFactors) : (slice p).Finite := by
    let _ : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
    exact Set.finite_iUnion fun j => extensions_finite (solvableRep j) p.val
  have sliceBound (p : n.primeFactors) :
      (slice p).ncard ≤ (solvableClasses (n/p.val)).ncard * cost p.val := by
    let _ := Fintype.ofFinite (solvableClasses (n/p.val))
    have h := cover_by_kernels (fun j : solvableClasses (n/p.val) => solvableRep j) p.val
        (Nat.prime_of_mem_primeFactors p.property) (slice p) (fun _ h => h)
    apply h.trans
    calc
      _ ≤ ∑ _j : solvableClasses (n/p.val), cost p.val := Finset.sum_le_sum fun j _ => bound p j
      _ = _ := by simp [←Nat.card_eq_fintype_card]
  exact (Set.ncard_le_ncard cover (Set.finite_iUnion finiteSlice)).trans
    ((Set.ncard_iUnion_le_of_fintype slice).trans (Finset.sum_le_sum fun p _ => sliceBound p))

end Erdos1160Certificate.Upper

-- Source module SolvablePrimeQuotient
namespace Erdos1160Certificate.Upper

/-- A maximal proper subgroup of a finite abelian group has prime cyclic quotient. -/
theorem abelian_prime_quotient (A : Type*) [CommGroup A] [Finite A] [Nontrivial A] :
    ∃ p : ℕ, p.Prime ∧ ∃ π : A →* Multiplicative (ZMod p), Function.Surjective π := by
  classical
  obtain ⟨N,hN,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup A)).resolve_left bot_ne_top
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let : Nontrivial (A ⧸ N) :=
    not_subsingleton_iff_nontrivial.mp fun h => hN.1 (QuotientGroup.subgroup_eq_top_of_subsingleton N h)
  let : IsSimpleGroup (A ⧸ N) := {
    eq_bot_or_eq_top_of_normal := by
      intro S _
      have hle : N ≤ S.comap q := QuotientGroup.le_comap_mk' N S
      by_cases h : S.comap q = N
      · left
        apply Subgroup.comap_injective hq
        simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk', q] using h
      · right
        apply Subgroup.comap_injective hq
        simpa only [Subgroup.comap_top] using (hN.ne_iff_eq_top hle).mp h }
  let p := Nat.card (A ⧸ N)
  have hp : p.Prime := IsSimpleGroup.prime_card
  let e := (zmodCyclicMulEquiv (G := A ⧸ N) inferInstance).symm
  exact ⟨p, hp, e.toMonoidHom.comp q, e.surjective.comp hq⟩

/-- A nontrivial finite solvable group admits a cyclic quotient of prime order dividing its order. -/
theorem solvable_prime_quotient (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧
      ∃ π : G →* Multiplicative (ZMod p), Function.Surjective π := by
  classical
  let ab : G →* Abelianization G := Abelianization.of
  have hab : Function.Surjective ab := QuotientGroup.mk'_surjective (commutator G)
  let : Finite (Abelianization G) := Finite.of_surjective ab hab
  let : Nontrivial (Abelianization G) :=
    not_subsingleton_iff_nontrivial.mp fun h =>
      (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
        (QuotientGroup.subgroup_eq_top_of_subsingleton (commutator G) h)
  obtain ⟨p,hp,ψ,hψ⟩ := abelian_prime_quotient (Abelianization G)
  let π := ψ.comp ab
  have hπ : Function.Surjective π := hψ.comp hab
  have hd := Subgroup.card_dvd_of_surjective π hπ
  let : NeZero p := ⟨hp.ne_zero⟩
  change Nat.card (ZMod p) ∣ Nat.card G at hd
  rw [Nat.card_eq_fintype_card, ZMod.card] at hd
  exact ⟨p,hp,hd,π,hπ⟩

end Erdos1160Certificate.Upper

-- Source module PrimeStep
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem all_prime_kernels_cover (n : ℕ) (hn : 1<n) :
    solvableClasses n ⊆ ⋃ (p : n.primeFactors), ⋃ j : solvableClasses (n/p.val),
      extensionsOf (solvableRep j) p.val := by
  rintro _ ⟨X,⟨hX,hsol⟩,rfl⟩
  let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (hX.symm ▸ hn)
  let _ : Group.IsSolvable X := hsol
  obtain ⟨p,hp,hdiv,π,hπ⟩ := solvable_prime_quotient X
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hX ▸ hdiv,by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨p,hmem⟩,?_⟩
  apply mem_extension_union X π hπ _ inferInstance
  have he : Nat.card π.ker*p = n := (kernel_card_mul X π hπ).trans hX
  change Nat.card π.ker = n / p
  rw [←he,Nat.mul_div_cancel _ hp.pos]

theorem prime_step (n : ℕ) (hn : 1<n) (cost : ℕ → ℕ)
    (bound : ∀ p : n.primeFactors, ∀ j : solvableClasses (n/p.val),
      p.val^((Nat.card (MulAut (solvableRep j) ⧸ LiftAction.inner (solvableRep j))).factorization p.val) *
      p.val^((Nat.card (solvableRep j)).factorization p.val) ≤ cost p.val) :
    (solvableClasses n).ncard ≤
      ∑ p : n.primeFactors, (solvableClasses (n/p.val)).ncard * cost p.val :=
  recurrence_from_cover n cost (all_prime_kernels_cover n hn) bound

end Erdos1160Certificate.Upper

-- Source module NumericalStep
namespace Erdos1160Certificate.Upper

def liftExponent (h p : ℕ) : ℕ :=
  (∑ q : h.primeFactors, localVal p q.val (h.factorization q.val)) + h.factorization p

theorem numerical_step (n : ℕ) (hn : 1<n) :
    (solvableClasses n).ncard ≤ ∑ p : n.primeFactors,
      (solvableClasses (n/p.val)).ncard * p.val^(liftExponent (n/p.val) p.val) := by
  apply prime_step n hn (fun p => p^(liftExponent (n/p) p))
  intro p j
  let h := n/p.val
  let H := solvableRep j
  have hcard : Nat.card H = h := (solvableRep_spec j).1.1
  let _ : Group.IsSolvable H := (solvableRep_spec j).1.2
  have estimate := outer_valuation H p.val
  rw [←pow_add]
  apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors p.property).pos
  change _ ≤ liftExponent h p.val
  rw [←hcard]
  exact Nat.add_le_add_right estimate _

end Erdos1160Certificate.Upper

-- Source module FactorOrderings
namespace Erdos1160Certificate.Upper

/-- Number of ordered strings with exactly the prime multiplicities of n. -/
def factorOrderings (n : ℕ) : ℕ := Nat.multinomial n.primeFactors n.factorization

private theorem weighted_predecessor (s : Finset ℕ) (p : ℕ) (hp : p ∈ s)
    (f g : ℕ → ℕ) (hpv : f p = g p + 1)
    (heq : ∀ q ∈ s.erase p, f q = g q) :
    (∑ q ∈ s, f q) * Nat.multinomial s g = f p * Nat.multinomial s f := by
  let e := s.erase p
  let t := ∑ q ∈ e, g q
  let k := g p
  let M := Nat.multinomial e g
  have hs : insert p e = s := Finset.insert_erase hp
  have hep : p ∉ e := Finset.notMem_erase p s
  have hf : (∑ q ∈ e, f q) = t := Finset.sum_congr rfl heq
  have hm : Nat.multinomial e f = M := Nat.multinomial_congr heq
  have fg : (∑ q ∈ s, f q) = k+t+1 := by
    rw [←hs, Finset.sum_insert hep, hpv, hf]
    dsimp only [k]
    omega
  have pred : Nat.multinomial s g = (k+t).choose k * M := by
    rw [←hs,Nat.multinomial_insert hep]
  have curr : Nat.multinomial s f = (k+t+1).choose (k+1) * M := by
    rw [←hs,Nat.multinomial_insert hep,hpv,hf,hm]
    dsimp only [k]
    rw [show g p+1+t = g p+t+1 by omega]
  rw [fg,pred,curr,hpv]
  dsimp only [k]
  rw [←Nat.mul_assoc, Nat.add_one_mul_choose_eq]
  ac_rfl

theorem weighted_factorOrderings_pred {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (∑ q ∈ n.primeFactors, n.factorization q) * factorOrderings (n/p) =
      n.factorization p * factorOrderings n := by
  obtain ⟨hprime,hdiv,hn⟩ := Nat.mem_primeFactors.mp hp
  have first : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv) hprime.pos
  have hs : (n/p).factorization.support ⊆ n.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdiv) hn
  have hd : n.factorization = (n/p).factorization + Finsupp.single p 1 := by
    calc
      n.factorization = ((n/p)*p).factorization := by rw [Nat.div_mul_cancel hdiv]
      _ = _ := by rw [Nat.factorization_mul first.ne' hprime.ne_zero,hprime.factorization]
  change _ * (n/p).factorization.multinomial = _
  rw [Finsupp.multinomial_eq_of_support_subset hs]
  apply weighted_predecessor _ _ hp
  · simp [hd]
  · intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    simp [hd, hqp]

theorem sum_factorOrderings_pred {n : ℕ} (hn : 1 < n) :
    (∑ p ∈ n.primeFactors, factorOrderings (n / p)) = factorOrderings n := by
  let s := ∑ p ∈ n.primeFactors, n.factorization p
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hn
  have hpos : 0 < s := by
    have h1 : p ∈ n.factorization.support := hp
    have h2 := Finsupp.mem_support_iff.mp h1
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero h2) (Finset.single_le_sum (fun q _ => Nat.zero_le (n.factorization q)) hp)
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [Finset.mul_sum]
  calc
    _ = ∑ p ∈ n.primeFactors, n.factorization p * factorOrderings n :=
      Finset.sum_congr rfl fun p hp => weighted_factorOrderings_pred hp
    _ = _ := (Finset.sum_mul ..).symm

end Erdos1160Certificate.Upper

-- Source module SolvableUnit
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem solvable_one_le : (solvableClasses 1).ncard ≤ 1 := by
  classical
  let T := FiniteGrp.of (Multiplicative (ZMod 1))
  let _ : Subsingleton T := (inferInstance : Subsingleton (Multiplicative (ZMod 1)))
  have cover : solvableClasses 1 ⊆ {classOf T} := by
    rintro _ ⟨X,⟨hc,_⟩,rfl⟩
    have _ : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp hc.le
    let e : X ≃* T :=
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => (one_mul _).symm }
    exact class_eq_iff.mpr ⟨e⟩
  simpa using Set.ncard_le_ncard cover (Set.finite_singleton _)

end Erdos1160Certificate.Upper

-- Source module IterateUpper
namespace Erdos1160Certificate.Upper

/-- Separate the number of prime orderings from the weight of their extensions. -/
theorem iterate_upper (W : ℕ → ℕ) (hw : 1 ≤ W 1)
    (hstep : ∀ n p : ℕ, p ∈ n.primeFactors →
      W (n/p) * p^(liftExponent (n/p) p) ≤ W n)
    (n : ℕ) (hn : 0<n) : (solvableClasses n).ncard ≤ factorOrderings n * W n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases eq : n=1
    · subst n
      simpa [factorOrderings,Nat.multinomial] using solvable_one_le.trans hw
    · have h1 : 1<n := by omega
      apply (numerical_step n h1).trans
      calc
        _ ≤ ∑ p : n.primeFactors, factorOrderings (n/p.val)*W n := by
          apply Finset.sum_le_sum
          intro p _
          have hdiv := Nat.dvd_of_mem_primeFactors p.property
          have hp := Nat.prime_of_mem_primeFactors p.property
          have hsmall := Nat.div_lt_self hn hp.one_lt
          have hpos := Nat.div_pos (Nat.le_of_dvd hn hdiv) hp.pos
          exact (Nat.mul_le_mul_right _ (ih _ hsmall hpos)).trans
            (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hstep _ _ p.property))
        _ = factorOrderings n * W n := by
          rw [←Finset.sum_mul]
          congr 1
          calc
            _ = ∑ p ∈ n.primeFactors, factorOrderings (n/p) := Finset.sum_coe_sort n.primeFactors (fun p => factorOrderings (n/p))
            _ = _ := sum_factorOrderings_pred h1

end Erdos1160Certificate.Upper

-- Source module FactorWeights
namespace Erdos1160Certificate.Upper

open Finset

def cubicMass (a : ℕ) := (a^3-a)/6

def crossMass (n p q : ℕ) := ∑ i ∈ range (n.factorization q), (q^(i+1)-1).factorization p

def crossTotal (n q : ℕ) := ∑ t ∈ n.primeFactors.erase q, crossMass n q t

def primeWeight (n q : ℕ) := cubicMass (n.factorization q) + n.factorization q * crossTotal n q

def factorWeights (n : ℕ) := ∏ q ∈ n.primeFactors, q^(primeWeight n q)

theorem cubic_step (a : ℕ) : cubicMass a + a*(a-1)/2 + a ≤ cubicMass (a+1) := by
  have hpoly : (a+1)^3-(a+1) = (a^3-a) + 3*(a*(a-1)) + 6*a := by
    cases a with
    | zero => decide
    | succ k =>
      have h1 : k+1 ≤ (k+1)^3 := by nlinarith only [Nat.zero_le (k^2), Nat.zero_le (k^3)]
      have h2 : k+1+1 ≤ (k+1+1)^3 := by nlinarith only [Nat.zero_le (k^2), Nat.zero_le (k^3)]
      have h3 := Nat.sub_add_cancel h1
      have h4 := Nat.sub_add_cancel h2
      simp only [Nat.add_sub_cancel]
      nlinarith only [h3,h4]
  unfold cubicMass
  apply (Nat.le_div_iff_mul_le (by decide : 0<6)).2
  rw [hpoly]
  have h1 := Nat.div_mul_le_self (a^3-a) 6
  have h2 := Nat.div_mul_le_self (a*(a-1)) 2
  omega

theorem cubic_mono : Monotone cubicMass :=
  monotone_nat_of_le_succ fun n => by have := cubic_step n; omega

theorem cross_mono {h n : ℕ} (hd : h ∣ n) (hn : n ≠ 0) (hh : h ≠ 0) (p q : ℕ) :
    crossMass h p q ≤ crossMass n p q := by
  apply sum_le_sum_of_subset (range_mono ?_)
  exact (Nat.factorization_le_iff_dvd hh hn).2 hd q

theorem crossTotal_mono {h n : ℕ} (hd : h ∣ n) (hn : n ≠ 0) (hh : h ≠ 0) (p : ℕ) :
    crossTotal h p ≤ crossTotal n p :=
  (sum_le_sum fun q _ => cross_mono hd hn hh p q).trans
    (sum_le_sum_of_subset (erase_subset_erase p (Nat.primeFactors_mono hd hn)))

theorem primeWeight_mono {h n : ℕ} (hd : h ∣ n) (hn : n ≠ 0) (hh : h ≠ 0) (p : ℕ) :
    primeWeight h p ≤ primeWeight n p :=
  let le := (Nat.factorization_le_iff_dvd hh hn).2 hd p
  Nat.add_le_add (cubic_mono le) (Nat.mul_le_mul le (crossTotal_mono hd hn hh p))

theorem liftExponent_le (h p : ℕ) :
    liftExponent h p ≤ crossTotal h p +
      h.factorization p * (h.factorization p - 1) / 2 + h.factorization p := by
  unfold liftExponent crossTotal
  rw [sum_coe_sort h.primeFactors (fun q => localVal p q (h.factorization q))]
  apply Nat.add_le_add_right
  by_cases hp : p ∈ h.primeFactors
  · rw [← sum_erase_add _ _ hp, localVal, if_pos rfl]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro q hq
    simp [localVal,crossMass,(ne_of_mem_erase hq).symm]
  · rw [Finset.erase_eq_of_notMem hp]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro q hq
    have hn : p ≠ q := fun h => hp (h ▸ hq)
    simp [localVal,crossMass,hn]

theorem weight_gain (h p : ℕ) (hh : h ≠ 0) (hp : p.Prime) :
    primeWeight h p + liftExponent h p ≤ primeWeight (h*p) p := by
  have hgrow : (h*p).factorization p = h.factorization p + 1 := by
    simp [Nat.factorization_mul hh hp.ne_zero, hp.factorization_self]
  have hcross := crossTotal_mono (dvd_mul_right h p) (mul_ne_zero hh hp.ne_zero) hh p
  have hc := cubic_step (h.factorization p)
  have he := liftExponent_le h p
  unfold primeWeight
  rw [hgrow,Nat.add_mul,Nat.one_mul]
  have hmul := Nat.mul_le_mul_left (h.factorization p) hcross
  omega

theorem factorWeights_mul_prime (h p : ℕ) (hh : h ≠ 0) (hp : p.Prime) :
    factorWeights h * p^(liftExponent h p) ≤ factorWeights (h*p) := by
  let T := (h*p).primeFactors
  have hn := mul_ne_zero hh hp.ne_zero
  have hsub : h.primeFactors ⊆ T := Nat.primeFactors_mono (dvd_mul_right h p) hn
  have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_left _ _, hn⟩
  have hex : factorWeights h = ∏ q ∈ T, q^(primeWeight h q) := by
    apply Finset.prod_subset hsub
    intro q hq hx
    have prime := Nat.prime_of_mem_primeFactors hq
    have hzero : h.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun H => hx (Nat.mem_primeFactors.mpr ⟨prime,H,hh⟩))
    simp [primeWeight,cubicMass,hzero]
  rw [hex, ← Finset.prod_erase_mul T _ hpT, Nat.mul_assoc, ← pow_add]
  change _ ≤ ∏ q ∈ T, q^(primeWeight (h*p) q)
  rw [← Finset.prod_erase_mul T (fun q => q^(primeWeight (h*p) q)) hpT]
  apply Nat.mul_le_mul
  · apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos
      (primeWeight_mono (dvd_mul_right h p) hn hh q)
  · exact Nat.pow_le_pow_right hp.pos (weight_gain h p hh hp)

theorem factorWeights_div_step {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    factorWeights (n/p) * p^(liftExponent (n/p) p) ≤ factorWeights n := by
  have hm := Nat.mem_primeFactors.mp hp
  simpa only [Nat.div_mul_cancel hm.2.1] using factorWeights_mul_prime (n/p) p
    ((Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm.2.1) hm.1.pos).ne') hm.1

end Erdos1160Certificate.Upper

-- Source module SolvableProductBound
namespace Erdos1160Certificate.Upper

/-- The general upper bound appearing in the first hypothesis of the
reduction, before its catalogue and central-quotient refinements. -/
theorem explicit_product_bound (n : ℕ) (hn : n≠0) :
    (solvableClasses n).ncard ≤ factorOrderings n * factorWeights n := by
  apply iterate_upper factorWeights _ _ n (Nat.pos_of_ne_zero hn)
  · simp [factorWeights]
  · intro k p hp
    exact factorWeights_div_step (Nat.mem_primeFactors.mp hp).2.2 hp

end Erdos1160Certificate.Upper

-- Source module LargeAssembly
namespace Erdos1160Certificate.Upper
open OfficialCount

def squareExponent (m : ℕ) : ℕ :=
  (Finset.range (m+1)).sup fun d => (m-d)*(d*(d+1)/2-(m-d))-d^2

def budgetScale : ℕ := 6*158496^2

def scaledBudget (m : ℕ) := 10^10*m^3 + budgetScale*(2*m)

noncomputable def realBudget (m : ℕ) : ℝ := (m:ℝ)^3/(6*((158496:ℝ)/100000)^2) + 2*m

theorem lower_logb_three : (158496:ℝ)/100000 ≤ Real.logb 2 3 := by
  have h : (2:ℝ)^158496 < (3:ℝ)^100000 := by exact_mod_cast logThreeInput
  have hl := Real.logb_lt_logb (b:=2) (by norm_num) (pow_pos (by norm_num) _) h
  rw [Real.logb_pow,Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
  norm_num at hl
  linarith only [hl]

theorem logbBudget_le_real (m : ℕ) :
    (m:ℝ)^3/(6*(Real.logb 2 3)^2) + 2*m ≤ realBudget m := by
  unfold realBudget
  apply add_le_add_left
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr
  exact lower_logb_three

end Erdos1160Certificate.Upper

-- Source module OrderingBudget
namespace Erdos1160Certificate.Upper

theorem divisor_square_charge {n p : ℕ} (hp : 2≤p) (hd : p∣n) :
    (n/p)^2 ≤ n^2/(p-1)-n^2/p := by
  obtain ⟨t,rfl⟩ := hd
  have pos : 0<p := by omega
  have sq : (p*t)^2/p = p*t^2 := by
    rw [mul_pow, pow_two p, Nat.mul_assoc, Nat.mul_div_cancel_left _ pos]
  rw [Nat.mul_div_cancel_left _ pos,sq]
  suffices ht : t^2+p*t^2 ≤ (p*t)^2/(p-1) by omega
  apply (Nat.le_div_iff_mul_le (by omega : 0<p-1)).mpr
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp only [Nat.add_one_sub_one]
  nlinarith only [Nat.zero_le (t^2)]

theorem telescoping_charge (c k : ℕ) :
    ∑ p ∈ Finset.Ico 2 (k+2), (c/(p-1)-c/p) = c - c/(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega, Finset.sum_Ico_succ_top (by omega : 2≤k+2), ih]

    rw [show k+2-1=k+1 by omega]
    change c-c/(k+1)+(c/(k+1)-c/(k+2))=c-c/(k+2)
    have h1 := Nat.div_le_self c (k+1)
    have h2 : c/(k+2) ≤ c/(k+1) := Nat.div_le_div_left (by omega) (by omega)
    omega

theorem factorOrderings_le_square (n : ℕ) (hn : 0<n) : factorOrderings n ≤ n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n=1
    · subst n; simp [factorOrderings,Nat.multinomial]
    have h1 : 1<n := by omega
    rw [← sum_factorOrderings_pred h1]
    calc
      _ ≤ ∑ p ∈ n.primeFactors, (n^2/(p-1)-n^2/p) := by
        apply Finset.sum_le_sum
        intro p h
        obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
        exact (ih _ (Nat.div_lt_self hn hp.one_lt) (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)).trans
          (divisor_square_charge hp.two_le hd)
      _ ≤ ∑ p ∈ Finset.Ico 2 (n+2), (n^2/(p-1)-n^2/p) := by
        apply Finset.sum_le_sum_of_subset
        intro p h
        obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
        exact Finset.mem_Ico.mpr ⟨hp.two_le,by have := Nat.le_of_dvd hn hd; omega⟩
      _ ≤ n^2 := by rw [telescoping_charge]; exact Nat.sub_le _ _

end Erdos1160Certificate.Upper

-- Source module CubicEnvelope
namespace Erdos1160Certificate.Envelope

def cross {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j then x i * x j else 0

theorem square_decomp {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i)^2 = (∑ i ∈ s, (x i)^2) + 2 * cross s x := by
  classical
  have sym :
      (∑ i ∈ s, ∑ j ∈ s, if j < i then x j * x i else 0) = cross s x := Finset.sum_comm
  have term (i j : ι) : x i*x j =
      (if i=j then x i^2 else 0)+(if i < j then x i*x j else 0)+(if j < i then x j*x i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h,pow_two]
    · simp [h,h.ne',h.not_gt,mul_comm]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, x i*x j := by rw [pow_two,Finset.sum_mul_sum]
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i=j then x i^2 else 0)+(if i < j then x i*x j else 0)+(if j < i then x j*x i else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => term i j
    _ = _ := by
      simp only [Finset.sum_add_distrib,sym]
      have diag : (∑ i ∈ s, ∑ j ∈ s, if i=j then x i^2 else 0) = ∑ i ∈ s, x i^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      rw [diag]
      unfold cross
      ring

theorem cross_nonneg {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s, 0 ≤ x i) : 0 ≤ cross s x := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  split <;> first | exact mul_nonneg (hx i hi) (hx j hj) | exact le_rfl

/-- This choice of coefficient admits a simple rational lower bound:
log₂(3) ≤ 8/5 since 3^5 ≤ 2^8. -/
noncomputable def cubicConstant : ℝ := 1/(6*(Real.logb 2 3)^2)

theorem constant_lower : (1/16 : ℝ) ≤ cubicConstant := by
  have lpos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(3:ℝ)^5) (by norm_num)
    (y:=(2:ℝ)^8) (by norm_num)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  unfold cubicConstant
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg ((8:ℝ)/5 - Real.logb 2 3),
    mul_nonneg (show 0≤(8:ℝ)/5 - Real.logb 2 3 by linarith) (show 0≤(8:ℝ)/5 + Real.logb 2 3 by linarith)]

/-- The algebraic form allows any coefficient C and any uniform pair
cost B satisfying B ≤ 2CX. -/
theorem absorb_cross {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s, 0 ≤ x i) (C B : ℝ) (hc : 0 ≤ C)
    (hb : B ≤ 2*C*∑ i ∈ s, x i) :
    C*(∑ i ∈ s, (x i)^3) + B*cross s x ≤ C*(∑ i ∈ s, x i)^3 := by
  let X := ∑ i∈s, x i
  have hsum : ∑ i∈s, (x i)^3 ≤ X*∑ i∈s, (x i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hle : x i ≤ X := Finset.single_le_sum hx hi
    calc
      _ = x i * (x i)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hcross := mul_le_mul_of_nonneg_right hb (cross_nonneg s x hx)
  have hdiag := mul_le_mul_of_nonneg_left hsum hc
  have hd : X^2 = (∑ i∈s,(x i)^2) + 2*cross s x := square_decomp s x
  change C*_ + B*_ ≤ C*X^3
  change B*cross s x ≤ 2*C*X*cross s x at hcross
  calc
    _ ≤ C*(X*∑ i∈s,(x i)^2) + 2*C*X*cross s x := add_le_add hdiag hcross
    _ = C*X*((∑ i∈s,(x i)^2)+2*cross s x) := by ring
    _ = C*X^3 := by rw [←hd]; ring

theorem solvable_cubic_envelope {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s, 0 ≤ x i) (hX : 12 ≤ ∑ i∈s, x i) :
    cubicConstant*(∑ i∈s, (x i)^3) + (3/2:ℝ)*cross s x ≤ cubicConstant*(∑ i∈s, x i)^3 := by
  have hC := constant_lower
  apply absorb_cross s x hx _ _ (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0≤∑ i∈s,x i by linarith)]

end Erdos1160Certificate.Envelope

-- Source module LargeProduct
namespace Erdos1160Certificate.Upper
open Envelope

theorem log_order_cost {n : ℕ} (hn : 0<n) :
    Real.logb 2 (factorOrderings n) ≤ 2*Real.logb 2 n := by
  have hm : 0 < factorOrderings n := Nat.multinomial_pos _ _
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (show (0:ℝ)<factorOrderings n by exact_mod_cast hm)
    (show (factorOrderings n:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast factorOrderings_le_square n hn)
  simpa [Real.logb_pow] using h

theorem weights_pos (n : ℕ) : 0<factorWeights n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem dyadic_log_bounds {n m : ℕ} (hm : 13 ≤ m) (lo : 2^(m-1)<n) (hi : n<2^m) :
    12 ≤ Real.logb 2 n ∧ Real.logb 2 n ≤ m := by
  have hN : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt lo
  have h12 : (2:ℝ)^12 ≤ n := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 12≤ m-1)).trans lo.le
  have lo' := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity : 0<(2:ℝ)^12) h12
  have hi' := Real.logb_le_logb_of_le (b:=2) (by norm_num) hN (show (n:ℝ)≤(2:ℝ)^m by exact_mod_cast hi.le)
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,Nat.cast_ofNat] using And.intro lo' hi'

end Erdos1160Certificate.Upper

-- Source module UnboundedBudget
namespace Erdos1160Certificate.Upper

private theorem poly_budget (t i : ℕ) (hi : i<3) :
    let k:=t+100
    let d:=2*k
    let r:=k+i
    let m:=3*k+i
    10^10*m^3 + (6*158496^2)*(2*m + d^2 + r^2) ≤
      (6*158496^2)*r*(k*(2*k+1)) := by
  interval_cases i <;> dsimp only <;> ring_nf <;> omega

theorem unbounded_scaledBudget {m : ℕ} (hm : 300≤ m) :
    scaledBudget m ≤ budgetScale*squareExponent m := by
  let t:=m/3-100
  let k:=t+100
  let i:=m%3
  let d:=2*k
  let r:=k+i
  have hi : i<3 := Nat.mod_lt _ (by decide)
  have he : m=3*k+i := by dsimp [k,t,i]; omega
  have dm : d+r=m := by dsimp [d,r]; omega
  have h := poly_budget t i hi
  change 10^10*(3*k+i)^3 + (6*158496^2)*(2*(3*k+i)+d^2+r^2) ≤
    (6*158496^2)*r*(k*(2*k+1)) at h
  rw [←he] at h
  have half : d*(d+1)/2=k*(2*k+1) := by
    dsimp only [d]
    rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [←half, Nat.mul_assoc (6*158496^2) r] at h
  have hd : d ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
  have e := Finset.le_sup (f:=fun j => (m-j)*(j*(j+1)/2-(m-j))-j^2) hd
  have hr : m-d=r := by omega
  rw [hr, Nat.mul_sub, Nat.sub_sub, ←Nat.pow_two r] at e
  change _ ≤ squareExponent m at e
  change 10^10*m^3+(6*158496^2)*(2*m) ≤ (6*158496^2)*squareExponent m
  apply le_trans _ (Nat.mul_le_mul_left _ e)
  generalize d^2=D2 at *
  generalize r^2=R2 at *
  generalize r*(d*(d+1)/2)=T at *
  omega

end Erdos1160Certificate.Upper

-- Source module CrossMassLTE
namespace Erdos1160Certificate.Upper
open Finset

private theorem cross_dvd_iff {p q : ℕ} [NeZero p] (hq : 0<q) (hc : q.Coprime p) (j : ℕ) :
    p ∣ q^j-1 ↔ orderOf (ZMod.unitOfCoprime q hc) ∣ j := by
  rw [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime, Units.val_one]
  rw [←ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow j q hq),
    Nat.cast_pow,Nat.cast_one,sub_eq_zero]

/-- The cross-prime valuation in the GL order admits an exact formula at
multiples of the multiplicative order; LTE supplies the factorial correction. -/
theorem cross_sum_formula {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : 1<q)
    (hc : q.Coprime p) (a : ℕ) :
    let f := orderOf (ZMod.unitOfCoprime q hc)
    (∑ j ∈ range a, (q^(j+1)-1).factorization p) =
      (a/f) * (q^f-1).factorization p + (a/f).factorial.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := orderOf (ZMod.unitOfCoprime q hc)
  have hf : 0<f := orderOf_pos _
  have hq0 : 0<q := by omega
  have ht (j) : p ∣ q^j-1 ↔ f ∣ j := cross_dvd_iff hq0 hc j
  have hbase := (ht f).mpr (dvd_refl f)
  have hx : ¬p∣q^f := fun hd => (hp.coprime_iff_not_dvd.mp hc.symm) (hp.dvd_of_dvd_pow hd)
  change _ = (a/f) * (q^f-1).factorization p + (a/f).factorial.factorization p
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih]
    by_cases hdiv : f ∣ a+1
    · let t := (a+1)/f
      have he : f*t = a+1 := Nat.mul_div_cancel' hdiv
      have tn : t≠0 := fun e => by simp [e] at he
      have factor : (q^(a+1)-1).factorization p = (q^f-1).factorization p + t.factorization p := by
        have lte := padicValNat.pow_sub_pow (x:=q^f) (y:=1) hodd
          (Nat.one_lt_pow hf.ne' hq) hbase hx tn
        simpa only [← pow_mul, he, one_pow, ← Nat.factorization_def _ hp] using lte
      have succdiv : t = a/f+1 := Nat.succ_div_of_dvd hdiv
      change _ = t * (q^f-1).factorization p + t.factorial.factorization p
      rw [factor,succdiv, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
        Finsupp.add_apply,Nat.add_mul,one_mul]
      omega
    · have zero := Nat.factorization_eq_zero_of_not_dvd ((ht _).not.mpr hdiv)
      rw [zero,Nat.add_zero,Nat.succ_div_of_not_dvd hdiv]

theorem cross_pow_bound {p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : 1<q)
    (hc : q.Coprime p) (a : ℕ) :
    p^(∑ j ∈ range a, (q^(j+1)-1).factorization p) ≤ q^a * p^(a/(p-1)) := by
  rw [cross_sum_formula hp hodd hq hc a]
  let f := orderOf (ZMod.unitOfCoprime q hc)
  have fp : 0<f := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    exact orderOf_pos _
  change p^((a/f)*(q^f-1).factorization p + (a/f).factorial.factorization p) ≤ _
  rw [pow_add, Nat.mul_comm (a/f), pow_mul]
  apply Nat.mul_le_mul
  · have qbig := Nat.one_lt_pow fp.ne' hq
    have bound : p^(q^f-1).factorization p ≤ q^f :=
      (Nat.ordProj_le p (by omega : q^f-1 ≠ 0)).trans (Nat.sub_le _ _)
    refine (Nat.pow_le_pow_left bound _).trans ?_
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self a f
  · exact Nat.pow_le_pow_right hp.pos ((Nat.factorization_factorial_le_div_pred hp _).trans
        (Nat.div_le_div_right (Nat.div_le_self a f)))

theorem crossMass_pow_le (n p q : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hq : q.Prime) (hne : p≠q) :
    p^(crossMass n p q) ≤ q^(n.factorization q) * p^(n.factorization q / (p-1)) :=
  cross_pow_bound hp hodd hq.one_lt ((Nat.coprime_primes hq hp).mpr hne.symm) _

end Erdos1160Certificate.Upper

-- Source module CrossPairLog
namespace Erdos1160Certificate.Upper

theorem cross_log_directed (n p q k : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (hq : q.Prime) (hne : p≠q) (hk : k ≤ p-1) :
    (k:ℝ) * (Real.logb 2 p * crossMass n p q) ≤
      (n.factorization q : ℝ) * ((k : ℝ)*Real.logb 2 q + Real.logb 2 p) := by
  let a := n.factorization q
  have hx := crossMass_pow_le n p q hp (hp.odd_iff.mpr hp3) hq hne
  have hn : (p:ℝ)^(crossMass n p q) ≤ (q:ℝ)^a * (p:ℝ)^(a/(p-1)) := by exact_mod_cast hx
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have qq : (0:ℝ)<q := by exact_mod_cast hq.pos
  have logp : 0 ≤ Real.logb 2 p := (Real.logb_pos (by norm_num) (by exact_mod_cast hp.one_lt)).le
  have hr := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) hn
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow] at hr
  have divBound : k * (a / (p-1)) ≤ a :=
    (Nat.mul_le_mul_right (a/(p-1)) hk).trans ((Nat.mul_comm _ _) ▸ Nat.div_mul_le_self a (p-1))
  have dR : (k:ℝ) * ((a/(p-1) : ℕ):ℝ) ≤ (a:ℝ) := by exact_mod_cast divBound
  change _ ≤ (a:ℝ) * _
  have h₁ := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ k by positivity)
  have h₂ := mul_le_mul_of_nonneg_right dR logp
  linarith only [h₁,h₂]

theorem cross_pair_log_bound (n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3≤p) (hpq : p<q) :
    Real.logb 2 p * (n.factorization p : ℝ) * crossMass n p q +
      Real.logb 2 q * (n.factorization q : ℝ) * crossMass n q p ≤
    (3/2 : ℝ) * ((n.factorization p:ℝ) * Real.logb 2 p) *
      ((n.factorization q:ℝ) * Real.logb 2 q) := by
  have hq3 : 3≤q := by omega
  have oddq := hq.odd_iff.mpr hq3
  obtain ⟨u,hu⟩ := oddq
  have hq5 : 5≤q := by omega
  have pR : (3:ℝ)≤p := by exact_mod_cast hp3
  have qR : (5:ℝ)≤q := by exact_mod_cast hq5
  have lp : (3:ℝ)/2 ≤ Real.logb 2 p := by
    have h : (2:ℝ)^3 ≤ (p:ℝ)^2 := by nlinarith
    have hh := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num) h
    simp only [Real.logb_pow] at hh
    norm_num [Real.logb_self_eq_one] at hh
    linarith
  have lq : (9:ℝ)/4 ≤ Real.logb 2 q := by
    have h : (2:ℝ)^9 ≤ (q:ℝ)^4 :=
      (by norm_num : (2:ℝ)^9 ≤ (5:ℝ)^4).trans (pow_le_pow_left₀ (by norm_num) qR _)
    have hh := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num) h
    simp only [Real.logb_pow] at hh
    norm_num [Real.logb_self_eq_one] at hh
    linarith
  let a := (n.factorization p : ℝ)
  let b := (n.factorization q : ℝ)
  let P := Real.logb 2 p
  let Q := Real.logb 2 q
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have h₁ := mul_le_mul_of_nonneg_left
    (cross_log_directed n p q 2 hp hp3 hq hpq.ne (by omega)) ha
  have h₂ := mul_le_mul_of_nonneg_left
    (cross_log_directed n q p 4 hq hq3 hp hpq.ne' (by omega)) hb
  have Ppos : 0 ≤ P := by dsimp [P]; linarith only [lp]
  have Qpos : 0 ≤ Q := by dsimp [Q]; linarith only [lq]
  have coeff : 5*Q/4 + 3*P/2 ≤ 3/2*P*Q := by
    change 3/2 ≤ P at lp
    change 9/4 ≤ Q at lq
    nlinarith only [mul_nonneg (sub_nonneg.mpr lp) Qpos, mul_nonneg Ppos (sub_nonneg.mpr lq)]
  have h₃ := mul_le_mul_of_nonneg_left coeff (mul_nonneg ha hb)
  change P*a*_ + Q*b*_ ≤ 3/2*(a*P)*(b*Q)
  change a * ((2:ℝ) * (P*_)) ≤ a * (b*(2*Q+P)) at h₁
  change b * ((4:ℝ) * (Q*_)) ≤ b * (a*(4*P+Q)) at h₂
  linarith only [h₁, h₂, h₃]

end Erdos1160Certificate.Upper

-- Source module PrimeMassLogs
namespace Erdos1160Certificate.Envelope
open Upper

theorem cubicMass_six_le (a : ℕ) : cubicMass a * 6 ≤ a^3 :=
  (Nat.div_mul_le_self _ 6).trans (Nat.sub_le _ _)

theorem same_prime_mass {p : ℕ} (hp : 3 ≤ p) (a : ℕ) :
    (cubicMass a : ℝ) * Real.logb 2 p ≤ cubicConstant * ((a:ℝ)*Real.logb 2 p)^3 := by
  have tpos : (0:ℝ) < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have lge : Real.logb 2 3 ≤ Real.logb 2 (p:ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp)
  have lp : 0 ≤ Real.logb 2 (p:ℝ) := le_trans tpos.le lge
  have coef : (1/6:ℝ) ≤ cubicConstant * (Real.logb 2 (p:ℝ))^2 := by
    unfold cubicConstant
    rw [div_mul_eq_mul_div,one_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr lge) (add_nonneg lp tpos.le)]
  have mass : (cubicMass a : ℝ)*6 ≤ (a:ℝ)^3 := by exact_mod_cast cubicMass_six_le a
  have m := mul_le_mul_of_nonneg_right mass lp
  have b := mul_le_mul_of_nonneg_right coef (show 0 ≤ (a:ℝ)^3 * Real.logb 2 (p:ℝ) by positivity)
  nlinarith only [m,b]

theorem sum_prime_mass_eq_log (n : ℕ) :
    (∑ p ∈ n.primeFactors, (n.factorization p:ℝ) * Real.logb 2 p) = Real.logb 2 n := by
  unfold Real.logb
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.sum_div]
  simp only [mul_div_assoc]

end Erdos1160Certificate.Envelope

-- Source module LogWeightDecomposition
namespace Erdos1160Certificate.Upper
open Finset

noncomputable def primeMass (n p : ℕ) : ℝ := (n.factorization p : ℝ) * Real.logb 2 p

noncomputable def diagonalCost (n p : ℕ) : ℝ :=
  (cubicMass (n.factorization p) : ℝ) * Real.logb 2 p

noncomputable def directedCost (n p q : ℕ) : ℝ :=
  primeMass n p * (crossMass n p q : ℝ)

theorem sum_erase_pairCosts {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) =
    ∑ i ∈ s, ∑ j ∈ s, if i < j then f i j + f j i else 0 := by
  have row (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s.erase i, f i j) = ∑ j ∈ s, ((if i < j then f i j else 0) +
        (if j < i then f i j else 0)) := by
    rw [← sum_erase_add s _ hi, if_neg (lt_irrefl i),add_zero,add_zero]
    apply sum_congr rfl
    intro j hj
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with lt|gt
    · simp [lt, lt.not_gt]
    · simp [gt, gt.not_gt]
  have swap : (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then f j i else 0 := sum_comm
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
      sum_congr rfl row
    _ = (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) := by simp only [sum_add_distrib]
    _ = _ := by
      rw [swap, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      split <;> simp_all

theorem single_logWeight (n p : ℕ) :
    ((primeWeight n p : ℕ) : ℝ) * Real.logb 2 p =
      diagonalCost n p + ∑ q ∈ n.primeFactors.erase p, directedCost n p q := by
  simp only [primeWeight, crossTotal, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
    diagonalCost, directedCost, primeMass, add_mul]
  rw [← Finset.mul_sum]
  ring

theorem logWeight_decomposition (n : ℕ) :
    Real.logb 2 (factorWeights n : ℝ) =
      (∑ p ∈ n.primeFactors, diagonalCost n p) +
      ∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors,
        if p < q then directedCost n p q + directedCost n q p else 0 := by
  unfold factorWeights
  push_cast
  rw [Real.logb_prod]
  · simp_rw [Real.logb_pow, single_logWeight]
    rw [sum_add_distrib,sum_erase_pairCosts]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

end Erdos1160Certificate.Upper

-- Source module AllLargeOrders
namespace Erdos1160Certificate.Upper
open Envelope Finset

theorem odd_weight_bound (n : ℕ) (ho : Odd n) (hlo : 12 ≤ Real.logb 2 n) :
    Real.logb 2 (factorWeights n) ≤ cubicConstant * (Real.logb 2 n)^3 := by
  let s := n.primeFactors
  let x := primeMass n
  have ge3 (p : ℕ) (h : p ∈ s) : 3≤p := by
    have hpr := Nat.prime_of_mem_primeFactors h
    have hdvd := Nat.dvd_of_mem_primeFactors h
    have h2 := hpr.two_le
    obtain ⟨k,hk⟩ := ho
    by_contra! neg
    have e : p=2 := by omega
    subst p
    omega
  have hx (p : ℕ) (h : p∈s) : 0 ≤ x p := by
    dsimp [x,primeMass]
    apply mul_nonneg (by positivity)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤p by have := ge3 p h; omega))
  have sumx : ∑ i∈s,x i = Real.logb 2 n := sum_prime_mass_eq_log n
  have di : ∑ i∈s,diagonalCost n i ≤ cubicConstant*(∑ i∈s,(x i)^3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => same_prime_mass (ge3 i hi) _)
  have pa : (∑ i∈s,∑ j∈s,if i<j then directedCost n i j+directedCost n j i else 0) ≤
      (3/2:ℝ)*cross s x := by
    unfold cross
    simp only [mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    by_cases hij : i<j
    · simp only [if_pos hij]
      simpa only [directedCost,x,primeMass,mul_left_comm,mul_comm,mul_assoc] using
        cross_pair_log_bound n i j (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj) (ge3 i hi) hij
    · simp [hij]
  rw [logWeight_decomposition]
  exact (add_le_add di pa).trans (sumx ▸ solvable_cubic_envelope s x hx (sumx ▸ hlo))

end Erdos1160Certificate.Upper

-- Source module AsymptoticSolvable
namespace Erdos1160Certificate.Upper
open OfficialCount Envelope
theorem realBudget_le_unbounded (m : ℕ) (hm : 300≤ m) :
    realBudget m ≤ (squareExponent m : ℝ) := by
  have hb := unbounded_scaledBudget hm
  dsimp only [scaledBudget,budgetScale] at hb
  have hh : (10:ℝ)^10 * (m:ℝ)^3 + (6*158496^2)*(2*(m:ℝ)) ≤
      (6*158496^2)*(squareExponent m : ℝ) := by exact_mod_cast hb
  unfold realBudget
  norm_num at hh ⊢
  linarith

theorem large_from_real_unbounded {m x : ℕ} (hm : 300≤ m)
    (h : (x:ℝ) ≤ (2:ℝ)^realBudget m) : x ≤ (classesOfOrder (2^m)).ncard := by
  have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (realBudget_le_unbounded m hm)
  rw [Real.rpow_natCast] at h2
  have : x ≤ 2^squareExponent m := by exact_mod_cast h.trans h2
  exact this.trans (square_sup_lower m)

theorem large_from_logb_unbounded {m x : ℕ} (hm : 300≤ m)
    (h : Real.logb 2 x ≤ (m:ℝ)^3/(6*(Real.logb 2 3)^2) + 2*m) :
    x ≤ (classesOfOrder (2^m)).ncard := by
  by_cases hx : x=0
  · simp [hx]
  have xp : (0:ℝ)<x := by exact_mod_cast Nat.pos_of_ne_zero hx
  exact large_from_real_unbounded hm ((Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) xp).mp
    (h.trans (logbBudget_le_real m)))

theorem large_solvable_from_logb_unbounded {n m : ℕ} (hn : n≠0) (hm : 300≤ m)
    (h : Real.logb 2 (factorOrderings n * factorWeights n : ℕ) ≤
      (m:ℝ)^3/(6*(Real.logb 2 3)^2) + 2*m) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard :=
  (explicit_product_bound n hn).trans (large_from_logb_unbounded hm h)

theorem from_weight_envelope_unbounded {n m : ℕ} (hm : 300≤ m) (lo : 2^(m-1)<n) (hi : n<2^m)
    (b : Real.logb 2 (factorWeights n) ≤ cubicConstant*(Real.logb 2 n)^3) :
    (solvableClasses n).ncard ≤ (OfficialCount.classesOfOrder (2^m)).ncard := by
  have hn := Nat.zero_lt_of_lt lo
  obtain ⟨hl,hm'⟩ := dyadic_log_bounds (by omega) lo hi
  apply large_solvable_from_logb_unbounded hn.ne' hm
  rw [Nat.cast_mul,Real.logb_mul (by exact_mod_cast (Nat.multinomial_pos _ _).ne' : (factorOrderings n:ℝ)≠0)
    (by exact_mod_cast (weights_pos n).ne')]
  have hc : 0≤cubicConstant := le_trans (by norm_num) constant_lower
  have hp : (Real.logb 2 n)^3 ≤ (m:ℝ)^3 := by gcongr
  have hh := mul_le_mul_of_nonneg_left hp hc
  have he : cubicConstant*(m:ℝ)^3 = (m:ℝ)^3/(6*(Real.logb 2 3)^2) := by
    simp [cubicConstant,div_eq_mul_inv,mul_comm]
  rw [←he]
  linarith [log_order_cost hn]

theorem infinite_odd_solvable_orders {n m : ℕ} (hm : 300≤ m) (ho : Odd n)
    (lo : 2^(m-1)<n) (hi : n<2^m) :
    (solvableClasses n).ncard ≤ (classesOfOrder (2^m)).ncard :=
  from_weight_envelope_unbounded hm lo hi (odd_weight_bound n ho (dyadic_log_bounds (by omega) lo hi).1)

end Erdos1160Certificate.Upper

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2.H1 := by
  intro n m hm ho lo hi
  exact Erdos1160Certificate.Upper.infinite_odd_solvable_orders hm ho lo hi
