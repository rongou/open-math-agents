import OMAStatements.S_mo_98438
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.ComputeDegree
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A degree-eleven complex plane curve with fifteen triple points. The bit certificates use kernel reduction. -/

section

namespace PlaneCurveCertificate
def monomials (n : Nat) : List (Nat × Nat) :=
  (List.range (n+1)).flatMap fun d => (List.range (d+1)).map fun i => (i, d-i)

def terms : List (Nat × Nat) :=
  ([1654038, 252231, 1140231] : List Nat).zipIdx.flatMap fun (mask, k) =>
    (monomials 5).zipIdx.filterMap fun ((i,j), h) =>
      if mask.testBit h then some (2*i + (if k == 1 then 1 else 0),
                                   2*j + (if k == 2 then 1 else 0)) else none

end PlaneCurveCertificate

end

section

/-! A multivariable lifting lemma for polynomial systems over the integers.
A circuit presents a polynomial using integer constants, variables, addition and multiplication.
The proof gives compatible solutions modulo every power of two. -/
namespace PlaneCurveLifting

inductive Expr (ι : Type) where
  | const (c : Int)
  | var (i : ι)
  | add (a b : Expr ι)
  | mul (a b : Expr ι)

def Expr.eval {ι : Type} (x : ι → Int) : Expr ι → Int
  | .const c => c
  | .var i => x i
  | .add a b => a.eval x + b.eval x
  | .mul a b => a.eval x * b.eval x

def Expr.diff {ι : Type} (d : ι → Int) : Expr ι → Expr ι
  | .const _ => .const 0
  | .var i => .const (d i)
  | .add a b => .add (a.diff d) (b.diff d)
  | .mul a b => .add (.mul (a.diff d) b) (.mul a (b.diff d))

theorem Expr.taylor {ι : Type} (x d : ι → Int) (s : Int) (f : Expr ι) :
    ∃ r : Int, f.eval (fun i => x i + s * d i) =
      f.eval x + s * (f.diff d).eval x + s*s*r := by
  induction f with
  | const c => exact ⟨0, by simp [eval, diff]⟩
  | var i => exact ⟨0, by simp [eval, diff]⟩
  | add a b ia ib =>
    obtain ⟨u, hu⟩ := ia
    obtain ⟨v, hv⟩ := ib
    exact ⟨u + v, by simp only [diff, eval, hu, hv]; grind⟩
  | mul a b ia ib =>
    obtain ⟨u, hu⟩ := ia
    obtain ⟨v, hv⟩ := ib
    let da := (a.diff d).eval x
    let db := (b.diff d).eval x
    refine ⟨a.eval x*v + b.eval x*u + da*db + s*(da*v+db*u) + s*s*u*v, ?_⟩
    simp only [diff, eval, hu, hv, da, db]
    grind

theorem Expr.congruent {ι : Type} {x y : ι → Int} {s : Int}
    (h : ∀ i, s ∣ (x i - y i)) (f : Expr ι) :
    s ∣ (f.eval x - f.eval y) := by
  classical
  let d (i : ι) := Classical.choose (h i)
  have hd (i : ι) : x i - y i = s * d i := Classical.choose_spec (h i)
  have he : (fun i => y i + s * d i) = x := funext fun i => by have := hd i; omega
  obtain ⟨r, hr⟩ := f.taylor y d s
  rw [he] at hr
  exact ⟨(f.diff d).eval y + s*r, by grind⟩

/-- All residue errors can be corrected by derivatives at the initial solution. -/
def SurjectiveModTwo {ι κ : Type} (F : κ → Expr ι) (base : ι → Int) : Prop :=
  ∀ w : κ → Int, ∃ d : ι → Int, ∀ j, (2 : Int) ∣ ((F j).diff d).eval base - w j

theorem nextLift {ι κ : Type} (F : κ → Expr ι) (base x : ι → Int) (s : Int)
    (heven : 2 ∣ s) (hx : ∀ i, (2 : Int) ∣ x i - base i)
    (hz : ∀ j, s ∣ (F j).eval x) (hsurj : SurjectiveModTwo F base) :
    ∃ y : ι → Int, (∀ i, s ∣ y i - x i) ∧
      (∀ i, (2 : Int) ∣ y i - base i) ∧ ∀ j, (2*s) ∣ (F j).eval y := by
  classical
  let residual (j : κ) := Classical.choose (hz j)
  have hr (j : κ) : (F j).eval x = s * residual j := Classical.choose_spec (hz j)
  obtain ⟨d, hd⟩ := hsurj (fun j => -residual j)
  obtain ⟨h, hh⟩ := heven
  refine ⟨fun i => x i + s*d i, fun i => ⟨d i, by grind⟩, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := hx i
    exact ⟨v + h*d i, by grind⟩
  · intro j
    obtain ⟨r, ht⟩ := (F j).taylor x d s
    obtain ⟨u, hu⟩ := ((F j).diff d).congruent hx
    obtain ⟨v, hv⟩ := hd j
    have hj := hr j
    exact ⟨u + v + h*r, by grind⟩

theorem compatibleTower {ι κ : Type} (F : κ → Expr ι) (base : ι → Int)
    (hbase : ∀ j, (2 : Int) ∣ (F j).eval base) (hsurj : SurjectiveModTwo F base) :
    ∃ a : Nat → ι → Int, a 0 = base ∧
      (∀ n j, (2 : Int)^(n+1) ∣ (F j).eval (a n)) ∧
      ∀ n i, (2 : Int)^(n+1) ∣ a (n+1) i - a n i := by
  classical
  let State (n : Nat) := {x : ι → Int //
    (∀ i, (2 : Int) ∣ x i - base i) ∧ ∀ j, (2 : Int)^(n+1) ∣ (F j).eval x}
  let first : State 0 := ⟨base, fun _ => by simp, by simpa using hbase⟩
  have advance (n : Nat) (x : State n) :
      ∃ y : State (n+1), ∀ i, (2 : Int)^(n+1) ∣ y.val i - x.val i := by
    have he : (2 : Int) ∣ (2 : Int)^(n+1) := ⟨(2 : Int)^n, by simp [Int.pow_succ, Int.mul_comm]⟩
    obtain ⟨y, hc, hb, hz⟩ := nextLift F base x.val _ he x.property.1 x.property.2 hsurj
    exact ⟨⟨y, hb, by simpa [Int.pow_succ, Int.mul_comm] using hz⟩, hc⟩
  let states : (n : Nat) → State n := fun n => Nat.rec first
    (fun k x => Classical.choose (advance k x)) n
  exact ⟨fun n => (states n).val, rfl, fun n => (states n).property.2,
    fun n => Classical.choose_spec (advance n (states n))⟩

end PlaneCurveLifting

end

section

namespace PlaneCurveLifting
namespace Expr

theorem linearZero {ι : Type} (x : ι → Int) (f : Expr ι) :
    (f.diff (fun _ => 0)).eval x = 0 := by
  induction f with
  | const _ => rfl
  | var _ => rfl
  | add a b ia ib => simp [diff, eval, ia, ib]
  | mul a b ia ib => simp [diff, eval, ia, ib]

theorem linearAdd {ι : Type} (x d e : ι → Int) (f : Expr ι) :
    (f.diff (fun i => d i+e i)).eval x = (f.diff d).eval x + (f.diff e).eval x := by
  induction f with
  | const _ => rfl
  | var _ => rfl
  | add a b ia ib => simp only [diff, eval, ia, ib]; grind
  | mul a b ia ib => simp only [diff, eval, ia, ib]; grind

theorem linearMul {ι : Type} (x d : ι → Int) (s : Int) (f : Expr ι) :
    (f.diff (fun i => s*d i)).eval x = s*(f.diff d).eval x := by
  induction f with
  | const _ => simp [diff, eval]
  | var _ => rfl
  | add a b ia ib => simp only [diff, eval, ia, ib]; grind
  | mul a b ia ib => simp only [diff, eval, ia, ib]; grind
end Expr

private def combine {ι κ : Type} (δ : κ → ι → Int) (w : κ → Int) (l : List κ) (i : ι) : Int :=
  (l.map (fun k => w k * δ k i)).sum

/-- Checking one known preimage for each binary basis vector suffices for all integer errors. -/
theorem surjective_of_basis {ι : Type} {n : Nat} (F : Fin n → Expr ι)
    (x : ι → Int) (δ : Fin n → ι → Int)
    (h : ∀ j k, (2 : Int) ∣ ((F j).diff (δ k)).eval x - (if k = j then 1 else 0)) :
    SurjectiveModTwo F x := by
  intro w
  refine ⟨combine δ w (List.finRange n), ?_⟩
  intro j
  have aux (l : List (Fin n)) : l.Nodup → (2 : Int) ∣
      ((F j).diff (combine δ w l)).eval x - (if j ∈ l then w j else 0) := by
    induction l with
    | nil =>
      intro _
      have hz : combine δ w [] = fun _ => 0 := by funext; simp [combine]
      simp [hz, Expr.linearZero]
    | cons k tail ih =>
      intro hn
      have heq : combine δ w (k::tail) = fun i => w k * δ k i + combine δ w tail i := by
        funext; simp [combine]
      rw [heq, Expr.linearAdd, Expr.linearMul]
      obtain ⟨u, hu⟩ := h j k
      obtain ⟨v, hv⟩ := ih hn.of_cons
      refine ⟨w k*u + v, ?_⟩
      by_cases hkj : k = j
      · subst k
        have hj := (List.nodup_cons.mp hn).1
        simp [hj] at hu hv ⊢
        grind
      · simp [hkj, Ne.symm hkj] at hu ⊢
        grind
  simpa using aux (List.finRange n) (List.nodup_finRange n)

/-- These mod-four tests avoid computing a symbolic derivative of the concrete system. -/
theorem surjective_of_mod_four {ι : Type} {n : Nat} (F : Fin n → Expr ι)
    (x : ι → Int) (δ : Fin n → ι → Int)
    (h : ∀ j k, (4 : Int) ∣
      (F j).eval (fun i => x i + 2 * δ k i) - (F j).eval x -
        2 * (if k = j then 1 else 0)) : SurjectiveModTwo F x := by
  apply surjective_of_basis F x δ
  intro j k
  obtain ⟨r, hr⟩ := (F j).taylor x (δ k) 2
  obtain ⟨m, hm⟩ := h j k
  exact ⟨m-r, by omega⟩

end PlaneCurveLifting

end

section

/-! The integral equations for a ternary form and a point in R[t]/(t^15+t+1).
The operators are explicit so that the same equations can be evaluated numerically or as syntax. -/
namespace PlaneCurveIncidence
open PlaneCurveLifting

structure Ops (A : Type) where
  lit : Int → A
  add : A → A → A
  mul : A → A → A

structure Preserves {A B : Type} (op : Ops A) (oq : Ops B) (f : A → B) : Prop where
  lit (n : Int) : f (op.lit n) = oq.lit n
  add (x y : A) : f (op.add x y) = oq.add (f x) (f y)
  mul (x y : A) : f (op.mul x y) = oq.mul (f x) (f y)

def sum {A : Type} (op : Ops A) (xs : List A) := xs.foldr op.add (op.lit 0)

abbrev V (A : Type) := Fin 15 → A

def scale {A : Type} (op : Ops A) (s : A) (x : V A) : V A := fun i => op.mul s (x i)

def one {A : Type} (op : Ops A) : V A := fun i => op.lit (if i.val = 0 then 1 else 0)

def pairs := (List.finRange 15).flatMap fun i => (List.finRange 15).map fun j => (i,j)

def product {A : Type} (op : Ops A) (x y : V A) : V A := fun k =>
  let pos := pairs.filter fun (i,j) => i.val+j.val == k.val
  let neg := pairs.filter fun (i,j) =>
    15 ≤ i.val+j.val && (i.val+j.val == k.val+15 || i.val+j.val+1 == k.val+15)
  let terms := fun (p : Fin 15 × Fin 15) => op.mul (x p.1) (y p.2)
  op.add (sum op (pos.map terms)) (op.mul (op.lit (-1)) (sum op (neg.map terms)))

def vp {A : Type} (op : Ops A) (x : V A) : Nat → V A
  | 0 => one op
  | n+1 => product op x (vp op x n)

def mons (degree : Nat) : List (Nat × Nat) :=
  (List.range (degree+1)).flatMap fun d => (List.range (d+1)).map fun i => (i,d-i)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

def varIndex (n : Nat) : Fin 108 := ⟨n % 108, Nat.mod_lt _ (by decide)⟩

def residual {A : Type} (op : Ops A) (z : Fin 108 → A) (r : Fin 90) : A :=
  let (a,b) := (mons 2)[r.val/15]!
  let k : Fin 15 := ⟨r.val%15, Nat.mod_lt _ (by decide)⟩
  let u : V A := fun i => z (varIndex (78+i.val))
  let v : V A := fun i => z (varIndex (93+i.val))
  let selected := (mons 11).zipIdx.filter fun ((i,j),_) => a ≤ i && b ≤ j
  sum op (selected.map fun ((i,j),h) =>
    let m := product op (vp op u (i-a)) (vp op v (j-b))
    op.mul (op.mul (z (varIndex h)) (op.lit (Int.ofNat (binom i a * binom j b)))) (m k))

def exprOps {ι : Type} : Ops (Expr ι) := ⟨.const, .add, .mul⟩

def system (r : Fin 90) : Expr (Fin 108) := residual exprOps .var r

def intOps : Ops Int := ⟨id, (·+·), (·*·)⟩

theorem map_sum {A B : Type} {op : Ops A} {oq : Ops B} {f : A → B}
    (h : Preserves op oq f) (xs : List A) :
    f (sum op xs) = sum oq (xs.map f) := by
  induction xs with
  | nil => exact h.lit 0
  | cons a l ih => simp only [sum, List.foldr_cons, List.map_cons] at ih ⊢; rw [h.add, ih]

theorem map_product {A B : Type} {op : Ops A} {oq : Ops B} {f : A → B}
    (h : Preserves op oq f) (x y : V A) (k : Fin 15) :
    f (product op x y k) = product oq (fun i => f (x i)) (fun i => f (y i)) k := by
  simp only [product, h.add, h.mul, h.lit, map_sum h, List.map_map, Function.comp_def]

theorem map_power {A B : Type} {op : Ops A} {oq : Ops B} {f : A → B}
    (h : Preserves op oq f) (x : V A) (n : Nat) : (fun i => f (vp op x n i)) =
      vp oq (fun i => f (x i)) n := by
  induction n with
  | zero => funext i; apply h.lit
  | succ n ih => funext i; simp only [vp, map_product h, ih]

theorem map_residual {A B : Type} {op : Ops A} {oq : Ops B} {f : A → B}
    (h : Preserves op oq f) (z : Fin 108 → A) (r : Fin 90) :
    f (residual op z r) = residual oq (fun i => f (z i)) r := by
  simp only [residual, map_sum h, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro p _
  obtain ⟨⟨i,j⟩,m⟩ := p
  simp only [h.mul, h.lit, map_product h, map_power h]

theorem eval_system (z : Fin 108 → Int) (r : Fin 90) :
    (system r).eval z = residual intOps z r := by
  exact map_residual (op := exprOps) (oq := intOps) (f := Expr.eval z) ⟨fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩ .var r

end PlaneCurveIncidence

end

section

namespace PlaneCurveIncidence

/-- The low bit is common to 91 evaluations. The high bits of their residues modulo four
are held in separate positions of one nonnegative integer. -/
structure Packed where
  low : Bool
  high : Nat
deriving Inhabited, Repr

def fill (b : Bool) : Nat := if b then 2^91-1 else 0

theorem test_fill (b : Bool) (s : Fin 91) : (fill b).testBit s.val = b := by
  cases b with
  | false => exact Nat.zero_testBit _
  | true => exact (Nat.testBit_two_pow_sub_one 91 s.val).trans (decide_eq_true s.isLt)

def repeatResidue (b : BitVec 2) : Packed := ⟨b.getLsbD 0, fill (b.getLsbD 1)⟩

def packedOps : Ops Packed where
  lit n := repeatResidue (BitVec.ofInt 2 n)
  add a b := ⟨a.low ^^ b.low, a.high ^^^ b.high ^^^ fill (a.low && b.low)⟩
  mul a b := ⟨a.low && b.low,
    (if a.low then b.high else 0) ^^^ (if b.low then a.high else 0)⟩

def fourOps : Ops (BitVec 2) := ⟨BitVec.ofInt 2, (·+·), (·*·)⟩

def decode (s : Fin 91) (w : Packed) : BitVec 2 :=
  BitVec.ofNat 2 (w.low.toNat + 2*(w.high.testBit s.val).toNat)

theorem decode_repeat (s : Fin 91) (b : BitVec 2) : decode s (repeatResidue b) = b := by
  simp only [decode, repeatResidue, test_fill]
  revert b
  decide

theorem decode_preserves (s : Fin 91) : Preserves packedOps fourOps (decode s) := by
  constructor
  · exact fun n => decode_repeat s _
  · intro ⟨a,x⟩ ⟨b,y⟩
    simp only [decode, packedOps, fourOps, Nat.testBit_xor, test_fill]
    cases a <;> cases b <;> cases x.testBit s.val <;> cases y.testBit s.val <;> decide
  · intro ⟨a,x⟩ ⟨b,y⟩
    cases a <;> cases b <;>
      simp only [decode, packedOps, fourOps, Bool.false_and, Bool.true_and, ite_true, ite_false,
        Bool.false_eq_true, Nat.testBit_xor, Nat.zero_testBit] <;>
      cases x.testBit s.val <;> cases y.testBit s.val <;> decide

theorem int_four_preserves : Preserves intOps fourOps (BitVec.ofInt 2) :=
  ⟨fun _ => rfl, BitVec.ofInt_add, BitVec.ofInt_mul⟩

end PlaneCurveIncidence

end

section

namespace PlaneCurveIncidence

def tab {n : Nat} {A : Type} (f : Fin n → A) : Fin n → A :=
  let xs := Array.ofFn f
  fun i => xs[i.val]'(by simp [xs])

@[simp] theorem tab_apply {n : Nat} {A : Type} (f : Fin n → A) (i : Fin n) :
    tab f i = f i := by simp [tab]

@[simp] theorem tab_eq {n : Nat} {A : Type} (f : Fin n → A) : tab f = f := funext (tab_apply f)

def powersCached {A : Type} (op : Ops A) (x : V A) : Nat → V A
  | 0 => one op
  | n+1 => tab (product op x (powersCached op x n))

@[simp] theorem powersCached_eq {A : Type} (op : Ops A) (x : V A) (n : Nat) :
    powersCached op x n = vp op x n := by induction n <;> simp [powersCached, vp, *]

def twelve (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def fastResidual {A : Type} (op : Ops A) (z : Fin 108 → A) : Fin 90 → A :=
  let u := tab (fun i : Fin 15 => z (varIndex (78+i.val)))
  let v := tab (fun i : Fin 15 => z (varIndex (93+i.val)))
  let px := tab (fun i : Fin 12 => powersCached op u i.val)
  let py := tab (fun j : Fin 12 => powersCached op v j.val)
  let ms := tab (fun i : Fin 12 => tab (fun j : Fin 12 => tab (product op (px i) (py j))))
  tab fun r =>
    let (a,b) := (mons 2)[r.val/15]!
    let k : Fin 15 := ⟨r.val%15, Nat.mod_lt _ (by decide)⟩
    let selected := (mons 11).zipIdx.filter fun ((i,j),_) => a ≤ i && b ≤ j
    sum op (selected.map fun ((i,j),h) =>
      op.mul (op.mul (z (varIndex h)) (op.lit (Int.ofNat (binom i a * binom j b))))
        (ms (twelve (i-a)) (twelve (j-b)) k))

theorem fastResidual_eq {A : Type} (op : Ops A) (z : Fin 108 → A) (r : Fin 90) :
    fastResidual op z r = residual op z r := by
  simp only [fastResidual, residual, tab_apply, tab_eq, powersCached_eq]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨⟨i,j⟩,m⟩ := p
  have mem : ((i,j),m) ∈ (mons 11).zipIdx := (List.mem_filter.mp hp).1
  have bounds : ∀ p ∈ (mons 11).zipIdx, p.1.1 < 12 ∧ p.1.2 < 12 := by decide
  obtain ⟨hi,hj⟩ := bounds _ mem
  change i < 12 at hi
  change j < 12 at hj
  simp only [twelve]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
end PlaneCurveIncidence

end

section

namespace PlaneCurveIncidence

def baseBit (i : Fin 108) : Bool :=
  if i.val < 78 then PlaneCurveCertificate.terms.contains ((mons 11)[i.val]!)
  else if i.val < 93 then (2764 : Nat).testBit (i.val-78)
  else (11343 : Nat).testBit (i.val-93)

def base (i : Fin 108) : Int := (baseBit i).toNat


end PlaneCurveIncidence

end

section

open PlaneCurveIncidence
namespace PlaneCurveFixed

def baseBit (i : Fin 108) : Bool :=
  if i.val < 78 then PlaneCurveCertificate.terms.contains ((mons 11)[i.val]!)
  else if i.val < 93 then (2764 : Nat).testBit (i.val-78)
  else (11343 : Nat).testBit (i.val-93)

def base (i : Fin 108) : Int := (baseBit i).toNat

/-- Bit k selects this input variable in the kth correction direction. -/
def directionMasks : Array Nat := #[
  0, 698330635720494278698144664, 862344658415125474644856106, 203328194633107273892892425,
  9591153996824359993344, 1212102310123692244318311491, 463112603636630976688463272, 92097213237524821567306478,
  192030810240819521484798142, 1014543259414510525818130630, 941818171569032781386845900, 37294704831022285979648,
  272817416454837763420648610, 16876464984435026034688, 159830582885751290910312526, 1028574019543722421049700070,
  133161881912091316093505258, 480740179440668002908243392, 580602233404097851993101062, 927179041139705588644172118,
  12651493925501966749647538, 486779199475563903906419631, 30010546764916226785280, 248627401545700352685590286,
  24444241740674369585152, 539941515275176044413100257, 31045870276053175369728, 654757839312837077570385230,
  192051749601186190576171198, 191535759819309786788312438, 94200010872131768390376102, 1062990990112149397503911536,
  423856425604044320138029016, 640012514739986032006397952, 1067897894785288938480850070, 681125854248109679897326596,
  539959597696062807812504362, 33181080902585055969280, 380283733760066787085300711, 23955403022721066467328,
  764046247548641332808290543, 34078053833169182916608, 678930513417836332783597140, 17983269628857599131648,
  88976746202516871667232727, 966215737221567975814329408, 261363703027466327169305898, 1122377103828732227264624270,
  651718927761123762650202802, 698309752853281335099102104, 328870310312519708185487514, 835503436371750612668320752,
  227768443638648185159876978, 293464810744643478950156392, 517911500050242788344687080, 424391099204323340668794343,
  2584850013328550920192, 203349166275268572553179477, 311288806243848683520, 804758865581757590468626593,
  18370651254405499715584, 248638606789801037822105124, 4611686018427387904000, 1062123634355173444711951468,
  35696755625637196070912, 764078664242610209783451310, 255330705479036822567477784, 1219978376703845473973572358,
  463099535271376257527094696, 92071115706319684548655854, 1175137502363558134692025944, 290496968894725856637516700,
  94183050243877497744710310, 1062991695700088525161932400, 40539177258685043741096560, 469138796233085424344571742,
  0, 1191235348552553495323502000, 65928144709851292482382235, 824794505997062289327725636,
  1078736410747002608490830502, 1195787842454064732978212880, 857871841346134693722901290, 555158267489000633705176926,
  248801923738312529246845028, 1091243327326821442558402730, 102856376795000816693027630, 36618101208052101850621512,
  61886668720277640326857296, 0, 847635134883037445173731174, 0,
  1203388327878731292927556508, 0, 1129435016271010134326614154, 0,
  0, 0, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0]

def maskAt (i : Fin 108) : Nat := directionMasks[i.val]!

def packedInput := tab (fun i : Fin 108 => (⟨baseBit i, maskAt i⟩ : Packed))

def directions (k : Fin 90) (i : Fin 108) : Int := ((maskAt i).testBit k.val).toNat

def checkResidues :=
  let vals := fastResidual packedOps packedInput
  (List.finRange 90).all fun j =>
    let v := vals j
    !v.low && (v.high == (1 <<< j.val) ^^^ fill (v.high.testBit 90))


end PlaneCurveFixed

end

section

open PlaneCurveIncidence
namespace PlaneCurveFixed
open PlaneCurveLifting

def last : Fin 91 := 90
def slot (k : Fin 90) : Fin 91 := ⟨k.val, by omega⟩
def vals (j : Fin 90) := fastResidual packedOps packedInput j

theorem checked_rows (hc : checkResidues = true) (j : Fin 90) :
    (vals j).low = false ∧
    (vals j).high = (1 <<< j.val) ^^^ fill ((vals j).high.testBit 90) := by
  simp only [checkResidues, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hc
  exact hc j (List.mem_finRange j)

theorem row_shift (hc : checkResidues = true) (j k : Fin 90) :
    decode (slot k) (vals j) = decode last (vals j) +
      BitVec.ofInt 2 (2 * (if k = j then 1 else 0)) := by
  obtain ⟨hl, hh⟩ := checked_rows hc j
  have hb : (vals j).high.testBit k.val =
      (decide (j.val = k.val) ^^ (vals j).high.testBit 90) := by
    calc
      _ = ((1 <<< j.val) ^^^ fill ((vals j).high.testBit 90)).testBit (slot k).val :=
        congrArg (fun n : Nat => n.testBit (slot k).val) hh
      _ = _ := by rw [Nat.testBit_xor, test_fill, Nat.one_shiftLeft, Nat.testBit_two_pow]; rfl
  change BitVec.ofNat 2 ((vals j).low.toNat + 2*((vals j).high.testBit k.val).toNat) =
    BitVec.ofNat 2 ((vals j).low.toNat + 2*((vals j).high.testBit 90).toNat) + _
  rw [hl, hb]
  by_cases h : k = j
  · subst k
    simp only [ite_true, decide_true, Bool.true_xor]
    cases (vals j).high.testBit 90 <;> rfl
  · have hn : j.val ≠ k.val := fun he => h (Fin.ext he.symm)
    simp [h, hn]

theorem base_decode (hm : ∀ i, (maskAt i).testBit 90 = false) (i : Fin 108) :
    decode last (packedInput i) = BitVec.ofInt 2 (base i) := by
  simp only [packedInput, tab_apply, decode, base]
  change BitVec.ofNat 2 ((baseBit i).toNat + 2*((maskAt i).testBit 90).toNat) = _
  rw [hm i]
  cases baseBit i <;> rfl

theorem dir_decode (k : Fin 90) (i : Fin 108) :
    decode (slot k) (packedInput i) = BitVec.ofInt 2 (base i + 2 * directions k i) := by
  simp only [packedInput, tab_apply, decode, slot, base, directions]
  cases baseBit i <;> cases (maskAt i).testBit k.val <;> rfl

theorem decode_vals (s : Fin 91) (x : Fin 108 → Int)
    (h : ∀ i, decode s (packedInput i) = BitVec.ofInt 2 (x i)) (j : Fin 90) :
    decode s (vals j) = BitVec.ofInt 2 ((system j).eval x) := by
  rw [vals, fastResidual_eq, map_residual (decode_preserves s), eval_system,
    map_residual int_four_preserves]
  rw [funext h]

theorem even_and_surjective (hc : checkResidues = true)
    (hm : ∀ i, (maskAt i).testBit 90 = false) :
    (∀ j, (2 : Int) ∣ (system j).eval base) ∧ SurjectiveModTwo system base := by
  have b := decode_vals last base (base_decode hm)
  constructor
  · intro j
    have eq := congrArg BitVec.toNat (b j)
    have hl := (checked_rows hc j).1
    simp only [decode, hl, last, BitVec.toNat_ofNat, BitVec.toNat_ofInt] at eq
    cases (vals j).high.testBit 90 <;> simp_all only [Bool.toNat_false, Bool.toNat_true] <;> omega
  · apply surjective_of_mod_four system base directions
    intro j k
    have e := row_shift hc j k
    rw [decode_vals _ _ (dir_decode k) j, b j, ← BitVec.ofInt_add] at e
    have m := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofInt] at m
    omega

theorem abErrors (hc : checkResidues = true) (hm : ∀ i, (maskAt i).testBit 90 = false) (j k : Fin 90) :
    (4 : Int) ∣ (system j).eval (fun i => base i + 2 * directions k i) -
      (system j).eval base - 2 * (if k = j then 1 else 0) := by
    have b := decode_vals last base (base_decode hm)

    have e := row_shift hc j k
    rw [decode_vals _ _ (dir_decode k) j, b j, ← BitVec.ofInt_add] at e
    have m := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofInt] at m
    omega

end PlaneCurveFixed

end

section

open PlaneCurveIncidence
namespace PlaneCurveFixed

abbrev Entries {n : Nat} {A : Type} (v : Vector A n) : Fin n → A := fun i => v[i]
@[simp] theorem vecAt {n : Nat} {A : Type} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f)[i] = f i := by change (Vector.ofFn f)[i.val] = _; simp

@[simp] theorem entries_ofFn {n : Nat} {A : Type} (f : Fin n → A) : Entries (Vector.ofFn f) = f := funext (vecAt f)

def powV (op : Ops Packed) (u : V Packed) : Nat → Vector Packed 15
  | 0 => Vector.ofFn (one op)
  | n+1 => Vector.ofFn (product op u (Entries (powV op u n)))

@[simp] theorem powV_correct (op : Ops Packed) (u : V Packed) (n : Nat) :
    Entries (powV op u n) = vp op u n := by
  induction n with
  | zero => funext i; simp [Entries, powV, vp]
  | succ n ih =>
    funext i
    simp only [Entries, powV, vecAt, vp]
    change product op u (Entries (powV op u n)) i = _
    rw [ih]

@[simp] theorem powV_entry (op : Ops Packed) (u : V Packed) (n : Nat) (i : Fin 15) :
    (powV op u n)[i] = vp op u n i := congrFun (powV_correct op u n) i

def evalArray : Vector Packed 90 := Id.run do
  let inp := Vector.ofFn (fun i : Fin 108 => (⟨baseBit i,maskAt i⟩ : Packed))
  let u := Vector.ofFn fun i : Fin 15 => inp[varIndex (78+i.val)]
  let v := Vector.ofFn fun i : Fin 15 => inp[varIndex (93+i.val)]
  let px := Vector.ofFn fun i : Fin 12 => powV packedOps (Entries u) i.val
  let py := Vector.ofFn fun i : Fin 12 => powV packedOps (Entries v) i.val
  let ms := Vector.ofFn fun i : Fin 12 => Vector.ofFn fun j : Fin 12 =>
    Vector.ofFn (product packedOps (Entries (px[i])) (Entries (py[j])))
  return Vector.ofFn fun r : Fin 90 =>
    let (a,b) := (mons 2)[r.val/15]!
    let k : Fin 15 := ⟨r.val%15, Nat.mod_lt _ (by decide)⟩
    let selected := (mons 11).zipIdx.filter fun ((i,j),_) => a ≤ i && b ≤ j
    sum packedOps (selected.map fun ((i,j),h) =>
      packedOps.mul (packedOps.mul (inp[varIndex h]) (packedOps.lit (Int.ofNat (binom i a * binom j b))))
        (ms[twelve (i-a)][twelve (j-b)][k]))

theorem evalArray_correct (j : Fin 90) : evalArray[j] = vals j := by
  simp only [evalArray, Id.run, pure, vals, fastResidual, packedInput, tab_eq, tab_apply,
    vecAt, entries_ofFn, powV_correct, powersCached_eq]
  <;> rfl

def arCheck : Bool :=
  let xs := evalArray
  (List.finRange 90).all fun j =>
    let v := xs[j]
    !v.low && (v.high == ((1 <<< j.val) ^^^ fill (v.high.testBit 90)))

theorem arCheck_correct : arCheck = checkResidues := by
  unfold arCheck checkResidues
  simp only [evalArray_correct, vals]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_rows_pass : arCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_masks_pass : ∀ i, (maskAt i).testBit 90 = false := by decide +kernel


end PlaneCurveFixed

end

section

namespace PlaneCurveLifting

def Expr.evalRing {ι A : Type} [CommRing A] (x : ι → A) : Expr ι → A
  | .const c => c
  | .var i => x i
  | .add a b => a.evalRing x + b.evalRing x
  | .mul a b => a.evalRing x * b.evalRing x

theorem Expr.map_evalRing {ι A B : Type} [CommRing A] [CommRing B]
    (h : A →+* B) (x : ι → A) (f : Expr ι) :
    h (f.evalRing x) = f.evalRing (fun i => h (x i)) := by
  induction f with
  | const c => simp [evalRing]
  | var i => rfl
  | add a b ha hb => simp [evalRing, ha, hb]
  | mul a b ha hb => simp [evalRing, ha, hb]

theorem Expr.intCast_eval {ι A : Type} [CommRing A] (x : ι → Int) (f : Expr ι) :
    (f.eval x : A) = f.evalRing (fun i => (x i : A)) := by
  induction f with
  | const c => rfl
  | var i => rfl
  | add a b ha hb => simp [eval, evalRing, ha, hb]
  | mul a b ha hb => simp [eval, evalRing, ha, hb]

/-- A polynomial system with a surjective binary differential has an exact 2-adic lift. -/
theorem exists_padic_solution {ι κ : Type} (F : κ → Expr ι) (base : ι → Int)
    (hbase : ∀ j, (2 : Int) ∣ (F j).eval base) (hsurj : SurjectiveModTwo F base) :
    ∃ x : ι → ℤ_[2], (∀ i, PadicInt.toZModPow 1 (x i) = (base i : ZMod (2^1))) ∧
      ∀ j, (F j).evalRing x = 0 := by
  obtain ⟨a, ha, hz, hc⟩ := compatibleTower F base hbase hsurj
  let seq (i : ι) (n : ℕ) := a (n-1) i
  have hseq (i : ι) (n : ℕ) : (2 : ℤ)^n ∣ seq i (n+1) - seq i n := by
    cases n with
    | zero => simp [seq]
    | succ n => simpa [seq] using hc n i
  let x (i : ι) : ℤ_[2] := PadicInt.ofIntSeq (seq i)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (seq i) 2 (hseq i))
  have hx (i : ι) (n : ℕ) : PadicInt.toZModPow n (x i) = (seq i n : ZMod (2^n)) :=
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (seq i) 2 (hseq i) n
  refine ⟨x, fun i => ?_, fun j => ?_⟩
  · simpa [seq, ha] using hx i 1
  · apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [(F j).map_evalRing, map_zero]
    simp only [hx]
    rw [← (F j).intCast_eval]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    cases n with
    | zero => simp
    | succ k => simpa [seq] using hz k j

end PlaneCurveLifting

end

section

namespace PlaneCurveFixed
open PlaneCurveIncidence PlaneCurveLifting

def fixF {A : Type} [Zero A] (z : Fin 108 → A) (i : Fin 108) : A := if i = 0 then 0 else z i

def freeze : Expr (Fin 108) → Expr (Fin 108)
  | .const n => .const n
  | .var i => if i = 0 then .const 0 else .var i
  | .add f g => .add (freeze f) (freeze g)
  | .mul f g => .mul (freeze f) (freeze g)

theorem freeze_eval (z : Fin 108 → Int) (f : Expr (Fin 108)) :
    (freeze f).eval z = f.eval (fixF z) := by
  induction f with
  | const n => rfl
  | var i => by_cases h : i = 0 <;> simp [freeze, Expr.eval, fixF, h]
  | add f g hf hg => simp [freeze, Expr.eval, hf, hg]
  | mul f g hf hg => simp [freeze, Expr.eval, hf, hg]

theorem freeze_ring {A : Type} [CommRing A] (z : Fin 108 → A) (f : Expr (Fin 108)) :
    (freeze f).evalRing z = f.evalRing (fixF z) := by
  induction f with
  | const n => rfl
  | var i => by_cases h : i = 0 <;> simp [freeze, Expr.evalRing, fixF, h]
  | add f g hf hg => simp [freeze, Expr.evalRing, hf, hg]
  | mul f g hf hg => simp [freeze, Expr.evalRing, hf, hg]

theorem fix_eq {A : Type} [Zero A] (z : Fin 108 → A) (h : z 0 = 0) : fixF z = z := by
  funext i; by_cases hi : i = 0 <;> simp [fixF, hi, h]

theorem const_base : base 0 = 0 := by decide +kernel
theorem const_directions : ∀ k, directions k 0 = 0 := by decide +kernel

theorem normalizedLift : ∃ z : Fin 108 → ℤ_[2],
    z 0 = 0 ∧ (∀ i, PadicInt.toZModPow 1 (z i) = (base i : ZMod (2^1))) ∧
    ∀ j, (system j).evalRing z = 0 := by
  let G j := freeze (system j)
  have hc : checkResidues = true := arCheck_correct ▸ all_rows_pass
  have hb := (even_and_surjective hc all_masks_pass).1
  have hg : ∀ j, (2 : Int) ∣ (G j).eval base := by
    intro j
    simpa only [G, freeze_eval, fix_eq _ const_base] using hb j
  have hs : SurjectiveModTwo G base := by
    apply surjective_of_mod_four G base directions
    intro j k
    have hh : base 0 + 2 * directions k 0 = 0 := by rw [const_base,const_directions]; rfl
    simpa only [G, freeze_eval, fix_eq _ const_base,
      fix_eq (fun i => base i + 2 * directions k i) hh] using abErrors hc all_masks_pass j k
  obtain ⟨z, hz, h0⟩ := exists_padic_solution G base hg hs
  refine ⟨fixF z, by simp [fixF], fun i => ?_, fun j => ?_⟩
  · by_cases h : i = 0
    · simp [fixF,h,const_base]
    · simpa [fixF,h] using hz i
  · simpa only [G,freeze_ring] using h0 j

end PlaneCurveFixed

end

section

namespace PlaneCurveIncidence
variable {A : Type} [CommRing A]
def ringOps (A : Type) [CommRing A] : Ops A := ⟨Int.cast,(·+·),(·*·)⟩

def value (t : A) (v : V A) : A := ∑ k : Fin 15, v k * t^k.val

theorem ringSum (xs : List A) : sum (ringOps A) xs = xs.sum := by
  induction xs with
  | nil => simp [sum, ringOps]
  | cons a xs ih => simpa [sum, ringOps] using congrArg (a + ·) ih

private theorem listFilter {ι : Type} (l : List ι) (p : ι → Bool) (f : ι → A) :
    ((l.filter p).map f).sum = (l.map (fun i => if p i then f i else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem sum_pairs (f : Fin 15 × Fin 15 → A) :
    (pairs.map f).sum = ∑ i : Fin 15, ∑ j : Fin 15, f (i,j) := by
  have flatten (l : List (Fin 15)) : (l.flatMap fun i => (List.finRange 15).map fun j => f (i,j)).sum =
      (l.map fun i => ((List.finRange 15).map fun j => f (i,j)).sum).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simpa only [pairs, List.map_flatMap, List.map_map, Function.comp_def, Fin.sum_univ_def]
    using flatten (List.finRange 15)

def structureCoeff (n : Nat) (k : Fin 15) : A :=
  (if n = k.val then 1 else 0) -
  (if 15 ≤ n ∧ (n = k.val+15 ∨ n+1 = k.val+15) then 1 else 0)

theorem product_coeff (u v : V A) (k : Fin 15) :
    product (ringOps A) u v k =
      ∑ i : Fin 15, ∑ j : Fin 15, u i * v j * structureCoeff (i.val+j.val) k := by
  simp only [product, ringSum]
  simp only [ringOps, listFilter, sum_pairs, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, Int.cast_neg, Int.cast_one, neg_one_mul]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [structureCoeff, mul_sub, mul_ite, mul_one, mul_zero]

theorem structureCoeff_value (t : A) (ht : t^15 + t + 1 = 0) (n : Nat) (hn : n < 29) :
    ∑ k : Fin 15, structureCoeff n k * t^k.val = t^n := by
  by_cases h : n < 15
  · let b : Fin 15 := ⟨n,h⟩
    have hp (k : Fin 15) : n = k.val ↔ k = b := by change b.val = k.val ↔ k = b; simp [Fin.ext_iff, eq_comm]
    simp [structureCoeff, Nat.not_le_of_lt h, hp, ite_mul, b]
  · have h15 : 15 ≤ n := by omega
    let a : Fin 15 := ⟨n-15,by omega⟩
    let b : Fin 15 := ⟨n-14,by omega⟩
    have ha (k : Fin 15) : n = k.val+15 ↔ k = a := by simp [Fin.ext_iff, a]; omega
    have hb (k : Fin 15) : n+1 = k.val+15 ↔ k = b := by simp [Fin.ext_iff, b]; omega
    have hab : a ≠ b := by simp [Fin.ext_iff, a, b]; omega
    have term (k : Fin 15) : structureCoeff (A := A) n k * t^k.val =
        -(if k = a then t^k.val else 0) - (if k = b then t^k.val else 0) := by
      have hne : n ≠ k.val := by omega
      by_cases hka : k = a <;> by_cases hkb : k = b <;>
        simp_all [structureCoeff]
    simp only [term, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have ht' : t^15 = -t-1 := by linear_combination ht
    have en : n = (n-15)+15 := by omega
    have eb : n-14 = (n-15)+1 := by omega
    change -(t^(n-15)) - t^(n-14) = t^n
    conv_rhs => rw [en, pow_add, ht']
    rw [eb, pow_succ]
    ring

theorem value_product (t : A) (ht : t^15+t+1=0) (u v : V A) :
    value t (product (ringOps A) u v) = value t u * value t v := by
  unfold value
  conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp only [product_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_assoc (u i * v j)]
  rw [← Finset.mul_sum, structureCoeff_value t ht _ (by omega), pow_add]
  ring

end PlaneCurveIncidence

end

section

namespace PlaneCurveIncidence
open PlaneCurveLifting
variable {A : Type} [CommRing A]

theorem value_one (t : A) : value t (one (ringOps A)) = 1 := by
  simp only [value, one, ringOps, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul,
    one_mul, zero_mul, Fin.val_eq_zero_iff]
  simp

theorem value_vp (t : A) (ht : t^15+t+1=0) (u : V A) (n : Nat) :
    value t (vp (ringOps A) u n) = (value t u)^n := by
  induction n with
  | zero => simp [vp, value_one]
  | succ n ih => rw [vp, value_product t ht, ih, pow_succ, mul_comm]

theorem value_scale (t c : A) (u : V A) : value t (fun k => c * u k) = c * value t u := by
  simp only [value, Finset.mul_sum, mul_assoc]

theorem value_list {ι : Type} (t : A) (l : List ι) (f : ι → V A) :
    value t (fun k => (l.map fun i => f i k).sum) = (l.map fun i => value t (f i)).sum := by
  induction l with
  | nil => simp [value]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp [value, add_mul, Finset.sum_add_distrib]

def pointU (z : Fin 108 → A) : V A := fun i => z (varIndex (78+i.val))
def pointV (z : Fin 108 → A) : V A := fun i => z (varIndex (93+i.val))

def hasseAt (z : Fin 108 → A) (a b : Nat) (u v : A) : A :=
  let selected := (mons 11).zipIdx.filter fun ((i,j),_) => a ≤ i && b ≤ j
  (selected.map fun ((i,j),h) =>
    z (varIndex h) * (binom i a * binom j b : Nat) * (u^(i-a)*v^(j-b))).sum

def scalarIndex (d : Fin 6) (k : Fin 15) : Fin 90 := ⟨d.val*15+k.val,by omega⟩

theorem order_at_root (z : Fin 108 → A) (h : ∀ r, residual (ringOps A) z r = 0)
    (t : A) (ht : t^15+t+1 = 0) (d : Fin 6) :
    hasseAt z ((mons 2)[d.val]!).1 ((mons 2)[d.val]!).2 (value t (pointU z)) (value t (pointV z)) = 0 := by
  let a := ((mons 2)[d.val]!).1
  let b := ((mons 2)[d.val]!).2
  let f (p : (Nat × Nat) × Nat) : V A :=
    fun k => (z (varIndex p.2) * (binom p.1.1 a * binom p.1.2 b : Nat)) *
        product (ringOps A) (vp (ringOps A) (pointU z) (p.1.1-a))
          (vp (ringOps A) (pointV z) (p.1.2-b)) k
  let l := (mons 11).zipIdx.filter fun ((i,j),_) => a ≤ i && b ≤ j
  have hz (k : Fin 15) : (l.map fun p => f p k).sum = 0 := by
    have hk := h (scalarIndex d k)
    simp only [residual, ringSum] at hk
    have div : (scalarIndex d k).val/15 = d.val := by simp [scalarIndex] <;> omega
    have mod : (scalarIndex d k).val%15 = k.val := by simp [scalarIndex] <;> omega
    simp only [div, mod, ringOps, Int.ofNat_eq_natCast, Int.cast_natCast] at hk
    rw [← hk]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ⟨⟨i,j⟩,m⟩ _
    simp only [f, a, b, pointU, pointV, ringOps]
    rfl
  have hv : (l.map fun p => value t (f p)).sum = 0 := by
    rw [← value_list]
    simp [value, hz]
  simpa only [l, f, value_scale, value_product t ht, value_vp t ht, hasseAt, a, b] using hv

theorem evalRing_system (z : Fin 108 → A) (r : Fin 90) :
    (system r).evalRing z = residual (ringOps A) z r := by
  exact map_residual (op := exprOps) (oq := ringOps A) (f := Expr.evalRing z)
    ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩ .var r

end PlaneCurveIncidence

end

section

namespace PlaneCurveIncidence
open Matrix

theorem ringPres {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Preserves (ringOps A) (ringOps B) f :=
  ⟨map_intCast f,map_add f,map_mul f⟩

def momentMatrix {A : Type} [CommRing A] (u : V A) : Matrix (Fin 15) (Fin 15) A :=
  fun i j => vp (ringOps A) u j.val i

theorem map_moment {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) (u : V A) :
    (momentMatrix u).map h = momentMatrix (fun i => h (u i)) := by
  ext i j
  exact congrFun (map_power (ringPres h) u j.val) i

def binaryEntry (w : Nat) (i : Fin 15) : ZMod 2 := if w.testBit i.val then 1 else 0
def xword : V (ZMod 2) := binaryEntry 2764
def powerWords : Array Nat := #[1, 2764, 20936, 783, 13894, 24862, 75, 31291, 3692, 24234, 31058, 27659, 4165, 20760, 31453]
def inverseWords : Array Nat := #[1, 22581, 14986, 12760, 3488, 3995, 27052, 17416, 20579, 781, 19089, 9721, 17191, 440, 3900]

def redMom : Matrix (Fin 15) (Fin 15) (ZMod 2) := Matrix.of fun i j => binaryEntry powerWords[j.val]! i
def redInv : Matrix (Fin 15) (Fin 15) (ZMod 2) := Matrix.of fun i j => binaryEntry inverseWords[j.val]! i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem binary0 : ∀ i : Fin 15, redMom i 0 = one (ringOps (ZMod 2)) i := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem binarySucc : ∀ j : Fin 14, ∀ i : Fin 15, redMom i j.succ =
    product (ringOps (ZMod 2)) xword (fun k => redMom k j.castSucc) i := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem binaryMoment : momentMatrix xword = redMom := by
  funext i j
  have all (k : Fin 15) : vp (ringOps (ZMod 2)) xword k.val = fun h => redMom h k := by
    induction k using Fin.induction with
    | zero => exact funext (fun q => (binary0 q).symm)
    | succ k ih =>
      funext h
      change product (ringOps (ZMod 2)) xword (vp (ringOps (ZMod 2)) xword k.val) h = _
      rw [show vp (ringOps (ZMod 2)) xword k.val = _ from ih]
      exact (binarySucc k h).symm
  exact congrFun (all j) i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000 in
theorem redMom_unit : IsUnit (momentMatrix xword) := by
  have inv : ∀ i j : Fin 15, ((redMom : Matrix (Fin 15) (Fin 15) (ZMod 2)) *
    (redInv : Matrix (Fin 15) (Fin 15) (ZMod 2))) i j = (1 : Matrix (Fin 15) (Fin 15) (ZMod 2)) i j := by
    have test : ∀ i j : Fin 15, ((List.finRange 15).map fun k => redMom i k * redInv k j).sum =
        (if i = j then (1 : ZMod 2) else 0) := by decide +kernel
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_def]
    exact test i j
  rw [binaryMoment]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact Matrix.isUnit_det_of_right_inverse (A := redMom) (B := redInv) (Matrix.ext inv)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000 in
theorem red_point : ∀ i : Fin 15, ((base (varIndex (78+i.val)) : Int) : ZMod 2) = xword i := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000 in
theorem padic_moment_det (z : Fin 108 → ℤ_[2])
    (hz : ∀ i, PadicInt.toZModPow 1 (z i) = (base i : ZMod (2^1))) :
    (momentMatrix (pointU z)).det ≠ 0 := by
  let red : ℤ_[2] →+* ZMod 2 := PadicInt.toZModPow 1
  have hred : (fun i => red (pointU z i)) = xword := by
    funext i
    exact (hz (varIndex (78+i.val))).trans (red_point i)
  have hd : red ((momentMatrix (pointU z)).det) = (momentMatrix xword).det := by
    rw [RingHom.map_det]
    change ((momentMatrix (pointU z)).map red).det = _
    rw [map_moment,hred]
  intro h
  exact ((Matrix.isUnit_iff_isUnit_det _).mp redMom_unit).ne_zero (hd.symm.trans (by rw [h,map_zero]))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000 in
theorem distinguish {A : Type} [Field A] (u : V A) (hu : (momentMatrix u).det ≠ 0)
    {s t : A} (hs : s^15+s+1=0) (ht : t^15+t+1=0) (he : value s u = value t u) : s = t := by
  have hM : IsUnit (momentMatrix u) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)
  let w (x : A) (i : Fin 15) := x^i.val
  have hw : (w s) ᵥ* (momentMatrix u) = (w t) ᵥ* (momentMatrix u) := by
    funext k
    change (∑ i : Fin 15, s^i.val * vp (ringOps A) u k.val i) =
      ∑ i : Fin 15, t^i.val * vp (ringOps A) u k.val i
    simpa only [value, mul_comm] using (value_vp s hs u k.val).trans ((congrArg (fun r => r^k.val) he).trans (value_vp t ht u k.val).symm)
  have eq := (Matrix.vecMul_injective_of_isUnit hM) hw
  simpa [w] using congrFun eq (1 : Fin 15)

end PlaneCurveIncidence

end

section

open Polynomial
namespace PlaneCurveIncidence
theorem enumerate_roots (A : Type) [Field A] [CharZero A] [IsAlgClosed A] :
    ∃ t : Fin 15 → A, Function.Injective t ∧ ∀ i, t i ^15+t i+1=0 := by
  classical
  let g : A[X] := X^15+X+1
  have hd : g.natDegree = 15 := by dsimp [g]; compute_degree <;> norm_num
  have hsep : g.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed A A g g.derivative).mpr
    intro a
    by_contra! hz
    obtain ⟨h1,h2⟩ := hz
    simp [g] at h1 h2
    have hp : 14*a = -15 := by linear_combination 15*h1 - a*h2
    have ha : a = -15 / 14 := by apply (eq_div_iff (by norm_num)).2; simpa [mul_comm] using hp
    rw [ha] at h1
    norm_num at h1
  have card : g.roots.toFinset.card = 15 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      (IsAlgClosed.splits g).natDegree_eq_card_roots.symm, hd]
  let e := (Finset.equivFinOfCardEq card).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => ?_⟩
  have hmem := (e i).property
  have h0 : g ≠ 0 := fun h => by simp [h] at hd
  have hr := (Polynomial.mem_roots h0).mp (Multiset.mem_toFinset.mp hmem)
  simpa [g,Polynomial.IsRoot] using hr
end PlaneCurveIncidence

end

section

open Cardinal
namespace PlaneCurveComplex

theorem padic_card : #(ℚ_[2]) ≤ 𝔠 := by
  calc
    #(ℚ_[2]) ≤ #(PadicSeq 2) := Cardinal.mk_quotient_le
    _ ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
    _ = 𝔠 := by simp [Cardinal.mk_arrow, Cardinal.aleph0_power_aleph0]

/-- Any characteristic-zero field of size at most the continuum embeds in the complex numbers. -/
theorem into_complex [IsAlgClosed ℂ] (K : Type) [Field K] [CharZero K] (hk : #K ≤ 𝔠) :
    Nonempty (K →+* ℂ) := by
  let A := MvPolynomial ℂ K
  let E := FractionRing A
  let L := AlgebraicClosure E
  have hA : #A = 𝔠 := by
    change #(MvPolynomial ℂ K) = _
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.mpr hk,
      sup_eq_left.mpr Cardinal.aleph0_le_continuum]
  have hE : #E = 𝔠 := (mk_fractionRing A).trans hA
  have hL : #L = 𝔠 := by
    apply le_antisymm
    · exact (Algebra.IsAlgebraic.cardinalMk_le_max E L).trans (max_le hE.le aleph0_le_continuum)
    · rw [← hE]
      exact Cardinal.mk_le_of_injective (algebraMap E L).injective
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (K := L) (L := ℂ) (hL ▸ aleph0_lt_continuum) (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap E L).comp ((algebraMap A E).comp MvPolynomial.C))⟩

end PlaneCurveComplex

end

section

namespace PlaneCurveIncidence

theorem marked_roots {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (φ : ℤ_[2] →+* K) (hφ : Function.Injective φ) (z : Fin 108 → ℤ_[2])
    (hr : ∀ i, PadicInt.toZModPow 1 (z i) = (base i : ZMod (2^1)))
    (hz : ∀ j, (system j).evalRing z = 0) :
    ∃ u v : Fin 15 → K, Function.Injective u ∧
      ∀ i (d : Fin 6), hasseAt (fun j => φ (z j)) ((mons 2)[d.val]!).1
        ((mons 2)[d.val]!).2 (u i) (v i) = 0 := by
  let w i := φ (z i)
  have hw (j : Fin 90) : residual (ringOps K) w j = 0 := by
    rw [← evalRing_system, ← (system j).map_evalRing, hz,map_zero]
  have hm : (momentMatrix (pointU w)).det ≠ 0 := by
    have idet : φ ((momentMatrix (pointU z)).det) = (momentMatrix (pointU w)).det := by
      rw [RingHom.map_det]
      change ((momentMatrix (pointU z)).map φ).det = _
      rw [map_moment]
      rfl
    rw [← idet, Ne, ← map_zero φ]
    exact fun h => padic_moment_det z hr (hφ h)
  obtain ⟨t,hin,ht⟩ := enumerate_roots K
  refine ⟨fun i => value (t i) (pointU w), fun i => value (t i) (pointV w), ?_, ?_⟩
  · intro i j he
    exact hin (distinguish _ hm (ht i) (ht j) he)
  · intro i d
    exact order_at_root w hw (t i) (ht i) d


end PlaneCurveIncidence

end

section

open Polynomial
namespace PlaneCurveBranch

variable {A : Type} [CommRing A]

theorem coeff0_subst (q : Polynomial A[X]) (h : A[X]) (hh : h.coeff 0 = 0) :
    (q.eval h).coeff 0 = (q.eval 0).coeff 0 := by
  let ρ : A[X] →+* A := constantCoeff
  change ρ (q.eval h) = ρ (q.eval 0)
  rw [← q.eval_map_apply ρ, ← q.eval_map_apply ρ]
  have he : ρ h = 0 := hh
  rw [he,map_zero]

/-- Through a smooth origin one can follow the branch to any finite order without division
except by the first partial derivative at the origin. -/
theorem implicit_jet (q : Polynomial A[X]) (h0 : (q.eval 0).coeff 0 = 0)
    (hd : IsUnit ((q.derivative.eval 0).coeff 0)) (n : Nat) :
    ∃ h : A[X], h.coeff 0 = 0 ∧ X^(n+1) ∣ q.eval h := by
  induction n with
  | zero => exact ⟨0,by simp,by simpa using X_dvd_iff.mpr h0⟩
  | succ n ih =>
    obtain ⟨h, hh, c, hc⟩ := ih
    obtain ⟨u, hu⟩ := hd
    let s : A := -(c.coeff 0) * (↑(u⁻¹) : A)
    let w : A[X] := C s * X^(n+1)
    have hw : w.coeff 0 = 0 := by simp [w, mul_coeff_zero, coeff_X_pow]
    obtain ⟨b, hb⟩ := q.exists_mul_sq_add_linear_part_eq_eval_add h w
    let err := c + (q.derivative.eval h) * C s + b * (C s)^2 * X^(n+1)
    have he : err.coeff 0 = 0 := by
      simp only [err, coeff_add, mul_coeff_zero, coeff_C_zero, coeff_X_pow, Nat.succ_ne_zero,
        if_false, mul_zero, add_zero]
      rw [coeff0_subst q.derivative h hh, ← hu]
      simp [s, mul_comm, mul_left_comm, mul_assoc]
    obtain ⟨d,hD⟩ := X_dvd_iff.mpr he
    refine ⟨h+w,by simp [hh,hw],d,?_⟩
    calc
      q.eval (h+w) = X^(n+1) * err := by rw [← hb,hc]; dsimp [w,err]; ring
      _ = X^(n+1+1) * d := by rw [hD,pow_succ (X : A[X]) (n+1)]; ring

theorem coprime_at_origin {K : Type} [Field K] (q : K[X]) (h : q.coeff 0 ≠ 0) (n : Nat) :
    IsCoprime (X^n) q := by
  apply IsCoprime.pow_left
  exact (Polynomial.prime_X (R := K)).coprime_iff_not_dvd.mpr (fun hp => h (X_dvd_iff.mp hp))

theorem unique_jet {K : Type} [Field K] (q : Polynomial K[X]) (n : Nat) (f g : K[X])
    (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0)
    (hd : (q.derivative.eval 0).coeff 0 ≠ 0) (h1 : X^n ∣ q.eval f) (h2 : X^n ∣ q.eval g) :
    X^n ∣ f-g := by
  obtain ⟨c,h⟩ := q.exists_mul_sq_add_linear_part_eq_eval_add g (f-g)
  have factor : (f-g)*(c*(f-g)+q.derivative.eval g) = q.eval f - q.eval g := by
    linear_combination (norm := ring_nf) h
  have hu : (c*(f-g)+q.derivative.eval g).coeff 0 ≠ 0 := by
    simpa [mul_coeff_zero, hf, hg, coeff0_subst q.derivative g hg] using hd
  apply (coprime_at_origin _ hu n).dvd_of_dvd_mul_right
  rw [factor]
  exact dvd_sub h1 h2

end PlaneCurveBranch

end

section

open Polynomial
namespace PlaneCurveIncidence

noncomputable section

abbrev Bi (A : Type) [CommRing A] := Polynomial A[X]
def tags := (mons 11).zipIdx

def chart {A : Type} [CommRing A] (z : Fin 108 → A) : Bi A :=
  (tags.map fun ((i,j),h) => monomial i (monomial j (z (varIndex h)))).sum

theorem coeff_chart {A : Type} [CommRing A] (z : Fin 108 → A) (i j : Nat) :
    ((chart z).coeff i).coeff j =
      ((tags.filter (fun p => p.1.1 == i && p.1.2 == j)).map fun p => z (varIndex p.2)).sum := by
  unfold chart
  generalize tags = l
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨⟨a,b⟩,m⟩ := p
    simp only [List.map_cons,List.sum_cons,coeff_add,ih]
    by_cases ha : a = i <;> by_cases hb : b = j <;>
      simp_all [coeff_monomial, beq_iff_eq, Ne.symm]

theorem chart_origin {A : Type} [CommRing A] (z : Fin 108 → A) :
    ((chart z).eval 0).coeff 0 = z 0 := by
  rw [← coeff_zero_eq_eval_zero,coeff_chart]
  have t : tags.filter (fun p => p.1.1 == 0 && p.1.2 == 0) = [((0,0),0)] := by decide
  simp [t,varIndex]

theorem chart_derivative {A : Type} [CommRing A] (z : Fin 108 → A) :
    ((chart z).derivative.eval 0).coeff 0 = z 2 := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative]
  simp only [zero_add, Nat.cast_zero, mul_one]
  rw [coeff_chart]
  have t : tags.filter (fun p => p.1.1 == 1 && p.1.2 == 0) = [((1,0),2)] := by decide
  simp [t,varIndex]

theorem map_chart {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (z : Fin 108 → A) :
    (chart z).map (Polynomial.mapRingHom ρ) = chart (fun i => ρ (z i)) := by
  unfold chart
  generalize tags = l
  induction l with
  | nil => simp
  | cons p l ih => obtain ⟨⟨a,b⟩,m⟩ := p; simp [ih]

end
end PlaneCurveIncidence

end

section

open Polynomial
namespace PlaneCurveJet
open PlaneCurveIncidence

def bit (w n : Nat) : ZMod 2 := if w.testBit n then 1 else 0
def branchWord : Nat := 8289011722911644114
def powerWords : Array Nat := #[1, 8289011722911644114, 78760363173433397508, 86721973384030950728, 76860265408299024, 22726356619916320032, 24571639864377806912, 256026017700596765824, 18519083147019157760, 74983886378596160000, 97223802288272901120, 86402901045757167616]
def inverseWords : Array Nat := #[1, 2, 8, 64, 1024, 32768, 2097152, 268435456, 68719476736, 35184372088832, 36028797018963968, 27339279710280491038, 48831180394552032694, 24043651761764835102, 69658711686208089768, 25405055251015770934, 10475694928403607350, 20553692415676308888, 59769318153526584286, 72692621131262681472, 36839493702483415414, 40958344934942513752, 4518014085170689984, 11504535246625021702, 7403009696045000110, 23614728010039295798, 2717231152124472088, 18896063847447958720, 50350558055092432920, 72764266474798373912, 72079435590533873438, 10136829258052840694, 33688342692753497904, 12961514556916821232, 67008320493848668824, 28819884820432344758, 37221111161555676376, 24945943912556297462, 51963842744195542376, 56146468615340033054, 14640035827812112984, 41618795390481942848, 6406512488328642536, 22976626498044549174, 23608466896056108014, 62347668590692098816, 47098941779349418416, 20080331611994992880, 17224139507273097216, 58000367954239380462, 69326107890147936040, 21550833715432817320, 47056113542994071902, 14579538266686889398, 55173136833350813288, 13802219113996969646, 13491484913349481216, 66232785555873576734, 16391606915560172976, 63953048976228506614, 42348511389365350616, 6476449489018791680, 63587538168705557470, 21726815606572121774, 28225770474382486576, 58621645791843697880]
def conv (a b n : Nat) : ZMod 2 :=
  ((List.range (n+1)).map fun j => bit a j * bit b (n-j)).sum
noncomputable def branchPoly : (ZMod 2)[X] :=
  ∑ k : Fin 68, monomial k.val (bit branchWord k.val)

theorem coeff_branch (k : Fin 68) : branchPoly.coeff k.val = bit branchWord k.val := by
  unfold branchPoly
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ h
    rw [coeff_monomial,if_neg (show j.val ≠ k.val from fun e => h (Fin.ext e))]
  · simp


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem power0 : ∀ j : Fin 68, bit powerWords[0]! j.val = (if j.val = 0 then 1 else 0) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step0 : ∀ j : Fin 68, bit powerWords[1]! j.val = conv branchWord powerWords[0]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step1 : ∀ j : Fin 68, bit powerWords[2]! j.val = conv branchWord powerWords[1]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step2 : ∀ j : Fin 68, bit powerWords[3]! j.val = conv branchWord powerWords[2]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step3 : ∀ j : Fin 68, bit powerWords[4]! j.val = conv branchWord powerWords[3]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step4 : ∀ j : Fin 68, bit powerWords[5]! j.val = conv branchWord powerWords[4]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step5 : ∀ j : Fin 68, bit powerWords[6]! j.val = conv branchWord powerWords[5]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step6 : ∀ j : Fin 68, bit powerWords[7]! j.val = conv branchWord powerWords[6]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step7 : ∀ j : Fin 68, bit powerWords[8]! j.val = conv branchWord powerWords[7]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step8 : ∀ j : Fin 68, bit powerWords[9]! j.val = conv branchWord powerWords[8]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step9 : ∀ j : Fin 68, bit powerWords[10]! j.val = conv branchWord powerWords[9]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem step10 : ∀ j : Fin 68, bit powerWords[11]! j.val = conv branchWord powerWords[10]! j.val := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem powerStep (i : Fin 11) (k : Fin 68) :
    bit powerWords[i.val+1]! k.val = conv branchWord powerWords[i.val]! k.val := by
  match i with
  | ⟨0, _⟩ => exact step0 k
  | ⟨1, _⟩ => exact step1 k
  | ⟨2, _⟩ => exact step2 k
  | ⟨3, _⟩ => exact step3 k
  | ⟨4, _⟩ => exact step4 k
  | ⟨5, _⟩ => exact step5 k
  | ⟨6, _⟩ => exact step6 k
  | ⟨7, _⟩ => exact step7 k
  | ⟨8, _⟩ => exact step8 k
  | ⟨9, _⟩ => exact step9 k
  | ⟨10, _⟩ => exact step10 k

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem power_coeff (i : Fin 12) (k : Fin 68) :
    (branchPoly^i.val).coeff k.val = bit powerWords[i.val]! k.val := by
  induction i using Fin.induction generalizing k with
  | zero => simp [power0, coeff_one]
  | succ i ih =>
    change (branchPoly^(i.val+1)).coeff k.val = _
    rw [pow_succ',coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Fin.val_succ,Fin.val_castSucc] at ih ⊢
    rw [powerStep i k]
    unfold conv
    have to_range (N : Nat) (f : Nat → ZMod 2) :
        ((List.range N).map f).sum = ∑ j ∈ Finset.range N, f j := by
      induction N with
      | zero => simp
      | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
    rw [to_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < 68 := by have := Finset.mem_range.mp hj; omega
    have hk' : k.val-j < 68 := by omega
    exact congrArg₂ (·*·) (coeff_branch ⟨j,hj'⟩) (ih ⟨k.val-j,hk'⟩)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def orderIndex (i : Fin 66) : Nat := if i.val = 65 then 67 else i.val
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def ij (j : Fin 66) : Nat × Nat := (mons 10)[j.val]!
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def matCoeff (n : Nat) (p : Nat × Nat) : ZMod 2 :=
  if p.2 ≤ n then bit powerWords[p.1]! (n-p.2) else 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def M : Matrix (Fin 66) (Fin 66) (ZMod 2) := Matrix.of (fun i j => matCoeff (orderIndex i) (ij j))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def invM : Matrix (Fin 66) (Fin 66) (ZMod 2) := Matrix.of (fun i j => bit inverseWords[j.val]! i.val)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
def dot (i j : Fin 66) : ZMod 2 := ((List.finRange 66).map fun k => M i k * invM k j).sum

end PlaneCurveJet

end

section

open Matrix
namespace PlaneCurveJet
/-- Each column contains the 66 retained coefficients of a local monomial. -/
def columnWords : Array Nat := #[1, 2, 8289011722911644114, 4, 16578023445823288228, 4973386878595191044, 8, 33156046891646576456, 46840261904609485320, 12934997089192744264, 16, 29418605635874049680, 19893547514380764176, 62763482325804591760, 76860265408299024, 32, 21943723124328996128, 2893606881342425120, 14846500209351873824, 153720530816598048, 22726356619916320032, 64, 43887446248657992256, 5787213762684850240, 29693000418703747648, 307441061633196096, 8559225092413536832, 24571639864377806912, 128, 50881404349896881280, 48467915672788803712, 59386000837407495296, 614882123266392192, 17118450184827073664, 12249791581336510592, 71558576963501249664, 256, 64869320552374659328, 23148855050739400960, 8091537232557680896, 1229764246532784384, 71130388517073250560, 24499583162673021184, 69330177632164292864, 18519083147019157760, 512, 19058176662492008960, 9404221954059698688, 53076562612534465024, 2459528493065568768, 31580312591889191424, 48999166325346042368, 27979890822071276032, 144678146619212288, 1196910083757953536, 1024, 1222865177564914688, 18808443908119397376, 69259637077649826816, 4919056986131137536, 26267137036359279616, 24211356355853878272, 55959781644142552064, 289356293238424576, 39287308314935010304, 23436825993434694656]

theorem wordBit_xor (a b n : Nat) : bit (a ^^^ b) n = bit a n + bit b n := by
  simp only [bit,Nat.testBit_xor]
  cases a.testBit n <;> cases b.testBit n <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem columns_match : ∀ i j : Fin 66, M i j = bit columnWords[j.val]! i.val := by
  change ∀ i j : Fin 66, matCoeff (orderIndex i) (ij j) = bit columnWords[j.val]! i.val
  decide +kernel

def columnSum (l : List (Fin 66)) (j : Fin 66) : Nat :=
  l.foldr (fun k s => if inverseWords[j.val]!.testBit k.val then columnWords[k.val]! ^^^ s else s) 0

theorem bit_columnSum (l : List (Fin 66)) (i j : Fin 66) :
    bit (columnSum l j) i.val = (l.map fun k => M i k * invM k j).sum := by
  induction l with
  | nil => simp [bit,columnSum]
  | cons x l ih =>
    change bit (if inverseWords[j.val]!.testBit x.val then columnWords[x.val]! ^^^ columnSum l j
      else columnSum l j) i.val = M i x * bit inverseWords[j.val]! x.val + _
    change bit (if inverseWords[j.val]!.testBit x.val then columnWords[x.val]! ^^^ columnSum l j
      else columnSum l j) i.val = M i x * bit inverseWords[j.val]! x.val +
      (l.map fun k => M i k * invM k j).sum
    cases h : inverseWords[j.val]!.testBit x.val
    · have hf : bit inverseWords[j.val]! x.val = 0 := by simp [bit,h]
      simpa only [Bool.false_eq_true,ite_false,hf,mul_zero,zero_add] using ih
    · have ht : bit inverseWords[j.val]! x.val = 1 := by simp [bit,h]
      simp only [ite_true, wordBit_xor,ht,mul_one, ih, ← columns_match i x]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem inverse_checked : ∀ j : Fin 66, columnSum (List.finRange 66) j = 1 <<< j.val := by decide +kernel

theorem matrix_unit : IsUnit M := by
  apply (Matrix.isUnit_iff_isUnit_det M).mpr
  apply Matrix.isUnit_det_of_right_inverse (A := M) (B := invM)
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_def,← bit_columnSum, inverse_checked]
  simp [bit,Nat.one_shiftLeft,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

end PlaneCurveJet

end

section

open Polynomial
namespace PlaneCurveJet
open PlaneCurveIncidence
noncomputable section

variable {A : Type} [CommRing A]

def moments (h : A[X]) : Matrix (Fin 66) (Fin 66) A :=
  Matrix.of fun r j => (h^(ij j).1 * X^(ij j).2).coeff (orderIndex r)

theorem order_bounded (r : Fin 66) : orderIndex r < 68 := by
  unfold orderIndex; split <;> omega

theorem tags_bounded : ∀ p ∈ tags, p.1.1 < 12 := by decide
theorem ij_bounded : ∀ j, (ij j).1 < 12 := by decide

theorem word_correct {a b n : Nat} (ha : a < 12) (hn : n < 68) :
    (branchPoly^a * X^b).coeff n = matCoeff n (a,b) := by
  rw [coeff_mul_X_pow']
  unfold matCoeff
  by_cases h : b ≤ n
  · simpa only [h,if_true] using power_coeff ⟨a,ha⟩ ⟨n-b,by omega⟩
  · simp [h]

theorem moments_special : moments branchPoly = M := by
  ext r j
  exact word_correct (ij_bounded j) (order_bounded r)

theorem moments_congr (f g : A[X]) (h : X^68 ∣ f-g) : moments f = moments g := by
  ext r j
  have hp := h.trans (sub_dvd_pow_sub_pow f g (ij j).1)
  have hx : X^68 ∣ (f^(ij j).1-g^(ij j).1)*X^(ij j).2 := dvd_mul_of_dvd_left hp _
  rw [sub_mul] at hx
  exact sub_eq_zero.mp (by simpa [coeff_sub,moments] using X_pow_dvd_iff.mp hx _ (order_bounded r))

theorem map_moments {B : Type} [CommRing B] (ρ : A →+* B) (h : A[X]) :
    (moments h).map ρ = moments (h.map ρ) := by
  ext r j
  change ρ ((h^_ * X^_).coeff _) = ((h.map ρ)^_ * X^_).coeff _
  rw [← coeff_map]
  simp

theorem chart_eval_formula (z : Fin 108 → A) (h : A[X]) :
    (chart z).eval h = (tags.map fun ((a,b),j) => C (z (varIndex j)) * (h^a * X^b)).sum := by
  unfold chart
  generalize tags = l
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨⟨a,b⟩,j⟩ := p
    simp only [List.map_cons,List.sum_cons,eval_add,ih,eval_monomial]
    rw [← C_mul_X_pow_eq_monomial]
    ring

def rawValue (n : Nat) : ZMod 2 :=
  (tags.map fun p => ((base (varIndex p.2) : Int) : ZMod 2) * matCoeff n p.1).sum

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem binary_checks : ∀ n : Fin 68, rawValue n.val = 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_chart_zero : X^68 ∣ (chart (fun i => (base i : ZMod 2))).eval branchPoly := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [chart_eval_formula,coeff_list_sum_map,← binary_checks ⟨n,hn⟩]
  unfold rawValue
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨⟨a,b⟩,j⟩ h
  simp only [coeff_C_mul]
  rw [word_correct (tags_bounded _ h) hn]

end
end PlaneCurveJet

end

section

open Polynomial Matrix
namespace PlaneCurveJet
noncomputable section
variable {K : Type} [Field K]

def substBranch (h : K[X]) : MvPolynomial (Fin 3) K →+* K[X] :=
  MvPolynomial.eval₂Hom C ![h,X,1]

def atWitness : MvPolynomial (Fin 3) K →+* K := MvPolynomial.eval ![0,1,1]

theorem branch_monomial (h : K[X]) (m : Fin 3 →₀ Nat) (c : K) :
    substBranch h (MvPolynomial.monomial m c) = C c * (h^(m 0) * X^(m 1)) := by
  simp only [substBranch, MvPolynomial.eval₂Hom_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ]

theorem witness_monomial (m : Fin 3 →₀ Nat) (c : K) :
    atWitness (MvPolynomial.monomial m c) = c * (0:K)^(m 0) := by
  simp only [atWitness, MvPolynomial.eval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ]

theorem ij_cover (a b : Nat) (h : a+b ≤ 10) : ∃ j : Fin 66, ij j = (a,b) := by
  have tab : ∀ r s : Fin 11, r.val+s.val ≤ 10 → ∃ j : Fin 66, ij j = (r.val,s.val) := by decide +kernel
  exact tab ⟨a,by omega⟩ ⟨b,by omega⟩ h

theorem small_monomial {p : MvPolynomial (Fin 3) K} (hp : p.totalDegree ≤ 10)
    {m : Fin 3 →₀ Nat} (hm : m ∈ p.support) : m 0 + m 1 ≤ 10 := by
  have h := (MvPolynomial.le_totalDegree hm).trans hp
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  change m 0 + (m 1 + m 2) ≤ 10 at h
  omega

theorem detect (h : K[X]) (hm : IsUnit (moments h)) (p : MvPolynomial (Fin 3) K)
    (hd : p.totalDegree ≤ 10) (hz : X^68 ∣ substBranch h p) : atWitness p = 0 := by
  classical
  let β (j : Fin 66) := (0:K)^(ij j).1
  obtain ⟨M,eM⟩ := hm
  let w := β ᵥ* (↑M⁻¹ : Matrix (Fin 66) (Fin 66) K)
  have hw : w ᵥ* moments h = β := by simp [w,← eM]
  let L (f : K[X]) := ∑ r : Fin 66, w r * f.coeff (orderIndex r)
  have lm (m : Fin 3 →₀ Nat) (c : K) (hc : m 0 + m 1 ≤ 10) :
      L (substBranch h (MvPolynomial.monomial m c)) = atWitness (MvPolynomial.monomial m c) := by
    obtain ⟨j,hj⟩ := ij_cover _ _ hc
    have hc' := congrFun hw j
    change (∑ r : Fin 66, w r * (h^(ij j).1 * X^(ij j).2).coeff (orderIndex r)) = (0:K)^(ij j).1 at hc'
    rw [hj] at hc'
    rw [branch_monomial,witness_monomial]
    unfold L
    simp only [coeff_C_mul]
    rw [← hc',Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have he : L (substBranch h p) = atWitness p := by
    conv_lhs => rw [p.as_sum,map_sum]
    conv_rhs => rw [p.as_sum,map_sum]
    simp only [L,finsetSum_coeff,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    exact lm _ _ (small_monomial hd hm)
  rw [← he]
  exact Finset.sum_eq_zero (fun r _ => by rw [X_pow_dvd_iff.mp hz _ (order_bounded r),mul_zero])

theorem one_factor_vanishes (n : Nat) (f g : K[X]) (h : X^(n+n) ∣ f*g) : X^n ∣ f ∨ X^n ∣ g := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  have ph := Polynomial.le_rootMultiplicity_iff (p := f) hf (a := 0) (n := n)
  have pg := Polynomial.le_rootMultiplicity_iff (p := g) hg (a := 0) (n := n)
  have pp := Polynomial.le_rootMultiplicity_iff (p := f*g) (mul_ne_zero hf hg) (a := 0) (n := n+n)
  simp only [map_zero,sub_zero] at ph pg pp
  rw [← ph,← pg]
  have hh := pp.mpr h
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hf hg)] at hh
  omega

end
end PlaneCurveJet

end

section

open Polynomial
namespace PlaneCurveJet
open PlaneCurveIncidence
noncomputable section

variable {K : Type} [Field K]
def homogeneousExp (i j : Nat) : Fin 3 →₀ Nat :=
  Finsupp.equivFunOnFinite.symm ![i,j,11-i-j]
@[simp] theorem exp_at (i j : Nat) (a : Fin 3) : homogeneousExp i j a = ![i,j,11-i-j] a := rfl

def form (z : Fin 108 → K) : MvPolynomial (Fin 3) K :=
  (tags.map fun ((i,j),t) => MvPolynomial.monomial (homogeneousExp i j) (z (varIndex t))).sum

theorem withinDegree : ∀ p ∈ tags, p.1.1 + p.1.2 ≤ 11 := by decide

theorem form_homogeneous (z : Fin 108 → K) : (form z).IsHomogeneous 11 := by
  unfold form
  have ht := withinDegree
  generalize tags = l at ht ⊢
  induction l with
  | nil => exact MvPolynomial.isHomogeneous_zero _ _ _
  | cons p l ih =>
    obtain ⟨⟨i,j⟩,k⟩ := p
    simp only [List.map_cons,List.sum_cons]
    apply MvPolynomial.IsHomogeneous.add
    · apply MvPolynomial.isHomogeneous_monomial
      have hh : i+j ≤ 11 := ht ((i,j),k) (by simp)
      rw [Finsupp.degree_eq_sum]
      simp [Fin.sum_univ_succ]
      omega
    · apply ih
      exact fun p hp => ht p (List.mem_cons_of_mem _ hp)

theorem form_branch (z : Fin 108 → K) (h : K[X]) : substBranch h (form z) = (chart z).eval h := by
  rw [chart_eval_formula,form]
  generalize tags = l
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨⟨i,j⟩,k⟩ := p
    simp [ih,branch_monomial]

theorem form_witness (z : Fin 108 → K) :
    atWitness (form z) = (tags.map fun p => z (varIndex p.2) * (0:K)^p.1.1).sum := by
  unfold form
  generalize tags = l
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨⟨i,j⟩,k⟩ := p
    simp [ih,witness_monomial]

theorem nonunit_degree {g : MvPolynomial (Fin 3) K} (hg : g ≠ 0) (hn : ¬ IsUnit g) :
    0 < g.totalDegree := by
  by_contra! h
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : g.coeff 0 ≠ 0 := fun hz => hg (by simpa [hz] using he)
  exact hn (he ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)

set_option maxRecDepth 30000 in
theorem irreducible_from_branch (F : MvPolynomial (Fin 3) K) (h : K[X])
    (hd : F.IsHomogeneous 11) (hw : atWitness F ≠ 0)
    (hb : X^(68+68) ∣ substBranch h F) (hm : IsUnit (moments h)) : Irreducible F := by
  have hF : F ≠ 0 := fun e => hw (by rw [e,map_zero])
  have degree : F.totalDegree = 11 := hd.totalDegree hF
  constructor
  · intro hu
    obtain ⟨G,eq⟩ := hu.exists_right_inv
    have hG : G ≠ 0 := fun e => by simp [e] at eq
    have dd := congrArg MvPolynomial.totalDegree eq
    rw [MvPolynomial.totalDegree_mul_of_isDomain hF hG, degree] at dd
    simp at dd
  · intro G H he
    by_contra! hn
    obtain ⟨ng,nh⟩ := hn
    have hGH : G * H ≠ 0 := he ▸ hF
    obtain ⟨g0,h0⟩ := mul_ne_zero_iff.mp hGH
    have gd := nonunit_degree g0 ng
    have hh := nonunit_degree h0 nh
    rw [he,MvPolynomial.totalDegree_mul_of_isDomain g0 h0] at degree
    rw [he,map_mul] at hb hw
    rcases one_factor_vanishes (K := K) 68 (substBranch h G) (substBranch h H) hb with hG|hH
    · exact hw (by rw [detect h hm G (by omega) hG,zero_mul])
    · exact hw (by rw [detect h hm H (by omega) hH,mul_zero])

end
end PlaneCurveJet

end

section

open MvPolynomial
namespace PlaneCurveHessian
open PlaneCurveJet PlaneCurveIncidence

structure Weight where
  x : Nat
  y : Nat
  c : Int
deriving Inhabited
def exponent (p : Nat × Nat) (a : Fin 3) : Nat := ![p.1,p.2,11-p.1-p.2] a
def once (p : Nat × Nat) (b k : Fin 3) := exponent p k - (if b = k then 1 else 0)
def twice (p : Nat × Nat) (a b k : Fin 3) := once p b k - (if a = k then 1 else 0)
def factor (p : Nat × Nat) (a b : Fin 3) := exponent p b * once p b a
def low (d : Fin 6) : Nat × Nat := (mons 2)[d.val]!
def countLow (p : Nat × Nat) (d : Fin 6) :=
  if (low d).1 ≤ p.1 ∧ (low d).2 ≤ p.2 then binom p.1 (low d).1 * binom p.2 (low d).2 else 0

def weights (a b : Fin 3) (d : Fin 6) : Weight :=
  let O : Weight := ⟨0,0,0⟩
  match a.val,b.val with
  | 0,0 => ![O,O,O,O,O,⟨0,0,2⟩] d
  | 0,1 | 1,0 => ![O,O,O,O,⟨0,0,1⟩,O] d
  | 1,1 => ![O,O,O,⟨0,0,2⟩,O,O] d
  | 0,2 | 2,0 => ![O,O,⟨0,0,10⟩,O,⟨0,1,-1⟩,⟨1,0,-2⟩] d
  | 1,2 | 2,1 => ![O,⟨0,0,10⟩,O,⟨0,1,-2⟩,⟨1,0,-1⟩,O] d
  | _,_ => ![⟨0,0,110⟩,⟨0,1,-20⟩,⟨1,0,-20⟩,⟨0,2,2⟩,⟨1,1,2⟩,⟨2,0,2⟩] d

def multiplier (p : Nat × Nat) (a b : Fin 3) (d : Fin 6) : Int :=
  (weights a b d).c * countLow p d


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finite_rules : ∀ p ∈ mons 11, ∀ a b : Fin 3,
    ((List.finRange 6).map (multiplier p a b)).sum = (factor p a b : Int) ∧
    ∀ d : Fin 6, multiplier p a b d ≠ 0 →
      (weights a b d).x + (p.1-(low d).1) = twice p a b 0 ∧
      (weights a b d).y + (p.2-(low d).2) = twice p a b 1 := by decide +kernel

variable {K : Type} [Field K]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wval (a b : Fin 3) (d : Fin 6) (u v : K) :=
  ((weights a b d).c : K)*u^(weights a b d).x*v^(weights a b d).y

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def lval (p : Nat × Nat) (c u v : K) (d : Fin 6) :=
  c * (countLow p d : K) * u^(p.1-(low d).1) * v^(p.2-(low d).2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem weighted_term (p : Nat × Nat) (hp : p ∈ mons 11) (a b : Fin 3)
    (c u v : K) (d : Fin 6) :
    wval a b d u v * lval p c u v d =
      (multiplier p a b d : K) * (c*u^(twice p a b 0)*v^(twice p a b 1)) := by
  calc
    _ = (multiplier p a b d : K) * (c*u^((weights a b d).x + (p.1-(low d).1))*
          v^((weights a b d).y + (p.2-(low d).2))) := by
            simp only [wval,lval,multiplier,Int.cast_mul,Int.cast_natCast,pow_add]
            ring
    _ = _ := by
      by_cases hc : multiplier p a b d = 0
      · simp [hc]
      · obtain ⟨hx,hy⟩ := (finite_rules p hp a b).2 d hc
        rw [hx,hy]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem morph_one (p : Nat × Nat) (hp : p ∈ mons 11) (a b : Fin 3) (c u v : K) :
    eval ![u,v,1] (pderiv a (pderiv b (monomial (homogeneousExp p.1 p.2) c))) =
      ∑ d : Fin 6, wval a b d u v * lval p c u v d := by
  simp_rw [weighted_term p hp]
  rw [← Finset.sum_mul, Fin.sum_univ_def]
  have h := congrArg (fun i : Int => (i : K)) (finite_rules p hp a b).1
  simp only [Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_natCast] at h
  rw [h]
  simp only [pderiv_monomial, eval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ, Finsupp.single_apply, twice,once,exponent,factor, eq_comm]
  <;> ring

end PlaneCurveHessian

end

section

namespace PlaneCurveHessian
open PlaneCurveIncidence PlaneCurveJet MvPolynomial
variable {K : Type} [Field K]

theorem sum_low (z : Fin 108 → K) (u v : K) (d : Fin 6) :
    hasseAt z (low d).1 (low d).2 u v =
      (tags.map fun p => lval p.1 (z (varIndex p.2)) u v d).sum := by
  unfold hasseAt tags
  generalize (mons 11).zipIdx = l
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨⟨i,j⟩,n⟩ := p
    by_cases hx : (low d).1 ≤ i <;> by_cases hy : (low d).2 ≤ j <;>
      simp [hx,hy,lval,countLow,mul_assoc] <;>
      simpa [lval,countLow,mul_assoc] using ih

theorem hessian_from_low (z : Fin 108 → K) (u v : K)
    (hz : ∀ d : Fin 6, hasseAt z (low d).1 (low d).2 u v = 0) (a b : Fin 3) :
    eval ![u,v,1] (pderiv a (pderiv b (form z))) = 0 := by
  have eqn : eval ![u,v,1] (pderiv a (pderiv b (form z))) =
      ∑ d : Fin 6, wval a b d u v * (tags.map fun p => lval p.1 (z (varIndex p.2)) u v d).sum := by
    unfold form
    have hmem : ∀ p ∈ tags, p.1 ∈ mons 11 := by decide
    generalize tags = l at hmem ⊢
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨⟨i,j⟩,k⟩ := p
      have hp := hmem ((i,j),k) (by simp)
      have hl := ih (fun x h => hmem x (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,map_add,hl,mul_add,Finset.sum_add_distrib]
      rw [morph_one (i,j) hp a b]
  rw [eqn]
  apply Finset.sum_eq_zero
  intro d _
  rw [← sum_low,hz,mul_zero]

theorem marked_projective {u v : Fin 15 → K} (hu : Function.Injective u) :
    (∀ i, (![u i,v i,1] : Fin 3 → K) ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ c : K, (![u i,v i,1] : Fin 3 → K) ≠ c • ![u j,v j,1]) := by
  constructor
  · intro i h
    have e := congrFun h (2 : Fin 3)
    exact one_ne_zero e
  · intro i j hij c h
    have e := congrFun h (2 : Fin 3)
    change 1 = c * 1 at e
    have ec : c = 1 := by simpa using e.symm
    rw [ec,one_smul] at h
    exact hij (hu (congrFun h (0 : Fin 3)))

end PlaneCurveHessian

end

section

namespace PlaneCurveJet
open PlaneCurveIncidence Polynomial
noncomputable section

def reduction : ℤ_[2] →+* ZMod 2 := PadicInt.toZModPow 1
def binaryBase (i : Fin 108) : ZMod 2 := base i

theorem from_reduction {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B)
    (z : Fin 108 → A) (h : A[X]) (n : Nat) (hh : X^n ∣ (chart z).eval h) :
    X^n ∣ (chart (fun i => ρ (z i))).eval (h.map ρ) := by
  let ψ : A[X] →+* B[X] := Polynomial.mapRingHom ρ
  have e := map_dvd ψ hh
  have ee : ψ ((chart z).eval h) = (chart (fun i => ρ (z i))).eval (h.map ρ) := by
    rw [← map_chart]
    exact ((chart z).eval_map_apply ψ h).symm
  rw [ee,map_pow] at e
  simpa [ψ] using e

theorem derivative_binary : binaryBase 2 = 1 := by decide +kernel

theorem witness_binary : (tags.map fun p => binaryBase (varIndex p.2) * (0 : ZMod 2)^p.1.1).sum = 1 := by decide +kernel

theorem padic_witness (z : Fin 108 → ℤ_[2]) (hz : ∀ i, reduction (z i) = binaryBase i) :
    (tags.map fun p => z (varIndex p.2) * (0 : ℤ_[2])^p.1.1).sum ≠ 0 := by
  intro h
  have e := congrArg reduction h
  simp only [map_list_sum,List.map_map,Function.comp_def,map_mul,map_pow,map_zero,hz] at e
  exact one_ne_zero (witness_binary.symm.trans e)


set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
theorem lift_irreducible (matrix_unit : IsUnit M) {K : Type} [Field K] (φ : ℤ_[2] →+* K) (hi : Function.Injective φ)
    (z : Fin 108 → ℤ_[2]) (h0 : z 0 = 0)
    (hz : ∀ i, reduction (z i) = binaryBase i) :
    Irreducible (form fun i => φ (z i)) := by
  have hzfun := funext hz
  have ker : RingHom.ker reduction = IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [reduction,PadicInt.ker_toZModPow,PadicInt.maximalIdeal_eq_span_p]
    simp
  have hu : IsUnit (z 2) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← ker,RingHom.mem_ker,hz,derivative_binary]
    exact one_ne_zero
  obtain ⟨h, hh, hdiv⟩ := PlaneCurveBranch.implicit_jet (chart z)
    (by rw [chart_origin,h0]) (by rwa [chart_derivative]) 135
  have hmod : X^(135+1) ∣ (chart binaryBase).eval (h.map reduction) := by
    rw [← hzfun]
    exact from_reduction reduction z h 136 hdiv
  have h68 : X^68 ∣ (chart binaryBase).eval (h.map reduction) :=
    (pow_dvd_pow (X : (ZMod 2)[X]) (show 68 ≤ 136 by decide)).trans hmod
  have hr : X^68 ∣ h.map reduction - branchPoly := by
    apply PlaneCurveBranch.unique_jet (chart binaryBase) 68 _ _ _ _ _ h68 base_chart_zero
    · simp [coeff_map,hh]
    · exact (coeff_branch (0 : Fin 68)).trans (by decide +kernel)
    · rw [chart_derivative,derivative_binary]; exact one_ne_zero
  have hd : (moments h).det ≠ 0 := by
    have hm : (moments h).map reduction = M := (map_moments reduction h).trans ((moments_congr _ _ hr).trans moments_special)
    intro he
    have e := congrArg reduction he
    rw [RingHom.map_det,map_zero] at e
    change ((moments h).map reduction).det = 0 at e
    rw [hm] at e
    exact ((Matrix.isUnit_iff_isUnit_det M).mp matrix_unit).ne_zero e
  have hm : IsUnit (moments (h.map φ)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← map_moments]
    change (φ.mapMatrix (moments h)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun he => hd (hi (he.trans (map_zero φ).symm))
  apply irreducible_from_branch _ (h.map φ) (form_homogeneous _) _ _ hm
  · rw [form_witness]
    intro he
    apply padic_witness z hz
    apply hi
    simpa only [map_list_sum,List.map_map,Function.comp_def,map_mul,map_pow,map_zero] using he
  · rw [form_branch]
    exact from_reduction φ z h 136 hdiv

end
end PlaneCurveJet

end

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_98438.main := by
  obtain ⟨z,h0,hr,hz⟩ := PlaneCurveFixed.normalizedLift
  obtain ⟨f⟩ := PlaneCurveComplex.into_complex (ℚ_[2]) PlaneCurveComplex.padic_card
  let φ := f.comp (algebraMap ℤ_[2] ℚ_[2])
  have hi : Function.Injective φ := f.injective.comp (IsFractionRing.injective ℤ_[2] ℚ_[2])
  obtain ⟨u,v,hu,hl⟩ := PlaneCurveIncidence.marked_roots φ hi z hr hz
  obtain ⟨hP,hQ⟩ := PlaneCurveHessian.marked_projective (v := v) hu
  exact ⟨PlaneCurveJet.form (fun i => φ (z i)),PlaneCurveJet.form_homogeneous _,
    PlaneCurveJet.lift_irreducible PlaneCurveJet.matrix_unit φ hi z h0 hr,
    fun i => ![u i,v i,1], hP,hQ,
    fun i => PlaneCurveHessian.hessian_from_low _ _ _ (hl i)⟩
