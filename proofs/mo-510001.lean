import OMAStatements.S_mo_510001
import Mathlib
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! ## NegativeFifth -/
section

namespace Mo510001.NegativeModel
open Matrix

abbrev Six := Fin 6
abbrev Block (R : Type) := Matrix Six Six R
def size : ℤ := 65536
def tiltDenominator : ℤ := 64000 * size
def commonProduct : ℤ :=
  ([-5,-3,-1,1,3,5] : List ℤ).foldl (fun p r => p * (tiltDenominator + r)) 1
def gramDenominator : ℤ := 1280 * commonProduct
def blockDenominator : ℤ := gramDenominator * 1600 * size

/-- Bit zero chooses +1. Bit one chooses -1. -/
def sign (pattern coordinate : ℕ) : ℤ :=
  if pattern.testBit coordinate then -1 else 1

def sumSigns (s : ℕ) : ℤ :=
  ((List.range 5).map (sign s)).sum

def cycleBias (s : ℕ) : ℤ :=
  ((List.range 4).map (fun j => sign s j * sign s (j + 1))).sum -
  sign s 4 * sign s 0

def markedSign (s : ℕ) (i : Six) : ℤ :=
  if i.val = 0 then 1 else sign s (i.val - 1)

def gramEntry (i j : Six) : ℤ :=
  (if i.val = 0 ∧ j.val = 0 then 640 * commonProduct else 0) +
  ((List.range 32).map fun s =>
    (20 + 2 * cycleBias s + sumSigns s) *
    tiltDenominator * (commonProduct / (tiltDenominator + sumSigns s)) *
    markedSign s i * markedSign s j).sum

/-- Evaluate a matrix into finite row arrays, retaining ordinary matrix multiplication. -/
def tabulate {R : Type} (m : Block R) : Block R :=
  let a := Vector.ofFn fun i : Six => Vector.ofFn fun j : Six => m i j
  fun i j => a[i.val][j.val]

theorem tabulate_eq {R : Type} (m : Block R) : tabulate m = m := by
  ext i j
  simp [tabulate]

def gram : Block ℤ := tabulate gramEntry

def zeroFrequency : Block ℤ :=
  tabulate fun i j => gram i j * (if j.val = 0 then 1600 * size else 1)

def otherFrequency (s : ℕ) : Block ℤ :=
  tabulate fun i j => if i.val = 0 ∨ j.val = 0 then 0
    else gram i j * sign s (j.val - 1)

def multiplicity (s : ℕ) : ℤ :=
  if ((List.range 5).map (sign s)).prod = 1 then
    size * (size - 1) / 16 + (if s = 0 then size - 1 else 0)
  else 0

def traceFive (m : Block ℤ) : ℤ :=
  let square := tabulate (m * m)
  let fourth := tabulate (square * square)
  Matrix.trace (fourth * m)

theorem traceFive_eq (m : Block ℤ) : traceFive m = Matrix.trace (m ^ 5) := by
  simp only [traceFive, tabulate_eq]
  congr 1
  simp [pow_succ, mul_assoc]

def totalNumerator : ℤ :=
  traceFive zeroFrequency +
  ((List.range 32).map fun s =>
    if multiplicity s = 0 then 0 else multiplicity s * traceFive (otherFrequency s)).sum

/-- The fifth trace of the normalized rational block model, with its
trivial eigenvalue still included. -/
def modelMoment : ℚ :=
  (totalNumerator : ℚ) / (blockDenominator : ℚ)^5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem negative_numerator : totalNumerator < blockDenominator ^ 5 := by
  decide +kernel

theorem denominator_pos : 0 < blockDenominator := by decide +kernel

theorem modelMoment_lt_one : modelMoment < 1 := by
  have h : (totalNumerator : ℚ) < (blockDenominator : ℚ)^5 := by
    exact_mod_cast negative_numerator
  have hd : (0 : ℚ) < blockDenominator := by exact_mod_cast denominator_pos
  simpa only [modelMoment, div_lt_one (pow_pos hd 5)] using h

def normalized (m : Block ℤ) : Block ℚ :=
  (blockDenominator : ℚ)⁻¹ • m.map (Int.castRingHom ℚ)

theorem trace_normalized (m : Block ℤ) :
    Matrix.trace (normalized m ^ 5) = (traceFive m : ℚ) / (blockDenominator : ℚ)^5 := by
  rw [normalized, smul_pow, Matrix.trace_smul, ← Matrix.map_pow, traceFive_eq,
    ← AddMonoidHom.map_trace (Int.castRingHom ℚ)]
  simp [div_eq_mul_inv, mul_comm]

private theorem trace_sum (patterns : List ℕ) :
    (patterns.map (fun s => (multiplicity s : ℚ) *
      Matrix.trace (normalized (otherFrequency s) ^ 5))).sum =
    (((patterns.map fun s => if multiplicity s = 0 then (0 : ℤ) else
        multiplicity s * traceFive (otherFrequency s)).sum : ℤ) : ℚ) /
        (blockDenominator : ℚ)^5 := by
  induction patterns with
  | nil => simp
  | cons s tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, trace_normalized]
    by_cases h : multiplicity s = 0
    · simp [h]
    · simp [h, add_div, mul_div_assoc]

/-- Exact strict inequality for the weighted sum of rational matrix traces. -/
theorem block_traces_lt_one :
    Matrix.trace (normalized zeroFrequency ^ 5) +
      ((List.range 32).map fun s => (multiplicity s : ℚ) *
        Matrix.trace (normalized (otherFrequency s) ^ 5)).sum < 1 := by
  rw [trace_sum, trace_normalized, ← add_div]
  simpa only [modelMoment, totalNumerator, Int.cast_add] using modelMoment_lt_one

/-- In the mixture there is one inactive marker of mass one half.
The combined active state z has mass (20 + 2 C(z) + Σz)/1280. -/
def tiltedGram (i j : Six) : ℚ :=
  (if i.val = 0 ∧ j.val = 0 then 1/2 else 0) +
  ((List.range 32).map fun s =>
    ((20 + 2 * cycleBias s + sumSigns s : ℤ) : ℚ) / 1280 *
    (markedSign s i : ℚ) * (markedSign s j : ℚ) /
    (1 + (sumSigns s : ℚ) / (40^3 * (size : ℚ)))).sum

def frequencyScale : ℚ := (40^2 * (size : ℚ))⁻¹

def principalBlock : Block ℚ :=
  fun i j => tiltedGram i j * (if j.val = 0 then 1 else frequencyScale)

def signedBlock (s : ℕ) : Block ℚ :=
  fun i j => if i.val = 0 ∨ j.val = 0 then 0 else
    tiltedGram i j * (sign s (j.val - 1) : ℚ) * frequencyScale

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem gram_scaled :
    ∀ i j : Six, (gram i j : ℚ) / (gramDenominator : ℚ) = tiltedGram i j := by
  decide +kernel

private theorem factors :
    (blockDenominator : ℚ)⁻¹ = (gramDenominator : ℚ)⁻¹ * frequencyScale := by
  decide +kernel

theorem principal_normalized : normalized zeroFrequency = principalBlock := by
  ext i j
  change (blockDenominator : ℚ)⁻¹ * ((zeroFrequency i j : ℤ) : ℚ) =
      tiltedGram i j * (if j.val = 0 then 1 else frequencyScale)
  have he : zeroFrequency i j = gram i j *
      (if j.val = 0 then 1600 * size else 1) := by
    exact congrFun (congrFun (tabulate_eq _) i) j
  rw [he, ← gram_scaled, factors]
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte, Int.cast_mul, mul_one]
    have ht : frequencyScale * ((1600 : ℤ) * size : ℤ) = (1 : ℚ) := by decide +kernel
    calc
      _ = ((gram i j : ℚ) / (gramDenominator : ℚ)) *
          (frequencyScale * ((1600 : ℤ) * size : ℤ)) := by
            push_cast
            simp only [div_eq_mul_inv]
            ring
      _ = _ := by rw [ht, mul_one]
  · simp [hj, div_eq_mul_inv, mul_comm, mul_assoc]

theorem signed_normalized (s : ℕ) : normalized (otherFrequency s) = signedBlock s := by
  ext i j
  change (blockDenominator : ℚ)⁻¹ * ((otherFrequency s i j : ℤ) : ℚ) =
    (if i.val = 0 ∨ j.val = 0 then 0 else
      tiltedGram i j * (sign s (j.val - 1) : ℚ) * frequencyScale)
  have he : otherFrequency s i j =
      (if i.val = 0 ∨ j.val = 0 then 0 else gram i j * sign s (j.val - 1)) := by
    exact congrFun (congrFun (tabulate_eq _) i) j
  rw [he]
  split
  · simp
  · rw [← gram_scaled, factors]
    simp [div_eq_mul_inv, mul_comm, mul_assoc]

/-- Strict deficit of the explicit rational Gram model in its original units. -/
theorem negative_fifth :
    Matrix.trace (principalBlock ^ 5) +
      ((List.range 32).map fun s => (multiplicity s : ℚ) *
        Matrix.trace (signedBlock s ^ 5)).sum < 1 := by
  simpa only [principal_normalized, signed_normalized] using block_traces_lt_one

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem explicit_margin : modelMoment < 1 - 8 / (10 : ℚ)^38 := by
  decide +kernel

theorem negative_fifth_with_margin :
    Matrix.trace (principalBlock ^ 5) +
      ((List.range 32).map fun s => (multiplicity s : ℚ) *
        Matrix.trace (signedBlock s ^ 5)).sum < 1 - 8 / (10 : ℚ)^38 := by
  rw [← principal_normalized]
  simp_rw [← signed_normalized]
  rw [trace_sum, trace_normalized, ← add_div]
  simpa only [modelMoment, totalNumerator, Int.cast_add] using explicit_margin

end Mo510001.NegativeModel



end

/-! ## TagTransfer -/
section

namespace Mo510001.TagTransfer
open Finset Matrix

section Fourier
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable (χ : AddChar F ℚ) (hχ : χ.IsPrimitive)

include hχ

/-- The Fourier multiplier of an unnormalized shifted bilinear character.
Both sides include the row and column tag shifts. -/
theorem chirp_sum (c : F) (hc : c ≠ 0) (x y u v : F) :
    (∑ i : F, ∑ j : F, χ (c * (x-i) * (y-j)) * χ (u*i+v*j)) =
      Fintype.card F * χ (u*x + v*y - u*v/c) := by
  have inner (i : F) :
      (∑ j : F, χ (c*(x-i)*(y-j)) * χ (u*i+v*j)) =
      χ (c*(x-i)*y + u*i) * (if i = x-v/c then (Fintype.card F : ℚ) else 0) := by
    calc
      _ = ∑ j : F, χ (c*(x-i)*y+u*i) * χ (j*(v-c*(x-i))) := by
        apply sum_congr rfl
        intro j _
        rw [← χ.map_add_eq_mul, ← χ.map_add_eq_mul]
        congr 1
        ring
      _ = _ := by
        rw [← mul_sum, χ.sum_mulShift _ hχ]
        have he : v-c*(x-i)=0 ↔ i=x-v/c := by
          constructor
          · intro h
            apply (eq_sub_iff_add_eq).2
            field_simp
            linear_combination h
          · rintro rfl
            field_simp
            ring
        by_cases hi : i=x-v/c
        · simp only [if_pos hi, if_pos (he.mpr hi)]
        · simp only [if_neg hi, if_neg (he.not.mpr hi), Nat.cast_zero]
  simp_rw [inner, mul_ite, mul_zero]
  rw [sum_ite_eq', if_pos (mem_univ _)]
  rw [mul_comm]
  congr 2
  field_simp
  ring

def basisMatrix (χ : AddChar F ℚ) (s : ℤ) : Matrix (F × F) (F × F) ℚ :=
  fun t w => χ ((s : F)*(t.1*w.1 + t.2*w.2))

theorem hadamard_inverse (s : ℤ) (hs : s = 1 ∨ s = -1) :
    basisMatrix χ s * basisMatrix χ (-s) =
      (Fintype.card F : ℚ)^2 • (1 : Matrix (F × F) (F × F) ℚ) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [Matrix.mul_apply, basisMatrix, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Int.cast_neg, Matrix.one_apply]
  have expand (j k : F) :
      χ ((s:F)*(x*j+y*k)) * χ (-(s:F)*(j*u+k*v)) =
      χ (j*((s:F)*(x-u))) * χ (k*((s:F)*(y-v))) := by
    rw [← χ.map_add_eq_mul, ← χ.map_add_eq_mul]
    congr 1; ring
  simp_rw [expand, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [χ.sum_mulShift _ hχ, χ.sum_mulShift _ hχ]
  have hsn : (s:F) ≠ 0 := by rcases hs with rfl|rfl <;> simp
  by_cases hxu : x=u <;> by_cases hyv : y=v <;>
    simp [hxu,hyv,hsn,sub_eq_zero,Prod.mk.injEq,pow_two]

omit χ hχ in
/-- A nonzero field tag pairs bijectively with all possible products. -/
theorem tag_product_fibers (f : F → ℚ) :
    (∑ u : F, ∑ v : F, f (u*v)) =
        ((Fintype.card F : ℚ)-1)*(∑ w : F, f w) + Fintype.card F * f 0 := by
  classical
  have per (u : F) : (∑ v : F, f (u*v)) =
      if u = 0 then Fintype.card F * f 0 else ∑ w, f w := by
    split_ifs with h
    · simp [h]
    · exact Fintype.sum_equiv (Equiv.mulLeft₀ u h) _ _ (fun _ => rfl)
  simp_rw [per]
  have hsum (u : F) : (if u = 0 then (Fintype.card F : ℚ) * f 0 else ∑ w, f w) =
      (∑ w, f w) + (if u = 0 then Fintype.card F * f 0 - ∑ w, f w else 0) := by
    split <;> simp
  simp_rw [hsum]
  rw [Finset.sum_add_distrib]
  simp [nsmul_eq_mul]
  ring

end Fourier

section Transfer
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def tagged (G : Matrix I I ℚ) (K : I → Matrix J J ℚ) : Matrix (I × J) (I × J) ℚ :=
  fun x y => G x.1 y.1 * K y.1 x.2 y.2

def liftTag (H : Matrix J J ℚ) : Matrix (I × J) (I × J) ℚ :=
  fun x y => if x.1 = y.1 then H x.2 y.2 else 0

def sector (G : Matrix I I ℚ) (e : I → J → ℚ) (w : J) : Matrix I I ℚ :=
  fun a b => G a b * e b w

theorem liftTag_mul (H K : Matrix J J ℚ) :
    liftTag (I:=I) H * liftTag K = liftTag (H*K) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [Matrix.mul_apply, liftTag, Fintype.sum_prod_type]
  rw [sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro a' _ hne
    simp [Ne.symm hne]
  · simp

theorem liftTag_one : liftTag (I:=I) (1 : Matrix J J ℚ) = 1 := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [liftTag, Matrix.one_apply, Prod.mk.injEq, ite_and]

theorem intertwine (G : Matrix I I ℚ) (K : I → Matrix J J ℚ) (H : Matrix J J ℚ)
    (e : I → J → ℚ)
    (h : ∀ a x v, (K a * H) x v = H x v * e a v) :
    tagged G K * liftTag H = liftTag H * Matrix.blockDiagonal (sector G e) := by
  ext ⟨a,x⟩ ⟨b,v⟩
  simp only [Matrix.mul_apply, tagged, liftTag, Matrix.blockDiagonal_apply, sector,
    Fintype.sum_prod_type]
  calc
    _ = ∑ z : J, G a b * K b x z * H z v := by
      rw [sum_eq_single b]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    _ = G a b * ((K b * H) x v) := by simp [Matrix.mul_apply,mul_assoc, Finset.mul_sum]
    _ = _ := by
      rw [h, sum_eq_single a]
      · simp [mul_ite, mul_left_comm]
      · intro i _ hi; simp [Ne.symm hi]
      · simp

theorem trace_tagged_pow (G : Matrix I I ℚ) (K : I → Matrix J J ℚ) (H R : Matrix J J ℚ)
    (e : I → J → ℚ) (hHr : H*R=1) (hrH : R*H=1)
    (h : ∀ a x v, (K a * H) x v = H x v * e a v) (p : ℕ) :
    Matrix.trace ((tagged G K)^p) = ∑ w, Matrix.trace ((sector G e w)^p) := by
  let D := Matrix.blockDiagonal (sector G e)
  let X := tagged G K
  let S := liftTag (I:=I) H
  let U := liftTag (I:=I) R
  have hsu : S * U = 1 := by simp [S,U,liftTag_mul,hHr,liftTag_one]
  have hus : U * S = 1 := by simp [S,U,liftTag_mul,hrH,liftTag_one]
  have hc : X*S=S*D := intertwine G K H e h
  have hc' (n : ℕ) : X^n*S=S*D^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hc, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  calc
    _ = Matrix.trace (X^p * (S*U)) := by rw [hsu,mul_one]
    _ = Matrix.trace (S * (D^p * U)) := by rw [←mul_assoc,hc',mul_assoc]
    _ = Matrix.trace (D^p) := by rw [Matrix.trace_mul_comm, mul_assoc,hus,mul_one]
    _ = _ := by rw [show D^p = Matrix.blockDiagonal ((sector G e)^p) from
                    (Matrix.blockDiagonal_pow _ _).symm, Matrix.trace_blockDiagonal]; rfl

end Transfer

section FieldTransfer
variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
variable (χ : AddChar F ℚ)

def shiftKernel (scale : ℚ) (c : Option F) : Matrix (F × F) (F × F) ℚ :=
  fun t z => match c with
    | none => (Fintype.card F : ℚ)⁻¹ ^ 2
    | some k => ((Fintype.card F : ℚ)⁻¹ ^ 2 * scale) *
        χ (k * (t.1-z.1) * (t.2-z.2))

def multiplier (scale : ℚ) (c : Option F) (w : F × F) : ℚ :=
  match c with
  | none => if w = (0,0) then 1 else 0
  | some k => scale / (Fintype.card F : ℚ) * χ (-w.1*w.2/k)

theorem shift_eigen (hχ : χ.IsPrimitive) (scale : ℚ) (c : Option F)
    (hc : ∀ k, c = some k → k ≠ 0) (t w : F × F) :
    (shiftKernel χ scale c * basisMatrix χ 1) t w =
      basisMatrix χ 1 t w * multiplier χ scale c w := by
  rcases t with ⟨x,y⟩; rcases w with ⟨u,v⟩
  have hn : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  cases c with
  | none =>
    simp only [Matrix.mul_apply, shiftKernel, basisMatrix, multiplier, Int.cast_one,
      one_mul, Fintype.sum_prod_type, χ.map_add_eq_mul]
    simp_rw [←mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, χ.sum_mulShift u hχ, χ.sum_mulShift v hχ]
    by_cases hu : u=0 <;> by_cases hv : v=0 <;>
      simp [hu,hv,hn,Prod.mk.injEq,pow_two]
  | some k =>
    simp only [Matrix.mul_apply, shiftKernel, basisMatrix, multiplier, Int.cast_one,
      one_mul, Fintype.sum_prod_type, mul_assoc]
    simp_rw [← Finset.mul_sum]
    have key := chirp_sum χ hχ k (hc k rfl) x y u v
    have reord (i j : F) : u*i+v*j = i*u+j*v := by ring
    simp only [mul_assoc, reord] at key
    rw [key]
    have hp : x*u+y*v-u*v/k = (x*u+y*v)+(-u*v/k) := by ring
    rw [hp, χ.map_add_eq_mul]
    field_simp

theorem field_trace (hχ : χ.IsPrimitive) (G : Matrix I I ℚ) (scale : ℚ) (c : I → Option F)
    (hc : ∀ a k, c a = some k → k ≠ 0) (p : ℕ) :
    Matrix.trace ((tagged G (fun a => shiftKernel χ scale (c a)))^p) =
      ∑ w, Matrix.trace ((sector G (fun a => multiplier χ scale (c a)) w)^p) := by
  let n : ℚ := Fintype.card F
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast (Fintype.card_ne_zero (α:=F))
  let H := basisMatrix χ 1
  let R := (n^2)⁻¹ • basisMatrix χ (-1)
  have hr : H*R=1 := by
    rw [show H*R = (n^2)⁻¹ • (basisMatrix χ 1 * basisMatrix χ (-(1:ℤ))) from
        Matrix.mul_smul .., hadamard_inverse χ hχ 1 (Or.inl rfl)]
    change (n^2)⁻¹ • (n^2 • (1: Matrix _ _ ℚ)) = _
    rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hn),one_smul]
  have hl : R*H=1 := by
    have t := hadamard_inverse χ hχ (-1) (Or.inr rfl)
    simp only [neg_neg] at t
    rw [show R*H = (n^2)⁻¹ • (basisMatrix χ (-1) * basisMatrix χ 1) from
        Matrix.smul_mul .., t]
    change (n^2)⁻¹ • (n^2 • (1: Matrix _ _ ℚ)) = _
    rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hn),one_smul]
  exact trace_tagged_pow G _ H R _ hr hl (fun a => shift_eigen χ hχ scale (c a) (hc a)) p

/-- Since M already vanishes on the removed columns, erasing the
corresponding rows does not change the trace of any positive power. -/
theorem trace_left_mask {J : Type*} [Fintype J] [DecidableEq J]
    (M P : Matrix J J ℚ) (h : M*P=M) (n : ℕ) :
    Matrix.trace ((P*M)^(n+1)) = Matrix.trace (M^(n+1)) := by
  have hp (k : ℕ) : M^(k+1)*P=M^(k+1) := by
    rw [pow_succ,mul_assoc,h]
  have pm (k : ℕ) : (P*M)^(k+1) = P*M^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ _ (k+1),ih,←mul_assoc (P*_),mul_assoc P _ P,hp,
        mul_assoc,←pow_succ]
  rw [pm,Matrix.trace_mul_comm,hp]

end FieldTransfer
end Mo510001.TagTransfer
end

/-! ## TagSectors -/
section

namespace Mo510001.TagSectors
open Finset Matrix
abbrev K := ZMod 2
abbrev F := GaloisField 2 16
noncomputable instance fieldFintype : Fintype F := Fintype.ofFinite _
noncomputable instance fieldDecEq : DecidableEq F := Classical.decEq _

theorem field_card : Fintype.card F = 65536 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 16 (by decide)]
  decide

abbrev Coords := Fin 4 ⊕ Fin 12

noncomputable def basis : Module.Basis Coords K F :=
  (Module.finBasisOfFinrankEq K F (GaloisField.finrank 2 (n:=16) (by decide))).reindex
    (finSumFinEquiv (m:=4) (n:=12)).symm

noncomputable def dualBasis : Module.Basis Coords K F :=
  (Algebra.traceForm K F).dualBasis (traceForm_nondegenerate K F) basis

noncomputable def coordinates : F ≃ (Fin 4 → K) × (Fin 12 → K) :=
  dualBasis.equivFun.toEquiv.trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem first_coordinate (w : F) (i : Fin 4) :
    (coordinates w).1 i = Algebra.trace K F (basis (Sum.inl i) * w) := by
  change dualBasis.equivFun w (Sum.inl i) = _
  rw [Module.Basis.equivFun_apply]
  change ((Algebra.traceForm K F).dualBasis _ basis).repr w _ = _
  rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, mul_comm]

def bitSign (u : K) : ℚ := if u = 0 then 1 else -1

theorem bitSign_add : ∀ a b : K, bitSign (a+b) = bitSign a * bitSign b := by decide +kernel

noncomputable def traceSign : AddChar F ℚ :=
  AddChar.mk (fun w => bitSign (Algebra.trace K F w)) (by simp [bitSign])
    (fun x y => by simpa using bitSign_add (Algebra.trace K F x) (Algebra.trace K F y))

theorem traceSign_primitive : traceSign.IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  intro h
  let w := coordinates.symm (fun _ => 1, fun _ => 0)
  have hw : (coordinates w).1 0 = 1 := by simp [w]
  have hz : traceSign (basis (Sum.inl 0) * w) = -1 := by
    change bitSign (Algebra.trace K F _) = -1
    rw [← first_coordinate, hw]; decide
  rw [h,AddChar.one_apply] at hz
  norm_num at hz

/-- Four independent trace bits have 2^12 completions in the chosen tag field. -/
theorem tag_fibers (f : (Fin 4 → K) → ℚ) :
    (∑ w : F, f ((coordinates w).1)) = 4096 * ∑ b : Fin 4 → K, f b := by
  calc
    _ = ∑ p : (Fin 4 → K) × (Fin 12 → K), f p.1 :=
      Fintype.sum_equiv coordinates _ _ (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_prod_type, nsmul_eq_mul, ← Finset.mul_sum,
                        ZMod.card]

end Mo510001.TagSectors
end

/-! ## TagModel -/
section

namespace Mo510001.TagModel
open Finset Matrix TagSectors NegativeModel
open TagTransfer

noncomputable def inverseCoefficient (i : Fin 5) : F :=
  if h : i.val < 4 then basis (Sum.inl ⟨i.val,h⟩)
  else ∑ j : Fin 4, basis (Sum.inl j)

def signature (x : Fin 4 → K) (i : Fin 5) : ℚ :=
  if h : i.val < 4 then bitSign (x ⟨i.val,h⟩)
  else bitSign (∑ j : Fin 4, x j)

theorem inverse_twist (i : Fin 5) (w : F) :
    traceSign (inverseCoefficient i * w) = signature (coordinates w).1 i := by
  unfold inverseCoefficient signature
  split
  · change bitSign (Algebra.trace K F _) = _
    rw [← first_coordinate]
  · change bitSign (Algebra.trace K F ((∑ j : Fin 4, basis (Sum.inl j))*w)) = _
    rw [Finset.sum_mul, map_sum]
    simp_rw [← first_coordinate]

theorem coeff_ne (i : Fin 5) : inverseCoefficient i ≠ 0 := by
  intro h
  let bits : Fin 4 → K := fun j => if j.val = i.val % 4 then 1 else 0
  let w := coordinates.symm (bits,fun _ => 0)
  have hx := inverse_twist i w
  rw [h,zero_mul,AddChar.map_zero_eq_one] at hx
  have hw : (coordinates w).1 = bits := by simp [w]
  rw [hw] at hx
  have hn : ∀ j : Fin 5, signature (fun k => if k.val=j.val%4 then 1 else 0) j = -1 := by
    decide +kernel
  rw [show signature bits i = -1 from hn i] at hx
  norm_num at hx

def bitCode (b : Fin 4 → K) : ℕ :=
  (b 0).val + 2*(b 1).val + 4*(b 2).val + 8*(b 3).val + 16*(∑ j, b j).val

theorem code_sign : ∀ (b : Fin 4 → K) (i : Fin 5),
    (sign (bitCode b) i.val : ℚ) = signature b i := by decide +kernel

theorem code_lt : ∀ b : Fin 4 → K, bitCode b < 32 := by decide +kernel

private theorem sum_range_list (n : ℕ) (f : ℕ → ℚ) :
    (∑ s : Fin n, f s.val) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.sum_univ_castSucc,List.range_succ,ih]

def evenSign (s : ℕ) : Bool := ((List.range 5).map (sign s)).prod == 1

theorem code_sum (f : ℕ → ℚ) :
    (∑ b, f (bitCode b)) =
      ∑ s : Fin 32, if evenSign s.val then f s.val else 0 := by
  have one (b : Fin 4 → K) : f (bitCode b) =
      ∑ s : Fin 32, if s=⟨bitCode b,code_lt b⟩ then f s.val else 0 := by simp
  calc
    _ = ∑ b, ∑ s : Fin 32, if s=⟨bitCode b,code_lt b⟩ then f s.val else 0 :=
      Finset.sum_congr rfl (fun b _ => one b)
    _ = ∑ s : Fin 32, (∑ b : Fin 4 → K,
          if s=⟨bitCode b,code_lt b⟩ then (1:ℚ) else 0) * f s.val := by
      rw [sum_comm]
      simp only [sum_mul,ite_mul,one_mul,zero_mul]
    _ = _ := by
      have count : ∀ s : Fin 32, (∑ b : Fin 4 → K,
          if s=⟨bitCode b,code_lt b⟩ then (1:ℚ) else 0) =
          if evenSign s.val then 1 else 0 := by decide +kernel
      simp_rw [count]
      simp [ite_mul]

noncomputable def pattern (w : F) := bitCode (coordinates w).1

theorem pattern_zero : pattern 0 = 0 := by
  have hh : (coordinates 0).1 = 0 := by
    ext j; rw [first_coordinate]; simp
  unfold pattern; rw [hh]; decide

/-- Distribution of sign sectors over every tag frequency, including the principal
frequency once. Its value at zero product has an extra N occurrences. -/
theorem product_fibers (f : ℕ → ℚ) :
    (∑ uv : F × F, f (pattern (uv.1 * uv.2))) =
    ∑ s : Fin 32, ((multiplicity s.val : ℚ) + (if s.val=0 then 1 else 0)) * f s.val := by
  rw [Fintype.sum_prod_type, tag_product_fibers (fun w => f (pattern w)),
    pattern_zero, field_card]
  have tf := tag_fibers (fun b => f (bitCode b))
  change (∑ w : F, f (pattern w)) = 4096 * ∑ b, f (bitCode b) at tf
  rw [tf,code_sum]
  have count : ∀ s : Fin 32, (multiplicity s.val : ℚ) + (if s.val=0 then 1 else 0) =
      (if evenSign s.val then 65535 * 4096 else 0) + (if s.val=0 then 65536 else 0) := by
    decide +kernel
  simp_rw [count,add_mul,ite_mul,zero_mul]
  rw [Finset.sum_add_distrib]
  have last : (∑ s : Fin 32, if s.val=0 then (65536:ℚ)*f s.val else 0) = 65536*f 0 := by
    simp [show ∀ s : Fin 32, s.val = 0 ↔ s = 0 from fun s => @Fin.val_inj 32 s 0]
  rw [last]
  norm_num [mul_assoc, Finset.mul_sum, mul_ite]
  apply Finset.sum_congr rfl
  intro s _
  split <;> ring

noncomputable def coefficient (j : Six) : Option F :=
  if h : j.val = 0 then none
  else some (inverseCoefficient ⟨j.val-1, by omega⟩)⁻¹

theorem coefficient_ne (j : Six) (c : F) (h : coefficient j = some c) : c ≠ 0 := by
  unfold coefficient at h
  split at h
  · contradiction
  · cases h; exact inv_ne_zero (coeff_ne _)

noncomputable def kernel : Matrix (Six × (F × F)) (Six × (F × F)) ℚ :=
  tagged tiltedGram (fun a => shiftKernel traceSign (1/1600) (coefficient a))

noncomputable def fieldSector (w : F × F) : Block ℚ :=
  sector tiltedGram (fun a => multiplier traceSign (1/1600) (coefficient a)) w

def rawSigned (s : ℕ) : Block ℚ :=
  fun i j => if j.val = 0 then 0 else
    tiltedGram i j * (sign s (j.val-1) : ℚ) * frequencyScale

private def mask : Block ℚ := Matrix.diagonal (fun i => if i.val=0 then 0 else 1)

theorem rawSigned_trace (s : ℕ) :
    Matrix.trace (rawSigned s ^ 5) = Matrix.trace (signedBlock s ^ 5) := by
  have hm : rawSigned s * mask = rawSigned s := by
    ext i j; by_cases hj : j.val=0 <;> simp [mask,Matrix.mul_diagonal,rawSigned,hj]
    intro hz; subst j; exact (hj rfl).elim
  have hp : mask * rawSigned s = signedBlock s := by
    ext i j
    simp only [mask,Matrix.diagonal_mul,rawSigned,signedBlock]
    by_cases hi : i.val=0 <;> by_cases hj : j.val=0 <;> simp [hi,hj]
  simpa only [hp] using (trace_left_mask (rawSigned s) mask hm 4).symm

private theorem tagEntry (j : Six) (h : j.val ≠ 0) (w : F × F) :
    multiplier traceSign (1/1600) (coefficient j) w =
        (sign (pattern (w.1*w.2)) (j.val-1) : ℚ) * frequencyScale := by
  let i : Fin 5 := ⟨j.val-1,by omega⟩
  have e : -w.1*w.2/(inverseCoefficient i)⁻¹ =
      inverseCoefficient i * (w.1*w.2) := by rw [CharTwo.neg_eq]; simp [div_eq_mul_inv,mul_comm]
  simp only [coefficient, dif_neg h, multiplier]
  change (1 / 1600 / (Fintype.card F : ℚ)) * traceSign (-w.1*w.2/(inverseCoefficient i)⁻¹) =
      (sign (pattern (w.1*w.2)) i.val : ℚ) * frequencyScale
  rw [e,inverse_twist,← code_sign,field_card]
  unfold pattern frequencyScale size
  ring

theorem principal_sector : fieldSector (0,0) = principalBlock := by
  ext i j; change _ * multiplier traceSign _ _ _ = _
  by_cases hj : j.val=0
  · simp [hj,coefficient,multiplier,principalBlock]
  · rw [tagEntry j hj]
    simp [principalBlock,hj,pattern_zero,sign]

theorem other_sector (w : F×F) (hw : w ≠ (0,0)) :
    fieldSector w = rawSigned (pattern (w.1*w.2)) := by
  ext i j; change _ * multiplier traceSign _ _ _ = _
  by_cases hj : j.val=0
  · simp [hj,coefficient,multiplier,hw,rawSigned]
  · rw [tagEntry j hj]
    simp [rawSigned,hj,mul_assoc]

/-- The full transfer on six labels and two independent GF(2^16) tags
has the strict rational deficit certified by the five-sign blocks. -/
theorem tagged_negative : Matrix.trace (kernel ^ 5) < 1 - 8/(10:ℚ)^38 := by
  have hf : Matrix.trace (kernel^5) = ∑ w : F×F, Matrix.trace (fieldSector w ^ 5) :=
    field_trace traceSign traceSign_primitive tiltedGram (1/1600) coefficient coefficient_ne 5
  let f := fun s => Matrix.trace (signedBlock s ^ 5)
  let p := Matrix.trace (principalBlock ^ 5)
  have hp (w : F×F) : Matrix.trace (fieldSector w ^ 5) =
      f (pattern (w.1*w.2)) + if w=(0,0) then p-f 0 else 0 := by
    by_cases hw : w=(0,0)
    · subst w; simp [principal_sector,pattern_zero,p]
    · rw [other_sector w hw,rawSigned_trace]; simp [hw,f]
  rw [hf]; simp_rw [hp]
  rw [sum_add_distrib,product_fibers]
  simp only [add_mul,ite_mul,one_mul,zero_mul, sum_add_distrib]
  have extra : (∑ s : Fin 32, if s.val=0 then f s.val else 0) = f 0 := by
    simp [show ∀ s : Fin 32, s.val=0 ↔ s=0 from fun s => @Fin.val_inj 32 s 0]
  rw [extra]
  simp only [sum_ite_eq',mem_univ,if_true]
  rw [sum_range_list 32 (fun s => (multiplicity s : ℚ) * f s)]
  have hc := negative_fifth_with_margin
  change p + ((List.range 32).map (fun s => (multiplicity s : ℚ)*f s)).sum < _ at hc
  linarith

end Mo510001.TagModel

end

/-! ## ActivationBridge -/
section

namespace Mo510001.ActivationBridge
open Finset Matrix TagSectors NegativeModel TagTransfer TagModel

abbrev State := Fin 32 × Fin 3
abbrev Tag := F × F
abbrev Label := Finset Six

def marker (z : State) : ℤ := if z.2.val=0 then 0 else if z.2.val=1 then 1 else -1

def probability (z : State) : ℚ :=
  (if z.2.val=0 then (40-4*cycleBias z.1.val : ℤ)
   else 20+2*cycleBias z.1.val + marker z * sumSigns z.1.val : ℤ) / (2560 : ℚ)

def value (r : Six) (z : State) : ℚ :=
  if r.val=0 then marker z else sign z.1.val (r.val-1)

def productValue (A : Label) (z : State) : ℚ := ∏ r ∈ A, value r z

def mean (A : Label) : ℚ := ∑ z : State, probability z * productValue A z

def label (a : Six) : Label := if a.val=0 then ∅ else {0,a}

def retainedMean (a : Six) : ℚ := if a.val=0 then 1 else 1/40

def alpha (z : State) : ℚ :=
  1 + ((∑ a : Fin 5, productValue (label ⟨a.val+1,by omega⟩) z) /
     (64000 * (size : ℚ)))

set_option maxRecDepth 100000 in
theorem state_probability : (∀ z, 0 ≤ probability z) ∧ (∑ z, probability z)=1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem means : (∀ a, mean (label a) = retainedMean a) ∧
    (∀ A, mean A ^ 2 = ∑ a : Six, if A=label a then retainedMean a ^ 2 else 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem tilted_gram : ∀ i j : Six, (∑ z : State,
      probability z / alpha z * productValue (label i) z * productValue (label j) z) =
      tiltedGram i j := by decide +kernel

set_option maxRecDepth 100000 in
theorem alpha_range : ∀ z : State, (3:ℚ)/4 ≤ alpha z ∧ alpha z ≤ 5/4 := by decide +kernel

noncomputable def twist (r : Six) (x y : Tag) : ℚ :=
  match coefficient r with
  | none => 1
  | some c => traceSign (c*(x.1-y.1)*(x.2-y.2))

noncomputable def productTwist (A : Label) (x y : Tag) : ℚ := ∏ r ∈ A, twist r x y

noncomputable def privateAverage (z z' : State) (x y : Tag) : ℚ :=
  ∑ u : State, probability u * ∑ v : State, probability v *
    ∏ r : Six, (1 + value r z * value r z' * value r u * value r v * twist r x y)

private theorem expand (z z' u v : State) (x y : Tag) :
    (∏ r : Six, (1+value r z*value r z'*value r u*value r v*twist r x y)) =
    ∑ A : Label, (productValue A z * productValue A z' * productTwist A x y) *
                    productValue A u * productValue A v := by
  rw [Finset.prod_one_add]
  simp only [Finset.powerset_univ,prod_mul_distrib,productValue,productTwist]
  apply sum_congr rfl
  intro A _
  ring

private theorem average (f : Label → ℚ) :
    (∑ s : State, probability s * ∑ A : Label, f A * productValue A s) =
    ∑ A : Label, f A * mean A := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  simp only [mean, mul_sum]
  apply sum_congr rfl
  intro s _
  ring

theorem private_expansion (z z' : State) (x y : Tag) :
    privateAverage z z' x y = ∑ a : Six,
      productValue (label a) z * productValue (label a) z' *
      (productTwist (label a) x y * retainedMean a ^ 2) := by
  let g := fun A : Label => productValue A z * productValue A z' * productTwist A x y
  unfold privateAverage
  simp_rw [expand, average]
  change (∑ s : State, probability s * ∑ A, g A * productValue A s * mean A) = _
  have h (s : State) (A : Label) :
      g A * productValue A s * mean A = (g A * mean A) * productValue A s := by ring
  simp_rw [h,average, mul_assoc, ←sq]
  simp_rw [means.2, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [mul_ite,g,mul_assoc]

theorem twist_kernel (a : Six) (x y : Tag) :
    (Fintype.card F : ℚ)⁻¹ ^ 2 *
      (productTwist (label a) x y * retainedMean a ^ 2) =
    shiftKernel traceSign (1/1600) (coefficient a) x y := by
  by_cases ha : a.val=0
  · simp [label,ha,productTwist,retainedMean,shiftKernel,coefficient]
  · have hn : a ≠ 0 := fun h => ha (congrArg Fin.val h)
    simp [label,ha,productTwist,retainedMean,twist,shiftKernel,coefficient,hn,Ne.symm hn]
    ring

noncomputable def normalizedSquare (z z' : State) (x y : Tag) : ℚ :=
  (Fintype.card F : ℚ)⁻¹ ^ 2 * privateAverage z z' x y

theorem square_transfer (z z' : State) (x y : Tag) :
    normalizedSquare z z' x y = ∑ a : Six, productValue (label a) z *
      productValue (label a) z' * shiftKernel traceSign (1/1600) (coefficient a) x y := by
  rw [normalizedSquare,private_expansion,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← twist_kernel]
  ring

/-- Conditional ideal rectangle weight with one edge state and its two tags fixed. -/
noncomputable def rootedSquare (z : State) (x : Tag) : ℚ :=
  ∑ y : Tag, ∑ z' : State, probability z' * normalizedSquare z z' x y

private theorem kernel_rows (a : Six) (x : Tag) :
    (∑ y : Tag, shiftKernel traceSign (1/1600) (coefficient a) x y) =
    (if a.val=0 then 1 else frequencyScale) := by
  have h := shift_eigen traceSign traceSign_primitive (1/1600) (coefficient a)
    (coefficient_ne a) x (0,0)
  simp only [Matrix.mul_apply,basisMatrix,Int.cast_one,one_mul,mul_zero,add_zero,
    AddChar.map_zero_eq_one,mul_one] at h
  rw [h]
  by_cases ha : a.val=0
  · simp [ha,coefficient,multiplier]
  · simp [ha,coefficient,multiplier,frequencyScale,field_card,size]
    norm_num

theorem rooted_normalizer (z : State) (x : Tag) : rootedSquare z x = alpha z := by
  rw [rootedSquare]; simp_rw [square_transfer,mul_sum]
  have re (a : Six) (y : Tag) :
      (∑ z' : State, probability z' *
        (productValue (label a) z * productValue (label a) z' *
         shiftKernel traceSign (1/1600) (coefficient a) x y)) =
      (productValue (label a) z * retainedMean a) *
        shiftKernel traceSign (1/1600) (coefficient a) x y := by
    rw [←means.1,mean]
    simp only [sum_mul,mul_sum]
    apply sum_congr rfl
    intro _ _
    ring
  conv_lhs =>
    arg 2; ext y
    rw [sum_comm]
  simp_rw [re]
  rw [sum_comm]
  simp_rw [← mul_sum,kernel_rows]
  have calcAlpha : ∀ z : State, (∑ a : Six, (productValue (label a) z * retainedMean a) *
      (if a.val = 0 then 1 else frequencyScale)) = alpha z := by decide +kernel
  exact calcAlpha z

noncomputable def idealTransfer : Matrix (State × Tag) (State × Tag) ℚ :=
  fun z z' => normalizedSquare z.1 z'.1 z.2 z'.2 * (probability z'.1 / alpha z'.1)

noncomputable def stateToLabel : Matrix (State × Tag) (Six × Tag) ℚ :=
  fun z a => productValue (label a.1) z.1 *
    shiftKernel traceSign (1/1600) (coefficient a.1) z.2 a.2

noncomputable def labelToState : Matrix (Six × Tag) (State × Tag) ℚ :=
  fun a z => if a.2=z.2 then probability z.1 / alpha z.1 * productValue (label a.1) z.1 else 0

theorem expand_transfer : stateToLabel * labelToState = idealTransfer := by
  ext ⟨z,x⟩ ⟨z',y⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [stateToLabel,labelToState,idealTransfer,
    square_transfer,Finset.sum_mul, mul_ite,mul_zero]
  apply sum_congr rfl
  intro a _
  simp
  ring

theorem compress_transfer : labelToState * stateToLabel = TagModel.kernel := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [stateToLabel,labelToState,TagModel.kernel,tagged,ite_mul, zero_mul]
  rw [←tilted_gram,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp
  ring

/-- Closed walks in state space and in the label-space compression have
the same positive moments, including their multiplicities. -/
theorem rectangular_cycle {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix A B ℚ) (V : Matrix B A ℚ) (n : ℕ) :
    Matrix.trace ((U*V)^(n+1)) = Matrix.trace ((V*U)^(n+1)) := by
  have move (k : ℕ) : (U*V)^k*U = U*(V*U)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc ((U*V)^k),ih,Matrix.mul_assoc,←pow_succ]
  rw [pow_succ,←Matrix.mul_assoc,move,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc,←pow_succ]

theorem ideal_negative : Matrix.trace (idealTransfer ^ 5) < 1 - 8/(10:ℚ)^38 := by
  rw [←expand_transfer]
  change Matrix.trace ((stateToLabel*labelToState)^(4+1)) < _
  rw [rectangular_cycle,compress_transfer]
  exact TagModel.tagged_negative

end Mo510001.ActivationBridge

end

/-! ## DensityError -/
section

namespace Mo510001.DensityError
open Finset

theorem product_bound {I : Type*} (s : Finset I) (a : I → ℚ)
    (ha : ∀ i, |a i| ≤ 2) : |∏ i ∈ s, a i| ≤ 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi,abs_mul,pow_succ']
    exact mul_le_mul (ha i) ih (abs_nonneg _) (by norm_num)

theorem product_difference {I : Type*} (s : Finset I) (a b : I → ℚ) (e : ℚ)
    (he : 0 ≤ e) (ha : ∀ i, |a i| ≤ 2) (hb : ∀ i, |b i| ≤ 2)
    (h : ∀ i, |a i - b i| ≤ e) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ s.card * (2:ℚ)^s.card * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi,card_insert_of_notMem hi]
    let A := ∏ j ∈ s, a j
    let B := ∏ j ∈ s, b j
    change |a i*A-b i*B| ≤ _
    have t : a i*A-b i*B = a i*(A-B) + (a i-b i)*B := by ring
    have hh₁ := mul_le_mul (ha i) ih (abs_nonneg _) (by norm_num : (0:ℚ)≤2)
    have hh₂ := mul_le_mul (h i) (product_bound s b hb) (abs_nonneg _) he
    calc
      _ ≤ |a i| *|A-B| + |a i-b i| *|B| := by rw [t, ←abs_mul, ←abs_mul]; exact abs_add_le .. 
      _ ≤ 2*((s.card:ℚ)*2^s.card*e) + e*2^s.card := add_le_add hh₁ hh₂
      _ ≤ _ := by rw [Nat.cast_add, Nat.cast_one,pow_succ]; nlinarith [show 0 ≤ (2:ℚ)^s.card*e by positivity]

theorem inverse_stability (a b e : ℚ) (he : e ≤ 1/4) (hb : 3/4 ≤ b) (h : |a-b| ≤ e) :
    |a⁻¹| ≤ 2 ∧ |b⁻¹| ≤ 2 ∧ |a⁻¹-b⁻¹| ≤ 4*e := by
  have hl := (abs_le.mp h).1
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have iA : |a⁻¹| ≤ 2 := by rw [abs_of_pos (inv_pos.mpr ha'),inv_eq_one_div,div_le_iff₀ ha']; linarith
  have iB : |b⁻¹| ≤ 2 := by rw [abs_of_pos (inv_pos.mpr hb'),inv_eq_one_div,div_le_iff₀ hb']; linarith
  refine ⟨iA,iB,?_⟩
  have id : a⁻¹-b⁻¹ = (b-a)*(a⁻¹*b⁻¹) := by field_simp
  rw [id,abs_mul,abs_mul,abs_sub_comm]
  calc
    _ ≤ e*(2*2) := mul_le_mul h (mul_le_mul iA iB (abs_nonneg _) (by norm_num))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans h)
    _ = _ := by ring

/-- The 30 square-parity factors of a fixed five-rung, six-coordinate
configuration give the uniform ideal bound C=2^30. Every one of the 5
rung denominators is allowed its own two-sided error. -/
theorem five_rung_error {Q : Type*} [Fintype Q]
    (p A I : Q → ℚ) (a b : Q → Fin 5 → ℚ) (e : ℚ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1/4) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x,p x=1)
    (hA : ∀ x, |A x-I x| ≤ e) (hI : ∀ x, |I x| ≤ 2^30)
    (hb : ∀ x j, 3/4 ≤ b x j) (hd : ∀ x j, |a x j-b x j| ≤ e) :
    |(∑ x, p x * (A x * ∏ j, (a x j)⁻¹)) -
       ∑ x, p x * (I x * ∏ j, (b x j)⁻¹)| ≤ (32+640*2^30)*e := by
  classical
  have one (x : Q) :
      |A x * (∏ j, (a x j)⁻¹) - I x * ∏ j, (b x j)⁻¹| ≤ (32+640*2^30)*e := by
    let U := ∏ j, (a x j)⁻¹
    let V := ∏ j, (b x j)⁻¹
    have h := fun j => inverse_stability _ _ _ he1 (hb x j) (hd x j)
    have hU : |U| ≤ 32 := by
      have hh := product_bound univ _ (fun j => (h j).1)
      norm_num [U] at hh ⊢; exact hh
    have hUV : |U-V| ≤ 640*e := by
      have h' := product_difference univ _ _ (4*e) (by positivity)
        (fun j => (h j).1) (fun j => (h j).2.1) (fun j => (h j).2.2)
      norm_num [U,V, mul_assoc] at h' ⊢
      linarith
    change |A x*U-I x*V| ≤ _
    have id : A x*U-I x*V=(A x-I x)*U+I x*(U-V) := by ring
    rw [id]
    calc
      _ ≤ |A x-I x| *|U|+|I x| *|U-V| := by simpa [abs_mul] using abs_add_le ((A x-I x)*U) (I x*(U-V))
      _ ≤ e*32+2^30*(640*e) := add_le_add
        (mul_le_mul (hA x) hU (abs_nonneg _) he0)
        (mul_le_mul (hI x) hUV (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x, |p x*(A x*∏ j,(a x j)⁻¹) - p x*(I x*∏ j,(b x j)⁻¹)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ x, p x*((32+640*2^30)*e) := by
      apply sum_le_sum
      intro x _
      rw [←mul_sub,abs_mul,abs_of_nonneg (hp x)]
      exact mul_le_mul_of_nonneg_left (one x) (hp x)
    _ = _ := by rw [←sum_mul,hm,one_mul]

theorem adequate_precision : (32+640*2^30:ℚ)*(1/10^52) < 8/10^38 := by norm_num

end Mo510001.DensityError
end

/-! ## ActivationDensity -/
section

namespace Mo510001.ActivationDensity
open Finset Matrix TagSectors NegativeModel TagTransfer TagModel ActivationBridge

def next (i : Fin 5) : Fin 5 := i+1

def fiveEquiv (X : Type*) : (Fin 5 → X) ≃ X × X × X × X × X where
  toFun a := (a 0,a 1,a 2,a 3,a 4)
  invFun t := ![t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2]
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv t := rfl

theorem sum_five {X : Type*} [Fintype X] (f : (Fin 5 → X) → ℚ) :
    (∑ a, f a) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f ![a,b,c,d,e] := by
  calc
    _ = ∑ t : X × X × X × X × X, f ((fiveEquiv X).symm t) :=
      Fintype.sum_equiv (fiveEquiv X) _ _ (by simp)
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl

theorem trace_five_cycle {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℚ) :
    Matrix.trace (M^5) = ∑ x : Fin 5 → X, ∏ i, M (x i) (x (next i)) := by
  rw [sum_five]
  simp only [show (5:ℕ)=4+1 from rfl,show (4:ℕ)=3+1 from rfl,show (3:ℕ)=2+1 from rfl,
    show (2:ℕ)=1+1 from rfl,pow_succ',pow_zero,Matrix.mul_one,trace,diag_apply,mul_apply,mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro e _
  have vec (f : Fin 5 → ℚ) : (∏ i, f i) = f 0*f 1*f 2*f 3*f 4 := by
    simp [Fin.prod_univ_succ,mul_assoc]
  rw [vec]
  change M a b * (M b c * (M c d * (M d e * M e a))) = _
  change _ = M a b * M b c * M c d * M d e * M e a
  ring

abbrev Draw := (Fin 5 → State × Tag) × (Fin 5 → State × State)

noncomputable def mass (d : Draw) : ℚ :=
  ∏ j, (Fintype.card F : ℚ)⁻¹ ^ 2 *
    probability (d.1 (next j)).1 * probability (d.2 j).1 * probability (d.2 j).2

noncomputable def ideal (d : Draw) : ℚ :=
  ∏ j, ∏ r : Six, (1 + value r (d.1 j).1 * value r (d.1 (next j)).1 *
    value r (d.2 j).1 * value r (d.2 j).2 * twist r (d.1 j).2 (d.1 (next j)).2)

def rung (d : Draw) (j : Fin 5) : State := (d.1 (next j)).1

set_option maxRecDepth 10000 in
theorem actual_ideal_density : (∑ d : Draw, mass d *
    (ideal d * ∏ j, (alpha (rung d j))⁻¹)) = Matrix.trace (idealTransfer ^ 5) := by
  rw [trace_five_cycle,Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  have per (j : Fin 5) : idealTransfer (x j) (x (next j)) =
      ∑ p : State × State,
         ((Fintype.card F : ℚ)⁻¹ ^ 2 * probability (x (next j)).1 * probability p.1 *
          probability p.2) *
         ((∏ r : Six, (1 + value r (x j).1 * value r (x (next j)).1 *
             value r p.1 * value r p.2 * twist r (x j).2 (x (next j)).2)) *
           (alpha (x (next j)).1)⁻¹) := by
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [idealTransfer,normalizedSquare,privateAverage]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro v _
    ring
  simp_rw [per]
  rw [Fintype.prod_sum]
  apply sum_congr rfl; intro z _
  simp only [mass,ideal,rung,Finset.prod_mul_distrib]

theorem value_bound : ∀ z : State, ∀ r : Six, |value r z| ≤ 1 := by decide +kernel

theorem twist_bound (r : Six) (x y : Tag) : |twist r x y| ≤ 1 := by
  unfold twist
  cases coefficient r with
  | none => norm_num
  | some c =>
    change |bitSign (Algebra.trace K F _)| ≤ 1
    unfold bitSign; split <;> norm_num

theorem ideal_bound (d : Draw) : |ideal d| ≤ 2^30 := by
  let f (j : Fin 5) (r : Six) :=
    value r (d.1 j).1 * value r (d.1 (next j)).1 * value r (d.2 j).1 *
    value r (d.2 j).2 * twist r (d.1 j).2 (d.1 (next j)).2
  have hf (j : Fin 5) (r : Six) : |f j r| ≤ 1 := by
    have h (a b : ℚ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
      rw [abs_mul]; simpa using mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℚ)≤1)
    exact h _ _ (h _ _ (h _ _ (h _ _ (value_bound _ _) (value_bound _ _))
      (value_bound _ _)) (value_bound _ _)) (twist_bound _ _ _)
  have hg (j : Fin 5) : |∏ r : Six, (1+f j r)| ≤ 64 := by
    have h := DensityError.product_bound univ (fun r => 1+f j r)
      (fun r => (abs_add_le _ _).trans (by rw [abs_one]; linarith [hf j r]))
    norm_num at h; exact h
  change |∏ j : Fin 5, ∏ r : Six, (1+f j r)| ≤ _
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _j : Fin 5, (64:ℚ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hg j)
    _ = _ := by norm_num

theorem mass_nonneg (d : Draw) : 0 ≤ mass d := by
  apply Finset.prod_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (state_probability.1 _))
    (state_probability.1 _)) (state_probability.1 _)

theorem mass_one : (∑ d : Draw, mass d) = 1 := by
  let u := fun (z : State × Tag) => (Fintype.card F : ℚ)⁻¹ ^ 2 * probability z.1
  let v := fun (p : State × State) => probability p.1 * probability p.2
  have hu : ∑ z, u z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [u,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod]
    simp [← mul_assoc, ← Finset.mul_sum, state_probability.2,field_card]
    norm_num
  have hv : ∑ z, v z = 1 := by
    rw [Fintype.sum_prod_type]
    simp [v, ←Finset.mul_sum,state_probability.2]
  have separate (d : Draw) : mass d = (∏ j, u (d.1 j)) * ∏ j, v (d.2 j) := by
    have p : ∏ j, u (d.1 (next j)) = ∏ j, u (d.1 j) :=
      Fintype.prod_equiv (Equiv.addRight (1 : Fin 5)) _ _ (fun j => rfl)
    rw [←p,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _; simp only [u,v]; ring
  simp_rw [separate]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  have pu : (∑ z : Fin 5 → State × Tag, ∏ j, u (z j)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin 5) z => u z)]; simp [hu]
  have pv : (∑ z : Fin 5 → State × State, ∏ j, v (z j)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin 5) z => v z)]; simp [hv]
  simp [pu,pv]

/-- Any finite kernel whose fully state- and tag-conditioned ladder counts and
coarse C4 denominators have these concrete errors gives a true strict gap. -/
theorem finite_deficit (A : Draw → ℚ) (den : State → ℚ)
    (hA : ∀ d, |A d-ideal d| ≤ 1/10^52)
    (hd : ∀ z, |den z-alpha z| ≤ 1/10^52) :
    (∑ d : Draw, mass d * (A d * ∏ j, (den (rung d j))⁻¹)) < 1 := by
  have h := DensityError.five_rung_error mass A ideal
    (fun d j => den (rung d j)) (fun d j => alpha (rung d j))
    (1/10^52) (by norm_num) (by norm_num) mass_nonneg mass_one
    hA ideal_bound (fun _ _ => (alpha_range _).1) (fun _ _ => hd _)
  rw [actual_ideal_density] at h
  linarith [(abs_le.mp h).2, ideal_negative, DensityError.adequate_precision]

end Mo510001.ActivationDensity

end

/-! ## MarkedParity -/
section

namespace Mo510001.MarkedParity
open Finset Matrix TagSectors NegativeModel TagTransfer TagModel ActivationBridge ActivationDensity

/-- Bitwise twist on one edge before combining the four corners of a rectangle. -/
noncomputable def edgeTwist (r : Six) (x y : F) : ℚ :=
  match coefficient r with
  | none => 1
  | some c => traceSign (c*x*y)

theorem rectangle_twist (r : Six) (x y : Tag) :
    twist r x y = edgeTwist r x.1 x.2 * edgeTwist r x.1 y.2 *
      edgeTwist r y.1 x.2 * edgeTwist r y.1 y.2 := by
  unfold twist edgeTwist
  cases coefficient r with
  | none => norm_num
  | some c =>
    simp only [← traceSign.map_add_eq_mul]
    congr 1
    simp only [sub_eq_add_neg,CharTwo.neg_eq]
    ring

/-- Given a marked edge state, draw its tag pair, the opposite tag pair,
and all three remaining states of the rectangle independently. -/
abbrev CornerDraw := Tag × (Tag × (State × (State × State)))

noncomputable def cornerMass (q : CornerDraw) : ℚ :=
  (Fintype.card F : ℚ)⁻¹ ^ 2 * ((Fintype.card F : ℚ)⁻¹ ^ 2 *
    (probability q.2.2.1 * (probability q.2.2.2.1 * probability q.2.2.2.2)))

noncomputable def rectangle (z : State) (q : CornerDraw) : ℚ :=
  ∏ r : Six, (1 + value r z * value r q.2.2.1 * value r q.2.2.2.1 * value r q.2.2.2.2 *
    twist r q.1 q.2.1)

theorem cornerMass_nonneg (q : CornerDraw) : 0 ≤ cornerMass q := by
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
    (mul_nonneg (state_probability.1 _) (mul_nonneg (state_probability.1 _) (state_probability.1 _))))

private theorem corner_sum (f : CornerDraw → ℚ) :
    ∑ q, f q = ∑ x : Tag, ∑ y : Tag, ∑ z : State, ∑ u : State, ∑ v : State,
      f (x,y,z,u,v) := by
  -- Only split the four outer products; Tag and State are themselves products.
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro y _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro z _
  rw [Fintype.sum_prod_type]

private theorem tag_average_const (c : ℚ) :
    (∑ _x : Tag, (Fintype.card F : ℚ)⁻¹ ^ 2 * c) = c := by
  simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_prod,field_card]; ring

theorem cornerMass_one : (∑ q : CornerDraw, cornerMass q) = 1 := by
  rw [corner_sum]
  simp only [cornerMass,←mul_sum,state_probability.2,mul_one]
  simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_prod,field_card]
  norm_num

noncomputable def coarse (V : State → CornerDraw → ℚ) (z : State) : ℚ :=
  ∑ q, cornerMass q * V z q

theorem ideal_coarse (z : State) : coarse rectangle z = alpha z := by
  rw [coarse,corner_sum]
  have per (x : Tag) :
      (∑ y : Tag, ∑ a : State, ∑ u : State, ∑ v : State,
       cornerMass (x,y,a,u,v) * rectangle z (x,y,a,u,v)) =
      (Fintype.card F : ℚ)⁻¹ ^ 2 * rootedSquare z x := by
    unfold rootedSquare normalizedSquare privateAverage
    simp only [Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    simp only [cornerMass,rectangle]
    ring
  simp_rw [per,rooted_normalizer]
  exact tag_average_const _

theorem coarse_error (V : State → CornerDraw → ℚ) (e : ℚ)
    (h : ∀ z q, |V z q - rectangle z q| ≤ e) (z : State) :
    |coarse V z - alpha z| ≤ e := by
  rw [← ideal_coarse z,coarse,coarse,←sum_sub_distrib]
  calc
    _ ≤ ∑ q, |cornerMass q * V z q - cornerMass q * rectangle z q| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ q, cornerMass q * e := by
      apply sum_le_sum; intro q _
      rw [←mul_sub,abs_mul,abs_of_nonneg (cornerMass_nonneg q)]
      exact mul_le_mul_of_nonneg_left (h _ _) (cornerMass_nonneg q)
    _ = _ := by rw [←sum_mul,cornerMass_one,one_mul]

theorem from_fixed_counts (A : Draw → ℚ) (R : State → CornerDraw → ℚ)
    (hA : ∀ d, |A d - ideal d| ≤ 1/10^52)
    (hR : ∀ z q, |R z q - rectangle z q| ≤ 1/10^52) :
    (∑ d : Draw, mass d * (A d * ∏ j, (coarse R (rung d j))⁻¹)) < 1 :=
  finite_deficit A (coarse R) hA (coarse_error R _ hR)

end Mo510001.MarkedParity
end

/-! ## CoordinateCounts -/
section

namespace Mo510001.CoordinateCounts
open Finset Matrix TagSectors NegativeModel TagTransfer TagModel ActivationBridge ActivationDensity MarkedParity

noncomputable def parity (r : Six) (z a u v : State) (x y : Tag) : ℚ :=
  1 + value r z * value r a * value r u * value r v * twist r x y

noncomputable def square (r : Six) (z : State) (q : CornerDraw) : ℚ :=
  parity r z q.2.2.1 q.2.2.2.1 q.2.2.2.2 q.1 q.2.1

noncomputable def ladder (r : Six) (d : Draw) : ℚ :=
  ∏ j, parity r (d.1 j).1 (d.1 (next j)).1 (d.2 j).1 (d.2 j).2 (d.1 j).2 (d.1 (next j)).2

theorem ideal_factorizes (d : Draw) : (∏ r, ladder r d) = ideal d := Finset.prod_comm

theorem rectangle_factorizes (z : State) (q : CornerDraw) :
    (∏ r, square r z q) = rectangle z q := rfl

theorem parity_bound (r : Six) (z a u v : State) (x y : Tag) :
    |parity r z a u v x y| ≤ 2 := by
  have h (a b : ℚ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℚ) ≤ 1)
  have ht := h _ _ (h _ _ (h _ _ (h _ _ (value_bound z r) (value_bound a r))
    (value_bound u r)) (value_bound v r)) (twist_bound r x y)
  exact (abs_add_le ..).trans (by rw [abs_one]; linarith)

theorem ladder_bound (r : Six) (d : Draw) : |ladder r d| ≤ 32 := by
  rw [show (32:ℚ) = 2^5 by norm_num]
  simpa [ladder] using DensityError.product_bound univ _ (fun j =>
    parity_bound r (d.1 j).1 (d.1 (next j)).1 (d.2 j).1 (d.2 j).2 (d.1 j).2 (d.1 (next j)).2)

theorem six_bound (a b : Six → ℚ) (hb : ∀ r, |b r| ≤ 32)
    (h : ∀ r, |a r-b r| ≤ 1/10^62) : |(∏ r, a r) - ∏ r, b r| ≤ 1/10^52 := by
  have ha (r : Six) : |a r| ≤ 33 := by
    calc
      _ = |(a r-b r)+b r| := by ring_nf
      _ ≤ |a r-b r|+|b r| := abs_add_le ..
      _ ≤ 33 := by linarith [h r,hb r]
  let A := fun r => a r/17
  let B := fun r => b r/17
  have hd := DensityError.product_difference univ A B ((1/10^62)/17) (by norm_num)
    (fun r => by dsimp [A]; rw [abs_div]; norm_num; linarith [ha r])
    (fun r => by dsimp [B]; rw [abs_div]; norm_num; linarith [hb r])
    (fun r => by dsimp [A,B]; rw [←sub_div,abs_div]; norm_num; linarith [h r])
  simp only [A,B,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hd
  rw [←sub_div,abs_div] at hd
  norm_num at hd ⊢
  linarith

theorem from_layer_counts (A : Six → Draw → ℚ) (R : Six → State → CornerDraw → ℚ)
    (hA : ∀ r d, |A r d - ladder r d| ≤ 1/10^62)
    (hR : ∀ r z q, |R r z q - square r z q| ≤ 1/10^62) :
    (∑ d : Draw, mass d * ((∏ r, A r d) *
      ∏ j, (coarse (fun z q => ∏ r, R r z q) (rung d j))⁻¹)) < 1 := by
  apply from_fixed_counts
  · intro d
    rw [← ideal_factorizes]
    exact six_bound _ _ (fun r => ladder_bound r d) (fun r => hA r d)
  · intro z q
    rw [← rectangle_factorizes]
    apply six_bound _ _ _ (fun r => hR r z q)
    intro r
    exact (parity_bound r z q.2.2.1 q.2.2.2.1 q.2.2.2.2 q.1 q.2.1).trans (by norm_num)

end Mo510001.CoordinateCounts
end

/-! ## UniformFinite -/
section

namespace Mo510001.UniformFinite
open Finset

noncomputable def avg {A : Type*} [Fintype A] (f : A → ℚ) : ℚ :=
  (Fintype.card A : ℚ)⁻¹ * ∑ x, f x

theorem congr {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ x, f x=g x) : avg f=avg g := by
  simp only [avg]; congr 1; exact Finset.sum_congr rfl (fun i _ => h i)

theorem equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    avg (fun x => f (e x)) = avg f := by
  simp only [avg, Fintype.card_congr e]
  congr 1; exact Fintype.sum_equiv e _ _ (by simp)

theorem prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp [avg,Fintype.card_prod,Fintype.sum_prod_type,← Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem const {A : Type*} [Fintype A] [Nonempty A] (v : ℚ) : avg (fun _ : A => v) = v := by
  simp [avg, nsmul_eq_mul, ←mul_assoc, Fintype.card_ne_zero]

theorem mul_left {A : Type*} [Fintype A] (v : ℚ) (f : A → ℚ) :
    avg (fun x => v*f x) = v*avg f := by simp [avg, ←mul_sum]; ring

theorem mul_right {A : Type*} [Fintype A] (f : A → ℚ) (v : ℚ) :
    avg (fun x => f x*v) = avg f*v := by simp [avg, ←sum_mul]; ring

theorem sum {A I : Type*} [Fintype A] [Fintype I] (f : A → I → ℚ) :
    avg (fun x => ∑ i, f x i) = ∑ i, avg (fun x => f x i) := by
  simp only [avg,←mul_sum,Finset.sum_comm (f := f)]

theorem independent {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] (f : I → A → ℚ) :
    avg (fun x : I → A => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  classical
  simp only [avg,←Fintype.prod_sum,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fun,Nat.cast_pow,inv_pow]

theorem exchange {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg,←mul_sum,←mul_assoc,mul_comm (Fintype.card A : ℚ)⁻¹ (Fintype.card B : ℚ)⁻¹]
  rw [sum_comm]

def piProd (I A B : Type*) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p := fun i => (p.1 i,p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def transpose (A B C : Type*) : (A → B → C) ≃ (B → A → C) where
  toFun f := fun b a => f a b
  invFun f := fun a b => f b a
  left_inv _ := rfl
  right_inv _ := rfl

end Mo510001.UniformFinite
end

/-! ## FiniteLayers -/
section

namespace Mo510001.FiniteLayers
open Finset Matrix TagSectors NegativeModel TagTransfer TagModel ActivationBridge ActivationDensity MarkedParity
open UniformFinite (avg)

variable (T : Type*) [Fintype T] [DecidableEq T] [Nonempty T]
abbrev V := F × (Six → T)
abbrev E := V T × V T
abbrev Layer := Six → State → Tag → (T × T) → ℚ
variable {T}

def cross {A : Type*} (e f : A×A) : A×A := (e.1,f.2)
def tags (e : E T) : Tag := (e.1.1,e.2.1)
def geom (e : E T) (r : Six) : T×T := (e.1.2 r,e.2.2 r)

def separateEdge : E T ≃ Tag × (Six → T×T) where
  toFun e := (tags e,geom e)
  invFun p := ((p.1.1,fun r => (p.2 r).1),(p.1.2,fun r => (p.2 r).2))
  left_inv _ := rfl
  right_inv _ := rfl

def separateFive : (Fin 5 → E T) ≃ (Fin 5 → Tag) × (Six → Fin 5 → T×T) where
  toFun e := (fun i => tags (e i),fun r i => geom (e i) r)
  invFun p := fun i => separateEdge.symm (p.1 i,fun r => p.2 r i)
  left_inv _ := rfl
  right_inv _ := rfl

def separateTwo : (E T × E T) ≃ (Tag × Tag) × (Six → (T×T) × (T×T)) where
  toFun p := ((tags p.1,tags p.2),fun r => (geom p.1 r,geom p.2 r))
  invFun p := (separateEdge.symm (p.1.1,fun r => (p.2 r).1),
    separateEdge.symm (p.1.2,fun r => (p.2 r).2))
  left_inv _ := rfl
  right_inv _ := rfl

variable (L : Layer T)

noncomputable def colored (z : State) (e : E T) : ℚ := ∏ r, L r z (tags e) (geom e r)
noncomputable def W (e : E T) (z : State) : ℚ := probability z * colored L z e
noncomputable def total (e : E T) : ℚ := ∑ z, W L e z
noncomputable def rawR (e : E T) : ℚ := ∑ f : E T, total L (cross e f) * total L f * total L (cross f e)

noncomputable def fixedSquare (r : Six) (z : State) (q : CornerDraw) (p : (T×T) × (T×T)) : ℚ :=
  L r z q.1 p.1 * L r q.2.2.1 q.2.1 p.2 * L r q.2.2.2.1 (cross q.1 q.2.1) (cross p.1 p.2) *
  L r q.2.2.2.2 (cross q.2.1 q.1) (cross p.2 p.1)

noncomputable def fixedLadder (r : Six) (d : Draw) (p : Fin 5 → T×T) : ℚ :=
  ∏ j, L r (d.1 (next j)).1 (d.1 (next j)).2 (p (next j)) *
    L r (d.2 j).1 (cross (d.1 j).2 (d.1 (next j)).2) (cross (p j) (p (next j))) *
    L r (d.2 j).2 (cross (d.1 (next j)).2 (d.1 j).2) (cross (p (next j)) (p j))

noncomputable def geomSquare (r : Six) (z : State) (q : CornerDraw) : ℚ := avg (fixedSquare L r z q)
noncomputable def geomLadder (r : Six) (d : Draw) : ℚ := avg (fixedLadder L r d)
noncomputable def normDen (z : State) : ℚ := coarse (fun z q => ∏ r, geomSquare L r z q) z
noncomputable def rawDen (z : State) : ℚ := Fintype.card (E T) * normDen L z
noncomputable def U (e : E T) : ℚ := ∑ z, W L e z / rawDen L z
noncomputable def kernel : Matrix (E T) (E T) ℚ := fun e f => U L e * total L (cross e f) * total L (cross f e)

theorem average_colored (hl : ∀ r z t, avg (L r z t) = 1) (z : State) :
    avg (colored L z) = 1 := by
  let f := fun p : Tag × (Six → T×T) => ∏ r, L r z p.1 (p.2 r)
  change avg (fun e => f (separateEdge e)) = 1
  rw [UniformFinite.equiv, UniformFinite.prod]
  simp only [f,UniformFinite.independent,hl,Finset.prod_const_one,UniformFinite.const]

theorem raw_mass (hl : ∀ r z t, avg (L r z t)=1) (z : State) :
    ∑ e, W L e z = (Fintype.card (E T):ℚ) * probability z := by
  have hh := average_colored L hl z
  unfold avg at hh
  rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Fintype.card_ne_zero (α := E T)),mul_one] at hh
  simp only [W,←mul_sum,hh,mul_comm]

abbrev stateTri := State × State × State
noncomputable def triWeight (p : stateTri) : ℚ :=
  probability p.1 * (probability p.2.1 * probability p.2.2)

theorem geom_square_sum (z : State) (s : stateTri) :
    avg (fun p : E T × E T => colored L z p.1 * colored L s.1 p.2 *
       colored L s.2.1 (cross p.1 p.2) * colored L s.2.2 (cross p.2 p.1)) =
    avg (fun t : Tag × Tag => ∏ r, geomSquare L r z (t.1,t.2,s)) := by
  let g := fun p : (Tag × Tag) × (Six → (T×T) × (T×T)) =>
    ∏ r, fixedSquare L r z (p.1.1,p.1.2,s) (p.2 r)
  change _ = avg (fun t : Tag × Tag => ∏ r, avg (fixedSquare L r z (t.1,t.2,s))) 
  calc
    _ = avg (fun p => g (separateTwo p)) := by
      apply UniformFinite.congr; intro p
      simp only [g, separateTwo, Equiv.coe_fn_mk, fixedSquare, colored,Finset.prod_mul_distrib]
      rfl
    _ = avg g := UniformFinite.equiv _ _
    _ = _ := by rw [UniformFinite.prod]; apply UniformFinite.congr; intro t; exact UniformFinite.independent (fun r => fixedSquare L r z (t.1,t.2,s))

def cornerEquiv : CornerDraw ≃ stateTri × (Tag × Tag) where
  toFun q := (q.2.2,(q.1,q.2.1))
  invFun a := (a.2.1,a.2.2,a.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem coarse_reorder (f : State → CornerDraw → ℚ) (z : State) :
    coarse f z = ∑ s : stateTri, triWeight s * avg (fun t : Tag × Tag => f z (t.1,t.2,s)) := by
  rw [coarse,Fintype.sum_equiv cornerEquiv _ (fun a => cornerMass (cornerEquiv.symm a) *
    f z (cornerEquiv.symm a)) (by simp),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro s _
  simp only [avg,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  change cornerMass (t.1,t.2,s) * f z (t.1,t.2,s) = _
  simp only [cornerMass,triWeight,Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev]
  ring

theorem normDen_square (z : State) :
    normDen L z = avg (fun p : E T × E T =>
      colored L z p.1 * total L p.2 * total L (cross p.1 p.2) * total L (cross p.2 p.1)) := by
  rw [normDen,coarse_reorder]
  simp_rw [← geom_square_sum]
  simp_rw [← UniformFinite.mul_left]
  rw [← UniformFinite.sum]
  apply UniformFinite.congr; intro p
  conv_rhs => rw [show colored L z p.1 * total L p.2 * total L (cross p.1 p.2) * total L (cross p.2 p.1) =
    colored L z p.1 * total L (cross p.2 p.1) * total L (cross p.1 p.2) * total L p.2 by ring]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,total,W,triWeight,mul_sum,sum_mul]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem raw_balance (hl : ∀ r z t, avg (L r z t)=1) (z : State) :
    (∑ e, W L e z) * rawDen L z = ∑ e, W L e z * rawR L e := by
  rw [raw_mass L hl,rawDen,normDen_square, UniformFinite.prod]
  simp only [avg,rawR,W,mul_sum]
  let n : ℚ := Fintype.card (E T)
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast Fintype.card_ne_zero (α := E T)
  apply sum_congr rfl; intro e _
  apply sum_congr rfl; intro f _
  change (n * probability z) * (n * (n⁻¹ * (n⁻¹ * _))) = _
  field_simp

end Mo510001.FiniteLayers
end

/-! ## FiniteLadder -/
section

namespace Mo510001.FiniteLayers
open Finset Matrix TagSectors NegativeModel TagTransfer TagModel ActivationBridge ActivationDensity MarkedParity
open UniformFinite (avg)
variable {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
variable (L : Layer T)

abbrev Marks := (Fin 5 → State) × (Fin 5 → State × State)
def markedDraw (s : Marks) (t : Fin 5 → Tag) : Draw := (fun j => (s.1 j,t j),s.2)
def drawEquiv : Draw ≃ Marks × (Fin 5 → Tag) where
  toFun d := ((fun j => (d.1 j).1,d.2),fun j => (d.1 j).2)
  invFun p := markedDraw p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

def markEquiv : Marks ≃ (Fin 5 → stateTri) where
  toFun s := fun j => (s.1 (next j),s.2 j)
  invFun p := (fun j => (p (j-1)).1,fun j => (p j).2)
  left_inv p := by ext j <;> simp [next]
  right_inv p := by ext j <;> simp [next]

noncomputable def markWeight (s : Marks) : ℚ := ∏ j, triWeight (markEquiv s j)

theorem sum_draw (f : Draw → ℚ) : (∑ d, mass d * f d) =
    ∑ s : Marks, markWeight s * avg (fun t : Fin 5 → Tag => f (markedDraw s t)) := by
  rw [Fintype.sum_equiv drawEquiv (fun d => mass d * f d) (fun p => mass (markedDraw p.1 p.2) * f (markedDraw p.1 p.2))
    (fun d => rfl), Fintype.sum_prod_type]
  apply sum_congr rfl; intro s _
  simp only [avg,mul_sum]
  apply sum_congr rfl; intro t _
  have h : mass (markedDraw s t) = markWeight s * (Fintype.card (Fin 5 → Tag):ℚ)⁻¹ := by
    simp only [mass,markedDraw,markWeight,markEquiv,Equiv.coe_fn_mk,triWeight,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fun,Fintype.card_prod,
      Nat.cast_mul,Nat.cast_pow,_root_.mul_inv_rev,←inv_pow]
    ring
  rw [h]; ring

noncomputable def coloredWalk (s : Marks) (e : Fin 5 → E T) : ℚ :=
  ∏ j, colored L (s.1 (next j)) (e (next j)) *
    colored L (s.2 j).1 (cross (e j) (e (next j))) *
    colored L (s.2 j).2 (cross (e (next j)) (e j))

theorem geom_walk_sum (s : Marks) : avg (coloredWalk L s) =
    avg (fun t : Fin 5 → Tag => ∏ r, geomLadder L r (markedDraw s t)) := by
  let g := fun p : (Fin 5 → Tag) × (Six → Fin 5 → T×T) =>
    ∏ r, fixedLadder L r (markedDraw s p.1) (p.2 r)
  calc
    _ = avg (fun e => g (separateFive e)) := by
      apply UniformFinite.congr; intro e
      simp only [coloredWalk,colored,g,markedDraw,separateFive,fixedLadder,Finset.prod_mul_distrib]
      rw [Finset.prod_comm (f := fun i r => L r (s.1 (next i)) (tags (e (next i))) (geom (e (next i)) r))]
      simp_rw [Finset.prod_comm (f := fun i r => L r (s.2 i).1 (tags (cross (e i) (e (next i))))
        (geom (cross (e i) (e (next i))) r)),
        Finset.prod_comm (f := fun i r => L r (s.2 i).2 (tags (cross (e (next i)) (e i)))
        (geom (cross (e (next i)) (e i)) r))]
      rfl
    _ = avg g := UniformFinite.equiv _ _
    _ = _ := by
      rw [UniformFinite.prod]; apply UniformFinite.congr; intro t
      exact UniformFinite.independent (fun r => fixedLadder L r (markedDraw s t))

noncomputable def normU (e : E T) : ℚ := ∑ z, W L e z / normDen L z
noncomputable def invWalk (s : Marks) : ℚ := ∏ j, (normDen L (s.1 (next j)))⁻¹

theorem point_walk (e : Fin 5 → E T) :
    (∑ s, markWeight s * (coloredWalk L s e * invWalk L s)) =
      ∏ j, normU L (e (next j)) * total L (cross (e j) (e (next j))) *
        total L (cross (e (next j)) (e j)) := by
  let g (j : Fin 5) (s : stateTri) := triWeight s *
    (colored L s.1 (e (next j)) * colored L s.2.1 (cross (e j) (e (next j))) *
      colored L s.2.2 (cross (e (next j)) (e j)) * (normDen L s.1)⁻¹)
  have per j : (∑ s, g j s) = normU L (e (next j)) * total L (cross (e j) (e (next j))) *
        total L (cross (e (next j)) (e j)) := by
    conv_rhs => rw [show normU L (e (next j)) * total L (cross (e j) (e (next j))) *
      total L (cross (e (next j)) (e j)) = total L (cross (e (next j)) (e j)) *
      total L (cross (e j) (e (next j))) * normU L (e (next j)) by ring]
    simp only [Fintype.sum_prod_type,g,triWeight,normU,total,W,mul_sum,sum_mul,div_eq_mul_inv]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  calc
    _ = ∑ s, ∏ j, g j (markEquiv s j) := by
      apply sum_congr rfl; intro s _
      simp only [g, markWeight,invWalk,coloredWalk,Finset.prod_mul_distrib]
      rfl
    _ = ∑ p : Fin 5 → stateTri, ∏ j, g j (p j) := Fintype.sum_equiv markEquiv _ _ (fun _ => rfl)
    _ = ∏ j, ∑ s, g j s := (Fintype.prod_sum g).symm
    _ = _ := by simp_rw [per]

theorem normalized_walk :
    (∑ d : Draw, mass d * ((∏ r, geomLadder L r d) * ∏ j, (normDen L (rung d j))⁻¹)) =
    avg (fun e : Fin 5 → E T => ∏ j, normU L (e (next j)) * total L (cross (e j) (e (next j))) *
      total L (cross (e (next j)) (e j))) := by
  rw [sum_draw]
  change (∑ s, markWeight s * avg (fun t : Fin 5 → Tag =>
    (∏ r, geomLadder L r (markedDraw s t)) * invWalk L s)) = _
  simp_rw [UniformFinite.mul_right,←geom_walk_sum,←UniformFinite.mul_right,←UniformFinite.mul_left]
  rw [←UniformFinite.sum]
  apply UniformFinite.congr; exact point_walk L

theorem rawU (e : E T) : U L e = (Fintype.card (E T):ℚ)⁻¹ * normU L e := by
  simp only [U,rawDen,normU,mul_sum,div_eq_mul_inv,_root_.mul_inv_rev]
  apply sum_congr rfl; intro z _; ring

theorem kernel_trace : Matrix.trace ((kernel L)^5) =
    ∑ d : Draw, mass d * ((∏ r, geomLadder L r d) * ∏ j, (normDen L (rung d j))⁻¹) := by
  rw [normalized_walk,trace_five_cycle]
  simp only [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←inv_pow,mul_sum]
  apply sum_congr rfl; intro e _
  have shift : (∏ j, normU L (e j)) = ∏ j, normU L (e (next j)) :=
    (Fintype.prod_equiv (Equiv.addRight (1:Fin 5)) _ _ (fun j => rfl)).symm
  simp only [kernel,rawU,prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,shift]
  ring

theorem kernel_negative
    (hA : ∀ r d, |geomLadder L r d - CoordinateCounts.ladder r d| ≤ 1/10^62)
    (hR : ∀ r z q, |geomSquare L r z q - CoordinateCounts.square r z q| ≤ 1/10^62) :
    Matrix.trace ((kernel L)^5) < 1 := by
  rw [kernel_trace]
  exact CoordinateCounts.from_layer_counts _ _ hA hR

theorem rawDen_positive
    (hR : ∀ r z q, |geomSquare L r z q - CoordinateCounts.square r z q| ≤ 1/10^62) (z) :
    0 < rawDen L z := by
  have h (y q) : |(∏ r, geomSquare L r y q) - rectangle y q| ≤ 1/10^52 := by
    rw [← CoordinateCounts.rectangle_factorizes]
    apply CoordinateCounts.six_bound _ _ _ (fun r => hR r y q)
    intro r
    exact (CoordinateCounts.parity_bound r y q.2.2.1 q.2.2.2.1 q.2.2.2.2 q.1 q.2.1).trans (by norm_num)
  have ha := (abs_le.mp (coarse_error _ _ h z)).1
  apply mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
  change 0 < coarse _ z
  linarith [(alpha_range z).1]

theorem W_nonneg (hL : ∀ r z t p, 0 ≤ L r z t p) (e z) : 0 ≤ W L e z :=
  mul_nonneg (state_probability.1 _) (prod_nonneg (fun r _ => hL r _ _ _))

theorem total_symmetric (hL : ∀ r z (t : Tag) (p : T×T), L r z t.swap p.swap = L r z t p) (e) :
    total L (Prod.swap e) = total L e := by
  simp only [total,W,colored]
  apply sum_congr rfl; intro z _; congr 1
  apply prod_congr rfl; intro r _; exact hL r z (tags e) (geom e r)

theorem total_pos (hl : ∀ r z t, avg (L r z t)=1)
    (hL : ∀ r z t p, 0 ≤ L r z t p) : ∃ e, 0 < total L e := by
  have ht : (∑ e, total L e) = Fintype.card (E T) := by
    simp only [total,Finset.sum_comm (f := W L),raw_mass L hl,←mul_sum,state_probability.2,mul_one]
  have hp : 0 < ∑ e, total L e := ht ▸ Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨e,_,he⟩ := (Finset.sum_pos_iff_of_nonneg (fun e _ => sum_nonneg
    (fun z _ => W_nonneg L hL e z))).mp hp
  exact ⟨e,he⟩

end Mo510001.FiniteLayers
end

/-! ## TensorTrace -/
section

namespace RectangleWitness
open Finset Matrix

def tensorKernel (I : Type*) [Fintype I] {X : Type*} (T : Matrix X X ℝ) :
    Matrix (I → X) (I → X) ℝ := fun x y => ∏ i, T (x i) (y i)

private theorem product_sum {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] (h : I → X → ℝ) :
    (∑ x : I → X, ∏ i, h i (x i)) = ∏ i, ∑ j, h i j := by
  classical
  simpa using (prod_univ_sum (fun _ : I => (univ : Finset X)) h).symm

theorem tensor_mul (I : Type*) [Fintype I] [DecidableEq I] {X : Type*} [Fintype X] (T V : Matrix X X ℝ) :
    tensorKernel I (T*V) = tensorKernel I T * tensorKernel I V := by
  classical
  ext x y
  simp only [tensorKernel, Matrix.mul_apply, ←prod_mul_distrib]
  exact (product_sum fun i j => T (x i) j * V j (y i)).symm

theorem tensor_trace_power (I : Type*) [Fintype I] [DecidableEq I]
    {X : Type*} [Fintype X] [DecidableEq X] (T : Matrix X X ℝ) (n : ℕ) :
    Matrix.trace ((tensorKernel I T)^(n+1)) = (Matrix.trace (T^(n+1)))^(Fintype.card I) := by
  classical
  have p (j : ℕ) : (tensorKernel I T)^(j+1) = tensorKernel I (T^(j+1)) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ _ (j+1), ih, pow_succ T (j+1), tensor_mul]
  rw [p]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, tensorKernel]
  rw [product_sum (fun (_ : I) j => (T^(n+1)) j j)]
  simp

private theorem sum_embedding_le {A X : Type*} [Fintype A] [Fintype X]
    (f : A ↪ X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) : (∑ a, w (f a)) ≤ ∑ x, w x := by
  classical
  rw [←Finset.sum_map]
  exact sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)

set_option maxHeartbeats 800000 in
theorem compression_trace {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq A] [DecidableEq X] (e : A ↪ X) (B : Matrix A A ℝ) (T : Matrix X X ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hT : ∀ i j, 0 ≤ T i j)
    (h : ∀ i j, B i j ≤ T (e i) (e j)) (n : ℕ) :
    Matrix.trace (B^(n+1)) ≤ Matrix.trace (T^(n+1)) := by
  have positive (k : ℕ) (i j : X) : 0 ≤ (T^(k+1)) i j := by
    induction k generalizing i j with
    | zero => simpa using hT i j
    | succ k ih =>
      rw [pow_succ _ (k+1), Matrix.mul_apply]
      exact sum_nonneg fun a _ => mul_nonneg (ih i a) (hT a j)
  have bound (k : ℕ) (i j : A) : (B^(k+1)) i j ≤ (T^(k+1)) (e i) (e j) := by
    induction k generalizing i j with
    | zero => simpa using h i j
    | succ k ih =>
      rw [pow_succ _ (k+1), pow_succ T (k+1), Matrix.mul_apply, Matrix.mul_apply]
      calc
        _ ≤ ∑ a, (T^(k+1)) (e i) (e a) * T (e a) (e j) := sum_le_sum fun a _ =>
          mul_le_mul (ih i a) (h a j) (hB a j) (positive k _ _)
        _ ≤ _ := sum_embedding_le e (fun a => (T^(k+1)) (e i) a * T a (e j))
          fun a => mul_nonneg (positive k (e i) a) (hT a (e j))
  unfold Matrix.trace
  exact (sum_le_sum (fun i _ => bound n i i)).trans (sum_embedding_le e (fun i => (T^(n+1)) i i) fun i => positive n i i)

end RectangleWitness
end

/-! ## GroupTransfer -/
section

namespace RectangleWitness
open scoped Pointwise
open Finset MulAction
variable {G X : Type*} [Group G] [MulAction G X]

/-- The row and column are in the same ordered-pair orbit as the chosen endpoints. -/
def incidence (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (x y i j : X) : Prop := ∃ g : G, g • x = i ∧ g • y = j

theorem crossed_iff (x y : X) (s t : G) :
    s⁻¹ * t ∈ (stabilizer G x : Set G) * (stabilizer G y : Set G) ↔
      incidence G x y (s • x) (t • y) := by
  constructor
  · rintro ⟨u, hu, v, hv, heq⟩
    change u • x = x at hu
    change v • y = y at hv
    change u * v = s⁻¹ * t at heq
    have ht : s * u * v = t := by rw [mul_assoc, heq, mul_inv_cancel_left]
    exact ⟨s*u, by rw [mul_smul, hu], by rw [← ht, mul_smul (s*u) v y, hv]⟩
  · rintro ⟨g, hx, hy⟩
    refine ⟨s⁻¹*g, ?_, g⁻¹*t, ?_, ?_⟩
    · change (s⁻¹*g) • x = x
      rw [mul_smul, hx, inv_smul_smul]
    · change (g⁻¹*t) • y = y
      rw [mul_smul, ← hy, inv_smul_smul]
    · group

theorem crossed_both (x y : X) (s t : G) :
    s⁻¹ * t ∈ ((stabilizer G x : Set G) * (stabilizer G y : Set G)) ∩
      ((stabilizer G y : Set G) * (stabilizer G x : Set G)) ↔
      incidence G x y (s • x) (t • y) ∧ incidence G x y (t • x) (s • y) := by
  change (_ ∧ _) ↔ _
  rw [crossed_iff x y, crossed_iff y x]
  exact and_congr_right fun _ => exists_congr fun g => and_comm

/-- Pulling back a function from the orbit multiplies its sum by the size of the stabilizer. -/
theorem orbit_sum [Fintype G] (x : X)
    [Fintype (orbit G x)] [Fintype (stabilizer G x)]
    (f : orbit G x → ℕ) :
    (∑ g : G, f ⟨g • x, mem_orbit x g⟩) = Fintype.card (stabilizer G x) * ∑ i, f i := by
  classical
  let e := orbitProdStabilizerEquivGroup G x
  have h (g : G) : (e.symm g).1 = ⟨g • x, mem_orbit x g⟩ := by rfl
  simp_rw [← h]
  rw [← Equiv.sum_comp e (fun g => f (e.symm g).1)]
  simp [Fintype.sum_prod_type, ←sum_mul, mul_comm]

/-- Multiplicity of a regular blow-up in a nonempty matrix power. -/
theorem fiber_power {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : A → E) (s : ℕ) (hf : ∀ u : E → ℕ, (∑ a, u (f a)) = s * ∑ e, u e)
    (B : Matrix E E ℕ) (n : ℕ) (i j : A) :
    ((B.submatrix f f)^(n+1)) i j =
       s^n * (B^(n+1)) (f i) (f j) := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), pow_succ B (n+1), Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [ih, Matrix.submatrix_apply, mul_assoc, ←mul_sum]
    rw [hf (fun e => (B ^ (n+1)) (f i) e * B e (f j)), pow_succ s, mul_assoc]

theorem fiber_trace {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (f : A → E) (s : ℕ) (hf : ∀ u : E → ℕ, (∑ a, u (f a)) = s * ∑ e, u e)
    (B : Matrix E E ℕ) (n : ℕ) :
    Matrix.trace ((B.submatrix f f)^(n+1)) =
       s^(n+1) * Matrix.trace (B^(n+1)) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, fiber_power f s hf, ← mul_sum]
  rw [hf (fun e => (B^(n+1)) e e), pow_succ s, mul_assoc]

end RectangleWitness
end

/-! ## Orbitals -/
section

namespace RectangleWitness
open scoped Pointwise
open Finset MulAction
open OMA.S_mo_510001

variable {G : Type} {X : Type*} [Group G] [Fintype G] [DecidableEq G] [MulAction G X]
variable (x y : X)

abbrev OrbitEdge (G : Type*) [Group G] {X : Type*} [MulAction G X] (x y : X) :=
  orbit G (x,y)

def orbitMap (g : G) : OrbitEdge G x y := ⟨g • (x,y), mem_orbit (x,y) g⟩

noncomputable def orbitMatrix (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (x y : X) : Matrix (OrbitEdge G x y) (OrbitEdge G x y) ℕ := by
  classical
  exact fun a b => if incidence G x y a.1.1 b.1.2 ∧ incidence G x y b.1.1 a.1.2 then 1 else 0

private theorem mem_product (H K : Subgroup G) (g : G) :
    g ∈ subgroupElements H * subgroupElements K ↔ g ∈ (H : Set G) * (K : Set G) := by
  classical
  simp only [Finset.mem_mul, Set.mem_mul, subgroupElements, Set.Finite.mem_toFinset]

theorem cayley_eq_orbit :
    cayleyMatrix (overlap (subgroupElements (stabilizer G x)) (subgroupElements (stabilizer G y))) =
      (orbitMatrix G x y).submatrix (orbitMap x y) (orbitMap x y) := by
  classical
  ext s t
  simp only [cayleyMatrix, overlap, mem_inter, mem_product, Matrix.submatrix_apply, orbitMatrix]
  congr 1
  exact propext (crossed_both x y s t)

variable [Fintype (OrbitEdge G x y)] [Fintype (stabilizer G (x,y))]

theorem orbital_trace (n : ℕ) [DecidableEq (OrbitEdge G x y)] :
    Matrix.trace ((cayleyMatrix
      (overlap (subgroupElements (stabilizer G x)) (subgroupElements (stabilizer G y))))^(n+1)) =
    Fintype.card (stabilizer G (x,y))^(n+1) * Matrix.trace ((orbitMatrix G x y)^(n+1)) := by
  rw [cayley_eq_orbit]
  exact fiber_trace _ _ (orbit_sum (x,y)) _ n

theorem orbital_size :
    (overlap (subgroupElements (stabilizer G x)) (subgroupElements (stabilizer G y))).card =
    Fintype.card (stabilizer G (x,y)) * ∑ e, orbitMatrix G x y (orbitMap x y 1) e := by
  classical
  let A := overlap (subgroupElements (stabilizer G x)) (subgroupElements (stabilizer G y))
  calc
    A.card = ∑ g : G, cayleyMatrix A 1 g := by
      simp [cayleyMatrix]
    _ = ∑ g : G, orbitMatrix G x y (orbitMap x y 1) (orbitMap x y g) := by
      dsimp [A]; rw [cayley_eq_orbit]; rfl
    _ = _ := orbit_sum (x,y) _

/-- A strict fifth-power failure on one orbital contradicts the registered statement. -/
theorem orbit_counterexample [DecidableEq (OrbitEdge G x y)]
    (c : G) (hy : c • x = y)
    (bad : Matrix.trace ((orbitMatrix G x y)^5) <
       (∑ e, orbitMatrix G x y (orbitMap x y 1) e)^5) :
    ¬ (∀ (G' : Type) [Group G'] [Fintype G'] [DecidableEq G'],
       ∀ H K : Subgroup G', (∃ g : G', K = H.map (MulAut.conj g).toMonoidHom) →
       ∀ k : ℕ, 1 ≤ k →
       let A := overlap (subgroupElements H) (subgroupElements K)
       A.card ^ (2*k+1) ≤ Matrix.trace (cayleyMatrix A ^ (2*k+1))) := by
  intro hall
  have hc : stabilizer G y = (stabilizer G x).map (MulAut.conj c).toMonoidHom := by
    rw [←hy, stabilizer_smul_eq_stabilizer_map_conj]
  have h := hall G (stabilizer G x) (stabilizer G y) ⟨c,hc⟩ 2 (by decide)
  dsimp only at h
  change (overlap _ _).card ^ 5 ≤ Matrix.trace ((cayleyMatrix _) ^ 5) at h
  rw [orbital_size x y, mul_pow, orbital_trace x y 4] at h
  have ht : 0 < (Fintype.card (stabilizer G (x,y)))^5 := pow_pos Fintype.card_pos _
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left bad ht)) h

end RectangleWitness

end

/-! ## WordOrbit -/
section

namespace RectangleWitness
variable {I A : Type*}

/-- Permutations sending like letters to like letters. -/
abbrev Preserves (w : I → A) := {g : Equiv.Perm I // ∀ i, w (g i) = w i}

noncomputable def permsByLetter (w : I → A) :
    Preserves w ≃ ((a : A) → Equiv.Perm {i : I // w i = a}) where
  toFun g a := g.1.subtypePerm (fun i => by rw [g.2 i])
  invFun p := ⟨Equiv.ofFiberEquiv p, Equiv.ofFiberEquiv_map p⟩
  left_inv g := by apply Subtype.ext; ext i; rfl
  right_inv p := by
    funext a; ext i
    obtain ⟨i,hi⟩ := i
    subst a; rfl

abbrev coordinateAction (I A : Type*) : MulAction (Equiv.Perm I) (I → A) where
  smul g f i := f (g.symm i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

section
local instance : MulAction (Equiv.Perm I) (I → A) := coordinateAction I A

theorem wordStabilizer_card [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (w : I → A) [Fintype (MulAction.stabilizer (Equiv.Perm I) w)] :
    Fintype.card (MulAction.stabilizer (Equiv.Perm I) w) =
      ∏ a, (Fintype.card {i : I // w i = a}).factorial := by
  classical
  let equiv : MulAction.stabilizer (Equiv.Perm I) w ≃ Preserves w :=
    { toFun := fun g => ⟨g.1, fun i => by
        have hg := g.2
        change (fun j => w (g.1.symm j)) = w at hg
        simpa using (congrFun hg (g.1 i)).symm⟩
      invFun := fun g => ⟨g.1, by
        change (fun j => w (g.1.symm j)) = w
        funext j; simpa using (g.2 (g.1.symm j)).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (equiv.trans (permsByLetter w)),Fintype.card_pi]
  simp only [Fintype.card_perm]
end
end RectangleWitness
end

/-! ## WordTrace -/
section

namespace RectangleWitness
open Finset MulAction Matrix
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
local instance : MulAction (Equiv.Perm I) (I → V) := coordinateAction I V
abbrev WordEdge (x y : I → V) := OrbitEdge (Equiv.Perm I) x y

def pairWord (x y : I → V) : I → V × V := fun i => (x i,y i)
def wordWeight (T : V × V → ℝ) (x y : I → V) := ∏ i, T (x i,y i)
def rawTransfer (U W : V × V → ℝ) : Matrix (V × V) (V × V) ℝ :=
  fun e f => U e * W (e.1, f.2) * W (f.1, e.2)

theorem weight_orbit {x y z t : I → V} (W : V × V → ℝ)
    (h : incidence (Equiv.Perm I) x y z t) : wordWeight W z t = wordWeight W x y := by
  obtain ⟨g,rfl,rfl⟩ := h
  exact g.symm.prod_comp (fun i => W (x i,y i))

def wordEmbedding (x y : I → V) : WordEdge x y ↪ (I → V × V) where
  toFun e := pairWord e.1.1 e.1.2
  inj' := by
    intro e f h
    apply Subtype.ext; apply Prod.ext
    · funext i; exact congrArg Prod.fst (congrFun h i)
    · funext i; exact congrArg Prod.snd (congrFun h i)

theorem word_trace_bound (U W : V × V → ℝ) (hU : ∀ e, 0 ≤ U e) (hW : ∀ e, 0 ≤ W e)
    (x y : I → V) [Fintype (WordEdge x y)] [DecidableEq (WordEdge x y)] (p : ℕ) :
    (wordWeight U x y * wordWeight W x y * wordWeight W x y)^(p+1) *
       (Matrix.trace ((orbitMatrix (Equiv.Perm I) x y)^(p+1)) : ℕ) ≤
      (Matrix.trace ((rawTransfer U W)^(p+1)))^(Fintype.card I) := by
  classical
  let B := orbitMatrix (Equiv.Perm I) x y
  let M := (Nat.castRingHom ℝ).mapMatrix B
  let T := tensorKernel I (rawTransfer U W)
  let c := wordWeight U x y * wordWeight W x y * wordWeight W x y
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hU _) (prod_nonneg fun i _ => hW _))
    (prod_nonneg fun i _ => hW _)
  have hM (e f) : 0 ≤ (c • M) e f := mul_nonneg hc (Nat.cast_nonneg _)
  have hT (e f) : 0 ≤ T e f := prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (hU _) (hW _)) (hW _)
  have bound (e f : WordEdge x y) : (c • M) e f ≤ T (wordEmbedding x y e) (wordEmbedding x y f) := by
    have he : incidence (Equiv.Perm I) x y e.1.1 e.1.2 := by
      obtain ⟨g,h⟩ := e.2; exact ⟨g, congrArg Prod.fst h, congrArg Prod.snd h⟩
    change c * ((B e f : ℕ) : ℝ) ≤ _
    dsimp only [B, orbitMatrix]
    split_ifs with h
    · obtain ⟨h₁,h₂⟩ := h
      simp only [Nat.cast_one,mul_one]
      change c ≤ ∏ i, (U (e.1.1 i, e.1.2 i) * W (e.1.1 i, f.1.2 i) * W (f.1.1 i, e.1.2 i))
      rw [prod_mul_distrib, prod_mul_distrib]
      exact le_of_eq ((congrArg₂ _ (congrArg₂ _ (weight_orbit U he) (weight_orbit W h₁))
        (weight_orbit W h₂)).symm)
    · simpa using hT (wordEmbedding x y e) (wordEmbedding x y f)
  have cmp := compression_trace (wordEmbedding x y) (c • M) T hM hT bound p
  rw [smul_pow, Matrix.trace_smul, tensor_trace_power] at cmp
  change c^(p+1) * Matrix.trace (M^(p+1)) ≤ _ at cmp
  have castTrace : Matrix.trace (M^(p+1)) = (Matrix.trace (B^(p+1)) : ℕ) := by
    change Matrix.trace (((Nat.castRingHom ℝ).mapMatrix B)^(p+1)) = _
    rw [←map_pow]; simp [RingHom.mapMatrix_apply, Matrix.trace]
  rw [castTrace] at cmp
  exact cmp

end RectangleWitness
end

/-! ## TypeCount -/
section

namespace RectangleWitness
open Finset

theorem factorial_mode (a k : ℕ) :
    a ^ k * a.factorial ≤ a ^ a * k.factorial := by
  rcases le_total k a with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      (k+j)^k * (k+j).factorial =
          ((k+j)^k * k.factorial) * (k+1).ascFactorial j := by
            rw [←Nat.factorial_mul_ascFactorial]; ac_rfl
      _ ≤ ((k+j)^k * k.factorial) * (k+j)^j :=
          Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add k j)
      _ = _ := by rw [pow_add]; ac_rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have h' : a^j ≤ (a+1).ascFactorial j :=
      (Nat.pow_le_pow_left (Nat.le_succ a) j).trans (Nat.pow_succ_le_ascFactorial _ _)
    rw [pow_add, ←Nat.factorial_mul_ascFactorial]
    calc
      a^a * a^j * a.factorial = (a^a * a.factorial) * a^j := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ h'
      _ = _ := by ac_rfl

private theorem mode_term {I : Type*} [Fintype I] (a k : I → ℕ)
    (hs : ∑ i, k i = ∑ i, a i) :
    Nat.multinomial univ k * ∏ i, a i ^ k i ≤ Nat.multinomial univ a * ∏ i, a i ^ a i := by
  classical
  let P (j : I → ℕ) := ∏ i, (j i).factorial
  have hp (j : I → ℕ) : 0 < P j := prod_pos fun _ _ => Nat.factorial_pos _
  have hmk : P k * Nat.multinomial univ k = (∑ i, a i).factorial := by
    rw [←hs]; exact Nat.multinomial_spec _ _
  have hma : P a * Nat.multinomial univ a = (∑ i, a i).factorial := Nat.multinomial_spec _ _
  have hprod := Nat.mul_le_mul_left (∑ i, a i).factorial
    (Finset.prod_le_prod' (s := (univ : Finset I)) (fun i _ => factorial_mode (a i) (k i)))
  simp only [Finset.prod_mul_distrib] at hprod
  change (∑ i, a i).factorial * ((∏ i, a i ^ k i) * P a) ≤
    (∑ i, a i).factorial * ((∏ i, a i ^ a i) * P k) at hprod
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (hp a) (hp k))
  calc
    _ = (P k * Nat.multinomial univ k) * ((∏ i, a i ^ k i) * P a) := by ac_rfl
    _ ≤ (P a * Nat.multinomial univ a) * ((∏ i, a i ^ a i) * P k) := by
      rw [hmk,hma]; exact hprod
    _ = _ := by ac_rfl

/-- The term at its own integer frequency vector has probability at least (n+1)^(-|I|). -/
theorem type_count {I : Type*} [Fintype I] (a : I → ℕ) (n : ℕ) (hn : ∑ i, a i = n) :
    n ^ n ≤ (n+1)^(Fintype.card I) * (Nat.multinomial univ a * ∏ i, a i ^ a i) := by
  classical
  let K := piAntidiag (univ : Finset I) n
  let enc (k : K) (i : I) : Fin (n+1) := ⟨k.1 i, by
    have hk := (mem_piAntidiag.mp k.2).1
    have hi := single_le_sum (s := (univ : Finset I)) (f := k.1)
      (fun j _ => Nat.zero_le (k.1 j)) (mem_univ i)
    exact Nat.lt_succ_of_le (hi.trans_eq hk)⟩
  have hinj : Function.Injective enc := by
    intro k l h; apply Subtype.ext; funext i
    exact congrArg Fin.val (congrFun h i)
  have hcard : K.card ≤ (n+1)^(Fintype.card I) := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc hinj
  calc
    n ^ n = ∑ k ∈ K, Nat.multinomial univ k * ∏ i, a i ^ k i := by
      simpa [K, hn] using (Finset.sum_pow_eq_sum_piAntidiag (univ : Finset I) a n)
    _ ≤ ∑ _k ∈ K, (Nat.multinomial univ a * ∏ i, a i ^ a i) := by
      apply sum_le_sum
      intro k hk; exact mode_term a k ((mem_piAntidiag.mp hk).1.trans hn.symm)
    _ = K.card * (Nat.multinomial univ a * ∏ i, a i ^ a i) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end RectangleWitness
end

/-! ## WordDegree -/
section

namespace RectangleWitness
open Finset MulAction
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local instance wordAct (J B : Type) : MulAction (Equiv.Perm J) (J → B) := coordinateAction J B

def hist (w : I → A) (a : A) := Fintype.card {i // w i = a}

theorem word_equiv_of_hist (u v : I → A) (h : ∀ a, hist u a = hist v a) :
    ∃ g : Equiv.Perm I, g • u = v := by
  classical
  let e (a : A) := Fintype.equivOfCardEq (show Fintype.card {i // v i = a} =
    Fintype.card {i // u i = a} from (h a).symm)
  exact ⟨(Equiv.ofFiberEquiv e).symm, funext (Equiv.ofFiberEquiv_map e)⟩

private theorem equal_stab {w : I → A} {g : Equiv.Perm I} :
    g ∈ stabilizer (Equiv.Perm I) w ↔ ∀ i, w (g i) = w i := by
  change ((fun i => w (g.symm i)) = w) ↔ _
  constructor
  · intro h i; simpa using (congrFun h (g i)).symm
  · intro h; funext i; simpa using (h (g.symm i)).symm

noncomputable def jointStabEquiv (u v : I → A) :
    stabilizer (stabilizer (Equiv.Perm I) u) v ≃
    stabilizer (Equiv.Perm I) (pairWord u v) where
  toFun g := ⟨g.1.1, equal_stab.mpr (fun i => Prod.ext
    (equal_stab.mp g.1.2 i) (equal_stab.mp (show g.1.1 ∈ stabilizer (Equiv.Perm I) v from g.2) i))⟩
  invFun g := ⟨⟨g.1, equal_stab.mpr (fun i => congrArg Prod.fst (equal_stab.mp g.2 i))⟩,
    show g.1 ∈ stabilizer (Equiv.Perm I) v from
       equal_stab.mpr (fun i => congrArg Prod.snd (equal_stab.mp g.2 i))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hist_joint_sum (u v : I → A) (a : A) :
    ∑ b, hist (pairWord u v) (a,b) = hist u a := by
  classical
  let e : {i // u i = a} ≃ (b : A) × {i // pairWord u v i = (a,b)} :=
    { toFun := fun i => ⟨v i, i, Prod.ext i.2 rfl⟩
      invFun := fun z => ⟨z.2.1, congrArg Prod.fst z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨b,i,h⟩; have := congrArg Prod.snd h; cases this; rfl }
  simpa [hist] using (Fintype.card_congr e).symm

theorem conditional_multinomial (u v : I → A)
    [Fintype (orbit (stabilizer (Equiv.Perm I) u) v)] :
    Fintype.card (orbit (stabilizer (Equiv.Perm I) u) v) =
      ∏ a, Nat.multinomial univ (fun b => hist (pairWord u v) (a,b)) := by
  classical
  let P := stabilizer (Equiv.Perm I) u
  have h := card_orbit_mul_card_stabilizer_eq_card_group P v
  rw [Fintype.card_congr (jointStabEquiv u v),wordStabilizer_card,wordStabilizer_card] at h
  change _ * (∏ i, (hist (pairWord u v) i).factorial) = ∏ a, (hist u a).factorial at h
  rw [Fintype.prod_prod_type] at h
  have mp (a : A) := Nat.multinomial_spec univ (fun b => hist (pairWord u v) (a,b))
  simp_rw [hist_joint_sum] at mp
  have h2 := Finset.prod_congr rfl (fun a (_ : a ∈ (univ : Finset A)) => mp a)
  rw [prod_mul_distrib,mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right (prod_pos fun _ _ => prod_pos fun _ _ => Nat.factorial_pos _)
    (h.trans h2.symm)

private theorem incidence_smul (u v a b : I → A) (h : incidence (Equiv.Perm I) u v a b)
    (g : Equiv.Perm I) : incidence (Equiv.Perm I) u v (g • a) (g • b) := by
  obtain ⟨k,rfl,rfl⟩ := h
  exact ⟨g*k,mul_smul _ _ _,mul_smul _ _ _⟩

theorem word_degree_lower (u v a b : I → A) [Fintype (WordEdge u v)]
    (hopp : incidence (Equiv.Perm I) u v a b)
    (hc : incidence (Equiv.Perm I) u v u b)
    (hr : incidence (Equiv.Perm I) u v a v) :
    (∏ e, Nat.multinomial univ (fun f => hist (pairWord (pairWord u v) (pairWord a b)) (e,f))) ≤
       ∑ e, orbitMatrix (Equiv.Perm I) u v (orbitMap u v 1) e := by
  classical
  let P := stabilizer (Equiv.Perm I) (pairWord u v)
  let O := orbit P (pairWord a b)
  let D : Finset (WordEdge u v) := univ.filter fun e =>
    incidence (Equiv.Perm I) u v u e.1.2 ∧ incidence (Equiv.Perm I) u v e.1.1 v
  have lift (f : O) : ∃ e : D, pairWord e.1.1.1 e.1.1.2 = f.1 := by
    obtain ⟨fs,⟨g,rfl⟩⟩ := f
    obtain ⟨k,hk₁,hk₂⟩ := incidence_smul u v a b hopp g.1
    let edge : WordEdge u v := ⟨(g.1 • a,g.1 • b),k,Prod.ext hk₁ hk₂⟩
    have gu : g.1 • u = u := funext (fun i => congrArg Prod.fst (congrFun g.2 i))
    have gv : g.1 • v = v := funext (fun i => congrArg Prod.snd (congrFun g.2 i))
    have h1 := incidence_smul u v u b hc g.1
    have h2 := incidence_smul u v a v hr g.1
    rw [gu] at h1
    rw [gv] at h2
    exact ⟨⟨edge,mem_filter.mpr ⟨mem_univ _,h1,h2⟩⟩,rfl⟩
  let F (f : O) := (lift f).choose
  have hinj : Function.Injective F := by
    intro x y h; apply Subtype.ext
    exact (lift x).choose_spec.symm.trans
      ((congrArg (fun e : D => pairWord e.1.1.1 e.1.1.2) h).trans (lift y).choose_spec)
  rw [←conditional_multinomial]
  refine (Fintype.card_le_of_injective F hinj).trans_eq ?_
  simp only [Fintype.card_coe,D,card_filter,orbitMatrix,orbitMap,one_smul]
end RectangleWitness
end

/-! ## RectangleWords -/
section
namespace RectangleWitness
open Finset MulAction Matrix
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Edge (V : Type) := V × V
abbrev Rect (V : Type) := Edge V × Edge V
abbrev Slots (m : Rect V → ℕ) := (r : Rect V) × Fin (m r)
local instance (J B : Type) : MulAction (Equiv.Perm J) (J → B) := coordinateAction J B

def flipRow (r : Rect V) : Rect V := ((r.2.1,r.1.2),(r.1.1,r.2.2))
def flipCol (r : Rect V) : Rect V := ((r.1.1,r.2.2),(r.2.1,r.1.2))
def flipBoth (r : Rect V) : Rect V := (r.2,r.1)
def transposeRect (r : Rect V) : Rect V := (r.1.swap,r.2.swap)

def slotPerm (m : Rect V → ℕ) (f : Rect V → Rect V) (hf : Function.Involutive f)
    (hm : ∀ r, m (f r) = m r) : Equiv.Perm (Slots m) :=
  let k := fun (i : Slots m) => (⟨f i.1, i.2.cast (hm _).symm⟩ : Slots m)
  (show Function.Involutive k by
    intro ⟨r,i⟩; dsimp [k]; apply Sigma.ext (hf r)
    exact (Fin.heq_ext_iff (congrArg m (hf r))).mpr rfl).toPerm k

theorem slot_hist (m : Rect V → ℕ) (r : Rect V) : hist (fun i : Slots m => i.1) r = m r := by
  classical
  let e : {i : Slots m // i.1 = r} ≃ Fin (m r) :=
    { toFun := fun i => i.1.2.cast (congrArg m i.2)
      invFun := fun i => ⟨⟨r,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨_,i⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }
  simpa [hist] using Fintype.card_congr e

structure RectSymm (m : Rect V → ℕ) : Prop where
  row : ∀ r, m (flipRow r) = m r
  col : ∀ r, m (flipCol r) = m r
  opposite : ∀ r, m (flipBoth r) = m r
  transpose : ∀ r, m (transposeRect r) = m r

def leftWord (m : Rect V → ℕ) : Slots m → V := fun s => s.1.1.1
def rightWord (m : Rect V → ℕ) : Slots m → V := fun s => s.1.1.2
def rowMass (m : Rect V → ℕ) (e : Edge V) := ∑ f, m (e,f)

theorem slot_weight (m : Rect V → ℕ) (W : Edge V → ℝ) :
    wordWeight W (leftWord m) (rightWord m) = ∏ e, W e ^ rowMass m e := by
  unfold wordWeight leftWord rightWord
  rw [Fintype.prod_sigma, Fintype.prod_prod_type]
  simp [rowMass,Finset.prod_pow_eq_pow_sum]

theorem degree_slots (m : Rect V → ℕ) (hs : RectSymm m)
    [Fintype (WordEdge (leftWord m) (rightWord m))] :
    (∏ e, Nat.multinomial univ (fun f => m (e,f))) ≤
       ∑ e, orbitMatrix (Equiv.Perm (Slots m)) (leftWord m) (rightWord m)
         (orbitMap (leftWord m) (rightWord m) 1) e := by
  let x := leftWord m
  let y := rightWord m
  let a : Slots m → V := fun s => s.1.2.1
  let b : Slots m → V := fun s => s.1.2.2
  have h := word_degree_lower x y a b
    ⟨slotPerm m flipBoth (fun _ => rfl) hs.opposite,rfl,rfl⟩
    ⟨slotPerm m flipCol (fun _ => rfl) hs.col,rfl,rfl⟩
    ⟨slotPerm m flipRow (fun _ => rfl) hs.row,rfl,rfl⟩
  have key (e f : Edge V) :
      hist (pairWord (pairWord x y) (pairWord a b)) (e,f) = m (e,f) := slot_hist m (e,f)
  simpa only [key] using h

theorem slots_conjugate (m : Rect V → ℕ) (hs : RectSymm m) :
    ∃ g : Equiv.Perm (Slots m), g • leftWord m = rightWord m :=
  ⟨slotPerm m transposeRect (fun _ => rfl) hs.transpose,rfl⟩
end RectangleWitness
end

/-! ## MarkedRoot -/
section

namespace RectangleWitness
open Finset

/-- The logarithmic contribution of coarsely marked edge weights is nonnegative. -/
theorem markedRoot {E Z : Type*} [Fintype E] [Fintype Z]
    (w : E → Z → ℝ) (r : E → ℝ) (a : Z → ℝ)
    (hw : ∀ e z, 0 ≤ w e z) (hr : ∀ e, 0 < r e) (ha : ∀ z, 0 < a z)
    (hW : ∀ e, 0 < ∑ z, w e z)
    (hm : ∀ z, (∑ e, w e z) * a z = ∑ e, w e z * r e) :
    0 ≤ ∑ e, (∑ z, w e z) * r e *
      Real.log (r e * (∑ z, w e z / a z) / (∑ z, w e z)) := by
  classical
  let W (e : E) := ∑ z, w e z
  let U (e : E) := ∑ z, w e z / a z
  let V (e : E) := ∑ z, w e z * a z
  have hCS (e : E) : W e ^ 2 ≤ U e * V e := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul <;> intro z _
    · exact div_nonneg (hw e z) (ha z).le
    · exact mul_nonneg (hw e z) (ha z).le
    · exact le_of_eq (by field_simp [ne_of_gt (ha z)])
  have hU (e : E) : 0 < U e := by
    have nn : 0 ≤ U e := sum_nonneg fun z _ => div_nonneg (hw e z) (ha z).le
    refine nn.lt_of_ne' ?_
    intro zero
    have h := hCS e
    rw [zero, zero_mul] at h
    exact (not_le_of_gt (pow_pos (hW e) 2)) h
  have hlocal (e : E) : W e * r e - V e ≤ W e * r e * Real.log (r e * U e / W e) := by
    have hp := Real.one_sub_inv_le_log_of_pos (div_pos (mul_pos (hr e) (hU e)) (hW e))
    have hs : W e ^ 2 / U e ≤ V e := (div_le_iff₀ (hU e)).mpr (by simpa [mul_comm] using hCS e)
    calc
      W e * r e - V e ≤ W e * r e - W e ^ 2 / U e := by linarith
      _ = W e * r e * (1 - (r e * U e / W e)⁻¹) := by
        field_simp [ne_of_gt (hr e), ne_of_gt (hU e), ne_of_gt (hW e)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (mul_nonneg (hW e).le (hr e).le)
  have hsum : (∑ e, V e) = ∑ e, W e * r e := by
    unfold V W
    rw [sum_comm]
    simp_rw [←sum_mul, hm, sum_mul]
    rw [sum_comm]
  have nonneg : (0 : ℝ) = ∑ e, (W e * r e - V e) := by rw [sum_sub_distrib, hsum, sub_self]
  exact nonneg.trans_le (sum_le_sum fun e _ => hlocal e)

end RectangleWitness
end

/-! ## LiftEntropy -/
section
noncomputable section
namespace RectangleWitness
local instance (J B : Type) : MulAction (Equiv.Perm J) (J → B) := coordinateAction J B
open Finset MulAction Matrix Filter
open scoped Topology
variable {V : Type} [Fintype V] [DecidableEq V]

def countLog (a : ℕ) : ℝ := a * Real.log a
def condEnt (m : Rect V → ℕ) : ℝ :=
  ∑ e, (countLog (rowMass m e) - ∑ f, countLog (m (e,f)))

theorem exp_countLog (a : ℕ) : Real.exp (countLog a) = (a:ℝ)^a := by
  by_cases h : a = 0
  · simp [h,countLog]
  · simp [countLog, Real.exp_nat_mul, Real.exp_log (show (0:ℝ) < a by exact_mod_cast Nat.pos_of_ne_zero h)]

private theorem exp_cond_single {E : Type} [Fintype E] (a : E → ℕ) (n : ℕ) (hn : ∑ i, a i = n) :
    Real.exp (countLog n - ∑ i, countLog (a i)) ≤ ((n:ℝ)+1)^Fintype.card E *
        (Nat.multinomial univ a : ℝ) := by
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _),Real.exp_sum,exp_countLog]
  simp only [exp_countLog]
  exact_mod_cast (by simpa only [mul_assoc] using type_count a n hn)

theorem cond_bound (m : Rect V → ℕ) :
    Real.exp (condEnt m) ≤ ((Fintype.card (Slots m):ℝ)+1)^(Fintype.card (Edge V)^2) *
      ∏ e, (Nat.multinomial univ (fun f => m (e,f)):ℝ) := by
  classical
  let M := Fintype.card (Slots m)
  have hm (e : Edge V) : rowMass m e ≤ M := by
    change _ ≤ Fintype.card (Slots m)
    simp only [Slots,Fintype.card_sigma,Fintype.card_fin]
    rw [Fintype.sum_prod_type]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e)
  have he (e : Edge V) : Real.exp (countLog (rowMass m e) - ∑ f, countLog (m (e,f))) ≤
      ((M:ℝ)+1) ^ Fintype.card (Edge V) * (Nat.multinomial univ (fun f => m (e,f)):ℝ) := by
    apply (exp_cond_single _ _ rfl).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (hm e) 1) _
  calc
    _ = ∏ e, Real.exp (countLog (rowMass m e) - ∑ f, countLog (m (e,f))) := Real.exp_sum _ _
    _ ≤ _ := prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun e _ => he e)
    _ = _ := by rw [prod_mul_distrib]; simp [M,pow_two,pow_mul]

def rootScore (m : Rect V → ℕ) (U W : Edge V → ℝ) : ℝ :=
  condEnt m + (∑ e, (rowMass m e:ℝ) * Real.log (U e)) +
    2 * ∑ e, (rowMass m e:ℝ) * Real.log (W e)

theorem exp_slot_log (m : Rect V → ℕ) (T : Edge V → ℝ)
    (hp : ∀ e, rowMass m e ≠ 0 → 0 < T e) :
    Real.exp (∑ e, (rowMass m e:ℝ) * Real.log (T e)) =
      wordWeight T (leftWord m) (rightWord m) := by
  rw [slot_weight,Real.exp_sum]
  apply prod_congr rfl; intro e _
  rcases eq_or_ne (rowMass m e) 0 with h | h
  · simp [h]
  · rw [Real.exp_nat_mul,Real.exp_log (hp e h)]

theorem score_degree (m : Rect V → ℕ) (sym : RectSymm m) (U W : Edge V → ℝ)
    (hu : ∀ e, 0 ≤ U e) (hw : ∀ e, 0 ≤ W e)
    (hup : ∀ e, rowMass m e ≠ 0 → 0 < U e) (hwp : ∀ e, rowMass m e ≠ 0 → 0 < W e)
    (score : 0 ≤ rootScore m U W)
    [Fintype (WordEdge (leftWord m) (rightWord m))] :
    let x := leftWord m
    let y := rightWord m
    let d := ∑ e, orbitMatrix (Equiv.Perm (Slots m)) x y (orbitMap x y 1) e
    1 ≤ ((Fintype.card (Slots m):ℝ)+1)^(Fintype.card (Edge V)^2) *
      ((d:ℝ) * (wordWeight U x y * wordWeight W x y * wordWeight W x y)) := by
  dsimp only
  let x := leftWord m
  let y := rightWord m
  let P : ℝ := ((Fintype.card (Slots m):ℝ)+1)^(Fintype.card (Edge V)^2)
  let d := ∑ e, orbitMatrix (Equiv.Perm (Slots m)) x y (orbitMap x y 1) e
  have hd : Real.exp (condEnt m) ≤ P * (d:ℝ) := (cond_bound m).trans <|
    mul_le_mul_of_nonneg_left (by exact_mod_cast degree_slots m sym) (by positivity)
  have h := Real.one_le_exp_iff.mpr score
  rw [rootScore,Real.exp_add,Real.exp_add,show ∀ a : ℝ, Real.exp (2*a) = (Real.exp a)^2 from fun a => by rw [two_mul,Real.exp_add,pow_two],exp_slot_log m U hup,
    exp_slot_log m W hwp] at h
  change 1 ≤ P * ((d:ℝ) * (wordWeight U x y * wordWeight W x y * wordWeight W x y))
  have un : 0 ≤ wordWeight U x y := prod_nonneg fun i _ => hu _
  calc
    1 ≤ _ := h
    _ ≤ (P * d * wordWeight U x y) * (wordWeight W x y)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd un) (sq_nonneg _)
    _ = _ := by ring

theorem eventually_small (a : ℝ) (ha : 0 ≤ a) (hb : a < 1) (M k : ℕ) (hm : 0 < M) :
    ∃ t : ℕ, 0 < t ∧ (((t*M:ℕ):ℝ)+1)^k * a^(t*M) < 1 := by
  have hm' : 0 ≤ a^M := pow_nonneg ha _
  have lt : a^M < 1 := pow_lt_one₀ ha hb (Nat.ne_of_gt hm)
  have h := (tendsto_const_nhds (x := (((M:ℝ)+1)^k))).mul
    (tendsto_pow_const_mul_const_pow_of_lt_one k hm' lt)
  rw [mul_zero] at h
  have ev := h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨t,ht,hs⟩ := (Filter.eventually_gt_atTop 0 |>.and ev).exists
  change ((M:ℝ)+1)^k * ((t:ℝ)^k * (a^M)^t) < 1 at hs
  refine ⟨t,ht,lt_of_le_of_lt ?_ hs⟩
  rw [mul_comm t M,pow_mul,←mul_assoc,←mul_pow,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm' _)
  have tge : (1:ℝ) ≤ t := by exact_mod_cast ht
  apply pow_le_pow_left₀ (by positivity) _ _
  linarith
end RectangleWitness
end
end

/-! ## EmpiricalLift -/
section
namespace RectangleWitness
open Finset MulAction Matrix
open OMA.S_mo_510001
noncomputable section
local instance (J B : Type) : MulAction (Equiv.Perm J) (J → B) := coordinateAction J B
variable {V : Type} [Fintype V] [DecidableEq V]

theorem word_lift (m : Rect V → ℕ) (hm : 0 < Fintype.card (Slots m))
    (hs : RectSymm m) (U W : Edge V → ℝ) (hu : ∀ e, 0 ≤ U e) (hw : ∀ e, 0 ≤ W e)
    (hup : ∀ e, rowMass m e ≠ 0 → 0 < U e) (hwp : ∀ e, rowMass m e ≠ 0 → 0 < W e)
    (hscore : ∀ t : ℕ, 0 < t → 0 ≤ rootScore (fun r => t*m r) U W)
    (gap : Matrix.trace ((rawTransfer U W)^5) < 1) :
    ¬ (type_of% @OMA.S_mo_510001.main) := by
  classical
  let k := Fintype.card (Edge V)^2
  let T := rawTransfer U W
  let v := Matrix.trace (T^5)
  have ht (i j) : 0 ≤ T i j := mul_nonneg (mul_nonneg (hu _) (hw _)) (hw _)
  have hv : 0 ≤ v := sum_nonneg fun i _ => (Matrix.pow_apply_nonneg ht 5 i i)
  obtain ⟨t,tpos,small⟩ := eventually_small v hv gap (Fintype.card (Slots m)) (k*5) hm
  let n (r : Rect V) := t*m r
  have sz : Fintype.card (Slots n) = t * Fintype.card (Slots m) := by
    simp [Slots,n,mul_sum]
  have hsym : RectSymm n := ⟨fun r => congrArg (t*·) (hs.row r),fun r => congrArg (t*·) (hs.col r),
    fun r => congrArg (t*·) (hs.opposite r),fun r => congrArg (t*·) (hs.transpose r)⟩
  have supp (e) (h : rowMass n e ≠ 0) : rowMass m e ≠ 0 := by
    simpa [rowMass,n,←mul_sum,Nat.ne_of_gt tpos] using h
  let x := leftWord n
  let y := rightWord n
  letI : Fintype (WordEdge x y) := inferInstance
  letI : DecidableEq (WordEdge x y) := Classical.decEq _
  let d : ℕ := ∑ e, orbitMatrix (Equiv.Perm (Slots n)) x y (orbitMap x y 1) e
  let P := ((Fintype.card (Slots n):ℝ)+1)^k
  let C := wordWeight U x y * wordWeight W x y * wordWeight W x y
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hu _) (prod_nonneg fun i _ => hw _))
    (prod_nonneg fun i _ => hw _)
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have root : 1 ≤ P * ((d:ℝ) * C) :=
    score_degree n hsym U W hu hw (fun e h => hup e (supp e h)) (fun e h => hwp e (supp e h)) (hscore t tpos)
  obtain ⟨g,hg⟩ := slots_conjugate n hsym
  apply orbit_counterexample x y g hg
  by_contra! h
  let B : Matrix (WordEdge x y) (WordEdge x y) ℕ := orbitMatrix (Equiv.Perm (Slots n)) x y
  have deg : (d:ℝ)^5 ≤ (((B^(5:ℕ) : Matrix (WordEdge x y) (WordEdge x y) ℕ).trace : ℕ):ℝ) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr h
  have hpw : 1 ≤ (P*((d:ℝ)*C))^5 := one_le_pow₀ root
  have bound := word_trace_bound U W hu hw x y 4
  change C^5 * (((B^(5:ℕ) : Matrix (WordEdge x y) (WordEdge x y) ℕ).trace:ℕ):ℝ) ≤ v^(Fintype.card (Slots n)) at bound
  have large : 1 ≤ P^5 * v^(Fintype.card (Slots n)) := calc
    1 ≤ _ := hpw
    _ = P^5 * (C^5 * (d:ℝ)^5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left deg (pow_nonneg hc 5)).trans bound) (pow_nonneg hp _)
  dsimp only [P] at large
  rw [←pow_mul,sz] at large
  exact (not_lt_of_ge large) small
end
end RectangleWitness
end

/-! ## SupportedRoot -/
section
namespace RectangleWitness
open Finset

/-- The logarithmic contribution of coarsely marked edge weights is nonnegative. -/
theorem markedRootSupported {E Z : Type*} [Fintype E] [Fintype Z]
    (w : E → Z → ℝ) (r : E → ℝ) (a : Z → ℝ)
    (hw : ∀ e z, 0 ≤ w e z) (hr : ∀ e, 0 < ∑ z, w e z → 0 < r e) (ha : ∀ z, 0 < a z)
    (hm : ∀ z, (∑ e, w e z) * a z = ∑ e, w e z * r e) :
    0 ≤ ∑ e, (∑ z, w e z) * r e *
      Real.log (r e * (∑ z, w e z / a z) / (∑ z, w e z)) := by
  classical
  let W (e : E) := ∑ z, w e z
  let U (e : E) := ∑ z, w e z / a z
  let V (e : E) := ∑ z, w e z * a z
  have hCS (e : E) : W e ^ 2 ≤ U e * V e := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul <;> intro z _
    · exact div_nonneg (hw e z) (ha z).le
    · exact mul_nonneg (hw e z) (ha z).le
    · exact le_of_eq (by field_simp [ne_of_gt (ha z)])
  have hU (e : E) (hp : 0 < W e) : 0 < U e := by
    have nn : 0 ≤ U e := sum_nonneg fun z _ => div_nonneg (hw e z) (ha z).le
    refine nn.lt_of_ne' ?_
    intro zero
    have h := hCS e
    rw [zero, zero_mul] at h
    exact (not_le_of_gt (pow_pos hp 2)) h
  have hlocal (e : E) : W e * r e - V e ≤ W e * r e * Real.log (r e * U e / W e) := by
    by_cases he : 0 < W e
    · have hp := Real.one_sub_inv_le_log_of_pos (div_pos (mul_pos (hr e he) (hU e he)) he)
      have hs : W e ^ 2 / U e ≤ V e := (div_le_iff₀ (hU e he)).mpr (by simpa [mul_comm] using hCS e)
      calc
        W e * r e - V e ≤ W e * r e - W e ^ 2 / U e := by linarith
        _ = W e * r e * (1 - (r e * U e / W e)⁻¹) := by
          field_simp [ne_of_gt (hr e he), ne_of_gt (hU e he), ne_of_gt he]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (mul_nonneg he.le (hr e he).le)
    · have hzero : W e = 0 := le_antisymm (le_of_not_gt he) (sum_nonneg fun z _ => hw e z)
      have hv : 0 ≤ V e := sum_nonneg fun z _ => mul_nonneg (hw e z) (ha z).le
      simp [hzero,hv]
  have hsum : (∑ e, V e) = ∑ e, W e * r e := by
    unfold V W
    rw [sum_comm]
    simp_rw [←sum_mul, hm, sum_mul]
    rw [sum_comm]
  have nonneg : (0 : ℝ) = ∑ e, (W e * r e - V e) := by rw [sum_sub_distrib, hsum, sub_self]
  exact nonneg.trans_le (sum_le_sum fun e _ => hlocal e)

end RectangleWitness
end

/-! ## RectangleEntropy -/
section
namespace RectangleWitness
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def rectProd {R : Type*} [Mul R] (W : Edge V → R) (r : Rect V) : R :=
  W r.1 * W r.2 * W (flipRow r).1 * W (flipCol r).1
def rawRoot {R : Type*} [AddCommMonoid R] [Mul R] (W : Edge V → R) (e : Edge V) :=
  ∑ f : Edge V, W f * W (f.1,e.2) * W (e.1,f.2)

theorem rect_row_mass (m : Rect V → ℕ) (W : Edge V → ℝ) (L : ℝ)
    (h : ∀ r, (m r:ℝ) = L*rectProd W r) (e : Edge V) :
    (rowMass m e:ℝ) = L*W e*rawRoot W e := by
  simp only [rowMass,Nat.cast_sum,h,rawRoot,mul_sum]
  apply sum_congr rfl; intro f _; dsimp [rectProd,flipRow,flipCol]; ring

private theorem sum_row (m : Rect V → ℕ) (v : Edge V → ℝ) :
    (∑ r, (m r:ℝ) * v r.1) = ∑ e, (rowMass m e:ℝ)*v e := by
  rw [Fintype.sum_prod_type]; simp [rowMass,sum_mul]

private theorem sum_corner (m : Rect V → ℕ) (v : Edge V → ℝ) (f : Rect V → Rect V)
    (inv : Function.Involutive f) (hm : ∀ r, m (f r) = m r) :
    (∑ r, (m r:ℝ)* v (f r).1) = ∑ e, (rowMass m e:ℝ)*v e := by
  rw [←sum_row]
  calc
    _ = ∑ r, ((m (f r)):ℝ)*v (f r).1 := by simp only [hm]
    _ = _ := Equiv.sum_comp (inv.toPerm f) (fun r => (m r:ℝ)*v r.1)

private theorem rect_log_terms (m : Rect V → ℕ) (hs : RectSymm m)
    (W : Edge V → ℝ) (hw : ∀ e, 0 ≤ W e) (L : ℝ) (hl : 0 < L)
    (hm : ∀ r, (m r:ℝ) = L * rectProd W r) :
    (∑ e, ∑ f, countLog (m (e,f))) =
      (∑ e, (rowMass m e:ℝ)*Real.log L) + 4*(∑ e,(rowMass m e:ℝ)*Real.log (W e)) := by
  let H (r : Rect V) := (m r:ℝ)
  let v (e : Edge V) := Real.log (W e)
  have one (r : Rect V) : countLog (m r) = H r * Real.log L + H r * v r.1 +
      H r * v (flipBoth r).1 + H r * v (flipRow r).1 + H r * v (flipCol r).1 := by
    by_cases h : m r = 0
    · simp [countLog,H,h]
    · have hpos : 0 < L * rectProd W r := by rw [←hm]; exact_mod_cast Nat.pos_of_ne_zero h
      have nz : L*rectProd W r ≠ 0 := ne_of_gt hpos
      simp only [rectProd,mul_ne_zero_iff] at nz
      obtain ⟨hl',⟨⟨⟨ha,hb⟩,hc⟩,hd⟩⟩ := nz
      unfold countLog H
      rw [show (m r:ℝ)*Real.log (m r) = (m r:ℝ)*Real.log (L*rectProd W r) from
        congrArg ((m r:ℝ)*·) (congrArg Real.log (hm r))]
      simp [rectProd,Real.log_mul,hl',ha,hb,hc,hd,flipBoth,v,mul_add] <;> ring
  rw [← Fintype.sum_prod_type (f:=fun r : Rect V => countLog (m r))]
  simp only [one,sum_add_distrib,H]
  rw [sum_row m (fun _ => Real.log L),sum_row m v,sum_corner m v flipBoth (fun _ => rfl) hs.opposite,
    sum_corner m v flipRow (fun _ => rfl) hs.row,sum_corner m v flipCol (fun _ => rfl) hs.col]
  dsimp [v]; ring

theorem score_identity (m : Rect V → ℕ) (hs : RectSymm m) (U W : Edge V → ℝ)
    (hw : ∀ e, 0 ≤ W e) (hu : ∀ e, 0 < W e → 0 < U e)
    (hr : ∀ e, 0 < W e → 0 < rawRoot W e)
    (L : ℝ) (hl : 0 < L) (hm : ∀ r, (m r:ℝ) = L * rectProd W r) :
    rootScore m U W = L * ∑ e, W e * rawRoot W e * Real.log (rawRoot W e * U e / W e) := by
  let n (e : Edge V) := (rowMass m e:ℝ)
  have hmarg (e) : n e = L*W e*rawRoot W e := rect_row_mass m W L hm e
  have one (e) : countLog (rowMass m e) - n e*Real.log L - 2*(n e*Real.log (W e)) +
      n e*Real.log (U e) = L * (W e*rawRoot W e*Real.log (rawRoot W e * U e / W e)) := by
    rcases (hw e).eq_or_lt with h | h
    · have he : n e = 0 := by rw [hmarg,←h]; ring
      change n e*Real.log (n e) - _ - _ + _ = _
      rw [he,←h]; ring
    · change n e*Real.log (n e) - _ - _ + _ = _
      rw [hmarg]
      simp only [Real.log_mul,Real.log_div,ne_of_gt h,ne_of_gt (hr _ h),ne_of_gt (hu _ h),
        ne_of_gt hl, mul_ne_zero, ne_eq, not_false_eq_true]
      ring
  unfold rootScore condEnt
  rw [sum_sub_distrib,rect_log_terms m hs W hw L hl hm]
  conv_rhs => rw [Finset.mul_sum]
  calc
    _ = ∑ e, (countLog (rowMass m e) - n e*Real.log L - 2*(n e*Real.log (W e)) +
        n e*Real.log (U e)) := by simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,n]; ring
    _ = _ := sum_congr rfl fun e _ => one e
end
end RectangleWitness
end

/-! ## RationalWitness -/
section

namespace RectangleWitness
open Finset Matrix
noncomputable section

theorem clear_rationals {E : Type} [Fintype E] (v : E → ℚ) (h : ∀ e, 0 ≤ v e) :
    ∃ (L : ℕ) (m : E → ℕ), 0 < L ∧ ∀ e, (m e:ℚ) = L * v e := by
  classical
  let p (e) := (v e).den
  let b (e) := ∏ f ∈ univ.erase e, p f
  refine ⟨∏ e, p e,fun e => b e * (v e).num.toNat,prod_pos fun e _ => (v e).den_pos,?_⟩
  intro e
  have hh := (Finset.mul_prod_erase univ p (mem_univ e)).symm
  change (↑(b e * (v e).num.toNat):ℚ) = (↑(∏ e, p e):ℚ)*v e
  rw [hh,Nat.cast_mul,Nat.cast_mul]
  have hnum : (((v e).num.toNat:ℕ):ℚ) = ((v e).num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (h e))
  rw [hnum]
  have hz := (v e).num_div_den
  have hden : ((v e).den:ℚ) ≠ 0 := by exact_mod_cast (v e).den_ne_zero
  have hmul := (div_eq_iff hden).mp hz
  change (b e:ℚ)*(v e).num = (v e).den * (b e:ℚ) * v e
  rw [hmul]; ring

def massOf {V Z : Type} [Fintype Z] (w : Edge V → Z → ℚ) (e : Edge V) := ∑ z,w e z
def corrected {V Z : Type} [Fintype Z] (w : Edge V → Z → ℚ) (a : Z → ℚ) (e : Edge V) :=
  ∑ z, w e z / a z
def ratTransfer {V : Type} (U W : Edge V → ℚ) : Matrix (Edge V) (Edge V) ℚ :=
  fun e f => U e * W (e.1,f.2) * W (f.1,e.2)

theorem rational_fifth {V Z : Type} [Fintype V] [DecidableEq V] [Fintype Z]
    (w : Edge V → Z → ℚ) (a : Z → ℚ)
    (hw : ∀ e z, 0 ≤ w e z) (ha : ∀ z, 0 < a z)
    (sym : ∀ e, massOf w e.swap = massOf w e)
    (pos : ∃ e, 0 < massOf w e)
    (normal : ∀ z, (∑ e, w e z) * a z = ∑ e, w e z * rawRoot (massOf w) e)
    (gap : Matrix.trace ((ratTransfer (corrected w a) (massOf w))^5) < 1) :
    ¬ (type_of% @OMA.S_mo_510001.main) := by
  classical
  let W (e : Edge V) : ℝ := massOf w e
  let U (e : Edge V) : ℝ := corrected w a e
  let v := rectProd (massOf w)
  have w0 (e) : 0 ≤ massOf w e := sum_nonneg fun z _ => hw e z
  have W0 (e) : 0 ≤ W e := by dsimp only [W]; exact_mod_cast w0 e
  have U0 (e) : 0 ≤ U e := by
    dsimp only [U]
    exact_mod_cast (show 0 ≤ corrected w a e from sum_nonneg fun z _ => div_nonneg (hw e z) (ha z).le)
  have Upos (e) (h : 0 < W e) : 0 < U e := by
    dsimp only [W] at h
    dsimp only [U]
    have h' : 0 < massOf w e := by exact_mod_cast h
    obtain ⟨z,_,hz⟩ := (Finset.sum_pos_iff_of_nonneg (fun z _ => hw e z)).mp h'
    exact_mod_cast (show 0 < corrected w a e from (Finset.sum_pos_iff_of_nonneg
      (fun z _ => div_nonneg (hw e z) (ha z).le)).mpr ⟨z,mem_univ _,div_pos hz (ha z)⟩)
  have rpos (e : Edge V) (h : 0 < W e) : 0 < rawRoot W e := by
    apply (Finset.sum_pos_iff_of_nonneg (fun f _ => mul_nonneg (mul_nonneg (W0 f) (W0 _)) (W0 _))).mpr
    exact ⟨e,mem_univ _,mul_pos (mul_pos h h) h⟩
  obtain ⟨L,m,hL,hm⟩ := clear_rationals v (fun r => mul_nonneg
    (mul_nonneg (mul_nonneg (w0 _) (w0 _)) (w0 _)) (w0 _))
  have hmr (r) : (m r:ℝ) = (L:ℝ) * rectProd W r := by
    unfold rectProd W; exact_mod_cast hm r
  have s (r : Rect V) : v (flipRow r) = v r ∧ v (flipCol r) = v r ∧
      v (flipBoth r) = v r ∧ v (transposeRect r) = v r := by
    rcases r with ⟨⟨i,j⟩,k,l⟩
    simp only [v,rectProd,flipRow,flipCol,flipBoth,transposeRect,Prod.swap]
    have s' (i j : V) : massOf w (j,i) = massOf w (i,j) := sym (i,j)
    rw [s' j i,s' l k,s' j k,s' l i]
    exact ⟨by ring,by ring,by ring,by ring⟩
  have sm (f : Rect V → Rect V) (h : ∀ r, v (f r) = v r) (r) : m (f r) = m r := by
    have he : (m (f r):ℚ) = m r := by rw [hm,hm,h]
    exact_mod_cast he
  have S : RectSymm m := ⟨sm _ (fun r => (s r).1),sm _ (fun r => (s r).2.1),
    sm _ (fun r => (s r).2.2.1),sm _ (fun r => (s r).2.2.2)⟩
  obtain ⟨e,he⟩ := pos
  have me : 0 < m (e,e) := by
    have h : 0 < (m (e,e):ℚ) := by rw [hm]; exact mul_pos (by exact_mod_cast hL) (by
          change 0 < massOf w e * massOf w e * massOf w e * massOf w e; positivity)
    exact_mod_cast h
  have size : 0 < Fintype.card (Slots m) := by
    rw [Fintype.card_pos_iff]; exact ⟨⟨(e,e),⟨0,me⟩⟩⟩
  have hsup e (h : rowMass m e ≠ 0) : 0 < W e := by
    refine (W0 e).lt_of_ne' ?_
    intro hn
    have k := rect_row_mass m W L hmr e
    rw [hn,mul_zero,zero_mul] at k
    exact h (by exact_mod_cast k)
  have rooted := markedRootSupported (fun e z => (w e z:ℝ)) (rawRoot W) (fun z => (a z:ℝ))
    (fun e z => by exact_mod_cast hw e z) (fun e h => rpos e (by simpa [W,massOf] using h))
    (fun z => by exact_mod_cast ha z) (fun z => by
      simpa [rawRoot,W,massOf] using congrArg (fun q : ℚ => (q:ℝ)) (normal z))
  have rgap : Matrix.trace ((rawTransfer U W)^5) < 1 := by
    let M := ratTransfer (corrected w a) (massOf w)
    have hh : rawTransfer U W = (Rat.castHom ℝ).mapMatrix M := by ext i j; simp [rawTransfer,M,ratTransfer,U,W]
    rw [hh,←map_pow]
    change Matrix.trace ((Rat.castHom ℝ).mapMatrix (M^5)) < 1
    simpa [RingHom.mapMatrix_apply,Matrix.trace] using (show ((Matrix.trace (M^5):ℚ):ℝ) < 1 by dsimp only [M]; exact_mod_cast gap)
  apply word_lift m size S U W U0 W0 (fun e h => Upos e (hsup e h)) hsup _ rgap
  intro t ht
  let n (r : Rect V) := t*m r
  have ns : RectSymm n := ⟨fun r => congrArg (t*·) (S.row r),fun r => congrArg (t*·) (S.col r),
    fun r => congrArg (t*·) (S.opposite r),fun r => congrArg (t*·) (S.transpose r)⟩
  have hn (r) : (n r:ℝ) = ((t:ℝ)*L) * rectProd W r := by simp [n,hmr,mul_assoc]
  have cpos : 0 < (t:ℝ)*(L:ℝ) := mul_pos (by exact_mod_cast ht) (by exact_mod_cast hL)
  rw [score_identity n ns U W W0 Upos rpos _ cpos hn]
  apply mul_nonneg cpos.le
  simpa [W,U,massOf,corrected] using rooted
end
end RectangleWitness
end

/-! ## FiniteCounterexample -/
section

namespace Mo510001.FiniteLayers
open Finset Matrix TagSectors NegativeModel TagTransfer TagModel ActivationBridge ActivationDensity MarkedParity
open UniformFinite (avg)
open RectangleWitness

theorem via_geometry {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] (L : Layer T)
    (hn : ∀ r z t p, 0 ≤ L r z t p)
    (hm : ∀ r z t, avg (L r z t)=1)
    (hs : ∀ r z (t : Tag) (p : T×T), L r z t.swap p.swap = L r z t p)
    (hA : ∀ r d, |geomLadder L r d - CoordinateCounts.ladder r d| ≤ 1/10^62)
    (hR : ∀ r z q, |geomSquare L r z q - CoordinateCounts.square r z q| ≤ 1/10^62) :
    ¬ (type_of% @OMA.S_mo_510001.main) := by
  apply rational_fifth (W L) (rawDen L) (W_nonneg L hn) (rawDen_positive L hR)
    (total_symmetric L hs) (total_pos L hm hn) _ (kernel_negative L hA hR)
  intro z
  rw [raw_balance L hm]
  apply sum_congr rfl; intro e _
  congr 1
  unfold rawR rawRoot
  apply sum_congr rfl; intro f _
  change total L (cross e f) * total L f * total L (cross f e) =
    total L f * total L (cross f e) * total L (cross e f)
  ring

end Mo510001.FiniteLayers
end

/-! ## RankPattern -/
section
namespace Mo510001.RankGeometry
open Finset TagSectors NegativeModel TagTransfer TagModel ActivationBridge ActivationDensity MarkedParity FiniteLayers

structure Pattern where
  rung : Fin 5 → ℤ
  side : Fin 5 → ℤ
  rev : Fin 5 → ℤ

def patternWeight {T : Type*} (edge : ℤ → T×T → ℚ) (s : Pattern) (p : Fin 5 → T×T) : ℚ :=
  ∏ j, edge (s.rung (next j)) (p (next j)) * edge (s.side j) (cross (p j) (p (next j))) *
    edge (s.rev j) (cross (p (next j)) (p j))

def patternParity (s : Pattern) : ℤ := ∏ j, (1 + s.rung j * s.rung (next j) * s.side j * s.rev j)

def Valid (s : Pattern) : Prop := ∀ j, |s.rung j| ≤ 1 ∧ |s.side j| ≤ 1 ∧ |s.rev j| ≤ 1

theorem value_trit : ∀ r z, value r z = 0 ∨ value r z = 1 ∨ value r z = -1 := by decide +kernel

theorem edgeTwist_unit (r : Six) (t : Tag) :
    edgeTwist r t.1 t.2 = 1 ∨ edgeTwist r t.1 t.2 = -1 := by
  unfold edgeTwist
  cases coefficient r with
  | none => simp
  | some c => change bitSign _ = 1 ∨ bitSign _ = -1; unfold bitSign; split <;> simp

noncomputable def label (r : Six) (z : State) (t : Tag) : ℤ :=
  (value r z * edgeTwist r t.1 t.2).num

theorem label_cast (r : Six) (z : State) (t : Tag) :
    (label r z t : ℚ) = value r z * edgeTwist r t.1 t.2 := by
  unfold label
  rcases value_trit r z with h|h|h <;> rcases edgeTwist_unit r t with k|k <;> rw [h,k] <;> norm_num

theorem label_bound (r : Six) (z : State) (t : Tag) : |label r z t| ≤ 1 := by
  unfold label
  rcases value_trit r z with h|h|h <;> rcases edgeTwist_unit r t with k|k <;> rw [h,k] <;> norm_num

theorem label_swap (r : Six) (z : State) (t : Tag) : label r z t.swap = label r z t := by
  unfold label edgeTwist
  cases coefficient r with
  | none => rfl
  | some c => simp only [Prod.fst_swap,Prod.snd_swap]; rw [show c*t.2*t.1=c*t.1*t.2 by ring]

noncomputable def layerOf {T : Type*} (edge : ℤ → T×T → ℚ) : Layer T := fun r z t => edge (label r z t)

noncomputable def ladderPattern (r : Six) (d : Draw) : Pattern where
  rung j := label r (d.1 j).1 (d.1 j).2
  side j := label r (d.2 j).1 (cross (d.1 j).2 (d.1 (next j)).2)
  rev j := label r (d.2 j).2 (cross (d.1 (next j)).2 (d.1 j).2)

theorem ladder_valid (r : Six) (d : Draw) : Valid (ladderPattern r d) :=
  fun _ => ⟨label_bound .., label_bound .., label_bound ..⟩

theorem ladder_pattern_weight {T : Type*} [Fintype T] (edge : ℤ → T×T → ℚ) (r : Six) (d : Draw) :
    geomLadder (layerOf edge) r d = UniformFinite.avg (patternWeight edge (ladderPattern r d)) := rfl

theorem ladder_pattern_parity (r : Six) (d : Draw) :
    ((patternParity (ladderPattern r d)):ℚ) = CoordinateCounts.ladder r d := by
  simp only [patternParity,CoordinateCounts.ladder,CoordinateCounts.parity,Int.cast_prod,Int.cast_add,
    Int.cast_mul,Int.cast_one,ladderPattern,label_cast]
  apply prod_congr rfl; intro j _
  rw [rectangle_twist]
  simp only [FiniteLayers.cross]
  ring

end Mo510001.RankGeometry
end

/-! ## SquarePattern -/
section

namespace Mo510001.RankGeometry
open Finset TagSectors NegativeModel TagTransfer TagModel ActivationBridge ActivationDensity MarkedParity FiniteLayers
open UniformFinite (avg)
noncomputable section

def fourPattern (a b c d : ℤ) : Pattern where
  rung i := if i=0 then a else if i=1 then b else 0
  side i := if i=0 then c else 0
  rev i := if i=0 then d else 0

theorem four_pattern_bound {a b c d : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) (i : Fin 5) :
    |(fourPattern a b c d).rung i| ≤ 1 ∧ |(fourPattern a b c d).side i| ≤ 1 ∧
        |(fourPattern a b c d).rev i| ≤ 1 := by
  simp only [fourPattern]; split_ifs <;> simp_all

private theorem uniform_first_two {X : Type*} [Fintype X] [Nonempty X] (f : X×X → ℚ) :
    avg (fun p : Fin 5 → X => f (p 0,p 1)) = avg f := by
  simp only [avg,sum_five,Fintype.card_fun,Fintype.card_prod,Nat.cast_pow,Nat.cast_mul,
    Fintype.sum_prod_type,Matrix.cons_val_zero,Matrix.cons_val_one,Fintype.card_fin,
    sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  have hx : (Fintype.card X:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
  field_simp

theorem four_pattern_parity (a b c d : ℤ) : patternParity (fourPattern a b c d) = 1+a*b*c*d := by
  simp [patternParity,Fin.prod_univ_succ,fourPattern,next]

theorem four_pattern_weight {T : Type*} (edge : ℤ → T×T → ℚ) (zero : ∀ p, edge 0 p = 1)
    (a b c d : ℤ) (p : Fin 5 → T×T) :
    patternWeight edge (fourPattern a b c d) p =
      edge a (p 0) * edge b (p 1) * edge c (cross (p 0) (p 1)) * edge d (cross (p 1) (p 0)) := by
  simp [patternWeight,Fin.prod_univ_succ,fourPattern,next,zero]
  ring

theorem fixed_square_from_patterns {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
    (edge : ℤ → T×T → ℚ) (zero : ∀ p, edge 0 p = 1) (eps : ℚ)
    (h : ∀ s : Pattern, (∀ i, |s.rung i| ≤ 1 ∧ |s.side i| ≤ 1 ∧ |s.rev i| ≤ 1) →
      |avg (patternWeight edge s) - (patternParity s:ℚ)| ≤ eps) (r : Six) (z : State) (q : CornerDraw) :
    |geomSquare (layerOf edge) r z q - CoordinateCounts.square r z q| ≤ eps := by
  let a := label r z q.1
  let b := label r q.2.2.1 q.2.1
  let c := label r q.2.2.2.1 (cross q.1 q.2.1)
  let d := label r q.2.2.2.2 (cross q.2.1 q.1)
  have h4 := h (fourPattern a b c d) (four_pattern_bound (label_bound ..) (label_bound ..)
    (label_bound ..) (label_bound ..))
  have hw : avg (patternWeight edge (fourPattern a b c d)) = geomSquare (layerOf edge) r z q := by
    rw [geomSquare,←uniform_first_two (fixedSquare (layerOf edge) r z q)]
    exact UniformFinite.congr (fun p => four_pattern_weight edge zero a b c d p)
  have hp : ((patternParity (fourPattern a b c d)):ℚ) = CoordinateCounts.square r z q := by
    rw [four_pattern_parity]
    simp only [a,b,c,d,Int.cast_add,Int.cast_mul,Int.cast_one,label_cast,
      CoordinateCounts.square,CoordinateCounts.parity,rectangle_twist,cross]
    ring
  rwa [hw,hp] at h4
end
end Mo510001.RankGeometry
end

/-! ## LightCone -/
section

namespace Moladder.LightCone

variable {F : Type*} [Field F] [DecidableEq F]

abbrev Point (F : Type*) := F × F × F

def det (A : Point F) : F := A.1 * A.2.2 - A.2.1 ^ 2

def ray : Option F → F → Point F
  | none, t => (0, 0, t)
  | some u, t => (t, t*u, t*u^2)

def eval (A : Point F) : Option F → F
  | none => A.1
  | some u => A.2.2 - 2*A.2.1*u + A.1*u^2

def pencil (A B : Point F) : Point F :=
  (det A * B.1 - det B * A.1, det A * B.2.1 - det B * A.2.1,
   det A * B.2.2 - det B * A.2.2)

theorem det_ray (u : Option F) (t : F) : det (ray u t) = 0 := by
  cases u <;> simp [det, ray] <;> ring

theorem det_sub_ray (A : Point F) (u : Option F) (t : F) :
    det (A - ray u t) = det A - t * eval A u := by
  cases u <;> simp [det, ray, eval] <;> ring

theorem pencil_eval (A B : Point F) (u : Option F) :
    eval (pencil A B) u = det A * eval B u - det B * eval A u := by
  cases u <;> simp [pencil, eval] <;> ring

theorem pencil_det (A B : Point F) :
    det (pencil A B) = det A * det B * det (A-B) := by
  simp [pencil,det]; ring

def direction (Y : Point F) := if Y.1 = 0 then none else some (Y.2.1/Y.1)
def scale (Y : Point F) := if Y.1 = 0 then Y.2.2 else Y.1

theorem ray_rebuild {Y : Point F} (h : det Y = 0) :
    ray (direction Y) (scale Y) = Y := by
  obtain ⟨a,b,c⟩ := Y
  simp only [det] at h
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using h
    subst b
    simp [direction,scale,ray]
  · simp [direction,scale,ha,ray]
    constructor <;> field_simp <;> linear_combination -h

theorem direction_ray {t : F} (ht : t ≠ 0) (u : Option F) :
    direction (ray u t) = u := by
  cases u <;> simp [ray,direction,ht]

theorem ray_nonzero {t : F} (ht : t ≠ 0) (u : Option F) : ray u t ≠ 0 := by
  cases u <;> simp [ray,ht]

theorem good_direction {A B : Point F} {d : Option F} (hA : det A ≠ 0)
    (hgood : ∀ e, eval A e = 0 → eval B e ≠ 0)
    (hp : eval (pencil A B) d = 0) : eval A d ≠ 0 := by
  intro ha
  rw [pencil_eval,ha,mul_zero,sub_zero] at hp
  exact hgood d ha ((mul_eq_zero.mp hp).resolve_left hA)

def Center (A B : Point F) :=
  {Y : Point F // Y ≠ 0 ∧ det Y = 0 ∧ det (A-Y) = 0 ∧ det (B-Y) = 0}

def Zeros (D : Point F) := {d : Option F // eval D d = 0}

noncomputable def centerEquiv (A B : Point F) (hA : det A ≠ 0)
    (hgood : ∀ e, eval A e = 0 → eval B e ≠ 0) : Center A B ≃ Zeros (pencil A B) := by
  let φ : Center A B → Zeros (pencil A B) := fun ⟨Y,hy⟩ => by
    have ha := hy.2.2.1
    have hb := hy.2.2.2
    have hrepr := ray_rebuild hy.2.1
    rw [← hrepr, det_sub_ray] at ha hb
    refine ⟨direction Y, ?_⟩
    rw [pencil_eval]
    linear_combination (eval B (direction Y))*ha - (eval A (direction Y))*hb
  let ψ : Zeros (pencil A B) → Center A B := fun ⟨d,hd⟩ => by
    have had := good_direction hA hgood hd
    let t := det A / eval A d
    have ht : t ≠ 0 := div_ne_zero hA had
    refine ⟨ray d t, ray_nonzero ht _, det_ray _ _, ?_, ?_⟩
    · rw [det_sub_ray]; dsimp [t]; field_simp <;> ring
    · rw [det_sub_ray]; dsimp [t]; rw [pencil_eval] at hd
      field_simp; linear_combination -hd
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro ⟨Y,hy⟩
    apply Subtype.ext
    change ray (direction Y) (det A/eval A (direction Y)) = Y
    have hrepr := ray_rebuild hy.2.1
    have ha := hy.2.2.1
    rw [← hrepr,det_sub_ray] at ha
    have hd : eval A (direction Y) ≠ 0 := by
      intro he; rw [he,mul_zero,sub_zero] at ha; exact hA ha
    rw [(div_eq_iff hd).mpr (sub_eq_zero.mp ha), hrepr]
  · intro ⟨d,hd⟩
    apply Subtype.ext
    exact direction_ray (div_ne_zero hA (good_direction hA hgood hd)) d

def SqRoots (v : F) := {x : F // x^2 = v}

noncomputable def directionSqrtEquiv (D : Point F) (ha : D.1 ≠ 0) :
    Zeros D ≃ SqRoots (-det D) := by
  let φ : Zeros D → SqRoots (-det D) := fun ⟨d,hd⟩ => by
    cases d with
    | none => exact (ha hd).elim
    | some u =>
      refine ⟨D.1*u-D.2.1, ?_⟩
      change D.2.2 - 2 * D.2.1*u + D.1*u^2 = 0 at hd
      unfold det
      linear_combination D.1 * hd
  let ψ : SqRoots (-det D) → Zeros D := fun ⟨y,hy⟩ => by
    refine ⟨some ((y+D.2.1)/D.1), ?_⟩
    simp only [eval]
    unfold det at hy
    field_simp
    linear_combination hy
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro ⟨u,hu⟩
    cases u with
    | none => exact (ha hu).elim
    | some v =>
      apply Subtype.ext
      change some ((D.1*v - D.2.1 + D.2.1)/D.1) = some v
      congr 1; field_simp; ring
  · intro ⟨y,hy⟩
    apply Subtype.ext
    change D.1*((y+D.2.1)/D.1)-D.2.1 = y
    field_simp
    ring

noncomputable instance [Fintype F] (A B : Point F) : Fintype (Center A B) :=
  inferInstanceAs (Fintype {Y : Point F // _})
noncomputable instance [Fintype F] (D : Point F) : Fintype (Zeros D) :=
  inferInstanceAs (Fintype {d : Option F // _})
noncomputable instance [Fintype F] (a : F) : Fintype (SqRoots a) :=
  inferInstanceAs (Fintype {x : F // x^2=a})

theorem center_card_generic [Fintype F] (hodd : ringChar F ≠ 2) (A B : Point F)
    (hA : det A ≠ 0) (hgood : ∀ e, eval A e = 0 → eval B e ≠ 0)
    (hp : (pencil A B).1 ≠ 0) :
    (Fintype.card (Center A B) : ℤ) =
      quadraticChar F (-(det A * det B * det (A-B))) + 1 := by
  have he := (centerEquiv A B hA hgood).trans (directionSqrtEquiv (pencil A B) hp)
  rw [Fintype.card_congr he, ← pencil_det]
  have h := quadraticChar_card_sqrts hodd (-det (pencil A B))
  rw [Set.toFinset_card] at h
  exact h

noncomputable def zeroLeadingEquiv (D : Point F) (ha : D.1 = 0)
    (hb : D.2.1 ≠ 0) (h2 : (2:F) ≠ 0) : Zeros D ≃ Bool := by
  let t := D.2.2 / (2 * D.2.1)
  let φ : Zeros D → Bool := fun d => d.val.isSome
  let ψ : Bool → Zeros D := fun k =>
    match k with
    | false => ⟨none, ha⟩
    | true => ⟨some t, by simp only [eval,ha,zero_mul,add_zero]; dsimp [t]; field_simp; ring⟩
  refine ⟨φ,ψ,?_,?_⟩
  · intro ⟨d,hd⟩
    cases d with
    | none => rfl
    | some u =>
      apply Subtype.ext
      change some t = some u
      congr 1
      change D.2.2 / (2 * D.2.1) = u
      apply (div_eq_iff (mul_ne_zero h2 hb)).mpr
      simp only [eval,ha,zero_mul,add_zero] at hd
      linear_combination hd
  · intro k; cases k <;> rfl

theorem zero_count [Fintype F] (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (D : Point F) (hd : det D ≠ 0) :
    (Fintype.card (Zeros D) : ℤ) = quadraticChar F (-det D) + 1 := by
  by_cases ha : D.1 = 0
  · have hb : D.2.1 ≠ 0 := by
      intro h
      exact hd (by simp [det,ha,h])
    have hdet : -det D = D.2.1^2 := by simp [det,ha]
    rw [Fintype.card_congr (zeroLeadingEquiv D ha hb h2), hdet,
      quadraticChar_sq_one' hb]
    decide
  · rw [Fintype.card_congr (directionSqrtEquiv D ha)]
    have h := quadraticChar_card_sqrts hodd (-det D)
    rw [Set.toFinset_card] at h
    exact h

theorem transverse_center_count [Fintype F] (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (A B : Point F) (ha : det A ≠ 0) (hb : det B ≠ 0) (hab : det (A-B) ≠ 0)
    (hgood : ∀ e, eval A e = 0 → eval B e ≠ 0) :
    (Fintype.card (Center A B) : ℤ) =
      quadraticChar F (-(det A * det B * det (A-B))) + 1 := by
  have hp : det (pencil A B) ≠ 0 := by rw [pencil_det]; exact mul_ne_zero (mul_ne_zero ha hb) hab
  rw [Fintype.card_congr (centerEquiv A B ha hgood), zero_count hodd h2 _ hp, pencil_det]

def DoubleCenter (A : Point F) :=
  {Y : Point F // Y ≠ 0 ∧ det Y = 0 ∧ det (A-Y) = 0}
noncomputable instance [Fintype F] (A : Point F) : Fintype (DoubleCenter A) :=
  inferInstanceAs (Fintype {_Y : Point F // _})

noncomputable def doubleCenterEquiv (A : Point F) (ha : det A ≠ 0) :
    DoubleCenter A ≃ {d : Option F // eval A d ≠ 0} := by
  let φ : DoubleCenter A → {d : Option F // eval A d ≠ 0} := fun ⟨Y,hy⟩ => by
    have he := hy.2.2
    rw [← ray_rebuild hy.2.1,det_sub_ray] at he
    refine ⟨direction Y,?_⟩
    intro h
    rw [h,mul_zero,sub_zero] at he
    exact ha he
  let ψ : {d : Option F // eval A d ≠ 0} → DoubleCenter A := fun ⟨d,hd⟩ => by
    have ht := div_ne_zero ha hd
    refine ⟨ray d (det A / eval A d),ray_nonzero ht _,det_ray _ _,?_⟩
    rw [det_sub_ray]
    field_simp
    ring
  refine ⟨φ,ψ,?_,?_⟩
  · intro ⟨Y,hy⟩
    apply Subtype.ext
    change ray (direction Y) (det A / eval A (direction Y)) = Y
    have he := hy.2.2
    have hrepr := ray_rebuild hy.2.1
    rw [← hrepr,det_sub_ray] at he
    have hd : eval A (direction Y) ≠ 0 := by
      intro h; rw [h,mul_zero,sub_zero] at he; exact ha he
    rw [(div_eq_iff hd).mpr (sub_eq_zero.mp he),hrepr]
  · intro ⟨d,hd⟩
    apply Subtype.ext
    exact direction_ray (div_ne_zero ha hd) _

theorem transverse_pair_count [Fintype F] (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (A : Point F) (ha : det A ≠ 0) :
    (Fintype.card (DoubleCenter A) : ℤ) = Fintype.card F - quadraticChar F (-det A) := by
  have hle := Fintype.card_subtype_le (fun d : Option F => eval A d = 0)
  have hcount := zero_count hodd h2 A ha
  rw [Fintype.card_congr (doubleCenterEquiv A ha), Fintype.card_subtype_compl,
    Nat.cast_sub hle, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  change (_:ℤ) + 1 - (Fintype.card (Zeros A) : ℤ) = _
  rw [hcount]
  ring

def cross (u v : Option F) : F :=
  match u,v with
  | none, none => 0
  | none, some _ => -1
  | some _, none => 1
  | some x,some y => y-x

theorem det_ray_difference (u v : Option F) (t s : F) :
    det (ray u t - ray v s) = (-1) * t * s * cross u v ^ 2 := by
  cases u <;> cases v <;> simp [det,ray,cross] <;> ring

theorem rank_sign_pair [Fintype F] (Y Z : Point F) (hy : det Y = 0) (hz : det Z = 0)
    (hn : det (Y-Z) ≠ 0) :
    quadraticChar F (det (Y-Z)) =
      quadraticChar F (-1) * quadraticChar F (scale Y) * quadraticChar F (scale Z) := by
  have hxy : det (Y-Z) = (-1) * scale Y * scale Z * cross (direction Y) (direction Z)^2 := by
    calc
      _ = det (ray (direction Y) (scale Y) - ray (direction Z) (scale Z)) := by
        rw [ray_rebuild hy, ray_rebuild hz]
      _ = _ := det_ray_difference _ _ _ _
  have hc : cross (direction Y) (direction Z) ≠ 0 := by
    intro h; apply hn; simp [hxy,h]
  rw [hxy, map_mul, map_mul, map_mul, quadraticChar_sq_one' hc, mul_one]

def rankSign [Fintype F] (Y : Point F) : ℤ := quadraticChar F (scale Y)

theorem scale_nonzero {Y : Point F} (hy : det Y = 0) (hn : Y ≠ 0) : scale Y ≠ 0 := by
  intro h
  apply hn
  rw [← ray_rebuild hy,h]; cases direction Y <;> simp [ray]

theorem rankSign_unit [Fintype F] {Y : Point F} (hy : det Y = 0) (hn : Y ≠ 0) :
    rankSign Y = 1 ∨ rankSign Y = -1 := quadraticChar_dichotomy (scale_nonzero hy hn)

theorem det_neg (Y : Point F) : det (-Y) = det Y := by simp [det]

theorem neg_scale (Y : Point F) : scale (-Y) = -scale Y := by
  by_cases h : Y.1=0 <;> simp [scale,h]

def orient : Bool → ℤ
  | false => -1
  | true => 1

def alignedThree (A B C r s t : ℤ) : ℤ :=
  ∑ b : Bool, if A = orient b*r ∧ B = orient b*s ∧ C = orient b*t then 1 else 0

def alignedPair (A B r s : ℤ) : ℤ :=
  ∑ b : Bool, if A = orient b*r ∧ B = orient b*s then 1 else 0

theorem alignment_three {A B C r s t : ℤ}
    (hA : A=1 ∨ A = -1) (hB : B=1 ∨ B = -1) (hC : C=1 ∨ C = -1)
    (hr : r=1 ∨ r = -1) (hs : s=1 ∨ s = -1) (ht : t=1 ∨ t = -1) :
    alignedThree A B C r s t =
      if A*B=r*s ∧ A*C=r*t ∧ B*C=s*t then 1 else 0 := by
  rcases hA with rfl|rfl <;> rcases hB with rfl|rfl <;> rcases hC with rfl|rfl <;>
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> decide

theorem alignment_pair {A B r s : ℤ} (hA : A=1 ∨ A = -1) (hB : B=1 ∨ B = -1)
    (hr : r=1 ∨ r = -1) (hs : s=1 ∨ s = -1) :
    alignedPair A B r s = if A*B=r*s then 1 else 0 := by
  rcases hA with rfl|rfl <;> rcases hB with rfl|rfl <;>
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> decide

theorem sign_prod_of_null [Fintype F] (hm : quadraticChar F (-1) = 1)
    {U V : Point F} (hu : det U = 0) (hv : det V = 0) (huv : det (U - V) ≠ 0) :
    rankSign U * rankSign V = quadraticChar F (det (U - V)) := by
  rw [rank_sign_pair U V hu hv huv,hm,one_mul]; rfl

def match3 [Fintype F] (A B : Point F) (r s t : ℤ) : Prop :=
  quadraticChar F (det A) = r*s ∧ quadraticChar F (det B) = r*t ∧
    quadraticChar F (det (A-B)) = s*t

instance [Fintype F] (A B : Point F) (r s t : ℤ) : Decidable (match3 A B r s t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem triple_orient_count [Fintype F] (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (hm : quadraticChar F (-1) = 1) (A B : Point F) (ha : det A ≠ 0) (hb : det B ≠ 0)
    (hab : det (A-B) ≠ 0) (hgood : ∀ e, eval A e = 0 → eval B e ≠ 0)
    {r s t : ℤ} (hr : r=1 ∨ r = -1) (hs : s=1 ∨ s = -1) (ht : t=1 ∨ t = -1) :
    (∑ Y : Center A B, alignedThree (rankSign (-Y.val)) (rankSign (A-Y.val))
      (rankSign (B-Y.val)) r s t) = if match3 A B r s t then 2 else 0 := by
  have align (Y : Center A B) : alignedThree (rankSign (-Y.val)) (rankSign (A-Y.val))
      (rankSign (B-Y.val)) r s t = if match3 A B r s t then 1 else 0 := by
    obtain ⟨yn,hy,hya,hyb⟩ := Y.property
    have ha0 : A-Y.val ≠ 0 := fun h => ha ((sub_eq_zero.mp h) ▸ hy)
    have hb0 : B-Y.val ≠ 0 := fun h => hb ((sub_eq_zero.mp h) ▸ hy)
    have hsub1 : -Y.val - (A-Y.val) = -A := by abel
    have hsub2 : -Y.val - (B-Y.val) = -B := by abel
    have hsub3 : (A-Y.val) - (B-Y.val) = A-B := by abel
    have hneg : det (-Y.val) = 0 := by rw [det_neg,hy]
    have h₁ := sign_prod_of_null hm hneg hya (by rwa [hsub1,det_neg])
    have h₂ := sign_prod_of_null hm hneg hyb (by rwa [hsub2,det_neg])
    have h₃ := sign_prod_of_null hm hya hyb (by rwa [hsub3])
    rw [hsub1,det_neg] at h₁; rw [hsub2,det_neg] at h₂; rw [hsub3] at h₃
    rw [alignment_three (rankSign_unit hneg (neg_ne_zero.mpr yn)) (rankSign_unit hya ha0)
      (rankSign_unit hyb hb0) hr hs ht,h₁,h₂,h₃]
    rfl
  simp_rw [align]
  by_cases h : match3 A B r s t
  · have hχ : quadraticChar F (-(det A * det B * det (A-B))) = 1 := by
      obtain ⟨h₁,h₂,h₃⟩ := h
      rw [← neg_one_mul, map_mul, map_mul, map_mul, hm, h₁,h₂,h₃]
      rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> decide
    simp [h,transverse_center_count hodd h2 A B ha hb hab hgood,hχ]
  · simp [h]

theorem pair_orient_count [Fintype F] (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (hm : quadraticChar F (-1) = 1) (A : Point F) (ha : det A ≠ 0)
    {r s : ℤ} (hr : r=1 ∨ r = -1) (hs : s=1 ∨ s = -1) :
    (∑ Y : DoubleCenter A, alignedPair (rankSign (-Y.val)) (rankSign (A-Y.val)) r s) =
      if quadraticChar F (det A) = r*s then Fintype.card F - quadraticChar F (-det A)
      else 0 := by
  have align (Y : DoubleCenter A) :
      alignedPair (rankSign (-Y.val)) (rankSign (A-Y.val)) r s =
        if quadraticChar F (det A) = r*s then 1 else 0 := by
    obtain ⟨yn,hy,hya⟩ := Y.property
    have ha0 : A-Y.val ≠ 0 := fun h => ha ((sub_eq_zero.mp h) ▸ hy)
    have hsub : -Y.val - (A-Y.val) = -A := by abel
    have hy' : det (-Y.val) = 0 := by rwa [det_neg]
    have hc := sign_prod_of_null hm hy' hya (by rwa [hsub,det_neg])
    rw [hsub,det_neg] at hc
    rw [alignment_pair (rankSign_unit hy' (neg_ne_zero.mpr yn))
      (rankSign_unit hya ha0) hr hs,hc]
  simp_rw [align]
  by_cases h : quadraticChar F (det A) = r*s
  · simp only [if_pos h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      transverse_pair_count hodd h2 A ha]
  · simp only [if_neg h,Finset.sum_const_zero]

def incidence [Fintype F] (X : Point F) (r : ℤ) : ℤ :=
  if X ≠ 0 ∧ det X = 0 ∧ rankSign X = r then 1 else 0

def rawThree [Fintype F] (A B : Point F) (r s t : ℤ) : ℤ :=
  ∑ Y : Point F, ∑ β : Bool, incidence (-Y) (orient β*r) *
    incidence (A-Y) (orient β*s) * incidence (B-Y) (orient β*t)

def rawPair [Fintype F] (A : Point F) (r s : ℤ) : ℤ :=
  ∑ Y : Point F, ∑ β : Bool, incidence (-Y) (orient β*r) * incidence (A-Y) (orient β*s)

private theorem sum_supported {I : Type*} [Fintype I] (P : I → Prop) [DecidablePred P]
    (f : I → ℤ) (h : ∀ x, ¬P x → f x = 0) :
    ∑ x, f x = ∑ x : {y // P y}, f x := by
  rw [← Fintype.sum_subtype_add_sum_subtype P f]
  have h0 : ∀ x : {y // ¬P y}, f x = 0 := fun x => h x x.property
  simp_rw [h0]; simp

theorem raw_three_formula [Fintype F] (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (hm : quadraticChar F (-1) = 1) (A B : Point F) (ha : det A ≠ 0) (hb : det B ≠ 0)
    (hab : det (A-B) ≠ 0) (hgood : ∀ e, eval A e = 0 → eval B e ≠ 0)
    {r s t : ℤ} (hr : r=1 ∨ r = -1) (hs : s=1 ∨ s = -1) (ht : t=1 ∨ t = -1) :
    rawThree A B r s t = if match3 A B r s t then 2 else 0 := by
  let P (Y : Point F) := Y ≠ 0 ∧ det Y = 0 ∧ det (A-Y)=0 ∧ det (B-Y)=0
  let f (Y : Point F) := ∑ β : Bool, incidence (-Y) (orient β*r) *
    incidence (A-Y) (orient β*s) * incidence (B-Y) (orient β*t)
  have outside : ∀ Y, ¬ P Y → f Y = 0 := by
    intro Y hY
    apply Finset.sum_eq_zero
    intro β _
    dsimp [P] at hY
    simp only [incidence,neg_ne_zero,det_neg]
    split_ifs <;> simp_all
  change ∑ Y, f Y = _
  rw [sum_supported P f outside, ← triple_orient_count hodd h2 hm A B ha hb hab hgood hr hs ht]
  change (∑ Y : Center A B, f Y.val) = _
  apply Finset.sum_congr rfl
  intro Y _
  obtain ⟨yn,hy,hya,hyb⟩ := Y.property
  have ha0 : A-Y.val ≠ 0 := fun h => ha ((sub_eq_zero.mp h) ▸ hy)
  have hb0 : B-Y.val ≠ 0 := fun h => hb ((sub_eq_zero.mp h) ▸ hy)
  apply Finset.sum_congr rfl
  intro β _
  simp only [incidence,neg_ne_zero,yn,det_neg,hy,hya,hyb,ha0,hb0,true_and]
  split_ifs <;> simp_all

theorem raw_pair_formula [Fintype F] (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (hm : quadraticChar F (-1) = 1) (A : Point F) (ha : det A ≠ 0)
    {r s : ℤ} (hr : r=1 ∨ r = -1) (hs : s=1 ∨ s = -1) :
    rawPair A r s = if quadraticChar F (det A)=r*s then
      Fintype.card F-quadraticChar F (-det A) else 0 := by
  let P (Y : Point F) := Y ≠ 0 ∧ det Y = 0 ∧ det (A-Y)=0
  let f (Y : Point F) := ∑ β : Bool, incidence (-Y) (orient β*r) * incidence (A-Y) (orient β*s)
  have outside : ∀ Y, ¬ P Y → f Y = 0 := by
    intro Y hY
    apply Finset.sum_eq_zero
    intro β _
    dsimp [P] at hY
    simp only [incidence,neg_ne_zero,det_neg]
    split_ifs <;> simp_all
  change ∑ Y, f Y = _
  rw [sum_supported P f outside, ← pair_orient_count hodd h2 hm A ha hr hs]
  change (∑ Y : DoubleCenter A, f Y.val) = _
  apply Finset.sum_congr rfl
  intro Y _
  obtain ⟨yn,hy,hya⟩ := Y.property
  have ha0 : A-Y.val ≠ 0 := fun h => ha ((sub_eq_zero.mp h) ▸ hy)
  apply Finset.sum_congr rfl
  intro β _
  simp only [incidence,neg_ne_zero,yn,det_neg,hy,hya,ha0,true_and]
  split_ifs <;> simp_all

def NonzeroCone (F : Type*) [Field F] := {Y : Point F // Y ≠ 0 ∧ det Y = 0}

noncomputable instance [Fintype F] : Fintype (NonzeroCone F) :=
  inferInstanceAs (Fintype {_Y : Point F // _})

noncomputable def coneChart : NonzeroCone F ≃ Option F × Fˣ where
  toFun Y := (direction Y.val, Units.mk0 (scale Y.val) (scale_nonzero Y.property.2 Y.property.1))
  invFun d := ⟨ray d.1 d.2, ray_nonzero d.2.ne_zero _, det_ray _ _⟩
  left_inv Y := Subtype.ext (ray_rebuild Y.property.2)
  right_inv d := by
    obtain ⟨u,t⟩ := d
    apply Prod.ext
    · exact direction_ray t.ne_zero u
    · apply Units.ext
      change scale (ray u t.val) = t.val
      cases u <;> simp [scale,ray,t.ne_zero]

theorem cone_card [Fintype F] : Fintype.card (NonzeroCone F) =
    (Fintype.card F + 1)*(Fintype.card F - 1) := by
  rw [Fintype.card_congr (coneChart (F:=F)),Fintype.card_prod,Fintype.card_option,
      Fintype.card_units]

def rawOne [Fintype F] (r : ℤ) : ℤ :=
  ∑ Y : Point F, ∑ β : Bool, incidence (-Y) (orient β*r)

theorem raw_one_formula [Fintype F] {r : ℤ} (hr : r=1 ∨ r = -1) :
    rawOne (F:=F) r = (Fintype.card F : ℤ)^2 - 1 := by
  let P (Y : Point F) := Y ≠ 0 ∧ det Y = 0
  let f (Y : Point F) := ∑ β : Bool, incidence (-Y) (orient β*r)
  have outside : ∀ Y, ¬ P Y → f Y = 0 := by
    intro Y hY
    apply Finset.sum_eq_zero
    intro β _
    dsimp [P] at hY
    simp only [incidence,neg_ne_zero,det_neg]
    split_ifs <;> simp_all
  change ∑ Y, f Y = _
  rw [sum_supported P f outside]
  change (∑ Y : NonzeroCone F, f Y.val) = _
  have val (Y : NonzeroCone F) : f Y.val=1 := by
    obtain ⟨yn,hy⟩ := Y.property
    have hc := rankSign_unit (by rw [det_neg,hy] : det (-Y.val)=0) (neg_ne_zero.mpr yn)
    have hst (v : ℤ) : incidence (-Y.val) v = if rankSign (-Y.val)=v then 1 else 0 := by
      unfold incidence
      by_cases he : rankSign (-Y.val)=v
      · rw [if_pos ⟨neg_ne_zero.mpr yn, by rwa [det_neg], he⟩, if_pos he]
      · rw [if_neg (fun h => he h.2.2), if_neg he]
    dsimp only [f]
    simp_rw [hst]
    rcases hc with h|h <;> rw [h] <;> rcases hr with rfl|rfl <;> decide
  simp_rw [val]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,cone_card,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_sub (Fintype.card_pos (α:=F))]
  ring

end Moladder.LightCone







end

/-! ## SignedColumn -/
section

namespace Moladder.SignedColumn

open LightCone

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

noncomputable def height (F : Type*) [Fintype F] : ℝ :=
  2 * (Fintype.card F : ℝ)^3 / ((Fintype.card F : ℝ)^2-1)

noncomputable def edge (X : Point F) (r : ℤ) : ℝ :=
  height F * (incidence X r : ℝ)

noncomputable def weight (x : Fin 5 → Point F) (s : Finset (Fin 5)) (ξ : Fin 5 → ℤ)
    (Y : Point F) : ℝ :=
  (∑ β : Bool, ∏ i ∈ s, edge (x i-Y) (orient β * ξ i)) / 2

noncomputable def column (x : Fin 5 → Point F) (s : Finset (Fin 5)) (ξ : Fin 5 → ℤ) : ℝ :=
  (∑ Y : Point F, weight x s ξ Y) / (Fintype.card (Point F) : ℝ)

noncomputable def score (x : Fin 5 → Point F) (s : Fin 5 → Finset (Fin 5))
    (ξ : Fin 5 → Fin 5 → ℤ) : ℝ :=
  ∏ j, column x (s j) (ξ j)

end Moladder.SignedColumn
end

/-! ## Mo510001NullCone -/
section

namespace MO510001.SymTwo
abbrev V (K : Type*) := Fin 3 → K

variable {K : Type*} [Field K]

def det (v : V K) : K := v 0 * v 2 - v 1 ^ 2

theorem det_smul (t : K) (v : V K) : det (t • v) = t^2 * det v := by
  simp [det, Pi.smul_apply, smul_eq_mul]; ring

theorem det_neg (v : V K) : det (-v) = det v := by
  simp [det]

/-- Three points pairwise at null displacement lie on one affine null line. -/
theorem dependent_of_null (u v : V K) (hu : det u = 0) (hv : det v = 0)
    (huv : det (v-u) = 0) (h0 : u ≠ 0) : ∃ t : K, v = t • u := by
  simp only [det, Pi.sub_apply] at hu hv huv
  have hpol : u 0*v 2 + u 2*v 0 - 2*u 1*v 1 = 0 := by
    linear_combination hu+hv-huv
  have m01 : u 0*v 1 - u 1*v 0 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination -(v 0)^2 * hu - (u 0)^2 * hv + u 0*v 0*hpol
  have m12 : u 1*v 2 - u 2*v 1 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination -(v 2)^2 * hu - (u 2)^2 * hv + u 2*v 2*hpol
  have m02 : u 0*v 2 - u 2*v 0 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination (u 0*v 2 + u 2*v 0 + 2*u 1*v 1)*hpol -
      4*(v 1)^2 *hu - 4*u 0*u 2 *hv
  have minors (i j : Fin 3) : u i * v j = u j * v i := by
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first | rfl | exact sub_eq_zero.mp m01 | exact (sub_eq_zero.mp m01).symm |
        exact sub_eq_zero.mp m02 | exact (sub_eq_zero.mp m02).symm |
        exact sub_eq_zero.mp m12 | exact (sub_eq_zero.mp m12).symm
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hz; exact h0 (funext hz)
  refine ⟨v i / u i, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination minors i j

/-- All common null-cone centers for two distinct points at null displacement. -/
theorem common_null_centers (x y : V K) (hxy : x ≠ y) (hd : det (y-x) = 0) :
    {z : V K | det (z-x) = 0 ∧ det (z-y) = 0} =
      Set.range (fun t : K => x + t • (y-x)) := by
  ext z
  constructor
  · rintro ⟨hz, hzy⟩
    obtain ⟨t, ht⟩ := dependent_of_null (y-x) (z-x) hd hz (by simpa using hzy)
      (sub_ne_zero.mpr hxy.symm)
    refine ⟨t, ?_⟩
    change x + t • (y-x) = z
    rw [←ht]
    abel
  · rintro ⟨t, rfl⟩
    have h : x + t • (y-x) - y = (t-1) • (y-x) := by
      rw [sub_smul, one_smul]; abel
    change det (x + t • (y-x) - x) = 0 ∧ det (x + t • (y-x) - y) = 0
    rw [add_sub_cancel_left, h, det_smul, det_smul, hd]
    simp

/-- Affine directions on the determinant-zero cone, including its one point at infinity. -/
noncomputable def direction (v : V K) : Option K := by
  classical
  exact if v 0 = 0 then none else some (v 1 / v 0)

def ray : Option K → V K
  | none => ![0,0,1]
  | some t => ![1,t,t^2]

noncomputable def scale (v : V K) : K := by
  classical
  exact if v 0 = 0 then v 2 else v 0

theorem null_representation (v : V K) (hv : det v = 0) :
    v = scale v • ray (direction v) := by
  classical
  by_cases h : v 0 = 0
  · have hz : v 1 = 0 := by
      apply sq_eq_zero_iff.mp
      simpa [det,h] using hv
    ext i; fin_cases i <;> simp [scale,direction,ray,h,hz,Pi.smul_apply]
  · ext i; fin_cases i
    · simp [scale,direction,ray,h]
    · simp [scale,direction,ray,h,mul_div_cancel₀,Pi.smul_apply,smul_eq_mul]
    · simp only [scale,direction,if_neg h,ray,Pi.smul_apply,smul_eq_mul]
      change v 2 = v 0 * (v 1 / v 0)^2
      field_simp
      unfold det at hv
      linear_combination hv

def polar (u v : V K) : K := u 0 * v 2 + u 2 * v 0 - 2 * u 1 * v 1

theorem polar_of_centers (u v : V K) (hv : det v = 0) (hc : det (v-u) = 0) :
    polar u v = det u := by
  simp only [det,Pi.sub_apply] at *
  unfold polar
  linear_combination hv-hc

theorem polar_smul_right (u w : V K) (t : K) : polar u (t • w) = t * polar u w := by
  simp [polar,Pi.smul_apply,smul_eq_mul]; ring

/-- On a transverse pair the projective direction determines the common center. -/
theorem direction_injective_on_centers (u : V K) (hu : det u ≠ 0) :
    Function.Injective (fun v : {v : V K // det v = 0 ∧ det (v-u) = 0} => direction v.val) := by
  intro v w h
  have hv := polar_of_centers u v.val v.property.1 v.property.2
  have hw := polar_of_centers u w.val w.property.1 w.property.2
  have rv := null_representation v.val v.property.1
  have rw' := null_representation w.val w.property.1
  conv_lhs at hv => rw [rv,polar_smul_right]
  conv_lhs at hw => rw [rw',polar_smul_right]
  change direction v.val = direction w.val at h
  rw [h] at hv
  have hn : polar u (ray (direction w.val)) ≠ 0 := by
    intro he; simp [he,hu.symm] at hw
  have hscale := mul_right_cancel₀ hn (hv.trans hw.symm)
  exact Subtype.ext (rv.trans ((congrArg₂ (fun t p => t • ray p) hscale h).trans rw'.symm))

theorem transverse_center_count [Fintype K] (u : V K) (hu : det u ≠ 0) :
    Nat.card {v : V K // det v = 0 ∧ det (v-u) = 0} ≤ Fintype.card K + 1 := by
  classical
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _
    (direction_injective_on_centers u hu)

open Polynomial

noncomputable def interPolynomial (u w : V K) : Polynomial K :=
  C (det u * w 0 - det w * u 0) * X^2 +
  C (-2 * (det u * w 1 - det w * u 1)) * X +
  C (det u * w 2 - det w * u 2)

private theorem interPolynomial_ne_zero (u w : V K) (hu : det u ≠ 0) (hw : det w ≠ 0)
    (huw : u ≠ w) (h2 : (2:K) ≠ 0) : interPolynomial u w ≠ 0 := by
  intro hp
  have hA := congrArg (fun p : Polynomial K => p.coeff 2) hp
  have hB := congrArg (fun p : Polynomial K => p.coeff 1) hp
  have hC := congrArg (fun p : Polynomial K => p.coeff 0) hp
  simp only [interPolynomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hA hB hC
  norm_num at hA hB hC
  have h1 : det u * w 1 - det w * u 1 = 0 := by
    exact hB.resolve_left h2
  let c := det w / det u
  have hc : c * det u = det w := div_mul_cancel₀ _ hu
  have hvec : w = c • u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    dsimp [c]
    field_simp
    fin_cases i <;> dsimp
    · linear_combination hA
    · linear_combination h1
    · linear_combination hC
  have hd := congrArg det hvec
  rw [det_smul] at hd
  have hz : c * (c-1) * det u = 0 := by linear_combination -(hd+hc)
  have hc1 : c-1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hu)).resolve_left
    (div_ne_zero hw hu)
  rw [sub_eq_zero.mp hc1,one_smul] at hvec
  exact huw hvec.symm

private theorem finiteDirection_root (u w z : V K) (hz : det z = 0)
    (ha : det (z-u) = 0) (hb : det (z-w) = 0)
    (t : K) (ht : direction z = some t) : (interPolynomial u w).IsRoot t := by
  have hA := polar_of_centers u z hz ha
  have hB := polar_of_centers w z hz hb
  have hrepr := null_representation z hz
  conv_lhs at hA => rw [hrepr,polar_smul_right,ht]
  conv_lhs at hB => rw [hrepr,polar_smul_right,ht]
  change _ = 0
  simp only [interPolynomial,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  rw [←hA,←hB]
  simp [ray,polar]; ring

/-- A triple with two transverse displacements and distinct nonzero offsets
has at most three centers. The projective point at infinity is counted separately. -/
theorem transverse_triple_center_count [Fintype K] (u w : V K) (hu : det u ≠ 0)
    (hw : det w ≠ 0) (huw : u ≠ w) (h2 : (2:K) ≠ 0) :
    Nat.card {z : V K // det z = 0 ∧ det (z-u) = 0 ∧ det (z-w) = 0} ≤ 3 := by
  classical
  let Z := {z : V K // det z = 0 ∧ det (z-u) = 0 ∧ det (z-w) = 0}
  let p := interPolynomial u w
  let pool : Finset (Option K) := insert none (p.roots.toFinset.image some)
  have hmap (z : Z) : direction z.val ∈ pool := by
    cases h : direction z.val with
    | none => simp [pool]
    | some t =>
      have ht : t ∈ p.roots := (mem_roots (interPolynomial_ne_zero u w hu hw huw h2)).mpr
        (finiteDirection_root u w z.val z.property.1 z.property.2.1 z.property.2.2 t h)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr ht,rfl⟩)
  let map : Z → ↥pool := fun z => ⟨direction z.val,hmap z⟩
  have hinj : Function.Injective map := by
    intro x y hxy
    let x' : {z : V K // det z = 0 ∧ det (z-u) = 0} := ⟨x.val,x.property.1,x.property.2.1⟩
    let y' : {z : V K // det z = 0 ∧ det (z-u) = 0} := ⟨y.val,y.property.1,y.property.2.1⟩
    have heq : x'=y' := direction_injective_on_centers u hu (congrArg Subtype.val hxy)
    exact Subtype.ext (congrArg (fun t : {z : V K // det z = 0 ∧ det (z-u) = 0} => t.val) heq)
  have hdeg : p.natDegree ≤ 2 := by unfold p interPolynomial; compute_degree
  have hroots := (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg)
  have hpool := Finset.card_insert_le none (p.roots.toFinset.image some)
  have hsize := Finset.card_image_le (s:=p.roots.toFinset) (f:=some)
  have hcard := Nat.card_le_card_of_injective map hinj
  have hpCard : Nat.card ↥pool = pool.card := by simp
  rw [hpCard] at hcard
  change Nat.card Z ≤ 3
  change Nat.card Z ≤ pool.card at hcard
  unfold pool at hcard
  omega

theorem det_sub (u w : V K) : det (w-u) = det w + det u - polar w u := by
  simp [det, polar, Pi.sub_apply]; ring

theorem single_cone_count [Fintype K] :
    Nat.card {v : V K // det v = 0} ≤ Fintype.card K * (Fintype.card K + 1) := by
  classical
  let f : {v : V K // det v = 0} → K × Option K := fun v => (scale v.val,direction v.val)
  have hi : Function.Injective f := by
    intro v w h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Subtype.ext ((null_representation v.val v.property).trans
      ((congrArg₂ (fun t p => t • ray p) h1 h2).trans (null_representation w.val w.property).symm))
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hi

theorem null_pair_count [Fintype K] (x y : V K) (hxy : x ≠ y) (hd : det (y-x) = 0) :
    Nat.card {z : V K // det (z-x) = 0 ∧ det (z-y) = 0} ≤ Fintype.card K := by
  classical
  change Nat.card ↥({z : V K | det (z-x) = 0 ∧ det (z-y) = 0}) ≤ _
  rw [common_null_centers x y hxy hd]
  simpa [Nat.card_eq_fintype_card] using Finite.card_range_le (fun t : K => x + t • (y-x))

/-- If the first two points form a null pair, a third point off that line
leaves at most one common center. -/
theorem off_null_line_subsingleton (u w : V K) (h0 : u ≠ 0) (hu : det u = 0)
    (hoff : ¬ ∃ a : K, w = a • u) :
    Subsingleton {z : V K // det z = 0 ∧ det (z-u) = 0 ∧ det (z-w) = 0} := by
  constructor
  intro z s
  obtain ⟨t, ht⟩ := dependent_of_null u z.val hu z.property.1 z.property.2.1 h0
  obtain ⟨k, hk⟩ := dependent_of_null u s.val hu s.property.1 s.property.2.1 h0
  have hz := polar_of_centers w z.val z.property.1 z.property.2.2
  have hs := polar_of_centers w s.val s.property.1 s.property.2.2
  rw [ht,polar_smul_right] at hz
  rw [hk,polar_smul_right] at hs
  have hpol : polar w u ≠ 0 := by
    intro he
    have hw : det w = 0 := by simpa [he] using hz.symm
    have hd : det (w-u) = 0 := by rw [det_sub,hw,hu,he]; ring
    exact hoff (dependent_of_null u w hu hw hd h0)
  have heq := mul_right_cancel₀ hpol (hz.trans hs.symm)
  exact Subtype.ext (ht.trans ((congrArg (fun a : K => a • u) heq).trans hk.symm))

end MO510001.SymTwo


end

/-! ## Mo510001FiveProfile -/
section

namespace MO510001.FiveCycle
open Finset
abbrev I := Fin 5

def triple (j : I) : Finset I := {j, j+1, j+2}

def rowCount {A : Type*} [DecidableEq A] (x : I → A) : ℕ := (univ.image x).card

def inColumn {A : Type*} [DecidableEq A] (x : I → A) (j : I) : ℕ := ((triple j).image x).card

def collisionGain {A : Type*} [DecidableEq A] (x : I → A) : ℕ :=
  ∑ j, (3 - inColumn x j)

def eligibleCount {A : Type*} [DecidableEq A] (x : I → A) : ℕ :=
  (univ.filter fun j => inColumn x j = 3).card

def rowBounds {A : Type*} [DecidableEq A] (x : I → A) : Prop :=
  rowCount x < 5 →
    collisionGain x + 1 ≤ 3 * (5 - rowCount x) ∧
    collisionGain x + eligibleCount x + 1 ≤ 3 * (5 - rowCount x) + 3

private instance {A : Type*} [DecidableEq A] (x : I → A) : Decidable (rowBounds x) := by
  unfold rowBounds; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_row_bounds : ∀ a b c d e : I, rowBounds ![a,b,c,d,e] := by
  decide +kernel

private theorem finite_row_bounds_function (x : I → I) : rowBounds x := by
  have h : x = ![x 0, x 1, x 2, x 3, x 4] := by
    ext i; fin_cases i <;> rfl
  rw [h]
  exact finite_row_bounds _ _ _ _ _

/-- Relabel the five (possibly coincident) values by chosen positions. -/
theorem row_bounds {A : Type*} [DecidableEq A] (x : I → A) : rowBounds x := by
  classical
  let code (v : A) : I := if h : ∃ i, x i = v then h.choose else 0
  have back (i : I) : x (code (x i)) = x i := by
    have h : ∃ j, x j = x i := ⟨i, rfl⟩
    simpa [code, h] using h.choose_spec
  have count (s : Finset I) : (s.image (code ∘ x)).card = (s.image x).card := by
    rw [← Finset.image_image]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact (back i).symm.trans ((congrArg x hab).trans (back j))
  have hr : rowCount (code ∘ x) = rowCount x := count _
  have hc (j : I) : inColumn (code ∘ x) j = inColumn x j := count _
  have hg : collisionGain (code ∘ x) = collisionGain x := by simp [collisionGain, hc]
  have he : eligibleCount (code ∘ x) = eligibleCount x := by simp [eligibleCount, hc]
  simpa only [rowBounds, hr, hg, he] using finite_row_bounds_function (code ∘ x)

/-- For any collision profile, without a flagged line there is a unit saving.
With a flagged line, the cost three of putting three distinct points on it
already gives a unit saving even if every eligible column is flagged. -/
theorem collision_profile_saving {A : Type*} [DecidableEq A] (x : I → A)
    (h : rowCount x < 5) (S : Finset I) (hs : ∀ j ∈ S, inColumn x j = 3) :
    collisionGain x + S.card + 1 ≤ 3 * (5 - rowCount x) + (if S.Nonempty then 3 else 0) := by
  have bounds := row_bounds x h
  by_cases hS : S.Nonempty
  · have sub : S ⊆ univ.filter (fun j => inColumn x j = 3) := by
      intro j hj; exact mem_filter.mpr ⟨mem_univ _, hs j hj⟩
    have hcard : S.card ≤ eligibleCount x := card_le_card sub
    simp only [if_pos hS]; omega
  · have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simpa [h0] using bounds.1

theorem at_least_three_has_neighbors : ∀ S : Finset I,
    3 ≤ S.card → ∃ i : I, i ∈ S ∧ i+1 ∈ S := by decide +kernel

theorem distinct_profile_saving (s : ℕ) (hs : 0 < s) (hf : s ≤ 5) :
    s + 1 ≤ 2 * (if s ≤ 2 then 3 else if s ≤ 4 then 4 else 5) - 3 := by
  split <;> (try split) <;> omega

end MO510001.FiveCycle

end

/-! ## Mo510001SingularTail -/
section


namespace MO510001.FiveCycle
open Finset
open MO510001.SymTwo
variable {K : Type*} [Field K]
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- All entries with labels in s lie on one isotropic line. -/
def OnLine (s : Finset B) (x : B → V K) : Prop :=
  ∃ p : Option K, ∃ a : V K, ∀ i ∈ s, ∃ t : K, x i = a + t • ray p

theorem anchored_line (s : Finset B) (a : B) (ha : a ∈ s) (x : B → V K) :
    OnLine s x ↔ ∃ p : Option K, ∀ i ∈ s, ∃ t : K, x i = x a + t • ray p := by
  constructor
  · rintro ⟨p, z, h⟩
    obtain ⟨u, hu⟩ := h a ha
    refine ⟨p, fun i hi => ?_⟩
    obtain ⟨v,hv⟩ := h i hi
    refine ⟨v-u, ?_⟩
    rw [hu,hv,sub_smul]; abel
  · rintro ⟨p,hp⟩; exact ⟨p,x a,hp⟩

theorem line_count [Fintype K] (s : Finset B) (a : B) (ha : a ∈ s) :
    Nat.card {x : B → V K // OnLine s x} ≤
      Fintype.card K ^ 3 * (Fintype.card K + 1) *
      Fintype.card K ^ (s.card - 1) * (Fintype.card K ^ 3) ^ (Fintype.card B - s.card) := by
  classical
  let U := {x : B → V K // OnLine s x}
  have anchor (x : U) := (anchored_line s a ha x.val).mp x.property
  let dir (x : U) := (anchor x).choose
  let coeff (x : U) (i : ↥(s.erase a)) :=
     ((anchor x).choose_spec i.val (Finset.mem_of_mem_erase i.property)).choose
  have decode (x : U) (i : ↥(s.erase a)) :
      x.val i.val = x.val a + coeff x i • ray (dir x) :=
    ((anchor x).choose_spec i.val (Finset.mem_of_mem_erase i.property)).choose_spec
  let payload := (V K × Option K) × ((↥(s.erase a) → K) × (↥(sᶜ) → V K))
  let encode : U → payload := fun x => ((x.val a, dir x), (coeff x, fun i => x.val i.val))
  have inj : Function.Injective encode := by
    intro x y heq
    have hA := congrArg (fun t : payload => t.1.1) heq
    have hD := congrArg (fun t : payload => t.1.2) heq
    have hT := congrArg (fun t : payload => t.2.1) heq
    have hO := congrArg (fun t : payload => t.2.2) heq
    apply Subtype.ext; funext i
    by_cases hia : i = a
    · subst i; exact hA
    by_cases his : i ∈ s
    · let j : ↥(s.erase a) := ⟨i,Finset.mem_erase.mpr ⟨hia,his⟩⟩
      exact (decode x j).trans ((congrArg₂ (·+·) hA
        (congrArg₂ (fun t p => t • ray p) (congrFun hT j) hD)).trans (decode y j).symm)
    · exact congrFun hO ⟨i, Finset.mem_compl.mpr his⟩
  have hc := Nat.card_le_card_of_injective encode inj
  have hm : Nat.card payload = Fintype.card K ^ 3 * (Fintype.card K + 1) *
      Fintype.card K ^ (s.card - 1) * (Fintype.card K ^ 3) ^ (Fintype.card B - s.card) := by
    simp only [payload,Nat.card_eq_fintype_card,V,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_option,Fintype.card_coe,Finset.card_compl, Finset.card_erase_of_mem ha]
    ring
  exact hc.trans_eq hm

/-- At least three specified entries of a row assignment lie on one null line.
The constant 2 uses the q+1 projective directions. -/
theorem line_count_power [Fintype K] (s : Finset B) (a : B) (ha : a ∈ s)
    (q : ℕ) (hq : q = Fintype.card K) :
    Nat.card {x : B → V K // OnLine s x} ≤
      2 * q ^ (3 * (Fintype.card B - s.card) + s.card + 3) := by
  subst q
  let q := Fintype.card K
  have h1 : 1 ≤ q := Fintype.card_pos
  have hs : 1 ≤ s.card := Finset.card_pos.mpr ⟨a,ha⟩
  have hp := line_count (K := K) s a ha
  change _ ≤ q^3 * (q+1) * q^(s.card-1) * (q^3)^(Fintype.card B-s.card) at hp
  calc
    _ ≤ _ := hp
    _ ≤ q^3 * (2*q) * q^(s.card-1) * (q^3)^(Fintype.card B-s.card) := by
      gcongr <;> omega
    _ = 2 * q^(3*(Fintype.card B-s.card)+s.card+3) := by
      have he : 3 * (Fintype.card B - s.card) + s.card + 3 =
          3 + 1 + (s.card-1) + 3*(Fintype.card B-s.card) := by omega
      rw [he, pow_add, pow_add, pow_add, pow_one, pow_mul]
      ring

end MO510001.FiveCycle

namespace MO510001.FiveCycle
open Finset
open MO510001.SymTwo

theorem sum_cover {A C : Type*} [Fintype A] [Fintype C] (w : A → ℕ)
    (b : C → ℕ) (R : C → A → Prop)
    (cover : ∀ x, 0 < w x → ∃ i, R i x ∧ w x ≤ b i) :
    (∑ x, w x) ≤ ∑ i, b i * Nat.card {x // R i x} := by
  classical
  calc
    _ ≤ ∑ x, ∑ i, if R i x then b i else 0 := by
      apply sum_le_sum; intro x _
      by_cases h0 : 0 < w x
      · obtain ⟨i, hR, hle⟩ := cover x h0
        have h1 := Finset.single_le_sum (s := (univ : Finset C))
          (f := fun j => if R j x then b j else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)
        simpa [hR] using hle.trans (by simpa [hR] using h1)
      · omega
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      rw [←sum_filter]
      simp [Nat.card_eq_fintype_card,Fintype.card_subtype,mul_comm]

def Pattern := {p : I → I // p 0 = 0}

instance : Fintype Pattern := inferInstanceAs (Fintype {p : I → I // p 0 = 0})

theorem pattern_card : Fintype.card Pattern = 625 := by decide +kernel

def Consistent {A : Type*} (p : I → I) (x : I → A) : Prop :=
  ∀ i j, p i = p j ↔ x i = x j

theorem exists_pattern {A : Type*} (x : I → A) : ∃ p : Pattern, Consistent p.val x := by
  classical
  let repr (v : A) : I :=
    if v = x 0 then 0 else if h : ∃ i, x i = v then h.choose else 0
  have back (i : I) : x (repr (x i)) = x i := by
    by_cases he : x i = x 0
    · simp [repr,he]
    · have h : ∃ j, x j = x i := ⟨i,rfl⟩
      simpa [repr,he,h] using h.choose_spec
  refine ⟨⟨repr ∘ x,by simp [repr]⟩,?_⟩
  intro i j; constructor
  · intro h; exact (back i).symm.trans ((congrArg x h).trans (back j))
  · exact congrArg repr

abbrev Label (p : I → I) := ↥(univ.image p)

def label (p : I → I) (i : I) : Label p := ⟨p i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem label_card (p : I → I) : Fintype.card (Label p) = rowCount p := Fintype.card_coe _

def labelsIn (p : I → I) (j : I) := (triple j).image (label p)

theorem labelsIn_card (p : I → I) (j : I) : (labelsIn p j).card = inColumn p j := by
  have h : (labelsIn p j).image (fun i => i.val) = (triple j).image p := by
    simp [labelsIn, label, Finset.image_image, Function.comp_def]
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card h)

noncomputable def realized {A : Type*} (p : I → I) (x : I → A) (i : Label p) : A :=
  x (Finset.mem_image.mp i.property).choose

theorem realized_label {A : Type*} (p : I → I) (x : I → A) (h : Consistent p x) (i : I) :
    realized p x (label p i) = x i := by
  apply (h _ _).mp
  exact (Finset.mem_image.mp (label p i).property).choose_spec.2

theorem consistent_card {A : Type*} [DecidableEq A] {p : I → I} {x : I → A}
    (h : Consistent p x) (s : Finset I) : (s.image p).card = (s.image x).card := by
  let map : Label p → A := realized p x
  have inj : Function.Injective map := by
    intro a b he
    obtain ⟨i, _, hi⟩ := mem_image.mp a.property
    obtain ⟨j, _, hj⟩ := mem_image.mp b.property
    have ha : a = label p i := Subtype.ext hi.symm
    have hb : b = label p j := Subtype.ext hj.symm
    subst a; subst b; apply Subtype.ext; apply (h _ _).mpr
    simpa only [map,realized_label p x h] using he
  have hp : s.image p = (s.image (label p)).image Subtype.val := by
    simp [Finset.image_image,label,Function.comp_def]
  have hx : s.image x = (s.image (label p)).image map := by
    simp [Finset.image_image,Function.comp_def,map,realized_label p x h]
  rw [hp,hx,card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ inj]

theorem consistent_row {A : Type*} [DecidableEq A] {p : I → I} {x : I → A}
    (h : Consistent p x) : rowCount p = rowCount x := consistent_card h _
theorem consistent_column {A : Type*} [DecidableEq A] {p : I → I} {x : I → A}
    (h : Consistent p x) (j : I) : inColumn p j = inColumn x j := consistent_card h _
theorem consistent_gain {A : Type*} [DecidableEq A] {p : I → I} {x : I → A}
    (h : Consistent p x) : collisionGain p = collisionGain x := by
  simp [collisionGain,consistent_column h]
theorem consistent_eligible {A : Type*} [DecidableEq A] {p : I → I} {x : I → A}
    (h : Consistent p x) : eligibleCount p = eligibleCount x := by
  simp [eligibleCount,consistent_column h]

variable {K : Type*} [Field K] [Fintype K]

theorem pattern_count (p : I → I) (R : (I → V K) → Prop)
    (T : (Label p → V K) → Prop)
    (hR : ∀ x, R x → Consistent p x)
    (hT : ∀ x, R x → T (realized p x)) :
    Nat.card {x // R x} ≤ Nat.card {y // T y} := by
  classical
  let encode : {x // R x} → {y // T y} := fun x => ⟨realized p x.val,hT _ x.property⟩
  apply Nat.card_le_card_of_injective encode
  intro x y heq
  apply Subtype.ext; funext i
  have he := congrArg (fun t : {y // T y} => t.val (label p i)) heq
  simpa only [encode, realized_label p _ (hR _ x.property), realized_label p _ (hR _ y.property)] using he

theorem unflagged_count (p : I → I) (R : (I → V K) → Prop) (hR : ∀ x, R x → Consistent p x) :
    Nat.card {x // R x} ≤ (Fintype.card K)^ (3 * rowCount p) := by
  have h := pattern_count p R (fun _ => True) hR (by simp)
  simpa [Nat.card_eq_fintype_card,V,Fintype.card_fun,← pow_mul,label_card,rowCount] using h

theorem flagged_count (p : I → I) (R : (I → V K) → Prop) (j : I)
    (hR : ∀ x, R x → Consistent p x)
    (hL : ∀ x, R x → OnLine (triple j) x) :
    Nat.card {x // R x} ≤
       2 * Fintype.card K ^ (3 * (rowCount p - (labelsIn p j).card) + (labelsIn p j).card + 3) := by
  classical
  have hmap (x) (hr : R x) : OnLine (labelsIn p j) (realized p x) := by
    obtain ⟨d,a,hl⟩ := hL x hr
    refine ⟨d,a,fun z hz => ?_⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    rw [realized_label p x (hR x hr)]
    exact hl k hk
  have h := pattern_count p R _ hR hmap
  have hm : label p j ∈ labelsIn p j := mem_image.mpr ⟨j,by simp [triple],rfl⟩
  exact h.trans (by simpa [label_card,rowCount] using line_count_power (K:=K) _ _ hm (Fintype.card K) rfl)

end MO510001.FiveCycle

namespace MO510001.FiveCycle
open Finset
open MO510001.SymTwo
variable {K : Type*} [Field K] [DecidableEq K]

private theorem direction_ray_smul (p : Option K) (t : K) (ht : t ≠ 0) :
    direction (t • ray p) = p := by
  classical
  cases p with
  | none => simp [direction,ray,Pi.smul_apply,smul_eq_mul]
  | some k => simp [direction,ray,Pi.smul_apply,smul_eq_mul,ht]

theorem union_lines {B : Type*} [Fintype B] [DecidableEq B] (x : B → V K)
    {s t : Finset B} (hs : OnLine s x) (ht : OnLine t x)
    {i j : B} (hsi : i ∈ s) (hsj : j ∈ s) (hti : i ∈ t) (htj : j ∈ t)
    (hne : x j ≠ x i) : OnLine (s ∪ t) x := by
  obtain ⟨p, hp⟩ := (anchored_line s i hsi x).mp hs
  obtain ⟨q, hq⟩ := (anchored_line t i hti x).mp ht
  obtain ⟨v, hv⟩ := hp j hsj
  obtain ⟨w, hw⟩ := hq j htj
  have hne1 : v ≠ 0 := by intro h; simp [h,hne] at hv
  have hne2 : w ≠ 0 := by intro h; simp [h,hne] at hw
  have heq : v • ray p = w • ray q := add_left_cancel (hv.symm.trans hw)
  have hd := congrArg direction heq
  rw [direction_ray_smul _ _ hne1,direction_ray_smul _ _ hne2] at hd
  subst q
  refine ⟨p,x i,fun k hk => ?_⟩
  rcases mem_union.mp hk with h | h
  · exact hp _ h
  · exact hq _ h

noncomputable def flagged (x : I → V K) : Finset I := by
  classical
  exact univ.filter fun i => inColumn x i = 3 ∧ OnLine (triple i) x

theorem mem_flagged (x : I → V K) (j : I) :
    j ∈ flagged x ↔ inColumn x j = 3 ∧ OnLine (triple j) x := by
  classical
  simp [flagged]

def adjacentUnion (i : I) := triple i ∪ triple (i+1)

private theorem neighbors (i : I) :
    i+1 ∈ triple i ∧ i+2 ∈ triple i ∧ i+1 ∈ triple (i+1) ∧ i+2 ∈ triple (i+1) ∧
    i+2 ≠ i+1 ∧ (triple i).card=3 ∧ (adjacentUnion i).card=4 := by
  revert i; decide +kernel

theorem two_adjacent_line (x : I → V K) (hx : Function.Injective x) (i : I)
    (h : i ∈ flagged x ∧ i+1 ∈ flagged x) : OnLine (adjacentUnion i) x := by
  obtain ⟨h1,h2,h3,h4,h5,_,_⟩ := neighbors i
  exact union_lines x ((mem_flagged x _).mp h.1).2 ((mem_flagged x _).mp h.2).2
    h1 h2 h3 h4 (fun h => h5 (hx h))

theorem triple_size (i : I) : (triple i).card = 3 := (neighbors i).2.2.2.2.2.1
theorem adjacent_union_size (i : I) : (adjacentUnion i).card = 4 := (neighbors i).2.2.2.2.2.2

theorem all_flagged_line (x : I → V K) (hx : Function.Injective x) (h : (flagged x).card=5) :
    OnLine univ x := by
  have he : flagged x = univ := Finset.eq_univ_of_card _ (by simpa using h)
  have hi (i : I) : i ∈ flagged x := by simp [he]
  have h01 := two_adjacent_line x hx 0 ⟨hi _,hi _⟩
  have h2 := ((mem_flagged x 2).mp (hi 2)).2
  have hsum : adjacentUnion 0 ∪ triple 2 = univ := by decide +kernel
  rw [←hsum]
  exact union_lines x h01 h2 (i:=2) (j:=3) (by decide) (by decide) (by decide) (by decide)
    (fun h => (by decide : (3:I) ≠ 2) (hx h))

theorem row_injective_iff (x : I → V K) : rowCount x = 5 ↔ Function.Injective x := by
  have hi : (univ.image x).card = (univ : Finset I).card ↔ Set.InjOn x ↑(univ : Finset I) :=
    Finset.card_image_iff
  simpa [rowCount, Set.injOn_univ] using hi

theorem singular_pair_count [Fintype K] {i j : I} (hne : i ≠ j) :
    Nat.card {x : I → V K // det (x j - x i) = 0} ≤ 2 * Fintype.card K ^ 14 := by
  classical
  let U := {x : I → V K // det (x j - x i) = 0}
  let keep := (univ : Finset I).erase j
  let T := (↥keep → V K) × {v : V K // det v=0}
  let encode : U → T := fun x => (fun k => x.val k.val, ⟨x.val j - x.val i,x.property⟩)
  have hinj : Function.Injective encode := by
    intro x y e
    have he := congrArg (fun t : T => t.1) e
    have hd := congrArg (fun t : T => t.2.val) e
    have hq (k : I) (hk : k ≠ j) : x.val k = y.val k :=
      congrFun he ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩⟩
    apply Subtype.ext; funext k
    by_cases h : k=j
    · subst k
      change x.val j - x.val i = y.val j - y.val i at hd
      rw [hq i hne] at hd
      exact sub_left_inj.mp hd
    · exact hq k h
  have h3 : Fintype.card (V K) = Fintype.card K ^ 3 := by simp [V,Fintype.card_fun]
  have hk : Fintype.card ↥keep = 4 := by
    rw [Fintype.card_coe,show keep = univ.erase j from rfl, Finset.card_erase_of_mem (mem_univ j)]
    decide
  have hT : Nat.card T = (Fintype.card K ^ 3)^4 * Nat.card {v : V K // det v=0} := by
    simp only [T,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,h3,hk]
  have hcount := Nat.card_le_card_of_injective encode hinj
  rw [hT] at hcount
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  calc
    _ ≤ _ := hcount
    _ ≤ (Fintype.card K ^ 3)^4 * (Fintype.card K * (2*Fintype.card K)) := by
      gcongr
      exact (single_cone_count (K:=K)).trans (by gcongr <;> omega)
    _ = _ := by ring

end MO510001.FiveCycle

namespace MO510001.FiveCycle
open Finset
open MO510001.SymTwo
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

noncomputable def collisionWeight (x : I → V K) : ℕ :=
  if rowCount x < 5 then Fintype.card K ^ (collisionGain x + (flagged x).card) else 0

private theorem card_empty_pred {A : Type*} (R : A → Prop) (h : ∀ x, ¬R x) :
    Nat.card {x // R x} = 0 := by
  letI : IsEmpty {x // R x} := ⟨fun x => h x.val x.property⟩
  simp

theorem collision_tail :
    (∑ x : I → V K, collisionWeight x) ≤ 7500 * (Fintype.card K)^14 := by
  classical
  let q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  let C := Pattern × Option I
  let R (c : C) (x : I → V K) : Prop := rowCount c.1.val < 5 ∧ Consistent c.1.val x ∧
    match c.2 with
    | none => True
    | some j => inColumn c.1.val j = 3 ∧ OnLine (triple j) x
  let cap (c : C) := q ^ (collisionGain c.1.val +
    match c.2 with
    | none => 0
    | some _ => eligibleCount c.1.val)
  have cover (x : I → V K) (hx : 0 < collisionWeight x) :
      ∃ c : C, R c x ∧ collisionWeight x ≤ cap c := by
    have hcol : rowCount x < 5 := by
      by_contra! h; simp [collisionWeight, Nat.not_lt.mpr h] at hx
    obtain ⟨p,hp⟩ := exists_pattern x
    have hr : rowCount p.val < 5 := by rwa [consistent_row hp]
    by_cases hS : (flagged x).Nonempty
    · obtain ⟨j,hj⟩ := hS
      obtain ⟨he,hL⟩ := (mem_flagged x j).mp hj
      refine ⟨(p,some j),⟨hr,hp,(consistent_column hp _).trans he,hL⟩,?_⟩
      have hsub : flagged x ⊆ univ.filter (fun j => inColumn x j = 3) := by
        intro k hk; exact mem_filter.mpr ⟨mem_univ _,((mem_flagged x k).mp hk).1⟩
      have hsize : (flagged x).card ≤ eligibleCount x := card_le_card hsub
      simp only [collisionWeight,if_pos hcol,cap,consistent_gain hp,consistent_eligible hp]
      exact Nat.pow_le_pow_right hq (Nat.add_le_add_left hsize _)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hS
      refine ⟨(p,none),⟨hr,hp,trivial⟩,?_⟩
      simp [collisionWeight,hcol,he,cap,consistent_gain hp,q]
  have bucket (c : C) : cap c * Nat.card {x // R c x} ≤ 2 * q^14 := by
    obtain ⟨p, o⟩ := c
    by_cases hcol : rowCount p.val < 5
    · have hr := row_bounds p.val hcol
      cases o with
      | none =>
        have hc := unflagged_count (K:=K) p.val (R (p,none)) (fun _ h => h.2.1)
        have he : collisionGain p.val + 3*rowCount p.val ≤ 14 := by omega
        calc
          _ ≤ q^collisionGain p.val * q^(3*rowCount p.val) := by
            simpa [cap,q] using Nat.mul_le_mul_left (q^collisionGain p.val) hc
          _ = q^(collisionGain p.val + 3*rowCount p.val) := (pow_add ..).symm
          _ ≤ q^14 := Nat.pow_le_pow_right hq he
          _ ≤ _ := by omega
      | some j =>
        by_cases hj : inColumn p.val j = 3
        · have hc := flagged_count (K:=K) p.val (R (p,some j)) j (fun _ h => h.2.1) (fun _ h => h.2.2.2)
          rw [labelsIn_card,hj] at hc
          have hmin : 3 ≤ rowCount p.val := by
            rw [←hj,←labelsIn_card,←label_card]
            exact card_le_univ _
          have he : (collisionGain p.val + eligibleCount p.val) +
              (3*(rowCount p.val-3)+3+3) ≤ 14 := by omega
          calc
            _ ≤ q^(collisionGain p.val + eligibleCount p.val) *
                (2*q^(3*(rowCount p.val-3)+3+3)) := Nat.mul_le_mul_left _ hc
            _ = 2*q^((collisionGain p.val+eligibleCount p.val)+(3*(rowCount p.val-3)+3+3)) := by rw [pow_add]; ring
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq he)
        · rw [card_empty_pred _ (fun _ h => hj h.2.2.1)]
          simp
    · rw [card_empty_pred _ (fun _ h => hcol h.1)]
      simp
  calc
    _ ≤ _ := sum_cover collisionWeight cap R cover
    _ ≤ ∑ _ : C, 2*q^14 := sum_le_sum (fun i _ => bucket i)
    _ = _ := by simp [C,pattern_card,q]; ring

end MO510001.FiveCycle

namespace MO510001.FiveCycle
open Finset
open MO510001.SymTwo
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

def Singular (x : I → V K) : Prop := ∃ i j, i ≠ j ∧ det (x j-x i) = 0

noncomputable instance (x : I → V K) : Decidable (Singular x) := Classical.propDecidable _

noncomputable def distinctWeight (x : I → V K) : ℕ :=
  if rowCount x = 5 ∧ Singular x then Fintype.card K ^ (flagged x).card else 0

private abbrev Buckets := (I × I) ⊕ (I ⊕ (I ⊕ Unit))

theorem distinct_tail :
    (∑ x : I → V K, distinctWeight x) ≤ 72 * (Fintype.card K)^14 := by
  classical
  let q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  let cap : Buckets → ℕ
    | .inl _ => 1
    | .inr (.inl _) => q^2
    | .inr (.inr (.inl _)) => q^4
    | .inr (.inr (.inr _)) => q^5
  let R : Buckets → (I → V K) → Prop
    | .inl (i,j), x => i ≠ j ∧ det (x j - x i) = 0
    | .inr (.inl i), x => OnLine (triple i) x
    | .inr (.inr (.inl i)), x => OnLine (adjacentUnion i) x
    | .inr (.inr (.inr _)), x => OnLine univ x
  have cover (x : I → V K) (hw : 0 < distinctWeight x) :
      ∃ c, R c x ∧ distinctWeight x ≤ cap c := by
    have hx : rowCount x = 5 ∧ Singular x := by
      by_contra h; simp [distinctWeight,h] at hw
    have hi := (row_injective_iff x).mp hx.1
    rw [distinctWeight,if_pos hx]
    by_cases h0 : (flagged x).card=0
    · obtain ⟨i,j,hn,hd⟩ := hx.2
      exact ⟨.inl (i,j),⟨hn,hd⟩,by simp [h0,cap]⟩
    have hpos : (flagged x).Nonempty := card_pos.mp (Nat.pos_of_ne_zero h0)
    by_cases h2 : (flagged x).card ≤ 2
    · obtain ⟨i,hf⟩ := hpos
      exact ⟨.inr (.inl i),((mem_flagged x i).mp hf).2,Nat.pow_le_pow_right hq h2⟩
    by_cases h4 : (flagged x).card ≤ 4
    · obtain ⟨i,hn⟩ := at_least_three_has_neighbors (flagged x) (by omega)
      exact ⟨.inr (.inr (.inl i)),two_adjacent_line x hi i hn,Nat.pow_le_pow_right hq h4⟩
    have h5 : (flagged x).card = 5 := by
      have h := card_le_univ (flagged x)
      simp [I] at h
      omega
    exact ⟨.inr (.inr (.inr ())),all_flagged_line x hi h5,by simp [h5,cap,q]⟩
  have bucket (c : Buckets) : cap c * Nat.card {x // R c x} ≤ 2*q^14 := by
    rcases c with ⟨i,j⟩ | (i | (i | _))
    · by_cases hne : i ≠ j
      · have hR : ∀ x : I → V K, R (.inl (i,j)) x ↔ det (x j - x i)=0 := by
          intro x; simp [R,hne]
        simpa [cap,funext fun x => propext (hR x),q] using
          (singular_pair_count (K:=K) hne)
      · haveI : IsEmpty {x // R (.inl (i,j)) x} := ⟨fun x => hne x.property.1⟩
        simp
    · have hm : i ∈ triple i := by simp [triple]
      have h := line_count_power (K:=K) (triple i) i hm q rfl
      simp only [triple_size,Fintype.card_fin, Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] at h
      calc
        _ ≤ q^2 * (2*q^12) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    · have hm : i ∈ adjacentUnion i := by simp [adjacentUnion,triple]
      have h := line_count_power (K:=K) (adjacentUnion i) i hm q rfl
      simp only [adjacent_union_size,Fintype.card_fin,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] at h
      calc
        _ ≤ q^4 * (2*q^10) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    · have h := line_count_power (K:=K) (univ : Finset I) (0:I) (mem_univ _) q rfl
      simp only [card_univ,Fintype.card_fin,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] at h
      calc
        _ ≤ q^5 * (2*q^8) := Nat.mul_le_mul_left _ h
        _ = 2*q^13 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by decide))
  calc
    _ ≤ _ := sum_cover distinctWeight cap R cover
    _ ≤ ∑ _ : Buckets, 2*q^14 := sum_le_sum (fun i _ => bucket i)
    _ = _ := by simp [Buckets,q]; ring

private theorem injective_no_gain (x : I → V K) (hx : Function.Injective x) :
    collisionGain x = 0 := by
  have h (j : I) : inColumn x j = 3 := by
    unfold inColumn; rw [card_image_of_injective _ hx,triple_size]
  simp [collisionGain,h]

noncomputable def envelope (x : I → V K) : ℕ :=
  if Singular x then Fintype.card K ^ (collisionGain x + (flagged x).card) else 0

theorem singular_envelope_count :
    (∑ x : I → V K, envelope x) ≤ 7572 * (Fintype.card K)^14 := by
  classical
  have point (x : I → V K) : envelope x ≤ collisionWeight x + distinctWeight x := by
    by_cases hs : Singular x
    · by_cases hr : rowCount x < 5
      · simp [envelope,hs,collisionWeight,hr]
      · have hmax : rowCount x ≤ 5 := (card_image_le (s:=univ) (f:=x)).trans_eq (by decide)
        have he : rowCount x = 5 := by omega
        simp [envelope,hs,collisionWeight,hr,distinctWeight,he,injective_no_gain x ((row_injective_iff x).mp he)]
    · simp [envelope,hs]
  calc
    _ ≤ ∑ x : I → V K, (collisionWeight x + distinctWeight x) := sum_le_sum (fun x _ => point x)
    _ = _ := sum_add_distrib
    _ ≤ 7500*(Fintype.card K)^14 + 72*(Fintype.card K)^14 :=
      Nat.add_le_add (collision_tail (K:=K)) (distinct_tail (K:=K))
    _ = _ := by ring

/-- Uniform unconditioned contribution from the configurations with at least one
singular point difference. Any column model with the indicated pointwise bound applies. -/
theorem singular_tail (W : (I → V K) → ℝ)
    (hW : ∀ x, Singular x → W x ≤ (81:ℝ)^5 * (Fintype.card K:ℝ)^(collisionGain x + (flagged x).card)) :
    ((∑ x, if Singular x then W x else 0) / (Fintype.card (V K):ℝ)^5) ≤
      100000000000000 / (Fintype.card K:ℝ) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have henv := singular_envelope_count (K:=K)
  have hr : (∑ x : I → V K, (envelope x : ℝ)) ≤ 7572*q^14 := by dsimp [q]; exact_mod_cast henv
  have htot : (∑ x, if Singular x then W x else 0) ≤ (81:ℝ)^5*(7572*q^14) := by
    calc
      _ ≤ ∑ x, (81:ℝ)^5*envelope x := by
        apply sum_le_sum; intro x _
        by_cases hx : Singular x
        · simpa [envelope,hx] using hW x hx
        · simp [envelope,hx]
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by norm_num)
  have hv : (Fintype.card (V K) : ℝ) = q^3 := by simp [q,V,Fintype.card_fun]
  rw [hv]
  apply (div_le_div_iff₀ (by positivity) hq).mpr
  calc
    _ ≤ ((81:ℝ)^5*(7572*q^14))*q := mul_le_mul_of_nonneg_right htot hq.le
    _ = (81^5*7572:ℝ)*q^15 := by ring
    _ ≤ 100000000000000*q^15 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end MO510001.FiveCycle
end

/-! ## Mo510001LocalCap -/
section

namespace MO510001.FiveCycle
open Finset
open MO510001.SymTwo
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

abbrev Centers (s : Finset (V K)) := {z : V K // ∀ a ∈ s, det (z-a)=0}

private theorem center_map {s : Finset (V K)} (a : V K) (P : V K → Prop)
    (hp : ∀ z : Centers s, P (z.val - a)) :
    Nat.card (Centers s) ≤ Nat.card {z // P z} := by
  classical
  let f : Centers s → {z // P z} := fun z => ⟨z.val-a,hp z⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))

theorem centers_one {s : Finset (V K)} {a} (ha : a∈s) :
    Nat.card (Centers s) ≤ Fintype.card K*(Fintype.card K+1) :=
  (center_map a _ (fun z : Centers s => z.property a ha)).trans single_cone_count

theorem centers_two {s : Finset (V K)} {a b} (ha : a∈s) (hb : b∈s) (hab : a≠b) :
    Nat.card (Centers s) ≤ Fintype.card K + 1 := by
  by_cases hd : det (b-a)=0
  · let f : Centers s → {z : V K // det (z-a)=0 ∧ det (z-b)=0} :=
      fun z => ⟨z.val,z.property _ ha,z.property _ hb⟩
    have h := Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : {z : V K // det (z-a)=0 ∧ det (z-b)=0} => z.val) h))
    exact h.trans ((null_pair_count a b hab hd).trans (by omega))
  · apply le_trans _ (transverse_center_count (b-a) hd)
    apply center_map a
    intro z
    exact ⟨z.property _ ha, by simpa using z.property _ hb⟩

theorem centers_transverse_three {s : Finset (V K)} {a b c}
    (ha : a∈s) (hb : b∈s) (hc : c∈s) (hbc : b≠c)
    (h1 : det (b-a)≠0) (h2 : det (c-a)≠0) (hk : (2:K)≠0) :
    Nat.card (Centers s) ≤ 3 := by
  apply le_trans _ (transverse_triple_center_count (b-a) (c-a) h1 h2 (by simpa using hbc) hk)
  apply center_map a
  intro z
  exact ⟨z.property _ ha, by simpa using z.property _ hb,by simpa using z.property _ hc⟩

private theorem line_of_scalar (a b c : V K) (hd : det (b-a)=0)
    (h : ∃ t : K, c-a = t • (b-a)) :
    OnLine ({a,b,c} : Finset (V K)) id := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨hrep⟩ : Nonempty (b-a = scale (b-a) • ray (direction (b-a))) :=
    ⟨null_representation _ hd⟩
  refine ⟨direction (b-a),a,?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with h | h | h <;> subst i
  · exact ⟨0,by simp⟩
  · refine ⟨scale (b-a),?_⟩
    change b = a + scale (b-a) • _
    rw [←hrep]; abel
  · refine ⟨t * scale (b-a),?_⟩
    change c = a + (t * scale (b-a)) • _
    rw [mul_smul,←hrep,←ht]; abel

private theorem centers_off_line {s : Finset (V K)} {a b c}
    (ha : a∈s) (hb : b∈s) (hc : c∈s) (hab : a≠b) (hd : det (b-a)=0)
    (hl : ¬OnLine ({a,b,c} : Finset (V K)) id) :
    Nat.card (Centers s) ≤ 3 := by
  let P : V K → Prop := fun z => det z=0 ∧ det (z-(b-a))=0 ∧ det (z-(c-a))=0
  haveI : Subsingleton {z // P z} := off_null_line_subsingleton (b-a) (c-a)
    (sub_ne_zero.mpr hab.symm) hd (fun h => hl (line_of_scalar _ _ _ hd h))
  apply le_trans _ (show Nat.card {z // P z} ≤ 3 from
    (Finite.card_le_one_iff_subsingleton.mpr inferInstance).trans (by decide))
  apply center_map a
  intro z
  exact ⟨z.property _ ha,by simpa using z.property _ hb,by simpa using z.property _ hc⟩

theorem centers_three (s : Finset (V K)) (h3 : s.card = 3) (hl : ¬OnLine s id)
    (hk : (2:K) ≠ 0) : Nat.card (Centers s) ≤ 3 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h3
  have ha : a∈({a,b,c} : Finset (V K)) := by simp
  have hb : b∈({a,b,c} : Finset (V K)) := by simp
  have hc : c∈({a,b,c} : Finset (V K)) := by simp
  by_cases hd : det (b-a)=0
  · exact centers_off_line ha hb hc hab hd hl
  by_cases hD : det (c-a)=0
  · have he : ({a,c,b} : Finset (V K)) = {a,b,c} := by ext i; simp [or_comm,or_left_comm,or_assoc]
    exact centers_off_line ha hc hb hac hD (by rwa [he])
  exact centers_transverse_three ha hb hc hbc hd hD hk

private theorem column_mask_gain (x : I → V K) (j : I) (s : Finset I) (hs : s ⊆ triple j) :
    s.card - (s.image x).card ≤ 3 - inColumn x j := by
  have heq : (triple j).image x = (s.image x) ∪ ((triple j \ s).image x) := by
    rw [←Finset.image_union, Finset.union_sdiff_of_subset hs]
  have hsize := (card_union_le (s.image x) ((triple j \ s).image x)).trans
    (Nat.add_le_add_left (card_image_le (s:=triple j \ s) (f:=x)) (s.image x).card)
  rw [←heq,card_sdiff_of_subset hs,triple_size] at hsize
  have hsc : s.card ≤ 3 := (card_le_card hs).trans_eq (triple_size j)
  unfold inColumn
  omega

private theorem line_image (x : I → V K) (s : Finset I) :
    OnLine (s.image x) id → OnLine s x := by
  rintro ⟨p,a,h⟩
  exact ⟨p,a,fun i hi => h _ (mem_image.mpr ⟨i,hi,rfl⟩)⟩

/-- Unnormalized number of admissible centers for an arbitrary activation mask. -/
theorem column_centers (x : I → V K) (j : I) (s : Finset I) (hs : s ⊆ triple j)
    (hk : (2:K) ≠ 0) :
    Nat.card (Centers (s.image x)) ≤ 3 * (Fintype.card K) ^
      ((3 - (s.image x).card) + if j ∈ flagged x then 1 else 0) := by
  classical
  let q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  let A := s.image x
  have ham : A.card ≤ 3 := (card_image_le.trans (card_le_card hs)).trans_eq (triple_size j)
  have hc : A.card ≤ s.card := card_image_le
  have hm : s.card ≤ 3 := (card_le_card hs).trans_eq (triple_size j)
  by_cases h3 : A.card = 3
  · have hst : s = triple j := eq_of_subset_of_card_le hs (by rw [triple_size]; omega)
    subst s
    by_cases hflag : j ∈ flagged x
    · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1<A.card by omega)
      calc
        _ ≤ q + 1 := centers_two ha hb hab
        _ ≤ _ := by change q+1 ≤ 3*q^((3-A.card)+if j∈flagged x then 1 else 0); simp [h3,hflag]; omega
    · have hl : ¬OnLine A id := by
        intro h; exact hflag ((mem_flagged x j).mpr ⟨h3,line_image x _ h⟩)
      simpa only [show (triple j).image x = A from rfl,h3,Nat.sub_self,if_neg hflag,add_zero,pow_zero,mul_one]
        using centers_three A h3 hl hk
  · have base : Nat.card (Centers A) ≤ 3*q^(3-A.card) := by
      rcases show A.card=0 ∨ A.card=1 ∨ A.card=2 by omega with h0 | h1 | h2
      · have hcard := Finite.card_subtype_le (fun z : V K => ∀ a∈A, det (z-a)=0)
        have hcard' : Nat.card (Centers A) ≤ q^3 := by
          simpa [q,V,Nat.card_eq_fintype_card,Fintype.card_fun] using hcard
        rw [h0]; norm_num only [Nat.reduceSub]; exact hcard'.trans (by omega)
      · obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
        have hb := centers_one (K:=K) ha
        change Nat.card (Centers A) ≤ q*(q+1) at hb
        rw [h1]; norm_num only [Nat.reduceSub]
        refine hb.trans ?_
        nlinarith [Nat.mul_le_mul_left q hq]
      · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1<A.card by omega)
        have hh := centers_two ha hb hab
        change Nat.card (Centers A) ≤ q+1 at hh
        rw [h2]; norm_num only [Nat.reduceSub,pow_one]; exact hh.trans (by omega)
    exact base.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (Nat.le_add_right ..)))

noncomputable def columnExponent (x : I → V K) (j : I) : ℕ :=
    (3 - inColumn x j) + if j ∈ flagged x then 1 else 0

theorem exponent_sum (x : I → V K) :
    ∑ j, columnExponent x j = collisionGain x + (flagged x).card := by
  classical
  simp only [columnExponent,Finset.sum_add_distrib,collisionGain]
  congr 1
  rw [←sum_filter]
  simp

/-- Multiplying the center count by the maximum height of each selected edge. -/
theorem column_weight_count (x : I → V K) (j : I) (s : Finset I) (hs : s ⊆ triple j)
    (hk : (2:K) ≠ 0) :
    (3 * Fintype.card K)^s.card * Nat.card (Centers (s.image x)) ≤
      81 * (Fintype.card K) ^ (3 + columnExponent x j) := by
  let q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  have h := column_centers x j s hs hk
  have ht : s.card ≤ 3 := (card_le_card hs).trans_eq (triple_size j)
  have hc : (s.image x).card ≤ s.card := card_image_le
  have hd := column_mask_gain x j s hs
  have hexp : s.card + ((3 - (s.image x).card) + (if j ∈ flagged x then 1 else 0)) ≤
      3 + columnExponent x j := by
    unfold columnExponent
    omega
  have hcoef : 3 ^ s.card * 3 ≤ 81 := by
    have hp := Nat.pow_le_pow_right (n:=3) (by decide) ht
    omega
  calc
    _ ≤ (3*q)^s.card * (3*q^((3 - (s.image x).card) + (if j ∈ flagged x then 1 else 0))) :=
      Nat.mul_le_mul_left _ h
    _ = (3^s.card * 3) * q^(s.card + ((3-(s.image x).card) + if j ∈ flagged x then 1 else 0)) := by
      rw [mul_pow,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul hcoef (Nat.pow_le_pow_right hq hexp)

noncomputable def centerAverage (W : V K → ℝ) : ℝ :=
  (∑ z, W z)/(Fintype.card (V K):ℝ)

/-- A nonnegative mask product of normalized rank-layer indicators is zero
away from these centers and bounded by (3q)^|s| at each center. -/
theorem column_average_le (x : I → V K) (j : I) (s : Finset I) (hs : s ⊆ triple j)
    (hk : (2:K) ≠ 0) (W : V K → ℝ)
    (hW : ∀ z, W z ≤ if ∀ a∈s.image x, det (z-a)=0 then ((3:ℝ)*Fintype.card K)^s.card else 0) :
    centerAverage W ≤ 81 * (Fintype.card K : ℝ) ^ columnExponent x j := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hv : (Fintype.card (V K) : ℝ) = q^3 := by simp [q,V]
  rw [centerAverage,hv]
  apply (div_le_iff₀ (by positivity)).mpr
  have hs' : (∑ z, W z) ≤ ((3*q)^s.card) * (Nat.card (Centers (s.image x)) : ℝ) := by
    calc
      _ ≤ ∑ z, if ∀ a∈s.image x, det (z-a)=0 then (3*q)^s.card else 0 := by
        apply sum_le_sum; intro i _; exact hW i
      _ = _ := by
        rw [←sum_filter]
        simp [Centers,Nat.card_eq_fintype_card,Fintype.card_subtype, mul_comm]
  have h := column_weight_count x j s hs hk
  have hc : (3*q)^s.card * (Nat.card (Centers (s.image x)) : ℝ) ≤ 81*q^(3+columnExponent x j) := by
    dsimp [q]; exact_mod_cast h
  calc
    _ ≤ _ := hs'.trans hc
    _ = _ := by rw [pow_add]; ring

/-- Multiply the five column estimates and sum the entire bad locus.
s j gives exactly the incident positions activated on face j. -/
theorem masked_singular_tail (s : I → Finset I) (hs : ∀ j, s j ⊆ triple j)
    (hk : (2:K) ≠ 0) (W : (I → V K) → I → V K → ℝ)
    (h0 : ∀ x j z, 0 ≤ W x j z)
    (hW : ∀ x j z, W x j z ≤ if ∀ a∈(s j).image x, det (z-a)=0 then
      ((3:ℝ)*Fintype.card K)^(s j).card else 0) :
    (∑ x, if Singular x then ∏ j, centerAverage (W x j) else 0) /
      (Fintype.card (V K) : ℝ)^5 ≤ 100000000000000 / (Fintype.card K:ℝ) := by
  classical
  apply singular_tail
  intro x _
  calc
    _ ≤ ∏ j, 81*(Fintype.card K : ℝ)^columnExponent x j := by
      apply Finset.prod_le_prod
      · intro j _; exact div_nonneg (sum_nonneg fun z _ => h0 x j z) (by positivity)
      · intro j _; exact column_average_le x j _ (hs j) hk _ (hW x j)
    _ = _ := by rw [prod_mul_distrib,prod_pow_eq_pow_sum,exponent_sum]; simp

theorem transverse_no_flags (x : I → V K) (hg : ¬ Singular x) : flagged x = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨_,hp⟩ := (mem_flagged x j).mp hj
  have hm : j ∈ triple j := by simp [triple]
  obtain ⟨d, h⟩ := (anchored_line _ j hm x).mp hp
  obtain ⟨t,ht⟩ := h (j+1) (by simp [triple])
  have hray : det (ray d : V K)=0 := by cases d <;> simp [ray,det]
  apply hg
  refine ⟨j,j+1,?_,?_⟩
  · exact (by decide +kernel : ∀ k : I, k≠k+1) j
  · have hdiff : x (j+1) - x j = t • ray d := by rw [ht]; abel
    rw [hdiff,det_smul,hray,mul_zero]

/-- This uniform pointwise bound handles additional exceptional events after
excluding null point differences. It applies to any five masked face kernels. -/
theorem transverse_masked_bound (x : I → V K) (hg : ¬ Singular x)
    (s : I → Finset I) (hs : ∀ j, s j ⊆ triple j) (hk : (2:K) ≠ 0)
    (W : I → V K → ℝ) (h0 : ∀ j z, 0 ≤ W j z)
    (hW : ∀ j z, W j z ≤ if ∀ a∈(s j).image x, det (z-a)=0 then
      ((3:ℝ)*Fintype.card K)^(s j).card else 0) :
    (∏ j, centerAverage (W j)) ≤ (81:ℝ)^5 := by
  classical
  have hi : Function.Injective x := by
    intro a b h
    by_contra hn
    exact hg ⟨a,b,hn,by rw [h,sub_self]; simp [det]⟩
  have he : flagged x = ∅ := transverse_no_flags x hg
  have hc (j : I) : inColumn x j = 3 := by
    unfold inColumn; rw [card_image_of_injective _ hi,triple_size]
  calc
    _ ≤ ∏ _ : I, (81:ℝ) := by
      apply prod_le_prod
      · intro j _; exact div_nonneg (sum_nonneg fun z _ => h0 j z) (by positivity)
      · intro j _; simpa [columnExponent,hc j,he] using column_average_le x j _ (hs j) hk _ (hW j)
    _ = _ := by simp

end MO510001.FiveCycle

end

/-! ## GoodCount -/
section

namespace Moladder.GoodCount
open LightCone
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

noncomputable def levelEquiv (u : Option F) (t : F) :
    {P : Point F // eval P u=t} ≃ F × F := by
  cases u with
  | none =>
    refine ⟨fun P => (P.val.2.1,P.val.2.2), fun bc => ⟨(t,bc),rfl⟩,?_,fun _ => rfl⟩
    intro ⟨⟨a,b,c⟩,h⟩
    apply Subtype.ext
    change a=t at h
    simp [h]
  | some u =>
    refine ⟨fun P => (P.val.1,P.val.2.1),
      fun ab => ⟨(ab.1,ab.2,t+2*ab.2*u-ab.1*u^2),by simp [eval]; ring⟩,?_,fun _ => rfl⟩
    intro ⟨⟨a,b,c⟩,h⟩
    apply Subtype.ext
    change c-2*b*u+a*u^2 = t at h
    have hc : t+2*b*u-a*u^2 = c := by linear_combination -h
    change (a,b,t+2*b*u-a*u^2) = (a,b,c)
    rw [hc]

theorem level_card (u : Option F) (t : F) :
    Fintype.card {P : Point F // eval P u=t} = Fintype.card F^2 := by
  rw [Fintype.card_congr (levelEquiv u t),Fintype.card_prod,pow_two]

def Shared (p : Point F × Point F) : Prop :=
  ∃ u : Option F, eval p.1 u=0 ∧ eval p.2 u=0

noncomputable instance (p : Point F × Point F) : Decidable (Shared p) := Classical.propDecidable _

theorem shared_bound : Fintype.card {p : Point F × Point F // Shared p} ≤
    (Fintype.card F+1)*(Fintype.card F)^4 := by
  let S (u : Option F) := {P : Point F // eval P u=0}
  let f : (Σ u : Option F, S u × S u) → {p : Point F × Point F // Shared p} :=
    fun ⟨u,A,B⟩ => ⟨(A.val,B.val),u,A.property,B.property⟩
  have surj : Function.Surjective f := by
    rintro ⟨⟨A,B⟩,h⟩
    obtain ⟨u,ha,hb⟩ := h
    exact ⟨⟨u,⟨A,ha⟩,⟨B,hb⟩⟩,rfl⟩
  have hle := Fintype.card_le_of_surjective f surj
  simpa [S,Fintype.card_sigma,Fintype.card_prod,level_card,Fintype.card_option,pow_succ,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hle

def Cone (F : Type*) [Field F] := {P : Point F // det P=0}
noncomputable instance : Fintype (Cone F) := inferInstanceAs (Fintype {_P : Point F // _})

noncomputable def allConeChart : Cone F ≃ Option (NonzeroCone F) where
  toFun P := if h : P.val=0 then none else some ⟨P.val,h,P.property⟩
  invFun
    | none => ⟨0,by simp [det]⟩
    | some P => ⟨P.val,P.property.2⟩
  left_inv := by
    intro ⟨P,hP⟩
    by_cases h:P=0
    · subst P; simp; rfl
    · simp [h]; rfl
  right_inv := by
    intro v; cases v with
    | none => simp
    | some P => simp [P.property.1]; rfl

theorem all_cone_card : Fintype.card (Cone F) = Fintype.card F^2 := by
  rw [Fintype.card_congr (allConeChart (F:=F)),Fintype.card_option,cone_card]
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=F))
  rw [h]; simp; ring

def FivePoints (F : Type*) := Fin 5 → Point F

noncomputable instance : Fintype (FivePoints F) := inferInstanceAs (Fintype (Fin 5 → Point F))

def shift (t : Fin 5) : FivePoints F ≃ FivePoints F where
  toFun x i := x (i+t)
  invFun x i := x (i-t)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def centeredFive : FivePoints F ≃ (Point F × Point F) × (Point F × Point F × Point F) where
  toFun x := ((x 1-x 0,x 2-x 0),x 0,x 3,x 4)
  invFun | ⟨⟨A,B⟩,w,v,u⟩ => ![w,A+w,B+w,v,u]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv p := by obtain ⟨⟨A,B⟩,u,v,w⟩ := p; simp

def sharedAt (t : Fin 5) (x : FivePoints F) : Prop :=
  Shared ((centeredFive ((shift t) x)).1)

noncomputable instance (t : Fin 5) (x : FivePoints F) :
    Decidable (sharedAt t x) := Classical.propDecidable _

theorem sharedAt_bound (t : Fin 5) :
    Fintype.card {x : FivePoints F // sharedAt t x} ≤ (Fintype.card F+1)*Fintype.card F^13 := by
  let e := (shift t (F:=F)).trans centeredFive
  let f : {x : FivePoints F // sharedAt t x} →
      {p : Point F × Point F // Shared p} × (Point F × Point F × Point F) :=
    fun x => (⟨(e x.val).1,x.property⟩,(e x.val).2)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    exact congrArg (fun v : {p : Point F × Point F // Shared p} × (Point F × Point F × Point F) => (v.1.val,v.2)) h
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod] at hle
  apply hle.trans
  calc
    _ ≤ ((Fintype.card F + 1)*Fintype.card F^4) *
        Fintype.card (Point F × Point F × Point F) := by
      exact Nat.mul_le_mul_right _ shared_bound
    _ = _ := by simp [Point,Fintype.card_prod]; ring

def someShared (x : FivePoints F) := ∃ t, sharedAt t x
noncomputable instance (x : FivePoints F) : Decidable (someShared x) := Classical.propDecidable _

theorem someShared_bound :
    Fintype.card {x : FivePoints F // someShared x} ≤ 5*(Fintype.card F+1)*Fintype.card F^13 := by
  let f : (Σ t : Fin 5, {x : FivePoints F // sharedAt t x}) →
      {x : FivePoints F // someShared x} := fun ⟨t,v⟩ => ⟨v.val,t,v.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨x,t,h⟩; exact ⟨⟨t,⟨x,h⟩⟩,rfl⟩
  have hle := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_sigma] at hle
  calc
    _ ≤ _ := hle
    _ ≤ ∑ _t : Fin 5, (Fintype.card F+1)*Fintype.card F^13 :=
      Finset.sum_le_sum (fun t _ => sharedAt_bound t)
    _ = _ := by simp; ring

end Moladder.GoodCount

end

/-! ## SignedTail -/
section

namespace Moladder.SignedColumn

open LightCone
open MO510001.FiveCycle
open MO510001.SymTwo hiding det
open Finset


variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

set_option maxHeartbeats 1000000 in
def coords : V F ≃ Point F where
  toFun v := (v 0,v 1,v 2)
  invFun P := ![P.1,P.2.1,P.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

set_option maxHeartbeats 1000000 in
def rows : (I → V F) ≃ (I → Point F) := Equiv.piCongrRight (fun _ => coords)

set_option maxHeartbeats 1000000 in
def NullPair (x : I → Point F) : Prop :=
  ∃ i j, i ≠ j ∧ LightCone.det (x j - x i) = 0

set_option maxHeartbeats 1000000 in
noncomputable instance (x : I → Point F) : Decidable (NullPair x) := Classical.propDecidable _

set_option maxHeartbeats 1000000 in
abbrev Shared (x : I → Point F) := GoodCount.someShared (F:=F) x
set_option maxHeartbeats 1000000 in
noncomputable instance (x : I → Point F) : Decidable (Shared x) := Classical.propDecidable _

set_option maxHeartbeats 1000000 in
def Bad (x : I → Point F) : Prop := NullPair x ∨ Shared x

set_option maxHeartbeats 1000000 in
noncomputable instance (x : I → Point F) : Decidable (Bad x) := Classical.propDecidable _

set_option maxHeartbeats 1000000 in
private theorem height_bounds : 0 ≤ height F ∧ height F ≤ 3*(Fintype.card F:ℝ) := by
  let q : ℝ := Fintype.card F
  have hq' : 1 < Fintype.card F := Fintype.one_lt_card
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ Fintype.card F by omega)
  have hd : 0 < q^2 - 1 := by nlinarith
  change 0 ≤ 2*q^3/(q^2-1) ∧ 2*q^3/(q^2-1) ≤ 3*q
  constructor
  · exact div_nonneg (by positivity) hd.le
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0≤q by linarith) (show 0≤q^2-3 by nlinarith)]

set_option maxHeartbeats 1000000 in
theorem edge_nonneg (X : Point F) (r : ℤ) : 0 ≤ edge X r := by
  unfold edge incidence; split <;> simp [height_bounds.1]

set_option maxHeartbeats 1000000 in
theorem edge_le (X : Point F) (r : ℤ) : edge X r ≤ 3*(Fintype.card F:ℝ) := by
  unfold edge incidence; split
  · simpa using (height_bounds (F:=F)).2
  · simp

set_option maxHeartbeats 1000000 in
theorem weight_nonneg (x : I → Point F) (s : Finset I) (ξ : I → ℤ) (Y : Point F) :
    0 ≤ weight x s ξ Y := by
  unfold weight
  exact div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => edge_nonneg ..) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem weight_le (x : I → V F) (s : Finset I) (ξ : I → ℤ) (z : V F) :
    weight (rows x) s ξ (coords z) ≤ if ∀ a∈s.image x, MO510001.SymTwo.det (z-a)=0 then
      ((3:ℝ)*Fintype.card F)^s.card else 0 := by
  classical
  split
  · rename_i hg
    have hmax (β : Bool) : (∏ i ∈ s, edge (rows x i-coords z) (orient β * ξ i)) ≤
        (3*(Fintype.card F:ℝ))^s.card := by
      calc
        _ ≤ ∏ _i ∈ s, 3*(Fintype.card F:ℝ) :=
          prod_le_prod (fun _ _ => edge_nonneg ..) (fun _ _ => edge_le ..)
        _ = _ := by simp
    unfold weight
    rw [Fintype.sum_bool]
    linarith [hmax true,hmax false]
  · rename_i hg
    push_neg at hg
    obtain ⟨a,ha,hd⟩ := hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hdi : LightCone.det (rows x i - coords z) ≠ 0 := by
      have he : LightCone.det (rows x i - coords z) = MO510001.SymTwo.det (z - x i) := by
        change ((x i 0-z 0)*(x i 2-z 2)-(x i 1-z 1)^2) =
          ((z 0-x i 0)*(z 2-x i 2)-(z 1-x i 1)^2)
        ring
      exact he ▸ hd
    have he (β : Bool) : (∏ t ∈ s, edge (rows x t-coords z) (orient β*ξ t))=0 := by
      apply prod_eq_zero hi
      simp [edge,incidence,hdi]
    simp [weight,he]

set_option maxHeartbeats 1000000 in
private theorem column_eq (x : I → Point F) (s : Finset I) (ξ : I → ℤ) :
    centerAverage (fun z => weight x s ξ (coords z)) = column x s ξ := by
  unfold centerAverage column
  rw [Fintype.card_congr (coords (F:=F)), Equiv.sum_comp]

set_option maxHeartbeats 1000000 in
theorem nullPair_score_mean (s : I → Finset I) (hs : ∀j, s j ⊆ triple j) (hk : (2:F) ≠ 0)
    (ξ : I → I → ℤ) :
    (∑ x : I → Point F, if NullPair x then score x s ξ else 0) / (Fintype.card (Point F):ℝ)^5 ≤
    100000000000000 / (Fintype.card F:ℝ) := by
  have h := masked_singular_tail s hs hk
    (fun x j z => weight (rows x) (s j) (ξ j) (coords z))
    (fun _ _ _ => weight_nonneg ..) (fun x j z => weight_le x _ _ z)
  rw [←Equiv.sum_comp (rows (F:=F)) (fun x => if NullPair x then score x s ξ else 0)]
  have hp (v : I → V F) : NullPair (rows v) ↔ Singular v := Iff.rfl
  simpa only [column_eq, score, hp, Fintype.card_congr (coords (F:=F))] using h

set_option maxHeartbeats 1000000 in
theorem transverse_score_bound (x : I → Point F) (hx : ¬ NullPair x)
    (s : I → Finset I) (hs : ∀j, s j ⊆ triple j) (hk : (2:F) ≠ 0) (ξ : I → I → ℤ) :
    score x s ξ ≤ 81^5 := by
  let v := rows.symm x
  have he : rows v = x := rows.apply_symm_apply x
  have h0 : ¬ Singular v := by
    intro h; apply hx; rw [←he]; exact h
  have h := transverse_masked_bound v h0 s hs hk
    (fun j z => weight (rows v) (s j) (ξ j) (coords z))
    (fun _ _ => weight_nonneg ..) (fun j z => weight_le v _ _ z)
  simpa only [column_eq,he,score] using h

set_option maxHeartbeats 1000000 in
theorem shared_score_cap :
    (∑ x : I → Point F, if Shared x then (81:ℝ)^5 else 0) /
      (Fintype.card (Point F):ℝ)^5 ≤ 10*81^5/(Fintype.card F:ℝ) := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : 1 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=F))
  have hb := GoodCount.someShared_bound (F:=F)
  have hc : (Fintype.card {x : GoodCount.FivePoints F // Shared x} : ℝ) ≤
      5*(q+1)*q^13 := by dsimp [q]; exact_mod_cast hb
  have hs : (∑ x : I → Point F, if Shared x then (81:ℝ)^5 else 0) =
      (Fintype.card {x : GoodCount.FivePoints F // Shared x} : ℝ) * 81^5 := by
    rw [←sum_filter]
    simp [GoodCount.FivePoints]
    symm
    exact Fintype.card_subtype _
  have hp : (Fintype.card (Point F):ℝ) = q^3 := by simp [q,Point]; ring
  rw [hs,hp]
  change _ ≤ _ / q
  apply (div_le_div_iff₀ (by positivity) hq).mpr
  calc
    _ ≤ (5*(q+1)*q^13 * 81^5)*q := by gcongr
    _ ≤ (5*(q+q)*q^13 * 81^5)*q := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Total contribution of all configurations on which a transverse three-point
formula might fail, for arbitrary masks on all five cyclic three-point faces. -/
theorem bad_score_mean (s : I → Finset I) (hs : ∀j, s j ⊆ triple j) (hk : (2:F) ≠ 0)
    (ξ : I → I → ℤ) :
    (∑ x : I → Point F, if Bad x then score x s ξ else 0) / (Fintype.card (Point F):ℝ)^5 ≤
      100100000000000 / (Fintype.card F:ℝ) := by
  classical
  have hp (x : I → Point F) : (if Bad x then score x s ξ else 0) ≤
      (if NullPair x then score x s ξ else 0) +
      (if Shared x then (81:ℝ)^5 else 0) := by
    by_cases hn : NullPair x <;> by_cases hh : Shared x
    · simp [Bad,hn,hh]
    · simp [Bad,hn,hh]
    · simpa [Bad,hn,hh] using transverse_score_bound x hn s hs hk ξ
    · simp [Bad,hn,hh]
  have htotal := sum_le_sum (s:=univ) (fun x _ => hp x)
  rw [sum_add_distrib] at htotal
  calc
    _ ≤ _ := div_le_div_of_nonneg_right htotal (by positivity)
    _ = _ := add_div .. 
    _ ≤ (100000000000000 / (Fintype.card F:ℝ)) + (10*81^5 / (Fintype.card F:ℝ)) :=
      add_le_add (nullPair_score_mean s hs hk ξ) shared_score_cap
    _ ≤ _ := by rw [←add_div]; gcongr <;> norm_num

end Moladder.SignedColumn
end

/-! ## BadProbability -/
section

namespace Moladder.SignedColumn
open LightCone Finset
open MO510001.FiveCycle

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem pair_bound {i j : I} (hne : i≠j) :
    Fintype.card {x : I → Point F // det (x j - x i)=0} ≤ (Fintype.card F)^14 := by
  let U := {x : I → Point F // det (x j - x i)=0}
  let keep := (univ : Finset I).erase j
  let T := (↥keep → Point F) × GoodCount.Cone F
  let encode : U → T := fun x => (fun k => x.val k.val, ⟨x.val j - x.val i,x.property⟩)
  have hinj : Function.Injective encode := by
    intro x y e
    have he := congrArg (fun t : T => t.1) e
    have hd := congrArg (fun t : T => t.2.val) e
    have hq (k : I) (hk : k ≠ j) : x.val k = y.val k :=
      congrFun he ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩⟩
    apply Subtype.ext; funext k
    by_cases h : k=j
    · subst k
      change x.val j - x.val i = y.val j - y.val i at hd
      rw [hq i hne] at hd
      exact sub_left_inj.mp hd
    · exact hq k h
  have hk : Fintype.card ↥keep = 4 := by
    rw [Fintype.card_coe,show keep = univ.erase j from rfl, Finset.card_erase_of_mem (mem_univ j)]
    decide
  have hp : Fintype.card T = (Fintype.card F)^14 := by
    simp only [T,Fintype.card_prod,Fintype.card_fun,hk,GoodCount.all_cone_card,Point]
    ring
  exact (Fintype.card_le_of_injective encode hinj).trans hp.le

private abbrev DistinctPair := {e : I × I // e.1 < e.2}

theorem nullPair_card :
    Fintype.card {x : I → Point F // NullPair x} ≤ 10*(Fintype.card F)^14 := by
  classical
  let S (e : DistinctPair) := {x : I → Point F // det (x e.val.2 - x e.val.1)=0}
  let f : (Σe, S e) → {x : I → Point F // NullPair x} :=
    fun ⟨e,x⟩ => ⟨x.val, e.val.1,e.val.2,e.property.ne,x.property⟩
  have hs : Function.Surjective f := by
    rintro ⟨x,i,j,hne,hd⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨⟨(i,j),h⟩,⟨x,hd⟩⟩,rfl⟩
    · have neg : det (x i - x j) = 0 := by
        rw [←neg_sub (x j) (x i),det_neg,hd]
      exact ⟨⟨⟨(j,i),h⟩,⟨x,neg⟩⟩,rfl⟩
  have hc := Fintype.card_le_of_surjective f hs
  rw [Fintype.card_sigma] at hc
  have he : Fintype.card DistinctPair = 10 := by decide +kernel
  calc
    _ ≤ _ := hc
    _ ≤ ∑ _ : DistinctPair, (Fintype.card F)^14 := sum_le_sum fun e _ => pair_bound e.property.ne
    _ = _ := by simp [he]

theorem bad_card : Fintype.card {x : I → Point F // Bad x} ≤ 20*(Fintype.card F)^14 := by
  classical
  let f : {x : I → Point F // NullPair x} ⊕ {x : GoodCount.FivePoints F // Shared x} →
      {x : I → Point F // Bad x}
    | .inl v => ⟨v.val,Or.inl v.property⟩
    | .inr v => ⟨v.val,Or.inr v.property⟩
  have hs : Function.Surjective f := by
    rintro ⟨x,h⟩
    obtain h | h := h
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    · exact ⟨.inr ⟨x,h⟩,rfl⟩
  have hc := Fintype.card_le_of_surjective f hs
  rw [Fintype.card_sum] at hc
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  calc
    _ ≤ _ := hc
    _ ≤ _ := Nat.add_le_add (nullPair_card (F:=F)) (GoodCount.someShared_bound (F:=F))
    _ ≤ 10*(Fintype.card F)^14 + 5 * (Fintype.card F + Fintype.card F) * (Fintype.card F)^13 := by gcongr
    _ = _ := by ring

/-- Uniform probability of a null pair or a shared-projective-direction triple. -/
theorem bad_probability :
    (Fintype.card {x : I → Point F // Bad x}:ℝ) / (Fintype.card (Point F):ℝ)^5 ≤
      20 / (Fintype.card F : ℝ) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hd : (Fintype.card (Point F):ℝ) = q^3 := by simp [q,Point]; ring
  have hc : (Fintype.card {x : I → Point F // Bad x}:ℝ) ≤ 20*q^14 := by
    dsimp [q]; exact_mod_cast (bad_card (F:=F))
  rw [hd]
  apply (div_le_div_iff₀ (by positivity) hq).mpr
  calc
    _ ≤ 20*q^14*q := mul_le_mul_of_nonneg_right hc hq.le
    _ = _ := by ring

end Moladder.SignedColumn
end

/-! ## AveragedError -/
section

namespace Moladder.SignedColumn
open Finset LightCone MO510001.FiveCycle

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def mean (f : (I → Point F) → ℝ) : ℝ :=
  (∑ x, f x)/(Fintype.card (Point F):ℝ)^5

theorem mean_const (a : ℝ) : mean (F:=F) (fun _ => a) = a := by
  have h : (Fintype.card (Point F):ℝ) ≠ 0 := by positivity
  simp [mean,Fintype.card_fun,I,pow_ne_zero _ h]

theorem mean_sub (a b : (I → Point F) → ℝ) : mean (fun x => a x-b x) = mean a - mean b := by
  simp only [mean,sum_sub_distrib,sub_div]

theorem mean_add (a b : (I → Point F) → ℝ) : mean (fun x => a x+b x) = mean a + mean b := by
  simp only [mean,sum_add_distrib,add_div]

theorem mean_le {a b : (I → Point F) → ℝ} (h : ∀ x, a x ≤ b x) : mean a ≤ mean b :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

theorem abs_mean_le (a : (I → Point F) → ℝ) : |mean a| ≤ mean (fun x => |a x|) := by
  rw [mean,mean,abs_div,abs_of_nonneg (show 0 ≤ (Fintype.card (Point F):ℝ)^5 by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

theorem score_nonneg (x : I → Point F) (s : I → Finset I) (ξ : I → I → ℤ) :
    0 ≤ score x s ξ := by
  exact prod_nonneg (fun j _ => div_nonneg (sum_nonneg (fun z _ => weight_nonneg x (s j) (ξ j) z)) (by positivity))

theorem bounded_product {A : Type*} (s : Finset A) (a : A → ℝ) (b : ℝ)
    (h : ∀ i, |a i| ≤ b) : |∏ i ∈ s, a i| ≤ b^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,abs_mul,pow_succ']
    exact mul_le_mul (h i) ih (abs_nonneg _) ((abs_nonneg _).trans (h i))

theorem diff_product {A : Type*} (s : Finset A) (a b : A → ℝ) (e : ℝ)
    (he : 0 ≤ e) (ha : ∀i, |a i| ≤ 13) (hb : ∀i, |b i| ≤ 13)
    (hd : ∀i, |a i-b i| ≤ e) :
    |(∏ i ∈ s,a i) - ∏ i ∈ s,b i| ≤ s.card * (13:ℝ)^s.card * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    let U := ∏j ∈ s,a j
    let W := ∏j ∈ s,b j
    change |a i*U-b i*W| ≤ _
    have heq : a i*U-b i*W = a i*(U-W) + (a i-b i)*W := by ring
    have h1 := mul_le_mul (ha i) ih (abs_nonneg _) (by norm_num : (0:ℝ)≤13)
    have h2 := mul_le_mul (hd i) (bounded_product s b 13 hb) (abs_nonneg _) he
    calc
      _ ≤ |a i| * |U-W| + |a i-b i| * |W| := by rw [heq,←abs_mul,←abs_mul]; exact abs_add_le ..
      _ ≤ 13*(s.card*13^s.card*e)+e*13^s.card := add_le_add h1 h2
      _ ≤ _ := by rw [Nat.cast_add,Nat.cast_one,pow_succ]; nlinarith [show 0≤(13:ℝ)^s.card*e by positivity]

theorem mean_approx (s : I → Finset I) (hs : ∀j, s j ⊆ triple j) (ξ : I → I → ℤ)
    (hk : (2:F) ≠ 0) (hq : 5 ≤ (Fintype.card F:ℝ)) (a : (I → Point F) → I → ℝ)
    (hi : ∀x j, |a x j| ≤ 8)
    (hg : ∀x, ¬ Bad x → ∀j, |column x (s j) (ξ j) - a x j| ≤ 24/(Fintype.card F:ℝ)) :
    |mean (F:=F) (fun x => score x s ξ) - mean (fun x => ∏j,a x j)| ≤
      101000000000000 / (Fintype.card F:ℝ) := by
  classical
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hratio : 24/q ≤ 5 := by apply (div_le_iff₀ hq0).mpr; dsimp [q]; linarith
  let gap := 5*13^5*(24/q)
  have hgap : 0≤gap := by dsimp [gap]; positivity
  let B (x : I → Point F) : ℝ := if Bad x then score x s ξ else 0
  let C (x : I → Point F) : ℝ := if Bad x then 8^5 else 0
  have point (x : I → Point F) :
      |score x s ξ - ∏j,a x j| ≤ B x + C x + gap := by
    by_cases hb : Bad x
    · have hbound : |∏j,a x j| ≤ 8^5 := by simpa [I] using bounded_product univ (a x) 8 (hi x)
      have hs0 := score_nonneg x s ξ
      have h := abs_sub (score x s ξ) (∏j,a x j)
      rw [abs_of_nonneg hs0] at h
      simp only [B,C,if_pos hb]
      linarith
    · have hgood := hg x hb
      have hact (j : I) : |column x (s j) (ξ j)| ≤ 13 := by
        have hh := abs_add_le (column x (s j) (ξ j) - a x j) (a x j)
        rw [sub_add_cancel] at hh
        linarith [hgood j,hi x j]
      have hh := diff_product univ (fun j => column x (s j) (ξ j)) (a x) (24/q)
        (by positivity) hact (fun j => (hi x j).trans (by norm_num)) hgood
      simpa [score,B,C,hb,gap,I] using hh
  have hB : mean (F:=F) B ≤ 100100000000000/q := bad_score_mean s hs hk ξ
  have hC : mean (F:=F) C ≤ (8^5)*(20/q) := by
    have hcount : (∑ x, C x) = (Fintype.card {x : I → Point F // Bad x}:ℝ)*8^5 := by
      dsimp [C]; rw [←sum_filter]; simp [Fintype.card_subtype]
    rw [mean,hcount,mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left bad_probability (by norm_num)
  rw [←mean_sub]
  calc
    _ ≤ _ := abs_mean_le _
    _ ≤ _ := mean_le point
    _ = mean (F:=F) B + mean (F:=F) C + gap := by rw [mean_add,mean_add,mean_const]
    _ ≤ (100100000000000/q) + 8^5*(20/q) + gap := by linarith
    _ ≤ _ := by
      change _ ≤ 101000000000000/q
      dsimp only [gap]
      field_simp
      norm_num

end Moladder.SignedColumn
end

/-! ## GoodErrors -/
section

namespace Moladder.GoodErrors

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def weight (q : K) := 2*q^3/(q^2-1)
def normalized (q : K) (m : ℕ) (n : K) := n * weight q ^ m / (2*q^3)

theorem goodRatios {q : K} (hq : 5 ≤ q) :
    |normalized q 3 2 - 8| ≤ 24/q ∧
    |normalized q 2 (q+1) - 2| ≤ 6/q ∧
    |normalized q 2 (q-1) - 2| ≤ 6/q := by
  let u := q-5
  have hu : 0 ≤ u := sub_nonneg.mpr hq
  have eq : q=5+u := by dsimp [u]; ring
  rw [eq]
  simp only [normalized,weight,abs_le]
  have hden : (5+u)^2-1 = u^2+10*u+24 := by ring
  rw [hden]
  have h1 : 0 < 5+u := by positivity
  have h2 : 0 < u^2+10*u+24 := by positivity
  repeat' constructor
  all_goals field_simp
  all_goals rw [← sub_nonneg]
  all_goals ring_nf
  all_goals positivity

end Moladder.GoodErrors
end

/-! ## SignedGood -/
section

namespace Moladder.SignedGood
open LightCone SignedColumn GoodErrors Finset

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

theorem card_point : Fintype.card (Point F) = (Fintype.card F)^3 := by
  simp [Point,Fintype.card_prod,pow_succ,Nat.mul_assoc]

theorem column_empty (x : Fin 5 → Point F) (ξ : Fin 5 → ℤ) : column x ∅ ξ = 1 := by
  simp [column,SignedColumn.weight,div_self]

theorem column_single_raw (x : Fin 5 → Point F) (a : Fin 5) (ξ : Fin 5 → ℤ) :
    column x {a} ξ = normalized (Fintype.card F : ℝ) 1 (rawOne (F:=F) (ξ a)) := by
  let f (Y : Point F) := ∑ β : Bool, incidence (x a-Y) (orient β*ξ a)
  have hs : ∑ Y : Point F, f Y = rawOne (F:=F) (ξ a) := by
    rw [← Equiv.sum_comp (Equiv.addRight (x a)) f]
    simp [f,rawOne]
  have hw (Y : Point F) : SignedColumn.weight x {a} ξ Y = height F * (f Y : ℝ) / 2 := by
    simp only [SignedColumn.weight,Finset.prod_singleton,edge,f,Int.cast_sum,Finset.mul_sum]
  unfold column
  simp_rw [hw]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum, ← Int.cast_sum, hs, card_point]
  simp only [normalized,GoodErrors.weight,height,Nat.cast_pow,pow_one]
  ring

theorem column_pair_raw (x : Fin 5 → Point F) (a b : Fin 5) (hab : a ≠ b) (ξ : Fin 5 → ℤ) :
    column x {a,b} ξ = normalized (Fintype.card F : ℝ) 2 (rawPair (x b - x a) (ξ a) (ξ b)) := by
  let f (Y : Point F) := ∑ β : Bool, incidence (x a-Y) (orient β*ξ a) * incidence (x b-Y) (orient β*ξ b)
  have hs : ∑ Y : Point F, f Y = rawPair (x b-x a) (ξ a) (ξ b) := by
    rw [← Equiv.sum_comp (Equiv.addRight (x a)) f]
    unfold rawPair
    apply sum_congr rfl; intro Y _
    apply sum_congr rfl; intro β _
    dsimp [f]; have hh : x b-(Y+x a) = x b-x a-Y := by abel
    rw [hh]; simp
  have hw (Y : Point F) : SignedColumn.weight x {a,b} ξ Y = height F^2 * (f Y : ℝ) / 2 := by
    simp only [SignedColumn.weight,prod_insert (notMem_singleton.mpr hab),prod_singleton,
      edge,f,Int.cast_sum,Int.cast_mul,mul_sum]
    congr 1; apply sum_congr rfl; intro _ _; ring
  unfold column; simp_rw [hw]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← mul_sum,← Int.cast_sum,hs,card_point]
  simp only [normalized,GoodErrors.weight,height,Nat.cast_pow]; ring

theorem column_three_raw (x : Fin 5 → Point F) (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ξ : Fin 5 → ℤ) :
    column x {a,b,c} ξ = normalized (Fintype.card F : ℝ) 3
      (rawThree (x b-x a) (x c-x a) (ξ a) (ξ b) (ξ c)) := by
  let f (Y : Point F) := ∑ β : Bool, incidence (x a-Y) (orient β*ξ a) *
    incidence (x b-Y) (orient β*ξ b) * incidence (x c-Y) (orient β*ξ c)
  have hs : ∑ Y : Point F, f Y = rawThree (x b-x a) (x c-x a) (ξ a) (ξ b) (ξ c) := by
    rw [← Equiv.sum_comp (Equiv.addRight (x a)) f]
    unfold rawThree
    apply sum_congr rfl; intro Y _
    apply sum_congr rfl; intro β _
    dsimp [f]
    have hb : x b-(Y+x a) = x b-x a-Y := by abel
    have hc : x c-(Y+x a) = x c-x a-Y := by abel
    rw [hb,hc]; simp
  have hw (Y : Point F) : SignedColumn.weight x {a,b,c} ξ Y = height F^3*(f Y : ℝ)/2 := by
    have ha : a ∉ ({b,c}:Finset (Fin 5)) := by simp [hab,hac]
    simp only [SignedColumn.weight,prod_insert ha,prod_insert (notMem_singleton.mpr hbc),prod_singleton,
      edge,f,Int.cast_sum,Int.cast_mul,mul_sum]
    congr 1; apply sum_congr rfl; intro _ _; ring
  unfold column; simp_rw [hw]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← mul_sum,← Int.cast_sum,hs,card_point]
  simp only [normalized,GoodErrors.weight,height,Nat.cast_pow]; ring

theorem column_single (x : Fin 5 → Point F) (a : Fin 5) (ξ : Fin 5 → ℤ)
    (hξ : ξ a = 1 ∨ ξ a = -1) (hq : 5 ≤ (Fintype.card F : ℝ)) : column x {a} ξ = 1 := by
  rw [column_single_raw,raw_one_formula hξ]
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_one,normalized,GoodErrors.weight,pow_one]
  have hden : (Fintype.card F:ℝ)^2 - 1 ≠ 0 := by nlinarith
  field_simp

theorem column_pair_close (x : Fin 5 → Point F) (a b : Fin 5) (hab : a ≠ b) (ξ : Fin 5 → ℤ)
    (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (hm : quadraticChar F (-1) = 1)
    (hq : 5 ≤ (Fintype.card F : ℝ)) (ha : det (x b-x a) ≠ 0)
    (hξa : ξ a=1 ∨ ξ a = -1) (hξb : ξ b=1 ∨ ξ b = -1) :
    |column x {a,b} ξ - (if quadraticChar F (det (x b-x a)) = ξ a * ξ b then 2 else 0)|
      ≤ 6 / (Fintype.card F : ℝ) := by
  rw [column_pair_raw x _ _ hab,
    raw_pair_formula hodd h2 hm _ ha hξa hξb]
  by_cases he : quadraticChar F (det (x b-x a)) = ξ a * ξ b
  · simp only [if_pos he,Int.cast_sub,Int.cast_natCast]
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr ha) with h|h
    · rw [h,Int.cast_one]; exact (goodRatios hq).2.2
    · rw [h,Int.cast_neg,Int.cast_one,sub_neg_eq_add]; exact (goodRatios hq).2.1
  · simp only [if_neg he,Int.cast_zero,normalized,zero_mul,zero_div,sub_zero,abs_zero]
    positivity

theorem column_three_close (x : Fin 5 → Point F) (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ξ : Fin 5 → ℤ)
    (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (hm : quadraticChar F (-1) = 1)
    (hq : 5 ≤ (Fintype.card F : ℝ)) (ha : det (x b-x a) ≠ 0) (hb : det (x c-x a) ≠ 0)
    (hd : det (x b-x c) ≠ 0)
    (hgood : ∀ u, eval (x b-x a) u=0 → eval (x c-x a) u ≠ 0)
    (hξ : ∀ i, ξ i=1 ∨ ξ i = -1) :
    |column x {a,b,c} ξ -
      (if match3 (x b-x a) (x c-x a) (ξ a) (ξ b) (ξ c) then 8 else 0)|
      ≤ 24 / (Fintype.card F : ℝ) := by
  have eq : x b-x a-(x c-x a)=x b-x c := by abel
  rw [column_three_raw x _ _ _ hab hac hbc,
    raw_three_formula hodd h2 hm _ _ ha hb (by rwa [eq]) hgood (hξ a) (hξ b) (hξ c)]
  by_cases he : match3 (x b-x a) (x c-x a) (ξ a) (ξ b) (ξ c)
  · simp only [if_pos he,Int.cast_ofNat]; exact (goodRatios hq).1
  · simp only [if_neg he,Int.cast_zero,normalized,zero_mul,zero_div,sub_zero,abs_zero]
    positivity

theorem sign_factor {d r s : ℤ} (hd : d=1 ∨ d = -1) (hr : r=1 ∨ r = -1)
    (hs : s=1 ∨ s = -1) : 1+d*r*s = if d=r*s then 2 else 0 := by
  rcases hd with rfl|rfl <;> rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> decide

def bit (x : Fin 5 → Point F) (ξ : Fin 5 → ℤ) (i j : Fin 5) : ℤ :=
  quadraticChar F (det (x j-x i)) * ξ i * ξ j

def pairTerm (x : Fin 5 → Point F) (ξ : Fin 5 → ℤ) (s : Finset (Fin 5)) (i j : Fin 5) : ℤ :=
  if i ∈ s ∧ j ∈ s then 1+bit x ξ i j else 1

def idealFace (x : Fin 5 → Point F) (ξ : Fin 5 → ℤ) (s : Finset (Fin 5)) (a b c : Fin 5) : ℤ :=
  pairTerm x ξ s a b * pairTerm x ξ s a c * pairTerm x ξ s b c

theorem det_flip (A B : Point F) : det (A-B) = det (B-A) := by
  rw [← det_neg (B-A),neg_sub]

theorem triple_ideal (x : Fin 5 → Point F) (ξ : Fin 5 → ℤ) (a b c : Fin 5)
    (haa : det (x b-x a) ≠ 0) (hbb : det (x c-x a) ≠ 0) (hcc : det (x c-x b) ≠ 0)
    (hξ : ∀ i, ξ i=1 ∨ ξ i = -1) :
    idealFace x ξ {a,b,c} a b c =
      if match3 (x b-x a) (x c-x a) (ξ a) (ξ b) (ξ c) then 8 else 0 := by
  have eq : x b-x a-(x c-x a)=x b-x c := by abel
  simp only [idealFace,pairTerm,mem_insert,mem_singleton,true_or,or_true,and_self,if_true,bit,
    sign_factor (quadraticChar_dichotomy haa) (hξ a) (hξ b),
    sign_factor (quadraticChar_dichotomy hbb) (hξ a) (hξ c),
    sign_factor (quadraticChar_dichotomy hcc) (hξ b) (hξ c)]
  have hm : match3 (x b-x a) (x c-x a) (ξ a) (ξ b) (ξ c) ↔
      quadraticChar F (det (x b-x a)) = ξ a*ξ b ∧
      quadraticChar F (det (x c-x a)) = ξ a*ξ c ∧ quadraticChar F (det (x c-x b)) = ξ b*ξ c := by
    unfold match3; rw [eq,det_flip (x b) (x c)]
  split_ifs <;> simp_all

theorem good_face_close (x : Fin 5 → Point F) (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : Finset (Fin 5))
    (hsub : s ⊆ {a,b,c}) (ξ : Fin 5 → ℤ)
    (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (hm : quadraticChar F (-1) = 1)
    (hq : 5 ≤ (Fintype.card F : ℝ)) (ha : det (x b-x a) ≠ 0) (hb : det (x c-x a) ≠ 0)
    (hd : det (x c-x b) ≠ 0) (hgood : ∀ u, eval (x b-x a) u=0 → eval (x c-x a) u ≠ 0)
    (hξ : ∀ i, ξ i=1 ∨ ξ i = -1) :
    |column x s ξ - (idealFace x ξ s a b c : ℝ)| ≤ 24/(Fintype.card F : ℝ) := by
  have hk : (0:ℝ) ≤ 24/(Fintype.card F : ℝ) := by positivity
  have hab' := Ne.symm hab
  have hac' := Ne.symm hac
  have hbc' := Ne.symm hbc
  have hp (i j : Fin 5) (hij : i ≠ j) (hn : det (x j - x i) ≠ 0) :
      |column x {i,j} ξ - ((1 + bit x ξ i j : ℤ) : ℝ)| ≤ 24/(Fintype.card F:ℝ) := by
    have hc := column_pair_close x i j hij ξ hodd h2 hm hq hn (hξ i) (hξ j)
    have he : (1 + bit x ξ i j) = if quadraticChar F (det (x j-x i)) = ξ i*ξ j then 2 else 0 :=
      sign_factor (quadraticChar_dichotomy hn) (hξ i) (hξ j)
    rw [he]
    push_cast
    exact hc.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have S : s=∅ ∨ s={a} ∨ s={b} ∨ s={c} ∨ s={a,b} ∨ s={a,c} ∨ s={b,c} ∨ s={a,b,c} := by
    by_cases aa : a∈s <;> by_cases bb : b∈s <;> by_cases cc : c∈s
    · right; right; right; right; right; right; right; ext k
      have hmem (h : k∈s) : k=a ∨ k=b ∨ k=c := by simpa using hsub h
      simp only [mem_insert,mem_singleton,notMem_empty,iff_false]; aesop
    · right; right; right; right; left; ext k
      have hmem (h : k∈s) : k=a ∨ k=b ∨ k=c := by simpa using hsub h
      simp only [mem_insert,mem_singleton,notMem_empty,iff_false]; aesop
    · right; right; right; right; right; left; ext k
      have hmem (h : k∈s) : k=a ∨ k=b ∨ k=c := by simpa using hsub h
      simp only [mem_insert,mem_singleton,notMem_empty,iff_false]; aesop
    · right; left; ext k
      have hmem (h : k∈s) : k=a ∨ k=b ∨ k=c := by simpa using hsub h
      simp only [mem_insert,mem_singleton,notMem_empty,iff_false]; aesop
    · right; right; right; right; right; right; left; ext k
      have hmem (h : k∈s) : k=a ∨ k=b ∨ k=c := by simpa using hsub h
      simp only [mem_insert,mem_singleton,notMem_empty,iff_false]; aesop
    · right; right; left; ext k
      have hmem (h : k∈s) : k=a ∨ k=b ∨ k=c := by simpa using hsub h
      simp only [mem_insert,mem_singleton,notMem_empty,iff_false]; aesop
    · right; right; right; left; ext k
      have hmem (h : k∈s) : k=a ∨ k=b ∨ k=c := by simpa using hsub h
      simp only [mem_insert,mem_singleton,notMem_empty,iff_false]; aesop
    · left; ext k
      have hmem (h : k∈s) : k=a ∨ k=b ∨ k=c := by simpa using hsub h
      simp only [mem_insert,mem_singleton,notMem_empty,iff_false]; aesop
  rcases S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [column_empty,idealFace,pairTerm] using hk
  · simpa [column_single x a ξ (hξ a) hq,idealFace,pairTerm,hab,hac,hbc,hab',hac',hbc'] using hk
  · simpa [column_single x b ξ (hξ b) hq,idealFace,pairTerm,hab,hac,hbc,hab',hac',hbc'] using hk
  · simpa [column_single x c ξ (hξ c) hq,idealFace,pairTerm,hab,hac,hbc,hab',hac',hbc'] using hk
  · simpa [idealFace,pairTerm,hab,hac,hbc,hab',hac',hbc'] using hp a b hab ha
  · simpa [idealFace,pairTerm,hab,hac,hbc,hab',hac',hbc'] using hp a c hac hb
  · simpa [idealFace,pairTerm,hab,hac,hbc,hab',hac',hbc'] using hp b c hbc hd
  · rw [triple_ideal x ξ a b c ha hb hd hξ]
    push_cast
    exact column_three_close x a b c hab hac hbc ξ hodd h2 hm hq ha hb
      (by rwa [det_flip (x b) (x c)]) hgood hξ

end Moladder.SignedGood


end

/-! ## PairMixing -/
section

namespace Moladder.PairMixing
open Finset
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

theorem chi_split_linear (hodd : ringChar F ≠ 2) (r s : F) (hrs : r ≠ s) :
    (∑ x : F, quadraticChar F ((x-r)*(x-s))) = -1 := by
  let T : F ≃ F := ((Equiv.addRight (-s)).trans (Equiv.inv F)).trans
    ((Equiv.mulLeft₀ (s-r) (sub_ne_zero.mpr hrs.symm)).trans (Equiv.addLeft 1))
  have ht (x : F) : T x = 1+(s-r)*(x-s)⁻¹ := by simp [T,sub_eq_add_neg]
  have hpt (x : F) : quadraticChar F ((x-r)*(x-s)) =
      quadraticChar F (T x) - if x = s then 1 else 0 := by
    by_cases hxs : x = s
    · subst x; simp [ht]
    · have hn := sub_ne_zero.mpr hxs
      have hprod : (x-r)*(x-s) = T x * (x-s)^2 := by rw [ht]; field_simp; ring
      rw [hprod,map_mul, quadraticChar_sq_one' hn]
      simp [hxs]
  simp_rw [hpt]
  rw [sum_sub_distrib, T.sum_comp, quadraticChar_sum_zero hodd]
  simp

theorem centered_line_sum (hodd : ringChar F ≠ 2) (a b c y z : F)
    (hz : z ≠ 0) (hzc : z-c ≠ 0)
    (hroots : y^2/z ≠ a+(y-b)^2/(z-c)) :
    (∑ x : F, quadraticChar F ((x*z-y^2)*((x-a)*(z-c)-(y-b)^2))) =
      -(quadraticChar F (z*(z-c))) := by
  let r := y^2/z
  let s := a+(y-b)^2/(z-c)
  have he (x:F) : (x*z-y^2)*((x-a)*(z-c)-(y-b)^2) =
      (z*(z-c))*((x-r)*(x-s)) := by dsimp [r,s]; field_simp; ring
  simp_rw [he,map_mul (quadraticChar F) (z*(z-c)) _]
  rw [← mul_sum,chi_split_linear hodd r s hroots]
  ring

/-- The exceptional root-collision polynomial is a quadratic in y. If c=0,
its linear term is nonzero as soon as b and z are nonzero. -/
theorem coincident_roots_iff (a b c y z : F) (hz : z ≠ 0) (hzc : z-c ≠ 0) :
    y^2/z = a+(y-b)^2/(z-c) ↔
      c*y^2 - 2*b*z*y + a*z^2 + b^2*z - a*c*z = 0 := by
  field_simp
  constructor <;> intro h <;> linear_combination -h

theorem quadratic_root_bound (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (c b a : F) (hc : c ≠ 0) :
    (univ.filter (fun y : F => c*y^2+b*y+a=0)).card ≤ 2 := by
  let R := {y : F // c*y^2+b*y+a=0}
  let D := b^2-4*c*a
  let f : R → {z : F // z^2=D} := fun ⟨y,hy⟩ =>
    ⟨2*c*y+b,by dsimp [D]; linear_combination (4*c) * hy⟩
  have hfinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have e := congrArg Subtype.val h
    change 2*c*x.val+b=2*c*y.val+b at e
    exact mul_left_cancel₀ (mul_ne_zero h2 hc) (add_right_cancel e)
  have hle := Fintype.card_le_of_injective f hfinj
  have hchar := quadraticChar_card_sqrts hodd D
  rw [Set.toFinset_card] at hchar
  change (Fintype.card {z : F // z^2=D} : ℤ) = quadraticChar F D + 1 at hchar
  have hχ := quadraticChar_isQuadratic F D
  have hcount : Fintype.card {z : F // z^2=D} ≤ 2 := by
    change _ = 0 ∨ _ = 1 ∨ _ = -1 at hχ
    omega
  have hr := hle.trans hcount
  simpa only [R,Fintype.card_subtype] using hr

theorem nonzero_linear_root_bound (c b : F) (hc : c ≠ 0) :
    (univ.filter (fun y : F => c*y+b=0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have h₁ := (Finset.mem_filter.mp hx).2
  have h₂ := (Finset.mem_filter.mp hy).2
  apply mul_left_cancel₀ hc
  exact add_right_cancel (h₁.trans h₂.symm)

theorem coincident_roots_bound (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (a b c z : F) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hz : z ≠ 0) (hzc : z-c ≠ 0) :
    (univ.filter (fun y : F => y^2/z = a+(y-b)^2/(z-c))).card ≤ 2 := by
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      have ha : a ≠ 0 := by simpa using hne
      have hn (y : F) : y^2/z ≠ a+(y-0)^2/(z-0) := by
        simp only [sub_zero]; intro h; apply ha; linear_combination -h
      simp [hn,ha]
    · have hh (y : F) : (y^2/z = a+(y-b)^2/(z-0)) ↔
          (-2*b*z)*y + (a*z^2+b^2*z) = 0 := by
        rw [coincident_roots_iff _ _ _ _ _ hz hzc]; ring_nf
      simp_rw [hh]
      have hcoef : (-2:F)*b*z ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hb) hz
      exact (nonzero_linear_root_bound _ _ hcoef).trans (by decide)
  · have hh (y : F) : (y^2/z = a+(y-b)^2/(z-c)) ↔
        c*y^2 + (-2*b*z)*y + (a*z^2+b^2*z-a*c*z) = 0 := by
      rw [coincident_roots_iff _ _ _ _ _ hz hzc]; ring_nf
    simp_rw [hh]
    exact quadratic_root_bound hodd h2 _ _ _ hc

theorem abs_chi_le_one (x : F) : |quadraticChar F x| ≤ 1 := by
  rcases quadraticChar_isQuadratic F x with e | e | e <;> rw [e] <;> decide

theorem sum_abs_le_uniform {I : Type*} [Fintype I] (g : I → ℤ) (b : ℤ)
    (hg : ∀ i, |g i| ≤ b) : |∑ i, g i| ≤ Fintype.card I * b := by
  calc
    _ ≤ ∑ i, |g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, b := sum_le_sum (fun i _ => hg i)
    _ = _ := by simp

theorem split_abs {I : Type*} [Fintype I] [DecidableEq I] (g : I → ℤ) (bad : Finset I)
    (a b : ℤ) (ha : 0 ≤ a) (hg : ∀ i, |g i| ≤ b)
    (hgood : ∀ i ∉ bad, |g i| ≤ a) :
    |∑ i, g i| ≤ Fintype.card I * a + (bad.card : ℤ)*b := by
  calc
    _ ≤ ∑ i, |g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (a + if i ∈ bad then b else 0) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ bad
      · simp only [hi,if_true]; linarith [hg i]
      · simpa [hi] using hgood i hi
    _ = _ := by simp [sum_add_distrib]

def charLine (a b c y z : F) : ℤ :=
  ∑ x : F, quadraticChar F ((x*z-y^2)*((x-a)*(z-c)-(y-b)^2))

theorem charLine_bound (a b c y z : F) : |charLine a b c y z| ≤ Fintype.card F := by
  simpa [charLine] using sum_abs_le_uniform (fun x : F =>
    quadraticChar F ((x*z-y^2)*((x-a)*(z-c)-(y-b)^2))) 1 (fun _ => abs_chi_le_one _)

theorem shifted_cone_correlation (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (a b c : F) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    |∑ z : F, ∑ y : F, charLine a b c y z| ≤ 5*(Fintype.card F : ℤ)^2 := by
  let q := (Fintype.card F : ℤ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hbad (z : F) : |∑ y : F, charLine a b c y z| ≤ q^2 := by
    simpa [q,pow_two] using sum_abs_le_uniform (fun y => charLine a b c y z) q
      (fun y => charLine_bound a b c y z)
  have hgood (z : F) (hz : z ∉ ({0,c} : Finset F)) :
      |∑ y : F, charLine a b c y z| ≤ 3*q := by
    have hz0 : z ≠ 0 := fun hh => hz (by simp [hh])
    have hzc : z-c ≠ 0 := sub_ne_zero.mpr (fun hh => hz (by simp [hh]))
    let bad := univ.filter fun y : F => y^2/z=a+(y-b)^2/(z-c)
    have hcard : (bad.card : ℤ) ≤ 2 := by
      exact_mod_cast coincident_roots_bound hodd h2 a b c z hne hz0 hzc
    have hrow := split_abs (fun y => charLine a b c y z) bad 1 q (by decide)
      (fun y => charLine_bound a b c y z) (by
        intro y hy
        have hroots : y^2/z ≠ a+(y-b)^2/(z-c) := fun h => hy (by simp [bad,h])
        rw [charLine, centered_line_sum hodd _ _ _ _ _ hz0 hzc hroots, abs_neg]
        exact abs_chi_le_one _)
    change |∑ y, charLine a b c y z| ≤ q*1 + (bad.card : ℤ)*q at hrow
    nlinarith [mul_le_mul_of_nonneg_right hcard hq]
  have hcard : (({0,c} : Finset F).card : ℤ) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have htotal := split_abs (fun z => ∑ y : F, charLine a b c y z) {0,c} (3*q)
    (q^2) (by positivity) hbad hgood
  change _ ≤ q*(3*q) + (({0,c} : Finset F).card : ℤ)*q^2 at htotal
  change _ ≤ 5*q^2
  nlinarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg q)]

abbrev Point (F : Type*) := F × F × F
def det (P : Point F) : F := P.2.2 * P.1 - P.2.1^2
def coneSign (P Q : Point F) : ℤ := quadraticChar F (det (Q-P))

theorem pt_corr (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0)
    (P Q : Point F) (hne : P ≠ Q) :
    |∑ y : Point F, coneSign P y * coneSign Q y| ≤ 5*(Fintype.card F : ℤ)^2 := by
  let D := Q-P
  have hn : D.2.2 ≠ 0 ∨ D.2.1 ≠ 0 ∨ D.1 ≠ 0 := by
    by_contra! h
    apply hne
    exact Prod.ext (sub_eq_zero.mp h.2.2).symm
      (Prod.ext (sub_eq_zero.mp h.2.1).symm (sub_eq_zero.mp h.1).symm)
  have sh := shifted_cone_correlation hodd h2 D.2.2 D.2.1 D.1 hn
  have hsum : (∑ y : Point F, coneSign P y * coneSign Q y) =
      ∑ z : F, ∑ y : F, charLine D.2.2 D.2.1 D.1 y z := by
    let e : Point F ≃ Point F := Equiv.addRight P
    rw [← e.sum_comp (fun y => coneSign P y * coneSign Q y)]
    simp only [Fintype.sum_prod_type, charLine]
    apply sum_congr rfl; intro z _
    apply sum_congr rfl; intro y _
    apply sum_congr rfl; intro x _
    rw [coneSign,coneSign,← map_mul]
    congr 1; dsimp [D,e,det]; ring
  rw [hsum]; exact sh

theorem cut_square_bound {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → I → ℤ) (f g : I → ℤ) (r : ℤ)
    (hr : 0 ≤ r) (hK : ∀ x y, |K x y| ≤ 1)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1)
    (hc : ∀ x x', x ≠ x' → |∑ y, K x y * K x' y| ≤ r) :
    (∑ y, (∑ x, f x * K x y) * g y)^2 ≤
       (Fintype.card I : ℤ)^3 * (r + 1) := by
  let n := (Fintype.card I : ℤ)
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have prod1 {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul ha hb (abs_nonneg b) (by decide)
  have diag (x : I) : |∑ y, K x y * K x y| ≤ n := by
    simpa using sum_abs_le_uniform (fun y => K x y * K x y) 1 (fun y => prod1 (hK _ _) (hK _ _))
  have corr (x z : I) : |f x * f z * ∑ y, K x y * K z y| ≤
      r + (if x=z then n else 0) := by
    have hh := prod1 (hf x) (hf z)
    rw [abs_mul]
    have hle := mul_le_mul_of_nonneg_right hh (abs_nonneg (∑ y, K x y * K z y))
    rw [one_mul] at hle
    by_cases he : x=z
    · subst z; rw [if_pos rfl]; exact hle.trans ((diag x).trans (le_add_of_nonneg_left hr))
    · rw [if_neg he,add_zero]; exact hle.trans (hc _ _ he)
  have expand : (∑ y, (∑ x, f x * K x y)^2) =
      ∑ x, ∑ z, f x * f z * ∑ y, K x y * K z y := by
    simp_rw [pow_two, sum_mul, mul_sum]
    calc
      _ = ∑ x, ∑ y, ∑ z, f x * K x y * (f z * K z y) := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl; intro x _; rw [sum_comm]
        apply sum_congr rfl; intro z _
        apply sum_congr rfl; intro y _; ring
  have hs : ∑ y, (∑ x, f x * K x y)^2 ≤ n^2*(r+1) := by
    rw [expand]
    calc
      _ ≤ ∑ x : I, ∑ z : I, (r + (if x=z then n else 0)) := by
        apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
        exact (le_abs_self _).trans (corr x z)
      _ = _ := by simp [sum_add_distrib,n]; ring
  have hgs : ∑ y, (g y)^2 ≤ n := by
    calc
      _ ≤ ∑ _y : I, (1:ℤ) := by
        apply sum_le_sum; intro y _
        rw [pow_two]; exact (le_abs_self _).trans (prod1 (hg _) (hg _))
      _ = _ := by simp [n]
  have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun y => ∑ x, f x * K x y) g
  calc
    _ ≤ _ := hCS
    _ ≤ (n^2*(r+1))*n := mul_le_mul hs hgs
      (sum_nonneg (fun y _ => sq_nonneg _)) (by positivity)
    _ = _ := by dsimp [n]; ring

end Moladder.PairMixing



end

/-! ## SmallGraph -/
section

namespace Moladder.SmallGraph
open Finset
abbrev Edge := {p : Fin 5 × Fin 5 // p.1 < p.2}

def touches (e : Edge) (i : Fin 5) := e.val.1=i ∨ e.val.2=i
instance (e:Edge) (i:Fin 5) : Decidable (touches e i) := inferInstanceAs (Decidable (_∨_))

theorem distinct_touch {e d : Edge} (hne : d ≠ e) (h : touches d e.val.1) :
    ¬touches d e.val.2 := by
  intro hj
  obtain ⟨⟨a,b⟩,hab⟩ := e
  obtain ⟨⟨i,j⟩,hij⟩ := d
  change i=a ∨ j=a at h; change i=b ∨ j=b at hj
  change a<b at hab; change i<j at hij
  rcases h with h|h <;> rcases hj with g|g
  · omega
  · exact hne (Subtype.ext (Prod.ext h g))
  · omega
  · omega

variable {G : Type*} [AddCommGroup G]

def offset (e : Edge) (x y : G) (i : Fin 5) : G :=
  if i=e.val.1 then x else if i=e.val.2 then y else 0

def localTerm (K : G → G → ℤ) (v : Fin 5 → G) (d : Edge) : ℤ := K (v d.val.1) (v d.val.2)

def mono (K : G → G → ℤ) (S : Finset Edge) (v : Fin 5 → G) : ℤ := ∏ d ∈ S, localTerm K v d

theorem factor_shift (K : G → G → ℤ) (S : Finset Edge) (v : Fin 5 → G)
    (e : Edge) (he : e ∈ S) (hK : ∀ a b, |K a b| ≤ 1) :
    ∃ f g : G → ℤ, (∀ x, |f x| ≤ 1) ∧ (∀ y, |g y| ≤ 1) ∧
      ∀ x y, mono K S (v + offset e x y) =
        K (v e.val.1+x) (v e.val.2+y) * f x * g y := by
  let L := (S.erase e).filter (fun d => touches d e.val.1)
  let R := (S.erase e).filter (fun d => ¬touches d e.val.1)
  let f (x:G) := mono K L (v+offset e x 0)
  let g (y:G) := mono K R (v+offset e 0 y)
  have hprod (s : Finset Edge) (w : Fin 5 → G) : |mono K s w| ≤ 1 := by
    unfold mono; rw [Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun d _ => hK _ _)
  refine ⟨f,g,fun _ => hprod _ _,fun _ => hprod _ _,?_⟩
  intro x y
  have hleft : mono K L (v+offset e x y) = f x := by
    apply prod_congr rfl
    intro d hd
    have hmem := mem_filter.mp hd
    have hn := distinct_touch (mem_erase.mp hmem.1).1 hmem.2
    have hn₁ : d.val.1 ≠ e.val.2 := fun h => hn (Or.inl h)
    have hn₂ : d.val.2 ≠ e.val.2 := fun h => hn (Or.inr h)
    simp [localTerm,offset,hn₁,hn₂]
  have hright : mono K R (v+offset e x y) = g y := by
    apply prod_congr rfl
    intro d hd
    have hn := (mem_filter.mp hd).2
    have hn₁ : d.val.1 ≠ e.val.1 := fun h => hn (Or.inl h)
    have hn₂ : d.val.2 ≠ e.val.1 := fun h => hn (Or.inr h)
    simp [localTerm,offset,hn₁,hn₂]
  have hfactor := prod_filter_mul_prod_filter_not (S.erase e) (fun d => touches d e.val.1)
    (localTerm K (v+offset e x y))
  change mono K L _ * mono K R _ = _ at hfactor
  rw [hleft,hright] at hfactor
  have hsep : e.val.2 ≠ e.val.1 := ne_of_gt e.property
  unfold mono
  rw [← mul_prod_erase _ _ he, ← hfactor]
  simp [localTerm,offset,hsep,mul_assoc]

variable [Fintype G]
theorem aggregate_cuts (K : G → G → ℤ) (S : Finset Edge) (hS : S.Nonempty)
    (hK : ∀ x y, |K x y| ≤ 1) (b : ℤ) (hb : 0 ≤ b)
    (hcut : ∀ a c : G, ∀ f g : G → ℤ, (∀ x, |f x| ≤ 1) → (∀ y, |g y| ≤ 1) →
      |∑ x, ∑ y, K (a+x) (c+y) * f x * g y| ≤ b) :
    (Fintype.card G : ℤ)^2 * |∑ v : Fin 5 → G, mono K S v| ≤
      (Fintype.card G : ℤ)^5 * b := by
  obtain ⟨e,he⟩ := hS
  have per (v : Fin 5 → G) :
      |∑ x : G, ∑ y : G, mono K S (v+offset e x y)| ≤ b := by
    obtain ⟨f,g,hf,hg,fac⟩ := factor_shift K S v e he hK
    simp_rw [fac]; exact hcut _ _ _ _ hf hg
  have total := Moladder.PairMixing.sum_abs_le_uniform
    (fun v : Fin 5 → G => ∑ x : G, ∑ y : G, mono K S (v+offset e x y)) b per
  have identity (x y : G) : (∑ v : Fin 5 → G, mono K S (v+offset e x y)) = ∑ v, mono K S v :=
    Equiv.sum_comp (Equiv.addRight (offset e x y)) (mono K S)
  have eq : (∑ v : Fin 5 → G, ∑ x : G, ∑ y : G, mono K S (v+offset e x y)) =
      (Fintype.card G : ℤ)^2 * ∑ v, mono K S v := by
    rw [sum_comm]; simp_rw [sum_comm (f:=fun v (y:G) => mono K S (v+offset e _ y))]
    simp_rw [identity]
    simp; ring
  rw [eq,abs_mul,abs_of_nonneg (sq_nonneg _)] at total
  simpa [Fintype.card_fun] using total

end Moladder.SmallGraph
end

/-! ## ConeCut -/
section

namespace Moladder.ConeCut
open Finset PairMixing SmallGraph

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

def filled (P Q : Point F) : ℤ := if det (Q-P)=0 then 1 else coneSign P Q

theorem filled_unit (P Q : Point F) : filled P Q = 1 ∨ filled P Q = -1 := by
  unfold filled
  split_ifs with h
  · exact Or.inl rfl
  · exact quadraticChar_dichotomy h

theorem filled_symm (P Q : Point F) : filled P Q = filled Q P := by
  have h : det (Q-P)=det (P-Q) := by simp [det]; ring
  simp [filled,coneSign,h]

theorem zero_mass (P : Point F) :
    (∑ Q : Point F, if det (Q-P)=0 then (1:ℤ) else 0) = (Fintype.card F : ℤ)^2 := by
  let f (Q : Point F) : ℤ := if det (Q-P)=0 then 1 else 0
  change ∑ Q, f Q = _
  rw [← Equiv.sum_comp (Equiv.addRight P) f]
  have he (Q : Point F) : f ((Equiv.addRight P) Q) =
      if LightCone.det Q=0 then 1 else 0 := by
    have hd : det (((Equiv.addRight P) Q)-P)=LightCone.det Q := by
      change det (Q+P-P)=LightCone.det Q
      rw [add_sub_cancel_right]
      unfold det LightCone.det; ring
    change (if det (((Equiv.addRight P) Q)-P)=0 then (1:ℤ) else 0) = _
    rw [hd]
  simp_rw [he]
  have hc := Moladder.GoodCount.all_cone_card (F:=F)
  change (Fintype.card {Q : Point F // LightCone.det Q=0}) = _ at hc
  rw [Fintype.card_subtype] at hc
  simp [hc]

theorem raw_cut (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (t : ℤ)
    (ht : 1 ≤ t) (hq : (Fintype.card F : ℤ)=t^2)
    (f g : Point F → ℤ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |∑ x : Point F, ∑ y : Point F, coneSign x y * f x * g y| ≤ 3*t^11 := by
  have hh := cut_square_bound (coneSign (F:=F)) f g (5*(Fintype.card F : ℤ)^2)
    (by positivity) (fun x y => abs_chi_le_one _) hf hg (pt_corr hodd h2)
  have he : (∑ y : Point F, (∑ x : Point F, f x * coneSign x y) * g y) =
      ∑ x, ∑ y, coneSign x y * f x * g y := by
    simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro _ _
    apply sum_congr rfl; intro _ _; ring
  rw [he] at hh
  have hc : Fintype.card (Point F) = (Fintype.card F)^3 := by simp [Point,Fintype.card_prod]; ring
  rw [hc,Nat.cast_pow,hq] at hh
  have ht1 : (1:ℤ) ≤ t^4 := one_le_pow₀ ht
  have p16 : 0 ≤ t^18 := by positivity
  have hdiff : 0 ≤ t^18*(4*t^4-1) := mul_nonneg p16 (by omega)
  have hsquare : (∑ x : Point F, ∑ y : Point F, coneSign x y * f x * g y)^2 ≤ (3*t^11)^2 := by
    apply hh.trans; nlinarith only [hdiff]
  rwa [← sq_abs (∑ x : Point F, ∑ y : Point F, coneSign x y*f x*g y),
    sq_le_sq₀ (abs_nonneg _) (by positivity)] at hsquare

theorem filled_cut (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (t : ℤ)
    (ht : 1 ≤ t) (hq : (Fintype.card F : ℤ)=t^2)
    (f g : Point F → ℤ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |∑ x : Point F, ∑ y : Point F, filled x y * f x * g y| ≤ 4*t^11 := by
  let D (x y : Point F) : ℤ := if det (y-x)=0 then f x*g y else 0
  have hs (x y : Point F) : filled x y * f x*g y =
      coneSign x y*f x*g y + D x y := by
    by_cases hh : det (y-x)=0 <;> simp [filled,coneSign,D,hh]
  have bd (x y : Point F) : |D x y| ≤ if det (y-x)=0 then (1:ℤ) else 0 := by
    by_cases hh : det (y-x)=0
    · dsimp only [D]; rw [if_pos hh,if_pos hh,abs_mul]
      simpa using mul_le_mul (hf x) (hg y) (abs_nonneg _) (by decide)
    · simp [D,hh]
  have hr (x : Point F) : |∑ y, D x y| ≤ (Fintype.card F : ℤ)^2 := by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => bd x y).trans_eq (zero_mass x))
  have hb := sum_abs_le_uniform (fun x : Point F => ∑ y, D x y) _ hr
  have hc : Fintype.card (Point F) = (Fintype.card F)^3 := by simp [Point,Fintype.card_prod]; ring
  rw [hc,Nat.cast_pow,hq] at hb
  simp_rw [hs,sum_add_distrib]
  apply (abs_add_le _ _).trans
  have hraw := raw_cut hodd h2 t ht hq f g hf hg
  have hp : 0 ≤ t^10 *(t-1) := mul_nonneg (by positivity) (by omega)
  nlinarith only [hraw,hb,hp]

theorem translated_cut (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (t : ℤ)
    (ht : 1 ≤ t) (hq : (Fintype.card F : ℤ)=t^2)
    (a c : Point F) (f g : Point F → ℤ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |∑ x : Point F, ∑ y : Point F, filled (a+x) (c+y)*f x*g y| ≤ 4*t^11 := by
  have h := filled_cut hodd h2 t ht hq (fun x => f (x-a)) (fun y => g (y-c))
    (fun x => hf _) (fun y => hg _)
  have hr (x : Point F) : (∑ y, filled x y*f (x-a)*g (y-c)) =
      ∑ y, filled x (c+y)*f (x-a)*g y := by
    rw [← Equiv.sum_comp (Equiv.addLeft c) (fun y => filled x y*f (x-a)*g (y-c))]
    simp
  simp_rw [hr] at h
  rw [← Equiv.sum_comp (Equiv.addLeft a) (fun x : Point F => ∑ y, filled x (c+y)*f (x-a)*g y)] at h
  simpa using h

theorem simple_moment (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (t : ℤ)
    (ht : 1 ≤ t) (hq : (Fintype.card F : ℤ)=t^2) (S : Finset Edge) (hS : S.Nonempty) :
    |∑ v : Fin 5 → Point F, mono filled S v| ≤ 4*t^29 := by
  have hunit (x y : Point F) : |filled x y| ≤ 1 := by
    rcases filled_unit x y with h|h <;> rw [h] <;> decide
  have hh := aggregate_cuts (filled (F:=F)) S hS hunit (4*t^11) (by positivity)
    (translated_cut hodd h2 t ht hq)
  have hc : Fintype.card (Point F) = (Fintype.card F)^3 := by simp [Point,Fintype.card_prod]; ring
  rw [hc,Nat.cast_pow,hq] at hh
  have hpos : 0 < ((t^2)^3)^2 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ _ := hh
    _ = _ := by ring

end Moladder.ConeCut
end

/-! ## FaceParity -/
section
namespace Moladder.FaceParity
open SmallGraph Finset
abbrev J := Fin 5
def lowEdge (i j : J) (h : i ≠ j) : Edge :=
  if k : i < j then ⟨(i,j),k⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt k) (Ne.symm h)⟩
def indexEdge (u : Bool × J) : Edge :=
  lowEdge u.2 (u.2 + (if u.1 then 2 else 1))
    (by revert u; decide)
noncomputable def indexEquiv : (Bool × J) ≃ Edge := Equiv.ofBijective indexEdge (by
  constructor
  · exact (by decide : ∀ x y, indexEdge x = indexEdge y → x = y)
  · exact (by decide : ∀ e, ∃ u, indexEdge u = e))

theorem edgeCount : Fintype.card Edge = 10 := by decide

def faceTotal {G : Type*} (K : G → G → ℤ) (A B C : J → ℤ) (v : J → G) :=
  ∏ j, ((1 + A j * K (v j) (v (j+1))) * (1 + B j * K (v j) (v (j+2))) *
     (1 + C j * K (v (j+1)) (v (j+2))))
def faceConstant (A C : J → ℤ) := ∏ j, (1 + A j * C (j-1))

private noncomputable def E0 (A C : J → ℤ) (e : Edge) : ℤ :=
  if (indexEquiv.symm e).1 then 1 else 1 + A (indexEquiv.symm e).2 * C ((indexEquiv.symm e).2-1)
private noncomputable def E1 (A B C : J → ℤ) (e : Edge) : ℤ :=
  if (indexEquiv.symm e).1 then B (indexEquiv.symm e).2
  else A (indexEquiv.symm e).2 + C ((indexEquiv.symm e).2-1)

private theorem prod_split {Y : Type*} [CommMonoid Y] (f : Edge → Y) :
   (∏ e, f e) = (∏ j, f (indexEdge (false,j))) * (∏ j, f (indexEdge (true,j))) := by
  rw [←Equiv.prod_comp indexEquiv f,Fintype.prod_prod_type,Fintype.prod_bool]
  exact mul_comm _ _

private theorem eqKernel {G : Type*} [AddCommGroup G] (K : G → G → ℤ) (sym : ∀ a b, K a b = K b a)
    (v : J → G) (i j : J) (h : i ≠ j) : localTerm K v (lowEdge i j h) = K (v i) (v j) := by
  unfold lowEdge; split <;> first | rfl | exact sym _ _

private theorem const_prod (A C : J → ℤ) : (∏ e, E0 A C e) = faceConstant A C := by
  rw [prod_split]; simp [E0,←show ⇑indexEquiv = indexEdge from rfl,faceConstant]

private theorem grouped {G : Type*} [AddCommGroup G] (K : G → G → ℤ) (sym : ∀ a b,K a b = K b a)
    (unit : ∀ a b, K a b ^ 2 = 1) (A B C : J → ℤ) (v : J → G) :
    faceTotal K A B C v = ∏ e, (E1 A B C e * localTerm K v e + E0 A C e) := by
  have kl (i:J) (t:Bool) : localTerm K v (indexEquiv (t,i)) = K (v i) (v (i + if t then 2 else 1)) :=
    eqKernel K sym v _ _ (by decide +revert)
  rw [prod_split]
  simp only [←show ⇑indexEquiv = indexEdge from rfl,E0,E1,Equiv.symm_apply_apply,kl,
    Bool.false_eq_true,if_false,if_true]
  let c (j:J) := 1+C (j-1) * K (v j) (v (j+1))
  have shift : (∏ j, (1+C j*K (v (j+1)) (v (j+2)))) = ∏ j,c j := by
    rw [←Equiv.prod_comp (Equiv.addRight (1:J)) c]
    apply prod_congr rfl; intro j _
    have hh : j+1+1=j+2 := by decide +revert
    simp [c,hh]
  have sep (i:J) : (A i + C (i-1)) * K (v i) (v (i+1)) + (1+A i*C (i-1)) =
      (1+A i*K (v i) (v (i+1))) * c i := by
    dsimp [c]; linear_combination -A i*C (i-1)*(unit (v i) (v (i+1)))
  unfold faceTotal
  simp only [sep,prod_mul_distrib,shift]
  simp_rw [add_comm (B _ * _ : ℤ) 1]
  ac_rfl

private theorem coefficient_bound (A B C : J → ℤ) (ha : ∀ j, |A j| ≤ 1)
    (hb : ∀ j, |B j| ≤ 1) (hc : ∀ j, |C j| ≤ 1) (e : Edge) :
    |E0 A C e| ≤ 2 ∧ |E1 A B C e| ≤ 2 := by
  unfold E0 E1; split
  · exact ⟨by norm_num, (hb _).trans (by norm_num)⟩
  · constructor
    · apply (abs_add_le ..).trans
      rw [abs_one,abs_mul]
      have := mul_le_mul (ha (indexEquiv.symm e).2) (hc ((indexEquiv.symm e).2-1)) (abs_nonneg _) (by norm_num)
      linarith
    · exact (abs_add_le ..).trans (add_le_add (ha _) (hc _))

/-- The constant coefficient is the product of the five surviving square parities. -/
theorem parity_bias {G : Type*} [AddCommGroup G] [Fintype G]
    (K : G → G → ℤ) (sym : ∀ a b, K a b = K b a) (unit : ∀ a b, K a b^2=1)
    (A B C : J → ℤ) (ha : ∀ j, |A j| ≤ 1) (hb : ∀ j, |B j| ≤ 1)
    (hc : ∀ j, |C j| ≤ 1) (E : ℤ) (hE : 0 ≤ E)
    (mix : ∀ T : Finset Edge, T.Nonempty → |∑ v : J → G, mono K T v| ≤ E) :
    |(∑ v : J → G, faceTotal K A B C v) - (Fintype.card (J → G):ℤ) * faceConstant A C| ≤
       1048576 * E := by
  classical
  let coeff (t : Finset Edge) := (∏ e ∈ t, E1 A B C e) * (∏ e ∈ tᶜ, E0 A C e)
  have expand (v : J → G) : faceTotal K A B C v = ∑ t : Finset Edge, coeff t * mono K t v := by
    rw [grouped K sym unit,Fintype.prod_add]; apply sum_congr rfl; intro t _
    simp only [coeff,mono,prod_mul_distrib]; ring
  have total : (∑ v : J → G, faceTotal K A B C v) = ∑ t : Finset Edge, coeff t * ∑ v : J → G, mono K t v := by
    simp_rw [expand]; rw [sum_comm]; simp only [mul_sum]
  let term (s : Finset Edge) := coeff s * ∑ v : J → G, mono K s v
  have first : term ∅ = (Fintype.card (J → G):ℤ)*faceConstant A C := by simp [term,coeff,mono,const_prod,mul_comm]
  let rest := (univ : Finset (Finset Edge)).erase ∅
  have eq : (∑ v : J → G, faceTotal K A B C v) - (Fintype.card (J → G):ℤ)*faceConstant A C =
     ∑ t ∈ rest, term t := by
    rw [total,←first,sub_eq_iff_eq_add']
    exact (Finset.add_sum_erase _ term (mem_univ ∅)).symm
  have prodBd (s : Finset Edge) (w : Edge → ℤ) (h : ∀ e, |w e| ≤ 2) :
      |∏ e ∈ s, w e| ≤ 2^s.card := by
    rw [Finset.abs_prod,←prod_const]; exact prod_le_prod (fun _ _ => abs_nonneg _) (fun e _ => h e)
  have cBound (s : Finset Edge) : |coeff s| ≤ 1024 := by
    dsimp only [coeff]; rw [abs_mul]
    have h := mul_le_mul (prodBd s _ fun e => (coefficient_bound A B C ha hb hc e).2)
      (prodBd sᶜ _ fun e => (coefficient_bound A B C ha hb hc e).1) (abs_nonneg _) (by positivity)
    rw [←pow_add,add_comm s.card,card_compl_add_card,edgeCount] at h
    exact h
  rw [eq]
  calc
    _ ≤ ∑ t ∈ rest, |term t| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _t ∈ rest, 1024*E := by
      apply sum_le_sum; intro t ht; dsimp only [term]; rw [abs_mul]
      exact mul_le_mul (cBound _) (mix t (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)) (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      have h : rest.card ≤ 1024 := by
        apply (card_le_univ rest).trans
        rw [Fintype.card_finset, edgeCount]; norm_num
      simp only [sum_const,nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right (show (rest.card:ℤ) ≤ 1024 by exact_mod_cast h) (mul_nonneg (by norm_num : (0:ℤ) ≤ 1024) hE)).trans_eq (by ring)
end Moladder.FaceParity
end

/-! ## Coordinate -/
section

namespace Moladder.Coordinate
open Finset LightCone FaceParity SignedColumn MO510001.FiveCycle

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def pairCoeff (s : Finset I) (ξ : I → ℤ) (a b : I) : ℤ :=
  if a∈s ∧ b∈s then ξ a * ξ b else 0

def A (s : I → Finset I) (ξ : I → I → ℤ) (j : I) : ℤ := pairCoeff (s j) (ξ j) j (j+1)
def B (s : I → Finset I) (ξ : I → I → ℤ) (j : I) : ℤ := pairCoeff (s j) (ξ j) j (j+2)
def C (s : I → Finset I) (ξ : I → I → ℤ) (j : I) : ℤ := pairCoeff (s j) (ξ j) (j+1) (j+2)

private theorem pairCoeff_bd (s : Finset I) (ξ : I → ℤ) (hξ : ∀i, ξ i=1 ∨ ξ i= -1) (a b : I) :
    |pairCoeff s ξ a b| ≤ 1 := by
  unfold pairCoeff; split
  · rcases hξ a with h|h <;> rcases hξ b with g|g <;> rw [h,g] <;> decide
  · decide

def filledFace (x : I → Point F) (s : I → Finset I) (ξ : I → I → ℤ) (j : I) : ℤ :=
  ((1+A s ξ j*ConeCut.filled (x j) (x (j+1)))*
   (1+B s ξ j*ConeCut.filled (x j) (x (j+2)))*
   (1+C s ξ j*ConeCut.filled (x (j+1)) (x (j+2))))

private theorem filledFace_bd (x : I → Point F) (s : I → Finset I) (ξ : I → I → ℤ)
    (hξ : ∀j i, ξ j i=1 ∨ ξ j i= -1) (j : I) : |(filledFace x s ξ j : ℝ)| ≤ 8 := by
  have hb (a b : I) : |1+pairCoeff (s j) (ξ j) a b * ConeCut.filled (x a) (x b)| ≤ 2 := by
    have h := pairCoeff_bd (s j) (ξ j) (hξ j) a b
    rcases ConeCut.filled_unit (x a) (x b) with hs|hs <;> rw [hs] <;> simp_all [abs_le] <;> omega
  have h12 := mul_le_mul (hb j (j+1)) (hb j (j+2)) (abs_nonneg _) (by norm_num)
  have h123 := mul_le_mul h12 (hb (j+1) (j+2)) (abs_nonneg _) (by norm_num)
  simp only [filledFace,A,B,C,Int.cast_mul,abs_mul,←Int.cast_abs]
  exact_mod_cast h123

private theorem good_pair (x : I → Point F) (s : Finset I) (ξ : I → ℤ) (a b : I)
    (hd : LightCone.det (x b-x a) ≠ 0) :
    1 + pairCoeff s ξ a b * ConeCut.filled (x a) (x b) = SignedGood.pairTerm x ξ s a b := by
  have hdet : PairMixing.det (x b-x a) = LightCone.det (x b-x a) := by
    simp [PairMixing.det,LightCone.det,mul_comm]
  rw [ConeCut.filled,hdet,if_neg hd,PairMixing.coneSign,hdet]
  unfold pairCoeff SignedGood.pairTerm SignedGood.bit
  split <;> ring

private theorem good_filled_close (x : I → Point F) (hx : ¬Bad x)
    (s : I → Finset I) (hs : ∀j,s j ⊆ triple j) (ξ : I → I → ℤ)
    (hξ : ∀j i, ξ j i=1 ∨ ξ j i= -1)
    (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (hm : quadraticChar F (-1)=1)
    (hq : 5 ≤ (Fintype.card F:ℝ)) (j : I) :
    |column x (s j) (ξ j) - (filledFace x s ξ j:ℝ)| ≤ 24/(Fintype.card F:ℝ) := by
  have ht : j≠j+1 ∧ j≠j+2 ∧ j+1≠j+2 := (by decide +kernel :
    ∀i : I, i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) j
  have hn (i k : I) (h : i≠k) : LightCone.det (x k-x i) ≠ 0 :=
    fun he => hx (Or.inl ⟨i,k,h,he⟩)
  have hu (u : Option F) (h : eval (x (j+1)-x j) u=0) : eval (x (j+2)-x j) u≠0 := by
    intro g
    apply hx
    right
    refine ⟨j,u,?_,?_⟩
    · change eval (x (1+j)-x (0+j)) u = 0
      rw [zero_add,add_comm (1:I) j]; exact h
    · change eval (x (2+j)-x (0+j)) u = 0
      rw [zero_add,add_comm (2:I) j]; exact g
  have hfg : filledFace x s ξ j = SignedGood.idealFace x (ξ j) (s j) j (j+1) (j+2) := by
    simp only [filledFace,A,B,C,SignedGood.idealFace,good_pair x _ _ _ _ (hn _ _ ht.1),
      good_pair x _ _ _ _ (hn _ _ ht.2.1),good_pair x _ _ _ _ (hn _ _ ht.2.2)]
  rw [hfg]
  exact SignedGood.good_face_close x j (j+1) (j+2) ht.1 ht.2.1 ht.2.2 (s j) (hs j) (ξ j)
    hodd h2 hm hq (hn _ _ ht.1) (hn _ _ ht.2.1) (hn _ _ ht.2.2) hu (hξ j)

theorem mean_filled_error (s : I → Finset I) (hs : ∀j,s j ⊆ triple j) (ξ : I → I → ℤ)
    (hξ : ∀j i, ξ j i=1 ∨ ξ j i= -1)
    (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (hm : quadraticChar F (-1)=1)
    (hq : 5 ≤ (Fintype.card F:ℝ)) :
    |mean (F:=F) (fun x => score x s ξ) -
      mean (F:=F) (fun x => (faceTotal ConeCut.filled (A s ξ) (B s ξ) (C s ξ) x:ℝ))| ≤
      101000000000000/(Fintype.card F:ℝ) := by
  have h := mean_approx s hs ξ h2 hq (fun x j => (filledFace x s ξ j:ℝ))
    (fun x j => filledFace_bd x s ξ hξ j) (fun x hx j => good_filled_close x hx s hs ξ hξ hodd h2 hm hq j)
  simpa only [FaceParity.faceTotal,Int.cast_prod,filledFace,A,B,C] using h

/-- Normalized point-and-column integral of any signed submask of the cyclic ladder. -/
theorem coordinate_error (s : I → Finset I) (hs : ∀j,s j ⊆ triple j) (ξ : I → I → ℤ)
    (hξ : ∀j i, ξ j i=1 ∨ ξ j i= -1)
    (hodd : ringChar F ≠ 2) (h2 : (2:F) ≠ 0) (hm : quadraticChar F (-1)=1)
    (hq5 : 5 ≤ (Fintype.card F:ℝ)) (t : ℤ) (ht : 1≤t) (hq : (Fintype.card F:ℤ)=t^2) :
    |mean (F:=F) (fun x => score x s ξ) - (faceConstant (A s ξ) (C s ξ):ℝ)| ≤
      1000000000000000/(t:ℝ) := by
  let a := A s ξ
  let b := B s ξ
  let c := C s ξ
  let K : Point F → Point F → ℤ := ConeCut.filled
  have hsquare (P Q : Point F) : K P Q^2 = 1 := by
    rcases ConeCut.filled_unit P Q with h|h <;> simp [K,h]
  have hmix := parity_bias K ConeCut.filled_symm hsquare a b c
    (fun j => pairCoeff_bd (s j) (ξ j) (hξ j) _ _)
    (fun j => pairCoeff_bd (s j) (ξ j) (hξ j) _ _)
    (fun j => pairCoeff_bd (s j) (ξ j) (hξ j) _ _)
    (4*t^29) (by positivity) (ConeCut.simple_moment hodd h2 t ht hq)
  have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hqr : (Fintype.card F:ℝ) = (t:ℝ)^2 := by exact_mod_cast hq
  have hd : (Fintype.card (Point F):ℝ)^5 = (t:ℝ)^30 := by
    rw [SignedGood.card_point,Nat.cast_pow,hqr]; ring
  let G := fun x : I → Point F => faceTotal K a b c x
  have hN : (Fintype.card (I → Point F):ℝ) = (t:ℝ)^30 := by
    simpa [Fintype.card_fun,I] using hd
  have hm' : |(∑v, (G v:ℝ)) - (Fintype.card (I → Point F):ℝ) * (faceConstant a c : ℝ)| ≤
      1048576*(4*(t:ℝ)^29) := by exact_mod_cast hmix
  have hbias : |mean (fun x => (G x:ℝ)) - (faceConstant a c:ℝ)| ≤ 4194304/(t:ℝ) := by
    rw [mean,hd,div_sub' (by positivity : (t:ℝ)^30 ≠ 0),abs_div,abs_of_nonneg (show 0≤(t:ℝ)^30 by positivity)]
    rw [hN] at hm'
    apply (div_le_div_iff₀ (by positivity) ht0).mpr
    calc
      _ ≤ (1048576*(4*(t:ℝ)^29))*(t:ℝ) := mul_le_mul_of_nonneg_right hm' ht0.le
      _ = _ := by ring
  have hfi := mean_filled_error s hs ξ hξ hodd h2 hm hq5
  have hval : 101000000000000 / (Fintype.card F:ℝ) ≤ 101000000000000/(t:ℝ) := by
    rw [hqr]; apply div_le_div_of_nonneg_left (by norm_num) ht0; nlinarith
  calc
    _ ≤ _ := abs_sub_le (mean (F:=F) (fun x => score x s ξ)) (mean (fun x => (G x:ℝ))) _
    _ ≤ 101000000000000/(Fintype.card F:ℝ) + 4194304/(t:ℝ) := add_le_add hfi hbias
    _ ≤ _ := by
      calc
        _ ≤ 101000000000000/(t:ℝ) + 4194304/(t:ℝ) := add_le_add hval le_rfl
        _ ≤ _ := by rw [←add_div]; exact div_le_div_of_nonneg_right (by norm_num) ht0.le

end Moladder.Coordinate
end

/-! ## GeometryField -/
section
namespace Moladder.GeometryField
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := GaloisField 5 256
noncomputable instance fieldFintype : Fintype F := Fintype.ofFinite _
noncomputable instance fieldDecEq : DecidableEq F := Classical.decEq _
def R : ℕ := 5^128
theorem card : Fintype.card F = R^2 := by
  rw [Fintype.card_eq_nat_card,GaloisField.card 5 256 (by decide)]; rfl
theorem char_odd : ringChar F ≠ 2 := by rw [ringChar.eq F 5]; decide
theorem two_ne : (2:F) ≠ 0 := by
  change ((2:ℕ):F) ≠ 0
  intro h; exact (by decide : ¬5 ∣ 2) ((CharP.cast_eq_zero_iff F 5 2).mp h)
theorem negOne : quadraticChar F (-1) = 1 := by
  apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
  rw [FiniteField.isSquare_neg_one_iff,card]; decide
theorem large : 10^89 < R := by decide
theorem error_margin : (6:ℚ) * 33^5 * ((10:ℚ)^15 / R) ≤ 1/10^52 := by norm_num [R]
end Moladder.GeometryField
end

/-! ## RankLayer -/
section

namespace Mo510001.RankGeometry
open Finset Moladder.LightCone
open UniformFinite (avg)
variable (K : Type*) [Field K] [DecidableEq K] [Fintype K]
abbrev Vertex := Point K × Bool

noncomputable def heightQ : ℚ := 2*(Fintype.card K:ℚ)^3/((Fintype.card K:ℚ)^2-1)
noncomputable def active (t : ℤ) (p : Vertex K × Vertex K) : ℚ :=
  heightQ K * (incidence (p.1.1-p.2.1) (orient p.2.2 * (orient p.1.2*t)) : ℤ)
noncomputable def edge (t : ℤ) (p : Vertex K × Vertex K) : ℚ := if t=0 then 1 else active K t p

theorem edge_zero (p : Vertex K × Vertex K) : edge K 0 p = 1 := by simp [edge]

theorem edge_nonneg (hq : 5 ≤ Fintype.card K) (t) (p) : 0 ≤ edge K t p := by
  have h : (5:ℚ) ≤ Fintype.card K := by exact_mod_cast hq
  have h' : 0 ≤ (Fintype.card K:ℚ)^2-1 := by nlinarith
  have hh : 0 ≤ heightQ K := div_nonneg (by positivity) h'
  unfold edge active incidence; split <;> try positivity

theorem edge_symm (hm : quadraticChar K (-1)=1) (t) (p : Vertex K × Vertex K) :
    edge K t p.swap = edge K t p := by
  have charneg (x : K) : quadraticChar K (-x) = quadraticChar K x := by
    rw [←neg_one_mul, map_mul,hm,one_mul]
  have inc (q : Point K) (v : ℤ) : incidence (-q) v = incidence q v := by
    simp [incidence,det_neg,rankSign,neg_scale,charneg]
  unfold edge active
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [show p.2.1-p.1.1= -(p.1.1-p.2.1) by abel,
    show orient p.1.2*(orient p.2.2*t) = orient p.2.2*(orient p.1.2*t) by ring,inc]

noncomputable def colQ (x : Fin 5 → Point K) (s : Finset (Fin 5)) (ξ : Fin 5 → ℤ) : ℚ :=
  avg (fun p : Vertex K => ∏ i ∈ s, heightQ K * (incidence (x i-p.1) (orient p.2*ξ i) : ℤ))

theorem col_cast (x : Fin 5 → Point K) (s : Finset (Fin 5)) (ξ : Fin 5 → ℤ) :
    (colQ K x s ξ : ℝ) = Moladder.SignedColumn.column x s ξ := by
  rw [colQ,UniformFinite.prod]
  simp only [avg,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,Rat.cast_sum,Rat.cast_prod,
    Rat.cast_intCast,Fintype.card_bool,Moladder.SignedColumn.column,Moladder.SignedColumn.weight,
    Moladder.SignedColumn.edge,heightQ,Moladder.SignedColumn.height,Rat.cast_div,Rat.cast_pow,
    Rat.cast_sub,Rat.cast_ofNat,Rat.cast_one,div_eq_mul_inv,←Finset.sum_mul,←Finset.mul_sum]
  simp only [Nat.cast_ofNat]
  ring

theorem edge_mean (hq : 5 ≤ Fintype.card K) (t : ℤ) (ht : |t| ≤ 1) :
    avg (edge K t) = 1 := by
  by_cases hz : t=0
  · subst t
    change avg (fun p : Vertex K × Vertex K => edge K 0 p) = 1
    simp_rw [edge_zero]; exact UniformFinite.const 1
  have hh := abs_le.mp ht
  have hsign : t=1 ∨ t= -1 := by omega
  rw [UniformFinite.prod]
  have fixed (p : Vertex K) : avg (fun y : Vertex K => edge K t (p,y))=1 := by
    let x := fun _ : Fin 5 => p.1
    let ξ := fun _ : Fin 5 => orient p.2*t
    have hv : ξ 0=1 ∨ ξ 0= -1 := by rcases hsign with h|h <;> cases hβ : p.2 <;> simp [ξ,hβ,orient,h]
    have h := Moladder.SignedGood.column_single x 0 ξ hv (by exact_mod_cast hq)
    rw [←col_cast] at h
    have hq' : colQ K x {0} ξ = 1 := by exact_mod_cast h
    simpa [colQ,edge,active,hz,x,ξ] using hq'
  simp only [fixed,UniformFinite.const]

end Mo510001.RankGeometry
end

/-! ## RankColumns -/
section
namespace Mo510001.RankGeometry
open Finset Moladder.LightCone ActivationDensity FiniteLayers
open UniformFinite (avg)
abbrev J := Fin 5

def shiftedColumns (V : Type*) : (J → V×V) ≃ (J → V) × (J → V) where
  toFun p := (fun j => (p j).1,fun j => (p (j+1)).2)
  invFun q := fun j => (q.1 j,q.2 (j-1))
  left_inv p := by ext j <;> simp
  right_inv p := by ext j <;> simp

def rowSplit (K : Type*) : (J → Vertex K) ≃ (J → Bool) × (J → Point K) where
  toFun p := (fun j => (p j).2,fun j => (p j).1)
  invFun p := fun j => (p.2 j,p.1 j)
  left_inv _ := rfl
  right_inv _ := rfl

def columnFactor {V : Type*} (edge : ℤ → V×V → ℚ) (s : Pattern) (x : J → V) (j : J) (y : V) : ℚ :=
  edge (s.side j) (x j,y) * edge (s.rung (j+1)) (x (j+1),y) *
  edge (s.rev (j+1)) (x (j+2),y)

theorem pattern_columns {V : Type*} [Fintype V] (edge : ℤ → V×V → ℚ) (s : Pattern) :
    avg (patternWeight edge s) = avg (fun x : J → V => ∏ j, avg (columnFactor edge s x j)) := by
  let g := fun p : (J → V) × (J → V) => ∏ j, columnFactor edge s p.1 j (p.2 j)
  calc
    _ = avg (fun p => g (shiftedColumns V p)) := by
      apply UniformFinite.congr; intro p
      have h2 (j:J) : j+1+1=j+2 := by decide +revert
      let rev (j:J) := edge (s.rev j) ((p (j+1)).1,(p j).2)
      have shift : (∏ j, rev j) = ∏ j, rev (j+1) :=
        (Fintype.prod_equiv (Equiv.addRight (1:J)) _ _ (fun j => rfl)).symm
      change (∏ j, edge (s.rung (j+1)) (p (j+1)) * edge (s.side j) ((p j).1,(p (j+1)).2) *
        rev j) = (∏ j, edge (s.side j) ((p j).1,(p (j+1)).2) * edge (s.rung (j+1)) (p (j+1)) *
          edge (s.rev (j+1)) ((p (j+2)).1,(p (j+1)).2))
      simp only [Finset.prod_mul_distrib,shift,rev,h2]; ring
    _ = avg g := UniformFinite.equiv _ _
    _ = _ := by
      rw [UniformFinite.prod]; apply UniformFinite.congr; intro x
      exact UniformFinite.independent (columnFactor edge s x)

variable (K : Type*) [Field K] [DecidableEq K] [Fintype K]
theorem split_columns (s : Pattern) :
    avg (patternWeight (edge K) s) = avg (fun β : J → Bool => avg (fun x : J → Point K =>
      ∏ j, avg (columnFactor (edge K) s (fun i => (x i,β i)) j))) := by
  rw [pattern_columns]
  let f := fun p : (J → Bool) × (J → Point K) =>
    ∏ j, avg (columnFactor (edge K) s (fun i => (p.2 i,p.1 i)) j)
  change avg (fun x => f (rowSplit K x)) = _
  rw [UniformFinite.equiv,UniformFinite.prod]

theorem avg_error {A : Type*} [Fintype A] [Nonempty A] (f : A → ℚ) (c e : ℚ)
    (h : ∀ a, |f a-c| ≤ e) : |avg f - c| ≤ e := by
  have hn : (0:ℚ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have const (v : ℚ) : (∑ _ : A, v) = Fintype.card A * v := by simp [nsmul_eq_mul]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h (Classical.arbitrary A))
  have hu := Finset.sum_le_sum (s:=univ) (f:=f) (g:=fun _ => c+e)
    (fun a _ => by linarith [(abs_le.mp (h a)).2])
  have hl := Finset.sum_le_sum (s:=univ) (f:=fun _ => c-e) (g:=f)
    (fun a _ => by linarith [(abs_le.mp (h a)).1])
  rw [const] at hu hl
  rw [abs_le,avg]
  constructor
  · have result := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hn.le)
    rw [←mul_assoc,inv_mul_cancel₀ hn.ne',one_mul] at result; linarith
  · have result := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hn.le)
    rw [←mul_assoc,inv_mul_cancel₀ hn.ne',one_mul] at result; linarith

end Mo510001.RankGeometry
end

/-! ## PatternMask -/
section

namespace Mo510001.RankGeometry
open Finset Moladder.LightCone MO510001.FiveCycle

def faceLabel (s : Pattern) (j i : Fin 5) : ℤ :=
  if i=j then s.side j else if i=j+1 then s.rung (j+1) else s.rev (j+1)

def mask (s : Pattern) (j : Fin 5) : Finset (Fin 5) :=
  (triple j).filter (fun i => faceLabel s j i ≠ 0)

def sign (s : Pattern) (β : Fin 5 → Bool) (j i : Fin 5) : ℤ :=
  orient (β i) * (if faceLabel s j i=0 then 1 else faceLabel s j i)

theorem mask_subset (s : Pattern) (j : Fin 5) : mask s j ⊆ triple j := filter_subset .. 

theorem sign_unit (s : Pattern) (hs : Valid s) (β : Fin 5 → Bool) (j i : Fin 5) :
    sign s β j i=1 ∨ sign s β j i= -1 := by
  have hv : |faceLabel s j i| ≤ 1 := by
    unfold faceLabel
    split_ifs
    · exact (hs j).2.1
    · exact (hs (j+1)).1
    · exact (hs (j+1)).2.2
  have hb := abs_le.mp hv
  have trit : faceLabel s j i=0 ∨ faceLabel s j i=1 ∨ faceLabel s j i= -1 := by omega
  rcases trit with h|h|h <;> cases hβ : β i <;> simp [sign,orient,h,hβ]

theorem mask_signed (s : Pattern) (β : Fin 5 → Bool) (j i : Fin 5) (hi : i∈triple j) :
    (if i∈mask s j then sign s β j i else 0) = orient (β i) * faceLabel s j i := by
  by_cases hz : faceLabel s j i=0 <;> simp [mask,sign,hi,hz]

end Mo510001.RankGeometry
end

/-! ## RankIntegral -/
section

namespace Mo510001.RankGeometry
open Finset Moladder.LightCone MO510001.FiveCycle
open UniformFinite (avg)
variable (K : Type*) [Field K] [DecidableEq K] [Fintype K]

theorem field_column (s : Pattern) (β : J → Bool) (x : J → Point K) (j : J) :
    avg (columnFactor (edge K) s (fun i => (x i,β i)) j) = colQ K x (mask s j) (sign s β j) := by
  apply UniformFinite.congr; intro p
  have hi : j≠j+1 ∧ j≠j+2 ∧ j+1≠j+2 := by decide +revert
  have hterm (i : J) :
      (if faceLabel s j i ≠ 0 then heightQ K * (incidence (x i-p.1) (orient p.2 *
        sign s β j i) : ℤ) else 1) = edge K (faceLabel s j i) ((x i,β i),p) := by
    by_cases h : faceLabel s j i=0 <;> simp [h,sign,edge,active]
  change columnFactor (edge K) s (fun i => (x i,β i)) j p =
    ∏ i ∈ (triple j).filter (fun i => faceLabel s j i ≠ 0), _
  rw [Finset.prod_filter]
  simp_rw [hterm]
  simp only [triple,Finset.prod_insert (by simp [hi] : j ∉ ({j+1,j+2}:Finset J)),
    Finset.prod_insert (Finset.notMem_singleton.mpr hi.2.2),Finset.prod_singleton,columnFactor]
  simp [faceLabel,hi,Ne.symm hi.1,Ne.symm hi.2.1,Ne.symm hi.2.2,mul_assoc]

theorem pattern_integral (s : Pattern) :
    avg (patternWeight (edge K) s) = avg (fun β : J → Bool => avg (fun x : J → Point K =>
      ∏ j, colQ K x (mask s j) (sign s β j))) := by
  rw [split_columns]; simp_rw [field_column]

theorem score_cast (s : Pattern) (β : J → Bool) :
    ((avg (fun x : J → Point K => ∏ j, colQ K x (mask s j) (sign s β j)) : ℚ) : ℝ) =
    Moladder.SignedColumn.mean (fun x : J → Point K => Moladder.SignedColumn.score x (mask s) (sign s β)) := by
  simp only [avg, Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,Rat.cast_sum,Rat.cast_prod,
    Moladder.SignedColumn.mean,Moladder.SignedColumn.score,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,col_cast,div_eq_mul_inv]
  push_cast
  ring

end Mo510001.RankGeometry
end

/-! ## PatternConstant -/
section

namespace Mo510001.RankGeometry
open Finset Moladder.LightCone MO510001.FiveCycle Moladder.Coordinate
open ActivationDensity

private theorem masked_pair (s : Pattern) (β : Fin 5 → Bool) (j a b : Fin 5)
    (ha : a∈triple j) (hb : b∈triple j) :
    pairCoeff (mask s j) (sign s β j) a b =
      (orient (β a)*faceLabel s j a) * (orient (β b)*faceLabel s j b) := by
  rw [← mask_signed s β j a ha,← mask_signed s β j b hb]
  by_cases hx : a∈mask s j <;> by_cases hy : b∈mask s j <;> simp [pairCoeff,hx,hy]

theorem mask_parity (s : Pattern) (β : Fin 5 → Bool) :
    Moladder.FaceParity.faceConstant (A (mask s) (sign s β)) (C (mask s) (sign s β)) =
      patternParity s := by
  have sep (j : Fin 5) : j+1≠j ∧ j+2≠j ∧ j+2≠j+1 := by decide +revert
  have hA (j : Fin 5) : A (mask s) (sign s β) j =
      (orient (β j)*s.side j)*(orient (β (j+1))*s.rung (j+1)) := by
    rw [A,masked_pair s β j j (j+1) (by simp [triple]) (by simp [triple])]
    simp [faceLabel,(sep j).1]
  have hC (j : Fin 5) : C (mask s) (sign s β) j =
      (orient (β (j+1))*s.rung (j+1))*(orient (β (j+2))*s.rev (j+1)) := by
    rw [C,masked_pair s β j (j+1) (j+2) (by simp [triple]) (by simp [triple])]
    simp [faceLabel,(sep j).1,(sep j).2.1,(sep j).2.2]
  unfold Moladder.FaceParity.faceConstant patternParity
  apply prod_congr rfl; intro j _
  have h1 : j-1+1=j := sub_add_cancel .. 
  have h2 : j-1+2=j+1 := by decide +revert
  rw [hA,hC,h1,h2]
  cases hβ : β j <;> cases hγ : β (j+1) <;> simp [orient,next] <;> ring

end Mo510001.RankGeometry
end

/-! ## PatternError -/
section

namespace Mo510001.RankGeometry

open UniformFinite (avg)
open Moladder

theorem pattern_close (s : Pattern) (hs : Valid s) :
    |avg (patternWeight (edge GeometryField.F) s) - (patternParity s:ℚ)| ≤ 1/10^62 := by
  classical
  rw [pattern_integral]
  apply avg_error
  intro β
  have q5 : 5 ≤ (Fintype.card GeometryField.F:ℝ) := by
    rw [GeometryField.card]
    norm_num [GeometryField.R]
  have h := Coordinate.coordinate_error (mask s) (mask_subset s) (sign s β) (sign_unit s hs β)
    GeometryField.char_odd GeometryField.two_ne GeometryField.negOne q5 (GeometryField.R:ℤ)
    (by norm_num [GeometryField.R]) (by exact_mod_cast GeometryField.card)
  rw [mask_parity,←score_cast] at h
  have h' : |avg (fun x : J → LightCone.Point GeometryField.F =>
      ∏j, colQ GeometryField.F x (mask s j) (sign s β j)) - (patternParity s:ℚ)| ≤
      1000000000000000/(GeometryField.R:ℚ) := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_intCast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_natCast,Int.cast_natCast] using h
  exact h'.trans (by norm_num [GeometryField.R])

end Mo510001.RankGeometry
end

/-! ## FifthCounterexample -/
section

open Moladder.GeometryField (F)
open Mo510001.RankGeometry
open Mo510001.FiniteLayers

/-- The two word stabilizers in the symmetric-group lift violate the bound at exponent five. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510001.main) := by
  have q5 : 5 ≤ Fintype.card F := by
    rw [Moladder.GeometryField.card]; decide
  apply via_geometry (layerOf (edge F))
  · intro r z t p
    exact edge_nonneg F q5 _ _
  · intro r z t
    exact edge_mean F q5 _ (label_bound r z t)
  · intro r z t p
    change edge F (label r z t.swap) p.swap = edge F (label r z t) p
    rw [label_swap,edge_symm F Moladder.GeometryField.negOne]
  · intro r d
    rw [ladder_pattern_weight,←ladder_pattern_parity]
    exact pattern_close _ (ladder_valid _ _)
  · exact fixed_square_from_patterns (edge F) (edge_zero F) _ pattern_close
end
