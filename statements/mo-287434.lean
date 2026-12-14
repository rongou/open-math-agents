import Mathlib.Tactic.Ring

/-!
# MathOverflow 287434: Real endomorphism algebra of abelian surface is never C?

Source: https://mathoverflow.net/questions/287434
Title: Real endomorphism algebra of abelian surface is never C?

Formalizes Shimura's algebraic obstruction explaining why the endomorphism algebra of a
polarized complex abelian surface (`g = 2`) with an action of an imaginary quadratic field
`K = Q(i)` can never have real endomorphism algebra isomorphic to `C`, in contrast to
elliptic curves (`g = 1`).
-/

namespace OMA.S_mo_287434

/-- Quadratic extension `C(R) = R[i]/(i^2 + 1)`. -/
structure Cpx (R : Type) where
  re : R
  im : R

/-- Complex addition. -/
def Cpx.add {R : Type} [Field R] (z w : Cpx R) : Cpx R :=
  ⟨z.re + w.re, z.im + w.im⟩

/-- Complex multiplication. -/
def Cpx.mul {R : Type} [Field R] (z w : Cpx R) : Cpx R :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Zero in `C(R)`. -/
def Cpx.zero {R : Type} [Field R] : Cpx R := ⟨0, 0⟩

/-- One in `C(R)`. -/
def Cpx.one {R : Type} [Field R] : Cpx R := ⟨1, 0⟩

/-- Imaginary unit `i` in `C(R)`. -/
def Cpx.I {R : Type} [Field R] : Cpx R := ⟨0, 1⟩

/-- Negation in `C(R)`. -/
def Cpx.neg {R : Type} [Field R] (z : Cpx R) : Cpx R := ⟨-z.re, -z.im⟩

/-- `2 x 2` matrix over `C(R)`. -/
structure Mat2C (R : Type) where
  a11 : Cpx R
  a12 : Cpx R
  a21 : Cpx R
  a22 : Cpx R

/-- Multiplication of `2 x 2` complex matrices. -/
def Mat2C.mul {R : Type} [Field R] (M N : Mat2C R) : Mat2C R where
  a11 := Cpx.add (Cpx.mul M.a11 N.a11) (Cpx.mul M.a12 N.a21)
  a12 := Cpx.add (Cpx.mul M.a11 N.a12) (Cpx.mul M.a12 N.a22)
  a21 := Cpx.add (Cpx.mul M.a21 N.a11) (Cpx.mul M.a22 N.a21)
  a22 := Cpx.add (Cpx.mul M.a21 N.a12) (Cpx.mul M.a22 N.a22)

/-- Negative identity `-I_2` in `Mat2C R`. -/
def Mat2C.negId {R : Type} [Field R] : Mat2C R where
  a11 := Cpx.neg Cpx.one
  a12 := Cpx.zero
  a21 := Cpx.zero
  a22 := Cpx.neg Cpx.one

/-- Scalar `+i * I_2` in `Mat2C R`. -/
def Mat2C.posI {R : Type} [Field R] : Mat2C R where
  a11 := Cpx.I
  a12 := Cpx.zero
  a21 := Cpx.zero
  a22 := Cpx.I

/-- Scalar `-i * I_2` in `Mat2C R`. -/
def Mat2C.negI {R : Type} [Field R] : Mat2C R where
  a11 := Cpx.neg Cpx.I
  a12 := Cpx.zero
  a21 := Cpx.zero
  a22 := Cpx.neg Cpx.I

/-- A `2 x 2` complex matrix `J` is an `H_{a,b}`-polarized complex structure on `C(R)^2`
iff `J^2 = -I_2` and `J` is `H_{a,b}`-skew-adjoint (`H_{a,b}(Ju, v) = -H_{a,b}(u, Jv)`). -/
def IsPolarizedComplexStructure {R : Type} [Field R] (a b : R) (J : Mat2C R) : Prop :=
  Mat2C.mul J J = Mat2C.negId ∧
  a * J.a11.re = -a * J.a11.re ∧
  b * J.a22.re = -b * J.a22.re ∧
  a * J.a12.re = -b * J.a21.re ∧
  a * J.a12.im = b * J.a21.im

/-- `4 x 4` matrices over a field `F`, representing `F`-linear endomorphisms of `V_2(F) = F^4`. -/
abbrev Mat4 (F : Type) := Fin 4 -> Fin 4 -> F

/-- Multiplication of `4 x 4` matrices. -/
def mulMat4 {F : Type} [Field F] (M N : Mat4 F) : Mat4 F :=
  fun i j => M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j + M i 3 * N 3 j

/-- Identity `4 x 4` matrix. -/
def idMat4 {F : Type} [Field F] : Mat4 F :=
  fun i j => if i = j then 1 else 0

/-- Linear combination of four `4 x 4` matrices. -/
def linComb4 {F : Type} [Field F] (c0 c1 c2 c3 : F) (M0 M1 M2 M3 : Mat4 F) : Mat4 F :=
  fun i j => c0 * M0 i j + c1 * M1 i j + c2 * M2 i j + c3 * M3 i j

/-- `F`-linear independence of four `4 x 4` matrices. -/
def IsLinIndep4 {F : Type} [Field F] (M0 M1 M2 M3 : Mat4 F) : Prop :=
  ∀ c0 c1 c2 c3 : F,
    linComb4 c0 c1 c2 c3 M0 M1 M2 M3 = (fun _ _ => 0) ->
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0

/-- Embedding a `2 x 2` complex matrix into `Mat4 R` via `(x0, y0, x1, y1)`. -/
def fromMat2C {R : Type} [Field R] (M : Mat2C R) : Mat4 R
  | ⟨0, _⟩, ⟨0, _⟩ => M.a11.re
  | ⟨0, _⟩, ⟨1, _⟩ => -M.a11.im
  | ⟨0, _⟩, ⟨2, _⟩ => M.a12.re
  | ⟨0, _⟩, ⟨3, _⟩ => -M.a12.im
  | ⟨1, _⟩, ⟨0, _⟩ => M.a11.im
  | ⟨1, _⟩, ⟨1, _⟩ => M.a11.re
  | ⟨1, _⟩, ⟨2, _⟩ => M.a12.im
  | ⟨1, _⟩, ⟨3, _⟩ => M.a12.re
  | ⟨2, _⟩, ⟨0, _⟩ => M.a21.re
  | ⟨2, _⟩, ⟨1, _⟩ => -M.a21.im
  | ⟨2, _⟩, ⟨2, _⟩ => M.a22.re
  | ⟨2, _⟩, ⟨3, _⟩ => -M.a22.im
  | ⟨3, _⟩, ⟨0, _⟩ => M.a21.im
  | ⟨3, _⟩, ⟨1, _⟩ => M.a21.re
  | ⟨3, _⟩, ⟨2, _⟩ => M.a22.im
  | ⟨3, _⟩, ⟨3, _⟩ => M.a22.re

/-- Action of `i in K` on `V_2(F) = F^4`. -/
def iKMat4 {F : Type} [Field F] : Mat4 F :=
  fromMat2C (Mat2C.posI (R := F))

/-- The explicit `F`-rational `K`-antilinear endomorphism
`T_{a,b}(z_1, z_2) = (-b * conj(z_2), a * conj(z_1))` on `V_2(F) = F^4`. -/
def tQuatMat4 {F : Type} [Field F] (a b : F) : Mat4 F
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => -b
  | ⟨0, _⟩, ⟨3, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => b
  | ⟨2, _⟩, ⟨0, _⟩ => a
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => 0
  | ⟨3, _⟩, ⟨1, _⟩ => -a
  | ⟨3, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨3, _⟩ => 0

/-- Field embedding `ι : F -> R` (e.g. `Q -> R`). -/
structure FieldEmbed (F R : Type) [Field F] [Field R] where
  toFun : F -> R
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y : F, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y : F, toFun (x * y) = toFun x * toFun y
  map_neg : ∀ x : F, toFun (-x) = -toFun x

/-- Base change of a `4 x 4` matrix along `ι : F -> R`. -/
def mapMat4 {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R) (M : Mat4 F) : Mat4 R :=
  fun i j => ι.toFun (M i j)

/-- Rational endomorphism membership: `M in End^0(A)` iff its base change to `R` commutes
with the complex structure `fromMat2C J`. -/
def InRatEnd {F R : Type} [Field F] [Field R] (ι : FieldEmbed F R) (J : Mat2C R)
    (M : Mat4 F) : Prop :=
  mulMat4 (mapMat4 ι M) (fromMat2C J) = mulMat4 (fromMat2C J) (mapMat4 ι M)

/-- `2 x 2` matrices over `F`, representing `F`-linear endomorphisms of `V_1(F) = F^2` (`g = 1`). -/
abbrev Mat2 (F : Type) := Fin 2 -> Fin 2 -> F

/-- Multiplication of `2 x 2` matrices. -/
def mulMat2 {F : Type} [Field F] (M N : Mat2 F) : Mat2 F :=
  fun i j => M i 0 * N 0 j + M i 1 * N 1 j

/-- Action of `i in K` on `V_1(F) = F^2` (`g = 1`). -/
def iKMat2 {F : Type} [Field F] : Mat2 F
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Embedding `C(F)` into `Mat2 F`. -/
def fromCpx {F : Type} [Field F] (z : Cpx F) : Mat2 F
  | ⟨0, _⟩, ⟨0, _⟩ => z.re
  | ⟨0, _⟩, ⟨1, _⟩ => -z.im
  | ⟨1, _⟩, ⟨0, _⟩ => z.im
  | ⟨1, _⟩, ⟨1, _⟩ => z.re

/--
Main theorem for MathOverflow 287434:
1. Classification of `H_{a,b}`-polarized complex structures `J` on `C(R)^2` (`char ≠ 2`,
   `a, b ≠ 0`): either `J = ± I_K` (signature `(2, 0)` / `(0, 2)`) or `J.a11 + J.a22 = 0`
   (signature `(1, 1)`).
2. Explicit Shimura quaternion algebra in signature `(1, 1)`: for any `F`-rational
   polarization `(a, b)` (`a, b ≠ 0` in `F`) and any `H_{ι(a), ι(b)}`-polarized `J` with
   `J.a11 + J.a22 = 0`, the `F`-rational operators `idMat4, iKMat4, tQuatMat4 a b,
   mulMat4 iKMat4 (tQuatMat4 a b)` all lie in `End^0(A)`, satisfy the quaternion relations
   `T * I_K = -I_K * T` and `T^2 = (-ab) * I`, and are `F`-linearly independent.
3. Universal Shimura obstruction (`End^0(A)` and `End_R(A)` are never `C`): for EVERY
   `H_{ι(a), ι(b)}`-polarized complex structure `J` on `C(R)^2` (`char ≠ 2`, `a, b ≠ 0` in `F`),
   `End^0(A)` contains four `F`-linearly independent elements AND two non-commuting elements
   `M, N` (`mulMat4 M N ≠ mulMat4 N M`), hence `End^0(A)` cannot be commutative (in particular
   cannot be isomorphic to `C(F)` or `C(R)`).
4. Genus `g = 1` contrast (elliptic curves with CM): on `V_1(F) = C(F)`, a `2 x 2` matrix
   `M` commutes with `iKMat2` iff `M = fromCpx z` for a unique `z : Cpx F`, and all such
   matrices commute with each other.
-/
theorem main :
    (∀ (R : Type) [Field R] (a b : R) (J : Mat2C R),
      (2 : R) ≠ 0 -> a ≠ 0 -> b ≠ 0 -> IsPolarizedComplexStructure a b J ->
      J = Mat2C.posI ∨ J = Mat2C.negI ∨ Cpx.add J.a11 J.a22 = Cpx.zero) ∧
    (∀ (F R : Type) [Field F] [Field R] (ι : FieldEmbed F R) (a b : F) (J : Mat2C R),
      (2 : F) ≠ 0 -> (2 : R) ≠ 0 -> a ≠ 0 -> b ≠ 0 ->
      IsPolarizedComplexStructure (ι.toFun a) (ι.toFun b) J ->
      Cpx.add J.a11 J.a22 = Cpx.zero ->
      InRatEnd ι J idMat4 ∧
      InRatEnd ι J iKMat4 ∧
      InRatEnd ι J (tQuatMat4 a b) ∧
      InRatEnd ι J (mulMat4 iKMat4 (tQuatMat4 a b)) ∧
      (∀ i j : Fin 4, mulMat4 (tQuatMat4 a b) iKMat4 i j = -mulMat4 iKMat4 (tQuatMat4 a b) i j) ∧
      (∀ i j : Fin 4, mulMat4 (tQuatMat4 a b) (tQuatMat4 a b) i j = -(a * b) * idMat4 i j) ∧
      IsLinIndep4 idMat4 iKMat4 (tQuatMat4 a b) (mulMat4 iKMat4 (tQuatMat4 a b))) ∧
    (∀ (F R : Type) [Field F] [Field R] (ι : FieldEmbed F R) (a b : F) (J : Mat2C R),
      (2 : F) ≠ 0 -> (2 : R) ≠ 0 -> a ≠ 0 -> b ≠ 0 ->
      IsPolarizedComplexStructure (ι.toFun a) (ι.toFun b) J ->
      (∃ M0 M1 M2 M3 : Mat4 F,
        InRatEnd ι J M0 ∧ InRatEnd ι J M1 ∧ InRatEnd ι J M2 ∧ InRatEnd ι J M3 ∧
        IsLinIndep4 M0 M1 M2 M3) ∧
      (∃ M N : Mat4 F,
        InRatEnd ι J M ∧ InRatEnd ι J N ∧ mulMat4 M N ≠ mulMat4 N M)) ∧
    (∀ (F : Type) [Field F] (M : Mat2 F),
      (mulMat2 M iKMat2 = mulMat2 iKMat2 M ↔ ∃ z : Cpx F, M = fromCpx z) ∧
      (∀ N : Mat2 F, mulMat2 M iKMat2 = mulMat2 iKMat2 M ->
        mulMat2 N iKMat2 = mulMat2 iKMat2 N -> mulMat2 M N = mulMat2 N M)) := by
  sorry

end OMA.S_mo_287434
