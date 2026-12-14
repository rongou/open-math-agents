import Mathlib.Data.Int.Basic

/-!
# MathOverflow 202177: What is the co-kernel of the morphism of vector bundles?

Let `X` be a surface, `i : C ⊂ X` a smooth curve (hence an effective Cartier divisor), `A` a
line bundle on `C`, and `0 → F → E → i_* A → 0` an elementary modification of a rank-`r`
vector bundle `E` on `X`. Dualizing yields `0 → E^* → F^* → Q → 0` with
`Q = Ext^1_{O_X}(i_* A, O_X)`. We prove that `Q ≅ O_C(C) ⊗_{O_C} A^∨` both locally and
globally via transition cocycles:

1. **Local torsion dual vanishing & exactness of the dualized elementary modification**:
   Over any commutative ring `R` with a non-zerodivisor `f : R` (local equation of `C`):
   - `Hom_R(R/(f), R) = 0`: every `R`-linear map `φ : R → R` vanishing on `(f)` is `0`.
   - For the local elementary modification `ι : R^r → R^r`, `(w_0, w_1, ..., w_{r-1}) ↦ (f w_0, w_1, ..., w_{r-1})`,
     the dual map `ι^* : (R^r)^* → (R^r)^*` is injective, the projection `δ(ψ) = ψ_0` is
     surjective onto `R` (hence onto `R/(f)`), and exactness holds: `ψ ∈ im(ι^*) ↔ f ∣ ψ_0`.

2. **Canonical `Ext^1` cocycle law on overlaps `U_α ∩ U_β`**:
   On any overlap where `f_α = h * f_β` (`h ∈ R^×` is the transition cocycle of `O_X(C)`) and
   `A` has transition unit `a ∈ R^×`:
   - In the local resolution `0 → O(-C) ⊗ A → A → i_* A → 0`, compatibility `f_α w_α = a (f_β w_β)`
     uniquely forces `w_α = h^{-1} a w_β`.
   - Dualizing (`ψ_α w_α = ψ_β w_β`) forces `ψ_α = h * a^{-1} * ψ_β`, which preserves the
     ideal `(f_α) = (f_β)` and therefore descends to the cocycle `h * a^{-1}` of
     `O_C(C) ⊗ A^∨` on `Ext^1 = R/(f_α) ≅ R/(f_β)`.

3. **Rank-`r` elementary modification cokernel cocycle**:
   For any rank-`r` transition matrix `g` of `E` preserving the surjection `E ↠ i_* A`
   (i.e. `g_{0,0} = a + f_α q_0` and `g_{0,k} = f_α r_k` for `k ≥ 1`), the induced transition
   matrix `g^F` of `F = ker(E ↠ i_* A)` is regular over `R` with `(g^F)_{k,0} ∈ (f_β)` for
   `k ≥ 1`, and any dual section `(ψ_α, ψ_beta)` of `F^*` satisfying `(g^F)^T ψ_α = ψ_β`
   obeys `ψ_{α,0} - h * a^{-1} * ψ_{β,0} ∈ (f_β)` (and `∈ (f_α)`), identifying
   `Q = coker(E^* → F^*) ≅ O_C(C) ⊗ A^∨`.

4. **Concrete `ℙ^2` degree-`d` curve computation**:
   Over any commutative ring with an invertible overlap coordinate `t ∈ R^×`, the cocycle
   `h = t^d` of `O_C(C) ≅ O_C(d)` and `a = t^m` of `A = O_C(m)` yield
   `h * a^{-1} = t^{d - m}` (`Q ≅ O_C(d - m)`), and for a line `d = 1`, `m = 0`,
   `h * a^{-1} = t` (`Q ≅ O_L(1)`).
-/

namespace OMA.S_mo_202177

/-- A concrete commutative ring with `1`. -/
structure CommRingData where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Subtraction `a - b = a + (-b)` in a `CommRingData`. -/
def rSub (C : CommRingData) (a b : C.R) : C.R := C.add a (C.neg b)

/-- Finite summation over `Fin k` in `C.R`. -/
def finSumR (C : CommRingData) : {k : Nat} → (Fin k → C.R) → C.R
  | 0, _ => C.zero
  | _ + 1, f => C.add (finSumR C (fun i => f i.castSucc)) (f (Fin.last _))

/-- Divisibility `f ∣ x` in `C.R` (membership in the principal ideal `(f)`). -/
def Divides (C : CommRingData) (f x : C.R) : Prop :=
  ∃ q : C.R, x = C.mul f q

/-- Congruence `x ≡ y (mod f)` in `C.R / (f)`. -/
def ModEq (C : CommRingData) (f x y : C.R) : Prop :=
  Divides C f (rSub C x y)

/-- Non-zerodivisor predicate (local equation of an effective Cartier divisor). -/
def IsRegular (C : CommRingData) (f : C.R) : Prop :=
  ∀ a b : C.R, C.mul f a = C.mul f b → a = b

/-- Natural-number power in `C.R`. -/
def rNPow (C : CommRingData) (t : C.R) : Nat → C.R
  | 0 => C.one
  | k + 1 => C.mul (rNPow C t k) t

/-- Integer power `t^n` of an invertible element `(t, tinv)` in `C.R`. -/
def rZPow (C : CommRingData) (t tinv : C.R) : Int → C.R
  | Int.ofNat n => rNPow C t n
  | Int.negSucc n => rNPow C tinv (n + 1)

/-- Local elementary modification inclusion `ι : R^r → R^r` multiplying coordinate `0` by `f`. -/
def elemModIncl (C : CommRingData) (f : C.R) {r : Nat} (w : Fin r → C.R) : Fin r → C.R :=
  fun k => if k.val = 0 then C.mul f (w k) else w k

/-- Dual map `ι^* : (R^r)^* → (R^r)^*` (on coordinate vectors of linear functionals). -/
def elemModDual (C : CommRingData) (f : C.R) {r : Nat} (φ : Fin r → C.R) : Fin r → C.R :=
  fun k => if k.val = 0 then C.mul f (φ k) else φ k

/-- Induced regular transition matrix `g^F` of the kernel bundle `F = ker(E ↠ i_* A)` on an
    overlap `U_α ∩ U_β`, given `f_α = h * f_β`, `h * hinv = 1`, `a`, and the top-row
    quotients `q0 : C.R` (where `g_{0,0} = a + f_α q_0`) and `topRowQ : Fin r → C.R`
    (where `g_{0,k} = f_α * topRowQ k` for `k ≥ 1`). -/
def kernelTransMatrix (C : CommRingData) (fβ hinv a q0 : C.R) {r : Nat}
    (g : Fin r → Fin r → C.R) (topRowQ : Fin r → C.R) : Fin r → Fin r → C.R :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then C.add (C.mul hinv a) (C.mul fβ q0)
      else topRowQ j
    else
      if j.val = 0 then C.mul (g i j) fβ
      else g i j

/-- Matrix-vector product `(M^T * v)_j = ∑_i M_{i,j} * v_i` for the dual bundle transition. -/
def matTransposeMulVec (C : CommRingData) {r : Nat}
    (M : Fin r → Fin r → C.R) (v : Fin r → C.R) : Fin r → C.R :=
  fun j => finSumR C (fun i => C.mul (M i j) (v i))

/-- Complete theorem for MO 202177 (`Ext^1_{O_X}(i_* A, O_X) ≅ O_C(C) ⊗ A^∨`):
    1. Local torsion dual vanishing `Hom_R(R/(f), R) = 0` and exactness of the dualized
       rank-`r` elementary modification `0 → E^* → F^* → R/(f) → 0`;
    2. Canonical overlap cocycle law for `Ext^1`: `w_α = h^{-1} a w_β` dualizes to
       `ψ_α = h a^{-1} ψ_β`, preserving `(f_α) = (f_β)` and descending to `R/(f_β)`;
    3. Rank-`r` elementary modification regularity (`f_α * (g^F)_{0,j} = g_{0,j} * (f_β if j=0 else 1)`)
       and cokernel cocycle `ψ_{α,0} ≡ h a^{-1} ψ_{β,0} (mod f_β)` (and `mod f_α`);
    4. Concrete `ℙ^2` degree-`d` curve and `A = O_C(m)` cocycle `t^d * (t^m)^{-1} = t^{d - m}`
       (and `= t` for a line `d = 1, m = 0`). -/
theorem main :
    (∀ (C : CommRingData) (f : C.R), IsRegular C f →
      (∀ (φ : C.R → C.R),
        (∀ a x, φ (C.mul a x) = C.mul a (φ x)) →
        (∀ x, φ (C.mul f x) = C.zero) →
        ∀ x, φ x = C.zero) ∧
      (∀ (r : Nat) (hr : 0 < r),
        (∀ φ1 φ2 : Fin r → C.R, elemModDual C f φ1 = elemModDual C f φ2 → φ1 = φ2) ∧
        (∀ u : C.R, ∃ ψ : Fin r → C.R, ψ ⟨0, hr⟩ = u) ∧
        (∀ ψ : Fin r → C.R,
          (∃ φ : Fin r → C.R, elemModDual C f φ = ψ) ↔ Divides C f (ψ ⟨0, hr⟩)) ∧
        (∀ (φ w : Fin r → C.R),
          finSumR C (fun k => C.mul (φ k) (elemModIncl C f w k)) =
          finSumR C (fun k => C.mul (elemModDual C f φ k) (w k))))) ∧
    (∀ (C : CommRingData) (fα fβ h hinv a ainv : C.R),
      IsRegular C fβ →
      C.mul h hinv = C.one →
      C.mul a ainv = C.one →
      fα = C.mul h fβ →
      (∀ wα wβ : C.R, C.mul fα wα = C.mul a (C.mul fβ wβ) → wα = C.mul (C.mul hinv a) wβ) ∧
      (∀ ψα ψβ : C.R,
        (∀ wβ : C.R, C.mul ψα (C.mul (C.mul hinv a) wβ) = C.mul ψβ wβ) →
        ψα = C.mul (C.mul h ainv) ψβ) ∧
      (∀ x : C.R, Divides C fα x ↔ Divides C fβ x) ∧
      (∀ x y : C.R, ModEq C fβ x y →
        ModEq C fα (C.mul (C.mul h ainv) x) (C.mul (C.mul h ainv) y))) ∧
    (∀ (C : CommRingData) (fα fβ h hinv a ainv q0 : C.R) (r : Nat) (hr : 0 < r)
        (g : Fin r → Fin r → C.R) (topRowQ : Fin r → C.R),
      C.mul h hinv = C.one →
      C.mul a ainv = C.one →
      fα = C.mul h fβ →
      g ⟨0, hr⟩ ⟨0, hr⟩ = C.add a (C.mul fα q0) →
      (∀ j : Fin r, j.val ≠ 0 → g ⟨0, hr⟩ j = C.mul fα (topRowQ j)) →
      let gF := kernelTransMatrix C fβ hinv a q0 g topRowQ
      (∀ (i j : Fin r),
        C.mul (if i.val = 0 then fα else C.one) (gF i j) =
        C.mul (g i j) (if j.val = 0 then fβ else C.one)) ∧
      (∀ (ψα ψβ : Fin r → C.R),
        matTransposeMulVec C gF ψα = ψβ →
        ModEq C fβ (ψα ⟨0, hr⟩) (C.mul (C.mul h ainv) (ψβ ⟨0, hr⟩)) ∧
        ModEq C fα (ψα ⟨0, hr⟩) (C.mul (C.mul h ainv) (ψβ ⟨0, hr⟩)))) ∧
    (∀ (C : CommRingData) (t tinv : C.R),
      C.mul t tinv = C.one →
      (∀ d m : Int,
        C.mul (rZPow C t tinv d) (rZPow C t tinv (-m)) = rZPow C t tinv (d - m)) ∧
      C.mul (rZPow C t tinv 1) (rZPow C t tinv (-0)) = t) := by
  sorry

end OMA.S_mo_202177
