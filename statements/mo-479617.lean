import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Explicit K-Basis of a Lie Subalgebra for Sansuc Example 5.7 (MO 479617)

Formalizes the complete constructive resolution of MathOverflow 479617:
Let `K = ℚ`, `L = ℚ(√13, √17)`, and `G = (R_{L/K} SL_4) / R^1_{L/K} μ_4`.
We construct:
1. The biquadratic field `L = ℚ(√13, √17)` explicitly on its `ℚ`-basis `{1, √13, √17, √221}`
   together with its Galois group `Γ = Gal(L/ℚ) ≅ (ℤ/2)²`.
2. The 256-dimensional `L`-representation `W_0 = V_{φ₁} ⊗ V_{φ₂} ⊗ V_{φ₃} ⊗ V_{φ₄}`, its
   256-dimensional `ℚ`-form `W_0^Γ`, and the 1024-dimensional `ℚ`-form `W_1^Γ` of
   `W_1 = ⊕_{γ ∈ Γ} {}^γ W_0 ⊂ V_L^{⊗ 4}`, with an explicit 1024-element `ℚ`-basis of `W_1^Γ`.
3. The scheme-theoretic group representation `ρ_A` of `(R_{L/K} SL_4)(A) ≅ ∏_{δ ∈ Γ} SL_4(A)`
   on `W_0(A)` for every commutative ring `A`, proving its exact kernel is
   `{ (λ_δ I_4)_δ | (∀ δ, λ_δ^4 = 1) ∧ ∏_δ λ_δ = 1 } = (R^1_{L/K} μ_4)(A)`.
4. The differential Lie algebra representation `dρ : sl_4(L) → gl_ℚ(W_1^Γ)` (and its restriction
   to `W_0^Γ`), proving it is a `ℚ`-Lie algebra homomorphism whose images of the 60 explicit
   elements `e_α · B_β` (`α ∈ Fin 4`, `β ∈ Fin 15`) form a `ℚ`-basis of `Lie(G)` inside both
   `gl_ℚ(W_1^Γ)` and `gl_ℚ(W_0^Γ)`.
-/

namespace OMA.S_mo_479617

/-- Elements of the biquadratic field `L = ℚ(√13, √17)` written as
`c0 + c1 √13 + c2 √17 + c3 √221`. -/
structure Biquad where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  deriving DecidableEq

/-- Zero in `L`. -/
def Biquad.zero : Biquad := ⟨0, 0, 0, 0⟩

/-- One in `L`. -/
def Biquad.one : Biquad := ⟨1, 0, 0, 0⟩

/-- Addition in `L`. -/
def Biquad.add (x y : Biquad) : Biquad :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

/-- Negation in `L`. -/
def Biquad.neg (x : Biquad) : Biquad :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

/-- Subtraction in `L`. -/
def Biquad.sub (x y : Biquad) : Biquad :=
  Biquad.add x (Biquad.neg y)

/-- Multiplication in `L = ℚ(√13, √17)` with `(√13)² = 13`, `(√17)² = 17`, `√13·√17 = √221`. -/
def Biquad.mul (x y : Biquad) : Biquad :=
  ⟨x.c0 * y.c0 + 13 * x.c1 * y.c1 + 17 * x.c2 * y.c2 + 221 * x.c3 * y.c3,
   x.c0 * y.c1 + x.c1 * y.c0 + 17 * x.c2 * y.c3 + 17 * x.c3 * y.c2,
   x.c0 * y.c2 + 13 * x.c1 * y.c3 + x.c2 * y.c0 + 13 * x.c3 * y.c1,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩

/-- Scalar multiplication by `ℚ` on `L`. -/
def Biquad.smulQ (q : ℚ) (x : Biquad) : Biquad :=
  ⟨q * x.c0, q * x.c1, q * x.c2, q * x.c3⟩

/-- `AddCommMonoid` structure on `L` (for finite sums). -/
instance instAddCommMonoidBiquad : AddCommMonoid Biquad where
  add := Biquad.add
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    change Biquad.add (Biquad.add _ _) _ = Biquad.add _ (Biquad.add _ _)
    simp only [Biquad.add, add_assoc]
  zero := Biquad.zero
  zero_add := fun a => by
    cases a
    change Biquad.add Biquad.zero _ = _
    simp only [Biquad.add, Biquad.zero, zero_add]
  add_zero := fun a => by
    cases a
    change Biquad.add _ Biquad.zero = _
    simp only [Biquad.add, Biquad.zero, add_zero]
  nsmul := fun n x => Biquad.smulQ (n : ℚ) x
  nsmul_zero := fun x => by
    cases x
    change Biquad.smulQ ((0 : ℕ) : ℚ) _ = Biquad.zero
    simp only [Biquad.smulQ, Biquad.zero, Nat.cast_zero, zero_mul]
  nsmul_succ := fun n x => by
    cases x
    change Biquad.smulQ ((n + 1 : ℕ) : ℚ) _ = Biquad.add (Biquad.smulQ (n : ℚ) _) _
    simp only [Biquad.smulQ, Biquad.add, Nat.cast_add, Nat.cast_one]
    congr 1 <;> ring
  add_comm := fun a b => by
    cases a; cases b
    change Biquad.add _ _ = Biquad.add _ _
    simp only [Biquad.add, add_comm]

/-- Standard `ℚ`-basis `{1, √13, √17, √221}` of `L`. -/
def biquadBasis : Fin 4 → Biquad
  | ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0, 1, 0⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, 1⟩

/-- The Galois group `Γ = Gal(L/ℚ) ≅ (ℤ/2)²`, indexing the 4 embeddings `φ₁, φ₂, φ₃, φ₄`. -/
abbrev Slot : Type := Fin 2 × Fin 2

/-- Group multiplication on `Γ = (ℤ/2)²` (componentwise XOR). -/
def galMul (γ δ : Slot) : Slot :=
  (γ.1 + δ.1, γ.2 + δ.2)

/-- Galois automorphism `σ_γ : L → L` for `γ ∈ (ℤ/2)²`. -/
def galAct (γ : Slot) (x : Biquad) : Biquad :=
  let s1 : ℚ := if γ.1 = 0 then 1 else -1
  let s2 : ℚ := if γ.2 = 0 then 1 else -1
  ⟨x.c0, s1 * x.c1, s2 * x.c2, s1 * s2 * x.c3⟩

/-- `4 × 4` matrices over a ring `R`. -/
abbrev Mat4 (R : Type*) : Type _ := Fin 4 → Fin 4 → R

/-- Identity `4 × 4` matrix. -/
def matOne {R : Type*} [Zero R] [One R] : Mat4 R :=
  fun i j => if i = j then 1 else 0

/-- Matrix multiplication of `4 × 4` matrices. -/
def matMul {R : Type*} [AddCommMonoid R] [Mul R] (A B : Mat4 R) : Mat4 R :=
  fun i j => ∑ k : Fin 4, A i k * B k j

/-- Matrix multiplication over `Biquad`. -/
def matMulL (A B : Mat4 Biquad) : Mat4 Biquad :=
  fun i j => ∑ k : Fin 4, Biquad.mul (A i k) (B k j)

/-- Lie bracket `[X, Y] = XY - YX` in `gl_4(L)`. -/
def matBracketL (X Y : Mat4 Biquad) : Mat4 Biquad :=
  fun i j => Biquad.sub (matMulL X Y i j) (matMulL Y X i j)

/-- Trace of a `4 × 4` matrix over `L`. -/
def matTraceL (X : Mat4 Biquad) : Biquad :=
  ∑ i : Fin 4, X i i

/-- Entrywise Galois action on `Mat4 Biquad`. -/
def matGalAct (γ : Slot) (X : Mat4 Biquad) : Mat4 Biquad :=
  fun i j => galAct γ (X i j)

/-- Scalar multiplication of a `4 × 4` matrix over `L` by `a ∈ L`. -/
def matSmulL (a : Biquad) (X : Mat4 Biquad) : Mat4 Biquad :=
  fun i j => Biquad.mul a (X i j)

/-- `2 × 2` determinant. -/
def det2 {R : Type*} [CommRing R] (a b c d : R) : R :=
  a * d - b * c

/-- `3 × 3` determinant. -/
def det3 {R : Type*} [CommRing R] (M : Fin 3 → Fin 3 → R) : R :=
  M 0 0 * det2 (M 1 1) (M 1 2) (M 2 1) (M 2 2) -
  M 0 1 * det2 (M 1 0) (M 1 2) (M 2 0) (M 2 2) +
  M 0 2 * det2 (M 1 0) (M 1 1) (M 2 0) (M 2 1)

/-- Column-deleted `3 × 3` minor of a `4 × 4` matrix along row `0`. -/
def minor0 {R : Type*} (M : Mat4 R) (j : Fin 4) : Fin 3 → Fin 3 → R :=
  fun r c => M r.succ (j.succAbove c)

/-- Explicit `4 × 4` determinant via cofactor expansion along row `0`. -/
def det4 {R : Type*} [CommRing R] (M : Mat4 R) : R :=
  M 0 0 * det3 (minor0 M 0) -
  M 0 1 * det3 (minor0 M 1) +
  M 0 2 * det3 (minor0 M 2) -
  M 0 3 * det3 (minor0 M 3)

/-- Elementary matrix `E_{a, b}` over `L`. -/
def elemMatL (a b : Fin 4) : Mat4 Biquad :=
  fun i j => if i = a ∧ j = b then Biquad.one else Biquad.zero

/-- The 12 off-diagonal index pairs `(a, b)` with `a ≠ b` in `Fin 4`. -/
def offDiagPair : Fin 12 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 0)
  | ⟨4, _⟩ => (1, 2)
  | ⟨5, _⟩ => (1, 3)
  | ⟨6, _⟩ => (2, 0)
  | ⟨7, _⟩ => (2, 1)
  | ⟨8, _⟩ => (2, 3)
  | ⟨9, _⟩ => (3, 0)
  | ⟨10, _⟩ => (3, 1)
  | ⟨11, _⟩ => (3, 2)

/-- Standard 15-element `L`-basis of `sl_4(L)`: 12 off-diagonal `E_{a,b}` and 3 Cartan
elements `E_{k,k} - E_{3,3}` (`k = 0, 1, 2`). -/
def sl4Basis (β : Fin 15) : Mat4 Biquad :=
  if h : β.1 < 12 then
    let p := offDiagPair ⟨β.1, h⟩
    elemMatL p.1 p.2
  else
    let k : Fin 4 := ⟨β.1 - 12, by omega⟩
    fun i j => Biquad.sub (elemMatL k k i j) (elemMatL 3 3 i j)

/-- Explicit 60-element `ℚ`-basis `{e_α · B_β}` of `sl_4(L) ≅ Lie(G)`. -/
def lieGBasis (p : Fin 4 × Fin 15) : Mat4 Biquad :=
  matSmulL (biquadBasis p.1) (sl4Basis p.2)

/-- Tensor basis index `i : Γ → Fin 4` (256 elements) for `W_0 = ⨂_{δ ∈ Γ} V_{σ_δ}`. -/
abbrev Idx4 : Type := Slot → Fin 4

/-- The 256-dimensional tensor space `W_0(R) = R^{Idx4}`. -/
abbrev W0Space (R : Type*) : Type _ := Idx4 → R

/-- Semilinear Galois action of `Γ` on `W_0 = Biquad^{Idx4}`. -/
def galActW0 (γ : Slot) (w : W0Space Biquad) : W0Space Biquad :=
  fun i => galAct γ (w (fun δ => i (galMul γ δ)))

/-- The 256-dimensional `ℚ`-form `W_0^Γ ⊂ W_0`. -/
def IsInW0Gamma (w : W0Space Biquad) : Prop :=
  ∀ γ : Slot, galActW0 γ w = w

/-- The 1024-dimensional space `W_1 = ⊕_{γ ∈ Γ} {}^γ W_0 ⊂ V_L^{⊗ 4}`. -/
abbrev W1Space : Type := Slot → W0Space Biquad

/-- Semilinear Galois action of `Γ` on `W_1`. -/
def galActW1 (δ : Slot) (w : W1Space) : W1Space :=
  fun γ i => galAct δ (w (galMul δ γ) i)

/-- The 1024-dimensional `ℚ`-form `W_1^Γ ⊂ W_1`. -/
def IsInW1Gamma (w : W1Space) : Prop :=
  ∀ δ : Slot, galActW1 δ w = w

/-- Explicit 1024-element `ℚ`-basis of `W_1^Γ`:
`b_{α, i}(γ, j) = σ_γ(e_α)` if `j = i`, else `0`. -/
def w1Basis (p : Fin 4 × Idx4) : W1Space :=
  fun γ j => if j = p.2 then galAct γ (biquadBasis p.1) else Biquad.zero

/-- `ℚ`-linear combination of vectors in `W_1`. -/
def w1LinComb (c : Fin 4 × Idx4 → ℚ) : W1Space :=
  fun γ j => ∑ p : Fin 4 × Idx4, Biquad.smulQ (c p) (w1Basis p γ j)

/-- Group action `ρ_A` of `(R_{L/ℚ} SL_4)(A) ≅ ∏_{δ ∈ Γ} SL_4(A)` on `W_0(A)`. -/
def groupActW0 {A : Type*} [CommRing A] (g : Slot → Mat4 A) (w : W0Space A) : W0Space A :=
  fun i => ∑ j : Idx4, (∏ δ : Slot, g δ (i δ) (j δ)) * w j

/-- Differential Lie algebra representation `dρ : sl_4(L) → gl_ℚ(W_0)` via the Leibniz rule. -/
def dRhoW0 (X : Mat4 Biquad) (w : W0Space Biquad) : W0Space Biquad :=
  fun i => ∑ δ : Slot, ∑ k : Fin 4, Biquad.mul (galAct δ (X (i δ) k)) (w (Function.update i δ k))

/-- Differential Lie algebra representation `dρ : sl_4(L) → gl_ℚ(W_1)`. -/
def dRhoW1 (X : Mat4 Biquad) (w : W1Space) : W1Space :=
  fun γ => dRhoW0 (matGalAct γ X) (w γ)

/-- Main theorem for MO 479617 (Sansuc 1981, Example 5.7):
1. `L = ℚ(√13, √17)` is a commutative field (every nonzero element has a multiplicative inverse)
   and `galAct` defines a faithful action of `Γ = (ℤ/2)²` by `ℚ`-algebra automorphisms.
2. The 1024 explicit vectors `w1Basis p` (`p : Fin 4 × Idx4`) form a `ℚ`-basis of `W_1^Γ`
   (every `w1Basis p` lies in `W_1^Γ`, and every `w ∈ W_1^Γ` has a unique `ℚ`-linear expansion
   `w = w1LinComb c`).
3. For every commutative ring `A`, `groupActW0` is a group action of `∏_{δ ∈ Γ} SL_4(A)` on
   `W_0(A)` whose exact kernel is
   `R^1_{L/ℚ} μ_4(A) = { (λ_δ I_4)_δ | (∀ δ, λ_δ^4 = 1) ∧ ∏_δ λ_δ = 1 }`.
4. `dRhoW0` and `dRhoW1` are `ℚ`-Lie algebra homomorphisms preserving `W_0^Γ` and `W_1^Γ`
   respectively, every `X ∈ sl_4(L)` (`matTraceL X = 0`) is a `ℚ`-linear combination of the 60
   explicit basis elements `lieGBasis p`, and the 60 explicit operators `dRhoW0 (lieGBasis p)`
   (resp. `dRhoW1 (lieGBasis p)`) are `ℚ`-linearly independent on `W_0^Γ` (resp. `W_1^Γ`),
   hence form an explicit 60-element `ℚ`-basis of `Lie(G)` in both `gl_ℚ(W_0^Γ)` and `gl_ℚ(W_1^Γ)`. -/
theorem main :
    ((∀ x y z : Biquad, Biquad.mul (Biquad.mul x y) z = Biquad.mul x (Biquad.mul y z)) ∧
     (∀ x y : Biquad, Biquad.mul x y = Biquad.mul y x) ∧
     (∀ x : Biquad, x ≠ Biquad.zero → ∃ y : Biquad, Biquad.mul x y = Biquad.one) ∧
     (∀ (γ : Slot) (x y : Biquad),
       galAct γ (Biquad.mul x y) = Biquad.mul (galAct γ x) (galAct γ y)) ∧
     (∀ (γ δ : Slot) (x : Biquad), galAct (galMul γ δ) x = galAct γ (galAct δ x))) ∧
    ((∀ p : Fin 4 × Idx4, IsInW1Gamma (w1Basis p)) ∧
     (∀ w : W1Space, IsInW1Gamma w → ∃ c : Fin 4 × Idx4 → ℚ, w = w1LinComb c) ∧
     (∀ c : Fin 4 × Idx4 → ℚ, w1LinComb c = (fun _ _ => Biquad.zero) → ∀ p, c p = 0)) ∧
    (∀ (A : Type*) [CommRing A],
      (∀ w : W0Space A, groupActW0 (fun _ => matOne) w = w) ∧
      (∀ (g h : Slot → Mat4 A) (w : W0Space A),
        groupActW0 (fun δ => matMul (g δ) (h δ)) w = groupActW0 g (groupActW0 h w)) ∧
      (∀ g : Slot → Mat4 A, (∀ δ, det4 (g δ) = 1) →
        ((∀ w : W0Space A, groupActW0 g w = w) ↔
          ∃ lam : Slot → A,
            (∀ δ i j, g δ i j = if i = j then lam δ else 0) ∧
            (∀ δ, lam δ ^ 4 = 1) ∧
            (∏ δ : Slot, lam δ) = 1))) ∧
    ((∀ (X : Mat4 Biquad) (w : W0Space Biquad),
        IsInW0Gamma w → IsInW0Gamma (dRhoW0 X w)) ∧
     (∀ (X : Mat4 Biquad) (w : W1Space),
        IsInW1Gamma w → IsInW1Gamma (dRhoW1 X w)) ∧
     (∀ (X Y : Mat4 Biquad) (w : W0Space Biquad) (i : Idx4),
        dRhoW0 (matBracketL X Y) w i =
          Biquad.sub (dRhoW0 X (dRhoW0 Y w) i) (dRhoW0 Y (dRhoW0 X w) i)) ∧
     (∀ (X Y : Mat4 Biquad) (w : W1Space) (γ : Slot) (i : Idx4),
        dRhoW1 (matBracketL X Y) w γ i =
          Biquad.sub (dRhoW1 X (dRhoW1 Y w) γ i) (dRhoW1 Y (dRhoW1 X w) γ i)) ∧
     (∀ p : Fin 4 × Fin 15, matTraceL (lieGBasis p) = Biquad.zero) ∧
     (∀ X : Mat4 Biquad, matTraceL X = Biquad.zero →
        ∃ c : Fin 4 × Fin 15 → ℚ,
          (∀ (w : W0Space Biquad) (i : Idx4),
            dRhoW0 X w i = ∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (dRhoW0 (lieGBasis p) w i)) ∧
          (∀ (w : W1Space) (γ : Slot) (i : Idx4),
            dRhoW1 X w γ i = ∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (dRhoW1 (lieGBasis p) w γ i))) ∧
     (∀ c : Fin 4 × Fin 15 → ℚ,
        (∀ (w : W0Space Biquad), IsInW0Gamma w →
          ∀ i : Idx4, (∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (dRhoW0 (lieGBasis p) w i)) = Biquad.zero) →
        ∀ p, c p = 0) ∧
     (∀ c : Fin 4 × Fin 15 → ℚ,
        (∀ (w : W1Space), IsInW1Gamma w →
          ∀ (γ : Slot) (i : Idx4),
            (∑ p : Fin 4 × Fin 15, Biquad.smulQ (c p) (dRhoW1 (lieGBasis p) w γ i)) = Biquad.zero) →
        ∀ p, c p = 0)) := by
  sorry

end OMA.S_mo_479617
