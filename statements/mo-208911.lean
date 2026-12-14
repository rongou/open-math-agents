import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_208911

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def finSum {n : Nat} : (Fin n → Int) → Int :=
  match n with
  | 0 => fun _ => 0
  | k + 1 => fun f => finSum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

/-- Square `n × n` integer matrices. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

/-- Zero matrix. -/
def matZero {n : Nat} : Mat n := fun _ _ => 0

/-- Identity matrix. -/
def matId {n : Nat} : Mat n := fun i j => if i = j then 1 else 0

/-- Matrix addition. -/
def matAdd {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j

/-- Matrix subtraction. -/
def matSub {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j - B i j

/-- Matrix negation. -/
def matNeg {n : Nat} (A : Mat n) : Mat n := fun i j => -(A i j)

/-- Integer scalar multiplication on matrices. -/
def matScale {n : Nat} (c : Int) (A : Mat n) : Mat n := fun i j => c * A i j

/-- Matrix transpose. -/
def matTrans {n : Nat} (A : Mat n) : Mat n := fun i j => A j i

/-- Matrix multiplication. -/
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => finSum (fun k : Fin n => A i k * B k j)

/-- Lie bracket `[A, B] = A B - B A`. -/
def matBracket {n : Nat} (A B : Mat n) : Mat n :=
  matSub (matMul A B) (matMul B A)

/-- Matrix trace. -/
def matTrace {n : Nat} (A : Mat n) : Int :=
  finSum (fun i : Fin n => A i i)

/-- Skew-symmetry condition `A^T = -A` defining `so(n)`. -/
def IsSkew {n : Nat} (A : Mat n) : Prop :=
  matTrans A = matNeg A

/-- Basic `2 × 2` matrices `I2`, `J2`, `X2`, `Z2` used to build the `8 × 8` Clifford generators. -/
def matI2 : Mat 2 := fun i j => if i.val = j.val then 1 else 0
def matJ2 : Mat 2 := fun i j => if i.val = 0 ∧ j.val = 1 then -1 else if i.val = 1 ∧ j.val = 0 then 1 else 0
def matX2 : Mat 2 := fun i j => if i.val ≠ j.val then 1 else 0
def matZ2 : Mat 2 := fun i j => if i.val = 0 ∧ j.val = 0 then 1 else if i.val = 1 ∧ j.val = 1 then -1 else 0

/-- Kronecker product `A ⊗ B` of a `2 × 2` matrix with a `2 × 2` matrix (giving a `4 × 4` matrix). -/
def kron22 (A B : Mat 2) : Mat 4 :=
  fun i j => A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ * B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Kronecker product `A ⊗ B` of a `4 × 4` matrix with a `2 × 2` matrix (giving an `8 × 8` matrix). -/
def kron42 (A : Mat 4) (B : Mat 2) : Mat 8 :=
  fun i j => A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ * B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Explicit `8 × 8` skew-symmetric Clifford generators `Γ_0, ..., Γ_6 ∈ so(8)` with
    `Γ_a^2 = -I_8`, `Γ_a Γ_b + Γ_b Γ_a = 0` (`a ≠ b`), and `Γ_6 = I_4 ⊗ J_2` (the standard
    complex structure on `ℝ^8 ≅ ℂ^4`). -/
def cliffG (a : Fin 7) : Mat 8 :=
  match a.val with
  | 0 => kron42 (kron22 matJ2 matI2) matX2
  | 1 => kron42 (kron22 matX2 matJ2) matX2
  | 2 => kron42 (kron22 matZ2 matJ2) matX2
  | 3 => kron42 (kron22 matI2 matJ2) matZ2
  | 4 => kron42 (kron22 matJ2 matX2) matZ2
  | 5 => kron42 (kron22 matJ2 matZ2) matZ2
  | _ => kron42 (kron22 matI2 matI2) matJ2

/-- Lie algebra `so(7)` of `7 × 7` skew-symmetric matrices. -/
def InSO7 (X : Mat 7) : Prop :=
  IsSkew X

/-- Lie subalgebra `so(6) ⊂ so(7)` of `7 × 7` skew-symmetric matrices fixing the 7th coordinate. -/
def InSO6 (X : Mat 7) : Prop :=
  IsSkew X ∧ ∀ a : Fin 7, X a ⟨6, by omega⟩ = 0

/-- Lie algebra `so(8)` of `8 × 8` skew-symmetric matrices. -/
def InSO8 (A : Mat 8) : Prop :=
  IsSkew A

/-- The 21-dimensional spinor subalgebra `spin(7) ⊂ so(8)`, characterized implicitly by the
    7 linear trace equations `tr(Γ_a A) = 0` (`0 ≤ a ≤ 6`). -/
def InSpin7 (A : Mat 8) : Prop :=
  IsSkew A ∧ ∀ a : Fin 7, matTrace (matMul (cliffG a) A) = 0

/-- The 16-dimensional unitary subalgebra `u(4) ⊂ so(8)` commuting with `J = Γ_6 = I_4 ⊗ J_2`. -/
def InU4 (A : Mat 8) : Prop :=
  IsSkew A ∧ matBracket A (cliffG ⟨6, by omega⟩) = matZero

/-- The 15-dimensional special unitary subalgebra `su(4) ⊂ u(4) ⊂ so(8)` (`[A, J] = 0` and
    complex trace zero, i.e. `tr(J A) = 0`). -/
def InSU4 (A : Mat 8) : Prop :=
  InU4 A ∧ matTrace (matMul (cliffG ⟨6, by omega⟩) A) = 0

/-- Explicit spinor Lie algebra embedding `Ψ : so(7) → so(8)` (scaled by `2` so it is integral):
    `Ψ(X) = ∑_{0 ≤ a < b < 7} X_{a,b} · (Γ_b Γ_a)`, satisfying `[Ψ(X), Ψ(Y)] = 2 Ψ([X, Y])`. -/
def spinEmb (X : Mat 7) : Mat 8 :=
  fun i j =>
    finSum (fun a : Fin 7 =>
      finSum (fun b : Fin 7 =>
        if a.val < b.val then X a b * matMul (cliffG b) (cliffG a) i j else 0))

/-- Explicit inverse projection `Φ : so(8) → so(7)` (scaled by `8`):
    `Φ(A)_{a,b} = tr(Γ_a Γ_b A)` for `a ≠ b`, and `0` on the diagonal. -/
def spinProj (A : Mat 8) : Mat 7 :=
  fun a b => if a = b then 0 else matTrace (matMul (matMul (cliffG a) (cliffG b)) A)

/-- Orthogonal projection onto the 7-dimensional complement `spin(7)^⊥ = span{Γ_0, ..., Γ_6}`
    inside `so(8)` (scaled by `8`): `P_⊥(A) = ∑_{a=0}^6 (-tr(Γ_a A)) Γ_a`. -/
def perpProj (A : Mat 8) : Mat 8 :=
  fun i j => finSum (fun a : Fin 7 => (-(matTrace (matMul (cliffG a) A))) * cliffG a i j)

/-- Standard 3-dimensional Cartan subalgebra `h_7 ⊂ so(7)` spanned by the three disjoint
    rotation planes `(0, 5)`, `(1, 4)`, `(2, 3)`. -/
def cartanSO7 (t : Fin 3 → Int) : Mat 7 :=
  fun a b =>
    if a.val = 0 ∧ b.val = 5 then t ⟨0, by omega⟩
    else if a.val = 5 ∧ b.val = 0 then -(t ⟨0, by omega⟩)
    else if a.val = 1 ∧ b.val = 4 then t ⟨1, by omega⟩
    else if a.val = 4 ∧ b.val = 1 then -(t ⟨1, by omega⟩)
    else if a.val = 2 ∧ b.val = 3 then t ⟨2, by omega⟩
    else if a.val = 3 ∧ b.val = 2 then -(t ⟨2, by omega⟩)
    else 0

/-- Standard 4-dimensional Cartan subalgebra `h_8 ⊂ so(8)` of `2 × 2` block-diagonal
    skew-symmetric matrices `diag(λ_0 J_2, λ_1 J_2, λ_2 J_2, λ_3 J_2)`. -/
def cartanSO8 (lam : Fin 4 → Int) : Mat 8 :=
  fun i j =>
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then -(lam ⟨i.val / 2, by omega⟩)
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then lam ⟨i.val / 2, by omega⟩
      else 0
    else 0

/-- Spinor weight map `t = (t_0, t_1, t_2) ↦ (t_0+t_1+t_2, -t_0-t_1+t_2, t_0-t_1-t_2, -t_0+t_1-t_2)`. -/
def cartanSpinWeights (t : Fin 3 → Int) (k : Fin 4) : Int :=
  match k.val with
  | 0 => t ⟨0, by omega⟩ + t ⟨1, by omega⟩ + t ⟨2, by omega⟩
  | 1 => -(t ⟨0, by omega⟩) - t ⟨1, by omega⟩ + t ⟨2, by omega⟩
  | 2 => t ⟨0, by omega⟩ - t ⟨1, by omega⟩ - t ⟨2, by omega⟩
  | _ => -(t ⟨0, by omega⟩) + t ⟨1, by omega⟩ - t ⟨2, by omega⟩

/-- Inverse weight map on the trace-zero hyperplane `λ_0 + λ_1 + λ_2 + λ_3 = 0`:
    `λ ↦ (λ_0 + λ_2, λ_0 + λ_3, λ_0 + λ_1)`. -/
def cartanInvWeights (lam : Fin 4 → Int) (k : Fin 3) : Int :=
  match k.val with
  | 0 => lam ⟨0, by omega⟩ + lam ⟨2, by omega⟩
  | 1 => lam ⟨0, by omega⟩ + lam ⟨3, by omega⟩
  | _ => lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩

/-- Main theorem for MO 208911 (The explicit matrix embedding `su(4) ⊂ spin(7) ≅ so(7) ⊂ so(8)`
    and the characterization of the Cartan subalgebra of `so(7)` inside `so(8)`):
    1. Clifford realization & Lie homomorphism: `cliffG 0, ..., cliffG 6 ∈ so(8)` satisfy the
       Clifford relations `Γ_a^2 = -I_8`, `Γ_a Γ_b + Γ_b Γ_a = 0` (`a ≠ b`), and `spinEmb` maps
       `so(7)` injectively into `spin(7) ⊂ so(8)` with `[Ψ(X), Ψ(Y)] = 2 Ψ([X, Y])` and
       `Φ(Ψ(X)) = 8 X`.
    2. Exact 21-dimensional matrix characterization & orthogonal decomposition `so(8) = spin(7) ⊕ spin(7)^⊥`:
       for every `A ∈ so(8)`, `8 A = Ψ(Φ(A)) + P_⊥(A)` with `Φ(A) ∈ so(7)`, and
       `A ∈ spin(7) ↔ 8 A = Ψ(Φ(A))`; moreover `spin(7)` and `su(4)` are Lie subalgebras of `so(8)`.
    3. Explicit chain `su(4) ⊂ spin(7) ⊂ so(8)`: `su(4) ⊂ spin(7)`, `Ψ(X) ∈ su(4) ↔ X ∈ so(6)`,
       together with concrete non-degenerate separating witnesses for every inclusion
       (`su(4) ≠ 0`, `su(4) ⊊ spin(7)`, `u(4) ⊄ spin(7)`, and `so(8) \ (spin(7) ∪ u(4)) ≠ ∅`).
    4. Exact Cartan subalgebra characterization: `Ψ(cartanSO7 t) = cartanSO8 (cartanSpinWeights t)`,
       `cartanSO8 lam ∈ spin(7) ↔ cartanSO8 lam ∈ su(4) ↔ λ_0 + λ_1 + λ_2 + λ_3 = 0`,
       `Ψ(cartanSO7 (cartanInvWeights lam)) = 2 cartanSO8 lam` on that hyperplane, and the
       hyperplane `h_7 = h_8 ∩ spin(7) = h_8 ∩ su(4)` is a maximal abelian (Cartan) subalgebra
       of both `spin(7)` and `su(4)` (while `h_8` is maximal abelian in `so(8)`). -/
theorem main :
    -- Part 1: Clifford generators & spinor Lie algebra monomorphism `so(7) ↪ so(8)`
    ((∀ a : Fin 7, IsSkew (cliffG a) ∧ matMul (cliffG a) (cliffG a) = matNeg matId) ∧
     (∀ a b : Fin 7, a ≠ b → matAdd (matMul (cliffG a) (cliffG b)) (matMul (cliffG b) (cliffG a)) = matZero) ∧
     (∀ X Y : Mat 7, InSO7 X → InSO7 Y →
       InSpin7 (spinEmb X) ∧
       matBracket (spinEmb X) (spinEmb Y) = matScale 2 (spinEmb (matBracket X Y)) ∧
       spinProj (spinEmb X) = matScale 8 X)) ∧
    -- Part 2: Exact 21-dim matrix characterization & orthogonal decomposition `28 = 21 + 7`
    ((∀ A : Mat 8, InSO8 A →
       InSO7 (spinProj A) ∧
       matScale 8 A = matAdd (spinEmb (spinProj A)) (perpProj A) ∧
       (InSpin7 A ↔ matScale 8 A = spinEmb (spinProj A))) ∧
     (∀ A B : Mat 8, InSpin7 A → InSpin7 B → InSpin7 (matBracket A B)) ∧
     (∀ A B : Mat 8, InSU4 A → InSU4 B → InSU4 (matBracket A B))) ∧
    -- Part 3: Explicit chain `su(4) ⊂ spin(7) ⊂ so(8)`, `su(4) ≅ so(6)`, and strictness witnesses
    ((∀ A : Mat 8, InSU4 A → InSpin7 A) ∧
     (∀ X : Mat 7, InSO7 X → (InSU4 (spinEmb X) ↔ InSO6 X)) ∧
     (∃ A : Mat 8, InSU4 A ∧ A ≠ matZero) ∧
     (∃ A : Mat 8, InSpin7 A ∧ ¬ InSU4 A) ∧
     (∃ A : Mat 8, InU4 A ∧ ¬ InSpin7 A) ∧
     (∃ A : Mat 8, InSO8 A ∧ ¬ InSpin7 A ∧ ¬ InU4 A)) ∧
    -- Part 4: Cartan subalgebra image, hyperplane characterization, inverse, and maximality
    ((∀ t s : Fin 3 → Int,
       InSO7 (cartanSO7 t) ∧
       matBracket (cartanSO7 t) (cartanSO7 s) = matZero ∧
       spinEmb (cartanSO7 t) = cartanSO8 (cartanSpinWeights t)) ∧
     (∀ lam mu : Fin 4 → Int,
       InU4 (cartanSO8 lam) ∧
       matBracket (cartanSO8 lam) (cartanSO8 mu) = matZero ∧
       (InSpin7 (cartanSO8 lam) ↔ InSU4 (cartanSO8 lam)) ∧
       (InSpin7 (cartanSO8 lam) ↔
         lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ + lam ⟨3, by omega⟩ = 0)) ∧
     (∀ lam : Fin 4 → Int,
       lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ + lam ⟨3, by omega⟩ = 0 →
       spinEmb (cartanSO7 (cartanInvWeights lam)) = matScale 2 (cartanSO8 lam)) ∧
     (∀ A : Mat 8, InSO8 A →
       (∀ lam : Fin 4 → Int, matBracket A (cartanSO8 lam) = matZero) →
       ∃ mu : Fin 4 → Int, A = cartanSO8 mu) ∧
     (∀ A : Mat 8, InSpin7 A →
       (∀ t : Fin 3 → Int, matBracket A (spinEmb (cartanSO7 t)) = matZero) →
       ∃ lam : Fin 4 → Int,
         lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ + lam ⟨2, by omega⟩ + lam ⟨3, by omega⟩ = 0 ∧
         A = cartanSO8 lam)) := by
  sorry

end OMA.S_mo_208911
