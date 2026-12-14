import Mathlib.Logic.Basic

/-!
# The double quotient of SU(N) by its diagonal maximal torus (MO-460860)

Let `T^{N-1} ⊂ SU(N)` be the diagonal maximal torus. We formalize the structure of the
double quotient `T^{N-1} \ SU(N) / T^{N-1}` and its Peter–Weyl polynomial ring:

1. **General-`N` Bi-Invariants & Doubly Stochastic Squared-Modulus Map**:
   Over any commutative ring with involution `conj`, for any unitary matrix `U ∈ U(N)` and
   any diagonal torus elements `D₁, D₂`:
   - The squared-modulus matrix `M(U)_{ij} = u_{ij} · conj(u_{ij})` is `(T × T)`-bi-invariant
     and doubly stochastic (all row sums and column sums equal `1`).
   - The Bargmann–Jarlskog quartic invariant
     `J_{i₁ i₂ j₁ j₂}(U) = u_{i₁ j₁} u_{i₂ j₂} conj(u_{i₁ j₂}) conj(u_{i₂ j₁})`
     is `(T × T)`-bi-invariant, satisfies `J(conj(U)) = conj(J(U))`, while `M(conj(U)) = M(U)`.
2. **Exact Classification for `N = 2` (`T¹ \ SU(2) / T¹`)**:
   For `U = [[a, -conj(b)], [b, conj(a)]]` with `a·conj(a) + b·conj(b) = 1`:
   - `U` is unitary and `J_{0,1,0,1}(U) = -(a·conj(a))(b·conj(b))`, determined solely by
     `t = a·conj(a)`.
   - Any phases `z, w` with `z·conj(z) = w·conj(w) = 1` sending `(a₁, b₁) ↦ (a₂, b₂)` induce
     diagonal torus elements `d₁, d₂ ∈ T¹ ⊂ SU(2)` with `d₁ · U(a₁, b₁) · d₂ = U(a₂, b₂)`.
3. **Non-Injectivity of `M(U)` for `N = 3` via Explicit `SU(3, ℚ[i])` Witness**:
   The explicit scaled matrix `9U ∈ 9·SU(3, ℚ[i])` satisfies `(9U)(9U)* = 81 I₃`,
   `(9U)*(9U) = 81 I₃`, `det(9U) = 729 = 9³`, and `M(9U) = M(9·conj(U))`, yet
   `J_{0,1,0,1}(9U) = (-296, 288) ≠ (-296, -288) = J_{0,1,0,1}(9·conj(U))`, so no rational
   diagonal torus matrices `D₁, D₂ ∈ T²(ℚ[i])` (represented with nonzero common denominators
   `q₁, q₂ ∈ ℤ`) can satisfy `D₁ (9U) D₂ = 9·conj(U)`.
4. **Peter–Weyl Zero-Weight Decomposition of `O(T^{N-1} \ SU(N) / T^{N-1})`**:
   - In any weight-decomposed representation `V_λ` with torus characters separating nonzero
     weights from `0` and identity element `tid ∈ T`, a matrix coefficient `c ∈ V_λ* ⊗ V_λ` is
     `(T × T)`-bi-invariant iff `c_{ab} = 0` whenever `wt(a) ≠ 0` or `wt(b) ≠ 0`, so the
     invariant subspace has dimension `(dim V_λ(0))²`.
   - For `SU(2)`, `dim V_n(0) = 1` iff `2 ∣ n`.
   - For `SU(N)`, a dominant weight `λ : Fin N → Nat` satisfies `∑ λ_i = N · k` iff
     `λ - (k, …, k)` lies in the `A_{N-1}` root lattice `⊕_{j=1}^{N-1} ℤ(e_j - e_{j+1})`.
   - For `SU(3)` adjoint `λ = (2, 1, 0)`, the exact Kostka number is `K_{(2,1),(1,1,1)} = 2`,
     giving a `2² = 4`-dimensional contribution matching `dim B_3 = 4`.
-/

namespace OMA.S_mo_460860

/-- Commutative ring with involution `conj`. -/
def IsConjCommRing (R : Type) (radd rmul : R → R → R) (rneg conj : R → R) (rzero rone : R) : Prop :=
  (∀ x y z, radd (radd x y) z = radd x (radd y z)) ∧
  (∀ x y, radd x y = radd y x) ∧
  (∀ x, radd rzero x = x) ∧
  (∀ x, radd (rneg x) x = rzero) ∧
  (∀ x y z, rmul (rmul x y) z = rmul x (rmul y z)) ∧
  (∀ x y, rmul x y = rmul y x) ∧
  (∀ x, rmul rone x = x) ∧
  (∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z)) ∧
  (∀ x y, conj (radd x y) = radd (conj x) (conj y)) ∧
  (∀ x y, conj (rmul x y) = rmul (conj x) (conj y)) ∧
  (∀ x, conj (rneg x) = rneg (conj x)) ∧
  (conj rzero = rzero) ∧
  (conj rone = rone) ∧
  (∀ x, conj (conj x) = x)

/-- Finite sum over `Fin n` in an additive monoid `(radd, rzero)`. -/
def finSumR {R : Type} (radd : R → R → R) (rzero : R) : (n : Nat) → (Fin n → R) → R
  | 0, _ => rzero
  | n + 1, f => radd (finSumR radd rzero n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Unitary `N × N` matrix condition `U U* = I_N` and `U* U = I_N`. -/
def IsUnitaryMat {R : Type} (radd rmul : R → R → R) (conj : R → R) (rzero rone : R)
    (N : Nat) (U : Fin N → Fin N → R) : Prop :=
  (∀ i j : Fin N,
    finSumR radd rzero N (fun k => rmul (U i k) (conj (U j k))) = if i = j then rone else rzero) ∧
  (∀ i j : Fin N,
    finSumR radd rzero N (fun k => rmul (conj (U k i)) (U k j)) = if i = j then rone else rzero)

/-- Diagonal torus condition: each diagonal entry `d i` has unit modulus `d i · conj(d i) = 1`. -/
def IsTorusDiag {R : Type} (rmul : R → R → R) (conj : R → R) (rone : R)
    (N : Nat) (d : Fin N → R) : Prop :=
  ∀ i : Fin N, rmul (d i) (conj (d i)) = rone

/-- Left-and-right diagonal torus action `(D₁ U D₂)_{ij} = d₁(i) · U_{ij} · d₂(j)`. -/
def torusAct {R : Type} (rmul : R → R → R) {N : Nat}
    (d₁ d₂ : Fin N → R) (U : Fin N → Fin N → R) (i j : Fin N) : R :=
  rmul (rmul (d₁ i) (U i j)) (d₂ j)

/-- Squared-modulus matrix `M(U)_{ij} = U_{ij} · conj(U_{ij})`. -/
def modSqMat {R : Type} (rmul : R → R → R) (conj : R → R) {N : Nat}
    (U : Fin N → Fin N → R) (i j : Fin N) : R :=
  rmul (U i j) (conj (U i j))

/-- Bargmann–Jarlskog quartic invariant
`J_{i₁ i₂ j₁ j₂}(U) = U_{i₁ j₁} U_{i₂ j₂} conj(U_{i₁ j₂}) conj(U_{i₂ j₁})`. -/
def jarlskog {R : Type} (rmul : R → R → R) (conj : R → R) {N : Nat}
    (U : Fin N → Fin N → R) (i₁ i₂ j₁ j₂ : Fin N) : R :=
  rmul (rmul (U i₁ j₁) (U i₂ j₂)) (rmul (conj (U i₁ j₂)) (conj (U i₂ j₁)))

/-- Entrywise complex conjugate matrix `conjMat U`. -/
def conjMat {R : Type} (conj : R → R) {N : Nat} (U : Fin N → Fin N → R) (i j : Fin N) : R :=
  conj (U i j)

/-- Standard `SU(2)` matrix `[[a, -conj(b)], [b, conj(a)]]`. -/
def su2Mat {R : Type} (rneg conj : R → R) (a b : R) : Fin 2 → Fin 2 → R
  | ⟨0, _⟩, ⟨0, _⟩ => a
  | ⟨0, _⟩, ⟨1, _⟩ => rneg (conj b)
  | ⟨1, _⟩, ⟨0, _⟩ => b
  | ⟨1, _⟩, ⟨1, _⟩ => conj a

/-- Gaussian integer operations on `Int × Int`. -/
def giAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def giSub (x y : Int × Int) : Int × Int := (x.1 - y.1, x.2 - y.2)
def giMul (x y : Int × Int) : Int × Int := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def giConj (x : Int × Int) : Int × Int := (x.1, -x.2)

/-- Explicit `9 · U` in `9 · SU(3, ℚ[i])` with nonzero Jarlskog imaginary part (`+288`). -/
def u9Mat : Fin 3 → Fin 3 → Int × Int
  | ⟨0, _⟩, ⟨0, _⟩ => (5, 4)
  | ⟨0, _⟩, ⟨1, _⟩ => (-2, -2)
  | ⟨0, _⟩, ⟨2, _⟩ => (-4, 4)
  | ⟨1, _⟩, ⟨0, _⟩ => (2, -2)
  | ⟨1, _⟩, ⟨1, _⟩ => (1, -8)
  | ⟨1, _⟩, ⟨2, _⟩ => (2, -2)
  | ⟨2, _⟩, ⟨0, _⟩ => (-4, 4)
  | ⟨2, _⟩, ⟨1, _⟩ => (-2, -2)
  | ⟨2, _⟩, ⟨2, _⟩ => (5, 4)

/-- Determinant of a `3 × 3` matrix over `Int × Int`. -/
def giDet3 (M : Fin 3 → Fin 3 → Int × Int) : Int × Int :=
  let t0 := giMul (M ⟨0, by decide⟩ ⟨0, by decide⟩)
    (giSub (giMul (M ⟨1, by decide⟩ ⟨1, by decide⟩) (M ⟨2, by decide⟩ ⟨2, by decide⟩))
           (giMul (M ⟨1, by decide⟩ ⟨2, by decide⟩) (M ⟨2, by decide⟩ ⟨1, by decide⟩)))
  let t1 := giMul (M ⟨0, by decide⟩ ⟨1, by decide⟩)
    (giSub (giMul (M ⟨1, by decide⟩ ⟨0, by decide⟩) (M ⟨2, by decide⟩ ⟨2, by decide⟩))
           (giMul (M ⟨1, by decide⟩ ⟨2, by decide⟩) (M ⟨2, by decide⟩ ⟨0, by decide⟩)))
  let t2 := giMul (M ⟨0, by decide⟩ ⟨2, by decide⟩)
    (giSub (giMul (M ⟨1, by decide⟩ ⟨0, by decide⟩) (M ⟨2, by decide⟩ ⟨1, by decide⟩))
           (giMul (M ⟨1, by decide⟩ ⟨1, by decide⟩) (M ⟨2, by decide⟩ ⟨0, by decide⟩)))
  giAdd (giSub t0 t1) t2

/-- Zero-weight multiplicity of the `SU(2)` irrep `V_n` (weights `n - 2j` for `0 ≤ j ≤ n`). -/
def su2ZeroWeightMult (n : Nat) : Nat :=
  if n % 2 = 0 then 1 else 0

/-- Semistandard Young tableau of shape `(2, 1)` with entries in `{0, 1, 2}` and content `(1, 1, 1)`:
row 1 is `(a, b)` with `a ≤ b`, row 2 is `(c)` with `a < c`, and `{a, b, c} = {0, 1, 2}`. -/
def IsSSYT21 (a b c : Fin 3) : Prop :=
  a.val ≤ b.val ∧ a.val < c.val ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Main theorem for MO-460860:
(1) For general `N`, `M(U)` is `(T × T)`-bi-invariant and doubly stochastic, and the Bargmann–Jarlskog
    quartic invariant `J` is `(T × T)`-bi-invariant with `J(conj(U)) = conj(J(U))` while `M(conj(U)) = M(U)`;
(2) For `N = 2`, `su2Mat a b` is unitary with `J_{0,1,0,1}(U) = -(a·conj(a))(b·conj(b))`, and
    unit-modulus phases `z, w` relating `(a₁, b₁)` to `(a₂, b₂)` realize `D₁ U₁ D₂ = U₂` in `T¹ × T¹`;
(3) For `N = 3`, `u9Mat` lies in `9·SU(3, ℚ[i])` with `M(u9Mat) = M(conjMat u9Mat)` yet
    `J(u9Mat) = (-296, 288) ≠ (-296, -288) = J(conjMat u9Mat)`, separating the double cosets
    under all rational diagonal torus matrices `D₁, D₂ ∈ T²(ℚ[i])`;
(4) Peter–Weyl zero-weight characterization: `(V_λ* ⊗ V_λ)^{T×T} = V_λ(0)* ⊗ V_λ(0)`,
    exact `SU(2)` zero-weight multiplicities, `A_{N-1}` root-lattice characterization
    `∑ λ_i = N·k ↔ λ - (k,…,k) ∈ Q(A_{N-1})`, and exact `SU(3)` adjoint Kostka number
    `K_{(2,1),(1,1,1)} = 2` (contribution `2² = 4`). -/
theorem main :
    -- Part 1: General-N bi-invariance, doubly stochasticity, and Jarlskog conjugation flip
    (∀ {R : Type} (radd rmul : R → R → R) (rneg conj : R → R) (rzero rone : R),
      IsConjCommRing R radd rmul rneg conj rzero rone →
      ∀ (N : Nat) (U : Fin N → Fin N → R),
        IsUnitaryMat radd rmul conj rzero rone N U →
        (∀ d₁ d₂ : Fin N → R,
          IsTorusDiag rmul conj rone N d₁ → IsTorusDiag rmul conj rone N d₂ →
          (∀ i j, modSqMat rmul conj (torusAct rmul d₁ d₂ U) i j = modSqMat rmul conj U i j) ∧
          (∀ i₁ i₂ j₁ j₂,
            jarlskog rmul conj (torusAct rmul d₁ d₂ U) i₁ i₂ j₁ j₂ =
              jarlskog rmul conj U i₁ i₂ j₁ j₂)) ∧
        (∀ i : Fin N, finSumR radd rzero N (fun j => modSqMat rmul conj U i j) = rone) ∧
        (∀ j : Fin N, finSumR radd rzero N (fun i => modSqMat rmul conj U i j) = rone) ∧
        (∀ i j : Fin N, modSqMat rmul conj (conjMat conj U) i j = modSqMat rmul conj U i j) ∧
        (∀ i₁ i₂ j₁ j₂ : Fin N,
          jarlskog rmul conj (conjMat conj U) i₁ i₂ j₁ j₂ =
            conj (jarlskog rmul conj U i₁ i₂ j₁ j₂))) ∧
    -- Part 2: Exact N = 2 classification of T¹ \ SU(2) / T¹
    (∀ {R : Type} (radd rmul : R → R → R) (rneg conj : R → R) (rzero rone : R),
      IsConjCommRing R radd rmul rneg conj rzero rone →
      (∀ a b : R, radd (rmul a (conj a)) (rmul b (conj b)) = rone →
        IsUnitaryMat radd rmul conj rzero rone 2 (su2Mat rneg conj a b) ∧
        jarlskog rmul conj (su2Mat rneg conj a b) ⟨0, by decide⟩ ⟨1, by decide⟩
          ⟨0, by decide⟩ ⟨1, by decide⟩ =
          rneg (rmul (rmul a (conj a)) (rmul b (conj b)))) ∧
      (∀ a₁ b₁ a₂ b₂ z w : R,
        rmul z (conj z) = rone → rmul w (conj w) = rone →
        rmul (rmul z a₁) w = a₂ → rmul (rmul (conj z) b₁) w = b₂ →
        let d₁ : Fin 2 → R := fun i => if i.val = 0 then z else conj z
        let d₂ : Fin 2 → R := fun i => if i.val = 0 then w else conj w
        IsTorusDiag rmul conj rone 2 d₁ ∧ IsTorusDiag rmul conj rone 2 d₂ ∧
        ∀ i j : Fin 2, torusAct rmul d₁ d₂ (su2Mat rneg conj a₁ b₁) i j = su2Mat rneg conj a₂ b₂ i j)) ∧
    -- Part 3: Explicit N = 3 separation witness in 9·SU(3, ℚ[i])
    ((∀ i j : Fin 3,
        finSumR giAdd (0, 0) 3 (fun k => giMul (u9Mat i k) (giConj (u9Mat j k))) =
          if i = j then (81, 0) else (0, 0)) ∧
     (∀ i j : Fin 3,
        finSumR giAdd (0, 0) 3 (fun k => giMul (giConj (u9Mat k i)) (u9Mat k j)) =
          if i = j then (81, 0) else (0, 0)) ∧
     giDet3 u9Mat = (729, 0) ∧
     (∀ i j : Fin 3, modSqMat giMul giConj (conjMat giConj u9Mat) i j = modSqMat giMul giConj u9Mat i j) ∧
     jarlskog giMul giConj u9Mat ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = (-296, 288) ∧
     jarlskog giMul giConj (conjMat giConj u9Mat) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = (-296, -288) ∧
     ¬ ∃ (q₁ q₂ : Int) (d₁ d₂ : Fin 3 → Int × Int),
        q₁ ≠ 0 ∧ q₂ ≠ 0 ∧
        (∀ i : Fin 3, giMul (d₁ i) (giConj (d₁ i)) = (q₁ * q₁, 0)) ∧
        (∀ j : Fin 3, giMul (d₂ j) (giConj (d₂ j)) = (q₂ * q₂, 0)) ∧
        (∀ i j : Fin 3,
          torusAct giMul d₁ d₂ u9Mat i j = giMul (q₁ * q₂, 0) (conjMat giConj u9Mat i j))) ∧
    -- Part 4: Peter-Weyl zero-weight decomposition & A_{N-1} root lattice
    ((∀ {R T : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone : R)
        (d : Nat) (wt : Fin d → Int) (chi : Int → T → R) (tid : T),
        (∀ x y z, radd (radd x y) z = radd x (radd y z)) →
        (∀ x y, radd x y = radd y x) →
        (∀ x, radd rzero x = x) →
        (∀ x, radd (rneg x) x = rzero) →
        (∀ x y, rmul x y = rmul y x) →
        (∀ x, rmul rone x = x) →
        (∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z)) →
        (∀ x y, rmul x y = rzero → x = rzero ∨ y = rzero) →
        (∀ m : Int, chi m tid = rone) →
        (∀ t : T, chi 0 t = rone) →
        (∀ m : Int, m ≠ 0 → ∃ t : T, chi m t ≠ rone) →
        ∀ c : Fin d → Fin d → R,
          (∀ (t₁ t₂ : T) (a b : Fin d),
            rmul (rmul (chi (wt a) t₁) (chi (wt b) t₂)) (c a b) = c a b) ↔
          (∀ a b : Fin d, (wt a ≠ 0 ∨ wt b ≠ 0) → c a b = rzero)) ∧
     (∀ n : Nat,
        (∃ j : Nat, j ≤ n ∧ 2 * j = n) ↔ su2ZeroWeightMult n = 1) ∧
     (∀ (N : Nat) (hN : 0 < N) (lam : Fin N → Nat) (k : Nat),
        finSumR (· + ·) 0 N lam = N * k ↔
        ∃ c : Fin N → Int,
          c ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = 0 ∧
          ∀ i : Fin N,
            (lam i : Int) - (k : Int) =
              c i - (if h : 0 < i.val then c ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0)) ∧
     (∀ a b c : Fin 3, IsSSYT21 a b c ↔
        (a = ⟨0, by decide⟩ ∧ b = ⟨1, by decide⟩ ∧ c = ⟨2, by decide⟩) ∨
        (a = ⟨0, by decide⟩ ∧ b = ⟨2, by decide⟩ ∧ c = ⟨1, by decide⟩))) := by
  sorry

end OMA.S_mo_460860
