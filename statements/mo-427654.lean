import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Star.Basic

/-!
# Diagonalizing a Block Tridiagonal Matrix (MathOverflow 427654)

Formalizes the structural, spectral, Fourier, divide-and-conquer, secular-equation,
and transfer-matrix theorems underlying fast ($o((KL)^3)$) diagonalization of
$KL \times KL$ block tridiagonal matrices (both open-boundary and periodic-boundary):
- Hermitianity and exact bandwidth $\le L$ when diagonal blocks $A_i$ are pentadiagonal
  and off-diagonal blocks are $B = I_L$;
- Kronecker decomposition and universal $O(KL^3)$ block-diagonalization / full
  eigendecomposition when $A_i \equiv A$;
- Explicit Discrete Fourier Transform (DFT) diagonalization of periodic block-tridiagonal
  matrices over any commutative ring admitting a primitive $K$-th root of unity;
- Exact divide-and-conquer rank-$\le 2L$ interface splitting for general varying $A_i$
  (and periodic-to-open rank-$\le 2L$ reduction);
- Exact $2L \times 2L$ reduced secular equation and explicit eigenvector reconstruction
  under rank-$2L$ updates;
- Exact three-term block recurrence and boundary uniqueness ($v \mapsto v_0$ injective on
  each eigenspace) for $B = I_L$;
- Explicit $K = 2$ Hadamard decoupling for open and periodic block-tridiagonal matrices.
-/

namespace OMA.S_mo_427654

/-- Open-boundary $KL \times KL$ block tridiagonal matrix with $L \times L$ diagonal
blocks `A i` and off-diagonal blocks `B`. -/
def blockTridiag {K L : ℕ} {R : Type 0} [Zero R]
    (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R) :
    Matrix (Fin K × Fin L) (Fin K × Fin L) R :=
  Matrix.of fun ⟨i, p⟩ ⟨j, q⟩ =>
    if i = j then A i p q
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then B p q
    else 0

/-- Periodic-boundary $KL \times KL$ block tridiagonal matrix with diagonal blocks `A i`
and cyclic nearest-neighbor blocks `B` (including upper-right and lower-left corners). -/
def periodicBlockTridiag {K L : ℕ} {R : Type 0} [AddCommMonoid R]
    (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R) :
    Matrix (Fin K × Fin L) (Fin K × Fin L) R :=
  Matrix.of fun ⟨i, p⟩ ⟨j, q⟩ =>
    (if i = j then A i p q else 0) +
    (if (i.val + 1) % K = j.val then B p q else 0) +
    (if (j.val + 1) % K = i.val then B p q else 0)

/-- Conjugate transpose (Hermitian adjoint) over a star ring. -/
def adjoint {n : Type 0} {R : Type 0} [Star R] (M : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j => star (M j i)

/-- A matrix is pentadiagonal if all entries beyond the second super/sub-diagonal vanish. -/
def IsPentadiagonal {L : ℕ} {R : Type 0} [Zero R] (A : Matrix (Fin L) (Fin L) R) : Prop :=
  ∀ p q : Fin L, p.val + 2 < q.val ∨ q.val + 2 < p.val → A p q = 0

/-- Kronecker product $C \otimes D$ indexed by `Fin K × Fin L`. -/
def kron {K L : ℕ} {R : Type 0} [Mul R]
    (C : Matrix (Fin K) (Fin K) R) (D : Matrix (Fin L) (Fin L) R) :
    Matrix (Fin K × Fin L) (Fin K × Fin L) R :=
  Matrix.of fun ⟨i, p⟩ ⟨j, q⟩ => C i j * D p q

/-- Block-diagonal matrix with $L \times L$ diagonal blocks `D i`. -/
def blockDiag {K L : ℕ} {R : Type 0} [Zero R]
    (D : Fin K → Matrix (Fin L) (Fin L) R) :
    Matrix (Fin K × Fin L) (Fin K × Fin L) R :=
  Matrix.of fun ⟨i, p⟩ ⟨j, q⟩ => if i = j then D i p q else 0

/-- Path graph adjacency matrix $P_K$ (symmetric tridiagonal with $1$ on super/sub-diagonals). -/
def pathAdj (K : ℕ) (R : Type 0) [Zero R] [One R] : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- Cycle graph adjacency matrix $C_K$ (cyclic nearest-neighbor adjacency). -/
def cycleAdj (K : ℕ) (R : Type 0) [AddCommMonoid R] [One R] : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j =>
    (if (i.val + 1) % K = j.val then 1 else 0) +
    (if (j.val + 1) % K = i.val then 1 else 0)

/-- Discrete Fourier Transform matrix $F_K(\omega)_{ij} = \omega^{ij}$. -/
def dftMatrix (K : ℕ) {R : Type 0} [Pow R ℕ] (ω : R) : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j => ω ^ (i.val * j.val)

/-- Decoupled open block-tridiagonal matrix obtained by removing the interface blocks
between index `m - 1` and index `m`. -/
def splitBlockTridiag {K L : ℕ} {R : Type 0} [Zero R] (m : ℕ)
    (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R) :
    Matrix (Fin K × Fin L) (Fin K × Fin L) R :=
  Matrix.of fun ⟨i, p⟩ ⟨j, q⟩ =>
    if (i.val < m ∧ j.val < m) ∨ (m ≤ i.val ∧ m ≤ j.val) then
      blockTridiag A B (i, p) (j, q)
    else 0

/-- Interface coupling matrix of rank $\le 2L$ connecting blocks `a` and `b` via `B`. -/
def interfaceCoupling {K L : ℕ} {R : Type 0} [Zero R] (a b : Fin K)
    (B : Matrix (Fin L) (Fin L) R) :
    Matrix (Fin K × Fin L) (Fin K × Fin L) R :=
  Matrix.of fun ⟨i, p⟩ ⟨j, q⟩ =>
    if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then B p q else 0

theorem main :
    -- (1) Hermitianity and exact bandwidth ≤ L for pentadiagonal A_i with B = I_L
    (∀ (K L : ℕ) (R : Type 0) [CommRing R] [StarRing R]
      (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R),
      (∀ i, adjoint (A i) = A i) → adjoint B = B →
      adjoint (blockTridiag A B) = blockTridiag A B ∧
      adjoint (periodicBlockTridiag A B) = periodicBlockTridiag A B) ∧
    (∀ (K L : ℕ) (R : Type 0) [CommRing R]
      (A : Fin K → Matrix (Fin L) (Fin L) R),
      2 ≤ L → (∀ i, IsPentadiagonal (A i)) →
      ∀ (i j : Fin K) (p q : Fin L),
        (i.val * L + p.val) + L < j.val * L + q.val ∨
        (j.val * L + q.val) + L < i.val * L + p.val →
        blockTridiag A (1 : Matrix (Fin L) (Fin L) R) (i, p) (j, q) = 0) ∧
    -- (2) Kronecker decomposition & universal block/full diagonalization when A_i ≡ A
    (∀ (K L : ℕ) (R : Type 0) [CommRing R]
      (A B : Matrix (Fin L) (Fin L) R),
      blockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (pathAdj K R) B ∧
      periodicBlockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (cycleAdj K R) B) ∧
    (∀ (K L : ℕ) (R : Type 0) [CommRing R]
      (A B : Matrix (Fin L) (Fin L) R)
      (C U Uinv : Matrix (Fin K) (Fin K) R) (μ : Fin K → R)
      (V Vinv : Fin K → Matrix (Fin L) (Fin L) R) (lam : Fin K → Fin L → R),
      Uinv * U = 1 →
      Uinv * C * U = Matrix.diagonal μ →
      (∀ k, Vinv k * V k = 1) →
      (∀ k, Vinv k * (A + μ k • B) * V k = Matrix.diagonal (lam k)) →
      let T := kron 1 A + kron C B
      let P := kron U (1 : Matrix (Fin L) (Fin L) R) * blockDiag V
      let Pinv := blockDiag Vinv * kron Uinv (1 : Matrix (Fin L) (Fin L) R)
      Pinv * P = 1 ∧
      kron Uinv (1 : Matrix (Fin L) (Fin L) R) * T * kron U (1 : Matrix (Fin L) (Fin L) R) =
        blockDiag (fun k => A + μ k • B) ∧
      Pinv * T * P = Matrix.diagonal (fun idx : Fin K × Fin L => lam idx.1 idx.2)) ∧
    -- (3) Explicit DFT block-diagonalization of periodic block-tridiagonal matrices
    (∀ (K L : ℕ) (R : Type 0) [CommRing R]
      (ω Kinv : R) (A B : Matrix (Fin L) (Fin L) R),
      0 < K →
      ω ^ K = 1 →
      Kinv * (K : R) = 1 →
      (∀ d : ℕ, 0 < d → d < K → ∑ j : Fin K, ω ^ (d * j.val) = 0) →
      let F := dftMatrix K ω
      let Finv := Kinv • dftMatrix K (ω ^ (K - 1))
      Finv * F = 1 ∧
      Finv * cycleAdj K R * F =
        Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) ∧
      kron Finv (1 : Matrix (Fin L) (Fin L) R) *
          periodicBlockTridiag (fun _ : Fin K => A) B *
          kron F (1 : Matrix (Fin L) (Fin L) R) =
        blockDiag (fun k : Fin K => A + (ω ^ k.val + ω ^ ((K - 1) * k.val)) • B)) ∧
    -- (4) Exact divide-and-conquer rank-≤2L splitting & periodic-to-open reduction
    (∀ (K L : ℕ) (R : Type 0) [CommRing R] (m : ℕ)
      (hm0 : 0 < m) (hmK : m < K)
      (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R),
      let a : Fin K := ⟨m - 1, by omega⟩
      let b : Fin K := ⟨m, hmK⟩
      blockTridiag A B = splitBlockTridiag m A B + interfaceCoupling a b B) ∧
    (∀ (K L : ℕ) (R : Type 0) [CommRing R] (hK : 3 ≤ K)
      (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R),
      let a : Fin K := ⟨0, by omega⟩
      let b : Fin K := ⟨K - 1, by omega⟩
      periodicBlockTridiag A B = blockTridiag A B + interfaceCoupling a b B) ∧
    -- (5) Exact 2L × 2L reduced secular equation & eigenvector reconstruction under low-rank update
    (∀ (N r : ℕ) (R : Type 0) [CommRing R]
      (Q Qinv : Matrix (Fin N) (Fin N) R) (d : Fin N → R)
      (Z : Matrix (Fin N) (Fin r) R) (Zstar : Matrix (Fin r) (Fin N) R)
      (S : Matrix (Fin r) (Fin r) R) (lam : R) (dInv : Fin N → R) (x : Fin N → R),
      Qinv * Q = 1 →
      Q * Qinv = 1 →
      (∀ α, (d α - lam) * dInv α = 1) →
      (Q * Matrix.diagonal d * Qinv + Z * S * Zstar).mulVec x = lam • x →
      let y := Qinv.mulVec x
      let U := Qinv * Z
      let V := Zstar * Q
      let w := S.mulVec (V.mulVec y)
      x = Q.mulVec y ∧
      (∀ α, y α = -(dInv α * (U.mulVec w) α)) ∧
      (1 + S * V * Matrix.diagonal dInv * U).mulVec w = 0) ∧
    -- (6) Three-term block recurrence & boundary uniqueness (eigenspace dim ≤ L) for B = I_L
    (∀ (K L : ℕ) (R : Type 0) [CommRing R]
      (A : Fin K → Matrix (Fin L) (Fin L) R) (lam : R) (v w : Fin K × Fin L → R),
      (blockTridiag A (1 : Matrix (Fin L) (Fin L) R)).mulVec v = lam • v →
      (blockTridiag A (1 : Matrix (Fin L) (Fin L) R)).mulVec w = lam • w →
      (hK : 0 < K) →
      (∀ p : Fin L, v (⟨0, hK⟩, p) = w (⟨0, hK⟩, p)) →
      v = w) ∧
    -- (7) Explicit K = 2 Hadamard decoupling for open & periodic block-tridiagonal matrices
    (∀ (L : ℕ) (R : Type 0) [CommRing R] (h : R) (A : Matrix (Fin L) (Fin L) R),
      2 * h = 1 →
      let H2 : Matrix (Fin 2) (Fin 2) R :=
        Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -1 else 1
      let P := kron H2 (1 : Matrix (Fin L) (Fin L) R)
      let Pinv := kron (h • H2) (1 : Matrix (Fin L) (Fin L) R)
      Pinv * P = 1 ∧
      Pinv * blockTridiag (fun _ : Fin 2 => A) (1 : Matrix (Fin L) (Fin L) R) * P =
        blockDiag (fun k : Fin 2 => if k.val = 0 then A + 1 else A - 1) ∧
      Pinv * periodicBlockTridiag (fun _ : Fin 2 => A) (1 : Matrix (Fin L) (Fin L) R) * P =
        blockDiag (fun k : Fin 2 => if k.val = 0 then A + (2 : R) • 1 else A - (2 : R) • 1)) := by
  sorry

end OMA.S_mo_427654
