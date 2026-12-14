import Mathlib.Algebra.BigOperators.Finprod

/-!
# Cone ring `CA`, finitely supported ideal `M_∞(A)`, and the shift in the suspension `SA`

Source: https://mathoverflow.net/questions/221660 (question body and comment on the unanswered
question, citing Loday's *Cyclic Homology*, §1.4).

For a unital ring $A$, the cone ring $CA$ consists of infinite matrices $(a_{ij})_{i,j \ge 0}$
over $A$ that are finitely supported in each row and column, and $\mathcal{M}_\infty(A)$ is the
two-sided ideal of matrices with finitely many nonzero entries. The suspension is
$SA = CA / \mathcal{M}_\infty(A)$, and the question uses the shift matrix $S$ (with $1$'s just
above the diagonal) as an invertible element of $SA$ (giving the map $A[x^{\pm 1}] \to SA$),
while a comment notes that $CA$ is necessarily noncommutative.

Here we formalize these structural facts for any ring `A` (`[Ring A]`):
1. `IsConeMatrix` (finite row and column supports) is closed under matrix multiplication
   `coneMul` (defined via `finsum`);
2. `IsFinSupp` (finite total support) is absorbed on both sides by `IsConeMatrix` under
   `coneMul` (so $\mathcal{M}_\infty(A)$ is a two-sided ideal of $CA$);
3. the shift matrix `shift` and its transpose `shiftT` lie in $CA$ and satisfy
   `coneMul shift shiftT = coneOne`, `coneOne - coneMul shiftT shift` is finitely supported
   (so `shift` is invertible modulo $\mathcal{M}_\infty(A)$), and when `[Nontrivial A]`,
   `coneMul shift shiftT ≠ coneMul shiftT shift` (so $CA$ is noncommutative).

Credit: @yhay81

Not stated here: Hochschild homology $HH_*(CA) = 0$, $HH_*(SA) \cong HH_{*-1}(A)$, the cyclic
nerve $N^{\mathrm{cyc}}$, or the homotopy equivalence question
$|N^{\mathrm{cyc}}(A)| \simeq \Omega |N^{\mathrm{cyc}}(SA)|$.
-/

namespace OMA.S_mo_221660

/-- A matrix `M : ℕ → ℕ → A` lies in the cone ring `CA` if every row and every column has
finite support. -/
def IsConeMatrix {A : Type*} [Zero A] (M : ℕ → ℕ → A) : Prop :=
  (∀ i : ℕ, {j : ℕ | M i j ≠ 0}.Finite) ∧ (∀ j : ℕ, {i : ℕ | M i j ≠ 0}.Finite)

/-- A matrix `M : ℕ → ℕ → A` lies in `M_∞(A)` if its total support is finite. -/
def IsFinSupp {A : Type*} [Zero A] (M : ℕ → ℕ → A) : Prop :=
  {p : ℕ × ℕ | M p.1 p.2 ≠ 0}.Finite

/-- Matrix multiplication in the cone ring `CA`, defined using `finsum`. -/
noncomputable def coneMul {A : Type*} [Ring A] (M N : ℕ → ℕ → A) : ℕ → ℕ → A :=
  fun i j => ∑ᶠ k : ℕ, M i k * N k j

/-- Identity matrix in `CA`. -/
def coneOne (A : Type*) [Zero A] [One A] : ℕ → ℕ → A :=
  fun i j => if i = j then 1 else 0

/-- The shift matrix `S` with `1`s just above the diagonal (`j = i + 1`). -/
def shift (A : Type*) [Zero A] [One A] : ℕ → ℕ → A :=
  fun i j => if j = i + 1 then 1 else 0

/-- The transpose shift matrix `S*` with `1`s just below the diagonal (`i = j + 1`). -/
def shiftT (A : Type*) [Zero A] [One A] : ℕ → ℕ → A :=
  fun i j => if i = j + 1 then 1 else 0

/-- Closure of `CA`, two-sided ideal absorption of `M_∞(A)`, and shift invertibility modulo
`M_∞(A)` (plus noncommutativity of `CA` when `A` is nontrivial). -/
theorem main :
    ∀ (A : Type*) [Ring A],
      (∀ M N : ℕ → ℕ → A, IsConeMatrix M → IsConeMatrix N → IsConeMatrix (coneMul M N)) ∧
      (∀ M N : ℕ → ℕ → A, IsConeMatrix M → IsFinSupp N →
        IsFinSupp (coneMul M N) ∧ IsFinSupp (coneMul N M)) ∧
      (IsConeMatrix (shift A) ∧ IsConeMatrix (shiftT A) ∧
        coneMul (shift A) (shiftT A) = coneOne A ∧
        IsFinSupp (fun i j => coneOne A i j - coneMul (shiftT A) (shift A) i j) ∧
        (Nontrivial A → coneMul (shift A) (shiftT A) ≠ coneMul (shiftT A) (shift A))) := by
  sorry

end OMA.S_mo_221660
