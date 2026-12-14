import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# MathOverflow 253109: Lusztig's definition of quantum groups

We formalize Lusztig's root data (*Introduction to Quantum Groups*, §2.2.1–2.2.2)
over free $\mathbb{Z}$-lattices $Y = \mathbb{Z}^r$ and $X = \mathbb{Z}^r$ with
a $\mathbb{Z}$-bilinear pairing $\langle y, x \rangle = y^T P x$ ($P \in M_r(\mathbb{Z})$)
and simple coroot/root embeddings $i \mapsto e_i^Y \in Y$, $i \mapsto e_i^X \in X$
recovering a generalized Cartan matrix $A = (a_{ij}) \in M_r(\mathbb{Z})$ via
$\langle e_i^Y, e_j^X \rangle = a_{ij}$.

The main theorem resolves the question in MathOverflow 253109 on why Lusztig's
perfect-pairing axiom excludes the naive $(\Lambda_R^\vee, \Lambda_R)$ pairing
while admitting the simply connected and adjoint root data:
1. **Perfect pairing characterization**: A $\mathbb{Z}$-bilinear pairing
   $(y, x) \mapsto y^T P x$ on $\mathbb{Z}^r \times \mathbb{Z}^r$ is perfect
   (the induced map $\mathbb{Z}^r \to \mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}^r, \mathbb{Z})$
   is bijective) if and only if $P$ is unimodular ($\det P = 1 \lor \det P = -1$).
2. **Simply connected & adjoint Lusztig root data**: For every Cartan matrix
   $A \in M_r(\mathbb{Z})$ (with $A_{ii} = 2$), both the simply connected root datum
   ($Y = \Lambda_R^\vee$, $X = \Lambda_W$) and the adjoint root datum
   ($Y = \Lambda_W^\vee$, $X = \Lambda_R$) satisfy Lusztig's perfect-pairing axiom,
   and the canonical lattice embeddings intertwine the pairings:
   $\langle A^T y, x \rangle_{\mathrm{ad}} = y^T A x = \langle y, A x \rangle_{\mathrm{sc}}$.
3. **Obstruction for the restricted $(\Lambda_R^\vee, \Lambda_R)$ pairing**:
   The pairing $(y, x) \mapsto y^T A x$ on $\Lambda_R^\vee \times \Lambda_R$ is perfect
   if and only if $\det A = 1 \lor \det A = -1$.
4. **Weyl simple reflections**: For any Lusztig root datum with $A_{ii} = 2$,
   the simple reflections $s_i$ on $X$ and $s_i^\vee$ on $Y$ are involutions
   and are mutually adjoint under the pairing:
   $\langle s_i^\vee y, x \rangle = \langle y, s_i x \rangle$.
5. **Exact Cartan determinant dichotomy**:
   - Type $A_n$ ($n \ge 1$): $\det(C_{A_n}) = n + 1 \ge 2$, so the restricted pairing
     on $\Lambda_R^\vee \times \Lambda_R$ is never perfect for any $n \ge 1$.
   - Type $B_2$ ($\det = 2$) and $D_4$ ($\det = 4$): non-perfect restricted pairing.
   - Type $G_2$ ($\det = 1$) and $F_4$ ($\det = 1$): self-dual ($\Lambda_R = \Lambda_W$),
     so the restricted pairing is perfect.
-/

namespace OMA.S_mo_253109

/-- The $\mathbb{Z}$-bilinear pairing on $\mathbb{Z}^r \times \mathbb{Z}^r$
represented by an integer matrix `P : Matrix (Fin r) (Fin r) ℤ`. -/
def matPairing {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (y x : Fin r → ℤ) : ℤ :=
  ∑ i : Fin r, ∑ j : Fin r, y i * P i j * x j

/-- A matrix pairing `P` on `ℤ^r × ℤ^r` is **perfect** (unimodular) if every
`ℤ`-linear functional `f : (Fin r → ℤ) →ₗ[ℤ] ℤ` is uniquely represented as
`x ↦ matPairing P y x` for some `y : Fin r → ℤ`. -/
def IsPerfectPairing {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  Function.Bijective (fun y : Fin r → ℤ =>
    ({ toFun := fun x => matPairing P y x
       map_add' := fun x₁ x₂ => by
         simp only [matPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]
       map_smul' := fun c x => by
         simp only [matPairing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
         rw [mul_left_comm (y i * P i j) c (x j), ← mul_assoc c] } :
      (Fin r → ℤ) →ₗ[ℤ] ℤ))

/-- A Lusztig root datum of rank `r` for a generalized Cartan matrix `A`:
a perfect pairing `P` on `Y × X = ℤ^r × ℤ^r`, together with simple coroots
`coroot i ∈ Y` and simple roots `root j ∈ X` satisfying `⟨coroot i, root j⟩ = A i j`. -/
structure LusztigRootDatum {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) where
  pairing : Matrix (Fin r) (Fin r) ℤ
  perfect : IsPerfectPairing pairing
  coroot : Fin r → (Fin r → ℤ)
  root : Fin r → (Fin r → ℤ)
  cartan_eq : ∀ i j : Fin r, matPairing pairing (coroot i) (root j) = A i j

/-- Standard basis vector `e_i ∈ ℤ^r`. -/
def stdBasis {r : ℕ} (i : Fin r) : Fin r → ℤ :=
  fun k => if k = i then 1 else 0

/-- Simple reflection `s_i` on the weight lattice `X = ℤ^r` of a root datum. -/
def simpleReflX {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (D : LusztigRootDatum A)
    (i : Fin r) (x : Fin r → ℤ) : Fin r → ℤ :=
  x - matPairing D.pairing (D.coroot i) x • D.root i

/-- Simple reflection `s_i^∨` on the coweight lattice `Y = ℤ^r` of a root datum. -/
def simpleReflY {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (D : LusztigRootDatum A)
    (i : Fin r) (y : Fin r → ℤ) : Fin r → ℤ :=
  y - matPairing D.pairing y (D.root i) • D.coroot i

/-- Cartan matrix of type $A_n$ ($n \times n$ tridiagonal with $2$ on the diagonal
and $-1$ on the super/sub-diagonals). -/
def cartanAn (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i.val = j.val then 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

/-- Cartan matrix of type $B_2$. -/
def cartanB2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- Cartan matrix of type $G_2$. -/
def cartanG2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -3, 2]

/-- Cartan matrix of type $D_4$. -/
def cartanD4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0;
     -1, 2, -1, -1;
     0, -1, 2, 0;
     0, -1, 0, 2]

/-- Cartan matrix of type $F_4$. -/
def cartanF4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0;
     -1, 2, -2, 0;
     0, -1, 2, -1;
     0, 0, -1, 2]

/-- Classification of perfect pairings, existence of simply connected and adjoint
Lusztig root data, Weyl reflection adjointness, and exact Cartan determinant
obstruction for the restricted $(\Lambda_R^\vee, \Lambda_R)$ pairing. -/
theorem main :
    (∀ (r : ℕ) (P : Matrix (Fin r) (Fin r) ℤ),
      IsPerfectPairing P ↔ P.det = 1 ∨ P.det = -1) ∧
    (∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ),
      ∃ (Dsc Dad : LusztigRootDatum A),
        Dsc.pairing = 1 ∧ Dsc.coroot = stdBasis ∧
        Dad.pairing = 1 ∧ Dad.root = stdBasis ∧
        (∀ y x : Fin r → ℤ,
          matPairing Dad.pairing (A.transpose.mulVec y) x = matPairing A y x ∧
          matPairing Dsc.pairing y (A.mulVec x) = matPairing A y x)) ∧
    (∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ),
      (∀ i : Fin r, A i i = 2) →
      ∀ (D : LusztigRootDatum A) (i : Fin r) (y x : Fin r → ℤ),
        simpleReflX D i (simpleReflX D i x) = x ∧
        simpleReflY D i (simpleReflY D i y) = y ∧
        matPairing D.pairing (simpleReflY D i y) x =
          matPairing D.pairing y (simpleReflX D i x)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (cartanAn n).det = (n + 1 : ℤ) ∧ ¬ IsPerfectPairing (cartanAn n)) ∧
    (cartanB2.det = 2 ∧ ¬ IsPerfectPairing cartanB2 ∧
     cartanD4.det = 4 ∧ ¬ IsPerfectPairing cartanD4 ∧
     cartanG2.det = 1 ∧ IsPerfectPairing cartanG2 ∧
     cartanF4.det = 1 ∧ IsPerfectPairing cartanF4) := by
  sorry

end OMA.S_mo_253109
