import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# MathOverflow 173009: What is the determinant of Poincaré duality?

Formalizes the Knudsen–Mumford alternating determinant of a bounded cochain complex of
finite-dimensional vector spaces, the comparison between the Poincaré duality determinants
$|D_E|$ and $|D_{|E|}|$ for a rank-$r$ local system $E$ and its determinant line bundle
$|E| = \Lambda^{\mathrm{top}} E$, and the shifted-dual / Milnor duality identities in odd
dimension:
1. Functoriality of the complex determinant $|D| = \prod_{i=0}^m (\det D^i)^{(-1)^i}$ under
   identity, composition, and transposition.
2. Exact factorization $|D_E| = |D_{\mathbb{K}}|^r \cdot \prod_{i=0}^m (\det M_i)^{(-1)^i c_i}$
   for the Kronecker-twisted complex $C^\bullet(X, E)$ (reducing to
   $|D_{\mathbb{K}}|^r \cdot (\det M_0)^{\chi(C^\bullet)}$ for constant monodromy $M_0$),
   yielding the exact comparison formula
   $$|D_E| = |D_{\mathbb{K}}|^{r - 1} \cdot |D_{|E|}|$$
   for all $r \ge 1$ (so $|D_E| = |D_{|E|}|$ whenever $|D_{\mathbb{K}}| = 1$).
3. The shifted-dual sign law $(-1)^i \cdot (-1) = (-1)^{m+1} (-1)^{m-i}$ explaining the
   exponent $(-1)^{1 - \dim X}$ on $|C^\bullet(X, E^*)|^{(-1)^{1 - \dim X}}$, vanishing of
   $\chi(C^\bullet)$ for Poincaré-symmetric cell counts in odd dimension $m$, and Milnor's
   determinant duality $|D|^2 = 1$ (resp. $|D|^4 = 1$ for signed duality
   $(\det D^{m-i})^2 = (\det D^i)^2$) in odd dimension $m$.
-/

namespace OMA.S_mo_173009

/-- Euler characteristic `χ(C^•) = ∑_{i=0}^m (-1)^i c_i` of a bounded complex of length `m`. -/
def complexEulerChar {m : ℕ} (c : Fin (m + 1) → ℕ) : ℤ :=
  ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)

/-- Alternating determinant `|D| = ∏_{i=0}^m (det D_i)^{(-1)^i}` of a complex endomorphism `D`. -/
def complexDet {K : Type*} [Field K] {m : ℕ} {c : Fin (m + 1) → ℕ}
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K) : K :=
  ∏ i : Fin (m + 1), (D i).det ^ ((-1 : ℤ) ^ (i : ℕ))

/-- Kronecker-twisted operator `D_E` on `C^•(X, E)` for a rank-`r` local system with transition
    matrices `M_i ∈ M_r(K)`. -/
def twistByLocalSystem {K : Type*} [Field K] {m r : ℕ} {c : Fin (m + 1) → ℕ}
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) :
    ∀ i : Fin (m + 1), Matrix (Fin (c i) × Fin r) (Fin (c i) × Fin r) K :=
  fun i => Matrix.kroneckerMap (· * ·) (D i) (M i)

/-- Determinant-bundle twisted operator `D_{|E|}` on `C^•(X, Λ^top E)` (rank `1`, scalar `det M_i`). -/
def twistByDetBundle {K : Type*} [Field K] {m r : ℕ} {c : Fin (m + 1) → ℕ}
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) :
    ∀ i : Fin (m + 1), Matrix (Fin (c i) × Fin 1) (Fin (c i) × Fin 1) K :=
  fun i => Matrix.kroneckerMap (· * ·) (D i) (fun _ _ => (M i).det)

/-- Alternating determinant `|T| = ∏_{i=0}^m (det T_i)^{(-1)^i}` of a twisted complex operator. -/
def twistedComplexDet {K : Type*} [Field K] {m r : ℕ} {c : Fin (m + 1) → ℕ}
    (T : ∀ i : Fin (m + 1), Matrix (Fin (c i) × Fin r) (Fin (c i) × Fin r) K) : K :=
  ∏ i : Fin (m + 1), (T i).det ^ ((-1 : ℤ) ^ (i : ℕ))

/-- Comparison of the Poincaré duality determinants `|D_E|` and `|D_{|E|}|`, functoriality of
    complex determinants, and odd-dimensional Milnor duality. -/
theorem main :
    -- (1) Functoriality of the complex determinant (identity, composition, transpose)
    (∀ {K : Type} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ),
      complexDet (fun i => (1 : Matrix (Fin (c i)) (Fin (c i)) K)) = 1 ∧
      (∀ (A B : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K),
        complexDet (fun i => A i * B i) = complexDet A * complexDet B) ∧
      (∀ (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K),
        complexDet (fun i => (D i).transpose) = complexDet D)) ∧
    -- (2) Exact factorization of |D_E| and exact comparison |D_E| = |D|^{r-1} * |D_{|E|}|
    (∀ {K : Type} [Field K] {m r : ℕ} (c : Fin (m + 1) → ℕ)
      (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
      (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K),
      twistedComplexDet (twistByLocalSystem D M) =
        (complexDet D) ^ r * ∏ i : Fin (m + 1), (M i).det ^ ((-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) ∧
      (1 ≤ r →
        twistedComplexDet (twistByLocalSystem D M) =
          (complexDet D) ^ (r - 1) * twistedComplexDet (twistByDetBundle D M))) ∧
    -- (3) Constant monodromy specialization: |D_E| = |D|^r * (det M_0)^{χ(C^•)}
    (∀ {K : Type} [Field K] {m r : ℕ} (c : Fin (m + 1) → ℕ)
      (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
      (M₀ : Matrix (Fin r) (Fin r) K),
      M₀.det ≠ 0 →
      twistedComplexDet (twistByLocalSystem D (fun _ => M₀)) =
        (complexDet D) ^ r * M₀.det ^ (complexEulerChar c)) ∧
    -- (4) Shifted-dual exponent, odd-dim Euler characteristic vanishing, and Milnor duality
    ((∀ (m : ℕ) (i : Fin (m + 1)),
        (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) =
          (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ)) ∧
     (∀ (m : ℕ) (c : Fin (m + 1) → ℕ), m % 2 = 1 →
        (∀ i : Fin (m + 1), c (Fin.rev i) = c i) → complexEulerChar c = 0) ∧
     (∀ {K : Type} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
        (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K),
        m % 2 = 1 → (∀ i, (D i).det ≠ 0) →
        (∀ i : Fin (m + 1), (D (Fin.rev i)).det = (D i).det) →
        (complexDet D) ^ 2 = 1) ∧
     (∀ {K : Type} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
        (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K),
        m % 2 = 1 → (∀ i, (D i).det ≠ 0) →
        (∀ i : Fin (m + 1), (D (Fin.rev i)).det ^ 2 = (D i).det ^ 2) →
        (complexDet D) ^ 4 = 1)) := by
  sorry

end OMA.S_mo_173009
