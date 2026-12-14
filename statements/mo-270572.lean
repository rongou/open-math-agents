import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_270572

/-- Finite sum of an integer-valued function on `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Integer `n × n` matrices. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

/-- Matrix multiplication. -/
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => finSum (fun k : Fin n => A i k * B k j)

/-- Matrix transpose. -/
def matTrans {n : Nat} (A : Mat n) : Mat n :=
  fun i j => A j i

/-- Matrix negation. -/
def matNeg {n : Nat} (A : Mat n) : Mat n :=
  fun i j => -(A i j)

/-- Matrix subtraction. -/
def matSub {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => A i j - B i j

/-- Lie bracket `[A, B] = A B - B A`. -/
def matBracket {n : Nat} (A B : Mat n) : Mat n :=
  matSub (matMul A B) (matMul B A)

/-- Matrix trace. -/
def matTrace {n : Nat} (A : Mat n) : Int :=
  finSum (fun i : Fin n => A i i)

/-- The `2r × 2r` skew-symmetric anti-diagonal block matrix
    `J_{2r} = [[0, D_r], [-D_r, 0]]`, where `D_r` is the `r × r` anti-diagonal matrix of 1s. -/
def sympJ (r : Nat) : Mat (2 * r) :=
  fun i j =>
    if i.val < r then
      if j.val ≥ r ∧ i.val + (j.val - r) + 1 = r then 1 else 0
    else
      if j.val < r ∧ (i.val - r) + j.val + 1 = r then -1 else 0

/-- Orthogonal outer involution `σ_0(A) = -A^T` on `Mat (2r)`. -/
def sigma0 (r : Nat) (A : Mat (2 * r)) : Mat (2 * r) :=
  matNeg (matTrans A)

/-- Symplectic outer involution `τ_0(A) = -J_{2r} A^T J_{2r}^{-1} = J_{2r} A^T J_{2r}`
    (since `J_{2r}^2 = -I_{2r}`). -/
def tau0 (r : Nat) (A : Mat (2 * r)) : Mat (2 * r) :=
  matMul (matMul (sympJ r) (matTrans A)) (sympJ r)

/-- Sign `(-1)^k` for integer degree `k`. -/
def paritySign (k : Int) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Scalar multiplication of a matrix by an integer. -/
def matScale {n : Nat} (c : Int) (A : Mat n) : Mat n :=
  fun i j => c * A i j

/-- Matrix Laurent polynomial represented as a finite list of `(degree, coefficient matrix)` terms. -/
abbrev LaurentPoly (n : Nat) := List (Int × Mat n)

/-- Loop involution `σ(A(t)) = -A(-t)^T` on matrix Laurent polynomials. -/
def sigmaLoop (r : Nat) (P : LaurentPoly (2 * r)) : LaurentPoly (2 * r) :=
  P.map (fun term => (term.1, matScale (paritySign term.1) (sigma0 r term.2)))

/-- Loop involution `τ(A(t)) = -J_{2r} A(-t)^T J_{2r}^{-1}` on matrix Laurent polynomials. -/
def tauLoop (r : Nat) (P : LaurentPoly (2 * r)) : LaurentPoly (2 * r) :=
  P.map (fun term => (term.1, matScale (paritySign term.1) (tau0 r term.2)))

/-- Inner sum for the affine Kac-Moody 2-cocycle `Res_{t=0} tr(P'(t) Q(t))`. -/
def cocycleTerm {n : Nat} (term : Int × Mat n) : LaurentPoly n → Int
  | [] => 0
  | q :: qs =>
      (if term.1 + q.1 = 0 then term.1 * matTrace (matMul term.2 q.2) else 0) +
      cocycleTerm term qs

/-- Affine Kac-Moody 2-cocycle `ω(P, Q) = Res_{t=0} tr(P'(t) Q(t)) = ∑_{k} k · tr(P_k Q_{-k})`. -/
def affineCocycle {n : Nat} : LaurentPoly n → LaurentPoly n → Int
  | [], _ => 0
  | p :: ps, Q => cocycleTerm p Q + affineCocycle ps Q

/-- Untwisted affine Cartan matrix `A(Ã_{2r-1})` of size `2r × 2r` (for `r ≥ 2`). -/
def untwistedCartan (r : Nat) : Mat (2 * r) :=
  fun i j =>
    if i.val = j.val then 2
    else if (i.val + 1) % (2 * r) = j.val ∨ (j.val + 1) % (2 * r) = i.val then -1
    else 0

/-- Twisted affine Cartan matrix `C(A_{2r-1}^{(2)})` of size `(r + 1) × (r + 1)` (for `r ≥ 2`). -/
def twistedCartan (r : Nat) : Mat (r + 1) :=
  fun i j =>
    if i.val = j.val then 2
    else if r = 2 then
      if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) then -2
      else if (i.val = 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) then -1
      else 0
    else
      if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) then -1
      else if (i.val = 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) then -1
      else if i.val = r - 1 ∧ j.val = r then -2
      else if i.val = r ∧ j.val = r - 1 then -1
      else if 2 ≤ i.val ∧ i.val ≤ r - 1 ∧ 2 ≤ j.val ∧ j.val ≤ r - 1 ∧
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) then -1
      else 0

/-- Simple coroot embedding `M_τ` of `A_{2r-1}^{(2)}` into `Ã_{2r-1}` for the `τ`-involution:
    `β_0^∨ = 2α_0^∨ + α_1^∨ + α_{2r-1}^∨`,
    `β_i^∨ = α_i^∨ + α_{2r-i}^∨` (`1 ≤ i ≤ r - 1`),
    `β_r^∨ = α_r^∨`. -/
def corootEmbTau (r : Nat) (i : Fin (r + 1)) (j : Fin (2 * r)) : Int :=
  if i.val = 0 then
    if j.val = 0 then 2
    else if j.val = 1 ∨ j.val = 2 * r - 1 then 1
    else 0
  else if i.val < r then
    if j.val = i.val ∨ j.val = 2 * r - i.val then 1 else 0
  else
    if j.val = r then 1 else 0

/-- Simple root restriction `R_τ` of `A_{2r-1}^{(2)}` from `Ã_{2r-1}` for the `τ`-involution:
    `β_0 = α_0 + α_1`, `β_i = α_i` (`1 ≤ i ≤ r`). -/
def rootResTau (r : Nat) (i : Fin (r + 1)) (j : Fin (2 * r)) : Int :=
  if i.val = 0 then
    if j.val = 0 ∨ j.val = 1 then 1 else 0
  else
    if j.val = i.val then 1 else 0

/-- Simple coroot embedding `M_σ` of `A_{2r-1}^{(2)}` into `Ã_{2r-1}` for the `σ`-involution:
    `β_0^∨ = α_{r-1}^∨ + 2α_r^∨ + α_{r+1}^∨`,
    `β_i^∨ = α_{r-i}^∨ + α_{r+i}^∨` (`1 ≤ i ≤ r - 1`),
    `β_r^∨ = α_0^∨`. -/
def corootEmbSigma (r : Nat) (i : Fin (r + 1)) (j : Fin (2 * r)) : Int :=
  if i.val = 0 then
    if j.val = r then 2
    else if j.val = r - 1 ∨ j.val = r + 1 then 1
    else 0
  else if i.val < r then
    if j.val = r - i.val ∨ j.val = r + i.val then 1 else 0
  else
    if j.val = 0 then 1 else 0

/-- Simple root restriction `R_σ` of `A_{2r-1}^{(2)}` from `Ã_{2r-1}` for the `σ`-involution
    (shifted by half-turn `+r mod 2r` from `R_τ`). -/
def rootResSigma (r : Nat) (i : Fin (r + 1)) (j : Fin (2 * r)) : Int :=
  if i.val = 0 then
    if j.val = r ∨ j.val = r + 1 then 1 else 0
  else if i.val < r then
    if j.val = r + i.val then 1 else 0
  else
    if j.val = 0 then 1 else 0

/-- Induced pairing `⟨β_i^∨, β_j⟩ = (M · A(Ã_{2r-1}) · R^T)_{i, j}`. -/
def pairedCartan (r : Nat)
    (M R : Fin (r + 1) → Fin (2 * r) → Int) (i j : Fin (r + 1)) : Int :=
  finSum (fun k : Fin (2 * r) =>
    M i k * finSum (fun l : Fin (2 * r) => untwistedCartan r k l * R j l))

/-- Untwisted canonical central element `c = ∑_{j=0}^{2r-1} α_j^∨` (all coefficients `1`). -/
def untwistedCentral (r : Nat) : Fin (2 * r) → Int :=
  fun _ => 1

/-- Kac coroot labels `(a_0^∨, a_1^∨, ..., a_r^∨) = (1, 1, 2, ..., 2)` for `A_{2r-1}^{(2)}`. -/
def kacCorootLabels (r : Nat) (i : Fin (r + 1)) : Int :=
  if i.val < 2 then 1 else 2

/-- Image of the twisted canonical central element `c_twisted = ∑_i a_i^∨ β_i^∨` inside the
    untwisted coroot lattice `⨁_{j=0}^{2r-1} ℤ α_j^∨`. -/
def embeddedCentral (r : Nat) (M : Fin (r + 1) → Fin (2 * r) → Int) (j : Fin (2 * r)) : Int :=
  finSum (fun i : Fin (r + 1) => kacCorootLabels r i * M i j)

/-- Left nullvector condition `v^T · A = 0` for a square matrix `A`. -/
def IsLeftNull {n : Nat} (A : Mat n) (v : Fin n → Int) : Prop :=
  ∀ j : Fin n, finSum (fun i : Fin n => v i * A i j) = 0

/-- Main theorem for MO 270572 (The normalized form and canonical central element for the
    twisted Kac-Moody algebras `L(sl_{2r}, σ)` and `L(sl_{2r}, τ)`):
    1. For every `r ≥ 1`, both `σ_0(A) = -A^T` and `τ_0(A) = -J_{2r} A^T J_{2r}^{-1}` are
       Lie algebra involutions on `Mat (2r)` preserving `sl_{2r}` (trace zero) and the
       trace form `tr(AB)`, and their loop lifts `σ(A(t)) = σ_0(A(-t))` and
       `τ(A(t)) = τ_0(A(-t))` are involutions preserving the affine Kac-Moody 2-cocycle
       `ω(P, Q) = Res_{t=0} tr(P'(t) Q(t))`.
    2. For every `r ≥ 2`, both the `τ`-embedding (`sp_{2r} ⊂ sl_{2r}`) and the `σ`-embedding
       (`so_{2r} ⊂ sl_{2r}`) induce the exact same twisted affine Cartan matrix `C(A_{2r-1}^{(2)})`.
    3. For every `r ≥ 2`, `untwistedCentral r` generates the 1-dimensional left nullspace of
       `A(Ã_{2r-1})`, `kacCorootLabels r = (1, 1, 2, ..., 2)` generates the 1-dimensional left
       nullspace of `C(A_{2r-1}^{(2)})`, and BOTH twisted embeddings yield the exact same
       canonical central element `c_twisted = 2 c` (twice the untwisted canonical central element).
    4. Non-degenerate concrete witness and contrast at `r = 2` (`sl_4`): there exists a
       traceless `4 × 4` matrix fixed by `σ_0` (`so_4`) but not by `τ_0` (`sp_4`), showing
       `σ_0 ≠ τ_0`, yet both twisted canonical central elements coincide and equal `2c ≠ c`
       (and `2c ≠ 0`). -/
theorem main :
    (∀ r : Nat, r ≥ 1 →
      (∀ A : Mat (2 * r), sigma0 r (sigma0 r A) = A ∧ tau0 r (tau0 r A) = A) ∧
      (∀ A B : Mat (2 * r),
        sigma0 r (matBracket A B) = matBracket (sigma0 r A) (sigma0 r B) ∧
        tau0 r (matBracket A B) = matBracket (tau0 r A) (tau0 r B)) ∧
      (∀ A : Mat (2 * r), matTrace A = 0 →
        matTrace (sigma0 r A) = 0 ∧ matTrace (tau0 r A) = 0) ∧
      (∀ A B : Mat (2 * r),
        matTrace (matMul (sigma0 r A) (sigma0 r B)) = matTrace (matMul A B) ∧
        matTrace (matMul (tau0 r A) (tau0 r B)) = matTrace (matMul A B)) ∧
      (∀ P : LaurentPoly (2 * r),
        sigmaLoop r (sigmaLoop r P) = P ∧ tauLoop r (tauLoop r P) = P) ∧
      (∀ P Q : LaurentPoly (2 * r),
        affineCocycle (sigmaLoop r P) (sigmaLoop r Q) = affineCocycle P Q ∧
        affineCocycle (tauLoop r P) (tauLoop r Q) = affineCocycle P Q)) ∧
    (∀ r : Nat, r ≥ 2 →
      (∀ i j : Fin (r + 1),
        pairedCartan r (corootEmbTau r) (rootResTau r) i j = twistedCartan r i j) ∧
      (∀ i j : Fin (r + 1),
        pairedCartan r (corootEmbSigma r) (rootResSigma r) i j = twistedCartan r i j)) ∧
    (∀ r : Nat, ∀ hr : r ≥ 2,
      IsLeftNull (untwistedCartan r) (untwistedCentral r) ∧
      (∀ v : Fin (2 * r) → Int, IsLeftNull (untwistedCartan r) v →
        ∀ j : Fin (2 * r), v j = v ⟨0, Nat.mul_pos (Nat.succ_pos 1) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hr)⟩) ∧
      IsLeftNull (twistedCartan r) (kacCorootLabels r) ∧
      (∀ w : Fin (r + 1) → Int, IsLeftNull (twistedCartan r) w →
        ∀ i : Fin (r + 1), w i = w ⟨0, Nat.zero_lt_succ r⟩ * kacCorootLabels r i) ∧
      (∀ j : Fin (2 * r),
        embeddedCentral r (corootEmbTau r) j = 2 * untwistedCentral r j ∧
        embeddedCentral r (corootEmbSigma r) j = 2 * untwistedCentral r j)) ∧
    ((∃ X : Mat 4, matTrace X = 0 ∧ sigma0 2 X = X ∧ tau0 2 X ≠ X) ∧
      embeddedCentral 2 (corootEmbSigma 2) = embeddedCentral 2 (corootEmbTau 2) ∧
      embeddedCentral 2 (corootEmbSigma 2) ≠ untwistedCentral 2 ∧
      embeddedCentral 2 (corootEmbTau 2) ≠ fun _ => 0) := by
  sorry

end OMA.S_mo_270572
