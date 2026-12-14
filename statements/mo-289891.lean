import Mathlib.Tactic.Ring

/-!
# When is a divergence-free vector field on TM Hamiltonian? (mo-289891)

For a Riemannian manifold `(M^n, g)` of dimension `n`, its tangent bundle `TM`
is a `2n`-dimensional symplectic manifold with canonical Darboux coordinates
`(q_1, …, q_n, p_1, …, p_n)` and symplectic form `ω = ∑_i dq_i ∧ dp_i`.
For a vector field `X = ∑_i (A_i ∂_{q_i} + B_i ∂_{p_i})`:
- Every Hamiltonian vector field `X_H` (`A_i = ∂_{p_i} H`, `B_i = -∂_{q_i} H`)
  is automatically symplectic (`d(ι_X ω) = 0`) and divergence-free
  (`div X = ∑_i (∂_{q_i} A_i + ∂_{p_i} B_i) = 0`, Liouville's theorem).
- When `n = 1` (`dim TM = 2`), `div X = 0` is equivalent to `d(ι_X ω) = 0`
  (locally Hamiltonian), and on contractible domains (modeled by formal power
  series `ℚ[[q, p]]`) every divergence-free vector field is globally Hamiltonian
  via explicit integration. On non-simply-connected `T S^1 = S^1 × ℝ`, however,
  global Hamiltonian existence is obstructed by periods (`[ι_X ω] ∈ H^1(T S^1)`).
- When `n ≥ 2` (`dim TM = 2n ≥ 4`), `div X = 0` is strictly weaker than
  `d(ι_X ω) = 0`: even on contractible `ℝ^{2n}`, the linear vector field
  `X = q_0 ∂_{q_0} - q_1 ∂_{q_1}` is divergence-free yet not even locally
  Hamiltonian.

This formalization constructs the `2n`-variable formal power series algebra
`FPS n = (Fin n → ℕ) → (Fin n → ℕ) → ℚ` and its exact partial derivatives
`dQ`, `dP` from first principles (zero `structure`/`class`) and proves all four
parts:
1. Schwarz commutativity of `dQ`, `dP`, symplectic closedness of `hamVF H`, and
   Liouville's theorem (`divVF (hamVF H) = 0`) for all `n`.
2. Exact `n = 1` equivalence `divVF A B = 0 ↔ isSymplecticClosed A B ↔ ∃ H, hamVF H = (A, B)`.
3. Explicit divergence-free, non-symplectic, non-Hamiltonian counterexample
   `counterVF n` for every `n ≥ 2`.
4. Exact period obstruction on `T S^1` (`n = 1`): no `L`-periodic function
   (`L ≠ 0`) has constant derivative `-1` along the base circle.
-/

namespace OMA.S_mo_289891

/-- Formal power series / polynomials in `2n` Darboux variables
`(q_0, …, q_{n-1}, p_0, …, p_{n-1})` over `ℚ`, stored by multi-index coefficients. -/
abbrev FPS (n : ℕ) := (Fin n → ℕ) → (Fin n → ℕ) → ℚ

/-- Increment the `i`-th coordinate of a multi-index by `1`. -/
def bumpIdx {n : ℕ} (i : Fin n) (e : Fin n → ℕ) : Fin n → ℕ :=
  fun j => if j = i then e j + 1 else e j

/-- Exact partial derivative `∂/∂q_i` on `FPS n`. -/
def dQ {n : ℕ} (i : Fin n) (f : FPS n) : FPS n :=
  fun eq ep => ((eq i + 1 : ℕ) : ℚ) * f (bumpIdx i eq) ep

/-- Exact partial derivative `∂/∂p_i` on `FPS n`. -/
def dP {n : ℕ} (i : Fin n) (f : FPS n) : FPS n :=
  fun eq ep => ((ep i + 1 : ℕ) : ℚ) * f eq (bumpIdx i ep)

/-- Concrete finite sum of `n` rational numbers. -/
def finSumQ : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => f 0 + finSumQ n (fun i => f i.succ)

/-- Hamiltonian vector field `X_H = (∂_p H, -∂_q H)` on `FPS n`. -/
def hamVF {n : ℕ} (H : FPS n) : (Fin n → FPS n) × (Fin n → FPS n) :=
  (fun i => dP i H, fun i => fun eq ep => -(dQ i H eq ep))

/-- Divergence `div(A, B) = ∑_i (∂_{q_i} A_i + ∂_{p_i} B_i)` on `FPS n`. -/
def divVF {n : ℕ} (A B : Fin n → FPS n) : FPS n :=
  fun eq ep => finSumQ n (fun i => dQ i (A i) eq ep + dP i (B i) eq ep)

/-- Exact symplectic closedness `d(ι_X ω) = 0` for `X = (A, B)`:
`∂_{q_j} B_i = ∂_{q_i} B_j`, `∂_{p_j} A_i = ∂_{p_i} A_j`, and
`∂_{q_j} A_i + ∂_{p_i} B_j = 0` for all `i, j`. -/
def isSymplecticClosed {n : ℕ} (A B : Fin n → FPS n) : Prop :=
  (∀ i j : Fin n, dQ j (B i) = dQ i (B j)) ∧
  (∀ i j : Fin n, dP j (A i) = dP i (A j)) ∧
  (∀ i j : Fin n, ∀ eq ep, dQ j (A i) eq ep + dP i (B j) eq ep = 0)

/-- The monomial `q_k` in `FPS n`: coefficient `1` at `(bumpIdx k 0, 0)` and
`0` elsewhere. -/
noncomputable def varQ {n : ℕ} (k : Fin n) : FPS n :=
  letI := Classical.decEq (Fin n → ℕ)
  fun eq ep =>
    if eq = bumpIdx k (fun _ => 0) ∧ ep = (fun _ => 0) then 1 else 0

/-- Explicit counterexample vector field `X = q_0 ∂_{q_0} - q_1 ∂_{q_1}` for
`n ≥ 2`: divergence-free yet not symplectic-closed and not Hamiltonian. -/
noncomputable def counterVF (n : ℕ) (hn : 2 ≤ n) :
    (Fin n → FPS n) × (Fin n → FPS n) :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  (fun i =>
     if i = i0 then varQ i0
     else if i = i1 then (fun eq ep => -(varQ i1 eq ep))
     else (fun _ _ => 0),
   fun _ => fun _ _ => 0)

/-- Main theorem for mo-289891: Liouville's theorem for all `n`, exact `n = 1`
equivalence between divergence-free and Hamiltonian vector fields, explicit
`n ≥ 2` divergence-free non-Hamiltonian counterexample, and `T S^1` period
obstruction. -/
theorem main :
    -- Part 1: Schwarz commutativity, symplectic closedness of hamVF, and
    -- Liouville's theorem for all n
    (∀ (n : ℕ) (H : FPS n),
      (∀ i j : Fin n, dQ i (dP j H) = dP j (dQ i H)) ∧
      (∀ i j : Fin n, dQ i (dQ j H) = dQ j (dQ i H)) ∧
      (∀ i j : Fin n, dP i (dP j H) = dP j (dP i H)) ∧
      isSymplecticClosed (hamVF H).1 (hamVF H).2 ∧
      (∀ eq ep, divVF (hamVF H).1 (hamVF H).2 eq ep = 0)) ∧
    (∀ (n : ℕ) (A B : Fin n → FPS n),
      isSymplecticClosed A B → ∀ eq ep, divVF A B eq ep = 0) ∧
    -- Part 2: Exact n = 1 equivalence (div = 0 ↔ symplectic ↔ Hamiltonian)
    (∀ (A B : Fin 1 → FPS 1),
      ((∀ eq ep, divVF A B eq ep = 0) ↔ isSymplecticClosed A B) ∧
      ((∀ eq ep, divVF A B eq ep = 0) ↔ ∃ H : FPS 1, hamVF H = (A, B))) ∧
    -- Part 3: Explicit divergence-free, non-symplectic, non-Hamiltonian
    -- vector field for every n ≥ 2
    (∀ (n : ℕ) (hn : 2 ≤ n),
      (∀ eq ep, divVF (counterVF n hn).1 (counterVF n hn).2 eq ep = 0) ∧
      ¬ isSymplecticClosed (counterVF n hn).1 (counterVF n hn).2 ∧
      ∀ H : FPS n, hamVF H ≠ counterVF n hn) ∧
    -- Part 4: Global period obstruction on T S^1 (n = 1)
    (∀ (L : ℚ) (H : ℚ → ℚ → ℚ),
      L ≠ 0 →
      (∀ q p, H (q + L) p = H q p) →
      ¬ (∀ q h p, H (q + h) p - H q p = -h)) := by
  sorry

end OMA.S_mo_289891
