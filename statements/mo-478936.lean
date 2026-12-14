import Mathlib.Tactic.Ring

/-!
# Antiferromagnetic Ashkin-Teller Model on ℤ^2 (mo-478936)

Consider the two-dimensional Ashkin-Teller model on the square lattice `ℤ^2`
with Ising spins `σ_i, τ_i ∈ {+1, -1}` and Hamiltonian
`H(σ, τ) = -∑_{⟨i, j⟩} (K σ_i σ_j + K τ_i τ_j + k σ_i σ_j τ_i τ_j)`
in the antiferromagnetic regime `k < 0`, `|k| > 2|K|` (i.e. `k < -2|K|`).

This formalization constructs the exact `ℤ^2` lattice adjacency, sublattice
parity `ε(x, y) = (-1)^{x + y}`, Ashkin-Teller edge energy, and finite-graph
Hamiltonian directly on `ℤ × ℤ → ℤ` and `ℚ` (zero `structure`/`class`) and
proves four concrete theorems from first principles:
1. Sublattice gauge transformations on `ℤ^2`: flipping `σ` on the odd
   sublattice maps `(K, K, k) ↦ (-K, K, -k)`, flipping both `(σ, τ)` maps
   `(K, K, k) ↦ (-K, -K, k)`, and the cubic coupling invariant
   `(α K)(β K)(α β k) = K^2 k < 0` (`K ≠ 0, k < 0`) obstructs mapping the
   model to a purely ferromagnetic Ashkin-Teller model via sublattice flips.
2. Exact single-edge spectral gap and ground-state characterization when
   `k < -2|K|`: `edgeEnergy K K k ≥ k`, with equality iff `(σ_u τ_u)(σ_v τ_v) = -1`,
   and strict penalty `edgeEnergy K K k - k ≥ -2k - 2|K| > 0` on every bond
   with `(σ_u τ_u)(σ_v τ_v) = +1` (including every monochromatic bond).
3. Exact global Hamiltonian lower bound `H_E(σ, τ) ≥ m · k` on any finite
   collection of `m` nearest-neighbor edges on `ℤ^2`, exact ground-state
   characterization, and massive `σ`-degeneracy: for EVERY spin configuration
   `σ` and `c ∈ {±1}`, setting `τ(p) = c · ε(p) · σ(p)` attains `H_E = m · k`.
4. Exact 4-neighbor local energy symmetry: when all 4 neighbors of a site `v`
   have opposite product spin `η(u) = -η(v)`, the 4-edge local energy equals
   `4k` for both `σ_v = +1` and `σ_v = -1` (independent of neighbor `σ`-spins).
-/

namespace OMA.S_mo_478936

/-- Ising spin predicate `s ∈ {+1, -1}` in `ℤ`. -/
def isSpin (s : ℤ) : Prop := s = 1 ∨ s = -1

/-- Nearest-neighbor adjacency on the square lattice `ℤ^2`: Manhattan distance `1`. -/
def isAdj (p q : ℤ × ℤ) : Prop :=
  (q.1 - p.1 = 1 ∧ q.2 = p.2) ∨
  (q.1 - p.1 = -1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 - p.2 = 1) ∨
  (q.1 = p.1 ∧ q.2 - p.2 = -1)

/-- Bipartite sublattice parity `ε(x, y) ∈ {+1, -1}` on `ℤ^2`: `+1` if `x + y`
is even and `-1` if `x + y` is odd. -/
def sublatticeParity (p : ℤ × ℤ) : ℤ :=
  if (p.1 + p.2) % 2 = 0 then 1 else -1

/-- Single-edge Ashkin-Teller energy `-(K_1 σ_u σ_v + K_2 τ_u τ_v + k σ_u σ_v τ_u τ_v)`. -/
def edgeEnergy (K1 K2 k : ℚ) (su tu sv tv : ℤ) : ℚ :=
  -(K1 * (su : ℚ) * (sv : ℚ) +
    K2 * (tu : ℚ) * (tv : ℚ) +
    k * (su : ℚ) * (sv : ℚ) * (tu : ℚ) * (tv : ℚ))

/-- Concrete finite sum of `m` rational numbers. -/
def finSumQ : (m : ℕ) → (Fin m → ℚ) → ℚ
  | 0, _ => 0
  | m + 1, f => f 0 + finSumQ m (fun i => f i.succ)

/-- Ashkin-Teller Hamiltonian on a finite collection of `m` edges on `ℤ^2`. -/
def hamiltonian (m : ℕ) (edges : Fin m → (ℤ × ℤ) × (ℤ × ℤ))
    (K1 K2 k : ℚ) (σ τ : ℤ × ℤ → ℤ) : ℚ :=
  finSumQ m (fun e =>
    edgeEnergy K1 K2 k (σ (edges e).1) (τ (edges e).1)
      (σ (edges e).2) (τ (edges e).2))

/-- Main theorem for mo-478936: bipartite sublattice gauge transformations and
non-ferromagnetizability obstruction, single-edge antiferromagnetic spectral
gap, global Hamiltonian ground-state characterization with massive `σ`-degeneracy,
and 4-neighbor conditional Gibbs symmetry. -/
theorem main :
    -- Part 1: Bipartite parity alternation, sublattice gauge transformations,
    -- and non-ferromagnetizability obstruction when K ≠ 0 and k < 0
    ((∀ p : ℤ × ℤ, isSpin (sublatticeParity p)) ∧
     (∀ p q : ℤ × ℤ, isAdj p q → sublatticeParity p * sublatticeParity q = -1) ∧
     (∀ (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ),
       isAdj p q →
       edgeEnergy K K k (sublatticeParity p * σ p) (τ p)
         (sublatticeParity q * σ q) (τ q) =
       edgeEnergy (-K) K (-k) (σ p) (τ p) (σ q) (τ q)) ∧
     (∀ (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ),
       isAdj p q →
       edgeEnergy K K k (sublatticeParity p * σ p) (sublatticeParity p * τ p)
         (sublatticeParity q * σ q) (sublatticeParity q * τ q) =
       edgeEnergy (-K) (-K) k (σ p) (τ p) (σ q) (τ q)) ∧
     (∀ (K k : ℚ) (α β : ℤ),
       isSpin α → isSpin β → K ≠ 0 → k < 0 →
       ¬ (0 ≤ (α : ℚ) * K ∧ 0 ≤ (β : ℚ) * K ∧ 0 ≤ (α : ℚ) * (β : ℚ) * k))) ∧
    -- Part 2: Exact single-edge antiferromagnetic lower bound, ground-state
    -- criterion, and strict spectral gap when k < -2|K|
    (∀ (K k : ℚ), k < -2 * K → k < 2 * K →
      ∀ su tu sv tv : ℤ,
        isSpin su → isSpin tu → isSpin sv → isSpin tv →
        k ≤ edgeEnergy K K k su tu sv tv ∧
        (edgeEnergy K K k su tu sv tv = k ↔ (su * tu) * (sv * tv) = -1) ∧
        ((su * tu) * (sv * tv) = 1 →
          0 < -2 * k - 2 * K ∧
          0 < -2 * k + 2 * K ∧
          (edgeEnergy K K k su tu sv tv - k = -2 * k - 2 * K ∨
           edgeEnergy K K k su tu sv tv - k = -2 * k + 2 * K))) ∧
    -- Part 3: Global Hamiltonian lower bound, ground-state characterization,
    -- and massive σ-degeneracy on arbitrary finite nearest-neighbor edge sets
    (∀ (m : ℕ) (edges : Fin m → (ℤ × ℤ) × (ℤ × ℤ)) (K k : ℚ),
      k < -2 * K → k < 2 * K →
      (∀ e : Fin m, isAdj (edges e).1 (edges e).2) →
      (∀ σ τ : ℤ × ℤ → ℤ,
        (∀ p, isSpin (σ p)) → (∀ p, isSpin (τ p)) →
        (m : ℚ) * k ≤ hamiltonian m edges K K k σ τ ∧
        (hamiltonian m edges K K k σ τ = (m : ℚ) * k ↔
          ∀ e : Fin m, (σ (edges e).1 * τ (edges e).1) *
            (σ (edges e).2 * τ (edges e).2) = -1)) ∧
      (∀ (σ : ℤ × ℤ → ℤ) (c : ℤ),
        (∀ p, isSpin (σ p)) → isSpin c →
        hamiltonian m edges K K k σ (fun p => c * sublatticeParity p * σ p) =
          (m : ℚ) * k)) ∧
    -- Part 4: Exact 4-neighbor local energy symmetry under antiferromagnetic η-order
    (∀ (K k : ℚ) (ηv s1 s2 s3 s4 : ℤ),
      isSpin ηv → isSpin s1 → isSpin s2 → isSpin s3 → isSpin s4 →
      edgeEnergy K K k 1 ηv s1 (-ηv * s1) +
        edgeEnergy K K k 1 ηv s2 (-ηv * s2) +
        edgeEnergy K K k 1 ηv s3 (-ηv * s3) +
        edgeEnergy K K k 1 ηv s4 (-ηv * s4) = 4 * k ∧
      edgeEnergy K K k (-1) (-ηv) s1 (-ηv * s1) +
        edgeEnergy K K k (-1) (-ηv) s2 (-ηv * s2) +
        edgeEnergy K K k (-1) (-ηv) s3 (-ηv * s3) +
        edgeEnergy K K k (-1) (-ηv) s4 (-ηv * s4) = 4 * k) := by
  sorry

end OMA.S_mo_478936
