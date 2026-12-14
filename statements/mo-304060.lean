import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_304060

/-- Composition of the bottom-row edge surjections `E_2^{k,0} ↠ E_3^{k,0} ↠ ⋯ ↠ E_{m+2}^{k,0}`. -/
def edgeComp (K : Type) [Ring K]
    (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
    (edgeStep : ∀ (r : ℕ) (k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0) (k : ℕ) :
    ∀ (m : ℕ), E 2 k 0 →ₗ[K] E (m + 2) k 0
  | 0 => LinearMap.id
  | m + 1 => (edgeStep (m + 2) k).comp (edgeComp K E edgeStep k m)

/-- Dimension table for the `ℤ`-cohomology Serre spectral sequence of the Hopf fibration
    `S¹ → S³ → S²` (`E₂` supported at `(0,0),(2,0),(0,1),(2,1)`; `E_r` for `r ≥ 3` at `(0,0),(2,1)`). -/
def hopfDim (r : ℕ) (p q : ℤ) : ℕ :=
  if r ≤ 2 then
    if (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 1) then 1 else 0
  else
    if (p = 0 ∧ q = 0) ∨ (p = 2 ∧ q = 1) then 1 else 0

/-- Dimension of `H^k(S³; ℤ)`. -/
def hopfTotalDim (k : ℕ) : ℕ :=
  if k = 0 ∨ k = 3 then 1 else 0

/-- Concrete differential `d_r^{p,q}` of the Hopf fibration spectral sequence
    (`d₂^{0,1} = id : ℤ → ℤ`, all other differentials `0`). -/
def hopfDiff (r : ℕ) (p q p' q' : ℤ) :
    (Fin (hopfDim r p q) → ℤ) →ₗ[ℤ] (Fin (hopfDim r p' q') → ℤ) :=
  if hr : r = 2 ∧ p = 0 ∧ q = 1 ∧ p' = 2 ∧ q' = 0 then
    { toFun := fun v _ => v ⟨0, by simp [hopfDim, hr.1, hr.2.1, hr.2.2.1]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else
    0

/-- Concrete edge homomorphism `p* : E₂^{k,0} = H^k(S²; ℤ) → H^k(S³; ℤ)`. -/
def hopfEdge (k : ℕ) :
    (Fin (hopfDim 2 k 0) → ℤ) →ₗ[ℤ] (Fin (hopfTotalDim k) → ℤ) :=
  if hk : k = 0 then
    { toFun := fun v _ => v ⟨0, by simp [hopfDim, hk]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else
    0

/--
Vietoris–Begle Theorem and its Converse via First-Quadrant Serre Spectral Sequences, plus
Hopf Fibration Sharpness Counterexample:

1. **Forward & Converse Vietoris–Begle Theorem**:
   Over any ring `K`, let `(E_r^{p,q}, d_r)` be a first-quadrant cohomological spectral sequence
   converging to graded `K`-modules `H^k` (via increasing filtrations `G k 0 = ⊥ ≤ ⋯ ≤ G k (k+1) = ⊤`
   with `G k 1 = range (edgeInc k)` and subquotients `G k (j+1) / G k j ≃ₗ[K] E_{k+2}^{k-j, j}`),
   with bottom-row edge maps `edgeStep r k : E_r^{k,0} ↠ E_{r+1}^{k,0}` whose kernels are
   `range (d_in r k 0)`, total edge maps `p*(k) = edgeInc k ∘ edgeComp k k : E_2^{k,0} →ₗ[K] H^k`,
   and the Serre/Künneth vanishing property `Subsingleton (E_2^{0,q}) → ∀ p, Subsingleton (E_2^{p,q})`.
   Then for every `n : ℕ`:
   - **(Forward)** If `∀ q, 1 ≤ q → q ≤ n → Subsingleton (E 2 0 q)`, then `p*(k)` is bijective
     for all `k ≤ n` and injective for `k = n + 1`.
   - **(Converse — mo-304060)** Conversely, if `p*(k)` is bijective for all `k ≤ n` and injective
     for `k = n + 1`, then `∀ q, 1 ≤ q → q ≤ n → Subsingleton (E 2 0 q)`.

2. **Sharpness of the `k = n + 1` Monomorphism Hypothesis (`S¹ → S³ → S²` at `n = 1`)**:
   In the explicit Hopf fibration spectral sequence `hopfDim / hopfDiff / hopfEdge`, the differential
   `d₂^{0,1}` is bijective, `d² = 0`, and `hopfEdge k` is bijective for all `k ≤ 1`, yet
   `¬ Subsingleton (Fin (hopfDim 2 0 1) → ℤ)` (the fiber `S¹` is not `1`-acyclic) because
   `hopfEdge 2` fails to be injective.
-/
theorem main :
    (∀ {K : Type} [Ring K]
       (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)]
       (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + r → q' = q - r + 1 → E r p q →ₗ[K] E r p' q')
       (edgeStep : ∀ (r : ℕ) (k : ℕ), E r k 0 →ₗ[K] E (r + 1) k 0)
       (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module K (H k)]
       (edgeInc : ∀ k : ℕ, E (k + 2) k 0 →ₗ[K] H k)
       (G : ∀ k : ℕ, ℕ → Submodule K (H k)),
       -- First-quadrant vanishing
       (∀ r p q, (p < 0 ∨ q < 0) → Subsingleton (E r p q)) →
       -- Page homology relation: E_{r+1}^{p,q} ≃ ker(d_out) / im(d_in)
       (∀ r p q, 2 ≤ r →
          Nonempty (E (r + 1) p q ≃ₗ[K]
            (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)) ⧸
              (LinearMap.range (d r (p - r) (q + r - 1) p q (by omega) (by omega))).comap
                (LinearMap.ker (d r p q (p + r) (q - r + 1) rfl rfl)).subtype)) →
       -- Bottom-row edge steps are surjective with kernel = range(d_in)
       (∀ r k, 2 ≤ r → Function.Surjective (edgeStep r k) ∧
          LinearMap.ker (edgeStep r k) =
            LinearMap.range (d r ((k : ℤ) - r) (r - 1) k 0 (by omega) (by omega))) →
       -- Edge inclusion E_{k+2}^{k,0} ↪ H^k and convergence filtration G k
       (∀ k, Function.Injective (edgeInc k)) →
       (∀ k, G k 1 = LinearMap.range (edgeInc k)) →
       (∀ k, G k (k + 1) = ⊤) →
       (∀ k j, j ≤ k → G k j ≤ G k (j + 1)) →
       (∀ k j, j ≤ k →
          Nonempty ((G k (j + 1) ⧸ (G k j).comap (G k (j + 1)).subtype) ≃ₗ[K]
            E (k + 2) ((k : ℤ) - j) j)) →
       -- Serre / Künneth product vanishing on E₂
       (∀ q : ℤ, 1 ≤ q → Subsingleton (E 2 0 q) → ∀ p : ℤ, Subsingleton (E 2 p q)) →
       ∀ n : ℕ,
         (∀ q : ℕ, 1 ≤ q → q ≤ n → Subsingleton (E 2 0 q)) ↔
         ((∀ k : ℕ, k ≤ n → Function.Bijective ((edgeInc k).comp (edgeComp K E edgeStep k k))) ∧
          Function.Injective ((edgeInc (n + 1)).comp (edgeComp K E edgeStep (n + 1) (n + 1))))) ∧
    (Function.Bijective (hopfDiff 2 0 1 2 0) ∧
     (∀ r p q, (hopfDiff r (p + r) (q - r + 1) (p + r + r) (q - r + 1 - r + 1)).comp
        (hopfDiff r p q (p + r) (q - r + 1)) = 0) ∧
     (∀ k : ℕ, k ≤ 1 → Function.Bijective (hopfEdge k)) ∧
     ¬ Function.Injective (hopfEdge 2) ∧
     ¬ Subsingleton (Fin (hopfDim 2 0 1) → ℤ)) := by
  sorry

end OMA.S_mo_304060
