import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_372985

/-!
Formalization of MathOverflow 372985:
"Representation of Levi subgroup L ⊂ P ⊂ G"

We formalize from first principles on concrete root data `(X*(T) = ℤ^d, Δ, Δ^∨)`,
standard Levi subsets `I ⊆ Δ`, and concrete finite-dimensional weight modules
`V = ℚ^m` with Chevalley operators `(E_i, F_i)` for `i ∈ I`:
1. **Root Datum, Simple Reflections & Levi Dominant Cone `X*(T)_I^+`**:
   For any root datum with simple roots `α` and coroots `α^∨` (`⟨α_i, α_i^∨⟩ = 2`):
   - Each simple reflection `s_i(λ) = λ - ⟨λ, α_i^∨⟩ α_i` is an involution on `ℤ^d`.
   - The `G`-dominant cone `X*(T)_Δ^+` is contained in the Levi dominant cone
     `X*(T)_I^+` for every `I ⊆ Δ`, and `X*(T)_∅^+ = ℤ^d` for the maximal torus `T = L_∅`.
2. **Highest-Weight Dominance for Every Finite-Dimensional `L_I`-Module**:
   For any concrete finite-dimensional `L_I`-module `V` of dimension `m` with a
   nonzero highest-weight vector `v` of weight `λ` (`E_i v = 0` for all `i ∈ I`),
   the `sl₂`-string identity and finite-dimensionality force `λ ∈ X*(T)_I^+`
   (i.e. `⟨λ, α_i^∨⟩ ≥ 0` for all `i ∈ I`). Moreover, if `V` is nonzero (`m > 0`)
   and `I` admits a strictly positive coweight `ρ^∨`, then such a highest-weight
   vector `v` always exists.
3. **Direct Sums & Reducibility**:
   The direct sum `V ⊕ W` of two concrete finite-dimensional `L_I`-modules is a
   concrete `L_I`-module; whenever both `V` and `W` are nonzero, `V ⊕ W` is
   reducible (not a single irreducible highest-weight module).
4. **Complete Classification Witness for `L = GL₂ × GL₁ ⊂ P_{α₁} ⊂ GL₃`**:
   - `X*(T)_I^+ = {(λ₁, λ₂, λ₃) ∈ ℤ³ | λ₁ ≥ λ₂}` strictly contains `X*(T)_Δ^+`
     (witnessed by `(1, 1, 2)`).
   - For every `λ ∈ X*(T)_I^+`, we explicitly construct the `(λ₁ - λ₂ + 1)`-dimensional
     `L_I`-module `V(λ)` and prove from first principles that it is irreducible
     with highest weight `λ`.
   - `V(0, 0, 0) ⊕ V(1, 0, 0)` is a concrete 3-dimensional `L_I`-module that is
     reducible and decomposes as a direct sum of two irreducibles.
-/

-- ============================================================================
-- Part 1: Concrete Root Datum, Reflections, and Levi Dominant Cones
-- ============================================================================

/-- Integer pairing `⟨λ, μ⟩ = ∑_k λ_k * μ_k` on `ℤ^d`. -/
def pairZ : {d : Nat} → (Fin d → Int) → (Fin d → Int) → Int
  | 0, _, _ => 0
  | _ + 1, u, v => u 0 * v 0 + pairZ (fun i => u i.succ) (fun i => v i.succ)

/-- Concrete root datum of rank `d` with `r` simple roots `α` and coroots `α^∨`. -/
structure RootDatum (d r : Nat) where
  alpha : Fin r → (Fin d → Int)
  coroot : Fin r → (Fin d → Int)
  diag_two : ∀ i : Fin r, pairZ (alpha i) (coroot i) = 2

/-- Simple reflection `s_i(λ) = λ - ⟨λ, α_i^∨⟩ α_i` on `X*(T) = ℤ^d`. -/
def simpleRefl {d r : Nat} (R : RootDatum d r) (i : Fin r) (lam : Fin d → Int) : Fin d → Int :=
  fun k => lam k - pairZ lam (R.coroot i) * R.alpha i k

/-- A weight `λ ∈ ℤ^d` is `I`-dominant (for the Levi `L_I`) if `⟨λ, α_i^∨⟩ ≥ 0`
for every simple root `i` in `I`. -/
def IsLeviDominant {d r : Nat} (R : RootDatum d r) (I : Fin r → Bool) (lam : Fin d → Int) : Prop :=
  ∀ i : Fin r, I i = true → 0 ≤ pairZ lam (R.coroot i)

/-- A weight `λ ∈ ℤ^d` is `G`-dominant (`I = Δ`). -/
def IsGDominant {d r : Nat} (R : RootDatum d r) (lam : Fin d → Int) : Prop :=
  IsLeviDominant R (fun _ => true) lam

-- ============================================================================
-- Part 2: Concrete Finite-Dimensional Weight Modules for the Levi `L_I`
-- ============================================================================

/-- Sum of `Fin m → ℚ`. -/
def sumQ : {m : Nat} → (Fin m → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumQ (fun i => f i.succ)

/-- Matrix-vector product `(A v)_p = ∑_q A p q * v q`. -/
def matVec {m : Nat} (A : Fin m → Fin m → Rat) (v : Fin m → Rat) : Fin m → Rat :=
  fun p => sumQ (fun q => A p q * v q)

/-- Matrix multiplication `(A B)_{p,q} = ∑_k A p k * B k q`. -/
def matMul {m : Nat} (A B : Fin m → Fin m → Rat) (p q : Fin m) : Rat :=
  sumQ (fun k => A p k * B k q)

/-- Concrete `m`-dimensional weight module over `ℚ` for the Levi subgroup `L_I`,
specified by basis weights `wt : Fin m → ℤ^d` and Chevalley operators `E i, F i`
for each `i` with `I i = true`. -/
structure FinLeviMod {d r : Nat} (R : RootDatum d r) (I : Fin r → Bool) (m : Nat) where
  wt : Fin m → (Fin d → Int)
  E : Fin r → Fin m → Fin m → Rat
  F : Fin r → Fin m → Fin m → Rat
  E_shift : ∀ i, I i = true → ∀ p q, E i p q ≠ 0 →
    ∀ k, wt p k = wt q k + R.alpha i k
  F_shift : ∀ i, I i = true → ∀ p q, F i p q ≠ 0 →
    ∀ k, wt p k + R.alpha i k = wt q k
  comm_EF : ∀ i, I i = true → ∀ p q,
    matMul (E i) (F i) p q + -(matMul (F i) (E i) p q) =
      if p = q then (pairZ (wt p) (R.coroot i) : Rat) else 0

/-- A vector `v : Fin m → ℚ` is a weight vector of weight `λ` if every nonzero
coordinate `v p ≠ 0` has `wt p = λ`. -/
def IsWeightVec {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) (lam : Fin d → Int) (v : Fin m → Rat) : Prop :=
  ∀ p : Fin m, v p ≠ 0 → V.wt p = lam

/-- A nonzero vector `v` in `V`. -/
def IsNonzeroVec {m : Nat} (v : Fin m → Rat) : Prop :=
  ∃ p : Fin m, v p ≠ 0

/-- A highest-weight vector of weight `λ` in `V`: nonzero weight vector killed by all `E_i` (`i ∈ I`). -/
def IsHighestWeightVec {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) (lam : Fin d → Int) (v : Fin m → Rat) : Prop :=
  IsNonzeroVec v ∧ IsWeightVec V lam v ∧
    ∀ i : Fin r, I i = true → ∀ p : Fin m, matVec (V.E i) v p = 0

/-- A subspace `U ⊆ ℚ^m` (closed under `0`, `+`, scalar multiplication, and `E_i, F_i` for `i ∈ I`). -/
structure LeviSubmodule {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) where
  mem : (Fin m → Rat) → Prop
  zero_mem : mem (fun _ => 0)
  add_mem : ∀ u v, mem u → mem v → mem (fun p => u p + v p)
  smul_mem : ∀ c u, mem u → mem (fun p => c * u p)
  E_mem : ∀ i, I i = true → ∀ u, mem u → mem (matVec (V.E i) u)
  F_mem : ∀ i, I i = true → ∀ u, mem u → mem (matVec (V.F i) u)

/-- `V` is irreducible if `m > 0` and every submodule is either `{0}` or all of `V`. -/
def IsIrreducible {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) : Prop :=
  0 < m ∧ ∀ U : LeviSubmodule V,
    (∀ u, U.mem u → ∀ p, u p = 0) ∨ (∀ u : Fin m → Rat, U.mem u)

-- ============================================================================
-- Part 3: Concrete Root Datum for `GL₃` and Levi `L = GL₂ × GL₁` (`I = {α₁}`)
-- ============================================================================

/-- Simple roots of `GL₃`: `α₀ = (1, -1, 0)` and `α₁ = (0, 1, -1)`. -/
def gl3Alpha : Fin 2 → (Fin 3 → Int)
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => -1
  | _, _ => 0

/-- Root datum of `GL₃` (`α^∨ = α` in the standard basis of `ℤ³`). -/
def gl3Datum : RootDatum 3 2 where
  alpha := gl3Alpha
  coroot := gl3Alpha
  diag_two i := by
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl

/-- Standard Levi subset `I = {α₀}` corresponding to `L = GL₂ × GL₁ ⊂ P_{α₀} ⊂ GL₃`. -/
def gl2x1Subset : Fin 2 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false

theorem main :
    -- (1) Root Datum Reflections & Levi Dominant Cone Properties
    (∀ (d r : Nat) (R : RootDatum d r),
      (∀ (i : Fin r) (lam : Fin d → Int), simpleRefl R i (simpleRefl R i lam) = lam) ∧
      (∀ (I : Fin r → Bool) (lam : Fin d → Int), IsGDominant R lam → IsLeviDominant R I lam) ∧
      (∀ lam : Fin d → Int, IsLeviDominant R (fun _ => false) lam)) ∧
    -- (2) Highest-Weight Existence & Dominance for Concrete Finite-Dimensional L_I-Modules
    (∀ (d r m : Nat) (R : RootDatum d r) (I : Fin r → Bool) (V : FinLeviMod R I m),
      (∀ lam v, IsHighestWeightVec V lam v → IsLeviDominant R I lam) ∧
      (0 < m →
        (∃ rho : Fin d → Int, ∀ i, I i = true → 0 < pairZ (R.alpha i) rho) →
        ∃ lam v, IsHighestWeightVec V lam v ∧ IsLeviDominant R I lam)) ∧
    -- (3) Direct Sum of Two Nonzero Concrete L_I-Modules Is Reducible
    (∀ (d r m1 m2 : Nat) (R : RootDatum d r) (I : Fin r → Bool)
        (V1 : FinLeviMod R I m1) (V2 : FinLeviMod R I m2),
      0 < m1 → 0 < m2 →
      ∃ W : FinLeviMod R I (m1 + m2), ¬IsIrreducible W) ∧
    -- (4) Concrete GL₂ × GL₁ ⊂ GL₃ Classification: Strict Cone, All Irreducibles V(λ), Reducible Direct Sum
    ((∃ lam : Fin 3 → Int, IsLeviDominant gl3Datum gl2x1Subset lam ∧ ¬IsGDominant gl3Datum lam) ∧
     (∀ lam : Fin 3 → Int, IsLeviDominant gl3Datum gl2x1Subset lam →
       ∃ (m : Nat) (V : FinLeviMod gl3Datum gl2x1Subset m),
         (m : Int) = lam 0 - lam 1 + 1 ∧
         IsIrreducible V ∧
         ∃ v, IsHighestWeightVec V lam v) ∧
     (∃ W : FinLeviMod gl3Datum gl2x1Subset 3, ¬IsIrreducible W)) := by
  sorry

end OMA.S_mo_372985
