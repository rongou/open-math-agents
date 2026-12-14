import Mathlib.Data.Finset.Powerset

/-!
# Discrete Morse Theory, Filtrations, and Topological De-noising (`mo-335297`)

Given a finite simplicial complex `K` (such as the clique complex of a network) and a function
`f : Finset (Fin n) → Int` on its simplices, what conditions make `f` a valid discrete Morse
function compatible with persistent homology and topological de-noising?

This file formalizes Forman's discrete Morse theory and its persistent-homology / clique-complex
filtration interface from first principles:
1. **Forman's Exclusion Lemma & Canonical Gradient Matching**: For any discrete Morse function
   `f` on a finite simplicial complex `K`, no simplex can simultaneously have a lower-or-equal
   coface and a greater-or-equal face; consequently, the Forman pairing
   `FormanPair K f σ τ := σ ∈ K ∧ τ ∈ K ∧ IsFacet σ τ ∧ f τ ≤ f σ`
   defines a valid partial matching (each simplex appears in at most one pair, with unique partner).
2. **Strict Descent and Acyclicity of `V`-Paths**: Every nontrivial gradient `V`-path strictly
   decreases `f` and therefore cannot form a closed cycle.
3. **Euler Characteristic Invariance under De-noising**: Paired simplices cancel pairwise with
   zero net topological contribution, so the alternating sum of critical simplices equals the
   Euler characteristic of `K`: `eulerChar (criticalSimplices K f) = eulerChar K`.
4. **Sublevel-Set Persistence Compatibility & Strict Monotonicity**:
   - Any monotone filtration function (`IsFacet σ τ → f σ ≤ f τ`) induces a subcomplex
     filtration `K_t = {σ ∈ K | f σ ≤ t}` at every threshold `t`.
   - Any strictly monotone function (`IsFacet σ τ → f σ < f τ`) is automatically discrete Morse
     with every simplex critical (zero collapses / no combinatorial de-noising).
5. **Clique-Complex Network Filtration**: For any finite simple graph `adj` and symmetric
   edge-weight function `w`, the clique complex `cliqueComplex adj` is a simplicial complex and
   the induced max-weight function `cliqueWeight w` defines a monotone filtration on it.
6. **Concrete De-noising Witness on the Filled Triangle `Δ²`**: On the 7-simplex filled triangle
   `Δ²`, there exist discrete Morse functions `f_strict` (7 critical simplices) and `f_denoise`
   (1 critical simplex, 3 collapsed pairs), both preserving `eulerChar Δ² = 1`.
-/

namespace OMA.S_mo_335297

/-- A finite simplicial complex on vertex set `Fin n`: a finite collection of nonempty subsets
closed under taking nonempty faces. -/
def IsSimplicialComplex {n : Nat} (K : Finset (Finset (Fin n))) : Prop :=
  (∀ σ ∈ K, σ.Nonempty) ∧ (∀ τ ∈ K, ∀ ρ : Finset (Fin n), ρ ⊆ τ → ρ.Nonempty → ρ ∈ K)

/-- Codimension-1 face relation `σ ≺₁ τ`: `σ ⊆ τ` and `|τ| = |σ| + 1`. -/
def IsFacet {n : Nat} (σ τ : Finset (Fin n)) : Prop :=
  σ ⊆ τ ∧ τ.card = σ.card + 1

instance instDecidableIsFacet {n : Nat} (σ τ : Finset (Fin n)) : Decidable (IsFacet σ τ) :=
  inferInstanceAs (Decidable (σ ⊆ τ ∧ τ.card = σ.card + 1))

/-- Cofaces `τ ≻₁ σ` in `K` violating strict increase (`f τ ≤ f σ`). -/
def cofaceExceptions {n : Nat} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Int) (σ : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  K.filter (fun τ => IsFacet σ τ ∧ f τ ≤ f σ)

/-- Faces `ρ ≺₁ σ` in `K` violating strict increase (`f σ ≤ f ρ`). -/
def faceExceptions {n : Nat} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Int) (σ : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  K.filter (fun ρ => IsFacet ρ σ ∧ f σ ≤ f ρ)

/-- Forman's discrete Morse condition: every simplex `σ ∈ K` has at most one coface exception
and at most one face exception. -/
def IsDiscreteMorse {n : Nat} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Int) : Prop :=
  ∀ σ ∈ K, (cofaceExceptions K f σ).card ≤ 1 ∧ (faceExceptions K f σ).card ≤ 1

/-- Canonical Forman gradient pair `(σ, τ)` induced by `f`: `σ ≺₁ τ` with `f τ ≤ f σ`. -/
def FormanPair {n : Nat} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Int) (σ τ : Finset (Fin n)) : Prop :=
  σ ∈ K ∧ τ ∈ K ∧ IsFacet σ τ ∧ f τ ≤ f σ

/-- Critical simplices of `f` on `K`: simplices with no coface exceptions and no face exceptions. -/
def criticalSimplices {n : Nat} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Int) : Finset (Finset (Fin n)) :=
  K.filter (fun σ => (cofaceExceptions K f σ).card = 0 ∧ (faceExceptions K f σ).card = 0)

/-- One step of a Forman `V`-path from `σ` to `σ'`: ascend via a gradient pair `(σ, τ)` and
descend to a distinct codimension-1 face `σ' ≺₁ τ` in `K`. -/
def VStep {n : Nat} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Int) (σ σ' : Finset (Fin n)) : Prop :=
  ∃ τ : Finset (Fin n), FormanPair K f σ τ ∧ σ' ∈ K ∧ IsFacet σ' τ ∧ σ' ≠ σ

/-- A nontrivial Forman `V`-path of one or more steps from `σ` to `σ'`. -/
inductive VPath {n : Nat} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Int) : Finset (Fin n) → Finset (Fin n) → Prop where
  | single {σ σ' : Finset (Fin n)} : VStep K f σ σ' → VPath K f σ σ'
  | step {σ σ' σ'' : Finset (Fin n)} : VStep K f σ σ' → VPath K f σ' σ'' → VPath K f σ σ''

/-- Euler characteristic `∑ (-1)^{dim σ}` of a set of simplices, where `dim σ = |σ| - 1` so
odd-cardinality simplices contribute `+1` and even-cardinality simplices contribute `-1`. -/
def eulerChar {n : Nat} (S : Finset (Finset (Fin n))) : Int :=
  ((S.filter (fun σ => σ.card % 2 = 1)).card : Int) -
  ((S.filter (fun σ => σ.card % 2 = 0)).card : Int)

/-- Monotone filtration condition: `f σ ≤ f τ` whenever `σ ≺₁ τ` in `K`. -/
def IsMonotoneFiltration {n : Nat} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Int) : Prop :=
  ∀ σ ∈ K, ∀ τ ∈ K, IsFacet σ τ → f σ ≤ f τ

/-- Strict monotonicity condition: `f σ < f τ` whenever `σ ≺₁ τ` in `K`. -/
def IsStrictlyMonotone {n : Nat} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Int) : Prop :=
  ∀ σ ∈ K, ∀ τ ∈ K, IsFacet σ τ → f σ < f τ

/-- Clique complex of a finite graph `adj : Fin n → Fin n → Bool`: all nonempty subsets of
vertices whose distinct pairs are adjacent. -/
def cliqueComplex {n : Nat} (adj : Fin n → Fin n → Bool) : Finset (Finset (Fin n)) :=
  (List.finRange n).toFinset.powerset.filter (fun σ =>
    σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → adj u v = true)

/-- Maximum edge/vertex weight `cliqueWeight w σ` induced on a simplex `σ` from a weight table
`w : Fin n → Fin n → Int` (with base value `base : Int` for vertices/empty comparison). -/
def cliqueWeight {n : Nat} (w : Fin n → Fin n → Int) (base : Int) (σ : Finset (Fin n)) : Int :=
  (List.finRange n).foldl (fun acc u =>
    if u ∈ σ then
      (List.finRange n).foldl (fun acc2 v =>
        if v ∈ σ then max acc2 (w u v) else acc2) acc
    else acc) base

/-- Main theorem for `mo-335297`:
1. Forman's Exclusion Lemma and partial-matching uniqueness for every discrete Morse function `f`
   on any finite simplicial complex `K`.
2. Strict descent and acyclicity of all nontrivial Forman `V`-paths (`VPath K f σ σ' → f σ' < f σ`).
3. Euler characteristic invariance: `eulerChar (criticalSimplices K f) = eulerChar K`.
4. Persistence compatibility: monotone filtrations yield subcomplex sublevel sets at every
   threshold `t`, while strictly monotone functions are discrete Morse with all simplices critical.
5. Clique-complex network filtration: for any graph `adj` and weights `w`, `cliqueComplex adj` is
   a simplicial complex and `cliqueWeight w base` is a monotone filtration on it.
6. Concrete de-noising witness on the 7-simplex filled triangle `Δ²` (`n = 3`): two discrete Morse
   functions with `7` vs `1` critical simplices, both preserving `eulerChar = 1`. -/
theorem main :
    (∀ (n : Nat) (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int),
      IsSimplicialComplex K → IsDiscreteMorse K f →
      (∀ σ ∈ K, (∀ τ, ¬ FormanPair K f σ τ) ∨ (∀ ρ, ¬ FormanPair K f ρ σ)) ∧
      (∀ σ τ1 τ2, FormanPair K f σ τ1 → FormanPair K f σ τ2 → τ1 = τ2) ∧
      (∀ σ1 σ2 τ, FormanPair K f σ1 τ → FormanPair K f σ2 τ → σ1 = σ2)) ∧
    (∀ (n : Nat) (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int),
      IsSimplicialComplex K → IsDiscreteMorse K f →
      ∀ σ σ', VPath K f σ σ' → f σ' < f σ ∧ σ' ≠ σ) ∧
    (∀ (n : Nat) (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int),
      IsSimplicialComplex K → IsDiscreteMorse K f →
      eulerChar (criticalSimplices K f) = eulerChar K) ∧
    (∀ (n : Nat) (K : Finset (Finset (Fin n))) (f : Finset (Fin n) → Int),
      IsSimplicialComplex K →
      (IsMonotoneFiltration K f → ∀ t : Int, IsSimplicialComplex (K.filter (fun σ => f σ ≤ t))) ∧
      (IsStrictlyMonotone K f → IsDiscreteMorse K f ∧ criticalSimplices K f = K)) ∧
    (∀ (n : Nat) (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → Int) (base : Int),
      IsSimplicialComplex (cliqueComplex adj) ∧
      IsMonotoneFiltration (cliqueComplex adj) (cliqueWeight w base)) ∧
    (∃ (K : Finset (Finset (Fin 3))) (fStrict fDenoise : Finset (Fin 3) → Int),
      IsSimplicialComplex K ∧
      K.card = 7 ∧
      eulerChar K = 1 ∧
      IsDiscreteMorse K fStrict ∧
      IsDiscreteMorse K fDenoise ∧
      (criticalSimplices K fStrict).card = 7 ∧
      (criticalSimplices K fDenoise).card = 1) := by
  sorry

end OMA.S_mo_335297
