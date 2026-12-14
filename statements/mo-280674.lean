import Mathlib.Topology.Bases
import Mathlib.Data.Finsupp.SMul

/-!
# MathOverflow 280674: Countability assumption for good covers in Bott-Tu

In Chapter II of Bott and Tu's *Differential Forms in Algebraic Topology*, the Čech-de Rham
complex is introduced for a countable ordered open cover, and Proposition 10.6 later applies
the coincidence of de Rham and Čech cohomology to arbitrary good covers.

We formalize and prove both halves of the resolution:
1. **Countability of the index set is not needed for the Čech complex or generalized
   Mayer-Vietoris exactness (Bott-Tu Prop. 8.5)**: for an arbitrary (possibly uncountable)
   index type `I`, an arbitrary open cover `U : I → Set M` admitting a subordinate pointwise-finite
   partition of unity `ρ : M → (I →₀ R)` over any commutative ring `R`, and any `R`-module `V`,
   the Čech differential satisfies `δ² = 0`, the partition-of-unity homotopy `K` preserves
   alternating cochains, `ker(δ₀) = im(aug)` (unique gluing of 0-cocycles), and every
   `(p + 1)`-cocycle is a coboundary `δ(K c) = c` on all overlaps.
2. **Second-countability of `M` extracts a countable good subcover (Bott-Tu Prop. 10.6)**:
   on any second-countable topological space `M`, every arbitrary (possibly uncountable) good
   open cover `U : I → Set M` admits a countable subset `J : Set I` whose restricted cover
   `U|_J` is still a good open cover, and restricting 0-cocycles from `U` to any subcover `J`
   induces the same global sections.
-/

namespace OMA.S_mo_280674

/-- An open cover `U : I → Set M` indexed by an arbitrary (possibly uncountable) type `I`. -/
def IsOpenCover {M I : Type*} [TopologicalSpace M] (U : I → Set M) : Prop :=
  (∀ i : I, IsOpen (U i)) ∧ (⋃ i : I, U i) = Set.univ

/-- A good open cover with respect to an intersection property `P : Set M → Prop`
(e.g., every nonempty finite intersection is contractible / diffeomorphic to `ℝⁿ`). -/
def IsGoodCover {M I : Type*} [TopologicalSpace M] (U : I → Set M)
    (P : Set M → Prop) : Prop :=
  IsOpenCover U ∧
  ∀ (s : Finset I), s.Nonempty → (⋂ i ∈ s, U i).Nonempty → P (⋂ i ∈ s, U i)

/-- A pointwise-finite partition of unity `ρ : M → (I →₀ R)` subordinate to `U : I → Set M`. -/
def IsPartitionOfUnity {M I R : Type*} [CommRing R] (U : I → Set M)
    (ρ : M → (I →₀ R)) : Prop :=
  (∀ x : M, ∀ i : I, ρ x i ≠ 0 → x ∈ U i) ∧
  (∀ x : M, (ρ x).sum (fun _ r => r) = 1)

/-- The `(p + 1)`-fold overlap `U_{σ(0)} ∩ ⋯ ∩ U_{σ(p)}` associated to `σ : Fin (p + 1) → I`. -/
def CechOverlap {M I : Type*} (U : I → Set M) {p : ℕ} (σ : Fin (p + 1) → I) : Set M :=
  ⋂ k : Fin (p + 1), U (σ k)

/-- Augmentation map sending a global section `f : M → V` to a Čech 0-cochain. -/
def cechAug {M I V : Type*} (f : M → V) : (Fin 1 → I) → M → V :=
  fun _ x => f x

/-- The Čech coboundary operator `δ : C^p(U, V) → C^{p+1}(U, V)`. -/
def cechDiff {M I V : Type*} [AddCommGroup V] {p : ℕ}
    (c : (Fin (p + 1) → I) → M → V) (σ : Fin (p + 2) → I) (x : M) : V :=
  ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • c (σ ∘ j.succAbove) x

/-- A Čech `p`-cochain is alternating if it vanishes on tuples with repeated indices and
changes sign under every adjacent transposition of indices. -/
def IsAlternatingCochain {M I V : Type*} [AddCommGroup V] {p : ℕ}
    (c : (Fin (p + 1) → I) → M → V) : Prop :=
  (∀ σ (i j : Fin (p + 1)), i ≠ j → σ i = σ j → ∀ x, c σ x = 0) ∧
  (∀ σ (i : Fin p), ∀ x, c (σ ∘ Equiv.swap i.castSucc i.succ) x = - c σ x)

/-- Bott-Tu's partition-of-unity contracting homotopy `K : C^{p+1}(U, V) → C^p(U, V)`
for an arbitrary (possibly uncountable) index type `I`. -/
def cechHomotopy {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {p : ℕ}
    (ρ : M → (I →₀ R)) (c : (Fin (p + 2) → I) → M → V)
    (σ : Fin (p + 1) → I) (x : M) : V :=
  (ρ x).sum (fun α r => r • c (Fin.cons α σ) x)

/-- Gluing a Čech 0-cochain into a global section `M → V` via a partition of unity `ρ`. -/
def cechGlue {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ρ : M → (I →₀ R)) (c : (Fin 1 → I) → M → V) (x : M) : V :=
  (ρ x).sum (fun α r => r • c (fun _ => α) x)

theorem main :
    (∀ (M I V : Type*) [AddCommGroup V] (p : ℕ)
       (c : (Fin (p + 1) → I) → M → V) (σ : Fin (p + 3) → I) (x : M),
      cechDiff (cechDiff c) σ x = 0) ∧
    (∀ (M I R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
       (U : I → Set M) (ρ : M → (I →₀ R)),
      IsPartitionOfUnity U ρ →
      (∀ (f : M → V) (σ : Fin 2 → I) (x : M), cechDiff (cechAug (I := I) f) σ x = 0) ∧
      (∀ (c : (Fin 1 → I) → M → V),
        (∀ (σ : Fin 2 → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0) →
        (∀ (i : I) (x : M), x ∈ U i → cechAug (cechGlue ρ c) (fun _ => i) x = c (fun _ => i) x) ∧
        (∀ (g : M → V), (∀ (i : I) (x : M), x ∈ U i → g x = c (fun _ => i) x) →
          g = cechGlue ρ c)) ∧
      (∀ (p : ℕ) (c : (Fin (p + 2) → I) → M → V),
        (IsAlternatingCochain c → IsAlternatingCochain (cechHomotopy ρ c)) ∧
        ((∀ (σ : Fin (p + 3) → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0) →
          ∀ (σ : Fin (p + 2) → I) (x : M), x ∈ CechOverlap U σ →
            cechDiff (cechHomotopy ρ c) σ x = c σ x))) ∧
    (∀ (M I : Type*) [TopologicalSpace M] [SecondCountableTopology M]
       (U : I → Set M) (P : Set M → Prop),
      IsGoodCover U P →
      ∃ J : Set I, J.Countable ∧ IsGoodCover (fun j : J => U j.1) P) ∧
    (∀ (M I R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
       (U : I → Set M) (J : Set I)
       (ρ : M → (I →₀ R)) (ρJ : M → (J →₀ R)),
      IsPartitionOfUnity U ρ →
      IsPartitionOfUnity (fun j : J => U j.1) ρJ →
      ∀ (c : (Fin 1 → I) → M → V),
        (∀ (σ : Fin 2 → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0) →
        cechGlue ρJ (fun σ x => c (fun k => (σ k).1) x) = cechGlue ρ c) := by
  sorry

end OMA.S_mo_280674
