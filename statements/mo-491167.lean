import Mathlib

/-!
# A question about the local coefficients system of the Borel fibration X → X_G → B_G

Source: https://mathoverflow.net/questions/491167
Credit: @bufoproover

Let G be a compact connected abelian topological group, not necessarily a Lie
group, and let X be a compact space with a continuous G-action. Write X^G for
the fixed-point subspace. The Borel fibration of pairs has fiber (X, X^G) and
total pair (X ×_G E_G, X^G ×_G E_G) over B_G. Its Leray–Serre spectral sequence
has E₂^{p,q} = H^p(B_G; 𝓗^q(X, X^G; ℚ)), with the local coefficients induced
by the G-action on the fiber pair.

For a torus, π₁(B_G) is trivial, so the relative local system is simple.
Must it still be simple for arbitrary G as above? Is the action of π₁(B_G)
on H^q(X^G; ℚ) always trivial? The statement gives a negative answer to the
first question and an affirmative answer to the second.

The group is taken to be Hausdorff; compactness of X does not impose a
separate separation axiom. Cohomology of the fibers means ordinary,
unreduced singular cohomology over ℚ, in every degree q ≥ 0. Absolute
cohomology uses the empty relative subspace. A cochain is relative if it
vanishes on every simplex with image in the subspace. The coboundary uses
the alternating sum of the faces numbered starting at zero, and the only
coboundary in degree zero is zero. Triviality means that the pullback of
every cocycle differs from that cocycle by a relative coboundary.

Use a countably numerable principal bundle model with contractible total space
E_G and quotient B_G = E_G/G. The Borel construction uses diagonal left
orbits. At the basepoint represented by e ∈ E_G, lift a loop from e to g • e.
Under the fiber identification x ↦ [e, x], its transport is x ↦ g⁻¹ • x,
since [g • e, x] = [e, g⁻¹ • x]. The triviality test uses pullback by this
transport, restricted to X^G for the fixed-point question, for every based
loop class and every representative and lift.
-/

namespace OMA.S_mo_491167

abbrev SingularSimplex (Y : Type*) [TopologicalSpace Y] (q : ℕ) :=
  ContinuousMap (↥(SimplexCategory.toTop₀.obj (SimplexCategory.mk q))) Y

noncomputable def singularFace {Y : Type*} [TopologicalSpace Y] {q : ℕ}
    (i : Fin (q + 2)) (s : SingularSimplex Y (q + 1)) : SingularSimplex Y q :=
  s.comp (TopCat.Hom.hom (SimplexCategory.toTop₀.map (SimplexCategory.δ i)))

noncomputable def coboundary {Y : Type*} [TopologicalSpace Y] {q : ℕ}
    (c : SingularSimplex Y q → ℚ) (s : SingularSimplex Y (q + 1)) : ℚ :=
  Finset.univ.sum fun i : Fin (q + 2) => (-1 : ℚ) ^ i.val * c (singularFace i s)

def VanishesOn {Y : Type*} [TopologicalSpace Y] (A : Set Y) {q : ℕ}
    (c : SingularSimplex Y q → ℚ) : Prop :=
  ∀ (s : SingularSimplex Y q), (∀ t, s t ∈ A) → c s = 0

def IsRelativeCoboundary {Y : Type*} [TopologicalSpace Y] (A : Set Y) :
    (q : ℕ) → (SingularSimplex Y q → ℚ) → Prop
  | 0, c => ∀ s, c s = 0
  | Nat.succ q, c =>
    ∃ b : SingularSimplex Y q → ℚ, VanishesOn A b ∧ ∀ s, c s = coboundary b s

def InducesIdentity {Y : Type*} [TopologicalSpace Y] (A : Set Y)
    (q : ℕ) (f : ContinuousMap Y Y) : Prop :=
  ∀ c : SingularSimplex Y q → ℚ, VanishesOn A c →
    (∀ s, coboundary c s = 0) →
    IsRelativeCoboundary A q (fun s => c (f.comp s) - c s)

abbrev BorelBase (G E : Type*) [Group G] [MulAction G E] :=
  MulAction.orbitRel.Quotient G E

def orbitProjection (G E : Type*) [Group G] [MulAction G E] (e : E) :
    BorelBase G E :=
  Quotient.mk _ e

def IsNumerablePrincipalModel (G E : Type*) [Group G] [MulAction G E]
    [TopologicalSpace G] [TopologicalSpace E] : Prop :=
  ∃ (U : ℕ → Set (BorelBase G E))
    (ρ : PartitionOfUnity ℕ (BorelBase G E) Set.univ),
    ρ.IsSubordinate U ∧
    ∀ i, IsOpen (U i) ∧
      ∃ h : (↥(U i) × G) ≃ₜ ↥(Set.preimage (orbitProjection G E) (U i)),
        (∀ (b : ↥(U i)) (k : G), orbitProjection G E (h (b, k)).val = b.val) ∧
        ∀ (b : ↥(U i)) (g k : G), (h (b, g * k)).val = g • (h (b, k)).val

def fixedTranslation {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (g : G) :
    ContinuousMap ↥(MulAction.fixedPoints G X) ↥(MulAction.fixedPoints G X) where
  toFun x := ⟨g • x.val, by
    have hx : g • x.val = x.val := x.property g
    simpa only [hx] using x.property⟩
  continuous_toFun := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

def UniversallyTrivial (relative : Bool) : Prop :=
  ∀ (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [ConnectedSpace G]
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
    (E : Type*) [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    [ContractibleSpace E], IsNumerablePrincipalModel G E →
    ∀ (e : E) (q : ℕ),
      let b := orbitProjection G E e
      ∀ (γ : FundamentalGroup (BorelBase G E) b) (p : Path b b)
        (g : G) (lift : Path e (g • e)),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = γ →
        (∀ t, orbitProjection G E (lift t) = p t) →
        if relative then
          InducesIdentity (MulAction.fixedPoints G X) q
            ⟨fun x => g⁻¹ • x, continuous_const_smul (g⁻¹)⟩
        else
          InducesIdentity (∅ : Set ↥(MulAction.fixedPoints G X)) q
            (fixedTranslation (X := X) (g⁻¹))

theorem main : (¬ UniversallyTrivial true) ∧ UniversallyTrivial false := by
  sorry

end OMA.S_mo_491167
