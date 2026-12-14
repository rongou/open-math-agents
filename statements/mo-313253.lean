import Mathlib.Topology.Connected.PathConnected

/-!
# MathOverflow 313253: Maps with the Right Lifting Property against Cofibrations of Compact Spaces

Formalization of the structural properties of maps having the right lifting property (RLP)
against all Hurewicz cofibrations between compact Hausdorff spaces:
1. Every such map is an acyclic Serre fibration (RLP against all cube boundary inclusions
   `∂I^n ↪ I^n`).
2. Every such map has the homotopy lifting property (HLP) with respect to all compact
   Hausdorff spaces.
3. Every such map is surjective, admits fiberwise homotopies between any two compact-domain
   lifts over the same base map, and admits a continuous global section over any compact
   Hausdorff base.
4. Strict separation from Hurewicz fibrations: there exists a continuous bijection having
   the RLP against all cofibrations of compact Hausdorff spaces that is not a Hurewicz
   fibration.
5. Obstruction to being the fibrations of a model structure whose weak equivalences detect
   path components: any space whose terminal map has this RLP is path-connected, whereas the
   two-point discrete space `Bool` fails to be fibrant.
6. Closure under composition, pullbacks, and retracts.
-/

namespace OMA.S_mo_313253

/-- The right lifting property of `p : E → B` against `i : A → X` in the category of
topological spaces. -/
def HasRLP {A X E B : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace E] [TopologicalSpace B] (i : A → X) (p : E → B) : Prop :=
  ∀ (f : A → E) (g : X → B), Continuous f → Continuous g →
    (∀ a, p (f a) = g (i a)) →
    ∃ h : X → E, Continuous h ∧ (∀ a, h (i a) = f a) ∧ (∀ x, p (h x) = g x)

/-- A continuous map `i : A → X` is a Hurewicz cofibration if it has the homotopy extension
property with respect to every topological space `Y`. -/
def IsCofibration {A X : Type} [TopologicalSpace A] [TopologicalSpace X] (i : A → X) : Prop :=
  Continuous i ∧
  ∀ (Y : Type) [TopologicalSpace Y] (f : X → Y) (H : A × unitInterval → Y),
    Continuous f → Continuous H → (∀ a, H (a, 0) = f (i a)) →
    ∃ H' : X × unitInterval → Y, Continuous H' ∧
      (∀ x, H' (x, 0) = f x) ∧ (∀ a t, H' (i a, t) = H (a, t))

/-- A map `p : E → B` has the right lifting property against all cofibrations of compact
Hausdorff spaces. -/
def HasRLPCompactCofib {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  ∀ (A X : Type) [TopologicalSpace A] [TopologicalSpace X]
    [CompactSpace A] [T2Space A] [CompactSpace X] [T2Space X]
    (i : A → X), IsCofibration i → HasRLP i p

/-- A map `p : E → B` is a Hurewicz fibration if it has the homotopy lifting property with
respect to every topological space `Y`. -/
def IsHurewiczFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y], HasRLP (fun y : Y => (y, (0 : unitInterval))) p

/-- A map `p : E → B` has the homotopy lifting property with respect to all compact Hausdorff
spaces. -/
def IsCompactHurewiczFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
    HasRLP (fun k : K => (k, (0 : unitInterval))) p

/-- The boundary `∂I^n` of the `n`-dimensional unit cube `I^n`. -/
def cubeBoundary (n : ℕ) : Set (Fin n → unitInterval) :=
  {x | ∃ j : Fin n, x j = 0 ∨ x j = 1}

/-- A map `p : E → B` is an acyclic Serre fibration if it has the right lifting property
against every cube boundary inclusion `∂I^n ↪ I^n`. -/
def IsAcyclicSerreFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  ∀ n : ℕ, HasRLP (Subtype.val : cubeBoundary n → (Fin n → unitInterval)) p

theorem main :
    (∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B),
      HasRLPCompactCofib p → IsAcyclicSerreFibration p) ∧
    (∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B),
      HasRLPCompactCofib p → IsCompactHurewiczFibration p) ∧
    (∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B),
      HasRLPCompactCofib p → Function.Surjective p) ∧
    (∀ {E B K : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]
      [CompactSpace K] [T2Space K] (p : E → B) (f₀ f₁ : K → E),
      Continuous p → HasRLPCompactCofib p → Continuous f₀ → Continuous f₁ → (∀ k, p (f₀ k) = p (f₁ k)) →
      ∃ H : K × unitInterval → E, Continuous H ∧
        (∀ k, H (k, 0) = f₀ k) ∧ (∀ k, H (k, 1) = f₁ k) ∧ (∀ k t, p (H (k, t)) = p (f₀ k))) ∧
    (∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [CompactSpace B] [T2Space B]
      (p : E → B), HasRLPCompactCofib p → ∃ s : B → E, Continuous s ∧ ∀ b, p (s b) = b) ∧
    (∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : E → B),
      Continuous p ∧ Function.Bijective p ∧ HasRLPCompactCofib p ∧ ¬ IsHurewiczFibration p) ∧
    (∀ (R : Type) [TopologicalSpace R],
      HasRLPCompactCofib (fun _ : R => ()) → PathConnectedSpace R) ∧
    (¬ HasRLPCompactCofib (fun _ : Bool => ())) ∧
    (∀ {E₁ E₂ B : Type} [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace B]
      (p₁ : E₁ → E₂) (p₂ : E₂ → B), Continuous p₁ →
      HasRLPCompactCofib p₁ → HasRLPCompactCofib p₂ → HasRLPCompactCofib (p₂ ∘ p₁)) ∧
    (∀ {E B B' : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
      (p : E → B) (u : B' → B), Continuous u → HasRLPCompactCofib p →
      HasRLPCompactCofib (fun q : {q : B' × E // u q.1 = p q.2} => q.1.1)) ∧
    (∀ {E₁ B₁ E₂ B₂ : Type} [TopologicalSpace E₁] [TopologicalSpace B₁]
      [TopologicalSpace E₂] [TopologicalSpace B₂]
      (p₁ : E₁ → B₁) (p₂ : E₂ → B₂) (sE : E₁ → E₂) (rE : E₂ → E₁) (sB : B₁ → B₂) (rB : B₂ → B₁),
      Continuous sE → Continuous rE → Continuous sB →
      (∀ e, rE (sE e) = e) → (∀ b, rB (sB b) = b) →
      (∀ e, p₂ (sE e) = sB (p₁ e)) → (∀ e, p₁ (rE e) = rB (p₂ e)) →
      HasRLPCompactCofib p₂ → HasRLPCompactCofib p₁) := by
  sorry

end OMA.S_mo_313253
