import Mathlib

/-!
# Exhausting fibrations by fibrations with finite type fibers

Source: https://mathoverflow.net/questions/259963
Credit: @pankajarm

What is stated: The negation of the question asking whether every fibration
p : E -> B can be exhausted by a sequence of fibrations q_n : E_n -> B with
maps g_n : E_n -> E_{n+1} over B such that the homotopy colimit (mapping
telescope) of the E_n is weakly equivalent to E over B and every fiber of every
E_n -> B is weakly equivalent to a finite CW complex.

Reading choices:
- Fibrations are formalized as Serre fibrations (continuous maps with the
  homotopy lifting property for all cubes I^k). The counterexample R -> S^1 is
  a covering map, hence both a Hurewicz and Serre fibration, and the proof only
  uses path lifting (k = 0) for the E_n -> B.
- The homotopy colimit of the sequence E_0 -> E_1 -> ... is formalized as the
  standard mapping telescope quotient of (n : N) x E_n x I.
- Weak equivalence between E and hocolim E_n is formalized as a weak homotopy
  equivalence over B from the mapping telescope to E; weak equivalence of fibers
  to finite CW complexes allows arbitrary zig-zags of weak homotopy equivalences
  to a Mathlib finite CW complex (`Topology.CWComplex.Finite`).

Asks left out: None; this is a single yes/no question settled in the negative.

How it is settled: Refuted by the universal cover p : R -> AddCircle 1 of the
circle. Since R is nonempty and weakly equivalent to the mapping telescope, some
E_n is nonempty. Restricting the map over S^1 to E_n gives f : E_n -> R over
S^1. Using path lifting for q_n : E_n -> S^1 along loops winding k times around
S^1 for every integer k, the restriction of f to the fiber F = q_n^{-1}(0)
surjects onto Z, so ZerothHomotopy F is infinite, contradicting that any finite
CW complex has finitely many path components.
-/

namespace OMA.S_mo_259963

/-- A continuous map `p : E → B` is a Serre fibration if it has the homotopy
lifting property with respect to all cubes `Fin k → unitInterval`. -/
def IsSerreFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  Continuous p ∧
  ∀ (k : ℕ) (H : C(unitInterval × (Fin k → unitInterval), B))
    (f : C(Fin k → unitInterval, E)),
    (∀ z, H (0, z) = p (f z)) →
    ∃ H' : C(unitInterval × (Fin k → unitInterval), E),
      p ∘ H' = H ∧ ∀ z, H' (0, z) = f z

/-- Generating relation for the mapping telescope (homotopy colimit) of a
sequence `g_n : E_n → E_{n+1}`. -/
def TelescopeRel (E : ℕ → Type) (g : ∀ n, E n → E (n + 1)) :
    ((n : ℕ) × E n × unitInterval) → ((n : ℕ) × E n × unitInterval) → Prop :=
  fun a b => ∃ (n : ℕ) (x : E n), a = ⟨n, x, 1⟩ ∧ b = ⟨n + 1, g n x, 0⟩

/-- The mapping telescope (homotopy colimit) of a sequence of spaces. -/
def MappingTelescope (E : ℕ → Type) (g : ∀ n, E n → E (n + 1)) : Type :=
  Quot (TelescopeRel E g)

instance (E : ℕ → Type) [∀ n, TopologicalSpace (E n)] (g : ∀ n, E n → E (n + 1)) :
    TopologicalSpace (MappingTelescope E g) :=
  inferInstanceAs (TopologicalSpace (Quot (TelescopeRel E g)))

/-- The map induced on path components (`π₀`) by a continuous map. -/
def pi0Map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map f (fun _ _ ⟨γ⟩ => ⟨γ.map f.continuous⟩)

/-- The map induced on `n`-th homotopy groups by a continuous map. -/
def piNMap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.map
    (fun γ => ⟨f.comp γ.1, fun t ht => by
      change f (γ.1 t) = f x
      rw [γ.2 t ht]⟩)
    (fun _ _ ⟨H⟩ => ⟨{
      toFun := fun p => f (H p)
      continuous_toFun := f.continuous.comp H.continuous
      map_zero_left := fun t => by simp
      map_one_left := fun t => by simp
      prop' := fun t s hs => congrArg f (H.prop' t s hs) }⟩)

/-- A continuous map is a weak homotopy equivalence if it induces bijections on
`π₀` and on all homotopy groups `π_n` at every basepoint. -/
def IsWeakHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  Function.Bijective (pi0Map f) ∧
  ∀ (n : ℕ) (x : X), Function.Bijective (piNMap n f x)

/-- Two spaces are weakly equivalent if connected by a zig-zag of weak homotopy
equivalences. -/
def WeaklyEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  Relation.EqvGen
    (fun (A B : Σ T : Type, TopologicalSpace T) =>
      letI := A.2; letI := B.2
      ∃ f : C(A.1, B.1), IsWeakHomotopyEquiv f)
    ⟨X, inferInstance⟩ ⟨Y, inferInstance⟩

/-- A space is weakly equivalent to a finite CW complex. -/
def IsWeaklyEquivToFiniteCW (F : Type) [TopologicalSpace F] : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K) (_ : Topology.CWComplex (Set.univ : Set K)),
    Topology.CWComplex.Finite (Set.univ : Set K) ∧ WeaklyEquiv F K

theorem main :
    ¬ ∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B] (p : E → B),
      IsSerreFibration p →
      ∃ (En : ℕ → Type) (_ : ∀ n, TopologicalSpace (En n))
        (q : ∀ n, En n → B) (g : ∀ n, C(En n, En (n + 1)))
        (Φ : C(MappingTelescope En (fun n => g n), E)),
        (∀ n, IsSerreFibration (q n)) ∧
        (∀ n x, q (n + 1) (g n x) = q n x) ∧
        (∀ n x t, p (Φ (Quot.mk _ ⟨n, x, t⟩)) = q n x) ∧
        IsWeakHomotopyEquiv Φ ∧
        (∀ n (b : B), IsWeaklyEquivToFiniteCW {x : En n // q n x = b}) := by
  sorry

end OMA.S_mo_259963
