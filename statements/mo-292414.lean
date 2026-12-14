import Mathlib

/-!
MathOverflow 292414, https://mathoverflow.net/questions/292414

The author specifies reduced irreducible locally closed varieties. We work more
generally on quasi-compact integral schemes admitting an ample invertible sheaf
(the intrinsic quasi-projectivity criterion for varieties over a field).

Use the transition-function definition of a line bundle. Choose one trivializing
neighborhood of each point. Every nonempty open contains the generic point, so
the transition functions can be compared in the function field without losing
information. The reverse transition gives the regular inverse on each overlap.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace OMA.S_mo_292414

variable (X : Scheme) [IsIntegral X]

abbrev valAt (U : X.Opens) (h : Nonempty U) (s : Γ(X, U)) : X.functionField :=
  X.germToFunctionField U s

def RegularOn (U : X.Opens) (a : X.functionField) : Prop :=
  ∀ h : Nonempty U, ∃ s : Γ(X, U), valAt X U h s = a

structure Line where
  U : X → X.Opens
  mem : ∀ i, i ∈ U i
  g : X → X → X.functionField
  reg : ∀ i j, RegularOn X (U i ⊓ U j) (g i j)
  diag : ∀ i, g i i = 1
  cocycle : ∀ i j k, g i j * g j k = g i k

def unitLine : Line X where
  U := fun _ => ⊤
  mem := fun _ => trivial
  g := fun _ _ => 1
  reg := by intro i j h; exact ⟨1, map_one (X.germToFunctionField (⊤ ⊓ ⊤)).hom⟩
  diag := fun _ => rfl
  cocycle := fun _ _ _ => one_mul _

variable {X}

def coeff (L : Line X) (s : ∀ i, Γ(X, L.U i)) (i : X) : X.functionField :=
  valAt X (L.U i) ⟨i, L.mem i⟩ (s i)

/-- Local coordinates for global sections of the integer tensor power.
For degree -1 these are precisely local multipliers of maps to the structure sheaf. -/
def Glues (L : Line X) (n : ℤ) (s : ∀ i, Γ(X, L.U i)) : Prop :=
  ∀ i j, coeff L s i = L.g i j ^ n * coeff L s j

def HasDual (L : Line X) : Prop :=
  ∃ s : ∀ i, Γ(X, L.U i), Glues L (-1) s ∧ ∃ i, s i ≠ 0

/-- A morphism to the structure sheaf in local frames. On the overlap,
multiplying the input coordinate by the transition and then applying the
i-th multiplier must give the j-th multiplier, as actual regular functions. -/
def Multipliers (L : Line X) :=
  {s : ∀ i, Γ(X, L.U i) // ∀ (i j : X) (h : Nonempty ↥(L.U i ⊓ L.U j : X.Opens))
    (u : Γ(X, L.U i ⊓ L.U j)), valAt X _ h u = L.g i j →
      X.presheaf.map ((L.U i).infLELeft (L.U j)).op (s i) * u =
      X.presheaf.map ((L.U i).infLERight (L.U j)).op (s j)}

/-- The affine nonvanishing opens of positive powers form a basis. -/
def Ample (L : Line X) : Prop :=
  ∀ (V : X.Opens) (x : X), x ∈ V →
    ∃ (n : ℕ) (_ : 0 < n) (s : ∀ i, Γ(X, L.U i)), Glues L n s ∧
      ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ V ∧
        ∀ i, W ⊓ L.U i = X.basicOpen (s i)

variable (X)

/-- Every point can be separated from any disjoint closed set by a function. -/
def Separates : Prop :=
  ∀ (V : X.Opens) (x : X), x ∈ V →
    ∃ f : Γ(X, ⊤), x ∈ X.basicOpen f ∧ X.basicOpen f ≤ V

/-- No proper closed subset meets every nonempty global principal open. -/
def SmallOpens : Prop :=
  ∀ V : X.Opens, Nonempty V →
    ∃ f : Γ(X, ⊤), Nonempty (X.basicOpen f) ∧ X.basicOpen f ≤ V

/-- A proper closed subset on which no nonzero global function vanishes identically. -/
def Obstruction : Prop :=
  ∃ V : X.Opens, Nonempty V ∧ ∀ f : Γ(X, ⊤), X.basicOpen f ≤ V → f = 0

/-- Four criteria in the order of the question. The second property even forces
every line bundle to have a nonzero dual section. The last two equivalences identify nonzero maps in local frames and
the full gluing test in every degree with the single rational coordinate test. -/
theorem main :
    ∀ (Y : Scheme) [IsIntegral Y] [CompactSpace Y], (∃ L : Line Y, Ample L) →
    (Ample (unitLine Y) ↔ Separates Y) ∧
    ((∃ L : Line Y, Ample L ∧ HasDual L) ↔ SmallOpens Y) ∧
    ((∃ L : Line Y, Ample L ∧ ¬ HasDual L) ↔ Obstruction Y) ∧
    ((∀ L : Line Y, Ample L → ¬ HasDual L) ↔ Obstruction Y) ∧
    (SmallOpens Y → ∀ L : Line Y, HasDual L) ∧
    (Separates Y ↔ Y.IsQuasiAffine) ∧
    (SmallOpens Y ↔ ∃ f : Γ(Y, ⊤), Nonempty (Y.basicOpen f) ∧ IsAffineOpen (Y.basicOpen f)) ∧
    (∀ L : Line Y, HasDual L ↔ Nontrivial (Multipliers L)) ∧
    (∀ (L : Line Y) (n : ℤ) (s : ∀ i, Γ(Y, L.U i)) (j : Y),
      Glues L n s ↔ ∃ a : Y.functionField, ∀ i, coeff L s i = L.g i j ^ n * a) := by sorry

end OMA.S_mo_292414
