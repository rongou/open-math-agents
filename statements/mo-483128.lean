import Mathlib

namespace OMA.S_mo_483128

open Set
open scoped BigOperators

structure CompactANR where
  carrier : Type
  [metric : MetricSpace carrier]
  compact : CompactSpace carrier
  neighborhoodRetract :
    ∀ (Y : Type) [MetricSpace Y] (e : carrier → Y), Topology.IsClosedEmbedding e →
      ∃ (V : Set Y) (he : ∀ x, e x ∈ V), IsOpen V ∧
        ∃ r : C(V, carrier), ∀ x, r ⟨e x, he x⟩ = x

instance (X : CompactANR) : MetricSpace X.carrier := X.metric

def Admissible {X : CompactANR} (f : C(X.carrier, X.carrier)) (U : Set X.carrier) : Prop :=
  IsOpen U ∧ ∀ x ∈ frontier U, f x ≠ x

structure AdmissibleTriple where
  space : CompactANR
  map : C(space.carrier, space.carrier)
  region : Set space.carrier
  admissible : Admissible map region

abbrev IndexExpression := Option AdmissibleTriple →₀ ℤ

noncomputable def indexSymbol (A : AdmissibleTriple) : IndexExpression :=
  Finsupp.single (some A) 1

noncomputable def integerSymbol (n : ℤ) : IndexExpression :=
  Finsupp.single none n

def homotopySlice {X : CompactANR}
    (H : C(unitInterval × X.carrier, X.carrier)) (t : unitInterval) :
    C(X.carrier, X.carrier) :=
  ⟨fun x => H (t, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

inductive IndexRelation : IndexExpression → Prop
  | localization {X : CompactANR} {f g : C(X.carrier, X.carrier)}
      {U : Set X.carrier} (hf : Admissible f U) (hg : Admissible g U)
      (agree : Set.EqOn f g (closure U)) :
      IndexRelation (indexSymbol ⟨X, f, U, hf⟩ - indexSymbol ⟨X, g, U, hg⟩)
  | homotopy {X : CompactANR} (H : C(unitInterval × X.carrier, X.carrier))
      (U : Set X.carrier) (h : ∀ t, Admissible (homotopySlice H t) U) :
      IndexRelation (indexSymbol ⟨X, homotopySlice H 0, U, h 0⟩ -
        indexSymbol ⟨X, homotopySlice H 1, U, h 1⟩)
  | additivity {X : CompactANR} {f : C(X.carrier, X.carrier)}
      {U : Set X.carrier} (hU : Admissible f U)
      (k : ℕ) (V : Fin k → Set X.carrier) (hV : ∀ i, Admissible f (V i))
      (inside : ∀ i, V i ⊆ U) (disjoint : Pairwise fun i j => Disjoint (V i) (V j))
      (covers : ∀ x ∈ U, f x = x → ∃ i, x ∈ V i) :
      IndexRelation (indexSymbol ⟨X, f, U, hU⟩ -
        ∑ i : Fin k, indexSymbol ⟨X, f, V i, hV i⟩)
  | normalization {X : CompactANR} (p : X.carrier) (U : Set X.carrier)
      (hU : Admissible (ContinuousMap.const X.carrier p) U) (hp : p ∈ U) :
      IndexRelation (indexSymbol ⟨X, ContinuousMap.const X.carrier p, U, hU⟩ -
        integerSymbol 1)
  | commutativity {X Y : CompactANR}
      (f : C(X.carrier, Y.carrier)) (g : C(Y.carrier, X.carrier))
      (U : Set X.carrier) (hU : Admissible (g.comp f) U)
      (hV : Admissible (f.comp g) (g ⁻¹' U)) :
      IndexRelation (indexSymbol ⟨X, g.comp f, U, hU⟩ -
        indexSymbol ⟨Y, f.comp g, g ⁻¹' U, hV⟩)

def HasIndex (A : AdmissibleTriple) (n : ℤ) : Prop :=
  indexSymbol A - integerSymbol n ∈ AddSubgroup.closure {r | IndexRelation r}

/--
Ghfjskal asks whether, for every compact ANR and every continuous self-map of it,
there is one bound for the absolute value of Brown’s index over all admissible
open sets. https://mathoverflow.net/questions/483128

The phrase any fixed compact ANR uses the compact metric convention of Brown’s
index theory and includes disconnected compact ANRs. Compact metric spaces are
represented in Lean’s base type universe up to homeomorphism.
The asker’s last comment specifies admissibility by excluding fixed points of the
self-map on the boundary in the ambient space. An integer bound suffices for the
strict inequality in the question because the index is integer-valued.

The edit permits the axiomatic definition. IndexRelation uses Brown’s equivalent
five-axiom presentation with constant-map normalization, from section 1 of
https://msp.org/pjm/1970/35-3/pjm-v35-n3-p03-p.pdf.
HasIndex A n expresses that the equation between the formal index of A
and the integer n is an integer linear consequence of those relations.
Evaluating each index symbol at Brown’s index and each integer symbol at its
integer shows that every equation so obtained is valid for Brown’s index.
Conversely, Brown’s computation in sections 2 and 3 derives the index from
these relations. The reduction for compact metric ANRs uses homotopy and
commutativity to transfer the calculation to a finite polyhedron.

Numerical control on the unit interval used the displacement
$f(x)-x=x^2(1-x)\sin(\pi/x)$ for $x>0$, with $f(0)=0$.
For $k=1,3,5,7,9$, the endpoint signs on $(2/(2k+3),2/(2k+1))$
were compared with the one-dimensional index formula, giving local index
$+1$ on each and index $1,2,3,4,5$ on their successive unions.
-/
theorem main :
    ∀ (X : CompactANR) (f : C(X.carrier, X.carrier)), ∃ M : ℤ,
      ∀ (U : Set X.carrier) (hU : Admissible f U) (n : ℤ),
        HasIndex ⟨X, f, U, hU⟩ n → |n| < M := by
  sorry

end OMA.S_mo_483128
