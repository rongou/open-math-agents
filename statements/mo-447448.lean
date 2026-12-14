import Mathlib

namespace OMA.S_mo_447448

universe u

abbrev Simplex (M : Type u) [TopologicalSpace M] (d : ℕ) :=
  C(stdSimplex ℝ (Fin (d + 1)), M)

abbrev Chain (M : Type u) [TopologicalSpace M] (R : Type) [Zero R] (d : ℕ) :=
  Simplex M d →₀ R

abbrev Cochain (M : Type u) [TopologicalSpace M] (R : Type) (d : ℕ) :=
  Simplex M d → R

variable {M : Type u} [TopologicalSpace M]

/-- Restrict a singular simplex to the given ordered list of vertices. -/
noncomputable def restrictSimplex {d e : ℕ} (f : Fin (e + 1) → Fin (d + 1))
    (s : Simplex M d) : Simplex M e :=
  s.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

noncomputable def face {d : ℕ} (s : Simplex M (d + 1)) (i : Fin (d + 2)) :
    Simplex M d :=
  restrictSimplex i.succAbove s

noncomputable def front (p q : ℕ) (s : Simplex M (p + q)) : Simplex M p :=
  restrictSimplex (fun i => ⟨i.val, by omega⟩) s

noncomputable def back (p q : ℕ) (s : Simplex M (p + q)) : Simplex M q :=
  restrictSimplex (fun i => ⟨p + i.val, by omega⟩) s

noncomputable def boundary {R : Type} [Ring R] {d : ℕ}
    (c : Chain M R (d + 1)) : Chain M R d :=
  c.sum fun s r => ∑ i : Fin (d + 2), Finsupp.single (face s i) ((-1) ^ i.val * r)

noncomputable def coboundary {R : Type} [Ring R] {d : ℕ}
    (a : Cochain M R d) : Cochain M R (d + 1) :=
  fun s => ∑ i : Fin (d + 2), (-1) ^ i.val * a (face s i)

noncomputable def cup {p q : ℕ} (a : Cochain M (ZMod 2) p)
    (b : Cochain M (ZMod 2) q) : Cochain M (ZMod 2) (p + q) :=
  fun s => a (front p q s) * b (back p q s)

/-- Connect for ℤ₂ → ℤ₄ → ℤ₂ using the lift taking values 0 and 1. -/
noncomputable def bockstein (a : Cochain M (ZMod 2) 1) : Cochain M (ZMod 2) 2 :=
  fun s => ((coboundary (fun e => (a e).val : Cochain M (ZMod 4) 1) s).val / 2 : ℕ)

noncomputable def reduceModTwo {d : ℕ} (c : Chain M ℤ d) : Chain M (ZMod 2) d :=
  Finsupp.mapRange (fun z : ℤ => (z : ZMod 2)) (by simp) c

/-- The chain belongs to the singular subcomplex of the complement of x. -/
def avoids {d : ℕ} (c : Chain M ℤ d) (x : M) : Prop :=
  ∀ s, c s ≠ 0 → x ∉ Set.range s

/-- An integral cycle representing a generator in each local relative homology group. -/
def isFundamentalCycle (c : Chain M ℤ 3) : Prop :=
  boundary c = 0 ∧
    ∀ x : M, ∀ z : Chain M ℤ 3, avoids (boundary z) x →
      ∃ k : ℤ, ∃ w : Chain M ℤ 4, avoids (z - k • c - boundary w) x

/-- Capping with the fundamental chain sends a representative of the dual to
a representative of the given surface class. -/
noncomputable def isPoincareDual (a : Cochain M (ZMod 2) 1)
    (c : Chain M (ZMod 2) 3) (surface : Chain M (ZMod 2) 2) : Prop :=
  coboundary a = 0 ∧ boundary surface = 0 ∧
    ∃ w : Chain M (ZMod 2) 3,
      (c.sum fun s r => Finsupp.single (back 1 2 s) (r * a (front 1 2 s))) -
        surface = boundary w

def evaluate (a : Cochain M (ZMod 2) 3) (c : Chain M (ZMod 2) 3) : ZMod 2 :=
  c.sum fun s r => r * a s

noncomputable def phase (k : ZMod 2) : Circle :=
  Circle.exp (Real.pi * k.val)

/--
https://mathoverflow.net/questions/447448, asked by Andrea Antinucci.

The mod-two part of the formula question is whether the proposed Bockstein
phase agrees with the phase of the cohomological triple self-intersection.
Mark Grant proposes evaluating the cup cube of the Poincaré dual on the
fundamental class. Michael Albanese identifies the two integrands for n = 2.
Tom Goodwillie identifies their common evaluation as the triple
self-intersection number with mod-two coefficients.

The phrase orientable three-manifold gives the Euclidean three-dimensional
chart condition and the integral fundamental cycle encoding an orientation.
Ordinary absolute homology and integration over M₃ are read in the closed
manifold convention, so M is compact and has charts without boundary.
The integral fundamental cycle is reduced modulo two for evaluation.
The sentence starting with Given Σ specifies a homology class and its
Poincaré dual. They are represented by singular cycles and cocycles, with
duality expressed by capping with the fundamental cycle up to boundary.
The displayed coefficient sequence at n = 2 uses multiplication by two
followed by reduction, and the displayed exponential sends 0 to 1 and
1 to −1. The cup and cap products use front and back faces.

Control: on a single tetrahedron, checked all eight assignments to its three
successive edges, extending to other edges by the cocycle condition. The
Bockstein evaluation and the cup cube agreed in each case, including the
nonzero case with all three successive edges equal to 1.

Not stated here: the proposed extension to other moduli, the interpretation
via triple points of an immersed surface, the possible Euler characteristic
relation, and the request for references. These are separate questions.
-/
theorem main :
    ∀ [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      (c : Chain M ℤ 3) (_hc : isFundamentalCycle c)
      (surface : Chain M (ZMod 2) 2) (a : Cochain M (ZMod 2) 1)
      (_ha : isPoincareDual a (reduceModTwo c) surface),
    phase (evaluate (cup a (bockstein a)) (reduceModTwo c)) =
      phase (evaluate (cup a (cup a a)) (reduceModTwo c)) := by
  sorry

end OMA.S_mo_447448
