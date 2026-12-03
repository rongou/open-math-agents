import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Longest circular arc in a convex polygon

Source: https://mathoverflow.net/questions/460021, Nandakumar R (CC BY-SA).
Formalization: @davidNbreslauer.

The finite intersection of closed half-planes is assumed bounded with interior.
An arc is specified by a circle, its unit middle direction and a half-angle
in (0,π]. The value π represents a full circle. The polynomial optimization
uses the Chebyshev identity cos(mβ)=T_m(cos β) for m equal angular chords.
The example triangle has vertices (-4,0), (4,0) and (0,1).
-/

namespace OMA.S_mo_460021
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Halfplane := ℝ × ℝ × ℝ

def region {n : ℕ} (p : Fin n → Halfplane) (z : Point) : Prop :=
  ∀ i, (p i).1 * z.1 + (p i).2.1 * z.2 ≤ (p i).2.2

def SolidBounded (P : Point → Prop) : Prop :=
  (∃ z : Point, ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Point,
    (x.1-z.1)^2 + (x.2-z.2)^2 < ρ^2 → P x) ∧
  ∃ R : ℝ, ∀ x : Point, P x → x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2

structure CircularArc where
  center : Point
  middle : Point
  unit : middle.1^2 + middle.2^2 = 1
  r : ℝ
  pos : 0 < r
  a : ℝ
  angle : 0 < a ∧ a ≤ Real.pi

def length (A : CircularArc) : ℝ := 2 * A.r * A.a

def capFits (P : Point → Prop) (c e : Point) (r bound : ℝ) : Prop :=
  ∀ u : Point, u.1^2 + u.2^2 = 1 → bound ≤ e.1*u.1 + e.2*u.2 →
    P (c.1 + r*u.1, c.2 + r*u.2)

def Fits (P : Point → Prop) (A : CircularArc) : Prop :=
  capFits P A.center A.middle A.r (Real.cos A.a)

def Longest (P : Point → Prop) (A : CircularArc) : Prop :=
  Fits P A ∧ ∀ B : CircularArc, Fits P B → length B ≤ length A

/-- Chebyshev polynomial of the first kind, evaluated by its recurrence. -/
def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*cheb x (n+1) - cheb x n

structure ChordData where
  center : Point
  middle : Point
  r : ℝ
  t : ℝ
  s : ℝ

def admissible (P : Point → Prop) (m : ℕ) (B : ChordData) : Prop :=
  B.middle.1^2 + B.middle.2^2 = 1 ∧ 0 < B.r ∧ 0 < B.s ∧
  B.t^2+B.s^2 = 1 ∧ Real.cos (Real.pi/m) ≤ B.t ∧
  capFits P B.center B.middle B.r (cheb B.t m)

def score (m : ℕ) (B : ChordData) : ℝ := 2*m*B.r*B.s

def endpoints (A : CircularArc) (sign : ℝ) : Point :=
  let x := A.middle.1
  let y := A.middle.2
  let c := Real.cos A.a
  let s := sign * Real.sin A.a
  (A.center.1 + A.r*(c*x-s*y), A.center.2 + A.r*(s*x+c*y))

def thinTriangle (p : Point) : Prop :=
  0 ≤ p.2 ∧ p.1 + 4*p.2 ≤ 4 ∧ -p.1 + 4*p.2 ≤ 4

def corner (p : Point) : Prop := p = (-4,0) ∨ p = (4,0) ∨ p = (0,1)

/-- Existence, a finite real-algebraic optimization with uniform multiplicative
accuracy, exclusion of strict major arcs, and a negative answer to the vertex
endpoint question. All radii, lengths and angles are physical Euclidean ones. -/
theorem main :
    (∀ (n : ℕ) (p : Fin n → Halfplane), SolidBounded (region p) →
      (∃ A, Longest (region p) A) ∧
      (∀ A, Longest (region p) A → A.a ≤ Real.pi/2 ∨ A.a = Real.pi) ∧
      ∀ (m : ℕ), 2 ≤ m → ∃ B : ChordData,
        admissible (region p) m B ∧
        (∀ C : ChordData, admissible (region p) m C → score m C ≤ score m B) ∧
        ∃ A : CircularArc, Fits (region p) A ∧ A.center = B.center ∧
          A.middle = B.middle ∧ A.r = B.r ∧ Real.cos (A.a/m) = B.t ∧
          Real.sin (A.a/m) = B.s ∧ score m B ≤ length A ∧
          ∀ C : CircularArc, Fits (region p) C →
            (1 - (Real.pi / m)^2/6) * length C ≤ score m B) ∧
    (∃ A, Longest thinTriangle A) ∧
    (∀ A, Longest thinTriangle A → A.a < Real.pi ∧
      ¬corner (endpoints A 1) ∧ ¬corner (endpoints A (-1))) := by
  sorry

end
end OMA.S_mo_460021
