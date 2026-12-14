import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_114483

-- ============================================================================
-- Part 1: Complete Intersection Koszul Resolution & Adjunction Formula in P^N
-- ============================================================================

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def fallingProd (t : Int) : Nat → Int
  | 0 => 1
  | n + 1 => (t - (n : Int)) * fallingProd t n

-- N! * C(t + N, N) = (t + 1)(t + 2)...(t + N)
def projBinom (N : Nat) (t : Int) : Int :=
  fallingProd (t + (N : Int)) N

-- Iterated finite difference implementing the Koszul resolution alternating sum
def iterDiff : List Nat → (Int → Int) → Int → Int
  | [], f, t => f t
  | d :: ds, f, t => iterDiff ds f t - iterDiff ds f (t - (d : Int))

def listProd : List Nat → Nat
  | [] => 1
  | d :: ds => d * listProd ds

def listSum : List Nat → Nat
  | [] => 0
  | d :: ds => d + listSum ds

-- ============================================================================
-- Part 2: Hilbert-Burch Resolution in P^3 (3-Generator ACM Curves)
-- ============================================================================

-- 6 * P_{R/I}(t) for 0 -> R(-a1) + R(-a2) -> R(-d1) + R(-d2) + R(-d3) -> R -> R/I -> 0
def hbHilb6 (d1 d2 d3 a1 a2 : Nat) (t : Int) : Int :=
  projBinom 3 t
    - projBinom 3 (t - (d1 : Int)) - projBinom 3 (t - (d2 : Int)) - projBinom 3 (t - (d3 : Int))
    + projBinom 3 (t - (a1 : Int)) + projBinom 3 (t - (a2 : Int))

def hbDeg (d1 d2 d3 a1 a2 : Nat) : Int :=
  ((a1 : Int) ^ 2 + (a2 : Int) ^ 2 - (d1 : Int) ^ 2 - (d2 : Int) ^ 2 - (d3 : Int) ^ 2) / 2

def hbGenus (d1 d2 d3 a1 a2 : Nat) : Int :=
  1 + (((a1 : Int) ^ 3 + (a2 : Int) ^ 3 - (d1 : Int) ^ 3 - (d2 : Int) ^ 3 - (d3 : Int) ^ 3)
       - 6 * ((a1 : Int) ^ 2 + (a2 : Int) ^ 2 - (d1 : Int) ^ 2 - (d2 : Int) ^ 2 - (d3 : Int) ^ 2)) / 6

-- ============================================================================
-- Part 3: Concrete Homogeneous Polynomials & 3x2 Hilbert-Burch Matrices in P^3
-- ============================================================================

def IsHomogDeg {R : Type} [CommRing R] (d : Nat) (F : (Fin 4 → R) → R) : Prop :=
  ∀ (c : R) (p : Fin 4 → R), F (fun i => c * p i) = c ^ d * F p

def hbMinor1 {R : Type} [CommRing R] (M : Fin 3 → Fin 2 → (Fin 4 → R) → R) (p : Fin 4 → R) : R :=
  M ⟨1, by omega⟩ ⟨0, by omega⟩ p * M ⟨2, by omega⟩ ⟨1, by omega⟩ p -
  M ⟨2, by omega⟩ ⟨0, by omega⟩ p * M ⟨1, by omega⟩ ⟨1, by omega⟩ p

def hbMinor2 {R : Type} [CommRing R] (M : Fin 3 → Fin 2 → (Fin 4 → R) → R) (p : Fin 4 → R) : R :=
  -(M ⟨0, by omega⟩ ⟨0, by omega⟩ p * M ⟨2, by omega⟩ ⟨1, by omega⟩ p -
    M ⟨2, by omega⟩ ⟨0, by omega⟩ p * M ⟨0, by omega⟩ ⟨1, by omega⟩ p)

def hbMinor3 {R : Type} [CommRing R] (M : Fin 3 → Fin 2 → (Fin 4 → R) → R) (p : Fin 4 → R) : R :=
  M ⟨0, by omega⟩ ⟨0, by omega⟩ p * M ⟨1, by omega⟩ ⟨1, by omega⟩ p -
  M ⟨1, by omega⟩ ⟨0, by omega⟩ p * M ⟨0, by omega⟩ ⟨1, by omega⟩ p

def IsHBMatrix {R : Type} [CommRing R] (d1 d2 d3 a1 a2 : Nat)
    (M : Fin 3 → Fin 2 → (Fin 4 → R) → R) : Prop :=
  d1 ≤ a1 ∧ d2 ≤ a1 ∧ d3 ≤ a1 ∧
  d1 ≤ a2 ∧ d2 ≤ a2 ∧ d3 ≤ a2 ∧
  a1 + a2 = d1 + d2 + d3 ∧
  IsHomogDeg (a1 - d1) (M ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
  IsHomogDeg (a1 - d2) (M ⟨1, by omega⟩ ⟨0, by omega⟩) ∧
  IsHomogDeg (a1 - d3) (M ⟨2, by omega⟩ ⟨0, by omega⟩) ∧
  IsHomogDeg (a2 - d1) (M ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
  IsHomogDeg (a2 - d2) (M ⟨1, by omega⟩ ⟨1, by omega⟩) ∧
  IsHomogDeg (a2 - d3) (M ⟨2, by omega⟩ ⟨1, by omega⟩)

-- Benchmark 1: Twisted cubic (generator degrees (2,2,2), syzygy degrees (3,3), deg 3, g = 0)
def twistedCubicMat (R : Type) [CommRing R] : Fin 3 → Fin 2 → (Fin 4 → R) → R
  | ⟨0, _⟩, ⟨0, _⟩ => fun p => p ⟨0, by omega⟩
  | ⟨1, _⟩, ⟨0, _⟩ => fun p => p ⟨1, by omega⟩
  | ⟨2, _⟩, ⟨0, _⟩ => fun p => p ⟨2, by omega⟩
  | ⟨0, _⟩, ⟨1, _⟩ => fun p => p ⟨1, by omega⟩
  | ⟨1, _⟩, ⟨1, _⟩ => fun p => p ⟨2, by omega⟩
  | ⟨2, _⟩, ⟨1, _⟩ => fun p => p ⟨3, by omega⟩

-- Witness A: 3 quartic generators (4,4,4), syzygy degrees (6,6), deg 12, g = 17
def quarticMat66 (R : Type) [CommRing R] : Fin 3 → Fin 2 → (Fin 4 → R) → R
  | ⟨0, _⟩, ⟨0, _⟩ => fun p => p ⟨0, by omega⟩ ^ 2
  | ⟨1, _⟩, ⟨0, _⟩ => fun p => p ⟨1, by omega⟩ ^ 2
  | ⟨2, _⟩, ⟨0, _⟩ => fun p => p ⟨2, by omega⟩ ^ 2
  | ⟨0, _⟩, ⟨1, _⟩ => fun p => p ⟨1, by omega⟩ ^ 2
  | ⟨1, _⟩, ⟨1, _⟩ => fun p => p ⟨2, by omega⟩ ^ 2
  | ⟨2, _⟩, ⟨1, _⟩ => fun p => p ⟨3, by omega⟩ ^ 2

-- Witness B: 3 quartic generators (4,4,4), syzygy degrees (5,7), deg 13, g = 21
def quarticMat57 (R : Type) [CommRing R] : Fin 3 → Fin 2 → (Fin 4 → R) → R
  | ⟨0, _⟩, ⟨0, _⟩ => fun p => p ⟨0, by omega⟩
  | ⟨1, _⟩, ⟨0, _⟩ => fun p => p ⟨1, by omega⟩
  | ⟨2, _⟩, ⟨0, _⟩ => fun p => p ⟨2, by omega⟩
  | ⟨0, _⟩, ⟨1, _⟩ => fun p => p ⟨1, by omega⟩ ^ 3
  | ⟨1, _⟩, ⟨1, _⟩ => fun p => p ⟨2, by omega⟩ ^ 3
  | ⟨2, _⟩, ⟨1, _⟩ => fun p => p ⟨3, by omega⟩ ^ 3

-- ============================================================================
-- Main Theorem: Genus of Complete vs Non-Complete Intersections (mo-114483)
-- ============================================================================

theorem main :
    -- Part 1: Complete intersection Koszul Hilbert polynomial & exact genus formula in P^N (all N >= 2)
    (∀ (N : Nat) (ds : List Nat), 2 ≤ N → ds.length = N - 1 →
      (∀ t : Int,
        2 * iterDiff ds (projBinom N) t =
          (natFact N : Int) *
            (2 * (listProd ds : Int) * t -
              (listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1))) ∧
      2 * ((natFact N : Int) - iterDiff ds (projBinom N) 0) - 2 * (natFact N : Int) =
        (natFact N : Int) * ((listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1))) ∧
    -- Part 2: Hilbert-Burch resolution in P^3 — exact degree and arithmetic genus from full Betti shifts
    (∀ (d1 d2 d3 a1 a2 : Nat), a1 + a2 = d1 + d2 + d3 →
      ∀ t : Int,
        hbHilb6 d1 d2 d3 a1 a2 t =
          6 * hbDeg d1 d2 d3 a1 a2 * t + 6 * (1 - hbGenus d1 d2 d3 a1 a2)) ∧
    -- Part 3: Concrete 3x2 Hilbert-Burch matrices — homogeneity, exact column syzygies, and witnesses
    (∀ (R : Type) [CommRing R], (1 : R) ≠ 0 →
      -- (3a) General homogeneity & exact column syzygies of the 2x2 minors
      (∀ (d1 d2 d3 a1 a2 : Nat) (M : Fin 3 → Fin 2 → (Fin 4 → R) → R),
        IsHBMatrix d1 d2 d3 a1 a2 M →
        IsHomogDeg d1 (hbMinor1 M) ∧
        IsHomogDeg d2 (hbMinor2 M) ∧
        IsHomogDeg d3 (hbMinor3 M) ∧
        (∀ p : Fin 4 → R,
          M ⟨0, by omega⟩ ⟨0, by omega⟩ p * hbMinor1 M p +
          M ⟨1, by omega⟩ ⟨0, by omega⟩ p * hbMinor2 M p +
          M ⟨2, by omega⟩ ⟨0, by omega⟩ p * hbMinor3 M p = 0) ∧
        (∀ p : Fin 4 → R,
          M ⟨0, by omega⟩ ⟨1, by omega⟩ p * hbMinor1 M p +
          M ⟨1, by omega⟩ ⟨1, by omega⟩ p * hbMinor2 M p +
          M ⟨2, by omega⟩ ⟨1, by omega⟩ p * hbMinor3 M p = 0)) ∧
      -- (3b) Twisted cubic benchmark: (2,2,2) / (3,3), non-vanishing minor, deg = 3, g = 0
      (IsHBMatrix 2 2 2 3 3 (twistedCubicMat R) ∧
       (∃ p : Fin 4 → R, hbMinor1 (twistedCubicMat R) p ≠ 0) ∧
       hbDeg 2 2 2 3 3 = 3 ∧ hbGenus 2 2 2 3 3 = 0) ∧
      -- (3c) Same minimal generator degrees (4,4,4) with distinct syzygies (6,6) vs (5,7) -> deg 12 vs 13, g = 17 vs 21
      (IsHBMatrix 4 4 4 6 6 (quarticMat66 R) ∧
       (∃ p : Fin 4 → R, hbMinor1 (quarticMat66 R) p ≠ 0) ∧
       hbDeg 4 4 4 6 6 = 12 ∧ hbGenus 4 4 4 6 6 = 17) ∧
      (IsHBMatrix 4 4 4 5 7 (quarticMat57 R) ∧
       (∃ p : Fin 4 → R, hbMinor1 (quarticMat57 R) p ≠ 0) ∧
       hbDeg 4 4 4 5 7 = 13 ∧ hbGenus 4 4 4 5 7 = 21)) ∧
    -- Part 4: Negative answer to mo-114483 — no genus formula depends only on defining degrees (and infinite d >= 4 family)
    ((¬ ∃ f : Nat → Nat → Nat → Int,
        ∀ d1 d2 d3 a1 a2 : Nat,
          d1 < a1 → d2 < a1 → d3 < a1 → d1 < a2 → d2 < a2 → d3 < a2 →
          a1 + a2 = d1 + d2 + d3 → f d1 d2 d3 = hbGenus d1 d2 d3 a1 a2) ∧
     (∀ d : Nat, 4 ≤ d →
        hbDeg d d d (d + 1) (2 * d - 1) - hbDeg d d d (d + 2) (2 * d - 2) = (d : Int) - 3 ∧
        2 * (hbGenus d d d (d + 1) (2 * d - 1) - hbGenus d d d (d + 2) (2 * d - 2)) =
          (3 * (d : Int) - 4) * ((d : Int) - 3))) := by
  sorry

end OMA.S_mo_114483
