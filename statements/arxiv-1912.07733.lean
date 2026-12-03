import Mathlib

/-!
# Intersection of finite last-passage geodesics

Lingfu Zhang, *Optimal Exponent for Coalescence of Finite Geodesics in Exponential Last
Passage Percolation*, Lemma 2.1.
https://arxiv.org/abs/1912.07733

A directed lattice path has one vertex on each antidiagonal between its endpoints.
The intersection of two finite geodesics is either empty or is itself the geodesic
between the first and last common vertices. The statement is deterministic for
weight realizations with unique geodesics, as in the exponential model.
-/

namespace OMA.S_arxiv_1912_07733

def vertex (p : ℤ → ℤ) (t : ℤ) : ℤ × ℤ := (p t, t - p t)

def trace (a b : ℤ) (p : ℤ → ℤ) : Set (ℤ × ℤ) :=
  {z | z.1 + z.2 ∈ Set.Icc a b ∧ p (z.1 + z.2) = z.1}

def IsPath (a b x y : ℤ) (p : ℤ → ℤ) : Prop :=
  p a = x ∧ p b = y ∧
    ∀ t ∈ Set.Ico a b, p (t + 1) = p t ∨ p (t + 1) = p t + 1

-- The terminal weight is fixed by the endpoints and can be omitted in comparisons.
noncomputable def score (w : ℤ × ℤ → ℝ) (a b : ℤ) (p : ℤ → ℤ) : ℝ :=
  ∑ t ∈ Finset.Ico a b, w (vertex p t)

def IsGeodesic (w : ℤ × ℤ → ℝ) (a b x y : ℤ) (p : ℤ → ℤ) : Prop :=
  IsPath a b x y p ∧ ∀ q, IsPath a b x y q →
    score w a b q ≤ score w a b p ∧
    (score w a b q = score w a b p → Set.EqOn q p (Set.Icc a b))

theorem main : ∀ (w : ℤ × ℤ → ℝ) (a b c d : ℤ) (p q : ℤ → ℤ),
    a < b → c < d →
    IsGeodesic w a b (p a) (p b) p → IsGeodesic w c d (q c) (q d) q →
    trace a b p ∩ trace c d q = ∅ ∨
      ∃ m n r, m ≤ n ∧ IsGeodesic w m n (r m) (r n) r ∧
        trace a b p ∩ trace c d q = trace m n r := by
  sorry

end OMA.S_arxiv_1912_07733
