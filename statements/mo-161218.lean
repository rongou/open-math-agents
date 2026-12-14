import Mathlib

/-!
# Sampling a convex hull from independent uniform vertex samples

The MathOverflow question asks for an algorithm that succeeds on a useful
class of inputs, including a simplex, when an independent uniform vertex
is cheap to sample. It also asks about large groups of vertex symmetries.

For a simplex, recover its vertices by repeated sampling, sort independent
uniform coordinates from the unit cube, and use their successive spacings
as barycentric weights. A block of 2N² vertex calls succeeds with probability
at least one half and success is detectable once all N labels have appeared.
For full-dimensional inputs, the volume identity for every measurable event
is exactly the normalized uniform-volume law. All running-time statements
use real arithmetic and a uniform scalar random source.

For a parallelotope, take independent uniform corners and use successive
binary weights, with any sampled corner as an anchor. Computing k terms
uses k corner calls plus the anchor and O(nk) scalar arithmetic operations.
The theorem constructs a coupling of the independent corner stream with
an exactly uniform limit. The finite output has pathwise distance at most
2⁻ᵏ times the diameter. This finite-precision guarantee is in distance.
No axes or affine coordinates of the unknown parallelotope are inputs to
the algorithm.

If actual affine symmetries can carry any ordered pair of distinct vertices
to any other such pair, then the vertices are affinely independent.
A full-dimensional example of this kind has exactly n+1 vertices.

Question by qtrs, MathOverflow 161218 (2014)
https://mathoverflow.net/questions/161218/
-/

open Set MeasureTheory Function Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace OMA.S_mo_161218

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def digitIndex (k : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ)^k * x⌋

def bit (k : ℕ) (x : ℝ) : ℤ := digitIndex (k + 1) x - 2 * digitIndex k x

def sorted {n : ℕ} (x : Vec n) := x ∘ Tuple.sort x

def height {n : ℕ} (x : Vec n) : ℕ → ℝ
  | 0 => 0
  | t+1 => if h : t < n then x ⟨t,h⟩ else 1

def gap {n : ℕ} (x : Vec n) (j : ℕ) := height x (j+1) - height x j

def approximate {n : ℕ} (a : Vec n) (v : ℕ → Vec n) (k : ℕ) : Vec n :=
  a + ∑ j ∈ Finset.range k, (1 / (2:ℝ)^(j+1)) • (v j - a)

def unitSample (n : ℕ) : Set (Vec n) := Set.pi Set.univ (fun _ => Ico 0 1)

def vertices (n : ℕ) : Set (Vec n) := Set.pi Set.univ (fun _ => ({0,1} : Set ℝ))

def corner {n : ℕ} (k : ℕ) (x : Vec n) : Vec n := fun i => (bit k (x i) : ℝ)

theorem main :
    (∀ (m N : ℕ), (Finset.univ.filter (fun f : Fin m → Fin N => ¬ Surjective f)).card ≤ N*(N-1)^m) ∧
    (∀ (N : ℕ), 0 < N →
      2 * (Finset.univ.filter (fun f : Fin (2*N^2) → Fin N => ¬ Surjective f)).card ≤ N^(2*N^2)) ∧
    (∀ (n : ℕ) (v : Fin (n+1) → Vec n) (B : Set (Vec n)), MeasurableSet B →
      volume (Icc (0 : Vec n) 1 ∩ (fun u => ∑ j : Fin (n+1), gap (sorted u) j.val • v j) ⁻¹' B) *
        volume (convexHull ℝ (Set.range v)) = volume (convexHull ℝ (Set.range v) ∩ B)) ∧
    (∀ (n N : ℕ) (v : Fin N → Vec n) (G : Subgroup (Equiv.Perm (Fin N))),
      (∀ g : G, ∃ f : Vec n →ᵃ[ℝ] Vec n, ∀ i, f (v i) = v (g.val i)) →
      (∀ i j a b : Fin N, i ≠ j → a ≠ b → ∃ g : G, g.val i = a ∧ g.val j = b) →
      (∃ a b : Fin N, ∃ k : Fin n, v a k ≠ v b k) →
      AffineIndependent ℝ v ∧ N ≤ n+1) ∧
    (∀ (n : ℕ), volume (unitSample n) = 1) ∧
    (∀ (n k : ℕ) (word : ℕ → Fin n → Bool),
      volume {x : Vec n | x ∈ unitSample n ∧
        ∀ j < k, ∀ i, bit j (x i) = if word j i then 1 else 0} =
        ENNReal.ofReal (1 / (2:ℝ)^k) ^ n) ∧
    (∀ (n : ℕ) (f : Vec n →ᵃ[ℝ] Vec n) (B : Set (Vec n)),
      volume (unitSample n ∩ f ⁻¹' B) * volume (convexHull ℝ (f '' vertices n)) =
        volume (convexHull ℝ (f '' vertices n) ∩ B)) ∧
    (∀ (n : ℕ) (f : Vec n →ᵃ[ℝ] Vec n) (a x : Vec n), a ∈ Icc 0 1 → x ∈ unitSample n →
      (∀ j, corner j x ∈ vertices n) ∧
      (∀ k, dist (approximate (f a) (fun j => f (corner j x)) k) (f x) ≤
        (1/(2:ℝ)^k) * Metric.diam (convexHull ℝ (f '' vertices n))) ∧
      Tendsto (fun k => approximate (f a) (fun j => f (corner j x)) k) atTop (𝓝 (f x))) := by
  sorry

end OMA.S_mo_161218
