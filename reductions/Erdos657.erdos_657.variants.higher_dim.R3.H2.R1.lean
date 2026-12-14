import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R3
import Mathlib

/-!
# Erdős 657, spherical case: the equator family is discharged by dimension induction

`R3.H2` asks: for every `k ≥ 1`, every isosceles-free point set of large cardinality lying on a
sphere in `ℝ^(k+1)` determines at least `t n` distinct distances.

This reduction splits it into two hypotheses:

* `H1` is the residual case: `k ≥ 2`, and the point set is **not** contained in a "parallel sphere"
  `{x : ℝ^(k+1) | x (Fin.last k) = a}`.
* `H2` is the circle case `k = 1`, i.e. `R3.H2` at `k = 1`, which is `R4.H2` of the plane reduction
  `reductions/Erdos657.erdos_657.R4.lean` (proved and merged on main, in
  `proofs/Erdos657.erdos_657.R4.H2.lean`).

`main : H1 → H2 → R3.H2` is proved here by strong induction on `k`. The case that is really proved in
this file is the **equator family**: if the isosceles-free set `A ⊆ ℝ^(k+1)` of large cardinality lies
on a sphere and all its points have the same last coordinate `a`, then dropping the last coordinate is
a distance preserving map on `A` (the common last coordinate cancels in `x - y`), so its image `B` in
`ℝ^k` is again isosceles-free, has the same cardinality, determines no more distinct distances, and
lies on a sphere of radius `√(r² - (a - c_k)²)` about the dropped centre; the induction hypothesis at
level `k - 1` then gives `t · #A ≤ #D(A)`. This is a genuine infinite family (every level `k`, every
`t`, every isosceles-free cospherical set in a coordinate hyperplane), not a restatement of the
target: `H1` is strictly weaker than `R3.H2` at every `k ≥ 2` because of its extra hypothesis.

The induction bottoms out at `k = 1`, where the circle case `H2` is invoked.
-/

-- Credit: @MBimrose

namespace OMA.R_Erdos657_erdos_657_variants_higher_dim_R3_H2_R1

open Finset
open scoped Classical EuclideanGeometry RealInnerProductSpace

/-- Dropping the last coordinate as a map `ℝ^(k+1) → ℝ^k`. -/
private noncomputable def dropLast (k : ℕ) : ℝ^(k + 1) → ℝ^k :=
  fun x => WithLp.toLp 2 fun i : Fin k => x (Fin.castSucc i)

/-- Dropping the last coordinate is distance preserving on points with equal last coordinate. -/
private lemma dist_dropLast {k : ℕ} {x y : ℝ^(k + 1)} (h : x (Fin.last k) = y (Fin.last k)) :
    dist (dropLast k x) (dropLast k y) = dist x y := by
  have h2 : dist (dropLast k x) (dropLast k y) ^ 2 = dist x y ^ 2 := by
    unfold dropLast
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc, h, dist_self]
    simp
  rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := y)), ← h2, Real.sqrt_sq (dist_nonneg)]

/-- Pythagoras for dropping the last coordinate: the squared distance to the dropped centre loses the
squared difference of the last coordinates. -/
private lemma dist_dropLast_center {k : ℕ} {x c : ℝ^(k + 1)} {a : ℝ}
    (hx : x (Fin.last k) = a) :
    dist (dropLast k x) (dropLast k c) ^ 2 = dist x c ^ 2 - (a - c (Fin.last k)) ^ 2 := by
  have hlast : dist a (c (Fin.last k)) ^ 2 = (a - c (Fin.last k)) ^ 2 := by
    rw [Real.dist_eq, sq_abs]
  unfold dropLast
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc, hx, hlast]
  ring

/-- Transport of the combinatorial data along a map that is distance preserving on `A`: the image has
the same cardinality, is isosceles-free, and determines no more distinct distances. -/
private lemma image_transfer {X Y : Type*} [MetricSpace X] [MetricSpace Y] [DecidableEq Y]
    {A : Finset X} {g : X → Y} (hg : ∀ x ∈ A, ∀ y ∈ A, dist (g x) (g y) = dist x y)
    (hfree : (A : Set X).IsIsoscelesFree) :
    (A.image g).card = A.card ∧ (A.image g : Set Y).IsIsoscelesFree ∧
      distinctDistances (A.image g) ≤ distinctDistances A := by
  have hinj : ∀ x ∈ A, ∀ y ∈ A, g x = g y → x = y := by
    intro x hx y hy hxy
    have h0 : dist (g x) (g y) = 0 := by rw [hxy, dist_self]
    rw [hg x hx y hy] at h0
    exact eq_of_dist_eq_zero h0
  refine ⟨Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h), ?_, ?_⟩
  · -- isosceles-freeness transfers
    unfold Set.IsIsoscelesFree at hfree ⊢
    intro b1 hb1 b2 hb2 b3 hb3 h12 h23 h13
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hb2
    obtain ⟨x3, hx3, rfl⟩ := Finset.mem_image.mp hb3
    have hx12 : x1 ≠ x2 := fun h => h12 (by rw [h])
    have hx23 : x2 ≠ x3 := fun h => h23 (by rw [h])
    have hx13 : x1 ≠ x3 := fun h => h13 (by rw [h])
    simpa only [IsIsosceles, hg x1 hx1 x2 hx2, hg x2 hx2 x3 hx3, hg x1 hx1 x3 hx3,
      hg x3 hx3 x1 hx1]
      using hfree hx1 hx2 hx3 hx12 hx23 hx13
  · -- no more distinct distances
    unfold distinctDistances
    apply Finset.card_le_card
    intro r hr
    rw [distanceSet] at hr ⊢
    obtain ⟨⟨b1, b2⟩, hb, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hb1, hb2, hne⟩ := Finset.mem_offDiag.mp hb
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hb2
    exact Finset.mem_image.mpr
      ⟨(x1, x2), Finset.mem_offDiag.mpr ⟨hx1, hx2, fun h => hne (by have h' : x1 = x2 := h; rw [h'])⟩,
        (hg x1 hx1 x2 hx2).symm⟩

/-- The residual spherical case: for every `k ≥ 2`, isosceles-free sets of large cardinality on a
sphere in `ℝ^(k+1)` that are *not* contained in a parallel sphere `{x | x (Fin.last k) = a}` determine
at least `t n` distinct distances. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^(k + 1)),
  N ≤ A.card → (A : Set (ℝ^(k + 1))).IsIsoscelesFree →
  (∃ c : ℝ^(k + 1), ∃ r : ℝ, ∀ x ∈ A, dist x c = r) →
  (¬ ∃ a : ℝ, ∀ x ∈ A, x (Fin.last k) = a) →
  t * A.card ≤ distinctDistances A

/-- The circle case, i.e. `R3.H2` at `k = 1`. This is the merged step `Erdos657.erdos_657.R4.H2`. -/
def H2 : Prop := ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset ℝ²,
  N ≤ A.card → (A : Set ℝ²).IsIsoscelesFree →
  (∃ c : ℝ², ∃ r : ℝ, ∀ x ∈ A, dist x c = r) → t * A.card ≤ distinctDistances A

theorem main : H1 → H2 → OMA.R_Erdos657_erdos_657_variants_higher_dim_R3.H2 := by
  intro hRes hCircle k hk t
  have hstep : ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^(n + 1)), N ≤ A.card →
      (A : Set (ℝ^(n + 1))).IsIsoscelesFree →
      (∃ c : ℝ^(n + 1), ∃ r : ℝ, ∀ x ∈ A, dist x c = r) → t * A.card ≤ distinctDistances A := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn t
      rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
      · exact hn1 ▸ hCircle t
      · obtain ⟨N₁, hN₁⟩ := ih (n - 1) (by omega) (by omega) t
        obtain ⟨N₂, hN₂⟩ := hRes n (by omega) t
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub] at hN₁
        refine ⟨max N₁ N₂, fun A hN hfree hcosp => ?_⟩
        by_cases hpar : ∃ a : ℝ, ∀ x ∈ A, x (Fin.last n) = a
        · -- the equator family: proved here by the induction hypothesis
          obtain ⟨a, ha⟩ := hpar
          obtain ⟨c, r, hc⟩ := hcosp
          have hg : ∀ x ∈ A, ∀ y ∈ A, dist (dropLast n x) (dropLast n y) = dist x y := by
            intro x hx y hy
            exact dist_dropLast (by rw [ha x hx, ha y hy])
          obtain ⟨hcard, hfreeB, hdle⟩ := image_transfer hg hfree
          have hcospB : ∃ c' : ℝ^n, ∃ r' : ℝ, ∀ x ∈ A.image (dropLast n), dist x c' = r' := by
            refine ⟨dropLast n c, Real.sqrt (r ^ 2 - (a - c (Fin.last n)) ^ 2), ?_⟩
            intro b hb
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
            rw [← hc x hx, ← dist_dropLast_center (k := n) (c := c) (a := a) (ha x hx)]
            exact (Real.sqrt_sq (dist_nonneg)).symm
          have hNB := hN₁ (A.image (dropLast n)) (by rw [hcard]; exact le_of_max_le_left hN) hfreeB hcospB
          calc t * A.card = t * (A.image (dropLast n)).card := by rw [hcard]
            _ ≤ distinctDistances (A.image (dropLast n)) := hNB
            _ ≤ distinctDistances A := hdle
        · -- the residual case
          exact hN₂ A (le_of_max_le_right hN) hfree hcosp hpar
  exact hstep k hk t

end OMA.R_Erdos657_erdos_657_variants_higher_dim_R3_H2_R1
