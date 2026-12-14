import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R2

/-! Reduce sparsity to counting four-point lines among matched secant intersections. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Extract a matching between two classes of secants. Give each anchor pair
an independent binary color and let it nominate one incident nonanchor, if
there is one. It has at most two choices by the five-point cap. Keep a point
when both its pairs nominate it and have opposite colors. On a four-point
line avoiding the anchors the eight pairs are distinct, so these four events
are independent, each with probability at least one eighth. Lines meeting an
anchor cost at most one line per ordered anchor-point pair. -/
def H1 : Prop :=
  ∀ S A : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → A ⊆ S →
    (∀ p ∈ S \ A,
      ((A.powersetCard 2).filter fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)).card = 2) →
    ∃ T ⊆ S \ A, ∃ f g : ℝ² → Finset ℝ²,
      Set.InjOn f (T : Set ℝ²) ∧ Set.InjOn g (T : Set ℝ²) ∧
      Disjoint (T.image f) (T.image g) ∧
      (∀ p ∈ T, f p ∈ A.powersetCard 2 ∧ g p ∈ A.powersetCard 2 ∧
        p ∈ affineSpan ℝ (f p : Set ℝ²) ∧ p ∈ affineSpan ℝ (g p : Set ℝ²)) ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        A.card * S.card + 4096 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard

/-- A matching of private secants has subquartically many collinear
quadruples in the anchor count. The additive constant absorbs small sets.
Only the matched intersections are counted. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ M : ℕ, ∀ A T : Finset ℝ²,
    Disjoint A T → NonCollinearFor 5 ((A ∪ T : Finset ℝ²) : Set ℝ²) →
    (∀ p ∈ T,
      ((A.powersetCard 2).filter fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)).card = 2) →
    ∀ f g : ℝ² → Finset ℝ², Set.InjOn f (T : Set ℝ²) → Set.InjOn g (T : Set ℝ²) →
    Disjoint (T.image f) (T.image g) →
    (∀ p ∈ T, f p ∈ A.powersetCard 2 ∧ g p ∈ A.powersetCard 2 ∧
      p ∈ affineSpan ℝ (f p : Set ℝ²) ∧ p ∈ affineSpan ℝ (g p : Set ℝ²)) →
    k * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ A.card ^ 4 + M

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2.H2 := by
  intro extract sparse s C hs
  let d := C ^ 2 + 1
  obtain ⟨M, bound⟩ := sparse (4 * d * s * 4096) (by dsimp [d]; positivity)
  refine ⟨max (M + 1) ((2 * s * (1 + 4 * C)) ^ 2 * C), ?_⟩
  intro S A hN cap sub budget pairs
  obtain ⟨T, hT, f, g, hf, hg, hfg, witness, count⟩ := extract S A cap sub pairs
  have un : A ∪ T ⊆ S := Finset.union_subset sub (hT.trans Finset.sdiff_subset)
  have small := bound A T (Finset.disjoint_left.mpr fun _ hp ht =>
    (Finset.mem_sdiff.mp (hT ht)).2 hp) (fun X hX => cap X (fun _ hx => un (hX hx)))
    (fun p hp => pairs p (hT hp)) f g hf hg hfg witness
  have loss := OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2.loss_bound budget
    ((le_max_right _ _).trans hN)
  have fourth := Nat.pow_le_pow_left budget 2
  have hm := (le_max_left _ _).trans hN
  have hm' : M < S.card ^ 2 := by nlinarith
  have scaled : 4 * (s * 4096 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard) < 2 * S.card ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    dsimp [d] at *
    nlinarith only [small, fourth, hm', Nat.zero_le (C ^ 2 * S.card ^ 2)]
  have total := Nat.mul_le_mul_left (2*s) count
  nlinarith only [scaled, total, loss, Nat.zero_le (s * A.card ^ 3)]

end OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2_H2_R1
