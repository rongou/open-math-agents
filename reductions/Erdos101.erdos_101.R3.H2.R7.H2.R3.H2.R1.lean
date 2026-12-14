import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R3

/-! Four-color extraction for pairs of anchor secants. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Color the anchors independently with four colors. Lines on which two points
share a chosen anchor cost only cubically many exceptions: each anchor is used
at most once per secant through it. On every remaining line the sixteen chosen
anchors are distinct, so a prescribed coloring survives with constant probability. -/
def H1 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ B W : Finset ℝ², Disjoint W B →
    ∀ w : ℝ² → Finset (AffineSubspace ℝ ℝ²),
    (∀ p ∈ W, (w p).card = 2 ∧ ∀ M ∈ w p,
      p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ,a,b]) →
    (∀ p ∈ W, ∀ q ∈ W, p ≠ q → Disjoint (w p) (w q)) →
    ∃ c : ℝ² → Fin 4, ∃ V ⊆ W,
      (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ d ∈ B, ∃ e ∈ B,
        c a = 0 ∧ c b = 1 ∧ c d = 2 ∧ c e = 3 ∧
        line[ℝ,a,b] ∈ w p ∧ line[ℝ,d,e] ∈ w p ∧ line[ℝ,a,b] ≠ line[ℝ,d,e]) ∧
      (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤
        K * (linesWithPointsFor 4 (V : Set ℝ²)).ncard + K * B.card ^ 3

/-- In the four-color case, count collinear quadruples of crossings of a
color-01 secant and a color-23 secant, with neither secant reused. -/
def H2 : Prop :=
  ∀ t : ℕ, 0 < t → ∃ E : ℕ, ∀ B V : Finset ℝ²,
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → Disjoint V B →
    ∀ c : ℝ² → Fin 4, ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
    Set.InjOn f (V : Set ℝ²) → Set.InjOn g (V : Set ℝ²) →
    (∀ p ∈ V, p ∈ f p ∧ p ∈ g p ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ d ∈ B, ∃ e ∈ B,
        c a = 0 ∧ c b = 1 ∧ c d = 2 ∧ c e = 3 ∧
        f p = line[ℝ,a,b] ∧ g p = line[ℝ,d,e] ∧ f p ≠ g p) →
    t * (linesWithPointsFor 4 (V : Set ℝ²)).ncard ≤ B.card ^ 4 + E

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R3.H2 := by
  classical
  rintro ⟨K, hK, extract⟩ sparse s hs
  let m := s * K
  obtain ⟨E, bound⟩ := sparse (2 * m) (by dsimp [m]; positivity)
  refine ⟨E + 2 * m * (2 * m) ^ 3, ?_⟩
  intro B W hWB cap w hw hd
  obtain ⟨c, V, sub, witnesses, count⟩ := extract B W hWB w hw hd
  choose a ha b hb d hD e he ca cb cd ce first second different using witnesses
  let f := fun p => if h : p ∈ V then line[ℝ,a p h,b p h] else ⊥
  let g := fun p => if h : p ∈ V then line[ℝ,d p h,e p h] else ⊥
  have hf : ∀ p ∈ V, f p ∈ w p := fun p hp => by simpa [f, hp] using first p hp
  have hg : ∀ p ∈ V, g p ∈ w p := fun p hp => by simpa [g, hp] using second p hp
  have inj : ∀ u : ℝ² → AffineSubspace ℝ ℝ², (∀ p ∈ V, u p ∈ w p) →
      Set.InjOn u (V : Set ℝ²) := by
    intro u hu p hp q hq eq
    by_contra ne
    exact Finset.disjoint_left.mp (hd p (sub hp) q (sub hq) ne)
      (hu p hp) (eq.symm ▸ hu q hq)
  have small := bound B V (cap.subset (Finset.coe_subset.mpr (Finset.union_subset_union_left sub)))
    (Finset.disjoint_left.mpr fun p hp => Finset.disjoint_left.mp hWB (sub hp))
    c f g (inj f hf) (inj g hg)
  have distinct : ∀ p (hp : p ∈ V), f p ≠ g p := by
    intro p hp
    simpa [f, g, hp] using different p hp
  specialize small fun p hp => ⟨((hw p (sub hp)).2 _ (hf p hp)).1,
    ((hw p (sub hp)).2 _ (hg p hp)).1, a p hp, ha p hp, b p hp, hb p hp,
    d p hp, hD p hp, e p hp, he p hp, ca p hp, cb p hp, cd p hp, ce p hp,
    by simp [f, hp], by simp [g, hp], distinct p hp⟩
  have cubic : 2 * m * B.card ^ 3 ≤ B.card ^ 4 + 2 * m * (2 * m) ^ 3 := by
    by_cases h : 2 * m ≤ B.card
    · exact (Nat.mul_le_mul_right (B.card ^ 3) h).trans (by rw [← pow_succ']; exact Nat.le_add_right _ _)
    · have := Nat.mul_le_mul_left (2 * m) (Nat.pow_le_pow_left (le_of_not_ge h) 3)
      omega
  have scaled := Nat.mul_le_mul_left s count
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at scaled
  change s * _ ≤ m * _ + m * _ at scaled
  rw [Nat.mul_assoc] at small cubic
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R3_H2_R1
