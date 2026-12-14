import OMAStatements.S_mo_225439

/-! Counterexample and original proof: @Genbox, PR #30573.
Statement: @AkiRA-COM-FP, PR #13722. Shortening removes explicit finite-index inequality certificates;
Mathlib's arithmetic normalization discharges these comparisons directly. -/

open Set Matrix OMA.S_mo_225439
open scoped BigOperators

abbrev V := Fin 3 → ℝ

noncomputable def Z1 : V := fun i => if i = 0 then 2/3 else if i = 1 then 1/3 else 0
def Z2 (j : Fin 3) : V := Pi.single j 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225439.main) := by
  classical
  intro claim
  let S : Finset V := {Z1, Z2 0, Z2 2}
  let H := convexHull ℝ (S : Set V)
  have hs : (S : Set V) ⊆ stdSimplex ℝ (Fin 3) := by
    intro z hz
    rcases (by simpa [S] using hz : z = Z1 ∨ z = Z2 0 ∨ z = Z2 2) with rfl | rfl | rfl
    · change (∀ i, 0 ≤ Z1 i) ∧ (∑ i, Z1 i) = 1
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> norm_num [Z1]
      · norm_num +decide [Z1, Fin.sum_univ_three]
    · exact single_mem_stdSimplex ℝ 0
    · exact single_mem_stdSimplex ℝ 2
  have hsimplex : H ⊆ stdSimplex ℝ (Fin 3) :=
    convexHull_min hs (convex_stdSimplex ℝ (Fin 3))
  let K : Set V := {z | z 1 ≤ 1/3 ∧ 2 * z 1 ≤ z 0}
  have hK : H ⊆ K := by
    apply convexHull_min
    · intro z hz
      rcases (by simpa [S] using hz : z = Z1 ∨ z = Z2 0 ∨ z = Z2 2) with rfl | rfl | rfl <;>
        norm_num +decide [K, Z1, Z2, Pi.single_apply]
    · intro x hx y hy a b ha hb hab
      change x 1 ≤ 1/3 ∧ 2 * x 1 ≤ x 0 at hx
      change y 1 ≤ 1/3 ∧ 2 * y 1 ≤ y 0 at hy
      change a * x 1 + b * y 1 ≤ 1/3 ∧
          2 * (a * x 1 + b * y 1) ≤ a * x 0 + b * y 0
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
      · nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]
  have unique (x : V) (hx : x ∈ H) (h₁ : x 1 = 1/3) : x = Z1 := by
    have hk : 2 * x 1 ≤ x 0 := (hK hx).2
    have hS : (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 := hsimplex hx
    rw [Fin.sum_univ_three] at hS
    have h₀ : x 0 = 2/3 := by linarith [hS.1 2, hS.2]
    have h₂ : x 2 = 0 := by linarith [hS.1 2, hS.2]
    funext i
    fin_cases i <;> assumption
  have hapex : Z1 ∈ H.extremePoints ℝ := by
    apply mem_extremePoints.mpr
    refine ⟨subset_convexHull ℝ _ (by simp [S]), fun x hx y hy hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
    have hz : a * x 1 + b * y 1 = 1/3 := by simpa [Z1] using congrFun heq 1
    have hxle : x 1 ≤ 1/3 := (hK hx).1
    have hyle : y 1 ≤ 1/3 := (hK hy).1
    refine ⟨unique x hx (le_antisymm hxle ?_), unique y hy (le_antisymm hyle ?_)⟩ <;> nlinarith
  rcases claim 3 S hsimplex Z1 hapex with h | h <;>
    [have h := h (Z2 0) (subset_convexHull ℝ _ (by simp [S]));
      have h := h (Z2 2) (subset_convexHull ℝ _ (by simp [S]))] <;>
    norm_num +decide [dotProduct, Z1, Z2, Pi.single_apply, Fin.sum_univ_three] at h
