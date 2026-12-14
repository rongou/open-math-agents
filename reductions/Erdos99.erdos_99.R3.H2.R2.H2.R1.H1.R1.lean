import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1
import Mathlib

/-! Split the exact internal-diameter leaf into a global normalization step
and a finite planar inequality for a connected unit-contact graph. -/

open Finset Filter Metric Relation

namespace OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1

/-- A large global optimum with diameter matching has an equal-diameter
connected contact core satisfying the mixed row bound. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let sep (A : Finset E) := ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q
  let triangleFree (A : Finset E) :=
    ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
  let matching (A : Finset E) :=
    ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, q ≠ r ∧
      dist p q = diam (A : Set E) ∧ dist p r = diam (A : Set E)
  let rows (A : Finset E) (d : ℝ) : ℕ := by
    classical
    exact (((A ×ˢ A).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = d).image
      (fun z => Sym2.mk z.1 z.2)).card
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset E, A.card = n → sep A →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) → triangleFree A → matching A →
    (∀ B : Finset E, B.card = n → sep B → diam (A : Set E) ≤ diam (B : Set E)) →
    ∃ S : Finset E, sep S ∧ triangleFree S ∧ matching S ∧
      (∀ p ∈ S, ∀ q ∈ S, ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) ∧
      diam (S : Set E) = diam (A : Set E) ∧
      2 * S.card ≤ rows S 1 + rows S (diam (S : Set E)) + 2

/-- The finite planar inequality for connected triangle-free contact graphs
whose diameter edges form a matching. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let rows (S : Finset E) (d : ℝ) : ℕ := by
    classical
    exact (((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = d).image
      (fun z => Sym2.mk z.1 z.2)).card
  ∀ S : Finset E,
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) →
    (¬ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (¬ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧
      dist p q = diam (S : Set E) ∧ dist p r = diam (S : Set E)) →
    (∀ p ∈ S, ∀ q ∈ S, ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) →
    2 ≤ diam (S : Set E) → rows S 1 + rows S (diam (S : Set E)) + 2 < 2 * S.card

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1.H1 := by
  intro hnormalize hgeometry
  classical
  filter_upwards [hnormalize, Filter.eventually_ge_atTop (9 : ℕ)] with n hn hnine
  intro A hcard hsep hunit hdiamLower _ _ _ _ _ _ _ _ htriangle _ hmatching _ _
  by_contra hno
  obtain ⟨S, hsepS, htriangleS, hmatchingS, hconnectedS, hdiamS, hrows⟩ :=
    hn A hcard hsep hunit htriangle hmatching
      (fun B hsize hseparated => le_of_not_gt (fun hbetter => hno ⟨B, hsize, hseparated, hbetter⟩))
  have hD : (2 : ℝ) ≤ diam (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    have h9 : (9 : ℝ) ≤ n := by exact_mod_cast hnine
    have hsqrt : (3 : ℝ) ≤ Real.sqrt n :=
      (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith only [h9])
    rw [hdiamS]
    linarith only [hdiamLower, hsqrt]
  exact (not_lt_of_ge hrows) (hgeometry S hsepS htriangleS hmatchingS hconnectedS hD)

end OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1
