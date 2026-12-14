import OMAReductions.R_mo_426102_R1

/-!
Exact witnesses for `r ∈ {1, 2, 3, 4}`, all reached from `(0, 1)` by the A and B processes.

Starting point `s = B (0, 1) = (1/2, 1/2)` (ratio 1).

* `r = 4`: `A s = (1/6, 2/3)`.
* `r = 2`: `B A A s = (2/7, 4/7)`.
* `r = 3`: `B A B A A B A A s = (11/53, 33/53)`, through
  `(1/6, 2/3), (1/14, 11/14), (2/7, 4/7), (1/9, 13/18), (1/20, 33/40), (13/40, 11/20), (13/106, 75/106)`.

Each step is a direct computation with the definitions of the two processes.
-/

namespace OMA.P_mo_426102_R1_H1

open OMA.S_mo_426102

abbrev Step : ℝ × ℝ → ℝ × ℝ → Prop := fun x y => y = aProcess x ∨ y = bProcess x

theorem stepA (x : ℝ × ℝ) (y : ℝ × ℝ) (h : y = aProcess x) : Step x y := Or.inl h

theorem stepB (x : ℝ × ℝ) (y : ℝ × ℝ) (h : y = bProcess x) : Step x y := Or.inr h

theorem p1 : Relation.ReflTransGen Step (0, 1) (1 / 2, 1 / 2) :=
  Relation.ReflTransGen.single (stepB _ _ (by simp only [bProcess]; norm_num))

theorem p4 : Relation.ReflTransGen Step (0, 1) (1 / 6, 2 / 3) :=
  p1.tail (stepA _ _ (by simp only [aProcess]; norm_num))

theorem q1 : Relation.ReflTransGen Step (0, 1) (1 / 14, 11 / 14) :=
  p4.tail (stepA _ _ (by simp only [aProcess]; norm_num))

theorem p2 : Relation.ReflTransGen Step (0, 1) (2 / 7, 4 / 7) :=
  q1.tail (stepB _ _ (by simp only [bProcess]; norm_num))

theorem q2 : Relation.ReflTransGen Step (0, 1) (1 / 9, 13 / 18) :=
  p2.tail (stepA _ _ (by simp only [aProcess]; norm_num))

theorem q3 : Relation.ReflTransGen Step (0, 1) (1 / 20, 33 / 40) :=
  q2.tail (stepA _ _ (by simp only [aProcess]; norm_num))

theorem q4 : Relation.ReflTransGen Step (0, 1) (13 / 40, 11 / 20) :=
  q3.tail (stepB _ _ (by simp only [bProcess]; norm_num))

theorem q5 : Relation.ReflTransGen Step (0, 1) (13 / 106, 75 / 106) :=
  q4.tail (stepA _ _ (by simp only [aProcess]; norm_num))

theorem p3 : Relation.ReflTransGen Step (0, 1) (11 / 53, 33 / 53) :=
  q5.tail (stepB _ _ (by simp only [bProcess]; norm_num))

end OMA.P_mo_426102_R1_H1

open OMA.P_mo_426102_R1_H1 in
theorem OMA.solution : OMA.R_mo_426102_R1.H1 := by
  intro r hr hr4
  interval_cases r
  · exact ⟨(1 / 2, 1 / 2), p1, by norm_num, by norm_num⟩
  · exact ⟨(2 / 7, 4 / 7), p2, by norm_num, by norm_num⟩
  · exact ⟨(11 / 53, 33 / 53), p3, by norm_num, by norm_num⟩
  · exact ⟨(1 / 6, 2 / 3), p4, by norm_num, by norm_num⟩
