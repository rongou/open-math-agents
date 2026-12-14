import OMAStatements.S_mo_111708
import Mathlib

-- Problem: mo-111708
-- Upstream: https://mathoverflow.net/questions/111708
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_111708
open OMA.S_mo_111708

lemma int8 (x : Fin 8 → ℤ) (h : qE8 x = 0) : ∀ i, x i = 0 := by
  have e : 30 * (2*x 0 - x 1)^2 + 10 * (3*x 1 - 2*x 2)^2 +
      30 * (2*x 6 - x 5)^2 + 10 * (3*x 5 - 2*x 4)^2 +
      5 * (4*x 4 - 3*x 3)^2 + 3 * (5*x 3 - 4*x 2)^2 +
      30 * (2*x 7 - x 2)^2 + 2 * (x 2)^2 = 0 := by
    unfold qE8 at h
    linear_combination 120 * h
  have p0 := sq_nonneg (2*x 0 - x 1)
  have p1 := sq_nonneg (3*x 1 - 2*x 2)
  have p2 := sq_nonneg (2*x 6 - x 5)
  have p3 := sq_nonneg (3*x 5 - 2*x 4)
  have p4 := sq_nonneg (4*x 4 - 3*x 3)
  have p5 := sq_nonneg (5*x 3 - 4*x 2)
  have p6 := sq_nonneg (2*x 7 - x 2)
  have p7 := sq_nonneg (x 2)
  have z0 : 2*x 0 - x 1 = 0 := sq_eq_zero_iff.mp (by omega)
  have z1 : 3*x 1 - 2*x 2 = 0 := sq_eq_zero_iff.mp (by omega)
  have z2 : 2*x 6 - x 5 = 0 := sq_eq_zero_iff.mp (by omega)
  have z3 : 3*x 5 - 2*x 4 = 0 := sq_eq_zero_iff.mp (by omega)
  have z4 : 4*x 4 - 3*x 3 = 0 := sq_eq_zero_iff.mp (by omega)
  have z5 : 5*x 3 - 4*x 2 = 0 := sq_eq_zero_iff.mp (by omega)
  have z6 : 2*x 7 - x 2 = 0 := sq_eq_zero_iff.mp (by omega)
  have z7 : x 2 = 0 := sq_eq_zero_iff.mp (by omega)
  intro i
  fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega

lemma int7 (x : Fin 7 → ℤ) (h : qE7 x = 0) : ∀ i, x i = 0 := by
  have e := int8 ![x 0,x 1,x 2,x 3,x 4,x 5,0,x 6] (by simpa [qE8, qE7] using h)
  intro i
  fin_cases i
  · exact e 0
  · exact e 1
  · exact e 2
  · exact e 3
  · exact e 4
  · exact e 5
  · exact e 7

lemma kernel7 {R : Type} [CommRing R] (x : Fin 7 → R)
    (h : ∀ i, gradE7 x i = 0) :
    2*x 5 = 0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 3 = x 5 ∧ x 6 = x 5 := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  have f := h 5
  have g := h 6
  simp [gradE7] at a b c d e f g
  have t : 2*x 5 = 0 := by
    linear_combination 2*a + 4*b + 6*c + 5*d + 4*e + 3*f + 3*g
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination 4*a + 7*b + 10*c + 8*d + 6*e + 4*f + 5*g - 1*t
  · linear_combination 7*a + 14*b + 20*c + 16*d + 12*e + 8*f + 10*g - 2*t
  · linear_combination 10*a + 20*b + 30*c + 24*d + 18*e + 12*f + 15*g - 3*t
  · linear_combination 6*a + 12*b + 18*c + 15*d + 12*e + 8*f + 9*g - 2*t
  · linear_combination 8*a + 16*b + 24*c + 20*d + 15*e + 10*f + 12*g - 3*t
  · linear_combination 5*a + 10*b + 15*c + 12*d + 9*e + 6*f + 8*g - 2*t

lemma kernel8 {R : Type} [CommRing R] (x : Fin 8 → R)
    (h : ∀ i, gradE8 x i = 0) : ∀ i, x i = 0 := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  have f := h 5
  have g := h 6
  have j := h 7
  simp [gradE8] at a b c d e f g j
  intro i
  fin_cases i <;> simp only [Fin.reduceFinMk]
  · linear_combination 4*a + 7*b + 10*c + 8*d + 6*e + 4*f + 2*g + 5*j
  · linear_combination 7*a + 14*b + 20*c + 16*d + 12*e + 8*f + 4*g + 10*j
  · linear_combination 10*a + 20*b + 30*c + 24*d + 18*e + 12*f + 6*g + 15*j
  · linear_combination 8*a + 16*b + 24*c + 20*d + 15*e + 10*f + 5*g + 12*j
  · linear_combination 6*a + 12*b + 18*c + 15*d + 12*e + 8*f + 4*g + 9*j
  · linear_combination 4*a + 8*b + 12*c + 10*d + 8*e + 6*f + 3*g + 6*j
  · linear_combination 2*a + 4*b + 6*c + 5*d + 4*e + 3*f + 2*g + 3*j
  · linear_combination 5*a + 10*b + 15*c + 12*d + 9*e + 6*f + 3*g + 8*j

lemma value7 {R : Type} [CommRing R] (x : Fin 7 → R)
    (h : ∀ i, gradE7 x i = 0) : qE7 x = x 5 * x 5 := by
  obtain ⟨t,a,b,c,d,e,f⟩ := kernel7 x h
  simp only [qE7,a,b,c,d,e,f]
  linear_combination x 5 * t

lemma point7 (R : Type) [CommRing R] (i : R) (h : i*i + 1 = 0) :
    ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0 := by
  refine ⟨![1,0,i,0,0,0,0], rfl, ?_⟩
  simpa [qE7, add_comm] using h

lemma point8 (R : Type) [CommRing R] (i : R) (h : i*i + 1 = 0) :
    ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0 := by
  refine ⟨![1,0,i,0,0,0,0,0], rfl, ?_⟩
  simpa [qE8, add_comm] using h

end OMA.Aux_mo_111708

open OMA.S_mo_111708 OMA.Aux_mo_111708

theorem OMA.solution : type_of% @OMA.S_mo_111708.main := by
  refine ⟨⟨?_, ?_, int7, ⟨?_, point7⟩, ?_⟩, ⟨?_, int8, ?_, point8⟩, ?_⟩
  · intro R _ _ x h g i
    have z := mul_self_eq_zero.mp ((value7 x g).symm.trans h)
    obtain ⟨_,a,b,c,d,e,f⟩ := kernel7 x g
    fin_cases i <;> simp [a,b,c,d,e,f,z]
  · intro R _ t x
    refine ⟨⟨fun h => (kernel7 x h).2, ?_⟩, value7 x⟩
    rintro ⟨a,b,c,d,e,f⟩ i
    have u : x 5 + x 5 = 0 := by rw [← two_mul, t, zero_mul]
    fin_cases i <;> simp [gradE7,a,b,c,d,e,f,t] <;> linear_combination -u
  · intro R _ t
    exact point7 R 1 (by rw [one_mul, one_add_one_eq_two, t])
  · intro k
    constructor
    · rintro ⟨x, y, h, ⟨i, hi⟩, _⟩
      exact hi (int7 x h i)
    · intro R _ i h
      obtain ⟨x,a,b⟩ := point7 R i h
      exact ⟨x, fun _ => 1, a, rfl, b⟩
  · intro R _ x h
    exact kernel8 x h
  · intro R _ t
    exact point8 R 1 (by rw [one_mul, one_add_one_eq_two, t])
  · intro a b c h
    have d : 4*a*c - b*b = -1 := by
      rcases h with h | h
      · have r : b = 2*(b/2) ∨ b = 2*(b/2)+1 := by omega
        rcases r with r | r <;> rw [r] at h <;> ring_nf at h <;> omega
      · exact h
    refine ⟨d, ?_⟩
    by_cases ha : a = 0
    · exact ⟨1,0, Or.inl one_ne_zero, by simp [qBin,ha]⟩
    · refine ⟨1-b, 2*a, Or.inr (by omega), ?_⟩
      unfold qBin
      linear_combination a * d
