import OMAStatements.S_mo_416906
import Mathlib

namespace OMA.MO416906

open OMA.S_mo_416906

open OMA.S_mo_416906

open Polynomial

theorem coe_eq (l : List ℕ) :
    (do let a ← l; pure (a : ℚ) : List ℚ) = l.map (fun a : ℕ => (a : ℚ)) := by
  rw [List.map_eq_flatMap]
  rfl

theorem shifted_lt (a : ℕ) : ∀ ν : List ℕ, (∀ c ∈ ν, c ≤ a) →
    ∀ b ∈ shifted ν, b < a + ν.length := by
  intro ν
  induction ν with
  | nil =>
    intro _ b hb
    simp [shifted] at hb
  | cons c ν ih =>
    intro h b hb
    simp only [shifted, List.mem_cons, List.length_cons] at hb ⊢
    rcases hb with rfl | hb
    · have := h c (List.mem_cons.mpr (Or.inl rfl))
      omega
    · have := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx))) b hb
      omega

theorem vand_nonneg : ∀ μ : List ℕ, μ.Pairwise (fun a b => b ≤ a) →
    0 ≤ vandermonde (shifted μ) := by
  intro μ
  induction μ with
  | nil =>
    intro _
    simp [shifted, vandermonde]
  | cons a ν ih =>
    intro h
    rw [List.pairwise_cons] at h
    simp only [shifted, vandermonde, coe_eq]
    apply mul_nonneg
    · apply List.prod_nonneg
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, ⟨b, hb, rfl⟩, rfl⟩ := hx
      have h1 := shifted_lt a ν h.1 b hb
      have h2 : (b : ℚ) ≤ ((a + ν.length : ℕ) : ℚ) := by exact_mod_cast h1.le
      show (0 : ℚ) ≤ ((a + ν.length : ℕ) : ℚ) - (b : ℚ)
      linarith
    · exact ih h.2

theorem prod_bound : ∀ (μ : List ℕ) (M : ℕ), (∀ a ∈ μ, 1 ≤ a ∧ a ≤ M) →
    0 ≤ ((shifted μ).map (fun b => ((M + μ.length : ℕ) : ℚ) - b)).prod ∧
    ((shifted μ).map (fun b => ((M + μ.length : ℕ) : ℚ) - b)).prod * (M.factorial : ℚ)
      ≤ ((M + μ.length).factorial : ℚ) := by
  intro μ
  induction μ with
  | nil =>
    intro M _
    simp [shifted]
  | cons a ν ih =>
    intro M h
    obtain ⟨ha1, haM⟩ := h a (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨i1, i2⟩ := ih (M + 1) (fun x hx => by
      obtain ⟨h1, h2⟩ := h x (List.mem_cons.mpr (Or.inr hx))
      exact ⟨h1, by omega⟩)
    have e : M + (a :: ν).length = M + 1 + ν.length := by
      rw [List.length_cons]
      omega
    rw [e]
    simp only [shifted, coe_eq, List.map_cons, List.prod_cons]
    simp only [coe_eq] at i1 i2
    have f1 : (((M + 1 + ν.length : ℕ) : ℚ) - ((a + ν.length : ℕ) : ℚ)) = (M : ℚ) + 1 - a := by
      push_cast
      ring
    rw [f1]
    have ha1' : (1 : ℚ) ≤ a := by exact_mod_cast ha1
    have haM' : (a : ℚ) ≤ M := by exact_mod_cast haM
    have fM : ((M + 1).factorial : ℚ) = ((M : ℚ) + 1) * (M.factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have fpos : (0 : ℚ) < (M.factorial : ℚ) := by exact_mod_cast M.factorial_pos
    generalize (List.map (fun b : ℚ => ((M + 1 + ν.length : ℕ) : ℚ) - b)
      (List.map (fun a : ℕ => (a : ℚ)) (shifted ν))).prod = P at i1 i2 ⊢
    refine ⟨mul_nonneg (by linarith) i1, ?_⟩
    calc ((M : ℚ) + 1 - a) * P * (M.factorial : ℚ)
        ≤ ((M : ℚ) + 1) * P * (M.factorial : ℚ) := by
          apply mul_le_mul_of_nonneg_right _ fpos.le
          apply mul_le_mul_of_nonneg_right _ i1
          linarith
      _ = P * ((M + 1).factorial : ℚ) := by
          rw [fM]
          ring
      _ ≤ ((M + 1 + ν.length).factorial : ℚ) := i2

theorem fact_prod_pos (μ : List ℕ) :
    0 < ((shifted μ).map (fun a => (a.factorial : ℚ))).prod := by
  apply List.prod_pos
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  exact_mod_cast b.factorial_pos

theorem dim_cons (μ : List ℕ) (m : ℕ) (hm : μ.sum ≤ m) (hl : μ.length ≤ μ.sum) :
    dimension ((m - μ.sum) :: μ) =
      (m.descFactorial (μ.sum - μ.length) : ℚ) *
        (vandermonde (shifted μ) / ((shifted μ).map (fun a => (a.factorial : ℚ))).prod) *
        ((shifted μ).map (fun b => ((m - μ.sum + μ.length : ℕ) : ℚ) - b)).prod := by
  have hQ : ((shifted μ).map (fun a => (a.factorial : ℚ))).prod ≠ 0 := (fact_prod_pos μ).ne'
  have hf : ((m - μ.sum + μ.length).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (m - μ.sum + μ.length).factorial_ne_zero
  have hD : (m.factorial : ℚ) = ((m - μ.sum + μ.length).factorial : ℚ) *
      (m.descFactorial (μ.sum - μ.length) : ℚ) := by
    have h1 := Nat.factorial_mul_descFactorial (show μ.sum - μ.length ≤ m by omega)
    have h2 : m - (μ.sum - μ.length) = m - μ.sum + μ.length := by omega
    rw [h2] at h1
    exact_mod_cast h1.symm
  unfold dimension
  simp only [shifted, vandermonde, List.sum_cons, List.map_cons, List.prod_cons]
  rw [Nat.sub_add_cancel hm, hD]
  field_simp

theorem eval_formula (μ : List ℕ) (m : ℕ) :
    (fixedPointFormula μ).eval (m : ℚ) =
      (m.descFactorial (μ.sum - μ.length) : ℚ) *
        (vandermonde (shifted μ) / ((shifted μ).map (fun a => (a.factorial : ℚ))).prod) *
        ((shifted μ).map (fun a : ℕ => (m : ℚ) - (((μ.sum - μ.length : ℕ) : ℚ) + (a : ℚ)))).prod := by
  have hn : (μ.sum.factorial : ℚ) ≠ 0 := by exact_mod_cast μ.sum.factorial_ne_zero
  have hc : dimension μ / (μ.sum.factorial : ℚ) =
      vandermonde (shifted μ) / ((shifted μ).map (fun a => (a.factorial : ℚ))).prod := by
    unfold dimension
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hn]
  have hmap : List.map
      (eval (m : ℚ) ∘ fun a : ℚ => (X : ℚ[X]) - C (((μ.sum - μ.length : ℕ) : ℚ) + a))
      (do let a ← shifted μ; pure (a : ℚ)) =
      (shifted μ).map (fun a : ℕ => (m : ℚ) - (((μ.sum - μ.length : ℕ) : ℚ) + (a : ℚ))) := by
    rw [coe_eq, List.map_map]
    apply List.map_congr_left
    intro a _
    simp
  unfold fixedPointFormula
  rw [eval_mul, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, eval_list_prod,
    List.map_map, hc, hmap]
  ring

theorem key (μ : List ℕ) (hpos : ∀ a ∈ μ, 0 < a) (m : ℕ) (hm : μ.sum ≤ m) :
    (fixedPointFormula μ).eval (m : ℚ) = dimension ((m - μ.sum) :: μ) := by
  have hl : μ.length ≤ μ.sum := List.length_le_sum_of_one_le μ (fun i hi => hpos i hi)
  have e1 : ((m - μ.sum + μ.length : ℕ) : ℚ) = (m : ℚ) - μ.sum + μ.length := by
    rw [Nat.cast_add, Nat.cast_sub hm]
  have e2 : ((μ.sum - μ.length : ℕ) : ℚ) = (μ.sum : ℚ) - μ.length := Nat.cast_sub hl
  have hP : (shifted μ).map (fun a : ℕ => (m : ℚ) - (((μ.sum - μ.length : ℕ) : ℚ) + (a : ℚ))) =
      (shifted μ).map (fun b => ((m - μ.sum + μ.length : ℕ) : ℚ) - b) := by
    rw [coe_eq, List.map_map]
    apply List.map_congr_left
    intro b _
    show (m : ℚ) - (((μ.sum - μ.length : ℕ) : ℚ) + (b : ℚ)) =
      ((m - μ.sum + μ.length : ℕ) : ℚ) - (b : ℚ)
    rw [e1, e2]
    ring
  rw [eval_formula, dim_cons μ m hm hl, hP]

theorem le_head (μ : List ℕ) (h : μ.Pairwise (fun a b => b ≤ a)) :
    ∀ x ∈ μ, x ≤ μ.headD 0 := by
  cases μ with
  | nil =>
    intro x hx
    simp at hx
  | cons a ν =>
    rw [List.pairwise_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · simpa using h.1 x hx

theorem main' :
    (∀ (μ : List ℕ) (p : ℚ[X]), μ.Pairwise (fun a b => b ≤ a) →
      (∀ a ∈ μ, 0 < a) → IsFixedPointSpecialization μ p →
      p = fixedPointFormula μ ∧
        ∀ m : ℕ, μ.sum + μ.headD 0 ≤ m →
          |p.eval (m : ℚ)| ≤ (m.choose μ.sum : ℚ) * dimension μ) ∧
    IsFixedPointSpecialization [1, 1] (fixedPointFormula [1, 1]) ∧
    (fixedPointFormula [1, 1]).eval 0 = 1 ∧
    (0 : ℚ) = ((0 : ℕ).choose 2 : ℚ) * dimension [1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ p hsort hpos hp
    have hl : μ.length ≤ μ.sum := List.length_le_sum_of_one_le μ (fun i hi => hpos i hi)
    refine ⟨?_, ?_⟩
    · apply Polynomial.eq_of_infinite_eval_eq
      refine Set.Infinite.mono ?_ ((Set.Ici_infinite (μ.sum + μ.headD 0)).image
        (Nat.cast_injective (R := ℚ)).injOn)
      rintro x ⟨m, hm, rfl⟩
      have hm' : μ.sum + μ.headD 0 ≤ m := hm
      show eval (m : ℚ) p = eval (m : ℚ) (fixedPointFormula μ)
      rw [hp m hm', key μ hpos m (by omega)]
    · intro m hm
      rw [hp m hm, dim_cons μ m (by omega) hl]
      obtain ⟨b1, b2⟩ := prod_bound μ (m - μ.sum) (fun a ha => ⟨hpos a ha, by
        have := le_head μ hsort a ha
        omega⟩)
      have hV := vand_nonneg μ hsort
      have hQ := fact_prod_pos μ
      have hW : 0 ≤ vandermonde (shifted μ) /
          ((shifted μ).map (fun a => (a.factorial : ℚ))).prod := div_nonneg hV hQ.le
      have hdim : dimension μ = (μ.sum.factorial : ℚ) *
          (vandermonde (shifted μ) / ((shifted μ).map (fun a => (a.factorial : ℚ))).prod) := by
        unfold dimension
        rw [mul_div_assoc]
      have hD0 : (0 : ℚ) ≤ (m.descFactorial (μ.sum - μ.length) : ℚ) := Nat.cast_nonneg _
      have h1 : ((m - μ.sum + μ.length).factorial : ℚ) *
          (m.descFactorial (μ.sum - μ.length) : ℚ) = (m.factorial : ℚ) := by
        have h1 := Nat.factorial_mul_descFactorial (show μ.sum - μ.length ≤ m by omega)
        have h2 : m - (μ.sum - μ.length) = m - μ.sum + μ.length := by omega
        rw [h2] at h1
        exact_mod_cast h1
      have h2 : (m.choose μ.sum : ℚ) * (μ.sum.factorial : ℚ) * ((m - μ.sum).factorial : ℚ) =
          (m.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show μ.sum ≤ m by omega)
      have fpos : (0 : ℚ) < ((m - μ.sum).factorial : ℚ) := by
        exact_mod_cast (m - μ.sum).factorial_pos
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hD0 hW) b1), hdim]
      generalize vandermonde (shifted μ) /
        ((shifted μ).map (fun a => (a.factorial : ℚ))).prod = W at hW ⊢
      generalize ((shifted μ).map (fun b => ((m - μ.sum + μ.length : ℕ) : ℚ) - b)).prod = P
        at b1 b2 ⊢
      generalize (m.descFactorial (μ.sum - μ.length) : ℚ) = D at hD0 h1 ⊢
      generalize ((m - μ.sum + μ.length).factorial : ℚ) = F at b2 h1
      generalize ((m - μ.sum).factorial : ℚ) = f at b2 h2 fpos
      generalize (m.choose μ.sum : ℚ) = c at h2 ⊢
      generalize (μ.sum.factorial : ℚ) = g at h2 ⊢
      generalize (m.factorial : ℚ) = mm at h1 h2
      have h3 : D * P ≤ c * g := by
        apply le_of_mul_le_mul_right _ fpos
        calc D * P * f = D * (P * f) := by ring
          _ ≤ D * F := mul_le_mul_of_nonneg_left b2 hD0
          _ = c * g * f := by rw [h2, ← h1]; ring
      calc D * W * P = (D * P) * W := by ring
        _ ≤ (c * g) * W := mul_le_mul_of_nonneg_right h3 hW
        _ = c * (g * W) := by ring
  · unfold IsFixedPointSpecialization
    intro m hm
    have h3 : ([1, 1] : List ℕ).sum = 2 := rfl
    have h4 : ([1, 1] : List ℕ).headD 0 = 1 := rfl
    rw [h3, h4] at hm
    exact key [1, 1] (by simp) m (by rw [h3]; omega)
  · norm_num [fixedPointFormula, dimension, shifted, vandermonde, Nat.factorial]
  · have h : Nat.choose 0 2 = 0 := by decide
    rw [h]
    simp

end OMA.MO416906

theorem OMA.solution : type_of% @OMA.S_mo_416906.main := by
  exact OMA.MO416906.main'
