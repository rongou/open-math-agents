import OMAStatements.S_mo_36837

open OMA.S_mo_36837

private lemma det_zero_of_robin {α β a b c d : ℝ} (hne : α ≠ 0 ∨ β ≠ 0)
    (h1 : α * a + β * b = 0) (h2 : α * c + β * d = 0) :
    a * d - b * c = 0 := by
  rcases hne with hα | hβ
  · have h : α * (a * d - b * c) = 0 := by
      have ha : α * a = -(β * b) := eq_neg_of_add_eq_zero_left h1
      have hc : α * c = -(β * d) := eq_neg_of_add_eq_zero_left h2
      calc
        α * (a * d - b * c) = (α * a) * d - b * (α * c) := by ring
        _ = -(β * b) * d - b * -(β * d) := by rw [ha, hc]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h).resolve_left hα
  · have h : β * (a * d - b * c) = 0 := by
      have hb : β * b = -(α * a) := eq_neg_of_add_eq_zero_right h1
      have hd : β * d = -(α * c) := eq_neg_of_add_eq_zero_right h2
      calc
        β * (a * d - b * c) = a * (β * d) - (β * b) * c := by ring
        _ = a * -(α * c) - -(α * a) * c := by rw [hb, hd]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h).resolve_left hβ

theorem OMA.solution : type_of% @OMA.S_mo_36837.main := by
  intro L u u' u'' v v' v'' hu hu' hv hv' hcu'' hcv''
  have hcu : ContinuousOn u (Set.uIcc (0 : ℝ) L) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Set.uIcc (0 : ℝ) L) := fun x hx =>
    (hv x hx).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun x => (-u'' x) * v x) MeasureTheory.volume (0 : ℝ) L :=
    (hcu''.neg.mul hcv).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x => u x * (-v'' x)) MeasureTheory.volume (0 : ℝ) L :=
    (hcu.mul hcv''.neg).intervalIntegrable
  have hgreen :
      (∫ x in (0 : ℝ)..L, (-u'' x) * v x) - (∫ x in (0 : ℝ)..L, u x * (-v'' x)) =
        boundaryForm u u' v v' L := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hderiv :
        ∀ x ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun t => u t * v' t - u' t * v t)
            ((-u'' x) * v x - u x * (-v'' x)) x := by
      intro x hx
      have h1 := (hu x hx).mul (hv' x hx)
      have h2 := (hu' x hx).mul (hv x hx)
      have hsub := h1.sub h2
      have heq :
          u' x * v' x + u x * v'' x - (u'' x * v x + u' x * v' x) =
            (-u'' x) * v x - u x * (-v'' x) := by ring
      rw [← heq]
      exact hsub
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  refine ⟨hgreen, ?_⟩
  intro α₀ β₀ α₁ β₁ hne0 hne1 hu0 hv0 huL hvL
  have hbf : boundaryForm u u' v v' L = 0 := by
    unfold boundaryForm
    have h0 : u 0 * v' 0 - u' 0 * v 0 = 0 := det_zero_of_robin hne0 hu0 hv0
    have hL : u L * v' L - u' L * v L = 0 := det_zero_of_robin hne1 huL hvL
    rw [h0, hL, sub_self]
  refine ⟨hbf, ?_⟩
  intro lam mu hne hlam hmu
  have h1 :
      (∫ x in (0 : ℝ)..L, (-u'' x) * v x) = lam * (∫ x in (0 : ℝ)..L, u x * v x) := by
    have hcongr :
        (∫ x in (0 : ℝ)..L, (-u'' x) * v x) = ∫ x in (0 : ℝ)..L, lam * (u x * v x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [hlam x hx]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have h2 :
      (∫ x in (0 : ℝ)..L, u x * (-v'' x)) = mu * (∫ x in (0 : ℝ)..L, u x * v x) := by
    have hcongr :
        (∫ x in (0 : ℝ)..L, u x * (-v'' x)) = ∫ x in (0 : ℝ)..L, mu * (u x * v x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [hmu x hx]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hprod : (lam - mu) * (∫ x in (0 : ℝ)..L, u x * v x) = 0 := by
    calc
      (lam - mu) * (∫ x in (0 : ℝ)..L, u x * v x)
          = lam * (∫ x in (0 : ℝ)..L, u x * v x) - mu * (∫ x in (0 : ℝ)..L, u x * v x) := by
            ring
      _ = (∫ x in (0 : ℝ)..L, (-u'' x) * v x) - (∫ x in (0 : ℝ)..L, u x * (-v'' x)) := by
            rw [h1, h2]
      _ = boundaryForm u u' v v' L := hgreen
      _ = 0 := hbf
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
