import OMAStatements.S_mo_338619

open OMA.S_mo_338619 Finset
open scoped BigOperators

namespace MixtureOptimization

variable {X I E : Type}

private theorem accepted_flow (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (if 0 < p then min 1 (q/p) else 1)*p = min p q := by
  by_cases h : 0 < p
  · rw [if_pos h, min_mul_of_nonneg _ _ hp, one_mul, div_mul_cancel₀ _ h.ne']
  · have hzero : p=0 := le_antisymm (le_of_not_gt h) hp
    simp [hzero,hq]

private theorem lift_exact [Fintype E] (left right : E → X × I) (a b c : E → ℝ)
    (w : X → I → ℝ) (ha : ∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ c e)
    (hw : ∀ x i, 0 ≤ w x i) :
    (∃ z, feasibleLift left right a b w z ∧ linearObjective c z=energy left right a b c w) ∧
    (∀ z, feasibleLift left right a b w z →
      linearObjective c z ≤ energy left right a b c w) := by
  constructor
  · refine ⟨overlap left right a b w, fun e => ⟨?_,min_le_left _ _,min_le_right _ _⟩,rfl⟩
    apply le_min
    · exact mul_nonneg (ha e).1 (hw _ _)
    · exact mul_nonneg (ha e).2.1 (hw _ _)
  · intro z hz
    apply sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_left (le_min (hz e).2.1 (hz e).2.2) (ha e).2.2

private theorem score_expansion [Fintype X] [Fintype I] [Fintype E]
    [DecidableEq X] [DecidableEq I] (left right : E → X × I) (a b c θ : E → ℝ)
    (w : X → I → ℝ) :
    (∑ x, ∑ i, score left right a b c θ x i*w x i) =
      ∑ e, c e*(θ e*(a e*w (left e).1 (left e).2) +
        (1-θ e)*(b e*w (right e).1 (right e).2)) := by
  have select (v : X × I) (t : ℝ) :
      (∑ x, ∑ i, (if v=(x,i) then t else 0)*w x i) = t*w v.1 v.2 := by
    rcases v with ⟨x,i⟩
    simp [Prod.mk.injEq,ite_and,ite_mul]
  have reorder (F : X → I → E → ℝ) : (∑ x, ∑ i, ∑ e, F x i e) = ∑ e, ∑ x, ∑ i, F x i e := by
    calc
      _ = ∑ x, ∑ e, ∑ i, F x i e := sum_congr rfl (fun x _ => sum_comm)
      _ = _ := sum_comm
  unfold score
  simp only [sum_mul]
  rw [reorder]
  apply sum_congr rfl
  intro e _
  simp only [add_mul,sum_add_distrib,select]
  ring

private theorem budget_certificate [Fintype X] [Fintype I] [Fintype E]
    [DecidableEq X] [DecidableEq I] (left right : E → X × I) (a b c θ : E → ℝ)
    (active : X → Prop) (eligible : X → I → Prop)
    [DecidablePred active] [∀ x, DecidablePred (eligible x)] (w : X → I → ℝ) (M : X → ℝ)
    (ha : ∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ c e) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    (hw : feasibleWeights active eligible w)
    (hM : ∀ x i, active x → eligible x i → score left right a b c θ x i ≤ M x) :
    energy left right a b c w ≤ budgetBound left right a b c θ active eligible M ∧
    (((∀ e, 0 < θ e →
        a e*w (left e).1 (left e).2 = overlap left right a b w e) ∧
      (∀ e, θ e < 1 →
        b e*w (right e).1 (right e).2 = overlap left right a b w e) ∧
      (∀ x i, active x → 0 < w x i → score left right a b c θ x i = M x) ∧
      (∀ x i, ¬ active x → eligible x i →
        score left right a b c θ x i*w x i = score left right a b c θ x i)) →
      energy left right a b c w = budgetBound left right a b c θ active eligible M) := by
  let P := score left right a b c θ
  have hPn (x : X) (i : I) : 0 ≤ P x i := by
    apply sum_nonneg
    intro e _
    apply add_nonneg
    · split
      · exact mul_nonneg (mul_nonneg (ha e).2.2 (hθ e).1) (ha e).1
      · exact le_rfl
    · split
      · exact mul_nonneg (mul_nonneg (ha e).2.2 (sub_nonneg.2 (hθ e).2)) (ha e).2.1
      · exact le_rfl
  have hfirst : energy left right a b c w ≤ ∑ x, ∑ i, P x i*w x i := by
    dsimp [P]
    rw [score_expansion]
    apply sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (ha e).2.2
    calc
      _ = θ e*overlap left right a b w e+(1-θ e)*overlap left right a b w e := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (hθ e).1)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.2 (hθ e).2))
  have hsecond : (∑ x, ∑ i, P x i*w x i) ≤
      budgetBound left right a b c θ active eligible M := by
    apply sum_le_sum
    intro x _
    by_cases hx : active x
    · rw [if_pos hx, ← mul_one (M x), ← hw.2.2 x hx, mul_sum]
      apply sum_le_sum
      intro i _
      by_cases hi : eligible x i
      · exact mul_le_mul_of_nonneg_right (hM x i hx hi) (hw.1 x i).1
      · simp [hw.2.1 x i hi]
    · rw [if_neg hx]
      apply sum_le_sum
      intro i _
      by_cases hi : eligible x i
      · simpa only [if_pos hi, mul_one] using mul_le_mul_of_nonneg_left (hw.1 x i).2 (hPn x i)
      · simp [hi, hw.2.1 x i hi]
  refine ⟨hfirst.trans hsecond, fun h => ?_⟩
  have hfirst' : energy left right a b c w = ∑ x, ∑ i, P x i*w x i := by
    dsimp [P]
    rw [score_expansion]
    apply sum_congr rfl
    intro e _
    apply congrArg (fun z => c e*z)
    by_cases h0 : θ e=0
    · have hh : θ e < 1 := by linarith
      rw [h.2.1 e hh,h0]
      ring
    by_cases h1 : θ e=1
    · have hh : 0 < θ e := by linarith
      rw [h.1 e hh,h1]
      ring
    rw [h.1 e (lt_of_le_of_ne (hθ e).1 (Ne.symm h0)), h.2.1 e (lt_of_le_of_ne (hθ e).2 h1)]
    ring
  rw [hfirst']
  apply sum_congr rfl
  intro x _
  by_cases hx : active x
  · rw [if_pos hx, ← mul_one (M x), ← hw.2.2 x hx, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 < w x i
    · exact congrArg (fun z => z*w x i) (h.2.2.1 x i hx hi)
    · have hzero : w x i=0 := le_antisymm (le_of_not_gt hi) (hw.1 x i).1
      simp [hzero]
  · rw [if_neg hx]
    apply sum_congr rfl
    intro i _
    by_cases hi : eligible x i
    · simpa only [if_pos hi] using h.2.2.2 x i hx hi
    · simp [hi,hw.2.1 x i hi]

private theorem uniform_channels (I : Type) [Fintype I] [Nonempty I] (a b : ℝ) (u v : I → ℝ) :
    let n := (Fintype.card I:ℝ)
    let uniformU : I → ℝ := fun _ => (∑ i, u i)/n
    let uniformV : I → ℝ := fun _ => (∑ i, v i)/n
    (∑ i, uniformU i) = (∑ i, u i) ∧ (∑ i, uniformV i) = (∑ i, v i) ∧
    pairOverlap I a b u v ≤ pairOverlap I a b uniformU uniformV ∧
    pairOverlap I a b uniformU uniformV = n*min (a*(∑ i, u i)) (b*(∑ i, v i)) := by
  intro n uniformU uniformV
  have hn : 0 < n := Nat.cast_pos.2 (Fintype.card_pos (α := I))
  have sum_constant (z : ℝ) : (∑ _i : I, z) = n*z := by
    simp [n,nsmul_eq_mul]
  have hsum (q : I → ℝ) : (∑ _i : I, (∑ j, q j)/n) = ∑ j, q j := by
    rw [sum_constant,mul_div_cancel₀ _ hn.ne']
  have hexact : pairOverlap I a b uniformU uniformV =
      n*min (a*(∑ i, u i)) (b*(∑ i, v i)) := by
    unfold pairOverlap
    dsimp [uniformU,uniformV]
    rw [sum_constant,sum_constant,← mul_div_assoc,← mul_div_assoc,min_div_div_right hn.le]
    rw [mul_div_cancel₀ _ hn.ne']
  refine ⟨hsum u,hsum v,?_,hexact⟩
  rw [hexact]
  have hleft : pairOverlap I a b u v ≤ n*(a*(∑ i, u i)) := calc
    _ ≤ ∑ i, ∑ _j : I, a*u i :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => min_le_left _ _))
    _ = _ := by simp only [sum_constant,← mul_sum]
  have hright : pairOverlap I a b u v ≤ n*(b*(∑ j, v j)) := calc
    _ ≤ ∑ _i : I, ∑ j, b*v j :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => min_le_right _ _))
    _ = _ := by simp only [sum_constant,← mul_sum]
  rw [mul_min_of_nonneg _ _ hn.le]
  exact le_min hleft hright

private theorem coefficient_error [Fintype E] (left right : E → X × I) (a b a' b' : E → ℝ)
    (w : X → I → ℝ) (hw : ∀ x i, 0 ≤ w x i ∧ w x i ≤ 1) :
      |energy left right a b (fun _ => 1) w-energy left right a' b' (fun _ => 1) w| ≤
        ∑ e, max |a e-a' e| |b e-b' e| := by
  unfold energy
  simp only [one_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  unfold overlap
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le_max ?_ ?_)
  · rw [← sub_mul,abs_mul,abs_of_nonneg (hw _ _).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw (left e).1 (left e).2).2 (abs_nonneg (a e-a' e))
  · rw [← sub_mul,abs_mul,abs_of_nonneg (hw _ _).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw (right e).1 (right e).2).2 (abs_nonneg (b e-b' e))

end MixtureOptimization

theorem OMA.solution : type_of% @OMA.S_mo_338619.main :=
  ⟨MixtureOptimization.accepted_flow, fun _ _ _ _ => MixtureOptimization.lift_exact,
    fun _ _ _ _ _ _ _ _ => MixtureOptimization.budget_certificate,
    MixtureOptimization.uniform_channels, fun _ _ _ _ => MixtureOptimization.coefficient_error⟩
