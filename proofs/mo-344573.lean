import OMAStatements.S_mo_344573
open Real

namespace OMA.Am81b

noncomputable def sg (c : Bool) : ℝ := if c then 1 else -1

lemma sgt : sg true = 1 := by simp [sg]
lemma sgf : sg false = -1 := by simp [sg]

lemma Q (n : ℕ) : ∀ (θ : ℝ) (b : ℕ → ℝ),
    sin θ * ∏ j ∈ Finset.range n, sin (b j)
      = 1 / 2 ^ n * ∑ σ : Fin n → Bool, (∏ i : Fin n, sg (σ i)) *
          sin (θ + ∑ i : Fin n, sg (σ i) * b i.val - n * π / 2) := by
  induction n with
  | zero => intro θ b; simp
  | succ n ih =>
    intro θ b
    have hsum : ∀ F : (Fin (n + 1) → Bool) → ℝ, ∑ σ : Fin (n + 1) → Bool, F σ
        = ∑ c : Bool, ∑ σ' : Fin n → Bool, F (Fin.cons c σ') := by
      intro F
      rw [← Fintype.sum_prod_type' (f := fun c (σ' : Fin n → Bool) => F (Fin.cons c σ'))]
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) (fun p => F (Fin.cons p.1 p.2)) F
        (fun _ => rfl)).symm
    have trig : sin θ * sin (b 0)
        = 1 / 2 * (sin (θ + b 0 - π / 2) - sin (θ - b 0 - π / 2)) := by
      rw [sin_sub_pi_div_two, sin_sub_pi_div_two, cos_add, cos_sub]; ring
    rw [Finset.prod_range_succ', hsum, Fintype.sum_bool]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, sgt, sgf]
    have e1 := ih (θ + b 0 - π / 2) (fun j => b (j + 1))
    have e2 := ih (θ - b 0 - π / 2) (fun j => b (j + 1))
    have key : sin θ * ((∏ j ∈ Finset.range n, sin (b (j + 1))) * sin (b 0))
        = 1 / 2 * (1 / 2 ^ n * ∑ σ : Fin n → Bool, (∏ i : Fin n, sg (σ i)) *
            sin (θ + b 0 - π / 2 + ∑ i : Fin n, sg (σ i) * b (i.val + 1) - n * π / 2)
          - 1 / 2 ^ n * ∑ σ : Fin n → Bool, (∏ i : Fin n, sg (σ i)) *
            sin (θ - b 0 - π / 2 + ∑ i : Fin n, sg (σ i) * b (i.val + 1) - n * π / 2)) := by
      rw [← e1, ← e2]
      linear_combination (∏ j ∈ Finset.range n, sin (b (j + 1))) * trig
    rw [key, pow_succ]
    have arg1 : ∀ S : ℝ, θ + (1 * b 0 + S) - ((n + 1 : ℕ) : ℝ) * π / 2
        = θ + b 0 - π / 2 + S - n * π / 2 := by intro S; push_cast; ring
    have arg2 : ∀ S : ℝ, θ + (-1 * b 0 + S) - ((n + 1 : ℕ) : ℝ) * π / 2
        = θ - b 0 - π / 2 + S - n * π / 2 := by intro S; push_cast; ring
    have h1 : ∀ σ : Fin n → Bool, ((1:ℝ) * ∏ i : Fin n, sg (σ i)) *
          sin (θ + (1 * b 0 + ∑ i : Fin n, sg (σ i) * b (i.val + 1)) - ((n + 1 : ℕ) : ℝ) * π / 2)
        = (∏ i : Fin n, sg (σ i)) *
            sin (θ + b 0 - π / 2 + ∑ i : Fin n, sg (σ i) * b (i.val + 1) - n * π / 2) := by
      intro σ; rw [arg1]; ring
    have h2 : ∀ σ : Fin n → Bool, ((-1:ℝ) * ∏ i : Fin n, sg (σ i)) *
          sin (θ + (-1 * b 0 + ∑ i : Fin n, sg (σ i) * b (i.val + 1)) - ((n + 1 : ℕ) : ℝ) * π / 2)
        = -((∏ i : Fin n, sg (σ i)) *
            sin (θ - b 0 - π / 2 + ∑ i : Fin n, sg (σ i) * b (i.val + 1) - n * π / 2)) := by
      intro σ; rw [arg2]; ring
    rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_congr rfl (fun σ _ => h2 σ),
      Finset.sum_neg_distrib]
    ring

end OMA.Am81b

open OMA.Am81b in
theorem OMA.solution : type_of% @OMA.S_mo_344573.main := by
  intro n a
  have := Q n (a 0) (fun j => a (j + 1))
  rw [Finset.prod_range_succ', mul_comm, this]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : π * (1 - ((n + 1 : ℕ) : ℝ)) / 2 = -(n * π / 2) := by push_cast; ring
  rw [h, ← sub_eq_add_neg]
  rfl

