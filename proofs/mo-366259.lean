import OMAStatements.S_mo_366259
import Mathlib

-- Problem: mo-366259
-- Upstream: https://mathoverflow.net/questions/366259
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux366259

theorem shift_int {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ∀ x k, u (x + Pi.single k 1) = u x)
    (k : Fin n) (m : ℤ) : ∀ x, u (x + (m : ℝ) • Pi.single k 1) = u x := by
  induction m using Int.induction_on with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    have h := hu (x + ((i : ℤ) : ℝ) • Pi.single k 1) k
    rw [ih] at h
    rw [← h]
    congr 1
    push_cast
    module
  | pred i ih =>
    intro x
    have h := hu (x + ((-(i : ℤ) - 1 : ℤ) : ℝ) • Pi.single k 1) k
    rw [← h, ← ih x]
    congr 1
    push_cast
    module

theorem shift_sum {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ∀ x k, u (x + Pi.single k 1) = u x)
    (m : Fin n → ℤ) (s : Finset (Fin n)) :
    ∀ x, u (x + ∑ k ∈ s, (m k : ℝ) • Pi.single k 1) = u x := by
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | insert a s ha ih =>
    intro x
    rw [Finset.sum_insert ha]
    have h := shift_int u hu a (m a) (x + ∑ k ∈ s, (m k : ℝ) • Pi.single k 1)
    rw [ih] at h
    rw [← h]
    congr 1
    module

theorem exists_max {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hc : Continuous u)
    (hu : ∀ x k, u (x + Pi.single k 1) = u x) : ∃ x0, ∀ y, u y ≤ u x0 := by
  have hK : IsCompact (Set.Icc (0 : Fin n → ℝ) 1) := isCompact_Icc
  obtain ⟨x0, _, hx0⟩ := hK.exists_isMaxOn ⟨0, by simp⟩ hc.continuousOn
  refine ⟨x0, fun y => ?_⟩
  have hz : y + ∑ k ∈ Finset.univ, ((-⌊y k⌋ : ℤ) : ℝ) • Pi.single k (1 : ℝ)
      = fun k => Int.fract (y k) := by
    funext j
    have hf : Int.fract (y j) = y j - ⌊y j⌋ := rfl
    simp only [hf, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Int.cast_neg]
    ring
  have h1 := shift_sum u hu (fun k => -⌊y k⌋) Finset.univ y
  rw [hz] at h1
  rw [← h1]
  apply hx0
  constructor
  · intro k; exact Int.fract_nonneg _
  · intro k; exact (Int.fract_lt_one _).le

end OMA.Aux366259

theorem OMA.solution : type_of% @OMA.S_mo_366259.main := by
  intro n lam Lam _ _ a b c f _ _ _ _ _ _ _ _ _ _ hf hc
  rintro ⟨u, hu1, hper, heq⟩
  obtain ⟨x0, hx0⟩ := OMA.Aux366259.exists_max u hu1.continuous hper
  have hmax : IsLocalMax u x0 := Filter.Eventually.of_forall hx0
  have h0 := hmax.fderiv_eq_zero
  have h := heq x0
  have hp := hf x0
  simp [h0, hc] at h
  linarith
