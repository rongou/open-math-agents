import OMAStatements.S_oeis_a293181

/-!
Proof for A293181, with exponential generating functions in one variable t. Let alpha and
beta be the e.g.f.s of A000085 and A038205. Their recurrences say alpha' = (1+t) alpha and
(1-t) beta' = t^2 beta, so Gamma = (1-t) beta satisfies Gamma' = -(1+t) Gamma and
(alpha Gamma)' = 0, hence alpha Gamma = 1. Let Phi n = Sum_m m^n alpha_m t^m, so that
Phi (n+1) = theta (Phi n) with theta = t d/dt, and let tau n = Sum_k T(n,k) t^k. Russell's
recurrence is tau (n+1) = theta (tau n) + (t + t^2) tau n, and Phi n * Gamma satisfies the same
recurrence with the same start, so tau n = Phi n * Gamma = (1-t) (Phi n * beta). The coefficient
of t^k in Phi n * beta is R(n,k), which gives T(n,k) = R(n,k) - R(n,k-1).
-/

namespace OMA.S_oeis_a293181

open PowerSeries

/-- E.g.f. of A000085. -/
noncomputable def α : ℚ⟦X⟧ := mk fun m => (a85 m : ℚ) / (m.factorial : ℚ)
/-- E.g.f. of A038205. -/
noncomputable def β : ℚ⟦X⟧ := mk fun m => (a38205 m : ℚ) / (m.factorial : ℚ)
/-- Φ n = Sum_m m^n α_m t^m. -/
noncomputable def Φ (n : ℕ) : ℚ⟦X⟧ := mk fun m => (m : ℚ) ^ n * coeff m α
/-- Row generating polynomial of T. -/
noncomputable def τ (n : ℕ) : ℚ⟦X⟧ := mk fun k => (T n k : ℚ)

theorem deriv_α : derivative ℚ α = (1 + X) * α := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_derivative, add_mul, one_mul, map_add]
  rcases m with _ | m
  · simp [α, a85]
  · rw [coeff_succ_X_mul]
    simp only [α, coeff_mk]
    rw [show m + 1 + 1 = m + 2 from rfl, a85]
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    field_simp (disch := positivity)

theorem deriv_β : (1 - X) * derivative ℚ β = X ^ 2 * β := by
  refine PowerSeries.ext fun m => ?_
  rw [sub_mul, one_mul, map_sub]
  rcases m with _ | _ | m
  · simp [β, coeff_derivative, a38205]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, pow_two, mul_assoc, coeff_succ_X_mul,
      coeff_zero_X_mul]
    simp [β, a38205]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, pow_two, mul_assoc, coeff_succ_X_mul,
      coeff_succ_X_mul]
    simp only [β, coeff_mk]
    rw [show m + 1 + 1 + 1 = m + 3 from rfl, a38205]
    rw [show m + 3 = (m + 2) + 1 from rfl, Nat.factorial_succ (m + 2), show m + 1 + 1 = m + 2 from rfl,
      Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    field_simp (disch := positivity)
    ring

/-- Γ = (1 - t) β, the e.g.f. exp(-t - t^2/2). -/
noncomputable def Γ : ℚ⟦X⟧ := (1 - X) * β

theorem deriv_Γ : derivative ℚ Γ = -((1 + X) * Γ) := by
  rw [Γ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, derivative_X, Derivation.map_one_eq_zero]
  linear_combination deriv_β

theorem eq_C_of_deriv {f : ℚ⟦X⟧} (h : derivative ℚ f = 0) : f = C (constantCoeff f) := by
  refine PowerSeries.ext fun m => ?_
  rcases m with _ | m
  · simp
  · have := congrArg (coeff m) h
    rw [coeff_derivative, map_zero] at this
    rw [coeff_C, if_neg (by omega)]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (by positivity)

theorem αΓ : α * Γ = 1 := by
  have hd : derivative ℚ (α * Γ) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_α, deriv_Γ]; ring
  rw [eq_C_of_deriv hd, map_mul]
  simp [α, β, Γ, a85, a38205]

/-- θ = t d/dt. -/
noncomputable def θ (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * derivative ℚ f

theorem coeff_θ (f : ℚ⟦X⟧) (m : ℕ) : coeff m (θ f) = (m : ℚ) * coeff m f := by
  rcases m with _ | m
  · simp [θ]
  · rw [θ, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem Φ_succ (n : ℕ) : Φ (n + 1) = θ (Φ n) := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_θ]; simp only [Φ, coeff_mk]; ring

theorem τ_succ (n : ℕ) : τ (n + 1) = θ (τ n) + (X + X ^ 2) * τ n := by
  refine PowerSeries.ext fun k => ?_
  rw [map_add, coeff_θ, add_mul, map_add, pow_two, mul_assoc]
  rcases k with _ | _ | k <;>
    simp only [coeff_succ_X_mul, coeff_zero_X_mul, τ, coeff_mk, T] <;> push_cast <;> ring

theorem τ_eq (n : ℕ) : τ n = Φ n * Γ := by
  induction n with
  | zero =>
    have : Φ 0 = α := by
      refine PowerSeries.ext fun m => ?_; simp [Φ]
    rw [this, αΓ]
    refine PowerSeries.ext fun k => ?_
    simp [τ, T, coeff_one]
  | succ n ih =>
    rw [τ_succ, ih, Φ_succ]
    simp only [θ]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_Γ]
    ring

theorem coeff_Φβ (n k : ℕ) : coeff k (Φ n * β) = R n k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (Φ n) * coeff j β)]
  unfold R
  apply Finset.sum_congr rfl
  intro m _
  simp only [Φ, α, β, coeff_mk]
  field_simp (disch := positivity)

theorem conjecture : ∀ n k : ℕ, (T n k : ℚ) = R n k - (if k = 0 then 0 else R n (k - 1)) := by
  intro n k
  have h := congrArg (coeff k) (τ_eq n)
  simp only [τ, coeff_mk] at h
  rw [h, Γ, show Φ n * ((1 - X) * β) = (Φ n * β) - X * (Φ n * β) by ring, map_sub]
  rcases k with _ | k
  · simp [coeff_Φβ]
  · rw [coeff_succ_X_mul, coeff_Φβ, coeff_Φβ, if_neg (by omega), Nat.add_sub_cancel]

end OMA.S_oeis_a293181

theorem OMA.solution : type_of% @OMA.S_oeis_a293181.main :=
  OMA.S_oeis_a293181.conjecture

