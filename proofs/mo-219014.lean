import OMAStatements.S_mo_219014
open Real
open scoped Real

/-!
Negative answer to MathOverflow 219014 on `(0, π)` for both Dirichlet and Neumann Laplacian
eigenbases and both weights `(1 + λ_k^2)^s` and `(1 + λ_k)^s`.
-/

namespace OMA.P_mo_219014

open OMA.S_mo_219014

lemma not_summable_of_even_harmonic_lb {f : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hlb : ∀ m : ℕ, c / ((m : ℝ) + 1) ≤ f (2 * m)) :
    ¬ Summable f := by
  intro hf
  have h_even : Summable (fun m : ℕ => f (2 * m)) :=
    hf.comp_injective (fun a b hab => by omega)
  have h_div : Summable (fun m : ℕ => c / ((m : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun m => by positivity) hlb h_even
  have h_one : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
    refine (h_div.mul_left c⁻¹).congr (fun m => ?_)
    field_simp [hc.ne']
  have h_shift : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).1
      (by simpa [Nat.cast_add, Nat.cast_one] using h_one)
  exact not_summable_one_div_natCast h_shift

lemma one_add_pow_rpow_ge {c : ℝ} (hc : 1 ≤ c) (p q : ℕ) {s : ℝ}
    (hp : 0 < p) (hqs : (q : ℝ) ≤ (p : ℝ) * s) :
    c ^ q ≤ (1 + c ^ p) ^ s := by
  have hc0 : 0 ≤ c := by linarith
  have hcp1 : 1 ≤ c ^ p := one_le_pow₀ hc
  have hs0 : 0 ≤ s := by
    nlinarith [Nat.cast_nonneg' (α := ℝ) q, Nat.cast_pos' (α := ℝ).mpr hp]
  calc c ^ q
      = c ^ (q : ℝ) := (rpow_natCast c q).symm
    _ ≤ c ^ ((p : ℝ) * s) := rpow_le_rpow_of_exponent_le hc hqs
    _ = (c ^ (p : ℝ)) ^ s := rpow_mul hc0 (p : ℝ) s
    _ = (c ^ p) ^ s := by rw [rpow_natCast]
    _ ≤ (1 + c ^ p) ^ s := rpow_le_rpow (by linarith) (by linarith) hs0

lemma dirichlet_coeff_sq_even (m : ℕ) :
    (∫ x in (0 : ℝ)..π, (1 : ℝ) * ψ_D (2 * m) x) ^ 2 =
      8 / (π * (((2 * m : ℕ) : ℝ) + 1) ^ 2) := by
  set n : ℕ := 2 * m + 1
  have hn_cast : ((2 * m : ℕ) : ℝ) + 1 = (n : ℝ) := by
    simp [n, Nat.cast_add, Nat.cast_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hint_sin : ∫ x in (0 : ℝ)..π, sin ((n : ℝ) * x) = 2 / (n : ℝ) := by
    rw [intervalIntegral.integral_comp_mul_left sin hn_pos.ne', mul_zero,
      integral_sin, cos_zero, cos_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ n = -1 := by
      simp [n, pow_add, pow_mul]
    rw [hpow, smul_eq_mul]
    ring
  have hint_psi :
      ∫ x in (0 : ℝ)..π, (1 : ℝ) * ψ_D (2 * m) x =
        sqrt (2 / π) * (2 / (n : ℝ)) := by
    have hfun : (fun x : ℝ => (1 : ℝ) * ψ_D (2 * m) x) =
        fun x => sqrt (2 / π) * sin ((n : ℝ) * x) := by
      ext x
      simp only [one_mul, ψ_D]
      congr 2
      push_cast [n]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, hint_sin]
  rw [hint_psi, mul_pow, sq_sqrt (by positivity), hn_cast]
  ring

lemma neumann_coeff_sq_even (m : ℕ) :
    (∫ x in (0 : ℝ)..π, x * ψ_N (2 * m) x) ^ 2 =
      8 / (π * (((2 * m : ℕ) : ℝ) + 1) ^ 4) := by
  set n : ℕ := 2 * m + 1
  have hn_cast : ((2 * m : ℕ) : ℝ) + 1 = (n : ℝ) := by
    simp [n, Nat.cast_add, Nat.cast_mul]
  have hc_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let F : ℝ → ℝ := fun x =>
    x * sin ((n : ℝ) * x) / (n : ℝ) + cos ((n : ℝ) * x) / (n : ℝ) ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt F (x * cos ((n : ℝ) * x)) x := by
    intro x _
    have harg : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have h1 : HasDerivAt (fun t : ℝ => t * sin ((n : ℝ) * t))
        (1 * sin ((n : ℝ) * x) + x * (cos ((n : ℝ) * x) * (n : ℝ))) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_sin ((n : ℝ) * x)).comp x harg)
    have h2 : HasDerivAt (fun t : ℝ => cos ((n : ℝ) * t))
        (-sin ((n : ℝ) * x) * (n : ℝ)) x :=
      (hasDerivAt_cos ((n : ℝ) * x)).comp x harg
    have hsum := (h1.div_const (n : ℝ)).add (h2.div_const ((n : ℝ) ^ 2))
    refine hsum.congr_deriv ?_
    field_simp [hc_pos.ne']
    ring
  have hint_cos :
      ∫ x in (0 : ℝ)..π, x * cos ((n : ℝ) * x) = -2 / (n : ℝ) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => x * cos ((n : ℝ) * x)).intervalIntegrable _ _)]
    have hpow : (-1 : ℝ) ^ n = -1 := by
      simp [n, pow_add, pow_mul]
    simp only [F, mul_zero, sin_zero, cos_zero, sin_nat_mul_pi,
      cos_nat_mul_pi, hpow]
    ring
  have hint_psi :
      ∫ x in (0 : ℝ)..π, x * ψ_N (2 * m) x =
        sqrt (2 / π) * (-2 / (n : ℝ) ^ 2) := by
    have hfun : (fun x : ℝ => x * ψ_N (2 * m) x) =
        fun x => sqrt (2 / π) * (x * cos ((n : ℝ) * x)) := by
      ext x
      simp only [ψ_N]
      have harg : (((2 * m : ℕ) : ℝ) + 1) * x = (n : ℝ) * x := by
        push_cast [n]
        ring
      rw [harg]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, hint_cos]
  rw [hint_psi, mul_pow, sq_sqrt (by positivity), hn_cast]
  ring

lemma four_div_pi_pos : (0 : ℝ) < 4 / π :=
  div_pos (by norm_num) pi_pos

lemma harmonic_step_bound {m : ℕ} {c : ℝ} (hc : 1 ≤ c) (hm : c ≤ 2 * ((m : ℝ) + 1)) :
    (4 / π) / ((m : ℝ) + 1) ≤ 8 / (π * c) := by
  have hpi : 0 < π := pi_pos
  have hc0 : 0 < c := by linarith
  calc (4 / π) / ((m : ℝ) + 1)
      = 8 / (π * (2 * ((m : ℝ) + 1))) := by field_simp [hpi.ne']; ring
    _ ≤ 8 / (π * c) := by gcongr

/-- Both spectral series fail to be summable: a coefficient decaying like `c ^ -(k)` against a
weight `(1 + c ^ p) ^ s` with `c = 2m+1` swamps the harmonic lower bound `c / (m+1)` whenever
`(k-1) ≤ p * s`. -/
lemma not_summable_weighted {w : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {k p : ℕ} {s : ℝ}
    (hcoef : ∀ m : ℕ, (∫ x in (0 : ℝ)..π, f (2 * m) x) ^ 2 =
      8 / (π * (((2 * m : ℕ) : ℝ) + 1) ^ k))
    (hw : ∀ m : ℕ, w (2 * m) = (1 + (((2 * m : ℕ) : ℝ) + 1) ^ p) ^ s)
    (hk : k = 2 ∨ k = 4) (hp : p = 2 ∨ p = 4)
    (hs : ((k - 1 : ℕ) : ℝ) ≤ (p : ℝ) * s) :
    ¬ Summable (fun k : ℕ => w k * (∫ x in (0 : ℝ)..π, f k x) ^ 2) := by
  refine not_summable_of_even_harmonic_lb four_div_pi_pos (fun m => ?_)
  set c : ℝ := (((2 * m : ℕ) : ℝ) + 1)
  have hc1 : 1 ≤ c := by simp [c]
  have hcm : c ≤ 2 * ((m : ℝ) + 1) := by simp [c, Nat.cast_mul]; linarith
  have hpow : c ^ (k - 1) ≤ (1 + c ^ p) ^ s :=
    one_add_pow_rpow_ge hc1 p (k - 1) (by omega) hs
  rw [hw m, hcoef m]
  have hc0 : c ≠ 0 := by linarith
  calc (4 / π) / ((m : ℝ) + 1)
      ≤ 8 / (π * c) := harmonic_step_bound hc1 hcm
    _ = c ^ (k - 1) * (8 / (π * c ^ k)) := by
        rw [← show c ^ (k - 1) * c ^ 1 = c ^ k from pow_sub_mul_pow c (by omega), pow_one]
        field_simp [hc0, pow_ne_zero _ hc0]
    _ ≤ (1 + c ^ p) ^ s * (8 / (π * c ^ k)) := by
        gcongr

end OMA.P_mo_219014

open OMA.S_mo_219014 OMA.P_mo_219014 in
theorem OMA.solution : type_of% @OMA.S_mo_219014.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact not_summable_weighted (f := fun k x => (1 : ℝ) * ψ_D k x) dirichlet_coeff_sq_even (k := 2) (p := 4) (s := s)
      (fun m => by simp [lam_D]; ring_nf) (Or.inl rfl) (Or.inr rfl) (by norm_num; linarith)
  · intro s hs
    exact not_summable_weighted (f := fun k x => (1 : ℝ) * ψ_D k x) dirichlet_coeff_sq_even (k := 2) (p := 2) (s := s)
      (fun m => by simp [lam_D]) (Or.inl rfl) (Or.inl rfl) (by norm_num; linarith)
  · intro s hs
    exact not_summable_weighted (f := fun k x => x * ψ_N k x) neumann_coeff_sq_even (k := 4) (p := 4) (s := s)
      (fun m => by simp [lam_N]; ring_nf) (Or.inr rfl) (Or.inr rfl) (by norm_num; linarith)
  · intro s hs
    exact not_summable_weighted (f := fun k x => x * ψ_N k x) neumann_coeff_sq_even (k := 4) (p := 2) (s := s)
      (fun m => by simp [lam_N]) (Or.inr rfl) (Or.inl rfl) (by norm_num; linarith)

