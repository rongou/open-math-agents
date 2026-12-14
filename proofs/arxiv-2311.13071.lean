import OMAStatements.S_arxiv_2311_13071
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2311_13071 in
theorem herm_deriv_x (m : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => h (m + 1) t y) (((m : ℝ) + 1) * h m t x) x := by
  unfold h
  have hd : ∀ k ∈ Finset.range (m + 1 + 1), HasDerivAt
      (fun y : ℝ => ((m + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
        y ^ (m + 1 - 2 * k))
      (((m + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
        (((m + 1 - 2 * k : ℕ) : ℝ) * x ^ (m + 1 - 2 * k - 1))) x := fun k _ =>
    (hasDerivAt_pow (m + 1 - 2 * k) x).const_mul _
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hz : ((m + 1).descFactorial (2 * (m + 1)) : ℝ) = 0 := by
    have : (m + 1).descFactorial (2 * (m + 1)) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
    rw [this]; simp
  rw [hz]
  simp only [zero_div, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  have key : ((m + 1 - 2 * k : ℕ) : ℝ) * ((m + 1).descFactorial (2 * k) : ℝ) =
      ((m : ℝ) + 1) * (m.descFactorial (2 * k) : ℝ) := by
    exact_mod_cast Nat.succ_descFactorial m (2 * k)
  have hexp : m + 1 - 2 * k - 1 = m - 2 * k := by omega
  rw [hexp]
  have : ((m + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
        (((m + 1 - 2 * k : ℕ) : ℝ) * x ^ (m - 2 * k)) =
      (((m + 1 - 2 * k : ℕ) : ℝ) * ((m + 1).descFactorial (2 * k) : ℝ)) / (k.factorial : ℝ) *
        (-t / 2) ^ k * x ^ (m - 2 * k) := by ring
  rw [this, key]
  ring

open OMA.S_arxiv_2311_13071 in
theorem herm_deriv_t (m : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => h (m + 2) s x)
      (-(1 / 2) * (((m : ℝ) + 2) * ((m : ℝ) + 1)) * h m t x) t := by
  unfold h
  have hd : ∀ k ∈ Finset.range (m + 2 + 1), HasDerivAt
      (fun s : ℝ => ((m + 2).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-s / 2) ^ k *
        x ^ (m + 2 - 2 * k))
      (((m + 2).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) *
        ((k : ℝ) * (-t / 2) ^ (k - 1) * (-1 / 2)) * x ^ (m + 2 - 2 * k)) t := by
    intro k _
    have h1 : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_id t).neg.div_const 2)
    have h2 := (h1.pow k)
    have h3 := (h2.const_mul (((m + 2).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ))).mul_const
      (x ^ (m + 2 - 2 * k))
    simpa [mul_assoc] using h3
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.mul_sum]
  have hz : ((m + 2).descFactorial (2 * (m + 1 + 1)) : ℝ) = 0 := by
    have : (m + 2).descFactorial (2 * (m + 1 + 1)) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
    rw [this]; simp
  rw [hz]
  simp only [zero_div, zero_mul, add_zero, Nat.cast_zero, mul_zero]
  apply Finset.sum_congr rfl
  intro j _
  have key : ((m + 2).descFactorial (2 * (j + 1)) : ℝ) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.descFactorial (2 * j) : ℝ) := by
    have e : (m + 2).descFactorial (2 * (j + 1)) = (m + 2) * ((m + 1) * m.descFactorial (2 * j)) := by
      have e1 : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
      rw [e1, show m + 2 = (m + 1) + 1 from rfl, Nat.succ_descFactorial_succ,
        Nat.succ_descFactorial_succ]
    rw [e]; push_cast; ring
  have hexp : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
  rw [key, hexp, Nat.factorial_succ]
  push_cast
  have hf : ((j.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

open OMA.S_arxiv_2311_13071 in
theorem herm_gen (α t x : ℝ) :
    HasSum (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
      (Real.exp (α * x - α ^ 2 * t / 2)) := by
  set a : ℝ := α * x with ha
  set b : ℝ := -(α ^ 2 * t) / 2 with hb
  have hexp : ∀ c : ℝ, HasSum (fun i : ℕ => c ^ i / (i.factorial : ℝ)) (Real.exp c) := by
    intro c
    have := NormedSpace.expSeries_div_hasSum_exp c
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hsumm : ∀ c : ℝ, Summable (fun i : ℕ => ‖c ^ i / (i.factorial : ℝ)‖) := by
    intro c
    have := Real.summable_pow_div_factorial |c|
    refine this.congr (fun i => ?_)
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast]
  have hprod : Summable (fun q : ℕ × ℕ => (a ^ q.1 / (q.1.factorial : ℝ)) *
      (b ^ q.2 / (q.2.factorial : ℝ))) :=
    summable_mul_of_summable_norm (hsumm a) (hsumm b)
  have h1 := (hexp a).mul (hexp b) hprod
  let F : ℕ × ℕ → ℝ := fun q =>
    if 2 * q.2 ≤ q.1 then a ^ (q.1 - 2 * q.2) / ((q.1 - 2 * q.2).factorial : ℝ) *
      (b ^ q.2 / (q.2.factorial : ℝ)) else 0
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 2 * p.2, p.2)
  have hinj : Function.Injective φ := by
    intro p q hpq
    simp only [φ, Prod.mk.injEq] at hpq
    ext
    · omega
    · exact hpq.2
  have hzero : ∀ x, x ∉ Set.range φ → F x = 0 := by
    intro x hx
    have : ¬ (2 * x.2 ≤ x.1) := by
      intro hle
      exact hx ⟨(x.1 - 2 * x.2, x.2), Prod.ext (by simp only [φ]; omega) (by simp [φ])⟩
    simp [F, this]
  have hcomp : F ∘ φ = fun q : ℕ × ℕ => (a ^ q.1 / (q.1.factorial : ℝ)) *
      (b ^ q.2 / (q.2.factorial : ℝ)) := by
    funext q
    simp [F, φ]
  have h2 : HasSum F (Real.exp a * Real.exp b) := by
    rw [← hinj.hasSum_iff hzero, hcomp]; exact h1
  have h3 : ∀ n : ℕ, HasSum (fun k => F (n, k)) (α ^ n / (n.factorial : ℝ) * h n t x) := by
    intro n
    have h4 : HasSum (fun k => F (n, k)) (∑ k ∈ Finset.range (n + 1), F (n, k)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      have : ¬ (2 * k ≤ n) := by simp at hk; omega
      simp [F, this]
    convert h4 using 1
    unfold h
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkn : 2 * k ≤ n
    · simp only [F, if_pos hkn]
      have hN : ((n - 2 * k).factorial : ℝ) * (n.descFactorial (2 * k) : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_mul_descFactorial hkn
      have hD : (n.descFactorial (2 * k) : ℝ) ≠ 0 := by
        have : 0 < n.descFactorial (2 * k) := Nat.descFactorial_pos.2 hkn
        positivity
      have hF : ((n - 2 * k).factorial : ℝ) ≠ 0 := by positivity
      have hK : (k.factorial : ℝ) ≠ 0 := by positivity
      have hpow : α ^ n = α ^ (n - 2 * k) * (α ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have e1 : (α * x) ^ (n - 2 * k) = α ^ (n - 2 * k) * x ^ (n - 2 * k) := mul_pow _ _ _
      have e2 : (-(α ^ 2 * t) / 2) ^ k = (α ^ 2) ^ k * (-t / 2) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [← hN, hpow, ha, hb, e1, e2]
      clear_value a b
      generalize α ^ (n - 2 * k) = P at *
      generalize (α ^ 2) ^ k = Q at *
      generalize x ^ (n - 2 * k) = R at *
      generalize (-t / 2) ^ k = S at *
      generalize ((n - 2 * k).factorial : ℝ) = F0 at *
      generalize (n.descFactorial (2 * k) : ℝ) = D at *
      generalize (k.factorial : ℝ) = K at *
      field_simp
    · have : n.descFactorial (2 * k) = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
      simp [F, hkn, this]
  have h5 := h2.prod_fiberwise h3
  convert h5 using 1
  rw [← Real.exp_add, ha, hb]; congr 1; ring

open OMA.S_arxiv_2311_13071 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_13071.main := by
  refine ⟨herm_gen, ?_, ?_, ?_, ?_⟩
  · intro t x
    constructor
    · simp [h]
    · simp [h, Finset.sum_range_succ, Nat.descFactorial]
  · intro n t x
    rcases n with _ | _ | m
    · simp [h]
    · have e : (fun z => h 1 t z) = fun z => z := by
        funext z; simp [h, Finset.sum_range_succ, Nat.descFactorial]
      have e2 : (fun s => h 1 s x) = fun _ => x := by
        funext s; simp [h, Finset.sum_range_succ, Nat.descFactorial]
      rw [e2, e]
      simp
    · rw [(herm_deriv_t m t x).deriv]
      have e : (fun z => h (m + 2) t z) = fun z => h (m + 2) t z := rfl
      have e2 : (fun y => deriv (fun z => h (m + 2) t z) y) =
          fun y => ((m : ℝ) + 1 + 1) * h (m + 1) t y := by
        funext y
        rw [(herm_deriv_x (m + 1) t y).deriv]; push_cast; ring
      rw [e2]
      have := ((herm_deriv_x m t x).const_mul (((m : ℝ) + 1 + 1))).deriv
      rw [this]
      push_cast
      ring
  · intro n t x hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [(herm_deriv_x m t x).deriv]
    simp
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold h
    apply Finset.sum_eq_zero
    intro k _
    rcases k with _ | k
    · simp
    · simp [pow_succ]
