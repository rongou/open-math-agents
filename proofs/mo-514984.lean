import OMAStatements.S_mo_514984
import Mathlib

namespace OMA.S_mo_514984.Sol
open OMA.S_mo_514984

noncomputable def ev : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval ![0, Polynomial.X]

theorem CL (P : MvPolynomial (Fin 2) ℚ) (j : ℕ) :
    P.coeff (Finsupp.single 0 1 + Finsupp.single 1 j) =
      (ev (MvPolynomial.pderiv 0 P)).coeff j := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [MvPolynomial.pderiv_monomial, ev, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, MvPolynomial.coeff_monomial]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_apply]
    have h01 : ((0 : Fin 2) = 1) = False := by simp
    simp only [if_true, h01, if_false, tsub_zero, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    have hs : s = Finsupp.single 0 1 + Finsupp.single 1 j ↔ s 0 = 1 ∧ s 1 = j := by
      constructor
      · rintro rfl; simp
      · rintro ⟨h0, h1⟩
        ext k
        fin_cases k <;> simp [h0, h1]
    rcases (show s 0 = 0 ∨ s 0 = 1 ∨ 2 ≤ s 0 by omega) with h | h | h
    · rw [if_neg (by rw [hs, h]; simp), h]; simp
    · rw [h]
      simp only [Nat.cast_one, mul_one, tsub_self, pow_zero, one_mul, Polynomial.coeff_X_pow]
      by_cases hj : s 1 = j
      · rw [if_pos (hs.2 ⟨h, hj⟩), if_pos hj.symm, mul_one]
      · rw [if_neg (fun e => hj (hs.1 e).2), if_neg (fun e => hj e.symm)]; simp
    · rw [if_neg (by rw [hs]; omega), zero_pow (by omega)]; simp
  | add p q hp hq =>
    rw [MvPolynomial.coeff_add, hp, hq, map_add, map_add, Polynomial.coeff_add]


noncomputable def nn (g : ℕ → ℚ) (m : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * p ^ (r + 1)

noncomputable def nd (g : ℕ → ℚ) (m : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Ico 1 m, Polynomial.C ((r + 1 : ℕ) * g r) * p ^ r

theorem e1 (g : ℕ → ℚ) (m : ℕ) (T : Poly) : ev (nonlinear g m T) = nn g m (ev T) := by
  simp [nonlinear, nn, map_sum, ev, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]

theorem e2 (g : ℕ → ℚ) (m : ℕ) (T : Poly) :
    ev (MvPolynomial.pderiv 0 (nonlinear g m T)) = nd g m (ev T) * ev (MvPolynomial.pderiv 0 T) := by
  simp only [nonlinear, nd, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Derivation.leibniz, MvPolynomial.pderiv_C, Derivation.leibniz_pow]
  simp only [smul_eq_mul, mul_zero, add_zero, nsmul_eq_mul, map_mul, map_pow, map_natCast,
    Nat.add_sub_cancel]
  simp [ev, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  ring

theorem nn_zero (g : ℕ → ℚ) (m : ℕ) : nn g m 0 = 0 := by
  simp [nn]

theorem nd_zero (g : ℕ → ℚ) (m : ℕ) : nd g m 0 = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_Ico] at hr
  rw [zero_pow (by omega), mul_zero]

theorem X_dvd_nd (g : ℕ → ℚ) (m : ℕ) : Polynomial.X ∣ nd g m Polynomial.X := by
  apply Finset.dvd_sum
  intro r hr
  rw [Finset.mem_Ico] at hr
  exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _

theorem nd_sub (g : ℕ → ℚ) (m : ℕ) (a b : Polynomial ℚ) : a - b ∣ nd g m a - nd g m b := by
  simp only [nd, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun r _ => Dvd.dvd.mul_left (sub_dvd_pow_sub_pow a b r) _

theorem powdiff (k s : ℕ) (hs : 2 ≤ s) (a : Polynomial ℚ)
    (ha : Polynomial.X ^ (k + 1) ∣ a - Polynomial.X) :
    Polynomial.X ^ (k + 2) ∣ Polynomial.X ^ s - a ^ s := by
  have hXa : (Polynomial.X : Polynomial ℚ) ∣ a := by
    have : (Polynomial.X : Polynomial ℚ) ∣ a - Polynomial.X :=
      (dvd_pow_self _ (by omega)).trans ha
    simpa using dvd_add this (dvd_refl Polynomial.X)
  obtain ⟨c, rfl⟩ := hXa
  have h1 : Polynomial.X ^ k ∣ c - 1 := by
    have e : Polynomial.X * c - Polynomial.X = Polynomial.X * (c - 1) := by ring
    rw [e, pow_succ'] at ha
    exact (mul_dvd_mul_iff_left Polynomial.X_ne_zero).1 ha
  have h2 : Polynomial.X ^ k ∣ c ^ s - 1 := by
    have := sub_dvd_pow_sub_pow c 1 s
    rw [one_pow] at this
    exact h1.trans this
  have e : (Polynomial.X : Polynomial ℚ) ^ s - (Polynomial.X * c) ^ s =
      -(Polynomial.X ^ s * (c ^ s - 1)) := by ring
  rw [e, dvd_neg, pow_add, mul_comm]
  exact mul_dvd_mul (pow_dvd_pow _ hs) h2

theorem invar (g : ℕ → ℚ) (m : ℕ) (k : ℕ) :
    let F := fun f : Poly => (MvPolynomial.X 0 + nonlinear g m (MvPolynomial.X 0) +
      MvPolynomial.X 1 + nonlinear g m (MvPolynomial.X 1)) - nonlinear g m f
    Polynomial.X ^ (k + 1) ∣ ev (F^[k] 0) - Polynomial.X ∧
    Polynomial.X ^ k ∣ ev (MvPolynomial.pderiv 0 (F^[k] 0)) -
      ∑ j ∈ Finset.range k, (-nd g m Polynomial.X) ^ j := by
  intro F
  have hW : ev (MvPolynomial.X 0 + nonlinear g m (MvPolynomial.X 0) +
      MvPolynomial.X 1 + nonlinear g m (MvPolynomial.X 1)) = Polynomial.X + nn g m Polynomial.X := by
    simp only [map_add, e1]
    simp [ev, nn_zero]
  have hDW : ev (MvPolynomial.pderiv 0 (MvPolynomial.X 0 + nonlinear g m (MvPolynomial.X 0) +
      MvPolynomial.X 1 + nonlinear g m (MvPolynomial.X 1))) = 1 := by
    simp only [map_add, e2, MvPolynomial.pderiv_X]
    simp [ev, nd_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih
    rw [Function.iterate_succ_apply']
    set a := ev (F^[k] 0)
    set b := ev (MvPolynomial.pderiv 0 (F^[k] 0))
    constructor
    · simp only [F, map_sub, hW, e1]
      have e : Polynomial.X + nn g m Polynomial.X - nn g m a - Polynomial.X =
          nn g m Polynomial.X - nn g m a := by ring
      rw [e, nn, nn, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro r hr
      rw [Finset.mem_Ico] at hr
      rw [← mul_sub]
      exact Dvd.dvd.mul_left (powdiff k (r + 1) (by omega) a ha) _
    · simp only [F, map_sub, hDW, e2]
      rw [Finset.sum_range_succ']
      simp only [pow_succ, pow_zero]
      rw [← Finset.sum_mul]
      set S := ∑ j ∈ Finset.range k, (-nd g m Polynomial.X) ^ j
      set q := nd g m Polynomial.X
      have e : 1 - nd g m a * b - (S * -q + 1) = q * (S - b) + (q - nd g m a) * b := by ring
      rw [e]
      apply dvd_add
      · rw [mul_comm (Polynomial.X ^ k)]
        exact mul_dvd_mul (X_dvd_nd g m) (dvd_sub_comm.1 hb)
      · apply Dvd.dvd.mul_right
        have h1 : Polynomial.X ^ (k + 1) ∣ Polynomial.X - a := dvd_sub_comm.1 ha
        exact h1.trans (nd_sub g m _ _)

theorem alpha_one (g : ℕ → ℚ) (m : ℕ) (hm : 1 ≤ m) : alpha g m 1 = reciprocal g (m - 1) := by
  have hm1 : m - 1 + 1 = m := by omega
  rw [alpha, CL, show m - 1 = m - 1 from rfl]
  have h := (invar g m m).2
  rw [Polynomial.X_pow_dvd_iff] at h
  have h2 := h (m - 1) (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero] at h2
  rw [law]
  rw [h2, reciprocal]
  rw [hm1, nd]
  have : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
    ext x; simp; omega
  rw [this]


noncomputable def rho : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)

theorem rho_mono (t : Fin 2 →₀ ℕ) (c : ℚ) :
    rho (MvPolynomial.monomial t c) =
      Polynomial.monomial (t 0 + t 1) (MvPolynomial.monomial t c) := by
  rw [rho, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  have ht : MvPolynomial.monomial t c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ t 0 * MvPolynomial.X 1 ^ t 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul]
    have : (Finsupp.single 0 (t 0) + Finsupp.single 1 (t 1)) = t := by
      ext k; fin_cases k <;> simp
    rw [this]
    simp
  rw [ht, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq]
  simp only [mul_pow, Polynomial.C_mul, Polynomial.C_pow, pow_add]
  ring

theorem CL2 (P : MvPolynomial (Fin 2) ℚ) (s : Fin 2 →₀ ℕ) :
    ((rho P).coeff (s 0 + s 1)).coeff s = P.coeff s := by
  induction P using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [rho_mono, Polynomial.coeff_monomial]
    by_cases h : t 0 + t 1 = s 0 + s 1
    · rw [if_pos h]
    · rw [if_neg h, MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial, if_neg]
      rintro rfl
      exact h rfl
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]

theorem nonlin_e (n : ℕ) (T : Poly) :
    nonlinear (fun r => if r = n + 1 then 1 else 0) (n + 2) T = T ^ (n + 2) := by
  rw [nonlinear, Finset.sum_eq_single (n + 1)]
  · simp
  · intro r _ hr
    simp [hr]
  · intro h
    exact absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h

theorem lawcoeff (n : ℕ) :
    (rho (law (fun r => if r = n + 1 then 1 else 0) (n + 2))).coeff (n + 2) =
      MvPolynomial.X 0 ^ (n + 2) + MvPolynomial.X 1 ^ (n + 2) -
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (n + 2) := by
  set F := fun f : Poly => (MvPolynomial.X 0 + MvPolynomial.X 0 ^ (n + 2) +
      MvPolynomial.X 1 + MvPolynomial.X 1 ^ (n + 2)) - f ^ (n + 2) with hF
  have hlaw : law (fun r => if r = n + 1 then 1 else 0) (n + 2) = F^[n + 2] 0 := by
    rw [law]
    simp only [nonlin_e]
    rfl
  have hW : rho (MvPolynomial.X 0 + MvPolynomial.X 0 ^ (n + 2) +
      MvPolynomial.X 1 + MvPolynomial.X 1 ^ (n + 2) : Poly) =
      Polynomial.X * (Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) + Polynomial.X ^ (n + 1) *
        Polynomial.C (MvPolynomial.X 0 ^ (n + 2) + MvPolynomial.X 1 ^ (n + 2))) := by
    simp only [rho, map_add, map_pow, MvPolynomial.aeval_X, Polynomial.C_add, Polynomial.C_pow]
    ring
  have inv : ∀ k, 1 ≤ k → ∃ E, rho (F^[k] 0) = Polynomial.X *
      (Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) + Polynomial.X ^ (n + 1) * E) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨Polynomial.C (MvPolynomial.X 0 ^ (n + 2) + MvPolynomial.X 1 ^ (n + 2)), ?_⟩
      simp only [Function.iterate_one, hF]
      rw [zero_pow (by omega), sub_zero, hW]
    | succ k hk ih =>
      obtain ⟨E, hE⟩ := ih
      refine ⟨Polynomial.C (MvPolynomial.X 0 ^ (n + 2) + MvPolynomial.X 1 ^ (n + 2)) -
        (Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) +
          Polynomial.X ^ (n + 1) * E) ^ (n + 2), ?_⟩
      rw [Function.iterate_succ_apply', hF]
      simp only
      rw [map_sub, hW, map_pow, hE, mul_pow]
      ring
  obtain ⟨E, hE⟩ := inv (n + 1) (by omega)
  rw [hlaw, Function.iterate_succ_apply', hF]
  simp only
  rw [map_sub, hW, map_pow, hE]
  have e : Polynomial.X * (Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) + Polynomial.X ^ (n + 1) *
        Polynomial.C (MvPolynomial.X 0 ^ (n + 2) + MvPolynomial.X 1 ^ (n + 2))) -
      (Polynomial.X * (Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) +
        Polynomial.X ^ (n + 1) * E)) ^ (n + 2) =
      Polynomial.X * Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) + Polynomial.X ^ (n + 2) *
        (Polynomial.C (MvPolynomial.X 0 ^ (n + 2) + MvPolynomial.X 1 ^ (n + 2)) -
          (Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) + Polynomial.X ^ (n + 1) * E) ^ (n + 2)) := by
    rw [mul_pow]
    ring
  rw [e, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C, if_neg (by omega),
    Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_sub,
    Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero]
  simp

theorem binom (m i : ℕ) (hi : i ≤ m) :
    ((MvPolynomial.X 0 + MvPolynomial.X 1 : Poly) ^ m).coeff
      (Finsupp.single 0 i + Finsupp.single 1 (m - i)) = m.choose i := by
  rw [add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · rw [← map_natCast MvPolynomial.C, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
      if_pos rfl]
    simp
  · intro k _ hk
    rw [← map_natCast MvPolynomial.C, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
      if_neg, mul_zero]
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    exact hk this
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem alpha_e (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n + 1) :
    alpha (fun r => if r = n + 1 then 1 else 0) (n + 2) i = -((n + 2).choose i : ℚ) := by
  rw [alpha]
  set s : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n + 2 - i) with hs
  have hsum : s 0 + s 1 = n + 2 := by simp [hs]; omega
  have := CL2 (law (fun r => if r = n + 1 then 1 else 0) (n + 2)) s
  rw [hsum, lawcoeff] at this
  rw [← this, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_X_pow,
    MvPolynomial.coeff_X_pow, hs, binom _ _ (by omega), if_neg, if_neg]
  · simp
  · intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  · intro h
    have := congrArg (fun f => f 1) h
    simp at this
    omega

end OMA.S_mo_514984.Sol

open OMA.S_mo_514984 OMA.S_mo_514984.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_514984.main := by
  intro m hm b hb hprime
  have hIcc : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by ext x; simp; omega
  constructor
  · intro hall
    by_contra hnp
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have h := hall (fun r => if r = n + 1 then 1 else 0)
    rw [← alpha_one _ _ (by omega), alpha_e n 1 le_rfl (by omega)] at h
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [alpha_e n i (Finset.mem_Ico.1 hi).1 (by have := (Finset.mem_Ico.1 hi).2; omega)])] at h
    have hb' : (∑ i ∈ Finset.Ico 1 (n + 2), (b i : ℚ) * ((n + 2).choose i : ℚ)) =
        (divisor (n + 2) : ℚ) := by
      exact_mod_cast hb
    have hd : (divisor (n + 2) : ℚ) = ((n + 2 : ℕ) : ℚ) := by
      have : ∑ i ∈ Finset.Ico 1 (n + 2), (b i : ℚ) * -((n + 2).choose i : ℚ) =
          -(divisor (n + 2) : ℚ) := by
        rw [← hb', ← Finset.sum_neg_distrib]
        simp [mul_neg]
      rw [this, Nat.choose_one_right] at h
      linarith
    have hd' : divisor (n + 2) = n + 2 := by exact_mod_cast hd
    rw [divisor, hIcc] at hd'
    by_cases hpp : IsPrimePow (n + 2)
    · rw [Choose.gcd_choose_eq_minFac_of_isPrimePow hpp] at hd'
      exact hnp (Nat.prime_def_minFac.2 ⟨by omega, hd'⟩)
    · rw [Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega) hpp] at hd'
      omega
  · intro hp g
    have hb1 : ∀ i ∈ Finset.Ico 1 m, i ≠ 1 → b i = 0 := hprime hp
    have hmem : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    rw [Finset.sum_eq_single 1 (fun i hi hne => by rw [hb1 i hi hne]; simp)
      (fun h => absurd hmem h)] at hb ⊢
    have hdiv : divisor m = m := by
      apply Nat.dvd_antisymm
      · have := Finset.gcd_dvd (s := Finset.Ico 1 m) (f := Nat.choose m) hmem
        simpa [divisor] using this
      · exact Finset.dvd_gcd (fun i hi => hp.dvd_choose_self (by simp at hi; omega)
          (by simp at hi; omega))
    rw [hdiv, Nat.choose_one_right] at hb
    have h1 : b 1 = 1 := by
      have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      exact (mul_eq_right₀ hm0).1 hb
    rw [h1, alpha_one g m (by omega)]
    simp
