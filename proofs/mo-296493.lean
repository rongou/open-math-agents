import OMAStatements.S_mo_296493
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_296493 Polynomial

private noncomputable def logPoly (N : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.Ico 1 N, (((-1 : ℚ) ^ (m - 1)) / (m : ℚ)) • X ^ m

private noncomputable def expLogPoly (N : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range N, ((1 : ℚ) / (Nat.factorial k : ℚ)) • (logPoly N) ^ k

private lemma X_dvd_logPoly (N : ℕ) : (X : ℚ[X]) ∣ logPoly N := by
  unfold logPoly
  refine Finset.dvd_sum fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
  rw [smul_eq_C_mul]
  exact dvd_mul_of_dvd_right (dvd_pow_self X (by omega)) _

private lemma geom_sum_neg_X (M : ℕ) :
    (1 + (X : ℚ[X])) * ∑ j ∈ Finset.range M, (-X : ℚ[X]) ^ j = 1 - (-X : ℚ[X]) ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma deriv_logPoly (M : ℕ) :
    Polynomial.derivative (logPoly (M + 1)) = ∑ j ∈ Finset.range M, (-X : ℚ[X]) ^ j := by
  unfold logPoly
  rw [map_sum]
  refine Finset.sum_nbij' (fun m => m - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro m hm
    have h1 := (Finset.mem_Ico.mp hm).1
    omega
  · intro j _
    omega
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [map_smul, Polynomial.derivative_X_pow, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    have hcoeff : ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * (m : ℚ) = (-1 : ℚ) ^ (m - 1) :=
      div_mul_cancel₀ _ hm_ne
    rw [hcoeff]
    have hneg : (-X : ℚ[X]) ^ (m - 1) = C ((-1 : ℚ) ^ (m - 1)) * X ^ (m - 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]
      simp [map_pow]
    exact hneg.symm

private lemma deriv_expLogPoly (M : ℕ) :
    Polynomial.derivative (expLogPoly (M + 1)) =
      (expLogPoly (M + 1) - ((1 : ℚ) / (Nat.factorial M : ℚ)) • (logPoly (M + 1)) ^ M) *
        Polynomial.derivative (logPoly (M + 1)) := by
  unfold expLogPoly
  rw [map_sum]
  conv_rhs => rw [Finset.sum_range_succ, add_sub_cancel_right]
  rw [Finset.sum_mul, Finset.sum_range_succ']
  simp only [pow_zero, map_smul, derivative_one, smul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.derivative_pow, Nat.factorial_succ]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [smul_eq_C_mul, smul_eq_C_mul]
  simp only [Nat.add_sub_cancel]
  have hscalar : C ((1 : ℚ) / ((k + 1) * Nat.factorial k : ℕ)) * C ((k + 1 : ℕ) : ℚ) =
      C ((1 : ℚ) / (Nat.factorial k : ℚ)) := by
    rw [← map_mul]
    congr 1
    push_cast
    field_simp [hk1]
  calc C ((1 : ℚ) / ((k + 1) * Nat.factorial k : ℕ)) *
        (C ((k + 1 : ℕ) : ℚ) * logPoly (M + 1) ^ k * derivative (logPoly (M + 1)))
      = (C ((1 : ℚ) / ((k + 1) * Nat.factorial k : ℕ)) * C ((k + 1 : ℕ) : ℚ)) *
          logPoly (M + 1) ^ k * derivative (logPoly (M + 1)) := by ring
    _ = C ((1 : ℚ) / (Nat.factorial k : ℚ)) * logPoly (M + 1) ^ k * derivative (logPoly (M + 1)) := by
          rw [hscalar]

private lemma X_pow_dvd_of_coeff_zero (N : ℕ) (P : ℚ[X])
    (hP : ∀ j : ℕ, j < N → P.coeff j = 0) : (X : ℚ[X]) ^ N ∣ P := by
  rw [P.as_sum_support_C_mul_X_pow]
  refine Finset.dvd_sum fun k hk => ?_
  have hne : P.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  have hge : N ≤ k := by
    by_contra hlt
    exact hne (hP k (by omega))
  exact dvd_mul_of_dvd_right (pow_dvd_pow X hge) _

private lemma X_pow_dvd_expLogPoly_sub (M : ℕ) :
    (X : ℚ[X]) ^ (M + 1) ∣ expLogPoly (M + 1) - (1 + X) := by
  have hdvd_diff : (X : ℚ[X]) ^ M ∣
      (1 + X) * Polynomial.derivative (expLogPoly (M + 1)) - expLogPoly (M + 1) := by
    rw [deriv_expLogPoly M, mul_comm (1 + X), mul_assoc,
      mul_comm (derivative (logPoly (M + 1))), deriv_logPoly M, geom_sum_neg_X M]
    have halg : (expLogPoly (M + 1) - ((1 : ℚ) / (Nat.factorial M : ℚ)) • logPoly (M + 1) ^ M) *
          (1 - (-X : ℚ[X]) ^ M) - expLogPoly (M + 1) =
        -(expLogPoly (M + 1) * (-X : ℚ[X]) ^ M) -
          (((1 : ℚ) / (Nat.factorial M : ℚ)) • logPoly (M + 1) ^ M) *
            (1 - (-X : ℚ[X]) ^ M) := by ring
    rw [halg]
    have h1 : (X : ℚ[X]) ^ M ∣ (-X : ℚ[X]) ^ M := by
      rw [neg_eq_neg_one_mul, mul_pow]
      exact dvd_mul_left _ _
    have h2 : (X : ℚ[X]) ^ M ∣ ((1 : ℚ) / (Nat.factorial M : ℚ)) • logPoly (M + 1) ^ M := by
      rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_logPoly (M + 1)) M) _
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right h1 _)) (dvd_mul_of_dvd_left h2 _)
  have hcoeff_zero : ∀ j : ℕ, j < M →
      ((1 + X) * Polynomial.derivative (expLogPoly (M + 1)) - expLogPoly (M + 1)).coeff j = 0 := by
    intro j hj
    obtain ⟨r, hr⟩ := hdvd_diff
    rw [hr, Polynomial.coeff_X_pow_mul']
    have hnot : ¬ M ≤ j := by omega
    simp [hnot]
  have hrec : ∀ j : ℕ, j < M →
      ((j + 1 : ℕ) : ℚ) * (expLogPoly (M + 1)).coeff (j + 1) +
        (((j : ℚ) - 1) * (expLogPoly (M + 1)).coeff j) = 0 := by
    intro j hj
    have h0 := hcoeff_zero j hj
    rw [add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_derivative] at h0
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero] at h0
      push_cast at h0 ⊢
      linarith
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h0
      push_cast at h0 ⊢
      linarith
  have hc0 : (expLogPoly (M + 1)).coeff 0 = 1 := by
    unfold expLogPoly
    rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range M,
        (((1 : ℚ) / (Nat.factorial (k + 1) : ℚ)) • logPoly (M + 1) ^ (k + 1)).coeff 0 = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hdvd : (X : ℚ[X]) ∣ logPoly (M + 1) ^ (k + 1) :=
        dvd_trans (X_dvd_logPoly (M + 1)) (dvd_pow_self _ (Nat.succ_ne_zero k))
      obtain ⟨r, hr⟩ := hdvd
      rw [Polynomial.coeff_smul, hr, Polynomial.coeff_X_mul_zero, smul_zero]
    rw [hrest, zero_add]
    simp
  apply X_pow_dvd_of_coeff_zero
  intro j
  induction j with
  | zero =>
    intro _
    simp [hc0]
  | succ k ih =>
    intro hk
    cases k with
    | zero =>
      have h1 := hrec 0 (by omega)
      rw [hc0] at h1
      push_cast at h1
      have hc1 : (expLogPoly (M + 1)).coeff 1 = 1 := by linarith
      simp [hc1, Polynomial.coeff_one]
    | succ m =>
      have hm := ih (by omega)
      have hcm : (expLogPoly (M + 1)).coeff (m + 1) = (if m = 0 then 1 else 0) := by
        cases m with
        | zero =>
          simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
            Polynomial.coeff_X] at hm
          norm_num at hm
          simp only [↓reduceIte]
          linarith
        | succ m' =>
          simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
            Polynomial.coeff_X] at hm
          have hne1 : 1 ≠ m' + 1 + 1 := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hne1] at hm ⊢
          linarith
      have hstep := hrec (m + 1) (by omega)
      have hcm_eq : ((m + 1 : ℕ) : ℚ) - 1 = (m : ℚ) := by push_cast; ring
      have hprod0 : (((m + 1 : ℕ) : ℚ) - 1) * (expLogPoly (M + 1)).coeff (m + 1) = 0 := by
        rw [hcm_eq, hcm]
        split_ifs with h0
        · subst h0; simp
        · simp
      rw [hprod0, add_zero] at hstep
      have hne : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc_next : (expLogPoly (M + 1)).coeff (m + 2) = 0 :=
        (mul_eq_zero.mp hstep).resolve_left hne
      have hne2 : 1 ≠ m + 2 := by omega
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X, hc_next, hne2]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_296493.main := by
  intro A _ _ N u hN hu
  cases N with
  | zero => omega
  | succ M =>
    dsimp only
    have haeval_log : Polynomial.aeval (u - 1) (logPoly (M + 1)) = unipotentLog (M + 1) u := by
      unfold logPoly unipotentLog
      simp [map_sum, map_smul, map_pow]
    have haeval_exp : Polynomial.aeval (u - 1) (expLogPoly (M + 1)) =
        unipotentExp (M + 1) (unipotentLog (M + 1) u) 1 := by
      unfold expLogPoly unipotentExp
      simp [map_sum, map_smul, map_pow, haeval_log]
    have hLN : (unipotentLog (M + 1) u) ^ (M + 1) = 0 := by
      obtain ⟨r, hr⟩ := X_dvd_logPoly (M + 1)
      have hpow : (logPoly (M + 1)) ^ (M + 1) = X ^ (M + 1) * r ^ (M + 1) := by rw [hr, mul_pow]
      rw [← haeval_log, ← map_pow, hpow, map_mul, map_pow, Polynomial.aeval_X, hu, zero_mul]
    have hLge : ∀ m : ℕ, M + 1 ≤ m → (unipotentLog (M + 1) u) ^ m = 0 := by
      intro m hm
      have : m = (M + 1) + (m - (M + 1)) := by omega
      rw [this, pow_add, hLN, zero_mul]
    refine ⟨hLN, ?_, ?_, ?_⟩
    · unfold unipotentExp
      rw [Finset.sum_range_succ']
      simp
    · intro s t
      unfold unipotentExp
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
      have hdouble :
          ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
              ((s ^ i / (Nat.factorial i : ℚ)) * (t ^ j / (Nat.factorial j : ℚ))) •
                (unipotentLog (M + 1) u) ^ (i + j) =
            ∑ k ∈ Finset.range (M + 1),
              (∑ p ∈ Finset.antidiagonal k,
                (s ^ p.1 / (Nat.factorial p.1 : ℚ)) * (t ^ p.2 / (Nat.factorial p.2 : ℚ))) •
                (unipotentLog (M + 1) u) ^ k := by
        have h1 :
            ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
                ((s ^ i / (Nat.factorial i : ℚ)) * (t ^ j / (Nat.factorial j : ℚ))) •
                  (unipotentLog (M + 1) u) ^ (i + j) =
              ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p => p.1 + p.2 < M + 1),
                ((s ^ p.1 / (Nat.factorial p.1 : ℚ)) * (t ^ p.2 / (Nat.factorial p.2 : ℚ))) •
                  (unipotentLog (M + 1) u) ^ (p.1 + p.2) := by
          rw [← Finset.sum_product']
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro p hp hpnot
          simp only [Finset.mem_filter, not_and, not_lt] at hpnot
          have hge : M + 1 ≤ p.1 + p.2 := hpnot hp
          rw [hLge _ hge, smul_zero]
        rw [h1]
        have hfiber :
            ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p => p.1 + p.2 < M + 1)) =
              (Finset.range (M + 1)).biUnion Finset.antidiagonal := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
            Finset.mem_antidiagonal]
          constructor
          · rintro ⟨⟨_, _⟩, hij⟩
            exact ⟨i + j, hij, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            exact ⟨⟨by omega, by omega⟩, hk⟩
        rw [hfiber, Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_smul]
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.mem_antidiagonal.mp hp]
        · intro k₁ _ k₂ _ hne
          change Disjoint (Finset.antidiagonal k₁) (Finset.antidiagonal k₂)
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hne ((Finset.mem_antidiagonal.mp hp1).symm.trans (Finset.mem_antidiagonal.mp hp2))
      rw [hdouble]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        (s ^ i / (Nat.factorial i : ℚ)) * (t ^ j / (Nat.factorial j : ℚ)))]
      rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hchoose := Nat.choose_mul_factorial_mul_factorial hik
      have hcast : ((k.choose i : ℚ) * (Nat.factorial i : ℚ) * (Nat.factorial (k - i) : ℚ)) =
          (Nat.factorial k : ℚ) := by exact_mod_cast hchoose
      have hfi : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfki : (Nat.factorial (k - i) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hch : (k.choose i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
      rw [← hcast]
      field_simp [hfi, hfki, hch]
    · obtain ⟨r, hr⟩ := X_pow_dvd_expLogPoly_sub M
      have hsub : Polynomial.aeval (u - 1) (expLogPoly (M + 1) - (1 + X)) = 0 := by
        rw [hr, map_mul, map_pow, Polynomial.aeval_X, hu, zero_mul]
      rw [map_sub, map_add, map_one, Polynomial.aeval_X, haeval_exp] at hsub
      have h1 : (1 : A) + (u - 1) = u := by abel
      rw [h1] at hsub
      exact sub_eq_zero.mp hsub
