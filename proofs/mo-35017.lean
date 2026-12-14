import OMAStatements.S_mo_35017

open Polynomial

namespace Sol35017

open OMA.S_mo_35017

/-- Joachimsthal's discriminant: the line through `x` with direction `v` touches `Q_z = 1` iff it vanishes. -/
noncomputable def J {d : ℕ} (a : Fin d → ℝ) (z : ℝ) (x v : Fin d → ℝ) : ℝ :=
  Q a z v * (1 - Q a z x) + B a z x v ^ 2

/-- `J` does not depend on the base point of the line. -/
theorem J_shift {d : ℕ} (a : Fin d → ℝ) (z τ : ℝ) (x v : Fin d → ℝ) :
    J a z (x + τ • v) v = J a z x v := by
  have hQ : Q a z (x + τ • v) =
      Q a z x + 2 * τ * B a z x v + τ ^ 2 * Q a z v := by
    unfold Q B
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hB : B a z (x + τ • v) v = B a z x v + τ * Q a z v := by
    unfold B Q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold J
  rw [hQ, hB]
  ring

/-- A line tangent to `Q_c = 1` has `J = 0` at every base point. -/
theorem J_of_tangent {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (x₀ v : Fin d → ℝ)
    (h : TangentTo a c x₀ v) (t : ℝ) : J a c (x₀ + t • v) v = 0 := by
  obtain ⟨τ, hQ, hB⟩ := h
  calc
    J a c (x₀ + t • v) v = J a c x₀ v := J_shift a c t x₀ v
    _ = J a c (x₀ + τ • v) v := (J_shift a c τ x₀ v).symm
    _ = 0 := by simp [J, hQ, hB]

namespace CodexW81069

theorem weighted {d : ℕ} (w x v : Fin d → ℝ) :
    (∑ i, v i ^ 2 * w i) * (∑ i, x i ^ 2 * w i) -
      (∑ i, x i * v i * w i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        (x i * v j - x j * v i) ^ 2 * w i * w j := by
  have h (i j : Fin d) :
      (x i * v j - x j * v i) ^ 2 * w i * w j =
        (x i ^ 2 * w i) * (v j ^ 2 * w j) +
        (v i ^ 2 * w i) * (x j ^ 2 * w j) -
        (2 * (x i * v i * w i)) * (x j * v j * w j) := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [← Finset.mul_sum]
  ring

end CodexW81069

/-- `A(z) J(z)` written as a polynomial expression in `z` (Lagrange's identity). -/
theorem AJ_expand {d : ℕ} (a : Fin d → ℝ) (z : ℝ) (x v : Fin d → ℝ) (hz : ∀ i, a i ≠ z) :
    (∏ i, (a i - z)) * J a z x v =
      ∑ i, v i ^ 2 * ∏ j ∈ Finset.univ.erase i, (a j - z) -
        (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          (x i * v j - x j * v i) ^ 2 * ∏ k ∈ (Finset.univ.erase i).erase j, (a k - z) := by
  classical
  let w : Fin d → ℝ := fun i => (a i - z)⁻¹
  let A : ℝ := ∏ i, (a i - z)
  have hn (i : Fin d) : a i - z ≠ 0 := sub_ne_zero.mpr (hz i)
  have hsingle (i : Fin d) :
      A * w i = ∏ j ∈ Finset.univ.erase i, (a j - z) := by
    change A / (a i - z) = _
    apply (div_eq_iff (hn i)).2
    exact (Finset.prod_erase_mul Finset.univ (fun j => a j - z)
      (Finset.mem_univ i)).symm
  have hdouble (i j : Fin d) (hj : j ∈ Finset.univ.erase i) :
      A * w i * w j = ∏ k ∈ (Finset.univ.erase i).erase j, (a k - z) := by
    rw [hsingle]
    change (∏ k ∈ Finset.univ.erase i, (a k - z)) / (a j - z) = _
    apply (div_eq_iff (hn j)).2
    exact (Finset.prod_erase_mul (Finset.univ.erase i) (fun k => a k - z) hj).symm
  have hq : A * Q a z v = ∑ i, v i ^ 2 * ∏ j ∈ Finset.univ.erase i, (a j - z) := by
    unfold Q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      A * (v i ^ 2 / (a i - z)) = v i ^ 2 * (A * w i) := by
        dsimp [w]
        rw [div_eq_mul_inv]
        ring
      _ = _ := by rw [hsingle]
  have hj : J a z x v = Q a z v - (1 / 2 : ℝ) *
      ∑ i, ∑ j, (x i * v j - x j * v i) ^ 2 * w i * w j := by
    have h := CodexW81069.weighted w x v
    change Q a z v * (1 - Q a z x) + B a z x v ^ 2 = _
    simp only [Q, B, div_eq_mul_inv] at *
    dsimp [w] at h ⊢
    linarith
  have hs : A * (∑ i, ∑ j, (x i * v j - x j * v i) ^ 2 * w i * w j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        (x i * v j - x j * v i) ^ 2 * ∏ k ∈ (Finset.univ.erase i).erase j, (a k - z) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_erase Finset.univ (a := i) (by simp)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    calc
      A * ((x i * v j - x j * v i) ^ 2 * w i * w j) =
          (x i * v j - x j * v i) ^ 2 * (A * w i * w j) := by ring
      _ = _ := by rw [hdouble i j hj]
  change A * J a z x v = _
  rw [hj, mul_sub, hq]
  rw [show A * ((1 / 2 : ℝ) *
      ∑ i, ∑ j, (x i * v j - x j * v i) ^ 2 * w i * w j) =
      (1 / 2 : ℝ) * (A *
      ∑ i, ∑ j, (x i * v j - x j * v i) ^ 2 * w i * w j) by ring, hs]

/-- The Chasles polynomial. -/
noncomputable def chasPoly {d : ℕ} (a : Fin d → ℝ) (x v : Fin d → ℝ) : ℝ[X] :=
  ∑ i, C (v i ^ 2) * ∏ j ∈ Finset.univ.erase i, (C (a j) - X) -
    C (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
      C ((x i * v j - x j * v i) ^ 2) * ∏ k ∈ (Finset.univ.erase i).erase j, (C (a k) - X)

/-- Evaluating the Chasles polynomial. -/
theorem eval_chasPoly {d : ℕ} (a : Fin d → ℝ) (x v : Fin d → ℝ) (z : ℝ) :
    (chasPoly a x v).eval z =
      ∑ i, v i ^ 2 * ∏ j ∈ Finset.univ.erase i, (a j - z) -
        (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          (x i * v j - x j * v i) ^ 2 * ∏ k ∈ (Finset.univ.erase i).erase j, (a k - z) := by
  simp only [chasPoly, eval_sub, eval_mul, eval_C, eval_finset_sum, eval_prod, eval_X]

namespace CodexW62218

theorem linear_degree (c : ℝ) : (C c - X : ℝ[X]).natDegree ≤ 1 := by
  exact (natDegree_sub_le _ _).trans (by simp)

theorem prod_degree {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ i ∈ s, (C (a i) - X)).natDegree ≤ s.card := by
  refine (natDegree_prod_le s (fun i => C (a i) - X)).trans ?_
  have h : (∑ i ∈ s, (C (a i) - X).natDegree) ≤ ∑ _i ∈ s, (1 : ℕ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact CodexW62218.linear_degree (a i)
  simpa using h


theorem prod_coeff {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ i ∈ s, (C (a i) - X)).coeff s.card = (-1 : ℝ) ^ s.card := by
  simpa using coeff_prod_of_natDegree_le s (fun i => C (a i) - X) 1
    (fun i _ => CodexW62218.linear_degree (a i))

end CodexW62218

/-- The leading terms cancel: `chasPoly - |v|² ∏ (α_k - X)` has degree at most `d - 2`. -/
theorem chas_natDegree {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ)
    (x v : Fin d → ℝ) :
    (chasPoly a x v - C (∑ i, v i ^ 2) * ∏ k, (C (α k) - X)).natDegree ≤ d - 2 := by
  classical
  have hc (i : Fin d) : (Finset.univ.erase i).card = d - 1 := by simp
  have hcc (i j : Fin d) (hj : j ∈ Finset.univ.erase i) :
      ((Finset.univ.erase i).erase j).card = d - 2 := by
    rw [Finset.card_erase_of_mem hj, hc]
    omega
  have hp (i : Fin d) :
      (∏ j ∈ Finset.univ.erase i, (C (a j) - X)).natDegree ≤ d - 1 := by
    simpa only [hc] using CodexW62218.prod_degree (Finset.univ.erase i) a
  have hq : (∏ k, (C (α k) - X)).natDegree ≤ d - 1 := by
    simpa using CodexW62218.prod_degree Finset.univ α
  have hs : (∑ i, C (v i ^ 2) *
      ∏ j ∈ Finset.univ.erase i, (C (a j) - X)).natDegree ≤ d - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (hp i)
  have ht : (C (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
      C ((x i * v j - x j * v i) ^ 2) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (C (a k) - X)).natDegree ≤ d - 2 := by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    simpa only [hcc i j hj] using
      CodexW62218.prod_degree ((Finset.univ.erase i).erase j) a
  have hb : (chasPoly a x v - C (∑ i, v i ^ 2) *
      ∏ k, (C (α k) - X)).natDegree ≤ d - 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · unfold chasPoly
      apply (natDegree_sub_le _ _).trans
      exact max_le hs (ht.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans hq
  have hpc (i : Fin d) :
      (∏ j ∈ Finset.univ.erase i, (C (a j) - X)).coeff (d - 1) =
        (-1 : ℝ) ^ (d - 1) := by
    simpa only [hc] using CodexW62218.prod_coeff (Finset.univ.erase i) a
  have hqc : (∏ k, (C (α k) - X)).coeff (d - 1) =
      (-1 : ℝ) ^ (d - 1) := by
    simpa using CodexW62218.prod_coeff Finset.univ α
  have htc : (C (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
      C ((x i * v j - x j * v i) ^ 2) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (C (a k) - X)).coeff (d - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (ht.trans_lt (by omega))
  have hz : (chasPoly a x v - C (∑ i, v i ^ 2) *
      ∏ k, (C (α k) - X)).coeff (d - 1) = 0 := by
    simp only [chasPoly, coeff_sub, htc, sub_zero, finsetSum_coeff, coeff_C_mul, hpc, hqc]
    rw [← Finset.sum_mul]
    exact sub_self _
  have hh := natDegree_le_pred hb hz
  simpa only [Nat.sub_sub] using hh

/-- Chasles: a line tangent to the `d - 1` caustics has `A(z) J(z) = |v|² ∏ (α_k - z)`. -/
theorem chasles {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ)
    (hα : Function.Injective α) (hαa : ∀ k i, α k ≠ a i) (x v : Fin d → ℝ)
    (hJ : ∀ k, J a (α k) x v = 0) (z : ℝ) (hz : ∀ i, a i ≠ z) :
    (∏ i, (a i - z)) * J a z x v = (∑ i, v i ^ 2) * ∏ k, (α k - z) := by
  classical
  let T := chasPoly a x v - C (∑ i, v i ^ 2) * ∏ k, (C (α k) - X)
  have hT : T = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero T hα
    · intro k
      have hprod : (∏ j, (α j - α k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (α k))
      have hroot : (chasPoly a x v).eval (α k) = 0 := by
        rw [eval_chasPoly, ← AJ_expand a (α k) x v (fun i => (hαa k i).symm),
          hJ k, mul_zero]
      simp only [T, eval_sub, eval_mul, eval_C, eval_prod, eval_X, hroot,
        hprod, mul_zero, sub_zero]
    · have hdeg := chas_natDegree hd a α x v
      change T.natDegree ≤ d - 2 at hdeg
      rw [Fintype.card_fin]
      omega
  have heval := congrArg (fun p : ℝ[X] => p.eval z) hT
  have heq : (chasPoly a x v).eval z = (∑ i, v i ^ 2) * ∏ k, (α k - z) := by
    simpa only [T, eval_sub, eval_mul, eval_C, eval_prod, eval_X, eval_zero,
      sub_eq_zero] using heval
  rw [AJ_expand a z x v hz, ← eval_chasPoly]
  exact heq

namespace CodexW45275

theorem prod_degree {ι : Type*} [DecidableEq ι] (t : Finset ι) (b : ι → ℝ) :
    (∏ i ∈ t, (C (b i) - X)).natDegree ≤ t.card := by
  apply (natDegree_prod_le t (fun i => C (b i) - X)).trans
  calc
    (∑ i ∈ t, (C (b i) - X).natDegree) ≤ ∑ i ∈ t, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (natDegree_sub_le (C (b i)) (X : ℝ[X])).trans
      simp
    _ = t.card := by simp

theorem prod_coeff {ι : Type*} [DecidableEq ι] (t : Finset ι) (b : ι → ℝ) :
    (∏ i ∈ t, (C (b i) - X)).coeff t.card = (-1 : ℝ) ^ t.card := by
  have h := coeff_prod_of_natDegree_le t (fun i => C (b i) - X) 1
    (fun i hi => (natDegree_sub_le _ _).trans (by simp))
  simpa using h

theorem eval_sum {d : ℕ} (a c : Fin d → ℝ) (z : ℝ)
    (hz : ∀ i, a i ≠ z) :
    (∑ i, C (c i) * ∏ j ∈ Finset.univ.erase i, (C (a j) - X)).eval z =
      (∏ i, (a i - z)) * ∑ i, c i / (a i - z) := by
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hp := Finset.mul_prod_erase Finset.univ (fun j => a j - z) (Finset.mem_univ i)
  rw [← hp]
  have hn : a i - z ≠ 0 := sub_ne_zero.mpr (hz i)
  field_simp

end CodexW45275

/-- The `λ`-derivative of `Q_λ(x)` at an elliptic coordinate. -/
theorem dQ_root {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℝ) (x : Fin d → ℝ) (μ : Fin d → ℝ)
    (hμ : Function.Injective μ) (hμa : ∀ s i, μ s ≠ a i) (hQ : ∀ s, Q a (μ s) x = 1)
    (s : Fin d) :
    (∏ i, (a i - μ s)) * ∑ i, x i ^ 2 / (a i - μ s) ^ 2 =
      ∏ r ∈ Finset.univ.erase s, (μ r - μ s) := by
  classical
  let c : Fin d → ℝ := fun i => x i ^ 2 / (a i - μ s)
  let p : ℝ[X] := ∑ i, C (c i) * ∏ j ∈ Finset.univ.erase i, (C (a j) - X)
  let q : ℝ[X] := ∏ r ∈ Finset.univ.erase s, (C (μ r) - X)
  have hc : ∑ i, c i = 1 := hQ s
  have hcard (i : Fin d) : (Finset.univ.erase i).card = d - 1 := by simp
  have hpdeg : p.natDegree ≤ d - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans ((CodexW45275.prod_degree _ _).trans_eq (hcard i))
  have hqdeg : q.natDegree ≤ d - 1 :=
    (CodexW45275.prod_degree _ _).trans_eq (hcard s)
  have hpc : p.coeff (d - 1) = (-1 : ℝ) ^ (d - 1) := by
    change (∑ i, C (c i) * ∏ j ∈ Finset.univ.erase i, (C (a j) - X)).coeff _ = _
    simp only [finsetSum_coeff, coeff_C_mul]
    have he (i : Fin d) : (∏ j ∈ Finset.univ.erase i, (C (a j) - X)).coeff (d - 1) =
        (-1 : ℝ) ^ (d - 1) := by
      simpa only [hcard] using CodexW45275.prod_coeff (Finset.univ.erase i) a
    simp_rw [he]
    rw [← Finset.sum_mul, hc, one_mul]
  have hqc : q.coeff (d - 1) = (-1 : ℝ) ^ (d - 1) := by
    simpa only [q, hcard] using CodexW45275.prod_coeff (Finset.univ.erase s) μ
  have hdeg : (p - q).natDegree ≤ d - 2 := by
    have hle : (p - q).natDegree ≤ d - 1 :=
      (natDegree_sub_le _ _).trans (max_le hpdeg hqdeg)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he : n = d - 1
    · rw [he, coeff_sub, hpc, hqc, sub_self]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have heval (r : Fin d) (hr : r ≠ s) : (p - q).eval (μ r) = 0 := by
    have hne : μ s - μ r ≠ 0 := sub_ne_zero.mpr (fun h => hr (hμ h).symm)
    have hz (i : Fin d) : a i ≠ μ r := (hμa r i).symm
    have hs (i : Fin d) : a i - μ s ≠ 0 := sub_ne_zero.mpr (hμa s i).symm
    have hh : (μ s - μ r) * (∑ i, c i / (a i - μ r)) = 0 := by
      calc
        _ = ∑ i, (x i ^ 2 / (a i - μ s) - x i ^ 2 / (a i - μ r)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [c]
          have hri : a i - μ r ≠ 0 := sub_ne_zero.mpr (hz i)
          field_simp [hs i, hri]
          <;> ring
        _ = Q a (μ s) x - Q a (μ r) x := by rw [Finset.sum_sub_distrib]; rfl
        _ = 0 := by rw [hQ s, hQ r, sub_self]
    have hsum : ∑ i, c i / (a i - μ r) = 0 := (mul_eq_zero.mp hh).resolve_left hne
    have hqe : q.eval (μ r) = 0 := by
      simp only [q, eval_prod, eval_sub, eval_C, eval_X]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
      simp
    rw [eval_sub, hqe, sub_zero]
    change (∑ i, C (c i) * ∏ j ∈ Finset.univ.erase i, (C (a j) - X)).eval (μ r) = 0
    rw [CodexW45275.eval_sum a c (μ r) hz, hsum, mul_zero]
  have hpq : p - q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p - q)
      ((Finset.univ.erase s).image μ)
    · intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      exact heval r (Finset.mem_erase.mp hr).1
    · rw [Finset.card_image_of_injective _ hμ, hcard]
      omega
  have hev := congrArg (fun f : ℝ[X] => f.eval (μ s)) (sub_eq_zero.mp hpq)
  change (∑ i, C (c i) * ∏ j ∈ Finset.univ.erase i, (C (a j) - X)).eval (μ s) = q.eval (μ s) at hev
  rw [CodexW45275.eval_sum a c (μ s) (fun i => (hμa s i).symm)] at hev
  simp only [q, eval_prod, eval_sub, eval_C, eval_X] at hev
  convert hev using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [c]
  simp only [div_div, pow_two]

/-- Implicit differentiation of `Q_{λ(t)}(x₀ + t v) = 1`. -/
theorem implicit_diff {d : ℕ} (a : Fin d → ℝ) (x₀ v : Fin d → ℝ) (l : ℝ → ℝ) (t₀ : ℝ)
    (hroot : ∀ᶠ t in nhds t₀, Q a (l t) (x₀ + t • v) = 1) (hl : DifferentiableAt ℝ l t₀)
    (hla : ∀ i, l t₀ ≠ a i) :
    deriv l t₀ * ∑ i, (x₀ + t₀ • v) i ^ 2 / (a i - l t₀) ^ 2 +
      2 * B a (l t₀) (x₀ + t₀ • v) v = 0 := by
  have ht (i : Fin d) :
      HasDerivAt (fun t : ℝ => (x₀ i + t * v i) ^ 2 / (a i - l t))
        (deriv l t₀ * ((x₀ i + t₀ * v i) ^ 2 / (a i - l t₀) ^ 2) +
          2 * ((x₀ i + t₀ * v i) * v i / (a i - l t₀))) t₀ := by
    have hn : HasDerivAt (fun t : ℝ => (x₀ i + t * v i) ^ 2)
        (2 * (x₀ i + t₀ * v i) * v i) t₀ := by
      simpa using! (((hasDerivAt_id t₀).mul_const (v i)).const_add (x₀ i)).fun_pow 2
    have hne : a i - l t₀ ≠ 0 := sub_ne_zero.mpr (hla i).symm
    have hc :
        deriv l t₀ * ((x₀ i + t₀ * v i) ^ 2 / (a i - l t₀) ^ 2) +
          2 * ((x₀ i + t₀ * v i) * v i / (a i - l t₀)) =
        ((2 * (x₀ i + t₀ * v i) * v i) * (a i - l t₀) -
          (x₀ i + t₀ * v i) ^ 2 * (-deriv l t₀)) / (a i - l t₀) ^ 2 := by
      field_simp
      ring
    rw [hc]
    exact hn.fun_div (hl.hasDerivAt.const_sub (a i)) hne
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ht i)
  have hz : HasDerivAt (fun t => Q a (l t) (x₀ + t • v)) 0 t₀ :=
    (hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq hroot
  have he := hs.unique (by
    simpa only [Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hz)
  simpa only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] using he

/-- Lagrange's identity for divided differences of powers. -/
theorem lagrange_sum {d : ℕ} (hd : 1 ≤ d) (μ : Fin d → ℝ) (hμ : Function.Injective μ) (j : ℕ)
    (hj : j + 1 ≤ d) :
    ∑ s, μ s ^ j / ∏ r ∈ Finset.univ.erase s, (μ r - μ s) =
      if j + 1 = d then (-1 : ℝ) ^ (d - 1) else 0 := by
  classical
  have hdeg : (X ^ j : ℝ[X]).degree < (Finset.univ : Finset (Fin d)).card := by
    rw [degree_X_pow]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show j < d by omega)
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := μ)
    (P := (X ^ j : ℝ[X])) hμ.injOn hdeg
  have hsum : (∑ s, μ s ^ j / ∏ r ∈ Finset.univ.erase s, (μ s - μ r)) =
      if j + 1 = d then (1 : ℝ) else 0 := by
    simpa [Polynomial.coeff_X_pow, show d - 1 = j ↔ j + 1 = d by omega,
      show j = d - 1 ↔ j + 1 = d by omega] using h.symm
  have hp (s : Fin d) :
      (∏ r ∈ Finset.univ.erase s, (μ r - μ s)) =
        (-1 : ℝ) ^ (d - 1) * ∏ r ∈ Finset.univ.erase s, (μ s - μ r) := by
    calc
      _ = ∏ r ∈ Finset.univ.erase s, (-1 : ℝ) * (μ s - μ r) := by
        apply Finset.prod_congr rfl
        intro r hr
        ring
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, Fintype.card_fin]
  calc
    _ = (-1 : ℝ) ^ (d - 1) *
        ∑ s, μ s ^ j / ∏ r ∈ Finset.univ.erase s, (μ s - μ r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [hp]
      simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, inv_neg, inv_one]
      ring
    _ = _ := by rw [hsum]; split_ifs <;> simp


end Sol35017

namespace CodexW22022

theorem signs (u w n p : ℝ) (hn : 0 < n) (hp : p ≠ 0) (hw : w ≠ 0)
    (h : (u * w) ^ 2 = 4 * n * p) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      u / (e * Real.sqrt p) = 2 * Real.sqrt n / w := by
  have hp0 : 0 ≤ p := by
    have hh : 0 ≤ (4 * n) * p := by rw [← h]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_right hh (by positivity)
  have hpp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  have hsp : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpp)
  have hs : (u * w) ^ 2 = (2 * Real.sqrt n * Real.sqrt p) ^ 2 := by
    rw [h, mul_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hp0]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with hs | hs
  · refine ⟨1, Or.inl rfl, ?_⟩
    simp only [one_mul]
    apply (div_eq_div_iff hsp hw).2
    nlinarith [hs]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    apply (div_eq_div_iff (mul_ne_zero (by norm_num) hsp) hw).2
    nlinarith [hs]

end CodexW22022

theorem Sol35017.forward_core : ∀ (d : ℕ), 2 ≤ d → ∀ (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ),
    Function.Injective a → Function.Injective α → (∀ k i, α k ≠ a i) →
    ∀ (x₀ v : Fin d → ℝ), v ≠ 0 → ∀ (lam : Fin d → ℝ → ℝ) (t₀ : ℝ),
      (∀ k, Sol35017.J a (α k) (x₀ + t₀ • v) v = 0) →
      (∀ᶠ t in nhds t₀, ∀ s, OMA.S_mo_35017.Q a (lam s t) (x₀ + t • v) = 1) →
      Function.Injective (fun s => lam s t₀) → (∀ s i, lam s t₀ ≠ a i) →
      (∀ s, DifferentiableAt ℝ (lam s) t₀) → (∀ s, OMA.S_mo_35017.P a α (lam s t₀) ≠ 0) →
      ∃ ε : Fin d → ℝ, (∀ s, ε s = 1 ∨ ε s = -1) ∧
        OMA.S_mo_35017.JacobiSystem a α lam ε t₀ (Real.sqrt (∑ i, v i ^ 2)) := by
  classical
  intro d hd a α ha hα hαa x₀ v hv lam t₀ hJ hroot hinj hla hdiff hP
  unfold OMA.S_mo_35017.JacobiSystem
  let x := x₀ + t₀ • v
  let μ : Fin d → ℝ := fun s => lam s t₀
  let w : Fin d → ℝ := fun s => ∏ r ∈ Finset.univ.erase s, (μ r - μ s)
  let n : ℝ := ∑ i, v i ^ 2
  have hn : 0 < n := by
    have hvv : ∃ i, v i ≠ 0 := by
      by_contra hh
      push Not at hh
      apply hv
      funext i
      exact hh i
    obtain ⟨i, hi⟩ := hvv
    exact Finset.sum_pos' (fun j _ => sq_nonneg (v j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hQ : ∀ s, OMA.S_mo_35017.Q a (μ s) x = 1 := hroot.self_of_nhds
  have hw : ∀ s, w s ≠ 0 := by
    intro s
    apply Finset.prod_ne_zero_iff.2
    intro r hr
    exact sub_ne_zero.mpr (fun hh => (Finset.mem_erase.1 hr).1 (hinj hh))
  have hsquare : ∀ s, (deriv (lam s) t₀ * w s) ^ 2 =
      4 * n * OMA.S_mo_35017.P a α (μ s) := by
    intro s
    have ht := Sol35017.implicit_diff a x₀ v (lam s) t₀
      (hroot.mono (fun t ht => ht s)) (hdiff s) (hla s)
    have hdq := Sol35017.dQ_root hd a x μ hinj hla hQ s
    have hc := Sol35017.chasles hd a α hα hαa x v
      hJ
      (μ s) (fun i => (hla s i).symm)
    have hj : Sol35017.J a (μ s) x v = OMA.S_mo_35017.B a (μ s) x v ^ 2 := by
      simp [Sol35017.J, hQ s]
    rw [hj] at hc
    have hm : deriv (lam s) t₀ * w s =
        -2 * (∏ i, (a i - μ s)) * OMA.S_mo_35017.B a (μ s) x v := by
      change deriv (lam s) t₀ * (∏ r ∈ Finset.univ.erase s, (μ r - μ s)) = _
      rw [← hdq]
      have ht' : deriv (lam s) t₀ *
          (∑ i, x i ^ 2 / (a i - μ s) ^ 2) =
          -2 * OMA.S_mo_35017.B a (μ s) x v := by
        change deriv (lam s) t₀ *
          (∑ i, x i ^ 2 / (a i - μ s) ^ 2) +
          2 * OMA.S_mo_35017.B a (μ s) x v = 0 at ht
        linarith
      calc
        _ = (∏ i, (a i - μ s)) * (deriv (lam s) t₀ *
            (∑ i, x i ^ 2 / (a i - μ s) ^ 2)) := by ring
        _ = _ := by rw [ht']; ring
    calc
      _ = 4 * (∏ i, (a i - μ s)) *
          ((∏ i, (a i - μ s)) * OMA.S_mo_35017.B a (μ s) x v ^ 2) := by
        rw [hm]
        ring
      _ = _ := by rw [hc]; dsimp [n, OMA.S_mo_35017.P]; ring
  have hex : ∀ s, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      deriv (lam s) t₀ / (e * Real.sqrt (OMA.S_mo_35017.P a α (μ s))) =
        2 * Real.sqrt n / w s := by
    intro s
    exact CodexW22022.signs _ _ _ _ hn (hP s) (hw s) (hsquare s)
  choose e he hratio using hex
  let q : ℝ := (-1 : ℝ) ^ (d - 1)
  have hq : q = 1 ∨ q = -1 := neg_one_pow_eq_or ℝ (d - 1)
  have hqq : q * q = 1 := by rcases hq with hq | hq <;> rw [hq] <;> norm_num
  refine ⟨fun s => q * e s, ?_, ?_, ?_⟩
  · intro s
    rcases hq with hq | hq <;> rcases he s with hs | hs <;>
      simp [hq, hs]
  · intro j hj
    have hsum : (∑ s, μ s ^ j / w s) = 0 := by
      simpa [w, show ¬j + 1 = d by omega] using
        Sol35017.lagrange_sum (by omega) μ hinj j (by omega)
    calc
      _ = q * (2 * Real.sqrt n) * ∑ s, μ s ^ j / w s := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        have hr := hratio s
        rcases hq with hq | hq
        · simp only [hq, one_mul]
          change μ s ^ j * deriv (lam s) t₀ /
            (e s * Real.sqrt (OMA.S_mo_35017.P a α (μ s))) = _
          rw [mul_div_assoc, hr]
          ring
        · simp only [hq, neg_mul, one_mul, div_neg]
          change -(μ s ^ j * deriv (lam s) t₀ /
            (e s * Real.sqrt (OMA.S_mo_35017.P a α (μ s)))) = _
          rw [mul_div_assoc, hr]
          ring
      _ = 0 := by rw [hsum]; ring
  · have hsum : (∑ s, μ s ^ (d - 1) / w s) = q := by
      simpa [w, q, show d - 1 + 1 = d by omega] using
        Sol35017.lagrange_sum (by omega) μ hinj (d - 1) (by omega)
    calc
      _ = q * (2 * Real.sqrt n) * ∑ s, μ s ^ (d - 1) / w s := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        have hr := hratio s
        rcases hq with hq | hq
        · simp only [hq, one_mul]
          change μ s ^ (d - 1) * deriv (lam s) t₀ /
            (e s * Real.sqrt (OMA.S_mo_35017.P a α (μ s))) = _
          rw [mul_div_assoc, hr]
          ring
        · simp only [hq, neg_mul, one_mul, div_neg]
          change -(μ s ^ (d - 1) * deriv (lam s) t₀ /
            (e s * Real.sqrt (OMA.S_mo_35017.P a α (μ s)))) = _
          rw [mul_div_assoc, hr]
          ring
      _ = 2 * Real.sqrt (∑ i, v i ^ 2) := by
        rw [hsum]
        change q * (2 * Real.sqrt n) * q = 2 * Real.sqrt n
        calc
          _ = (q * q) * (2 * Real.sqrt n) := by ring
          _ = _ := by rw [hqq]; ring

namespace Sol35017

open OMA.S_mo_35017

/-- Touching (at a point or at infinity) makes Joachimsthal's discriminant vanish along the line. -/
theorem J_of_touches {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (x₀ v : Fin d → ℝ)
    (h : Touches a c x₀ v) (t : ℝ) : J a c (x₀ + t • v) v = 0 := by
  rcases h with h | ⟨hQ, hB⟩
  · exact J_of_tangent a c x₀ v h t
  · rw [J_shift]
    simp [J, hQ, hB]

/-- The forward direction. -/
theorem forward : JacobiForward := by
  unfold JacobiForward
  intro d hd a α ha hα hαa x₀ v hv htouch lam t₀ hroot hinj hla hdiff hP
  exact forward_core d hd a α ha hα hαa x₀ v hv lam t₀
    (fun k => J_of_touches a (α k) x₀ v (htouch k) t₀)
    hroot hinj hla hdiff hP

/-- Solving the Vandermonde system of the Jacobi equations. -/
theorem vandermonde_solve {d : ℕ} (hd : 1 ≤ d) (μ : Fin d → ℝ) (hμ : Function.Injective μ)
    (w : Fin d → ℝ) (c : ℝ) (h0 : ∀ j : ℕ, j + 2 ≤ d → ∑ s, μ s ^ j * w s = 0)
    (h1 : ∑ s, μ s ^ (d - 1) * w s = c) (s : Fin d) :
    w s * ∏ r ∈ Finset.univ.erase s, (μ s - μ r) = c := by
  classical
  let L : ℝ[X] := ∏ r ∈ Finset.univ.erase s, (X - C (μ r))
  have hm : L.Monic := monic_prod_of_monic _ _ (fun r _ => monic_X_sub_C (μ r))
  have hdeg : L.natDegree = d - 1 := by
    dsimp [L]
    rw [natDegree_prod_of_monic _ _ (fun r _ => monic_X_sub_C (μ r))]
    simp
  have hc : L.coeff (d - 1) = 1 := by
    rw [← hdeg]
    exact hm.coeff_natDegree
  have he (r : Fin d) : L.eval (μ r) =
      ∏ k ∈ Finset.univ.erase s, (μ r - μ k) := by
    simp only [L, eval_prod, eval_sub, eval_X, eval_C]
  have hz (r : Fin d) (hr : r ≠ s) : L.eval (μ r) = 0 := by
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
      (sub_self (μ r))
  have hsum : (∑ r, L.eval (μ r) * w r) = c := by
    calc
      _ = ∑ j ∈ Finset.range d, L.coeff j * (∑ r, μ r ^ j * w r) := by
        simp_rw [eval_eq_sum_range' (show L.natDegree < d by omega), Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = L.coeff (d - 1) * (∑ r, μ r ^ (d - 1) * w r) := by
        apply Finset.sum_eq_single (d - 1)
        · intro j hj hjn
          rw [h0 j (by have := Finset.mem_range.mp hj; omega), mul_zero]
        · intro hn
          exact False.elim (hn (Finset.mem_range.mpr (by omega)))
      _ = c := by rw [hc, h1, one_mul]
  have hs : (∑ r, L.eval (μ r) * w r) = L.eval (μ s) * w s := by
    apply Finset.sum_eq_single s
    · intro r hr hrs
      rw [hz r hrs, zero_mul]
    · simp
  rw [hs, he] at hsum
  simpa only [mul_comm] using hsum

/-- Implicit differentiation of `Q_{λ(t)}(x(t)) = 1` along a curve. -/
theorem implicit_diff_curve {d : ℕ} (a : Fin d → ℝ) (x : ℝ → Fin d → ℝ) (l : ℝ → ℝ) (t : ℝ)
    (hroot : ∀ᶠ t' in nhds t, Q a (l t') (x t') = 1) (hl : DifferentiableAt ℝ l t)
    (hx : DifferentiableAt ℝ x t) (hla : ∀ i, l t ≠ a i) :
    deriv l t * ∑ i, x t i ^ 2 / (a i - l t) ^ 2 + 2 * B a (l t) (x t) (deriv x t) = 0 := by
  have ht (i : Fin d) :
      HasDerivAt (fun u : ℝ => x u i ^ 2 / (a i - l u))
        (deriv l t * (x t i ^ 2 / (a i - l t) ^ 2) +
          2 * (x t i * deriv x t i / (a i - l t))) t := by
    have hxi : HasDerivAt (fun u => x u i) (deriv x t i) t :=
      hasDerivAt_pi.mp hx.hasDerivAt i
    have hn : HasDerivAt (fun u : ℝ => x u i ^ 2)
        (2 * x t i * deriv x t i) t := by
      simpa using hxi.fun_pow 2
    have hne : a i - l t ≠ 0 := sub_ne_zero.mpr (hla i).symm
    have hc :
        deriv l t * (x t i ^ 2 / (a i - l t) ^ 2) +
          2 * (x t i * deriv x t i / (a i - l t)) =
        ((2 * x t i * deriv x t i) * (a i - l t) -
          x t i ^ 2 * (-deriv l t)) / (a i - l t) ^ 2 := by
      field_simp
      ring
    rw [hc]
    exact hn.fun_div (hl.hasDerivAt.const_sub (a i)) hne
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ht i)
  have hz : HasDerivAt (fun u => Q a (l u) (x u)) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hroot
  have he := hs.unique (by simpa only [Q] using hz)
  simpa only [B, Finset.sum_add_distrib, ← Finset.mul_sum] using he

theorem AJ_curve {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ) (x y μ : Fin d → ℝ)
    (hμ : Function.Injective μ) (hμa : ∀ s i, μ s ≠ a i) (hQ : ∀ s, Q a (μ s) x = 1)
    (hB : ∀ s, B a (μ s) x y ^ 2 * (∏ i, (a i - μ s)) ^ 2 = (∑ i, y i ^ 2) * P a α (μ s))
    (z : ℝ) (hz : ∀ i, a i ≠ z) :
    (∏ i, (a i - z)) * J a z x y = (∑ i, y i ^ 2) * ∏ k, (α k - z) := by
  classical
  let T := chasPoly a x y - C (∑ i, y i ^ 2) * ∏ k, (C (α k) - X)
  have hT : T = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero T hμ
    · intro s
      have hn : (∏ i, (a i - μ s)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        exact sub_ne_zero.mpr (hμa s i).symm
      have hb : (∏ i, (a i - μ s)) * B a (μ s) x y ^ 2 =
          (∑ i, y i ^ 2) * ∏ k, (α k - μ s) := by
        apply mul_left_cancel₀ hn
        calc
          (∏ i, (a i - μ s)) * ((∏ i, (a i - μ s)) * B a (μ s) x y ^ 2) =
              B a (μ s) x y ^ 2 * (∏ i, (a i - μ s)) ^ 2 := by ring
          _ = (∑ i, y i ^ 2) * P a α (μ s) := hB s
          _ = (∏ i, (a i - μ s)) * ((∑ i, y i ^ 2) * ∏ k, (α k - μ s)) := by
            unfold P
            ring
      have hroot : (chasPoly a x y).eval (μ s) =
          (∑ i, y i ^ 2) * ∏ k, (α k - μ s) := by
        rw [eval_chasPoly, ← AJ_expand a (μ s) x y (fun i => (hμa s i).symm)]
        simpa only [J, hQ s, sub_self, mul_zero, zero_add] using hb
      simp only [T, eval_sub, eval_mul, eval_C, eval_prod, eval_X, hroot, sub_self]
    · have hdeg := chas_natDegree hd a α x y
      change T.natDegree ≤ d - 2 at hdeg
      rw [Fintype.card_fin]
      omega
  have heval := congrArg (fun p : ℝ[X] => p.eval z) hT
  have heq : (chasPoly a x y).eval z = (∑ i, y i ^ 2) * ∏ k, (α k - z) := by
    simpa only [T, eval_sub, eval_mul, eval_C, eval_prod, eval_X, eval_zero,
      sub_eq_zero] using heval
  rw [AJ_expand a z x y hz, ← eval_chasPoly]
  exact heq

/-- A point with `d` distinct regular elliptic coordinates has no zero coordinate. -/
theorem coords_ne_zero {d : ℕ} (a : Fin d → ℝ) (ha : Function.Injective a) (x μ : Fin d → ℝ)
    (hμ : Function.Injective μ) (hμa : ∀ s i, μ s ≠ a i) (hQ : ∀ s, Q a (μ s) x = 1) (i : Fin d) :
    x i ≠ 0 := by
  classical
  intro hxi
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  let p : ℝ[X] := ∏ j, (C (a j) - X)
  let q : ℝ[X] := ∑ j, C (x j ^ 2) *
    ∏ l ∈ Finset.univ.erase j, (C (a l) - X)
  have hpdeg : p.natDegree ≤ d := by
    simpa [p] using CodexW62218.prod_degree Finset.univ a
  have hqdeg : q.natDegree ≤ d - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    simpa using CodexW62218.prod_degree (Finset.univ.erase j) a
  have hdeg : (p - q).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le hpdeg (hqdeg.trans (Nat.sub_le _ _)))
  have hpc : p.coeff d = (-1 : ℝ) ^ d := by
    simpa [p] using CodexW62218.prod_coeff Finset.univ a
  have hqc : q.coeff d = 0 :=
    coeff_eq_zero_of_natDegree_lt (hqdeg.trans_lt (by omega))
  have hroot (s : Fin d) : (p - q).eval (μ s) = 0 := by
    have hqe : q.eval (μ s) = (∏ j, (a j - μ s)) * Q a (μ s) x :=
      CodexW45275.eval_sum a (fun j => x j ^ 2) (μ s)
        (fun j => (hμa s j).symm)
    rw [eval_sub, hqe, hQ s, mul_one]
    simp only [p, eval_prod, eval_sub, eval_C, eval_X, sub_self]
  have hai : (p - q).eval (a i) = 0 := by
    have hpe : p.eval (a i) = 0 := by
      simp only [p, eval_prod, eval_sub, eval_C, eval_X]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have hqe : q.eval (a i) = 0 := by
      simp only [q, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      apply Finset.sum_eq_zero
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [hxi]
      · have hz : (∏ l ∈ Finset.univ.erase j, (a l - a i)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
          exact sub_self _
        rw [hz, mul_zero]
    rw [eval_sub, hpe, hqe, sub_self]
  have hnot : a i ∉ Finset.univ.image μ := by
    intro h
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h
    exact hμa s i he
  have hzero : p - q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p - q)
      (insert (a i) (Finset.univ.image μ))
    · intro z hz
      rcases Finset.mem_insert.mp hz with he | he
      · subst z
        exact hai
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
        exact hroot s
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hμ]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
  have hc := congrArg (fun f : ℝ[X] => f.coeff d) hzero
  rw [coeff_sub, hpc, hqc, sub_zero, coeff_zero] at hc
  exact (pow_ne_zero d (by norm_num : (-1 : ℝ) ≠ 0)) hc

/-- The `d` functionals `w ↦ B_{μₛ}(x, w)` are independent (a Cauchy matrix). -/
theorem cauchy_zero {d : ℕ} (a : Fin d → ℝ) (ha : Function.Injective a) (x μ w : Fin d → ℝ)
    (hμ : Function.Injective μ) (hμa : ∀ s i, μ s ≠ a i) (hx : ∀ i, x i ≠ 0)
    (hB : ∀ s, B a (μ s) x w = 0) : w = 0 := by
  classical
  funext i
  change w i = 0
  let R : ℝ[X] := ∑ j, C (x j * w j) *
    ∏ k ∈ Finset.univ.erase j, (C (a k) - X)
  have hdeg : R.natDegree ≤ d - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    simpa using CodexW62218.prod_degree (Finset.univ.erase j) a
  have hR : R = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hμ
    · intro s
      change (∑ j, C (x j * w j) *
        ∏ k ∈ Finset.univ.erase j, (C (a k) - X)).eval (μ s) = 0
      rw [CodexW45275.eval_sum a (fun j => x j * w j) (μ s)
        (fun j => (hμa s j).symm)]
      change (∏ j, (a j - μ s)) * B a (μ s) x w = 0
      rw [hB s, mul_zero]
    · rw [Fintype.card_fin]
      have hi := i.isLt
      omega
  have he : R.eval (a i) =
      x i * w i * ∏ j ∈ Finset.univ.erase i, (a j - a i) := by
    simp only [R, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    apply Finset.sum_eq_single i
    · intro j hj hji
      have hp : (∏ k ∈ Finset.univ.erase j, (a k - a i)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
        exact sub_self _
      rw [hp, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hp : (∏ j ∈ Finset.univ.erase i, (a j - a i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (ha h))
  rw [hR, eval_zero] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hp)).resolve_left (hx i)

namespace CodexW28393

theorem q_deriv {d : ℕ} (a : Fin d → ℝ) (z t : ℝ)
  (f : ℝ → Fin d → ℝ) (v : Fin d → ℝ) (hf : HasDerivAt f v t) :
  HasDerivAt (fun u => Q a z (f u)) (2 * B a z (f t) v) t := by
  have hh (i : Fin d) := ((hasDerivAt_pi.mp hf i).fun_pow 2).div_const (a i - z)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hh i)
  convert hs using 1 <;> try rfl
  simp only [B, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

theorem b_deriv {d : ℕ} (a : Fin d → ℝ) (z t : ℝ)
  (f g : ℝ → Fin d → ℝ) (v w : Fin d → ℝ)
  (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
  HasDerivAt (fun u => B a z (f u) (g u))
    (B a z v (g t) + B a z (f t) w) t := by
  have hh (i : Fin d) :=
    ((hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)).div_const (a i - z)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hh i)
  convert hs using 1 <;> try rfl
  simp only [B, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem n_deriv {d : ℕ} (f : ℝ → Fin d → ℝ) (v : Fin d → ℝ) (t : ℝ)
  (hf : HasDerivAt f v t) :
  HasDerivAt (fun u => ∑ i, f u i ^ 2) (2 * ∑ i, f t i * v i) t := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hasDerivAt_pi.mp hf i).fun_pow 2)
  convert hs using 1 <;> try rfl
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

theorem j_deriv {d : ℕ} (a : Fin d → ℝ) (z t : ℝ)
  (x y : ℝ → Fin d → ℝ) (w : Fin d → ℝ)
  (hx : HasDerivAt x (y t) t) (hy : HasDerivAt y w t) :
  HasDerivAt (fun u => J a z (x u) (y u))
    (2 * (B a z (y t) w * (1 - Q a z (x t)) +
      B a z (x t) (y t) * B a z (x t) w)) t := by
  have hqx := CodexW28393.q_deriv a z t x (y t) hx
  have hqy := CodexW28393.q_deriv a z t y w hy
  have hb := CodexW28393.b_deriv a z t x y (y t) w hx hy
  have he : B a z (y t) (y t) = Q a z (y t) := by
    simp only [B, Q, pow_two]
  rw [he] at hb
  have hh := (hqy.mul (hqx.const_sub 1)).add (hb.fun_pow 2)
  convert hh using 1 <;> try rfl
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

end CodexW28393

/-- Along a solution curve the acceleration is parallel to the velocity. -/
theorem parallel_accel {d : ℕ} (a : Fin d → ℝ) (ha : Function.Injective a) (α : Fin (d - 1) → ℝ)
    (x : ℝ → Fin d → ℝ) (lam : Fin d → ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hx2 : ContDiffOn ℝ 2 x U)
    (hAJ : ∀ t ∈ U, ∀ z : ℝ, (∀ i, a i ≠ z) →
      (∏ i, (a i - z)) * J a z (x t) (deriv x t) = (∑ i, deriv x t i ^ 2) * ∏ k, (α k - z))
    (t : ℝ) (ht : t ∈ U) (hQ : ∀ s, Q a (lam s t) (x t) = 1)
    (hinj : Function.Injective (fun s => lam s t)) (hla : ∀ s i, lam s t ≠ a i)
    (hBne : ∀ s, B a (lam s t) (x t) (deriv x t) ≠ 0) (hv : deriv x t ≠ 0) :
    deriv (deriv x) t =
      ((∑ i, deriv x t i * deriv (deriv x) t i) / (∑ i, deriv x t i ^ 2)) • deriv x t := by
  classical
  have hx : HasDerivAt x (deriv x t) t :=
    ((hx2.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hyc : ContDiffOn ℝ 1 (deriv x) U := hx2.deriv_of_isOpen hU (by norm_num)
  have hy : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hyc.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  let n : ℝ := ∑ i, deriv x t i ^ 2
  let c : ℝ := ∑ i, deriv x t i * deriv (deriv x) t i
  have hn : n ≠ 0 := by
    have hvv : ∃ i, deriv x t i ≠ 0 := by
      by_contra hh
      push Not at hh
      apply hv
      funext i
      exact hh i
    obtain ⟨i, hi⟩ := hvv
    apply ne_of_gt
    exact Finset.sum_pos' (fun j _ => sq_nonneg (deriv x t j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hd (z : ℝ) (hz : ∀ i, a i ≠ z) :
      (∏ i, (a i - z)) *
        (B a z (deriv x t) (deriv (deriv x) t) * (1 - Q a z (x t)) +
          B a z (x t) (deriv x t) * B a z (x t) (deriv (deriv x) t)) =
      c * ∏ k, (α k - z) := by
    have hl := (CodexW28393.j_deriv a z t x (deriv x) (deriv (deriv x) t) hx hy).const_mul
      (∏ i, (a i - z))
    have hr := (CodexW28393.n_deriv (deriv x) (deriv (deriv x) t) t hy).mul_const
      (∏ k, (α k - z))
    have he : (fun u => (∏ i, (a i - z)) * J a z (x u) (deriv x u)) =ᶠ[nhds t]
        (fun u => (∑ i, deriv x u i ^ 2) * ∏ k, (α k - z)) :=
      Filter.eventually_of_mem (hU.mem_nhds ht) (fun u hu => hAJ u hu z hz)
    have hh := hl.unique (hr.congr_of_eventuallyEq he)
    change (∏ i, (a i - z)) * (2 * _) = (2 * c) * _ at hh
    linarith
  apply sub_eq_zero.mp
  apply cauchy_zero a ha (x t) (fun s => lam s t) _ hinj hla
    (coords_ne_zero a ha (x t) (fun s => lam s t) hinj hla hQ)
  intro s
  have hA : (∏ i, (a i - lam s t)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (hla s i).symm
  have hd' := hd (lam s t) (fun i => (hla s i).symm)
  have hj := hAJ t ht (lam s t) (fun i => (hla s i).symm)
  simp only [hQ s, sub_self, mul_zero, zero_add] at hd'
  simp only [J, hQ s, sub_self, mul_zero, zero_add] at hj
  change (∏ i, (a i - lam s t)) * B a (lam s t) (x t) (deriv x t) ^ 2 =
    n * ∏ k, (α k - lam s t) at hj
  have hb : n * B a (lam s t) (x t) (deriv (deriv x) t) =
      c * B a (lam s t) (x t) (deriv x t) := by
    apply (mul_left_cancel₀ (mul_ne_zero hA (hBne s)))
    calc
      _ = n * ((∏ i, (a i - lam s t)) *
          (B a (lam s t) (x t) (deriv x t) *
            B a (lam s t) (x t) (deriv (deriv x) t))) := by ring
      _ = n * (c * ∏ k, (α k - lam s t)) := by rw [hd']
      _ = c * (n * ∏ k, (α k - lam s t)) := by ring
      _ = c * ((∏ i, (a i - lam s t)) * B a (lam s t) (x t) (deriv x t) ^ 2) := by rw [hj]
      _ = _ := by ring
  have hb' : B a (lam s t) (x t) (deriv (deriv x) t) =
      (c / n) * B a (lam s t) (x t) (deriv x t) := by
    apply (mul_left_cancel₀ hn)
    calc
      _ = c * B a (lam s t) (x t) (deriv x t) := hb
      _ = _ := by field_simp
  change B a (lam s t) (x t) (deriv (deriv x) t - (c / n) • deriv x t) = 0
  have he : B a (lam s t) (x t) (deriv (deriv x) t - (c / n) • deriv x t) =
      B a (lam s t) (x t) (deriv (deriv x) t) -
        (c / n) * B a (lam s t) (x t) (deriv x t) := by
    simp only [B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he, hb', sub_self]

/-- A `C²` curve with nonzero velocity and acceleration parallel to the velocity is a line. -/
theorem on_line {d : ℕ} (x : ℝ → Fin d → ℝ) (U : Set ℝ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hx2 : ContDiffOn ℝ 2 x U) (hv : ∀ t ∈ U, deriv x t ≠ 0)
    (hpar : ∀ t ∈ U, deriv (deriv x) t =
      ((∑ i, deriv x t i * deriv (deriv x) t i) / (∑ i, deriv x t i ^ 2)) • deriv x t)
    (t₀ : ℝ) (ht₀ : t₀ ∈ U) : ∀ t ∈ U, ∃ τ : ℝ, x t = x t₀ + τ • deriv x t₀ := by
  classical
  let y : ℝ → Fin d → ℝ := deriv x
  let n : ℝ → ℝ := fun t => ∑ i, y t i ^ 2
  let c : ℝ → ℝ := fun t =>
    (∑ i, y t i * deriv y t i) / n t
  have hn : ∀ t ∈ U, n t ≠ 0 := by
    intro t ht
    have hp : 0 < n t := by
      obtain ⟨i, hi⟩ : ∃ i, y t i ≠ 0 := by
        by_contra hh
        push Not at hh
        apply hv t ht
        funext i
        exact hh i
      exact Finset.sum_pos' (fun j _ => sq_nonneg (y t j))
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    exact ne_of_gt hp
  have hx : ∀ t ∈ U, HasDerivAt x (y t) t := by
    intro t ht
    exact ((hx2.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hy : ∀ t ∈ U, HasDerivAt y (c t • y t) t := by
    intro t ht
    have hd : ContDiffOn ℝ 1 y U := hx2.deriv_of_isOpen hU (by norm_num)
    have hh := ((hd.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have he : deriv y t = c t • y t := hpar t ht
    rw [he] at hh
    exact hh
  have hyi : ∀ t ∈ U, ∀ i, HasDerivAt (fun s => y s i) (c t * y t i) t := by
    intro t ht i
    exact (hasDerivAt_pi.mp (hy t ht)) i
  have hnd : ∀ t ∈ U, HasDerivAt n (2 * c t * n t) t := by
    intro t ht
    have hh := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hyi t ht i).fun_pow 2)
    apply hh.congr_deriv
    dsimp [n]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hp : ∀ i j, ∀ t ∈ U,
      HasDerivAt (fun s => y s i * y s j / n s) 0 t := by
    intro i j t ht
    have hh := ((hyi t ht i).mul (hyi t ht j)).div (hnd t ht) (hn t ht)
    apply hh.congr_deriv
    simp only [Pi.mul_apply]
    ring
  have hpc : ∀ i j, ∀ t ∈ U,
      y t i * y t j / n t = y t₀ i * y t₀ j / n t₀ := by
    intro i j t ht
    apply hU.is_const_of_deriv_eq_zero hUc
      (fun s hs => (hp i j s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hp i j s hs).deriv) ht ht₀
  obtain ⟨j, hj⟩ : ∃ j, y t₀ j ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hv t₀ ht₀
    funext j
    exact hh j
  have hjt : ∀ t ∈ U, y t j ≠ 0 := by
    intro t ht hz
    have hh := hpc j j t ht
    rw [hz, zero_mul, zero_div] at hh
    have hh' : y t₀ j * y t₀ j = 0 := (div_eq_zero_iff).mp hh.symm |>.resolve_right (hn t₀ ht₀)
    exact (mul_ne_zero hj hj) hh'
  have hrel : ∀ t ∈ U, ∀ i, y t i * y t₀ j = y t₀ i * y t j := by
    intro t ht i
    have hi := (div_eq_div_iff (hn t ht) (hn t₀ ht₀)).mp (hpc i j t ht)
    have hjj := (div_eq_div_iff (hn t ht) (hn t₀ ht₀)).mp (hpc j j t ht)
    have hh : (y t i * y t₀ j - y t₀ i * y t j) * y t j * n t₀ = 0 := by
      linear_combination y t₀ j * hi - y t₀ i * hjj
    have hh' := (mul_eq_zero.mp hh).resolve_right (hn t₀ ht₀)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right (hjt t ht))
  have hxd : ∀ i, ∀ t ∈ U,
      HasDerivAt (fun s => x s i * y t₀ j - x s j * y t₀ i) 0 t := by
    intro i t ht
    have hh := ((hasDerivAt_pi.mp (hx t ht) i).mul_const (y t₀ j)).sub
      ((hasDerivAt_pi.mp (hx t ht) j).mul_const (y t₀ i))
    apply hh.congr_deriv
    have he := hrel t ht i
    nlinarith
  intro t ht
  refine ⟨(x t j - x t₀ j) / y t₀ j, ?_⟩
  funext i
  have hh := hU.is_const_of_deriv_eq_zero hUc
    (fun s hs => (hxd i s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hxd i s hs).deriv) ht ht₀
  change x t i = x t₀ i + (x t j - x t₀ j) / y t₀ j * y t₀ i
  apply (mul_right_cancel₀ hj)
  field_simp
  nlinarith

/-- A vanishing discriminant means the line touches the quadric (at a point or at infinity). -/
theorem touches_of_J {d : ℕ} (a : Fin d → ℝ) (c : ℝ) (p v : Fin d → ℝ) (hJ : J a c p v = 0) :
    Touches a c p v := by
  by_cases hv : Q a c v = 0
  · right
    refine ⟨hv, ?_⟩
    unfold J at hJ
    rw [hv] at hJ
    nlinarith [sq_nonneg (B a c p v)]
  · left
    let τ : ℝ := -(B a c p v) / Q a c v
    have hB : B a c (p + τ • v) v = B a c p v + τ * Q a c v := by
      unfold B Q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hzero : B a c (p + τ • v) v = 0 := by
      rw [hB]
      dsimp [τ]
      field_simp
      ring
    refine ⟨τ, ?_, hzero⟩
    have hs := J_shift a c τ p v
    rw [hJ] at hs
    unfold J at hs
    rw [hzero] at hs
    have hm : Q a c v * (1 - Q a c (p + τ • v)) = 0 := by
      linarith
    have hh := (mul_eq_zero.mp hm).resolve_left hv
    linarith

/-- From the `d − 1` homogeneous equations (real square roots): `B_{λₛ}(x, x')² A(λₛ)² = κ P(λₛ)` for one `κ`. -/
theorem B_sq_hom {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ)
    (x : ℝ → Fin d → ℝ) (lam : Fin d → ℝ → ℝ) (ε : Fin d → ℝ) (t : ℝ)
    (hroot : ∀ᶠ t' in nhds t, ∀ s, Q a (lam s t') (x t') = 1)
    (hinj : Function.Injective (fun s => lam s t)) (hla : ∀ s i, lam s t ≠ a i)
    (hdiff : ∀ s, DifferentiableAt ℝ (lam s) t) (hx : DifferentiableAt ℝ x t)
    (hP : ∀ s, 0 < P a α (lam s t)) (hε : ∀ s, ε s = 1 ∨ ε s = -1)
    (hsys : ∀ j : ℕ, j + 2 ≤ d →
      ∑ s, lam s t ^ j * deriv (lam s) t / (ε s * Real.sqrt (P a α (lam s t))) = 0) :
    ∃ κ : ℝ, ∀ s, B a (lam s t) (x t) (deriv x t) ^ 2 * (∏ i, (a i - lam s t)) ^ 2 =
      κ * P a α (lam s t) := by
  classical
  let μ : Fin d → ℝ := fun r => lam r t
  let w : Fin d → ℝ := fun r =>
    deriv (lam r) t / (ε r * Real.sqrt (P a α (μ r)))
  let c : ℝ := ∑ r, μ r ^ (d - 1) * w r
  have h0 : ∀ j : ℕ, j + 2 ≤ d → ∑ r, μ r ^ j * w r = 0 := by
    intro j hj
    simpa only [μ, w, ← mul_div_assoc] using hsys j hj
  refine ⟨c ^ 2 / 4, ?_⟩
  intro s
  have hw := vandermonde_solve (by omega) μ hinj w c h0 rfl s
  have hs : Real.sqrt (P a α (μ s)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hP s))
  have he : ε s ≠ 0 := by rcases hε s with he | he <;> simp [he]
  have he2 : ε s ^ 2 = 1 := by rcases hε s with he | he <;> simp [he]
  have hps : (Real.sqrt (P a α (μ s))) ^ 2 = P a α (μ s) :=
    Real.sq_sqrt (le_of_lt (hP s))
  have hu : deriv (lam s) t * (∏ r ∈ Finset.univ.erase s, (μ s - μ r)) =
      c * (ε s * Real.sqrt (P a α (μ s))) := by
    apply (div_eq_iff (mul_ne_zero he hs)).mp
    simpa only [w, div_mul_eq_mul_div] using hw
  have hu2 : (deriv (lam s) t *
      (∏ r ∈ Finset.univ.erase s, (μ s - μ r))) ^ 2 =
      c ^ 2 * P a α (μ s) := by
    rw [hu, mul_pow, mul_pow, he2, hps]
    ring
  have hQ : ∀ r, Q a (μ r) (x t) = 1 := hroot.self_of_nhds
  have hdq := dQ_root hd a (x t) μ hinj hla hQ s
  have ht := implicit_diff_curve a x (lam s) t
    (hroot.mono (fun t' ht' => ht' s)) (hdiff s) hx (hla s)
  have hm : deriv (lam s) t * (∏ r ∈ Finset.univ.erase s, (μ r - μ s)) =
      -2 * (∏ i, (a i - μ s)) * B a (μ s) (x t) (deriv x t) := by
    rw [← hdq]
    have ht' : deriv (lam s) t * (∑ i, x t i ^ 2 / (a i - μ s) ^ 2) =
        -2 * B a (μ s) (x t) (deriv x t) := by
      change deriv (lam s) t * (∑ i, x t i ^ 2 / (a i - μ s) ^ 2) +
        2 * B a (μ s) (x t) (deriv x t) = 0 at ht
      linarith
    calc
      _ = (∏ i, (a i - μ s)) *
          (deriv (lam s) t * (∑ i, x t i ^ 2 / (a i - μ s) ^ 2)) := by ring
      _ = _ := by rw [ht']; ring
  have hprod : (∏ r ∈ Finset.univ.erase s, (μ r - μ s)) ^ 2 =
      (∏ r ∈ Finset.univ.erase s, (μ s - μ r)) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro r hr
    ring
  have hb : 4 * (B a (μ s) (x t) (deriv x t) ^ 2 *
      (∏ i, (a i - μ s)) ^ 2) = c ^ 2 * P a α (μ s) := by
    calc
      _ = (deriv (lam s) t * (∏ r ∈ Finset.univ.erase s, (μ r - μ s))) ^ 2 := by
        rw [hm]
        ring
      _ = (deriv (lam s) t * (∏ r ∈ Finset.univ.erase s, (μ s - μ r))) ^ 2 := by
        rw [mul_pow, hprod, ← mul_pow]
      _ = _ := hu2
  change B a (μ s) (x t) (deriv x t) ^ 2 * (∏ i, (a i - μ s)) ^ 2 =
    c ^ 2 / 4 * P a α (μ s)
  linarith

/-- The constant is the squared speed: comparing leading coefficients of the Chasles polynomial. -/
theorem kappa_eq {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℝ) (α : Fin (d - 1) → ℝ) (x y μ : Fin d → ℝ)
    (hμ : Function.Injective μ) (hμa : ∀ s i, μ s ≠ a i) (hQ : ∀ s, Q a (μ s) x = 1) (κ : ℝ)
    (hB : ∀ s, B a (μ s) x y ^ 2 * (∏ i, (a i - μ s)) ^ 2 = κ * P a α (μ s)) :
    κ = ∑ i, y i ^ 2 := by
  classical
  let F : ℝ[X] := ∏ k, (C (α k) - X)
  let n : ℝ := ∑ i, y i ^ 2
  let T : ℝ[X] := chasPoly a x y - C κ * F
  have hFdeg : F.natDegree ≤ d - 1 := by
    simpa [F] using CodexW62218.prod_degree Finset.univ α
  have hFc : F.coeff (d - 1) = (-1 : ℝ) ^ (d - 1) := by
    simpa [F] using CodexW62218.prod_coeff Finset.univ α
  have hRdeg : (chasPoly a x y - C n * F).natDegree ≤ d - 2 :=
    chas_natDegree hd a α x y
  have hsplit : T = (chasPoly a x y - C n * F) + C (n - κ) * F := by
    dsimp [T]
    rw [map_sub]
    ring
  have hTdeg : T.natDegree ≤ d - 1 := by
    rw [hsplit]
    apply (natDegree_add_le _ _).trans
    exact max_le (hRdeg.trans (by omega)) ((natDegree_C_mul_le _ _).trans hFdeg)
  have hT : T = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero T hμ
    · intro s
      have hA : (∏ i, (a i - μ s)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        exact sub_ne_zero.mpr (hμa s i).symm
      have hB' : (∏ i, (a i - μ s)) * B a (μ s) x y ^ 2 =
          κ * ∏ k, (α k - μ s) := by
        apply mul_left_cancel₀ hA
        calc
          (∏ i, (a i - μ s)) *
              ((∏ i, (a i - μ s)) * B a (μ s) x y ^ 2) =
              B a (μ s) x y ^ 2 * (∏ i, (a i - μ s)) ^ 2 := by ring
          _ = κ * P a α (μ s) := hB s
          _ = (∏ i, (a i - μ s)) * (κ * ∏ k, (α k - μ s)) := by
            unfold P
            ring
      have he : (chasPoly a x y).eval (μ s) = κ * ∏ k, (α k - μ s) := by
        rw [eval_chasPoly, ← AJ_expand a (μ s) x y (fun i => (hμa s i).symm)]
        simpa only [J, hQ s, sub_self, mul_zero, zero_add] using hB'
      simp only [T, F, eval_sub, eval_mul, eval_C, eval_prod, eval_X, he, sub_self]
    · rw [Fintype.card_fin]
      omega
  have he : chasPoly a x y = C κ * F := sub_eq_zero.mp hT
  have hc : (chasPoly a x y - C n * F).coeff (d - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (hRdeg.trans_lt (by omega))
  rw [he, coeff_sub, coeff_C_mul, coeff_C_mul, hFc] at hc
  apply mul_right_cancel₀ (pow_ne_zero (d - 1) (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0)))
  exact sub_eq_zero.mp hc

/-- The converse direction. -/
theorem converse : JacobiConverse := by
  classical
  unfold JacobiConverse
  intro d hd a α ha hα hαa x lam t₁ t₂ h12 hx2 hv hQ hinj hla hdiff hP hsys
  have hBsq : ∀ t ∈ Set.Ioo t₁ t₂, ∀ s,
      B a (lam s t) (x t) (deriv x t) ^ 2 * (∏ i, (a i - lam s t)) ^ 2 =
        (∑ i, deriv x t i ^ 2) * P a α (lam s t) := by
    intro t ht
    obtain ⟨ε, hε, hs⟩ := hsys t ht
    have hx : DifferentiableAt ℝ x t :=
      (hx2.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
    have hroot : ∀ᶠ u in nhds t, ∀ s, Q a (lam s u) (x u) = 1 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) (fun u hu => hQ u hu)
    obtain ⟨κ, hκ⟩ := B_sq_hom hd a α x lam ε t hroot (hinj t ht)
      (hla t ht) (hdiff t ht) hx (hP t ht) hε hs
    have he := kappa_eq hd a α (x t) (deriv x t) (fun s => lam s t)
      (hinj t ht) (hla t ht) (hQ t ht) κ hκ
    rw [he] at hκ
    exact hκ
  have hAJ : ∀ t ∈ Set.Ioo t₁ t₂, ∀ z : ℝ, (∀ i, a i ≠ z) →
      (∏ i, (a i - z)) * J a z (x t) (deriv x t) =
        (∑ i, deriv x t i ^ 2) * ∏ k, (α k - z) := by
    intro t ht z hz
    exact AJ_curve hd a α (x t) (deriv x t) (fun s => lam s t)
      (hinj t ht) (hla t ht) (hQ t ht) (hBsq t ht) z hz
  have hBne : ∀ t ∈ Set.Ioo t₁ t₂, ∀ s,
      B a (lam s t) (x t) (deriv x t) ≠ 0 := by
    intro t ht s hz
    have hn : 0 < ∑ i, deriv x t i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, deriv x t i ≠ 0 := by
        by_contra hh
        push Not at hh
        apply hv t ht
        funext i
        exact hh i
      exact Finset.sum_pos' (fun j _ => sq_nonneg (deriv x t j))
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hb := hBsq t ht s
    rw [hz, zero_pow (by norm_num), zero_mul] at hb
    exact (ne_of_gt (mul_pos hn (hP t ht s))) hb.symm
  have hpar : ∀ t ∈ Set.Ioo t₁ t₂, deriv (deriv x) t =
      ((∑ i, deriv x t i * deriv (deriv x) t i) / (∑ i, deriv x t i ^ 2)) •
        deriv x t := by
    intro t ht
    exact parallel_accel a ha α x lam (Set.Ioo t₁ t₂) isOpen_Ioo hx2 hAJ
      t ht (hQ t ht) (hinj t ht) (hla t ht) (hBne t ht) (hv t ht)
  let t₀ : ℝ := (t₁ + t₂) / 2
  have ht₀ : t₀ ∈ Set.Ioo t₁ t₂ := by
    constructor <;> dsimp [t₀] <;> linarith
  refine ⟨x t₀, deriv x t₀, hv t₀ ht₀, ?_, ?_⟩
  · exact on_line x (Set.Ioo t₁ t₂) isOpen_Ioo isPreconnected_Ioo hx2 hv hpar t₀ ht₀
  · intro k
    apply touches_of_J
    have hz : ∀ i, a i ≠ α k := fun i => (hαa k i).symm
    have hh := hAJ t₀ ht₀ (α k) hz
    have hp : (∏ j, (α j - α k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (α k))
    rw [hp, mul_zero] at hh
    have hn : (∏ i, (a i - α k)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact sub_ne_zero.mpr (hz i)
    exact (mul_eq_zero.mp hh).resolve_left hn

end Sol35017

theorem OMA.solution : type_of% @OMA.S_mo_35017.main := by
  exact ⟨Sol35017.forward, Sol35017.converse⟩
