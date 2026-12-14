import OMAStatements.S_oeis_a227543

open PowerSeries

-- Problem: oeis-a227543, Kurkov's table for the coefficients of a Stieltjes continued fraction
-- Upstream: formal-conjectures statements/oeis-a227543.lean:0 (declaration OMA.S_oeis_a227543.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the OEIS entry lists the statement as a conjecture of M. Kurkov
-- (2024). Mathematically it is the classical reading of a Stieltjes continued fraction as a sum
-- over weighted Dyck paths (Flajolet, Combinatorial aspects of continued fractions, 1980), with
-- the table P counting weighted ballot paths; so this is a formalization of a result that
-- follows from known theory, and no new result is claimed. I did not find this exact recursive
-- formulation proved in print (quick check only).
--
-- Proof idea. Let W h be the product of the tails B 0, ..., B (h-1). The functional equation
-- B h = 1 + f(h) x B h B (h+1) gives W (h+1) = W h + f(h) x W (h+2), which read coefficientwise
-- is the recursion of the table. Hence P f n k = [x^k] W (n-k+1) for k <= n (lemma key, by
-- induction on n and then on k), and k = n gives the claim.

namespace OMA.A227543

/-- The product of the first `h` tails of the continued fraction. -/
noncomputable def W {R : Type} [CommRing R] (B : ℕ → PowerSeries R) (h : ℕ) : PowerSeries R :=
  ∏ i ∈ Finset.range h, B i

theorem W_succ {R : Type} [CommRing R] (B : ℕ → PowerSeries R) (h : ℕ) :
    W B (h + 1) = W B h * B h := by
  unfold W
  rw [Finset.prod_range_succ]

theorem P_zero {R : Type} [CommRing R] (f : ℕ → R) (n : ℕ) :
    OMA.S_oeis_a227543.P f n 0 = 1 := by
  cases n <;> simp [OMA.S_oeis_a227543.P]

theorem P_succ {R : Type} [CommRing R] (f : ℕ → R) (n k : ℕ) :
    OMA.S_oeis_a227543.P f (n + 1) (k + 1)
      = if n + 1 < k + 1 then 0
        else OMA.S_oeis_a227543.P f n (k + 1) + f (n - k) * OMA.S_oeis_a227543.P f (n + 1) k := by
  rw [OMA.S_oeis_a227543.P]

theorem P_gt {R : Type} [CommRing R] (f : ℕ → R) (n k : ℕ) (h : n < k) :
    OMA.S_oeis_a227543.P f n k = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    cases n with
    | zero => simp [OMA.S_oeis_a227543.P]
    | succ n => rw [P_succ, if_pos h]

/-- The functional equation of the tails, multiplied out. -/
theorem W_rec {R : Type} [CommRing R] (f : ℕ → R) (B : ℕ → PowerSeries R)
    (hB : ∀ k : ℕ, B k * (1 - C (f k) * X * B (k + 1)) = 1) (h : ℕ) :
    W B (h + 1) = W B h + C (f h) * (X * W B (h + 2)) := by
  have e2 : W B (h + 2) = W B h * B h * B (h + 1) := by
    rw [W_succ B (h + 1), W_succ B h]
  rw [e2, W_succ B h]
  linear_combination (W B h) * hB h

theorem const_B {R : Type} [CommRing R] (f : ℕ → R) (B : ℕ → PowerSeries R)
    (hB : ∀ k : ℕ, B k * (1 - C (f k) * X * B (k + 1)) = 1) (k : ℕ) :
    constantCoeff (B k) = 1 := by
  simpa using congrArg constantCoeff (hB k)
theorem const_W {R : Type} [CommRing R] (f : ℕ → R) (B : ℕ → PowerSeries R)
    (hB : ∀ k : ℕ, B k * (1 - C (f k) * X * B (k + 1)) = 1) (h : ℕ) :
    coeff 0 (W B h) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  unfold W
  rw [map_prod]
  exact Finset.prod_eq_one (fun i _ => const_B f B hB i)

theorem coeff_rec {R : Type} [CommRing R] (f : ℕ → R) (B : ℕ → PowerSeries R)
    (hB : ∀ k : ℕ, B k * (1 - C (f k) * X * B (k + 1)) = 1) (h k : ℕ) :
    coeff (k + 1) (W B (h + 1))
      = coeff (k + 1) (W B h) + f h * coeff k (W B (h + 2)) := by
  rw [W_rec f B hB h, map_add, coeff_C_mul, coeff_succ_X_mul]

/-- The table entry is a coefficient of a product of tails. -/
theorem key {R : Type} [CommRing R] (f : ℕ → R) (B : ℕ → PowerSeries R)
    (hB : ∀ k : ℕ, B k * (1 - C (f k) * X * B (k + 1)) = 1) :
    ∀ n k : ℕ, k ≤ n →
      OMA.S_oeis_a227543.P f n k = coeff k (W B (n - k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [P_zero, const_W f B hB]
  | succ n ihn =>
    intro k
    induction k with
    | zero =>
      intro _
      rw [P_zero, const_W f B hB]
    | succ k ihk =>
      intro hk
      have hkn : k ≤ n := by omega
      have h1 : OMA.S_oeis_a227543.P f (n + 1) k
          = coeff k (W B (n - k + 2)) := by
        simpa only [show n + 1 - k + 1 = n - k + 2 by omega] using ihk (by omega)
      have h2 : OMA.S_oeis_a227543.P f n (k + 1)
          = coeff (k + 1) (W B (n - k)) := by
        by_cases hlt : k < n
        · simpa only [show n - (k + 1) + 1 = n - k by omega] using ihn (k + 1) (by omega)
        · have hkeq : k = n := by omega
          subst hkeq
          rw [P_gt f k (k + 1) (by omega)]
          have e : k - k = 0 := by omega
          rw [e]
          unfold W
          rw [Finset.prod_range_zero, coeff_one]
          simp
      have hnot : ¬ (n + 1 < k + 1) := by omega
      have e3 : n + 1 - (k + 1) + 1 = n - k + 1 := by omega
      rw [P_succ, if_neg hnot, h1, h2, e3, coeff_rec f B hB (n - k) k]

end OMA.A227543

theorem OMA.solution : type_of% @OMA.S_oeis_a227543.main := by
  intro R _ f B hB n
  simpa [OMA.A227543.W] using (OMA.A227543.key f B hB n n (le_refl n)).symm
