import OMAReductions.R_mo_190646_R1

/-!
# Step H1 of mo-190646.R1: the cases n ≤ 2

Credit: @bigdegenenergy

For n = 0, 1 the Vandermonde product is 1 and P is a monomial (or 1).
For n = 2 with λ = (b + c + 2, b), we have
P = (x₁x₂)^b (h_{c+2}(x₁,x₂) + t x₁x₂ h_c(x₁,x₂)), which has nonnegative coefficients.
-/

namespace OMA.R_mo_190646_R1.H1proof

open MvPolynomial

lemma nn_add {σ : Type*} (p q : MvPolynomial σ ℤ) (hp : ∀ m, 0 ≤ p.coeff m)
    (hq : ∀ m, 0 ≤ q.coeff m) : ∀ m, 0 ≤ (p + q).coeff m := by
  intro m; rw [coeff_add]; exact add_nonneg (hp m) (hq m)

lemma nn_mul {σ : Type*} (p q : MvPolynomial σ ℤ) (hp : ∀ m, 0 ≤ p.coeff m)
    (hq : ∀ m, 0 ≤ q.coeff m) : ∀ m, 0 ≤ (p * q).coeff m := by
  classical
  intro m; rw [coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

lemma nn_X {σ : Type*} (i : σ) : ∀ m, 0 ≤ ((X i : MvPolynomial σ ℤ)).coeff m := by
  classical
  intro m; rw [coeff_X']; split_ifs <;> norm_num

lemma nn_one {σ : Type*} : ∀ m, 0 ≤ ((1 : MvPolynomial σ ℤ)).coeff m := by
  classical
  intro m; rw [coeff_one]; split_ifs <;> norm_num

lemma nn_pow {σ : Type*} (p : MvPolynomial σ ℤ) (hp : ∀ m, 0 ≤ p.coeff m) (k : ℕ) :
    ∀ m, 0 ≤ (p ^ k).coeff m := by
  induction k with
  | zero => simpa using nn_one
  | succ k ih => rw [pow_succ]; exact nn_mul _ _ ih hp

lemma nn_sum {σ : Type*} (s : Finset ℕ) (f : ℕ → MvPolynomial σ ℤ)
    (hf : ∀ i, ∀ m, 0 ≤ (f i).coeff m) : ∀ m, 0 ≤ (∑ i ∈ s, f i).coeff m := by
  intro m; rw [coeff_sum]; exact Finset.sum_nonneg (fun i _ => hf i m)

theorem case0 (lam : Fin 0 → ℕ) (P : MvPolynomial (Option (Fin 0)) ℤ)
    (hP : P * OMA.S_mo_190646.vandermonde 0 = OMA.S_mo_190646.antisym 0 lam) :
    ∀ m, 0 ≤ P.coeff m := by
  have hV : OMA.S_mo_190646.vandermonde 0 = 1 := by
    simp [OMA.S_mo_190646.vandermonde]
  have hA : OMA.S_mo_190646.antisym 0 lam = 1 := by
    simp [OMA.S_mo_190646.antisym, OMA.S_mo_190646.num]
  rw [hV, hA, mul_one] at hP
  rw [hP]; exact nn_one

theorem case1 (lam : Fin 1 → ℕ) (P : MvPolynomial (Option (Fin 1)) ℤ)
    (hP : P * OMA.S_mo_190646.vandermonde 1 = OMA.S_mo_190646.antisym 1 lam) :
    ∀ m, 0 ≤ P.coeff m := by
  have hf : (Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j)) = ∅ := by decide
  have hV : OMA.S_mo_190646.vandermonde 1 = 1 := by
    rw [OMA.S_mo_190646.vandermonde, Fin.prod_univ_one, hf]; simp
  have hA : OMA.S_mo_190646.antisym 1 lam = X (some 0) ^ lam 0 := by
    rw [OMA.S_mo_190646.antisym, Fintype.sum_unique]
    rw [OMA.S_mo_190646.num, Fin.prod_univ_one, Fin.prod_univ_one, hf]
    simp
  rw [hV, hA, mul_one] at hP
  rw [hP]; exact nn_pow _ (nn_X _) _

theorem case2 (lam : Fin 2 → ℕ) (hl : lam 1 + 2 ≤ lam 0)
    (P : MvPolynomial (Option (Fin 2)) ℤ)
    (hP : P * OMA.S_mo_190646.vandermonde 2 = OMA.S_mo_190646.antisym 2 lam) :
    ∀ m, 0 ≤ P.coeff m := by
  obtain ⟨c, hc⟩ : ∃ c, lam 0 = lam 1 + c + 2 := ⟨lam 0 - lam 1 - 2, by omega⟩
  set b := lam 1 with hb
  have f0 : (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j)) = {1} := by decide
  have f1 : (Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j)) = ∅ := by decide
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hV : OMA.S_mo_190646.vandermonde 2 = X (some 0) - X (some 1) := by
    rw [OMA.S_mo_190646.vandermonde, Fin.prod_univ_two, f0, f1]; simp
  have hA : OMA.S_mo_190646.antisym 2 lam =
      X (some 0) ^ lam 0 * X (some 1) ^ b * (X (some 0) + X none * X (some 1))
      - X (some 1) ^ lam 0 * X (some 0) ^ b * (X (some 1) + X none * X (some 0)) := by
    rw [OMA.S_mo_190646.antisym, hu, Finset.sum_pair (by decide)]
    rw [OMA.S_mo_190646.num, Fin.prod_univ_two, Fin.prod_univ_two, f0, f1]
    simp
    ring
  set x : MvPolynomial (Option (Fin 2)) ℤ := X (some 0) with hx
  set y : MvPolynomial (Option (Fin 2)) ℤ := X (some 1) with hy
  set t : MvPolynomial (Option (Fin 2)) ℤ := X none with ht
  set Q : MvPolynomial (Option (Fin 2)) ℤ := (x * y) ^ b *
    ((∑ i ∈ Finset.range (c + 3), x ^ i * y ^ (c + 3 - 1 - i)) +
      t * x * y * ∑ i ∈ Finset.range (c + 1), x ^ i * y ^ (c + 1 - 1 - i)) with hQ
  have h1 := geom_sum₂_mul x y (c + 3)
  have h2 := geom_sum₂_mul x y (c + 1)
  have hQV : Q * (x - y) = OMA.S_mo_190646.antisym 2 lam := by
    rw [hA, hc, hQ]
    linear_combination (x * y) ^ b * h1 + (x * y) ^ b * t * x * y * h2
  have hne : x - y ≠ 0 := by
    rw [sub_ne_zero, hx, hy]
    intro h
    have := MvPolynomial.X_injective h
    simp at this
  have hPQ : P = Q := by
    rw [hV] at hP
    exact mul_right_cancel₀ hne (hP.trans hQV.symm)
  rw [hPQ, hQ]
  refine nn_mul _ _ (nn_pow _ (nn_mul _ _ (nn_X _) (nn_X _)) _) ?_
  refine nn_add _ _ ?_ ?_
  · exact nn_sum _ _ (fun i => nn_mul _ _ (nn_pow _ (nn_X _) _) (nn_pow _ (nn_X _) _))
  · refine nn_mul _ _ (nn_mul _ _ (nn_mul _ _ (nn_X _) (nn_X _)) (nn_X _)) ?_
    exact nn_sum _ _ (fun i => nn_mul _ _ (nn_pow _ (nn_X _) _) (nn_pow _ (nn_X _) _))

end OMA.R_mo_190646_R1.H1proof

theorem OMA.solution : OMA.R_mo_190646_R1.H1 := by
  intro n hn lam hl P hP
  interval_cases n
  · exact OMA.R_mo_190646_R1.H1proof.case0 lam P hP
  · exact OMA.R_mo_190646_R1.H1proof.case1 lam P hP
  · exact OMA.R_mo_190646_R1.H1proof.case2 lam (hl 0 1 rfl) P hP
