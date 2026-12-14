import OMAReductions.R_arxiv_2402_15886_R1

-- Step arxiv-2402.15886.R1.H1: K = 3 case of Berkovich-Dhar's extension of Bressoud's
-- generalized Borwein conjecture (arXiv:2402.15886).
--
-- Method:
-- 1. For K = 3 and 0 < i < 3, coprimality of i with 3 forces alphaK = 3*alpha and
--    betaK = 3*beta with 1 <= alpha + beta <= 2, giving 5 integer pairs (alpha, beta).
-- 2. Reindexing j -> -j on the first summand and j -> -j - 1 on the second summand
--    together with q-binomial symmetry establishes exact duality between i = 2 and i = 1:
--      borweinSum 3 2 N M (3*alpha) (3*beta) (2*alpha) (2*beta)
--        = borweinSum 3 1 M N (3*beta) (3*alpha) beta alpha.
-- 3. For i = 1, F(alpha, beta, N, M) satisfies two q-Pascal shift identities:
--      F(alpha+1, beta, N+1, M+1) = F(alpha+1, beta, N, M+1) + X^(N+1) * F(alpha, beta+1, N+1, M)
--      F(alpha, beta+1, N+1, M+1) = F(alpha, beta+1, N+1, M) + X^(M+1) * F(alpha+1, beta, N, M+1)
--    Together with the antisymmetric boundary cancellations F(alpha, 0, m, m+1) = 0 and
--    F(0, beta, m+2, m) = 0 and the M = 0 base value F(alpha, beta, N, 0) = 1 (N <= 1),
--    mutual induction on m evaluates every H1 polynomial in closed form as either 0 or
--    a monic monomial X^k, so all coefficients lie in {0, 1}.

namespace OMA.P_arxiv_2402_15886_R1_H1

private lemma gaussian_eq_zero_of_gt : ∀ n r : ℕ, n < r →
    OMA.S_arxiv_2402_15886.gaussian n r = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, r + 1, h => by
    simp only [OMA.S_arxiv_2402_15886.gaussian]
    rw [gaussian_eq_zero_of_gt n (r + 1) (by omega),
      gaussian_eq_zero_of_gt n r (by omega)]
    simp

private lemma gaussian_self : ∀ n : ℕ, OMA.S_arxiv_2402_15886.gaussian n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [OMA.S_arxiv_2402_15886.gaussian, Nat.sub_self, pow_zero, one_mul]
    rw [gaussian_eq_zero_of_gt n (n + 1) (by omega), gaussian_self n, zero_add]

private lemma gaussian_pascal_rev : ∀ n r : ℕ,
    OMA.S_arxiv_2402_15886.gaussian (n + 1) (r + 1) =
      OMA.S_arxiv_2402_15886.gaussian n r +
        Polynomial.X ^ (r + 1) * OMA.S_arxiv_2402_15886.gaussian n (r + 1)
  | 0, 0 => by simp [OMA.S_arxiv_2402_15886.gaussian]
  | 0, r + 1 => by
    simp [OMA.S_arxiv_2402_15886.gaussian]
  | n + 1, r => by
    by_cases hr : r = 0
    · subst hr
      simp only [OMA.S_arxiv_2402_15886.gaussian, Nat.sub_zero]
      have ih := gaussian_pascal_rev n 0
      simp only [OMA.S_arxiv_2402_15886.gaussian, Nat.sub_zero] at ih
      have hg0 : OMA.S_arxiv_2402_15886.gaussian n 0 = 1 := by cases n <;> rfl
      rw [hg0] at ih ⊢
      have h1 : (Polynomial.X : Polynomial ℤ) ^ (n + 1) * 1 = Polynomial.X * Polynomial.X ^ n := by
        rw [mul_one, pow_succ']
      rw [h1]
      linear_combination ih
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      have ih1 := gaussian_pascal_rev n (k + 1)
      have ih2 := gaussian_pascal_rev n k
      by_cases hkn : k + 1 ≤ n
      · calc OMA.S_arxiv_2402_15886.gaussian (n + 2) (k + 2)
            = OMA.S_arxiv_2402_15886.gaussian (n + 1) (k + 2) +
                Polynomial.X ^ (n + 1 - (k + 1)) * OMA.S_arxiv_2402_15886.gaussian (n + 1) (k + 1) := rfl
          _ = (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian n (k + 2)) +
              Polynomial.X ^ (n - k) *
                (OMA.S_arxiv_2402_15886.gaussian n k +
                  Polynomial.X ^ (k + 1) * OMA.S_arxiv_2402_15886.gaussian n (k + 1)) := by
              rw [ih1, ih2, show n + 1 - (k + 1) = n - k by omega]
          _ = (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                Polynomial.X ^ (n - k) * OMA.S_arxiv_2402_15886.gaussian n k) +
              Polynomial.X ^ (k + 2) *
                (OMA.S_arxiv_2402_15886.gaussian n (k + 2) +
                  Polynomial.X ^ (n - (k + 1)) * OMA.S_arxiv_2402_15886.gaussian n (k + 1)) := by
              have hexp : Polynomial.X ^ (n - k) * (Polynomial.X ^ (k + 1) : Polynomial ℤ) =
                  Polynomial.X ^ (k + 2) * Polynomial.X ^ (n - (k + 1)) := by
                rw [← pow_add, ← pow_add]
                congr 1; omega
              calc (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                      Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian n (k + 2)) +
                    Polynomial.X ^ (n - k) *
                      (OMA.S_arxiv_2402_15886.gaussian n k +
                        Polynomial.X ^ (k + 1) * OMA.S_arxiv_2402_15886.gaussian n (k + 1))
                  = (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                      Polynomial.X ^ (n - k) * OMA.S_arxiv_2402_15886.gaussian n k) +
                    Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian n (k + 2) +
                    (Polynomial.X ^ (n - k) * Polynomial.X ^ (k + 1)) *
                      OMA.S_arxiv_2402_15886.gaussian n (k + 1) := by ring
                _ = (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                      Polynomial.X ^ (n - k) * OMA.S_arxiv_2402_15886.gaussian n k) +
                    Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian n (k + 2) +
                    (Polynomial.X ^ (k + 2) * Polynomial.X ^ (n - (k + 1))) *
                      OMA.S_arxiv_2402_15886.gaussian n (k + 1) := by rw [hexp]
                _ = _ := by ring
          _ = OMA.S_arxiv_2402_15886.gaussian (n + 1) (k + 1) +
                Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian (n + 1) (k + 2) := rfl
      · by_cases heq : k = n
        · subst heq
          rw [gaussian_self, gaussian_self, gaussian_eq_zero_of_gt (k + 1) (k + 2) (by omega)]
          simp
        · rw [gaussian_eq_zero_of_gt (n + 2) (k + 2) (by omega),
            gaussian_eq_zero_of_gt (n + 1) (k + 1) (by omega),
            gaussian_eq_zero_of_gt (n + 1) (k + 2) (by omega)]
          simp

private lemma gaussian_symm : ∀ n r : ℕ, r ≤ n →
    OMA.S_arxiv_2402_15886.gaussian n (n - r) = OMA.S_arxiv_2402_15886.gaussian n r
  | 0, r, hr => by
    have : r = 0 := by omega
    subst this; rfl
  | n + 1, 0, _ => by
    simp [OMA.S_arxiv_2402_15886.gaussian, gaussian_self]
  | n + 1, r + 1, hr => by
    by_cases hlast : r = n
    · subst hlast
      simp only [Nat.sub_self, OMA.S_arxiv_2402_15886.gaussian, pow_zero, one_mul, gaussian_self]
      rw [gaussian_eq_zero_of_gt r (r + 1) (by omega), zero_add]
    · have hsub : n + 1 - (r + 1) = (n - r - 1) + 1 := by omega
      rw [hsub, gaussian_pascal_rev]
      have h1 : OMA.S_arxiv_2402_15886.gaussian n (n - r - 1) =
          OMA.S_arxiv_2402_15886.gaussian n (r + 1) := by
        rw [show n - r - 1 = n - (r + 1) by omega]
        exact gaussian_symm n (r + 1) (by omega)
      have h2 : OMA.S_arxiv_2402_15886.gaussian n (n - r - 1 + 1) =
          OMA.S_arxiv_2402_15886.gaussian n r := by
        rw [show n - r - 1 + 1 = n - r by omega]
        exact gaussian_symm n r (by omega)
      rw [h1, h2, show n - r - 1 + 1 = n - r by omega]
      rfl

private lemma gaussianAt_eq_zero_of_lt (n : ℕ) (r : ℤ) (hr : r < 0) :
    OMA.S_arxiv_2402_15886.gaussianAt n r = 0 := by
  simp [OMA.S_arxiv_2402_15886.gaussianAt, hr]

private lemma gaussianAt_eq_zero_of_gt (n : ℕ) (r : ℤ) (hr : (n : ℤ) < r) :
    OMA.S_arxiv_2402_15886.gaussianAt n r = 0 := by
  unfold OMA.S_arxiv_2402_15886.gaussianAt
  split_ifs with h
  · rfl
  · exact gaussian_eq_zero_of_gt n r.toNat (by omega)

private lemma gaussianAt_zero (n : ℕ) : OMA.S_arxiv_2402_15886.gaussianAt n 0 = 1 := by
  cases n <;> simp [OMA.S_arxiv_2402_15886.gaussianAt, OMA.S_arxiv_2402_15886.gaussian]

private lemma gaussianAt_symm (n : ℕ) (r : ℤ) :
    OMA.S_arxiv_2402_15886.gaussianAt n ((n : ℤ) - r) = OMA.S_arxiv_2402_15886.gaussianAt n r := by
  by_cases hlt : r < 0
  · rw [gaussianAt_eq_zero_of_lt n r hlt, gaussianAt_eq_zero_of_gt n ((n : ℤ) - r) (by omega)]
  · by_cases hgt : (n : ℤ) < r
    · rw [gaussianAt_eq_zero_of_gt n r hgt, gaussianAt_eq_zero_of_lt n ((n : ℤ) - r) (by omega)]
    · unfold OMA.S_arxiv_2402_15886.gaussianAt
      rw [if_neg (by omega), if_neg hlt]
      rw [show ((n : ℤ) - r).toNat = n - r.toNat by omega]
      exact gaussian_symm n r.toNat (by omega)

private lemma gaussianAt_pascal_left (n : ℕ) (r : ℤ) :
    OMA.S_arxiv_2402_15886.gaussianAt (n + 1) r =
      OMA.S_arxiv_2402_15886.gaussianAt n r +
        Polynomial.X ^ ((n + 1 : ℤ) - r).toNat * OMA.S_arxiv_2402_15886.gaussianAt n (r - 1) := by
  by_cases hlt : r < 0
  · rw [gaussianAt_eq_zero_of_lt _ r hlt, gaussianAt_eq_zero_of_lt _ r hlt,
      gaussianAt_eq_zero_of_lt _ (r - 1) (by omega)]
    simp
  · by_cases h0 : r = 0
    · subst h0
      rw [gaussianAt_zero, gaussianAt_zero, gaussianAt_eq_zero_of_lt _ ((0 : ℤ) - 1) (by omega)]
      simp
    · by_cases hgt : (n + 1 : ℤ) < r
      · rw [gaussianAt_eq_zero_of_gt _ r (by omega), gaussianAt_eq_zero_of_gt _ r (by omega),
          gaussianAt_eq_zero_of_gt _ (r - 1) (by omega)]
        simp
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
        subst hk
        unfold OMA.S_arxiv_2402_15886.gaussianAt
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [show ((k : ℤ) + 1).toNat = k + 1 by omega,
          show ((k : ℤ) + 1 - 1).toNat = k by omega,
          show ((n + 1 : ℤ) - ((k : ℤ) + 1)).toNat = n - k by omega]
        rfl

private lemma gaussianAt_pascal_right (n : ℕ) (r : ℤ) :
    OMA.S_arxiv_2402_15886.gaussianAt (n + 1) r =
      OMA.S_arxiv_2402_15886.gaussianAt n (r - 1) +
        Polynomial.X ^ r.toNat * OMA.S_arxiv_2402_15886.gaussianAt n r := by
  have h := gaussianAt_pascal_left n (((n + 1 : ℕ) : ℤ) - r)
  rw [gaussianAt_symm (n + 1) r] at h
  have h1 : OMA.S_arxiv_2402_15886.gaussianAt n (((n + 1 : ℕ) : ℤ) - r) =
      OMA.S_arxiv_2402_15886.gaussianAt n (r - 1) := by
    rw [show ((n + 1 : ℕ) : ℤ) - r = (n : ℤ) - (r - 1) by push_cast; ring]
    exact gaussianAt_symm n (r - 1)
  have h2 : OMA.S_arxiv_2402_15886.gaussianAt n (((n + 1 : ℕ) : ℤ) - r - 1) =
      OMA.S_arxiv_2402_15886.gaussianAt n r := by
    rw [show ((n + 1 : ℕ) : ℤ) - r - 1 = (n : ℤ) - r by push_cast; ring]
    exact gaussianAt_symm n r
  rw [h1, h2, show (n + 1 : ℤ) - (((n + 1 : ℕ) : ℤ) - r) = r by push_cast; ring] at h
  exact h

private lemma sum_cancel_neg (B : ℤ) (f g : ℤ → Polynomial ℤ)
    (hmatch : ∀ j ∈ Finset.Icc (-B) B, f j = g (-j)) :
    ∑ j ∈ Finset.Icc (-B) B, (f j - g j) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    refine ⟨-b, ?_, by ring⟩
    simp only [Finset.mem_Icc] at hb ⊢
    omega
  · intro j hj
    exact hmatch j hj

private lemma sum_cancel_neg_sub_one (B : ℤ) (f g : ℤ → Polynomial ℤ)
    (hB : 0 ≤ B) (hfB : f B = 0) (hgB : g B = 0)
    (hmatch : ∀ j ∈ Finset.Icc (-B) (B - 1), f j = g (-j - 1)) :
    ∑ j ∈ Finset.Icc (-B) B, (f j - g j) = 0 := by
  have hsplit : Finset.Icc (-B) B = insert B (Finset.Icc (-B) (B - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : B ∉ Finset.Icc (-B) (B - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, hfB, hgB, sub_self, zero_add,
    Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij (fun j _ => -j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    refine ⟨-b - 1, ?_, by ring⟩
    simp only [Finset.mem_Icc] at hb ⊢
    omega
  · intro j hj
    exact hmatch j hj

-- Normalized K = 3, i = 1 family F(alpha, beta, N, M)
private def exp1 (α β : ℕ) (j : ℤ) : ℤ :=
  j * ((((3 * α : ℕ) : ℤ) + ((3 * β : ℕ) : ℤ)) * j + ((3 * β : ℕ) : ℤ) - ((α : ℤ) + (β : ℤ)))

private def exp2 (α β : ℕ) (j : ℤ) : ℤ :=
  (((3 * α : ℕ) : ℤ) + ((3 * β : ℕ) : ℤ)) * j ^ 2 +
    (((3 * β : ℕ) : ℤ) + ((α : ℤ) + (β : ℤ))) * j + (β : ℤ)

private noncomputable def term1 (α β N M : ℕ) (j : ℤ) : Polynomial ℤ :=
  Polynomial.X ^ (exp1 α β j).toNat *
      OMA.S_arxiv_2402_15886.gaussianAt (M + N) ((M : ℤ) - ((3 : ℕ) : ℤ) * j) -
    Polynomial.X ^ (exp2 α β j).toNat *
      OMA.S_arxiv_2402_15886.gaussianAt (M + N) ((M : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ))

private noncomputable def F (α β N M : ℕ) : Polynomial ℤ :=
  OMA.S_arxiv_2402_15886.borweinSum 3 1 N M (3 * α) (3 * β) α β

private lemma exp1_eq (α β : ℕ) (j : ℤ) :
    exp1 α β j = (α : ℤ) * j * (3 * j - 1) + (β : ℤ) * j * (3 * j + 2) := by
  unfold exp1; push_cast; ring

private lemma exp2_eq (α β : ℕ) (j : ℤ) :
    exp2 α β j = (α : ℤ) * j * (3 * j + 1) + (β : ℤ) * (j + 1) * (3 * j + 1) := by
  unfold exp2; push_cast; ring

private lemma exp1_nonneg (α β : ℕ) (j : ℤ) : 0 ≤ exp1 α β j := by
  rw [exp1_eq]
  have h1 : 0 ≤ j * (3 * j - 1) := by
    rcases le_or_gt 0 j with hj | hj
    · rcases eq_or_lt_of_le hj with rfl | hjpos
      · norm_num
      · nlinarith
    · have : j ≤ -1 := by omega
      nlinarith
  have h2 : 0 ≤ j * (3 * j + 2) := by
    rcases le_or_gt 0 j with hj | hj
    · nlinarith
    · have : j ≤ -1 := by omega
      nlinarith
  have ha : (0 : ℤ) ≤ α := Nat.cast_nonneg α
  have hb : (0 : ℤ) ≤ β := Nat.cast_nonneg β
  nlinarith

private lemma exp2_nonneg (α β : ℕ) (j : ℤ) : 0 ≤ exp2 α β j := by
  rw [exp2_eq]
  have h1 : 0 ≤ j * (3 * j + 1) := by
    rcases le_or_gt 0 j with hj | hj
    · nlinarith
    · have : j ≤ -1 := by omega
      nlinarith
  have h2 : 0 ≤ (j + 1) * (3 * j + 1) := by
    rcases le_or_gt (-1) j with hj | hj
    · rcases eq_or_lt_of_le hj with rfl | hjpos
      · norm_num
      · nlinarith
    · have : j ≤ -2 := by omega
      nlinarith
  have ha : (0 : ℤ) ≤ α := Nat.cast_nonneg α
  have hb : (0 : ℤ) ≤ β := Nat.cast_nonneg β
  nlinarith

private lemma term1_eq_zero_of_outside (α β N M : ℕ) (j : ℤ)
    (hj : j < -((N : ℤ) + (M : ℤ) + 1) ∨ ((N : ℤ) + (M : ℤ) + 1) < j) :
    term1 α β N M j = 0 := by
  unfold term1
  rcases hj with hlt | hgt
  · rw [gaussianAt_eq_zero_of_gt (M + N) _ (by omega),
      gaussianAt_eq_zero_of_gt (M + N) _ (by omega)]
    simp
  · rw [gaussianAt_eq_zero_of_lt (M + N) _ (by omega),
      gaussianAt_eq_zero_of_lt (M + N) _ (by omega)]
    simp

private lemma F_eq_sum_of_le (α β N M : ℕ) (B : ℤ) (hB : (N : ℤ) + (M : ℤ) + 1 ≤ B) :
    F α β N M = ∑ j ∈ Finset.Icc (-B) B, term1 α β N M j := by
  have hbase : F α β N M =
      ∑ j ∈ Finset.Icc (-((N : ℤ) + (M : ℤ) + 1)) ((N : ℤ) + (M : ℤ) + 1),
        term1 α β N M j := rfl
  rw [hbase]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hjB hjnot
    simp only [Finset.mem_Icc] at hjB hjnot
    exact term1_eq_zero_of_outside α β N M j (by omega)

-- Duality between i = 2 and i = 1
private lemma borweinSum_two_eq_F (α β N M : ℕ) :
    OMA.S_arxiv_2402_15886.borweinSum 3 2 N M (3 * α) (3 * β) (2 * α) (2 * β) = F β α M N := by
  unfold F OMA.S_arxiv_2402_15886.borweinSum
  dsimp only
  set B : ℤ := (N : ℤ) + (M : ℤ) + 1
  have hB_eq : (M : ℤ) + (N : ℤ) + 1 = B := by omega
  rw [hB_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro a _ b _ hab
      omega
    · intro b hb
      refine ⟨-b, ?_, by ring⟩
      simp only [Finset.mem_Icc] at hb ⊢
      omega
    · intro j _
      have hexp :
          j * ((((3 * α : ℕ) : ℤ) + ((3 * β : ℕ) : ℤ)) * j + ((3 * β : ℕ) : ℤ) -
              (((2 * α : ℕ) : ℤ) + ((2 * β : ℕ) : ℤ))) =
          (-j) * ((((3 * β : ℕ) : ℤ) + ((3 * α : ℕ) : ℤ)) * (-j) + ((3 * α : ℕ) : ℤ) -
              ((β : ℤ) + (α : ℤ))) := by
        push_cast; ring
      rw [hexp, Nat.add_comm M N, ← gaussianAt_symm (N + M) ((N : ℤ) - ((3 : ℕ) : ℤ) * (-j))]
      congr 2; push_cast; ring
  · have hsplit : Finset.Icc (-B) B = insert B (Finset.Icc (-B) (B - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : B ∉ Finset.Icc (-B) (B - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    have hzL : OMA.S_arxiv_2402_15886.gaussianAt (M + N)
        ((M : ℤ) - ((3 : ℕ) : ℤ) * B - ((2 : ℕ) : ℤ)) = 0 :=
      gaussianAt_eq_zero_of_lt _ _ (by omega)
    have hzR : OMA.S_arxiv_2402_15886.gaussianAt (N + M)
        ((N : ℤ) - ((3 : ℕ) : ℤ) * B - ((1 : ℕ) : ℤ)) = 0 :=
      gaussianAt_eq_zero_of_lt _ _ (by omega)
    rw [hzL, hzR, mul_zero, mul_zero, zero_add, zero_add]
    refine Finset.sum_bij (fun j _ => -j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro a _ b _ hab
      omega
    · intro b hb
      refine ⟨-b - 1, ?_, by ring⟩
      simp only [Finset.mem_Icc] at hb ⊢
      omega
    · intro j _
      have hexp :
          (((3 * α : ℕ) : ℤ) + ((3 * β : ℕ) : ℤ)) * j ^ 2 +
              (((3 * β : ℕ) : ℤ) + (((2 * α : ℕ) : ℤ) + ((2 * β : ℕ) : ℤ))) * j +
              ((2 * β : ℕ) : ℤ) =
          (((3 * β : ℕ) : ℤ) + ((3 * α : ℕ) : ℤ)) * (-j - 1) ^ 2 +
              (((3 * α : ℕ) : ℤ) + ((β : ℤ) + (α : ℤ))) * (-j - 1) + (α : ℤ) := by
        push_cast; ring
      rw [hexp, Nat.add_comm M N,
        ← gaussianAt_symm (N + M) ((N : ℤ) - ((3 : ℕ) : ℤ) * (-j - 1) - ((1 : ℕ) : ℤ))]
      congr 2; push_cast; ring

-- Base case M = 0 (for N <= 1) and boundary zero lines
private lemma F_M_zero (α β N : ℕ) (hN : N ≤ 1) : F α β N 0 = 1 := by
  have hbase : F α β N 0 =
      ∑ j ∈ Finset.Icc (-((N : ℤ) + ((0 : ℕ) : ℤ) + 1)) ((N : ℤ) + ((0 : ℕ) : ℤ) + 1),
        term1 α β N 0 j := rfl
  rw [hbase]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-((N : ℤ) + ((0 : ℕ) : ℤ) + 1))
      ((N : ℤ) + ((0 : ℕ) : ℤ) + 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.sum_eq_single (0 : ℤ)]
  · unfold term1
    have he1 : exp1 α β 0 = 0 := by rw [exp1_eq]; ring
    rw [he1, Int.toNat_zero, pow_zero, one_mul]
    simp only [Nat.cast_zero, zero_add, mul_zero, sub_zero]
    rw [gaussianAt_zero, gaussianAt_eq_zero_of_lt N _ (by omega), mul_zero, sub_zero]
  · intro j _ hj0
    unfold term1
    simp only [Nat.cast_zero, zero_add]
    by_cases hpos : 0 < j
    · rw [gaussianAt_eq_zero_of_lt N ((0 : ℤ) - ((3 : ℕ) : ℤ) * j) (by omega),
        gaussianAt_eq_zero_of_lt N ((0 : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ)) (by omega)]
      simp
    · rw [gaussianAt_eq_zero_of_gt N ((0 : ℤ) - ((3 : ℕ) : ℤ) * j) (by omega),
        gaussianAt_eq_zero_of_gt N ((0 : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ)) (by omega)]
      simp
  · intro h; exact absurd h0mem h

private lemma F_zero_right (α m : ℕ) : F α 0 m (m + 1) = 0 := by
  set B : ℤ := (m : ℤ) + ((m + 1 : ℕ) : ℤ) + 1
  rw [F_eq_sum_of_le α 0 m (m + 1) B (le_refl B)]
  refine sum_cancel_neg B _ _ (fun j _ => ?_)
  have hexp : exp1 α 0 j = exp2 α 0 (-j) := by
    rw [exp1_eq, exp2_eq]; push_cast; ring
  rw [hexp, ← gaussianAt_symm (m + 1 + m) (((m + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * (-j) - ((1 : ℕ) : ℤ))]
  congr 2; push_cast; ring

private lemma F_zero_left (β m : ℕ) : F 0 β (m + 2) m = 0 := by
  set B : ℤ := ((m + 2 : ℕ) : ℤ) + (m : ℤ) + 1
  rw [F_eq_sum_of_le 0 β (m + 2) m B (le_refl B)]
  refine sum_cancel_neg_sub_one B _ _ (by omega) ?_ ?_ (fun j _ => ?_)
  · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
  · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
  · have hexp : exp1 0 β j = exp2 0 β (-j - 1) := by
      rw [exp1_eq, exp2_eq]; push_cast; ring
    rw [hexp, ← gaussianAt_symm (m + (m + 2)) ((m : ℤ) - ((3 : ℕ) : ℤ) * (-j - 1) - ((1 : ℕ) : ℤ))]
    congr 2; push_cast; ring

-- q-Pascal shift identities for F
private lemma term1_pascal_left (α β N M : ℕ) (j : ℤ) :
    term1 (α + 1) β (N + 1) (M + 1) j =
      term1 (α + 1) β N (M + 1) j +
        Polynomial.X ^ (N + 1) * term1 α (β + 1) (N + 1) M j := by
  unfold term1
  have hsum : (M + 1) + (N + 1) = (M + N + 1) + 1 := by omega
  have hsumA : M + N + 1 = (M + 1) + N := by omega
  have hsumB : M + N + 1 = M + (N + 1) := by omega
  rw [hsum, gaussianAt_pascal_left (M + N + 1), gaussianAt_pascal_left (M + N + 1)]
  have hr1 : ((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - 1 = (M : ℤ) - ((3 : ℕ) : ℤ) * j := by
    push_cast; ring
  have hr2 : ((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ) - 1 =
      (M : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ) := by
    push_cast; ring
  have hm1 :
      Polynomial.X ^ (exp1 (α + 1) β j).toNat *
          (Polynomial.X ^ ((((M + N + 1 : ℕ) + 1 : ℤ) - (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j))).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt (M + N + 1) (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - 1)) =
        Polynomial.X ^ (N + 1) *
          (Polynomial.X ^ (exp1 α (β + 1) j).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt (M + (N + 1)) ((M : ℤ) - ((3 : ℕ) : ℤ) * j)) := by
    rw [hsumB, hr1]
    by_cases hgt : ((M + (N + 1) : ℕ) : ℤ) < (M : ℤ) - ((3 : ℕ) : ℤ) * j
    · rw [gaussianAt_eq_zero_of_gt _ _ hgt]; simp
    · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg (exp1_nonneg _ _ _), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (exp1_nonneg _ _ _), exp1_eq, exp1_eq]
      push_cast; ring
  have hm2 :
      Polynomial.X ^ (exp2 (α + 1) β j).toNat *
          (Polynomial.X ^ ((((M + N + 1 : ℕ) + 1 : ℤ) -
              (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ)))).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt (M + N + 1)
              (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ) - 1)) =
        Polynomial.X ^ (N + 1) *
          (Polynomial.X ^ (exp2 α (β + 1) j).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt (M + (N + 1))
              ((M : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ))) := by
    rw [hsumB, hr2]
    by_cases hgt : ((M + (N + 1) : ℕ) : ℤ) < (M : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ)
    · rw [gaussianAt_eq_zero_of_gt _ _ hgt]; simp
    · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg (exp2_nonneg _ _ _), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (exp2_nonneg _ _ _), exp2_eq, exp2_eq]
      push_cast; ring
  rw [mul_add (Polynomial.X ^ (exp1 (α + 1) β j).toNat),
    mul_add (Polynomial.X ^ (exp2 (α + 1) β j).toNat), hm1, hm2]
  rw [hsumA]
  ring

private lemma pascal_left (α β N M : ℕ) :
    F (α + 1) β (N + 1) (M + 1) =
      F (α + 1) β N (M + 1) + Polynomial.X ^ (N + 1) * F α (β + 1) (N + 1) M := by
  set B : ℤ := ((N + 1 : ℕ) : ℤ) + ((M + 1 : ℕ) : ℤ) + 1
  rw [F_eq_sum_of_le (α + 1) β (N + 1) (M + 1) B (le_refl B),
    F_eq_sum_of_le (α + 1) β N (M + 1) B (by omega),
    F_eq_sum_of_le α (β + 1) (N + 1) M B (by omega),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => term1_pascal_left α β N M j)

private lemma term1_pascal_right (α β N M : ℕ) (j : ℤ) :
    term1 α (β + 1) (N + 1) (M + 1) j =
      term1 α (β + 1) (N + 1) M j +
        Polynomial.X ^ (M + 1) * term1 (α + 1) β N (M + 1) j := by
  unfold term1
  have hsum : (M + 1) + (N + 1) = (M + N + 1) + 1 := by omega
  have hsumA : M + N + 1 = M + (N + 1) := by omega
  have hsumB : M + N + 1 = (M + 1) + N := by omega
  rw [hsum, gaussianAt_pascal_right (M + N + 1), gaussianAt_pascal_right (M + N + 1)]
  have hr1 : ((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - 1 = (M : ℤ) - ((3 : ℕ) : ℤ) * j := by
    push_cast; ring
  have hr2 : ((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ) - 1 =
      (M : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ) := by
    push_cast; ring
  have hm1 :
      Polynomial.X ^ (exp1 α (β + 1) j).toNat *
          (Polynomial.X ^ (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt (M + N + 1) (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j)) =
        Polynomial.X ^ (M + 1) *
          (Polynomial.X ^ (exp1 (α + 1) β j).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt ((M + 1) + N)
              (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j)) := by
    rw [hsumB]
    by_cases hlt : ((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j < 0
    · rw [gaussianAt_eq_zero_of_lt _ _ hlt]; simp
    · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg (exp1_nonneg _ _ _), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (exp1_nonneg _ _ _), exp1_eq, exp1_eq]
      push_cast; ring
  have hm2 :
      Polynomial.X ^ (exp2 α (β + 1) j).toNat *
          (Polynomial.X ^ (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ)).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt (M + N + 1)
              (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ))) =
        Polynomial.X ^ (M + 1) *
          (Polynomial.X ^ (exp2 (α + 1) β j).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt ((M + 1) + N)
              (((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ))) := by
    rw [hsumB]
    by_cases hlt : ((M + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * j - ((1 : ℕ) : ℤ) < 0
    · rw [gaussianAt_eq_zero_of_lt _ _ hlt]; simp
    · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg (exp2_nonneg _ _ _), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (exp2_nonneg _ _ _), exp2_eq, exp2_eq]
      push_cast; ring
  rw [mul_add (Polynomial.X ^ (exp1 α (β + 1) j).toNat),
    mul_add (Polynomial.X ^ (exp2 α (β + 1) j).toNat), hm1, hm2, hr1, hr2, hsumA]
  ring

private lemma pascal_right (α β N M : ℕ) :
    F α (β + 1) (N + 1) (M + 1) =
      F α (β + 1) (N + 1) M + Polynomial.X ^ (M + 1) * F (α + 1) β N (M + 1) := by
  set B : ℤ := ((N + 1 : ℕ) : ℤ) + ((M + 1 : ℕ) : ℤ) + 1
  rw [F_eq_sum_of_le α (β + 1) (N + 1) (M + 1) B (le_refl B),
    F_eq_sum_of_le α (β + 1) (N + 1) M B (by omega),
    F_eq_sum_of_le (α + 1) β N (M + 1) B (by omega),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => term1_pascal_right α β N M j)

-- Closed-form evaluations for alpha + beta = 1 (totalK = 3)
private lemma family_sum_one : ∀ m : ℕ,
    F 1 0 m m = Polynomial.X ^ (m * m) ∧
    F 1 0 (m + 1) m = Polynomial.X ^ (m * m) ∧
    F 0 1 m m = Polynomial.X ^ (m * (m - 1)) ∧
    F 0 1 (m + 1) m = Polynomial.X ^ (m * (m + 1))
  | 0 => by
    simp only [zero_add, mul_zero, pow_zero]
    exact ⟨F_M_zero 1 0 0 (by omega), F_M_zero 1 0 1 (by omega),
      F_M_zero 0 1 0 (by omega), F_M_zero 0 1 1 (by omega)⟩
  | m + 1 => by
    obtain ⟨_, _, _, ih4⟩ := family_sum_one m
    have h1 : F 1 0 (m + 1) (m + 1) = Polynomial.X ^ ((m + 1) * (m + 1)) := by
      rw [pascal_left 0 0 m m, F_zero_right 1 m, zero_add, ih4, ← pow_add]
      congr 1; ring
    have h2 : F 0 1 (m + 2) (m + 1) = Polynomial.X ^ ((m + 1) * (m + 2)) := by
      rw [pascal_right 0 0 (m + 1) m, F_zero_left 1 m, zero_add, h1, ← pow_add]
      congr 1; ring
    have h3 : F 0 1 (m + 1) (m + 1) = Polynomial.X ^ ((m + 1) * (m + 1 - 1)) := by
      rw [pascal_right 0 0 m m, F_zero_right 1 m, mul_zero, add_zero, ih4, Nat.add_sub_cancel]
      congr 1; ring
    have h4 : F 1 0 (m + 2) (m + 1) = Polynomial.X ^ ((m + 1) * (m + 1)) := by
      rw [pascal_left 0 0 (m + 1) m, F_zero_left 1 m, mul_zero, add_zero, h1]
    exact ⟨h1, h4, h3, h2⟩

-- Closed-form evaluations for alpha + beta = 2 (totalK = 6)
private lemma family_sum_two : ∀ m : ℕ,
    F 1 1 m m = 1 ∧
    F 1 1 (m + 1) m = 1 ∧
    F 2 0 m m = Polynomial.X ^ m ∧
    F 0 2 (m + 1) m = Polynomial.X ^ m
  | 0 => by
    simp only [zero_add, pow_zero]
    exact ⟨F_M_zero 1 1 0 (by omega), F_M_zero 1 1 1 (by omega),
      F_M_zero 2 0 0 (by omega), F_M_zero 0 2 1 (by omega)⟩
  | m + 1 => by
    obtain ⟨_, ih2, _, _⟩ := family_sum_two m
    have h1 : F 1 1 (m + 1) (m + 1) = 1 := by
      rw [pascal_right 1 0 m m, F_zero_right 2 m, mul_zero, add_zero, ih2]
    have h2 : F 1 1 (m + 2) (m + 1) = 1 := by
      rw [pascal_left 0 1 (m + 1) m, F_zero_left 2 m, mul_zero, add_zero, h1]
    have h3 : F 2 0 (m + 1) (m + 1) = Polynomial.X ^ (m + 1) := by
      rw [pascal_left 1 0 m m, F_zero_right 2 m, zero_add, ih2, mul_one]
    have h4 : F 0 2 (m + 2) (m + 1) = Polynomial.X ^ (m + 1) := by
      rw [pascal_right 0 1 (m + 1) m, F_zero_left 2 m, zero_add, h1, mul_one]
    exact ⟨h1, h2, h3, h4⟩

private lemma coeff_X_pow_nonneg (k d : ℕ) :
    0 ≤ ((Polynomial.X : Polynomial ℤ) ^ k).coeff d := by
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

private lemma coeff_one_nonneg (d : ℕ) :
    0 ≤ (1 : Polynomial ℤ).coeff d := by
  rw [Polynomial.coeff_one]
  split_ifs <;> norm_num

private lemma F_coeff_nonneg (α β N M : ℕ)
    (hlo : 1 ≤ α + β) (hhi : α + β ≤ 2)
    (hglo : (β : ℤ) ≤ (N : ℤ) - (M : ℤ) + 1)
    (hghi : (N : ℤ) - (M : ℤ) + 1 + (α : ℤ) ≤ 3)
    (d : ℕ) :
    0 ≤ (F α β N M).coeff d := by
  have hab : (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) ∨
      (α = 2 ∧ β = 0) ∨ (α = 1 ∧ β = 1) ∨ (α = 0 ∧ β = 2) := by omega
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hNM : M = N + 1 ∨ N = M ∨ N = M + 1 := by omega
    rcases hNM with rfl | rfl | rfl
    · rw [F_zero_right 1 N, Polynomial.coeff_zero]
    · rw [(family_sum_one N).1]; exact coeff_X_pow_nonneg _ d
    · rw [(family_sum_one M).2.1]; exact coeff_X_pow_nonneg _ d
  · have hNM : N = M ∨ N = M + 1 ∨ N = M + 2 := by omega
    rcases hNM with rfl | rfl | rfl
    · rw [(family_sum_one N).2.2.1]; exact coeff_X_pow_nonneg _ d
    · rw [(family_sum_one M).2.2.2]; exact coeff_X_pow_nonneg _ d
    · rw [F_zero_left 1 M, Polynomial.coeff_zero]
  · have hNM : M = N + 1 ∨ N = M := by omega
    rcases hNM with rfl | rfl
    · rw [F_zero_right 2 N, Polynomial.coeff_zero]
    · rw [(family_sum_two N).2.2.1]; exact coeff_X_pow_nonneg _ d
  · have hNM : N = M ∨ N = M + 1 := by omega
    rcases hNM with rfl | rfl
    · rw [(family_sum_two N).1]; exact coeff_one_nonneg d
    · rw [(family_sum_two M).2.1]; exact coeff_one_nonneg d
  · have hNM : N = M + 1 ∨ N = M + 2 := by omega
    rcases hNM with rfl | rfl
    · rw [(family_sum_two M).2.2.2]; exact coeff_X_pow_nonneg _ d
    · rw [F_zero_left 2 M, Polynomial.coeff_zero]

theorem main : OMA.R_arxiv_2402_15886_R1.H1 := by
  intro i N M alphaK betaK alphaI betaI hi0 hi3 _ _ ha hb hlo hhi gap hgap_lo hgap_hi d
  have hi : i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl
  · have hdiv : alphaK = 3 * alphaI ∧ betaK = 3 * betaI := by omega
    rcases hdiv with ⟨rfl, rfl⟩
    exact F_coeff_nonneg alphaI betaI N M (by omega) (by omega) (by omega) (by omega) d
  · obtain ⟨α, rfl, rfl⟩ : ∃ α : ℕ, alphaK = 3 * α ∧ alphaI = 2 * α := ⟨alphaK / 3, by omega, by omega⟩
    obtain ⟨β, rfl, rfl⟩ : ∃ β : ℕ, betaK = 3 * β ∧ betaI = 2 * β := ⟨betaK / 3, by omega, by omega⟩
    rw [borweinSum_two_eq_F α β N M]
    exact F_coeff_nonneg β α M N (by omega) (by omega) (by omega) (by omega) d

end OMA.P_arxiv_2402_15886_R1_H1

theorem OMA.solution : OMA.R_arxiv_2402_15886_R1.H1 :=
  OMA.P_arxiv_2402_15886_R1_H1.main
