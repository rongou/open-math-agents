import OMAReductions.R_arxiv_2406_19715_R1

-- Credit: @longvvy

open scoped TensorProduct BigOperators
open OMA.S_arxiv_2406_19715 OMA.R_arxiv_2406_19715_R1

namespace Arxiv240619715H2Proof

private lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> simp [sign]

private noncomputable def bosonAction {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    Commuting n →ₐ[ℂ] Commuting n :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (sign (s i)) * MvPolynomial.X (σ i))

private lemma signedAction_tmul_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (p : Commuting n) :
    signedAction σ s (p ⊗ₜ[ℂ] (1 : Anticommuting n)) =
      (bosonAction σ s p) ⊗ₜ[ℂ] (1 : Anticommuting n) := by
  simp only [signedAction, Algebra.TensorProduct.map_tmul, map_one]
  rfl

private lemma constantTerm_tmul_one {n : ℕ} (p : Commuting n) :
    constantTerm n (p ⊗ₜ[ℂ] (1 : Anticommuting n)) =
      MvPolynomial.aeval (fun _ : Fin n => (0 : ℂ)) p := by
  dsimp only [constantTerm]
  erw [Algebra.TensorProduct.lift_tmul]
  simp

private noncomputable def charPoly (n : ℕ) : Polynomial (Commuting n) :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j ^ 2))

private lemma charPoly_eval_sq {n : ℕ} (i : Fin n) :
    (charPoly n).eval (MvPolynomial.X i ^ 2) = 0 := by
  simp only [charPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma charPoly_natDegree_le (n : ℕ) : (charPoly n).natDegree ≤ n := by
  unfold charPoly
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (Polynomial.X - Polynomial.C (MvPolynomial.X j ^ 2) : Polynomial (Commuting n)).natDegree ≤ 1 :=
    fun j _ => Polynomial.natDegree_X_sub_C_le _
  exact (Finset.sum_le_sum hle).trans (by simp)

private lemma charPoly_coeff_self (n : ℕ) : (charPoly n).coeff n = 1 := by
  unfold charPoly
  have hmonic : (∏ j : Fin n,
      (Polynomial.X - Polynomial.C (MvPolynomial.X j ^ 2) : Polynomial (Commuting n))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hdeg : (∏ j : Fin n,
      (Polynomial.X - Polynomial.C (MvPolynomial.X j ^ 2) : Polynomial (Commuting n))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hlc := hmonic.leadingCoeff
  rw [Polynomial.leadingCoeff, hdeg] at hlc
  exact hlc

private lemma charPoly_map_eval_zero (n : ℕ) :
    (charPoly n).map (MvPolynomial.aeval (fun _ : Fin n => (0 : ℂ))).toRingHom =
      Polynomial.X ^ n := by
  unfold charPoly
  rw [Polynomial.map_prod]
  simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

private lemma charPoly_map_bosonAction {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    (charPoly n).map (bosonAction σ s).toRingHom = charPoly n := by
  unfold charPoly
  rw [Polynomial.map_prod]
  have hterm : ∀ j : Fin n,
      (Polynomial.X - Polynomial.C (MvPolynomial.X j ^ 2) : Polynomial (Commuting n)).map
          (bosonAction σ s).toRingHom =
        Polynomial.X - Polynomial.C (MvPolynomial.X (σ j) ^ 2) := by
    intro j
    have hj : (bosonAction σ s).toRingHom (MvPolynomial.X j ^ 2) = MvPolynomial.X (σ j) ^ 2 := by
      change bosonAction σ s (MvPolynomial.X j ^ 2) = MvPolynomial.X (σ j) ^ 2
      dsimp only [bosonAction]
      rw [map_pow, MvPolynomial.aeval_X, mul_pow, ← map_pow, sign_sq, map_one, one_mul]
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hj]
  simp_rw [hterm]
  exact Fintype.prod_equiv σ _
    (fun j => (Polynomial.X - Polynomial.C (MvPolynomial.X j ^ 2) : Polynomial (Commuting n)))
    (fun _ => rfl)

end Arxiv240619715H2Proof

theorem OMA.solution : OMA.R_arxiv_2406_19715_R1.H2 := by
  intro n
  refine Submodule.span_le.mpr ?_
  rintro z ⟨i, a, b, rfl⟩
  have hpoly : (Arxiv240619715H2Proof.charPoly n).eval (MvPolynomial.X i ^ 2) = 0 :=
    Arxiv240619715H2Proof.charPoly_eval_sq i
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
    (Arxiv240619715H2Proof.charPoly_natDegree_le n))] at hpoly
  rw [Finset.sum_range_succ, Arxiv240619715H2Proof.charPoly_coeff_self n, one_mul,
    ← pow_mul] at hpoly
  have hpow : (MvPolynomial.X i : Commuting n) ^ (2 * n) =
      - ∑ k ∈ Finset.range n, (MvPolynomial.X i : Commuting n) ^ (2 * k) *
        (Arxiv240619715H2Proof.charPoly n).coeff k := by
    have hsum : ∑ k ∈ Finset.range n, (Arxiv240619715H2Proof.charPoly n).coeff k *
        ((MvPolynomial.X i : Commuting n) ^ 2) ^ k =
        ∑ k ∈ Finset.range n, (MvPolynomial.X i : Commuting n) ^ (2 * k) *
          (Arxiv240619715H2Proof.charPoly n).coeff k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hsum] at hpoly
    exact eq_neg_of_add_eq_zero_right hpoly
  have hmem_k : ∀ k ∈ Finset.range n,
      a * (((MvPolynomial.X i : Commuting n) ^ (2 * k) *
        (Arxiv240619715H2Proof.charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n)) * b ∈
      invariantRelations n := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    let fk : SuperPolynomial n :=
      ((Arxiv240619715H2Proof.charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n)
    have hconst : constantTerm n fk = 0 := by
      rw [Arxiv240619715H2Proof.constantTerm_tmul_one]
      have hcoeff : (MvPolynomial.aeval (fun _ : Fin n => (0 : ℂ)))
          ((Arxiv240619715H2Proof.charPoly n).coeff k) =
          ((Arxiv240619715H2Proof.charPoly n).map
            (MvPolynomial.aeval (fun _ : Fin n => (0 : ℂ))).toRingHom).coeff k := by
        rw [Polynomial.coeff_map]; rfl
      rw [hcoeff, Arxiv240619715H2Proof.charPoly_map_eval_zero n, Polynomial.coeff_X_pow]
      simp [hk_lt.ne]
    have hinv : ∀ (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool), signedAction σ s fk = fk := by
      intro σ s
      rw [Arxiv240619715H2Proof.signedAction_tmul_one]
      congr 1
      have hcoeff : (Arxiv240619715H2Proof.bosonAction σ s)
          ((Arxiv240619715H2Proof.charPoly n).coeff k) =
          ((Arxiv240619715H2Proof.charPoly n).map
            (Arxiv240619715H2Proof.bosonAction σ s).toRingHom).coeff k := by
        rw [Polynomial.coeff_map]; rfl
      rw [hcoeff, Arxiv240619715H2Proof.charPoly_map_bosonAction σ s]
    have htmul : ((MvPolynomial.X i : Commuting n) ^ (2 * k) *
        (Arxiv240619715H2Proof.charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n) =
        (((MvPolynomial.X i : Commuting n) ^ (2 * k)) ⊗ₜ[ℂ] (1 : Anticommuting n)) * fk := by
      dsimp only [fk]
      erw [Algebra.TensorProduct.tmul_mul_tmul]
      rw [mul_one]
    have hfac : a * (((MvPolynomial.X i : Commuting n) ^ (2 * k) *
        (Arxiv240619715H2Proof.charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n)) * b =
        (a * (((MvPolynomial.X i : Commuting n) ^ (2 * k)) ⊗ₜ[ℂ] (1 : Anticommuting n))) * fk * b := by
      simp only [htmul, mul_assoc]
    rw [hfac]
    exact Submodule.subset_span ⟨_, b, fk, hconst, hinv, rfl⟩
  have hsum_mem : a * (((MvPolynomial.X i : Commuting n) ^ (2 * n)) ⊗ₜ[ℂ]
      (1 : Anticommuting n)) * b =
      - ∑ k ∈ Finset.range n, a * (((MvPolynomial.X i : Commuting n) ^ (2 * k) *
        (Arxiv240619715H2Proof.charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n)) * b := by
    have hsum_tmul : (∑ k ∈ Finset.range n, (MvPolynomial.X i : Commuting n) ^ (2 * k) *
        (Arxiv240619715H2Proof.charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n) =
        ∑ k ∈ Finset.range n, ((MvPolynomial.X i : Commuting n) ^ (2 * k) *
          (Arxiv240619715H2Proof.charPoly n).coeff k) ⊗ₜ[ℂ] (1 : Anticommuting n) :=
      TensorProduct.sum_tmul _ _ _
    rw [hpow, TensorProduct.neg_tmul, hsum_tmul]
    have hmn : ∀ x : SuperPolynomial n, a * -x = -(a * x) := fun x => mul_neg a x
    have hnm : ∀ x : SuperPolynomial n, -x * b = -(x * b) := fun x => neg_mul x b
    rw [hmn, hnm, Finset.mul_sum, Finset.sum_mul]
  change a * (((MvPolynomial.X i : Commuting n) ^ (2 * n)) ⊗ₜ[ℂ] (1 : Anticommuting n)) * b ∈
    invariantRelations n
  rw [hsum_mem]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ hmem_k)
