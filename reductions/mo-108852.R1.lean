import OMAStatements.S_mo_108852

-- Credit: @bigdegenenergy.

namespace OMA.R_mo_108852_R1

open OMA.S_mo_108852 (Subsets additiveCompound companion chernPoly)
open scoped BigOperators

/-- An invertible intertwiner induces an invertible intertwiner on additive compounds.
Use the matrix of its k-by-k minors, by Cauchy–Binet applied to the
polynomial matrix identity `(I + X A) P = P (I + X B)`. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] (n k : ℕ) (A B : Matrix (Fin n) (Fin n) R)
    (P : (Matrix (Fin n) (Fin n) R)ˣ),
    A * P.val = P.val * B →
    ∃ U : (Matrix (Subsets n k) (Subsets n k) R)ˣ,
      additiveCompound k A * U.val = U.val * additiveCompound k B

/-- For a lower triangular matrix, the subset weight (sum of indices) strictly
increases at every nonzero off-diagonal entry of the additive compound. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] (n k : ℕ) (B : Matrix (Fin n) (Fin n) R),
    B.IsLowerTriangular →
    (∀ S : Subsets n k, additiveCompound k B S S = ∑ i ∈ S.val, B i i) ∧
    (∀ S T : Subsets n k, S ≠ T → (∑ i ∈ S.val, i.val) ≤ (∑ i ∈ T.val, i.val) →
      additiveCompound k B S T = 0)

/-- Change from monomials to the monic Newton polynomials
`∏_{i<j} (X - C (x i))` to triangularize the companion matrix over the base ring. -/
def H3 : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (x : Fin n → R),
    ∃ (P : (Matrix (Fin n) (Fin n) R)ˣ) (B : Matrix (Fin n) (Fin n) R),
      B.IsLowerTriangular ∧ (∀ i, B i i = x i) ∧
      companion n (chernPoly x).coeff * P.val = P.val * B

lemma det_of_weight {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (w : ι → ℕ)
    (h : ∀ i j, i ≠ j → w i ≤ w j → M i j = 0) : M.det = ∏ i, M i i := by
  classical
  rw [Matrix.det_apply]
  trans Equiv.Perm.sign (1 : Equiv.Perm ι) • ∏ i, M ((1 : Equiv.Perm ι) i) i
  · apply Finset.sum_eq_single 1
    · intro σ _ hσ
      obtain ⟨j, hj, hw⟩ : ∃ j, σ j ≠ j ∧ w (σ j) ≤ w j := by
        by_contra! hn
        have hle : ∀ i, w i ≤ w (σ i) := fun i => by
          by_cases hi : σ i = i
          · rw [hi]
          · exact (hn i hi).le
        have hex : ∃ i, σ i ≠ i := by
          by_contra! he
          exact hσ (Equiv.ext he)
        obtain ⟨i, hi⟩ := hex
        have hh := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hle i)
          ⟨i, Finset.mem_univ i, hn i hi⟩
        exact (not_lt_of_ge ((Equiv.sum_comp σ w).le)) hh
      have hz : (∏ i, M (σ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (h (σ j) j hj hw)
      rw [hz, smul_zero]
    · simp
  · simp

private lemma det_pencil_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B : Matrix ι ι R) (U : (Matrix ι ι R)ˣ) (h : A * U.val = U.val * B) :
    Matrix.det (1 + (Polynomial.X : Polynomial R) • A.map Polynomial.C) =
      Matrix.det (1 + (Polynomial.X : Polynomial R) • B.map Polynomial.C) := by
  let W := (Polynomial.C : R →+* Polynomial R).mapMatrix U.val
  have hw : IsUnit W := U.isUnit.map (Polynomial.C : R →+* Polynomial R).mapMatrix
  have hm := congrArg ((Polynomial.C : R →+* Polynomial R).mapMatrix) h
  change (A * U.val).map Polynomial.C = (U.val * B).map Polynomial.C at hm
  rw [Matrix.map_mul, Matrix.map_mul] at hm
  change A.map Polynomial.C * W = W * B.map Polynomial.C at hm
  have he : (1 + (Polynomial.X : Polynomial R) • A.map Polynomial.C) * W =
      W * (1 + (Polynomial.X : Polynomial R) • B.map Polynomial.C) := by
    rw [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hm]
  have hd := congrArg Matrix.det he
  simp only [Matrix.det_mul] at hd
  rw [mul_comm W.det] at hd
  exact (hw.map Matrix.detMonoidHom).mul_right_cancel hd

private lemma pencil_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    (1 + (Polynomial.X : Polynomial R) • A.map Polynomial.C) =
      Matrix.of (fun i j => (if i = j then 1 else 0) + Polynomial.X * Polynomial.C (A i j)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    smul_eq_mul]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_108852.main := by
  classical
  intro h1 h2 h3 R _ n k x
  dsimp only
  obtain ⟨P, B, hB, hdiag, hP⟩ := h3 R n x
  obtain ⟨U, hU⟩ := h1 R n k _ B P hP
  obtain ⟨hd, hz⟩ := h2 R n k B hB
  calc
    _ = Matrix.det (1 + (Polynomial.X : Polynomial R) •
        (additiveCompound k (companion n (chernPoly x).coeff)).map Polynomial.C) :=
      congrArg Matrix.det (pencil_apply _).symm
    _ = Matrix.det (1 + (Polynomial.X : Polynomial R) • (additiveCompound k B).map Polynomial.C) :=
      det_pencil_eq _ _ U hU
    _ = _ := by
      rw [pencil_apply, det_of_weight _ (fun S : Subsets n k => ∑ i ∈ S.val, i.val)]
      · simp only [Matrix.of_apply, if_true, hd, hdiag]
      · intro S T hST hw
        simp [hST, hz S T hST hw]

end OMA.R_mo_108852_R1
