import OMAStatements.S_mo_301030

namespace OMA.S_mo_301030

open Polynomial

private noncomputable def shiftDown {K : Type*} [CommRing K] (p : K[X]) (k : ℕ) : K[X] :=
  ∑ m ∈ Finset.range (p.natDegree + 1), C (p.coeff (m + k)) * X ^ m

private lemma shiftDown_coeff {K : Type*} [CommRing K] (p : K[X]) (k m : ℕ) :
    (shiftDown p k).coeff m = p.coeff (m + k) := by
  unfold shiftDown
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      simp [Ne.symm hbm]
    · intro hm'
      exact absurd (Finset.mem_range.mpr hm) hm'
  · rw [Finset.sum_eq_zero]
    · symm
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro b hb
      have hbm : m ≠ b := by
        have := Finset.mem_range.mp hb
        omega
      simp [hbm]

private lemma X_pow_mul_shiftDown {K : Type*} [CommRing K] (p : K[X]) (k : ℕ)
    (h : ∀ j < k, p.coeff j = 0) :
    X ^ k * shiftDown p k = p := by
  ext n
  rw [coeff_X_pow_mul']
  split_ifs with hn
  · rw [shiftDown_coeff, Nat.sub_add_cancel hn]
  · symm
    exact h n (by omega)

private lemma shiftDown_eval_zero {K : Type*} [CommRing K] (p : K[X]) (k : ℕ) :
    (shiftDown p k).eval 0 = p.coeff k := by
  rw [← coeff_zero_eq_eval_zero, shiftDown_coeff, zero_add]

private lemma X_pow_mul_cancel_left {K : Type*} [CommRing K] (k : ℕ) {p q : K[X]}
    (h : X ^ k * p = X ^ k * q) : p = q := by
  ext n
  have h1 := congrArg (fun r : K[X] => r.coeff (n + k)) h
  simpa [coeff_X_pow_mul'] using h1

private def rowWt (r s : ℕ) {d e : ℕ} (i : Fin (d + e)) : ℕ :=
  min (i : ℕ) (r + s)

private def colWt (d e r s : ℕ) (j : Fin (d + e)) : ℕ :=
  j.addCases (fun j₁ => s + min (j₁ : ℕ) r) (fun j₂ => r + min (j₂ : ℕ) s)

private noncomputable def scaledSylvester {K : Type*} [CommRing K]
    (F G : (K[X])[X]) (d e r s : ℕ) : Matrix (Fin (d + e)) (Fin (d + e)) K[X] :=
  Matrix.of fun i j =>
    j.addCases
      (fun j₁ =>
        if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) ((j₁ : ℕ) + e) then
          if s + min (j₁ : ℕ) r ≤ min (i : ℕ) (r + s) then
            X ^ (min (i : ℕ) (r + s) - (s + min (j₁ : ℕ) r)) * G.coeff ((i : ℕ) - (j₁ : ℕ))
          else
            shiftDown (G.coeff ((i : ℕ) - (j₁ : ℕ)))
              ((s + min (j₁ : ℕ) r) - min (i : ℕ) (r + s))
        else 0)
      (fun j₂ =>
        if (i : ℕ) ∈ Set.Icc (j₂ : ℕ) ((j₂ : ℕ) + d) then
          if r + min (j₂ : ℕ) s ≤ min (i : ℕ) (r + s) then
            X ^ (min (i : ℕ) (r + s) - (r + min (j₂ : ℕ) s)) * F.coeff ((i : ℕ) - (j₂ : ℕ))
          else
            shiftDown (F.coeff ((i : ℕ) - (j₂ : ℕ)))
              ((r + min (j₂ : ℕ) s) - min (i : ℕ) (r + s))
        else 0)

private lemma diag_mul_sylvester_eq {K : Type*} [CommRing K]
    (F G : (K[X])[X]) (d e r s : ℕ)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    Matrix.diagonal (fun i : Fin (d + e) => (X : K[X]) ^ rowWt r s i) * sylvester F G d e =
      scaledSylvester F G d e r s *
        Matrix.diagonal (fun j : Fin (d + e) => (X : K[X]) ^ colWt d e r s j) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [sylvester, scaledSylvester, colWt, rowWt, Matrix.of_apply, Fin.addCases_left]
    split_ifs with hmem hle
    · rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hle]
    · have hlt : min (i : ℕ) (r + s) < s + min (j₁ : ℕ) r := Nat.lt_of_not_ge hle
      have hdiff : ∀ t < (s + min (j₁ : ℕ) r) - min (i : ℕ) (r + s),
          (G.coeff ((i : ℕ) - (j₁ : ℕ))).coeff t = 0 := by
        intro t ht
        apply hG
        have h1 : (j₁ : ℕ) ≤ (i : ℕ) := hmem.1
        omega
      have hsh := X_pow_mul_shiftDown (G.coeff ((i : ℕ) - (j₁ : ℕ)))
        ((s + min (j₁ : ℕ) r) - min (i : ℕ) (r + s)) hdiff
      calc
        X ^ min (i : ℕ) (r + s) * G.coeff ((i : ℕ) - (j₁ : ℕ))
            = X ^ min (i : ℕ) (r + s) *
                (X ^ ((s + min (j₁ : ℕ) r) - min (i : ℕ) (r + s)) *
                  shiftDown (G.coeff ((i : ℕ) - (j₁ : ℕ)))
                    ((s + min (j₁ : ℕ) r) - min (i : ℕ) (r + s))) := by rw [hsh]
        _ = shiftDown (G.coeff ((i : ℕ) - (j₁ : ℕ)))
              ((s + min (j₁ : ℕ) r) - min (i : ℕ) (r + s)) *
              X ^ (min (i : ℕ) (r + s) + ((s + min (j₁ : ℕ) r) - min (i : ℕ) (r + s))) := by
              rw [← mul_assoc, ← pow_add, mul_comm]
        _ = shiftDown (G.coeff ((i : ℕ) - (j₁ : ℕ)))
              ((s + min (j₁ : ℕ) r) - min (i : ℕ) (r + s)) *
              X ^ (s + min (j₁ : ℕ) r) := by
              rw [Nat.add_sub_cancel' (le_of_lt hlt)]
    · simp
  | right j₂ =>
    simp only [sylvester, scaledSylvester, colWt, rowWt, Matrix.of_apply, Fin.addCases_right]
    split_ifs with hmem hle
    · rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hle]
    · have hlt : min (i : ℕ) (r + s) < r + min (j₂ : ℕ) s := Nat.lt_of_not_ge hle
      have hdiff : ∀ t < (r + min (j₂ : ℕ) s) - min (i : ℕ) (r + s),
          (F.coeff ((i : ℕ) - (j₂ : ℕ))).coeff t = 0 := by
        intro t ht
        apply hF
        have h1 : (j₂ : ℕ) ≤ (i : ℕ) := hmem.1
        omega
      have hsh := X_pow_mul_shiftDown (F.coeff ((i : ℕ) - (j₂ : ℕ)))
        ((r + min (j₂ : ℕ) s) - min (i : ℕ) (r + s)) hdiff
      calc
        X ^ min (i : ℕ) (r + s) * F.coeff ((i : ℕ) - (j₂ : ℕ))
            = X ^ min (i : ℕ) (r + s) *
                (X ^ ((r + min (j₂ : ℕ) s) - min (i : ℕ) (r + s)) *
                  shiftDown (F.coeff ((i : ℕ) - (j₂ : ℕ)))
                    ((r + min (j₂ : ℕ) s) - min (i : ℕ) (r + s))) := by rw [hsh]
        _ = shiftDown (F.coeff ((i : ℕ) - (j₂ : ℕ)))
              ((r + min (j₂ : ℕ) s) - min (i : ℕ) (r + s)) *
              X ^ (min (i : ℕ) (r + s) + ((r + min (j₂ : ℕ) s) - min (i : ℕ) (r + s))) := by
              rw [← mul_assoc, ← pow_add, mul_comm]
        _ = shiftDown (F.coeff ((i : ℕ) - (j₂ : ℕ)))
              ((r + min (j₂ : ℕ) s) - min (i : ℕ) (r + s)) *
              X ^ (r + min (j₂ : ℕ) s) := by
              rw [Nat.add_sub_cancel' (le_of_lt hlt)]
    · simp

private lemma sum_colWt_eq_sum_rowWt_add (d e r s : ℕ) (hd : r ≤ d) (he : s ≤ e) :
    (∑ j : Fin (d + e), colWt d e r s j) =
      (∑ i : Fin (d + e), rowWt r s i) + r * s := by
  have hcol : (∑ j : Fin (d + e), colWt d e r s j) =
      (∑ j₁ : Fin d, (s + min (j₁ : ℕ) r)) + ∑ j₂ : Fin e, (r + min (j₂ : ℕ) s) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j₁ _ => ?_
      simp [colWt]
    · refine Finset.sum_congr rfl fun j₂ _ => ?_
      simp [colWt]
  rw [hcol]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le he
  have hrow : (∑ i : Fin (r + a + (s + b)), rowWt r s i) =
      (∑ i ∈ Finset.range (r + s), i) + (a + b) * (r + s) := by
    have h1 : r + a + (s + b) = (r + s) + (a + b) := by omega
    simp only [rowWt]
    rw [Fin.sum_univ_eq_sum_range (fun n => min n (r + s)), h1, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      exact Nat.min_eq_left (le_of_lt (Finset.mem_range.mp hi))
    · trans ∑ _x ∈ Finset.range (a + b), (r + s)
      · refine Finset.sum_congr rfl fun x _ => ?_
        exact Nat.min_eq_right (Nat.le_add_right (r + s) x)
      · simp
  have h1 : (∑ j₁ : Fin (r + a), (s + min (j₁ : ℕ) r)) =
      (∑ j₁ ∈ Finset.range r, (s + j₁)) + a * (s + r) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => s + min n r), Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.min_eq_left (le_of_lt (Finset.mem_range.mp hi))]
    · trans ∑ _x ∈ Finset.range a, (s + r)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Nat.min_eq_right (Nat.le_add_right r x)]
      · simp
  have h2 : (∑ j₂ : Fin (s + b), (r + min (j₂ : ℕ) s)) =
      (∑ j₂ ∈ Finset.range s, (r + j₂)) + b * (r + s) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => r + min n s), Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.min_eq_left (le_of_lt (Finset.mem_range.mp hi))]
    · trans ∑ _x ∈ Finset.range b, (r + s)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Nat.min_eq_right (Nat.le_add_right s x)]
      · simp
  rw [hrow, h1, h2, Finset.sum_range_add, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private lemma resultant_eq_X_pow_mul_det_scaled {K : Type*} [CommRing K]
    (F G : (K[X])[X]) (d e r s : ℕ) (hd : r ≤ d) (he : s ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    resultant F G d e = X ^ (r * s) * (scaledSylvester F G d e r s).det := by
  have hmat := congrArg Matrix.det (diag_mul_sylvester_eq F G d e r s hF hG)
  simp only [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum] at hmat
  rw [sum_colWt_eq_sum_rowWt_add d e r s hd he, pow_add] at hmat
  change X ^ (∑ i : Fin (d + e), rowWt r s i) * resultant F G d e =
    (scaledSylvester F G d e r s).det * (X ^ (∑ i : Fin (d + e), rowWt r s i) * X ^ (r * s)) at hmat
  apply X_pow_mul_cancel_left (∑ i : Fin (d + e), rowWt r s i)
  rw [hmat]
  ring

private def rowEquiv (d e r s : ℕ) (hd : r ≤ d) (he : s ≤ e) :
    Fin (d + e) ≃ Fin (r + s) ⊕ Fin ((d - r) + (e - s)) :=
  (finCongr (by omega : d + e = (r + s) + ((d - r) + (e - s)))).trans finSumFinEquiv.symm

private def colEquiv (d e r s : ℕ) (hd : r ≤ d) (he : s ≤ e) :
    Fin (d + e) ≃ Fin (r + s) ⊕ Fin ((d - r) + (e - s)) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr
      ((finCongr (by omega : d = r + (d - r))).trans finSumFinEquiv.symm)
      ((finCongr (by omega : e = s + (e - s))).trans finSumFinEquiv.symm)).trans <|
    (Equiv.sumSumSumComm (Fin r) (Fin (d - r)) (Fin s) (Fin (e - s))).trans <|
    Equiv.sumCongr finSumFinEquiv finSumFinEquiv

private lemma colEquiv_trans_rowEquiv_symm_val (d e r s : ℕ) (hd : r ≤ d) (he : s ≤ e)
    (x : Fin (d + e)) :
    (((colEquiv d e r s hd he).trans (rowEquiv d e r s hd he).symm) x : ℕ) =
      if (x : ℕ) < r then (x : ℕ)
      else if (x : ℕ) < d then (x : ℕ) + s
      else if (x : ℕ) < d + s then (x : ℕ) - (d - r)
      else (x : ℕ) := by
  induction x using Fin.addCases with
  | left x₁ =>
    have hx₁ : (x₁ : ℕ) < d := x₁.isLt
    by_cases hxr : (x₁ : ℕ) < r
    · simp only [Equiv.trans_apply, colEquiv, rowEquiv, Equiv.symm_trans_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
        finCongr_apply, Fin.val_castAdd, hxr, ↓reduceIte]
      have h1 : Fin.cast (by omega : d = r + (d - r)) x₁ = Fin.castAdd (d - r) ⟨x₁, hxr⟩ := by
        ext; simp
      rw [h1, finSumFinEquiv_symm_apply_castAdd]
      simp
    · simp only [Equiv.trans_apply, colEquiv, rowEquiv, Equiv.symm_trans_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
        finCongr_apply, Fin.val_castAdd, hxr, hx₁, ↓reduceIte]
      have h1 : Fin.cast (by omega : d = r + (d - r)) x₁ =
          Fin.natAdd r ⟨(x₁ : ℕ) - r, by omega⟩ := by
        ext; simp; omega
      rw [h1, finSumFinEquiv_symm_apply_natAdd]
      simp; omega
  | right x₂ =>
    have hnotr : ¬ (d + (x₂ : ℕ) < r) := by omega
    have hnotd : ¬ (d + (x₂ : ℕ) < d) := by omega
    by_cases hxs : (x₂ : ℕ) < s
    · have hds : d + (x₂ : ℕ) < d + s := by omega
      simp only [Equiv.trans_apply, colEquiv, rowEquiv, Equiv.symm_trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
        finCongr_apply, Fin.val_natAdd, hnotr, hnotd, hds, ↓reduceIte]
      have h1 : Fin.cast (by omega : e = s + (e - s)) x₂ = Fin.castAdd (e - s) ⟨x₂, hxs⟩ := by
        ext; simp
      rw [h1, finSumFinEquiv_symm_apply_castAdd]
      simp; omega
    · have hnotds : ¬ (d + (x₂ : ℕ) < d + s) := by omega
      simp only [Equiv.trans_apply, colEquiv, rowEquiv, Equiv.symm_trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
        finCongr_apply, Fin.val_natAdd, hnotr, hnotd, hnotds, ↓reduceIte]
      have h1 : Fin.cast (by omega : e = s + (e - s)) x₂ =
          Fin.natAdd s ⟨(x₂ : ℕ) - s, by omega⟩ := by
        ext; simp; omega
      rw [h1, finSumFinEquiv_symm_apply_natAdd]
      simp; omega

private lemma sign_colEquiv_trans_rowEquiv_symm {K : Type*} [CommRing K]
    (d e r s : ℕ) (hd : r ≤ d) (he : s ≤ e) :
    ((Equiv.Perm.sign ((colEquiv d e r s hd he).trans (rowEquiv d e r s hd he).symm) : ℤ) : K) =
      (-1 : K) ^ (s * (d - r)) := by
  let σ : Equiv.Perm (Fin (d + e)) := (colEquiv d e r s hd he).trans (rowEquiv d e r s hd he).symm
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi σ]
  simp only [Units.coe_prod, apply_ite, Units.val_one, Units.val_neg,
    Int.reduceNeg, Int.cast_prod, Int.cast_one, Int.cast_neg]
  have hcond : ∀ x y : Fin (d + e), (x : ℕ) < (y : ℕ) →
      (¬ (σ x < σ y) ↔ (r ≤ (x : ℕ) ∧ (x : ℕ) < d) ∧ (d ≤ (y : ℕ) ∧ (y : ℕ) < d + s)) := by
    intro x y hxy
    simp only [Fin.lt_def, σ, colEquiv_trans_rowEquiv_symm_val]
    split_ifs <;> omega
  have hprod :
      (∏ x : Fin (d + e), ∏ y ∈ Finset.Ioi x, if σ x < σ y then (1 : K) else -1) =
        ∏ x : Fin (d + e), ∏ y : Fin (d + e),
          if (r ≤ (x : ℕ) ∧ (x : ℕ) < d) ∧ (d ≤ (y : ℕ) ∧ (y : ℕ) < d + s) then (-1 : K) else 1 := by
    refine Finset.prod_congr rfl fun x _ => ?_
    have hIoi : Finset.Ioi x = Finset.univ.filter (fun y => x < y) := by
      ext y; simp [Finset.mem_Ioi]
    rw [hIoi, Finset.prod_filter]
    refine Finset.prod_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]
      by_cases hlt : σ x < σ y
      · have hnot : ¬ ((r ≤ (x : ℕ) ∧ (x : ℕ) < d) ∧ (d ≤ (y : ℕ) ∧ (y : ℕ) < d + s)) := by
          rw [← hcond x y hxy]
          exact not_not.mpr hlt
        simp [hlt, hnot]
      · have hyes : (r ≤ (x : ℕ) ∧ (x : ℕ) < d) ∧ (d ≤ (y : ℕ) ∧ (y : ℕ) < d + s) :=
          (hcond x y hxy).mp hlt
        simp [hlt, hyes]
    · simp only [hxy, ↓reduceIte]
      have hfalse : ¬ ((r ≤ (x : ℕ) ∧ (x : ℕ) < d) ∧ (d ≤ (y : ℕ) ∧ (y : ℕ) < d + s)) := by
        intro h
        apply hxy
        exact Fin.lt_def.mpr (by omega)
      simp [hfalse]
  rw [hprod]
  have hinner : ∀ x : Fin (d + e),
      (∏ y : Fin (d + e),
        if (r ≤ (x : ℕ) ∧ (x : ℕ) < d) ∧ (d ≤ (y : ℕ) ∧ (y : ℕ) < d + s) then (-1 : K) else 1) =
      if r ≤ (x : ℕ) ∧ (x : ℕ) < d then (-1 : K) ^ s else 1 := by
    intro x
    by_cases hx : r ≤ (x : ℕ) ∧ (x : ℕ) < d
    · simp only [hx, true_and, ↓reduceIte, Finset.prod_ite, Finset.prod_const,
        one_pow, mul_one]
      congr 1
      have hcard : (Finset.univ.filter fun y : Fin (d + e) => d ≤ (y : ℕ) ∧ (y : ℕ) < d + s).card = s := by
        let f : Fin s → Fin (d + e) := fun k => ⟨d + k, by omega⟩
        have hbij : (Finset.univ.filter fun y : Fin (d + e) => d ≤ (y : ℕ) ∧ (y : ℕ) < d + s) =
            Finset.univ.image f := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
          constructor
          · intro hy
            exact ⟨⟨(y : ℕ) - d, by omega⟩, by ext; simp; omega⟩
          · rintro ⟨k, rfl⟩
            exact ⟨by dsimp; omega, by dsimp; omega⟩
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          ext
          have := congrArg Fin.val hab
          dsimp [f] at this
          omega
      exact hcard
    · simp [hx]
  simp_rw [hinner]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← pow_mul]
  congr 1
  have hcard : (Finset.univ.filter fun x : Fin (d + e) => r ≤ (x : ℕ) ∧ (x : ℕ) < d).card = d - r := by
    let f : Fin (d - r) → Fin (d + e) := fun k => ⟨r + k, by omega⟩
    have hbij : (Finset.univ.filter fun x : Fin (d + e) => r ≤ (x : ℕ) ∧ (x : ℕ) < d) =
        Finset.univ.image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro hx
        exact ⟨⟨(x : ℕ) - r, by omega⟩, by ext; simp; omega⟩
      · rintro ⟨k, rfl⟩
        exact ⟨by dsimp; omega, by dsimp; omega⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      ext
      have := congrArg Fin.val hab
      dsimp [f] at this
      omega
  rw [hcard]

private lemma tangentCone_coeff {K : Type*} [Semiring K] (F : (K[X])[X]) (r i : ℕ) :
    (tangentCone F r).coeff i = if i ≤ r then (F.coeff i).coeff (r - i) else 0 := by
  unfold tangentCone
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hir
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [Ne.symm hbi]
    · intro hi'
      exact absurd (Finset.mem_range.mpr (by omega)) hi'
  · rw [Finset.sum_eq_zero]
    intro b hb
    have hbi : i ≠ b := by
      have := Finset.mem_range.mp hb
      omega
    simp [hbi]

private lemma sliceTail_coeff {K : Type*} [Semiring K] (F : (K[X])[X]) (d r k : ℕ) :
    (sliceTail F d r).coeff k = if k ≤ d - r then (F.coeff (r + k)).coeff 0 else 0 := by
  unfold sliceTail
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Ne.symm hbk]
    · intro hk'
      exact absurd (Finset.mem_range.mpr (by omega)) hk'
  · rw [Finset.sum_eq_zero]
    intro b hb
    have hbk : k ≠ b := by
      have := Finset.mem_range.mp hb
      omega
    simp [hbk]

private lemma eval_zero_scaledSylvester_block {K : Type*} [CommRing K]
    (F G : (K[X])[X]) (d e r s : ℕ) (hd : r ≤ d) (he : s ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    ∃ B : Matrix (Fin (r + s)) (Fin ((d - r) + (e - s))) K,
      Matrix.reindex (rowEquiv d e r s hd he) (colEquiv d e r s hd he)
        ((evalRingHom 0).mapMatrix (scaledSylvester F G d e r s)) =
      Matrix.fromBlocks
        (sylvester (tangentCone F r) (tangentCone G s) r s) B 0
        (sylvester (sliceTail F d r) (sliceTail G e s) (d - r) (e - s)) := by
  let M := Matrix.reindex (rowEquiv d e r s hd he) (colEquiv d e r s hd he)
    ((evalRingHom 0).mapMatrix (scaledSylvester F G d e r s))
  refine ⟨Matrix.of fun i j => M (Sum.inl i) (Sum.inr j), ?_⟩
  refine Matrix.ext fun i j => ?_
  cases i with
  | inl i₁ =>
    cases j with
    | inl j₁ =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom]
      have hrow : ((rowEquiv d e r s hd he).symm (Sum.inl i₁) : ℕ) = (i₁ : ℕ) := by
        simp [rowEquiv]
      induction j₁ using Fin.addCases with
      | left k =>
        have hcol : (colEquiv d e r s hd he).symm (Sum.inl (Fin.castAdd s k)) =
            Fin.castAdd e (Fin.cast (by omega : r + (d - r) = d) (Fin.castAdd (d - r) k)) := by
          simp [colEquiv]
        rw [hcol]
        simp only [scaledSylvester, sylvester, Matrix.of_apply, Fin.addCases_left, hrow,
          Fin.val_cast, Fin.val_castAdd]
        have hi : (i₁ : ℕ) < r + s := i₁.isLt
        have hk : (k : ℕ) < r := k.isLt
        have hmin_i : min (i₁ : ℕ) (r + s) = (i₁ : ℕ) := Nat.min_eq_left (le_of_lt hi)
        have hmin_k : min (k : ℕ) r = (k : ℕ) := Nat.min_eq_left (le_of_lt hk)
        rw [hmin_i, hmin_k]
        by_cases hmem1 : (i₁ : ℕ) ∈ Set.Icc (k : ℕ) ((k : ℕ) + s)
        · have hmem2 : (i₁ : ℕ) ∈ Set.Icc (k : ℕ) ((k : ℕ) + e) :=
            ⟨hmem1.1, le_trans hmem1.2 (Nat.add_le_add_left he _)⟩
          have hmem1_l : (k : ℕ) ≤ (i₁ : ℕ) := hmem1.1
          have hmem1_r : (i₁ : ℕ) ≤ (k : ℕ) + s := hmem1.2
          simp only [hmem1, hmem2, ↓reduceIte]
          by_cases heq : s + (k : ℕ) ≤ (i₁ : ℕ)
          · have hsub : (i₁ : ℕ) - (s + (k : ℕ)) = 0 := by omega
            have hsub2 : (i₁ : ℕ) - (k : ℕ) = s := by omega
            simp only [heq, ↓reduceIte, hsub, pow_zero, one_mul, ← coeff_zero_eq_eval_zero,
              hsub2, tangentCone_coeff, le_refl, Nat.sub_self]
          · simp only [heq, ↓reduceIte, shiftDown_eval_zero, tangentCone_coeff]
            have hle : (i₁ : ℕ) - (k : ℕ) ≤ s := by omega
            simp only [hle, ↓reduceIte]
            congr 1
            omega
        · simp only [hmem1, ↓reduceIte]
          split_ifs with hmem2 hle
          · have hpos : 0 < (i₁ : ℕ) - (s + (k : ℕ)) := by
              have := hmem2.1
              simp only [Set.mem_Icc, not_and_or, not_le] at hmem1
              omega
            rw [eval_mul, eval_pow, eval_X, zero_pow (Nat.ne_of_gt hpos), zero_mul]
          · exfalso
            have := hmem2.1
            simp only [Set.mem_Icc, not_and_or, not_le] at hmem1
            omega
          · simp
      | right k =>
        have hcol : (colEquiv d e r s hd he).symm (Sum.inl (Fin.natAdd r k)) =
            Fin.natAdd d (Fin.cast (by omega : s + (e - s) = e) (Fin.castAdd (e - s) k)) := by
          simp [colEquiv]
        rw [hcol]
        simp only [scaledSylvester, sylvester, Matrix.of_apply, Fin.addCases_right, hrow,
          Fin.val_cast, Fin.val_castAdd]
        have hi : (i₁ : ℕ) < r + s := i₁.isLt
        have hk : (k : ℕ) < s := k.isLt
        have hmin_i : min (i₁ : ℕ) (r + s) = (i₁ : ℕ) := Nat.min_eq_left (le_of_lt hi)
        have hmin_k : min (k : ℕ) s = (k : ℕ) := Nat.min_eq_left (le_of_lt hk)
        rw [hmin_i, hmin_k]
        by_cases hmem1 : (i₁ : ℕ) ∈ Set.Icc (k : ℕ) ((k : ℕ) + r)
        · have hmem2 : (i₁ : ℕ) ∈ Set.Icc (k : ℕ) ((k : ℕ) + d) :=
            ⟨hmem1.1, le_trans hmem1.2 (Nat.add_le_add_left hd _)⟩
          have hmem1_l : (k : ℕ) ≤ (i₁ : ℕ) := hmem1.1
          have hmem1_r : (i₁ : ℕ) ≤ (k : ℕ) + r := hmem1.2
          simp only [hmem1, hmem2, ↓reduceIte]
          by_cases heq : r + (k : ℕ) ≤ (i₁ : ℕ)
          · have hsub : (i₁ : ℕ) - (r + (k : ℕ)) = 0 := by omega
            have hsub2 : (i₁ : ℕ) - (k : ℕ) = r := by omega
            simp only [heq, ↓reduceIte, hsub, pow_zero, one_mul, ← coeff_zero_eq_eval_zero,
              hsub2, tangentCone_coeff, le_refl, Nat.sub_self]
          · simp only [heq, ↓reduceIte, shiftDown_eval_zero, tangentCone_coeff]
            have hle : (i₁ : ℕ) - (k : ℕ) ≤ r := by omega
            simp only [hle, ↓reduceIte]
            congr 1
            omega
        · simp only [hmem1, ↓reduceIte]
          split_ifs with hmem2 hle
          · have hpos : 0 < (i₁ : ℕ) - (r + (k : ℕ)) := by
              have := hmem2.1
              simp only [Set.mem_Icc, not_and_or, not_le] at hmem1
              omega
            rw [eval_mul, eval_pow, eval_X, zero_pow (Nat.ne_of_gt hpos), zero_mul]
          · exfalso
            have := hmem2.1
            simp only [Set.mem_Icc, not_and_or, not_le] at hmem1
            omega
          · simp
    | inr j₂ =>
      simp [M]
  | inr i₂ =>
    cases j with
    | inl j₁ =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom]
      have hrow : ((rowEquiv d e r s hd he).symm (Sum.inr i₂) : ℕ) = r + s + (i₂ : ℕ) := by
        simp [rowEquiv]
      induction j₁ using Fin.addCases with
      | left k =>
        have hcol : (colEquiv d e r s hd he).symm (Sum.inl (Fin.castAdd s k)) =
            Fin.castAdd e (Fin.cast (by omega : r + (d - r) = d) (Fin.castAdd (d - r) k)) := by
          simp [colEquiv]
        rw [hcol]
        simp only [scaledSylvester, Matrix.of_apply, Fin.addCases_left, hrow,
          Fin.val_cast, Fin.val_castAdd]
        have hk : (k : ℕ) < r := k.isLt
        have hmin_i : min (r + s + (i₂ : ℕ)) (r + s) = r + s := Nat.min_eq_right (by omega)
        have hmin_k : min (k : ℕ) r = (k : ℕ) := Nat.min_eq_left (le_of_lt hk)
        rw [hmin_i, hmin_k]
        split_ifs with hmem hle
        · have hpos : 0 < r + s - (s + (k : ℕ)) := by omega
          rw [eval_mul, eval_pow, eval_X, zero_pow (Nat.ne_of_gt hpos), zero_mul]
        · omega
        · simp
      | right k =>
        have hcol : (colEquiv d e r s hd he).symm (Sum.inl (Fin.natAdd r k)) =
            Fin.natAdd d (Fin.cast (by omega : s + (e - s) = e) (Fin.castAdd (e - s) k)) := by
          simp [colEquiv]
        rw [hcol]
        simp only [scaledSylvester, Matrix.of_apply, Fin.addCases_right, hrow,
          Fin.val_cast, Fin.val_castAdd]
        have hk : (k : ℕ) < s := k.isLt
        have hmin_i : min (r + s + (i₂ : ℕ)) (r + s) = r + s := Nat.min_eq_right (by omega)
        have hmin_k : min (k : ℕ) s = (k : ℕ) := Nat.min_eq_left (le_of_lt hk)
        rw [hmin_i, hmin_k]
        split_ifs with hmem hle
        · have hpos : 0 < r + s - (r + (k : ℕ)) := by omega
          rw [eval_mul, eval_pow, eval_X, zero_pow (Nat.ne_of_gt hpos), zero_mul]
        · omega
        · simp
    | inr j₂ =>
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, coe_evalRingHom]
      have hrow : ((rowEquiv d e r s hd he).symm (Sum.inr i₂) : ℕ) = r + s + (i₂ : ℕ) := by
        simp [rowEquiv]
      induction j₂ using Fin.addCases with
      | left k =>
        have hcol : (colEquiv d e r s hd he).symm (Sum.inr (Fin.castAdd (e - s) k)) =
            Fin.castAdd e (Fin.cast (by omega : r + (d - r) = d) (Fin.natAdd r k)) := by
          simp [colEquiv]
        rw [hcol]
        simp only [scaledSylvester, sylvester, Matrix.of_apply, Fin.addCases_left, hrow,
          Fin.val_cast, Fin.val_natAdd]
        have hmin_i : min (r + s + (i₂ : ℕ)) (r + s) = r + s := Nat.min_eq_right (by omega)
        have hmin_k : min (r + (k : ℕ)) r = r := Nat.min_eq_right (by omega)
        rw [hmin_i, hmin_k]
        have hle : s + r ≤ r + s := by omega
        have hsub : r + s - (s + r) = 0 := by omega
        by_cases hmem1 : (i₂ : ℕ) ∈ Set.Icc (k : ℕ) ((k : ℕ) + (e - s))
        · have hmem1_l : (k : ℕ) ≤ (i₂ : ℕ) := hmem1.1
          have hmem1_r : (i₂ : ℕ) ≤ (k : ℕ) + (e - s) := hmem1.2
          have hmem2 : r + s + (i₂ : ℕ) ∈ Set.Icc (r + (k : ℕ)) (r + (k : ℕ) + e) :=
            ⟨by omega, by omega⟩
          simp only [hmem1, hmem2, hle, ↓reduceIte, hsub, pow_zero, one_mul,
            ← coeff_zero_eq_eval_zero, sliceTail_coeff]
          have hsub_le : (i₂ : ℕ) - (k : ℕ) ≤ e - s := by omega
          simp only [hsub_le, ↓reduceIte]
          congr 2
          omega
        · simp only [hmem1, ↓reduceIte]
          split_ifs with hmem2
          · rw [hsub, pow_zero, one_mul, ← coeff_zero_eq_eval_zero]
            apply hG
            simp only [Set.mem_Icc, not_and_or, not_le] at hmem1
            have := hmem2.1
            have := hmem2.2
            omega
          · simp
      | right k =>
        have hcol : (colEquiv d e r s hd he).symm (Sum.inr (Fin.natAdd (d - r) k)) =
            Fin.natAdd d (Fin.cast (by omega : s + (e - s) = e) (Fin.natAdd s k)) := by
          simp [colEquiv]
        rw [hcol]
        simp only [scaledSylvester, sylvester, Matrix.of_apply, Fin.addCases_right, hrow,
          Fin.val_cast, Fin.val_natAdd]
        have hmin_i : min (r + s + (i₂ : ℕ)) (r + s) = r + s := Nat.min_eq_right (by omega)
        have hmin_k : min (s + (k : ℕ)) s = s := Nat.min_eq_right (by omega)
        rw [hmin_i, hmin_k]
        have hle : r + s ≤ r + s := le_rfl
        have hsub : r + s - (r + s) = 0 := Nat.sub_self _
        by_cases hmem1 : (i₂ : ℕ) ∈ Set.Icc (k : ℕ) ((k : ℕ) + (d - r))
        · have hmem1_l : (k : ℕ) ≤ (i₂ : ℕ) := hmem1.1
          have hmem1_r : (i₂ : ℕ) ≤ (k : ℕ) + (d - r) := hmem1.2
          have hmem2 : r + s + (i₂ : ℕ) ∈ Set.Icc (s + (k : ℕ)) (s + (k : ℕ) + d) :=
            ⟨by omega, by omega⟩
          simp only [hmem1, hmem2, hle, ↓reduceIte, hsub, pow_zero, one_mul,
            ← coeff_zero_eq_eval_zero, sliceTail_coeff]
          have hsub_le : (i₂ : ℕ) - (k : ℕ) ≤ d - r := by omega
          simp only [hsub_le, ↓reduceIte]
          congr 2
          omega
        · simp only [hmem1, ↓reduceIte]
          split_ifs with hmem2
          · rw [hsub, pow_zero, one_mul, ← coeff_zero_eq_eval_zero]
            apply hF
            simp only [Set.mem_Icc, not_and_or, not_le] at hmem1
            have := hmem2.1
            have := hmem2.2
            omega
          · simp

private lemma det_scaledSylvester_eval_zero {K : Type*} [CommRing K]
    (F G : (K[X])[X]) (d e r s : ℕ) (hd : r ≤ d) (he : s ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    (scaledSylvester F G d e r s).det.eval 0 =
      (-1 : K) ^ (s * (d - r)) *
        resultant (tangentCone F r) (tangentCone G s) r s *
        resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) := by
  have hmap : (scaledSylvester F G d e r s).det.eval 0 =
      ((evalRingHom 0).mapMatrix (scaledSylvester F G d e r s)).det := by
    rw [← coe_evalRingHom, RingHom.map_det]
  rw [hmap]
  obtain ⟨B, hB⟩ := eval_zero_scaledSylvester_block F G d e r s hd he hF hG
  have hdet := congrArg Matrix.det hB
  rw [Matrix.det_reindex, Matrix.det_fromBlocks_zero₂₁, sign_colEquiv_trans_rowEquiv_symm] at hdet
  have hunit : (-1 : K) ^ (s * (d - r)) * (-1 : K) ^ (s * (d - r)) = 1 := by
    rw [← mul_pow]
    simp
  calc
    ((evalRingHom 0).mapMatrix (scaledSylvester F G d e r s)).det
        = 1 * ((evalRingHom 0).mapMatrix (scaledSylvester F G d e r s)).det := (one_mul _).symm
    _ = ((-1 : K) ^ (s * (d - r)) * (-1 : K) ^ (s * (d - r))) *
          ((evalRingHom 0).mapMatrix (scaledSylvester F G d e r s)).det := by rw [hunit]
    _ = (-1 : K) ^ (s * (d - r)) *
          ((-1 : K) ^ (s * (d - r)) *
            ((evalRingHom 0).mapMatrix (scaledSylvester F G d e r s)).det) := by ring
    _ = (-1 : K) ^ (s * (d - r)) *
          (resultant (tangentCone F r) (tangentCone G s) r s *
            resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s)) := by
          rw [hdet]; rfl
    _ = (-1 : K) ^ (s * (d - r)) *
          resultant (tangentCone F r) (tangentCone G s) r s *
          resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) := by ring

private lemma part1 {K : Type*} [CommRing K] (F G : (K[X])[X]) (d e r s : ℕ)
    (hd : r ≤ d) (he : s ≤ e) (_hFd : F.natDegree ≤ d) (_hGe : G.natDegree ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    ∃ Q : K[X],
      resultant F G d e = X ^ (r * s) * Q ∧
      Q.eval 0 = (-1 : K) ^ (s * (d - r)) *
        resultant (tangentCone F r) (tangentCone G s) r s *
        resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) :=
  ⟨(scaledSylvester F G d e r s).det,
    resultant_eq_X_pow_mul_det_scaled F G d e r s hd he hF hG,
    det_scaledSylvester_eval_zero F G d e r s hd he hF hG⟩

private lemma natDegree_eq_of_coeff_eval_zero_ne {K : Type*} [Semiring K]
    {F : (K[X])[X]} {d : ℕ} (hFd : F.natDegree ≤ d) (hc : (F.coeff d).coeff 0 ≠ 0) :
    F.natDegree = d := by
  have hne : F.coeff d ≠ 0 := fun h => hc (by simp [h])
  exact le_antisymm hFd (le_natDegree_of_ne_zero hne)

private lemma tangentCone_natDegree {K : Type*} [Semiring K]
    (F : (K[X])[X]) (r : ℕ) (hc : (F.coeff r).coeff 0 ≠ 0) :
    (tangentCone F r).natDegree = r := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [tangentCone_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    simpa [tangentCone_coeff] using hc

private lemma sliceTail_natDegree {K : Type*} [Semiring K]
    (F : (K[X])[X]) (d r : ℕ) (hd : r ≤ d) (hc : (F.coeff d).coeff 0 ≠ 0) :
    (sliceTail F d r).natDegree = d - r := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [sliceTail_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [sliceTail_coeff, if_pos le_rfl, Nat.add_sub_cancel' hd]
    exact hc

private lemma tangentCone_ne_zero {K : Type*} [Semiring K]
    (F : (K[X])[X]) (r : ℕ) (hc : (F.coeff r).coeff 0 ≠ 0) :
    tangentCone F r ≠ 0 := by
  intro h
  have := congrArg (fun p : K[X] => p.coeff r) h
  simp [tangentCone_coeff] at this
  exact hc this

private lemma not_X_pow_succ_dvd_iff_eval_zero_ne {K : Type*} [CommRing K]
    (k : ℕ) (Q : K[X]) :
    ¬ (X ^ (k + 1) ∣ X ^ k * Q) ↔ Q.eval 0 ≠ 0 := by
  constructor
  · intro hndvd heval
    apply hndvd
    have hX : X ∣ Q := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
    rcases hX with ⟨R, rfl⟩
    refine ⟨R, ?_⟩
    rw [pow_succ]
    ring
  · intro hne hdvd
    rcases hdvd with ⟨R, hR⟩
    rw [pow_succ, mul_assoc] at hR
    have hQ : Q = X * R := X_pow_mul_cancel_left k hR
    apply hne
    rw [hQ, eval_mul, eval_X, zero_mul]

private lemma part3 {K : Type*} [Field K] (F G : (K[X])[X]) (d e r s : ℕ)
    (hd : r ≤ d) (he : s ≤ e) (hFd : F.natDegree ≤ d) (hGe : G.natDegree ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s)
    (hFd0 : (F.coeff d).coeff 0 ≠ 0) (hGe0 : (G.coeff e).coeff 0 ≠ 0)
    (hFr0 : (F.coeff r).coeff 0 ≠ 0) (hGs0 : (G.coeff s).coeff 0 ≠ 0)
    (hcop : IsCoprime (sliceTail F d r) (sliceTail G e s)) :
    ¬ (X ^ (r * s + 1) ∣ resultant F G) ↔
      IsCoprime (tangentCone F r) (tangentCone G s) := by
  have hdegF : F.natDegree = d := natDegree_eq_of_coeff_eval_zero_ne hFd hFd0
  have hdegG : G.natDegree = e := natDegree_eq_of_coeff_eval_zero_ne hGe hGe0
  have hdegTF : (tangentCone F r).natDegree = r := tangentCone_natDegree F r hFr0
  have hdegTG : (tangentCone G s).natDegree = s := tangentCone_natDegree G s hGs0
  have hdegSF : (sliceTail F d r).natDegree = d - r := sliceTail_natDegree F d r hd hFd0
  have hdegSG : (sliceTail G e s).natDegree = e - s := sliceTail_natDegree G e s he hGe0
  obtain ⟨Q, hQ1, hQ0⟩ := part1 F G d e r s hd he hFd hGe hF hG
  have hres_eq : resultant F G = resultant F G d e := by
    rw [hdegF, hdegG]
  rw [hres_eq, hQ1, not_X_pow_succ_dvd_iff_eval_zero_ne, hQ0]
  have hresT_eq : resultant (tangentCone F r) (tangentCone G s) r s =
      resultant (tangentCone F r) (tangentCone G s) := by
    rw [hdegTF, hdegTG]
  have hresS_eq : resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) =
      resultant (sliceTail F d r) (sliceTail G e s) := by
    rw [hdegSF, hdegSG]
  rw [hresT_eq, hresS_eq]
  have hsign : (-1 : K) ^ (s * (d - r)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hS_ne : resultant (sliceTail F d r) (sliceTail G e s) ≠ 0 := by
    intro h0
    have := (resultant_eq_zero_iff.mp h0).2
    exact this hcop
  have hT_ne_zero : tangentCone F r ≠ 0 := tangentCone_ne_zero F r hFr0
  constructor
  · intro hne
    have hT_res : resultant (tangentCone F r) (tangentCone G s) ≠ 0 := by
      intro h0
      apply hne
      simp [h0]
    by_contra hncop
    exact hT_res (resultant_eq_zero_iff.mpr ⟨Or.inl hT_ne_zero, hncop⟩)
  · intro hcopT
    have hT_res : resultant (tangentCone F r) (tangentCone G s) ≠ 0 := by
      intro h0
      exact (resultant_eq_zero_iff.mp h0).2 hcopT
    exact mul_ne_zero (mul_ne_zero hsign hT_res) hS_ne

private lemma isCoprime_iff_no_common_root_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {f g : K[X]} :
    IsCoprime f g ↔ ∀ t : K, f.eval t ≠ 0 ∨ g.eval t ≠ 0 := by
  classical
  constructor
  · intro ⟨a, b, hab⟩ t
    by_contra h
    push Not at h
    have h1 := congrArg (fun p : K[X] => p.eval t) hab
    simp [h.1, h.2] at h1
  · intro hno
    by_contra hncop
    let p := EuclideanDomain.gcd f g
    have hp_dvd_f : p ∣ f := EuclideanDomain.gcd_dvd_left f g
    have hp_dvd_g : p ∣ g := EuclideanDomain.gcd_dvd_right f g
    have hp_not_unit : ¬ IsUnit p := by
      intro hu
      apply hncop
      let uinv : K[X] := ((hu.unit⁻¹ : (K[X])ˣ) : K[X])
      refine ⟨EuclideanDomain.gcdA f g * uinv, EuclideanDomain.gcdB f g * uinv, ?_⟩
      calc
        EuclideanDomain.gcdA f g * uinv * f + EuclideanDomain.gcdB f g * uinv * g
            = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * uinv := by ring
        _ = p * uinv := by rw [← EuclideanDomain.gcd_eq_gcd_ab f g]
        _ = 1 := hu.mul_val_inv
    have hp_deg : p.degree ≠ 0 := by
      intro hdeg
      apply hp_not_unit
      rw [isUnit_iff_degree_eq_zero]
      exact hdeg
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hp_deg
    have hft : f.eval t = 0 := by
      rcases hp_dvd_f with ⟨q, hq⟩
      rw [hq, eval_mul, ht.eq_zero, zero_mul]
    have hgt : g.eval t = 0 := by
      rcases hp_dvd_g with ⟨q, hq⟩
      rw [hq, eval_mul, ht.eq_zero, zero_mul]
    rcases hno t with h1 | h2
    · exact h1 hft
    · exact h2 hgt

private lemma part5 {K : Type*} [Field K] (F G : (K[X])[X]) (d e r s : ℕ)
    (hr1 : 1 ≤ r) (hd : r ≤ d) (hs1 : 1 ≤ s) (he : s ≤ e)
    (hFd : F.natDegree ≤ d) (hGe : G.natDegree ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s)
    (hFd0 : (F.coeff d).coeff 0 ≠ 0) (hGe0 : (G.coeff e).coeff 0 ≠ 0)
    (hFr0 : (F.coeff r).coeff 0 ≠ 0) (hGs0 : (G.coeff s).coeff 0 ≠ 0)
    (hcop : IsCoprime (sliceTail F d r) (sliceTail G e s)) :
    (X ∣ resultant F G ∧ ¬ (X ^ 2 ∣ resultant F G)) ↔
      (r = 1 ∧ s = 1 ∧ IsCoprime (tangentCone F 1) (tangentCone G 1)) := by
  have hdegF : F.natDegree = d := natDegree_eq_of_coeff_eval_zero_ne hFd hFd0
  have hdegG : G.natDegree = e := natDegree_eq_of_coeff_eval_zero_ne hGe hGe0
  have hres_eq : resultant F G = resultant F G d e := by rw [hdegF, hdegG]
  obtain ⟨Q, hQ1, _⟩ := part1 F G d e r s hd he hFd hGe hF hG
  have hdvd_rs : X ^ (r * s) ∣ resultant F G := ⟨Q, hres_eq.trans hQ1⟩
  constructor
  · rintro ⟨_, hndvd2⟩
    have hrs_lt : r * s < 2 := by
      by_contra hge
      push Not at hge
      exact hndvd2 (dvd_trans (pow_dvd_pow X hge) hdvd_rs)
    have hr_eq : r = 1 := by nlinarith
    have hs_eq : s = 1 := by nlinarith
    refine ⟨hr_eq, hs_eq, ?_⟩
    subst hr_eq
    subst hs_eq
    exact (part3 F G d e 1 1 hd he hFd hGe hF hG hFd0 hGe0 hFr0 hGs0 hcop).mp
      (by simpa using hndvd2)
  · rintro ⟨hr_eq, hs_eq, hcop1⟩
    subst hr_eq
    subst hs_eq
    refine ⟨by simpa using hdvd_rs, ?_⟩
    exact (part3 F G d e 1 1 hd he hFd hGe hF hG hFd0 hGe0 hFr0 hGs0 hcop).mpr hcop1

private theorem main_proof :
    (∀ {K : Type*} [CommRing K] (F G : (K[X])[X]) (d e r s : ℕ),
      r ≤ d → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      ∃ Q : K[X],
        resultant F G d e = X ^ (r * s) * Q ∧
        Q.eval 0 = (-1 : K) ^ (s * (d - r)) *
          resultant (tangentCone F r) (tangentCone G s) r s *
          resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s)) ∧
    (∀ {K : Type*} [CommRing K] (F G : (K[X])[X]) (d e r s : ℕ),
      r ≤ d → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      X ^ (r * s) ∣ resultant F G d e) ∧
    (∀ {K : Type*} [Field K] (F G : (K[X])[X]) (d e r s : ℕ),
      r ≤ d → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      (F.coeff d).coeff 0 ≠ 0 → (G.coeff e).coeff 0 ≠ 0 →
      (F.coeff r).coeff 0 ≠ 0 → (G.coeff s).coeff 0 ≠ 0 →
      IsCoprime (sliceTail F d r) (sliceTail G e s) →
      (¬ (X ^ (r * s + 1) ∣ resultant F G) ↔
        IsCoprime (tangentCone F r) (tangentCone G s))) ∧
    (∀ {K : Type*} [Field K] [IsAlgClosed K] (F G : (K[X])[X]) (d e r s : ℕ),
      r ≤ d → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      (F.coeff d).coeff 0 ≠ 0 → (G.coeff e).coeff 0 ≠ 0 →
      (F.coeff r).coeff 0 ≠ 0 → (G.coeff s).coeff 0 ≠ 0 →
      IsCoprime (sliceTail F d r) (sliceTail G e s) →
      (¬ (X ^ (r * s + 1) ∣ resultant F G) ↔
        ∀ t : K, (tangentCone F r).eval t ≠ 0 ∨ (tangentCone G s).eval t ≠ 0)) ∧
    (∀ {K : Type*} [Field K] (F G : (K[X])[X]) (d e r s : ℕ),
      1 ≤ r → r ≤ d → 1 ≤ s → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      (F.coeff d).coeff 0 ≠ 0 → (G.coeff e).coeff 0 ≠ 0 →
      (F.coeff r).coeff 0 ≠ 0 → (G.coeff s).coeff 0 ≠ 0 →
      IsCoprime (sliceTail F d r) (sliceTail G e s) →
      ((X ∣ resultant F G ∧ ¬ (X ^ 2 ∣ resultant F G)) ↔
        (r = 1 ∧ s = 1 ∧ IsCoprime (tangentCone F 1) (tangentCone G 1)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ F G d e r s hd he hFd hGe hF hG
    exact part1 F G d e r s hd he hFd hGe hF hG
  · intro K _ F G d e r s hd he hFd hGe hF hG
    obtain ⟨Q, hQ, _⟩ := part1 F G d e r s hd he hFd hGe hF hG
    exact ⟨Q, hQ⟩
  · intro K _ F G d e r s hd he hFd hGe hF hG hFd0 hGe0 hFr0 hGs0 hcop
    exact part3 F G d e r s hd he hFd hGe hF hG hFd0 hGe0 hFr0 hGs0 hcop
  · intro K _ _ F G d e r s hd he hFd hGe hF hG hFd0 hGe0 hFr0 hGs0 hcop
    rw [part3 F G d e r s hd he hFd hGe hF hG hFd0 hGe0 hFr0 hGs0 hcop]
    exact isCoprime_iff_no_common_root_of_isAlgClosed
  · intro K _ F G d e r s hr1 hd hs1 he hFd hGe hF hG hFd0 hGe0 hFr0 hGs0 hcop
    exact part5 F G d e r s hr1 hd hs1 he hFd hGe hF hG hFd0 hGe0 hFr0 hGs0 hcop

end OMA.S_mo_301030

theorem OMA.solution : type_of% @OMA.S_mo_301030.main :=
  @OMA.S_mo_301030.main_proof
