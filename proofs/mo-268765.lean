import OMAStatements.S_mo_268765

namespace OMA.P_mo_268765

open OMA.S_mo_268765
open LaurentPolynomial

section LaurentHelpers

variable {F : Type} [Field F]

private theorem coeff_zero_apply (m : ℤ) : (0 : LaurentPolynomial F).coeff m = 0 := by
  simp [AddMonoidAlgebra.coeff_zero]

private theorem coeff_one_apply (m : ℤ) :
    (1 : LaurentPolynomial F).coeff m = if m = 0 then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : m = 0
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem coeff_add_apply (p q : LaurentPolynomial F) (m : ℤ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

private theorem coeff_neg_apply (p : LaurentPolynomial F) (m : ℤ) :
    (-p).coeff m = -(p.coeff m) := by
  rw [AddMonoidAlgebra.coeff_neg]; rfl

private theorem coeff_sub_apply (p q : LaurentPolynomial F) (m : ℤ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, sub_eq_add_neg]

private theorem coeff_sum_apply {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial F) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add_apply, ih]

private theorem coeff_smul_int_apply (z : ℤ) (p : LaurentPolynomial F) (m : ℤ) :
    (z • p).coeff m = z • (p.coeff m) := by
  have h : (z • p).coeff = z • p.coeff := by
    induction z using Int.induction_on with
    | zero => simp [AddMonoidAlgebra.coeff_zero]
    | succ k ih =>
      rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, AddMonoidAlgebra.coeff_add, ih]
    | pred k ih =>
      rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul,
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, ih]
  rw [h]; rfl

private theorem coeff_smul_units_int_apply (u : ℤˣ) (p : LaurentPolynomial F) (m : ℤ) :
    (u • p).coeff m = u • (p.coeff m) := by
  rw [Units.smul_def, Units.smul_def]
  exact coeff_smul_int_apply (u : ℤ) p m

private theorem coeff_mul_pos {p q : LaurentPolynomial F}
    (hp : ∀ k : ℤ, k < 0 → p.coeff k = 0)
    (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) :
    (∀ m : ℤ, m < 0 → (p * q).coeff m = 0) ∧
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  constructor
  · intro m hm
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum]; apply Finset.sum_eq_zero
    intro m₁ hm₁
    rw [Finsupp.sum]; apply Finset.sum_eq_zero
    intro m₂ hm₂
    split_ifs with h
    · have h1 : ¬ m₁ < 0 := fun hlt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hlt)
      have h2 : ¬ m₂ < 0 := fun hlt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hlt)
      omega
    · rfl
  · rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum, Finset.sum_eq_single 0]
    · rw [Finsupp.sum, Finset.sum_eq_single 0]
      · simp
      · intro m₂ _ hm₂
        split_ifs with h
        · omega
        · rfl
      · intro h0
        have hq0 : q.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
        simp [hq0]
    · intro m₁ hm₁ hm₁0
      have h1 : 0 < m₁ := by
        have hne : ¬ m₁ < 0 := fun hlt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hlt)
        omega
      rw [Finsupp.sum]; apply Finset.sum_eq_zero
      intro m₂ hm₂
      split_ifs with h
      · have h2 : ¬ m₂ < 0 := fun hlt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hlt)
        omega
      · rfl
    · intro h0
      have hp0 : p.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp [hp0]

private theorem coeff_mul_neg {p q : LaurentPolynomial F}
    (hp : ∀ k : ℤ, 0 < k → p.coeff k = 0)
    (hq : ∀ k : ℤ, 0 < k → q.coeff k = 0) :
    (∀ m : ℤ, 0 < m → (p * q).coeff m = 0) ∧
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  constructor
  · intro m hm
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum]; apply Finset.sum_eq_zero
    intro m₁ hm₁
    rw [Finsupp.sum]; apply Finset.sum_eq_zero
    intro m₂ hm₂
    split_ifs with h
    · have h1 : ¬ 0 < m₁ := fun hgt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hgt)
      have h2 : ¬ 0 < m₂ := fun hgt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hgt)
      omega
    · rfl
  · rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum, Finset.sum_eq_single 0]
    · rw [Finsupp.sum, Finset.sum_eq_single 0]
      · simp
      · intro m₂ _ hm₂
        split_ifs with h
        · omega
        · rfl
      · intro h0
        have hq0 : q.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
        simp [hq0]
    · intro m₁ hm₁ hm₁0
      have h1 : m₁ < 0 := by
        have hne : ¬ 0 < m₁ := fun hgt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hgt)
        omega
      rw [Finsupp.sum]; apply Finset.sum_eq_zero
      intro m₂ hm₂
      split_ifs with h
      · have h2 : ¬ 0 < m₂ := fun hgt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hgt)
        omega
      · rfl
    · intro h0
      have hp0 : p.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp [hp0]

private theorem coeff_mul_strictNeg {p q : LaurentPolynomial F}
    (hp : ∀ k : ℤ, 0 < k → p.coeff k = 0)
    (hq : ∀ k : ℤ, 0 ≤ k → q.coeff k = 0) :
    ∀ m : ℤ, 0 ≤ m → (p * q).coeff m = 0 := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum]; apply Finset.sum_eq_zero
  intro m₁ hm₁
  rw [Finsupp.sum]; apply Finset.sum_eq_zero
  intro m₂ hm₂
  split_ifs with h
  · have h1 : ¬ 0 < m₁ := fun hgt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hgt)
    have h2 : ¬ 0 ≤ m₂ := fun hge => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hge)
    omega
  · rfl

private theorem coeff_mul_bound {p q : LaurentPolynomial F} {d₁ d₂ : ℕ}
    (hp : ∀ k : ℤ, (d₁ : ℤ) < |k| → p.coeff k = 0)
    (hq : ∀ k : ℤ, (d₂ : ℤ) < |k| → q.coeff k = 0) :
    ∀ m : ℤ, ((d₁ + d₂ : ℕ) : ℤ) < |m| → (p * q).coeff m = 0 := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum]; apply Finset.sum_eq_zero
  intro m₁ hm₁
  rw [Finsupp.sum]; apply Finset.sum_eq_zero
  intro m₂ hm₂
  split_ifs with h
  · have h1 : |m₁| ≤ (d₁ : ℤ) := not_lt.mp fun hgt => (Finsupp.mem_support_iff.mp hm₁) (hp m₁ hgt)
    have h2 : |m₂| ≤ (d₂ : ℤ) := not_lt.mp fun hgt => (Finsupp.mem_support_iff.mp hm₂) (hq m₂ hgt)
    have htri : |m| ≤ |m₁| + |m₂| := by rw [← h]; exact abs_add_le m₁ m₂
    push_cast at hm
    omega
  · rfl

private theorem coeff_prod_pos {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial F)
    (hf : ∀ i ∈ s, ∀ k : ℤ, k < 0 → (f i).coeff k = 0) :
    (∀ m : ℤ, m < 0 → (∏ i ∈ s, f i).coeff m = 0) ∧
    (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro m hm; rw [Finset.prod_empty, coeff_one_apply, if_neg (ne_of_lt hm)]
    · rw [Finset.prod_empty, Finset.prod_empty, coeff_one_apply, if_pos rfl]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := coeff_mul_pos hfa ih'.1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨hmul.1, by rw [hmul.2, ih'.2]⟩

private theorem coeff_prod_neg {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial F)
    (hf : ∀ i ∈ s, ∀ k : ℤ, 0 < k → (f i).coeff k = 0) :
    (∀ m : ℤ, 0 < m → (∏ i ∈ s, f i).coeff m = 0) ∧
    (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro m hm; rw [Finset.prod_empty, coeff_one_apply, if_neg (ne_of_gt hm)]
    · rw [Finset.prod_empty, Finset.prod_empty, coeff_one_apply, if_pos rfl]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := coeff_mul_neg hfa ih'.1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨hmul.1, by rw [hmul.2, ih'.2]⟩

private theorem coeff_prod_bound {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial F) (d : ℕ)
    (hf : ∀ i ∈ s, ∀ k : ℤ, (d : ℤ) < |k| → (f i).coeff k = 0) :
    ∀ m : ℤ, ((s.card * d : ℕ) : ℤ) < |m| → (∏ i ∈ s, f i).coeff m = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty, coeff_one_apply]
    have hm0 : m ≠ 0 := by simp at hm; omega
    exact if_neg hm0
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hcard : (insert a s).card * d = d + s.card * d := by
      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hcard] at hm
    exact coeff_mul_bound hfa ih' m hm

private theorem truncPos_coeff (p : LaurentPolynomial F) (m : ℤ) :
    (truncPos p).coeff m = if 0 ≤ m then p.coeff m else 0 := by
  change (Finsupp.filter (fun r : ℤ => 0 ≤ r) p.coeff) m = if 0 ≤ m then p.coeff m else 0
  exact Finsupp.filter_apply _ _ _

private theorem truncStrictPos_coeff (p : LaurentPolynomial F) (m : ℤ) :
    (truncStrictPos p).coeff m = if 0 < m then p.coeff m else 0 := by
  change (Finsupp.filter (fun r : ℤ => 0 < r) p.coeff) m = if 0 < m then p.coeff m else 0
  exact Finsupp.filter_apply _ _ _

private theorem truncPos_eq_self {p : LaurentPolynomial F}
    (hp : ∀ k : ℤ, k < 0 → p.coeff k = 0) : truncPos p = p := by
  ext m
  rw [truncPos_coeff]
  split_ifs with h
  · rfl
  · exact (hp m (not_le.mp h)).symm

private theorem truncStrictPos_eq_self {p : LaurentPolynomial F}
    (hp : ∀ k : ℤ, k ≤ 0 → p.coeff k = 0) : truncStrictPos p = p := by
  ext m
  rw [truncStrictPos_coeff]
  split_ifs with h
  · rfl
  · exact (hp m (not_lt.mp h)).symm

private theorem coeff_C_apply (c : F) (m : ℤ) :
    (C c).coeff m = if m = 0 then c else 0 :=
  LaurentPolynomial.C_apply c m

private theorem coeff_T_apply (k m : ℤ) :
    (T k : LaurentPolynomial F).coeff m = if k = m then 1 else 0 :=
  LaurentPolynomial.T_apply m k

private theorem coeff_one_matrix {n : ℕ} (i j : Fin n) (m : ℤ) :
    ((1 : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) i j).coeff m =
      if i = j ∧ m = 0 then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply_eq, coeff_one_apply]
  · simp [Matrix.one_apply_ne hij, hij]

end LaurentHelpers

section MatrixLoopHelpers

variable {F : Type} [Field F] {n : ℕ}

private theorem isPosLoop_one : isPosLoop (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) := by
  intro i j k hk
  rw [coeff_one_matrix, if_neg]
  intro h; exact ne_of_lt hk h.2

private theorem isNegLoop_one : isNegLoop (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) := by
  intro i j k hk
  rw [coeff_one_matrix, if_neg]
  intro h; exact ne_of_gt hk h.2

private theorem evalZero_one :
    evalZero (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [evalZero, Matrix.one_apply_eq]
  · simp [evalZero, Matrix.one_apply_ne hij]

private theorem isPosLoop_mul {M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isPosLoop M) (hN : isPosLoop N) :
    isPosLoop (M * N) ∧ evalZero (M * N) = evalZero M * evalZero N := by
  constructor
  · intro i j k hk
    rw [Matrix.mul_apply, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro r _
    exact (coeff_mul_pos (hM i r) (hN r j)).1 k hk
  · ext i j
    simp only [evalZero, Matrix.mul_apply, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    exact (coeff_mul_pos (hM i r) (hN r j)).2

private theorem isNegLoop_mul {M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isNegLoop M) (hN : isNegLoop N) :
    isNegLoop (M * N) ∧ evalZero (M * N) = evalZero M * evalZero N := by
  constructor
  · intro i j k hk
    rw [Matrix.mul_apply, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro r _
    exact (coeff_mul_neg (hM i r) (hN r j)).1 k hk
  · ext i j
    simp only [evalZero, Matrix.mul_apply, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    exact (coeff_mul_neg (hM i r) (hN r j)).2

private theorem det_pos {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)} (hM : isPosLoop M) :
    (∀ k : ℤ, k < 0 → M.det.coeff k = 0) ∧ M.det.coeff 0 = (evalZero M).det := by
  constructor
  · intro k hk
    rw [Matrix.det_apply, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro σ _
    rw [coeff_smul_units_int_apply]
    have hprod := (coeff_prod_pos Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i)).1 k hk
    rw [hprod, smul_zero]
  · rw [Matrix.det_apply, Matrix.det_apply, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [coeff_smul_units_int_apply]
    congr 1
    exact (coeff_prod_pos Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i)).2

private theorem det_neg {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)} (hM : isNegLoop M) :
    (∀ k : ℤ, 0 < k → M.det.coeff k = 0) ∧ M.det.coeff 0 = (evalZero M).det := by
  constructor
  · intro k hk
    rw [Matrix.det_apply, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro σ _
    rw [coeff_smul_units_int_apply]
    have hprod := (coeff_prod_neg Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i)).1 k hk
    rw [hprod, smul_zero]
  · rw [Matrix.det_apply, Matrix.det_apply, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [coeff_smul_units_int_apply]
    congr 1
    exact (coeff_prod_neg Finset.univ (fun i => M (σ i) i) (fun i _ => hM (σ i) i)).2

private theorem isPosLoop_updateRow {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isPosLoop M) (j i : Fin n) :
    isPosLoop (M.updateRow j (Pi.single i 1)) ∧
    evalZero (M.updateRow j (Pi.single i 1)) = (evalZero M).updateRow j (Pi.single i 1) := by
  constructor
  · intro r c k hk
    by_cases hr : r = j
    · subst hr
      rw [Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp [Pi.single_eq_same, coeff_one_apply, ne_of_lt hk]
      · simp [Pi.single_eq_of_ne hc]
    · rw [Matrix.updateRow_ne hr]
      exact hM r c k hk
  · ext r c
    by_cases hr : r = j
    · subst hr
      simp only [evalZero, Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hc]
    · simp [evalZero, Matrix.updateRow_ne hr]

private theorem isNegLoop_updateRow {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isNegLoop M) (j i : Fin n) :
    isNegLoop (M.updateRow j (Pi.single i 1)) ∧
    evalZero (M.updateRow j (Pi.single i 1)) = (evalZero M).updateRow j (Pi.single i 1) := by
  constructor
  · intro r c k hk
    by_cases hr : r = j
    · subst hr
      rw [Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp [Pi.single_eq_same, coeff_one_apply, ne_of_gt hk]
      · simp [Pi.single_eq_of_ne hc]
    · rw [Matrix.updateRow_ne hr]
      exact hM r c k hk
  · ext r c
    by_cases hr : r = j
    · subst hr
      simp only [evalZero, Matrix.updateRow_self]
      by_cases hc : c = i
      · subst hc; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hc]
    · simp [evalZero, Matrix.updateRow_ne hr]

private theorem isPosLoop_adjugate {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isPosLoop M) :
    isPosLoop M.adjugate ∧ evalZero M.adjugate = (evalZero M).adjugate := by
  constructor
  · intro i j k hk
    rw [Matrix.adjugate_apply]
    exact (det_pos (isPosLoop_updateRow hM j i).1).1 k hk
  · ext i j
    simp only [evalZero, Matrix.adjugate_apply]
    rw [(det_pos (isPosLoop_updateRow hM j i).1).2, (isPosLoop_updateRow hM j i).2]

private theorem isNegLoop_adjugate {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : isNegLoop M) :
    isNegLoop M.adjugate ∧ evalZero M.adjugate = (evalZero M).adjugate := by
  constructor
  · intro i j k hk
    rw [Matrix.adjugate_apply]
    exact (det_neg (isNegLoop_updateRow hM j i).1).1 k hk
  · ext i j
    simp only [evalZero, Matrix.adjugate_apply]
    rw [(det_neg (isNegLoop_updateRow hM j i).1).2, (isNegLoop_updateRow hM j i).2]

private theorem mul_adjugate_of_det_one {R : Type} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (h : M.det = 1) : M * M.adjugate = 1 := by
  rw [Matrix.mul_adjugate, h, one_smul]

private theorem adjugate_mul_of_det_one {R : Type} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (h : M.det = 1) : M.adjugate * M = 1 := by
  rw [Matrix.adjugate_mul, h, one_smul]

private theorem det_adjugate_of_det_one {R : Type} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (h : M.det = 1) : M.adjugate.det = 1 := by
  have h1 : (M * M.adjugate).det = 1 := by rw [mul_adjugate_of_det_one h, Matrix.det_one]
  rw [Matrix.det_mul, h, one_mul] at h1
  exact h1

private theorem isUpperTri_mul {A B : Matrix (Fin n) (Fin n) F}
    (hA : isUpperTri A) (hB : isUpperTri B) : isUpperTri (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
    rw [hB k j hjk, mul_zero]

private theorem isUnitLowerTri_mul {A B : Matrix (Fin n) (Fin n) F}
    (hA : isUnitLowerTri A) (hB : isUnitLowerTri B) : isUnitLowerTri (A * B) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i < k
    · rw [hA.1 i k hik, zero_mul]
    · have hkj : k < j := lt_of_le_of_lt (not_lt.mp hik) hij
      rw [hB.1 k j hkj, mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.2 i, hB.2 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hB.1 k i hlt, mul_zero]
      · rw [hA.1 i k hgt, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem isUpperTri_det_eq_prod {A : Matrix (Fin n) (Fin n) F} (hA : isUpperTri A) :
    A.det = ∏ i : Fin n, A i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have hex : ∃ i : Fin n, i < σ i := by
      by_contra h
      push Not at h
      have hle : ∀ i : Fin n, σ i ≤ i := h
      have heq : ∀ i : Fin n, σ i = i := by
        intro i
        have hsum : ∑ j : Fin n, (σ j).val = ∑ j : Fin n, j.val :=
          Equiv.sum_comp σ (fun j : Fin n => j.val)
        by_contra hne
        have hlt : (σ i).val < i.val := lt_of_le_of_ne (hle i) (fun hval => hne (Fin.ext hval))
        have hlt_sum : ∑ j : Fin n, (σ j).val < ∑ j : Fin n, j.val :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
        exact ne_of_lt hlt_sum hsum
      exact hσ (Equiv.ext heq)
    rcases hex with ⟨i, hi⟩
    have hprod : ∏ j : Fin n, A (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hA (σ i) i hi)
    rw [hprod, smul_zero]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

private theorem isUnitLowerTri_det {A : Matrix (Fin n) (Fin n) F} (hA : isUnitLowerTri A) :
    A.det = 1 := by
  have htr : isUpperTri A.transpose := fun i j hji => hA.1 j i hji
  rw [← Matrix.det_transpose, isUpperTri_det_eq_prod htr]
  exact Finset.prod_eq_one (fun i _ => hA.2 i)

private theorem isUpperTri_inv_of_mul_eq_one {A B : Matrix (Fin n) (Fin n) F}
    (hA : isUpperTri A) (hAB : A * B = 1) : isUpperTri B := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 : (A * B).det = 1 := by rw [hAB, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hdiag : ∀ i : Fin n, A i i ≠ 0 := by
    intro i hi
    rw [isUpperTri_det_eq_prod hA] at hdet
    exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  intro i
  induction hgap : n - 1 - i.val using Nat.strong_induction_on generalizing i with
  | h m ih =>
    intro j hji
    have h0 : (A * B) i j = 0 := by rw [hAB, Matrix.one_apply_ne (ne_of_gt hji)]
    rw [Matrix.mul_apply] at h0
    have hsum : ∑ k : Fin n, A i k * B k j = A i i * B i j := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hA i k hlt, zero_mul]
        · have hkj : j < k := lt_trans hji hgt
          have hltm : n - 1 - k.val < m := by omega
          rw [ih (n - 1 - k.val) hltm k rfl j hkj, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hdiag i)

private theorem isUnitLowerTri_inv_of_mul_eq_one {A B : Matrix (Fin n) (Fin n) F}
    (hA : isUnitLowerTri A) (hAB : A * B = 1) : isUnitLowerTri B := by
  have htri : ∀ i j : Fin n, i < j → B i j = 0 := by
    intro i
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | h m ih =>
      intro j hij
      have h0 : (A * B) i j = 0 := by rw [hAB, Matrix.one_apply_ne (ne_of_lt hij)]
      rw [Matrix.mul_apply] at h0
      have hsum : ∑ k : Fin n, A i k * B k j = B i j := by
        rw [Finset.sum_eq_single i]
        · rw [hA.2 i, one_mul]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · have hltm : k.val < m := by omega
            have hkj : k < j := lt_trans hlt hij
            rw [ih k.val hltm k rfl j hkj, mul_zero]
          · rw [hA.1 i k hgt, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at h0
      exact h0
  refine ⟨htri, fun i => ?_⟩
  have h1 : (A * B) i i = 1 := by rw [hAB, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · rw [hA.2 i, one_mul] at h1; exact h1
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [htri k i hlt, mul_zero]
    · rw [hA.1 i k hgt, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem inUMinus_mul {u₁ u₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (h1 : inUMinus u₁) (h2 : inUMinus u₂) : inUMinus (u₁ * u₂) := by
  have hm := isNegLoop_mul h1.2.1 h2.2.1
  refine ⟨by rw [Matrix.det_mul, h1.1, h2.1, mul_one], hm.1, ?_⟩
  rw [hm.2]
  exact isUnitLowerTri_mul h1.2.2 h2.2.2

private theorem inUMinus_adjugate {u : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hu : inUMinus u) : inUMinus u.adjugate := by
  have ha := isNegLoop_adjugate hu.2.1
  refine ⟨det_adjugate_of_det_one hu.1, ha.1, ?_⟩
  rw [ha.2]
  have hdet0 : (evalZero u).det = 1 := by
    rw [← (det_neg hu.2.1).2, hu.1, coeff_one_apply, if_pos rfl]
  exact isUnitLowerTri_inv_of_mul_eq_one hu.2.2 (mul_adjugate_of_det_one hdet0)

private theorem inBMin_mul {b₁ b₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (h1 : inBMin b₁) (h2 : inBMin b₂) : inBMin (b₁ * b₂) := by
  have hm := isPosLoop_mul h1.2.1 h2.2.1
  refine ⟨by rw [Matrix.det_mul, h1.1, h2.1, mul_one], hm.1, ?_⟩
  rw [hm.2]
  exact isUpperTri_mul h1.2.2 h2.2.2

private theorem inBMin_adjugate {b : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hb : inBMin b) : inBMin b.adjugate := by
  have ha := isPosLoop_adjugate hb.2.1
  refine ⟨det_adjugate_of_det_one hb.1, ha.1, ?_⟩
  rw [ha.2]
  have hdet0 : (evalZero b).det = 1 := by
    rw [← (det_pos hb.2.1).2, hb.1, coeff_one_apply, if_pos rfl]
  exact isUpperTri_inv_of_mul_eq_one hb.2.2 (mul_adjugate_of_det_one hdet0)

private theorem inUMinus_inter_inBMin {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hu : inUMinus M) (hb : inBMin M) : M = 1 := by
  ext i j m
  rw [coeff_one_matrix]
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · rw [hb.2.1 i j m hlt, if_neg (fun h => ne_of_lt hlt h.2)]
  · change evalZero M i j = if i = j ∧ (0 : ℤ) = 0 then 1 else 0
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hu.2.2.1 i j hij, if_neg (fun h => ne_of_lt hij h.1)]
    · rw [hu.2.2.2 i, if_pos ⟨rfl, rfl⟩]
    · rw [hb.2.2 i j hji, if_neg (fun h => ne_of_gt hji h.1)]
  · rw [hu.2.1 i j m hgt, if_neg (fun h => ne_of_gt hgt h.2)]

private theorem gaussian_unique {u₁ u₂ b₁ b₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hu₁ : inUMinus u₁) (hu₂ : inUMinus u₂) (hb₁ : inBMin b₁) (hb₂ : inBMin b₂)
    (heq : u₁ * b₁ = u₂ * b₂) : u₁ = u₂ ∧ b₁ = b₂ := by
  have hprod : u₂.adjugate * u₁ = b₂ * b₁.adjugate := by
    calc u₂.adjugate * u₁
        = u₂.adjugate * (u₁ * (b₁ * b₁.adjugate)) := by rw [mul_adjugate_of_det_one hb₁.1, Matrix.mul_one]
      _ = u₂.adjugate * ((u₁ * b₁) * b₁.adjugate) := by rw [Matrix.mul_assoc]
      _ = u₂.adjugate * ((u₂ * b₂) * b₁.adjugate) := by rw [heq]
      _ = (u₂.adjugate * u₂) * (b₂ * b₁.adjugate) := by simp only [Matrix.mul_assoc]
      _ = b₂ * b₁.adjugate := by rw [adjugate_mul_of_det_one hu₂.1, Matrix.one_mul]
  have hu : inUMinus (u₂.adjugate * u₁) := inUMinus_mul (inUMinus_adjugate hu₂) hu₁
  have hb : inBMin (u₂.adjugate * u₁) := by rw [hprod]; exact inBMin_mul hb₂ (inBMin_adjugate hb₁)
  have hone : u₂.adjugate * u₁ = 1 := inUMinus_inter_inBMin hu hb
  have hu_eq : u₁ = u₂ := by
    calc u₁ = (u₂ * u₂.adjugate) * u₁ := by rw [mul_adjugate_of_det_one hu₂.1, Matrix.one_mul]
      _ = u₂ * (u₂.adjugate * u₁) := by rw [Matrix.mul_assoc]
      _ = u₂ := by rw [hone, Matrix.mul_one]
  have hb_eq : b₁ = b₂ := by
    rw [hu_eq] at heq
    calc b₁ = (u₂.adjugate * u₂) * b₁ := by rw [adjugate_mul_of_det_one hu₂.1, Matrix.one_mul]
      _ = u₂.adjugate * (u₂ * b₁) := by rw [Matrix.mul_assoc]
      _ = u₂.adjugate * (u₂ * b₂) := by rw [heq]
      _ = (u₂.adjugate * u₂) * b₂ := by rw [← Matrix.mul_assoc]
      _ = b₂ := by rw [adjugate_mul_of_det_one hu₂.1, Matrix.one_mul]
  exact ⟨hu_eq, hb_eq⟩

private theorem inGMinus_sub_inUMinus {g : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hg : inGMinus g) : inUMinus g := by
  refine ⟨hg.1, hg.2.1, ?_⟩
  rw [hg.2.2]
  exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_lt hij), fun i => Matrix.one_apply_eq i⟩

private theorem inGMinus_adjugate {g : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hg : inGMinus g) : inGMinus g.adjugate := by
  have ha := isNegLoop_adjugate hg.2.1
  refine ⟨det_adjugate_of_det_one hg.1, ha.1, ?_⟩
  rw [ha.2, hg.2.2, Matrix.adjugate_one]

private theorem inGPlus_adjugate {g : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hg : inGPlus g) : inGPlus g.adjugate :=
  ⟨det_adjugate_of_det_one hg.1, (isPosLoop_adjugate hg.2).1⟩

end MatrixLoopHelpers

section Part2Filtration

variable {F : Type} [Field F] {n : ℕ}

private theorem filtration_mul {d₁ d₂ : ℕ} {M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : inFiltration d₁ M) (hN : inFiltration d₂ N) : inFiltration (d₁ + d₂) (M * N) := by
  refine ⟨by rw [Matrix.det_mul, hM.1, hN.1, mul_one], fun i j k hk => ?_⟩
  rw [Matrix.mul_apply, coeff_sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  exact coeff_mul_bound (hM.2 i r) (hN.2 r j) k hk

private theorem filtration_adjugate {d : ℕ} {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hM : inFiltration d M) : inFiltration ((n - 1) * d) M.adjugate := by
  refine ⟨det_adjugate_of_det_one hM.1, fun i j k hk => ?_⟩
  rw [Matrix.adjugate_apply, Matrix.det_apply, coeff_sum_apply]
  apply Finset.sum_eq_zero
  intro σ _
  rw [coeff_smul_units_int_apply]
  set r₀ : Fin n := σ⁻¹ j
  have hr₀ : σ r₀ = j := σ.apply_symm_apply j
  have hprod_split :
      (∏ r : Fin n, (M.updateRow j (Pi.single i 1)) (σ r) r) =
      (M.updateRow j (Pi.single i 1)) (σ r₀) r₀ *
        ∏ r ∈ Finset.univ.erase r₀, (M.updateRow j (Pi.single i 1)) (σ r) r :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)).symm
  rw [hprod_split, hr₀, Matrix.updateRow_self]
  by_cases hri : r₀ = i
  · rw [hri, Pi.single_eq_same, one_mul]
    have hcard : (Finset.univ.erase r₀).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
    have hbound : ∀ r ∈ Finset.univ.erase r₀, ∀ m : ℤ, (d : ℤ) < |m| →
        ((M.updateRow j (Pi.single i 1)) (σ r) r).coeff m = 0 := by
      intro r hr m hm
      have hne : σ r ≠ j := by
        intro heq
        have : r = r₀ := by rw [← σ.symm_apply_apply r, heq]; rfl
        exact (Finset.mem_erase.mp hr).1 this
      rw [Matrix.updateRow_ne hne]
      exact hM.2 (σ r) r m hm
    have h0 := coeff_prod_bound (Finset.univ.erase r₀) _ d hbound k (by rw [hcard]; exact hk)
    rw [hri] at h0; rw [h0, smul_zero]
  · rw [Pi.single_eq_of_ne hri, zero_mul, coeff_zero_apply, smul_zero]

private theorem filtration_exhaustive (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F))
    (hdet : M.det = 1) : ∃ d : ℕ, inFiltration d M := by
  let d : ℕ := Finset.univ.sup fun p : Fin n × Fin n =>
    (M p.1 p.2).coeff.support.sup fun k : ℤ => k.natAbs
  refine ⟨d, hdet, fun i j k hk => ?_⟩
  by_contra hne
  have hmem : k ∈ (M i j).coeff.support := Finsupp.mem_support_iff.mpr hne
  have hle1 : k.natAbs ≤ (M i j).coeff.support.sup fun m : ℤ => m.natAbs :=
    Finset.le_sup (f := fun m : ℤ => m.natAbs) hmem
  have hle2 : ((M i j).coeff.support.sup fun m : ℤ => m.natAbs) ≤ d :=
    Finset.le_sup (f := fun p : Fin n × Fin n => (M p.1 p.2).coeff.support.sup fun m : ℤ => m.natAbs)
      (Finset.mem_univ (i, j))
  have hle : k.natAbs ≤ d := le_trans hle1 hle2
  have habs : |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
  omega

end Part2Filtration

section Part3Birkhoff

variable {F : Type} [Field F] {n : ℕ}

private theorem mulVec_pos {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)} (hM : isPosLoop M)
    {v : Fin n → LaurentPolynomial F} (hv : ∀ i, ∀ m : ℤ, m < 0 → (v i).coeff m = 0) :
    ∀ i, ∀ m : ℤ, m < 0 → (M.mulVec v i).coeff m = 0 := by
  intro i m hm
  rw [Matrix.mulVec, dotProduct, coeff_sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  exact (coeff_mul_pos (hM i j) (hv j)).1 m hm

private theorem truncPos_mulVec_of_neg {g : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hg : isNegLoop g) (v : Fin n → LaurentPolynomial F) (i : Fin n) :
    truncPos (g.mulVec (fun j => truncPos (v j)) i) = truncPos (g.mulVec v i) := by
  ext m
  rw [truncPos_coeff, truncPos_coeff]
  split_ifs with hm
  · have hdiff : g.mulVec v i - g.mulVec (fun j => truncPos (v j)) i =
        g.mulVec (fun j => v j - truncPos (v j)) i := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
    have hzero : (g.mulVec (fun j => v j - truncPos (v j)) i).coeff m = 0 := by
      rw [Matrix.mulVec, dotProduct, coeff_sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      apply coeff_mul_strictNeg (hg i j) _ m hm
      intro r hr
      rw [coeff_sub_apply, truncPos_coeff, if_pos hr, sub_self]
    have hsub : (g.mulVec v i).coeff m - (g.mulVec (fun j => truncPos (v j)) i).coeff m = 0 := by
      rw [← coeff_sub_apply, hdiff, hzero]
    exact (sub_eq_zero.mp hsub).symm
  · rfl

private theorem birkhoff_iff_toeplitzPos
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) (hdet : M.det = 1) :
    (∃ gNeg gPos : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inGMinus gNeg ∧ inGPlus gPos ∧ M = gNeg * gPos) ↔
    Function.Bijective (toeplitzPos M) := by
  constructor
  · rintro ⟨gNeg, gPos, hgNeg, hgPos, rfl⟩
    have hgNeg' := inGMinus_adjugate hgNeg
    have hgPos' := inGPlus_adjugate hgPos
    let inv : PosVec F n → PosVec F n := fun v =>
      ⟨gPos.adjugate.mulVec (toeplitzPos gNeg.adjugate v).1,
        mulVec_pos hgPos'.2 (toeplitzPos gNeg.adjugate v).2⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · intro v
      apply Subtype.ext
      funext i
      change gPos.adjugate.mulVec (fun r => truncPos (gNeg.adjugate.mulVec
        (fun s => truncPos ((gNeg * gPos).mulVec v.1 s)) r)) i = v.1 i
      have h1 : (fun r => truncPos (gNeg.adjugate.mulVec
          (fun s => truncPos ((gNeg * gPos).mulVec v.1 s)) r)) = gPos.mulVec v.1 := by
        funext r
        rw [truncPos_mulVec_of_neg hgNeg'.2.1, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          adjugate_mul_of_det_one hgNeg.1, Matrix.one_mul]
        exact truncPos_eq_self (mulVec_pos hgPos.2 v.2 r)
      rw [h1, Matrix.mulVec_mulVec, adjugate_mul_of_det_one hgPos.1, Matrix.one_mulVec]
    · intro v
      apply Subtype.ext
      funext i
      change truncPos ((gNeg * gPos).mulVec (gPos.adjugate.mulVec
        (fun r => truncPos (gNeg.adjugate.mulVec v.1 r))) i) = v.1 i
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_adjugate_of_det_one hgPos.1, Matrix.mul_one,
        truncPos_mulVec_of_neg hgNeg.2.1, Matrix.mulVec_mulVec, mul_adjugate_of_det_one hgNeg.1,
        Matrix.one_mulVec]
      exact truncPos_eq_self (v.2 i)
  · intro hbij
    have hsurj := hbij.2
    have hcol : ∀ j : Fin n, ∃ c : PosVec F n,
        toeplitzPos M c = ⟨Pi.single j (1 : LaurentPolynomial F), fun i m hm => by
          by_cases hij : i = j
          · subst hij; simp [Pi.single_eq_same, coeff_one_apply, ne_of_lt hm]
          · simp [Pi.single_eq_of_ne hij]⟩ := fun j => hsurj _
    choose c hc using hcol
    let Cmat : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := fun i j => (c j).1 i
    have hCpos : isPosLoop Cmat := fun i j m hm => (c j).2 i m hm
    let gNeg : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := M * Cmat
    have hgNeg_trunc : ∀ i j : Fin n,
        truncPos (gNeg i j) = (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) i j := by
      intro i j
      have hmul : gNeg i j = M.mulVec (c j).1 i := by
        change (M * Cmat) i j = _; rw [Matrix.mul_apply]; rfl
      rw [hmul]
      have hcij := congr_fun (congr_arg Subtype.val (hc j)) i
      change truncPos (M.mulVec (c j).1 i) = Pi.single (M := fun _ => LaurentPolynomial F) j 1 i at hcij
      rw [hcij]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same, Matrix.one_apply_eq]
      · simp [Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]
    have hgNeg_neg : isNegLoop gNeg := by
      intro i j m hm
      have h1 := congr_arg (fun p : LaurentPolynomial F => p.coeff m) (hgNeg_trunc i j)
      rw [truncPos_coeff, if_pos (le_of_lt hm), coeff_one_matrix,
        if_neg (fun h => ne_of_gt hm h.2)] at h1
      exact h1
    have hgNeg_zero : evalZero gNeg = 1 := by
      ext i j
      have h1 := congr_arg (fun p : LaurentPolynomial F => p.coeff 0) (hgNeg_trunc i j)
      rw [truncPos_coeff, if_pos (le_refl 0), coeff_one_matrix] at h1
      simpa [evalZero, Matrix.one_apply] using h1
    have hdet_eq : gNeg.det = Cmat.det := by
      simp [gNeg, Matrix.det_mul, hdet]
    have hdet_C : Cmat.det = 1 := by
      ext m
      rw [coeff_one_apply]
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · rw [(det_pos hCpos).1 m hlt, if_neg (ne_of_lt hlt)]
      · rw [← hdet_eq, (det_neg hgNeg_neg).2, hgNeg_zero, Matrix.det_one, if_pos rfl]
      · rw [← hdet_eq, (det_neg hgNeg_neg).1 m hgt, if_neg (ne_of_gt hgt)]
    have hdet_gNeg : gNeg.det = 1 := by rw [hdet_eq, hdet_C]
    refine ⟨gNeg, Cmat.adjugate, ⟨hdet_gNeg, hgNeg_neg, hgNeg_zero⟩,
      ⟨det_adjugate_of_det_one hdet_C, (isPosLoop_adjugate hCpos).1⟩, ?_⟩
    calc M = M * (Cmat * Cmat.adjugate) := by rw [mul_adjugate_of_det_one hdet_C, Matrix.mul_one]
      _ = gNeg * Cmat.adjugate := by rw [Matrix.mul_assoc]

end Part3Birkhoff

section Part4ClassicalLU

variable {F : Type} [Field F]

private theorem leadingSubmatrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) (k : Fin n)
    (hA : isUnitLowerTri A) :
    leadingSubmatrix (A * B) k = leadingSubmatrix A k * leadingSubmatrix B k := by
  ext i j
  simp only [leadingSubmatrix, Matrix.submatrix_apply, Matrix.mul_apply]
  have hsum : ∑ r : Fin n, A (Fin.castLE (Nat.succ_le_of_lt k.isLt) i) r *
      B r (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) =
      ∑ r : Fin (k.val + 1), A (Fin.castLE (Nat.succ_le_of_lt k.isLt) i)
        (Fin.castLE (Nat.succ_le_of_lt k.isLt) r) *
        B (Fin.castLE (Nat.succ_le_of_lt k.isLt) r) (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE (Nat.succ_le_of_lt k.isLt))))]
    · rw [Finset.sum_image]
      intro a _ b _ hab
      exact Fin.castLE_injective _ hab
    · intro r _ hr
      have hgt : Fin.castLE (Nat.succ_le_of_lt k.isLt) i < r := by
        by_contra hle
        apply hr
        rw [Finset.mem_image]
        have hrlt : r.val < k.val + 1 := by
          have : r.val ≤ i.val := not_lt.mp hle
          omega
        exact ⟨⟨r.val, hrlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [hA.1 _ r hgt, zero_mul]
  exact hsum

private theorem leadingSubmatrix_isUnitLowerTri {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : isUnitLowerTri A) (k : Fin n) : isUnitLowerTri (leadingSubmatrix A k) :=
  ⟨fun _ _ hij => hA.1 _ _ hij, fun _ => hA.2 _⟩

private theorem leadingSubmatrix_isUpperTri {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : isUpperTri A) (k : Fin n) : isUpperTri (leadingSubmatrix A k) :=
  fun _ _ hji => hA _ _ hji

private theorem classical_lu_iff : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    A.det ≠ 0 →
    ((∃ u b : Matrix (Fin n) (Fin n) F, isUnitLowerTri u ∧ isUpperTri b ∧ A = u * b) ↔
      ∀ k : Fin n, (leadingSubmatrix A k).det ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro A _
    constructor
    · intro _ k; exact Fin.elim0 k
    · intro _
      refine ⟨1, 1, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, ?_⟩
      ext i; exact Fin.elim0 i
  | succ m ih =>
    intro A hdetA
    constructor
    · rintro ⟨u, b, hu, hb, rfl⟩ k
      rw [leadingSubmatrix_mul u b k hu, Matrix.det_mul,
        isUnitLowerTri_det (leadingSubmatrix_isUnitLowerTri hu k), one_mul]
      rw [isUpperTri_det_eq_prod (leadingSubmatrix_isUpperTri hb k)]
      have hdet_b : b.det ≠ 0 := by
        intro h0
        rw [Matrix.det_mul, h0, mul_zero] at hdetA
        exact hdetA rfl
      rw [isUpperTri_det_eq_prod hb] at hdet_b
      intro h0
      rw [Finset.prod_eq_zero_iff] at h0
      rcases h0 with ⟨i, _, hi⟩
      exact hdet_b (Finset.prod_eq_zero (Finset.mem_univ (Fin.castLE (Nat.succ_le_of_lt k.isLt) i)) hi)
    · intro hminors
      have h00 : A 0 0 ≠ 0 := by
        have h := hminors 0
        have h1 : (leadingSubmatrix A 0).det = A 0 0 := by
          have hsub : ∀ x y : Fin ((0 : Fin (m + 1)).val + 1), x = y := by
            intro x y; apply Fin.ext; have hx := x.isLt; have hy := y.isLt; simp at hx hy; omega
          rw [Matrix.det_apply, Finset.sum_eq_single 1]
          · rw [map_one, one_smul, Finset.prod_eq_single (⟨0, by simp⟩ : Fin ((0 : Fin (m + 1)).val + 1))]
            · rfl
            · intro x _ hx; exact absurd (hsub x _) hx
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro σ _ hσ
            exfalso
            exact hσ (Equiv.ext fun x => hsub (σ x) x)
          · intro h; exact absurd (Finset.mem_univ 1) h
        rw [h1] at h
        exact h
      let L₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := fun i j =>
        if i = j then 1 else if j = 0 then A i 0 * (A 0 0)⁻¹ else 0
      let L₁inv : Matrix (Fin (m + 1)) (Fin (m + 1)) F := fun i j =>
        if i = j then 1 else if j = 0 then -(A i 0 * (A 0 0)⁻¹) else 0
      have hL₁_tri : isUnitLowerTri L₁ := by
        refine ⟨fun i j hij => ?_, fun i => by simp [L₁]⟩
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero i.val hij
        simp [L₁, hne, hj0]
      have hL₁inv_tri : isUnitLowerTri L₁inv := by
        refine ⟨fun i j hij => ?_, fun i => by simp [L₁inv]⟩
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero i.val hij
        simp [L₁inv, hne, hj0]
      have hL₁_mul : L₁ * L₁inv = 1 := by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, Finset.sum_eq_single i]
          · simp [L₁, L₁inv]
          · intro r _ hri
            rcases lt_or_gt_of_ne hri with hlt | hgt
            · rw [hL₁inv_tri.1 r i hlt, mul_zero]
            · rw [hL₁_tri.1 i r hgt, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [if_neg hij]
          by_cases hj0 : j = 0
          · subst hj0
            have hi0 : i ≠ 0 := hij
            rw [Finset.sum_eq_add 0 i hi0.symm]
            · simp [L₁, L₁inv, hi0]
            · intro r _ hr0
              simp [L₁, L₁inv, hr0.1, Ne.symm hr0.2]
            · intro h; exact absurd (Finset.mem_univ 0) h
            · intro h; exact absurd (Finset.mem_univ i) h
          · apply Finset.sum_eq_zero
            intro r _
            by_cases hrj : r = j
            · subst hrj; simp [L₁, hij, hj0]
            · simp [L₁inv, hrj, hj0]
      let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) F := L₁inv * A
      have hA'00 : A' 0 0 = A 0 0 := by
        change (L₁inv * A) 0 0 = A 0 0
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · simp [L₁inv]
        · intro r _ hr0; simp [L₁inv, hr0, hr0.symm]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have hA'col0 : ∀ i : Fin m, A' i.succ 0 = 0 := by
        intro i
        change (L₁inv * A) i.succ 0 = 0
        rw [Matrix.mul_apply, Finset.sum_eq_add 0 i.succ (Fin.succ_ne_zero i).symm]
        · simp [L₁inv, Fin.succ_ne_zero, mul_assoc, inv_mul_cancel₀ h00]
        · intro r _ hr0
          simp [L₁inv, Ne.symm hr0.2, hr0.1]
        · intro h; exact absurd (Finset.mem_univ 0) h
        · intro h; exact absurd (Finset.mem_univ i.succ) h
      let S : Matrix (Fin m) (Fin m) F := fun i j => A' i.succ j.succ
      have hblock_det : ∀ (p : ℕ) (M : Matrix (Fin (p + 1)) (Fin (p + 1)) F),
          (∀ i : Fin p, M i.succ 0 = 0) →
          M.det = M 0 0 * (Matrix.of fun i j : Fin p => M i.succ j.succ).det := by
        intro p M hcol
        rw [Matrix.det_succ_column_zero]
        rw [Finset.sum_eq_single 0]
        · simp [Matrix.submatrix]
        · intro i _ hi0
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
          rw [hcol j, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have hdetS : S.det ≠ 0 := by
        have hdetA' : A'.det = A.det := by
          rw [Matrix.det_mul, isUnitLowerTri_det hL₁inv_tri, one_mul]
        have hbd := hblock_det m A' hA'col0
        have hSeq : (Matrix.of fun i j : Fin m => A' i.succ j.succ) = S := rfl
        rw [hdetA', hA'00, hSeq] at hbd
        intro h0
        rw [h0, mul_zero] at hbd
        exact hdetA hbd
      have hSminors : ∀ k : Fin m, (leadingSubmatrix S k).det ≠ 0 := by
        intro k
        have hlead := leadingSubmatrix_mul L₁inv A k.succ hL₁inv_tri
        have hdet_lead : (leadingSubmatrix A' k.succ).det = (leadingSubmatrix A k.succ).det := by
          change (leadingSubmatrix (L₁inv * A) k.succ).det = _
          rw [hlead, Matrix.det_mul,
            isUnitLowerTri_det (leadingSubmatrix_isUnitLowerTri hL₁inv_tri k.succ), one_mul]
        have hcol_k : ∀ i : Fin (k.val + 1), (leadingSubmatrix A' k.succ) i.succ 0 = 0 := by
          intro i
          exact hA'col0 (Fin.castLE (Nat.succ_le_of_lt k.isLt) i)
        have hbd := hblock_det (k.val + 1) (leadingSubmatrix A' k.succ) hcol_k
        have hsub_eq : (Matrix.of fun i j : Fin (k.val + 1) =>
            (leadingSubmatrix A' k.succ) i.succ j.succ) = leadingSubmatrix S k := by
          ext i j; rfl
        have h00_k : (leadingSubmatrix A' k.succ) 0 0 = A 0 0 := hA'00
        rw [hsub_eq, h00_k, hdet_lead] at hbd
        intro h0
        rw [h0, mul_zero] at hbd
        exact hminors k.succ hbd
      obtain ⟨uS, bS, huS, hbS, hS⟩ := (ih S hdetS).mpr hSminors
      let U₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
        Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => uS i j))
      let B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
        Fin.cases (fun j => A' 0 j) (fun i => Fin.cases 0 (fun j => bS i j))
      have hU₂_tri : isUnitLowerTri U₂ := by
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl 0)
            | succ j' => simp [U₂]
          | succ i' =>
            cases j using Fin.cases with
            | zero => exact absurd hij (Nat.not_lt_zero _)
            | succ j' =>
              have hlt : i' < j' := Fin.succ_lt_succ_iff.mp hij
              simpa [U₂] using huS.1 i' j' hlt
        · cases i using Fin.cases with
          | zero => simp [U₂]
          | succ i' => simpa [U₂] using huS.2 i'
      have hB₀_tri : isUpperTri B₀ := by
        intro i j hji
        cases i using Fin.cases with
        | zero => exact absurd hji (Nat.not_lt_zero _)
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp [B₀]
          | succ j' =>
            have hlt : j' < i' := Fin.succ_lt_succ_iff.mp hji
            simpa [B₀] using hbS i' j' hlt
      have hA'_eq : A' = U₂ * B₀ := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        cases i using Fin.cases with
        | zero =>
          simp [U₂, B₀]
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            simp [U₂, B₀, hA'col0 i']
          | succ j' =>
            have hmul := congr_fun (congr_fun hS i') j'
            simpa [S, U₂, B₀, Matrix.mul_apply] using hmul
      refine ⟨L₁ * U₂, B₀, isUnitLowerTri_mul hL₁_tri hU₂_tri, hB₀_tri, ?_⟩
      calc A = (L₁ * L₁inv) * A := by rw [hL₁_mul, Matrix.one_mul]
        _ = L₁ * A' := by rw [Matrix.mul_assoc]
        _ = L₁ * (U₂ * B₀) := by rw [hA'_eq]
        _ = (L₁ * U₂) * B₀ := by rw [Matrix.mul_assoc]

private theorem mapC_isPosLoop {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    isPosLoop (A.map C) := by
  intro i j k hk
  simp [Matrix.map_apply, ne_of_lt hk]

private theorem mapC_isNegLoop {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    isNegLoop (A.map C) := by
  intro i j k hk
  simp [Matrix.map_apply, ne_of_gt hk]

private theorem mapC_evalZero {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    evalZero (A.map C) = A := by
  ext i j
  simp [evalZero, Matrix.map_apply]

private theorem mapC_det {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (A.map C).det = C A.det :=
  (RingHom.map_det C A).symm

private theorem gaussian_iff_birkhoff_minors {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) (hdet : M.det = 1) :
    (∃ u b : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inUMinus u ∧ inBMin b ∧ M = u * b) ↔
    (∃ gNeg gPos : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inGMinus gNeg ∧ inGPlus gPos ∧ M = gNeg * gPos ∧
      ∀ k : Fin n, (leadingSubmatrix (evalZero gPos) k).det ≠ 0) := by
  constructor
  · rintro ⟨u, b, hu, hb, rfl⟩
    let u₀ : Matrix (Fin n) (Fin n) F := evalZero u
    let u₀L : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := u₀.map C
    have hu₀_det : u₀.det = 1 := isUnitLowerTri_det hu.2.2
    have hu₀L_det : u₀L.det = 1 := by rw [mapC_det, hu₀_det, map_one]
    have hu₀L_neg : isNegLoop u₀L := mapC_isNegLoop u₀
    have hu₀L_pos : isPosLoop u₀L := mapC_isPosLoop u₀
    let gNeg : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := u * u₀L.adjugate
    let gPos : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := u₀L * b
    have hgNeg : inGMinus gNeg := by
      have ha := isNegLoop_adjugate hu₀L_neg
      have hm := isNegLoop_mul hu.2.1 ha.1
      refine ⟨by rw [Matrix.det_mul, hu.1, det_adjugate_of_det_one hu₀L_det, mul_one], hm.1, ?_⟩
      rw [hm.2, ha.2, mapC_evalZero]
      exact mul_adjugate_of_det_one hu₀_det
    have hgPos : inGPlus gPos := by
      have hm := isPosLoop_mul hu₀L_pos hb.2.1
      exact ⟨by rw [Matrix.det_mul, hu₀L_det, hb.1, one_mul], hm.1⟩
    have hM_eq : u * b = gNeg * gPos := by
      calc u * b = u * ((u₀L.adjugate * u₀L) * b) := by
            rw [adjugate_mul_of_det_one hu₀L_det, Matrix.one_mul]
        _ = (u * u₀L.adjugate) * (u₀L * b) := by simp [Matrix.mul_assoc]
    have hgPos_zero : evalZero gPos = u₀ * evalZero b := by
      rw [(isPosLoop_mul hu₀L_pos hb.2.1).2, mapC_evalZero]
    have hdet_gPos0 : (evalZero gPos).det ≠ 0 := by
      rw [← (det_pos hgPos.2).2, hgPos.1, coeff_one_apply, if_pos rfl]
      exact one_ne_zero
    have hminors := (classical_lu_iff n (evalZero gPos) hdet_gPos0).mp
      ⟨u₀, evalZero b, hu.2.2, hb.2.2, hgPos_zero⟩
    exact ⟨gNeg, gPos, hgNeg, hgPos, hM_eq, hminors⟩
  · rintro ⟨gNeg, gPos, hgNeg, hgPos, rfl, hminors⟩
    have hdet_gPos0 : (evalZero gPos).det ≠ 0 := by
      rw [← (det_pos hgPos.2).2, hgPos.1, coeff_one_apply, if_pos rfl]
      exact one_ne_zero
    obtain ⟨u₀, b₀, hu₀, hb₀, hgPos0⟩ := (classical_lu_iff n (evalZero gPos) hdet_gPos0).mpr hminors
    let u₀L : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := u₀.map C
    have hu₀_det : u₀.det = 1 := isUnitLowerTri_det hu₀
    have hu₀L_det : u₀L.det = 1 := by rw [mapC_det, hu₀_det, map_one]
    have hu₀L_neg : isNegLoop u₀L := mapC_isNegLoop u₀
    have hu₀L_pos : isPosLoop u₀L := mapC_isPosLoop u₀
    let u : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := gNeg * u₀L
    let b : Matrix (Fin n) (Fin n) (LaurentPolynomial F) := u₀L.adjugate * gPos
    have hu : inUMinus u := by
      have hm := isNegLoop_mul hgNeg.2.1 hu₀L_neg
      refine ⟨by rw [Matrix.det_mul, hgNeg.1, hu₀L_det, mul_one], hm.1, ?_⟩
      rw [hm.2, hgNeg.2.2, mapC_evalZero, Matrix.one_mul]
      exact hu₀
    have hb : inBMin b := by
      have ha := isPosLoop_adjugate hu₀L_pos
      have hm := isPosLoop_mul ha.1 hgPos.2
      refine ⟨by rw [Matrix.det_mul, det_adjugate_of_det_one hu₀L_det, hgPos.1, one_mul], hm.1, ?_⟩
      rw [hm.2, ha.2, mapC_evalZero, hgPos0, ← Matrix.mul_assoc,
        adjugate_mul_of_det_one hu₀_det, Matrix.one_mul]
      exact hb₀
    refine ⟨u, b, hu, hb, ?_⟩
    calc gNeg * gPos = gNeg * ((u₀L * u₀L.adjugate) * gPos) := by
          rw [mul_adjugate_of_det_one hu₀L_det, Matrix.one_mul]
      _ = (gNeg * u₀L) * (u₀L.adjugate * gPos) := by simp [Matrix.mul_assoc]

end Part4ClassicalLU

section Part5IwahoriProjection

variable {F : Type} [Field F] {n : ℕ}

private theorem mulVec_iwahori_of_inBMin {b : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hb : inBMin b) (k : ℕ) (v : IwahoriVec F n k) :
    (∀ i : Fin n, ∀ m : ℤ, m < 0 → (b.mulVec v.1 i).coeff m = 0) ∧
    (∀ i : Fin n, k ≤ i.val → (b.mulVec v.1 i).coeff 0 = 0) := by
  refine ⟨mulVec_pos hb.2.1 v.2.1, fun i hi => ?_⟩
  rw [Matrix.mulVec, dotProduct, coeff_sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [(coeff_mul_pos (hb.2.1 i j) (v.2.1 j)).2]
  by_cases hji : j < i
  · change evalZero b i j * _ = 0; rw [hb.2.2 i j hji, zero_mul]
  · have hj : k ≤ j.val := le_trans hi (not_lt.mp hji)
    rw [v.2.2 j hj, mul_zero]

private theorem projW_eq_self {k : ℕ} (v : IwahoriVec F n k) (i : Fin n) :
    (if i.val < k then truncPos (v.1 i) else truncStrictPos (v.1 i)) = v.1 i := by
  by_cases hi : i.val < k
  · rw [if_pos hi]; exact truncPos_eq_self (v.2.1 i)
  · rw [if_neg hi]
    apply truncStrictPos_eq_self
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact v.2.1 i m hlt
    · exact v.2.2 i (not_lt.mp hi)

private theorem projW_mulVec_of_inUMinus {u : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hu : inUMinus u) (k : ℕ) (v : Fin n → LaurentPolynomial F) (i : Fin n) :
    let pv : Fin n → LaurentPolynomial F :=
      fun j => if j.val < k then truncPos (v j) else truncStrictPos (v j)
    (if i.val < k then truncPos (u.mulVec pv i) else truncStrictPos (u.mulVec pv i)) =
    (if i.val < k then truncPos (u.mulVec v i) else truncStrictPos (u.mulVec v i)) := by
  intro pv
  have hdiff : u.mulVec v i - u.mulVec pv i = u.mulVec (fun j => v j - pv j) i := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  have hterm_pos : ∀ m : ℤ, 0 < m → (u.mulVec (fun j => v j - pv j) i).coeff m = 0 := by
    intro m hm
    rw [Matrix.mulVec, dotProduct, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    apply (coeff_mul_neg (hu.2.1 i j) _).1 m hm
    intro r hr
    rw [coeff_sub_apply]
    dsimp only [pv]
    by_cases hj : j.val < k
    · rw [if_pos hj, truncPos_coeff, if_pos (le_of_lt hr), sub_self]
    · rw [if_neg hj, truncStrictPos_coeff, if_pos hr, sub_self]
  have hterm_zero : i.val < k → (u.mulVec (fun j => v j - pv j) i).coeff 0 = 0 := by
    intro hik
    rw [Matrix.mulVec, dotProduct, coeff_sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hneg_j : ∀ r : ℤ, 0 < r → (v j - pv j).coeff r = 0 := by
      intro r hr
      rw [coeff_sub_apply]
      dsimp only [pv]
      by_cases hj : j.val < k
      · rw [if_pos hj, truncPos_coeff, if_pos (le_of_lt hr), sub_self]
      · rw [if_neg hj, truncStrictPos_coeff, if_pos hr, sub_self]
    rw [(coeff_mul_neg (hu.2.1 i j) hneg_j).2]
    by_cases hj : j.val < k
    · have h0 : (v j - pv j).coeff 0 = 0 := by
        rw [coeff_sub_apply]; dsimp only [pv]
        rw [if_pos hj, truncPos_coeff, if_pos (le_refl 0), sub_self]
      rw [h0, mul_zero]
    · have hij : i < j := Fin.mk_lt_mk.mpr (lt_of_lt_of_le hik (not_lt.mp hj))
      have hu0 : (u i j).coeff 0 = 0 := hu.2.2.1 i j hij
      rw [hu0, zero_mul]
  by_cases hi : i.val < k
  · rw [if_pos hi, if_pos hi]
    ext m
    rw [truncPos_coeff, truncPos_coeff]
    split_ifs with hm
    · have hz : (u.mulVec (fun j => v j - pv j) i).coeff m = 0 := by
        rcases lt_or_eq_of_le hm with hgt | rfl
        · exact hterm_pos m hgt
        · exact hterm_zero hi
      have hsub : (u.mulVec v i).coeff m - (u.mulVec pv i).coeff m = 0 := by
        rw [← coeff_sub_apply, hdiff, hz]
      exact (sub_eq_zero.mp hsub).symm
    · rfl
  · rw [if_neg hi, if_neg hi]
    ext m
    rw [truncStrictPos_coeff, truncStrictPos_coeff]
    split_ifs with hm
    · have hz := hterm_pos m hm
      have hsub : (u.mulVec v i).coeff m - (u.mulVec pv i).coeff m = 0 := by
        rw [← coeff_sub_apply, hdiff, hz]
      exact (sub_eq_zero.mp hsub).symm
    · rfl

private theorem toeplitzW_bijective_of_gaussian
    {u b : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hu : inUMinus u) (hb : inBMin b) (k : ℕ) :
    Function.Bijective (toeplitzW k (u * b)) := by
  have hu' := inUMinus_adjugate hu
  have hb' := inBMin_adjugate hb
  let inv : IwahoriVec F n k → IwahoriVec F n k := fun v =>
    ⟨b.adjugate.mulVec (toeplitzW k u.adjugate v).1,
      mulVec_iwahori_of_inBMin hb' k (toeplitzW k u.adjugate v)⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    funext i
    have h1 : (toeplitzW k u.adjugate (toeplitzW k (u * b) v)).1 = b.mulVec v.1 := by
      funext r
      change (if r.val < k then truncPos (u.adjugate.mulVec (toeplitzW k (u * b) v).1 r)
        else truncStrictPos (u.adjugate.mulVec (toeplitzW k (u * b) v).1 r)) = b.mulVec v.1 r
      dsimp only [toeplitzW]
      rw [projW_mulVec_of_inUMinus hu' k ((u * b).mulVec v.1) r, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, adjugate_mul_of_det_one hu.1, Matrix.one_mul]
      exact projW_eq_self ⟨b.mulVec v.1, mulVec_iwahori_of_inBMin hb k v⟩ r
    change b.adjugate.mulVec (toeplitzW k u.adjugate (toeplitzW k (u * b) v)).1 i = v.1 i
    rw [h1, Matrix.mulVec_mulVec, adjugate_mul_of_det_one hb.1, Matrix.one_mulVec]
  · intro v
    apply Subtype.ext
    funext i
    change (if i.val < k then truncPos ((u * b).mulVec (b.adjugate.mulVec (toeplitzW k u.adjugate v).1) i)
      else truncStrictPos ((u * b).mulVec (b.adjugate.mulVec (toeplitzW k u.adjugate v).1) i)) = v.1 i
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_adjugate_of_det_one hb.1, Matrix.mul_one]
    dsimp only [toeplitzW]
    rw [projW_mulVec_of_inUMinus hu k (u.adjugate.mulVec v.1) i, Matrix.mulVec_mulVec,
      mul_adjugate_of_det_one hu.1, Matrix.one_mulVec]
    exact projW_eq_self v i

private theorem toeplitzW_comp_gMinus
    {gNeg gPos : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hgNeg : inGMinus gNeg) (k : ℕ) :
    toeplitzW k (gNeg * gPos) = (toeplitzW k gNeg) ∘ (toeplitzW k gPos) := by
  funext v
  apply Subtype.ext
  funext i
  change (if i.val < k then truncPos ((gNeg * gPos).mulVec v.1 i)
    else truncStrictPos ((gNeg * gPos).mulVec v.1 i)) =
    (if i.val < k then truncPos (gNeg.mulVec (toeplitzW k gPos v).1 i)
    else truncStrictPos (gNeg.mulVec (toeplitzW k gPos v).1 i))
  dsimp only [toeplitzW]
  rw [projW_mulVec_of_inUMinus (inGMinus_sub_inUMinus hgNeg) k (gPos.mulVec v.1) i,
    Matrix.mulVec_mulVec]

private theorem leading_minor_ne_zero_of_toeplitzW_inj
    {gPos : Matrix (Fin n) (Fin n) (LaurentPolynomial F)} (hgPos : inGPlus gPos)
    (k : Fin n) (hinj : Function.Injective (toeplitzW (k.val + 1) gPos)) :
    (leadingSubmatrix (evalZero gPos) k).det ≠ 0 := by
  have hker : ∀ x : Fin (k.val + 1) → F,
      (leadingSubmatrix (evalZero gPos) k).mulVec x = 0 → x = 0 := by
    intro x hx
    let vVec : Fin n → LaurentPolynomial F := fun i =>
      if hi : i.val < k.val + 1 then C (x ⟨i.val, hi⟩) else 0
    have hv_mem : (∀ i : Fin n, ∀ m : ℤ, m < 0 → (vVec i).coeff m = 0) ∧
        (∀ i : Fin n, k.val + 1 ≤ i.val → (vVec i).coeff 0 = 0) := by
      refine ⟨fun i m hm => ?_, fun i hi => ?_⟩
      · dsimp only [vVec]
        split_ifs with h
        · rw [coeff_C_apply, if_neg (ne_of_lt hm)]
        · exact coeff_zero_apply m
      · dsimp only [vVec]
        rw [dif_neg (not_lt.mpr hi), coeff_zero_apply]
    let v : IwahoriVec F n (k.val + 1) := ⟨vVec, hv_mem⟩
    let w : IwahoriVec F n (k.val + 1) := toeplitzW (k.val + 1) gPos v
    have hw_zero : ∀ i : Fin n, (w.1 i).coeff 0 = 0 := by
      intro i
      change (if i.val < k.val + 1 then truncPos (gPos.mulVec vVec i)
        else truncStrictPos (gPos.mulVec vVec i)).coeff 0 = 0
      by_cases hi : i.val < k.val + 1
      · rw [if_pos hi, truncPos_coeff, if_pos (le_refl 0)]
        rw [Matrix.mulVec, dotProduct, coeff_sum_apply]
        have hsum : ∑ j : Fin n, (gPos i j * vVec j).coeff 0 =
            (leadingSubmatrix (evalZero gPos) k).mulVec x ⟨i.val, hi⟩ := by
          rw [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE (Nat.succ_le_of_lt k.isLt))))]
          · rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro j _
              have hvj := hv_mem.1 (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)
              rw [(coeff_mul_pos (hgPos.2 i _) hvj).2]
              simp only [vVec, Fin.val_castLE, j.isLt, ↓reduceDIte, coeff_C_apply, ↓reduceIte,
                leadingSubmatrix, Matrix.submatrix_apply, evalZero]
              rfl
            · intro a _ b _ hab; exact Fin.castLE_injective _ hab
          · intro j _ hj
            have hge : ¬ j.val < k.val + 1 := by
              intro hlt
              apply hj
              rw [Finset.mem_image]
              exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            have hvj : vVec j = 0 := dif_neg hge
            rw [hvj, mul_zero, coeff_zero_apply]
        rw [hsum, hx]; rfl
      · rw [if_neg hi, truncStrictPos_coeff, if_neg (lt_irrefl 0)]
    let yVec : Fin n → LaurentPolynomial F := gPos.adjugate.mulVec w.1
    have hgPos' := inGPlus_adjugate hgPos
    have hy_zero : ∀ i : Fin n, (yVec i).coeff 0 = 0 := by
      intro i
      dsimp only [yVec]
      rw [Matrix.mulVec, dotProduct, coeff_sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [(coeff_mul_pos (hgPos'.2 i j) (w.2.1 j)).2, hw_zero j, mul_zero]
    let y : IwahoriVec F n (k.val + 1) :=
      ⟨yVec, ⟨mulVec_pos hgPos'.2 w.2.1, fun i _ => hy_zero i⟩⟩
    have hy_img : toeplitzW (k.val + 1) gPos y = w := by
      apply Subtype.ext
      funext i
      change (if i.val < k.val + 1 then truncPos (gPos.mulVec yVec i)
        else truncStrictPos (gPos.mulVec yVec i)) = w.1 i
      have hgy : gPos.mulVec yVec = w.1 := by
        rw [Matrix.mulVec_mulVec, mul_adjugate_of_det_one hgPos.1, Matrix.one_mulVec]
      rw [hgy]
      exact projW_eq_self w i
    have hvy : v = y := hinj (hy_img.symm)
    funext j
    have hj := congr_arg (fun p : LaurentPolynomial F => p.coeff 0)
      (congr_fun (congr_arg Subtype.val hvy) (Fin.castLE (Nat.succ_le_of_lt k.isLt) j))
    change (vVec (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)).coeff 0 =
      (yVec (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)).coeff 0 at hj
    rw [hy_zero] at hj
    simp only [vVec, Fin.val_castLE, j.isLt, ↓reduceDIte, coeff_C_apply, ↓reduceIte] at hj
    exact hj
  have hinj : Function.Injective (leadingSubmatrix (evalZero gPos) k).mulVecLin :=
    LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr hker)
  have hsurj : Function.Surjective (leadingSubmatrix (evalZero gPos) k).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  choose col hcol using fun j : Fin (k.val + 1) => hsurj (Pi.single j 1)
  let B : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) F := fun i j => col j i
  have hAB : leadingSubmatrix (evalZero gPos) k * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hj := congr_fun (hcol j) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B,
      Matrix.one_apply, Pi.single_apply, eq_comm] using hj
  intro hdet0
  have h1 : (leadingSubmatrix (evalZero gPos) k * B).det = 1 := by rw [hAB, Matrix.det_one]
  rw [Matrix.det_mul, hdet0, zero_mul] at h1
  exact zero_ne_one h1

private theorem gaussian_iff_all_toeplitzW
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) (hdet : M.det = 1) :
    (∃ u b : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inUMinus u ∧ inBMin b ∧ M = u * b) ↔
    (∀ k : ℕ, k ≤ n → Function.Bijective (toeplitzW k M)) := by
  constructor
  · rintro ⟨u, b, hu, hb, rfl⟩ k _
    exact toeplitzW_bijective_of_gaussian hu hb k
  · intro hall
    have hbij_n := hall n (le_refl n)
    -- Equivalence between PosVec F n and IwahoriVec F n n
    let eTo : PosVec F n → IwahoriVec F n n := fun v =>
      ⟨v.1, ⟨v.2, fun i hi => absurd i.isLt (not_lt.mpr hi)⟩⟩
    let eFrom : IwahoriVec F n n → PosVec F n := fun v => ⟨v.1, v.2.1⟩
    have hcomm : toeplitzPos M = eFrom ∘ toeplitzW n M ∘ eTo := by
      funext v
      apply Subtype.ext
      funext i
      change truncPos (M.mulVec v.1 i) =
        if i.val < n then truncPos (M.mulVec v.1 i) else truncStrictPos (M.mulVec v.1 i)
      rw [if_pos i.isLt]
    have hbij_pos : Function.Bijective (toeplitzPos M) := by
      rw [hcomm]
      have heFrom : Function.Bijective eFrom :=
        Function.bijective_iff_has_inverse.mpr ⟨eTo, fun _ => rfl, fun _ => rfl⟩
      have heTo : Function.Bijective eTo :=
        Function.bijective_iff_has_inverse.mpr ⟨eFrom, fun _ => rfl, fun _ => rfl⟩
      exact heFrom.comp (hbij_n.comp heTo)
    obtain ⟨gNeg, gPos, hgNeg, hgPos, hM_eq⟩ := (birkhoff_iff_toeplitzPos M hdet).mpr hbij_pos
    rw [gaussian_iff_birkhoff_minors M hdet]
    refine ⟨gNeg, gPos, hgNeg, hgPos, hM_eq, fun k => ?_⟩
    have hbij_k := hall (k.val + 1) (Nat.succ_le_of_lt k.isLt)
    rw [hM_eq, toeplitzW_comp_gMinus hgNeg (k.val + 1)] at hbij_k
    have hinj_gPos : Function.Injective (toeplitzW (k.val + 1) gPos) :=
      Function.Injective.of_comp hbij_k.1
    exact leading_minor_ne_zero_of_toeplitzW_inj hgPos k hinj_gPos

end Part5IwahoriProjection

section Part6Periodic

variable {F : Type} [Field F] {n : ℕ}

private theorem toPeriodic_periodic (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) (i j : ℤ) :
    toPeriodic hn M (i + n) (j + n) = toPeriodic hn M i j := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hne : (n : ℤ) ≠ 0 := ne_of_gt hpos
  simp only [toPeriodic]
  have hmod_i : (i + (n : ℤ)) % (n : ℤ) = i % (n : ℤ) := Int.add_emod_right i (n : ℤ)
  have hmod_j : (j + (n : ℤ)) % (n : ℤ) = j % (n : ℤ) := Int.add_emod_right j (n : ℤ)
  have hdiv_i : (i + (n : ℤ)) / (n : ℤ) = i / (n : ℤ) + 1 := by
    simpa [one_mul] using Int.add_mul_ediv_right i 1 hne
  have hdiv_j : (j + (n : ℤ)) / (n : ℤ) = j / (n : ℤ) + 1 := by
    simpa [one_mul] using Int.add_mul_ediv_right j 1 hne
  have hsub : (j + (n : ℤ)) / (n : ℤ) - (i + (n : ℤ)) / (n : ℤ) = j / (n : ℤ) - i / (n : ℤ) := by
    rw [hdiv_i, hdiv_j]; omega
  rw [hsub]
  have hi1 := Int.emod_nonneg (i + (n : ℤ)) hne
  have hi2 := Int.emod_lt_of_pos (i + (n : ℤ)) hpos
  have hi3 := Int.emod_nonneg i hne
  have hi4 := Int.emod_lt_of_pos i hpos
  have hj1 := Int.emod_nonneg (j + (n : ℤ)) hne
  have hj2 := Int.emod_lt_of_pos (j + (n : ℤ)) hpos
  have hj3 := Int.emod_nonneg j hne
  have hj4 := Int.emod_lt_of_pos j hpos
  have hi_fin : (⟨((i + (n : ℤ)) % (n : ℤ)).toNat, by omega⟩ : Fin n) =
      ⟨(i % (n : ℤ)).toNat, by omega⟩ := Fin.ext (by simp [hmod_i])
  have hj_fin : (⟨((j + (n : ℤ)) % (n : ℤ)).toNat, by omega⟩ : Fin n) =
      ⟨(j % (n : ℤ)).toNat, by omega⟩ := Fin.ext (by simp [hmod_j])
  rw [hi_fin, hj_fin]

private theorem toPeriodic_eval (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) (r s : Fin n) (q : ℤ) :
    toPeriodic hn M (r.val : ℤ) (q * (n : ℤ) + (s.val : ℤ)) = (M r s).coeff q := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hne : (n : ℤ) ≠ 0 := ne_of_gt hpos
  have hr_mod : (r.val : ℤ) % (n : ℤ) = (r.val : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg r.val) (Int.ofNat_lt.mpr r.isLt)
  have hr_div : (r.val : ℤ) / (n : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r.val) (Int.ofNat_lt.mpr r.isLt)
  have hs_mod : (q * (n : ℤ) + (s.val : ℤ)) % (n : ℤ) = (s.val : ℤ) := by
    rw [Int.add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg s.val) (Int.ofNat_lt.mpr s.isLt)
  have hs_div : (q * (n : ℤ) + (s.val : ℤ)) / (n : ℤ) = q := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ hne,
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg s.val) (Int.ofNat_lt.mpr s.isLt), zero_add]
  simp only [toPeriodic, hr_div, hs_div, sub_zero]
  have h1 : (⟨((r.val : ℤ) % (n : ℤ)).toNat, by omega⟩ : Fin n) = r := by
    apply Fin.ext; simp [hr_mod]
  have h2 : (⟨((q * (n : ℤ) + (s.val : ℤ)) % (n : ℤ)).toNat, by omega⟩ : Fin n) = s := by
    apply Fin.ext; simp [hs_mod]
  rw [h1, h2]

private theorem toPeriodic_injective (hn : 0 < n)
    (M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F))
    (h : toPeriodic hn M = toPeriodic hn N) : M = N := by
  ext r s q
  rw [← toPeriodic_eval hn M r s q, ← toPeriodic_eval hn N r s q, h]

private theorem inBMin_iff_toPeriodic (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) :
    inBMin M ↔ (M.det = 1 ∧ ∀ i j : ℤ, j < i → toPeriodic hn M i j = 0) := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  constructor
  · rintro ⟨hdet, hposM, htri⟩
    refine ⟨hdet, fun i j hji => ?_⟩
    simp only [toPeriodic]
    have hi_eq : (n : ℤ) * (i / (n : ℤ)) + i % (n : ℤ) = i := Int.mul_ediv_add_emod i (n : ℤ)
    have hj_eq : (n : ℤ) * (j / (n : ℤ)) + j % (n : ℤ) = j := Int.mul_ediv_add_emod j (n : ℤ)
    have hi_nn : 0 ≤ i % (n : ℤ) := Int.emod_nonneg i (ne_of_gt hpos)
    have hi_lt : i % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos i hpos
    have hj_nn : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j (ne_of_gt hpos)
    have hj_lt : j % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos j hpos
    rcases lt_trichotomy (j / (n : ℤ)) (i / (n : ℤ)) with hlt | heq | hgt
    · exact hposM _ _ (j / (n : ℤ) - i / (n : ℤ)) (by omega)
    · rw [heq, sub_self]
      have hmul_eq : (n : ℤ) * (j / (n : ℤ)) = (n : ℤ) * (i / (n : ℤ)) := by rw [heq]
      have hrm : j % (n : ℤ) < i % (n : ℤ) := by omega
      exact htri _ _ (Fin.mk_lt_mk.mpr (by omega))
    · exfalso
      have h1 : (n : ℤ) * (i / (n : ℤ) + 1) ≤ (n : ℤ) * (j / (n : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (le_of_lt hpos)
      rw [Int.mul_add, Int.mul_one] at h1
      omega
  · rintro ⟨hdet, hzero⟩
    refine ⟨hdet, fun r s q hq => ?_, fun r s hrs => ?_⟩
    · rw [← toPeriodic_eval hn M r s q]
      apply hzero
      have h1 : q * (n : ℤ) ≤ -((n : ℤ)) := by
        have := Int.mul_le_mul_of_nonneg_right (show q ≤ -1 by omega) (le_of_lt hpos)
        simpa using this
      have hs : (s.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr s.isLt
      have hr : (0 : ℤ) ≤ (r.val : ℤ) := Int.natCast_nonneg r.val
      omega
    · change (M r s).coeff 0 = 0
      rw [← toPeriodic_eval hn M r s 0]
      apply hzero
      simp only [zero_mul, zero_add]
      exact Int.ofNat_lt.mpr hrs

private theorem inUMinus_iff_toPeriodic (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) :
    inUMinus M ↔ (M.det = 1 ∧ (∀ i j : ℤ, i < j → toPeriodic hn M i j = 0) ∧
      ∀ i : ℤ, toPeriodic hn M i i = 1) := by
  have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  constructor
  · rintro ⟨hdet, hnegM, htri⟩
    refine ⟨hdet, fun i j hij => ?_, fun i => ?_⟩
    · simp only [toPeriodic]
      have hi_eq : (n : ℤ) * (i / (n : ℤ)) + i % (n : ℤ) = i := Int.mul_ediv_add_emod i (n : ℤ)
      have hj_eq : (n : ℤ) * (j / (n : ℤ)) + j % (n : ℤ) = j := Int.mul_ediv_add_emod j (n : ℤ)
      have hi_nn : 0 ≤ i % (n : ℤ) := Int.emod_nonneg i (ne_of_gt hpos)
      have hi_lt : i % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos i hpos
      have hj_nn : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j (ne_of_gt hpos)
      have hj_lt : j % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos j hpos
      rcases lt_trichotomy (i / (n : ℤ)) (j / (n : ℤ)) with hlt | heq | hgt
      · exact hnegM _ _ (j / (n : ℤ) - i / (n : ℤ)) (by omega)
      · rw [heq, sub_self]
        have hmul_eq : (n : ℤ) * (i / (n : ℤ)) = (n : ℤ) * (j / (n : ℤ)) := by rw [heq]
        have hrm : i % (n : ℤ) < j % (n : ℤ) := by omega
        exact htri.1 _ _ (Fin.mk_lt_mk.mpr (by omega))
      · exfalso
        have h1 : (n : ℤ) * (j / (n : ℤ) + 1) ≤ (n : ℤ) * (i / (n : ℤ)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (le_of_lt hpos)
        rw [Int.mul_add, Int.mul_one] at h1
        omega
    · simp only [toPeriodic, sub_self]
      exact htri.2 _
  · rintro ⟨hdet, hzero, hdiag⟩
    refine ⟨hdet, fun r s q hq => ?_, ⟨fun r s hrs => ?_, fun r => ?_⟩⟩
    · rw [← toPeriodic_eval hn M r s q]
      apply hzero
      have h1 : (n : ℤ) ≤ q * (n : ℤ) := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ q by omega) (le_of_lt hpos)
        simpa using this
      have hr : (r.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr r.isLt
      have hs : (0 : ℤ) ≤ (s.val : ℤ) := Int.natCast_nonneg s.val
      omega
    · change (M r s).coeff 0 = 0
      rw [← toPeriodic_eval hn M r s 0]
      apply hzero
      simp only [zero_mul, zero_add]
      exact Int.ofNat_lt.mpr hrs
    · change (M r r).coeff 0 = 1
      rw [← toPeriodic_eval hn M r r 0]
      simpa using hdiag (r.val : ℤ)

end Part6Periodic

section Part7Witnesses

variable {F : Type} [Field F]

private theorem T_mul_T_neg_one :
    (T 1 : LaurentPolynomial F) * T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add]
  simp

private theorem T_neg_one_mul_T :
    (T (-1) : LaurentPolynomial F) * T 1 = 1 := by
  rw [← LaurentPolynomial.T_add]
  simp

private theorem witnessGood_ok (h2 : (2 : F) ≠ 0) :
    inFiltration 1 (witnessGood (F := F)) ∧
    ∃ u b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
      inUMinus u ∧ inBMin b ∧ witnessGood = u * b := by
  have hdet : (witnessGood (F := F)).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [witnessGood, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    rw [T_neg_one_mul_T]
    ext m
    rw [coeff_sub_apply, coeff_C_apply, coeff_one_apply]
    split_ifs <;> norm_num
  refine ⟨⟨hdet, fun i j k hk => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [witnessGood, coeff_one_apply] <;>
      (rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hk <;> omega)
  · let u : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) := !![1, C (2⁻¹ : F) * T (-1); 0, 1]
    let b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) := !![C (2⁻¹ : F), 0; T 1, C 2]
    have hu_det : u.det = 1 := by
      rw [Matrix.det_fin_two]; simp [u]
    have hu_neg : isNegLoop u := by
      intro i j k hk
      fin_cases i <;> fin_cases j
      · simp [u, coeff_one_apply, ne_of_gt hk]
      · change (C (2⁻¹ : F) * T (-1)).coeff k = 0
        exact (coeff_mul_neg (fun r hr => by rw [coeff_C_apply, if_neg (ne_of_gt hr)])
          (fun r hr => by rw [coeff_T_apply, if_neg (by omega)])).1 k hk
      · simp [u]
      · simp [u, coeff_one_apply, ne_of_gt hk]
    have hu_tri : isUnitLowerTri (evalZero u) := by
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · change (C (2⁻¹ : F) * T (-1)).coeff 0 = 0
          rw [(coeff_mul_neg (fun r hr => by rw [coeff_C_apply, if_neg (ne_of_gt hr)])
            (fun r hr => by rw [coeff_T_apply, if_neg (by omega)])).2,
            coeff_T_apply, if_neg (by omega), mul_zero]
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _)
      · fin_cases i <;> simp [evalZero, u]
    have hb_det : b.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [b, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, sub_zero]
      rw [← map_mul, inv_mul_cancel₀ h2, map_one]
    have hb_pos : isPosLoop b := by
      intro i j k hk
      fin_cases i <;> fin_cases j
      · simp [b, ne_of_lt hk]
      · simp [b]
      · simp [b]; omega
      · simp [b, ne_of_lt hk]
    have hb_tri : isUpperTri (evalZero b) := by
      intro i j hji
      fin_cases i <;> fin_cases j
      · exact absurd hji (lt_irrefl _)
      · exact absurd hji (by decide)
      · simp [evalZero, b]
      · exact absurd hji (lt_irrefl _)
    have hmul : witnessGood = u * b := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j
      · dsimp only [witnessGood, u, b]; rw [Matrix.mul_apply, Fin.sum_univ_two]
        change (1 : LaurentPolynomial F) = 1 * C (2⁻¹ : F) + C (2⁻¹ : F) * T (-1) * T 1
        rw [one_mul, mul_assoc, T_neg_one_mul_T, mul_one, ← map_add]
        have hhalf : (2⁻¹ : F) + (2⁻¹ : F) = 1 := by
          have h : (2 : F) * ((2⁻¹ : F) + (2⁻¹ : F)) = (2 : F) * 1 := by
            rw [mul_add, mul_inv_cancel₀ h2, mul_one]; ring
          exact mul_left_cancel₀ h2 h
        rw [hhalf, map_one]
      · dsimp only [witnessGood, u, b]; rw [Matrix.mul_apply, Fin.sum_univ_two]
        change (T (-1) : LaurentPolynomial F) = 1 * 0 + C (2⁻¹ : F) * T (-1) * C 2
        rw [mul_zero, zero_add, mul_right_comm, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]
      · dsimp only [witnessGood, u, b]; rw [Matrix.mul_apply, Fin.sum_univ_two]
        change (T 1 : LaurentPolynomial F) = 0 * C (2⁻¹ : F) + 1 * T 1
        simp
      · dsimp only [witnessGood, u, b]; rw [Matrix.mul_apply, Fin.sum_univ_two]
        change (C 2 : LaurentPolynomial F) = 0 * 0 + 1 * C 2
        simp
    exact ⟨u, b, ⟨hu_det, hu_neg, hu_tri⟩, ⟨hb_det, hb_pos, hb_tri⟩, hmul⟩

private theorem witnessBirkhoffFail_ok :
    inFiltration 1 (witnessBirkhoffFail (F := F)) ∧
    ¬ ∃ gNeg gPos : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
      inGMinus gNeg ∧ inGPlus gPos ∧ witnessBirkhoffFail = gNeg * gPos := by
  have hdet : (witnessBirkhoffFail (F := F)).det = 1 := by
    rw [Matrix.det_fin_two]
    change (T 1 : LaurentPolynomial F) * T (-1) - 0 * 0 = 1
    rw [T_mul_T_neg_one, mul_zero, sub_zero]
  refine ⟨⟨hdet, fun i j k hk => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [witnessBirkhoffFail] <;>
      (rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hk <;> omega)
  · intro h
    rw [birkhoff_iff_toeplitzPos _ hdet] at h
    have hsurj := h.2
    let e0 : PosVec F 2 := ⟨Pi.single 0 (1 : LaurentPolynomial F), fun i m hm => by
      fin_cases i
      · simp [Pi.single_eq_same, coeff_one_apply, ne_of_lt hm]
      · simp [Pi.single_eq_of_ne]⟩
    obtain ⟨v, hv⟩ := hsurj e0
    have h0 := congr_arg (fun p : LaurentPolynomial F => p.coeff 0)
      (congr_fun (congr_arg Subtype.val hv) 0)
    change (truncPos ((witnessBirkhoffFail (F := F)).mulVec v.1 0)).coeff 0 =
      (Pi.single (M := fun _ => LaurentPolynomial F) 0 1 0).coeff 0 at h0
    rw [truncPos_coeff, if_pos (le_refl 0), Pi.single_eq_same, coeff_one_apply, if_pos rfl] at h0
    have hmv : (witnessBirkhoffFail (F := F)).mulVec v.1 0 = T 1 * v.1 0 := by
      simp [witnessBirkhoffFail, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmv] at h0
    have hT0 : (T 1 * v.1 0).coeff 0 = 0 := by
      rw [AddMonoidAlgebra.coeff_mul]
      rw [Finsupp.sum]; apply Finset.sum_eq_zero
      intro m₁ hm₁
      rw [Finsupp.sum]; apply Finset.sum_eq_zero
      intro m₂ hm₂
      split_ifs with heq
      · have hm1 : m₁ = 1 := by
          by_contra hne
          exact (Finsupp.mem_support_iff.mp hm₁) (by rw [coeff_T_apply, if_neg (Ne.symm hne)])
        have hm2 : ¬ m₂ < 0 := fun hlt => (Finsupp.mem_support_iff.mp hm₂) (v.2 0 m₂ hlt)
        omega
      · rfl
    rw [hT0] at h0
    exact zero_ne_one h0

private theorem witnessGaussianFail_ok :
    inFiltration 0 (witnessGaussianFail (F := F)) ∧
    (∃ gNeg gPos : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
      inGMinus gNeg ∧ inGPlus gPos ∧ witnessGaussianFail = gNeg * gPos) ∧
    ¬ ∃ u b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
      inUMinus u ∧ inBMin b ∧ witnessGaussianFail = u * b := by
  have hdet : (witnessGaussianFail (F := F)).det = 1 := by
    rw [Matrix.det_fin_two]; simp [witnessGaussianFail]
  have hpos : isPosLoop (witnessGaussianFail (F := F)) := by
    intro i j k hk
    fin_cases i <;> fin_cases j <;> simp [witnessGaussianFail, coeff_one_apply, ne_of_lt hk]
  refine ⟨⟨hdet, fun i j k hk => ?_⟩, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [witnessGaussianFail, coeff_one_apply] <;>
      (rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hk <;> omega)
  · exact ⟨1, witnessGaussianFail,
      ⟨Matrix.det_one, isNegLoop_one, evalZero_one⟩, ⟨hdet, hpos⟩, (Matrix.one_mul _).symm⟩
  · intro h
    rw [gaussian_iff_birkhoff_minors _ hdet] at h
    rcases h with ⟨gNeg, gPos, hgNeg, hgPos, heq, hminors⟩
    have huniq : gNeg = 1 ∧ gPos = witnessGaussianFail := by
      have hprod : gNeg.adjugate * 1 = gPos * witnessGaussianFail.adjugate := by
        calc gNeg.adjugate * 1 = gNeg.adjugate * (witnessGaussianFail * witnessGaussianFail.adjugate) := by
              rw [mul_adjugate_of_det_one hdet]
          _ = gNeg.adjugate * ((gNeg * gPos) * witnessGaussianFail.adjugate) := by rw [heq]
          _ = (gNeg.adjugate * gNeg) * (gPos * witnessGaussianFail.adjugate) := by
              simp only [Matrix.mul_assoc]
          _ = gPos * witnessGaussianFail.adjugate := by rw [adjugate_mul_of_det_one hgNeg.1, Matrix.one_mul]
      have hneg : isNegLoop gNeg.adjugate := (isNegLoop_adjugate hgNeg.2.1).1
      have hpos' : isPosLoop gNeg.adjugate := by
        rw [← Matrix.mul_one gNeg.adjugate, hprod]
        exact (isPosLoop_mul hgPos.2 (isPosLoop_adjugate hpos).1).1
      have hgNeg'_one : gNeg.adjugate = 1 := by
        ext i j m
        rw [coeff_one_matrix]
        rcases lt_trichotomy m 0 with hlt | rfl | hgt
        · rw [hpos' i j m hlt, if_neg (fun h => ne_of_lt hlt h.2)]
        · have hz : evalZero gNeg.adjugate = 1 := (inGMinus_adjugate hgNeg).2.2
          change evalZero gNeg.adjugate i j = _
          rw [hz, Matrix.one_apply]
          by_cases hij : i = j <;> simp [hij]
        · rw [hneg i j m hgt, if_neg (fun h => ne_of_gt hgt h.2)]
      have hgNeg_one : gNeg = 1 := by
        calc gNeg = gNeg * gNeg.adjugate := by rw [hgNeg'_one, Matrix.mul_one]
          _ = 1 := mul_adjugate_of_det_one hgNeg.1
      rw [hgNeg_one, Matrix.one_mul] at heq
      exact ⟨hgNeg_one, heq.symm⟩
    have hm0 := hminors 0
    rw [huniq.2, Matrix.det_apply] at hm0
    have h00 : ∑ σ : Equiv.Perm (Fin (0 + 1)),
        Equiv.Perm.sign σ • ∏ i : Fin (0 + 1),
          leadingSubmatrix (evalZero (witnessGaussianFail (F := F))) 0 (σ i) i = 0 := by
      simp [leadingSubmatrix, evalZero, witnessGaussianFail]
    exact hm0 h00

end Part7Witnesses

end OMA.P_mo_268765

theorem OMA.solution : type_of% @OMA.S_mo_268765.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ n
    exact ⟨fun u₁ u₂ h1 h2 => ⟨OMA.P_mo_268765.inUMinus_mul h1 h2, OMA.P_mo_268765.inUMinus_adjugate h1⟩,
      fun b₁ b₂ h1 h2 => ⟨OMA.P_mo_268765.inBMin_mul h1 h2, OMA.P_mo_268765.inBMin_adjugate h1⟩,
      fun M hu hb => OMA.P_mo_268765.inUMinus_inter_inBMin hu hb,
      fun u₁ u₂ b₁ b₂ hu₁ hu₂ hb₁ hb₂ heq => OMA.P_mo_268765.gaussian_unique hu₁ hu₂ hb₁ hb₂ heq⟩
  · intro F _ n
    exact ⟨fun _ _ _ _ hM hN => OMA.P_mo_268765.filtration_mul hM hN,
      fun _ _ hM => OMA.P_mo_268765.filtration_adjugate hM,
      fun M hdet => OMA.P_mo_268765.filtration_exhaustive M hdet⟩
  · intro F _ n M hdet
    exact OMA.P_mo_268765.birkhoff_iff_toeplitzPos M hdet
  · intro F _ n M hdet
    exact OMA.P_mo_268765.gaussian_iff_birkhoff_minors M hdet
  · intro F _ n M hdet
    exact OMA.P_mo_268765.gaussian_iff_all_toeplitzW M hdet
  · intro F _ n hn
    exact ⟨OMA.P_mo_268765.toPeriodic_periodic hn,
      OMA.P_mo_268765.toPeriodic_injective hn,
      OMA.P_mo_268765.inBMin_iff_toPeriodic hn,
      OMA.P_mo_268765.inUMinus_iff_toPeriodic hn⟩
  · intro F _ h2
    exact ⟨OMA.P_mo_268765.witnessGood_ok h2,
      OMA.P_mo_268765.witnessBirkhoffFail_ok,
      OMA.P_mo_268765.witnessGaussianFail_ok⟩
