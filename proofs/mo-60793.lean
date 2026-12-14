import OMAStatements.S_mo_60793
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace OMA.P_mo_60793

open OMA.S_mo_60793

/-! ### Section 1: Unimodularity and Elementary Matrices -/

lemma unimod_one {n : ℕ} {R : Type*} [CommRing R] :
    IsUnimodular (1 : Matrix (Fin n) (Fin n) R) :=
  Or.inl Matrix.det_one

lemma unimod_mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUnimodular A) (hB : IsUnimodular B) :
    IsUnimodular (A * B) := by
  unfold IsUnimodular at *
  rw [Matrix.det_mul]
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> simp [hA, hB]

lemma map_det_eq {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) :
    (A.map f).det = f A.det := by
  change (f.mapMatrix A).det = f A.det
  exact (RingHom.map_det f A).symm

lemma unimod_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnimodular A) :
    IsUnimodular (A.map f) := by
  unfold IsUnimodular at *
  rw [map_det_eq f A]
  rcases hA with hA | hA <;> simp [hA]

lemma unimod_inv_exists {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnimodular M) :
    ∃ M' : Matrix (Fin n) (Fin n) R, M * M' = 1 ∧ M' * M = 1 ∧ IsUnimodular M' := by
  refine ⟨M.det • M.adjugate, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rcases hM with h | h <;> simp [h]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
    rcases hM with h | h <;> simp [h]
  · have hmul : M * (M.det • M.adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
      rcases hM with h | h <;> simp [h]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    unfold IsUnimodular
    rcases hM with h | h
    · left
      rw [h] at hdet ⊢
      simpa using hdet
    · right
      rw [h] at hdet ⊢
      have h' : -((-1 : R) • M.adjugate).det = 1 := by simpa using hdet
      calc ((-1 : R) • M.adjugate).det = -(-((-1 : R) • M.adjugate).det) := (neg_neg _).symm
        _ = -1 := by rw [h']

lemma unimod_of_mul_eq_one {n : ℕ} {M M' : Matrix (Fin n) (Fin n) ℤ} (h : M * M' = 1) :
    IsUnimodular M := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet).imp And.left And.left

/-- Elementary transvection matrix adding `c` times row `j` to row `i`. -/
def elemAdd {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (c : R) :
    Matrix (Fin n) (Fin n) R :=
  (1 : Matrix (Fin n) (Fin n) R).updateRow i
    ((1 : Matrix (Fin n) (Fin n) R) i + c • (1 : Matrix (Fin n) (Fin n) R) j)

lemma elemAdd_det {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (c : R) :
    (elemAdd i j c).det = 1 := by
  unfold elemAdd
  rw [Matrix.det_updateRow_add_smul_self _ hij c, Matrix.det_one]

lemma elemAdd_unimod {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (c : R) :
    IsUnimodular (elemAdd i j c) :=
  Or.inl (elemAdd_det hij c)

lemma elemAdd_apply {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (c : R)
    (a b : Fin n) :
    elemAdd i j c a b = (if a = b then 1 else 0) + (if a = i ∧ b = j then c else 0) := by
  unfold elemAdd
  by_cases ha : a = i
  · subst ha
    simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.one_apply, true_and]
    by_cases hb : a = b
    · subst hb
      simp [hij, Ne.symm hij]
    · by_cases hbj : b = j
      · subst hbj; simp [hb]
      · simp [hb, Ne.symm hbj, hbj]
  · simp [Matrix.one_apply, ha]

lemma elemAdd_mul_apply {n q : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (c : R)
    (M : Matrix (Fin n) (Fin q) R) (a : Fin n) (b : Fin q) :
    (elemAdd i j c * M) a b = if a = i then M i b + c * M j b else M a b := by
  rw [Matrix.mul_apply]
  have hsum : ∀ x : Fin n, elemAdd i j c a x * M x b =
      (if a = x then M x b else 0) + (if a = i ∧ x = j then c * M x b else 0) := by
    intro x
    rw [elemAdd_apply hij c a x, add_mul]
    congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  simp_rw [hsum, Finset.sum_add_distrib]
  have h1 : ∑ x : Fin n, (if a = x then M x b else 0) = M a b := by simp
  rw [h1]
  by_cases ha : a = i
  · subst ha; simp
  · simp [ha]

lemma mul_elemAdd_apply {p n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (c : R)
    (M : Matrix (Fin p) (Fin n) R) (a : Fin p) (b : Fin n) :
    (M * elemAdd i j c) a b = if b = j then M a j + M a i * c else M a b := by
  rw [Matrix.mul_apply]
  have hsum : ∀ x : Fin n, M a x * elemAdd i j c x b =
      (if x = b then M a x else 0) + (if x = i ∧ b = j then M a x * c else 0) := by
    intro x
    rw [elemAdd_apply hij c x b, mul_add]
    congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  simp_rw [hsum, Finset.sum_add_distrib]
  have h1 : ∑ x : Fin n, (if x = b then M a x else 0) = M a b := by simp
  rw [h1]
  by_cases hb : b = j
  · subst hb; simp
  · simp [hb]

lemma elemAdd_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {i j : Fin n} (hij : i ≠ j) (c : R) :
    (elemAdd i j c).map f = elemAdd i j (f c) := by
  ext a b
  simp only [Matrix.map_apply, elemAdd_apply hij]
  rw [map_add]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- Elementary matrix negating row `i`. -/
def elemNeg {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  (1 : Matrix (Fin n) (Fin n) R).updateRow i ((-1 : R) • (1 : Matrix (Fin n) (Fin n) R) i)

lemma elemNeg_det {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    (elemNeg (R := R) i).det = -1 := by
  unfold elemNeg
  rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, Matrix.det_one, mul_one]

lemma elemNeg_unimod {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    IsUnimodular (elemNeg (R := R) i) :=
  Or.inr (elemNeg_det (R := R) i)

lemma elemNeg_apply {n : ℕ} {R : Type*} [CommRing R] (i a b : Fin n) :
    elemNeg (R := R) i a b = if a = b then (if a = i then (-1 : R) else 1) else 0 := by
  unfold elemNeg
  by_cases ha : a = i
  · subst ha
    simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true]
    split_ifs <;> simp
  · simp [Matrix.one_apply, ha]

lemma elemNeg_mul_apply {n q : ℕ} {R : Type*} [CommRing R] (i : Fin n)
    (M : Matrix (Fin n) (Fin q) R) (a : Fin n) (b : Fin q) :
    (elemNeg (R := R) i * M) a b = if a = i then -M i b else M a b := by
  rw [Matrix.mul_apply]
  have hsum : ∀ x : Fin n, elemNeg (R := R) i a x * M x b =
      if a = x then (if a = i then -M x b else M x b) else 0 := by
    intro x
    rw [elemNeg_apply]
    split_ifs <;> simp
  simp_rw [hsum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases ha : a = i
  · subst ha; simp
  · simp [ha]

lemma mul_elemNeg_apply {p n : ℕ} {R : Type*} [CommRing R] (i : Fin n)
    (M : Matrix (Fin p) (Fin n) R) (a : Fin p) (b : Fin n) :
    (M * elemNeg (R := R) i) a b = if b = i then -M a i else M a b := by
  rw [Matrix.mul_apply]
  have hsum : ∀ x : Fin n, M a x * elemNeg (R := R) i x b =
      if x = b then (if x = i then -M a x else M a x) else 0 := by
    intro x
    rw [elemNeg_apply]
    split_ifs <;> simp
  simp_rw [hsum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hb : b = i
  · subst hb; simp
  · simp [hb]

/-- Elementary permutation matrix swapping indices `i` and `j`. -/
def elemSwap {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.submatrix (1 : Matrix (Fin n) (Fin n) R) (Equiv.swap i j) id

lemma elemSwap_unimod {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    IsUnimodular (elemSwap (R := R) i j) := by
  unfold elemSwap IsUnimodular
  rw [Matrix.det_permute, Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i j)) with h | h <;> simp [h]

lemma elemSwap_mul_apply {n q : ℕ} {R : Type*} [CommRing R] (i j : Fin n)
    (M : Matrix (Fin n) (Fin q) R) (a : Fin n) (b : Fin q) :
    (elemSwap (R := R) i j * M) a b = M (Equiv.swap i j a) b := by
  rw [Matrix.mul_apply]
  unfold elemSwap
  simp [Matrix.submatrix_apply, Matrix.one_apply]

lemma mul_elemSwap_apply {p n : ℕ} {R : Type*} [CommRing R] (i j : Fin n)
    (M : Matrix (Fin p) (Fin n) R) (a : Fin p) (b : Fin n) :
    (M * elemSwap (R := R) i j) a b = M a (Equiv.swap i j b) := by
  rw [Matrix.mul_apply]
  unfold elemSwap
  have h : ∀ x : Fin n, M a x * (1 : Matrix (Fin n) (Fin n) R) (Equiv.swap i j x) b =
      if x = Equiv.swap i j b then M a x else 0 := by
    intro x
    rw [Matrix.one_apply]
    have heq : (Equiv.swap i j x = b) ↔ (x = Equiv.swap i j b) := by
      constructor <;> intro hx
      · rw [← hx, Equiv.swap_apply_self]
      · rw [hx, Equiv.swap_apply_self]
    by_cases hxb : x = Equiv.swap i j b
    · rw [if_pos (heq.mpr hxb), if_pos hxb, mul_one]
    · rw [if_neg (mt heq.mp hxb), if_neg hxb, mul_zero]
  change ∑ x : Fin n, M a x * (1 : Matrix (Fin n) (Fin n) R) (Equiv.swap i j x) b = _
  simp_rw [h]
  simp

/-! ### Section 2: Constructive Integer Matrix Diagonalization -/

lemma clear_col0 {p q : ℕ} (M : Matrix (Fin (p + 1)) (Fin (q + 1)) ℤ)
    (hdiv : ∀ i : Fin (p + 1), i ≠ 0 → M 0 0 ∣ M i 0) :
    ∃ U : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ,
      IsUnimodular U ∧
      (∀ j : Fin (q + 1), (U * M) 0 j = M 0 j) ∧
      (∀ i : Fin (p + 1), i ≠ 0 → (U * M) i 0 = 0) := by
  suffices h : ∀ k : ℕ, k ≤ p →
      ∃ U : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ,
        IsUnimodular U ∧
        (∀ j : Fin (q + 1), (U * M) 0 j = M 0 j) ∧
        (∀ i : Fin (p + 1), 0 < i.val → i.val ≤ k → (U * M) i 0 = 0) ∧
        (∀ i : Fin (p + 1), k < i.val → (U * M) i 0 = M i 0) by
    obtain ⟨U, hU, hrow0, hclr, _⟩ := h p le_rfl
    refine ⟨U, hU, hrow0, fun i hi => hclr i (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)) (by omega)⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, unimod_one, fun j => by simp, fun i hi1 hi2 => by omega, fun i _ => by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨U, hU, hrow0, hclr, hrest⟩ := ih (by omega)
    let idx : Fin (p + 1) := ⟨k + 1, by omega⟩
    have hidx0 : idx ≠ 0 := by
      intro heq
      have := congrArg Fin.val heq
      simp [idx] at this
    have hdiv_idx : M 0 0 ∣ (U * M) idx 0 := by
      rw [hrest idx (by simp [idx])]
      exact hdiv idx hidx0
    obtain ⟨c, hc⟩ := hdiv_idx
    let E := elemAdd idx 0 (-c)
    refine ⟨E * U, unimod_mul (elemAdd_unimod hidx0 (-c)) hU, ?_, ?_, ?_⟩
    · intro j
      rw [Matrix.mul_assoc, elemAdd_mul_apply hidx0 (-c), if_neg hidx0.symm]
      exact hrow0 j
    · intro i hi1 hi2
      rw [Matrix.mul_assoc, elemAdd_mul_apply hidx0 (-c)]
      by_cases hi : i = idx
      · rw [if_pos hi, hrow0 0, hc]; ring
      · rw [if_neg hi]
        have : i.val ≤ k := by
          have : i.val ≠ k + 1 := fun hv => hi (Fin.ext hv)
          omega
        exact hclr i hi1 this
    · intro i hi
      rw [Matrix.mul_assoc, elemAdd_mul_apply hidx0 (-c)]
      have hne : i ≠ idx := fun h => by
        have := congrArg Fin.val h
        simp [idx] at this
        omega
      rw [if_neg hne]
      exact hrest i (by omega)

lemma clear_row0 {p q : ℕ} (M : Matrix (Fin (p + 1)) (Fin (q + 1)) ℤ)
    (hdiv : ∀ j : Fin (q + 1), j ≠ 0 → M 0 0 ∣ M 0 j) :
    ∃ V : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ,
      IsUnimodular V ∧
      (∀ i : Fin (p + 1), (M * V) i 0 = M i 0) ∧
      (∀ j : Fin (q + 1), j ≠ 0 → (M * V) 0 j = 0) := by
  suffices h : ∀ k : ℕ, k ≤ q →
      ∃ V : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ,
        IsUnimodular V ∧
        (∀ i : Fin (p + 1), (M * V) i 0 = M i 0) ∧
        (∀ j : Fin (q + 1), 0 < j.val → j.val ≤ k → (M * V) 0 j = 0) ∧
        (∀ j : Fin (q + 1), k < j.val → (M * V) 0 j = M 0 j) by
    obtain ⟨V, hV, hcol0, hclr, _⟩ := h q le_rfl
    refine ⟨V, hV, hcol0, fun j hj => hclr j (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)) (by omega)⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, unimod_one, fun i => by simp, fun j hj1 hj2 => by omega, fun j _ => by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨V, hV, hcol0, hclr, hrest⟩ := ih (by omega)
    let jdx : Fin (q + 1) := ⟨k + 1, by omega⟩
    have hjdx0 : (0 : Fin (q + 1)) ≠ jdx := by
      intro heq
      have := congrArg Fin.val heq
      simp [jdx] at this
    have hdiv_jdx : M 0 0 ∣ (M * V) 0 jdx := by
      rw [hrest jdx (by simp [jdx])]
      exact hdiv jdx hjdx0.symm
    obtain ⟨c, hc⟩ := hdiv_jdx
    let E := elemAdd 0 jdx (-c)
    refine ⟨V * E, unimod_mul hV (elemAdd_unimod hjdx0 (-c)), ?_, ?_, ?_⟩
    · intro i
      rw [← Matrix.mul_assoc, mul_elemAdd_apply hjdx0 (-c), if_neg hjdx0]
      exact hcol0 i
    · intro j hj1 hj2
      rw [← Matrix.mul_assoc, mul_elemAdd_apply hjdx0 (-c)]
      by_cases hj : j = jdx
      · rw [if_pos hj, hcol0 0, hc]; ring
      · rw [if_neg hj]
        have : j.val ≤ k := by
          have : j.val ≠ k + 1 := fun hv => hj (Fin.ext hv)
          omega
        exact hclr j hj1 this
    · intro j hj
      rw [← Matrix.mul_assoc, mul_elemAdd_apply hjdx0 (-c)]
      have hne : j ≠ jdx := fun h => by
        have := congrArg Fin.val h
        simp [jdx] at this
        omega
      rw [if_neg hne]
      exact hrest j (by omega)

lemma pivot_top_left {p q : ℕ} :
    ∀ (m : ℕ) (M : Matrix (Fin (p + 1)) (Fin (q + 1)) ℤ),
      (∃ i j, M i j ≠ 0 ∧ (M i j).natAbs ≤ m) →
      ∃ (U : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ)
        (V : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ),
        IsUnimodular U ∧ IsUnimodular V ∧
        0 < (U * M * V) 0 0 ∧
        (∀ i : Fin (p + 1), i ≠ 0 → (U * M * V) i 0 = 0) ∧
        (∀ j : Fin (q + 1), j ≠ 0 → (U * M * V) 0 j = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro M ⟨i0, j0, hne, hle⟩
    let U0 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ := elemSwap 0 i0
    let V0 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ := elemSwap 0 j0
    have hU0 : IsUnimodular U0 := elemSwap_unimod 0 i0
    have hV0 : IsUnimodular V0 := elemSwap_unimod 0 j0
    let M0 := U0 * M * V0
    have hM0_00 : M0 0 0 = M i0 j0 := by
      dsimp only [M0, U0, V0]
      rw [mul_elemSwap_apply, elemSwap_mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
    let S0 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ :=
      if M0 0 0 < 0 then elemNeg 0 else 1
    have hS0 : IsUnimodular S0 := by
      dsimp only [S0]
      split_ifs
      · exact elemNeg_unimod 0
      · exact unimod_one
    let U1 := S0 * U0
    have hU1 : IsUnimodular U1 := unimod_mul hS0 hU0
    let M1 := U1 * M * V0
    have hM1_eq : M1 = S0 * M0 := by simp [M1, M0, U1, Matrix.mul_assoc]
    have hM1_pos : 0 < M1 0 0 := by
      rw [hM1_eq]
      dsimp only [S0]
      split_ifs with hlt
      · rw [elemNeg_mul_apply]; simp; omega
      · rw [Matrix.one_mul]; rw [hM0_00] at hlt ⊢; omega
    have hM1_le : (M1 0 0).natAbs ≤ m := by
      have habs : (M1 0 0).natAbs = (M i0 j0).natAbs := by
        rw [hM1_eq]
        dsimp only [S0]
        split_ifs
        · rw [elemNeg_mul_apply]; simp [hM0_00]
        · rw [Matrix.one_mul, hM0_00]
      omega
    by_cases hrow : ∃ i : Fin (p + 1), i ≠ 0 ∧ ¬(M1 0 0 ∣ M1 i 0)
    · obtain ⟨i, hi0, hndiv⟩ := hrow
      let q_div := M1 i 0 / M1 0 0
      let r_rem := M1 i 0 % M1 0 0
      have hr_pos : 0 < r_rem := by
        have hge : 0 ≤ r_rem := Int.emod_nonneg _ (ne_of_gt hM1_pos)
        have hne0 : r_rem ≠ 0 := fun h0 => hndiv (Int.dvd_of_emod_eq_zero h0)
        omega
      have hr_lt : r_rem < M1 0 0 := Int.emod_lt_of_pos _ hM1_pos
      let E := elemAdd i 0 (-q_div)
      have hE : IsUnimodular E := elemAdd_unimod hi0 (-q_div)
      have hEi0 : (E * M1) i 0 = r_rem := by
        rw [elemAdd_mul_apply hi0 (-q_div), if_pos rfl]
        have hdiv_mod := Int.mul_ediv_add_emod (M1 i 0) (M1 0 0)
        dsimp only [q_div, r_rem]
        linarith
      have hr_nat_lt : r_rem.natAbs < m := by omega
      obtain ⟨U2, V2, hU2, hV2, hpos2, hcol2, hrow2⟩ :=
        ih r_rem.natAbs hr_nat_lt (E * M1) ⟨i, 0, by rw [hEi0]; omega, by rw [hEi0]⟩
      refine ⟨U2 * E * U1, V0 * V2,
        unimod_mul (unimod_mul hU2 hE) hU1, unimod_mul hV0 hV2, ?_, ?_, ?_⟩
      · have heq : U2 * E * U1 * M * (V0 * V2) = U2 * (E * M1) * V2 := by
          simp [M1, Matrix.mul_assoc]
        rw [heq]; exact hpos2
      · intro a ha
        have heq : U2 * E * U1 * M * (V0 * V2) = U2 * (E * M1) * V2 := by
          simp [M1, Matrix.mul_assoc]
        rw [heq]; exact hcol2 a ha
      · intro b hb
        have heq : U2 * E * U1 * M * (V0 * V2) = U2 * (E * M1) * V2 := by
          simp [M1, Matrix.mul_assoc]
        rw [heq]; exact hrow2 b hb
    · push Not at hrow
      by_cases hcol : ∃ j : Fin (q + 1), j ≠ 0 ∧ ¬(M1 0 0 ∣ M1 0 j)
      · obtain ⟨j, hj0, hndiv⟩ := hcol
        let q_div := M1 0 j / M1 0 0
        let r_rem := M1 0 j % M1 0 0
        have hr_pos : 0 < r_rem := by
          have hge : 0 ≤ r_rem := Int.emod_nonneg _ (ne_of_gt hM1_pos)
          have hne0 : r_rem ≠ 0 := fun h0 => hndiv (Int.dvd_of_emod_eq_zero h0)
          omega
        have hr_lt : r_rem < M1 0 0 := Int.emod_lt_of_pos _ hM1_pos
        let E := elemAdd 0 j (-q_div)
        have hE : IsUnimodular E := elemAdd_unimod hj0.symm (-q_div)
        have hE0j : (M1 * E) 0 j = r_rem := by
          rw [mul_elemAdd_apply hj0.symm (-q_div), if_pos rfl]
          have hdiv_mod := Int.mul_ediv_add_emod (M1 0 j) (M1 0 0)
          dsimp only [q_div, r_rem]
          linarith
        have hr_nat_lt : r_rem.natAbs < m := by omega
        obtain ⟨U2, V2, hU2, hV2, hpos2, hcol2, hrow2⟩ :=
          ih r_rem.natAbs hr_nat_lt (M1 * E) ⟨0, j, by rw [hE0j]; omega, by rw [hE0j]⟩
        refine ⟨U2 * U1, V0 * E * V2,
          unimod_mul hU2 hU1, unimod_mul (unimod_mul hV0 hE) hV2, ?_, ?_, ?_⟩
        · have heq : U2 * U1 * M * (V0 * E * V2) = U2 * (M1 * E) * V2 := by
            simp [M1, Matrix.mul_assoc]
          rw [heq]; exact hpos2
        · intro a ha
          have heq : U2 * U1 * M * (V0 * E * V2) = U2 * (M1 * E) * V2 := by
            simp [M1, Matrix.mul_assoc]
          rw [heq]; exact hcol2 a ha
        · intro b hb
          have heq : U2 * U1 * M * (V0 * E * V2) = U2 * (M1 * E) * V2 := by
            simp [M1, Matrix.mul_assoc]
          rw [heq]; exact hrow2 b hb
      · push Not at hcol
        obtain ⟨Uc, hUc, hUc_row0, hUc_col0⟩ := clear_col0 M1 hrow
        have hcol' : ∀ j : Fin (q + 1), j ≠ 0 → (Uc * M1) 0 0 ∣ (Uc * M1) 0 j := by
          intro j hj
          rw [hUc_row0 0, hUc_row0 j]
          exact hcol j hj
        obtain ⟨Vr, hVr, hVr_col0, hVr_row0⟩ := clear_row0 (Uc * M1) hcol'
        refine ⟨Uc * U1, V0 * Vr, unimod_mul hUc hU1, unimod_mul hV0 hVr, ?_, ?_, ?_⟩
        · have heq : Uc * U1 * M * (V0 * Vr) = (Uc * M1) * Vr := by
            simp [M1, Matrix.mul_assoc]
          rw [heq, hVr_col0 0, hUc_row0 0]
          exact hM1_pos
        · intro i hi
          have heq : Uc * U1 * M * (V0 * Vr) = (Uc * M1) * Vr := by
            simp [M1, Matrix.mul_assoc]
          rw [heq, hVr_col0 i]
          exact hUc_col0 i hi
        · intro j hj
          have heq : Uc * U1 * M * (V0 * Vr) = (Uc * M1) * Vr := by
            simp [M1, Matrix.mul_assoc]
          rw [heq]
          exact hVr_row0 j hj

/-- Lift an `n × n` matrix to `(n + 1) × (n + 1)` by prepending a `1` on the top-left. -/
def liftSucc {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Fin.cases
    (Fin.cases (1 : R) (fun _ => 0))
    (fun i => Fin.cases (0 : R) (fun j => M i j))

lemma liftSucc_det {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    (liftSucc M).det = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin n, (-1 : R) ^ i.succ.val * liftSucc M 0 i.succ *
      ((liftSucc M).submatrix Fin.succ i.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [liftSucc]
  rw [hrest, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul]
  have h00 : liftSucc M 0 0 = 1 := rfl
  rw [h00, one_mul]
  congr 1

lemma liftSucc_unimod {n : ℕ} {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsUnimodular M) : IsUnimodular (liftSucc M) := by
  unfold IsUnimodular at *
  rwa [liftSucc_det]

theorem diag_exists :
    ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ),
      ∃ (U : Matrix (Fin p) (Fin p) ℤ) (V : Matrix (Fin q) (Fin q) ℤ) (k : ℕ),
        IsUnimodular U ∧ IsUnimodular V ∧ IsDiagForm (U * M * V) k := by
  intro p
  induction p with
  | zero =>
    intro q M
    refine ⟨1, 1, 0, unimod_one, unimod_one, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ p ih =>
    intro q M
    cases q with
    | zero =>
      refine ⟨1, 1, 0, unimod_one, unimod_one, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
      · intro _ j; exact Fin.elim0 j
      · intro _ j; exact Fin.elim0 j
    | succ q =>
      by_cases hzero : ∀ i j, M i j = 0
      · refine ⟨1, 1, 0, unimod_one, unimod_one, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
        · intro i j _; simp [hzero i j]
        · intro i j _; exact ⟨fun h => by omega, fun _ => by simp [hzero i j]⟩
      · push Not at hzero
        obtain ⟨i0, j0, hne⟩ := hzero
        obtain ⟨U1, V1, hU1, hV1, hpos, hcol0, hrow0⟩ :=
          pivot_top_left (M i0 j0).natAbs M ⟨i0, j0, hne, le_rfl⟩
        let M1 := U1 * M * V1
        let Msub : Matrix (Fin p) (Fin q) ℤ := fun i j => M1 i.succ j.succ
        obtain ⟨U2, V2, k', hU2, hV2, hk1, hk2, hoff, hdiag⟩ := ih q Msub
        have hsub_eq : ∀ (i' : Fin p) (j' : Fin q),
            (liftSucc U2 * M1 * liftSucc V2) i'.succ j'.succ = (U2 * Msub * V2) i' j' := by
          intro i' j'
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          have h0 : (liftSucc U2 * M1) i'.succ 0 * liftSucc V2 0 j'.succ = 0 := by
            simp [liftSucc]
          rw [h0, zero_add, Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro x _
          have hL : (liftSucc U2 * M1) i'.succ x.succ = (U2 * Msub) i' x := by
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            have ha : liftSucc U2 i'.succ 0 * M1 0 x.succ = 0 := by simp [liftSucc]
            rw [ha, zero_add, Matrix.mul_apply]
            apply Finset.sum_congr rfl
            intro y _
            rfl
          rw [hL]
          rfl
        refine ⟨liftSucc U2 * U1, V1 * liftSucc V2, k' + 1,
          unimod_mul (liftSucc_unimod hU2) hU1,
          unimod_mul hV1 (liftSucc_unimod hV2),
          by omega, by omega, ?_, ?_⟩
        · have hmul : liftSucc U2 * U1 * M * (V1 * liftSucc V2) =
              liftSucc U2 * M1 * liftSucc V2 := by simp [M1, Matrix.mul_assoc]
          rw [hmul]
          intro i j hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact absurd rfl hij
            | succ j' =>
              rw [Matrix.mul_apply]
              apply Finset.sum_eq_zero
              intro x _
              induction x using Fin.cases with
              | zero => simp [liftSucc]
              | succ x' =>
                have hleft : (liftSucc U2 * M1) 0 x'.succ = 0 := by
                  rw [Matrix.mul_apply, Fin.sum_univ_succ]
                  have h0 : liftSucc U2 0 0 * M1 0 x'.succ = 0 := by
                    dsimp only [M1]
                    rw [hrow0 x'.succ (Fin.succ_ne_zero _), mul_zero]
                  have hr : ∑ y : Fin p, liftSucc U2 0 y.succ * M1 y.succ x'.succ = 0 := by
                    apply Finset.sum_eq_zero; intro y _; simp [liftSucc]
                  rw [h0, hr, add_zero]
                rw [hleft, zero_mul]
          | succ i' =>
            induction j using Fin.cases with
            | zero =>
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              have h0 : (liftSucc U2 * M1) i'.succ 0 * liftSucc V2 0 0 = 0 := by
                have hleft : (liftSucc U2 * M1) i'.succ 0 = 0 := by
                  rw [Matrix.mul_apply, Fin.sum_univ_succ]
                  have ha : liftSucc U2 i'.succ 0 * M1 0 0 = 0 := by simp [liftSucc]
                  have hb : ∑ y : Fin p, liftSucc U2 i'.succ y.succ * M1 y.succ 0 = 0 := by
                    apply Finset.sum_eq_zero; intro y _
                    dsimp only [M1]
                    rw [hcol0 y.succ (Fin.succ_ne_zero _), mul_zero]
                  rw [ha, hb, add_zero]
                rw [hleft, zero_mul]
              have hr : ∑ x : Fin q, (liftSucc U2 * M1) i'.succ x.succ * liftSucc V2 x.succ 0 = 0 := by
                apply Finset.sum_eq_zero; intro x _; simp [liftSucc]
              rw [h0, hr, add_zero]
            | succ j' =>
              rw [hsub_eq i' j']
              exact hoff i' j' (by simp only [Fin.val_succ] at hij; omega)
        · have hmul : liftSucc U2 * U1 * M * (V1 * liftSucc V2) =
              liftSucc U2 * M1 * liftSucc V2 := by simp [M1, Matrix.mul_assoc]
          rw [hmul]
          intro i j hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero =>
              have h00 : (liftSucc U2 * M1 * liftSucc V2) 0 0 = M1 0 0 := by
                rw [Matrix.mul_apply, Fin.sum_univ_succ]
                have hr : ∑ x : Fin q, (liftSucc U2 * M1) 0 x.succ * liftSucc V2 x.succ 0 = 0 := by
                  apply Finset.sum_eq_zero; intro x _; simp [liftSucc]
                rw [hr, add_zero]
                have hV00 : liftSucc V2 0 0 = 1 := rfl
                rw [hV00, mul_one, Matrix.mul_apply, Fin.sum_univ_succ]
                have hr2 : ∑ y : Fin p, liftSucc U2 0 y.succ * M1 y.succ 0 = 0 := by
                  apply Finset.sum_eq_zero; intro y _; simp [liftSucc]
                rw [hr2, add_zero]
                have hU00 : liftSucc U2 0 0 = 1 := rfl
                rw [hU00, one_mul]
              rw [h00]
              exact ⟨fun _ => hpos, fun h => by simp at h⟩
            | succ j' =>
              simp only [Fin.val_zero, Fin.val_succ] at hij
              omega
          | succ i' =>
            induction j using Fin.cases with
            | zero =>
              simp only [Fin.val_zero, Fin.val_succ] at hij
              omega
            | succ j' =>
              rw [hsub_eq i' j']
              have hij' : i'.val = j'.val := by simp only [Fin.val_succ] at hij; omega
              obtain ⟨h1, h2⟩ := hdiag i' j' hij'
              exact ⟨fun h => h1 (by simp only [Fin.val_succ] at h; omega),
                     fun h => h2 (by simp only [Fin.val_succ] at h; omega)⟩

/-! ### Section 3: Whitehead's Lemma and Unimodular Lifting -/

/-- Whitehead's diagonal matrix `diag(u, v)` on coordinates `(i, j)` as a product of 6
elementary transvections. -/
def whitehead {m : ℕ} {R : Type*} [CommRing R] (i j : Fin m) (u v : R) :
    Matrix (Fin m) (Fin m) R :=
  elemAdd i j u * elemAdd j i (-v) * elemAdd i j u *
    elemAdd i j (-1) * elemAdd j i 1 * elemAdd i j (-1)

lemma whitehead_eq_diagonal {m : ℕ} {R : Type*} [CommRing R] {i j : Fin m} (hij : i ≠ j)
    {u v : R} (huv : u * v = 1) :
    whitehead i j u v =
      Matrix.diagonal (fun k => if k = i then u else if k = j then v else 1) := by
  ext a b
  unfold whitehead
  have hji : j ≠ i := hij.symm
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [elemAdd_mul_apply hij, elemAdd_mul_apply hji, elemAdd_mul_apply hij,
    elemAdd_mul_apply hij, elemAdd_mul_apply hji, elemAdd_apply hij]
  -- Evaluate remaining entries using elemAdd_mul_apply / elemAdd_apply
  simp only [elemAdd_mul_apply hij, elemAdd_mul_apply hji, elemAdd_apply hij,
    Matrix.diagonal_apply]
  by_cases ha_i : a = i
  · subst ha_i
    by_cases hb_i : a = b
    · subst hb_i
      simp only [ite_true, hij, hji, ite_false, and_self, and_false, add_zero, zero_add, mul_one]
      calc 1 + -1 + u + u * (1 + -v * (1 + -1 + u))
          = u + u * (1 - u * v) := by ring
        _ = u := by rw [huv]; ring
    · by_cases hb_j : b = j
      · subst hb_j
        simp only [ite_true, hij, hji, ite_false, and_self, false_and, add_zero, zero_add]
        calc -1 + -1 * (1 + 1 * -1) + u * (1 + 1 * -1) +
              u * (1 + 1 * -1 + -v * (-1 + -1 * (1 + 1 * -1) + u * (1 + 1 * -1)))
            = u * v - 1 := by ring
          _ = 0 := by rw [huv]; ring
      · simp [hij, hji, hb_i, hb_j, Ne.symm hb_j]
  · by_cases ha_j : a = j
    · subst ha_j
      by_cases hb_i : b = i
      · subst hb_i
        simp only [ite_true, hij, hji, ite_false, and_self, and_false, add_zero, zero_add, mul_one]
        calc 1 + -v * (1 + -1 + u)
            = 1 - u * v := by ring
          _ = 0 := by rw [huv]; ring
      · by_cases hb_j : a = b
        · subst hb_j
          simp only [ite_true, hij, hji, ite_false, and_self, false_and, add_zero, zero_add]
          ring
        · simp [ha_i, Ne.symm hb_i, hb_j, Ne.symm hb_j]
    · by_cases hab : a = b
      · subst hab; simp [ha_i, ha_j]
      · simp [ha_i, ha_j, hab]

lemma whitehead_lift {m d : ℕ} [NeZero d] {i j : Fin m} (hij : i ≠ j) (u v : ZMod d) :
    ∃ W : Matrix (Fin m) (Fin m) ℤ,
      IsUnimodular W ∧ W.map (Int.cast : ℤ → ZMod d) = whitehead i j u v := by
  let u0 : ℤ := (u.val : ℤ)
  let v0 : ℤ := (v.val : ℤ)
  have hu : (u0 : ZMod d) = u := by simp [u0]
  have hv : (v0 : ZMod d) = v := by simp [v0]
  refine ⟨whitehead i j u0 v0, ?_, ?_⟩
  · unfold whitehead
    exact unimod_mul (unimod_mul (unimod_mul (unimod_mul (unimod_mul
      (elemAdd_unimod hij u0) (elemAdd_unimod hij.symm (-v0)))
      (elemAdd_unimod hij u0)) (elemAdd_unimod hij (-1)))
      (elemAdd_unimod hij.symm 1)) (elemAdd_unimod hij (-1))
  · unfold whitehead
    let f : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
    have hf : (Int.cast : ℤ → ZMod d) = f := rfl
    rw [hf]
    simp only [Matrix.map_mul, elemAdd_map f hij, elemAdd_map f hij.symm,
      map_neg, map_one]
    have hfu : f u0 = u := hu
    have hfv : f v0 = v := hv
    rw [hfu, hfv]

lemma diag_det_one_lift {m d : ℕ} [NeZero d] :
    ∀ (k : ℕ), k ≤ m → ∀ (f : Fin m → ZMod d),
      (∀ i : Fin m, k ≤ i.val → f i = 1) →
      (∏ i : Fin m, f i = 1) →
      ∃ D : Matrix (Fin m) (Fin m) ℤ,
        IsUnimodular D ∧ D.map (Int.cast : ℤ → ZMod d) = Matrix.diagonal f := by
  intro k
  induction k with
  | zero =>
    intro _ f hf _
    refine ⟨1, unimod_one, ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab; simp [hf a (Nat.zero_le _)]
    · simp [hab]
  | succ k ih =>
    intro hk f hf hprod
    cases k with
    | zero =>
      have hf0 : ∀ i : Fin m, f i = 1 := by
        intro i
        by_cases hi : i.val = 0
        · have hprod' : ∏ j : Fin m, f j = f i := by
            rw [Finset.prod_eq_single i]
            · intro j _ hji
              apply hf j
              have : j.val ≠ 0 := fun h0 => hji (Fin.ext (by omega))
              omega
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [← hprod', hprod]
        · exact hf i (by omega)
      refine ⟨1, unimod_one, ?_⟩
      ext a b
      by_cases hab : a = b
      · subst hab; simp [hf0 a]
      · simp [hab]
    | succ k' =>
      let idx : Fin m := ⟨k' + 1, by omega⟩
      let idxPrev : Fin m := ⟨k', by omega⟩
      have hne : idx ≠ idxPrev := by
        intro heq
        have := congrArg Fin.val heq
        simp [idx, idxPrev] at this
      let u := f idx
      let v := ∏ j ∈ Finset.univ.erase idx, f j
      have huv : u * v = 1 := by
        dsimp only [u, v]
        rw [Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
        exact hprod
      let g : Fin m → ZMod d := fun i =>
        if i = idx then 1 else if i = idxPrev then f idxPrev * u else f i
      have hg_tail : ∀ i : Fin m, k' + 1 ≤ i.val → g i = 1 := by
        intro i hi
        dsimp only [g]
        by_cases hi1 : i = idx
        · rw [if_pos hi1]
        · rw [if_neg hi1]
          have hi2 : i ≠ idxPrev := by
            intro h; have := congrArg Fin.val h; simp [idxPrev] at this; omega
          rw [if_neg hi2]
          apply hf i
          have : i.val ≠ k' + 1 := fun h => hi1 (Fin.ext h)
          omega
      have hg_prod : ∏ i : Fin m, g i = 1 := by
        have h1 : ∏ i : Fin m, g i =
            (∏ i ∈ Finset.univ.erase idx, g i) * g idx := by
          rw [Finset.prod_erase_mul _ _ (Finset.mem_univ idx)]
        rw [h1]
        have hg_idx : g idx = 1 := by simp [g]
        rw [hg_idx, mul_one]
        have hmem : idxPrev ∈ Finset.univ.erase idx :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        have hg_prev : g idxPrev = f idxPrev * u := by simp [g, hne.symm]
        rw [hg_prev]
        have hrest : ∏ x ∈ (Finset.univ.erase idx).erase idxPrev, g x =
            ∏ x ∈ (Finset.univ.erase idx).erase idxPrev, f x := by
          apply Finset.prod_congr rfl
          intro x hx
          have hx1 : x ≠ idxPrev := (Finset.mem_erase.mp hx).1
          have hx2 : x ≠ idx := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [g, hx1, hx2]
        rw [hrest, mul_comm (f idxPrev) u, mul_assoc, Finset.mul_prod_erase _ _ hmem]
        exact huv
      obtain ⟨D1, hD1, hD1_map⟩ := ih (by omega) g hg_tail hg_prod
      obtain ⟨W, hW, hW_map⟩ := whitehead_lift hne u v
      refine ⟨D1 * W, unimod_mul hD1 hW, ?_⟩
      let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
      change (D1 * W).map φ = Matrix.diagonal f
      rw [Matrix.map_mul]
      change D1.map (Int.cast : ℤ → ZMod d) * W.map (Int.cast : ℤ → ZMod d) = Matrix.diagonal f
      rw [hD1_map, hW_map, whitehead_eq_diagonal hne huv, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      dsimp only [g]
      by_cases hi1 : i = idx
      · subst hi1; simp [u]
      · by_cases hi2 : i = idxPrev
        · subst hi2; simp [hi1, mul_assoc, huv]
        · simp [hi1, hi2]

theorem unimod_lift :
    ∀ (m d : ℕ), 0 < d →
      ∀ (Xbar : Matrix (Fin m) (Fin m) (ZMod d)), IsUnimodular Xbar →
        ∃ (X : Matrix (Fin m) (Fin m) ℤ),
          IsUnimodular X ∧ X.map (Int.cast : ℤ → ZMod d) = Xbar := by
  intro m d hd Xbar hXbar
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  cases m with
  | zero =>
    refine ⟨1, unimod_one, ?_⟩
    ext i; exact Fin.elim0 i
  | succ m =>
    suffices hdet1 : ∀ (Ybar : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod d)),
        Ybar.det = 1 →
        ∃ (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ),
          IsUnimodular Y ∧ Y.map (Int.cast : ℤ → ZMod d) = Ybar by
      rcases hXbar with h1 | hm1
      · exact hdet1 Xbar h1
      · let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := elemNeg 0
        have hE : IsUnimodular E := elemNeg_unimod 0
        have hEdet : (E.map (Int.cast : ℤ → ZMod d)).det = -1 := by
          let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
          change (E.map φ).det = -1
          rw [map_det_eq φ E, elemNeg_det 0, map_neg, map_one]
        have hYdet : (E.map (Int.cast : ℤ → ZMod d) * Xbar).det = 1 := by
          rw [Matrix.det_mul, hEdet, hm1]; ring
        obtain ⟨Y, hY, hYmap⟩ := hdet1 (E.map (Int.cast : ℤ → ZMod d) * Xbar) hYdet
        refine ⟨E * Y, unimod_mul hE hY, ?_⟩
        let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
        change (E * Y).map φ = Xbar
        rw [Matrix.map_mul]
        change E.map (Int.cast : ℤ → ZMod d) * Y.map (Int.cast : ℤ → ZMod d) = Xbar
        rw [hYmap, ← Matrix.mul_assoc]
        have hEE : E * E = 1 := by
          ext a b
          dsimp only [E]
          rw [elemNeg_mul_apply, Matrix.one_apply]
          by_cases ha : a = 0
          · subst ha; rw [if_pos rfl, elemNeg_apply]
            by_cases hb : (0 : Fin (m + 1)) = b <;> simp [hb]
          · rw [if_neg ha, elemNeg_apply]
            by_cases hab : a = b
            · subst hab; simp [ha]
            · simp [hab]
        have hEEbar : E.map (Int.cast : ℤ → ZMod d) * E.map (Int.cast : ℤ → ZMod d) = 1 := by
          change E.map φ * E.map φ = 1
          rw [← Matrix.map_mul, hEE, Matrix.map_one φ (map_zero φ) (map_one φ)]
        rw [hEEbar, Matrix.one_mul]
    intro Ybar hYdet
    let Y0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Ybar.map (fun z => (z.val : ℤ))
    have hY0_map : Y0.map (Int.cast : ℤ → ZMod d) = Ybar := by
      ext a b
      simp [Y0]
    obtain ⟨U, V, _, hU, hV, _, _, hoff, _⟩ := diag_exists (m + 1) (m + 1) Y0
    let U' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := if U.det = 1 then U else elemNeg 0 * U
    let V' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := if V.det = 1 then V else V * elemNeg 0
    have hU'_det : U'.det = 1 := by
      dsimp only [U']
      split_ifs with h
      · exact h
      · rcases hU with h1 | hm1
        · exact absurd h1 h
        · rw [Matrix.det_mul, elemNeg_det, hm1]; ring
    have hV'_det : V'.det = 1 := by
      dsimp only [V']
      split_ifs with h
      · exact h
      · rcases hV with h1 | hm1
        · exact absurd h1 h
        · rw [Matrix.det_mul, elemNeg_det, hm1]; ring
    have hU'_unimod : IsUnimodular U' := Or.inl hU'_det
    have hV'_unimod : IsUnimodular V' := Or.inl hV'_det
    let D := U' * Y0 * V'
    have hD_off : ∀ i j : Fin (m + 1), i ≠ j → D i j = 0 := by
      intro i j hij
      have hij_val : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      have h0 := hoff i j hij_val
      dsimp only [D, U', V']
      split_ifs
      · exact h0
      · rw [← Matrix.mul_assoc, mul_elemNeg_apply]
        split_ifs
        · rw [neg_eq_zero]; exact hoff i 0 (by omega)
        · exact h0
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, elemNeg_mul_apply]
        split_ifs with hi0
        · subst hi0; rw [neg_eq_zero, ← Matrix.mul_assoc]; exact h0
        · rw [← Matrix.mul_assoc]; exact h0
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, elemNeg_mul_apply]
        have hright : ∀ a : Fin (m + 1), a ≠ j → (U * (Y0 * (V * elemNeg (n := m + 1) (R := ℤ) 0))) a j = 0 := by
          intro a haj
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_elemNeg_apply]
          split_ifs with hj0
          · subst hj0; rw [neg_eq_zero]; exact hoff a 0 (fun hv => haj (Fin.ext hv))
          · exact hoff a j (fun hv => haj (Fin.ext hv))
        split_ifs with hi0
        · subst hi0; rw [neg_eq_zero]; exact hright 0 hij
        · exact hright i hij
    let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
    let Dbar : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod d) := D.map φ
    have hDbar_eq : Dbar = Matrix.diagonal (fun i => Dbar i i) := by
      ext i j
      rw [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Dbar, hD_off i j hij]
    have hDbar_det : Dbar.det = 1 := by
      dsimp only [Dbar, D]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.det_mul, Matrix.det_mul]
      rw [map_det_eq φ U', hU'_det, map_one]
      rw [map_det_eq φ V', hV'_det, map_one]
      have hY0' : Y0.map φ = Ybar := hY0_map
      rw [hY0', hYdet]; ring
    have hprod : ∏ i : Fin (m + 1), Dbar i i = 1 := by
      rw [← Matrix.det_diagonal, ← hDbar_eq, hDbar_det]
    obtain ⟨D_lift, hD_lift, hD_lift_map⟩ :=
      diag_det_one_lift (m + 1) le_rfl (fun i => Dbar i i) (fun i hi => by omega) hprod
    obtain ⟨Uinv, _, hUinvL, hUinv_u⟩ := unimod_inv_exists hU'_unimod
    obtain ⟨Vinv, hVinvR, _, hVinv_u⟩ := unimod_inv_exists hV'_unimod
    refine ⟨Uinv * D_lift * Vinv, unimod_mul (unimod_mul hUinv_u hD_lift) hVinv_u, ?_⟩
    change (Uinv * D_lift * Vinv).map φ = Ybar
    rw [Matrix.map_mul, Matrix.map_mul]
    have hD_lift_map' : D_lift.map φ = Dbar := by
      rw [hDbar_eq]; exact hD_lift_map
    rw [hD_lift_map']
    dsimp only [Dbar, D]
    rw [Matrix.map_mul, Matrix.map_mul]
    have hY0' : Y0.map φ = Ybar := hY0_map
    rw [hY0']
    have hUinv_map : Uinv.map φ * U'.map φ = 1 := by
      rw [← Matrix.map_mul, hUinvL, Matrix.map_one φ (map_zero φ) (map_one φ)]
    have hVinv_map : V'.map φ * Vinv.map φ = 1 := by
      rw [← Matrix.map_mul, hVinvR, Matrix.map_one φ (map_zero φ) (map_one φ)]
    calc Uinv.map φ * (U'.map φ * Ybar * V'.map φ) * Vinv.map φ
        = (Uinv.map φ * U'.map φ) * Ybar * (V'.map φ * Vinv.map φ) := by
            simp only [Matrix.mul_assoc]
      _ = Ybar := by rw [hUinv_map, hVinv_map, Matrix.one_mul, Matrix.mul_one]

/-! ### Section 4: Block Matrix Lemmas and Finite-Modulus Decision Reduction -/

def finSplitEquiv {m r : ℕ} (hr : r ≤ m) : Fin m ≃ Fin r ⊕ Fin (m - r) where
  toFun i := if hi : i.val < r then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - r, by omega⟩
  invFun
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr b => ⟨r + b.val, by omega⟩
  left_inv i := by
    dsimp only
    split_ifs with hi
    · ext; rfl
    · ext; dsimp; omega
  right_inv s := by
    cases s with
    | inl a => simp [a.isLt]
    | inr b =>
      have h : ¬(r + b.val < r) := by omega
      simp [h]

lemma reindex_blockDiagId {m r : ℕ} {R : Type*} [CommRing R] (hr : r ≤ m)
    (M : Matrix (Fin r) (Fin r) R) :
    Matrix.reindex (finSplitEquiv hr) (finSplitEquiv hr) (blockDiagId (m := m) M) =
      Matrix.fromBlocks M 0 0 1 := by
  ext s t
  cases s with
  | inl a =>
    cases t with
    | inl b =>
      simp [finSplitEquiv, blockDiagId, a.isLt, b.isLt]
    | inr b =>
      have hb : ¬(r + b.val < r) := by omega
      simp [finSplitEquiv, blockDiagId, a.isLt, hb]
  | inr a =>
    cases t with
    | inl b =>
      have ha : ¬(r + a.val < r) := by omega
      have hne : (⟨r + a.val, by omega⟩ : Fin m) ≠ ⟨b.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [finSplitEquiv, blockDiagId, ha, hne]
    | inr b =>
      have ha : ¬(r + a.val < r) := by omega
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSplitEquiv, blockDiagId,
        Equiv.coe_fn_symm_mk, ha, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      have heq : ((⟨r + a.val, by omega⟩ : Fin m) = ⟨r + b.val, by omega⟩) ↔ a = b := by
        constructor
        · intro h; ext; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; subst h; rfl
      by_cases hab : a = b
      · rw [if_pos (heq.mpr hab), if_pos hab]
      · rw [if_neg (mt heq.mp hab), if_neg hab]

lemma blockDiagId_det {m r : ℕ} {R : Type*} [CommRing R] (hr : r ≤ m)
    (M : Matrix (Fin r) (Fin r) R) :
    (blockDiagId (m := m) M).det = M.det := by
  have h := congrArg Matrix.det (reindex_blockDiagId hr M)
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at h
  exact h

lemma reindex_blockLower {m r : ℕ} {R : Type*} [CommRing R] (hr : r ≤ m)
    (W : Matrix (Fin (m - r)) (Fin r) R)
    (Z : Matrix (Fin (m - r)) (Fin (m - r)) R) :
    Matrix.reindex (finSplitEquiv hr) (finSplitEquiv hr) (blockLower (m := m) W Z) =
      Matrix.fromBlocks 1 0 W Z := by
  ext s t
  cases s with
  | inl a =>
    cases t with
    | inl b =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSplitEquiv, blockLower,
        Equiv.coe_fn_symm_mk, a.isLt, ↓reduceDIte, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      have heq : ((⟨a.val, by omega⟩ : Fin m) = ⟨b.val, by omega⟩) ↔ a = b := by
        constructor
        · intro h; ext; exact Fin.mk.inj h
        · intro h; subst h; rfl
      by_cases hab : a = b
      · rw [if_pos (heq.mpr hab), if_pos hab]
      · rw [if_neg (mt heq.mp hab), if_neg hab]
    | inr b =>
      have hne : (⟨a.val, by omega⟩ : Fin m) ≠ ⟨r + b.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [finSplitEquiv, blockLower, a.isLt, hne]
  | inr a =>
    cases t with
    | inl b =>
      have ha : ¬(r + a.val < r) := by omega
      simp [finSplitEquiv, blockLower, ha, b.isLt]
    | inr b =>
      have ha : ¬(r + a.val < r) := by omega
      have hb : ¬(r + b.val < r) := by omega
      simp [finSplitEquiv, blockLower, ha, hb]

lemma blockLower_det {m r : ℕ} {R : Type*} [CommRing R] (hr : r ≤ m)
    (W : Matrix (Fin (m - r)) (Fin r) R)
    (Z : Matrix (Fin (m - r)) (Fin (m - r)) R) :
    (blockLower (m := m) W Z).det = Z.det := by
  have h := congrArg Matrix.det (reindex_blockLower hr W Z)
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at h
  exact h

lemma blockDiagId_mul {m r : ℕ} {R : Type*} [CommRing R] (hr : r ≤ m)
    (M N : Matrix (Fin r) (Fin r) R) :
    blockDiagId (m := m) (M * N) = blockDiagId M * blockDiagId N := by
  ext i j
  rw [Matrix.mul_apply, ← (finSplitEquiv hr).symm.sum_comp, Fintype.sum_sum_type]
  unfold blockDiagId
  by_cases hi : i.val < r
  · rw [dif_pos hi]
    have hright : ∑ b : Fin (m - r),
        (if h : i.val < r then
          if hj : ((finSplitEquiv hr).symm (Sum.inr b)).val < r then
            M ⟨i.val, h⟩ ⟨((finSplitEquiv hr).symm (Sum.inr b)).val, hj⟩ else 0
        else if i = (finSplitEquiv hr).symm (Sum.inr b) then 1 else 0) *
        (if hx : ((finSplitEquiv hr).symm (Sum.inr b)).val < r then
          if hj : j.val < r then N ⟨_, hx⟩ ⟨j.val, hj⟩ else 0
        else if (finSplitEquiv hr).symm (Sum.inr b) = j then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro b _
      have hb : ¬(((finSplitEquiv hr).symm (Sum.inr b)).val < r) := by
        simp [finSplitEquiv]
      simp [hi, hb]
    rw [hright, add_zero]
    by_cases hj : j.val < r
    · rw [dif_pos hj, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro a _
      simp [finSplitEquiv, hi, hj, a.isLt]
    · rw [dif_neg hj]
      symm
      apply Finset.sum_eq_zero; intro a _
      have ha : ((finSplitEquiv hr).symm (Sum.inl a)).val < r := by simp [finSplitEquiv, a.isLt]
      simp [hi, hj, ha]
  · rw [dif_neg hi]
    have hleft : ∑ a : Fin r,
        (if h : i.val < r then
          if hj : ((finSplitEquiv hr).symm (Sum.inl a)).val < r then
            M ⟨i.val, h⟩ ⟨((finSplitEquiv hr).symm (Sum.inl a)).val, hj⟩ else 0
        else if i = (finSplitEquiv hr).symm (Sum.inl a) then 1 else 0) *
        (if hx : ((finSplitEquiv hr).symm (Sum.inl a)).val < r then
          if hj : j.val < r then N ⟨_, hx⟩ ⟨j.val, hj⟩ else 0
        else if (finSplitEquiv hr).symm (Sum.inl a) = j then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      have hne : i ≠ (finSplitEquiv hr).symm (Sum.inl a) := by
        intro h; have := congrArg Fin.val h; simp [finSplitEquiv] at this; omega
      simp [hi, hne]
    rw [hleft, zero_add]
    have hterm : ∀ b : Fin (m - r),
        (if h : i.val < r then
          if hj : ((finSplitEquiv hr).symm (Sum.inr b)).val < r then
            M ⟨i.val, h⟩ ⟨((finSplitEquiv hr).symm (Sum.inr b)).val, hj⟩ else 0
        else if i = (finSplitEquiv hr).symm (Sum.inr b) then 1 else 0) *
        (if hx : ((finSplitEquiv hr).symm (Sum.inr b)).val < r then
          if hj : j.val < r then N ⟨_, hx⟩ ⟨j.val, hj⟩ else 0
        else if (finSplitEquiv hr).symm (Sum.inr b) = j then 1 else 0) =
        if b = ⟨i.val - r, by omega⟩ then (if i = j then 1 else 0) else 0 := by
      intro b
      have hb : ¬(((finSplitEquiv hr).symm (Sum.inr b)).val < r) := by simp [finSplitEquiv]
      simp only [hi, hb, ↓reduceDIte]
      have heq : (i = (finSplitEquiv hr).symm (Sum.inr b)) ↔ b = ⟨i.val - r, by omega⟩ := by
        constructor
        · intro h; ext; have := congrArg Fin.val h; simp only [finSplitEquiv, Equiv.coe_fn_symm_mk] at this; dsimp; omega
        · intro h; ext; rw [h]; simp only [finSplitEquiv, Equiv.coe_fn_symm_mk]; omega
      by_cases hbi : b = ⟨i.val - r, by omega⟩
      · have hi_eq : i = (finSplitEquiv hr).symm (Sum.inr b) := heq.mpr hbi
        rw [if_pos hi_eq, if_pos hbi, one_mul, ← hi_eq]
      · rw [if_neg (mt heq.mp hbi), if_neg hbi, zero_mul]
    simp_rw [hterm]
    simp

lemma blockDiagId_one {m r : ℕ} {R : Type*} [CommRing R] :
    blockDiagId (m := m) (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext i j
  unfold blockDiagId
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · simp only [hi, hj, ↓reduceDIte, Matrix.one_apply]
      have heq : ((⟨i.val, hi⟩ : Fin r) = ⟨j.val, hj⟩) ↔ i = j := by
        constructor
        · intro h; ext; exact Fin.mk.inj h
        · intro h; subst h; rfl
      by_cases hij : i = j
      · rw [if_pos (heq.mpr hij), if_pos hij]
      · rw [if_neg (mt heq.mp hij), if_neg hij]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hne]
  · simp [hi, Matrix.one_apply]

lemma blockDiagId_map {m r : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin r) (Fin r) R) :
    (blockDiagId (m := m) M).map f = blockDiagId (M.map f) := by
  ext i j
  simp only [Matrix.map_apply, blockDiagId]
  split_ifs <;> simp

lemma blockLower_map {m r : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W : Matrix (Fin (m - r)) (Fin r) R) (Z : Matrix (Fin (m - r)) (Fin (m - r)) R) :
    (blockLower (m := m) W Z).map f = blockLower (W.map f) (Z.map f) := by
  ext i j
  simp only [Matrix.map_apply, blockLower]
  split_ifs <;> simp

lemma blockDiagId_mul_top_row {m r : ℕ} (hr : r ≤ m)
    (U_R : Matrix (Fin r) (Fin r) ℤ) (X : Matrix (Fin m) (Fin m) ℤ)
    (i : Fin r) (j : Fin m) :
    (blockDiagId (m := m) U_R * X) ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ j =
      ∑ a : Fin r, U_R i a * X ⟨a.val, lt_of_lt_of_le a.isLt hr⟩ j := by
  rw [Matrix.mul_apply, ← (finSplitEquiv hr).symm.sum_comp, Fintype.sum_sum_type]
  have hright : ∑ b : Fin (m - r),
      blockDiagId (m := m) U_R ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
        ((finSplitEquiv hr).symm (Sum.inr b)) *
        X ((finSplitEquiv hr).symm (Sum.inr b)) j = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    have hb : ¬(r + b.val < r) := by omega
    simp [finSplitEquiv, blockDiagId, i.isLt, hb]
  rw [hright, add_zero]
  apply Finset.sum_congr rfl
  intro a _
  simp [finSplitEquiv, blockDiagId, i.isLt, a.isLt]

lemma diag_top_rows_primitivity {m r r' : ℕ} (hr : r ≤ m)
    {S_R : Matrix (Fin r) (Fin m) ℤ} (hSR : IsDiagForm S_R r')
    {X2 : Matrix (Fin m) (Fin m) ℤ} (hX2 : IsUnimodular X2)
    (htop : ∀ (i : Fin r) (j : Fin m), X2 ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ j = S_R i j) :
    r' = r ∧ ∀ i : Fin r, S_R i ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ = 1 := by
  obtain ⟨hr'1, _, hSR_off, hSR_diag⟩ := hSR
  have hr'_eq : r' = r := by
    by_contra hne
    have hlt : r' < r := lt_of_le_of_ne hr'1 hne
    let row0 : Fin m := ⟨r', by omega⟩
    have hrow_zero : X2 row0 = 0 := by
      ext j
      rw [htop ⟨r', hlt⟩ j]
      by_cases hval : r' = j.val
      · exact (hSR_diag ⟨r', hlt⟩ j hval).2 le_rfl
      · exact hSR_off ⟨r', hlt⟩ j hval
    have hdet0 : X2.det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero row0 (fun j => congrFun hrow_zero j)
    rcases hX2 with h | h <;> omega
  refine ⟨hr'_eq, ?_⟩
  intro i
  let s : ℤ := S_R i ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  have hs_pos : 0 < s := (hSR_diag i ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ rfl).1 (by omega)
  let i' : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  have hrow_eq : X2 i' = s • (1 : Matrix (Fin m) (Fin m) ℤ) i' := by
    ext j
    rw [htop i j]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i' = j
    · subst hij; simp [s, i']
    · have hval : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      rw [if_neg hij, mul_zero]
      exact hSR_off i j hval
  have hdet_dvd : s ∣ X2.det := by
    have hupd : X2 = X2.updateRow i' (s • (1 : Matrix (Fin m) (Fin m) ℤ) i') := by
      rw [← hrow_eq, Matrix.updateRow_eq_self]
    rw [hupd, Matrix.det_updateRow_smul]
    exact dvd_mul_right s _
  rcases hX2 with h1 | hm1
  · rw [h1] at hdet_dvd
    have := Int.le_of_dvd (by omega) hdet_dvd
    omega
  · rw [hm1] at hdet_dvd
    have h1 : s ∣ 1 := dvd_neg.mp hdet_dvd
    have := Int.le_of_dvd (by omega) h1
    omega

lemma dvd_sub_of_map_eq {l m d : ℕ} [NeZero d] {t : ℤ} (ht : t ∣ (d : ℤ))
    {X1 X2 : Matrix (Fin m) (Fin m) ℤ}
    (hmap : X1.map (Int.cast : ℤ → ZMod d) = X2.map (Int.cast : ℤ → ZMod d))
    (M : Matrix (Fin l) (Fin m) ℤ) (i : Fin l) (j : Fin m) (c : ℤ) :
    t ∣ ((M * X1) i j - c) ↔ t ∣ ((M * X2) i j - c) := by
  have hdiff : t ∣ ((M * X1) i j - (M * X2) i j) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro a _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    have hab : (X1 a j : ZMod d) = (X2 a j : ZMod d) := by
      have := congrFun (congrFun hmap a) j
      simpa [Matrix.map_apply] using this
    have hd_dvd : (d : ℤ) ∣ (X2 a j - X1 a j) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (X1 a j) (X2 a j) d).mp hab
    have hd_dvd' : (d : ℤ) ∣ (X1 a j - X2 a j) := by
      have := dvd_neg.mpr hd_dvd
      simpa [neg_sub] using this
    exact dvd_trans ht hd_dvd'
  constructor <;> intro h
  · have hsum := dvd_sub h hdiff
    have heq : (M * X1) i j - c - ((M * X1) i j - (M * X2) i j) = (M * X2) i j - c := by ring
    rwa [heq] at hsum
  · have hsum := dvd_add h hdiff
    have heq : (M * X2) i j - c + ((M * X1) i j - (M * X2) i j) = (M * X1) i j - c := by ring
    rwa [heq] at hsum

lemma botRows_mul {l m p : ℕ} (k : ℕ)
    (M : Matrix (Fin l) (Fin m) ℤ) (N : Matrix (Fin m) (Fin p) ℤ) :
    botRows k (M * N) = botRows k M * N := by
  ext i j
  simp [botRows, Matrix.mul_apply]

theorem finite_modulus_reduction :
    ∀ (l m n : ℕ)
      (A : Matrix (Fin l) (Fin m) ℤ)
      (B : Matrix (Fin l) (Fin n) ℤ)
      (C : Matrix (Fin l) (Fin m) ℤ)
      (U : Matrix (Fin l) (Fin l) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) (k : ℕ),
      IsUnimodular U → IsUnimodular V →
      ∀ (hD : IsDiagForm (U * B * V) k) (d : ℕ), 0 < d →
      (∀ (i : Fin l) (hi : i.val < k),
        (U * B * V) i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣ (d : ℤ)) →
      ∀ (P : Matrix (Fin (l - k)) (Fin (l - k)) ℤ) (Q : Matrix (Fin m) (Fin m) ℤ) (r : ℕ),
      IsUnimodular P → IsUnimodular Q →
      ∀ (hS : IsDiagForm (P * botRows k (U * A) * Q) r)
        (U_R U_R_inv : Matrix (Fin r) (Fin r) ℤ)
        (V_R V_R_inv : Matrix (Fin m) (Fin m) ℤ) (r' : ℕ),
      U_R * U_R_inv = 1 → U_R_inv * U_R = 1 →
      V_R * V_R_inv = 1 → V_R_inv * V_R = 1 →
      IsDiagForm
        (U_R * quotRows hS.1 hS.2.1 (P * botRows k (U * A) * Q) (P * botRows k (U * C)) * V_R)
        r' →
      ((∃ (X : Matrix (Fin m) (Fin m) ℤ),
          IsUnimodular X ∧ ∃ (Y : Matrix (Fin n) (Fin m) ℤ), A * X + B * Y = C) ↔
        (∀ (i : Fin (l - k)) (j : Fin m), r ≤ i.val → (P * botRows k (U * C)) i j = 0) ∧
        (∀ (i : Fin r) (j : Fin m),
          (P * botRows k (U * A) * Q)
            ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ ∣
            (P * botRows k (U * C)) ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ j) ∧
        (r' = r ∧ ∀ (i : Fin r),
          (U_R * quotRows hS.1 hS.2.1 (P * botRows k (U * A) * Q) (P * botRows k (U * C)) * V_R)
            i ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ = 1) ∧
        (∃ (W : Matrix (Fin (m - r)) (Fin r) (ZMod d))
           (Z : Matrix (Fin (m - r)) (Fin (m - r)) (ZMod d)),
          IsUnimodular Z ∧
          let Xbar : Matrix (Fin m) (Fin m) (ZMod d) :=
            Q.map (Int.cast : ℤ → ZMod d) *
            blockDiagId (U_R_inv.map (Int.cast : ℤ → ZMod d)) *
            blockLower W Z *
            V_R_inv.map (Int.cast : ℤ → ZMod d)
          let Xlift : Matrix (Fin m) (Fin m) ℤ := Xbar.map (fun z => (z.val : ℤ))
          ∀ (i : Fin l) (hi : i.val < k) (j : Fin m),
            (U * B * V) i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣
              ((U * A * Xlift) i j - (U * C) i j))) := by
  intro l m n A B C U V k hU hV hD d hd hd_div P Q r hP hQ hS
    U_R U_R_inv V_R V_R_inv r' hUR_R hUR_L hVR_R hVR_L hSR
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let D := U * B * V
  let S := P * botRows k (U * A) * Q
  let PC0 := P * botRows k (U * C)
  let R := quotRows hS.1 hS.2.1 S PC0
  let S_R := U_R * R * V_R
  have hUR_u : IsUnimodular U_R := unimod_of_mul_eq_one hUR_R
  have hUR_inv_u : IsUnimodular U_R_inv := unimod_of_mul_eq_one hUR_L
  have hVR_u : IsUnimodular V_R := unimod_of_mul_eq_one hVR_R
  have hVR_inv_u : IsUnimodular V_R_inv := unimod_of_mul_eq_one hVR_L
  obtain ⟨U_inv, _, hU_L, _⟩ := unimod_inv_exists hU
  obtain ⟨V_inv, hV_R, _, _⟩ := unimod_inv_exists hV
  obtain ⟨P_inv, _, hP_L, _⟩ := unimod_inv_exists hP
  obtain ⟨Q_inv, hQ_R, _, hQ_inv_u⟩ := unimod_inv_exists hQ
  let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
  constructor
  · -- Forward direction
    rintro ⟨X, hX, Y, hEq⟩
    let Y' := V_inv * Y
    have hUEq : U * A * X + D * Y' = U * C := by
      have h1 : U * (A * X + B * Y) = U * C := congrArg (U * ·) hEq
      rw [Matrix.mul_add] at h1
      have hBY : U * (B * Y) = D * Y' := by
        dsimp only [D, Y']
        calc U * (B * Y) = U * B * ((1 : Matrix (Fin n) (Fin n) ℤ) * Y) := by
              rw [Matrix.one_mul, Matrix.mul_assoc]
          _ = U * B * (V * V_inv * Y) := by rw [hV_R]
          _ = U * B * V * (V_inv * Y) := by simp [Matrix.mul_assoc]
      rw [← hBY]
      simpa [Matrix.mul_assoc] using h1
    have hD_mul_top : ∀ (i : Fin l) (hi : i.val < k) (j : Fin m),
        (D * Y') i j = D i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ * Y' ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ j := by
      intro i hi j
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩]
      · intro a _ ha
        have hval : i.val ≠ a.val := fun hv => ha (Fin.ext hv.symm)
        have h0 : D i a = 0 := hD.2.2.1 i a hval
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hD_mul_bot : ∀ (i : Fin (l - k)) (j : Fin m),
        botRows k (D * Y') i j = 0 := by
      intro i j
      simp only [botRows, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hval : k + i.val = a.val
      · have h0 : D ⟨k + i.val, by omega⟩ a = 0 :=
          (hD.2.2.2 ⟨k + i.val, by omega⟩ a hval).2 (by dsimp; omega)
        rw [h0, zero_mul]
      · have h0 : D ⟨k + i.val, by omega⟩ a = 0 :=
          hD.2.2.1 ⟨k + i.val, by omega⟩ a hval
        rw [h0, zero_mul]
    have hbotEq : botRows k (U * A) * X = botRows k (U * C) := by
      ext i j
      rw [← botRows_mul]
      have h1 := congrFun (congrFun hUEq ⟨k + i.val, by omega⟩) j
      simp only [Matrix.add_apply] at h1
      have h0 : (D * Y') ⟨k + i.val, by omega⟩ j = 0 := hD_mul_bot i j
      rw [h0, add_zero] at h1
      exact h1
    let X1 := Q_inv * X
    have hX1_u : IsUnimodular X1 := unimod_mul hQ_inv_u hX
    have hSX1 : S * X1 = PC0 := by
      dsimp only [S, X1, PC0]
      calc P * botRows k (U * A) * Q * (Q_inv * X)
          = P * botRows k (U * A) * (Q * Q_inv) * X := by simp [Matrix.mul_assoc]
        _ = P * (botRows k (U * A) * X) := by rw [hQ_R, Matrix.mul_one, Matrix.mul_assoc]
        _ = P * botRows k (U * C) := by rw [hbotEq]
    have hcond1 : ∀ (i : Fin (l - k)) (j : Fin m), r ≤ i.val → PC0 i j = 0 := by
      intro i j hi
      rw [← hSX1, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hval : i.val = a.val
      · have h0 : S i a = 0 := (hS.2.2.2 i a hval).2 hi
        rw [h0, zero_mul]
      · have h0 : S i a = 0 := hS.2.2.1 i a hval
        rw [h0, zero_mul]
    have hSX1_top : ∀ (i : Fin r) (j : Fin m),
        S ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ *
          X1 ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ j =
        PC0 ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ j := by
      intro i j
      rw [← hSX1, Matrix.mul_apply, Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩]
      · intro a _ ha
        have hval : i.val ≠ a.val := fun hv => ha (Fin.ext hv.symm)
        have h0 : S ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ a = 0 :=
          hS.2.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ a hval
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcond2 : ∀ (i : Fin r) (j : Fin m),
        S ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ ∣
          PC0 ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ j := by
      intro i j
      exact ⟨X1 ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ j, (hSX1_top i j).symm⟩
    have hX1_top : ∀ (i : Fin r) (j : Fin m),
        X1 ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ j = R i j := by
      intro i j
      dsimp only [R, quotRows]
      have hs_pos : 0 < S ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ :=
        (hS.2.2.2 ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ rfl).1 i.isLt
      rw [← hSX1_top i j, Int.mul_ediv_cancel_left _ (ne_of_gt hs_pos)]
    let X2 := blockDiagId (m := m) U_R * X1 * V_R
    have hX2_u : IsUnimodular X2 := by
      apply unimod_mul (unimod_mul _ hX1_u) hVR_u
      unfold IsUnimodular
      rw [blockDiagId_det hS.2.1]
      exact hUR_u
    have hX2_top : ∀ (i : Fin r) (j : Fin m),
        X2 ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ j = S_R i j := by
      intro i j
      dsimp only [X2, S_R]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro b _
      rw [blockDiagId_mul_top_row hS.2.1 U_R X1 i b, Matrix.mul_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [hX1_top a b]
    have hcond3 : r' = r ∧ ∀ i : Fin r, S_R i ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ = 1 :=
      diag_top_rows_primitivity hS.2.1 hSR hX2_u hX2_top
    let W0 : Matrix (Fin (m - r)) (Fin r) ℤ :=
      fun a b => X2 ⟨r + a.val, by omega⟩ ⟨b.val, lt_of_lt_of_le b.isLt hS.2.1⟩
    let Z0 : Matrix (Fin (m - r)) (Fin (m - r)) ℤ :=
      fun a b => X2 ⟨r + a.val, by omega⟩ ⟨r + b.val, by omega⟩
    have hX2_block : X2 = blockLower W0 Z0 := by
      ext i j
      unfold blockLower
      by_cases hi : i.val < r
      · rw [dif_pos hi]
        have htop_ij : X2 i j = S_R ⟨i.val, hi⟩ j := by
          simpa using hX2_top ⟨i.val, hi⟩ j
        rw [htop_ij]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl]; exact hcond3.2 ⟨i.val, hi⟩
        · rw [if_neg hij]
          exact hSR.2.2.1 ⟨i.val, hi⟩ j (fun hv => hij (Fin.ext hv))
      · rw [dif_neg hi]
        by_cases hj : j.val < r
        · rw [dif_pos hj]
          dsimp only [W0]
          congr 1; ext; dsimp; omega
        · rw [dif_neg hj]
          dsimp only [Z0]
          congr 1 <;> ext <;> dsimp <;> omega
    have hZ0_u : IsUnimodular Z0 := by
      unfold IsUnimodular
      rw [← blockLower_det hS.2.1 W0 Z0, ← hX2_block]
      exact hX2_u
    have hX_recon : X = Q * blockDiagId U_R_inv * blockLower W0 Z0 * V_R_inv := by
      rw [← hX2_block]
      dsimp only [X2, X1]
      calc X = (1 : Matrix (Fin m) (Fin m) ℤ) * X * 1 := by simp
        _ = (Q * Q_inv) * X * (V_R * V_R_inv) := by rw [hQ_R, hVR_R]
        _ = Q * ((1 : Matrix (Fin m) (Fin m) ℤ) * (Q_inv * X)) * V_R * V_R_inv := by
              simp [Matrix.mul_assoc]
        _ = Q * (blockDiagId (U_R_inv * U_R) * (Q_inv * X)) * V_R * V_R_inv := by
              rw [hUR_L, blockDiagId_one]
        _ = Q * blockDiagId U_R_inv * (blockDiagId U_R * (Q_inv * X) * V_R) * V_R_inv := by
              rw [blockDiagId_mul hS.2.1 U_R_inv U_R]; simp [Matrix.mul_assoc]
    refine ⟨hcond1, hcond2, hcond3, W0.map φ, Z0.map φ, unimod_map φ hZ0_u, ?_⟩
    dsimp only
    intro i hi j
    let Xbar : Matrix (Fin m) (Fin m) (ZMod d) :=
      Q.map (Int.cast : ℤ → ZMod d) *
      blockDiagId (U_R_inv.map (Int.cast : ℤ → ZMod d)) *
      blockLower (W0.map φ) (Z0.map φ) *
      V_R_inv.map (Int.cast : ℤ → ZMod d)
    let Xlift : Matrix (Fin m) (Fin m) ℤ := Xbar.map (fun z => (z.val : ℤ))
    have hX_map : X.map (Int.cast : ℤ → ZMod d) = Xlift.map (Int.cast : ℤ → ZMod d) := by
      have h1 : Xlift.map (Int.cast : ℤ → ZMod d) = Xbar := by
        ext a b; simp [Xlift]
      rw [h1]
      change X.map φ = Xbar
      rw [hX_recon, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
        blockDiagId_map φ U_R_inv, blockLower_map φ W0 Z0]
      rfl
    change D i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣ ((U * A * Xlift) i j - (U * C) i j)
    rw [← dvd_sub_of_map_eq (hd_div i hi) hX_map (U * A) i j ((U * C) i j)]
    have hrow_i := congrFun (congrFun hUEq i) j
    simp only [Matrix.add_apply] at hrow_i
    rw [hD_mul_top i hi j] at hrow_i
    refine ⟨-Y' ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ j, ?_⟩
    linarith
  · -- Backward direction
    rintro ⟨hcond1, hcond2, ⟨_, hSR_one⟩, W, Z, hZ, hcong⟩
    let W0 : Matrix (Fin (m - r)) (Fin r) ℤ := W.map (fun z => (z.val : ℤ))
    have hW0_map : W0.map (Int.cast : ℤ → ZMod d) = W := by
      ext a b; simp [W0]
    obtain ⟨Z0, hZ0_u, hZ0_map⟩ := unimod_lift (m - r) d hd Z hZ
    let X2 : Matrix (Fin m) (Fin m) ℤ := blockLower W0 Z0
    have hX2_u : IsUnimodular X2 := by
      unfold IsUnimodular
      rw [blockLower_det hS.2.1 W0 Z0]
      exact hZ0_u
    let X : Matrix (Fin m) (Fin m) ℤ := Q * blockDiagId U_R_inv * X2 * V_R_inv
    have hX_u : IsUnimodular X := by
      apply unimod_mul (unimod_mul (unimod_mul hQ _) hX2_u) hVR_inv_u
      unfold IsUnimodular
      rw [blockDiagId_det hS.2.1]
      exact hUR_inv_u
    let Xbar : Matrix (Fin m) (Fin m) (ZMod d) :=
      Q.map (Int.cast : ℤ → ZMod d) *
      blockDiagId (U_R_inv.map (Int.cast : ℤ → ZMod d)) *
      blockLower W Z *
      V_R_inv.map (Int.cast : ℤ → ZMod d)
    let Xlift : Matrix (Fin m) (Fin m) ℤ := Xbar.map (fun z => (z.val : ℤ))
    have hX_map : X.map (Int.cast : ℤ → ZMod d) = Xlift.map (Int.cast : ℤ → ZMod d) := by
      have h1 : Xlift.map (Int.cast : ℤ → ZMod d) = Xbar := by
        ext a b; simp [Xlift]
      rw [h1]
      change X.map φ = Xbar
      dsimp only [X, X2]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
        blockDiagId_map φ U_R_inv, blockLower_map φ W0 Z0]
      change Q.map φ * blockDiagId (U_R_inv.map φ) *
        blockLower (W0.map (Int.cast : ℤ → ZMod d)) (Z0.map (Int.cast : ℤ → ZMod d)) *
        V_R_inv.map φ = Xbar
      rw [hW0_map, hZ0_map]
      rfl
    have hcongX : ∀ (i : Fin l) (hi : i.val < k) (j : Fin m),
        D i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣ ((U * A * X) i j - (U * C) i j) := by
      intro i hi j
      exact (dvd_sub_of_map_eq (hd_div i hi) hX_map (U * A) i j ((U * C) i j)).mpr (hcong i hi j)
    let Y' : Matrix (Fin n) (Fin m) ℤ := fun a j =>
      if ha : a.val < k then
        ((U * C) ⟨a.val, lt_of_lt_of_le ha hD.1⟩ j - (U * A * X) ⟨a.val, lt_of_lt_of_le ha hD.1⟩ j) /
          D ⟨a.val, lt_of_lt_of_le ha hD.1⟩ a
      else 0
    refine ⟨X, hX_u, V * Y', ?_⟩
    have hUEq : U * (A * X + B * (V * Y')) = U * C := by
      have hbotEq : botRows k (U * A * X) = botRows k (U * C) := by
        have hPeq : P * botRows k (U * A * X) = PC0 := by
          let X1 := blockDiagId (m := m) U_R_inv * X2 * V_R_inv
          have hL : P * botRows k (U * A * X) = S * X1 := by
            rw [botRows_mul]
            dsimp only [S, X, X1]
            simp [Matrix.mul_assoc]
          rw [hL]
          have hX1_top : ∀ (i : Fin r) (j : Fin m),
              X1 ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ j = R i j := by
            have hSR_eq_X2 : ∀ (a : Fin r) (b : Fin m),
                S_R a b = X2 ⟨a.val, lt_of_lt_of_le a.isLt hS.2.1⟩ b := by
              intro a b
              dsimp only [X2, blockLower]
              rw [dif_pos a.isLt]
              by_cases hab : (⟨a.val, lt_of_lt_of_le a.isLt hS.2.1⟩ : Fin m) = b
              · subst hab; rw [if_pos rfl]; exact hSR_one a
              · rw [if_neg hab]
                exact hSR.2.2.1 a b (fun hv => hab (Fin.ext hv))
            intro i j
            have hR_eq : R = U_R_inv * S_R * V_R_inv := by
              dsimp only [S_R]
              calc R = (1 : Matrix (Fin r) (Fin r) ℤ) * R * (1 : Matrix (Fin m) (Fin m) ℤ) := by
                    rw [Matrix.one_mul, Matrix.mul_one]
                _ = (U_R_inv * U_R) * R * (V_R * V_R_inv) := by rw [hUR_L, hVR_R]
                _ = U_R_inv * (U_R * R * V_R) * V_R_inv := by simp [Matrix.mul_assoc]
            rw [hR_eq]
            dsimp only [X1]
            rw [Matrix.mul_apply, Matrix.mul_apply]
            apply Finset.sum_congr rfl
            intro b _
            rw [blockDiagId_mul_top_row hS.2.1 U_R_inv X2 i b, Matrix.mul_apply]
            congr 1
            apply Finset.sum_congr rfl
            intro a _
            rw [hSR_eq_X2 a b]
          ext i j
          by_cases hi : i.val < r
          · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le hi hS.2.1⟩]
            · have hi_eq : (⟨i.val, lt_of_lt_of_le hi hS.1⟩ : Fin (l - k)) = i := Fin.ext rfl
              have htop := hX1_top ⟨i.val, hi⟩ j
              rw [htop]
              dsimp only [R, quotRows]
              rw [hi_eq]
              have hdvd := hcond2 ⟨i.val, hi⟩ j
              rw [hi_eq] at hdvd
              exact Int.mul_ediv_cancel' hdvd
            · intro a _ ha
              have hval : i.val ≠ a.val := fun hv => ha (Fin.ext hv.symm)
              have h0 : S i a = 0 := hS.2.2.1 i a hval
              rw [h0, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · change (S * X1) i j = (P * botRows k (U * C)) i j
            rw [hcond1 i j (by omega), Matrix.mul_apply]
            apply Finset.sum_eq_zero
            intro a _
            by_cases hval : i.val = a.val
            · have h0 : S i a = 0 := (hS.2.2.2 i a hval).2 (by omega)
              rw [h0, zero_mul]
            · have h0 : S i a = 0 := hS.2.2.1 i a hval
              rw [h0, zero_mul]
        calc botRows k (U * A * X)
            = (1 : Matrix (Fin (l - k)) (Fin (l - k)) ℤ) * botRows k (U * A * X) :=
                (Matrix.one_mul _).symm
          _ = P_inv * P * botRows k (U * A * X) := by rw [hP_L]
          _ = P_inv * (P * botRows k (U * A * X)) := Matrix.mul_assoc _ _ _
          _ = P_inv * PC0 := by rw [hPeq]
          _ = botRows k (U * C) := by
                dsimp only [PC0]; rw [← Matrix.mul_assoc, hP_L, Matrix.one_mul]
      ext i j
      rw [Matrix.mul_add, Matrix.add_apply]
      have h1 : (U * (A * X)) i j = (U * A * X) i j := by rw [Matrix.mul_assoc]
      have h2 : (U * (B * (V * Y'))) i j = (D * Y') i j := by
        dsimp only [D]; simp [Matrix.mul_assoc]
      rw [h1, h2]
      by_cases hi : i.val < k
      · have hDY : (D * Y') i j =
            D i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ * Y' ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩]
          · intro a _ ha
            have hval : i.val ≠ a.val := fun hv => ha (Fin.ext hv.symm)
            have h0 : D i a = 0 := hD.2.2.1 i a hval
            rw [h0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hDY]
        dsimp only [Y']
        rw [dif_pos hi]
        have hi_eq : (⟨i.val, lt_of_lt_of_le hi hD.1⟩ : Fin l) = i := Fin.ext rfl
        rw [hi_eq]
        have hdvd : D i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣ ((U * C) i j - (U * A * X) i j) := by
          have := dvd_neg.mpr (hcongX i hi j)
          simpa [neg_sub] using this
        rw [Int.mul_ediv_cancel' hdvd]
        ring
      · have hDY : (D * Y') i j = 0 := by
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro a _
          by_cases hval : i.val = a.val
          · have h0 : D i a = 0 := (hD.2.2.2 i a hval).2 (by omega)
            rw [h0, zero_mul]
          · have h0 : D i a = 0 := hD.2.2.1 i a hval
            rw [h0, zero_mul]
        rw [hDY, add_zero]
        have hidx : (⟨k + (i.val - k), by omega⟩ : Fin l) = i := Fin.ext (by dsimp; omega)
        have hbot := congrFun (congrFun hbotEq ⟨i.val - k, by omega⟩) j
        simp only [botRows] at hbot
        rwa [hidx] at hbot
    calc A * X + B * (V * Y')
        = (1 : Matrix (Fin l) (Fin l) ℤ) * (A * X + B * (V * Y')) := (Matrix.one_mul _).symm
      _ = U_inv * U * (A * X + B * (V * Y')) := by rw [hU_L]
      _ = U_inv * (U * (A * X + B * (V * Y'))) := Matrix.mul_assoc _ _ _
      _ = U_inv * (U * C) := by rw [hUEq]
      _ = C := by rw [← Matrix.mul_assoc, hU_L, Matrix.one_mul]

end OMA.P_mo_60793

theorem OMA.solution : type_of% @OMA.S_mo_60793.main :=
  ⟨OMA.P_mo_60793.diag_exists,
   OMA.P_mo_60793.unimod_lift,
   OMA.P_mo_60793.finite_modulus_reduction⟩
