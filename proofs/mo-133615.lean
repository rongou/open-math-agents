import OMAStatements.S_mo_133615
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Operations

theorem OMA.solution : type_of% @OMA.S_mo_133615.main := by
  intro R _ I m
  dsimp only
  set Γ : Set (Matrix.GeneralLinearGroup (Fin (m + 1)) R) :=
    {A | (∀ j : Fin (m + 1), j ≠ Fin.last m → A.1 (Fin.last m) j ∈ I) ∧
         A.1 (Fin.last m) (Fin.last m) - 1 ∈ I}
  set P : Set (Matrix.GeneralLinearGroup (Fin (m + 1)) R) :=
    {A | ∀ i j : Fin (m + 1), j < i → A.1 i j ∈ I}
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · constructor
    · intro j hj
      have : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) j = 0 :=
        Matrix.one_apply_ne (Ne.symm hj)
      simpa [this] using I.zero_mem
    · simp [Matrix.one_apply_eq]
  · intro A hA B hB
    constructor
    · intro j hj
      change (A.1 * B.1) (Fin.last m) j ∈ I
      rw [Matrix.mul_apply]
      apply I.sum_mem
      intro k _
      by_cases hk : k = Fin.last m
      · subst hk
        exact I.mul_mem_left _ (hB.1 j hj)
      · exact I.mul_mem_right _ (hA.1 k hk)
    · change (A.1 * B.1) (Fin.last m) (Fin.last m) - 1 ∈ I
      rw [Matrix.mul_apply]
      have hsplit : (∑ k : Fin (m + 1), A.1 (Fin.last m) k * B.1 k (Fin.last m)) - 1 =
          (∑ k ∈ Finset.univ.erase (Fin.last m), A.1 (Fin.last m) k * B.1 k (Fin.last m)) +
          ((A.1 (Fin.last m) (Fin.last m) - 1) * B.1 (Fin.last m) (Fin.last m) +
            (B.1 (Fin.last m) (Fin.last m) - 1)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))]
        ring
      rw [hsplit]
      apply I.add_mem
      · apply I.sum_mem
        intro k hk
        exact I.mul_mem_right _ (hA.1 k (Finset.ne_of_mem_erase hk))
      · exact I.add_mem (I.mul_mem_right _ hA.2) hB.2
  · intro A hA
    have hmul : A.1 * A⁻¹.1 = 1 := A.val_inv
    have hentry : ∀ j : Fin (m + 1),
        A⁻¹.1 (Fin.last m) j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) j ∈ I := by
      intro j
      have hij : (A.1 * A⁻¹.1) (Fin.last m) j =
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) j :=
        congrFun (congrFun hmul (Fin.last m)) j
      rw [Matrix.mul_apply] at hij
      have hsum_eq :
          A⁻¹.1 (Fin.last m) j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) j =
          -(∑ k ∈ Finset.univ.erase (Fin.last m), A.1 (Fin.last m) k * A⁻¹.1 k j) -
          (A.1 (Fin.last m) (Fin.last m) - 1) * A⁻¹.1 (Fin.last m) j := by
        rw [← hij, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))]
        ring
      rw [hsum_eq]
      apply I.sub_mem
      · apply I.neg_mem
        apply I.sum_mem
        intro k hk
        exact I.mul_mem_right _ (hA.1 k (Finset.ne_of_mem_erase hk))
      · exact I.mul_mem_right _ hA.2
    constructor
    · intro j hj
      have h0 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) j = 0 :=
        Matrix.one_apply_ne (Ne.symm hj)
      simpa [h0] using hentry j
    · have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) (Fin.last m) = 1 :=
        Matrix.one_apply_eq _
      simpa [h1] using hentry (Fin.last m)
  · rintro ⟨u, hu⟩ hsub
    let d : Fin (m + 1) → R := fun i => if i = Fin.last m then (u : R) else 1
    let dinv : Fin (m + 1) → R := fun i => if i = Fin.last m then ((u⁻¹ : Rˣ) : R) else 1
    have hmul1 : Matrix.diagonal d * Matrix.diagonal dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d, dinv]
        split_ifs
        · exact Units.mul_inv u
        · exact one_mul 1
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hmul2 : Matrix.diagonal dinv * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d, dinv]
        split_ifs
        · exact Units.inv_mul u
        · exact one_mul 1
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    let D : Matrix.GeneralLinearGroup (Fin (m + 1)) R :=
      ⟨Matrix.diagonal d, Matrix.diagonal dinv, hmul1, hmul2⟩
    have hDP : D ∈ P := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      change Matrix.diagonal d i j ∈ I
      rw [Matrix.diagonal_apply_ne _ hne]
      exact I.zero_mem
    have hDΓ : D ∈ Γ := hsub hDP
    have hlast : D.1 (Fin.last m) (Fin.last m) - 1 ∈ I := hDΓ.2
    simp only [D, Matrix.diagonal_apply_eq, d, if_true] at hlast
    exact hu hlast
  · rintro rfl A hA i j hij
    have hi : i = Fin.last 1 := Fin.ext (by change i.val = 1; have := i.isLt; have := hij; omega)
    have hj : j ≠ Fin.last 1 := fun h => by
      have hv : j.val = 1 := congrArg Fin.val h
      have := i.isLt
      have := hij
      omega
    rw [hi]
    exact hA.1 j hj
  · intro hm hI hsub
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    let i0 : Fin (m + 1) := ⟨0, by omega⟩
    let E : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      fun i j => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j + if i = i1 ∧ j = i0 then 1 else 0
    let Einv : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      fun i j => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i j + if i = i1 ∧ j = i0 then -1 else 0
    have h10 : i1 ≠ i0 := by
      intro h
      have := congrArg Fin.val h
      simp [i1, i0] at this
    have hE1 : E * Einv = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin (m + 1),
          E i k * Einv k j =
          ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i k *
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k j) +
          ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i k * if k = i1 ∧ j = i0 then -1 else 0) +
          ((if i = i1 ∧ k = i0 then 1 else 0) *
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k j) := by
        intro k
        have hzero : (if i = i1 ∧ k = i0 then (1 : R) else 0) *
            (if k = i1 ∧ j = i0 then (-1 : R) else 0) = 0 := by
          split_ifs with ha hb
          · exact absurd (ha.2.symm.trans hb.1) h10.symm
          · simp
          · simp
          · simp
        simp only [E, Einv]
        calc
          ((1 : Matrix _ _ R) i k + if i = i1 ∧ k = i0 then 1 else 0) *
              ((1 : Matrix _ _ R) k j + if k = i1 ∧ j = i0 then -1 else 0)
              = (1 : Matrix _ _ R) i k * (1 : Matrix _ _ R) k j +
                (1 : Matrix _ _ R) i k * (if k = i1 ∧ j = i0 then -1 else 0) +
                (if i = i1 ∧ k = i0 then 1 else 0) * (1 : Matrix _ _ R) k j +
                (if i = i1 ∧ k = i0 then (1 : R) else 0) * (if k = i1 ∧ j = i0 then -1 else 0) := by ring
          _ = _ := by rw [hzero, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : ∑ k : Fin (m + 1), (1 : Matrix _ _ R) i k * (1 : Matrix _ _ R) k j =
          (1 : Matrix _ _ R) i j := by
        rw [← Matrix.mul_apply, Matrix.one_mul]
      have s2 : ∑ k : Fin (m + 1), (1 : Matrix _ _ R) i k * (if k = i1 ∧ j = i0 then (-1 : R) else 0) =
          if i = i1 ∧ j = i0 then -1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp [Matrix.one_apply_eq]
        · intro k _ hki
          simp [Matrix.one_apply_ne (Ne.symm hki)]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have s3 : ∑ k : Fin (m + 1), (if i = i1 ∧ k = i0 then (1 : R) else 0) * (1 : Matrix _ _ R) k j =
          if i = i1 ∧ j = i0 then 1 else 0 := by
        rw [Finset.sum_eq_single j]
        · simp [Matrix.one_apply_eq]
        · intro k _ hkj
          simp [Matrix.one_apply_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [s1, s2, s3]
      split_ifs <;> ring
    have hE2 : Einv * E = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin (m + 1),
          Einv i k * E k j =
          ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i k *
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k j) +
          ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i k * if k = i1 ∧ j = i0 then 1 else 0) +
          ((if i = i1 ∧ k = i0 then -1 else 0) *
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) k j) := by
        intro k
        have hzero : (if i = i1 ∧ k = i0 then (-1 : R) else 0) *
            (if k = i1 ∧ j = i0 then (1 : R) else 0) = 0 := by
          split_ifs with ha hb
          · exact absurd (ha.2.symm.trans hb.1) h10.symm
          · simp
          · simp
          · simp
        simp only [E, Einv]
        calc
          ((1 : Matrix _ _ R) i k + if i = i1 ∧ k = i0 then -1 else 0) *
              ((1 : Matrix _ _ R) k j + if k = i1 ∧ j = i0 then 1 else 0)
              = (1 : Matrix _ _ R) i k * (1 : Matrix _ _ R) k j +
                (1 : Matrix _ _ R) i k * (if k = i1 ∧ j = i0 then 1 else 0) +
                (if i = i1 ∧ k = i0 then -1 else 0) * (1 : Matrix _ _ R) k j +
                (if i = i1 ∧ k = i0 then (-1 : R) else 0) * (if k = i1 ∧ j = i0 then 1 else 0) := by ring
          _ = _ := by rw [hzero, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : ∑ k : Fin (m + 1), (1 : Matrix _ _ R) i k * (1 : Matrix _ _ R) k j =
          (1 : Matrix _ _ R) i j := by
        rw [← Matrix.mul_apply, Matrix.one_mul]
      have s2 : ∑ k : Fin (m + 1), (1 : Matrix _ _ R) i k * (if k = i1 ∧ j = i0 then (1 : R) else 0) =
          if i = i1 ∧ j = i0 then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp [Matrix.one_apply_eq]
        · intro k _ hki
          simp [Matrix.one_apply_ne (Ne.symm hki)]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have s3 : ∑ k : Fin (m + 1), (if i = i1 ∧ k = i0 then (-1 : R) else 0) * (1 : Matrix _ _ R) k j =
          if i = i1 ∧ j = i0 then -1 else 0 := by
        rw [Finset.sum_eq_single j]
        · simp [Matrix.one_apply_eq]
        · intro k _ hkj
          simp [Matrix.one_apply_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [s1, s2, s3]
      split_ifs <;> ring
    let G : Matrix.GeneralLinearGroup (Fin (m + 1)) R := ⟨E, Einv, hE1, hE2⟩
    have hlast_ne_i1 : Fin.last m ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [Fin.last, i1] at this
      omega
    have hGΓ : G ∈ Γ := by
      constructor
      · intro j hj
        change E (Fin.last m) j ∈ I
        simp only [E, hlast_ne_i1, false_and, if_false, add_zero]
        rw [Matrix.one_apply_ne (Ne.symm hj)]
        exact I.zero_mem
      · change E (Fin.last m) (Fin.last m) - 1 ∈ I
        simp [E, hlast_ne_i1, Matrix.one_apply_eq]
    have hGP : G ∈ P := hsub hGΓ
    have h1_mem : G.1 i1 i0 ∈ I := hGP i1 i0 (show i0.val < i1.val by simp [i0, i1])
    have h1_eq : G.1 i1 i0 = 1 := by
      simp [G, E, Matrix.one_apply_ne h10]
    rw [h1_eq] at h1_mem
    exact hI (Ideal.eq_top_of_isUnit_mem I h1_mem isUnit_one)
