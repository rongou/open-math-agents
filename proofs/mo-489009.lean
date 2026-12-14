import OMAStatements.S_mo_489009
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Schreier
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.PrimeFin

open Matrix
open scoped BigOperators

namespace OMA.P_mo_489009

/-! ### Section 1: Block lower-triangular subgroup `H_Γ` and vanishing on the unipotent radical `P` -/

section BlockGroup

variable {n : ℕ} {E : Fin n → Fin n → Prop} {l : Fin n → ℕ}

/-- Convenience alias for the index type `Σ i : Fin n, Fin (l i)`. -/
abbrev Idx (l : Fin n → ℕ) := Σ i : Fin n, Fin (l i)

/-- Helper: `IsBlockLowerTriangular` says `A ⟨j, a⟩ ⟨i, b⟩ = 0` unless `i = j` or `E i j`. -/
lemma entry_eq_zero_of_not_eq_not_E
    {A : SpecialLinearGroup (Idx l) ℤ}
    (hA : OMA.S_mo_489009.IsBlockLowerTriangular E l A)
    {j i : Fin n} (hne : j ≠ i) (hnotE : ¬ E i j) (a : Fin (l j)) (b : Fin (l i)) :
    A.1 ⟨j, a⟩ ⟨i, b⟩ = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hA.1 i j hlt a b
  · exact hA.2.1 i j hgt hnotE a b

/-- Block-matrix multiplication formula for two matrices indexed by `Idx l`. -/
lemma mul_block_eq_sum (A B : Matrix (Idx l) (Idx l) ℤ) (j i : Fin n)
    (a : Fin (l j)) (b : Fin (l i)) :
    (A * B) ⟨j, a⟩ ⟨i, b⟩ =
      ∑ k : Fin n, ∑ c : Fin (l k), A ⟨j, a⟩ ⟨k, c⟩ * B ⟨k, c⟩ ⟨i, b⟩ := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]

lemma isBlockLowerTriangular_one :
    OMA.S_mo_489009.IsBlockLowerTriangular E l (1 : SpecialLinearGroup (Idx l) ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hlt a b
    change (1 : Matrix (Idx l) (Idx l) ℤ) ⟨j, a⟩ ⟨i, b⟩ = 0
    simp [hlt.ne]
  · intro i j hgt _ a b
    change (1 : Matrix (Idx l) (Idx l) ℤ) ⟨j, a⟩ ⟨i, b⟩ = 0
    simp [hgt.ne']
  · intro i
    have h1 : (fun a b : Fin (l i) => (1 : SpecialLinearGroup (Idx l) ℤ).1 ⟨i, a⟩ ⟨i, b⟩) =
        (1 : Matrix (Fin (l i)) (Fin (l i)) ℤ) := by
      ext a b
      change (1 : Matrix (Idx l) (Idx l) ℤ) ⟨i, a⟩ ⟨i, b⟩ = (1 : Matrix (Fin (l i)) (Fin (l i)) ℤ) a b
      simp [Matrix.one_apply]
    rw [h1, Matrix.det_one]

lemma isBlockLowerTriangular_mul
    (hE_lt : ∀ i j, E i j → i < j)
    (hE_trans : ∀ i j k, E i j → E j k → E i k)
    {A B : SpecialLinearGroup (Idx l) ℤ}
    (hA : OMA.S_mo_489009.IsBlockLowerTriangular E l A)
    (hB : OMA.S_mo_489009.IsBlockLowerTriangular E l B) :
    OMA.S_mo_489009.IsBlockLowerTriangular E l (A * B) := by
  have hzero : ∀ j i : Fin n, j ≠ i → ¬ E i j →
      ∀ a b, (A * B).1 ⟨j, a⟩ ⟨i, b⟩ = 0 := by
    intro j i hne hnotE a b
    change (A.1 * B.1) ⟨j, a⟩ ⟨i, b⟩ = 0
    rw [mul_block_eq_sum]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hjk : j = k
    · subst hjk
      rw [entry_eq_zero_of_not_eq_not_E hB hne hnotE, mul_zero]
    · by_cases hki : k = i
      · subst hki
        rw [entry_eq_zero_of_not_eq_not_E hA hne hnotE, zero_mul]
      · by_cases hEkj : E k j
        · by_cases hEik : E i k
          · exact (hnotE (hE_trans i k j hEik hEkj)).elim
          · rw [entry_eq_zero_of_not_eq_not_E hB hki hEik, mul_zero]
        · rw [entry_eq_zero_of_not_eq_not_E hA hjk hEkj, zero_mul]
  refine ⟨fun i j hlt a b => hzero j i hlt.ne (fun h => not_lt_of_gt hlt (hE_lt i j h)) a b,
    fun i j hgt hnotE a b => hzero j i hgt.ne' hnotE a b, ?_⟩
  intro i
  let Ai : Matrix (Fin (l i)) (Fin (l i)) ℤ := fun a b => A.1 ⟨i, a⟩ ⟨i, b⟩
  let Bi : Matrix (Fin (l i)) (Fin (l i)) ℤ := fun a b => B.1 ⟨i, a⟩ ⟨i, b⟩
  have hdiag : (fun a b : Fin (l i) => (A * B).1 ⟨i, a⟩ ⟨i, b⟩) = Ai * Bi := by
    ext a b
    change (A.1 * B.1) ⟨i, a⟩ ⟨i, b⟩ = (Ai * Bi) a b
    rw [mul_block_eq_sum, Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hB.1 i k hlt, mul_zero]
      · rw [hA.1 k i hgt, zero_mul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hdiag, Matrix.det_mul, hA.2.2 i, hB.2.2 i, mul_one]

lemma isBlockLowerTriangular_inv
    (hE_trans : ∀ i j k, E i j → E j k → E i k)
    {A : SpecialLinearGroup (Idx l) ℤ}
    (hA : OMA.S_mo_489009.IsBlockLowerTriangular E l A) :
    OMA.S_mo_489009.IsBlockLowerTriangular E l A⁻¹ := by
  have hmul : A.1 * A⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have hupper_aux : ∀ m : ℕ, ∀ j : Fin n, j.1 = m → ∀ i : Fin n, j < i →
      ∀ a b, A⁻¹.1 ⟨j, a⟩ ⟨i, b⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hjm i hji a b
      have hblock : ∀ a', (A.1 * A⁻¹.1) ⟨j, a'⟩ ⟨i, b⟩ = 0 := by
        intro a'
        rw [hmul]
        simp [hji.ne]
      have hAj_mul : ∀ a', ∑ c : Fin (l j), A.1 ⟨j, a'⟩ ⟨j, c⟩ * A⁻¹.1 ⟨j, c⟩ ⟨i, b⟩ = 0 := by
        intro a'
        have h := hblock a'
        rw [mul_block_eq_sum] at h
        rw [← h]
        symm
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          refine Finset.sum_eq_zero fun c _ => ?_
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · rw [ih k.1 (hjm ▸ hlt) k rfl i (hlt.trans hji), mul_zero]
          · rw [hA.1 k j hgt, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      let Mj : Matrix (Fin (l j)) (Fin (l j)) ℤ := fun a' c => A.1 ⟨j, a'⟩ ⟨j, c⟩
      let v : Fin (l j) → ℤ := fun c => A⁻¹.1 ⟨j, c⟩ ⟨i, b⟩
      have hMv : Mj.mulVec v = 0 := by ext a'; exact hAj_mul a'
      have hv0 : v = 0 := by
        have h1 := congrArg (Mj.adjugate.mulVec) hMv
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hA.2.2 j, one_smul, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h1
        exact h1
      exact congrFun hv0 a
  have hupper : ∀ j i : Fin n, j < i → ∀ a b, A⁻¹.1 ⟨j, a⟩ ⟨i, b⟩ = 0 :=
    fun j => hupper_aux j.1 j rfl
  have hdet_inv : ∀ i : Fin n, Matrix.det (fun a b : Fin (l i) => A⁻¹.1 ⟨i, a⟩ ⟨i, b⟩) = 1 := by
    intro i
    let Ai : Matrix (Fin (l i)) (Fin (l i)) ℤ := fun a b => A.1 ⟨i, a⟩ ⟨i, b⟩
    let Bi : Matrix (Fin (l i)) (Fin (l i)) ℤ := fun a b => A⁻¹.1 ⟨i, a⟩ ⟨i, b⟩
    have hdiag_mul : Ai * Bi = 1 := by
      ext a b
      have h := congrFun (congrFun hmul ⟨i, a⟩) ⟨i, b⟩
      rw [mul_block_eq_sum] at h
      rw [Matrix.mul_apply]
      have h1 : ∑ k : Fin n, ∑ c : Fin (l k), A.1 ⟨i, a⟩ ⟨k, c⟩ * A⁻¹.1 ⟨k, c⟩ ⟨i, b⟩ =
          ∑ c : Fin (l i), A.1 ⟨i, a⟩ ⟨i, c⟩ * A⁻¹.1 ⟨i, c⟩ ⟨i, b⟩ := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          refine Finset.sum_eq_zero fun c _ => ?_
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hupper k i hlt, mul_zero]
          · rw [hA.1 k i hgt, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      change ∑ c : Fin (l i), A.1 ⟨i, a⟩ ⟨i, c⟩ * A⁻¹.1 ⟨i, c⟩ ⟨i, b⟩ =
        (1 : Matrix (Fin (l i)) (Fin (l i)) ℤ) a b
      rw [← h1, h]
      simp [Matrix.one_apply]
    have h := congrArg Matrix.det hdiag_mul
    rw [Matrix.det_mul, hA.2.2 i, one_mul, Matrix.det_one] at h
    exact h
  have hlower_aux : ∀ m : ℕ, ∀ j : Fin n, j.1 = m → ∀ i : Fin n, i < j → ¬ E i j →
      ∀ a b, A⁻¹.1 ⟨j, a⟩ ⟨i, b⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hjm i hij hnotE a b
      have hblock : ∀ a', (A.1 * A⁻¹.1) ⟨j, a'⟩ ⟨i, b⟩ = 0 := by
        intro a'
        rw [hmul]
        simp [hij.ne']
      have hAj_mul : ∀ a', ∑ c : Fin (l j), A.1 ⟨j, a'⟩ ⟨j, c⟩ * A⁻¹.1 ⟨j, c⟩ ⟨i, b⟩ = 0 := by
        intro a'
        have h := hblock a'
        rw [mul_block_eq_sum] at h
        rw [← h]
        symm
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          refine Finset.sum_eq_zero fun c _ => ?_
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · by_cases hki : k < i
            · rw [hupper k i hki, mul_zero]
            · by_cases hkeq : k = i
              · subst hkeq
                rw [hA.2.1 k j hij hnotE, zero_mul]
              · have hik : i < k := lt_of_le_of_ne (not_lt.mp hki) (Ne.symm hkeq)
                by_cases hEik : E i k
                · have hnotEkj : ¬ E k j := fun hEkj => hnotE (hE_trans i k j hEik hEkj)
                  rw [hA.2.1 k j hlt hnotEkj, zero_mul]
                · rw [ih k.1 (hjm ▸ hlt) k rfl i hik hEik, mul_zero]
          · rw [hA.1 k j hgt, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      let Mj : Matrix (Fin (l j)) (Fin (l j)) ℤ := fun a' c => A.1 ⟨j, a'⟩ ⟨j, c⟩
      let v : Fin (l j) → ℤ := fun c => A⁻¹.1 ⟨j, c⟩ ⟨i, b⟩
      have hMv : Mj.mulVec v = 0 := by ext a'; exact hAj_mul a'
      have hv0 : v = 0 := by
        have h1 := congrArg (Mj.adjugate.mulVec) hMv
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hA.2.2 j, one_smul, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h1
        exact h1
      exact congrFun hv0 a
  exact ⟨fun i j hlt a b => hupper j i hlt a b,
    fun i j hij hnotE a b => hlower_aux j.1 j rfl i hij hnotE a b, hdet_inv⟩

/-- The block lower-triangular subgroup `H_Γ ≤ SL_N(ℤ)`. -/
def HGamma (E : Fin n → Fin n → Prop) (l : Fin n → ℕ)
    (hE_lt : ∀ i j, E i j → i < j) (hE_trans : ∀ i j k, E i j → E j k → E i k) :
    Subgroup (SpecialLinearGroup (Idx l) ℤ) where
  carrier := {A | OMA.S_mo_489009.IsBlockLowerTriangular E l A}
  one_mem' := isBlockLowerTriangular_one
  mul_mem' hA hB := isBlockLowerTriangular_mul hE_lt hE_trans hA hB
  inv_mem' hA := isBlockLowerTriangular_inv hE_trans hA

/-- Elementary transvection in `SL_N(ℤ)`. -/
def elemSL {α : Type*} [DecidableEq α] [Fintype α] (p q : α) (hpq : p ≠ q) (c : ℤ) :
    SpecialLinearGroup α ℤ :=
  ⟨Matrix.transvection p q c, Matrix.det_transvection_of_ne p q hpq c⟩

lemma elemSL_zero {α : Type*} [DecidableEq α] [Fintype α] (p q : α) (hpq : p ≠ q) :
    elemSL p q hpq 0 = 1 := by
  ext a b
  simp [elemSL, Matrix.transvection]

lemma transvection_mul_apply {α : Type*} [DecidableEq α] [Fintype α]
    (p q : α) (c : ℤ) (M : Matrix α α ℤ) (a b : α) :
    (Matrix.transvection p q c * M) a b = M a b + if p = a then c * M q b else 0 := by
  rw [Matrix.mul_apply]
  have hsum : ∀ x : α, Matrix.transvection p q c a x * M x b =
      (if a = x then M x b else 0) + (if p = a ∧ q = x then c * M x b else 0) := by
    intro x
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> ring
  simp_rw [hsum, Finset.sum_add_distrib]
  have h1 : ∑ x : α, (if a = x then M x b else 0) = M a b := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [Ne.symm hxa]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have h2 : ∑ x : α, (if p = a ∧ q = x then c * M x b else 0) = if p = a then c * M q b else 0 := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro x _ hxq; simp [Ne.symm hxq]
    · intro h; exact (h (Finset.mem_univ q)).elim
  rw [h1, h2]

lemma elemSL_mul_same {α : Type*} [DecidableEq α] [Fintype α] (p q : α) (hpq : p ≠ q) (c₁ c₂ : ℤ) :
    elemSL p q hpq c₁ * elemSL p q hpq c₂ = elemSL p q hpq (c₁ + c₂) := by
  ext a b
  change (Matrix.transvection p q c₁ * Matrix.transvection p q c₂) a b =
    Matrix.transvection p q (c₁ + c₂) a b
  rw [transvection_mul_apply]
  by_cases hap : p = a
  · by_cases hqb : q = b
    · subst hap; subst hqb
      simp [Matrix.transvection, hpq]
      ring
    · simp [Matrix.transvection, Matrix.one_apply, hap, hqb]
  · simp [Matrix.transvection, Matrix.one_apply, hap]

lemma elemSL_pow {α : Type*} [DecidableEq α] [Fintype α] (p q : α) (hpq : p ≠ q) (c : ℤ) (k : ℕ) :
    (elemSL p q hpq c) ^ k = elemSL p q hpq (k * c) := by
  induction k with
  | zero => simp [elemSL_zero]
  | succ k ih =>
    rw [pow_succ, ih, elemSL_mul_same]
    congr 1
    push_cast; ring

lemma elemSL_inv {α : Type*} [DecidableEq α] [Fintype α] (p q : α) (hpq : p ≠ q) (c : ℤ) :
    (elemSL p q hpq c)⁻¹ = elemSL p q hpq (-c) := by
  apply inv_eq_of_mul_eq_one_right
  rw [elemSL_mul_same, add_neg_cancel, elemSL_zero]

lemma elemSL_zpow {α : Type*} [DecidableEq α] [Fintype α] (p q : α) (hpq : p ≠ q) (c : ℤ) (k : ℤ) :
    (elemSL p q hpq c) ^ k = elemSL p q hpq (k * c) := by
  cases k with
  | ofNat k =>
    simpa using elemSL_pow p q hpq c k
  | negSucc k =>
    rw [zpow_negSucc, elemSL_pow, elemSL_inv]
    congr 1
    rw [Int.negSucc_eq]
    push_cast; ring

lemma elemSL_commutator {α : Type*} [DecidableEq α] [Fintype α]
    (p r q : α) (hpr : p ≠ r) (hrq : r ≠ q) (hpq : p ≠ q) (c₁ c₂ : ℤ) :
    elemSL p r hpr c₁ * elemSL r q hrq c₂ * (elemSL p r hpr c₁)⁻¹ * (elemSL r q hrq c₂)⁻¹ =
      elemSL p q hpq (c₁ * c₂) := by
  rw [elemSL_inv, elemSL_inv, mul_assoc, mul_assoc]
  ext a b
  change (Matrix.transvection p r c₁ * (Matrix.transvection r q c₂ *
    (Matrix.transvection p r (-c₁) * Matrix.transvection r q (-c₂)))) a b =
    Matrix.transvection p q (c₁ * c₂) a b
  rw [transvection_mul_apply, transvection_mul_apply, transvection_mul_apply,
    transvection_mul_apply, transvection_mul_apply, transvection_mul_apply,
    transvection_mul_apply]
  by_cases hap : p = a
  · subst hap
    by_cases hbq : q = b
    · subst hbq
      simp [Matrix.transvection, hpr, hrq, hpq, hpr.symm]
    · by_cases hbr : r = b
      · subst hbr
        simp [Matrix.transvection, hpr, hrq, hpq, hpr.symm, hrq.symm]
      · simp [Matrix.transvection, Matrix.one_apply, hpr, hrq, hpq, hpr.symm, hbq, hbr]
  · by_cases har : r = a
    · subst har
      by_cases hbq : q = b
      · subst hbq
        simp [Matrix.transvection, hpr, hrq, hpq]
      · simp [Matrix.transvection, Matrix.one_apply, hpr, hrq, hpq, hbq]
    · simp [Matrix.transvection, Matrix.one_apply, hap, har]

/-- Off-diagonal elementary transvection in `H_Γ` along an edge `E i j`. -/
lemma elemSL_edge_mem_HGamma
    (hE_lt : ∀ i j, E i j → i < j) (hE_trans : ∀ i j k, E i j → E j k → E i k)
    {i j : Fin n} (hEij : E i j) (a : Fin (l j)) (b : Fin (l i)) (c : ℤ) :
    elemSL (⟨j, a⟩ : Idx l) ⟨i, b⟩ (by intro h; exact (hE_lt i j hEij).ne' (congrArg Sigma.fst h)) c ∈
      HGamma E l hE_lt hE_trans := by
  have hne : (⟨j, a⟩ : Idx l) ≠ ⟨i, b⟩ := fun h => (hE_lt i j hEij).ne' (congrArg Sigma.fst h)
  refine ⟨?_, ?_, ?_⟩
  · intro i' j' hlt a' b'
    change Matrix.transvection (⟨j, a⟩ : Idx l) ⟨i, b⟩ c ⟨j', a'⟩ ⟨i', b'⟩ = 0
    have h1 : (⟨j', a'⟩ : Idx l) ≠ ⟨i', b'⟩ := fun h => hlt.ne (congrArg Sigma.fst h)
    have h2 : ¬ ((⟨j, a⟩ : Idx l) = ⟨j', a'⟩ ∧ (⟨i, b⟩ : Idx l) = ⟨i', b'⟩) := by
      rintro ⟨hjj, hii⟩
      have hj : j = j' := congrArg Sigma.fst hjj
      have hi : i = i' := congrArg Sigma.fst hii
      subst hj; subst hi
      exact not_lt_of_gt (hE_lt i j hEij) hlt
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h1, h2, ↓reduceIte, add_zero]
  · intro i' j' hgt hnotE a' b'
    change Matrix.transvection (⟨j, a⟩ : Idx l) ⟨i, b⟩ c ⟨j', a'⟩ ⟨i', b'⟩ = 0
    have h1 : (⟨j', a'⟩ : Idx l) ≠ ⟨i', b'⟩ := fun h => hgt.ne' (congrArg Sigma.fst h)
    have h2 : ¬ ((⟨j, a⟩ : Idx l) = ⟨j', a'⟩ ∧ (⟨i, b⟩ : Idx l) = ⟨i', b'⟩) := by
      rintro ⟨hjj, hii⟩
      have hj : j = j' := congrArg Sigma.fst hjj
      have hi : i = i' := congrArg Sigma.fst hii
      subst hj; subst hi
      exact hnotE hEij
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h1, h2, ↓reduceIte, add_zero]
  · intro i'
    have h1 : (fun a' b' : Fin (l i') =>
        (elemSL (⟨j, a⟩ : Idx l) ⟨i, b⟩ hne c).1 ⟨i', a'⟩ ⟨i', b'⟩) =
        (1 : Matrix (Fin (l i')) (Fin (l i')) ℤ) := by
      ext a' b'
      change Matrix.transvection (⟨j, a⟩ : Idx l) ⟨i, b⟩ c ⟨i', a'⟩ ⟨i', b'⟩ =
        (1 : Matrix (Fin (l i')) (Fin (l i')) ℤ) a' b'
      have h2 : ¬ ((⟨j, a⟩ : Idx l) = ⟨i', a'⟩ ∧ (⟨i, b⟩ : Idx l) = ⟨i', b'⟩) := by
        rintro ⟨hjj, hii⟩
        have hj := congrArg Sigma.fst hjj
        have hi := congrArg Sigma.fst hii
        exact (hE_lt i j hEij).ne' (hj.trans hi.symm)
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h2, ↓reduceIte, add_zero]
      simp
    rw [h1, Matrix.det_one]

/-- Diagonal-block embedding `SL_{l k}(ℤ) →* H_Γ`. -/
def diagEmbed (hE_lt : ∀ i j, E i j → i < j) (hE_trans : ∀ i j k, E i j → E j k → E i k)
    (k : Fin n) :
    SpecialLinearGroup (Fin (l k)) ℤ →* HGamma E l hE_lt hE_trans where
  toFun B :=
    ⟨⟨fun p q =>
        if hp : p.1 = k then
          if hq : q.1 = k then B.1 (hp ▸ p.2) (hq ▸ q.2) else 0
        else if p = q then 1 else 0, by
      let M : Matrix (Idx l) (Idx l) ℤ := fun p q =>
        if hp : p.1 = k then
          if hq : q.1 = k then B.1 (hp ▸ p.2) (hq ▸ q.2) else 0
        else if p = q then 1 else 0
      let e : Idx l ≃ Fin (l k) ⊕ {p : Idx l // p.1 ≠ k} :=
        { toFun p := if hp : p.1 = k then Sum.inl (hp ▸ p.2) else Sum.inr ⟨p, hp⟩
          invFun := Sum.elim (fun a => ⟨k, a⟩) Subtype.val
          left_inv p := by
            by_cases hp : p.1 = k
            · simp only [dif_pos hp, Sum.elim_inl]
              cases p with | mk i a => dsimp at hp; subst hp; rfl
            · simp [dif_neg hp]
          right_inv x := by
            rcases x with a | ⟨p, hp⟩
            · simp
            · simp [hp] }
      have hM : M = Matrix.reindex e.symm e.symm (Matrix.fromBlocks B.1 0 0 1) := by
        ext p q
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_symm,
          Equiv.coe_fn_mk, M]
        by_cases hp : p.1 = k
        · by_cases hq : q.1 = k
          · simp [dif_pos hp, dif_pos hq]
          · simp [dif_pos hp, dif_neg hq]
        · by_cases hq : q.1 = k
          · have hpq : p ≠ q := fun h => hp (h ▸ hq)
            simp [dif_neg hp, dif_pos hq, hpq]
          · by_cases hpq : p = q
            · subst hpq; simp [dif_neg hp]
            · simp [dif_neg hp, dif_neg hq, hpq]
      change M.det = 1
      rw [hM, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, B.2]⟩,
    by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hlt a b
        change (if hp : j = k then if hq : i = k then _ else 0 else if (⟨j, a⟩ : Idx l) = ⟨i, b⟩ then 1 else 0) = 0
        split_ifs with hj hi hEq
        · exact (hlt.ne (hj.trans hi.symm)).elim
        · rfl
        · exact (hlt.ne (congrArg Sigma.fst hEq)).elim
        · rfl
      · intro i j hgt _ a b
        change (if hp : j = k then if hq : i = k then _ else 0 else if (⟨j, a⟩ : Idx l) = ⟨i, b⟩ then 1 else 0) = 0
        split_ifs with hj hi hEq
        · exact (hgt.ne' (hj.trans hi.symm)).elim
        · rfl
        · exact (hgt.ne' (congrArg Sigma.fst hEq)).elim
        · rfl
      · intro i
        by_cases hik : i = k
        · subst hik
          have h1 : (fun a b : Fin (l i) =>
              (if hp : i = i then if hq : i = i then B.1 (hp ▸ a) (hq ▸ b) else 0
               else if (⟨i, a⟩ : Idx l) = ⟨i, b⟩ then 1 else 0)) = B.1 := by
            ext a b; simp
          exact h1.symm ▸ B.2
        · have h1 : (fun a b : Fin (l i) =>
              (if hp : i = k then if hq : i = k then B.1 (hp ▸ a) (hq ▸ b) else 0
               else if (⟨i, a⟩ : Idx l) = ⟨i, b⟩ then 1 else 0)) =
              (1 : Matrix (Fin (l i)) (Fin (l i)) ℤ) := by
            ext a b
            simp [hik, Matrix.one_apply]
          change Matrix.det (fun a b : Fin (l i) => _) = 1
          rw [h1, Matrix.det_one]⟩
  map_one' := by
    ext p q
    change (if hp : p.1 = k then if hq : q.1 = k then (1 : Matrix (Fin (l k)) (Fin (l k)) ℤ) (hp ▸ p.2) (hq ▸ q.2) else 0
      else if p = q then 1 else 0) = (1 : Matrix (Idx l) (Idx l) ℤ) p q
    by_cases hp : p.1 = k
    · by_cases hq : q.1 = k
      · simp only [dif_pos hp, dif_pos hq, Matrix.one_apply]
        cases p with | mk i a => cases q with | mk j b =>
          dsimp at hp hq; subst hp; subst hq; simp
      · simp only [dif_pos hp, dif_neg hq, Matrix.one_apply]
        have hne : p ≠ q := fun h => hq (h ▸ hp)
        simp [hne]
    · simp only [dif_neg hp, Matrix.one_apply]
  map_mul' B₁ B₂ := by
    ext p q
    let M₁ : Matrix (Idx l) (Idx l) ℤ := fun p q =>
      if hp : p.1 = k then if hq : q.1 = k then B₁.1 (hp ▸ p.2) (hq ▸ q.2) else 0
      else if p = q then 1 else 0
    let M₂ : Matrix (Idx l) (Idx l) ℤ := fun p q =>
      if hp : p.1 = k then if hq : q.1 = k then B₂.1 (hp ▸ p.2) (hq ▸ q.2) else 0
      else if p = q then 1 else 0
    change (if hp : p.1 = k then if hq : q.1 = k then (B₁.1 * B₂.1) (hp ▸ p.2) (hq ▸ q.2) else 0
      else if p = q then 1 else 0) = (M₁ * M₂) p q
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    dsimp [M₁, M₂]
    by_cases hp : p.1 = k
    · rw [Finset.sum_eq_single k]
      · by_cases hq : q.1 = k
        · simp only [dif_pos hp, dif_pos hq, Matrix.mul_apply, ↓reduceDIte]
        · simp only [dif_pos hp, dif_neg hq]
          symm
          exact Finset.sum_eq_zero fun c _ => by simp
      · intro i _ hik
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [dif_pos hp, dif_neg hik]
      · intro h; exact (h (Finset.mem_univ k)).elim
    · rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.2]
        · simp only [dif_neg hp, ↓reduceIte, one_mul]
        · intro c _ hcp
          have hne : p ≠ ⟨p.1, c⟩ := fun h => hcp (by cases p; simp_all)
          simp [dif_neg hp, hne]
        · intro h; exact (h (Finset.mem_univ p.2)).elim
      · intro i _ hip
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : p ≠ ⟨i, c⟩ := fun h => hip (congrArg Sigma.fst h).symm
        simp [dif_neg hp, hne]
      · intro h; exact (h (Finset.mem_univ p.1)).elim

/-- Diagonal-block projection `H_Γ →* SL_{l k}(ℤ)`. -/
def diagProj (hE_lt : ∀ i j, E i j → i < j) (hE_trans : ∀ i j k, E i j → E j k → E i k)
    (k : Fin n) :
    HGamma E l hE_lt hE_trans →* SpecialLinearGroup (Fin (l k)) ℤ where
  toFun A := ⟨fun a b => A.1.1 ⟨k, a⟩ ⟨k, b⟩, A.2.2.2 k⟩
  map_one' := by
    ext a b
    change (1 : Matrix (Idx l) (Idx l) ℤ) ⟨k, a⟩ ⟨k, b⟩ = (1 : Matrix (Fin (l k)) (Fin (l k)) ℤ) a b
    simp [Matrix.one_apply]
  map_mul' A B := by
    ext a b
    let Ak : Matrix (Fin (l k)) (Fin (l k)) ℤ := fun a b => A.1.1 ⟨k, a⟩ ⟨k, b⟩
    let Bk : Matrix (Fin (l k)) (Fin (l k)) ℤ := fun a b => B.1.1 ⟨k, a⟩ ⟨k, b⟩
    change (A.1.1 * B.1.1) ⟨k, a⟩ ⟨k, b⟩ = (Ak * Bk) a b
    rw [mul_block_eq_sum, Matrix.mul_apply, Finset.sum_eq_single k]
    · intro i _ hik
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · rw [B.2.1 k i hlt, mul_zero]
      · rw [A.2.1 i k hgt, zero_mul]
    · intro h; exact (h (Finset.mem_univ k)).elim

lemma diagProj_comp_diagEmbed_self
    (hE_lt : ∀ i j, E i j → i < j) (hE_trans : ∀ i j k, E i j → E j k → E i k)
    (k : Fin n) (B : SpecialLinearGroup (Fin (l k)) ℤ) :
    diagProj hE_lt hE_trans k (diagEmbed hE_lt hE_trans k B) = B := by
  ext a b
  change (if hp : k = k then if hq : k = k then B.1 (hp ▸ a) (hq ▸ b) else 0
    else if (⟨k, a⟩ : Idx l) = ⟨k, b⟩ then 1 else 0) = B.1 a b
  simp

lemma diagProj_comp_diagEmbed_ne
    (hE_lt : ∀ i j, E i j → i < j) (hE_trans : ∀ i j k, E i j → E j k → E i k)
    {k j : Fin n} (hkj : k ≠ j) (B : SpecialLinearGroup (Fin (l k)) ℤ) :
    diagProj hE_lt hE_trans j (diagEmbed hE_lt hE_trans k B) = 1 := by
  ext a b
  change (if hp : j = k then if hq : j = k then B.1 (hp ▸ a) (hq ▸ b) else 0
    else if (⟨j, a⟩ : Idx l) = ⟨j, b⟩ then 1 else 0) = (1 : Matrix (Fin (l j)) (Fin (l j)) ℤ) a b
  simp [hkj.symm, Matrix.one_apply]
def isUnipotent (A : SpecialLinearGroup (Idx l) ℤ) : Prop :=
  ∀ i : Fin n, ∀ a b : Fin (l i), A.1 ⟨i, a⟩ ⟨i, b⟩ = if a = b then 1 else 0

/-- Step 1: For any finite-index subgroup `L ≤ H_Γ` and any homomorphism
`φ : L →* Multiplicative ℤ`, `φ` vanishes on every unipotent element `g ∈ L`. -/
lemma hom_vanishes_on_unipotent
    (hE_lt : ∀ i j, E i j → i < j) (hE_trans : ∀ i j k, E i j → E j k → E i k)
    (hl : ∀ i, 2 ≤ l i)
    (L : Subgroup (HGamma E l hE_lt hE_trans)) [L.FiniteIndex]
    (φ : L →* Multiplicative ℤ) :
    ∀ g : L, isUnipotent g.1.1 → φ g = 1 := by
  let K : Subgroup (HGamma E l hE_lt hE_trans) := L.normalCore
  have hK_fin : K.FiniteIndex := L.finiteIndex_normalCore
  let d : ℕ := K.index
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := K))
  let ψ : K →* Multiplicative ℤ := φ.comp (Subgroup.inclusion (Subgroup.normalCore_le L))
  have hedge_ker : ∀ (i j : Fin n) (hEij : E i j) (a : Fin (l j)) (b : Fin (l i)),
      ∃ hmem : (⟨elemSL (⟨j, a⟩ : Idx l) ⟨i, b⟩
          (fun h => (hE_lt i j hEij).ne' (congrArg Sigma.fst h)) ((d : ℤ) ^ 2),
          elemSL_edge_mem_HGamma hE_lt hE_trans hEij a b _⟩ : HGamma E l hE_lt hE_trans) ∈ K,
        ψ ⟨_, hmem⟩ = 1 := by
    intro i j hEij a b
    have hlj : 2 ≤ l j := hl j
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (l j), a' ≠ a := by
      by_cases h0 : a = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by subst h0; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    have hne_aa' : (⟨j, a⟩ : Idx l) ≠ ⟨j, a'⟩ := by
      intro h; have heq : a = a' := by cases h; rfl
      exact ha' heq.symm
    have hne_a'b : (⟨j, a'⟩ : Idx l) ≠ ⟨i, b⟩ :=
      fun h => (hE_lt i j hEij).ne' (congrArg Sigma.fst h)
    have hne_ab : (⟨j, a⟩ : Idx l) ≠ ⟨i, b⟩ :=
      fun h => (hE_lt i j hEij).ne' (congrArg Sigma.fst h)
    let D1 : HGamma E l hE_lt hE_trans :=
      diagEmbed hE_lt hE_trans j (elemSL a a' ha'.symm 1)
    let U1 : HGamma E l hE_lt hE_trans :=
      ⟨elemSL (⟨j, a'⟩ : Idx l) ⟨i, b⟩ hne_a'b 1,
        elemSL_edge_mem_HGamma hE_lt hE_trans hEij a' b 1⟩
    have hDd : D1 ^ d ∈ K := Subgroup.pow_index_mem K D1
    have hUd : U1 ^ d ∈ K := Subgroup.pow_index_mem K U1
    have hD_val : (D1 ^ d).1 = elemSL (⟨j, a⟩ : Idx l) ⟨j, a'⟩ hne_aa' (d : ℤ) := by
      have h1 : D1.1 = elemSL (⟨j, a⟩ : Idx l) ⟨j, a'⟩ hne_aa' 1 := by
        ext p q
        cases p with | mk ip ap => cases q with | mk iq aq =>
        change (if hp : ip = j then if hq : iq = j then
            Matrix.transvection a a' 1 (hp ▸ ap) (hq ▸ aq) else 0
          else if (⟨ip, ap⟩ : Idx l) = ⟨iq, aq⟩ then 1 else 0) =
          Matrix.transvection (⟨j, a⟩ : Idx l) ⟨j, a'⟩ 1 ⟨ip, ap⟩ ⟨iq, aq⟩
        by_cases hp : ip = j
        · subst hp
          by_cases hq : iq = ip
          · subst hq
            simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply]
          · have h1 : (⟨ip, ap⟩ : Idx l) ≠ ⟨iq, aq⟩ := fun h => hq (congrArg Sigma.fst h).symm
            have h2 : ¬ ((⟨ip, a⟩ : Idx l) = ⟨ip, ap⟩ ∧ (⟨ip, a'⟩ : Idx l) = ⟨iq, aq⟩) := by
              rintro ⟨_, h⟩; exact hq (congrArg Sigma.fst h).symm
            simp only [dif_neg hq, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h1, h2, ↓reduceIte, ↓reduceDIte, add_zero]
        · have h2 : ¬ ((⟨j, a⟩ : Idx l) = ⟨ip, ap⟩ ∧ (⟨j, a'⟩ : Idx l) = ⟨iq, aq⟩) := by
            rintro ⟨h, _⟩; exact hp (congrArg Sigma.fst h).symm
          simp only [dif_neg hp, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h2, ↓reduceIte, add_zero]
      have hpow : (D1 ^ d).1 = D1.1 ^ d := rfl
      rw [hpow, h1, elemSL_pow, mul_one]
    have hU_val : (U1 ^ d).1 = elemSL (⟨j, a'⟩ : Idx l) ⟨i, b⟩ hne_a'b (d : ℤ) := by
      have hpow : (U1 ^ d).1 = U1.1 ^ d := rfl
      rw [hpow]
      change (elemSL (⟨j, a'⟩ : Idx l) ⟨i, b⟩ hne_a'b 1) ^ d = _
      rw [elemSL_pow, mul_one]
    have hcomm : (D1 ^ d) * (U1 ^ d) * (D1 ^ d)⁻¹ * (U1 ^ d)⁻¹ =
        ⟨elemSL (⟨j, a⟩ : Idx l) ⟨i, b⟩ hne_ab ((d : ℤ) ^ 2),
          elemSL_edge_mem_HGamma hE_lt hE_trans hEij a b _⟩ := by
      apply Subtype.ext
      change (D1 ^ d).1 * (U1 ^ d).1 * (D1 ^ d).1⁻¹ * (U1 ^ d).1⁻¹ = _
      rw [hD_val, hU_val, elemSL_commutator _ _ _ hne_aa' hne_a'b hne_ab, sq]
    have hmem : (⟨elemSL (⟨j, a⟩ : Idx l) ⟨i, b⟩ hne_ab ((d : ℤ) ^ 2),
        elemSL_edge_mem_HGamma hE_lt hE_trans hEij a b _⟩ : HGamma E l hE_lt hE_trans) ∈ K := by
      rw [← hcomm]
      exact K.mul_mem (K.mul_mem (K.mul_mem hDd hUd) (K.inv_mem hDd)) (K.inv_mem hUd)
    refine ⟨hmem, ?_⟩
    have heqK : (⟨_, hmem⟩ : K) =
        ⟨D1 ^ d, hDd⟩ * ⟨U1 ^ d, hUd⟩ * (⟨D1 ^ d, hDd⟩)⁻¹ * (⟨U1 ^ d, hUd⟩)⁻¹ := by
      apply Subtype.ext; exact hcomm.symm
    rw [heqK, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (ψ ⟨D1 ^ d, hDd⟩) (ψ ⟨U1 ^ d, hUd⟩), mul_assoc, mul_assoc,
      mul_inv_cancel_left, mul_inv_cancel]
  have hind : ∀ t : ℕ, ∀ h : K, isUnipotent h.1.1 →
      (∀ i j : Fin n, i < j → j.1 - i.1 < n - t →
        ∀ a b, h.1.1.1 ⟨j, a⟩ ⟨i, b⟩ = 0) →
      ψ h = 1 := by
    intro t
    induction t with
    | zero =>
      intro h huni hzero
      have h1 : h = 1 := by
        apply Subtype.ext; apply Subtype.ext; ext ⟨j, a⟩ ⟨i, b⟩
        change h.1.1.1 ⟨j, a⟩ ⟨i, b⟩ = (1 : Matrix (Idx l) (Idx l) ℤ) ⟨j, a⟩ ⟨i, b⟩
        by_cases hji : j = i
        · subst hji
          rw [huni j a b]
          simp [Matrix.one_apply]
        · rcases lt_or_gt_of_ne hji with hlt | hgt
          · rw [h.1.2.1 i j hlt a b]
            simp [hji]
          · have hdiff : j.1 - i.1 < n - 0 := by omega
            rw [hzero i j hgt hdiff a b]
            simp [hji]
      rw [h1, map_one]
    | succ t ih =>
      intro h huni hzero
      by_cases ht : n ≤ t
      · exact ih h huni (fun i j hij hlt => hzero i j hij (by omega))
      · classical
        let r : ℕ := n - (t + 1)
        have hr_eq : n - t = r + 1 := by omega
        let pairs := (Finset.univ : Finset (Idx l × Idx l)).filter
          (fun pq => pq.2.1 < pq.1.1 ∧ pq.1.1.1 - pq.2.1.1 = r ∧ E pq.2.1 pq.1.1)
        have hmul_r : ∀ (A B : HGamma E l hE_lt hE_trans),
            isUnipotent A.1 → isUnipotent B.1 →
            (∀ i j : Fin n, i < j → j.1 - i.1 < r → ∀ a b, A.1.1 ⟨j, a⟩ ⟨i, b⟩ = 0) →
            (∀ i j : Fin n, i < j → j.1 - i.1 < r → ∀ a b, B.1.1 ⟨j, a⟩ ⟨i, b⟩ = 0) →
            isUnipotent (A * B).1 ∧
            (∀ i j : Fin n, i < j → j.1 - i.1 < r → ∀ a b, (A * B).1.1 ⟨j, a⟩ ⟨i, b⟩ = 0) ∧
            (∀ i j : Fin n, i < j → j.1 - i.1 = r → ∀ a b,
              (A * B).1.1 ⟨j, a⟩ ⟨i, b⟩ = A.1.1 ⟨j, a⟩ ⟨i, b⟩ + B.1.1 ⟨j, a⟩ ⟨i, b⟩) := by
          intro A B hAu hBu hAz hBz
          refine ⟨?_, ?_, ?_⟩
          · intro i a b
            change (A.1.1 * B.1.1) ⟨i, a⟩ ⟨i, b⟩ = _
            rw [mul_block_eq_sum, Finset.sum_eq_single i]
            · simp_rw [hAu i, hBu i]
              simp
            · intro k _ hki
              refine Finset.sum_eq_zero fun c _ => ?_
              rcases lt_or_gt_of_ne hki with hlt | hgt
              · rw [B.2.1 i k hlt, mul_zero]
              · rw [A.2.1 k i hgt, zero_mul]
            · intro hm; exact (hm (Finset.mem_univ i)).elim
          · intro i j hij hlt a b
            change (A.1.1 * B.1.1) ⟨j, a⟩ ⟨i, b⟩ = 0
            rw [mul_block_eq_sum]
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
            by_cases hki : k < i
            · rw [B.2.1 i k hki, mul_zero]
            · by_cases hjk : j < k
              · rw [A.2.1 k j hjk, zero_mul]
              · by_cases hkeq_i : k = i
                · subst hkeq_i
                  rw [hAz k j hij hlt, zero_mul]
                · by_cases hkeq_j : k = j
                  · subst hkeq_j
                    rw [hBz i k hij hlt, mul_zero]
                  · have hik : i < k := lt_of_le_of_ne (not_lt.mp hki) (Ne.symm hkeq_i)
                    have hkj : k < j := lt_of_le_of_ne (not_lt.mp hjk) hkeq_j
                    rw [hBz i k hik (by omega), mul_zero]
          · intro i j hij hdist a b
            change (A.1.1 * B.1.1) ⟨j, a⟩ ⟨i, b⟩ = _
            rw [mul_block_eq_sum]
            have hsum_two : ∀ k : Fin n, k ≠ i → k ≠ j →
                ∑ c : Fin (l k), A.1.1 ⟨j, a⟩ ⟨k, c⟩ * B.1.1 ⟨k, c⟩ ⟨i, b⟩ = 0 := by
              intro k hki hkj
              refine Finset.sum_eq_zero fun c _ => ?_
              by_cases hlt1 : k < i
              · rw [B.2.1 i k hlt1, mul_zero]
              · by_cases hlt2 : j < k
                · rw [A.2.1 k j hlt2, zero_mul]
                · have hik : i < k := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm hki)
                  rw [hBz i k hik (by omega), mul_zero]
            have hsplit : ∑ k : Fin n, ∑ c : Fin (l k), A.1.1 ⟨j, a⟩ ⟨k, c⟩ * B.1.1 ⟨k, c⟩ ⟨i, b⟩ =
                (∑ c : Fin (l i), A.1.1 ⟨j, a⟩ ⟨i, c⟩ * B.1.1 ⟨i, c⟩ ⟨i, b⟩) +
                (∑ c : Fin (l j), A.1.1 ⟨j, a⟩ ⟨j, c⟩ * B.1.1 ⟨j, c⟩ ⟨i, b⟩) := by
              rw [← Finset.sum_subset (s₁ := ({i, j} : Finset (Fin n))) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hij.ne]
              · intro k _ hk
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                exact hsum_two k hk.1 hk.2
            rw [hsplit]
            have h1 : ∑ c : Fin (l i), A.1.1 ⟨j, a⟩ ⟨i, c⟩ * B.1.1 ⟨i, c⟩ ⟨i, b⟩ = A.1.1 ⟨j, a⟩ ⟨i, b⟩ := by
              simp_rw [hBu i]; simp
            have h2 : ∑ c : Fin (l j), A.1.1 ⟨j, a⟩ ⟨j, c⟩ * B.1.1 ⟨j, c⟩ ⟨i, b⟩ = B.1.1 ⟨j, a⟩ ⟨i, b⟩ := by
              simp_rw [hAu j]; simp
            rw [h1, h2]
        have hpow_r : ∀ k : ℕ,
            isUnipotent ((h ^ k).1.1) ∧
            (∀ i j : Fin n, i < j → j.1 - i.1 < r → ∀ a b, (h ^ k).1.1.1 ⟨j, a⟩ ⟨i, b⟩ = 0) ∧
            (∀ i j : Fin n, i < j → j.1 - i.1 = r → ∀ a b,
              (h ^ k).1.1.1 ⟨j, a⟩ ⟨i, b⟩ = (k : ℤ) * h.1.1.1 ⟨j, a⟩ ⟨i, b⟩) := by
          intro k
          induction k with
          | zero =>
            refine ⟨?_, ?_, ?_⟩
            · intro i a b; change (1 : Matrix (Idx l) (Idx l) ℤ) ⟨i, a⟩ ⟨i, b⟩ = _; simp [Matrix.one_apply]
            · intro i j hij _ a b; change (1 : Matrix (Idx l) (Idx l) ℤ) ⟨j, a⟩ ⟨i, b⟩ = 0
              simp [hij.ne']
            · intro i j hij _ a b; change (1 : Matrix (Idx l) (Idx l) ℤ) ⟨j, a⟩ ⟨i, b⟩ = _
              simp [hij.ne']
          | succ k ihk =>
            have hstep' := hmul_r (h ^ k).1 h.1 ihk.1 huni ihk.2.1 hzero
            refine ⟨hstep'.1, hstep'.2.1, fun i j hij hdist a b => ?_⟩
            rw [show ((h ^ (k + 1)).1 : HGamma E l hE_lt hE_trans) = (h ^ k).1 * h.1 from rfl,
              hstep'.2.2 i j hij hdist a b, ihk.2.2 i j hij hdist a b]
            push_cast; ring
        have hstep : ∀ S : Finset (Idx l × Idx l), S ⊆ pairs →
            ∃ u : K, ψ u = ψ (h ^ (d ^ 2)) ∧ isUnipotent u.1.1 ∧
              (∀ i j : Fin n, i < j → j.1 - i.1 < r → ∀ a b, u.1.1.1 ⟨j, a⟩ ⟨i, b⟩ = 0) ∧
              (∀ i j : Fin n, i < j → j.1 - i.1 = r → ∀ a b,
                u.1.1.1 ⟨j, a⟩ ⟨i, b⟩ =
                  if (⟨j, a⟩, ⟨i, b⟩) ∈ S then 0 else (d : ℤ) ^ 2 * h.1.1.1 ⟨j, a⟩ ⟨i, b⟩) := by
          intro S hS
          induction S using Finset.induction_on with
          | empty =>
            have hp := hpow_r (d ^ 2)
            refine ⟨h ^ (d ^ 2), rfl, hp.1, hp.2.1, fun i j hij hdist a b => ?_⟩
            simpa [Nat.cast_pow] using hp.2.2 i j hij hdist a b
          | @insert pq S hpq ihS =>
            obtain ⟨u, hψu, hu_uni, hu_lt, hu_eq⟩ := ihS (Finset.Subset.trans (Finset.subset_insert pq S) hS)
            have hpq_mem : pq ∈ pairs := hS (Finset.mem_insert_self pq S)
            simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpq_mem
            rcases pq with ⟨⟨j₀, a₀⟩, ⟨i₀, b₀⟩⟩
            dsimp at hpq_mem
            obtain ⟨hij₀, hdist₀, hE₀⟩ := hpq_mem
            obtain ⟨hmem_e, hψ_e⟩ := hedge_ker i₀ j₀ hE₀ a₀ b₀
            let c : ℤ := -h.1.1.1 ⟨j₀, a₀⟩ ⟨i₀, b₀⟩
            let eK : K := ⟨_, hmem_e⟩ ^ c
            have hψ_eK : ψ eK = 1 := by simp [eK, map_zpow, hψ_e]
            have hne₀ : (⟨j₀, a₀⟩ : Idx l) ≠ ⟨i₀, b₀⟩ :=
              fun hEq => hij₀.ne' (congrArg Sigma.fst hEq)
            have heK_val : eK.1.1 = elemSL (⟨j₀, a₀⟩ : Idx l) ⟨i₀, b₀⟩ hne₀ (c * (d : ℤ) ^ 2) := by
              change (elemSL (⟨j₀, a₀⟩ : Idx l) ⟨i₀, b₀⟩ hne₀ ((d : ℤ) ^ 2)) ^ c = _
              exact elemSL_zpow _ _ hne₀ _ c
            have heK_uni : isUnipotent eK.1.1 := by
              intro i a b
              rw [heK_val]
              change Matrix.transvection (⟨j₀, a₀⟩ : Idx l) ⟨i₀, b₀⟩ _ ⟨i, a⟩ ⟨i, b⟩ = _
              have h2 : ¬ ((⟨j₀, a₀⟩ : Idx l) = ⟨i, a⟩ ∧ (⟨i₀, b₀⟩ : Idx l) = ⟨i, b⟩) := by
                rintro ⟨h1, h2⟩
                exact hij₀.ne' ((congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm)
              simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h2, ↓reduceIte, add_zero]
              simp
            have heK_lt : ∀ i j : Fin n, i < j → j.1 - i.1 < r → ∀ a b, eK.1.1.1 ⟨j, a⟩ ⟨i, b⟩ = 0 := by
              intro i j hij hlt a b
              rw [heK_val]
              change Matrix.transvection (⟨j₀, a₀⟩ : Idx l) ⟨i₀, b₀⟩ _ ⟨j, a⟩ ⟨i, b⟩ = 0
              have h1 : (⟨j, a⟩ : Idx l) ≠ ⟨i, b⟩ := fun h => hij.ne' (congrArg Sigma.fst h)
              have h2 : ¬ ((⟨j₀, a₀⟩ : Idx l) = ⟨j, a⟩ ∧ (⟨i₀, b₀⟩ : Idx l) = ⟨i, b⟩) := by
                rintro ⟨h1', h2'⟩
                have hj : j₀ = j := congrArg Sigma.fst h1'
                have hi : i₀ = i := congrArg Sigma.fst h2'
                subst hj; subst hi; omega
              simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, h1, h2, ↓reduceIte, add_zero]
            have hmul_step := hmul_r u.1 eK.1 hu_uni heK_uni hu_lt heK_lt
            refine ⟨u * eK, ?_, hmul_step.1, hmul_step.2.1, fun i j hij hdist a b => ?_⟩
            · rw [map_mul, hψu, hψ_eK, mul_one]
            · rw [show ((u * eK).1 : HGamma E l hE_lt hE_trans) = u.1 * eK.1 from rfl,
                hmul_step.2.2 i j hij hdist a b, hu_eq i j hij hdist a b, heK_val]
              change _ + Matrix.transvection (⟨j₀, a₀⟩ : Idx l) ⟨i₀, b₀⟩ (c * (d : ℤ) ^ 2) ⟨j, a⟩ ⟨i, b⟩ = _
              have hne_ji : (⟨j, a⟩ : Idx l) ≠ ⟨i, b⟩ := fun h => hij.ne' (congrArg Sigma.fst h)
              by_cases hmatch : (⟨j₀, a₀⟩ : Idx l) = ⟨j, a⟩ ∧ (⟨i₀, b₀⟩ : Idx l) = ⟨i, b⟩
              · rcases hmatch with ⟨h1', h2'⟩
                have hpair_eq : ((⟨j, a⟩ : Idx l), (⟨i, b⟩ : Idx l)) = (⟨j₀, a₀⟩, ⟨i₀, b₀⟩) :=
                  Prod.ext h1'.symm h2'.symm
                rw [if_neg (by rw [hpair_eq]; exact hpq), if_pos (by rw [hpair_eq]; exact Finset.mem_insert_self _ _)]
                simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, hne_ji, ↓reduceIte,
                  Matrix.single_apply, h1', h2', and_self, zero_add]
                dsimp [c]
                rw [h1', h2']
                ring
              · have hpair_ne : ((⟨j, a⟩ : Idx l), (⟨i, b⟩ : Idx l)) ≠ (⟨j₀, a₀⟩, ⟨i₀, b₀⟩) := by
                  intro hEq
                  exact hmatch ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
                simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, hne_ji, ↓reduceIte,
                  Matrix.single_apply, hmatch, ↓reduceIte, add_zero, Finset.mem_insert, hpair_ne, false_or]
        obtain ⟨u, hψu, hu_uni, hu_lt, hu_eq⟩ := hstep pairs Finset.Subset.rfl
        have hu_zero : ∀ i j : Fin n, i < j → j.1 - i.1 < n - t → ∀ a b, u.1.1.1 ⟨j, a⟩ ⟨i, b⟩ = 0 := by
          intro i j hij hlt a b
          rw [hr_eq] at hlt
          by_cases hdist : j.1 - i.1 < r
          · exact hu_lt i j hij hdist a b
          · have heq_r : j.1 - i.1 = r := by omega
            rw [hu_eq i j hij heq_r a b]
            by_cases hEij : E i j
            · rw [if_pos]
              simp [pairs, hij, heq_r, hEij]
            · rw [if_neg]
              · rw [h.1.2.2.1 i j hij hEij a b, mul_zero]
              · simp [pairs, hEij]
        have hψu1 : ψ u = 1 := ih u hu_uni hu_zero
        have hpow1 : (ψ h) ^ (d ^ 2) = 1 := by
          rw [← map_pow, ← hψu, hψu1]
        have hadd : (d ^ 2 : ℕ) • Multiplicative.toAdd (ψ h) = 0 := by
          have := congrArg Multiplicative.toAdd hpow1
          simpa using this
        have hzero_add : Multiplicative.toAdd (ψ h) = 0 := by
          rw [nsmul_eq_mul] at hadd
          have hd2 : ((d ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
          exact (mul_eq_zero.mp hadd).resolve_left hd2
        exact Multiplicative.toAdd.injective (by simpa using hzero_add)
  intro g hg
  have hgd_mem : g.1 ^ d ∈ K := Subgroup.pow_index_mem K g.1
  have hgd_uni : isUnipotent (g.1 ^ d).1 := by
    have hpow : ∀ k : ℕ, isUnipotent (g.1 ^ k).1 := by
      intro k
      induction k with
      | zero =>
        intro i a b; change (1 : Matrix (Idx l) (Idx l) ℤ) ⟨i, a⟩ ⟨i, b⟩ = _; simp [Matrix.one_apply]
      | succ k ihk =>
        intro i a b
        change ((g.1 ^ k).1.1 * g.1.1.1) ⟨i, a⟩ ⟨i, b⟩ = _
        rw [mul_block_eq_sum, Finset.sum_eq_single i]
        · simp_rw [ihk i, hg i]; simp
        · intro m _ hmi
          refine Finset.sum_eq_zero fun c _ => ?_
          rcases lt_or_gt_of_ne hmi with hlt | hgt
          · rw [g.1.2.1 i m hlt, mul_zero]
          · rw [(g.1 ^ k).2.1 m i hgt, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
    exact hpow d
  have hψ1 : ψ ⟨g.1 ^ d, hgd_mem⟩ = 1 :=
    hind n ⟨g.1 ^ d, hgd_mem⟩ hgd_uni (fun _ _ _ hlt => by omega)
  have hφ_pow : (φ g) ^ d = 1 := by
    rw [← map_pow]
    exact hψ1
  have hadd : d • Multiplicative.toAdd (φ g) = 0 := by
    have := congrArg Multiplicative.toAdd hφ_pow
    simpa using this
  have hzero_add : Multiplicative.toAdd (φ g) = 0 := by
    rw [nsmul_eq_mul] at hadd
    have hdZ : (d : ℤ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hadd).resolve_left hdZ
  exact Multiplicative.toAdd.injective (by simpa using hzero_add)

end BlockGroup


/-! ### Section 2: Triviality of homomorphisms `L →* ℤ` for finite-index `L ≤ SL_m(ℤ)` (`m ≥ 3`) -/

section SLHomTrivial

lemma mul_transvection_apply {α : Type*} [DecidableEq α] [Fintype α]
    (M : Matrix α α ℤ) (p q : α) (c : ℤ) (a b : α) :
    (M * Matrix.transvection p q c) a b = M a b + if q = b then M a p * c else 0 := by
  rw [Matrix.mul_apply]
  have hsum : ∀ x : α, M a x * Matrix.transvection p q c x b =
      (if x = b then M a x else 0) + (if p = x ∧ q = b then M a x * c else 0) := by
    intro x
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> ring
  simp_rw [hsum, Finset.sum_add_distrib]
  have h1 : ∑ x : α, (if x = b then M a x else 0) = M a b := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hxb; simp [hxb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  have h2 : ∑ x : α, (if p = x ∧ q = b then M a x * c else 0) = if q = b then M a p * c else 0 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro x _ hxp; simp [Ne.symm hxp]
    · intro h; exact (h (Finset.mem_univ p)).elim
  rw [h1, h2]


/-- Principal congruence subgroup `Γ(m, q) = ker(SL_m(ℤ) → SL_m(ZMod q))`. -/
def Gamma (m q : ℕ) : Subgroup (SpecialLinearGroup (Fin m) ℤ) :=
  MonoidHom.ker (SpecialLinearGroup.map (Int.castRingHom (ZMod q)))

lemma mem_Gamma_iff {m q : ℕ} {A : SpecialLinearGroup (Fin m) ℤ} :
    A ∈ Gamma m q ↔ ∀ i j : Fin m, (q : ℤ) ∣ (A.1 i j - if i = j then 1 else 0) := by
  simp only [Gamma, MonoidHom.mem_ker, SpecialLinearGroup.ext_iff, SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
    SpecialLinearGroup.coe_one, Matrix.one_apply]
  constructor
  · intro h i j
    have hij := h i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hij]
    split_ifs <;> simp
  · intro h i j
    have hij := h i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub] at hij
    have hsub := sub_eq_zero.mp hij
    simpa [apply_ite] using hsub

instance Gamma_normal (m q : ℕ) : (Gamma m q).Normal := MonoidHom.normal_ker _

lemma Gamma_finiteIndex (m q : ℕ) [NeZero q] : (Gamma m q).FiniteIndex := by
  have : Finite (SpecialLinearGroup (Fin m) (ZMod q)) := inferInstance
  exact Subgroup.finiteIndex_ker (SpecialLinearGroup.map (Int.castRingHom (ZMod q)))

lemma exists_third_index {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ {i, j} := by
    intro x _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hxi : x = i
    · exact Or.inl hxi
    · exact Or.inr (h x hxi)
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have h2 : ({i, j} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
  omega

/-- Embed `SL_2(ℤ)` into `SL_m(ℤ)` at coordinates `(i, j)` (`i ≠ j`). -/
def embedPair (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    SpecialLinearGroup (Fin 2) ℤ →* SpecialLinearGroup (Fin m) ℤ where
  toFun B :=
    ⟨fun r s =>
      if r = i then if s = i then B.1 0 0 else if s = j then B.1 0 1 else 0
      else if r = j then if s = i then B.1 1 0 else if s = j then B.1 1 1 else 0
      else if r = s then 1 else 0, by
      let M : Matrix (Fin m) (Fin m) ℤ := fun r s =>
        if r = i then if s = i then B.1 0 0 else if s = j then B.1 0 1 else 0
        else if r = j then if s = i then B.1 1 0 else if s = j then B.1 1 1 else 0
        else if r = s then 1 else 0
      let e : Fin m ≃ Fin 2 ⊕ {r : Fin m // r ≠ i ∧ r ≠ j} :=
        { toFun r :=
            if hr : r = i then Sum.inl 0
            else if hrj : r = j then Sum.inl 1
            else Sum.inr ⟨r, hr, hrj⟩
          invFun := Sum.elim (fun a => if a = 0 then i else j) Subtype.val
          left_inv r := by
            by_cases hri : r = i
            · simp [hri]
            · by_cases hrj : r = j
              · subst hrj; simp [hri]
              · simp [hri, hrj]
          right_inv x := by
            rcases x with a | ⟨r, hri, hrj⟩
            · fin_cases a
              · simp
              · simp [hij.symm]
            · simp [hri, hrj] }
      have hM : M = Matrix.reindex e.symm e.symm (Matrix.fromBlocks B.1 0 0 1) := by
        ext r s
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_symm,
          Equiv.coe_fn_mk, M]
        by_cases hri : r = i
        · subst hri
          by_cases hsi : s = r
          · subst hsi; simp
          · by_cases hsj : s = j
            · subst hsj; simp [hsi]
            · simp [hsi, hsj]
        · by_cases hrj : r = j
          · subst hrj
            by_cases hsi : s = i
            · subst hsi; simp [hri]
            · by_cases hsj : s = r
              · subst hsj; simp [hri]
              · simp [hri, hsi, hsj]
          · by_cases hsi : s = i
            · subst hsi; simp [hri, hrj]
            · by_cases hsj : s = j
              · subst hsj; simp [hri, hrj, hsi]
              · by_cases hrs : r = s
                · subst hrs; simp [hri, hrj]
                · simp [hri, hrj, hsi, hsj, hrs]
      change M.det = 1
      rw [hM, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, B.2]⟩
  map_one' := by
    ext r s
    change (if r = i then if s = i then (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0
      else if s = j then (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 else 0
      else if r = j then if s = i then (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0
      else if s = j then (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 else 0
      else if r = s then 1 else 0) = (1 : Matrix (Fin m) (Fin m) ℤ) r s
    by_cases hri : r = i
    · subst hri; by_cases hsi : s = r
      · subst hsi; simp
      · by_cases hsj : s = j
        · subst hsj; simp [hsi, Ne.symm hsi]
        · simp [hsi, hsj, Ne.symm hsi]
    · by_cases hrj : r = j
      · subst hrj; by_cases hsi : s = i
        · subst hsi; simp [hri]
        · by_cases hsj : s = r
          · subst hsj; simp [hri]
          · simp [hri, hsi, hsj, Ne.symm hsj]
      · simp [hri, hrj, Matrix.one_apply]
  map_mul' B₁ B₂ := by
    ext r s
    let M₁ : Matrix (Fin m) (Fin m) ℤ := fun r s =>
      if r = i then if s = i then B₁.1 0 0 else if s = j then B₁.1 0 1 else 0
      else if r = j then if s = i then B₁.1 1 0 else if s = j then B₁.1 1 1 else 0
      else if r = s then 1 else 0
    let M₂ : Matrix (Fin m) (Fin m) ℤ := fun r s =>
      if r = i then if s = i then B₂.1 0 0 else if s = j then B₂.1 0 1 else 0
      else if r = j then if s = i then B₂.1 1 0 else if s = j then B₂.1 1 1 else 0
      else if r = s then 1 else 0
    change (if r = i then if s = i then (B₁.1 * B₂.1) 0 0 else if s = j then (B₁.1 * B₂.1) 0 1 else 0
      else if r = j then if s = i then (B₁.1 * B₂.1) 1 0 else if s = j then (B₁.1 * B₂.1) 1 1 else 0
      else if r = s then 1 else 0) = (M₁ * M₂) r s
    symm
    rw [Matrix.mul_apply]
    by_cases hri : r = i
    · subst hri
      rw [← Finset.sum_subset (s₁ := ({r, j} : Finset (Fin m))) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hij]
        dsimp [M₁, M₂]
        by_cases hsi : s = r
        · subst hsi; simp [hij.symm, Matrix.mul_apply, Fin.sum_univ_two]
        · by_cases hsj : s = j
          · subst hsj; simp [hij.symm, Matrix.mul_apply, Fin.sum_univ_two]
          · simp [hij.symm, hsi, hsj]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [M₁, hx.1, hx.2]
    · by_cases hrj : r = j
      · subst hrj
        rw [← Finset.sum_subset (s₁ := ({i, r} : Finset (Fin m))) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hij]
          dsimp [M₁, M₂]
          by_cases hsi : s = i
          · subst hsi; simp [hij.symm, Matrix.mul_apply, Fin.sum_univ_two]
          · by_cases hsj : s = r
            · subst hsj; simp [hij.symm, Matrix.mul_apply, Fin.sum_univ_two]
            · simp [hij.symm, hsi, hsj]
        · intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [M₁, hri, hx.1, hx.2]
      · rw [Finset.sum_eq_single r]
        · simp [M₁, M₂, hri, hrj]
        · intro x _ hxr
          simp [M₁, hri, hrj, Ne.symm hxr]
        · intro h; exact (h (Finset.mem_univ r)).elim

lemma embedPair_apply_eq {m : ℕ} (i j : Fin m) (hij : i ≠ j) (B : SpecialLinearGroup (Fin 2) ℤ)
    (r s : Fin m) :
    ((embedPair m i j hij B : Matrix (Fin m) (Fin m) ℤ)) r s =
      if r = i then if s = i then B.1 0 0 else if s = j then B.1 0 1 else 0
      else if r = j then if s = i then B.1 1 0 else if s = j then B.1 1 1 else 0
      else if r = s then 1 else 0 := rfl

/-- The subgroup `E_m(q)` normally generated in `SL_m(ℤ)` by `elemSL i j hij q`. -/
def normalElemSubgroup (m q : ℕ) : Subgroup (SpecialLinearGroup (Fin m) ℤ) :=
  Subgroup.closure
    { x | ∃ (g : SpecialLinearGroup (Fin m) ℤ) (i j : Fin m) (hij : i ≠ j),
      x = g * elemSL i j hij (q : ℤ) * g⁻¹ }

instance normalElemSubgroup_normal (m q : ℕ) : (normalElemSubgroup m q).Normal := by
  constructor
  intro x hx h
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨g, i, j, hij, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨h * g, i, j, hij, ?_⟩
    group
  | one => simp
  | mul a b _ _ iha ihb =>
    have : h * (a * b) * h⁻¹ = (h * a * h⁻¹) * (h * b * h⁻¹) := by group
    rw [this]; exact Subgroup.mul_mem _ iha ihb
  | inv a _ iha =>
    have : h * a⁻¹ * h⁻¹ = (h * a * h⁻¹)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ iha

lemma elemSL_mul_q_mem_normalElemSubgroup {m q : ℕ} (i j : Fin m) (hij : i ≠ j) (c : ℤ) :
    elemSL i j hij (c * (q : ℤ)) ∈ normalElemSubgroup m q := by
  rw [← elemSL_zpow]
  apply Subgroup.zpow_mem
  apply Subgroup.subset_closure
  exact ⟨1, i, j, hij, by simp⟩

lemma elemSL_dvd_mem_normalElemSubgroup {m q : ℕ} (i j : Fin m) (hij : i ≠ j) {a : ℤ}
    (ha : (q : ℤ) ∣ a) :
    elemSL i j hij a ∈ normalElemSubgroup m q := by
  rcases ha with ⟨c, rfl⟩
  rw [mul_comm]
  exact elemSL_mul_q_mem_normalElemSubgroup i j hij c

/-- The subgroup generated by all elementary transvections `elemSL i j hij 1`. -/
lemma elemSL_coe {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : ℤ) :
    (elemSL i j hij c).1 = Matrix.transvection i j c := rfl

def elemSubgroup (m : ℕ) : Subgroup (SpecialLinearGroup (Fin m) ℤ) :=
  Subgroup.closure { x | ∃ (i j : Fin m) (hij : i ≠ j), x = elemSL i j hij 1 }

lemma elemSL_mem_elemSubgroup {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : ℤ) :
    elemSL i j hij c ∈ elemSubgroup m := by
  have : elemSL i j hij c = (elemSL i j hij 1) ^ c := by rw [elemSL_zpow, mul_one]
  rw [this]
  have hmem : elemSL i j hij 1 ∈ elemSubgroup m := Subgroup.subset_closure ⟨i, j, hij, rfl⟩
  exact Subgroup.zpow_mem _ hmem c

/-- Negating off-diagonal entries of a 2x2 matrix in `SL_2(ℤ)`. -/
def negOffDiag (B : SpecialLinearGroup (Fin 2) ℤ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of (fun a b => if a = b then B.1 a b else -B.1 a b), by
    rw [Matrix.det_fin_two]
    have hB := B.2
    rw [Matrix.det_fin_two] at hB
    simp only [Matrix.of_apply, ↓reduceIte, Fin.reduceEq, neg_mul, mul_neg, neg_neg]
    exact hB⟩

lemma negOffDiag_apply (B : SpecialLinearGroup (Fin 2) ℤ) (a b : Fin 2) :
    (negOffDiag B).1 a b = if a = b then B.1 a b else -B.1 a b := rfl

/-- Centrality: for `m ≥ 3`, `B ∈ Γ(2, q)`, `embedPair m i j hij B` commutes mod `N` with `E_m`. -/
lemma embedPair_commute_mod_N {m q : ℕ} (hm : 3 ≤ m)
    (i j : Fin m) (hij : i ≠ j) {B : SpecialLinearGroup (Fin 2) ℤ} (hB : B ∈ Gamma 2 q) :
    let π := QuotientGroup.mk' (normalElemSubgroup m q)
    ∀ g ∈ elemSubgroup m, π (embedPair m i j hij B) * π g = π g * π (embedPair m i j hij B) := by
  let π := QuotientGroup.mk' (normalElemSubgroup m q)
  have hB_inv : B⁻¹ ∈ Gamma 2 q := (Gamma 2 q).inv_mem hB
  rw [mem_Gamma_iff] at hB hB_inv
  have hcomm_ik : ∀ (r : Fin m) (hr : r = i ∨ r = j) (k : Fin m) (hki : k ≠ i) (hkj : k ≠ j),
      let hrk : r ≠ k := by rcases hr with rfl | rfl; exact hki.symm; exact hkj.symm
      π (embedPair m i j hij B) * π (elemSL r k hrk 1) =
        π (elemSL r k hrk 1) * π (embedPair m i j hij B) := by
    intro r hr k hki hkj hrk
    suffices hmem : embedPair m i j hij B * elemSL r k hrk 1 *
        (embedPair m i j hij B)⁻¹ * (elemSL r k hrk 1)⁻¹ ∈ normalElemSubgroup m q by
      have h1 : π (embedPair m i j hij B * elemSL r k hrk 1 *
          (embedPair m i j hij B)⁻¹ * (elemSL r k hrk 1)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      simp only [map_mul, map_inv] at h1
      calc π (embedPair m i j hij B) * π (elemSL r k hrk 1)
          = (π (embedPair m i j hij B) * π (elemSL r k hrk 1) *
              (π (embedPair m i j hij B))⁻¹ * (π (elemSL r k hrk 1))⁻¹) *
            (π (elemSL r k hrk 1) * π (embedPair m i j hij B)) := by group
        _ = π (elemSL r k hrk 1) * π (embedPair m i j hij B) := by rw [h1, one_mul]
    let c₀ : ℤ := if r = i then B.1 0 0 - 1 else B.1 0 1
    let c₁ : ℤ := if r = i then B.1 1 0 else B.1 1 1 - 1
    have hc₀ : (q : ℤ) ∣ c₀ := by
      dsimp [c₀]; split_ifs
      · simpa using hB 0 0
      · simpa using hB 0 1
    have hc₁ : (q : ℤ) ∣ c₁ := by
      dsimp [c₁]; split_ifs
      · simpa using hB 1 0
      · simpa using hB 1 1
    have heq : embedPair m i j hij B * elemSL r k hrk 1 *
        (embedPair m i j hij B)⁻¹ * (elemSL r k hrk 1)⁻¹ =
        elemSL i k hki.symm c₀ * elemSL j k hkj.symm c₁ := by
      rw [elemSL_inv]
      apply mul_right_cancel (b := elemSL r k hrk 1)
      rw [mul_assoc, mul_assoc, elemSL_mul_same, neg_add_cancel, elemSL_zero, mul_one]
      apply mul_right_cancel (b := embedPair m i j hij B)
      rw [mul_assoc, inv_mul_cancel, mul_one]
      ext a b
      simp only [SpecialLinearGroup.coe_mul, elemSL_coe, mul_assoc]
      simp only [mul_transvection_apply, transvection_mul_apply]
      simp only [embedPair_apply_eq, hki, hkj, ↓reduceIte]
      rcases hr with rfl | rfl
      · by_cases hai : a = r
        · subst hai; by_cases hbk : b = k
          · subst hbk; simp [c₀, hij.symm, hki, hkj, hki.symm, hkj.symm]
          · simp [c₀, Ne.symm hbk]
        · by_cases haj : a = j
          · subst haj; by_cases hbk : b = k
            · subst hbk; simp [c₁, hij, hij.symm, hki, hkj, hki.symm]
            · simp [c₁, hij, hij.symm, Ne.symm hbk]
          · by_cases hbk : b = k
            · subst hbk; simp [hai, haj, Ne.symm hai, Ne.symm haj]
            · simp [hai, haj, Ne.symm hai, Ne.symm haj, Ne.symm hbk]
      · by_cases hai : a = i
        · subst hai; by_cases hbk : b = k
          · subst hbk; simp [c₀, hij.symm, hki, hkj, hkj.symm]
          · simp [c₀, hij.symm, Ne.symm hbk]
        · by_cases haj : a = r
          · subst haj; by_cases hbk : b = k
            · subst hbk; simp [c₁, hij, hij.symm, hki, hkj, hkj.symm]
            · simp [c₁, hij, hij.symm, Ne.symm hbk]
          · by_cases hbk : b = k
            · subst hbk; simp [hai, haj, Ne.symm hai, Ne.symm haj]
            · simp [hai, haj, Ne.symm hai, Ne.symm haj, Ne.symm hbk]
    rw [heq]
    exact Subgroup.mul_mem _ (elemSL_dvd_mem_normalElemSubgroup i k hki.symm hc₀)
      (elemSL_dvd_mem_normalElemSubgroup j k hkj.symm hc₁)
  have hcomm_ki : ∀ (r : Fin m) (hr : r = i ∨ r = j) (k : Fin m) (hki : k ≠ i) (hkj : k ≠ j),
      let hkr : k ≠ r := by rcases hr with rfl | rfl; exact hki; exact hkj
      π (embedPair m i j hij B) * π (elemSL k r hkr 1) =
        π (elemSL k r hkr 1) * π (embedPair m i j hij B) := by
    intro r hr k hki hkj hkr
    suffices hmem : (embedPair m i j hij B) * elemSL k r hkr 1 *
        (embedPair m i j hij B)⁻¹ * (elemSL k r hkr 1)⁻¹ ∈ normalElemSubgroup m q by
      have h1 : π (embedPair m i j hij B * elemSL k r hkr 1 *
          (embedPair m i j hij B)⁻¹ * (elemSL k r hkr 1)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      simp only [map_mul, map_inv] at h1
      calc π (embedPair m i j hij B) * π (elemSL k r hkr 1)
          = (π (embedPair m i j hij B) * π (elemSL k r hkr 1) *
              (π (embedPair m i j hij B))⁻¹ * (π (elemSL k r hkr 1))⁻¹) *
            (π (elemSL k r hkr 1) * π (embedPair m i j hij B)) := by group
        _ = π (elemSL k r hkr 1) * π (embedPair m i j hij B) := by rw [h1, one_mul]
    generalize hBinv : B⁻¹ = Binv at hB_inv
    let c₀ : ℤ := if r = i then Binv.1 0 0 - 1 else Binv.1 1 0
    let c₁ : ℤ := if r = i then Binv.1 0 1 else Binv.1 1 1 - 1
    have hc₀ : (q : ℤ) ∣ c₀ := by
      dsimp [c₀]; split_ifs
      · simpa using hB_inv 0 0
      · simpa using hB_inv 1 0
    have hc₁ : (q : ℤ) ∣ c₁ := by
      dsimp [c₁]; split_ifs
      · simpa using hB_inv 0 1
      · simpa using hB_inv 1 1
    have heq : (embedPair m i j hij B) * elemSL k r hkr 1 *
        (embedPair m i j hij B)⁻¹ * (elemSL k r hkr 1)⁻¹ =
        elemSL k i hki c₀ * elemSL k j hkj c₁ := by
      rw [elemSL_inv]
      apply mul_right_cancel (b := elemSL k r hkr 1)
      rw [mul_assoc, mul_assoc, elemSL_mul_same, neg_add_cancel, elemSL_zero, mul_one]
      apply mul_left_cancel (a := (embedPair m i j hij B)⁻¹)
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, ← map_inv (embedPair m i j hij), hBinv]
      ext a b
      simp only [SpecialLinearGroup.coe_mul, elemSL_coe, ← mul_assoc]
      simp only [mul_transvection_apply, transvection_mul_apply]
      simp only [embedPair_apply_eq, hki, hkj, ↓reduceIte]
      rcases hr with rfl | rfl
      · by_cases hak : a = k
        · subst hak
          by_cases hbi : b = r
          · subst hbi; simp [c₀, hij.symm, hki, hkj, hki.symm, hkj.symm]
          · by_cases hbj : b = j
            · subst hbj; simp [c₁, hij, hij.symm, hki, hkj, hki.symm]
            · simp [hbi, hbj, Ne.symm hbi, Ne.symm hbj, hki, hkj]
        · simp [hak, Ne.symm hak]
      · by_cases hak : a = k
        · subst hak
          by_cases hbi : b = i
          · subst hbi; simp [c₀, hij.symm, hki, hkj]
          · by_cases hbj : b = r
            · subst hbj; simp [c₁, hij, hij.symm, hki, hkj, hki.symm, hkj.symm]
            · simp [hbi, hbj, Ne.symm hbi, Ne.symm hbj, hki, hkj]
        · simp [hak, Ne.symm hak]
    rw [heq]
    exact Subgroup.mul_mem _ (elemSL_dvd_mem_normalElemSubgroup k i hki hc₀)
      (elemSL_dvd_mem_normalElemSubgroup k j hkj hc₁)
  have hgen : ∀ (r s : Fin m) (hrs : r ≠ s),
      π (embedPair m i j hij B) * π (elemSL r s hrs 1) =
        π (elemSL r s hrs 1) * π (embedPair m i j hij B) := by
    intro r s hrs
    by_cases hr : r = i ∨ r = j
    · by_cases hs : s = i ∨ s = j
      · obtain ⟨k, hki, hkj⟩ := exists_third_index hm i j
        have hrk : r ≠ k := by rcases hr with rfl | rfl; exact hki.symm; exact hkj.symm
        have hks : k ≠ s := by rcases hs with rfl | rfl; exact hki; exact hkj
        have hcomm1 := hcomm_ik r hr k hki hkj
        have hcomm2 := hcomm_ki s hs k hki hkj
        have hdecomp : elemSL r s hrs 1 =
            elemSL r k hrk 1 * elemSL k s hks 1 * (elemSL r k hrk 1)⁻¹ * (elemSL k s hks 1)⁻¹ := by
          rw [elemSL_commutator r k s hrk hks hrs 1 1, mul_one]
        rw [hdecomp]
        simp only [map_mul, map_inv]
        have hcomm1_inv : π (embedPair m i j hij B) * (π (elemSL r k hrk 1))⁻¹ =
            (π (elemSL r k hrk 1))⁻¹ * π (embedPair m i j hij B) := by
          apply mul_right_cancel (b := π (elemSL r k hrk 1))
          rw [mul_assoc, inv_mul_cancel, mul_one, mul_assoc, hcomm1, ← mul_assoc,
            inv_mul_cancel, one_mul]
        have hcomm2_inv : π (embedPair m i j hij B) * (π (elemSL k s hks 1))⁻¹ =
            (π (elemSL k s hks 1))⁻¹ * π (embedPair m i j hij B) := by
          apply mul_right_cancel (b := π (elemSL k s hks 1))
          rw [mul_assoc, inv_mul_cancel, mul_one, mul_assoc, hcomm2, ← mul_assoc,
            inv_mul_cancel, one_mul]
        calc π (embedPair m i j hij B) *
              (π (elemSL r k hrk 1) * π (elemSL k s hks 1) *
                (π (elemSL r k hrk 1))⁻¹ * (π (elemSL k s hks 1))⁻¹)
            = (π (embedPair m i j hij B) * π (elemSL r k hrk 1)) * π (elemSL k s hks 1) *
                (π (elemSL r k hrk 1))⁻¹ * (π (elemSL k s hks 1))⁻¹ := by group
          _ = π (elemSL r k hrk 1) * (π (embedPair m i j hij B) * π (elemSL k s hks 1)) *
                (π (elemSL r k hrk 1))⁻¹ * (π (elemSL k s hks 1))⁻¹ := by rw [hcomm1]; group
          _ = π (elemSL r k hrk 1) * π (elemSL k s hks 1) *
                (π (embedPair m i j hij B) * (π (elemSL r k hrk 1))⁻¹) *
                (π (elemSL k s hks 1))⁻¹ := by rw [hcomm2]; group
          _ = π (elemSL r k hrk 1) * π (elemSL k s hks 1) * (π (elemSL r k hrk 1))⁻¹ *
                (π (embedPair m i j hij B) * (π (elemSL k s hks 1))⁻¹) := by rw [hcomm1_inv]; group
          _ = π (elemSL r k hrk 1) * π (elemSL k s hks 1) * (π (elemSL r k hrk 1))⁻¹ *
                (π (elemSL k s hks 1))⁻¹ * π (embedPair m i j hij B) := by rw [hcomm2_inv]; group
      · push Not at hs
        exact hcomm_ik r hr s hs.1 hs.2
    · push Not at hr
      by_cases hs : s = i ∨ s = j
      · exact hcomm_ki s hs r hr.1 hr.2
      · push Not at hs
        have hcomm_exact : embedPair m i j hij B * elemSL r s hrs 1 =
            elemSL r s hrs 1 * embedPair m i j hij B := by
          ext a b
          change ((embedPair m i j hij B).1 * Matrix.transvection r s (1 : ℤ)) a b =
            (Matrix.transvection r s (1 : ℤ) * (embedPair m i j hij B).1) a b
          rw [mul_transvection_apply, transvection_mul_apply]
          simp only [embedPair_apply_eq, hr.1, hr.2, hs.1, hs.2, ↓reduceIte]
          by_cases hsb : s = b
          · subst hsb
            by_cases hra : r = a
            · subst hra; simp [hr.1, hr.2]
            · simp [hs.1, hs.2, hra, Ne.symm hra]
          · by_cases hra : r = a
            · subst hra; simp [hr.1, hr.2, hsb]
            · simp [hra, hsb]
        rw [← map_mul, hcomm_exact, map_mul]
  dsimp only
  intro g hg
  have hg' : g ∈ Subgroup.closure ({ x | ∃ (i j : Fin m) (hij : i ≠ j), x = elemSL i j hij 1 } : Set (SpecialLinearGroup (Fin m) ℤ)) := hg
  clear hg
  induction hg' using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r, s, hrs, rfl⟩
    exact hgen r s hrs
  | one => simp
  | mul a b _ _ iha ihb =>
    calc π (embedPair m i j hij B) * π (a * b)
        = (π (embedPair m i j hij B) * π a) * π b := by rw [map_mul, ← mul_assoc]
      _ = (π a * π (embedPair m i j hij B)) * π b := by rw [iha]
      _ = π a * (π (embedPair m i j hij B) * π b) := by rw [mul_assoc]
      _ = π a * (π b * π (embedPair m i j hij B)) := by rw [ihb]
      _ = π (a * b) * π (embedPair m i j hij B) := by rw [map_mul, ← mul_assoc]
  | inv a _ iha =>
    rw [map_inv]
    apply mul_right_cancel (b := π a)
    calc π (embedPair m i j hij B) * (π a)⁻¹ * π a
        = π (embedPair m i j hij B) := by group
      _ = (π a)⁻¹ * (π a * π (embedPair m i j hij B)) := by group
      _ = (π a)⁻¹ * (π (embedPair m i j hij B) * π a) := by rw [← iha]
      _ = (π a)⁻¹ * π (embedPair m i j hij B) * π a := by group

/-- Signed transposition matrix `W a b = E_{ab}(1) * E_{ba}(-1) * E_{ab}(1)` in `SL_m(ℤ)`. -/
def signedSwap {m : ℕ} (a b : Fin m) (hab : a ≠ b) : SpecialLinearGroup (Fin m) ℤ :=
  elemSL a b hab 1 * elemSL b a hab.symm (-1) * elemSL a b hab 1

lemma signedSwap_mem {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    signedSwap a b hab ∈ elemSubgroup m :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (elemSL_mem_elemSubgroup a b hab 1)
    (elemSL_mem_elemSubgroup b a hab.symm (-1))) (elemSL_mem_elemSubgroup a b hab 1)

lemma signedSwap_apply {m : ℕ} (a b : Fin m) (hab : a ≠ b) (r s : Fin m) :
    (signedSwap a b hab).1 r s =
      if r = a then if s = b then 1 else 0
      else if r = b then if s = a then -1 else 0
      else if r = s then 1 else 0 := by
  change ((Matrix.transvection a b (1 : ℤ) * Matrix.transvection b a (-1 : ℤ)) * Matrix.transvection a b (1 : ℤ)) r s = _
  rw [mul_assoc, transvection_mul_apply, transvection_mul_apply, transvection_mul_apply]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hra : r = a
  · subst hra; by_cases hsb : s = b
    · subst hsb; simp [hab, hab.symm]
    · by_cases hsa : s = r
      · subst hsa; simp [hab, hab.symm]
      · simp [hab, hab.symm, hsb, Ne.symm hsa, Ne.symm hsb]
  · by_cases hrb : r = b
    · subst hrb; by_cases hsa : s = a
      · subst hsa; simp [hab, hab.symm]
      · by_cases hsb : s = r
        · subst hsb; simp [hab, hab.symm]
        · simp [hab, hab.symm, hsa, Ne.symm hsa, Ne.symm hsb]
    · simp [hra, hrb, Ne.symm hra, Ne.symm hrb]

lemma signedSwap_inv {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    (signedSwap a b hab)⁻¹ = signedSwap b a hab.symm := by
  apply inv_eq_of_mul_eq_one_right
  ext u v
  change ((signedSwap a b hab).1 * (signedSwap b a hab.symm).1) u v = (1 : Matrix (Fin m) (Fin m) ℤ) u v
  rw [Matrix.mul_apply]
  by_cases hua : u = a
  · subst hua; rw [Finset.sum_eq_single b]
    · simp [signedSwap_apply, Matrix.one_apply, eq_comm]
    · intro x _ hxb; simp [signedSwap_apply, hxb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · by_cases hub : u = b
    · subst hub; rw [Finset.sum_eq_single a]
      · simp [signedSwap_apply, hab, hab.symm, Matrix.one_apply, eq_comm]
      · intro x _ hxa; simp [signedSwap_apply, hab.symm, hxa]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · rw [Finset.sum_eq_single u]
      · simp [signedSwap_apply, hua, hub, Matrix.one_apply]
      · intro x _ hxu; simp [signedSwap_apply, hua, hub, Ne.symm hxu]
      · intro h; exact (h (Finset.mem_univ u)).elim

lemma signedSwap_mul_apply {m : ℕ} (a b : Fin m) (hab : a ≠ b) (M : Matrix (Fin m) (Fin m) ℤ)
    (r s : Fin m) :
    ((signedSwap a b hab).1 * M) r s =
      if r = a then M b s else if r = b then -M a s else M r s := by
  rw [Matrix.mul_apply]
  by_cases hra : r = a
  · subst hra; rw [Finset.sum_eq_single b]
    · simp [signedSwap_apply]
    · intro x _ hxb; simp [signedSwap_apply, hxb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · by_cases hrb : r = b
    · subst hrb; rw [Finset.sum_eq_single a]
      · simp [signedSwap_apply, hab.symm]
      · intro x _ hxa; simp [signedSwap_apply, hab.symm, hxa]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · rw [Finset.sum_eq_single r]
      · simp [signedSwap_apply, hra, hrb]
      · intro x _ hxr; simp [signedSwap_apply, hra, hrb, Ne.symm hxr]
      · intro h; exact (h (Finset.mem_univ r)).elim

lemma mul_signedSwap_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (a b : Fin m) (hab : a ≠ b)
    (r s : Fin m) :
    (M * (signedSwap a b hab).1) r s =
      if s = b then M r a else if s = a then -M r b else M r s := by
  rw [Matrix.mul_apply]
  by_cases hsb : s = b
  · subst hsb; rw [Finset.sum_eq_single a]
    · simp [signedSwap_apply]
    · intro x _ hxa; by_cases hxs : x = s <;> simp [signedSwap_apply, hxa, hxs, hab.symm]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · by_cases hsa : s = a
    · subst hsa; rw [Finset.sum_eq_single b]
      · simp [signedSwap_apply, hab, hab.symm]
      · intro x _ hxb; by_cases hxs : x = s <;> simp [signedSwap_apply, hxb, hxs, hab]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · rw [Finset.sum_eq_single s]
      · simp [signedSwap_apply, hsa, hsb]
      · intro x _ hxs; simp [signedSwap_apply, hsa, hsb, hxs]
      · intro h; exact (h (Finset.mem_univ s)).elim

/-- Independence of `(i, j)` for `π (embedPair m i j hij B)` when `B ∈ Γ(2, q)` and `m ≥ 3`. -/
lemma embedPair_indep_mod_N {m q : ℕ} (hm : 3 ≤ m)
    {B : SpecialLinearGroup (Fin 2) ℤ} (hB : B ∈ Gamma 2 q)
    (i₁ j₁ i₂ j₂ : Fin m) (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    let π := QuotientGroup.mk' (normalElemSubgroup m q)
    π (embedPair m i₁ j₁ h₁ B) = π (embedPair m i₂ j₂ h₂ B) := by
  let π := QuotientGroup.mk' (normalElemSubgroup m q)
  have hconj2 : ∀ (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (C : SpecialLinearGroup (Fin 2) ℤ),
      signedSwap j k hjk * embedPair m i j hij C * (signedSwap j k hjk)⁻¹ =
        embedPair m i k hik (negOffDiag C) := by
    intro i j k hij hik hjk C
    rw [signedSwap_inv]
    ext r s
    change (((signedSwap j k hjk).1 * (embedPair m i j hij C).1) * (signedSwap k j hjk.symm).1) r s =
      (embedPair m i k hik (negOffDiag C)).1 r s
    rw [mul_signedSwap_apply, signedSwap_mul_apply, signedSwap_mul_apply, signedSwap_mul_apply]
    simp only [embedPair_apply_eq, negOffDiag_apply]
    by_cases hri : r = i
    · subst hri
      by_cases hsi : s = r
      · subst hsi; simp [hij, hik]
      · by_cases hsk : s = k
        · subst hsk; simp [hij, hik, hij.symm, hik.symm, hjk.symm]
        · by_cases hsj : s = j
          · subst hsj; simp [hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
          · simp [hij, hik, hsi, hsj, hsk]
    · by_cases hrj : r = j
      · subst hrj
        by_cases hsj : s = r
        · subst hsj; simp [hri, hjk, hik.symm, hjk.symm]
        · by_cases hsk : s = k
          · subst hsk; simp [hri, hjk, hik.symm, hjk.symm]
          · simp [hri, hjk, hik.symm, hjk.symm, hsj, hsk, Ne.symm hsj, Ne.symm hsk]
      · by_cases hrk : r = k
        · subst hrk
          by_cases hsi : s = i
          · subst hsi; simp [hri, hrj, hij, hik, hij.symm]
          · by_cases hsk : s = r
            · subst hsk; simp [hri, hrj, hij.symm]
            · by_cases hsj : s = j
              · subst hsj; simp [hri, hrj, hjk, hij.symm]
              · simp [hri, hrj, hsi, hsj, hsk]
        · by_cases hsj : s = j
          · subst hsj; simp [hri, hrj, hrk]
          · by_cases hsk : s = k
            · subst hsk; simp [hri, hrj, hrk]
            · simp [hri, hrj, hrk, hsj, hsk]
  have hconj1 : ∀ (i j k : Fin m) (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
      (C : SpecialLinearGroup (Fin 2) ℤ),
      signedSwap i k hik * embedPair m i j hij C * (signedSwap i k hik)⁻¹ =
        embedPair m k j hkj (negOffDiag C) := by
    intro i j k hij hkj hik C
    rw [signedSwap_inv]
    ext r s
    change (((signedSwap i k hik).1 * (embedPair m i j hij C).1) * (signedSwap k i hik.symm).1) r s =
      (embedPair m k j hkj (negOffDiag C)).1 r s
    rw [mul_signedSwap_apply, signedSwap_mul_apply, signedSwap_mul_apply, signedSwap_mul_apply]
    simp only [embedPair_apply_eq, negOffDiag_apply]
    by_cases hrk : r = k
    · subst hrk
      by_cases hsk : s = r
      · subst hsk; simp [hik.symm]
      · by_cases hsj : s = j
        · subst hsj; simp [hij.symm, hik.symm, hkj.symm]
        · by_cases hsi : s = i
          · subst hsi; simp [hij, hik, hkj, hik.symm]
          · simp [hik.symm, hsi, hsj, hsk]
    · by_cases hri : r = i
      · subst hri
        by_cases hsi : s = r
        · subst hsi; simp [hrk, hij, hkj, hik.symm]
        · by_cases hsk : s = k
          · subst hsk; simp [hrk, hij, hkj, hik.symm]
          · simp [hrk, hij, hkj, hik.symm, hsi, hsk, Ne.symm hsi, Ne.symm hsk]
      · by_cases hrj : r = j
        · subst hrj
          by_cases hsk : s = k
          · subst hsk; simp [hri, hrk, hik.symm]
          · by_cases hsj : s = r
            · subst hsj; simp [hri, hrk]
            · by_cases hsi : s = i
              · subst hsi; simp [hri, hrk, hij, hik, hkj, hik.symm]
              · simp [hri, hrk, hsi, hsj, hsk]
        · by_cases hsi : s = i
          · subst hsi; simp [hri, hrj, hrk]
          · by_cases hsk : s = k
            · subst hsk; simp [hri, hrj, hrk]
            · simp [hri, hrj, hrk, hsi, hsk]
  have hneg : ∀ (i j : Fin m) (hij : i ≠ j) (C : SpecialLinearGroup (Fin 2) ℤ), C ∈ Gamma 2 q →
      π (embedPair m i j hij (negOffDiag C)) = π (embedPair m i j hij C) := by
    intro i j hij C hC
    obtain ⟨k, hki, hkj⟩ := exists_third_index hm i j
    have h1 := hconj2 i j k hij hki.symm hkj.symm C
    have h2 : signedSwap j k hkj.symm * embedPair m i k hki.symm (negOffDiag C) *
        (signedSwap j k hkj.symm)⁻¹ = embedPair m i j hij (negOffDiag C) := by
      -- Compute directly via W(j,k) * embedPair i k D * W(j,k)⁻¹ = embedPair i j D
      rw [signedSwap_inv]
      ext r s
      change (((signedSwap j k hkj.symm).1 * (embedPair m i k hki.symm (negOffDiag C)).1) *
        (signedSwap k j hkj).1) r s = (embedPair m i j hij (negOffDiag C)).1 r s
      rw [mul_signedSwap_apply, signedSwap_mul_apply, signedSwap_mul_apply, signedSwap_mul_apply]
      simp only [embedPair_apply_eq, negOffDiag_apply]
      by_cases hri : r = i
      · subst hri
        by_cases hsi : s = r
        · subst hsi; simp [hij, hki.symm]
        · by_cases hsj : s = j
          · subst hsj; simp [hij, hki, hij.symm, hki.symm]
          · by_cases hsk : s = k
            · subst hsk; simp [hij, hki, hkj, hij.symm, hki.symm, hkj.symm]
            · simp [hij, hki.symm, hsi, hsj, hsk]
      · by_cases hrj : r = j
        · subst hrj
          by_cases hsi : s = i
          · subst hsi; simp [hri, hki, hij, hki.symm]
          · by_cases hsj : s = r
            · subst hsj; simp [hri, hki]
            · by_cases hsk : s = k
              · subst hsk; simp [hri, hki, hkj, hkj.symm]
              · simp [hri, hsi, hsj, hsk, hki]
        · by_cases hrk : r = k
          · subst hrk
            by_cases hsk : s = r
            · subst hsk; simp [hri, hrj, hij.symm, hkj.symm]
            · by_cases hsj : s = j
              · subst hsj; simp [hri, hrj, hij.symm, hkj.symm]
              · simp [hri, hrj, hsj, hsk, hij, hkj.symm, Ne.symm hsj, Ne.symm hsk, eq_comm]
          · by_cases hsj : s = j
            · subst hsj; simp [hri, hrj, hrk]
            · by_cases hsk : s = k
              · subst hsk; simp [hri, hrj, hrk, hkj]
              · simp [hri, hrj, hrk, hsj, hsk]
    have hsq : (signedSwap j k hkj.symm * signedSwap j k hkj.symm) *
        embedPair m i j hij C * (signedSwap j k hkj.symm * signedSwap j k hkj.symm)⁻¹ =
        embedPair m i j hij (negOffDiag C) := by
      have : (signedSwap j k hkj.symm * signedSwap j k hkj.symm) *
          embedPair m i j hij C * (signedSwap j k hkj.symm * signedSwap j k hkj.symm)⁻¹ =
          signedSwap j k hkj.symm * (signedSwap j k hkj.symm * embedPair m i j hij C *
            (signedSwap j k hkj.symm)⁻¹) * (signedSwap j k hkj.symm)⁻¹ := by group
      rw [this, h1, h2]
    rw [← hsq, map_mul, map_mul, map_inv]
    have hcomm := embedPair_commute_mod_N hm i j hij hC _
      (Subgroup.mul_mem _ (signedSwap_mem j k hkj.symm) (signedSwap_mem j k hkj.symm))
    rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hswap2 : ∀ (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k),
      π (embedPair m i j hij B) = π (embedPair m i k hik B) := by
    intro i j k hij hik
    by_cases hjk : j = k
    · subst hjk; rfl
    · have h1 := hconj2 i j k hij hik hjk B
      have hcomm := embedPair_commute_mod_N hm i j hij hB _ (signedSwap_mem j k hjk)
      have h2 : π (embedPair m i k hik (negOffDiag B)) = π (embedPair m i j hij B) := by
        rw [← h1, map_mul, map_mul, map_inv, ← hcomm, mul_assoc, mul_inv_cancel, mul_one]
      rw [← h2, hneg i k hik B hB]
  have hswap1 : ∀ (i j k : Fin m) (hij : i ≠ j) (hkj : k ≠ j),
      π (embedPair m i j hij B) = π (embedPair m k j hkj B) := by
    intro i j k hij hkj
    by_cases hik : i = k
    · subst hik; rfl
    · have h1 := hconj1 i j k hij hkj hik B
      have hcomm := embedPair_commute_mod_N hm i j hij hB _ (signedSwap_mem i k hik)
      have h2 : π (embedPair m k j hkj (negOffDiag B)) = π (embedPair m i j hij B) := by
        rw [← h1, map_mul, map_mul, map_inv, ← hcomm, mul_assoc, mul_inv_cancel, mul_one]
      rw [← h2, hneg k j hkj B hB]
  by_cases h12 : i₁ ≠ j₂
  · exact (hswap2 i₁ j₁ j₂ h₁ h12).trans (hswap1 i₁ j₂ i₂ h12 h₂)
  · push Not at h12; subst h12
    by_cases h21 : j₁ ≠ i₂
    · exact (hswap1 i₁ j₁ i₂ h₁ h21.symm).trans (hswap2 i₂ j₁ i₁ h21.symm h₂)
    · push Not at h21; subst h21
      obtain ⟨k, hki, hkj⟩ := exists_third_index hm i₁ j₁
      exact ((hswap2 i₁ j₁ k h₁ hki.symm).trans (hswap1 i₁ k j₁ hki.symm hkj.symm)).trans
        (hswap2 j₁ k i₁ hkj.symm h₂)

/-- Construct a matrix in `SL_2(ℤ)` from entries `(a, b, c, d)` with `a * d - b * c = 1`. -/
def mkSL2 (a b c d : ℤ) (hdet : a * d - b * c = 1) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![a, b], ![c, d]], by
    rw [Matrix.det_fin_two]
    simpa using hdet⟩

lemma mkSL2_mem_Gamma {q : ℕ} {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (ha : (q : ℤ) ∣ a - 1) (hb : (q : ℤ) ∣ b) (hc : (q : ℤ) ∣ c) (hd : (q : ℤ) ∣ d - 1) :
    mkSL2 a b c d hdet ∈ Gamma 2 q := by
  rw [mem_Gamma_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mkSL2, ha, hb, hc, hd]

/-- Existence of `B ∈ Γ(2, q)` with first row `(a, b)` whenever `q ∣ a - 1`, `q ∣ b`, `IsCoprime a b`. -/
lemma exists_Gamma2_row {q : ℕ} {a b : ℤ}
    (ha : (q : ℤ) ∣ a - 1) (hb : (q : ℤ) ∣ b) (hcop : IsCoprime a b) :
    ∃ B ∈ Gamma 2 q, B.1 0 0 = a ∧ B.1 0 1 = b := by
  have hcop_aq : IsCoprime a (q : ℤ) := by
    rcases ha with ⟨k, hk⟩
    exact ⟨1, -k, by linarith⟩
  have hcop_aqb : IsCoprime a ((q : ℤ) * b) := hcop_aq.mul_right hcop
  rcases hcop_aqb with ⟨d, c₀, hbez⟩
  let c : ℤ := -((q : ℤ) * c₀)
  have hdet : a * d - b * c = 1 := by dsimp [c]; linarith
  have hc : (q : ℤ) ∣ c := ⟨-c₀, by dsimp [c]; ring⟩
  have hd : (q : ℤ) ∣ d - 1 := by
    rcases ha with ⟨ka, hka⟩
    rcases hb with ⟨kb, hkb⟩
    refine ⟨-(ka * d - kb * c), ?_⟩
    have h1 : d - 1 = -(a - 1) * d + b * c := by linarith
    rw [h1, hka, hkb]; ring
  exact ⟨mkSL2 a b c d hdet, mkSL2_mem_Gamma hdet ha hb hc hd, rfl, rfl⟩

/-- Mennicke symbol torsion: for `m ≥ 3`, `q ≥ 2`, every `B ∈ Γ(2, q)` has finite order in `SL_m(ℤ)/N`. -/
lemma embedPair_torsion_mod_N {m q : ℕ} (hm : 3 ≤ m) (hq : 2 ≤ q)
    (i₀ j₀ : Fin m) (h₀ : i₀ ≠ j₀) {B : SpecialLinearGroup (Fin 2) ℤ} (hB : B ∈ Gamma 2 q) :
    let π := QuotientGroup.mk' (normalElemSubgroup m q)
    ∃ r : ℕ, 0 < r ∧ (π (embedPair m i₀ j₀ h₀ B)) ^ r = 1 := by
  let π := QuotientGroup.mk' (normalElemSubgroup m q)
  -- Well-definedness: depends only on first row (a, b)
  have hrow_eq : ∀ B₁ B₂ : SpecialLinearGroup (Fin 2) ℤ,
      B₁ ∈ Gamma 2 q → B₂ ∈ Gamma 2 q →
      B₁.1 0 0 = B₂.1 0 0 → B₁.1 0 1 = B₂.1 0 1 →
      π (embedPair m i₀ j₀ h₀ B₁) = π (embedPair m i₀ j₀ h₀ B₂) := by
    intro B₁ B₂ hB₁ hB₂ h00 h01
    have hquot : B₁ * B₂⁻¹ ∈ Gamma 2 q := (Gamma 2 q).mul_mem hB₁ ((Gamma 2 q).inv_mem hB₂)
    have hrow0 : (B₁ * B₂⁻¹).1 0 0 = 1 ∧ (B₁ * B₂⁻¹).1 0 1 = 0 := by
      have hmul : (B₂ * B₂⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B₂)
      have h00' := congrFun (congrFun hmul 0) 0
      have h01' := congrFun (congrFun hmul 0) 1
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, ↓reduceIte, Fin.reduceEq] at h00' h01' ⊢
      exact ⟨by rw [h00, h01]; exact h00', by rw [h00, h01]; exact h01'⟩
    have hdet : (B₁ * B₂⁻¹).1 0 0 * (B₁ * B₂⁻¹).1 1 1 -
        (B₁ * B₂⁻¹).1 0 1 * (B₁ * B₂⁻¹).1 1 0 = 1 := by
      have := (B₁ * B₂⁻¹).2; rwa [Matrix.det_fin_two] at this
    have h11 : (B₁ * B₂⁻¹).1 1 1 = 1 := by rw [hrow0.1, hrow0.2] at hdet; linarith
    let u : ℤ := (B₁ * B₂⁻¹).1 1 0
    have hu : (q : ℤ) ∣ u := by
      have := (mem_Gamma_iff.mp hquot) 1 0
      simpa [u] using this
    have heq : embedPair m i₀ j₀ h₀ (B₁ * B₂⁻¹) = elemSL j₀ i₀ h₀.symm u := by
      ext r s
      rw [embedPair_apply_eq]
      change _ = Matrix.transvection j₀ i₀ u r s
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        hrow0.1, hrow0.2, h11]
      by_cases hri : r = i₀
      · subst hri; by_cases hsi : s = r
        · subst hsi; simp [h₀.symm]
        · by_cases hsj : s = j₀
          · subst hsj; simp [h₀, h₀.symm]
          · simp [h₀.symm, hsi, hsj, Ne.symm hsi]
      · by_cases hrj : r = j₀
        · subst hrj; by_cases hsi : s = i₀
          · subst hsi; simp [h₀.symm, u]
          · by_cases hsj : s = r
            · subst hsj; simp [h₀, h₀.symm]
            · simp [h₀.symm, hsi, hsj, Ne.symm hsi, Ne.symm hsj]
        · by_cases hrs : r = s
          · subst hrs; simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
          · simp [hri, hrj, hrs, Ne.symm hrj]
    have hmem : embedPair m i₀ j₀ h₀ (B₁ * B₂⁻¹) ∈ normalElemSubgroup m q := by
      rw [heq]; exact elemSL_dvd_mem_normalElemSubgroup j₀ i₀ h₀.symm hu
    have h1 : π (embedPair m i₀ j₀ h₀ B₁) * (π (embedPair m i₀ j₀ h₀ B₂))⁻¹ = 1 := by
      rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr hmem
    exact eq_of_mul_inv_eq_one h1
  -- Rule (i): shifting b by t * q * a preserves π (embedPair B)
  have hrule1 : ∀ (B₁ B₂ : SpecialLinearGroup (Fin 2) ℤ) (t : ℤ),
      B₁ ∈ Gamma 2 q → B₂ ∈ Gamma 2 q →
      B₂.1 0 0 = B₁.1 0 0 → B₂.1 0 1 = B₁.1 0 1 + t * (q : ℤ) * B₁.1 0 0 →
      π (embedPair m i₀ j₀ h₀ B₂) = π (embedPair m i₀ j₀ h₀ B₁) := by
    intro B₁ B₂ t hB₁ hB₂ h00 h01
    let T : SpecialLinearGroup (Fin 2) ℤ := elemSL 0 1 (by decide) (t * (q : ℤ))
    have hT_Gamma : T ∈ Gamma 2 q := by
      rw [mem_Gamma_iff]; intro i j
      fin_cases i <;> fin_cases j <;> simp [T, elemSL, Matrix.transvection]
    have hprod_Gamma : B₁ * T ∈ Gamma 2 q := (Gamma 2 q).mul_mem hB₁ hT_Gamma
    have hprod00 : (B₁ * T).1 0 0 = B₂.1 0 0 := by
      change (B₁.1 * Matrix.transvection (0 : Fin 2) (1 : Fin 2) (t * (q : ℤ))) 0 0 = _
      rw [mul_transvection_apply]; simp [h00]
    have hprod01 : (B₁ * T).1 0 1 = B₂.1 0 1 := by
      change (B₁.1 * Matrix.transvection (0 : Fin 2) (1 : Fin 2) (t * (q : ℤ))) 0 1 = _
      rw [mul_transvection_apply]; simp [h01]; ring
    rw [hrow_eq B₂ (B₁ * T) hB₂ hprod_Gamma hprod00.symm hprod01.symm, map_mul, map_mul]
    have hT_eq : embedPair m i₀ j₀ h₀ T = elemSL i₀ j₀ h₀ (t * (q : ℤ)) := by
      ext r s; rw [embedPair_apply_eq]
      change _ = Matrix.transvection i₀ j₀ (t * (q : ℤ)) r s
      simp only [T, elemSL, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hri : r = i₀
      · subst hri; by_cases hsi : s = r
        · subst hsi; simp [h₀.symm]
        · by_cases hsj : s = j₀
          · subst hsj; simp [h₀, h₀.symm]
          · simp [hsi, hsj, Ne.symm hsi, Ne.symm hsj]
      · by_cases hrj : r = j₀
        · subst hrj; by_cases hsi : s = i₀
          · subst hsi; simp [h₀, h₀.symm]
          · by_cases hsj : s = r
            · subst hsj; simp [h₀, h₀.symm]
            · simp [hri, hsi, hsj, Ne.symm hri, Ne.symm hsj]
        · by_cases hrs : r = s
          · subst hrs; simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
          · simp [hri, hrj, hrs, Ne.symm hri]
    have hT1 : π (embedPair m i₀ j₀ h₀ T) = 1 := by
      rw [hT_eq]
      exact (QuotientGroup.eq_one_iff _).mpr (elemSL_mul_q_mem_normalElemSubgroup i₀ j₀ h₀ t)
    rw [hT1, mul_one]
  -- Rule (ii): shifting a by t * b preserves π (embedPair B)
  have hrule2 : ∀ (B₁ B₂ : SpecialLinearGroup (Fin 2) ℤ) (t : ℤ),
      B₁ ∈ Gamma 2 q → B₂ ∈ Gamma 2 q →
      B₂.1 0 0 = B₁.1 0 0 + t * B₁.1 0 1 → B₂.1 0 1 = B₁.1 0 1 →
      π (embedPair m i₀ j₀ h₀ B₂) = π (embedPair m i₀ j₀ h₀ B₁) := by
    intro B₁ B₂ t hB₁ hB₂ h00 h01
    let U : SpecialLinearGroup (Fin 2) ℤ := elemSL 1 0 (by decide) (-t)
    have hconj_Gamma : U * B₁ * U⁻¹ ∈ Gamma 2 q := by
      have hnorm : (Gamma 2 q).Normal := MonoidHom.normal_ker _
      exact hnorm.conj_mem B₁ hB₁ U
    have hUinv : U⁻¹ = elemSL 1 0 (by decide) t := by dsimp [U]; rw [elemSL_inv, neg_neg]
    have hconj00 : (U * B₁ * U⁻¹).1 0 0 = B₂.1 0 0 := by
      rw [hUinv]
      simp only [U, SpecialLinearGroup.coe_mul, elemSL_coe]
      rw [mul_transvection_apply, transvection_mul_apply, transvection_mul_apply]
      simp [h00]; ring
    have hconj01 : (U * B₁ * U⁻¹).1 0 1 = B₂.1 0 1 := by
      rw [hUinv]
      simp only [U, SpecialLinearGroup.coe_mul, elemSL_coe]
      rw [mul_transvection_apply, transvection_mul_apply]
      simp [h01]
    rw [hrow_eq B₂ (U * B₁ * U⁻¹) hB₂ hconj_Gamma hconj00.symm hconj01.symm]
    simp only [map_mul, map_inv]
    have hU_eq : embedPair m i₀ j₀ h₀ U = elemSL j₀ i₀ h₀.symm (-t) := by
      ext r s; rw [embedPair_apply_eq]
      change _ = Matrix.transvection j₀ i₀ (-t) r s
      simp only [U, elemSL, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hri : r = i₀
      · subst hri; by_cases hsi : s = r
        · subst hsi; simp [h₀.symm]
        · by_cases hsj : s = j₀
          · subst hsj; simp [h₀, h₀.symm]
          · simp [h₀.symm, hsi, hsj, Ne.symm hsi]
      · by_cases hrj : r = j₀
        · subst hrj; by_cases hsi : s = i₀
          · subst hsi; simp [h₀.symm]
          · by_cases hsj : s = r
            · subst hsj; simp [h₀, h₀.symm]
            · simp [hri, hsi, hsj, Ne.symm hsi, Ne.symm hsj]
        · by_cases hrs : r = s
          · subst hrs; simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
          · simp [hri, hrj, hrs, Ne.symm hrj]
    have hcomm := embedPair_commute_mod_N hm i₀ j₀ h₀ hB₁ (embedPair m i₀ j₀ h₀ U)
      (by rw [hU_eq]; exact elemSL_mem_elemSubgroup j₀ i₀ h₀.symm (-t))
    rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
  -- Rule (iii): multiplicativity in the second entry: [a, b₁ * b₂] = [a, b₁] * [a, b₂]
  have hrule3 : ∀ (M₁ M₂ M₃ : SpecialLinearGroup (Fin 2) ℤ),
      M₁ ∈ Gamma 2 q → M₂ ∈ Gamma 2 q → M₃ ∈ Gamma 2 q →
      M₁.1 0 0 = M₂.1 0 0 → M₃.1 0 0 = M₁.1 0 0 → M₃.1 0 1 = M₁.1 0 1 * M₂.1 0 1 →
      π (embedPair m i₀ j₀ h₀ M₃) =
        π (embedPair m i₀ j₀ h₀ M₁) * π (embedPair m i₀ j₀ h₀ M₂) := by
    intro M₁ M₂ M₃ hM₁ hM₂ hM₃ ha12 ha31 hb3
    obtain ⟨k₀, hk₀i, hk₀j⟩ := exists_third_index hm i₀ j₀
    let a : ℤ := M₁.1 0 0
    let b₁ : ℤ := M₁.1 0 1
    let c₁ : ℤ := M₁.1 1 0
    let d₁ : ℤ := M₁.1 1 1
    let b₂ : ℤ := M₂.1 0 1
    let c₂ : ℤ := M₂.1 1 0
    let d₂ : ℤ := M₂.1 1 1
    have hdet1 : a * d₁ - b₁ * c₁ = 1 := by
      have := M₁.2; rwa [Matrix.det_fin_two] at this
    have hdet2 : a * d₂ - b₂ * c₂ = 1 := by
      have := M₂.2; rw [Matrix.det_fin_two] at this; rwa [← ha12] at this
    have hdet3 : a * (d₂ - c₂ * d₁ * b₂) - (b₁ * b₂) * (-(c₁ * c₂)) = 1 := by
      calc a * (d₂ - c₂ * d₁ * b₂) - (b₁ * b₂) * (-(c₁ * c₂))
          = a * d₂ - b₂ * c₂ * (a * d₁ - b₁ * c₁) := by ring
        _ = a * d₂ - b₂ * c₂ * 1 := by rw [hdet1]
        _ = 1 := by linarith
    have hb₁_dvd : (q : ℤ) ∣ b₁ := by simpa [b₁] using (mem_Gamma_iff.mp hM₁) 0 1
    have hc₁_dvd : (q : ℤ) ∣ c₁ := by simpa [c₁] using (mem_Gamma_iff.mp hM₁) 1 0
    have hb₂_dvd : (q : ℤ) ∣ b₂ := by simpa [b₂] using (mem_Gamma_iff.mp hM₂) 0 1
    have hc₂_dvd : (q : ℤ) ∣ c₂ := by simpa [c₂] using (mem_Gamma_iff.mp hM₂) 1 0
    have ha_dvd : (q : ℤ) ∣ a - 1 := by simpa [a] using (mem_Gamma_iff.mp hM₁) 0 0
    have hd₂_dvd : (q : ℤ) ∣ d₂ - 1 := by simpa [d₂] using (mem_Gamma_iff.mp hM₂) 1 1
    let M₃' : SpecialLinearGroup (Fin 2) ℤ := mkSL2 a (b₁ * b₂) (-(c₁ * c₂)) (d₂ - c₂ * d₁ * b₂) hdet3
    have hM₃'_Gamma : M₃' ∈ Gamma 2 q := by
      apply mkSL2_mem_Gamma hdet3 ha_dvd (dvd_mul_of_dvd_left hb₁_dvd b₂)
        (dvd_neg.mpr (dvd_mul_of_dvd_left hc₁_dvd c₂))
      have : (d₂ - c₂ * d₁ * b₂) - 1 = (d₂ - 1) - c₂ * (d₁ * b₂) := by ring
      rw [this]
      exact dvd_sub hd₂_dvd (dvd_mul_of_dvd_left hc₂_dvd _)
    -- Key 3x3 identity in coordinates (i₀, j₀, k₀):
    -- E_{k₀ j₀}(-c₂) * embedPair(i₀, j₀, M₁) * embedPair(j₀, k₀, M₂) * E_{i₀ j₀}(-b₁) * E_{j₀ i₀}(-c₁) * E_{j₀ k₀}(-d₁ * b₂)
    -- = embedPair(i₀, k₀, M₃')
    have hident :
        elemSL k₀ j₀ hk₀j (-c₂) * (embedPair m i₀ j₀ h₀ M₁ * embedPair m j₀ k₀ hk₀j.symm M₂) *
          elemSL i₀ j₀ h₀ (-b₁) * elemSL j₀ i₀ h₀.symm (-c₁) * elemSL j₀ k₀ hk₀j.symm (-(d₁ * b₂)) =
        embedPair m i₀ k₀ hk₀i.symm M₃' := by
      -- Rearrange: E_{k₀ j₀}(-c₂) * (X * Y) * E_{i₀ j₀}(-b₁) = embedPair(i₀, k₀, M₃') * E_{j₀ k₀}(d₁*b₂) * E_{j₀ i₀}(c₁)
      apply mul_right_cancel (b := elemSL j₀ k₀ hk₀j.symm (d₁ * b₂))
      rw [mul_assoc, elemSL_mul_same, neg_add_cancel, elemSL_zero, mul_one]
      apply mul_right_cancel (b := elemSL j₀ i₀ h₀.symm c₁)
      rw [mul_assoc, elemSL_mul_same, neg_add_cancel, elemSL_zero, mul_one]
      ext r s
      have hXY : ∀ u v, ((embedPair m i₀ j₀ h₀ M₁).1 * (embedPair m j₀ k₀ hk₀j.symm M₂).1) u v =
          if u = i₀ then
            if v = i₀ then a else if v = j₀ then b₁ * a else if v = k₀ then b₁ * b₂ else 0
          else if u = j₀ then
            if v = i₀ then c₁ else if v = j₀ then d₁ * a else if v = k₀ then d₁ * b₂ else 0
          else if u = k₀ then
            if v = j₀ then c₂ else if v = k₀ then d₂ else 0
          else if u = v then 1 else 0 := by
        intro u v
        rw [Matrix.mul_apply]
        by_cases hui : u = i₀
        · subst hui
          rw [← Finset.sum_subset (s₁ := ({u, j₀} : Finset (Fin m))) (Finset.subset_univ _)]
          · rw [Finset.sum_pair h₀]
            simp only [embedPair_apply_eq, h₀, h₀.symm, hk₀i.symm, ↓reduceIte]
            by_cases hvi : v = u
            · subst hvi; simp [h₀, hk₀i.symm, a]
            · by_cases hvj : v = j₀
              · subst hvj; simp [h₀, h₀.symm, ha12, a, b₁]
              · by_cases hvk : v = k₀
                · subst hvk; simp [hk₀i, hk₀i.symm, hk₀j, b₁, b₂]
                · simp [hvi, hvj, hvk, Ne.symm hvi]
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [embedPair_apply_eq, hx.1, hx.2]
        · by_cases huj : u = j₀
          · subst huj
            rw [← Finset.sum_subset (s₁ := ({i₀, u} : Finset (Fin m))) (Finset.subset_univ _)]
            · rw [Finset.sum_pair h₀]
              simp only [embedPair_apply_eq, h₀, h₀.symm, hk₀i.symm, ↓reduceIte]
              by_cases hvi : v = i₀
              · subst hvi; simp [h₀, hk₀i.symm, c₁]
              · by_cases hvj : v = u
                · subst hvj; simp [h₀, h₀.symm, ha12, a, d₁]
                · by_cases hvk : v = k₀
                  · subst hvk; simp [hk₀i, hk₀i.symm, hk₀j, d₁, b₂]
                  · simp [hvi, hvj, hvk, Ne.symm hvi]
            · intro x _ hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [embedPair_apply_eq, hui, hx.1, hx.2]
          · by_cases huk : u = k₀
            · subst huk
              rw [Finset.sum_eq_single u]
              · simp only [embedPair_apply_eq, hui, huj, ↓reduceIte, one_mul]
                by_cases hvj : v = j₀
                · subst hvj; simp [c₂]
                · by_cases hvk : v = u
                  · subst hvk; simp [hk₀j, d₂]
                  · simp [hvj, hvk]
              · intro x _ hxu
                simp [embedPair_apply_eq, hui, huj, Ne.symm hxu]
              · intro h; exact (h (Finset.mem_univ u)).elim
            · rw [Finset.sum_eq_single u]
              · simp [embedPair_apply_eq, hui, huj, huk]
              · intro x _ hxu
                simp [embedPair_apply_eq, hui, huj, Ne.symm hxu]
              · intro h; exact (h (Finset.mem_univ u)).elim
      simp only [SpecialLinearGroup.coe_mul, elemSL_coe]
      simp only [mul_transvection_apply, transvection_mul_apply]
      have hM3_apply : ∀ u v, (embedPair m i₀ k₀ hk₀i.symm M₃').1 u v =
          if u = i₀ then if v = i₀ then a else if v = k₀ then b₁ * b₂ else 0
          else if u = k₀ then if v = i₀ then -(c₁ * c₂) else if v = k₀ then d₂ - c₂ * d₁ * b₂ else 0
          else if u = v then 1 else 0 := by
        intro u v; rw [embedPair_apply_eq]; rfl
      simp only [hXY, hM3_apply]
      by_cases hri : r = i₀
      · subst hri
        by_cases hsi : s = r
        · subst hsi; simp [h₀.symm, hk₀i, hk₀j, hk₀j.symm]
        · by_cases hsj : s = j₀
          · subst hsj; simp [h₀, h₀.symm, hk₀i, hk₀j, hk₀j.symm]; ring
          · by_cases hsk : s = k₀
            · subst hsk; simp [h₀.symm, hk₀i, hk₀i.symm, hk₀j, hk₀j.symm]
            · simp [hk₀i, hsi, hsj, hsk, Ne.symm hsi, Ne.symm hsj, Ne.symm hsk]
      · by_cases hrj : r = j₀
        · subst hrj
          by_cases hsi : s = i₀
          · subst hsi; simp [h₀.symm, hk₀i, hk₀j, hk₀j.symm]
          · by_cases hsj : s = r
            · subst hsj; simp [h₀, h₀.symm, hk₀j, hk₀j.symm]; nlinarith [hdet1]
            · by_cases hsk : s = k₀
              · subst hsk; simp [h₀.symm, hk₀i, hk₀i.symm, hk₀j, hk₀j.symm]
              · simp [h₀.symm, hk₀j, hk₀j.symm, hsi, hsj, hsk, Ne.symm hsi, Ne.symm hsj, Ne.symm hsk]
        · by_cases hrk : r = k₀
          · subst hrk
            by_cases hsi : s = i₀
            · subst hsi; simp [h₀, h₀.symm, hk₀i, hk₀i.symm, hk₀j, hk₀j.symm]; ring
            · by_cases hsj : s = j₀
              · subst hsj; simp [h₀, h₀.symm, hk₀i, hk₀i.symm, hk₀j, hk₀j.symm]
                linear_combination -c₂ * hdet1
              · by_cases hsk : s = r
                · subst hsk; simp [h₀.symm, hk₀i, hk₀i.symm, hk₀j, hk₀j.symm]; ring
                · simp [hri, hrj, h₀.symm, hsi, hsj, hsk, Ne.symm hsi, Ne.symm hsj, Ne.symm hsk]
          · by_cases hsi : s = i₀
            · subst hsi; simp [hri, hrj, hrk, Ne.symm hrk, h₀.symm, hk₀i, hk₀j]
            · by_cases hsj : s = j₀
              · subst hsj; simp [hri, hrj, hrk, Ne.symm hrk, h₀, hk₀j]
              · by_cases hsk : s = k₀
                · subst hsk; simp [hri, hrj, hrk, Ne.symm hrk, hk₀i.symm, hk₀j.symm]
                · simp [hri, hrj, hrk, Ne.symm hrk, Ne.symm hsi, Ne.symm hsj, Ne.symm hsk]
    have h1 : π (elemSL k₀ j₀ hk₀j (-c₂)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (elemSL_dvd_mem_normalElemSubgroup k₀ j₀ hk₀j (dvd_neg.mpr hc₂_dvd))
    have h2 : π (elemSL i₀ j₀ h₀ (-b₁)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (elemSL_dvd_mem_normalElemSubgroup i₀ j₀ h₀ (dvd_neg.mpr hb₁_dvd))
    have h3 : π (elemSL j₀ i₀ h₀.symm (-c₁)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (elemSL_dvd_mem_normalElemSubgroup j₀ i₀ h₀.symm (dvd_neg.mpr hc₁_dvd))
    have h4 : π (elemSL j₀ k₀ hk₀j.symm (-(d₁ * b₂))) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (elemSL_dvd_mem_normalElemSubgroup j₀ k₀ hk₀j.symm (dvd_neg.mpr (dvd_mul_of_dvd_right hb₂_dvd d₁)))
    have hπ := congrArg π hident
    simp only [map_mul, h1, h2, h3, h4, one_mul, mul_one] at hπ
    have hindep2 := embedPair_indep_mod_N hm hM₂ j₀ k₀ i₀ j₀ hk₀j.symm h₀
    have hindep3 := embedPair_indep_mod_N hm hM₃'_Gamma i₀ k₀ i₀ j₀ hk₀i.symm h₀
    rw [hindep2, hindep3] at hπ
    rw [hπ]
    exact hrow_eq M₃ M₃' hM₃ hM₃'_Gamma ha31 hb3
  -- Now prove torsion of B ∈ Gamma 2 q using Euler's totient theorem!
  let a : ℤ := B.1 0 0
  let b : ℤ := B.1 0 1
  have ha_dvd : (q : ℤ) ∣ a - 1 := by simpa [a] using (mem_Gamma_iff.mp hB) 0 0
  have hb_dvd : (q : ℤ) ∣ b := by simpa [b] using (mem_Gamma_iff.mp hB) 0 1
  have hcop_ab : IsCoprime a b := by
    have hdet := B.2; rw [Matrix.det_fin_two] at hdet
    exact ⟨B.1 1 1, -B.1 1 0, by dsimp [a, b]; linarith⟩
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_sub, dvd_neg] at ha_dvd
    have hle : (q : ℤ) ≤ 1 := Int.le_of_dvd one_pos ha_dvd
    omega
  have ha_nat_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne
  let r : ℕ := Nat.totient a.natAbs
  have hr_pos : 0 < r := Nat.totient_pos.mpr ha_nat_pos
  -- Euler's totient theorem: a ∣ b ^ r - 1
  have heuler : a ∣ b ^ r - 1 := by
    have hcop_nat : Nat.Coprime b.natAbs a.natAbs := by
      exact Int.isCoprime_iff_gcd_eq_one.mp hcop_ab.symm
    have hunit : IsUnit (b : ZMod a.natAbs) := by
      have hcop_z : IsCoprime (b : ℤ) (a.natAbs : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Int.natAbs_abs, Nat.coprime_iff_gcd_eq_one] using hcop_nat)
      rcases hcop_z with ⟨u, v, huv⟩
      have hcast : (u : ZMod a.natAbs) * (b : ZMod a.natAbs) = 1 := by
        have := congrArg (Int.cast : ℤ → ZMod a.natAbs) huv
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
          mul_zero, add_zero, Int.cast_one] at this
        exact this
      exact ⟨⟨(b : ZMod a.natAbs), (u : ZMod a.natAbs), by rw [mul_comm]; exact hcast, hcast⟩, rfl⟩
    obtain ⟨u, hu⟩ := hunit
    have hpow := ZMod.pow_totient u
    have hpow_val : ((b : ZMod a.natAbs)) ^ r = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
    have hdvd_nat : (a.natAbs : ℤ) ∣ b ^ r - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_one,
        hpow_val, sub_self]
    exact Int.natAbs_dvd.mp hdvd_nat
  rcases heuler with ⟨t, ht⟩
  -- Build Q_a ∈ Γ(2, q) with first row (a, q) and show π (embedPair Q_a) = 1
  have hcop_aq : IsCoprime a (q : ℤ) := by
    rcases ha_dvd with ⟨k, hk⟩
    exact ⟨1, -k, by linarith⟩
  obtain ⟨Qa, hQa_Gamma, hQa00, hQa01⟩ := exists_Gamma2_row ha_dvd dvd_rfl hcop_aq
  have hQa_one : π (embedPair m i₀ j₀ h₀ Qa) = 1 := by
    rcases ha_dvd with ⟨ka, hka⟩
    let E1q : SpecialLinearGroup (Fin 2) ℤ := elemSL 0 1 (by decide) (q : ℤ)
    have hE1q_Gamma : E1q ∈ Gamma 2 q := by
      rw [mem_Gamma_iff]; intro i j
      fin_cases i <;> fin_cases j <;> simp [E1q, elemSL, Matrix.transvection]
    have hshift := hrule2 E1q Qa ka hE1q_Gamma hQa_Gamma
      (by simp [E1q, elemSL, Matrix.transvection, hQa00]; linarith)
      (by simp [E1q, elemSL, Matrix.transvection, hQa01])
    rw [hshift]
    have hE1q_eq : embedPair m i₀ j₀ h₀ E1q = elemSL i₀ j₀ h₀ (q : ℤ) := by
      ext r' s'; rw [embedPair_apply_eq]
      change _ = Matrix.transvection i₀ j₀ (q : ℤ) r' s'
      simp only [E1q, elemSL, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hri : r' = i₀
      · subst hri; by_cases hsi : s' = r'
        · subst hsi; simp [h₀.symm]
        · by_cases hsj : s' = j₀
          · subst hsj; simp [h₀, h₀.symm]
          · simp [hsi, hsj, Ne.symm hsi, Ne.symm hsj]
      · by_cases hrj : r' = j₀
        · subst hrj; by_cases hsi : s' = i₀
          · subst hsi; simp [h₀, h₀.symm]
          · by_cases hsj : s' = r'
            · subst hsj; simp [h₀, h₀.symm]
            · simp [hri, hsi, hsj, Ne.symm hri, Ne.symm hsj]
        · by_cases hrs : r' = s'
          · subst hrs; simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
          · simp [hri, hrj, hrs, Ne.symm hri]
    rw [hE1q_eq]
    have hmem : elemSL i₀ j₀ h₀ (q : ℤ) ∈ normalElemSubgroup m q := by
      simpa using elemSL_mul_q_mem_normalElemSubgroup i₀ j₀ h₀ 1
    exact (QuotientGroup.eq_one_iff _).mpr hmem
  -- By induction on k, there exists M_k ∈ Γ(2, q) with row (a, q * b^k) and π(embedPair M_k) = π(embedPair B)^k
  have hind : ∀ k : ℕ, ∃ M ∈ Gamma 2 q, M.1 0 0 = a ∧ M.1 0 1 = (q : ℤ) * b ^ k ∧
      π (embedPair m i₀ j₀ h₀ M) = (π (embedPair m i₀ j₀ h₀ B)) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨Qa, hQa_Gamma, hQa00, by simpa using hQa01, ?_⟩
      rw [hQa_one, pow_zero]
    | succ k ih =>
      obtain ⟨Mk, hMk_Gamma, hMk00, hMk01, hMk_π⟩ := ih
      have hcop_k : IsCoprime a ((q : ℤ) * b ^ (k + 1)) :=
        hcop_aq.mul_right (hcop_ab.pow_right)
      obtain ⟨Mk1, hMk1_Gamma, hMk100, hMk101⟩ :=
        exists_Gamma2_row ha_dvd (dvd_mul_right (q : ℤ) _) hcop_k
      refine ⟨Mk1, hMk1_Gamma, hMk100, hMk101, ?_⟩
      have hstep := hrule3 Mk B Mk1 hMk_Gamma hB hMk1_Gamma hMk00 (by rw [hMk100, hMk00])
        (by rw [hMk101, hMk01, pow_succ, mul_assoc])
      rw [hstep, hMk_π, pow_succ]
  obtain ⟨Mr, hMr_Gamma, hMr00, hMr01, hMr_π⟩ := hind r
  refine ⟨r, hr_pos, ?_⟩
  rw [← hMr_π]
  have hshift := hrule1 Qa Mr t hQa_Gamma hMr_Gamma (by rw [hMr00, hQa00])
    (by have hbr : b ^ r = 1 + a * t := by linarith
        rw [hMr01, hQa01, hQa00, hbr]; ring)
  rw [hshift, hQa_one]

/-- Elementary CRT lemma: if `gcd(u, v, w) = 1`, `w ≠ 0`, `IsCoprime q w`,
then there exists `t : ℤ` such that `IsCoprime (u + t * q * v) w`. -/
lemma exists_coprime_shift {u v w q : ℤ} (hw : w ≠ 0)
    (hcop_uvw : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ w → ¬ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v))
    (hcop_qw : IsCoprime q w) :
    ∃ t : ℤ, IsCoprime (u + t * q * v) w := by
  classical
  let S : Finset ℕ := w.natAbs.primeFactors.filter (fun p => ¬ ((p : ℤ) ∣ u))
  let t : ℤ := ∏ p ∈ S, (p : ℤ)
  refine ⟨t, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hp_dvd1 : p ∣ (u + t * q * v).natAbs := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
  have hp_dvd2 : p ∣ w.natAbs := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
  have hp_dvd1Z : (p : ℤ) ∣ u + t * q * v := Int.natCast_dvd.mpr hp_dvd1
  have hp_dvd2Z : (p : ℤ) ∣ w := Int.natCast_dvd.mpr hp_dvd2
  have hp_mem : p ∈ w.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd2, Int.natAbs_ne_zero.mpr hw⟩
  by_cases hpu : (p : ℤ) ∣ u
  · have hptqv : (p : ℤ) ∣ t * q * v := (dvd_add_right hpu).mp hp_dvd1Z
    have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have hp_not_v : ¬ ((p : ℤ) ∣ v) := fun hpv => hcop_uvw p hp_prime hp_dvd2Z ⟨hpu, hpv⟩
    have hp_not_q : ¬ ((p : ℤ) ∣ q) := by
      intro hpq
      rcases hcop_qw with ⟨x, y, hxy⟩
      have h1 : (p : ℤ) ∣ 1 := by
        rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hpq x) (dvd_mul_of_dvd_right hp_dvd2Z y)
      exact hp_primeZ.not_isUnit (isUnit_of_dvd_one h1)
    have hptq : (p : ℤ) ∣ t * q := (hp_primeZ.dvd_mul.mp hptqv).resolve_right hp_not_v
    have hpt : (p : ℤ) ∣ t := (hp_primeZ.dvd_mul.mp hptq).resolve_right hp_not_q
    obtain ⟨r, hrS, hpr⟩ := (hp_primeZ.dvd_finsetProd_iff _).mp hpt
    have hr_mem : r ∈ w.natAbs.primeFactors ∧ ¬ ((r : ℤ) ∣ u) := Finset.mem_filter.mp hrS
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem.1
    have hpr_nat : p ∣ r := Int.natCast_dvd_natCast.mp hpr
    have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp hpr_nat
    exact hr_mem.2 (heq ▸ hpu)
  · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem, hpu⟩
    have hpt : (p : ℤ) ∣ t := Finset.dvd_prod_of_mem _ hpS
    have hptqv : (p : ℤ) ∣ t * q * v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpt q) v
    exact hpu ((dvd_add_left hptqv).mp hp_dvd1Z)

/-- Every `A ∈ Γ(m, q)` (`m ≥ 3`, `q ≥ 2`) equals `embedPair m 0 1 _ B` mod `N` for some `B ∈ Γ(2, q)`. -/
lemma Gamma_eq_embedPair_mod_N {m q : ℕ} (hm : 3 ≤ m) (hq : 2 ≤ q)
    (A : SpecialLinearGroup (Fin m) ℤ) (hA : A ∈ Gamma m q) :
    let π := QuotientGroup.mk' (normalElemSubgroup m q)
    ∃ B ∈ Gamma 2 q, π A = π (embedPair m ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this) B) := by
  let π := QuotientGroup.mk' (normalElemSubgroup m q)
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin m := ⟨1, by omega⟩
  have h₀ : i₀ ≠ j₀ := by intro h; have := congrArg Fin.val h; simp [i₀, j₀] at this
  -- Induction on k from m down to 2: reduce A mod N and embedPair(Γ(2, q)) so rows/cols ≥ k are identity
  have hreduce : ∀ t : ℕ, t ≤ m - 2 →
      ∃ A' ∈ Gamma m q, ∃ B ∈ Gamma 2 q,
        π A = π (embedPair m i₀ j₀ h₀ B) * π A' ∧
        (∀ r s : Fin m, (m - t ≤ r.1 ∨ m - t ≤ s.1) → A'.1 r s = if r = s then 1 else 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨A, hA, 1, (Gamma 2 q).one_mem, by simp, ?_⟩
      intro r s h; omega
    | succ t ih =>
      intro ht
      obtain ⟨A₁, hA₁_Gamma, B₁, hB₁_Gamma, hπA, hfix₁⟩ := ih (by omega)
      let k_val : ℕ := m - (t + 1)
      have hk_ge2 : 2 ≤ k_val := by omega
      have hk_lt : k_val < m := by omega
      have hk_lt_mt : k_val < m - t := by omega
      let k : Fin m := ⟨k_val, hk_lt⟩
      have hki₀ : k ≠ i₀ := by intro h; have := congrArg Fin.val h; dsimp [k, i₀] at this; omega
      -- Step 1: By CRT on column k, left-multiply A₁ by elements of N (adding multiples of rows 1..k-1 to row 0)
      -- to get A₂ ∈ Γ(m, q) with IsCoprime (A₂ 0 k) (A₂ k k)
      have hA₁_det : A₁.1.det = 1 := A₁.2
      have hA₁_kk_dvd : (q : ℤ) ∣ A₁.1 k k - 1 := by simpa using (mem_Gamma_iff.mp hA₁_Gamma) k k
      have hA₁_kk_ne : A₁.1 k k ≠ 0 := by
        intro h0; rw [h0, zero_sub, dvd_neg] at hA₁_kk_dvd
        have := Int.le_of_dvd one_pos hA₁_kk_dvd; omega
      have hcop_q_kk : IsCoprime (q : ℤ) (A₁.1 k k) := by
        rcases hA₁_kk_dvd with ⟨c, hc⟩; exact ⟨-c, 1, by linarith⟩
      -- Any prime dividing all entries (r, k) for r ≤ k would divide det A₁ = 1, contradiction!
      have hcol_cop : ∀ p : ℕ, p.Prime → ¬ (∀ r : Fin m, r.1 ≤ k_val → (p : ℤ) ∣ A₁.1 r k) := by
        intro p hp hall
        have hdvd_all : ∀ r : Fin m, (p : ℤ) ∣ A₁.1 r k := by
          intro r
          by_cases hr : r.1 ≤ k_val
          · exact hall r hr
          · have hgt : m - t ≤ r.1 := by omega
            have hzero := hfix₁ r k (Or.inl hgt)
            have hrk : r ≠ k := by intro h; subst h; dsimp [k, k_val] at hr; omega
            rw [if_neg hrk] at hzero
            rw [hzero]; exact dvd_zero _
        have hdvd_det : (p : ℤ) ∣ A₁.1.det := by
          rw [Matrix.det_apply]
          apply Finset.dvd_sum
          intro σ _
          apply dvd_mul_of_dvd_right
          have hmem : k ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ k
          exact dvd_trans (hdvd_all (σ k)) (Finset.dvd_prod_of_mem _ hmem)
        rw [hA₁_det] at hdvd_det
        exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hdvd_det)
      -- Induct over j from k_val - 1 down to 1 to make gcd(row0, row1, ..., row_{j-1}, row_k) = 1
      -- Actually induct on s from 0 to k_val - 1: after s steps, no prime divides all of {0, 1, ..., k_val - 1 - s, k}
      have hcrt_step : ∀ s : ℕ, s ≤ k_val - 1 →
          ∃ A' ∈ Gamma m q, π A' = π A₁ ∧
            (∀ r c : Fin m, (m - t ≤ r.1 ∨ m - t ≤ c.1) → A'.1 r c = if r = c then 1 else 0) ∧
            A'.1 k k = A₁.1 k k ∧
            (∀ p : ℕ, p.Prime →
              ¬ ((p : ℤ) ∣ A'.1 i₀ k ∧ (p : ℤ) ∣ A'.1 k k ∧
                ∀ r : Fin m, 1 ≤ r.1 → r.1 ≤ k_val - 1 - s → (p : ℤ) ∣ A'.1 r k)) := by
        intro s
        induction s with
        | zero =>
          intro _
          refine ⟨A₁, hA₁_Gamma, rfl, hfix₁, rfl, ?_⟩
          intro p hp ⟨h0, hk, hmid⟩
          apply hcol_cop p hp
          intro r hr
          by_cases hr0 : r.1 = 0
          · have : r = i₀ := Fin.ext hr0; subst this; exact h0
          · by_cases hrk : r.1 = k_val
            · have : r = k := Fin.ext hrk; subst this; exact hk
            · exact hmid r (by omega) (by omega)
        | succ s ihs =>
          intro hs
          obtain ⟨A', hA'_Gamma, hπA', hfix', hkk', hno_p⟩ := ihs (by omega)
          let idx_val : ℕ := k_val - 1 - s
          have hidx_pos : 1 ≤ idx_val := by omega
          have hidx_lt : idx_val < m := by omega
          have hidx_lt_k : idx_val < k_val := by omega
          let idx : Fin m := ⟨idx_val, hidx_lt⟩
          have hi₀_idx : i₀ ≠ idx := by intro h; have := congrArg Fin.val h; dsimp [i₀, idx] at this; omega
          -- Let w = gcd of A' k k and all A' r k for 1 ≤ r < idx_val
          -- Even simpler: let w = A' k k, wait: we want no prime p | w' where w' = gcd(A' k k, A' r k for 1 ≤ r < idx_val)!
          let S_rem : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun r => 1 ≤ r.1 ∧ r.1 < idx_val)
          let w_nat : ℕ := S_rem.fold Nat.gcd (A'.1 k k).natAbs (fun r => (A'.1 r k).natAbs)
          have hw_dvd_kk : (w_nat : ℤ) ∣ A'.1 k k := by
            have : w_nat ∣ (A'.1 k k).natAbs := by
              -- fold gcd divides the initial element
              have hfold : ∀ (T : Finset (Fin m)) (b : ℕ), T.fold Nat.gcd b (fun r => (A'.1 r k).natAbs) ∣ b := by
                intro T
                induction T using Finset.induction_on with
                | empty => intro b; simp
                | @insert x T hx ihT =>
                  intro b
                  rw [Finset.fold_insert hx]
                  exact dvd_trans (Nat.gcd_dvd_right _ _) (ihT b)
              exact hfold S_rem _
            exact Int.natCast_dvd.mpr this
          have hw_ne : (w_nat : ℤ) ≠ 0 := by
            intro h0
            rw [h0] at hw_dvd_kk
            exact hA₁_kk_ne (hkk' ▸ zero_dvd_iff.mp hw_dvd_kk)
          have hw_dvd_rem : ∀ r ∈ S_rem, (w_nat : ℤ) ∣ A'.1 r k := by
            intro r hr
            have : w_nat ∣ (A'.1 r k).natAbs := by
              have hfold : ∀ (T : Finset (Fin m)) (b : ℕ), r ∈ T →
                  T.fold Nat.gcd b (fun x => (A'.1 x k).natAbs) ∣ (A'.1 r k).natAbs := by
                intro T
                induction T using Finset.induction_on with
                | empty => intro b hr; simp at hr
                | @insert x T hx ihT =>
                  intro b hr
                  rw [Finset.fold_insert hx]
                  rcases Finset.mem_insert.mp hr with rfl | hrT
                  · exact Nat.gcd_dvd_left _ _
                  · exact dvd_trans (Nat.gcd_dvd_right _ _) (ihT b hrT)
              exact hfold S_rem _ hr
            exact Int.natCast_dvd.mpr this
          have hcop_qw : IsCoprime (q : ℤ) (w_nat : ℤ) := by
            have hqkk : IsCoprime (q : ℤ) (A'.1 k k) := hkk' ▸ hcop_q_kk
            rcases hw_dvd_kk with ⟨c, hc⟩
            rcases hqkk with ⟨x, y, hxy⟩
            exact ⟨x, y * c, by rw [hc] at hxy; linarith⟩
          have hcop_uvw : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (w_nat : ℤ) →
              ¬ ((p : ℤ) ∣ A'.1 i₀ k ∧ (p : ℤ) ∣ A'.1 idx k) := by
            intro p hp hpw ⟨hp0, hpidx⟩
            apply hno_p p hp
            refine ⟨hp0, dvd_trans hpw hw_dvd_kk, ?_⟩
            intro r hr1 hr2
            by_cases hreq : r.1 = idx_val
            · have : r = idx := Fin.ext hreq; subst this; exact hpidx
            · have hrS : r ∈ S_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1, by omega⟩
              exact dvd_trans hpw (hw_dvd_rem r hrS)
          obtain ⟨c_t, hcop_t⟩ := exists_coprime_shift hw_ne hcop_uvw hcop_qw
          -- Left-multiply A' by E_{i₀, idx}(c_t * q) ∈ N
          let E_step := elemSL i₀ idx hi₀_idx (c_t * (q : ℤ))
          have hE_mem : E_step ∈ normalElemSubgroup m q :=
            elemSL_mul_q_mem_normalElemSubgroup i₀ idx hi₀_idx c_t
          have hE_Gamma : E_step ∈ Gamma m q := by
            rw [mem_Gamma_iff]; intro r c
            change (q : ℤ) ∣ (Matrix.transvection i₀ idx (c_t * (q : ℤ)) r c - if r = c then 1 else 0)
            simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
            split_ifs <;> simp
          refine ⟨E_step * A', (Gamma m q).mul_mem hE_Gamma hA'_Gamma, ?_, ?_, ?_, ?_⟩
          · have hE1 : π E_step = 1 := (QuotientGroup.eq_one_iff _).mpr hE_mem
            rw [map_mul, hE1, one_mul, hπA']
          · intro r c hrc
            change (Matrix.transvection i₀ idx (c_t * (q : ℤ)) * A'.1) r c = _
            rw [transvection_mul_apply]
            rcases hrc with hr | hc
            · have hri₀ : i₀ ≠ r := by intro h; subst h; change m - t ≤ 0 at hr; exact Nat.not_le.mpr (lt_of_le_of_lt (Nat.zero_le k_val) hk_lt_mt) hr
              rw [if_neg hri₀, add_zero, hfix' r c (Or.inl hr)]
            · have hidx_c : idx ≠ c := by intro h; subst h; change m - t ≤ idx_val at hc; exact Nat.not_le.mpr (lt_trans hidx_lt_k hk_lt_mt) hc
              rw [hfix' r c (Or.inr hc), hfix' idx c (Or.inr hc), if_neg hidx_c, mul_zero,
                ite_self, add_zero]
          · change (Matrix.transvection i₀ idx (c_t * (q : ℤ)) * A'.1) k k = _
            rw [transvection_mul_apply, if_neg hki₀.symm, add_zero]; exact hkk'
          · intro p hp ⟨hp0, hpkk, hrem⟩
            have h0_eq : (E_step * A').1 i₀ k = A'.1 i₀ k + c_t * (q : ℤ) * A'.1 idx k := by
              change (Matrix.transvection i₀ idx (c_t * (q : ℤ)) * A'.1) i₀ k = _
              rw [transvection_mul_apply, if_pos rfl]
            rw [h0_eq] at hp0
            -- Show p divides w_nat
            have hp_w : (p : ℤ) ∣ (w_nat : ℤ) := by
              have hfold : ∀ (T : Finset (Fin m)) (b : ℕ),
                  p ∣ b → (∀ r ∈ T, p ∣ (A'.1 r k).natAbs) →
                  p ∣ T.fold Nat.gcd b (fun r => (A'.1 r k).natAbs) := by
                intro T
                induction T using Finset.induction_on with
                | empty => intro b hb _; simpa using hb
                | @insert x T hx ihT =>
                  intro b hb hall
                  rw [Finset.fold_insert hx]
                  exact Nat.dvd_gcd (hall x (Finset.mem_insert_self x T))
                    (ihT b hb (fun r hr => hall r (Finset.mem_insert_of_mem hr)))
              apply Int.natCast_dvd_natCast.mpr
              apply hfold S_rem (A'.1 k k).natAbs
              · have hkk_eq : (E_step * A').1 k k = A'.1 k k := by
                  change (Matrix.transvection i₀ idx (c_t * (q : ℤ)) * A'.1) k k = _
                  rw [transvection_mul_apply, if_neg hki₀.symm, add_zero]
                rw [hkk_eq] at hpkk
                exact Int.natCast_dvd.mp hpkk
              · intro r hr
                have hr_prop := (Finset.mem_filter.mp hr).2
                have hri₀ : i₀ ≠ r := by intro h; subst h; dsimp [i₀] at hr_prop; omega
                have hr_eq : (E_step * A').1 r k = A'.1 r k := by
                  change (Matrix.transvection i₀ idx (c_t * (q : ℤ)) * A'.1) r k = _
                  rw [transvection_mul_apply, if_neg hri₀, add_zero]
                have hpr := hrem r hr_prop.1 (by omega)
                rw [hr_eq] at hpr
                exact Int.natCast_dvd.mp hpr
            rcases hcop_t with ⟨x, y, hxy⟩
            have h1 : (p : ℤ) ∣ 1 := by
              rw [← hxy]; exact dvd_add (dvd_mul_of_dvd_right hp0 x) (dvd_mul_of_dvd_right hp_w y)
            exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one h1)
      obtain ⟨A₂, hA₂_Gamma, hπA₂, hfix₂, _, hcop₂⟩ := hcrt_step (k_val - 1) le_rfl
      have hcop_0k : IsCoprime (A₂.1 k k) (-A₂.1 i₀ k) := by
        apply IsCoprime.neg_right
        rw [Int.isCoprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
        have hp1 : (p : ℤ) ∣ A₂.1 k k := Int.natCast_dvd.mpr (dvd_trans hdvd (Nat.gcd_dvd_left _ _))
        have hp2 : (p : ℤ) ∣ A₂.1 i₀ k := Int.natCast_dvd.mpr (dvd_trans hdvd (Nat.gcd_dvd_right _ _))
        exact hcop₂ p hp ⟨hp2, hp1, fun r hr1 hr2 => by omega⟩
      -- Build B_step ∈ Γ(2, q) with first row (A₂ k k, -A₂ i₀ k)
      have ha₂_dvd : (q : ℤ) ∣ A₂.1 k k - 1 := by simpa using (mem_Gamma_iff.mp hA₂_Gamma) k k
      have hb₂_dvd : (q : ℤ) ∣ -A₂.1 i₀ k := dvd_neg.mpr (by simpa [hki₀.symm] using (mem_Gamma_iff.mp hA₂_Gamma) i₀ k)
      obtain ⟨B_step, hB_step_Gamma, hB_step00, hB_step01⟩ :=
        exists_Gamma2_row ha₂_dvd hb₂_dvd hcop_0k
      -- Let A₃ = embedPair(i₀, k, B_step) * A₂: then A₃ i₀ k = 0 and A₃ k k = 1!
      let E_B := embedPair m i₀ k hki₀.symm B_step
      have hEB_Gamma : E_B ∈ Gamma m q := by
        rw [mem_Gamma_iff]; intro r s; rw [embedPair_apply_eq]
        have hB := mem_Gamma_iff.mp hB_step_Gamma
        by_cases hri : r = i₀
        · subst hri; by_cases hsi : s = i₀
          · subst hsi; simpa using hB 0 0
          · by_cases hsk : s = k
            · subst hsk; simpa [hki₀, hki₀.symm] using hB 0 1
            · simp [hsi, hsk, Ne.symm hsi]
        · by_cases hrk : r = k
          · subst hrk; by_cases hsi : s = i₀
            · subst hsi; simpa [hki₀, hki₀.symm] using hB 1 0
            · by_cases hsk : s = k
              · subst hsk; simpa [hki₀] using hB 1 1
              · simp [hri, hsi, hsk, Ne.symm hsk]
          · by_cases hrs : r = s
            · subst hrs; simp [hri, hrk]
            · simp [hri, hrk, hrs]
      let A₃ := E_B * A₂
      have hA₃_Gamma : A₃ ∈ Gamma m q := (Gamma m q).mul_mem hEB_Gamma hA₂_Gamma
      have hA₃_kk : A₃.1 k k = 1 := by
        change ((embedPair m i₀ k hki₀.symm B_step).1 * A₂.1) k k = 1
        rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := ({i₀, k} : Finset (Fin m))) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hki₀.symm]
          simp only [embedPair_apply_eq, hki₀, ↓reduceIte]
          have hdet := B_step.2; rw [Matrix.det_fin_two, hB_step00, hB_step01] at hdet
          linarith
        · intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [embedPair_apply_eq, hki₀, hx.1, hx.2]
      have hA₃_fix : ∀ r c : Fin m, (m - t ≤ r.1 ∨ m - t ≤ c.1) → A₃.1 r c = if r = c then 1 else 0 := by
        intro r c hrc
        change ((embedPair m i₀ k hki₀.symm B_step).1 * A₂.1) r c = _
        rw [Matrix.mul_apply]
        by_cases hri : r = i₀
        · subst hri
          have hc : m - t ≤ c.1 := hrc.resolve_left (by dsimp [i₀]; omega)
          rw [← Finset.sum_subset (s₁ := ({i₀, k} : Finset (Fin m))) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hki₀.symm]
            have hrc_ne : i₀ ≠ c := by intro h; subst h; dsimp [i₀] at hc; omega
            have hkc_ne : k ≠ c := by intro h; subst h; dsimp [k] at hc; omega
            rw [hfix₂ i₀ c (Or.inr hc), hfix₂ k c (Or.inr hc), if_neg hrc_ne, if_neg hkc_ne,
              mul_zero, mul_zero, add_zero]
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [embedPair_apply_eq, hx.1, hx.2]
        · by_cases hrk : r = k
          · subst hrk
            have hc : m - t ≤ c.1 := hrc.resolve_left (by dsimp [k]; omega)
            rw [← Finset.sum_subset (s₁ := ({i₀, k} : Finset (Fin m))) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hki₀.symm]
              have hic_ne : i₀ ≠ c := by intro h; subst h; dsimp [i₀] at hc; omega
              have hkc_ne : k ≠ c := by intro h; subst h; dsimp [k] at hc; omega
              rw [hfix₂ i₀ c (Or.inr hc), hfix₂ k c (Or.inr hc), if_neg hic_ne, if_neg hkc_ne,
                mul_zero, mul_zero, add_zero]
            · intro x _ hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [embedPair_apply_eq, hri, hx.1, hx.2]
          · rw [Finset.sum_eq_single r]
            · simp only [embedPair_apply_eq, hri, hrk, ↓reduceIte, one_mul]
              exact hfix₂ r c hrc
            · intro x _ hxr
              simp [embedPair_apply_eq, hri, hrk, Ne.symm hxr]
            · intro h; exact (h (Finset.mem_univ r)).elim
      -- Step 2: Clear column k (rows < k) by multiplying on the left by elements of N
      let S_lt : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun r => r.1 < k_val)
      have hclear_col : ∀ S : Finset (Fin m), S ⊆ S_lt →
          ∃ C ∈ Gamma m q, π C = π A₃ ∧ C.1 k k = 1 ∧
            (∀ r c : Fin m, (m - t ≤ r.1 ∨ m - t ≤ c.1) → C.1 r c = if r = c then 1 else 0) ∧
            (∀ r ∈ S, C.1 r k = 0) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => exact ⟨A₃, hA₃_Gamma, rfl, hA₃_kk, hA₃_fix, by simp⟩
        | @insert r₀ S hr₀ ihS =>
          obtain ⟨C, hC_Gamma, hπC, hCkk, hCfix, hCzero⟩ :=
            ihS (Finset.Subset.trans (Finset.subset_insert r₀ S) hS)
          have hr₀_lt : r₀.1 < k_val := (Finset.mem_filter.mp (hS (Finset.mem_insert_self r₀ S))).2
          have hr₀k : r₀ ≠ k := by intro h; subst h; dsimp [k] at hr₀_lt; omega
          have hdvd : (q : ℤ) ∣ -C.1 r₀ k := dvd_neg.mpr (by simpa [hr₀k] using (mem_Gamma_iff.mp hC_Gamma) r₀ k)
          let E_c := elemSL r₀ k hr₀k (-C.1 r₀ k)
          have hEc_mem : E_c ∈ normalElemSubgroup m q :=
            elemSL_dvd_mem_normalElemSubgroup r₀ k hr₀k hdvd
          have hEc_Gamma : E_c ∈ Gamma m q := by
            rw [mem_Gamma_iff]; intro r c
            change (q : ℤ) ∣ (Matrix.transvection r₀ k (-C.1 r₀ k) r c - if r = c then 1 else 0)
            simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
            split_ifs <;> simp [hdvd]
          refine ⟨E_c * C, (Gamma m q).mul_mem hEc_Gamma hC_Gamma, ?_, ?_, ?_, ?_⟩
          · have hE1 : π E_c = 1 := (QuotientGroup.eq_one_iff _).mpr hEc_mem
            rw [map_mul, hE1, one_mul, hπC]
          · change (Matrix.transvection r₀ k (-C.1 r₀ k) * C.1) k k = 1
            rw [transvection_mul_apply, if_neg hr₀k, add_zero, hCkk]
          · intro r c hrc
            change (Matrix.transvection r₀ k (-C.1 r₀ k) * C.1) r c = _
            rw [transvection_mul_apply]
            rcases hrc with hr | hc
            · have hr_ne : r₀ ≠ r := by intro h; subst h; omega
              rw [if_neg hr_ne, add_zero, hCfix r c (Or.inl hr)]
            · have hk_ne : k ≠ c := by intro h; subst h; dsimp [k] at hc; omega
              rw [hCfix r c (Or.inr hc), hCfix k c (Or.inr hc), if_neg hk_ne, mul_zero, ite_self, add_zero]
          · intro r hr
            change (Matrix.transvection r₀ k (-C.1 r₀ k) * C.1) r k = 0
            rw [transvection_mul_apply]
            rcases Finset.mem_insert.mp hr with rfl | hrS
            · rw [if_pos rfl, hCkk, mul_one, add_neg_cancel]
            · have hne : r₀ ≠ r := fun h => hr₀ (h ▸ hrS)
              rw [if_neg hne, add_zero, hCzero r hrS]
      obtain ⟨C₁, hC₁_Gamma, hπC₁, hC₁kk, hC₁fix, hC₁col⟩ := hclear_col S_lt Finset.Subset.rfl
      -- Step 3: Clear row k (cols < k) by multiplying on the right by elements of N
      have hclear_row : ∀ S : Finset (Fin m), S ⊆ S_lt →
          ∃ D ∈ Gamma m q, π D = π C₁ ∧ D.1 k k = 1 ∧
            (∀ r c : Fin m, (m - t ≤ r.1 ∨ m - t ≤ c.1) → D.1 r c = if r = c then 1 else 0) ∧
            (∀ r : Fin m, r.1 < k_val → D.1 r k = 0) ∧
            (∀ c ∈ S, D.1 k c = 0) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty =>
          exact ⟨C₁, hC₁_Gamma, rfl, hC₁kk, hC₁fix,
            fun r hr => hC₁col r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩), by simp⟩
        | @insert c₀ S hc₀ ihS =>
          obtain ⟨D, hD_Gamma, hπD, hDkk, hDfix, hDcol, hDrow⟩ :=
            ihS (Finset.Subset.trans (Finset.subset_insert c₀ S) hS)
          have hc₀_lt : c₀.1 < k_val := (Finset.mem_filter.mp (hS (Finset.mem_insert_self c₀ S))).2
          have hkc₀ : k ≠ c₀ := by intro h; subst h; dsimp [k] at hc₀_lt; omega
          have hdvd : (q : ℤ) ∣ -D.1 k c₀ := dvd_neg.mpr (by simpa [hkc₀] using (mem_Gamma_iff.mp hD_Gamma) k c₀)
          let E_r := elemSL k c₀ hkc₀ (-D.1 k c₀)
          have hEr_mem : E_r ∈ normalElemSubgroup m q :=
            elemSL_dvd_mem_normalElemSubgroup k c₀ hkc₀ hdvd
          have hEr_Gamma : E_r ∈ Gamma m q := by
            rw [mem_Gamma_iff]; intro r c
            change (q : ℤ) ∣ (Matrix.transvection k c₀ (-D.1 k c₀) r c - if r = c then 1 else 0)
            simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
            split_ifs <;> simp [hdvd]
          refine ⟨D * E_r, (Gamma m q).mul_mem hD_Gamma hEr_Gamma, ?_, ?_, ?_, ?_, ?_⟩
          · have hE1 : π E_r = 1 := (QuotientGroup.eq_one_iff _).mpr hEr_mem
            rw [map_mul, hE1, mul_one, hπD]
          · change (D.1 * Matrix.transvection k c₀ (-D.1 k c₀)) k k = 1
            rw [mul_transvection_apply, if_neg hkc₀.symm, add_zero, hDkk]
          · intro r c hrc
            change (D.1 * Matrix.transvection k c₀ (-D.1 k c₀)) r c = _
            rw [mul_transvection_apply]
            rcases hrc with hr | hc
            · have hrk : r ≠ k := by intro h; subst h; dsimp [k] at hr; omega
              rw [hDfix r c (Or.inl hr), hDfix r k (Or.inl hr), if_neg hrk, zero_mul, ite_self, add_zero]
            · have hc_ne : c₀ ≠ c := by intro h; subst h; omega
              rw [if_neg hc_ne, add_zero, hDfix r c (Or.inr hc)]
          · intro r hr
            change (D.1 * Matrix.transvection k c₀ (-D.1 k c₀)) r k = 0
            rw [mul_transvection_apply, if_neg hkc₀.symm, add_zero, hDcol r hr]
          · intro c hc
            change (D.1 * Matrix.transvection k c₀ (-D.1 k c₀)) k c = 0
            rw [mul_transvection_apply]
            rcases Finset.mem_insert.mp hc with rfl | hcS
            · rw [if_pos rfl, hDkk, one_mul, add_neg_cancel]
            · have hne : c₀ ≠ c := fun h => hc₀ (h ▸ hcS)
              rw [if_neg hne, add_zero, hDrow c hcS]
      obtain ⟨D₁, hD₁_Gamma, hπD₁, hD₁kk, hD₁fix, hD₁col, hD₁row⟩ := hclear_row S_lt Finset.Subset.rfl
      -- Assemble: π A = π (embedPair i₀ j₀ B₁) * π A₁
      -- and π D₁ = π A₃ = π (embedPair i₀ k B_step) * π A₂ = π (embedPair i₀ j₀ B_step) * π A₁
      -- so π A₁ = π (embedPair i₀ j₀ B_step⁻¹) * π D₁!
      refine ⟨D₁, hD₁_Gamma, B₁ * B_step⁻¹, (Gamma 2 q).mul_mem hB₁_Gamma ((Gamma 2 q).inv_mem hB_step_Gamma), ?_, ?_⟩
      · have hstep_eq : π D₁ = π (embedPair m i₀ j₀ h₀ B_step) * π A₁ := by
          rw [hπD₁, hπC₁]
          change π (embedPair m i₀ k hki₀.symm B_step * A₂) = _
          rw [map_mul, hπA₂, embedPair_indep_mod_N hm hB_step_Gamma i₀ k i₀ j₀ hki₀.symm h₀]
        rw [hπA, map_mul, map_mul, map_inv, map_inv, hstep_eq]; group
      · intro r c hrc
        by_cases hgt : m - t ≤ r.1 ∨ m - t ≤ c.1
        · exact hD₁fix r c hgt
        · push Not at hgt
          rcases hrc with hr | hc
          · have hrk : r = k := Fin.ext (by dsimp [k, k_val]; omega)
            subst hrk
            by_cases hck : c = k
            · subst hck; simp [hD₁kk]
            · have hclt : c.1 < k_val := by have : c.1 ≠ k.1 := fun h => hck (Fin.ext h); dsimp [k, k_val] at this ⊢; omega
              rw [if_neg (Ne.symm hck)]
              exact hD₁row c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hclt⟩)
          · have hck : c = k := Fin.ext (by dsimp [k, k_val]; omega)
            subst hck
            by_cases hrk : r = k
            · subst hrk; simp [hD₁kk]
            · have hrlt : r.1 < k_val := by have : r.1 ≠ k.1 := fun h => hrk (Fin.ext h); dsimp [k, k_val] at this ⊢; omega
              rw [if_neg hrk]
              exact hD₁col r hrlt
  obtain ⟨A', hA'_Gamma, B, hB_Gamma, hπA, hfix⟩ := hreduce (m - 2) le_rfl
  have hsub : m - (m - 2) = 2 := by omega
  -- Now A' fixes all rows/cols ≥ 2, so A' = embedPair m i₀ j₀ h₀ B' for a 2x2 matrix B' ∈ Γ(2, q)!
  let B'_mat : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of ![![A'.1 i₀ i₀, A'.1 i₀ j₀], ![A'.1 j₀ i₀, A'.1 j₀ j₀]]
  have hB'_det : B'_mat.det = 1 := by
    let e : Fin m ≃ Fin 2 ⊕ {r : Fin m // r ≠ i₀ ∧ r ≠ j₀} :=
      { toFun r :=
          if hr : r = i₀ then Sum.inl 0
          else if hrj : r = j₀ then Sum.inl 1
          else Sum.inr ⟨r, hr, hrj⟩
        invFun := Sum.elim (fun a => if a = 0 then i₀ else j₀) Subtype.val
        left_inv r := by
          by_cases hri : r = i₀
          · simp [hri]
          · by_cases hrj : r = j₀
            · subst hrj; simp [hri]
            · simp [hri, hrj]
        right_inv x := by
          rcases x with a | ⟨r, hri, hrj⟩
          · fin_cases a
            · simp
            · simp [h₀.symm]
          · simp [hri, hrj] }
    have hA'_eq : A'.1 = Matrix.reindex e.symm e.symm (Matrix.fromBlocks B'_mat 0 0 1) := by
      ext r s
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_symm, Equiv.coe_fn_mk]
      by_cases hri : r = i₀
      · subst hri; by_cases hsi : s = i₀
        · subst hsi; simp [B'_mat]
        · by_cases hsj : s = j₀
          · subst hsj; simp [B'_mat, h₀.symm]
          · have hs2 : 2 ≤ s.1 := by
              have h1 : s.1 ≠ 0 := fun h => hsi (Fin.ext h)
              have h2 : s.1 ≠ 1 := fun h => hsj (Fin.ext h)
              omega
            rw [hfix i₀ s (Or.inr (by omega)), if_neg (Ne.symm hsi)]
            simp [hsi, hsj]
      · by_cases hrj : r = j₀
        · subst hrj; by_cases hsi : s = i₀
          · subst hsi; simp [B'_mat, h₀.symm]
          · by_cases hsj : s = j₀
            · subst hsj; simp [B'_mat, h₀.symm]
            · have hs2 : 2 ≤ s.1 := by
                have h1 : s.1 ≠ 0 := fun h => hsi (Fin.ext h)
                have h2 : s.1 ≠ 1 := fun h => hsj (Fin.ext h)
                omega
              rw [hfix j₀ s (Or.inr (by omega)), if_neg (Ne.symm hsj)]
              simp [hri, hsi, hsj]
        · have hr2 : 2 ≤ r.1 := by
            have h1 : r.1 ≠ 0 := fun h => hri (Fin.ext h)
            have h2 : r.1 ≠ 1 := fun h => hrj (Fin.ext h)
            omega
          rw [hfix r s (Or.inl (by omega))]
          by_cases hsi : s = i₀
          · subst hsi; simp [hri, hrj]
          · by_cases hsj : s = j₀
            · subst hsj; simp [hri, hrj, hsi]
            · by_cases hrs : r = s
              · subst hrs; simp [hri, hrj]
              · simp [hri, hrj, hsi, hsj, hrs]
    have hdet := A'.2
    rw [hA'_eq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hdet
    exact hdet
  let B' : SpecialLinearGroup (Fin 2) ℤ := ⟨B'_mat, hB'_det⟩
  have hB'_Gamma : B' ∈ Gamma 2 q := by
    rw [mem_Gamma_iff]; intro a b
    have hA' := mem_Gamma_iff.mp hA'_Gamma
    fin_cases a <;> fin_cases b
    · simpa [B', B'_mat] using hA' i₀ i₀
    · simpa [B', B'_mat, h₀] using hA' i₀ j₀
    · simpa [B', B'_mat, h₀.symm] using hA' j₀ i₀
    · simpa [B', B'_mat] using hA' j₀ j₀
  have hA'_embed : A' = embedPair m i₀ j₀ h₀ B' := by
    ext r s; rw [embedPair_apply_eq]
    by_cases hri : r = i₀
    · subst hri; by_cases hsi : s = i₀
      · subst hsi; simp [B', B'_mat]
      · by_cases hsj : s = j₀
        · subst hsj; simp [B', B'_mat, h₀.symm]
        · have hs2 : 2 ≤ s.1 := by
            have h1 : s.1 ≠ 0 := fun h => hsi (Fin.ext h)
            have h2 : s.1 ≠ 1 := fun h => hsj (Fin.ext h)
            omega
          rw [hfix i₀ s (Or.inr (by omega)), if_neg (Ne.symm hsi)]; simp [hsi, hsj]
    · by_cases hrj : r = j₀
      · subst hrj; by_cases hsi : s = i₀
        · subst hsi; simp [B', B'_mat, h₀.symm]
        · by_cases hsj : s = j₀
          · subst hsj; simp [B', B'_mat, h₀.symm]
          · have hs2 : 2 ≤ s.1 := by
              have h1 : s.1 ≠ 0 := fun h => hsi (Fin.ext h)
              have h2 : s.1 ≠ 1 := fun h => hsj (Fin.ext h)
              omega
            rw [hfix j₀ s (Or.inr (by omega)), if_neg (Ne.symm hsj)]; simp [hri, hsi, hsj]
      · have hr2 : 2 ≤ r.1 := by
          have h1 : r.1 ≠ 0 := fun h => hri (Fin.ext h)
          have h2 : r.1 ≠ 1 := fun h => hrj (Fin.ext h)
          omega
        rw [hfix r s (Or.inl (by omega))]; simp [hri, hrj]
  refine ⟨B * B', (Gamma 2 q).mul_mem hB_Gamma hB'_Gamma, ?_⟩
  rw [hπA, hA'_embed, map_mul, map_mul]

/-- Step 2: For `m ≥ 3`, any homomorphism from a finite-index subgroup of `SL_m(ℤ)` to `ℤ` is trivial. -/
lemma sl_hom_int_trivial {m : ℕ} (hm : 3 ≤ m)
    (L : Subgroup (SpecialLinearGroup (Fin m) ℤ)) [L.FiniteIndex]
    (φ : L →* Multiplicative ℤ) (x : L) :
    φ x = 1 := by
  let K : Subgroup (SpecialLinearGroup (Fin m) ℤ) := L.normalCore
  have hK_fin : K.FiniteIndex := L.finiteIndex_normalCore
  let d : ℕ := K.index
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := K))
  let q : ℕ := 2 * d ^ 2
  have hq_ge2 : 2 ≤ q := by dsimp [q]; nlinarith
  have : NeZero q := ⟨by omega⟩
  let ψ : K →* Multiplicative ℤ := φ.comp (Subgroup.inclusion (Subgroup.normalCore_le L))
  let M : Subgroup (SpecialLinearGroup (Fin m) ℤ) := ψ.ker.map K.subtype
  -- Show N = normalElemSubgroup m q ≤ M
  have hNM : normalElemSubgroup m q ≤ M := by
    rw [normalElemSubgroup, Subgroup.closure_le]
    rintro y ⟨g, i, j, hij, rfl⟩
    obtain ⟨k, hki, hkj⟩ := exists_third_index hm i j
    let u0 : SpecialLinearGroup (Fin m) ℤ := g * elemSL i k hki.symm 1 * g⁻¹
    let v0 : SpecialLinearGroup (Fin m) ℤ := g * elemSL k j hkj 2 * g⁻¹
    have hu : u0 ^ d ∈ K := Subgroup.pow_index_mem K u0
    have hv : v0 ^ d ∈ K := Subgroup.pow_index_mem K v0
    have hu_eq : u0 ^ d = g * elemSL i k hki.symm (d : ℤ) * g⁻¹ := by
      dsimp [u0]; rw [conj_pow, elemSL_pow, mul_one]
    have hv_eq : v0 ^ d = g * elemSL k j hkj (2 * (d : ℤ)) * g⁻¹ := by
      dsimp [v0]; rw [conj_pow, elemSL_pow, mul_comm (d : ℤ) 2]
    have hcomm : (u0 ^ d) * (v0 ^ d) * (u0 ^ d)⁻¹ * (v0 ^ d)⁻¹ =
        g * elemSL i j hij (q : ℤ) * g⁻¹ := by
      rw [hu_eq, hv_eq]
      have hconj_comm : ∀ a b : SpecialLinearGroup (Fin m) ℤ,
          (g * a * g⁻¹) * (g * b * g⁻¹) * (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹)⁻¹ =
            g * (a * b * a⁻¹ * b⁻¹) * g⁻¹ := by
        intro a b; group
      rw [hconj_comm, elemSL_commutator i k j hki.symm hkj hij]
      rw [show (d : ℤ) * (2 * (d : ℤ)) = (q : ℤ) by dsimp [q]; ring]
    have hmemK : g * elemSL i j hij (q : ℤ) * g⁻¹ ∈ K := by
      rw [← hcomm]
      exact K.mul_mem (K.mul_mem (K.mul_mem hu hv) (K.inv_mem hu)) (K.inv_mem hv)
    refine ⟨⟨g * elemSL i j hij (q : ℤ) * g⁻¹, hmemK⟩, ?_, rfl⟩
    change ψ ⟨g * elemSL i j hij (q : ℤ) * g⁻¹, hmemK⟩ = 1
    have heqK : (⟨g * elemSL i j hij (q : ℤ) * g⁻¹, hmemK⟩ : K) =
        ⟨u0 ^ d, hu⟩ * ⟨v0 ^ d, hv⟩ * (⟨u0 ^ d, hu⟩)⁻¹ * (⟨v0 ^ d, hv⟩)⁻¹ := by
      apply Subtype.ext; exact hcomm.symm
    rw [heqK, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_comm (ψ ⟨u0 ^ d, hu⟩) (ψ ⟨v0 ^ d, hv⟩), mul_assoc, mul_assoc,
      mul_inv_cancel_left, mul_inv_cancel]
  -- Now take x : L; let s = (Gamma m q).index > 0; then x ^ (d * s) ∈ Gamma m q
  have hG_fin : (Gamma m q).FiniteIndex := Gamma_finiteIndex m q
  let s : ℕ := (Gamma m q).index
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := Gamma m q))
  have hx_G : x.1 ^ s ∈ Gamma m q := Subgroup.pow_index_mem (Gamma m q) x.1
  let π := QuotientGroup.mk' (normalElemSubgroup m q)
  obtain ⟨B, hB_Gamma, hπx⟩ := Gamma_eq_embedPair_mod_N hm hq_ge2 (x.1 ^ s) hx_G
  obtain ⟨r, hr_pos, hr_pow⟩ :=
    embedPair_torsion_mod_N hm hq_ge2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this) hB_Gamma
  have hx_N : (x.1 ^ s) ^ r ∈ normalElemSubgroup m q := by
    have h1 : π ((x.1 ^ s) ^ r) = 1 := by rw [map_pow, hπx, hr_pow]
    exact (QuotientGroup.eq_one_iff _).mp h1
  have hx_M : x.1 ^ (s * r) ∈ M := by
    rw [pow_mul]; exact hNM hx_N
  rcases hx_M with ⟨⟨y, hyK⟩, hyker, hy_eq⟩
  dsimp at hy_eq
  have hφ_pow : (φ x) ^ (s * r) = 1 := by
    rw [← map_pow]
    have heqL : x ^ (s * r) = ⟨y, Subgroup.normalCore_le L hyK⟩ := by
      apply Subtype.ext; exact hy_eq.symm
    rw [heqL]
    exact hyker
  have hadd : (s * r) • Multiplicative.toAdd (φ x) = 0 := by
    have := congrArg Multiplicative.toAdd hφ_pow
    simpa using this
  have hzero_add : Multiplicative.toAdd (φ x) = 0 := by
    rw [nsmul_eq_mul] at hadd
    have hsr : ((s * r : ℕ) : ℤ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hadd).resolve_left hsr
  exact Multiplicative.toAdd.injective (by simpa using hzero_add)


end SLHomTrivial


/-! ### Piece 3A: Sanov's Theorem (`F₂ ≤ SL₂(ℤ)` of finite index) -/

def sanovA : SpecialLinearGroup (Fin 2) ℤ := elemSL 0 1 (by decide) 2
def sanovB : SpecialLinearGroup (Fin 2) ℤ := elemSL 1 0 (by decide) 2

def sanovHom : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℤ :=
  FreeGroup.lift ![sanovA, sanovB]

/-- Group a list of signed generators in `Fin 2 × Bool` into alternating power blocks `(g, k)`. -/
def toBlocks : List (Fin 2 × Bool) → List (Fin 2 × ℤ)
  | [] => []
  | (g, b) :: rest =>
    let s : ℤ := if b then 1 else -1
    match toBlocks rest with
    | [] => [(g, s)]
    | (g', k) :: tl =>
      if g = g' then (g, s + k) :: tl
      else (g, s) :: (g', k) :: tl

lemma toBlocks_eval (l : List (Fin 2 × Bool)) :
    sanovHom (FreeGroup.mk l) =
      (toBlocks l).foldr (fun p acc => (if p.1 = 0 then sanovA else sanovB) ^ p.2 * acc) 1 := by
  induction l with
  | nil => change sanovHom 1 = 1; exact map_one sanovHom
  | cons hd tl ih =>
    rcases hd with ⟨g, b⟩
    have hcons : FreeGroup.mk ((g, b) :: tl) =
        (if b then FreeGroup.of g else (FreeGroup.of g)⁻¹) * FreeGroup.mk tl := by
      cases b <;> rfl
    rw [hcons, map_mul, ih]
    have hgen : sanovHom (if b then FreeGroup.of g else (FreeGroup.of g)⁻¹) =
        (if g = 0 then sanovA else sanovB) ^ (if b then (1 : ℤ) else -1) := by
      fin_cases g <;> cases b <;> simp [sanovHom]
    rw [hgen]
    dsimp only [toBlocks]
    cases htb : toBlocks tl with
    | nil => simp only [List.foldr_cons, List.foldr_nil, mul_one]
    | cons p rest =>
      rcases p with ⟨g', k⟩
      by_cases hgg' : g = g'
      · subst hgg'
        simp only [↓reduceIte, List.foldr_cons, zpow_add, mul_assoc]
      · simp only [hgg', ↓reduceIte, List.foldr_cons]

/-- Invariant on `toBlocks` of a reduced word: all exponents are nonzero, adjacent generators differ,
and the head generator matches the head of the list. -/
lemma toBlocks_props : ∀ (l : List (Fin 2 × Bool)), FreeGroup.IsReduced l →
    (∀ p ∈ toBlocks l, p.2 ≠ 0) ∧
    (toBlocks l).IsChain (fun p q => p.1 ≠ q.1) ∧
    (∀ g b tl, l = (g, b) :: tl →
      ∃ k rest, toBlocks l = (g, k) :: rest ∧ (b = true → 0 < k) ∧ (b = false → k < 0))
  | [], _ => by simp [toBlocks]
  | [(g, b)], _ => by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; simp [toBlocks] at hp; rcases hp with rfl; cases b <;> simp
    · simp [toBlocks]
    · intro g' b' tl heq
      cases heq
      refine ⟨if b then 1 else -1, [], rfl, ?_, ?_⟩ <;> (intro hb; subst hb; simp)
  | (g₁, b₁) :: (g₂, b₂) :: tl, hred => by
    have hred_tl : FreeGroup.IsReduced ((g₂, b₂) :: tl) := by
      simpa [FreeGroup.IsReduced] using (List.isChain_cons_cons.mp hred).2
    have hhead_ne : ¬ (g₁ = g₂ ∧ (!b₁) = b₂) := by
      have h1 := (List.isChain_cons_cons.mp hred).1
      simpa using h1
    obtain ⟨hnz, hchain, hhead⟩ := toBlocks_props ((g₂, b₂) :: tl) hred_tl
    obtain ⟨k₂, rest, htb, hpos, hneg⟩ := hhead g₂ b₂ tl rfl
    have htb_step : toBlocks ((g₁, b₁) :: (g₂, b₂) :: tl) =
        if g₁ = g₂ then (g₁, (if b₁ then (1 : ℤ) else -1) + k₂) :: rest
        else (g₁, if b₁ then (1 : ℤ) else -1) :: (g₂, k₂) :: rest := by
      conv_lhs => unfold toBlocks
      rw [htb]
    rw [htb_step]
    by_cases hg : g₁ = g₂
    · subst hg
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      subst hb
      have hk_sign : (b₁ = true → 0 < (if b₁ then (1 : ℤ) else -1) + k₂) ∧
          (b₁ = false → (if b₁ then (1 : ℤ) else -1) + k₂ < 0) := by
        cases b₁
        · exact ⟨by simp, fun _ => by simp; have := hneg rfl; omega⟩
        · exact ⟨fun _ => by simp; have := hpos rfl; omega, by simp⟩
      have hsum_ne : (if b₁ then (1 : ℤ) else -1) + k₂ ≠ 0 := by
        cases b₁
        · have := hk_sign.2 rfl; omega
        · have := hk_sign.1 rfl; omega
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hprest
        · exact hsum_ne
        · exact hnz p (by rw [htb]; exact List.mem_cons_of_mem _ hprest)
      · rw [htb] at hchain
        cases rest with
        | nil => simp
        | cons r rs =>
          rw [List.isChain_cons_cons] at hchain ⊢
          exact ⟨hchain.1, hchain.2⟩
      · intro g' b' tl' heq
        cases heq
        exact ⟨(if b₁ then 1 else -1) + k₂, rest, by simp, hk_sign.1, hk_sign.2⟩
    · simp only [hg, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · cases b₁ <;> simp
        · exact hnz p (by rw [htb]; exact List.mem_cons.mpr hp')
      · rw [htb] at hchain
        exact List.isChain_cons_cons.mpr ⟨hg, hchain⟩
      · intro g' b' tl' heq
        cases heq
        refine ⟨if b₁ then 1 else -1, (g₂, k₂) :: rest, by simp, ?_, ?_⟩ <;>
          (intro hb; subst hb; simp)

/-- Ping-Pong step on `ℤ × ℤ`. -/
def matAct (M : SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M.1 0 0 * v.1 + M.1 0 1 * v.2, M.1 1 0 * v.1 + M.1 1 1 * v.2)

lemma matAct_mul (M N : SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) :
    matAct (M * N) v = matAct M (matAct N v) := by
  simp only [matAct, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

lemma matAct_one (v : ℤ × ℤ) : matAct 1 v = v := by
  simp [matAct]

lemma matAct_sanovA_zpow (k : ℤ) (v : ℤ × ℤ) :
    matAct (sanovA ^ k) v = (v.1 + 2 * k * v.2, v.2) := by
  dsimp [sanovA]
  rw [elemSL_zpow]
  simp only [matAct, elemSL_coe, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, Fin.isValue, Prod.mk.injEq]
  constructor
  · simp only [Fin.reduceEq, ↓reduceIte, and_true, and_false, add_zero, zero_add, one_mul]
    ring
  · simp only [Fin.reduceEq, ↓reduceIte, and_false, false_and, add_zero, zero_add, one_mul, zero_mul]

lemma matAct_sanovB_zpow (k : ℤ) (v : ℤ × ℤ) :
    matAct (sanovB ^ k) v = (v.1, 2 * k * v.1 + v.2) := by
  dsimp [sanovB]
  rw [elemSL_zpow]
  simp only [matAct, elemSL_coe, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, Fin.isValue, Prod.mk.injEq]
  constructor
  · simp only [Fin.reduceEq, ↓reduceIte, and_false, false_and, add_zero, one_mul, zero_mul]
  · simp only [Fin.reduceEq, ↓reduceIte, and_true, and_false, add_zero, zero_add, one_mul]
    ring

lemma pingpong_blocks : ∀ (bs : List (Fin 2 × ℤ)),
    bs ≠ [] → (∀ p ∈ bs, p.2 ≠ 0) → bs.IsChain (fun p q => p.1 ≠ q.1) →
    ∃ v : ℤ × ℤ,
      let M := bs.foldr (fun p acc => (if p.1 = 0 then sanovA else sanovB) ^ p.2 * acc) 1
      let w := matAct M v
      (|v.1| + |v.2| < |w.1| + |w.2|) ∧
      (match bs.head! with | (0, _) => |w.2| < |w.1| | (_, _) => |w.1| < |w.2|)
  | [], hne, _, _ => (hne rfl).elim
  | [(g, k)], _, hnz, _ => by
    have hk : k ≠ 0 := hnz (g, k) (by simp)
    have h1 : 1 < 2 * |k| := by
      rcases lt_or_gt_of_ne hk with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    fin_cases g
    · refine ⟨(0, 1), ?_⟩
      change |0| + |1| < |(matAct (sanovA ^ k * 1) (0, 1)).1| + |(matAct (sanovA ^ k * 1) (0, 1)).2| ∧
        |(matAct (sanovA ^ k * 1) (0, 1)).2| < |(matAct (sanovA ^ k * 1) (0, 1)).1|
      rw [mul_one, matAct_sanovA_zpow]
      norm_num; exact ⟨hk, h1⟩
    · refine ⟨(1, 0), ?_⟩
      change |1| + |0| < |(matAct (sanovB ^ k * 1) (1, 0)).1| + |(matAct (sanovB ^ k * 1) (1, 0)).2| ∧
        |(matAct (sanovB ^ k * 1) (1, 0)).1| < |(matAct (sanovB ^ k * 1) (1, 0)).2|
      rw [mul_one, matAct_sanovB_zpow]
      norm_num; exact ⟨hk, h1⟩
  | (g₁, k₁) :: (g₂, k₂) :: rest, _, hnz, hchain => by
    have hne_tl : (g₂, k₂) :: rest ≠ [] := List.cons_ne_nil _ _
    have hnz_tl : ∀ p ∈ (g₂, k₂) :: rest, p.2 ≠ 0 := fun p hp => hnz p (List.mem_cons_of_mem _ hp)
    have hchain_tl : ((g₂, k₂) :: rest).IsChain (fun p q => p.1 ≠ q.1) :=
      (List.isChain_cons_cons.mp hchain).2
    have hgg : g₁ ≠ g₂ := (List.isChain_cons_cons.mp hchain).1
    have hk₁ : k₁ ≠ 0 := hnz (g₁, k₁) (List.mem_cons_self)
    obtain ⟨v, hlt, hdom⟩ := pingpong_blocks ((g₂, k₂) :: rest) hne_tl hnz_tl hchain_tl
    refine ⟨v, ?_⟩
    set M₀ := ((g₂, k₂) :: rest).foldr
      (fun p acc => (if p.1 = 0 then sanovA else sanovB) ^ p.2 * acc) 1
    set w₀ := matAct M₀ v
    change |v.1| + |v.2| < |w₀.1| + |w₀.2| at hlt
    have h2k : 2 ≤ |2 * k₁| := by
      rcases lt_or_gt_of_ne hk₁ with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    fin_cases g₁ <;> fin_cases g₂
    · exact (hgg rfl).elim
    · change |w₀.1| < |w₀.2| at hdom
      change |v.1| + |v.2| < |(matAct (sanovA ^ k₁ * M₀) v).1| + |(matAct (sanovA ^ k₁ * M₀) v).2| ∧
        |(matAct (sanovA ^ k₁ * M₀) v).2| < |(matAct (sanovA ^ k₁ * M₀) v).1|
      rw [matAct_mul, matAct_sanovA_zpow]
      have htri : |2 * k₁ * w₀.2| - |w₀.1| ≤ |w₀.1 + 2 * k₁ * w₀.2| := by
        have := abs_sub_abs_le_abs_sub (2 * k₁ * w₀.2) (-w₀.1)
        simp only [abs_neg, sub_neg_eq_add, add_comm] at this
        linarith
      have hmul : 2 * |w₀.2| ≤ |2 * k₁ * w₀.2| := by
        rw [abs_mul]; nlinarith [abs_nonneg w₀.2]
      constructor <;> linarith
    · change |w₀.2| < |w₀.1| at hdom
      change |v.1| + |v.2| < |(matAct (sanovB ^ k₁ * M₀) v).1| + |(matAct (sanovB ^ k₁ * M₀) v).2| ∧
        |(matAct (sanovB ^ k₁ * M₀) v).1| < |(matAct (sanovB ^ k₁ * M₀) v).2|
      rw [matAct_mul, matAct_sanovB_zpow]
      have htri : |2 * k₁ * w₀.1| - |w₀.2| ≤ |2 * k₁ * w₀.1 + w₀.2| := by
        have := abs_sub_abs_le_abs_sub (2 * k₁ * w₀.1) (-w₀.2)
        simp only [abs_neg, sub_neg_eq_add] at this
        linarith
      have hmul : 2 * |w₀.1| ≤ |2 * k₁ * w₀.1| := by
        rw [abs_mul]; nlinarith [abs_nonneg w₀.1]
      constructor <;> linarith
    · exact (hgg rfl).elim

lemma sanovHom_injective : Function.Injective sanovHom := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  have hw_ne : FreeGroup.toWord x ≠ [] := by
    intro hemp
    apply hne
    rw [← FreeGroup.mk_toWord (x := x), hemp]; rfl
  have hred : FreeGroup.IsReduced (FreeGroup.toWord x) := FreeGroup.isReduced_toWord
  obtain ⟨hnz, hchain, hhead⟩ := toBlocks_props (FreeGroup.toWord x) hred
  have hbs_ne : toBlocks (FreeGroup.toWord x) ≠ [] := by
    cases hw : FreeGroup.toWord x with
    | nil => exact (hw_ne hw).elim
    | cons hd tl =>
      rcases hd with ⟨g, b⟩
      obtain ⟨k, rest, htb, _, _⟩ := hhead g b tl hw
      rw [← hw, htb]; exact List.cons_ne_nil _ _
  obtain ⟨v, hlt, _⟩ := pingpong_blocks (toBlocks (FreeGroup.toWord x)) hbs_ne hnz hchain
  have heval : sanovHom x =
      (toBlocks (FreeGroup.toWord x)).foldr
        (fun p acc => (if p.1 = 0 then sanovA else sanovB) ^ p.2 * acc) 1 := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
    exact toBlocks_eval (FreeGroup.toWord x)
  change |v.1| + |v.2| < |(matAct _ v).1| + |(matAct _ v).2| at hlt
  rw [← heval, hx, matAct_one] at hlt
  exact lt_irrefl _ hlt

/-- Every `M ∈ Γ(2, 2)` lies in `sanovHom.range` or `-M ∈ sanovHom.range`. -/
lemma mem_Gamma2_sanov_or_neg :
    ∀ M ∈ Gamma 2 2, M ∈ sanovHom.range ∨ -M ∈ sanovHom.range := by
  have hind : ∀ n : ℕ, ∀ M ∈ Gamma 2 2, (M.1 0 0).natAbs + (M.1 0 1).natAbs ≤ n →
      M ∈ sanovHom.range ∨ -M ∈ sanovHom.range := by
    intro n
    induction n with
    | zero =>
      intro M hM hle
      have h00 : M.1 0 0 = 0 := Int.natAbs_eq_zero.mp (by omega)
      have h01 : M.1 0 1 = 0 := Int.natAbs_eq_zero.mp (by omega)
      have hdet := M.2; rw [Matrix.det_fin_two, h00, h01] at hdet; norm_num at hdet
    | succ n ih =>
      intro M hM hle
      have hA_mem : sanovA ∈ sanovHom.range := ⟨FreeGroup.of 0, by simp [sanovHom]⟩
      have hB_mem : sanovB ∈ sanovHom.range := ⟨FreeGroup.of 1, by simp [sanovHom]⟩
      have hA_G : sanovA ∈ Gamma 2 2 := by
        rw [mem_Gamma_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [sanovA, elemSL, Matrix.transvection]
      have hB_G : sanovB ∈ Gamma 2 2 := by
        rw [mem_Gamma_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [sanovB, elemSL, Matrix.transvection]
      set a : ℤ := M.1 0 0
      set b : ℤ := M.1 0 1
      have ha_odd : (2 : ℤ) ∣ a - 1 := by simpa [a] using (mem_Gamma_iff.mp hM) 0 0
      have hb_even : (2 : ℤ) ∣ b := by simpa [b] using (mem_Gamma_iff.mp hM) 0 1
      have hc_even : (2 : ℤ) ∣ M.1 1 0 := by simpa using (mem_Gamma_iff.mp hM) 1 0
      have hdet : a * M.1 1 1 - b * M.1 1 0 = 1 := by
        have := M.2; rwa [Matrix.det_fin_two] at this
      by_cases hb0 : b = 0
      · rw [hb0, zero_mul, sub_zero] at hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
        · left
          rcases hc_even with ⟨k, hk⟩
          have hMeq : M = sanovB ^ k := by
            dsimp [sanovB]; rw [elemSL_zpow]
            ext i j
            simp only [elemSL_coe, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
              Matrix.single_apply]
            fin_cases i <;> fin_cases j <;> simp [a, b] at ha1 hb0 hd1 hk ⊢ <;> linarith
          rw [hMeq]; exact Subgroup.zpow_mem _ hB_mem k
        · right
          rcases hc_even with ⟨k, hk⟩
          have hMeq : -M = sanovB ^ (-k) := by
            dsimp [sanovB]; rw [elemSL_zpow]
            ext i j
            simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, elemSL_coe,
              Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
            fin_cases i <;> fin_cases j <;> simp [a, b] at ha1 hb0 hd1 hk ⊢ <;> linarith
          rw [hMeq]; exact Subgroup.zpow_mem _ hB_mem (-k)
      · have hab_ne : a.natAbs ≠ b.natAbs := by
          intro heq
          rcases ha_odd with ⟨ka, hka⟩
          rcases hb_even with ⟨kb, hkb⟩
          have hsq : a * a = b * b := by
            have := congrArg (fun x : ℕ => (x : ℤ) * (x : ℤ)) heq
            simpa [Int.natAbs_mul_self] using this
          have hmod : (a * a) % 2 = (b * b) % 2 := congrArg (· % 2) hsq
          omega
        by_cases hlt : a.natAbs < b.natAbs
        · have ha_ne : a ≠ 0 := by
            intro ha0; rcases ha_odd with ⟨ka, hka⟩; omega
          let sgn : ℤ := if 0 < a * b then -1 else 1
          let M' := M * sanovA ^ sgn
          have hM'_G : M' ∈ Gamma 2 2 :=
            (Gamma 2 2).mul_mem hM ((Gamma 2 2).zpow_mem hA_G sgn)
          have hM'00 : M'.1 0 0 = a := by
            dsimp [M', sanovA]; rw [elemSL_zpow]
            simp only [elemSL_coe, mul_transvection_apply]
            simp [a]
          have hM'01 : M'.1 0 1 = b + 2 * sgn * a := by
            dsimp [M', sanovA]; rw [elemSL_zpow]
            simp only [elemSL_coe, mul_transvection_apply]
            simp [a, b]; ring
          have hdec : (b + 2 * sgn * a).natAbs < b.natAbs := by
            dsimp [sgn]
            split_ifs with hpos
            · have : |b + 2 * (-1) * a| < |b| := by
                rcases lt_or_gt_of_ne ha_ne with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
                · rw [abs_of_neg hb, abs_lt]; constructor <;> (have := (by simpa [Int.natCast_natAbs] using Int.ofNat_lt.mpr hlt : |a| < |b|); rw [abs_of_neg ha, abs_of_neg hb] at this; linarith)
                · nlinarith
                · nlinarith
                · rw [abs_of_pos hb, abs_lt]; constructor <;> (have := (by simpa [Int.natCast_natAbs] using Int.ofNat_lt.mpr hlt : |a| < |b|); rw [abs_of_pos ha, abs_of_pos hb] at this; linarith)
              exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using this)
            · have : |b + 2 * 1 * a| < |b| := by
                rcases lt_or_gt_of_ne ha_ne with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
                · nlinarith
                · rw [abs_of_pos hb, abs_lt]; constructor <;> (have := (by simpa [Int.natCast_natAbs] using Int.ofNat_lt.mpr hlt : |a| < |b|); rw [abs_of_neg ha, abs_of_pos hb] at this; linarith)
                · rw [abs_of_neg hb, abs_lt]; constructor <;> (have := (by simpa [Int.natCast_natAbs] using Int.ofNat_lt.mpr hlt : |a| < |b|); rw [abs_of_pos ha, abs_of_neg hb] at this; linarith)
                · nlinarith
              exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using this)
          have hM'_res := ih M' hM'_G (by rw [hM'00, hM'01]; omega)
          rcases hM'_res with h1 | h2
          · left
            have : M = M' * sanovA ^ (-sgn) := by dsimp [M']; rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
            rw [this]; exact Subgroup.mul_mem _ h1 (Subgroup.zpow_mem _ hA_mem _)
          · right
            have : -M = (-M') * sanovA ^ (-sgn) := by
              dsimp [M']
              ext i j
              simp only [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul, Matrix.neg_mul]
              congr 1
              have hEq : M = M * sanovA ^ sgn * sanovA ^ (-sgn) := by
                rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
              exact congrFun (congrFun (congrArg (fun X : SpecialLinearGroup (Fin 2) ℤ => X.1) hEq) i) j
            rw [this]; exact Subgroup.mul_mem _ h2 (Subgroup.zpow_mem _ hA_mem _)
        · have hgt : b.natAbs < a.natAbs := by omega
          have ha_ne : a ≠ 0 := by intro ha0; rw [ha0] at hgt; simp at hgt
          let sgn : ℤ := if 0 < a * b then -1 else 1
          let M' := M * sanovB ^ sgn
          have hM'_G : M' ∈ Gamma 2 2 :=
            (Gamma 2 2).mul_mem hM ((Gamma 2 2).zpow_mem hB_G sgn)
          have hM'00 : M'.1 0 0 = a + 2 * sgn * b := by
            dsimp [M', sanovB]; rw [elemSL_zpow]
            simp only [elemSL_coe, mul_transvection_apply]
            simp [a, b]; ring
          have hM'01 : M'.1 0 1 = b := by
            dsimp [M', sanovB]; rw [elemSL_zpow]
            simp only [elemSL_coe, mul_transvection_apply]
            simp [b]
          have hdec : (a + 2 * sgn * b).natAbs < a.natAbs := by
            dsimp [sgn]
            split_ifs with hpos
            · have : |a + 2 * (-1) * b| < |a| := by
                rcases lt_or_gt_of_ne ha_ne with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
                · rw [abs_of_neg ha, abs_lt]; constructor <;> (have := (by simpa [Int.natCast_natAbs] using Int.ofNat_lt.mpr hgt : |b| < |a|); rw [abs_of_neg ha, abs_of_neg hb] at this; linarith)
                · nlinarith
                · nlinarith
                · rw [abs_of_pos ha, abs_lt]; constructor <;> (have := (by simpa [Int.natCast_natAbs] using Int.ofNat_lt.mpr hgt : |b| < |a|); rw [abs_of_pos ha, abs_of_pos hb] at this; linarith)
              exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using this)
            · have : |a + 2 * 1 * b| < |a| := by
                rcases lt_or_gt_of_ne ha_ne with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
                · nlinarith
                · rw [abs_of_neg ha, abs_lt]; constructor <;> (have := (by simpa [Int.natCast_natAbs] using Int.ofNat_lt.mpr hgt : |b| < |a|); rw [abs_of_neg ha, abs_of_pos hb] at this; linarith)
                · rw [abs_of_pos ha, abs_lt]; constructor <;> (have := (by simpa [Int.natCast_natAbs] using Int.ofNat_lt.mpr hgt : |b| < |a|); rw [abs_of_pos ha, abs_of_neg hb] at this; linarith)
                · nlinarith
              exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using this)
          have hM'_res := ih M' hM'_G (by rw [hM'00, hM'01]; omega)
          rcases hM'_res with h1 | h2
          · left
            have : M = M' * sanovB ^ (-sgn) := by dsimp [M']; rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
            rw [this]; exact Subgroup.mul_mem _ h1 (Subgroup.zpow_mem _ hB_mem _)
          · right
            have : -M = (-M') * sanovB ^ (-sgn) := by
              dsimp [M']
              ext i j
              simp only [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_mul, Matrix.neg_mul]
              congr 1
              have hEq : M = M * sanovB ^ sgn * sanovB ^ (-sgn) := by
                rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
              exact congrFun (congrFun (congrArg (fun X : SpecialLinearGroup (Fin 2) ℤ => X.1) hEq) i) j
            rw [this]; exact Subgroup.mul_mem _ h2 (Subgroup.zpow_mem _ hB_mem _)
  intro M hM
  exact hind ((M.1 0 0).natAbs + (M.1 0 1).natAbs) M hM le_rfl

lemma sanovHom_range_finiteIndex : sanovHom.range.FiniteIndex := by
  have hG : (Gamma 2 2).FiniteIndex := Gamma_finiteIndex 2 2
  have hneg1_G : (-1 : SpecialLinearGroup (Fin 2) ℤ) ∈ Gamma 2 2 := by
    rw [mem_Gamma_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp
  let K : Subgroup (Gamma 2 2) := sanovHom.range.subgroupOf (Gamma 2 2)
  have hK_fin : K.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff_finite_quotient]
    refine Finite.of_surjective
      (fun b : Bool => ((if b then (⟨-1, hneg1_G⟩ : Gamma 2 2) else (1 : Gamma 2 2) : Gamma 2 2) : Gamma 2 2 ⧸ K)) ?_
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      rcases mem_Gamma2_sanov_or_neg x.1 x.2 with h1 | h2
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, QuotientGroup.eq]
        simpa [K, Subgroup.mem_subgroupOf] using h1
      · refine ⟨true, ?_⟩
        simp only [↓reduceIte, QuotientGroup.eq]
        change (⟨-1, hneg1_G⟩ : Gamma 2 2)⁻¹ * x ∈ K
        have hmem : ((-1 : SpecialLinearGroup (Fin 2) ℤ)⁻¹ * x.1) ∈ sanovHom.range := by
          have : (-1 : SpecialLinearGroup (Fin 2) ℤ)⁻¹ * x.1 = -x.1 := by
            ext i j
            have hinv : (-1 : SpecialLinearGroup (Fin 2) ℤ)⁻¹ = -1 := by
              apply inv_eq_of_mul_eq_one_right; ext a b; simp
            rw [hinv]; simp
          rw [this]; exact h2
        exact hmem
  have hinf : (sanovHom.range ⊓ Gamma 2 2).FiniteIndex := by
    refine ⟨?_⟩
    have hmul := Subgroup.relIndex_mul_index (H := sanovHom.range ⊓ Gamma 2 2) (K := Gamma 2 2) inf_le_right
    have hrel : (sanovHom.range ⊓ Gamma 2 2).relIndex (Gamma 2 2) = K.index := by
      rw [Subgroup.relIndex, show (sanovHom.range ⊓ Gamma 2 2).subgroupOf (Gamma 2 2) = K by
        ext x; simp [K, Subgroup.mem_subgroupOf]]
    rw [hrel] at hmul
    rw [← hmul]
    exact mul_ne_zero hK_fin.index_ne_zero hG.index_ne_zero
  exact @Subgroup.finiteIndex_of_le _ _ _ _ hinf inf_le_left

/-! ### Piece 3B: Stallings Folding + Pigeonhole Conjugation on `F₂` -/

abbrev Letter := Fin 2 × Bool

def invL (x : Letter) : Letter := (x.1, !x.2)

lemma invL_invL (x : Letter) : invL (invL x) = x := by
  rcases x with ⟨g, b⟩; simp [invL]

lemma invL_ne_self (x : Letter) : invL x ≠ x := by
  rcases x with ⟨g, b⟩; cases b <;> simp [invL]

def invWord (w : List Letter) : List Letter := (w.map invL).reverse

def letterVal (x : Letter) : FreeGroup (Fin 2) :=
  if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹

lemma letterVal_invL (x : Letter) : letterVal (invL x) = (letterVal x)⁻¹ := by
  rcases x with ⟨g, b⟩; cases b <;> simp [invL, letterVal]

lemma mk_cons_eq (x : Letter) (w : List Letter) :
    FreeGroup.mk (x :: w) = letterVal x * FreeGroup.mk w := by
  rcases x with ⟨g, b⟩; cases b <;> rfl

lemma mk_append_eq (w₁ w₂ : List Letter) :
    FreeGroup.mk (w₁ ++ w₂) = FreeGroup.mk w₁ * FreeGroup.mk w₂ := by
  induction w₁ with
  | nil => simp
  | cons x tl ih =>
    rw [List.cons_append, mk_cons_eq, mk_cons_eq, ih, mul_assoc]

lemma mk_invWord (w : List Letter) :
    FreeGroup.mk (invWord w) = (FreeGroup.mk w)⁻¹ := by
  induction w with
  | nil => simp [invWord]
  | cons x tl ih =>
    dsimp only [invWord]; rw [List.map_cons, List.reverse_cons, mk_append_eq]
    change FreeGroup.mk (invWord tl) * FreeGroup.mk [invL x] = _
    rw [ih, mk_cons_eq, mk_cons_eq]
    have h1 : FreeGroup.mk ([] : List Letter) = 1 := rfl
    rw [h1, mul_one, letterVal_invL, _root_.mul_inv_rev]

lemma isReduced_iff_not_invL (w : List Letter) :
    FreeGroup.IsReduced w ↔ List.IsChain (fun a b => a ≠ invL b) w := by
  dsimp [FreeGroup.IsReduced]
  rw [List.isChain_iff_getElem, List.isChain_iff_getElem]
  constructor <;> intro h i hi
  · have h' := h i hi
    rcases h1 : w[i] with ⟨g₁, b₁⟩
    rcases h2 : w[i + 1] with ⟨g₂, b₂⟩
    rw [h1, h2] at h'
    simp only [invL, Prod.mk.injEq, not_and] at h' ⊢
    intro hg hb; have := h' hg; subst this; cases b₁ <;> simp at hb
  · have h' := h i hi
    rcases h1 : w[i] with ⟨g₁, b₁⟩
    rcases h2 : w[i + 1] with ⟨g₂, b₂⟩
    rw [h1, h2] at h'
    simp only [invL, Prod.mk.injEq, not_and] at h' ⊢
    intro hg; cases b₁ <;> cases b₂ <;> simp_all

lemma isReduced_append_of {w₁ w₂ : List Letter}
    (h₁ : FreeGroup.IsReduced w₁) (h₂ : FreeGroup.IsReduced w₂)
    (hjoin : ∀ a b, w₁.getLast? = some a → w₂.head? = some b → a ≠ invL b) :
    FreeGroup.IsReduced (w₁ ++ w₂) := by
  rw [isReduced_iff_not_invL] at h₁ h₂ ⊢
  exact List.IsChain.append h₁ h₂ (fun a ha b hb => hjoin a b ha hb)

lemma isReduced_invWord {w : List Letter} (h : FreeGroup.IsReduced w) :
    FreeGroup.IsReduced (invWord w) := by
  rw [isReduced_iff_not_invL] at h ⊢
  rw [invWord, List.isChain_reverse, List.isChain_map]
  refine List.IsChain.imp (fun a b hab => ?_) h
  intro heq
  apply hab
  have h1 : invL b = a := by simpa [invL_invL] using heq
  exact h1.symm

lemma isReduced_replicate (n : ℕ) (x : Letter) : FreeGroup.IsReduced (List.replicate n x) := by
  rw [isReduced_iff_not_invL]
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [List.replicate_succ, List.replicate_succ, List.isChain_cons_cons]
      exact ⟨(invL_ne_self x).symm, by simpa [List.replicate_succ] using ih⟩

lemma toWord_mk_of_isReduced {w : List Letter} (h : FreeGroup.IsReduced w) :
    FreeGroup.toWord (FreeGroup.mk w) = w := by
  rw [FreeGroup.toWord_mk]
  exact FreeGroup.IsReduced.reduce_eq h

/-! ### Folded Stallings Graph on `ℕ` -/

inductive Walk (E : Finset (ℕ × Letter × ℕ)) : ℕ → ℕ → List Letter → Prop
  | nil (u : ℕ) : Walk E u u []
  | cons {u v z : ℕ} {x : Letter} {l : List Letter} :
      (u, x, v) ∈ E → Walk E v z l → Walk E u z (x :: l)

lemma walk_append {E : Finset (ℕ × Letter × ℕ)} {u v z : ℕ} {w₁ w₂ : List Letter}
    (h₁ : Walk E u v w₁) (h₂ : Walk E v z w₂) : Walk E u z (w₁ ++ w₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons he _ ih => exact Walk.cons he (ih h₂)

lemma walk_inv {E : Finset (ℕ × Letter × ℕ)}
    (hsym : ∀ u x v, (u, x, v) ∈ E → (v, invL x, u) ∈ E)
    {u v : ℕ} {w : List Letter} (hw : Walk E u v w) : Walk E v u (invWord w) := by
  induction hw with
  | nil u => exact Walk.nil u
  | cons he _ ih =>
    simp only [invWord, List.map_cons, List.reverse_cons]
    exact walk_append ih (Walk.cons (hsym _ _ _ he) (Walk.nil _))

lemma walk_map {E E' : Finset (ℕ × Letter × ℕ)} (q : ℕ → ℕ)
    (hq : ∀ u x v, (u, x, v) ∈ E → (q u, x, q v) ∈ E')
    {u v : ℕ} {w : List Letter} (hw : Walk E u v w) : Walk E' (q u) (q v) w := by
  induction hw with
  | nil u => exact Walk.nil (q u)
  | cons he _ ih => exact Walk.cons (hq _ _ _ he) ih

lemma walk_mono {E E' : Finset (ℕ × Letter × ℕ)} (hsub : E ⊆ E')
    {u v : ℕ} {w : List Letter} (hw : Walk E u v w) : Walk E' u v w :=
  walk_map id (fun _ _ _ h => hsub h) hw

def Deterministic (E : Finset (ℕ × Letter × ℕ)) : Prop :=
  ∀ u x v₁ v₂, (u, x, v₁) ∈ E → (u, x, v₂) ∈ E → v₁ = v₂

lemma walk_unique_end {E : Finset (ℕ × Letter × ℕ)} (hdet : Deterministic E)
    {u v₁ v₂ : ℕ} {w : List Letter} (h₁ : Walk E u v₁ w) (h₂ : Walk E u v₂ w) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | nil _ => cases h₂; rfl
  | cons he₁ _ ih =>
    cases h₂ with
    | cons he₂ hw₂ =>
      have := hdet _ _ _ _ he₁ he₂
      subst this
      exact ih hw₂

lemma walk_split {E : Finset (ℕ × Letter × ℕ)} {u z : ℕ} {w₁ w₂ : List Letter}
    (h : Walk E u z (w₁ ++ w₂)) : ∃ v, Walk E u v w₁ ∧ Walk E v z w₂ := by
  induction w₁ generalizing u with
  | nil => exact ⟨u, Walk.nil u, h⟩
  | cons x tl ih =>
    cases h with
    | cons he hw =>
      obtain ⟨v, h₁, h₂⟩ := ih hw
      exact ⟨v, Walk.cons he h₁, h₂⟩

lemma walk_step_reduce {E : Finset (ℕ × Letter × ℕ)}
    (hsym : ∀ u x v, (u, x, v) ∈ E → (v, invL x, u) ∈ E)
    (hdet : Deterministic E)
    {u z : ℕ} {w w' : List Letter}
    (hw : Walk E u z w) (hstep : FreeGroup.Red.Step w w') : Walk E u z w' := by
  cases hstep with
  | @not L₁ L₂ x b =>
    obtain ⟨v₁, h₁, hrest⟩ := walk_split hw
    cases hrest with
    | cons he₁ hrest2 =>
      cases hrest2 with
      | cons he₂ h₂ =>
        have he₁_rev := hsym _ (x, b) _ he₁
        have hv_eq := hdet _ (x, !b) _ _ he₁_rev he₂
        subst hv_eq
        exact walk_append h₁ h₂

lemma walk_reduce {E : Finset (ℕ × Letter × ℕ)}
    (hsym : ∀ u x v, (u, x, v) ∈ E → (v, invL x, u) ∈ E)
    (hdet : Deterministic E)
    {u z : ℕ} {w : List Letter} (hw : Walk E u z w) : Walk E u z (FreeGroup.reduce w) := by
  have hgen : ∀ w', FreeGroup.Red w w' → Walk E u z w' := by
    intro w' hred
    induction hred with
    | refl => exact hw
    | tail _ hstep ih => exact walk_step_reduce hsym hdet ih hstep
  exact hgen (FreeGroup.reduce w) FreeGroup.reduce.red

structure ValidGraph (K₀ : Subgroup (FreeGroup (Fin 2))) (S : Finset (FreeGroup (Fin 2)))
    (V : Finset ℕ) (v₀ : ℕ) (E : Finset (ℕ × Letter × ℕ)) : Prop where
  v₀_mem : v₀ ∈ V
  edges_mem : ∀ e ∈ E, e.1 ∈ V ∧ e.2.2 ∈ V
  sym : ∀ u x v, (u, x, v) ∈ E → (v, invL x, u) ∈ E
  reach : ∀ u ∈ V, ∃ w : List Letter, Walk E v₀ u w
  gen_walk : ∀ s ∈ S, ∃ w : List Letter, Walk E v₀ v₀ w ∧ FreeGroup.mk w = s
  rep_exists : ∃ rep : ℕ → FreeGroup (Fin 2), rep v₀ = 1 ∧
    ∀ u x v, (u, x, v) ∈ E → rep u * letterVal x * (rep v)⁻¹ ∈ K₀

lemma validGraph_walk_eval_mem {K₀ : Subgroup (FreeGroup (Fin 2))}
    {rep : ℕ → FreeGroup (Fin 2)} {E : Finset (ℕ × Letter × ℕ)}
    (hrep : ∀ u x v, (u, x, v) ∈ E → rep u * letterVal x * (rep v)⁻¹ ∈ K₀)
    {u v : ℕ} {w : List Letter} (hw : Walk E u v w) :
    rep u * FreeGroup.mk w * (rep v)⁻¹ ∈ K₀ := by
  induction hw with
  | nil u =>
    have h1 : FreeGroup.mk ([] : List Letter) = 1 := rfl
    rw [h1, mul_one, mul_inv_cancel]
    exact K₀.one_mem
  | @cons a b c x l he _ ih =>
    rw [mk_cons_eq]
    have h1 := hrep a x b he
    have heq : rep a * (letterVal x * FreeGroup.mk l) * (rep c)⁻¹ =
        (rep a * letterVal x * (rep b)⁻¹) * (rep b * FreeGroup.mk l * (rep c)⁻¹) := by group
    rw [heq]
    exact K₀.mul_mem h1 ih

/-- Build a bouquet of loops for a finite subset `S ⊆ K₀`. -/
lemma exists_bouquet_valid {K₀ : Subgroup (FreeGroup (Fin 2))} {S : Finset (FreeGroup (Fin 2))}
    (hSK : ∀ s ∈ S, s ∈ K₀) :
    ∃ (V : Finset ℕ) (E : Finset (ℕ × Letter × ℕ)), ValidGraph K₀ S V 0 E := by
  classical
  -- Induct on S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{0}, ∅, ?_⟩
    exact ⟨Finset.mem_singleton_self 0, by simp, by simp,
      fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨[], Walk.nil 0⟩,
      by simp, ⟨fun _ => 1, rfl, by simp⟩⟩
  | @insert s S hs ih =>
    obtain ⟨V, E, hVG⟩ := ih (fun x hx => hSK x (Finset.mem_insert_of_mem hx))
    obtain ⟨rep, hrep0, hrepE⟩ := hVG.rep_exists
    let w := FreeGroup.toWord s
    have hws : FreeGroup.mk w = s := FreeGroup.mk_toWord
    cases hw : w with
    | nil =>
      refine ⟨V, E, hVG.v₀_mem, hVG.edges_mem, hVG.sym, hVG.reach, ?_, ⟨rep, hrep0, hrepE⟩⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | htS
      · exact ⟨[], Walk.nil 0, by rw [← hw, hws]⟩
      · exact hVG.gen_walk t htS
    | cons x₀ tl =>
      -- Allocate fresh vertex IDs starting above max(V)
      let base : ℕ := V.sup id + 1
      have hfresh : ∀ k : ℕ, base + k ∉ V := by
        intro k hmem
        have hle : base + k ≤ V.sup id := Finset.le_sup (f := id) hmem
        omega
      let len := (x₀ :: tl).length
      -- Vertex i along loop: 0 for i = 0 or i = len, else base + i
      let vid : ℕ → ℕ := fun i => if i = 0 ∨ i = len then 0 else base + i
      let newVs : Finset ℕ := (Finset.range len).image vid
      let V' : Finset ℕ := V ∪ newVs
      let fwdEdges : Finset (ℕ × Letter × ℕ) :=
        (Finset.range len).attach.image (fun ⟨i, hi⟩ =>
          (vid i, (x₀ :: tl)[i]'(Finset.mem_range.mp hi), vid (i + 1)))
      let bwdEdges : Finset (ℕ × Letter × ℕ) :=
        fwdEdges.image (fun e => (e.2.2, invL e.2.1, e.1))
      let E' : Finset (ℕ × Letter × ℕ) := E ∪ fwdEdges ∪ bwdEdges
      have hvid_mem : ∀ i ≤ len, vid i ∈ V' := by
        intro i hi
        by_cases h0 : i = 0 ∨ i = len
        · rw [show vid i = 0 by simp [vid, h0]]
          exact Finset.mem_union_left _ hVG.v₀_mem
        · apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
      have hfwd_mem : ∀ i (hi : i < len), (vid i, (x₀ :: tl)[i]'hi, vid (i + 1)) ∈ E' := by
        intro i hi
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_range.mpr hi⟩, Finset.mem_attach _ _, rfl⟩
      have hwalk_prefix : ∀ k (hk : k ≤ len), Walk E' 0 (vid k) ((x₀ :: tl).take k) := by
        intro k
        induction k with
        | zero => intro _; simp [vid]; exact Walk.nil 0
        | succ k ihk =>
          intro hk
          have htake : (x₀ :: tl).take (k + 1) = (x₀ :: tl).take k ++ [(x₀ :: tl)[k]'(by omega)] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
          rw [htake]
          exact walk_append (ihk (by omega)) (Walk.cons (hfwd_mem k (by omega)) (Walk.nil _))
      -- Define rep' extending rep on V and prefix value on fresh vertices
      let rep' : ℕ → FreeGroup (Fin 2) := fun u =>
        if u ∈ V then rep u
        else FreeGroup.mk ((x₀ :: tl).take (u - base))
      have hrep'_V : ∀ u ∈ V, rep' u = rep u := fun u hu => if_pos hu
      have hrep'_vid : ∀ i < len, rep' (vid i) = FreeGroup.mk ((x₀ :: tl).take i) := by
        intro i hi
        by_cases h0 : i = 0
        · subst h0; simp [vid, hrep'_V 0 hVG.v₀_mem, hrep0]; rfl
        · have hne : ¬ (i = 0 ∨ i = len) := by omega
          have hvid_eq : vid i = base + i := by simp [vid, hne]
          rw [hvid_eq]
          dsimp [rep']
          rw [if_neg (hfresh i)]
          have : base + i - base = i := by omega
          rw [this]
      refine ⟨V', E', Finset.mem_union_left _ hVG.v₀_mem, ?_, ?_, ?_, ?_, ⟨rep', ?_, ?_⟩⟩
      · intro e he
        simp only [E', Finset.mem_union] at he
        rcases he with (he | he) | he
        · have := hVG.edges_mem e he
          exact ⟨Finset.mem_union_left _ this.1, Finset.mem_union_left _ this.2⟩
        · rcases Finset.mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
          have hi' := Finset.mem_range.mp hi
          exact ⟨hvid_mem i (by omega), hvid_mem (i + 1) (by omega)⟩
        · rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
          rcases Finset.mem_image.mp he₀ with ⟨⟨i, hi⟩, _, rfl⟩
          have hi' := Finset.mem_range.mp hi
          exact ⟨hvid_mem (i + 1) (by omega), hvid_mem i (by omega)⟩
      · intro u x v he
        simp only [E', Finset.mem_union] at he ⊢
        rcases he with (he | he) | he
        · exact Or.inl (Or.inl (hVG.sym u x v he))
        · exact Or.inr (Finset.mem_image.mpr ⟨(u, x, v), he, rfl⟩)
        · rcases Finset.mem_image.mp he with ⟨⟨u', x', v'⟩, he₀, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl, rfl⟩
          rw [invL_invL]
          exact Or.inl (Or.inr he₀)
      · intro u hu
        rcases Finset.mem_union.mp hu with huV | huNew
        · obtain ⟨w', hw'⟩ := hVG.reach u huV
          exact ⟨w', walk_mono (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) hw'⟩
        · rcases Finset.mem_image.mp huNew with ⟨i, hi, rfl⟩
          exact ⟨(x₀ :: tl).take i, hwalk_prefix i (by have := Finset.mem_range.mp hi; omega)⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS
        · refine ⟨x₀ :: tl, ?_, by rw [← hw, hws]⟩
          have h := hwalk_prefix len le_rfl
          simpa [vid, len] using h
        · obtain ⟨w', hw', hev⟩ := hVG.gen_walk t htS
          exact ⟨w', walk_mono (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) hw', hev⟩
      · rw [hrep'_V 0 hVG.v₀_mem, hrep0]
      · intro u x v he
        have hfwd_ok : ∀ e ∈ fwdEdges, rep' e.1 * letterVal e.2.1 * (rep' e.2.2)⁻¹ ∈ K₀ := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
          have hi' := Finset.mem_range.mp hi
          rw [hrep'_vid i hi']
          by_cases hlast : i + 1 = len
          · have hvid_end : vid (i + 1) = 0 := by simp [vid, hlast]
            dsimp only
            rw [hvid_end, hrep'_V 0 hVG.v₀_mem, hrep0, inv_one, mul_one]
            have hcat : FreeGroup.mk ((x₀ :: tl).take i) * letterVal ((x₀ :: tl)[i]'hi') =
                FreeGroup.mk ((x₀ :: tl).take (i + 1)) := by
              rw [List.take_succ_eq_append_getElem hi', mk_append_eq, mk_cons_eq]
              have h1 : FreeGroup.mk ([] : List Letter) = 1 := rfl
              rw [h1, mul_one]
            rw [hcat, hlast, List.take_length, ← hw, hws]
            exact hSK s (Finset.mem_insert_self s S)
          · rw [hrep'_vid (i + 1) (by omega)]
            have hcat : FreeGroup.mk ((x₀ :: tl).take i) * letterVal ((x₀ :: tl)[i]'hi') =
                FreeGroup.mk ((x₀ :: tl).take (i + 1)) := by
              rw [List.take_succ_eq_append_getElem hi', mk_append_eq, mk_cons_eq]
              have h1 : FreeGroup.mk ([] : List Letter) = 1 := rfl
              rw [h1, mul_one]
            rw [hcat, mul_inv_cancel]
            exact K₀.one_mem
        simp only [E', Finset.mem_union] at he
        rcases he with (he | he) | he
        · have hmem := hVG.edges_mem (u, x, v) he
          rw [hrep'_V u hmem.1, hrep'_V v hmem.2]
          exact hrepE u x v he
        · exact hfwd_ok (u, x, v) he
        · rcases Finset.mem_image.mp he with ⟨⟨u', x', v'⟩, he₀, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl, rfl⟩
          have h1 := hfwd_ok (u', x', v') he₀
          have hinv : rep' v' * letterVal (invL x') * (rep' u')⁻¹ =
              (rep' u' * letterVal x' * (rep' v')⁻¹)⁻¹ := by
            rw [letterVal_invL]; group
          rw [hinv]
          exact K₀.inv_mem h1

/-- Stallings folding: every valid graph folds to a deterministic valid graph. -/
lemma fold_to_deterministic {K₀ : Subgroup (FreeGroup (Fin 2))} {S : Finset (FreeGroup (Fin 2))} :
    ∀ n : ℕ, ∀ (V : Finset ℕ) (v₀ : ℕ) (E : Finset (ℕ × Letter × ℕ)),
      V.card ≤ n → ValidGraph K₀ S V v₀ E →
      ∃ (V' : Finset ℕ) (v₀' : ℕ) (E' : Finset (ℕ × Letter × ℕ)),
        ValidGraph K₀ S V' v₀' E' ∧ Deterministic E' := by
  classical
  intro n
  induction n with
  | zero =>
    intro V v₀ E hcard hVG
    have : 0 < V.card := Finset.card_pos.mpr ⟨v₀, hVG.v₀_mem⟩
    omega
  | succ n ih =>
    intro V v₀ E hcard hVG
    by_cases hdet : Deterministic E
    · exact ⟨V, v₀, E, hVG, hdet⟩
    · simp only [Deterministic, not_forall] at hdet
      rcases hdet with ⟨u, x, v₁, v₂, he₁, he₂, hne⟩
      -- Ensure the removed vertex w_rem ≠ v₀
      have hpair : ∃ keep rem, (u, x, keep) ∈ E ∧ (u, x, rem) ∈ E ∧ keep ≠ rem ∧ rem ≠ v₀ := by
        by_cases h2 : v₂ = v₀
        · exact ⟨v₂, v₁, he₂, he₁, Ne.symm hne, by omega⟩
        · exact ⟨v₁, v₂, he₁, he₂, hne, h2⟩
      rcases hpair with ⟨keep, rem, hkeep, hrem, hkr, hrem_ne⟩
      let q : ℕ → ℕ := fun a => if a = rem then keep else a
      let V' : Finset ℕ := V.erase rem
      let E' : Finset (ℕ × Letter × ℕ) := E.image (fun e => (q e.1, e.2.1, q e.2.2))
      have hrem_V : rem ∈ V := (hVG.edges_mem _ hrem).2
      have hkeep_V : keep ∈ V := (hVG.edges_mem _ hkeep).2
      have hq_mem : ∀ a ∈ V, q a ∈ V' := by
        intro a ha
        dsimp [q, V']
        split_ifs with h
        · exact Finset.mem_erase.mpr ⟨hkr, hkeep_V⟩
        · exact Finset.mem_erase.mpr ⟨h, ha⟩
      have hq_v0 : q v₀ = v₀ := if_neg (Ne.symm hrem_ne)
      have hq_edge : ∀ a y b, (a, y, b) ∈ E → (q a, y, q b) ∈ E' :=
        fun a y b h => Finset.mem_image.mpr ⟨(a, y, b), h, rfl⟩
      obtain ⟨rep, hrep0, hrepE⟩ := hVG.rep_exists
      have hkr_K : rep keep * (rep rem)⁻¹ ∈ K₀ := by
        have h1 := hrepE u x keep hkeep
        have h2 := hrepE u x rem hrem
        have heq : rep keep * (rep rem)⁻¹ =
            (rep u * letterVal x * (rep keep)⁻¹)⁻¹ * (rep u * letterVal x * (rep rem)⁻¹) := by group
        rw [heq]; exact K₀.mul_mem (K₀.inv_mem h1) h2
      have hrep_diff : ∀ a, rep (q a) * (rep a)⁻¹ ∈ K₀ := by
        intro a
        dsimp [q]
        split_ifs with h
        · subst h; exact hkr_K
        · rw [mul_inv_cancel]; exact K₀.one_mem
      have hVG' : ValidGraph K₀ S V' v₀ E' := by
        refine ⟨Finset.mem_erase.mpr ⟨Ne.symm hrem_ne, hVG.v₀_mem⟩, ?_, ?_, ?_, ?_, ⟨rep, hrep0, ?_⟩⟩
        · intro e he
          rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
          have hm := hVG.edges_mem e₀ he₀
          exact ⟨hq_mem _ hm.1, hq_mem _ hm.2⟩
        · intro a y b he
          rcases Finset.mem_image.mp he with ⟨⟨a₀, y₀, b₀⟩, he₀, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl, rfl⟩
          exact Finset.mem_image.mpr ⟨(b₀, invL y₀, a₀), hVG.sym a₀ y₀ b₀ he₀, rfl⟩
        · intro a ha
          have haV : a ∈ V := Finset.mem_of_mem_erase ha
          have hane : a ≠ rem := (Finset.mem_erase.mp ha).1
          obtain ⟨w, hw⟩ := hVG.reach a haV
          refine ⟨w, ?_⟩
          have hwm := walk_map q hq_edge hw
          rw [hq_v0] at hwm; dsimp only [q] at hwm; rw [if_neg hane] at hwm
          exact hwm
        · intro s hs
          obtain ⟨w, hw, hev⟩ := hVG.gen_walk s hs
          refine ⟨w, ?_, hev⟩
          have hwm := walk_map q hq_edge hw
          rwa [hq_v0] at hwm
        · intro a y b he
          rcases Finset.mem_image.mp he with ⟨⟨a₀, y₀, b₀⟩, he₀, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl, rfl⟩
          have h1 := hrep_diff a₀
          have h2 := hrepE a₀ y₀ b₀ he₀
          have h3 := K₀.inv_mem (hrep_diff b₀)
          have heq : rep (q a₀) * letterVal y₀ * (rep (q b₀))⁻¹ =
              (rep (q a₀) * (rep a₀)⁻¹) * (rep a₀ * letterVal y₀ * (rep b₀)⁻¹) *
              (rep (q b₀) * (rep b₀)⁻¹)⁻¹ := by group
          rw [heq]
          exact K₀.mul_mem (K₀.mul_mem h1 h2) h3
      have hcard' : V'.card ≤ n := by
        change (V.erase rem).card ≤ n
        have := Finset.card_erase_lt_of_mem hrem_V
        omega
      exact ih V' v₀ E' hcard' hVG'

/-- Every element `k ∈ Subgroup.closure S` has a closed walk at `v₀`. -/
lemma validGraph_closure_walk {K₀ : Subgroup (FreeGroup (Fin 2))} {S : Finset (FreeGroup (Fin 2))}
    {V : Finset ℕ} {v₀ : ℕ} {E : Finset (ℕ × Letter × ℕ)}
    (hVG : ValidGraph K₀ S V v₀ E) {k : FreeGroup (Fin 2)}
    (hk : k ∈ Subgroup.closure (S : Set (FreeGroup (Fin 2)))) :
    ∃ w : List Letter, Walk E v₀ v₀ w ∧ FreeGroup.mk w = k := by
  induction hk using Subgroup.closure_induction with
  | mem x hx => exact hVG.gen_walk x hx
  | one => exact ⟨[], Walk.nil v₀, rfl⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨w₁, hw₁, he₁⟩ := iha
    obtain ⟨w₂, hw₂, he₂⟩ := ihb
    exact ⟨w₁ ++ w₂, walk_append hw₁ hw₂, by rw [mk_append_eq, he₁, he₂]⟩
  | inv a _ iha =>
    obtain ⟨w, hw, he⟩ := iha
    exact ⟨invWord w, walk_inv hVG.sym hw, by rw [mk_invWord, he]⟩

/-- If `K₀` has infinite index in `F₂`, a deterministic valid graph has a missing outgoing edge. -/
lemma exists_missing_edge {K₀ : Subgroup (FreeGroup (Fin 2))} {S : Finset (FreeGroup (Fin 2))}
    {V : Finset ℕ} {v₀ : ℕ} {E : Finset (ℕ × Letter × ℕ)}
    (hVG : ValidGraph K₀ S V v₀ E) (hinf : ¬ K₀.FiniteIndex) :
    ∃ u ∈ V, ∃ x : Letter, ∀ v, (u, x, v) ∉ E := by
  by_contra hall
  push Not at hall
  obtain ⟨rep, hrep0, hrepE⟩ := hVG.rep_exists
  -- Every word labels a walk from v₀ to some u ∈ V
  have hwalk_all : ∀ w : List Letter, ∃ u ∈ V, Walk E v₀ u w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨v₀, hVG.v₀_mem, Walk.nil v₀⟩
    | append_singleton l x ih =>
      obtain ⟨u, huV, hwu⟩ := ih
      obtain ⟨v, he⟩ := hall u huV x
      exact ⟨v, (hVG.edges_mem _ he).2, walk_append hwu (Walk.cons he (Walk.nil v))⟩
  -- Hence V surjects onto F₂ ⧸ K₀ via u ↦ (rep u)⁻¹ K₀!
  apply hinf
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  refine Finite.of_surjective (fun u : V => (QuotientGroup.mk (rep u.1)⁻¹ : FreeGroup (Fin 2) ⧸ K₀)) ?_
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨u, huV, hwu⟩ := hwalk_all (FreeGroup.toWord g⁻¹)
    refine ⟨⟨u, huV⟩, ?_⟩
    rw [QuotientGroup.eq]
    have hmem := validGraph_walk_eval_mem hrepE hwu
    rw [hrep0, one_mul, FreeGroup.mk_toWord] at hmem
    have heq : ((rep u)⁻¹)⁻¹ * g = (g⁻¹ * (rep u)⁻¹)⁻¹ := by group
    rw [heq]
    exact K₀.inv_mem hmem

/-- Main theorem of Piece 3B: `F₂` has no nontrivial f.g. normal subgroup of a finite-index subgroup
that has infinite index. -/
lemma free2_no_fg_normal_inf_index
    (H₀ K₀ : Subgroup (FreeGroup (Fin 2))) [H₀.FiniteIndex]
    (hnorm : ∀ h ∈ H₀, ∀ k ∈ K₀, h * k * h⁻¹ ∈ K₀)
    (hfg : K₀.FG) (hne : ∃ g ∈ K₀, g ≠ 1) (hinf : ¬ K₀.FiniteIndex) :
    False := by
  classical
  obtain ⟨S, hS_eq⟩ := hfg
  have hSK : ∀ s ∈ S, s ∈ K₀ := fun s hs => by rw [← hS_eq]; exact Subgroup.subset_closure hs
  obtain ⟨V₀, E₀, hVG₀⟩ := exists_bouquet_valid hSK
  obtain ⟨V, v₀, E, hVG, hdet⟩ := fold_to_deterministic V₀.card V₀ 0 E₀ le_rfl hVG₀
  obtain ⟨u, huV, x, hmiss⟩ := exists_missing_edge hVG hinf
  obtain ⟨p₀, hp₀⟩ := hVG.reach u huV
  let p := FreeGroup.reduce p₀
  have hp_walk : Walk E v₀ u p := walk_reduce hVG.sym hdet hp₀
  have hp_red : FreeGroup.IsReduced p := by
    dsimp [p]; rw [← FreeGroup.toWord_mk]; exact FreeGroup.isReduced_toWord
  -- p ++ [x] is reduced!
  have hpx_red : FreeGroup.IsReduced (p ++ [x]) := by
    apply isReduced_append_of hp_red (by simp [FreeGroup.IsReduced])
    intro a b ha hb
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    intro heq
    subst heq
    -- Last edge of p is (w, invL x, u) ∈ E, so (u, x, w) ∈ E, contradicting hmiss!
    obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.mp ha
    rw [hinit] at hp_walk
    obtain ⟨w, _, hlast_walk⟩ := walk_split hp_walk
    cases hlast_walk with
    | cons he hnil =>
      cases hnil
      have he_rev := hVG.sym w (invL x) u he
      rw [invL_invL] at he_rev
      exact hmiss w he_rev
  -- No k ∈ K₀ has FreeGroup.toWord k starting with p ++ [x]!
  have hno_prefix : ∀ k ∈ K₀, ¬ (p ++ [x] <+: FreeGroup.toWord k) := by
    intro k hk hpref
    rw [← hS_eq] at hk
    obtain ⟨w, hw, hwk⟩ := validGraph_closure_walk hVG hk
    have hw_red : Walk E v₀ v₀ (FreeGroup.toWord k) := by
      rw [← hwk, FreeGroup.toWord_mk]
      exact walk_reduce hVG.sym hdet hw
    rcases hpref with ⟨rest, hrest⟩
    rw [← hrest, List.append_assoc] at hw_red
    obtain ⟨v₁, hw₁, hw₂⟩ := walk_split hw_red
    have hv₁ : v₁ = u := walk_unique_end hdet hw₁ hp_walk
    subst hv₁
    cases hw₂ with
    | cons he _ => exact hmiss _ he
  -- Choose g ∈ K₀ \ {1}, conjugate by (p ++ [x])⁻¹
  obtain ⟨g, hgK, hg_ne⟩ := hne
  let px_elem : FreeGroup (Fin 2) := FreeGroup.mk (p ++ [x])
  let mid : FreeGroup (Fin 2) := px_elem⁻¹ * g * px_elem
  have hmid_ne : mid ≠ 1 := by
    intro h0
    apply hg_ne
    have : g = px_elem * mid * px_elem⁻¹ := by dsimp [mid]; group
    rw [this, h0, mul_one, mul_inv_cancel]
  let w_mid : List Letter := FreeGroup.toWord mid
  have hw_mid_red : FreeGroup.IsReduced w_mid := FreeGroup.isReduced_toWord
  have hw_mid_ne : w_mid ≠ [] := by
    intro h0; apply hmid_ne
    rw [← FreeGroup.mk_toWord (x := mid)]; change FreeGroup.mk w_mid = 1; rw [h0]; rfl
  let y : Letter := (1 - x.1, true)
  have hxy_ne : x.1 ≠ y.1 := by
    dsimp [y]
    rcases x with ⟨⟨gx, hgx⟩, bx⟩
    match gx, hgx with
    | 0, _ => simp
    | 1, _ => simp
  have hx_ne_y : x ≠ y := fun h => hxy_ne (congrArg Prod.fst h)
  have hx_ne_invy : x ≠ invL y := fun h => hxy_ne (by simpa [invL] using congrArg Prod.fst h)
  have hinvx_ne_y : invL x ≠ y := fun h => hxy_ne (by simpa [invL] using congrArg Prod.fst h)
  have hinvx_ne_invy : invL x ≠ invL y := fun h => hxy_ne (by simpa [invL] using congrArg Prod.fst h)
  -- Let's replace hpigeon with the right-coset version (using (px_elem * s ^ k)⁻¹)!
  have hpigeon' : ∀ s : FreeGroup (Fin 2), ∃ N : ℕ, 1 ≤ N ∧ px_elem * (s ^ N)⁻¹ * px_elem⁻¹ ∈ H₀ := by
    intro s
    have hfin : Finite (FreeGroup (Fin 2) ⧸ H₀) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (FreeGroup (Fin 2) ⧸ H₀) := Fintype.ofFinite _
    let d := Fintype.card (FreeGroup (Fin 2) ⧸ H₀)
    have hlt : Fintype.card (FreeGroup (Fin 2) ⧸ H₀) < Fintype.card (Fin (d + 1)) := by simp [d]
    obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (d + 1) => (QuotientGroup.mk (px_elem * s ^ k.1)⁻¹ : FreeGroup (Fin 2) ⧸ H₀)) hlt
    have hpair : ∃ a b : ℕ, a < b ∧
        (QuotientGroup.mk (px_elem * s ^ a)⁻¹ : FreeGroup (Fin 2) ⧸ H₀) =
          QuotientGroup.mk (px_elem * s ^ b)⁻¹ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact ⟨k₁.1, k₂.1, h, heq⟩
      · exact ⟨k₂.1, k₁.1, h, heq.symm⟩
    rcases hpair with ⟨a, b, hab, hq⟩
    rw [QuotientGroup.eq] at hq
    refine ⟨b - a, by omega, ?_⟩
    have hb : b = a + (b - a) := by omega
    have heq' : px_elem * (s ^ (b - a))⁻¹ * px_elem⁻¹ =
        ((px_elem * s ^ a)⁻¹)⁻¹ * (px_elem * s ^ b)⁻¹ := by
      conv_rhs => rw [hb]
      rw [inv_inv, _root_.mul_inv_rev, pow_add, _root_.mul_inv_rev]
      group
    rw [heq']; exact hq
  -- Split on whether w_mid contains a letter outside {y, invL y}
  by_cases hother : ∃ c ∈ w_mid, c ≠ y ∧ c ≠ invL y
  · -- Case (a): split w_mid = w₁ ++ core ++ w₂ where w₁, w₂ ⊆ {y, invL y}, core starts & ends outside {y, invL y}
    have hsplit_left : ∀ l : List Letter, (∃ c ∈ l, c ≠ y ∧ c ≠ invL y) →
        ∃ l₁ c l₂, l = l₁ ++ c :: l₂ ∧ (∀ a ∈ l₁, a = y ∨ a = invL y) ∧ c ≠ y ∧ c ≠ invL y := by
      intro l
      induction l with
      | nil => intro h; rcases h with ⟨c, hc, _⟩; simp at hc
      | cons hd tl ih =>
        intro h
        by_cases hhd : hd = y ∨ hd = invL y
        · have htl : ∃ c ∈ tl, c ≠ y ∧ c ≠ invL y := by
            rcases h with ⟨c, hc, h1, h2⟩
            rcases List.mem_cons.mp hc with rfl | hct
            · rcases hhd with rfl | rfl <;> contradiction
            · exact ⟨c, hct, h1, h2⟩
          obtain ⟨l₁, c, l₂, heq, hall, hc1, hc2⟩ := ih htl
          refine ⟨hd :: l₁, c, l₂, by simp [heq], ?_, hc1, hc2⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hhd
          · exact hall a ha'
        · push Not at hhd
          exact ⟨[], hd, tl, rfl, by simp, hhd.1, hhd.2⟩
    obtain ⟨w₁, c₁, rest₁, hw₁_eq, hw₁_y, hc₁_y, hc₁_iy⟩ := hsplit_left w_mid hother
    have hother_rev : ∃ c ∈ (c₁ :: rest₁).reverse, c ≠ y ∧ c ≠ invL y :=
      ⟨c₁, List.mem_reverse.mpr (List.mem_cons_self), hc₁_y, hc₁_iy⟩
    obtain ⟨w₂_rev, c₂, core_rev, hw₂_eq, hw₂_y, hc₂_y, hc₂_iy⟩ :=
      hsplit_left (c₁ :: rest₁).reverse hother_rev
    let core := core_rev.reverse ++ [c₂]
    let w₂ := w₂_rev.reverse
    have hmid_decomp : w_mid = w₁ ++ core ++ w₂ := by
      have h1 : c₁ :: rest₁ = core ++ w₂ := by
        have := congrArg List.reverse hw₂_eq
        rw [List.reverse_reverse, List.reverse_append, List.reverse_cons] at this
        exact this
      rw [hw₁_eq, h1]; simp [core, w₂, List.append_assoc]
    have hw_sub_red : ∀ a b c : List Letter, FreeGroup.IsReduced (a ++ b ++ c) →
        FreeGroup.IsReduced a ∧ FreeGroup.IsReduced b ∧ FreeGroup.IsReduced c := by
      intro a b c h
      simp only [isReduced_iff_not_invL] at h ⊢
      have h1 := List.IsChain.left_of_append h
      have h2 := List.IsChain.right_of_append h
      exact ⟨List.IsChain.left_of_append h1, List.IsChain.right_of_append h1, h2⟩
    have ⟨hw₁_red, hcore_red, hw₂_red⟩ := hw_sub_red w₁ core w₂ (hmid_decomp ▸ hw_mid_red)
    have hcore_head : core.head? = some c₁ := by
      have h1 : c₁ :: rest₁ = core ++ w₂ := by
        have := congrArg List.reverse hw₂_eq
        rw [List.reverse_reverse, List.reverse_append, List.reverse_cons] at this
        exact this
      cases hcore : core with
      | nil =>
        simp [core] at hcore
      | cons ch ct =>
        rw [hcore, List.cons_append] at h1
        cases h1; rfl
    have hcore_last : core.getLast? = some c₂ := by simp [core]
    -- Every reduced list with letters in {y, invL y} is replicate k y or replicate k (invL y)
    have hrep_y : ∀ l : List Letter, FreeGroup.IsReduced l → (∀ a ∈ l, a = y ∨ a = invL y) →
        l = List.replicate l.length y ∨ l = List.replicate l.length (invL y) := by
      intro l
      induction l with
      | nil => intro _ _; left; rfl
      | cons a tl ih =>
        intro hred hall
        cases tl with
        | nil =>
          rcases hall a (List.mem_cons_self) with rfl | rfl
          · left; rfl
          · right; rfl
        | cons b tl' =>
          rw [isReduced_iff_not_invL, List.isChain_cons_cons] at hred
          have htl_red : FreeGroup.IsReduced (b :: tl') := (isReduced_iff_not_invL _).mpr hred.2
          have ha_y := hall a (List.mem_cons_self)
          have hb_y := hall b (List.mem_cons_of_mem _ (List.mem_cons_self))
          have hab : a = b := by
            rcases ha_y with rfl | rfl <;> rcases hb_y with rfl | rfl
            · rfl
            · exact (hred.1 (by rw [invL_invL])).elim
            · exact (hred.1 rfl).elim
            · rfl
          subst hab
          rcases ih htl_red (fun z hz => hall z (List.mem_cons_of_mem _ hz)) with h1 | h2
          · left
            have hhead : a = y := by
              have := congrArg List.head? h1
              simp [List.replicate_succ] at this; exact this
            subst hhead
            simp only [List.length_cons, List.replicate_succ] at h1 ⊢
            exact congrArg (y :: ·) h1
          · right
            have hhead : a = invL y := by
              have := congrArg List.head? h2
              simp [List.replicate_succ] at this; exact this
            subst hhead
            simp only [List.length_cons, List.replicate_succ] at h2 ⊢
            exact congrArg (invL y :: ·) h2
    -- Apply hpigeon' with s = letterVal y ^ M where M = w_mid.length + 1
    let M : ℕ := w_mid.length + 1
    obtain ⟨N, hN1, hhH⟩ := hpigeon' (letterVal y ^ M)
    let K : ℕ := M * N
    have hK_gt : w_mid.length < K := by dsimp [K, M]; nlinarith
    have hK_w1 : w₁.length < K := by
      have : w₁.length ≤ w_mid.length := by rw [hmid_decomp, List.length_append, List.length_append]; omega
      omega
    have hK_w2 : w₂.length < K := by
      have : w₂.length ≤ w_mid.length := by rw [hmid_decomp, List.length_append, List.length_append]; omega
      omega
    have hmk_rep : ∀ (n : ℕ) (a : Letter), FreeGroup.mk (List.replicate n a) = letterVal a ^ n := by
      intro n a; induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, mk_cons_eq, ih, pow_succ']
    let h := px_elem * ((letterVal y ^ M) ^ N)⁻¹ * px_elem⁻¹
    have hconjK : h * g * h⁻¹ ∈ K₀ := hnorm h hhH g hgK
    -- Compute (invL y)^K * w₁ and w₂ * y^K as positive replicates of invL y and y!
    have hleft_red : ∃ k₁ : ℕ, 1 ≤ k₁ ∧
        FreeGroup.mk (List.replicate K (invL y)) * FreeGroup.mk w₁ =
          FreeGroup.mk (List.replicate k₁ (invL y)) := by
      rcases hrep_y w₁ hw₁_red hw₁_y with h1 | h2
      · refine ⟨K - w₁.length, by omega, ?_⟩
        conv_lhs => rw [h1]
        rw [hmk_rep, hmk_rep, hmk_rep, letterVal_invL]
        have hKeq : K = (K - w₁.length) + w₁.length := by omega
        nth_rw 1 [hKeq]
        rw [pow_add, mul_assoc]; simp only [inv_pow, inv_mul_cancel, mul_one]
      · refine ⟨K + w₁.length, by omega, ?_⟩
        conv_lhs => rw [h2]
        rw [hmk_rep, hmk_rep, hmk_rep, pow_add]
    have hright_red : ∃ k₂ : ℕ, 1 ≤ k₂ ∧
        FreeGroup.mk w₂ * FreeGroup.mk (List.replicate K y) =
          FreeGroup.mk (List.replicate k₂ y) := by
      rcases hrep_y w₂ hw₂_red (fun a ha => hw₂_y a (List.mem_reverse.mp ha)) with h1 | h2
      · refine ⟨w₂.length + K, by omega, ?_⟩
        conv_lhs => rw [h1]
        rw [hmk_rep, hmk_rep, hmk_rep, pow_add]
      · refine ⟨K - w₂.length, by omega, ?_⟩
        conv_lhs => rw [h2]
        rw [hmk_rep, hmk_rep, hmk_rep, letterVal_invL]
        have hKeq : K = w₂.length + (K - w₂.length) := by omega
        nth_rw 1 [hKeq]
        rw [pow_add, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
    obtain ⟨k₁, hk₁, hL_eq⟩ := hleft_red
    obtain ⟨k₂, hk₂, hR_eq⟩ := hright_red
    let fullWord := (p ++ [x]) ++ (List.replicate k₁ (invL y) ++ core ++ List.replicate k₂ y) ++ invWord (p ++ [x])
    have hfull_eq : h * g * h⁻¹ = FreeGroup.mk fullWord := by
      have hg_mid : g = px_elem * mid * px_elem⁻¹ := by dsimp [mid]; group
      have hmid_eq : mid = FreeGroup.mk w₁ * FreeGroup.mk core * FreeGroup.mk w₂ := by
        rw [← FreeGroup.mk_toWord (x := mid)]
        change FreeGroup.mk w_mid = _
        rw [hmid_decomp, mk_append_eq, mk_append_eq]
      have hpow_eq : (letterVal y ^ M) ^ N = FreeGroup.mk (List.replicate K y) := by
        rw [← pow_mul, hmk_rep]
      have hpow_inv : ((letterVal y ^ M) ^ N)⁻¹ = FreeGroup.mk (List.replicate K (invL y)) := by
        rw [hpow_eq, hmk_rep, hmk_rep, letterVal_invL, inv_pow]
      have hstep : h * g * h⁻¹ =
          px_elem * (FreeGroup.mk (List.replicate K (invL y)) * FreeGroup.mk w₁) *
          FreeGroup.mk core * (FreeGroup.mk w₂ * FreeGroup.mk (List.replicate K y)) * px_elem⁻¹ := by
        have hinv_h : h⁻¹ = px_elem * ((letterVal y ^ M) ^ N) * px_elem⁻¹ := by
          dsimp [h]; group
        rw [hinv_h, hg_mid, hmid_eq]
        dsimp [h]
        rw [hpow_inv, hpow_eq]
        simp only [mk_append_eq, mul_assoc, inv_mul_cancel_left]
      rw [hstep, hL_eq, hR_eq]
      dsimp [fullWord, px_elem]
      simp only [invWord, FreeGroup.invRev, List.append_assoc, List.cons_append, List.nil_append, ← List.map_reverse]; rfl
    have hmid_red : FreeGroup.IsReduced (List.replicate k₁ (invL y) ++ core ++ List.replicate k₂ y) := by
      have h1 : FreeGroup.IsReduced (List.replicate k₁ (invL y) ++ core) := by
        apply isReduced_append_of (isReduced_replicate k₁ (invL y)) hcore_red
        intro a b ha hb
        have ha' : a = invL y := by
          have := List.mem_of_getLast? ha
          exact List.eq_of_mem_replicate this
        rw [hcore_head, Option.some.injEq] at hb
        subst ha'; subst hb
        intro heq; exact hc₁_y (by have := congrArg invL heq; simpa [invL_invL] using this.symm)
      apply isReduced_append_of h1 (isReduced_replicate k₂ y)
      intro a b ha hb
      have ha' : a = c₂ := by
        rw [List.getLast?_append_of_ne_nil _ (by simp [core]), hcore_last, Option.some.injEq] at ha
        exact ha.symm
      have hb' : b = y := by
        have := List.mem_of_head? hb
        exact List.eq_of_mem_replicate this
      subst ha'; subst hb'
      exact hc₂_iy
    have hfull_red : FreeGroup.IsReduced fullWord := by
      have h1 : FreeGroup.IsReduced ((p ++ [x]) ++ (List.replicate k₁ (invL y) ++ core ++ List.replicate k₂ y)) := by
        apply isReduced_append_of hpx_red hmid_red
        intro a b ha hb
        have ha' : a = x := by simpa using ha.symm
        have hb' : b = invL y := by
          have hne1 : List.replicate k₁ (invL y) ≠ [] := by simp; omega
          rw [List.append_assoc, List.head?_append_of_ne_nil _ hne1] at hb
          exact List.eq_of_mem_replicate (List.mem_of_head? hb)
        subst ha'; subst hb'
        rw [invL_invL]; exact hx_ne_y
      apply isReduced_append_of h1 (isReduced_invWord hpx_red)
      intro a b ha hb
      have ha' : a = y := by
        have hne2 : List.replicate k₂ y ≠ [] := by simp; omega
        rw [List.getLast?_append_of_ne_nil _ (by simp [hne2]),
            List.getLast?_append_of_ne_nil _ hne2] at ha
        exact List.eq_of_mem_replicate (List.mem_of_getLast? ha)
      have hb' : b = invL x := by
        simp [invWord] at hb; exact hb.symm
      subst ha'; subst hb'
      rw [invL_invL]; exact hx_ne_y.symm
    have htoW : FreeGroup.toWord (h * g * h⁻¹) = fullWord := by
      rw [hfull_eq, toWord_mk_of_isReduced hfull_red]
    apply hno_prefix (h * g * h⁻¹) hconjK
    rw [htoW]
    exact ⟨(List.replicate k₁ (invL y) ++ core ++ List.replicate k₂ y) ++ invWord (p ++ [x]), by
      simp [fullWord, List.append_assoc]⟩
  · -- Case (b): every letter of w_mid is in {y, invL y}, so w_mid = replicate r y or replicate r (invL y)
    push Not at hother
    have hw_mid_y : ∀ a ∈ w_mid, a = y ∨ a = invL y := by
      intro a ha
      by_cases h1 : a = y
      · exact Or.inl h1
      · exact Or.inr (hother a ha h1)
    have hrep_y : ∀ l : List Letter, FreeGroup.IsReduced l → (∀ a ∈ l, a = y ∨ a = invL y) →
        l = List.replicate l.length y ∨ l = List.replicate l.length (invL y) := by
      intro l
      induction l with
      | nil => intro _ _; left; rfl
      | cons a tl ih =>
        intro hred hall
        cases tl with
        | nil =>
          rcases hall a (List.mem_cons_self) with rfl | rfl
          · left; rfl
          · right; rfl
        | cons b tl' =>
          rw [isReduced_iff_not_invL, List.isChain_cons_cons] at hred
          have htl_red : FreeGroup.IsReduced (b :: tl') := (isReduced_iff_not_invL _).mpr hred.2
          have ha_y := hall a (List.mem_cons_self)
          have hb_y := hall b (List.mem_cons_of_mem _ (List.mem_cons_self))
          have hab : a = b := by
            rcases ha_y with rfl | rfl <;> rcases hb_y with rfl | rfl
            · rfl
            · exact (hred.1 (by rw [invL_invL])).elim
            · exact (hred.1 rfl).elim
            · rfl
          subst hab
          rcases ih htl_red (fun z hz => hall z (List.mem_cons_of_mem _ hz)) with h1 | h2
          · left
            have hhead : a = y := by
              have := congrArg List.head? h1
              simp [List.replicate_succ] at this; exact this
            subst hhead
            simp only [List.length_cons, List.replicate_succ] at h1 ⊢
            exact congrArg (y :: ·) h1
          · right
            have hhead : a = invL y := by
              have := congrArg List.head? h2
              simp [List.replicate_succ] at this; exact this
            subst hhead
            simp only [List.length_cons, List.replicate_succ] at h2 ⊢
            exact congrArg (invL y :: ·) h2
    let r := w_mid.length
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hw_mid_ne |>.ne')
    -- Use step z = [y, x, y]!
    let z : List Letter := [y, x, y]
    let z_inv : List Letter := [invL y, invL x, invL y]
    have hz_inv : invWord z = z_inv := by simp [invWord, z, z_inv]
    obtain ⟨N, hN1, hhH⟩ := hpigeon' (FreeGroup.mk z)
    let h := px_elem * ((FreeGroup.mk z) ^ N)⁻¹ * px_elem⁻¹
    have hconjK : h * g * h⁻¹ ∈ K₀ := hnorm h hhH g hgK
    have hmk_zpow : ∀ n : ℕ, (FreeGroup.mk z) ^ n = FreeGroup.mk (List.replicate n z).flatten := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', List.replicate_succ, List.flatten_cons, mk_append_eq, ih]
    have hmk_zinvpow : ∀ n : ℕ, ((FreeGroup.mk z) ^ n)⁻¹ = FreeGroup.mk (List.replicate n z_inv).flatten := by
      intro n; induction n with
      | zero => simp; rfl
      | succ n ih =>
        rw [pow_succ, _root_.mul_inv_rev, List.replicate_succ, List.flatten_cons, mk_append_eq, ← ih, ← hz_inv, mk_invWord]
    have hz_red : ∀ n : ℕ, FreeGroup.IsReduced (List.replicate n z).flatten := by
      intro n; induction n with
      | zero => simp [FreeGroup.IsReduced]
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons]
        have hz1 : FreeGroup.IsReduced z := by
          rw [isReduced_iff_not_invL]; simp [z, hx_ne_invy, hinvx_ne_y.symm]
        apply isReduced_append_of hz1 ih
        intro a b ha hb
        have ha' : a = y := by simp [z] at ha; exact ha.symm
        cases n with
        | zero => simp at hb
        | succ m =>
          simp [List.replicate_succ, z] at hb
          subst ha'; subst hb
          exact (invL_ne_self y).symm
    have hzinv_red : ∀ n : ℕ, FreeGroup.IsReduced (List.replicate n z_inv).flatten := by
      intro n; induction n with
      | zero => simp [FreeGroup.IsReduced]
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons]
        have hz1 : FreeGroup.IsReduced z_inv := by
          rw [isReduced_iff_not_invL]; simp [z_inv, invL_invL, hinvx_ne_y, hx_ne_invy.symm]
        apply isReduced_append_of hz1 ih
        intro a b ha hb
        have ha' : a = invL y := by simp [z_inv] at ha; exact ha.symm
        cases n with
        | zero => simp at hb
        | succ m =>
          simp [List.replicate_succ, z_inv] at hb
          subst ha'; subst hb
          exact (invL_ne_self (invL y)).symm
    have hmk_rep : ∀ (n : ℕ) (a : Letter), FreeGroup.mk (List.replicate n a) = letterVal a ^ n := by
      intro n a; induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, mk_cons_eq, ih, pow_succ']
    rcases hrep_y w_mid hw_mid_red hw_mid_y with hpos | hneg
    · -- w_mid = replicate r y (r ≥ 1)
      let coreW := (List.replicate (N - 1) z_inv).flatten ++ [invL y, invL x] ++
          List.replicate (r - 1) y ++ (List.replicate N z).flatten
      let fullWord := (p ++ [x]) ++ coreW ++ invWord (p ++ [x])
      have hfull_eq : h * g * h⁻¹ = FreeGroup.mk fullWord := by
        have hg_mid : g = px_elem * mid * px_elem⁻¹ := by dsimp [mid]; group
        have hmid_val : mid = FreeGroup.mk (List.replicate r y) := by
          rw [← FreeGroup.mk_toWord (x := mid)]; change FreeGroup.mk w_mid = _; rw [hpos]
        have hN_split : N = (N - 1) + 1 := by omega
        have hr_split : r = 1 + (r - 1) := by omega
        have hcancel : FreeGroup.mk z_inv * FreeGroup.mk (List.replicate r y) =
            FreeGroup.mk [invL y, invL x] * FreeGroup.mk (List.replicate (r - 1) y) := by
          have hr_eq : FreeGroup.mk (List.replicate r y) = letterVal y * FreeGroup.mk (List.replicate (r - 1) y) := by
            conv_lhs => rw [hr_split, List.replicate_add, mk_append_eq, List.replicate_one, mk_cons_eq]
            have h1 : FreeGroup.mk ([] : List Letter) = 1 := rfl
            rw [h1, mul_one]
          rw [hr_eq]
          dsimp [z_inv]
          simp only [mk_cons_eq]
          have h1 : FreeGroup.mk ([] : List Letter) = 1 := rfl
          rw [h1, mul_one, letterVal_invL]
          simp only [mul_assoc, inv_mul_cancel_left]
          try rw [mk_append_eq, mk_cons_eq, mk_cons_eq, h1, mul_one]
        have hstep : h * g * h⁻¹ =
            px_elem * (((FreeGroup.mk z) ^ (N - 1))⁻¹ * (FreeGroup.mk z_inv * FreeGroup.mk (List.replicate r y)) *
            (FreeGroup.mk z) ^ N) * px_elem⁻¹ := by
          have hinv_h : h⁻¹ = px_elem * (FreeGroup.mk z) ^ N * px_elem⁻¹ := by dsimp [h]; group
          rw [hinv_h, hg_mid, hmid_val]
          dsimp [h]
          have hz_inv_eq : FreeGroup.mk z_inv = (FreeGroup.mk z)⁻¹ := by rw [← hz_inv, mk_invWord]
          have hpow_inv : ((FreeGroup.mk z) ^ N)⁻¹ = ((FreeGroup.mk z) ^ (N - 1))⁻¹ * FreeGroup.mk z_inv := by
            rw [hz_inv_eq, ← inv_pow, ← inv_pow, ← pow_succ, Nat.sub_add_cancel hN1]
          rw [hpow_inv]
          simp only [mk_append_eq, mul_assoc, inv_mul_cancel_left]
        rw [hstep, hcancel, hmk_zinvpow, hmk_zpow]
        dsimp [fullWord, coreW, px_elem]
        simp only [invWord, FreeGroup.invRev, List.append_assoc, List.cons_append, List.nil_append, ← List.map_reverse]; rfl
      have hcore_red : FreeGroup.IsReduced coreW := by
        have h1 : FreeGroup.IsReduced ((List.replicate (N - 1) z_inv).flatten ++ [invL y, invL x]) := by
          apply isReduced_append_of (hzinv_red (N - 1))
            (by rw [isReduced_iff_not_invL]; simp [invL_invL, hx_ne_invy.symm])
          intro a b ha hb
          simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
          cases hNm : N - 1 with
          | zero => simp [hNm] at ha
          | succ m =>
            rw [hNm] at ha
            have ha' : a = invL y := by
              have hne : (List.replicate (m + 1) z_inv).flatten ≠ [] := by simp [z_inv]
              have hmem := List.mem_of_getLast? ha
              -- actually last of flatten (replicate (m+1) z_inv) is invL y
              have hlast : (List.replicate (m + 1) z_inv).flatten.getLast? = some (invL y) := by
                rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
                    List.getLast?_append_of_ne_nil _ (by simp [z_inv])]
                simp [z_inv]
              rw [hlast, Option.some.injEq] at ha; exact ha.symm
            subst ha'; exact (invL_ne_self (invL y)).symm
        have h2 : FreeGroup.IsReduced (((List.replicate (N - 1) z_inv).flatten ++ [invL y, invL x]) ++ List.replicate (r - 1) y) := by
          apply isReduced_append_of h1 (isReduced_replicate (r - 1) y)
          intro a b ha hb
          have ha' : a = invL x := by
            rw [List.getLast?_append_of_ne_nil _ (by simp)] at ha
            simp at ha; exact ha.symm
          have hb' : b = y := List.eq_of_mem_replicate (List.mem_of_head? hb)
          subst ha'; subst hb'; exact hinvx_ne_invy
        apply isReduced_append_of h2 (hz_red N)
        intro a b ha hb
        have hb' : b = y := by
          cases hN : N with
          | zero => omega
          | succ m =>
            rw [hN, List.replicate_succ, List.flatten_cons] at hb
            simp [z] at hb; exact hb.symm
        subst hb'
        by_cases hr1 : r - 1 = 0
        · rw [hr1, List.replicate_zero, List.append_nil, List.getLast?_append_of_ne_nil _ (by simp)] at ha
          simp at ha; subst ha; exact hinvx_ne_invy
        · rw [List.getLast?_append_of_ne_nil _ (by simp [hr1])] at ha
          have ha' : a = y := List.eq_of_mem_replicate (List.mem_of_getLast? ha)
          subst ha'; exact (invL_ne_self y).symm
      have hfull_red : FreeGroup.IsReduced fullWord := by
        have h1 : FreeGroup.IsReduced ((p ++ [x]) ++ coreW) := by
          apply isReduced_append_of hpx_red hcore_red
          intro a b ha hb
          have ha' : a = x := by simpa using ha.symm
          have hb' : b = invL y := by
            dsimp [coreW] at hb
            cases hNm : N - 1 with
            | zero => simp [hNm] at hb; exact hb.symm
            | succ m =>
              rw [hNm, List.replicate_succ, List.flatten_cons] at hb
              simp [z_inv] at hb; exact hb.symm
          subst ha'; subst hb'; rw [invL_invL]; exact hx_ne_y
        apply isReduced_append_of h1 (isReduced_invWord hpx_red)
        intro a b ha hb
        have ha' : a = y := by
          dsimp [coreW] at ha
          have hneN : (List.replicate N z).flatten ≠ [] := by
            cases hN : N with | zero => omega | succ m => simp [z]
          have hcore_ne : ((List.replicate (N - 1) z_inv).flatten ++ [invL y, invL x] ++
              List.replicate (r - 1) y ++ (List.replicate N z).flatten) ≠ [] := List.append_ne_nil_of_right_ne_nil _ hneN
          rw [List.getLast?_append_of_ne_nil _ hcore_ne,
              List.getLast?_append_of_ne_nil _ hneN] at ha
          have hlast : (List.replicate N z).flatten.getLast? = some y := by
            have hN_eq : N = (N - 1) + 1 := by omega
            rw [hN_eq, List.replicate_succ', List.flatten_append, List.flatten_singleton,
                List.getLast?_append_of_ne_nil _ (by simp [z])]
            simp [z]
          rw [hlast, Option.some.injEq] at ha; exact ha.symm
        have hb' : b = invL x := by simp [invWord] at hb; exact hb.symm
        subst ha'; subst hb'; rw [invL_invL]; exact hx_ne_y.symm
      have htoW : FreeGroup.toWord (h * g * h⁻¹) = fullWord := by
        rw [hfull_eq, toWord_mk_of_isReduced hfull_red]
      apply hno_prefix (h * g * h⁻¹) hconjK
      rw [htoW]
      exact ⟨coreW ++ invWord (p ++ [x]), by simp [fullWord, List.append_assoc]⟩
    · -- w_mid = replicate r (invL y) (r ≥ 1)
      let coreW := (List.replicate N z_inv).flatten ++ List.replicate (r - 1) (invL y) ++
          [x, y] ++ (List.replicate (N - 1) z).flatten
      let fullWord := (p ++ [x]) ++ coreW ++ invWord (p ++ [x])
      have hfull_eq : h * g * h⁻¹ = FreeGroup.mk fullWord := by
        have hg_mid : g = px_elem * mid * px_elem⁻¹ := by dsimp [mid]; group
        have hmid_val : mid = FreeGroup.mk (List.replicate r (invL y)) := by
          rw [← FreeGroup.mk_toWord (x := mid)]; change FreeGroup.mk w_mid = _; rw [hneg]
        have hN_split : N = 1 + (N - 1) := by omega
        have hr_split : r = (r - 1) + 1 := by omega
        have hcancel : FreeGroup.mk (List.replicate r (invL y)) * FreeGroup.mk z =
            FreeGroup.mk (List.replicate (r - 1) (invL y)) * FreeGroup.mk [x, y] := by
          have hr_eq : FreeGroup.mk (List.replicate r (invL y)) =
              FreeGroup.mk (List.replicate (r - 1) (invL y)) * letterVal (invL y) := by
            conv_lhs => rw [hr_split, List.replicate_add, mk_append_eq, List.replicate_one, mk_cons_eq]
            have h1 : FreeGroup.mk ([] : List Letter) = 1 := rfl
            rw [h1, mul_one]
          rw [hr_eq]
          dsimp [z]
          simp only [mk_cons_eq]
          have h1 : FreeGroup.mk ([] : List Letter) = 1 := rfl
          rw [h1, mul_one, letterVal_invL]
          simp only [mul_assoc, inv_mul_cancel_left]
          try rw [mk_append_eq, mk_cons_eq, mk_cons_eq, h1, mul_one]
        have hstep : h * g * h⁻¹ =
            px_elem * (((FreeGroup.mk z) ^ N)⁻¹ * (FreeGroup.mk (List.replicate r (invL y)) * FreeGroup.mk z) *
            (FreeGroup.mk z) ^ (N - 1)) * px_elem⁻¹ := by
          have hinv_h : h⁻¹ = px_elem * (FreeGroup.mk z) ^ N * px_elem⁻¹ := by dsimp [h]; group
          rw [hinv_h, hg_mid, hmid_val]
          dsimp [h]
          have hpowN : (FreeGroup.mk z) ^ N = FreeGroup.mk z * (FreeGroup.mk z) ^ (N - 1) := by
            nth_rw 1 [hN_split]; rw [pow_add, pow_one]
          rw [show px_elem * (FreeGroup.mk z) ^ N * px_elem⁻¹ =
              px_elem * (FreeGroup.mk z * (FreeGroup.mk z) ^ (N - 1)) * px_elem⁻¹ by rw [hpowN]]
          simp only [mk_append_eq, mul_assoc, inv_mul_cancel_left]
        rw [hstep, hcancel, hmk_zinvpow, hmk_zpow]
        dsimp [fullWord, coreW, px_elem]
        simp only [invWord, FreeGroup.invRev, List.append_assoc, List.cons_append, List.nil_append, ← List.map_reverse]; rfl
      have hcore_red : FreeGroup.IsReduced coreW := by
        have h1 : FreeGroup.IsReduced ((List.replicate N z_inv).flatten ++ List.replicate (r - 1) (invL y)) := by
          apply isReduced_append_of (hzinv_red N) (isReduced_replicate (r - 1) (invL y))
          intro a b ha hb
          have hlast : (List.replicate N z_inv).flatten.getLast? = some (invL y) := by
            have hN_eq : N = (N - 1) + 1 := by omega
            rw [hN_eq, List.replicate_succ', List.flatten_append, List.flatten_singleton,
                List.getLast?_append_of_ne_nil _ (by simp [z_inv])]
            simp [z_inv]
          rw [hlast, Option.some.injEq] at ha
          have hb' : b = invL y := List.eq_of_mem_replicate (List.mem_of_head? hb)
          subst ha; subst hb'; exact (invL_ne_self (invL y)).symm
        have h2 : FreeGroup.IsReduced (((List.replicate N z_inv).flatten ++ List.replicate (r - 1) (invL y)) ++ [x, y]) := by
          apply isReduced_append_of h1
            (by rw [isReduced_iff_not_invL]; simp [hx_ne_invy])
          intro a b ha hb
          simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
          by_cases hr1 : r - 1 = 0
          · rw [hr1, List.replicate_zero, List.append_nil] at ha
            have hlast : (List.replicate N z_inv).flatten.getLast? = some (invL y) := by
              have hN_eq : N = (N - 1) + 1 := by omega
              rw [hN_eq, List.replicate_succ', List.flatten_append, List.flatten_singleton,
                  List.getLast?_append_of_ne_nil _ (by simp [z_inv])]
              simp [z_inv]
            rw [hlast, Option.some.injEq] at ha; subst ha; exact hinvx_ne_invy.symm
          · rw [List.getLast?_append_of_ne_nil _ (by simp [hr1])] at ha
            have ha' : a = invL y := List.eq_of_mem_replicate (List.mem_of_getLast? ha)
            subst ha'; exact hinvx_ne_invy.symm
        apply isReduced_append_of h2 (hz_red (N - 1))
        intro a b ha hb
        have ha' : a = y := by
          rw [List.getLast?_append_of_ne_nil _ (by simp)] at ha
          simp at ha; exact ha.symm
        cases hNm : N - 1 with
        | zero => simp [hNm] at hb
        | succ m =>
          rw [hNm, List.replicate_succ, List.flatten_cons] at hb
          simp [z] at hb; subst ha'; subst hb; exact (invL_ne_self y).symm
      have hfull_red : FreeGroup.IsReduced fullWord := by
        have h1 : FreeGroup.IsReduced ((p ++ [x]) ++ coreW) := by
          apply isReduced_append_of hpx_red hcore_red
          intro a b ha hb
          have ha' : a = x := by simpa using ha.symm
          have hb' : b = invL y := by
            dsimp [coreW] at hb
            cases hN : N with
            | zero => omega
            | succ m =>
              rw [hN, List.replicate_succ, List.flatten_cons] at hb
              simp [z_inv] at hb; exact hb.symm
          subst ha'; subst hb'; rw [invL_invL]; exact hx_ne_y
        apply isReduced_append_of h1 (isReduced_invWord hpx_red)
        intro a b ha hb
        have ha' : a = y := by
          dsimp [coreW] at ha
          cases hNm : N - 1 with
          | zero =>
            rw [hNm, List.replicate_zero, List.flatten_nil, List.append_nil,
                List.getLast?_append_of_ne_nil _ (by simp)] at ha
            rw [List.getLast?_append_of_ne_nil _ (by simp)] at ha
            simp at ha; exact ha.symm
          | succ m =>
            rw [hNm] at ha
            have hne : (List.replicate (m + 1) z).flatten ≠ [] := by simp [z]
            have hcore_ne : ((List.replicate N z_inv).flatten ++ List.replicate (r - 1) (invL y) ++
                [x, y] ++ (List.replicate (m + 1) z).flatten) ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne
            rw [List.getLast?_append_of_ne_nil _ hcore_ne,
                List.getLast?_append_of_ne_nil _ hne] at ha
            have hlast : (List.replicate (m + 1) z).flatten.getLast? = some y := by
              rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
                  List.getLast?_append_of_ne_nil _ (by simp [z])]
              simp [z]
            rw [hlast, Option.some.injEq] at ha; exact ha.symm
        have hb' : b = invL x := by simp [invWord] at hb; exact hb.symm
        subst ha'; subst hb'; rw [invL_invL]; exact hx_ne_y.symm
      have htoW : FreeGroup.toWord (h * g * h⁻¹) = fullWord := by
        rw [hfull_eq, toWord_mk_of_isReduced hfull_red]
      apply hno_prefix (h * g * h⁻¹) hconjK
      rw [htoW]
      exact ⟨coreW ++ invWord (p ++ [x]), by simp [fullWord, List.append_assoc]⟩

/-! ### Section 4: `SL₂(ℤ)` is not virtually fibred, and Main Theorem `OMA.solution` -/

lemma finiteIndex_comap_hom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (H : Subgroup G₂) [hH : H.FiniteIndex] :
    (H.comap f).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient] at hH ⊢
  let q : G₁ ⧸ H.comap f → G₂ ⧸ H :=
    Quotient.lift (fun x : G₁ => (f x : G₂ ⧸ H)) fun a b hab => by
      have hab' : f (a⁻¹ * b) ∈ H := QuotientGroup.leftRel_apply.mp hab
      rw [map_mul, map_inv] at hab'
      exact QuotientGroup.eq.mpr hab'
  refine Finite.of_injective q ?_
  intro x y hxy
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      have h' : (f a)⁻¹ * f b ∈ H := QuotientGroup.eq.mp hxy
      rw [← map_inv, ← map_mul] at h'
      exact QuotientGroup.eq.mpr h'

lemma finiteIndex_map_surj {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Surjective f) (H : Subgroup G₁) [hH : H.FiniteIndex] :
    (H.map f).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient] at hH ⊢
  let q : G₁ ⧸ H → G₂ ⧸ H.map f :=
    Quotient.lift (fun x : G₁ => (f x : G₂ ⧸ H.map f)) fun a b hab => by
      have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
      exact QuotientGroup.eq.mpr ⟨a⁻¹ * b, hab', by rw [map_mul, map_inv]⟩
  refine Finite.of_surjective q ?_
  intro y
  induction y using QuotientGroup.induction_on with
  | H b =>
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨(a : G₁ ⧸ H), rfl⟩

lemma exists_pow_mem_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃ m : ℕ, 0 < m ∧ ∀ x : G, x ^ m ∈ H := by
  let N : Subgroup G := H.normalCore
  have hN : N.FiniteIndex := H.finiteIndex_normalCore
  have hfin : Finite (G ⧸ N) := Subgroup.finiteIndex_iff_finite_quotient.mp hN
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  refine ⟨Fintype.card (G ⧸ N), Fintype.card_pos, fun x => ?_⟩
  have hq : ((x ^ Fintype.card (G ⧸ N) : G) : G ⧸ N) = 1 := by
    rw [QuotientGroup.mk_pow, pow_card_eq_one]
  have hxN : x ^ Fintype.card (G ⧸ N) ∈ N := (QuotientGroup.eq_one_iff _).mp hq
  exact Subgroup.normalCore_le H hxN

lemma fg_map {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f : G₁ →* G₂) {H : Subgroup G₁}
    (hH : H.FG) : (H.map f).FG := by
  classical
  rcases hH with ⟨S, hS⟩
  exact ⟨S.image f, by rw [Finset.coe_image, ← MonoidHom.map_closure, hS]⟩

lemma sl2_not_virtually_fibred :
    ¬ ∃ (L : Subgroup (SpecialLinearGroup (Fin 2) ℤ)) (_ : L.FiniteIndex)
      (φ : L →* Multiplicative ℤ), Function.Surjective φ ∧ φ.ker.FG := by
  rintro ⟨L, hL, φ, hsurj, hfg⟩
  have hSfin : sanovHom.range.FiniteIndex := sanovHom_range_finiteIndex
  let H₀ : Subgroup (FreeGroup (Fin 2)) := L.comap sanovHom
  have hH₀_fin : H₀.FiniteIndex := finiteIndex_comap_hom sanovHom L
  let ι : H₀ →* L := (sanovHom.comp H₀.subtype).codRestrict L (fun x => x.2)
  have hι_inj : Function.Injective ι := by
    intro a b hab
    apply Subtype.ext
    apply sanovHom_injective
    exact congrArg Subtype.val hab
  have hι_range : ι.range = sanovHom.range.subgroupOf L := by
    ext ⟨y, hyL⟩
    simp only [MonoidHom.mem_range, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, hxy⟩; exact ⟨x, hxy⟩
    · rintro ⟨x, hx⟩
      refine ⟨⟨x, ?_⟩, hx⟩
      change sanovHom x ∈ L
      rw [hx]; exact hyL
  have hι_range_fin : ι.range.FiniteIndex := by
    rw [hι_range]
    exact finiteIndex_comap_hom L.subtype sanovHom.range
  let ψ : H₀ →* Multiplicative ℤ := φ.comp ι
  let K₀ : Subgroup (FreeGroup (Fin 2)) := ψ.ker.map H₀.subtype
  have hnorm : ∀ h ∈ H₀, ∀ k ∈ K₀, h * k * h⁻¹ ∈ K₀ := by
    intro h hh k hk
    rcases hk with ⟨⟨k', hk'H⟩, hk'ker, rfl⟩
    refine ⟨⟨h * k' * h⁻¹, H₀.mul_mem (H₀.mul_mem hh hk'H) (H₀.inv_mem hh)⟩, ?_, rfl⟩
    change ψ (⟨h, hh⟩ * ⟨k', hk'H⟩ * ⟨h, hh⟩⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show ψ ⟨k', hk'H⟩ = 1 from hk'ker, mul_one, mul_inv_cancel]
  have hK₀_fg : K₀.FG := by
    let M : Subgroup φ.ker := ι.range.subgroupOf φ.ker
    have hM_fin : M.FiniteIndex := finiteIndex_comap_hom φ.ker.subtype ι.range
    have hφker_FG : Group.FG φ.ker := (Group.fg_iff_subgroup_fg φ.ker).mpr hfg
    have hM_GroupFG : Group.FG M := @Subgroup.fg_of_index_ne_zero _ _ M hφker_FG hM_fin
    -- Transfer Group.FG M to ψ.ker.FG via surjective hom M →* ψ.ker (inverse of ι restricted to ψ.ker)
    have hM_fg_sub : (⊤ : Subgroup M).FG := hM_GroupFG.out
    have hex : ∀ m : M, ∃ x : ψ.ker, ι x.1 = m.1.1 := by
      intro ⟨⟨y, hyker⟩, hyrange⟩
      obtain ⟨x, hx⟩ := hyrange
      refine ⟨⟨x, ?_⟩, hx⟩
      change φ (ι x) = 1
      rw [hx]; exact hyker
    choose f hf using hex
    have hf_hom : ∀ m₁ m₂ : M, f (m₁ * m₂) = f m₁ * f m₂ := by
      intro m₁ m₂
      apply Subtype.ext; apply hι_inj
      simp only [hf, Subgroup.coe_mul, map_mul]
    let fHom : M →* ψ.ker := MonoidHom.mk' f hf_hom
    have hf_surj : Function.Surjective fHom := by
      intro ⟨x, hx⟩
      refine ⟨⟨⟨ι x, hx⟩, ⟨x, rfl⟩⟩, ?_⟩
      apply Subtype.ext; apply hι_inj
      exact hf ⟨⟨ι x, hx⟩, ⟨x, rfl⟩⟩
    have hψker_fg : ψ.ker.FG := by
      have htop : (⊤ : Subgroup ψ.ker).FG := by
        have hmap : (⊤ : Subgroup M).map fHom = ⊤ := by
          ext z; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
          exact hf_surj z
        rw [← hmap]
        exact fg_map fHom hM_fg_sub
      exact (Group.fg_iff_subgroup_fg ψ.ker).mp ⟨htop⟩
    exact fg_map H₀.subtype hψker_fg
  have hne : ∃ g ∈ K₀, g ≠ 1 := by
    obtain ⟨d, hd_pos, hd_mem⟩ := exists_pow_mem_of_finiteIndex H₀
    let a : FreeGroup (Fin 2) := FreeGroup.of (0 : Fin 2) ^ d
    let b : FreeGroup (Fin 2) := FreeGroup.of (1 : Fin 2) ^ d
    have haH : a ∈ H₀ := hd_mem (FreeGroup.of 0)
    have hbH : b ∈ H₀ := hd_mem (FreeGroup.of 1)
    let g : FreeGroup (Fin 2) := a * b * a⁻¹ * b⁻¹
    have hgH : g ∈ H₀ := H₀.mul_mem (H₀.mul_mem (H₀.mul_mem haH hbH) (H₀.inv_mem haH)) (H₀.inv_mem hbH)
    have hgK : g ∈ K₀ := by
      refine ⟨⟨g, hgH⟩, ?_, rfl⟩
      change ψ (⟨a, haH⟩ * ⟨b, hbH⟩ * ⟨a, haH⟩⁻¹ * ⟨b, hbH⟩⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (ψ ⟨a, haH⟩)]
      group
    refine ⟨g, hgK, ?_⟩
    let w : List Letter := List.replicate d ((0 : Fin 2), true) ++
      List.replicate d ((1 : Fin 2), true) ++
      List.replicate d ((0 : Fin 2), false) ++
      List.replicate d ((1 : Fin 2), false)
    have hmk_rep : ∀ (n : ℕ) (c : Letter), FreeGroup.mk (List.replicate n c) = letterVal c ^ n := by
      intro n c; induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, mk_cons_eq, ih, pow_succ']
    have hg_eq : g = FreeGroup.mk w := by
      dsimp [g, a, b, w]
      rw [mk_append_eq, mk_append_eq, mk_append_eq, hmk_rep, hmk_rep, hmk_rep, hmk_rep]
      simp only [letterVal, ↓reduceIte, Bool.false_eq_true, inv_pow]
    have hrep_red : ∀ (n : ℕ) (c : Letter), FreeGroup.IsReduced (List.replicate n c) := by
      intro n c; rw [isReduced_iff_not_invL]
      induction n with
      | zero => simp
      | succ n ih =>
        cases n with
        | zero => simp
        | succ m =>
          rw [List.replicate_succ, List.replicate_succ, List.isChain_cons_cons]
          exact ⟨(invL_ne_self c).symm, ih⟩
    have hw_red : FreeGroup.IsReduced w := by
      have h12 : FreeGroup.IsReduced (List.replicate d ((0 : Fin 2), true) ++ List.replicate d ((1 : Fin 2), true)) := by
        apply isReduced_append_of (hrep_red d _) (hrep_red d _)
        intro c₁ c₂ h₁ h₂
        have hc₁ : c₁ = ((0 : Fin 2), true) := List.eq_of_mem_replicate (List.mem_of_getLast? h₁)
        have hc₂ : c₂ = ((1 : Fin 2), true) := List.eq_of_mem_replicate (List.mem_of_head? h₂)
        subst hc₁; subst hc₂; decide
      have h123 : FreeGroup.IsReduced (List.replicate d ((0 : Fin 2), true) ++
          List.replicate d ((1 : Fin 2), true) ++ List.replicate d ((0 : Fin 2), false)) := by
        apply isReduced_append_of h12 (hrep_red d _)
        intro c₁ c₂ h₁ h₂
        have hne_r : List.replicate d ((1 : Fin 2), true) ≠ [] := by
          intro he; have := congrArg List.length he; simp at this; omega
        rw [List.getLast?_append_of_ne_nil _ hne_r] at h₁
        have hc₁ : c₁ = ((1 : Fin 2), true) := List.eq_of_mem_replicate (List.mem_of_getLast? h₁)
        have hc₂ : c₂ = ((0 : Fin 2), false) := List.eq_of_mem_replicate (List.mem_of_head? h₂)
        subst hc₁; subst hc₂; decide
      apply isReduced_append_of h123 (hrep_red d _)
      intro c₁ c₂ h₁ h₂
      have hne_r : List.replicate d ((0 : Fin 2), false) ≠ [] := by
        intro he; have := congrArg List.length he; simp at this; omega
      rw [List.getLast?_append_of_ne_nil _ hne_r] at h₁
      have hc₁ : c₁ = ((0 : Fin 2), false) := List.eq_of_mem_replicate (List.mem_of_getLast? h₁)
      have hc₂ : c₂ = ((1 : Fin 2), false) := List.eq_of_mem_replicate (List.mem_of_head? h₂)
      subst hc₁; subst hc₂; decide
    intro hg1
    have htoW : FreeGroup.toWord g = w := by rw [hg_eq, toWord_mk_of_isReduced hw_red]
    rw [hg1, FreeGroup.toWord_one] at htoW
    have hlen := congrArg List.length htoW
    simp [w] at hlen; omega
  have hinf : ¬ K₀.FiniteIndex := by
    intro hK₀_fin
    have hψker_fin : ψ.ker.FiniteIndex := by
      have hsub : ψ.ker = K₀.comap H₀.subtype := by
        ext ⟨x, hx⟩
        simp only [Subgroup.mem_comap, Subgroup.coe_subtype, K₀, Subgroup.mem_map]
        constructor
        · intro hxker; exact ⟨⟨x, hx⟩, hxker, rfl⟩
        · rintro ⟨⟨y, hy⟩, hyker, hxy⟩
          have : (⟨y, hy⟩ : H₀) = ⟨x, hx⟩ := Subtype.ext hxy
          rwa [← this]
      rw [hsub]
      exact finiteIndex_comap_hom H₀.subtype K₀
    have hfin_q : Finite (H₀ ⧸ ψ.ker) := Subgroup.finiteIndex_iff_finite_quotient.mp hψker_fin
    have hfin_range : Finite ψ.range :=
      Finite.of_equiv (H₀ ⧸ ψ.ker) (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    have hrange_fin_idx : ψ.range.FiniteIndex := by
      have heq : ψ.range = ι.range.map φ := by
        ext z
        simp only [MonoidHom.mem_range, Subgroup.mem_map, ψ, MonoidHom.comp_apply]
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨ι x, ⟨x, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
      rw [heq]
      exact finiteIndex_map_surj φ hsurj ι.range
    have hfin_quot_Z : Finite (Multiplicative ℤ ⧸ ψ.range) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp hrange_fin_idx
    have hfin_Z : Finite (Multiplicative ℤ) :=
      Finite.of_equiv ((Multiplicative ℤ ⧸ ψ.range) × ψ.range)
        (Subgroup.groupEquivQuotientProdSubgroup (s := ψ.range)).symm
    have hfin_Int : Finite ℤ := Finite.of_equiv (Multiplicative ℤ) Multiplicative.toAdd
    exact not_finite ℤ
  exact free2_no_fg_normal_inf_index H₀ K₀ hnorm hK₀_fg hne hinf

end OMA.P_mo_489009

/-- Main theorem proving that `H_Γ` (the group of block lower triangular matrices with
`SL_{l_i}(ℤ)` diagonal blocks, `l_i ≥ 2`, and a unique `i₀` with `l_{i₀} = 2`) does not
virtually algebraically fibre. -/
theorem OMA.solution : type_of% @OMA.S_mo_489009.main := by
  intro n E hE_lt hE_trans l hl hi₀
  open OMA.P_mo_489009 in
  refine ⟨HGamma E l hE_lt hE_trans, fun _ => Iff.rfl, ?_⟩
  rintro ⟨L, hL, φ, hsurj, hfg⟩
  obtain ⟨i₀, hi₀_eq, hi₀_uniq⟩ := hi₀
  -- Step 1: Every x ∈ L with diagProj i₀ x = 1 satisfies φ x = 1.
  have hker_proj : ∀ x : L,
      OMA.P_mo_489009.diagProj hE_lt hE_trans i₀ x.1 = 1 → φ x = 1 := by
    intro x hx0
    -- For each j : Fin n, L_j := L.comap (diagEmbed j) has finite index in SL_{l j}(ℤ).
    have hex_m : ∀ j : Fin n, ∃ m : ℕ, 0 < m ∧
        ∀ B : Matrix.SpecialLinearGroup (Fin (l j)) ℤ,
          OMA.P_mo_489009.diagEmbed hE_lt hE_trans j (B ^ m) ∈ L := by
      intro j
      have hLj : (L.comap (OMA.P_mo_489009.diagEmbed hE_lt hE_trans j)).FiniteIndex :=
        OMA.P_mo_489009.finiteIndex_comap_hom (OMA.P_mo_489009.diagEmbed hE_lt hE_trans j) L
      obtain ⟨m, hm, hmem⟩ := OMA.P_mo_489009.exists_pow_mem_of_finiteIndex
        (L.comap (OMA.P_mo_489009.diagEmbed hE_lt hE_trans j))
      refine ⟨m, hm, fun B => ?_⟩
      have := hmem B
      simpa [Subgroup.mem_comap, map_pow] using this
    choose mj hmj_pos hmj_mem using hex_m
    let m : ℕ := ∏ j : Fin n, mj j
    have hm_pos : 0 < m := Finset.prod_pos fun j _ => hmj_pos j
    have hm_mem : ∀ j : Fin n,
        OMA.P_mo_489009.diagEmbed hE_lt hE_trans j
          (OMA.P_mo_489009.diagProj hE_lt hE_trans j (x.1 ^ m)) ∈ L := by
      intro j
      have hdvd : mj j ∣ m := Finset.dvd_prod_of_mem mj (Finset.mem_univ j)
      rcases hdvd with ⟨q, hq⟩
      rw [map_pow, hq, pow_mul']
      exact hmj_mem j ((OMA.P_mo_489009.diagProj hE_lt hE_trans j x.1) ^ q)
    have hdiag_vanish : ∀ (j : Fin n) (hji : j ≠ i₀),
        φ ⟨OMA.P_mo_489009.diagEmbed hE_lt hE_trans j
          (OMA.P_mo_489009.diagProj hE_lt hE_trans j (x.1 ^ m)), hm_mem j⟩ = 1 := by
      intro j hji
      have hlj3 : 3 ≤ l j := by
        have hne2 : l j ≠ 2 := fun h2 => hji (hi₀_uniq j h2)
        have hge2 : 2 ≤ l j := hl j
        omega
      let Lj := L.comap (OMA.P_mo_489009.diagEmbed hE_lt hE_trans j)
      have hLj_fin : Lj.FiniteIndex :=
        OMA.P_mo_489009.finiteIndex_comap_hom (OMA.P_mo_489009.diagEmbed hE_lt hE_trans j) L
      let φj : Lj →* Multiplicative ℤ :=
        φ.comp (((OMA.P_mo_489009.diagEmbed hE_lt hE_trans j).comp Lj.subtype).codRestrict L (fun y => y.2))
      exact OMA.P_mo_489009.sl_hom_int_trivial hlj3 Lj φj
        ⟨OMA.P_mo_489009.diagProj hE_lt hE_trans j (x.1 ^ m), hm_mem j⟩
    -- Build d ∈ L as the product over all j ≠ i₀ of diagEmbed j (diagProj j (x^m))
    let js : List (Fin n) := (List.finRange n).filter (fun j => decide (j ≠ i₀))
    let elemL (j : Fin n) : L :=
      ⟨OMA.P_mo_489009.diagEmbed hE_lt hE_trans j
        (OMA.P_mo_489009.diagProj hE_lt hE_trans j (x.1 ^ m)), hm_mem j⟩
    let d : L := (js.map elemL).prod
    have hφd : φ d = 1 := by
      have hprod : ∀ (l' : List (Fin n)), (∀ j ∈ l', j ≠ i₀) → φ (l'.map elemL).prod = 1 := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons j tl ih =>
          rw [List.map_cons, List.prod_cons, map_mul,
            hdiag_vanish j (hl' j List.mem_cons_self),
            ih (fun k hk => hl' k (List.mem_cons_of_mem j hk)), one_mul]
      exact hprod js (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2)
    have hproj_d : ∀ k : Fin n,
        OMA.P_mo_489009.diagProj hE_lt hE_trans k d.1 =
          if k = i₀ then 1 else OMA.P_mo_489009.diagProj hE_lt hE_trans k (x.1 ^ m) := by
      have hlist : ∀ (l' : List (Fin n)), l'.Nodup → ∀ k : Fin n,
          OMA.P_mo_489009.diagProj hE_lt hE_trans k ((l'.map elemL).prod).1 =
            if k ∈ l' then OMA.P_mo_489009.diagProj hE_lt hE_trans k (x.1 ^ m) else 1 := by
        intro l' hnd
        induction l' with
        | nil => intro k; simp
        | cons j tl ih =>
          rw [List.nodup_cons] at hnd
          intro k
          rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, map_mul, ih hnd.2 k]
          by_cases hkj : k = j
          · subst hkj
            rw [if_pos List.mem_cons_self, if_neg hnd.1, mul_one]
            exact OMA.P_mo_489009.diagProj_comp_diagEmbed_self hE_lt hE_trans k _
          · rw [OMA.P_mo_489009.diagProj_comp_diagEmbed_ne hE_lt hE_trans (Ne.symm hkj) _, one_mul]
            simp only [List.mem_cons, hkj, false_or]
      have hjs_nd : js.Nodup := (List.nodup_finRange n).filter _
      intro k
      rw [hlist js hjs_nd k]
      by_cases hki : k = i₀
      · rw [if_pos hki, if_neg]
        simp [js, hki]
      · rw [if_neg hki, if_pos]
        simp [js, hki]
    let u : L := d⁻¹ * x ^ m
    have hu_unip : OMA.P_mo_489009.isUnipotent u.1.1 := by
      intro k a b
      have hproj_u : OMA.P_mo_489009.diagProj hE_lt hE_trans k u.1 = 1 := by
        dsimp [u]
        rw [map_mul, map_inv, hproj_d k]
        by_cases hki : k = i₀
        · subst hki; rw [if_pos rfl, inv_one, one_mul, map_pow, hx0, one_pow]
        · rw [if_neg hki, inv_mul_cancel]
      have hentry := congrFun (congrFun (congrArg Subtype.val hproj_u) a) b
      change (OMA.P_mo_489009.diagProj hE_lt hE_trans k u.1).1 a b = _
      simpa [Matrix.one_apply] using hentry
    have hφu : φ u = 1 :=
      OMA.P_mo_489009.hom_vanishes_on_unipotent hE_lt hE_trans hl L φ u hu_unip
    have hφxm : (φ x) ^ m = 1 := by
      have hxm : x ^ m = d * u := by dsimp [u]; group
      rw [← map_pow, hxm, map_mul, hφd, hφu, one_mul]
    -- Multiplicative ℤ is torsion-free
    have hadd : (m : ℤ) * Multiplicative.toAdd (φ x) = 0 := by
      have := congrArg Multiplicative.toAdd hφxm
      simpa [toAdd_pow, toAdd_one] using this
    have hzero : Multiplicative.toAdd (φ x) = 0 :=
      (mul_eq_zero.mp hadd).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos))
    exact Multiplicative.toAdd.injective (by simpa using hzero)
  -- Step 2: Factor φ through π : L →* SL_{l i₀}(ℤ) to get a contradiction with sl2_not_virtually_fibred.
  let e : Fin (l i₀) ≃ Fin 2 := finCongr hi₀_eq
  let reindexSL : Matrix.SpecialLinearGroup (Fin (l i₀)) ℤ ≃* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    { toFun := fun A => ⟨Matrix.reindex e e A.1, by rw [Matrix.det_reindex_self]; exact A.2⟩
      invFun := fun B => ⟨Matrix.reindex e.symm e.symm B.1, by rw [Matrix.det_reindex_self]; exact B.2⟩
      left_inv := fun A => by ext a b; simp [Matrix.reindex_apply]
      right_inv := fun B => by ext a b; simp [Matrix.reindex_apply]
      map_mul' := fun A B => by
        ext a b
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
        exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm }
  let π₀ : OMA.P_mo_489009.HGamma E l hE_lt hE_trans →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    reindexSL.toMonoidHom.comp (OMA.P_mo_489009.diagProj hE_lt hE_trans i₀)
  have hπ₀_surj : Function.Surjective π₀ := by
    intro B
    refine ⟨OMA.P_mo_489009.diagEmbed hE_lt hE_trans i₀ (reindexSL.symm B), ?_⟩
    simp only [π₀, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      OMA.P_mo_489009.diagProj_comp_diagEmbed_self, MulEquiv.apply_symm_apply]
  let L₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) := L.map π₀
  have hL₂_fin : L₂.FiniteIndex := OMA.P_mo_489009.finiteIndex_map_surj π₀ hπ₀_surj L
  let πL : L →* L₂ := (π₀.comp L.subtype).codRestrict L₂ (fun x => ⟨x.1, x.2, rfl⟩)
  have hπL_surj : Function.Surjective πL := by
    rintro ⟨y, x, hxL, rfl⟩
    exact ⟨⟨x, hxL⟩, rfl⟩
  have hπL_ker : πL.ker ≤ φ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have hπx : π₀ x.1 = 1 := congrArg Subtype.val hx
    have hprojx : OMA.P_mo_489009.diagProj hE_lt hE_trans i₀ x.1 = 1 :=
      reindexSL.injective (by simpa [π₀] using hπx)
    exact hker_proj x hprojx
  -- Descend φ along surjective πL : L →* L₂
  have hdesc : ∃ φ₂ : L₂ →* Multiplicative ℤ, φ₂.comp πL = φ := by
    let iso := QuotientGroup.quotientKerEquivOfSurjective πL hπL_surj
    let φq : L ⧸ πL.ker →* Multiplicative ℤ := QuotientGroup.lift πL.ker φ hπL_ker
    refine ⟨φq.comp iso.symm.toMonoidHom, ?_⟩
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    have hinv : iso.symm (πL x) = (x : L ⧸ πL.ker) := by
      apply iso.injective
      rw [MulEquiv.apply_symm_apply]
      rfl
    rw [hinv]
    rfl
  obtain ⟨φ₂, hφ₂_comp⟩ := hdesc
  have hφ₂_surj : Function.Surjective φ₂ := by
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    exact ⟨πL x, by rw [← MonoidHom.comp_apply, hφ₂_comp]⟩
  have hφ₂_ker_fg : φ₂.ker.FG := by
    have hker_eq : φ₂.ker = φ.ker.map πL := by
      ext y
      obtain ⟨x, rfl⟩ := hπL_surj y
      simp only [MonoidHom.mem_ker, Subgroup.mem_map]
      constructor
      · intro h
        refine ⟨x, ?_, rfl⟩
        rw [← hφ₂_comp, MonoidHom.comp_apply]; exact h
      · rintro ⟨x', hx', hxx'⟩
        rw [← hxx', ← MonoidHom.comp_apply, hφ₂_comp]; exact hx'
    rw [hker_eq]
    exact OMA.P_mo_489009.fg_map πL hfg
  exact OMA.P_mo_489009.sl2_not_virtually_fibred ⟨L₂, hL₂_fin, φ₂, hφ₂_surj, hφ₂_ker_fg⟩
