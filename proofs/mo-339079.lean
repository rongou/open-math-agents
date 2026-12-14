import OMAStatements.S_mo_339079
import Mathlib.Algebra.MvPolynomial.Eval

namespace OMA.P_mo_339079

open OMA.S_mo_339079
open scoped BigOperators

/-! ### Section 1: Tuple extension helpers and sign/injectivity lemmas -/

private def appendK {n k : ℕ} (A : Fin (k - 1) → Fin n) (x : Fin n) : Fin k → Fin n :=
  fun i => if hi : i.val < k - 1 then A ⟨i.val, hi⟩ else x

private def append2 {n k : ℕ} (A : Fin (k - 1) → Fin n) (u v : Fin n) : Fin (k + 1) → Fin n :=
  appendK (k := k + 1) (appendK (k := k) A u) v

private def append3 {n k : ℕ} (A : Fin (k - 1) → Fin n) (u v x : Fin n) : Fin (k + 2) → Fin n :=
  appendK (k := k + 2) (append2 (k := k) A u v) x

private lemma invSign_mul_self {n k : ℕ} (f : Fin k → Fin n) :
    invSign f * invSign f = 1 := by
  unfold invSign
  rw [← mul_pow]
  simp

private lemma pluckerAlt_eq_zero_of_not_inj {n k : ℕ} (K : Type*) [CommRing K]
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) {f : Fin k → Fin n} (h : ¬ Function.Injective f) :
    pluckerAlt n K hk1 hk2 f = 0 := by
  unfold pluckerAlt
  rw [dif_neg h]

private lemma appendK_not_inj_of_mem {n k : ℕ} (hk : 1 ≤ k)
    (A : Fin (k - 1) → Fin n) {i0 : Fin (k - 1)} :
    ¬ Function.Injective (appendK (k := k) A (A i0)) := by
  intro hinj
  have h1 : (⟨i0.val, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp only at this
    omega
  apply h1
  apply hinj
  dsimp only [appendK]
  rw [dif_pos i0.isLt, dif_neg (by omega)]

private lemma appendK_not_inj_of_not_inj {n k : ℕ} (hk : 1 ≤ k)
    {A : Fin (k - 1) → Fin n} (hA : ¬ Function.Injective A) (x : Fin n) :
    ¬ Function.Injective (appendK (k := k) A x) := by
  intro hinj
  apply hA
  intro i j hij
  have heq : appendK (k := k) A x ⟨i.val, by omega⟩ = appendK (k := k) A x ⟨j.val, by omega⟩ := by
    dsimp only [appendK]
    rw [dif_pos i.isLt, dif_pos j.isLt]
    exact hij
  have hfin := hinj heq
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

private lemma append2_inj {n k : ℕ} (hk : 1 ≤ k)
    {A : Fin (k - 1) → Fin n} (hA : Function.Injective A)
    {u v : Fin n} (huv : u ≠ v) (hu : ∀ i, A i ≠ u) (hv : ∀ i, A i ≠ v) :
    Function.Injective (append2 (k := k) A u v) := by
  intro i j hij
  simp only [append2, appendK, Nat.add_sub_cancel] at hij
  by_cases hi : i.val < k
  · rw [dif_pos hi] at hij
    by_cases hj : j.val < k
    · rw [dif_pos hj] at hij
      by_cases hi' : i.val < k - 1
      · rw [dif_pos hi'] at hij
        by_cases hj' : j.val < k - 1
        · rw [dif_pos hj'] at hij
          exact Fin.ext (by simpa using congrArg Fin.val (hA hij))
        · rw [dif_neg hj'] at hij
          exact absurd hij (hu ⟨i.val, hi'⟩)
      · rw [dif_neg hi'] at hij
        by_cases hj' : j.val < k - 1
        · rw [dif_pos hj'] at hij
          exact absurd hij.symm (hu ⟨j.val, hj'⟩)
        · exact Fin.ext (by omega)
    · rw [dif_neg hj] at hij
      by_cases hi' : i.val < k - 1
      · rw [dif_pos hi'] at hij
        exact absurd hij (hv ⟨i.val, hi'⟩)
      · rw [dif_neg hi'] at hij
        exact absurd hij huv
  · rw [dif_neg hi] at hij
    by_cases hj : j.val < k
    · rw [dif_pos hj] at hij
      by_cases hj' : j.val < k - 1
      · rw [dif_pos hj'] at hij
        exact absurd hij.symm (hv ⟨j.val, hj'⟩)
      · rw [dif_neg hj'] at hij
        exact absurd hij.symm huv
    · exact Fin.ext (by omega)

private lemma append3_apply_lt {n k : ℕ} (hk : 1 ≤ k) (A : Fin (k - 1) → Fin n) (u v x : Fin n)
    (j : Fin (k + 2)) (hj : j.val < k - 1) :
    append3 (k := k) A u v x j = A ⟨j.val, hj⟩ := by
  dsimp only [append3, append2, appendK]
  rw [dif_pos (by omega), dif_pos (by omega), dif_pos hj]

private lemma append3_apply_u {n k : ℕ} (hk : 1 ≤ k) (A : Fin (k - 1) → Fin n) (u v x : Fin n) :
    append3 (k := k) A u v x ⟨k - 1, by omega⟩ = u := by
  dsimp only [append3, append2, appendK]
  rw [dif_pos (by omega), dif_pos (by omega), dif_neg (by omega)]

private lemma append3_apply_v {n k : ℕ} (hk : 1 ≤ k) (A : Fin (k - 1) → Fin n) (u v x : Fin n) :
    append3 (k := k) A u v x ⟨k, by omega⟩ = v := by
  dsimp only [append3, append2, appendK]
  rw [dif_pos (by omega), dif_neg (by omega)]

private lemma append3_apply_x {n k : ℕ} (hk : 1 ≤ k) (A : Fin (k - 1) → Fin n) (u v x : Fin n) :
    append3 (k := k) A u v x ⟨k + 1, by omega⟩ = x := by
  dsimp only [append3, append2, appendK]
  rw [dif_neg (by omega)]

private lemma append3_comp_succAbove_u {n k : ℕ} (hk : 1 ≤ k)
    (A : Fin (k - 1) → Fin n) (u v x : Fin n) :
    append3 (k := k) A u v x ∘ (⟨k - 1, by omega⟩ : Fin (k + 2)).succAbove =
      append2 (k := k) A v x := by
  funext i
  dsimp only [Function.comp_apply, Fin.succAbove]
  split_ifs with hlt
  · have hi : i.val < k - 1 := by
      have : i.castSucc < (⟨k - 1, by omega⟩ : Fin (k + 2)) := hlt
      exact this
    change append3 (k := k) A u v x ⟨i.val, by omega⟩ = append2 (k := k) A v x i
    rw [append3_apply_lt hk A u v x ⟨i.val, by omega⟩ hi]
    dsimp only [append2, appendK]
    rw [dif_pos (by omega), dif_pos hi]
  · have hi_ge : k - 1 ≤ i.val := by
      have hnot : ¬ i.val < k - 1 := by
        intro h
        exact hlt (show i.castSucc < (⟨k - 1, by omega⟩ : Fin (k + 2)) from h)
      omega
    change append3 (k := k) A u v x ⟨i.val + 1, by omega⟩ = append2 (k := k) A v x i
    by_cases hi_eq : i.val = k - 1
    · have hfin : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, append3_apply_v hk A u v x]
      dsimp only [append2, appendK]
      rw [dif_pos (by omega), dif_neg (by omega)]
    · have hi_k : i.val = k := by omega
      have hfin : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, append3_apply_x hk A u v x]
      dsimp only [append2, appendK]
      rw [dif_neg (by omega)]

private lemma append3_comp_succAbove_v {n k : ℕ} (hk : 1 ≤ k)
    (A : Fin (k - 1) → Fin n) (u v x : Fin n) :
    append3 (k := k) A u v x ∘ (⟨k, by omega⟩ : Fin (k + 2)).succAbove =
      append2 (k := k) A u x := by
  funext i
  dsimp only [Function.comp_apply, Fin.succAbove]
  split_ifs with hlt
  · have hi : i.val < k := hlt
    change append3 (k := k) A u v x ⟨i.val, by omega⟩ = append2 (k := k) A u x i
    by_cases hi' : i.val < k - 1
    · rw [append3_apply_lt hk A u v x ⟨i.val, by omega⟩ hi']
      simp only [append2, appendK, Nat.add_sub_cancel]
      rw [dif_pos hi, dif_pos hi']
    · have hfin : (⟨i.val, by omega⟩ : Fin (k + 2)) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, append3_apply_u hk A u v x]
      simp only [append2, appendK, Nat.add_sub_cancel]
      rw [dif_pos hi, dif_neg hi']
  · have hi_k : i.val = k := by
      have hnot : ¬ i.val < k := fun h => hlt h
      omega
    have hfin : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    change append3 (k := k) A u v x ⟨i.val + 1, by omega⟩ = append2 (k := k) A u x i
    rw [hfin, append3_apply_x hk A u v x]
    dsimp only [append2, appendK]
    rw [dif_neg (by omega)]

private lemma append3_comp_succAbove_x {n k : ℕ} (hk : 1 ≤ k)
    (A : Fin (k - 1) → Fin n) (u v x : Fin n) :
    append3 (k := k) A u v x ∘ (⟨k + 1, by omega⟩ : Fin (k + 2)).succAbove =
      append2 (k := k) A u v := by
  funext i
  dsimp only [Function.comp_apply, Fin.succAbove]
  split_ifs with hlt
  · change append3 (k := k) A u v x ⟨i.val, by omega⟩ = append2 (k := k) A u v i
    simp only [append3, appendK]
    rw [dif_pos (by omega)]
    exact congrArg (append2 (k := k) A u v) (Fin.ext rfl)
  · exfalso
    have : i.val < k + 1 := i.isLt
    exact hlt this

/-! ### Section 2: The 1-step Dynkin-local reduction identity -/

private lemma three_term_adj_rel {n k : ℕ} (K : Type*) [CommRing K]
    (hk1 : 1 ≤ k) (hk1_le : k + 1 ≤ n - 1)
    (A : Fin (k - 1) → Fin n) (u v x : Fin n) :
    pluckerAlt n K hk1 (by omega) (appendK (k := k) A x) *
      pluckerAlt n K (by omega) hk1_le (append2 (k := k) A u v) -
    pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
      pluckerAlt n K (by omega) hk1_le (append2 (k := k) A u x) +
    pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
      pluckerAlt n K (by omega) hk1_le (append2 (k := k) A v x) =
    ((-1 : ℤ) ^ (k + 1) : MvPolynomial (PluckerIdx n) K) *
      pluckerRel n K hk1 (Nat.le_succ k) hk1_le A (append3 (k := k) A u v x) := by
  let R := MvPolynomial (PluckerIdx n) K
  let ju : Fin (k + 2) := ⟨k - 1, by omega⟩
  let jv : Fin (k + 2) := ⟨k, by omega⟩
  let jx : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hrel : pluckerRel n K hk1 (Nat.le_succ k) hk1_le A (append3 (k := k) A u v x) =
      ((-1 : ℤ) ^ (k - 1) : R) *
        pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
        pluckerAlt n K (by omega) hk1_le (append2 (k := k) A v x) +
      ((-1 : ℤ) ^ k : R) *
        pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
        pluckerAlt n K (by omega) hk1_le (append2 (k := k) A u x) +
      ((-1 : ℤ) ^ (k + 1) : R) *
        pluckerAlt n K hk1 (by omega) (appendK (k := k) A x) *
        pluckerAlt n K (by omega) hk1_le (append2 (k := k) A u v) := by
    unfold pluckerRel
    have hsub : ∀ j ∈ (Finset.univ : Finset (Fin (k + 2))),
        j ∉ ({ju, jv, jx} : Finset (Fin (k + 2))) →
        ((-1 : ℤ) ^ j.val : R) *
          pluckerAlt n K hk1 (by omega)
            (fun i : Fin k => if hi : i.val < k - 1 then A ⟨i.val, hi⟩ else append3 (k := k) A u v x j) *
          pluckerAlt n K (by omega) hk1_le (append3 (k := k) A u v x ∘ j.succAbove) = 0 := by
      intro j _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hj_lt : j.val < k - 1 := by
        have h1 : j.val ≠ k - 1 := fun h => hnot.1 (Fin.ext h)
        have h2 : j.val ≠ k := fun h => hnot.2.1 (Fin.ext h)
        have h3 : j.val ≠ k + 1 := fun h => hnot.2.2 (Fin.ext h)
        omega
      rw [append3_apply_lt hk1 A u v x j hj_lt]
      have hzero : pluckerAlt n K hk1 (by omega) (appendK (k := k) A (A ⟨j.val, hj_lt⟩)) = 0 :=
        pluckerAlt_eq_zero_of_not_inj K hk1 (by omega) (appendK_not_inj_of_mem hk1 A)
      change ((-1 : ℤ) ^ j.val : R) *
          pluckerAlt n K hk1 (by omega) (appendK (k := k) A (A ⟨j.val, hj_lt⟩)) * _ = 0
      rw [hzero, mul_zero, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({ju, jv, jx} : Finset (Fin (k + 2)))) hsub]
    have hne1 : ju ∉ ({jv, jx} : Finset (Fin (k + 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ju, jv, jx, Fin.ext_iff]
      omega
    have hne2 : jv ∉ ({jx} : Finset (Fin (k + 2))) := by
      simp only [Finset.mem_singleton, jv, jx, Fin.ext_iff]
      omega
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    dsimp only [ju, jv, jx]
    rw [append3_apply_u hk1, append3_apply_v hk1, append3_apply_x hk1,
        append3_comp_succAbove_u hk1, append3_comp_succAbove_v hk1, append3_comp_succAbove_x hk1]
    unfold appendK
    ring
  rw [hrel]
  have hs1 : ((-1 : ℤ) ^ (k + 1) : R) * ((-1 : ℤ) ^ (k - 1) : R) = 1 := by
    rw [← pow_add, show (k + 1) + (k - 1) = 2 * k by omega, pow_mul]
    norm_num
  have hs2 : ((-1 : ℤ) ^ (k + 1) : R) * ((-1 : ℤ) ^ k : R) = -1 := by
    rw [← pow_add, show (k + 1) + k = 2 * k + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hs3 : ((-1 : ℤ) ^ (k + 1) : R) * ((-1 : ℤ) ^ (k + 1) : R) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hexp :
      ((-1 : ℤ) ^ (k + 1) : R) *
        (((-1 : ℤ) ^ (k - 1) : R) *
          pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
          pluckerAlt n K (by omega) hk1_le (append2 (k := k) A v x) +
        ((-1 : ℤ) ^ k : R) *
          pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
          pluckerAlt n K (by omega) hk1_le (append2 (k := k) A u x) +
        ((-1 : ℤ) ^ (k + 1) : R) *
          pluckerAlt n K hk1 (by omega) (appendK (k := k) A x) *
          pluckerAlt n K (by omega) hk1_le (append2 (k := k) A u v)) =
      (((-1 : ℤ) ^ (k + 1) : R) * ((-1 : ℤ) ^ (k - 1) : R)) *
        (pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
         pluckerAlt n K (by omega) hk1_le (append2 (k := k) A v x)) +
      (((-1 : ℤ) ^ (k + 1) : R) * ((-1 : ℤ) ^ k : R)) *
        (pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
         pluckerAlt n K (by omega) hk1_le (append2 (k := k) A u x)) +
      (((-1 : ℤ) ^ (k + 1) : R) * ((-1 : ℤ) ^ (k + 1) : R)) *
        (pluckerAlt n K hk1 (by omega) (appendK (k := k) A x) *
         pluckerAlt n K (by omega) hk1_le (append2 (k := k) A u v)) := by ring
  rw [hexp, hs1, hs2, hs3]
  ring

private lemma one_step_dynkin_reduction {n k l : ℕ} (K : Type*) [CommRing K]
    (hk1 : 1 ≤ k) (hkl2 : k + 2 ≤ l) (hl2 : l ≤ n - 1)
    (A : Fin (k - 1) → Fin n) (B : Fin (l + 1) → Fin n) (u v : Fin n) :
    pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u v) *
      pluckerRel n K hk1 (by omega) hl2 A B -
    pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
      pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A u) B +
    pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
      pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A v) B ∈
    dynkinLocalIdeal n K := by
  let R := MvPolynomial (PluckerIdx n) K
  have hsum_eq :
      pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u v) *
        pluckerRel n K hk1 (by omega) hl2 A B -
      pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
        pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A u) B +
      pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
        pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A v) B =
      ∑ j : Fin (l + 1),
        (((-1 : ℤ) ^ j.val : R) * ((-1 : ℤ) ^ (k + 1) : R) *
          pluckerAlt n K (by omega) hl2 (B ∘ j.succAbove)) *
        pluckerRel n K hk1 (Nat.le_succ k) (by omega) A (append3 (k := k) A u v (B j)) := by
    conv_lhs => unfold pluckerRel
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h3 := three_term_adj_rel K hk1 (by omega : k + 1 ≤ n - 1) A u v (B j)
    have h1 : pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u v) *
        (((-1 : ℤ) ^ j.val : R) *
          pluckerAlt n K hk1 (by omega) (appendK (k := k) A (B j)) *
          pluckerAlt n K (by omega) hl2 (B ∘ j.succAbove)) -
      pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
        (((-1 : ℤ) ^ j.val : R) *
          pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u (B j)) *
          pluckerAlt n K (by omega) hl2 (B ∘ j.succAbove)) +
      pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
        (((-1 : ℤ) ^ j.val : R) *
          pluckerAlt n K (by omega) (by omega) (append2 (k := k) A v (B j)) *
          pluckerAlt n K (by omega) hl2 (B ∘ j.succAbove)) =
      (((-1 : ℤ) ^ j.val : R) * pluckerAlt n K (by omega) hl2 (B ∘ j.succAbove)) *
        (pluckerAlt n K hk1 (by omega) (appendK (k := k) A (B j)) *
          pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u v) -
         pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
          pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u (B j)) +
         pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
          pluckerAlt n K (by omega) (by omega) (append2 (k := k) A v (B j))) := by ring
    change pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u v) *
        (((-1 : ℤ) ^ j.val : R) *
          pluckerAlt n K hk1 (by omega) (appendK (k := k) A (B j)) *
          pluckerAlt n K (by omega) hl2 (B ∘ j.succAbove)) -
      pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
        (((-1 : ℤ) ^ j.val : R) *
          pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u (B j)) *
          pluckerAlt n K (by omega) hl2 (B ∘ j.succAbove)) +
      pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
        (((-1 : ℤ) ^ j.val : R) *
          pluckerAlt n K (by omega) (by omega) (append2 (k := k) A v (B j)) *
          pluckerAlt n K (by omega) hl2 (B ∘ j.succAbove)) = _
    rw [h1, h3]
    ring
  rw [hsum_eq]
  apply Submodule.sum_mem
  intro j _
  apply Ideal.mul_mem_left
  exact Ideal.subset_span ⟨k, k + 1, hk1, Nat.le_succ k, by omega, A, append3 (k := k) A u v (B j),
    Or.inr rfl, rfl⟩

/-! ### Section 3: Monomial saturation and Laurent-ring ideal equality -/

private lemma pluckerRel_monomial_mem {n : ℕ} (K : Type*) [CommRing K] :
    ∀ (gap : ℕ) (k l : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ l) (hl2 : l ≤ n - 1),
      l - k = gap →
      ∀ (A : Fin (k - 1) → Fin n) (B : Fin (l + 1) → Fin n),
        ∃ m ∈ pluckerMonoid n K, m * pluckerRel n K hk1 hkl hl2 A B ∈ dynkinLocalIdeal n K := by
  intro gap
  induction gap with
  | zero =>
      intro k l hk1 hkl hl2 hgap A B
      refine ⟨1, Submonoid.one_mem _, ?_⟩
      rw [one_mul]
      exact Ideal.subset_span ⟨k, l, hk1, hkl, hl2, A, B, Or.inl (by omega), rfl⟩
  | succ g ih =>
      intro k l hk1 hkl hl2 hgap A B
      cases g with
      | zero =>
          refine ⟨1, Submonoid.one_mem _, ?_⟩
          rw [one_mul]
          exact Ideal.subset_span ⟨k, l, hk1, hkl, hl2, A, B, Or.inr (by omega), rfl⟩
      | succ g' =>
          by_cases hA : Function.Injective A
          · have hcard_compl : 2 ≤ (Finset.univ \ Finset.univ.image A).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
              have himg : (Finset.univ.image A).card ≤ k - 1 := by
                calc (Finset.univ.image A).card ≤ (Finset.univ : Finset (Fin (k - 1))).card :=
                      Finset.card_image_le
                  _ = k - 1 := by simp
              omega
            obtain ⟨u, hu_mem, v, hv_mem, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ Finset.univ.image A).card)
            rw [Finset.mem_sdiff, Finset.mem_image] at hu_mem hv_mem
            have hu : ∀ i, A i ≠ u := fun i hi => hu_mem.2 ⟨i, Finset.mem_univ i, hi⟩
            have hv : ∀ i, A i ≠ v := fun i hi => hv_mem.2 ⟨i, Finset.mem_univ i, hi⟩
            obtain ⟨m1, hm1_mem, hm1_rel⟩ :=
              ih (k + 1) l (by omega) (by omega) hl2 (by omega) (appendK (k := k) A u) B
            obtain ⟨m2, hm2_mem, hm2_rel⟩ :=
              ih (k + 1) l (by omega) (by omega) hl2 (by omega) (appendK (k := k) A v) B
            have hinj2 : Function.Injective (append2 (k := k) A u v) :=
              append2_inj hk1 hA huv hu hv
            let idx : PluckerIdx n := ⟨Finset.univ.image (append2 (k := k) A u v), by
              rw [Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin]
              omega⟩
            let sgn : MvPolynomial (PluckerIdx n) K := (invSign (append2 (k := k) A u v) : ℤ)
            have hX_mem : MvPolynomial.X idx ∈ pluckerMonoid n K :=
              Submonoid.subset_closure ⟨idx, rfl⟩
            have halt_eq : pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u v) =
                sgn * MvPolynomial.X idx := by
              unfold pluckerAlt
              rw [dif_pos hinj2]
            have hsgn_sq : sgn * sgn = 1 := by
              dsimp only [sgn]
              rw [← Int.cast_mul, invSign_mul_self, Int.cast_one]
            refine ⟨m1 * m2 * MvPolynomial.X idx,
              Submonoid.mul_mem _ (Submonoid.mul_mem _ hm1_mem hm2_mem) hX_mem, ?_⟩
            have hstep := one_step_dynkin_reduction K hk1 (by omega : k + 2 ≤ l) hl2 A B u v
            have h1 : (sgn * m1 * m2) *
                (pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u v) *
                  pluckerRel n K hk1 hkl hl2 A B -
                pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
                  pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A u) B +
                pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
                  pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A v) B) ∈
                dynkinLocalIdeal n K := Ideal.mul_mem_left _ _ hstep
            have h2 : (sgn * m2 * pluckerAlt n K hk1 (by omega) (appendK (k := k) A v)) *
                (m1 * pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A u) B) ∈
                dynkinLocalIdeal n K := Ideal.mul_mem_left _ _ hm1_rel
            have h3 : (sgn * m1 * pluckerAlt n K hk1 (by omega) (appendK (k := k) A u)) *
                (m2 * pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A v) B) ∈
                dynkinLocalIdeal n K := Ideal.mul_mem_left _ _ hm2_rel
            have hcomb := Ideal.sub_mem _ (Ideal.add_mem _ h1 h2) h3
            have halg : (m1 * m2 * MvPolynomial.X idx) * pluckerRel n K hk1 hkl hl2 A B =
                (sgn * m1 * m2) *
                  (pluckerAlt n K (by omega) (by omega) (append2 (k := k) A u v) *
                    pluckerRel n K hk1 hkl hl2 A B -
                  pluckerAlt n K hk1 (by omega) (appendK (k := k) A v) *
                    pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A u) B +
                  pluckerAlt n K hk1 (by omega) (appendK (k := k) A u) *
                    pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A v) B) +
                (sgn * m2 * pluckerAlt n K hk1 (by omega) (appendK (k := k) A v)) *
                  (m1 * pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A u) B) -
                (sgn * m1 * pluckerAlt n K hk1 (by omega) (appendK (k := k) A u)) *
                  (m2 * pluckerRel n K (k := k + 1) (by omega) (by omega) hl2 (appendK (k := k) A v) B) := by
              rw [halt_eq]
              have hsq : (sgn * m1 * m2) * ((sgn * MvPolynomial.X idx) * pluckerRel n K hk1 hkl hl2 A B) =
                  (sgn * sgn) * ((m1 * m2 * MvPolynomial.X idx) * pluckerRel n K hk1 hkl hl2 A B) := by ring
              calc (m1 * m2 * MvPolynomial.X idx) * pluckerRel n K hk1 hkl hl2 A B
                  = (sgn * sgn) * ((m1 * m2 * MvPolynomial.X idx) * pluckerRel n K hk1 hkl hl2 A B) := by
                      rw [hsgn_sq, one_mul]
                _ = (sgn * m1 * m2) * ((sgn * MvPolynomial.X idx) * pluckerRel n K hk1 hkl hl2 A B) :=
                      hsq.symm
                _ = _ := by ring
            rw [halg]
            exact hcomb
          · refine ⟨1, Submonoid.one_mem _, ?_⟩
            have hzero : pluckerRel n K hk1 hkl hl2 A B = 0 := by
              unfold pluckerRel
              apply Finset.sum_eq_zero
              intro j _
              have hz := pluckerAlt_eq_zero_of_not_inj K hk1 (le_trans hkl hl2)
                (appendK_not_inj_of_not_inj hk1 hA (B j))
              change ((-1 : ℤ) ^ j.val : MvPolynomial (PluckerIdx n) K) *
                pluckerAlt n K hk1 (le_trans hkl hl2) (appendK (k := k) A (B j)) * _ = 0
              rw [hz, mul_zero, zero_mul]
            rw [hzero, mul_zero]
            exact Ideal.zero_mem _

private lemma dynkin_le_plucker (K : Type) [CommRing K] (n : ℕ) :
    dynkinLocalIdeal n K ≤ pluckerIdeal n K := by
  apply Ideal.span_mono
  rintro r ⟨k, l, hk1, hkl, hl2, A, B, _, rfl⟩
  exact ⟨k, l, hk1, hkl, hl2, A, B, rfl⟩

private lemma plucker_monomial_saturation (K : Type) [CommRing K] (n : ℕ)
    {f : MvPolynomial (PluckerIdx n) K} (hf : f ∈ pluckerIdeal n K) :
    ∃ m ∈ pluckerMonoid n K, m * f ∈ dynkinLocalIdeal n K := by
  refine Submodule.span_induction (p := fun f _ => ∃ m ∈ pluckerMonoid n K, m * f ∈ dynkinLocalIdeal n K)
    ?_ ?_ ?_ ?_ hf
  · rintro r ⟨k, l, hk1, hkl, hl2, A, B, rfl⟩
    exact pluckerRel_monomial_mem K (l - k) k l hk1 hkl hl2 rfl A B
  · exact ⟨1, Submonoid.one_mem _, by rw [mul_zero]; exact Ideal.zero_mem _⟩
  · rintro x y _ _ ⟨m1, hm1, hx⟩ ⟨m2, hm2, hy⟩
    refine ⟨m1 * m2, Submonoid.mul_mem _ hm1 hm2, ?_⟩
    have : (m1 * m2) * (x + y) = m2 * (m1 * x) + m1 * (m2 * y) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hy)
  · rintro a x _ ⟨m, hm, hx⟩
    refine ⟨m, hm, ?_⟩
    have : m * (a • x) = a * (m * x) := by rw [smul_eq_mul]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ hx

private lemma laurent_ideals_eq (K : Type) [CommRing K] (n : ℕ) :
    Ideal.map (algebraMap (MvPolynomial (PluckerIdx n) K) (LaurentPlucker n K))
      (pluckerIdeal n K) =
    Ideal.map (algebraMap (MvPolynomial (PluckerIdx n) K) (LaurentPlucker n K))
      (dynkinLocalIdeal n K) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap]
    obtain ⟨m, hm, hmf⟩ := plucker_monomial_saturation K n hf
    have hunit : IsUnit (algebraMap (MvPolynomial (PluckerIdx n) K) (LaurentPlucker n K) m) :=
      IsLocalization.map_units (LaurentPlucker n K) ⟨m, hm⟩
    rcases hunit with ⟨u, hu⟩
    have hmem : algebraMap (MvPolynomial (PluckerIdx n) K) (LaurentPlucker n K) (m * f) ∈
        Ideal.map (algebraMap (MvPolynomial (PluckerIdx n) K) (LaurentPlucker n K))
          (dynkinLocalIdeal n K) :=
      Ideal.mem_map_of_mem _ hmf
    have hmul : ((u⁻¹ : (LaurentPlucker n K)ˣ) : LaurentPlucker n K) *
        algebraMap (MvPolynomial (PluckerIdx n) K) (LaurentPlucker n K) (m * f) ∈
        Ideal.map (algebraMap (MvPolynomial (PluckerIdx n) K) (LaurentPlucker n K))
          (dynkinLocalIdeal n K) :=
      Ideal.mul_mem_left _ _ hmem
    rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul] at hmul
    exact hmul
  · exact Ideal.map_mono (dynkin_le_plucker K n)

/-! ### Section 4: Strict containment `J < I` in the polynomial ring for `n ≥ 4` -/

private lemma dynkin_lt_plucker (K : Type) [CommRing K] [Nontrivial K] (n : ℕ) (hn : 4 ≤ n) :
    dynkinLocalIdeal n K < pluckerIdeal n K := by
  refine lt_of_le_of_ne (dynkin_le_plucker K n) ?_
  intro heq
  let s0 : Finset (Fin n) := {⟨0, by omega⟩}
  let s123 : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  let evalMap : PluckerIdx n → MvPolynomial (Fin 2) K := fun s =>
    if s.1 = s0 then MvPolynomial.X 0
    else if s.1 = s123 then MvPolynomial.X 1
    else 0
  let φ : MvPolynomial (PluckerIdx n) K →+* MvPolynomial (Fin 2) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C evalMap
  let targetIdeal : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) K))
  have hs0_card : s0.card = 1 := by simp [s0]
  have hs123_card : s123.card = 3 := by
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h13 : (⟨1, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
    have h23 : (⟨2, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
    simp [s123, h12, h13, h23]
  have hφ_alt : ∀ {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) (f : Fin k → Fin n),
      (k = 1 → ∃ c : K, φ (pluckerAlt n K hk1 hk2 f) = MvPolynomial.C c * MvPolynomial.X 0) ∧
      (k = 3 → ∃ c : K, φ (pluckerAlt n K hk1 hk2 f) = MvPolynomial.C c * MvPolynomial.X 1) ∧
      (k ≠ 1 → k ≠ 3 → φ (pluckerAlt n K hk1 hk2 f) = 0) := by
    intro k hk1 hk2 f
    unfold pluckerAlt
    split_ifs with hinj
    · have hcard : (Finset.univ.image f).card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      refine ⟨?_, ?_, ?_⟩
      · intro hk
        rw [map_mul, map_intCast]
        dsimp only [φ]
        rw [MvPolynomial.eval₂Hom_X']
        dsimp only [evalMap]
        split_ifs with h1 h2
        · exact ⟨(invSign f : K), by simp⟩
        · exfalso; rw [h2, hs123_card] at hcard; omega
        · exact ⟨0, by simp⟩
      · intro hk
        rw [map_mul, map_intCast]
        dsimp only [φ]
        rw [MvPolynomial.eval₂Hom_X']
        dsimp only [evalMap]
        split_ifs with h1 h2
        · exfalso; rw [h1, hs0_card] at hcard; omega
        · exact ⟨(invSign f : K), by simp⟩
        · exact ⟨0, by simp⟩
      · intro hk1' hk3'
        rw [map_mul, map_intCast]
        dsimp only [φ]
        rw [MvPolynomial.eval₂Hom_X']
        dsimp only [evalMap]
        split_ifs with h1 h2
        · exfalso; rw [h1, hs0_card] at hcard; exact hk1' hcard.symm
        · exfalso; rw [h2, hs123_card] at hcard; exact hk3' hcard.symm
        · simp
    · exact ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩, fun _ _ => by simp⟩
  have hJ_le : ∀ r ∈ dynkinLocalIdeal n K, φ r ∈ targetIdeal := by
    intro r hr
    refine Submodule.span_induction (p := fun r _ => φ r ∈ targetIdeal) ?_ ?_ ?_ ?_ hr
    · rintro r ⟨k, l, hk1, hkl, hl2, A, B, hloc, rfl⟩
      unfold pluckerRel
      rw [map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [map_mul, map_mul]
      rcases hloc with hlk | hlk
      all_goals subst l
      · by_cases hk : k = 1
        · obtain ⟨c1, hc1⟩ := (hφ_alt hk1 hl2 (appendK (k := k) A (B j))).1 hk
          obtain ⟨c2, hc2⟩ := (hφ_alt hk1 hl2 (B ∘ j.succAbove)).1 hk
          change φ _ * φ (pluckerAlt n K hk1 hl2 (appendK (k := k) A (B j))) *
            φ (pluckerAlt n K hk1 hl2 (B ∘ j.succAbove)) ∈ targetIdeal
          rw [hc1, hc2]
          have hmem0 : MvPolynomial.X 0 ^ 2 ∈ targetIdeal :=
            Ideal.subset_span (Set.mem_insert _ _)
          have hmul : φ ((-1 : ℤ) ^ j.val : MvPolynomial (PluckerIdx n) K) *
              (MvPolynomial.C c1 * MvPolynomial.X 0) * (MvPolynomial.C c2 * MvPolynomial.X 0) =
              (φ ((-1 : ℤ) ^ j.val : MvPolynomial (PluckerIdx n) K) *
                MvPolynomial.C c1 * MvPolynomial.C c2) * MvPolynomial.X 0 ^ 2 := by ring
          rw [hmul]
          exact Ideal.mul_mem_left _ _ hmem0
        · by_cases hk3 : k = 3
          · obtain ⟨c1, hc1⟩ := (hφ_alt hk1 hl2 (appendK (k := k) A (B j))).2.1 hk3
            obtain ⟨c2, hc2⟩ := (hφ_alt hk1 hl2 (B ∘ j.succAbove)).2.1 hk3
            change φ _ * φ (pluckerAlt n K hk1 hl2 (appendK (k := k) A (B j))) *
              φ (pluckerAlt n K hk1 hl2 (B ∘ j.succAbove)) ∈ targetIdeal
            rw [hc1, hc2]
            have hmem1 : MvPolynomial.X 1 ^ 2 ∈ targetIdeal :=
              Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            have hmul : φ ((-1 : ℤ) ^ j.val : MvPolynomial (PluckerIdx n) K) *
                (MvPolynomial.C c1 * MvPolynomial.X 1) * (MvPolynomial.C c2 * MvPolynomial.X 1) =
                (φ ((-1 : ℤ) ^ j.val : MvPolynomial (PluckerIdx n) K) *
                  MvPolynomial.C c1 * MvPolynomial.C c2) * MvPolynomial.X 1 ^ 2 := by ring
            rw [hmul]
            exact Ideal.mul_mem_left _ _ hmem1
          · have hz := (hφ_alt hk1 hl2 (appendK (k := k) A (B j))).2.2 hk hk3
            change φ _ * φ (pluckerAlt n K hk1 hl2 (appendK (k := k) A (B j))) * _ ∈ targetIdeal
            rw [hz, mul_zero, zero_mul]
            exact Ideal.zero_mem _
      · by_cases hk : k = 1 ∨ k = 3
        · have hz2 := (hφ_alt (by omega : 1 ≤ k + 1) hl2 (B ∘ j.succAbove)).2.2
            (by omega) (by omega)
          rw [hz2, mul_zero]
          exact Ideal.zero_mem _
        · push Not at hk
          have hz1 := (hφ_alt hk1 (by omega) (appendK (k := k) A (B j))).2.2 hk.1 hk.2
          change φ _ * φ (pluckerAlt n K hk1 (by omega) (appendK (k := k) A (B j))) * _ ∈ targetIdeal
          rw [hz1, mul_zero, zero_mul]
          exact Ideal.zero_mem _
    · rw [map_zero]; exact Ideal.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
    · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  -- Construct the witness relation R(∅; (0,1,2,3)) ∈ pluckerIdeal n K
  let A0 : Fin 0 → Fin n := Fin.elim0
  let B0 : Fin 4 → Fin n := fun j => ⟨j.val, by omega⟩
  let wit : MvPolynomial (PluckerIdx n) K :=
    pluckerRel n K (by omega : 1 ≤ 1) (by omega : 1 ≤ 3) (by omega : 3 ≤ n - 1) A0 B0
  have hwit_mem : wit ∈ pluckerIdeal n K :=
    Ideal.subset_span ⟨1, 3, by omega, by omega, by omega, A0, B0, rfl⟩
  rw [← heq] at hwit_mem
  have hφ_wit_mem : φ wit ∈ targetIdeal := hJ_le wit hwit_mem
  -- Compute φ wit = X 0 * X 1
  have hφ_wit : φ wit = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    unfold wit pluckerRel
    rw [map_sum, Fin.sum_univ_four]
    have ht0 : φ (((-1 : ℤ) ^ (0 : Fin 4).val : MvPolynomial (PluckerIdx n) K) *
        pluckerAlt n K (by omega) (by omega)
          (fun i : Fin 1 => if hi : i.val < 0 then A0 ⟨i.val, hi⟩ else B0 0) *
        pluckerAlt n K (by omega) (by omega) (B0 ∘ (0 : Fin 4).succAbove)) =
        MvPolynomial.X 0 * MvPolynomial.X 1 := by
      have hinj1 : Function.Injective (fun _i : Fin 1 => B0 0) := fun a b _ => Subsingleton.elim a b
      have hinj3 : Function.Injective (B0 ∘ (0 : Fin 4).succAbove) := by
        intro a b hab
        have hval := congrArg Fin.val hab
        dsimp only [Function.comp_apply, B0, Fin.succAbove] at hval
        fin_cases a <;> fin_cases b <;> simp at hval ⊢
      have hsgn1 : invSign (fun _i : Fin 1 => B0 0) = 1 := by
        unfold invSign
        have hemp : Finset.univ.filter (fun p : Fin 1 × Fin 1 => p.1 < p.2 ∧ B0 0 < B0 0) = ∅ := by
          ext ⟨a, b⟩; fin_cases a; fin_cases b; simp
        rw [hemp]; simp
      have hsgn3 : invSign (B0 ∘ (0 : Fin 4).succAbove) = 1 := by
        unfold invSign
        have hemp : Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
            p.1 < p.2 ∧ (B0 ∘ (0 : Fin 4).succAbove) p.2 < (B0 ∘ (0 : Fin 4).succAbove) p.1) = ∅ := by
          ext ⟨a, b⟩
          fin_cases a <;> fin_cases b <;> simp [B0]
        rw [hemp]; simp
      have himg1 : Finset.univ.image (fun _i : Fin 1 => B0 0) = s0 := by
        ext x; simp [s0, B0]
      have himg3 : Finset.univ.image (B0 ∘ (0 : Fin 4).succAbove) = s123 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, s123, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩
          fin_cases a <;> simp [B0]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, by simp [B0]⟩
          · exact ⟨1, by simp [B0]⟩
          · exact ⟨2, by simp [B0]⟩
      rw [map_mul, map_mul]
      have hf1 : (fun i : Fin 1 => if hi : i.val < 0 then A0 ⟨i.val, hi⟩ else B0 0) =
          (fun _i : Fin 1 => B0 0) := by
        funext i; simp
      rw [hf1]
      unfold pluckerAlt
      rw [dif_pos hinj1, dif_pos hinj3, hsgn1, hsgn3]
      simp only [Fin.val_zero, pow_zero, Int.cast_one, one_mul, map_one, φ, MvPolynomial.eval₂Hom_X']
      dsimp only [evalMap]
      rw [if_pos himg1, if_neg (by rw [himg3]; intro h; rw [h, hs0_card] at hs123_card; omega),
          if_pos himg3]
    have ht_zero : ∀ j : Fin 4, j ≠ 0 →
        φ (((-1 : ℤ) ^ j.val : MvPolynomial (PluckerIdx n) K) *
          pluckerAlt n K (by omega) (by omega)
            (fun i : Fin 1 => if hi : i.val < 0 then A0 ⟨i.val, hi⟩ else B0 j) *
          pluckerAlt n K (by omega) (by omega) (B0 ∘ j.succAbove)) = 0 := by
      intro j hj
      rw [map_mul, map_mul]
      have hf1 : (fun i : Fin 1 => if hi : i.val < 0 then A0 ⟨i.val, hi⟩ else B0 j) =
          (fun _i : Fin 1 => B0 j) := by
        funext i; simp
      rw [hf1]
      unfold pluckerAlt
      have hinj1 : Function.Injective (fun _i : Fin 1 => B0 j) := fun a b _ => Subsingleton.elim a b
      rw [dif_pos hinj1, map_mul]
      dsimp only [φ]
      rw [MvPolynomial.eval₂Hom_X']
      dsimp only [evalMap]
      have hne0 : Finset.univ.image (fun _i : Fin 1 => B0 j) ≠ s0 := by
        intro h
        have hmem : B0 j ∈ s0 := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)
        simp only [s0, Finset.mem_singleton, B0, Fin.ext_iff] at hmem
        exact hj (Fin.ext hmem)
      have hne123 : Finset.univ.image (fun _i : Fin 1 => B0 j) ≠ s123 := by
        intro h
        have hc : (Finset.univ.image (fun _i : Fin 1 => B0 j)).card = 1 := by simp
        rw [h, hs123_card] at hc
        omega
      rw [if_neg hne0, if_neg hne123, mul_zero, mul_zero, zero_mul]
    rw [ht0, ht_zero 1 (by decide), ht_zero 2 (by decide), ht_zero 3 (by decide)]
    ring
  rw [hφ_wit] at hφ_wit_mem
  let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hmul_sq_zero : ∀ (i : Fin 2) (a : MvPolynomial (Fin 2) K),
      MvPolynomial.coeff d11 (a * MvPolynomial.X i ^ 2) = 0 := by
    intro i a
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_X_pow]
    split_ifs with hsingle
    · exfalso
      have hval := congrArg (fun f : Fin 2 →₀ ℕ => f i) hx
      simp only [Finsupp.add_apply, d11] at hval
      rw [← hsingle, Finsupp.single_eq_same] at hval
      fin_cases i <;> simp at hval
    · simp
  rw [Ideal.mem_span_pair] at hφ_wit_mem
  rcases hφ_wit_mem with ⟨a, b, hab⟩
  have h0 : MvPolynomial.coeff d11 (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = 0 := by
    rw [← hab, MvPolynomial.coeff_add,
        hmul_sq_zero 0 a, hmul_sq_zero 1 b, add_zero]
  have h1 : MvPolynomial.coeff d11 (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        MvPolynomial.coeff_monomial, if_pos rfl]
  exact one_ne_zero (h1.symm.trans h0)

end OMA.P_mo_339079

theorem OMA.solution : type_of% @OMA.S_mo_339079.main := by
  refine ⟨fun K _ n _ => ⟨OMA.P_mo_339079.dynkin_le_plucker K n,
    fun f hf => OMA.P_mo_339079.plucker_monomial_saturation K n hf,
    OMA.P_mo_339079.laurent_ideals_eq K n⟩,
    fun K _ _ n hn => OMA.P_mo_339079.dynkin_lt_plucker K n hn⟩
