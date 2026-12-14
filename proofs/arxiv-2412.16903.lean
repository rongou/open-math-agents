import OMAStatements.S_arxiv_2412_16903
import Mathlib

namespace OMA.S_arxiv_2412_16903

lemma mul_basis (S : Set ℕ) (s t : ℕ+) :
    mul S (Finsupp.single s 1) (Finsupp.single t 1) = bp S s t := by
  classical
  simp [mul]
lemma prodComm (S : Set ℕ) (u v) : mul S u v = mul S v u := by
  classical
  have h (s t : ℕ+) : bp S s t = bp S t s := by
    by_cases e : s = t
    · subst t; rfl
    · have ne : (s : ℕ) ≠ t := fun z => e (PNat.coe_injective z)
      simp [bp, ne, ne.symm, min_comm]
  unfold mul
  rw [Finsupp.sum_comm]
  simp_rw [h _ _, Int.mul_comm]
lemma prodAdd (S : Set ℕ) (u u' v : ℕ+ →₀ ℤ) : mul S (u+u') v = mul S u v + mul S u' v := by
  classical
  unfold mul
  apply Finsupp.sum_add_index'
  · simp
  · intros; simp only [add_mul, add_smul, Finsupp.sum_add]
lemma prodAddR (S : Set ℕ) (u v w) : mul S u (v+w) = mul S u v + mul S u w := by
  simpa only [prodComm S u] using prodAdd S v w u
lemma prodZero (S : Set ℕ) (u) : mul S 0 u = 0 := by simp [mul]
lemma prodZeroR (S : Set ℕ) (u) : mul S u 0 = 0 := by rw [prodComm, prodZero]
lemma prodScale (S : Set ℕ) (a : ℤ) (u v) : mul S (a • u) v = a • mul S u v := by
  let L : (ℕ+ →₀ ℤ) →+ (ℕ+ →₀ ℤ) := ⟨⟨fun z => mul S z v, prodZero S v⟩, fun p q => prodAdd S p q v⟩
  exact map_zsmul L a u
lemma prodScaleR (S : Set ℕ) (a : ℤ) (u v) : mul S u (a • v) = a • mul S u v := by
  rw [prodComm S u (a • v), prodScale, prodComm S v u]
lemma x_pos (s : ℕ+) : x s = Finsupp.single s 1 := by simp [x]
lemma x_zero : x 0 = 0 := by simp [x]

open Classical
lemma prodXX (S : Set ℕ) (a b : ℕ) : mul S (x a) (x b) =
    if a = b ∧ a ∈ S ∧ 0 < a then x (a-1) + x (a+1) else x (min a b) + x (min a b) := by
  by_cases ha : a = 0
  · subst a; simp [x_zero, prodZero]
  by_cases hb : b = 0
  · subst b; simp [x_zero, prodZeroR, ha]
  let p : ℕ+ := ⟨a, Nat.pos_of_ne_zero ha⟩
  let q : ℕ+ := ⟨b, Nat.pos_of_ne_zero hb⟩
  have hpa : x a = Finsupp.single p 1 := by
    change x (p : ℕ) = Finsupp.single p 1
    rw [x_pos]
  have hqb : x b = Finsupp.single q 1 := by
    change x (q : ℕ) = Finsupp.single q 1
    rw [x_pos]
  rw [hpa, hqb, mul_basis]
  by_cases hab : a = b
  · subst b
    by_cases hs : a ∈ S
    · simp [bp, hs, p, q, ha, two_smul] <;> omega
    · simp [bp, hs, p, q, ha, two_smul]
  · have hpq : p ≠ q := by
      intro z; apply hab; exact congrArg (fun z : ℕ+ => (z : ℕ)) z
    simp [bp, hab, hpq, p, q, two_smul]
lemma prodOrd (S : Set ℕ) (a b : ℕ) (h : ¬ (a = b ∧ a ∈ S ∧ 0 < a)) :
    mul S (x a) (x b) = x (min a b) + x (min a b) := by simp [prodXX, h]

lemma squareAssoc (S : Set ℕ) (hs : ∀ n, n ∈ S → n+1 ∉ S) (a b : ℕ) (ne : a ≠ b) :
    mul S (mul S (x a) (x a)) (x b) = mul S (x a) (mul S (x a) (x b)) := by
  rw [prodOrd S a b (by tauto), prodAddR]
  by_cases ha : a ∈ S ∧ 0 < a
  · rw [prodXX S a a, if_pos ⟨rfl, ha⟩, prodAdd]
    have h₁ : a-1 ∉ S := by
      intro h
      have hh := hs (a-1) h
      rw [show a-1+1=a by omega] at hh
      exact hh ha.1
    rw [prodOrd S (a-1) b (by tauto), prodOrd S (a+1) b (by have := hs a ha.1; tauto)]
    rcases lt_or_gt_of_ne ne with h | h
    · simp [min_eq_left (by omega : a-1 ≤ b), min_eq_left (by omega : a+1 ≤ b), min_eq_left h.le, ha.1, ha.2, smul_add]
      rw [prodXX S a a, if_pos ⟨rfl, ha⟩]
      abel
    · simp [min_eq_right (by omega : b ≤ a-1), min_eq_right (by omega : b ≤ a+1), min_eq_right h.le, prodOrd S a b (by tauto), smul_add]
  · rw [prodOrd S a a (by tauto), min_self, prodAdd, prodOrd S a b (by tauto)]
    rcases le_total a b with h | h
    · simp [min_eq_left h, prodOrd S a a (by tauto)]
    · simp [min_eq_right h, prodOrd S a b (by tauto)]
lemma tripleAssoc (S : Set ℕ) (hs : ∀ n, n ∈ S → n+1 ∉ S) (a b c : ℕ) :
    mul S (mul S (x a) (x b)) (x c) = mul S (x a) (mul S (x b) (x c)) := by
  by_cases e : a = c
  · subst c; rw [prodComm S (x b) (x a), prodComm S (x a) (mul S _ _)]
  by_cases h : a = b
  · subst b; exact squareAssoc S hs a c e
  by_cases k : b = c
  · subst c
    rw [prodComm S (x a) (x b), prodComm S (mul S _ _) (x b), prodComm S (x a) (mul S _ _)]
    exact (squareAssoc S hs b a (Ne.symm h)).symm
  rw [prodOrd S a b (by tauto), prodOrd S b c (by tauto), prodAdd, prodAddR,
    prodOrd S (min a b) c (by omega), prodOrd S a (min b c) (by omega), min_assoc]
lemma single_smul_x (s : ℕ+) (k : ℤ) : Finsupp.single s k = k • x s := by rw [x_pos]; simp
lemma basisAssoc (S : Set ℕ) (hs : ∀ n, n ∈ S → n+1 ∉ S) (s t r : ℕ+) :
    mul S (mul S (x s) (x t)) (x r) = mul S (x s) (mul S (x t) (x r)) := by
  simpa using tripleAssoc S hs (s : ℕ) (t : ℕ) (r : ℕ)
lemma allAssoc (S : Set ℕ) (hs : ∀ n, n ∈ S → n+1 ∉ S) (u v w) :
    mul S (mul S u v) w = mul S u (mul S v w) := by
  refine Finsupp.induction_linear (motive := fun z => mul S (mul S z v) w = mul S z (mul S v w)) u ?_ ?_ ?_
  · simp [prodZero, prodZeroR]
  · intro u₁ u₂ h₁ h₂; simp [prodAdd, prodAddR, h₁, h₂]
  · intro s k
    rw [single_smul_x]; simp only [prodScale, prodScaleR]
    congr 1
    refine Finsupp.induction_linear (motive := fun z => mul S (mul S (x s) z) w = mul S (x s) (mul S z w)) v ?_ ?_ ?_
    · simp [prodZero, prodZeroR]
    · intro v₁ v₂ h₁ h₂; simp [prodAdd, prodAddR, h₁, h₂]
    · intro t l
      rw [single_smul_x]; simp only [prodScale, prodScaleR]
      congr 1
      refine Finsupp.induction_linear (motive := fun z => mul S (mul S (x s) (x t)) z = mul S (x s) (mul S (x t) z)) w ?_ ?_ ?_
      · simp [prodZero, prodZeroR]
      · intro w₁ w₂ h₁ h₂; simp [prodAdd, prodAddR, h₁, h₂]
      · intro r q
        rw [single_smul_x]; simp only [prodScale, prodScaleR]
        congr 1
        exact basisAssoc S hs s t r
lemma x_nonneg (n : ℕ) (r : ℕ+) : 0 ≤ x n r := by
  simp only [x]; split <;> simp [Finsupp.single_apply] <;> split <;> decide
lemma fAdd (u v) : f (u+v) = f u + f v := by
  unfold f; apply Finsupp.sum_add_index' <;> simp [add_mul]
lemma fx (n : ℕ) : f (x n) = n := by
  by_cases h : 0 < n <;> simp [x, h, f, Nat.toPNat'_coe] <;> omega
end OMA.S_arxiv_2412_16903

open OMA.S_arxiv_2412_16903

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16903.main := by
  classical
  intro S hs
  refine ⟨allAssoc S hs, prodComm S, ?_, ?_, ?_⟩
  · intro s t r
    rw [← x_pos, ← x_pos, prodXX]
    by_cases h : (s : ℕ) = t ∧ (s : ℕ) ∈ S ∧ 0 < (s : ℕ)
    · rw [if_pos h]; simp only [Finsupp.add_apply]
      exact add_nonneg (x_nonneg _ _) (x_nonneg _ _)
    · rw [if_neg h]; simp only [Finsupp.add_apply]
      exact add_nonneg (x_nonneg _ _) (x_nonneg _ _)
  · rw [mul_basis]
    ext r
    simp [bp, x]
    rfl
  · intro s t
    rw [← x_pos, ← x_pos, prodXX]
    by_cases h : (s : ℕ) = t ∧ (s : ℕ) ∈ S ∧ 0 < (s : ℕ)
    · rw [if_pos h, fAdd, fx, fx]
      rcases h with ⟨e, _, _⟩
      omega
    · rw [if_neg h, fAdd, fx]
      omega
