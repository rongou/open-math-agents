import OMAReductions.R_mo_491563_R1
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace OMA.Proof_mo_491563_H2

open Polynomial Finset BigOperators

/-- Coefficientwise nonnegativity of an integer polynomial. -/
private def NonnegPoly (p : Polynomial ℤ) : Prop :=
  ∀ k : ℕ, 0 ≤ p.coeff k

private lemma nonnegPoly_zero : NonnegPoly 0 := by
  intro k; simp

private lemma nonnegPoly_one : NonnegPoly 1 := by
  intro k; rw [coeff_one]; split_ifs <;> norm_num

private lemma nonnegPoly_X : NonnegPoly X := by
  intro k; rw [coeff_X]; split_ifs <;> norm_num

private lemma nonnegPoly_C {c : ℤ} (hc : 0 ≤ c) : NonnegPoly (C c) := by
  intro k; rw [coeff_C]; split_ifs <;> linarith

private lemma nonnegPoly_add {p q : Polynomial ℤ} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p + q) := by
  intro k; rw [coeff_add]; exact add_nonneg (hp k) (hq k)

private lemma nonnegPoly_mul {p q : Polynomial ℤ} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p * q) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private lemma nonnegPoly_pow {p : Polynomial ℤ} (hp : NonnegPoly p) :
    ∀ n : ℕ, NonnegPoly (p ^ n)
  | 0 => by simpa using nonnegPoly_one
  | n + 1 => by rw [pow_succ]; exact nonnegPoly_mul (nonnegPoly_pow hp n) hp

private lemma nonnegPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, NonnegPoly (f i)) : NonnegPoly (∑ i ∈ s, f i) := by
  intro k
  rw [finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi => hf i hi k

private lemma nonnegPoly_C_mul {c : ℤ} {p : Polynomial ℤ} (hc : 0 ≤ c) (hp : NonnegPoly p) :
    NonnegPoly (C c * p) :=
  nonnegPoly_mul (nonnegPoly_C hc) hp

private lemma nonnegPoly_monomial {r : ℕ} {c : ℤ} (hc : 0 ≤ c) :
    NonnegPoly (monomial r c) := by
  intro k
  rw [coeff_monomial]
  split_ifs <;> linarith

private lemma coeff_comp_X_sq (p : Polynomial ℤ) (k : ℕ) :
    (p.comp (X ^ 2)).coeff k = if k % 2 = 0 then p.coeff (k / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [monomial_comp, ← pow_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases hk : k % 2 = 0
    · rw [if_pos hk]
      by_cases h : k = 2 * n
      · have h1 : n = k / 2 := by omega
        rw [if_pos h, if_pos h1]
      · have h1 : n ≠ k / 2 := by omega
        rw [if_neg h, if_neg h1]
    · rw [if_neg hk]
      have h : k ≠ 2 * n := by omega
      rw [if_neg h]

private lemma nonnegPoly_comp_X_sq {p : Polynomial ℤ} (hp : NonnegPoly p) :
    NonnegPoly (p.comp (X ^ 2)) := by
  intro k
  rw [coeff_comp_X_sq]
  split_ifs
  · exact hp (k / 2)
  · exact le_rfl

private lemma nonnegPoly_of_sub {p q : Polynomial ℤ} (h : NonnegPoly (p - q)) (hq : NonnegPoly q) :
    NonnegPoly p := by
  have hp : p = (p - q) + q := by ring
  rw [hp]
  exact nonnegPoly_add h hq

private lemma nonnegPoly_sub_mono {p q r : Polynomial ℤ} (h1 : NonnegPoly (p - q))
    (h2 : NonnegPoly (q - r)) : NonnegPoly (p - r) := by
  have : p - r = (p - q) + (q - r) := by ring
  rw [this]
  exact nonnegPoly_add h1 h2

/-! ### Part 1: Strong q-log-convexity of Type-B Narayana polynomials -/

private noncomputable def NB (m : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (m + 1), monomial r (((m.choose r : ℤ)) ^ 2)

private noncomputable def Wpoly (m k : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (m + 1), monomial r (((m.choose (r + k) * m.choose r : ℕ) : ℤ))

private lemma coeff_Wpoly (m k r : ℕ) :
    (Wpoly m k).coeff r = ((m.choose (r + k) * m.choose r : ℕ) : ℤ) := by
  unfold Wpoly
  rw [finsetSum_coeff]
  by_cases hr : r < m + 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr; rw [coeff_monomial]; simp [hbr]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  · have hrm : m < r := by omega
    rw [Finset.sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt hrm]
    · intro b hb
      rw [coeff_monomial]
      have hbr : b ≠ r := by
        have := Finset.mem_range.mp hb
        omega
      simp [hbr]

private lemma Wpoly_zero (m : ℕ) : Wpoly m 0 = NB m := by
  unfold Wpoly NB
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [sq]

private lemma Wpoly_eq_zero_of_lt {m k : ℕ} (h : m < k) : Wpoly m k = 0 := by
  ext r
  rw [coeff_Wpoly, coeff_zero]
  have : m < r + k := by omega
  simp [Nat.choose_eq_zero_of_lt this]

private lemma nonnegPoly_NB (m : ℕ) : NonnegPoly (NB m) := by
  unfold NB
  exact nonnegPoly_sum _ _ fun r _ => nonnegPoly_monomial (sq_nonneg _)

private lemma Wpoly_succ_zero (m : ℕ) :
    Wpoly (m + 1) 0 = (1 + X) * Wpoly m 0 + X * (2 * Wpoly m 1) := by
  ext r
  rw [coeff_Wpoly, coeff_add, add_mul, one_mul, coeff_add]
  cases r with
  | zero =>
    simp [coeff_Wpoly]
  | succ r =>
    simp only [coeff_X_mul, coeff_Wpoly, coeff_ofNat_mul, Nat.add_zero]
    rw [Nat.choose_succ_succ]
    push_cast
    ring

private lemma Wpoly_succ_pos (m k : ℕ) (hk : 1 ≤ k) :
    Wpoly (m + 1) k = Wpoly m (k - 1) + (1 + X) * Wpoly m k + X * Wpoly m (k + 1) := by
  ext r
  rw [coeff_Wpoly, coeff_add, coeff_add, add_mul, one_mul, coeff_add]
  cases r with
  | zero =>
    have hk1 : k - 1 + 1 = k := by omega
    simp only [Nat.zero_add, coeff_Wpoly, coeff_X_mul_zero, add_zero, Nat.choose_zero_right,
      mul_one]
    conv_lhs => rw [← hk1, Nat.choose_succ_succ]
    rw [show (k - 1).succ = k by omega]
    push_cast
    ring
  | succ r =>
    have h1 : r + 1 + (k - 1) = r + k := by omega
    have h2 : r + 1 + k = (r + k) + 1 := by omega
    have h3 : r + (k + 1) = (r + k) + 1 := by omega
    simp only [coeff_Wpoly, coeff_X_mul, h1, h2, h3]
    rw [Nat.choose_succ_succ m (r + k), Nat.choose_succ_succ m r]
    push_cast
    ring

private noncomputable def Tmat (N : ℕ) : Matrix (Fin N) (Fin N) (Polynomial ℤ) :=
  Matrix.of fun i j =>
    if i.val = j.val then 1 + X
    else if j.val = i.val + 1 then X
    else if i.val = j.val + 1 then if j.val = 0 then 2 else 1
    else 0

private lemma Tmat_nonneg (N : ℕ) (i j : Fin N) : NonnegPoly (Tmat N i j) := by
  dsimp [Tmat]
  split_ifs
  · exact nonnegPoly_add nonnegPoly_one nonnegPoly_X
  · exact nonnegPoly_X
  · exact nonnegPoly_C (by norm_num)
  · exact nonnegPoly_one
  · exact nonnegPoly_zero

private def IsTP2 {N : ℕ} (A : Matrix (Fin N) (Fin N) (Polynomial ℤ)) : Prop :=
  ∀ i₁ i₂ j₁ j₂ : Fin N, i₁ < i₂ → j₁ < j₂ →
    NonnegPoly (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁)

private lemma Tmat_TP2 (N : ℕ) : IsTP2 (Tmat N) := by
  intro i₁ i₂ j₁ j₂ hi hj
  have hi' : i₁.val < i₂.val := hi
  have hj' : j₁.val < j₂.val := hj
  by_cases h1 : i₁.val = j₁.val ∧ i₂.val = j₂.val ∧ i₂.val = i₁.val + 1
  · rcases h1 with ⟨rfl_ij, rfl_i2j2, hi2⟩
    have h11 : Tmat N i₁ j₁ = 1 + X := by dsimp [Tmat]; simp [rfl_ij]
    have h22 : Tmat N i₂ j₂ = 1 + X := by dsimp [Tmat]; simp [rfl_i2j2]
    have h12 : Tmat N i₁ j₂ = X := by
      dsimp [Tmat]
      have hne : i₁.val ≠ j₂.val := by omega
      have hsucc : j₂.val = i₁.val + 1 := by omega
      rw [if_neg hne, if_pos hsucc]
    have h21 : Tmat N i₂ j₁ = if j₁.val = 0 then 2 else 1 := by
      dsimp [Tmat]
      have hne1 : i₂.val ≠ j₁.val := by omega
      have hne2 : j₁.val ≠ i₂.val + 1 := by omega
      have hsucc : i₂.val = j₁.val + 1 := by omega
      rw [if_neg hne1, if_neg hne2, if_pos hsucc]
    rw [h11, h22, h12, h21]
    split_ifs
    · have : (1 + X) * (1 + X) - X * (2 : Polynomial ℤ) = 1 + X ^ 2 := by ring
      rw [this]
      exact nonnegPoly_add nonnegPoly_one (nonnegPoly_pow nonnegPoly_X 2)
    · have : (1 + X) * (1 + X) - X * (1 : Polynomial ℤ) = 1 + X + X ^ 2 := by ring
      rw [this]
      exact nonnegPoly_add (nonnegPoly_add nonnegPoly_one nonnegPoly_X)
        (nonnegPoly_pow nonnegPoly_X 2)
  · have hzero : Tmat N i₁ j₂ * Tmat N i₂ j₁ = 0 := by
      by_cases ha : Tmat N i₁ j₂ = 0
      · simp [ha]
      · have hb : Tmat N i₂ j₁ = 0 := by
          dsimp [Tmat] at ha ⊢
          have hcond_a : i₁.val = j₂.val ∨ j₂.val = i₁.val + 1 ∨ i₁.val = j₂.val + 1 := by
            by_contra hc; push Not at hc
            exact ha (by simp [hc.1, hc.2.1, hc.2.2])
          have hcond_b : i₂.val ≠ j₁.val ∧ j₁.val ≠ i₂.val + 1 ∧ i₂.val ≠ j₁.val + 1 := by
            omega
          simp [hcond_b.1, hcond_b.2.1, hcond_b.2.2]
        simp [hb]
    rw [hzero, sub_zero]
    exact nonnegPoly_mul (Tmat_nonneg N i₁ j₁) (Tmat_nonneg N i₂ j₂)

private lemma TP2_one (N : ℕ) : IsTP2 (1 : Matrix (Fin N) (Fin N) (Polynomial ℤ)) := by
  intro i₁ i₂ j₁ j₂ hi hj
  by_cases h1 : i₁ = j₁ ∧ i₂ = j₂
  · rcases h1 with ⟨rfl, rfl⟩
    have hne : i₁ ≠ i₂ := ne_of_lt hi
    simp [hne, hne.symm]
    exact nonnegPoly_one
  · have hprod0 : (1 : Matrix (Fin N) (Fin N) (Polynomial ℤ)) i₁ j₂ *
        (1 : Matrix (Fin N) (Fin N) (Polynomial ℤ)) i₂ j₁ = 0 := by
      by_cases h12 : i₁ = j₂
      · have h21 : i₂ ≠ j₁ := by
          intro h; subst h12; subst h; exact lt_asymm hi hj
        simp [Matrix.one_apply, h21]
      · simp [Matrix.one_apply, h12]
    rw [hprod0, sub_zero]
    by_cases ha : i₁ = j₁ <;> by_cases hb : i₂ = j₂ <;> simp [Matrix.one_apply, ha, hb]
    · exact nonnegPoly_one
    · exact nonnegPoly_zero
    · exact nonnegPoly_zero
    · exact nonnegPoly_zero

private lemma mat_nonneg_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) (Polynomial ℤ)}
    (hA : ∀ i j, NonnegPoly (A i j)) (hB : ∀ i j, NonnegPoly (B i j)) :
    ∀ i j, NonnegPoly ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  exact nonnegPoly_sum _ _ fun k _ => nonnegPoly_mul (hA i k) (hB k j)

private lemma TP2_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) (Polynomial ℤ)}
    (hA : IsTP2 A) (hB : IsTP2 B) : IsTP2 (A * B) := by
  intro i₁ i₂ j₁ j₂ hi hj
  -- 2x2 Cauchy-Binet identity
  have hcb : (A * B) i₁ j₁ * (A * B) i₂ j₂ - (A * B) i₁ j₂ * (A * B) i₂ j₁ =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N => p.1 < p.2),
        (A i₁ p.1 * A i₂ p.2 - A i₁ p.2 * A i₂ p.1) *
        (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁) := by
    simp only [Matrix.mul_apply]
    have hexpand :
        (∑ k₁ : Fin N, A i₁ k₁ * B k₁ j₁) * (∑ k₂ : Fin N, A i₂ k₂ * B k₂ j₂) -
        (∑ k₁ : Fin N, A i₁ k₁ * B k₁ j₂) * (∑ k₂ : Fin N, A i₂ k₂ * B k₂ j₁) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)),
          A i₁ p.1 * A i₂ p.2 * (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      ring
    rw [hexpand]
    let S_lt := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N => p.1 < p.2)
    let S_gt := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N => p.2 < p.1)
    let S_eq := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N => p.1 = p.2)
    have hpart : (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)) = S_lt ∪ (S_gt ∪ S_eq) := by
      ext p; simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hd1 : Disjoint S_lt (S_gt ∪ S_eq) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_lt, S_gt, S_eq, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
        Finset.mem_univ, true_and] at hp1 hp2
      rcases hp2 with hgt | heq
      · exact lt_asymm hp1 hgt
      · exact ne_of_lt hp1 heq
    have hd2 : Disjoint S_gt S_eq := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_gt, S_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp1 hp2
      exact ne_of_lt hp1 hp2.symm
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd1, Finset.sum_union hd2]
    have hSeq : ∑ p ∈ S_eq, A i₁ p.1 * A i₂ p.2 * (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp only [S_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      rw [hp]; ring
    rw [hSeq, add_zero]
    have hSgt : ∑ p ∈ S_gt, A i₁ p.1 * A i₂ p.2 * (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁) =
        ∑ p ∈ S_lt, -(A i₁ p.2 * A i₂ p.1 * (B p.1 j₁ * B p.2 j₂ - B p.1 j₂ * B p.2 j₁)) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
      · intro p _
        dsimp
        ring
    rw [hSgt, ← Finset.sum_add_distrib]
    change ∑ p ∈ S_lt, _ = ∑ p ∈ S_lt, _
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hcb]
  exact nonnegPoly_sum _ _ fun p hp => by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact nonnegPoly_mul (hA i₁ i₂ p.1 p.2 hi hlt) (hB p.1 p.2 j₁ j₂ hlt hj)

private lemma Tmat_pow_nonneg (N m : ℕ) : ∀ i j : Fin N, NonnegPoly ((Tmat N ^ m) i j) := by
  induction m with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
    · exact nonnegPoly_one
    · exact nonnegPoly_zero
  | succ m ih =>
    rw [pow_succ]
    exact mat_nonneg_mul ih (Tmat_nonneg N)

private lemma Tmat_pow_TP2 (N m : ℕ) : IsTP2 (Tmat N ^ m) := by
  induction m with
  | zero => simpa using TP2_one N
  | succ m ih =>
    rw [pow_succ]
    exact TP2_mul ih (Tmat_TP2 N)

private lemma Tmat_pow_col0 {N m : ℕ} (hm : m < N) :
    ∀ k : Fin N, (Tmat N ^ m) k ⟨0, by omega⟩ =
      if k.val = 0 then Wpoly m 0 else 2 * Wpoly m k.val := by
  induction m with
  | zero =>
    intro k
    by_cases hk : k.val = 0
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      simp [hk0, Wpoly]
    · have hk0 : k ≠ ⟨0, by omega⟩ := fun h => hk (congrArg Fin.val h)
      have hpos : 0 < k.val := by omega
      simp [hk, hk0, Wpoly_eq_zero_of_lt hpos]
  | succ m ih =>
    intro k
    have hm' : m < N := by omega
    rw [pow_succ', Matrix.mul_apply]
    -- Only j with j.val in {k.val - 1, k.val, k.val + 1} contribute!
    have hsum : ∑ j : Fin N, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ =
        (if hk0 : k.val = 0 then 0 else
          Tmat N k ⟨k.val - 1, by omega⟩ * (Tmat N ^ m) ⟨k.val - 1, by omega⟩ ⟨0, by omega⟩) +
        Tmat N k k * (Tmat N ^ m) k ⟨0, by omega⟩ +
        (if hk1 : k.val + 1 < N then
          Tmat N k ⟨k.val + 1, hk1⟩ * (Tmat N ^ m) ⟨k.val + 1, hk1⟩ ⟨0, by omega⟩ else 0) := by
      have hzero_out : ∀ j : Fin N,
          j.val ≠ k.val → j.val ≠ k.val + 1 → k.val ≠ j.val + 1 →
          Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ = 0 := by
        intro j h1 h2 h3
        have : Tmat N k j = 0 := by dsimp [Tmat]; simp [h1.symm, h2, h3]
        simp [this]
      by_cases hk0 : k.val = 0
      · by_cases hk1 : k.val + 1 < N
        · rw [dif_pos hk0, zero_add, dif_pos hk1]
          let kp : Fin N := ⟨k.val + 1, hk1⟩
          let s : Finset (Fin N) := {k, kp}
          have hsub : ∑ j : Fin N, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ =
              ∑ j ∈ s, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro j _ hj
            apply hzero_out j
            · intro heq; have : j = k := Fin.ext heq; exact hj (by simp [s, this])
            · intro heq; have : j = kp := Fin.ext heq; exact hj (by simp [s, this])
            · omega
          rw [hsub, Finset.sum_pair]
          intro h; have := congrArg Fin.val h; dsimp [kp] at this; omega
        · omega
      · by_cases hk1 : k.val + 1 < N
        · rw [dif_neg hk0, dif_pos hk1]
          let km : Fin N := ⟨k.val - 1, by omega⟩
          let kp : Fin N := ⟨k.val + 1, hk1⟩
          let s : Finset (Fin N) := {km, k, kp}
          have hsub : ∑ j : Fin N, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ =
              ∑ j ∈ s, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro j _ hj
            apply hzero_out j
            · intro heq; have : j = k := Fin.ext heq; exact hj (by simp [s, this])
            · intro heq; have : j = kp := Fin.ext heq; exact hj (by simp [s, this])
            · intro heq
              have : j = km := Fin.ext (by dsimp [km]; omega)
              exact hj (by simp [s, this])
          rw [hsub]
          have hne1 : km ≠ k := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
          have hne2 : km ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [km, kp] at this; omega
          have hne3 : k ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [kp] at this; omega
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
          ring
        · rw [dif_neg hk0, dif_neg hk1, add_zero]
          let km : Fin N := ⟨k.val - 1, by omega⟩
          let s : Finset (Fin N) := {km, k}
          have hsub : ∑ j : Fin N, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ =
              ∑ j ∈ s, Tmat N k j * (Tmat N ^ m) j ⟨0, by omega⟩ := by
            symm
            apply Finset.sum_subset (Finset.subset_univ s)
            intro j _ hj
            apply hzero_out j
            · intro heq; have : j = k := Fin.ext heq; exact hj (by simp [s, this])
            · omega
            · intro heq
              have : j = km := Fin.ext (by dsimp [km]; omega)
              exact hj (by simp [s, this])
          rw [hsub, Finset.sum_pair]
          intro h; have := congrArg Fin.val h; dsimp [km] at this; omega
    rw [hsum]
    by_cases hk0 : k.val = 0
    · have hk1 : k.val + 1 < N := by omega
      rw [dif_pos hk0, zero_add, dif_pos hk1, if_pos hk0]
      rw [ih hm' k, ih hm' ⟨k.val + 1, hk1⟩]
      have hkk : Tmat N k k = 1 + X := by dsimp [Tmat]; rw [if_pos rfl]
      have hkp : Tmat N k ⟨k.val + 1, hk1⟩ = X := by
        dsimp [Tmat]; rw [if_neg (by omega), if_pos rfl]
      rw [hkk, hkp]
      simp only [hk0, ↓reduceIte, Nat.zero_add, one_ne_zero]
      exact (Wpoly_succ_zero m).symm
    · rw [dif_neg hk0, if_neg hk0]
      have hkpos : 1 ≤ k.val := by omega
      rw [ih hm' ⟨k.val - 1, by omega⟩, ih hm' k]
      have hkk : Tmat N k k = 1 + X := by dsimp [Tmat]; rw [if_pos rfl]
      have hkm : Tmat N k ⟨k.val - 1, by omega⟩ = if k.val - 1 = 0 then 2 else 1 := by
        dsimp [Tmat]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hkk, hkm]
      have hprev : (if k.val - 1 = 0 then (2 : Polynomial ℤ) else 1) *
          (if k.val - 1 = 0 then Wpoly m 0 else 2 * Wpoly m (k.val - 1)) =
          2 * Wpoly m (k.val - 1) := by
        split_ifs with h
        · rw [h]
        · ring
      rw [hprev]
      have hnext : (if hk1 : k.val + 1 < N then
          Tmat N k ⟨k.val + 1, hk1⟩ * (Tmat N ^ m) ⟨k.val + 1, hk1⟩ ⟨0, by omega⟩ else 0) =
          X * (2 * Wpoly m (k.val + 1)) := by
        split_ifs with hk1
        · rw [ih hm' ⟨k.val + 1, hk1⟩]
          have hkp : Tmat N k ⟨k.val + 1, hk1⟩ = X := by
            dsimp [Tmat]; rw [if_neg (by omega), if_pos rfl]
          rw [hkp]
          simp
        · have hgt : m < k.val + 1 := by omega
          rw [Wpoly_eq_zero_of_lt hgt]; simp
      rw [hnext]
      simp only [hk0, ↓reduceIte]
      rw [Wpoly_succ_pos m k.val hkpos]
      ring

private lemma NB_eq_Tmat_pow {N m : ℕ} (hm : m < N) :
    NB m = (Tmat N ^ m) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  rw [Tmat_pow_col0 hm ⟨0, by omega⟩]
  simp [Wpoly_zero]

private lemma Tmat_mul_col0 {N : ℕ} (hN : 2 ≤ N) (A : Matrix (Fin N) (Fin N) (Polynomial ℤ))
    (i : Fin N) :
    (A * Tmat N) i ⟨0, by omega⟩ =
      A i ⟨0, by omega⟩ * (1 + X) + A i ⟨1, by omega⟩ * 2 := by
  rw [Matrix.mul_apply]
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hsub : ∑ j : Fin N, A i j * Tmat N j i0 =
      ∑ j ∈ ({i0, i1} : Finset (Fin N)), A i j * Tmat N j i0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (by
      have : j = i0 := Fin.ext h
      simp [this])
    have hj1 : j.val ≠ 1 := fun h => hj (by
      have : j = i1 := Fin.ext h
      simp [this])
    have : Tmat N j i0 = 0 := by
      dsimp [Tmat, i0]
      rw [if_neg hj0, if_neg (by omega)]
    simp [this]
  rw [hsub, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)]
  have h00 : Tmat N i0 i0 = 1 + X := by dsimp [Tmat, i0]
  have h10 : Tmat N i1 i0 = 2 := by dsimp [Tmat, i0, i1]
  rw [h00, h10]

private lemma NB_strong_qlogconvex (a c : ℕ) (hc : 1 ≤ c) :
    NonnegPoly (NB a * NB (a + c + 1) - NB (a + 1) * NB (a + c)) := by
  let N := a + c + 2
  have hN : 2 ≤ N := by omega
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have ha : NB a = (Tmat N ^ a) i0 i0 := NB_eq_Tmat_pow (N := N) (by omega)
  have ha1 : NB (a + 1) = (Tmat N ^ a) i0 i0 * (1 + X) + (Tmat N ^ a) i0 i1 * 2 := by
    rw [NB_eq_Tmat_pow (N := N) (by omega), pow_succ]
    exact Tmat_mul_col0 hN (Tmat N ^ a) i0
  have hac : NB (a + c) = ∑ k : Fin N, (Tmat N ^ c) i0 k * (Tmat N ^ a) k i0 := by
    have h1 : NB (a + c) = (Tmat N ^ (a + c)) i0 i0 := NB_eq_Tmat_pow (N := N) (by omega)
    rw [h1, show a + c = c + a by omega, pow_add, Matrix.mul_apply]
  have hac1 : NB (a + c + 1) =
      ∑ k : Fin N, (Tmat N ^ c) i0 k * ((Tmat N ^ a) k i0 * (1 + X) + (Tmat N ^ a) k i1 * 2) := by
    have h1 : NB (a + c + 1) = (Tmat N ^ (a + c + 1)) i0 i0 := NB_eq_Tmat_pow (N := N) (by omega)
    rw [h1, show a + c + 1 = c + (a + 1) by omega, pow_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, Tmat_mul_col0 hN (Tmat N ^ a) k]
  have hid : NB a * NB (a + c + 1) - NB (a + 1) * NB (a + c) =
      ∑ k : Fin N, (2 : Polynomial ℤ) * (Tmat N ^ c) i0 k *
        ((Tmat N ^ a) i0 i0 * (Tmat N ^ a) k i1 - (Tmat N ^ a) i0 i1 * (Tmat N ^ a) k i0) := by
    rw [ha, ha1, hac, hac1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hid]
  exact nonnegPoly_sum _ _ fun k _ => by
    by_cases hk : k = i0
    · subst hk
      have : (Tmat N ^ a) i0 i0 * (Tmat N ^ a) i0 i1 -
          (Tmat N ^ a) i0 i1 * (Tmat N ^ a) i0 i0 = 0 := by ring
      rw [this, mul_zero]
      exact nonnegPoly_zero
    · have hklt : i0 < k := by
        change 0 < k.val
        have : k.val ≠ 0 := fun h => hk (Fin.ext h)
        omega
      have h01 : i0 < i1 := by change (0 : ℕ) < 1; omega
      exact nonnegPoly_mul
        (nonnegPoly_mul (nonnegPoly_C (by norm_num)) (Tmat_pow_nonneg N c i0 k))
        (Tmat_pow_TP2 N a i0 k i0 i1 hklt h01)


private lemma NB_qlogconvex (n : ℕ) :
    NonnegPoly (NB n * NB (n + 2) - NB (n + 1) ^ 2) := by
  have h := NB_strong_qlogconvex n 1 (by omega)
  simpa [sq, add_assoc] using h

private lemma NB_diff_coeff_nonneg (n m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (m + 1),
      ((((n.choose k : ℤ) ^ 2) * (((n + 2).choose (m - k) : ℤ) ^ 2)) -
       ((((n + 1).choose k : ℤ) ^ 2) * (((n + 1).choose (m - k) : ℤ) ^ 2))) := by
  have h := NB_qlogconvex n m
  have hcoeff : ∀ r k : ℕ, (NB r).coeff k = ((r.choose k : ℤ) ^ 2) := by
    intro r k
    rw [← Wpoly_zero, coeff_Wpoly]
    simp [sq]
  rw [sq, coeff_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib] at h
  have hbij : ∑ x ∈ Finset.antidiagonal m,
      ((NB n).coeff x.1 * (NB (n + 2)).coeff x.2 - (NB (n + 1)).coeff x.1 * (NB (n + 1)).coeff x.2) =
      ∑ k ∈ Finset.range (m + 1),
        ((((n.choose k : ℤ) ^ 2) * (((n + 2).choose (m - k) : ℤ) ^ 2)) -
         ((((n + 1).choose k : ℤ) ^ 2) * (((n + 1).choose (m - k) : ℤ) ^ 2))) := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hx; omega)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := Finset.mem_antidiagonal.mp hx₁
      have h2 := Finset.mem_antidiagonal.mp hx₂
      ext <;> omega
    · intro k hk
      exact ⟨(k, m - k), Finset.mem_antidiagonal.mpr (by have := Finset.mem_range.mp hk; omega), rfl⟩
    · intro x hx
      have hx2 : x.2 = m - x.1 := by have := Finset.mem_antidiagonal.mp hx; omega
      rw [hx2, hcoeff, hcoeff, hcoeff, hcoeff]
  rw [← hbij]
  exact h

/-! ### Part 2: Central trinomial 3-term recurrence and sharp inductive ratio bounds -/

private abbrev T (n : ℕ) : ℤ := (OMA.S_mo_491563.centralTrinomial n : ℤ)

private noncomputable def triPoly (n : ℕ) : Polynomial ℤ := (1 + X + X ^ 2) ^ n

private lemma coeff_triPoly_eq_zero_of_gt {n k : ℕ} (hk : 2 * n < k) :
    (triPoly n).coeff k = 0 := by
  induction n generalizing k with
  | zero =>
    simp only [triPoly, pow_zero, coeff_one]
    rw [if_neg (by omega)]
  | succ n ih =>
    rw [triPoly, pow_succ]
    change (triPoly n * (1 + X + X ^ 2)).coeff k = 0
    have hmul : triPoly n * (1 + X + X ^ 2) = triPoly n + X * triPoly n + X ^ 2 * triPoly n := by ring
    rw [hmul, coeff_add, coeff_add]
    have h0 : (triPoly n).coeff k = 0 := ih (by omega)
    have h1 : (X * triPoly n).coeff k = 0 := by
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul]; exact ih (by omega)
    have h2 : (X ^ 2 * triPoly n).coeff k = 0 := by
      rcases k with _ | _ | k
      · simp [pow_two, mul_assoc]
      · simp [pow_two, mul_assoc]
      · rw [pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]; exact ih (by omega)
    rw [h0, h1, h2]; ring

private lemma coeff_triPoly_palindromic (n : ℕ) :
    ∀ k ≤ 2 * n, (triPoly n).coeff (2 * n - k) = (triPoly n).coeff k := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    have hstep : ∀ j : ℕ, (triPoly (n + 1)).coeff j =
        (triPoly n).coeff j +
        (if 1 ≤ j then (triPoly n).coeff (j - 1) else 0) +
        (if 2 ≤ j then (triPoly n).coeff (j - 2) else 0) := by
      intro j
      have hmul : triPoly (n + 1) = triPoly n + X * triPoly n + X ^ 2 * triPoly n := by
        unfold triPoly; rw [pow_succ]; ring
      rw [hmul, coeff_add, coeff_add]
      have h1 : (X * triPoly n).coeff j = if 1 ≤ j then (triPoly n).coeff (j - 1) else 0 := by
        cases j with
        | zero => simp
        | succ j => simp [coeff_X_mul]
      have h2 : (X ^ 2 * triPoly n).coeff j = if 2 ≤ j then (triPoly n).coeff (j - 2) else 0 := by
        rcases j with _ | _ | j
        · simp [pow_two, mul_assoc]
        · simp [pow_two, mul_assoc]
        · simp [pow_two, mul_assoc, coeff_X_mul]
      rw [h1, h2]
    rw [hstep (2 * (n + 1) - k), hstep k]
    have c0 : (triPoly n).coeff (2 * (n + 1) - k) =
        if 2 ≤ k then (triPoly n).coeff (k - 2) else 0 := by
      by_cases h2 : 2 ≤ k
      · rw [if_pos h2, show 2 * (n + 1) - k = 2 * n - (k - 2) by omega]
        exact ih (k - 2) (by omega)
      · rw [if_neg h2]
        exact coeff_triPoly_eq_zero_of_gt (by omega)
    have c1 : (if 1 ≤ 2 * (n + 1) - k then (triPoly n).coeff (2 * (n + 1) - k - 1) else 0) =
        if 1 ≤ k then (triPoly n).coeff (k - 1) else 0 := by
      by_cases h1 : 1 ≤ k
      · rw [if_pos h1]
        by_cases h1' : 1 ≤ 2 * (n + 1) - k
        · rw [if_pos h1']
          by_cases hle : k - 1 ≤ 2 * n
          · rw [show 2 * (n + 1) - k - 1 = 2 * n - (k - 1) by omega]
            exact ih (k - 1) hle
          · rw [coeff_triPoly_eq_zero_of_gt (by omega), coeff_triPoly_eq_zero_of_gt (by omega)]
        · rw [if_neg h1', coeff_triPoly_eq_zero_of_gt (by omega)]
      · rw [if_neg h1, if_pos (by omega), coeff_triPoly_eq_zero_of_gt (by omega)]
    have c2 : (if 2 ≤ 2 * (n + 1) - k then (triPoly n).coeff (2 * (n + 1) - k - 2) else 0) =
        (triPoly n).coeff k := by
      by_cases hle : k ≤ 2 * n
      · rw [if_pos (by omega), show 2 * (n + 1) - k - 2 = 2 * n - k by omega]
        exact ih k hle
      · rw [if_neg (by omega), coeff_triPoly_eq_zero_of_gt (by omega)]
    rw [c0, c1, c2]; ring

private lemma coeff_one_add_X_sq_pow (r k : ℕ) :
    ((1 + X ^ 2 : Polynomial ℤ) ^ r).coeff k =
      if k % 2 = 0 then (r.choose (k / 2) : ℤ) else 0 := by
  have hcomp : (1 + X ^ 2 : Polynomial ℤ) ^ r = ((1 + X : Polynomial ℤ) ^ r).comp (X ^ 2) := by
    simp [add_comp, pow_comp]
  rw [hcomp, coeff_comp_X_sq]
  split_ifs
  · rw [add_comm (1 : Polynomial ℤ) X, coeff_X_add_one_pow]
  · rfl

private lemma triPoly_coeff_eq_T (n : ℕ) : (triPoly n).coeff n = T n := by
  unfold triPoly T OMA.S_mo_491563.centralTrinomial
  have hbin : (1 + X + X ^ 2 : Polynomial ℤ) ^ n =
      ∑ r ∈ Finset.range (n + 1), C (n.choose r : ℤ) * X ^ (n - r) * (1 + X ^ 2) ^ r := by
    have h1 : (1 + X + X ^ 2 : Polynomial ℤ) = (1 + X ^ 2) + X := by ring
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.C_eq_natCast]
    ring
  rw [hbin, finsetSum_coeff]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (C (n.choose r : ℤ) * X ^ (n - r) * (1 + X ^ 2) ^ r).coeff n =
      if r % 2 = 0 then ((n.choose r * r.choose (r / 2) : ℕ) : ℤ) else 0 := by
    intro r hr
    have hrn : r ≤ n := by have := Finset.mem_range.mp hr; omega
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    rw [if_pos (by omega), show n - (n - r) = r by omega, coeff_one_add_X_sq_pow]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  push_cast
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_range.mp hj
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro j₁ _ j₂ _ h; omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨r / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    simp

private lemma T_recurrence (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℤ)) * T (k + 1) = (2 * (k : ℤ) + 1) * T k + 3 * (k : ℤ) * T (k - 1) := by
  have hshift : ∀ m : ℕ, 1 ≤ m →
      T (m + 1) = T m + 2 * (triPoly m).coeff (m + 1) := by
    intro m hm
    rw [← triPoly_coeff_eq_T, ← triPoly_coeff_eq_T]
    have hmul : triPoly (m + 1) = triPoly m + X * triPoly m + X ^ 2 * triPoly m := by
      unfold triPoly; rw [pow_succ]; ring
    rw [hmul, coeff_add, coeff_add]
    have h1 : (X * triPoly m).coeff (m + 1) = (triPoly m).coeff m := coeff_X_mul _ _
    have h2 : (X ^ 2 * triPoly m).coeff (m + 1) = (triPoly m).coeff (m - 1) := by
      have hm' : m + 1 = (m - 1) + 2 := by omega
      rw [hm', pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]
    have hpal : (triPoly m).coeff (m - 1) = (triPoly m).coeff (m + 1) := by
      have hp := coeff_triPoly_palindromic m (m + 1) (by omega)
      rw [show 2 * m - (m + 1) = m - 1 by omega] at hp
      exact hp
    rw [h1, h2, hpal]; ring
  have hshift_k := hshift k hk
  have hshift_km1 : T k = T (k - 1) + 2 * (triPoly (k - 1)).coeff k := by
    by_cases hk1 : k = 1
    · subst hk1
      have hc0 : (triPoly 0).coeff 1 = 0 := by simp [triPoly, coeff_one]
      have ht1 : T 1 = 1 := by unfold T OMA.S_mo_491563.centralTrinomial; decide
      have ht0 : T 0 = 1 := by unfold T OMA.S_mo_491563.centralTrinomial; decide
      rw [hc0, ht1, ht0]; ring
    · have := hshift (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
  have hderiv : Polynomial.derivative (triPoly k) =
      C (k : ℤ) * (1 + C 2 * X) * triPoly (k - 1) := by
    unfold triPoly
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk']
    rw [Polynomial.derivative_pow]
    have hd : Polynomial.derivative (1 + X + X ^ 2 : Polynomial ℤ) = 1 + C 2 * X := by
      simp [Polynomial.derivative_add, Polynomial.derivative_pow]
    rw [hd]
    have hck : ((k - 1 : ℕ) : Polynomial ℤ) + 1 = C (k : ℤ) := by
      rw [Polynomial.C_eq_natCast]
      have : ((k : ℕ) : Polynomial ℤ) = (((k - 1) + 1 : ℕ) : Polynomial ℤ) := by congr 1
      rw [this]; push_cast; ring
    have hck' : C (((k - 1 : ℕ) : ℤ) + 1) = C (k : ℤ) := by
      congr 1; omega
    push_cast
    rw [hck']
    ring
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff k) hderiv
  rw [Polynomial.coeff_derivative] at hcoeff
  have hrhs : (C (k : ℤ) * (1 + C 2 * X) * triPoly (k - 1)).coeff k =
      (k : ℤ) * ((triPoly (k - 1)).coeff k + 2 * (triPoly (k - 1)).coeff (k - 1)) := by
    have hre : C (k : ℤ) * (1 + C 2 * X) * triPoly (k - 1) =
        C (k : ℤ) * triPoly (k - 1) + C (2 * (k : ℤ)) * (X * triPoly (k - 1)) := by
      simp only [map_mul, map_ofNat]; ring
    rw [hre, coeff_add, coeff_C_mul, coeff_C_mul]
    have hx : (X * triPoly (k - 1)).coeff k = (triPoly (k - 1)).coeff (k - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk']
      exact coeff_X_mul _ _
    rw [hx]; ring
  rw [hrhs, triPoly_coeff_eq_T] at hcoeff
  linear_combination 2 * hcoeff + ((k : ℤ) + 1) * hshift_k - (k : ℤ) * hshift_km1

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

private lemma fastChoose_eq (n : ℕ) : ∀ k : ℕ, fastChoose n k = n.choose k
  | 0 => by simp [fastChoose]
  | k + 1 => by
    unfold fastChoose
    rw [fastChoose_eq n k, ← Nat.choose_succ_right_eq n k, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def sumUpTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | k + 1 => sumUpTo f k + f (k + 1)

private lemma sum_range_succ_eq_sumUpTo (f : ℕ → ℤ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), f i = sumUpTo f k
  | 0 => by simp [sumUpTo]
  | k + 1 => by rw [Finset.sum_range_succ, sum_range_succ_eq_sumUpTo f k]; rfl

private def fastCT (n : ℕ) : ℕ :=
  (List.range (n / 2 + 1)).foldl (fun acc k => acc + fastChoose n (2 * k) * fastChoose (2 * k) k) 0

private lemma foldl_add_init (l : List ℕ) (f : ℕ → ℕ) (a : ℕ) :
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma fastCT_eq (n : ℕ) : fastCT n = OMA.S_mo_491563.centralTrinomial n := by
  unfold fastCT OMA.S_mo_491563.centralTrinomial
  rw [foldl_add_init, zero_add]
  have h1 : ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k =
      ((List.range (n / 2 + 1)).map (fun k => n.choose (2 * k) * (2 * k).choose k)).sum := by
    rw [Finset.range_eq_Ico]
    induction (n / 2 + 1) with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ← ih, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico, Finset.sum_range_succ]
  rw [h1]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [fastChoose_eq, fastChoose_eq]

private def ctSmall : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 7
  | 4 => 19
  | 5 => 51
  | 6 => 141
  | 7 => 393
  | 8 => 1107
  | 9 => 3139
  | 10 => 8953
  | 11 => 25653
  | 12 => 73789
  | 13 => 212941
  | 14 => 616227
  | 15 => 1787607
  | _ => 0

private lemma ctSmall_eq : ∀ k ≤ 15, OMA.S_mo_491563.centralTrinomial k = ctSmall k := by
  intro k hk
  rw [← fastCT_eq]
  interval_cases k <;> decide

private lemma T_small_eq {k : ℕ} (hk : k ≤ 15) : T k = (ctSmall k : ℤ) := by
  unfold T; rw [ctSmall_eq k hk]

private lemma T_pos (n : ℕ) : 0 < T n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n ≤ 1
    · rw [T_small_eq (by omega)]; interval_cases n <;> norm_num [ctSmall]
    · have hrec := T_recurrence (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hrec
      have hp1 : 0 < T (n - 1) := ih (n - 1) (by omega)
      have hp2 : 0 < T (n - 2) := ih (n - 2) (by omega)
      have hnm1 : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by omega
      nlinarith

/-- Sharp inductive ratio bounds: for all k >= 5,
    3*(2k+1)/(2k+2) <= T(k+1)/T(k) <= 3*(2k+2)/(2k+3). -/
private lemma T_ratio_bounds (k : ℕ) (hk : 5 ≤ k) :
    3 * (2 * (k : ℤ) + 1) * T k ≤ (2 * (k : ℤ) + 2) * T (k + 1) ∧
    (2 * (k : ℤ) + 3) * T (k + 1) ≤ 3 * (2 * (k : ℤ) + 2) * T k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [T_small_eq (by omega), T_small_eq (by omega)]
    norm_num [ctSmall]
  | succ k hk ih =>
    have hrec := T_recurrence (k + 1) (by omega)
    rw [show k + 1 - 1 = k by omega] at hrec
    have hTk : 0 < T k := T_pos k
    have hTk1 : 0 < T (k + 1) := T_pos (k + 1)
    have hlo := ih.1
    have hhi := ih.2
    have hkZ : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    push_cast at hrec ⊢
    constructor
    · -- Lower step: exact identity f(U_k) = L_{k+1}!
      have hmul : 3 * (k + 1 : ℤ) * ((2 * k + 3) * T (k + 1)) ≤
          3 * (k + 1 : ℤ) * (3 * (2 * k + 2) * T k) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      nlinarith
    · -- Upper step: U_{k+1} - f(L_k) > 0!
      have hmul : (2 * (k : ℤ) + 5) * (3 * (k + 1)) * (3 * (2 * k + 1) * T k) ≤
          (2 * k + 5) * (3 * (k + 1)) * ((2 * k + 2) * T (k + 1)) :=
        mul_le_mul_of_nonneg_left hlo (by positivity)
      have h1 : (2 * (k : ℤ) + 5) * (k + 2) * (3 * (2 * k + 1)) * T (k + 1 + 1) =
          (2 * k + 5) * (2 * k + 3) * (3 * (2 * k + 1)) * T (k + 1) +
          (2 * k + 5) * (3 * (k + 1)) * (3 * (2 * k + 1) * T k) := by
        linear_combination (2 * (k : ℤ) + 5) * (3 * (2 * k + 1)) * hrec
      have hgap : (2 * (k : ℤ) + 5) * (2 * k + 3) * (3 * (2 * k + 1)) +
          (2 * k + 5) * (3 * (k + 1)) * (2 * k + 2) ≤
          3 * (2 * k + 4) * (k + 2) * (3 * (2 * k + 1)) := by
        have hdiff : 3 * (2 * (k : ℤ) + 4) * (k + 2) * (3 * (2 * k + 1)) -
            ((2 * k + 5) * (2 * k + 3) * (3 * (2 * k + 1)) +
              (2 * k + 5) * (3 * (k + 1)) * (2 * k + 2)) =
            3 * (2 * k - 1) := by ring
        linarith
      have hmul2 : ((2 * (k : ℤ) + 5) * (2 * k + 3) * (3 * (2 * k + 1)) +
          (2 * k + 5) * (3 * (k + 1)) * (2 * k + 2)) * T (k + 1) ≤
          (3 * (2 * k + 4) * (k + 2) * (3 * (2 * k + 1))) * T (k + 1) :=
        mul_le_mul_of_nonneg_right hgap (le_of_lt hTk1)
      have hcomb : (2 * (k : ℤ) + 5) * (k + 2) * (3 * (2 * k + 1)) * T (k + 1 + 1) ≤
          3 * (2 * k + 4) * (k + 2) * (3 * (2 * k + 1)) * T (k + 1) := by linarith
      have hfac : ((k : ℤ) + 2) * (3 * (2 * k + 1)) * ((2 * k + 5) * T (k + 1 + 1)) ≤
          ((k : ℤ) + 2) * (3 * (2 * k + 1)) * (3 * (2 * k + 4) * T (k + 1)) := by linarith
      have hpos : (0 : ℤ) < ((k : ℤ) + 2) * (3 * (2 * k + 1)) := by positivity
      exact le_of_mul_le_mul_left hfac hpos

private lemma T_upper_3 (k : ℕ) : T (k + 1) ≤ 3 * T k := by
  by_cases h5 : 5 ≤ k
  · have h := (T_ratio_bounds k h5).2
    have hTk : 0 < T k := T_pos k
    nlinarith
  · rw [T_small_eq (by omega), T_small_eq (by omega)]
    interval_cases k <;> norm_num [ctSmall]

private lemma T_lower_step (k : ℕ) (hk : 1 ≤ k) :
    3 * ((k : ℤ) + 1) * T k ≤ ((k : ℤ) + 2) * T (k + 1) := by
  by_cases h5 : 5 ≤ k
  · have h := (T_ratio_bounds k h5).1
    have hTk : 0 < T k := T_pos k
    have hTk1 : 0 < T (k + 1) := T_pos (k + 1)
    nlinarith
  · rw [T_small_eq (by omega), T_small_eq (by omega)]
    interval_cases k <;> norm_num [ctSmall]

private lemma T_lower_11_4 (k : ℕ) (hk : 5 ≤ k) : 11 * T k ≤ 4 * T (k + 1) := by
  have h := (T_ratio_bounds k hk).1
  have hTk : 0 < T k := T_pos k
  have hkZ : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  nlinarith

private lemma T_log_convex_step (k : ℕ) (hk : 5 ≤ k) : T (k + 1) * T (k + 1) ≤ T k * T (k + 2) := by
  have hhi := (T_ratio_bounds k hk).2
  have hlo := (T_ratio_bounds (k + 1) (by omega)).1
  have hTk : 0 < T k := T_pos k
  have hTk1 : 0 < T (k + 1) := T_pos (k + 1)
  have hkZ : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  push_cast at hlo
  have h1 : (2 * (k : ℤ) + 3) * (3 * (2 * k + 3)) * (T (k + 1) * T (k + 1)) =
      ((2 * k + 3) * T (k + 1)) * (3 * (2 * k + 3) * T (k + 1)) := by ring
  have h2 : ((2 * (k : ℤ) + 3) * T (k + 1)) * (3 * (2 * k + 3) * T (k + 1)) ≤
      (3 * (2 * k + 2) * T k) * ((2 * k + 4) * T (k + 2)) :=
    mul_le_mul hhi (by linarith) (by positivity) (by positivity)
  have hgap : (3 * (2 * (k : ℤ) + 2)) * (2 * k + 4) ≤ (2 * k + 3) * (3 * (2 * k + 3)) := by
    have : (2 * (k : ℤ) + 3) * (3 * (2 * k + 3)) - (3 * (2 * k + 2)) * (2 * k + 4) = 3 := by ring
    linarith
  have h3 : (3 * (2 * (k : ℤ) + 2) * T k) * ((2 * k + 4) * T (k + 2)) ≤
      ((2 * k + 3) * (3 * (2 * k + 3))) * (T k * T (k + 2)) := by
    have heq : (3 * (2 * (k : ℤ) + 2) * T k) * ((2 * k + 4) * T (k + 2)) =
        ((3 * (2 * k + 2)) * (2 * k + 4)) * (T k * T (k + 2)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hgap (mul_nonneg (le_of_lt hTk) (le_of_lt (T_pos (k + 2))))
  have hpos : (0 : ℤ) < (2 * (k : ℤ) + 3) * (3 * (2 * k + 3)) := by positivity
  exact le_of_mul_le_mul_left (by linarith) hpos

private lemma T_ratio_mono {a b : ℕ} (ha : 5 ≤ a) (hab : a ≤ b) :
    T (a + 1) * T b ≤ T a * T (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ b hab ih =>
    have hstep := T_log_convex_step b (by omega)
    have hTb : 0 < T b := T_pos b
    have hTb1 : 0 < T (b + 1) := T_pos (b + 1)
    have h1 : (T (a + 1) * T b) * (T (b + 1) * T (b + 1)) ≤
        (T a * T (b + 1)) * (T b * T (b + 2)) :=
      mul_le_mul ih hstep (by positivity) (by positivity)
    have h2 : (T b * T (b + 1)) * (T (a + 1) * T (b + 1)) ≤
        (T b * T (b + 1)) * (T a * T (b + 2)) := by linarith
    exact le_of_mul_le_mul_left h2 (mul_pos hTb hTb1)

/-- General log-convexity inequality: T(a)*T(b) >= T(a+1)*T(b-1) for all a+2 <= b
    EXCEPT a = 1 and (a, b) = (3, 5). -/
private lemma T_pair_ge {a b : ℕ} (hab : a + 2 ≤ b) (ha1 : a ≠ 1)
    (h35 : ¬ (a = 3 ∧ b = 5)) :
    T (a + 1) * T (b - 1) ≤ T a * T b := by
  have hb1 : b = (b - 1) + 1 := by omega
  conv_rhs => rw [hb1]
  by_cases ha5 : 5 ≤ a
  · exact T_ratio_mono ha5 (by omega)
  · by_cases hb6 : 5 ≤ b - 1
    · have hlo := T_lower_11_4 (b - 1) hb6
      have hTb : 0 < T (b - 1) := T_pos (b - 1)
      have hTa : T a = (ctSmall a : ℤ) := T_small_eq (by omega)
      have hTa1 : T (a + 1) = (ctSmall (a + 1) : ℤ) := T_small_eq (by omega)
      rw [hTa, hTa1]
      interval_cases a <;> norm_num [ctSmall] at * <;> nlinarith
    · have hTa : T a = (ctSmall a : ℤ) := T_small_eq (by omega)
      have hTa1 : T (a + 1) = (ctSmall (a + 1) : ℤ) := T_small_eq (by omega)
      have hTb : T (b - 1) = (ctSmall (b - 1) : ℤ) := T_small_eq (by omega)
      have hTb1 : T (b - 1 + 1) = (ctSmall (b - 1 + 1) : ℤ) := T_small_eq (by omega)
      rw [hTa, hTa1, hTb, hTb1]
      have hbm : b - 1 ≤ 4 := by omega
      interval_cases a <;> interval_cases hbm_v : (b - 1) <;>
        (try omega) <;> norm_num [ctSmall]

private lemma T_ratio_le_of_ge2 {a b : ℕ} (ha : 2 ≤ a) (hb : 5 ≤ b) (hab : a ≤ b) :
    T (a + 1) * T b ≤ T a * T (b + 1) := by
  by_cases ha5 : 5 ≤ a
  · exact T_ratio_mono ha5 hab
  · have hlo := T_lower_11_4 b hb
    have hTb : 0 < T b := T_pos b
    have hTa : T a = (ctSmall a : ℤ) := T_small_eq (by omega)
    have hTa1 : T (a + 1) = (ctSmall (a + 1) : ℤ) := T_small_eq (by omega)
    rw [hTa, hTa1]
    interval_cases a <;> norm_num [ctSmall] <;> nlinarith

/-! ### Base cases 4 <= n <= 13 via decide -/

private def wt2Coeff (n k : ℕ) : ℤ :=
  if k ≤ n then
    (((n.choose k) ^ 2 * OMA.S_mo_491563.centralTrinomial k *
      OMA.S_mo_491563.centralTrinomial (n - k) : ℕ) : ℤ)
  else 0

private lemma coeff_weightedTrinomial_two (n k : ℕ) :
    (OMA.S_mo_491563.weightedTrinomial 2 n).coeff k = wt2Coeff n k := by
  unfold OMA.S_mo_491563.weightedTrinomial wt2Coeff
  rw [finsetSum_coeff]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [coeff_monomial, if_neg hjk]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hkn, Finset.sum_eq_zero]
    intro j hj
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    rw [coeff_monomial, if_neg hjk]

private def diff2Coeff (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    (wt2Coeff n i * wt2Coeff (n + 2) (k - i) - wt2Coeff (n + 1) i * wt2Coeff (n + 1) (k - i))

private lemma coeff_diff2_eq (n k : ℕ) :
    (OMA.S_mo_491563.weightedTrinomial 2 n * OMA.S_mo_491563.weightedTrinomial 2 (n + 2) -
      OMA.S_mo_491563.weightedTrinomial 2 (n + 1) ^ 2).coeff k = diff2Coeff n k := by
  unfold diff2Coeff
  rw [sq, coeff_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hx; omega)
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 := Finset.mem_antidiagonal.mp hx₁
    have h2 := Finset.mem_antidiagonal.mp hx₂
    ext <;> omega
  · intro i hi
    exact ⟨(i, k - i), Finset.mem_antidiagonal.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩
  · intro x hx
    have hx2 : x.2 = k - x.1 := by have := Finset.mem_antidiagonal.mp hx; omega
    rw [hx2, coeff_weightedTrinomial_two, coeff_weightedTrinomial_two,
      coeff_weightedTrinomial_two, coeff_weightedTrinomial_two]

private lemma diff2Coeff_eq_zero_of_gt {n k : ℕ} (hk : 2 * n + 2 < k) : diff2Coeff n k = 0 := by
  unfold diff2Coeff wt2Coeff
  apply Finset.sum_eq_zero
  intro i _
  by_cases h1 : i ≤ n + 1
  · have h2 : ¬ (k - i ≤ n + 1) := by omega
    by_cases h3 : i ≤ n
    · have h4 : ¬ (k - i ≤ n + 2) := by omega
      simp [h1, h2, h3, h4]
    · simp [h1, h2, h3]
  · have h3 : ¬ (i ≤ n) := by omega
    simp [h1, h3]

private lemma wt2Coeff_palindromic {n k : ℕ} (hk : k ≤ n) : wt2Coeff n (n - k) = wt2Coeff n k := by
  unfold wt2Coeff
  rw [if_pos (by omega), if_pos hk, Nat.choose_symm hk, Nat.sub_sub_self hk]
  push_cast; ring

private lemma diff2Coeff_palindromic {n m : ℕ} (hm : m ≤ 2 * n + 2) :
    diff2Coeff n (2 * n + 2 - m) = diff2Coeff n m := by
  have hrew : ∀ r : ℕ, r ≤ 2 * n + 2 →
      diff2Coeff n r = ∑ i ∈ Finset.range (n + 2),
        ((if i ≤ r then wt2Coeff n i * wt2Coeff (n + 2) (r - i) else 0) -
         (if i ≤ r then wt2Coeff (n + 1) i * wt2Coeff (n + 1) (r - i) else 0)) := by
    intro r hr
    unfold diff2Coeff
    let g : ℕ → ℤ := fun i =>
      (if i ≤ r then wt2Coeff n i * wt2Coeff (n + 2) (r - i) else 0) -
      (if i ≤ r then wt2Coeff (n + 1) i * wt2Coeff (n + 1) (r - i) else 0)
    have h1 : ∑ i ∈ Finset.range (r + 1),
        (wt2Coeff n i * wt2Coeff (n + 2) (r - i) - wt2Coeff (n + 1) i * wt2Coeff (n + 1) (r - i)) =
        ∑ i ∈ Finset.range (r + 1), g i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i ≤ r := by have := Finset.mem_range.mp hi; omega
      simp [g, hir]
    rw [h1]
    have hzero : ∀ i : ℕ, n + 1 < i → g i = 0 := by
      intro i hi
      simp only [g, wt2Coeff]
      have h1' : ¬ (i ≤ n) := by omega
      have h2' : ¬ (i ≤ n + 1) := by omega
      split_ifs <;> simp [*]
    have hzero2 : ∀ i : ℕ, r < i → g i = 0 := by
      intro i hi
      simp only [g]
      have h1' : ¬ (i ≤ r) := by omega
      simp [h1']
    by_cases hle : r + 1 ≤ n + 2
    · rw [Finset.sum_subset (Finset.range_mono hle)]
      intro i _ hi
      exact hzero2 i (by simp only [Finset.mem_range] at hi; omega)
    · symm
      rw [Finset.sum_subset (Finset.range_mono (by omega : n + 2 ≤ r + 1))]
      intro i _ hi
      exact hzero i (by simp only [Finset.mem_range] at hi; omega)
  rw [hrew (2 * n + 2 - m) (by omega), hrew m hm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · -- First sum: i ↦ n - i on i ∈ range (n + 1) (since i = n + 1 gives wt2Coeff n (n+1) = 0!)
    have hsplit : ∀ r : ℕ, ∑ i ∈ Finset.range (n + 2),
        (if i ≤ r then wt2Coeff n i * wt2Coeff (n + 2) (r - i) else 0) =
        ∑ i ∈ Finset.range (n + 1),
          (if i ≤ r then wt2Coeff n i * wt2Coeff (n + 2) (r - i) else 0) := by
      intro r
      rw [Finset.sum_range_succ]
      have hz : wt2Coeff n (n + 1) = 0 := by unfold wt2Coeff; rw [if_neg (by omega)]
      simp [hz]
    rw [hsplit, hsplit]
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega
    · intro j hj
      exact ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩
    · intro i hi
      have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
      by_cases h1 : i ≤ 2 * n + 2 - m
      · by_cases h2 : 2 * n + 2 - m - i ≤ n + 2
        · have h3 : n - i ≤ m := by omega
          rw [if_pos h1, if_pos h3, wt2Coeff_palindromic hin,
            show m - (n - i) = (n + 2) - (2 * n + 2 - m - i) by omega,
            wt2Coeff_palindromic h2]
        · have h3 : ¬ (n - i ≤ m) := by omega
          rw [if_pos h1, if_neg h3]
          have hz : wt2Coeff (n + 2) (2 * n + 2 - m - i) = 0 := by unfold wt2Coeff; rw [if_neg h2]
          rw [hz, mul_zero]
      · have h3 : n - i ≤ m := by omega
        have h4 : ¬ (m - (n - i) ≤ n + 2) := by omega
        rw [if_neg h1, if_pos h3]
        have hz : wt2Coeff (n + 2) (m - (n - i)) = 0 := by unfold wt2Coeff; rw [if_neg h4]
        rw [hz, mul_zero]
  · -- Second sum: i ↦ n + 1 - i on i ∈ range (n + 2)
    refine Finset.sum_bij (fun i _ => n + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega
    · intro j hj
      exact ⟨n + 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩
    · intro i hi
      have hin : i ≤ n + 1 := by have := Finset.mem_range.mp hi; omega
      by_cases h1 : i ≤ 2 * n + 2 - m
      · by_cases h2 : 2 * n + 2 - m - i ≤ n + 1
        · have h3 : n + 1 - i ≤ m := by omega
          rw [if_pos h1, if_pos h3, wt2Coeff_palindromic hin,
            show m - (n + 1 - i) = (n + 1) - (2 * n + 2 - m - i) by omega,
            wt2Coeff_palindromic h2]
        · have h3 : ¬ (n + 1 - i ≤ m) := by omega
          rw [if_pos h1, if_neg h3]
          have hz : wt2Coeff (n + 1) (2 * n + 2 - m - i) = 0 := by unfold wt2Coeff; rw [if_neg h2]
          rw [hz, mul_zero]
      · have h3 : n + 1 - i ≤ m := by omega
        have h4 : ¬ (m - (n + 1 - i) ≤ n + 1) := by omega
        rw [if_neg h1, if_pos h3]
        have hz : wt2Coeff (n + 1) (m - (n + 1 - i)) = 0 := by unfold wt2Coeff; rw [if_neg h4]
        rw [hz, mul_zero]

private def fastWt2Coeff (n k : ℕ) : ℤ :=
  if k ≤ n then (((fastChoose n k) ^ 2 * ctSmall k * ctSmall (n - k) : ℕ) : ℤ) else 0

private lemma fastWt2Coeff_eq {n k : ℕ} (hn : n ≤ 15) : fastWt2Coeff n k = wt2Coeff n k := by
  unfold fastWt2Coeff wt2Coeff
  split_ifs with hkn
  · rw [fastChoose_eq, ctSmall_eq k (by omega), ctSmall_eq (n - k) (by omega)]
  · rfl

private def fastDiff2Coeff (n k : ℕ) : ℤ :=
  sumUpTo (fun i => fastWt2Coeff n i * fastWt2Coeff (n + 2) (k - i) -
    fastWt2Coeff (n + 1) i * fastWt2Coeff (n + 1) (k - i)) k

private lemma fastDiff2Coeff_eq {n k : ℕ} (hn : n ≤ 13) : fastDiff2Coeff n k = diff2Coeff n k := by
  unfold fastDiff2Coeff diff2Coeff
  rw [sum_range_succ_eq_sumUpTo]
  congr 1
  funext i
  rw [fastWt2Coeff_eq (by omega), fastWt2Coeff_eq (by omega), fastWt2Coeff_eq (by omega),
    fastWt2Coeff_eq (by omega)]

private def checkAllK2 (n : ℕ) : ℕ → Bool
  | 0 => decide (0 ≤ fastDiff2Coeff n 0)
  | k + 1 => checkAllK2 n k && decide (0 ≤ fastDiff2Coeff n (k + 1))

private lemma checkAllK2_sound (n : ℕ) :
    ∀ m : ℕ, checkAllK2 n m = true → ∀ k ≤ m, 0 ≤ fastDiff2Coeff n k
  | 0, h, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simpa [checkAllK2] using h
  | m + 1, h, k, hk => by
    simp only [checkAllK2, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hkm : k ≤ m
    · exact checkAllK2_sound n m h.1 k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq; exact h.2

private lemma fastDiff2Coeff_small_check :
    checkAllK2 4 10 = true ∧ checkAllK2 5 12 = true ∧ checkAllK2 6 14 = true ∧
    checkAllK2 7 16 = true ∧ checkAllK2 8 18 = true ∧ checkAllK2 9 20 = true ∧
    checkAllK2 10 22 = true ∧ checkAllK2 11 24 = true ∧ checkAllK2 12 26 = true ∧
    checkAllK2 13 28 = true := by
  decide

private lemma poly_C_sub_w_nonneg (k r d : ℤ) (hk : 0 ≤ k) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    0 ≤ (k + r) * (2 * (d + k + r) - (k + r)) * (d + k + r + 1) ^ 2 - (2 * (d + k + r) * k - (k + r) * (d + k + r - 1)) ^ 2 := by
  have h : (k + r) * (2 * (d + k + r) - (k + r)) * (d + k + r + 1) ^ 2 - (2 * (d + k + r) * k - (k + r) * (d + k + r - 1)) ^ 2 =
      r * (2 * d + 4 * d ^ 2 + 2 * d ^ 3) + r ^ 2 * (8 * d + 4 * d ^ 2) + r ^ 3 * (4 + 2 * d) + k * (2 * d + 4 * d ^ 2 + 2 * d ^ 3 + r * (12 * d + 12 * d ^ 2) + r ^ 2 * (8 + 14 * d) + 4 * r ^ 3) + k ^ 2 * (4 * d + 4 * d ^ 2 + r * (4 + 14 * d) + 8 * r ^ 2) + k ^ 3 * (2 * d + 4 * r) := by ring
  rw [h]
  positivity

private def dmP_raw (k u d : ℤ) : ℤ :=
  let m := 2 * k + u + 2
  let n1 := d + m
  let n := n1 - 1
  let n2 := n1 + 1
  let w := fun x : ℤ => (2 * n1 * x - m * n) ^ 2
  let P := fun x : ℤ => n1 * m * (2 * n1 - m) * n2 ^ 2 * (2 * x - m) ^ 2 -
    2 * m * w x * (n1 - x) ^ 2 - 2 * (2 * n1 - m) * w (x - 1) * x ^ 2
  n1 * (P k + P (m - k) - P (k + 1) - P (m - k - 1))

private def dmR1_raw (k u d : ℤ) : ℤ :=
  let m := 2 * k + u + 2
  let n1 := d + m
  let n := n1 - 1
  let n2 := n1 + 1
  let w := fun x : ℤ => (2 * n1 * x - m * n) ^ 2
  (w k) ^ 2 * (n1 - k) ^ 2 * (n2 - k) ^ 2 +
  (w (m - k)) ^ 2 * (n1 - m + k) ^ 2 * (n2 - m + k) ^ 2

private def dmF2_raw (k u d : ℤ) : ℤ :=
  let m := 2 * k + u + 2
  let n1 := d + m
  let n := n1 - 1
  let n2 := n1 + 1
  let w := fun x : ℤ => (2 * n1 * x - m * n) ^ 2
  (w (k + 1)) ^ 2 * (n1 - k - 1) ^ 2 * (n2 - k - 1) ^ 2 +
  (w (m - k - 1)) ^ 2 * (n1 - m + k + 1) ^ 2 * (n2 - m + k + 1) ^ 2

private def dMonoLHS (k u d : ℤ) : ℤ :=
  (dmP_raw k u d * ((d + k + 1) ^ 2 * (d + k + u + 3) ^ 2) + dmR1_raw k u d) *
    ((d + k + 2) ^ 2 * (d + k + u + 2) ^ 2) -
  dmF2_raw k u d * ((d + k + 1) ^ 2 * (d + k + u + 3) ^ 2)

private def dMono_s0 (u d : ℤ) : ℤ :=
  155520 + 1157760 * d + 3878496 * d ^ 2 + 7730496 * d ^ 3 + 10211296 * d ^ 4 + 9419968 * d ^ 5 + 6226048 * d ^ 6 + 2972480 * d ^ 7 + 1018112 * d ^ 8 + 244160 * d ^ 9 + 38944 * d ^ 10 + 3712 * d ^ 11 + 160 * d ^ 12 + u * (800064 + 5634144 * d + 17785440 * d ^ 2 + 33256384 * d ^ 3 + 41000576 * d ^ 4 + 35091776 * d ^ 5 + 21367616 * d ^ 6 + 9319552 * d ^ 7 + 2886464 * d ^ 8 + 618080 * d ^ 9 + 86624 * d ^ 10 + 7104 * d ^ 11 + 256 * d ^ 12) + u ^ 2 * (1847664 + 12195360 * d + 35901168 * d ^ 2 + 62230048 * d ^ 3 + 70610368 * d ^ 4 + 55130688 * d ^ 5 + 30284112 * d ^ 6 + 11744912 * d ^ 7 + 3172240 * d ^ 8 + 576256 * d ^ 9 + 65696 * d ^ 10 + 4080 * d ^ 11 + 96 * d ^ 12) + u ^ 3 * (2581056 + 15765424 * d + 42691744 * d ^ 2 + 67565008 * d ^ 3 + 69339408 * d ^ 4 + 48370560 * d ^ 5 + 23354144 * d ^ 6 + 7780928 * d ^ 7 + 1745424 * d ^ 8 + 249360 * d ^ 9 + 20192 * d ^ 10 + 688 * d ^ 11) + u ^ 4 * (2530912 + 14052920 * d + 34364270 * d ^ 2 + 48684708 * d ^ 3 + 44203146 * d ^ 4 + 26841212 * d ^ 5 + 11020946 * d ^ 6 + 3014604 * d ^ 7 + 524038 * d ^ 8 + 52028 * d ^ 9 + 2224 * d ^ 10) + u ^ 5 * (1966876 + 9727582 * d + 21036162 * d ^ 2 + 26097872 * d ^ 3 + 20464180 * d ^ 4 + 10516522 * d ^ 5 + 3543018 * d ^ 6 + 755980 * d ^ 7 + 93460 * d ^ 8 + 5340 * d ^ 9 + 48 * d ^ 10) + u ^ 6 * (1329723 + 5787358 * d + 10923940 * d ^ 2 + 11701296 * d ^ 3 + 7801745 * d ^ 4 + 3332338 * d ^ 5 + 900182 * d ^ 6 + 144856 * d ^ 7 + 11986 * d ^ 8 + 336 * d ^ 9) + u ^ 7 * (794140 + 3045536 * d + 5016216 * d ^ 2 + 4628136 * d ^ 3 + 2608872 * d ^ 4 + 915368 * d ^ 5 + 193504 * d ^ 6 + 22192 * d ^ 7 + 1028 * d ^ 8) + u ^ 8 * (395300 + 1337732 * d + 1917948 * d ^ 2 + 1510016 * d ^ 3 + 704064 * d ^ 4 + 193768 * d ^ 5 + 28976 * d ^ 6 + 1800 * d ^ 7) + u ^ 9 * (152844 + 452044 * d + 554264 * d ^ 2 + 360624 * d ^ 3 + 131108 * d ^ 4 + 25166 * d ^ 5 + 1982 * d ^ 6) + u ^ 10 * (43482 + 109952 * d + 111268 * d ^ 2 + 56272 * d ^ 3 + 14181 * d ^ 4 + 1418 * d ^ 5) + u ^ 11 * (8676 + 18112 * d + 14256 * d ^ 2 + 5000 * d ^ 3 + 656 * d ^ 4) + u ^ 12 * (1140 + 1860 * d + 1022 * d ^ 2 + 188 * d ^ 3) + u ^ 13 * (88 + 102 * d + 30 * d ^ 2) + u ^ 14 * (3 + 2 * d)

private lemma dMono_s0_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s0 u d := by
  unfold dMono_s0; positivity

private def dMono_s1 (u d : ℤ) : ℤ :=
  1558656 + 10655424 * d + 32582976 * d ^ 2 + 58866816 * d ^ 3 + 69899072 * d ^ 4 + 57383168 * d ^ 5 + 33329920 * d ^ 6 + 13760640 * d ^ 7 + 3989888 * d ^ 8 + 786496 * d ^ 9 + 98752 * d ^ 10 + 6912 * d ^ 11 + 192 * d ^ 12 + u * (7454304 + 47970624 * d + 137447424 * d ^ 2 + 231429248 * d ^ 3 + 254483584 * d ^ 4 + 192001024 * d ^ 5 + 101539776 * d ^ 6 + 37726144 * d ^ 7 + 9695200 * d ^ 8 + 1658944 * d ^ 9 + 175296 * d ^ 10 + 9792 * d ^ 11 + 192 * d ^ 12) + u ^ 2 * (15782496 + 94620384 * d + 251006976 * d ^ 2 + 388361120 * d ^ 3 + 388773248 * d ^ 4 + 263883072 * d ^ 5 + 123607680 * d ^ 6 + 39814688 * d ^ 7 + 8596704 * d ^ 8 + 1175264 * d ^ 9 + 90304 * d ^ 10 + 2880 * d ^ 11) + u ^ 3 * (19842672 + 109300640 * d + 264352736 * d ^ 2 + 369271040 * d ^ 3 + 329531232 * d ^ 4 + 196016032 * d ^ 5 + 78563808 * d ^ 6 + 20897088 * d ^ 7 + 3517232 * d ^ 8 + 336384 * d ^ 9 + 13760 * d ^ 10) + u ^ 4 * (17128376 + 85024108 * d + 183656956 * d ^ 2 + 226374816 * d ^ 3 + 175305356 * d ^ 4 + 88353820 * d ^ 5 + 28940132 * d ^ 6 + 5928952 * d ^ 7 + 687484 * d ^ 8 + 34240 * d ^ 9) + u ^ 5 * (11533502 + 50438084 * d + 95030136 * d ^ 2 + 100742888 * d ^ 3 + 65736778 * d ^ 4 + 27056148 * d ^ 5 + 6876180 * d ^ 6 + 995376 * d ^ 7 + 65820 * d ^ 8 + 672 * d ^ 9) + u ^ 6 * (6801874 + 25864044 * d + 41916428 * d ^ 2 + 37654656 * d ^ 3 + 20365994 * d ^ 4 + 6711228 * d ^ 5 + 1287448 * d ^ 6 + 125512 * d ^ 7 + 4176 * d ^ 8) + u ^ 7 * (3618564 + 11997952 * d + 16744692 * d ^ 2 + 12726512 * d ^ 3 + 5666808 * d ^ 4 + 1467840 * d ^ 5 + 202256 * d ^ 6 + 11184 * d ^ 7) + u ^ 8 * (1613336 + 4662260 * d + 5561688 * d ^ 2 + 3503872 * d ^ 3 + 1226824 * d ^ 4 + 225336 * d ^ 5 + 16840 * d ^ 6) + u ^ 9 * (549424 + 1359192 * d + 1341424 * d ^ 2 + 659624 * d ^ 3 + 161166 * d ^ 4 + 15580 * d ^ 5) + u ^ 10 * (133372 + 272420 * d + 209084 * d ^ 2 + 71296 * d ^ 3 + 9074 * d ^ 4) + u ^ 11 * (21708 + 34496 * d + 18372 * d ^ 2 + 3264 * d ^ 3) + u ^ 12 * (2176 + 2416 * d + 676 * d ^ 2) + u ^ 13 * (114 + 68 * d) + 2 * u ^ 14

private lemma dMono_s1_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s1 u d := by
  unfold dMono_s1; positivity

private def dMono_s2 (u d : ℤ) : ℤ :=
  7138656 + 44475840 * d + 123020416 * d ^ 2 + 199245568 * d ^ 3 + 209760576 * d ^ 4 + 150555648 * d ^ 5 + 75066304 * d ^ 6 + 25944640 * d ^ 7 + 6072032 * d ^ 8 + 911808 * d ^ 9 + 78400 * d ^ 10 + 2880 * d ^ 11 + u * (31653216 + 184641536 * d + 475549824 * d ^ 2 + 712513152 * d ^ 3 + 688515904 * d ^ 4 + 449267328 * d ^ 5 + 201200000 * d ^ 6 + 61487808 * d ^ 7 + 12455520 * d ^ 8 + 1569536 * d ^ 9 + 107776 * d ^ 10 + 2880 * d ^ 11) + u ^ 2 * (61226128 + 330403296 * d + 781190656 * d ^ 2 + 1064259072 * d ^ 3 + 923787712 * d ^ 4 + 532831584 * d ^ 5 + 206303776 * d ^ 6 + 52758816 * d ^ 7 + 8484240 * d ^ 8 + 768480 * d ^ 9 + 29376 * d ^ 10) + u ^ 3 * (68958400 + 338959568 * d + 722728144 * d ^ 2 + 876487952 * d ^ 3 + 665570672 * d ^ 4 + 327756128 * d ^ 5 + 104489856 * d ^ 6 + 20746208 * d ^ 7 + 2319872 * d ^ 8 + 110752 * d ^ 9) + u ^ 4 * (52010782 + 227932524 * d + 428016592 * d ^ 2 + 449483568 * d ^ 3 + 288492126 * d ^ 4 + 115770060 * d ^ 5 + 28329332 * d ^ 6 + 3857944 * d ^ 7 + 223296 * d ^ 8) + u ^ 5 * (29969722 + 114167148 * d + 183745300 * d ^ 2 + 162020400 * d ^ 3 + 84621658 * d ^ 4 + 26254764 * d ^ 5 + 4523416 * d ^ 6 + 350136 * d ^ 7 + 4176 * d ^ 8) + u ^ 6 * (15206042 + 49659504 * d + 67531092 * d ^ 2 + 49259952 * d ^ 3 + 20592294 * d ^ 4 + 4835696 * d ^ 5 + 566364 * d ^ 6 + 22752 * d ^ 7) + u ^ 7 * (7135772 + 20071584 * d + 23119228 * d ^ 2 + 13920616 * d ^ 3 + 4596376 * d ^ 4 + 781368 * d ^ 5 + 52504 * d ^ 6) + u ^ 8 * (2816582 + 6783036 * d + 6489360 * d ^ 2 + 3079224 * d ^ 3 + 722244 * d ^ 4 + 66600 * d ^ 5) + u ^ 9 * (827056 + 1649276 * d + 1232484 * d ^ 2 + 408184 * d ^ 3 + 50342 * d ^ 4) + u ^ 10 * (165262 + 256360 * d + 132876 * d ^ 2 + 22920 * d ^ 3) + u ^ 11 * (20660 + 22248 * d + 6012 * d ^ 2) + u ^ 12 * (1412 + 800 * d) + 38 * u ^ 13

private lemma dMono_s2_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s2 u d := by
  unfold dMono_s2; positivity

private def dMono_s3 (u d : ℤ) : ℤ :=
  19756992 + 111162624 * d + 275073152 * d ^ 2 + 393955328 * d ^ 3 + 361372416 * d ^ 4 + 221645568 * d ^ 5 + 91944448 * d ^ 6 + 25426944 * d ^ 7 + 4474432 * d ^ 8 + 450560 * d ^ 9 + 19584 * d ^ 10 + u * (80935872 + 423781888 * d + 969485120 * d ^ 2 + 1273565440 * d ^ 3 + 1061240256 * d ^ 4 + 584168448 * d ^ 5 + 214098752 * d ^ 6 + 51216896 * d ^ 7 + 7564928 * d ^ 8 + 610304 * d ^ 9 + 19584 * d ^ 10) + u ^ 2 * (142343744 + 683774240 * d + 1421261536 * d ^ 2 + 1675536864 * d ^ 3 + 1232743680 * d ^ 4 + 585803648 * d ^ 5 + 179306944 * d ^ 6 + 33954624 * d ^ 7 + 3588320 * d ^ 8 + 159744 * d ^ 9) + u ^ 3 * (142721792 + 617803648 * d + 1142072064 * d ^ 2 + 1176562976 * d ^ 3 + 738055712 * d ^ 4 + 288306368 * d ^ 5 + 68367840 * d ^ 6 + 8976320 * d ^ 7 + 497824 * d ^ 8) + u ^ 4 * (93192340 + 354764632 * d + 566992688 * d ^ 2 + 492847824 * d ^ 3 + 251450212 * d ^ 4 + 75229272 * d ^ 5 + 12204888 * d ^ 6 + 826816 * d ^ 7) + u ^ 5 * (45297988 + 147351376 * d + 197160544 * d ^ 2 + 139073312 * d ^ 3 + 54723460 * d ^ 4 + 11505872 * d ^ 5 + 1061016 * d ^ 6 + 15168 * d ^ 7) + u ^ 6 * (19472424 + 53389224 * d + 59014040 * d ^ 2 + 33335824 * d ^ 3 + 9968368 * d ^ 4 + 1441160 * d ^ 5 + 71328 * d ^ 6) + u ^ 7 * (7974336 + 18546016 * d + 16971768 * d ^ 2 + 7610160 * d ^ 3 + 1659656 * d ^ 4 + 138960 * d ^ 5) + u ^ 8 * (2739740 + 5302216 * d + 3830824 * d ^ 2 + 1221696 * d ^ 3 + 144408 * d ^ 4) + u ^ 9 * (670468 + 1014032 * d + 511336 * d ^ 2 + 85648 * d ^ 3) + u ^ 10 * (103792 + 108888 * d + 28592 * d ^ 2) + u ^ 11 * (8888 + 4864 * d) + 312 * u ^ 12

private lemma dMono_s3_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s3 u d := by
  unfold dMono_s3; positivity

private def dMono_s4 (u d : ℤ) : ℤ :=
  36815008 + 185013184 * d + 404031840 * d ^ 2 + 502935936 * d ^ 3 + 393009504 * d ^ 4 + 199759104 * d ^ 5 + 65962464 * d ^ 6 + 13620928 * d ^ 7 + 1591744 * d ^ 8 + 79872 * d ^ 9 + u * (138716608 + 644226592 * d + 1289888608 * d ^ 2 + 1458001728 * d ^ 3 + 1022154624 * d ^ 4 + 458923296 * d ^ 5 + 131105248 * d ^ 6 + 22745344 * d ^ 7 + 2136064 * d ^ 8 + 79872 * d ^ 9) + u ^ 2 * (220404848 + 929552928 * d + 1669268320 * d ^ 2 + 1664742000 * d ^ 3 + 1006662512 * d ^ 4 + 377054208 * d ^ 5 + 85143152 * d ^ 6 + 10545344 * d ^ 7 + 544320 * d ^ 8) + u ^ 3 * (195049888 + 731150752 * d + 1146496656 * d ^ 2 + 974005248 * d ^ 3 + 483644816 * d ^ 4 + 140167536 * d ^ 5 + 21909824 * d ^ 6 + 1420928 * d ^ 7) + u ^ 4 * (108931486 + 352596540 * d + 465888844 * d ^ 2 + 321452600 * d ^ 3 + 122064150 * d ^ 4 + 24162300 * d ^ 5 + 1945120 * d ^ 6) + u ^ 5 * (43886204 + 118628172 * d + 126910144 * d ^ 2 + 67412728 * d ^ 3 + 17974996 * d ^ 4 + 2026620 * d ^ 5 + 35664 * d ^ 6) + u ^ 6 * (15712222 + 35053608 * d + 30066880 * d ^ 2 + 12197944 * d ^ 3 + 2265154 * d ^ 4 + 141840 * d ^ 5) + u ^ 7 * (5545420 + 10274408 * d + 7030232 * d ^ 2 + 2094296 * d ^ 3 + 226884 * d ^ 4) + u ^ 8 * (1613002 + 2363052 * d + 1150740 * d ^ 2 + 185520 * d ^ 3) + u ^ 9 * (310116 + 317020 * d + 80984 * d ^ 2) + u ^ 10 * (33130 + 17632 * d) + 1460 * u ^ 11

private lemma dMono_s4_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s4 u d := by
  unfold dMono_s4; positivity

private def dMono_s5 (u d : ℤ) : ℤ :=
  48706496 + 215680448 * d + 408603072 * d ^ 2 + 432300288 * d ^ 3 + 279163200 * d ^ 4 + 112558144 * d ^ 5 + 27631296 * d ^ 6 + 3767552 * d ^ 7 + 217728 * d ^ 8 + u * (167862816 + 681345088 * d + 1171850880 * d ^ 2 + 1112160960 * d ^ 3 + 634422560 * d ^ 4 + 221388096 * d ^ 5 + 45710336 * d ^ 6 + 5022080 * d ^ 7 + 217728 * d ^ 8) + u ^ 2 * (238907904 + 869366208 * d + 1318607712 * d ^ 2 + 1078820448 * d ^ 3 + 513064416 * d ^ 4 + 141401376 * d ^ 5 + 20817888 * d ^ 6 + 1254528 * d ^ 7) + u ^ 3 * (184405968 + 585631776 * d + 756185120 * d ^ 2 + 507658368 * d ^ 3 + 186650480 * d ^ 4 + 35573056 * d ^ 5 + 2738848 * d ^ 6) + u ^ 4 * (86623276 + 231559296 * d + 242561832 * d ^ 2 + 124383328 * d ^ 3 + 31197868 * d ^ 4 + 3058368 * d ^ 5) + u ^ 5 * (28267772 + 61064352 * d + 49177944 * d ^ 2 + 17705184 * d ^ 3 + 2538060 * d ^ 4 + 56736 * d ^ 5) + u ^ 6 * (8265864 + 14340416 * d + 8870840 * d ^ 2 + 2254592 * d ^ 3 + 185616 * d ^ 4) + u ^ 7 * (2471816 + 3437312 * d + 1570824 * d ^ 2 + 234144 * d ^ 3) + u ^ 8 * (578396 + 572544 * d + 141312 * d ^ 2) + u ^ 9 * (77868 + 40384 * d) + 4304 * u ^ 10

private lemma dMono_s5_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s5 u d := by
  unfold dMono_s5; positivity

private def dMono_s6 (u d : ℤ) : ℤ :=
  47000480 + 180281920 * d + 289771264 * d ^ 2 + 252812608 * d ^ 3 + 129174816 * d ^ 4 + 38599232 * d ^ 5 + 6232576 * d ^ 6 + 418176 * d ^ 7 + u * (147139424 + 512322752 * d + 738667648 * d ^ 2 + 569371520 * d ^ 3 + 251902624 * d ^ 4 + 63376768 * d ^ 5 + 8264704 * d ^ 6 + 418176 * d ^ 7) + u ^ 2 * (185446000 + 569237920 * d + 707251840 * d ^ 2 + 454305824 * d ^ 3 + 158661744 * d ^ 4 + 28444192 * d ^ 5 + 2032128 * d ^ 6) + u ^ 3 * (122789312 + 320713056 * d + 326789024 * d ^ 2 + 162184832 * d ^ 3 + 39142144 * d ^ 4 + 3666656 * d ^ 5) + u ^ 4 * (47359024 + 100254976 * d + 77952752 * d ^ 2 + 26366944 * d ^ 3 + 3270080 * d ^ 4) + u ^ 5 * (12118992 + 19702944 * d + 10759072 * d ^ 2 + 2088960 * d ^ 3 + 61872 * d ^ 4) + u ^ 6 * (2828112 + 3553536 * d + 1389136 * d ^ 2 + 159936 * d ^ 3) + u ^ 7 * (695200 + 648736 * d + 149248 * d ^ 2) + u ^ 8 * (117616 + 59136 * d) + 8304 * u ^ 9

private lemma dMono_s6_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s6 u d := by
  unfold dMono_s6; positivity

private def dMono_s7 (u d : ℤ) : ℤ :=
  33440576 + 108670080 * d + 143793280 * d ^ 2 + 99065472 * d ^ 3 + 37423808 * d ^ 4 + 7334144 * d ^ 5 + 580608 * d ^ 6 + u * (94280448 + 274837376 * d + 321360128 * d ^ 2 + 191795840 * d ^ 3 + 61064576 * d ^ 4 + 9684224 * d ^ 5 + 580608 * d ^ 6) + u ^ 2 * (103597344 + 260171904 * d + 253441536 * d ^ 2 + 119363200 * d ^ 3 + 27068320 * d ^ 4 + 2350080 * d ^ 5) + u ^ 3 * (57450720 + 118273280 * d + 88974208 * d ^ 2 + 28942912 * d ^ 3 + 3427552 * d ^ 4) + u ^ 4 * (17540064 + 27531392 * d + 14103584 * d ^ 2 + 2355776 * d ^ 3) + u ^ 5 * (3348832 + 3693760 * d + 1091616 * d ^ 2 + 45696 * d ^ 3) + u ^ 6 * (605376 + 484800 * d + 87552 * d ^ 2) + u ^ 7 * (113856 + 53760 * d) + 10496 * u ^ 8

private lemma dMono_s7_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s7 u d := by
  unfold dMono_s7; positivity

private def dMono_s8 (u d : ℤ) : ℤ :=
  17511392 + 46781888 * d + 48802304 * d ^ 2 + 24810432 * d ^ 3 + 6132640 * d ^ 4 + 587520 * d ^ 5 + u * (43984192 + 103856192 * d + 93898176 * d ^ 2 + 40268608 * d ^ 3 + 8068864 * d ^ 4 + 587520 * d ^ 5) + u ^ 2 * (41220320 + 81069504 * d + 57827184 * d ^ 2 + 17658960 * d ^ 3 + 1936224 * d ^ 4) + u ^ 3 * (18465984 + 28035360 * d + 13806560 * d ^ 2 + 2200784 * d ^ 3) + u ^ 4 * (4202672 + 4341648 * d + 1097136 * d ^ 2) + u ^ 5 * (549248 + 329136 * d + 21888 * d ^ 2) + u ^ 6 * (73424 + 27648 * d) + 8384 * u ^ 7

private lemma dMono_s8_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s8 u d := by
  unfold dMono_s8; positivity

private def dMono_s9 (u d : ℤ) : ℤ :=
  6651584 + 13990144 * d + 10752128 * d ^ 2 + 3569664 * d ^ 3 + 430272 * d ^ 4 + u * (14680256 + 26771968 * d + 17370944 * d ^ 2 + 4682304 * d ^ 3 + 430272 * d ^ 4) + u ^ 2 * (11355008 + 16334912 * d + 7545824 * d ^ 2 + 1112640 * d ^ 3) + u ^ 3 * (3873536 + 3845824 * d + 927008 * d ^ 2) + u ^ 4 * (587040 + 298880 * d) + u ^ 5 * (43680 + 6144 * d) + 3840 * u ^ 6

private lemma dMono_s9_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s9 u d := by
  unfold dMono_s9; positivity

private def dMono_s10 (u d : ℤ) : ℤ :=
  1776640 + 2749184 * d + 1377472 * d ^ 2 + 222528 * d ^ 3 + u * (3383552 + 4423552 * d + 1801984 * d ^ 2 + 222528 * d ^ 3) + u ^ 2 * (2047360 + 1905408 * d + 424512 * d ^ 2) + u ^ 3 * (475904 + 231040 * d) + 36224 * u ^ 4 + 768 * u ^ 5

private lemma dMono_s10_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s10 u d := by
  unfold dMono_s10; positivity

private def dMono_s11 (u d : ℤ) : ℤ :=
  314880 + 317184 * d + 77184 * d ^ 2 + u * (504832 + 413952 * d + 77184 * d ^ 2) + u ^ 2 * (215808 + 96768 * d) + 25856 * u ^ 3

private lemma dMono_s11_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s11 u d := by
  unfold dMono_s11; positivity

private def dMono_s12 (u d : ℤ) : ℤ :=
  33024 + 16128 * d + u * (43008 + 16128 * d) + 9984 * u ^ 2

private lemma dMono_s12_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ dMono_s12 u d := by
  unfold dMono_s12; positivity

private def dMono_s13 (u _d : ℤ) : ℤ :=
  1536 + 1536 * u

private lemma dMono_s13_nonneg (u d : ℤ) (hu : 0 ≤ u) (_hd : 0 ≤ d) : 0 ≤ dMono_s13 u d := by
  unfold dMono_s13; positivity

private def dmA_0 (u d : ℤ) : ℤ := 9 + 24 * d + 22 * d ^ 2 + 8 * d ^ 3 + d ^ 4 + 6 * u + 14 * u * d + 10 * u * d ^ 2 + 2 * u * d ^ 3 + u ^ 2 + 2 * u ^ 2 * d + u ^ 2 * d ^ 2
private def dmA_1 (u d : ℤ) : ℤ := 24 + 44 * d + 24 * d ^ 2 + 4 * d ^ 3 + 14 * u + 20 * u * d + 6 * u * d ^ 2 + 2 * u ^ 2 + 2 * u ^ 2 * d
private def dmA_2 (u d : ℤ) : ℤ := 22 + 24 * d + 6 * d ^ 2 + 10 * u + 6 * u * d + u ^ 2
private def dmA_3 (u d : ℤ) : ℤ := 8 + 4 * d + 2 * u
private def dmA_4 (_u _d : ℤ) : ℤ := 1
private def dmB_0 (u d : ℤ) : ℤ := 16 + 32 * d + 24 * d ^ 2 + 8 * d ^ 3 + d ^ 4 + 16 * u + 24 * u * d + 12 * u * d ^ 2 + 2 * u * d ^ 3 + 4 * u ^ 2 + 4 * u ^ 2 * d + u ^ 2 * d ^ 2
private def dmB_1 (u d : ℤ) : ℤ := 32 + 48 * d + 24 * d ^ 2 + 4 * d ^ 3 + 24 * u + 24 * u * d + 6 * u * d ^ 2 + 4 * u ^ 2 + 2 * u ^ 2 * d
private def dmB_2 (u d : ℤ) : ℤ := 24 + 24 * d + 6 * d ^ 2 + 12 * u + 6 * u * d + u ^ 2
private def dmB_3 (u d : ℤ) : ℤ := 8 + 4 * d + 2 * u
private def dmB_4 (_u _d : ℤ) : ℤ := 1
private def dmP_0 (u d : ℤ) : ℤ := 1024 + 2816 * d + 2560 * d ^ 2 + 960 * d ^ 3 + 128 * d ^ 4 + 3328 * u + 7936 * u * d + 6080 * u * d ^ 2 + 1856 * u * d ^ 3 + 192 * u * d ^ 4 + 4096 * u ^ 2 + 8064 * u ^ 2 * d + 4736 * u ^ 2 * d ^ 2 + 976 * u ^ 2 * d ^ 3 + 48 * u ^ 2 * d ^ 4 + 2176 * u ^ 3 + 3200 * u ^ 3 * d + 1072 * u ^ 3 * d ^ 2 + 16 * u ^ 3 * d ^ 3 - 16 * u ^ 3 * d ^ 4 + 192 * u ^ 4 - 16 * u ^ 4 * d - 240 * u ^ 4 * d ^ 2 - 64 * u ^ 4 * d ^ 3 - 304 * u ^ 5 - 336 * u ^ 5 * d - 96 * u ^ 5 * d ^ 2 - 128 * u ^ 6 - 64 * u ^ 6 * d - 16 * u ^ 7
private def dmP_1 (u d : ℤ) : ℤ := 5632 + 12288 * d + 8576 * d ^ 2 + 2304 * d ^ 3 + 192 * d ^ 4 + 15872 * u + 29184 * u * d + 16512 * u * d ^ 2 + 3392 * u * d ^ 3 + 192 * u * d ^ 4 + 16128 * u ^ 2 + 23040 * u ^ 2 * d + 8992 * u ^ 2 * d ^ 2 + 960 * u ^ 2 * d ^ 3 + 6400 * u ^ 3 + 5760 * u ^ 3 * d + 672 * u ^ 3 * d ^ 2 - 128 * u ^ 3 * d ^ 3 - 32 * u ^ 4 - 768 * u ^ 4 * d - 384 * u ^ 4 * d ^ 2 - 672 * u ^ 5 - 384 * u ^ 5 * d - 128 * u ^ 6
private def dmP_2 (u d : ℤ) : ℤ := 12288 + 19968 * d + 9472 * d ^ 2 + 1344 * d ^ 3 + 29184 * u + 38400 * u * d + 13888 * u * d ^ 2 + 1344 * u * d ^ 3 + 23040 * u ^ 2 + 21120 * u ^ 2 * d + 4032 * u ^ 2 * d ^ 2 + 5760 * u ^ 3 + 1920 * u ^ 3 * d - 384 * u ^ 3 * d ^ 2 - 768 * u ^ 4 - 768 * u ^ 4 * d - 384 * u ^ 5
private def dmP_3 (u d : ℤ) : ℤ := 13312 + 14336 * d + 3456 * d ^ 2 + 25600 * u + 20992 * u * d + 3456 * u * d ^ 2 + 14080 * u ^ 2 + 6144 * u ^ 2 * d + 1280 * u ^ 3 - 512 * u ^ 3 * d - 512 * u ^ 4
private def dmP_4 (u d : ℤ) : ℤ := 7168 + 3840 * d + 10496 * u + 3840 * u * d + 3072 * u ^ 2 - 256 * u ^ 3
private def dmP_5 (u _d : ℤ) : ℤ := 1536 + 1536 * u
private def dmR1_0 (u d : ℤ) : ℤ := 576 + 3264 * d + 9184 * d ^ 2 + 14912 * d ^ 3 + 14240 * d ^ 4 + 8000 * d ^ 5 + 2592 * d ^ 6 + 448 * d ^ 7 + 32 * d ^ 8 + 4416 * u + 22304 * u * d + 51872 * u * d ^ 2 + 69504 * u * d ^ 3 + 56000 * u * d ^ 4 + 26912 * u * d ^ 5 + 7456 * u * d ^ 6 + 1088 * u * d ^ 7 + 64 * u * d ^ 8 + 15280 * u ^ 2 + 68224 * u ^ 2 * d + 133392 * u ^ 2 * d ^ 2 + 147552 * u ^ 2 * d ^ 3 + 98432 * u ^ 2 * d ^ 4 + 39296 * u ^ 2 * d ^ 5 + 8976 * u ^ 2 * d ^ 6 + 1056 * u ^ 2 * d ^ 7 + 48 * u ^ 2 * d ^ 8 + 31552 * u ^ 3 + 123344 * u ^ 3 * d + 203776 * u ^ 3 * d ^ 2 + 185632 * u ^ 3 * d ^ 3 + 100624 * u ^ 3 * d ^ 4 + 32272 * u ^ 3 * d ^ 5 + 5792 * u ^ 3 * d ^ 6 + 512 * u ^ 3 * d ^ 7 + 16 * u ^ 3 * d ^ 8 + 43308 * u ^ 4 + 146508 * u ^ 4 * d + 203598 * u ^ 4 * d ^ 2 + 151396 * u ^ 4 * d ^ 3 + 65154 * u ^ 4 * d ^ 4 + 16084 * u ^ 4 * d ^ 5 + 2114 * u ^ 4 * d ^ 6 + 124 * u ^ 4 * d ^ 7 + 2 * u ^ 4 * d ^ 8 + 41636 * u ^ 5 + 120106 * u ^ 5 * d + 138542 * u ^ 5 * d ^ 2 + 82544 * u ^ 5 * d ^ 3 + 27248 * u ^ 5 * d ^ 4 + 4858 * u ^ 5 * d ^ 5 + 414 * u ^ 5 * d ^ 6 + 12 * u ^ 5 * d ^ 7 + 28757 * u ^ 6 + 69378 * u ^ 6 * d + 64904 * u ^ 6 * d ^ 2 + 29968 * u ^ 6 * d ^ 3 + 7161 * u ^ 6 * d ^ 4 + 822 * u ^ 6 * d ^ 5 + 34 * u ^ 6 * d ^ 6 + 14382 * u ^ 7 + 28252 * u ^ 7 * d + 20652 * u ^ 7 * d ^ 2 + 6968 * u ^ 7 * d ^ 3 + 1078 * u ^ 7 * d ^ 4 + 60 * u ^ 7 * d ^ 5 + 5171 * u ^ 8 + 7952 * u ^ 8 * d + 4270 * u ^ 8 * d ^ 2 + 940 * u ^ 8 * d ^ 3 + 71 * u ^ 8 * d ^ 4 + 1304 * u ^ 9 + 1474 * u ^ 9 * d + 518 * u ^ 9 * d ^ 2 + 56 * u ^ 9 * d ^ 3 + 219 * u ^ 10 + 162 * u ^ 10 * d + 28 * u ^ 10 * d ^ 2 + 22 * u ^ 11 + 8 * u ^ 11 * d + u ^ 12
private def dmR1_1 (u d : ℤ) : ℤ := 3264 + 18368 * d + 48192 * d ^ 2 + 67328 * d ^ 3 + 51520 * d ^ 4 + 21440 * d ^ 5 + 4544 * d ^ 6 + 384 * d ^ 7 + 23456 * u + 109120 * u * d + 228416 * u * d ^ 2 + 262144 * u * d ^ 3 + 169632 * u * d ^ 4 + 60352 * u * d ^ 5 + 10880 * u * d ^ 6 + 768 * u * d ^ 7 + 75328 * u ^ 2 + 295648 * u ^ 2 * d + 501696 * u ^ 2 * d ^ 2 + 466240 * u ^ 2 * d ^ 3 + 247040 * u ^ 2 * d ^ 4 + 72096 * u ^ 2 * d ^ 5 + 10496 * u ^ 2 * d ^ 6 + 576 * u ^ 2 * d ^ 7 + 142672 * u ^ 3 + 475136 * u ^ 3 * d + 659120 * u ^ 3 * d ^ 2 + 490336 * u ^ 3 * d ^ 3 + 205840 * u ^ 3 * d ^ 4 + 46816 * u ^ 3 * d ^ 5 + 5104 * u ^ 3 * d ^ 6 + 192 * u ^ 3 * d ^ 7 + 177068 * u ^ 4 + 497852 * u ^ 4 * d + 563036 * u ^ 4 * d ^ 2 + 329952 * u ^ 4 * d ^ 3 + 105492 * u ^ 4 * d ^ 4 + 17420 * u ^ 4 * d ^ 5 + 1252 * u ^ 4 * d ^ 6 + 24 * u ^ 4 * d ^ 7 + 151218 * u ^ 5 + 353932 * u ^ 5 * d + 321216 * u ^ 5 * d ^ 2 + 144040 * u ^ 5 * d ^ 3 + 33058 * u ^ 5 * d ^ 4 + 3516 * u ^ 5 * d ^ 5 + 124 * u ^ 5 * d ^ 6 + 90702 * u ^ 6 + 172540 * u ^ 6 * d + 121660 * u ^ 6 * d ^ 2 + 39528 * u ^ 6 * d ^ 3 + 5830 * u ^ 6 * d ^ 4 + 300 * u ^ 6 * d ^ 5 + 38224 * u ^ 7 + 56904 * u ^ 7 * d + 29396 * u ^ 7 * d ^ 2 + 6200 * u ^ 7 * d ^ 3 + 444 * u ^ 7 * d ^ 4 + 11096 * u ^ 8 + 12148 * u ^ 8 * d + 4104 * u ^ 8 * d ^ 2 + 424 * u ^ 8 * d ^ 3 + 2114 * u ^ 9 + 1516 * u ^ 9 * d + 252 * u ^ 9 * d ^ 2 + 238 * u ^ 10 + 84 * u ^ 10 * d + 12 * u ^ 11
private def dmR1_2 (u d : ℤ) : ℤ := 9184 + 51648 * d + 120000 * d ^ 2 + 135296 * d ^ 3 + 76768 * d ^ 4 + 20928 * d ^ 5 + 2176 * d ^ 6 + 57248 * u + 248320 * u * d + 457920 * u * d ^ 2 + 428608 * u * d ^ 3 + 206432 * u * d ^ 4 + 47808 * u * d ^ 5 + 4160 * u * d ^ 6 + 163120 * u ^ 2 + 563904 * u ^ 2 * d + 819408 * u ^ 2 * d ^ 2 + 614976 * u ^ 2 * d ^ 3 + 240240 * u ^ 2 * d ^ 4 + 44736 * u ^ 2 * d ^ 5 + 3024 * u ^ 2 * d ^ 6 + 275392 * u ^ 3 + 773776 * u ^ 3 * d + 885360 * u ^ 3 * d ^ 2 + 516912 * u ^ 3 * d ^ 3 + 155312 * u ^ 3 * d ^ 4 + 21504 * u ^ 3 * d ^ 5 + 992 * u ^ 3 * d ^ 6 + 302270 * u ^ 4 + 692308 * u ^ 4 * d + 619608 * u ^ 4 * d ^ 2 + 272216 * u ^ 4 * d ^ 3 + 58702 * u ^ 4 * d ^ 4 + 5316 * u ^ 4 * d ^ 5 + 124 * u ^ 4 * d ^ 6 + 224270 * u ^ 5 + 413052 * u ^ 5 * d + 282564 * u ^ 5 * d ^ 2 + 88632 * u ^ 5 * d ^ 3 + 12222 * u ^ 5 * d ^ 4 + 540 * u ^ 5 * d ^ 5 + 113642 * u ^ 6 + 163016 * u ^ 6 * d + 80952 * u ^ 6 * d ^ 2 + 16312 * u ^ 6 * d ^ 3 + 1086 * u ^ 6 * d ^ 4 + 38796 * u ^ 7 + 40864 * u ^ 7 * d + 13212 * u ^ 7 * d ^ 2 + 1296 * u ^ 7 * d ^ 3 + 8538 * u ^ 8 + 5892 * u ^ 8 * d + 936 * u ^ 8 * d ^ 2 + 1094 * u ^ 9 + 372 * u ^ 9 * d + 62 * u ^ 10
private def dmR1_3 (u d : ℤ) : ℤ := 18368 + 94976 * d + 178304 * d ^ 2 + 148096 * d ^ 3 + 54720 * d ^ 4 + 7296 * d ^ 5 + 89408 * u + 353408 * u * d + 539584 * u * d ^ 2 + 376832 * u * d ^ 3 + 117632 * u * d ^ 4 + 13056 * u * d ^ 5 + 209760 * u ^ 2 + 633824 * u ^ 2 * d + 757152 * u ^ 2 * d ^ 2 + 422816 * u ^ 2 * d ^ 3 + 105280 * u ^ 2 * d ^ 4 + 9024 * u ^ 2 * d ^ 5 + 300576 * u ^ 3 + 702976 * u ^ 3 * d + 639648 * u ^ 3 * d ^ 2 + 270272 * u ^ 3 * d ^ 3 + 49536 * u ^ 3 * d ^ 4 + 2880 * u ^ 3 * d ^ 5 + 281580 * u ^ 4 + 511912 * u ^ 4 * d + 346120 * u ^ 4 * d ^ 2 + 103568 * u ^ 4 * d ^ 3 + 12300 * u ^ 4 * d ^ 4 + 360 * u ^ 4 * d ^ 5 + 175540 * u ^ 5 + 243904 * u ^ 5 * d + 117224 * u ^ 5 * d ^ 2 + 22272 * u ^ 5 * d ^ 3 + 1284 * u ^ 5 * d ^ 4 + 72088 * u ^ 6 + 72880 * u ^ 6 * d + 22520 * u ^ 6 * d ^ 2 + 2064 * u ^ 6 * d ^ 3 + 18712 * u ^ 7 + 12352 * u ^ 7 * d + 1864 * u ^ 7 * d ^ 2 + 2780 * u ^ 8 + 904 * u ^ 8 * d + 180 * u ^ 9
private def dmR1_4 (u d : ℤ) : ℤ := 28064 + 116800 * d + 159456 * d ^ 2 + 85312 * d ^ 3 + 15296 * d ^ 4 + 101632 * u + 337312 * u * d + 383840 * u * d ^ 2 + 172480 * u * d ^ 3 + 25536 * u * d ^ 4 + 182224 * u ^ 2 + 461056 * u ^ 2 * d + 413424 * u ^ 2 * d ^ 2 + 146912 * u ^ 2 * d ^ 3 + 16656 * u ^ 2 * d ^ 4 + 207328 * u ^ 3 + 390560 * u ^ 3 * d + 260240 * u ^ 3 * d ^ 2 + 67296 * u ^ 3 * d ^ 3 + 5136 * u ^ 3 * d ^ 4 + 157138 * u ^ 4 + 217200 * u ^ 4 * d + 101020 * u ^ 4 * d ^ 2 + 16752 * u ^ 4 * d ^ 3 + 642 * u ^ 4 * d ^ 4 + 78192 * u ^ 5 + 76568 * u ^ 5 * d + 22464 * u ^ 5 * d ^ 2 + 1800 * u ^ 5 * d ^ 3 + 24332 * u ^ 6 + 15344 * u ^ 6 * d + 2172 * u ^ 6 * d ^ 2 + 4272 * u ^ 7 + 1320 * u ^ 7 * d + 322 * u ^ 8
private def dmR1_5 (u d : ℤ) : ℤ := 30272 + 90048 * d + 78144 * d ^ 2 + 20096 * d ^ 3 + 83616 * u + 205888 * u * d + 149376 * u * d ^ 2 + 31488 * u * d ^ 3 + 111136 * u ^ 2 + 212736 * u ^ 2 * d + 121152 * u ^ 2 * d ^ 2 + 19392 * u ^ 2 * d ^ 3 + 94256 * u ^ 3 + 131584 * u ^ 3 * d + 53904 * u ^ 3 * d ^ 2 + 5760 * u ^ 3 * d ^ 3 + 53888 * u ^ 4 + 51728 * u ^ 4 * d + 13440 * u ^ 4 * d ^ 2 + 720 * u ^ 4 * d ^ 3 + 19776 * u ^ 5 + 11904 * u ^ 5 * d + 1488 * u ^ 5 * d ^ 2 + 4128 * u ^ 6 + 1200 * u ^ 6 * d + 368 * u ^ 7
private def dmR1_6 (u d : ℤ) : ℤ := 20768 + 38720 * d + 16000 * d ^ 2 + 45344 * u + 70464 * u * d + 23744 * u * d ^ 2 + 45008 * u ^ 2 + 54592 * u ^ 2 * d + 13872 * u ^ 2 * d ^ 2 + 27328 * u ^ 3 + 23584 * u ^ 3 * d + 3968 * u ^ 3 * d ^ 2 + 10880 * u ^ 4 + 5888 * u ^ 4 * d + 496 * u ^ 4 * d ^ 2 + 2592 * u ^ 5 + 672 * u ^ 5 * d + 272 * u ^ 6
private def dmR1_7 (u d : ℤ) : ℤ := 8000 + 7040 * d + 13952 * u + 9984 * u * d + 10368 * u ^ 2 + 5568 * u ^ 2 * d + 4352 * u ^ 3 + 1536 * u ^ 3 * d + 1088 * u ^ 4 + 192 * u ^ 4 * d + 128 * u ^ 5
private def dmR1_8 (u _d : ℤ) : ℤ := 1312 + 1792 * u + 960 * u ^ 2 + 256 * u ^ 3 + 32 * u ^ 4
private def dmF1_0 (u d : ℤ) : ℤ := 9792 + 53184 * d + 122336 * d ^ 2 + 155136 * d ^ 3 + 118304 * d ^ 4 + 55488 * d ^ 5 + 15648 * d ^ 6 + 2432 * d ^ 7 + 160 * d ^ 8 + 40512 * u + 204832 * u * d + 435296 * u * d ^ 2 + 505152 * u * d ^ 3 + 348288 * u * d ^ 4 + 145440 * u * d ^ 5 + 35808 * u * d ^ 6 + 4736 * u * d ^ 7 + 256 * u * d ^ 8 + 73136 * u ^ 2 + 338176 * u ^ 2 * d + 649744 * u ^ 2 * d ^ 2 + 671344 * u ^ 2 * d ^ 3 + 403504 * u ^ 2 * d ^ 4 + 142496 * u ^ 2 * d ^ 5 + 28336 * u ^ 2 * d ^ 6 + 2800 * u ^ 2 * d ^ 7 + 96 * u ^ 2 * d ^ 8 + 79040 * u ^ 3 + 324688 * u ^ 3 * d + 545648 * u ^ 3 * d ^ 2 + 482256 * u ^ 3 * d ^ 3 + 239648 * u ^ 3 * d ^ 4 + 66160 * u ^ 3 * d ^ 5 + 9264 * u ^ 3 * d ^ 6 + 496 * u ^ 3 * d ^ 7 + 62188 * u ^ 4 + 216892 * u ^ 4 * d + 303230 * u ^ 4 * d ^ 2 + 216212 * u ^ 4 * d ^ 3 + 82386 * u ^ 4 * d ^ 4 + 15892 * u ^ 4 * d ^ 5 + 1282 * u ^ 4 * d ^ 6 + 28 * u ^ 4 * d ^ 7 + 2 * u ^ 4 * d ^ 8 + 42228 * u ^ 5 + 119930 * u ^ 5 * d + 132830 * u ^ 5 * d ^ 2 + 72256 * u ^ 5 * d ^ 3 + 19904 * u ^ 5 * d ^ 4 + 2618 * u ^ 5 * d ^ 5 + 174 * u ^ 5 * d ^ 6 + 12 * u ^ 5 * d ^ 7 + 25973 * u ^ 6 + 59826 * u ^ 6 * d + 52152 * u ^ 6 * d ^ 2 + 21664 * u ^ 6 * d ^ 3 + 4521 * u ^ 6 * d ^ 4 + 502 * u ^ 6 * d ^ 5 + 34 * u ^ 6 * d ^ 6 + 13166 * u ^ 7 + 24748 * u ^ 7 * d + 17052 * u ^ 7 * d ^ 2 + 5416 * u ^ 7 * d ^ 3 + 838 * u ^ 7 * d ^ 4 + 60 * u ^ 7 * d ^ 5 + 4947 * u ^ 8 + 7408 * u ^ 8 * d + 3854 * u ^ 8 * d ^ 2 + 844 * u ^ 8 * d ^ 3 + 71 * u ^ 8 * d ^ 4 + 1288 * u ^ 9 + 1442 * u ^ 9 * d + 502 * u ^ 9 * d ^ 2 + 56 * u ^ 9 * d ^ 3 + 219 * u ^ 10 + 162 * u ^ 10 * d + 28 * u ^ 10 * d ^ 2 + 22 * u ^ 11 + 8 * u ^ 11 * d + u ^ 12
private def dmF1_1 (u d : ℤ) : ℤ := 78528 + 376768 * d + 754112 * d ^ 2 + 816640 * d ^ 3 + 519168 * d ^ 4 + 196544 * d ^ 5 + 42688 * d ^ 6 + 4736 * d ^ 7 + 192 * d ^ 8 + 294304 * u + 1302080 * u * d + 2379712 * u * d ^ 2 + 2323392 * u * d ^ 3 + 1309408 * u * d ^ 4 + 429376 * u * d ^ 5 + 78080 * u * d ^ 6 + 6848 * u * d ^ 7 + 192 * u * d ^ 8 + 468288 * u ^ 2 + 1870048 * u ^ 2 * d + 3036896 * u ^ 2 * d ^ 2 + 2577408 * u ^ 2 * d ^ 3 + 1222336 * u ^ 2 * d ^ 4 + 320224 * u ^ 2 * d ^ 5 + 42272 * u ^ 2 * d ^ 6 + 2112 * u ^ 2 * d ^ 7 + 429136 * u ^ 3 + 1495424 * u ^ 3 * d + 2071696 * u ^ 3 * d ^ 2 + 1448832 * u ^ 3 * d ^ 3 + 534512 * u ^ 3 * d ^ 4 + 97664 * u ^ 3 * d ^ 5 + 6832 * u ^ 3 * d ^ 6 + 274572 * u ^ 4 + 790332 * u ^ 4 * d + 876124 * u ^ 4 * d ^ 2 + 465184 * u ^ 4 * d ^ 3 + 118164 * u ^ 4 * d ^ 4 + 11980 * u ^ 4 * d ^ 5 + 260 * u ^ 4 * d ^ 6 + 24 * u ^ 4 * d ^ 7 + 151122 * u ^ 5 + 340780 * u ^ 5 * d + 284064 * u ^ 5 * d ^ 2 + 106952 * u ^ 5 * d ^ 3 + 17986 * u ^ 5 * d ^ 4 + 1436 * u ^ 5 * d ^ 5 + 124 * u ^ 5 * d ^ 6 + 78542 * u ^ 6 + 139324 * u ^ 6 * d + 88508 * u ^ 6 * d ^ 2 + 25192 * u ^ 6 * d ^ 3 + 3590 * u ^ 6 * d ^ 4 + 300 * u ^ 6 * d ^ 5 + 34000 * u ^ 7 + 47944 * u ^ 7 * d + 23380 * u ^ 7 * d ^ 2 + 4920 * u ^ 7 * d ^ 3 + 444 * u ^ 7 * d ^ 4 + 10488 * u ^ 8 + 11188 * u ^ 8 * d + 3752 * u ^ 8 * d ^ 2 + 424 * u ^ 8 * d ^ 3 + 2082 * u ^ 9 + 1484 * u ^ 9 * d + 252 * u ^ 9 * d ^ 2 + 238 * u ^ 10 + 84 * u ^ 10 * d + 12 * u ^ 11
private def dmF1_2 (u d : ℤ) : ℤ := 277472 + 1155520 * d + 1966528 * d ^ 2 + 1761856 * d ^ 3 + 891616 * d ^ 4 + 253120 * d ^ 5 + 36992 * d ^ 6 + 2112 * d ^ 7 + 936864 * u + 3558400 * u * d + 5453440 * u * d ^ 2 + 4325888 * u * d ^ 3 + 1893472 * u * d ^ 4 + 449344 * u * d ^ 5 + 51968 * u * d ^ 6 + 2112 * u * d ^ 7 + 1302832 * u ^ 2 + 4392768 * u ^ 2 * d + 5845648 * u ^ 2 * d ^ 2 + 3896096 * u ^ 2 * d ^ 3 + 1358480 * u ^ 2 * d ^ 4 + 232416 * u ^ 2 * d ^ 5 + 15024 * u ^ 2 * d ^ 6 + 997952 * u ^ 3 + 2866192 * u ^ 3 * d + 3138128 * u ^ 3 * d ^ 2 + 1624240 * u ^ 3 * d ^ 3 + 393968 * u ^ 3 * d ^ 4 + 35520 * u ^ 3 * d ^ 5 + 504126 * u ^ 4 + 1150836 * u ^ 4 * d + 949208 * u ^ 4 * d ^ 2 + 334664 * u ^ 4 * d ^ 3 + 43934 * u ^ 4 * d ^ 4 + 996 * u ^ 4 * d ^ 5 + 124 * u ^ 4 * d ^ 6 + 215598 * u ^ 5 + 365564 * u ^ 5 * d + 210388 * u ^ 5 * d ^ 2 + 48008 * u ^ 5 * d ^ 3 + 4846 * u ^ 5 * d ^ 4 + 540 * u ^ 5 * d ^ 5 + 92362 * u ^ 6 + 119608 * u ^ 6 * d + 52200 * u ^ 6 * d ^ 2 + 10168 * u ^ 6 * d ^ 3 + 1086 * u ^ 6 * d ^ 4 + 33340 * u ^ 7 + 33296 * u ^ 7 * d + 10716 * u ^ 7 * d ^ 2 + 1296 * u ^ 7 * d ^ 3 + 7994 * u ^ 8 + 5476 * u ^ 8 * d + 936 * u ^ 8 * d ^ 2 + 1078 * u ^ 9 + 372 * u ^ 9 * d + 62 * u ^ 10
private def dmF1_3 (u d : ℤ) : ℤ := 565184 + 1995520 * d + 2796288 * d ^ 2 + 1978496 * d ^ 3 + 740928 * d ^ 4 + 138368 * d ^ 5 + 9984 * d ^ 6 + 1706304 * u + 5422208 * u * d + 6725184 * u * d ^ 2 + 4116096 * u * d ^ 3 + 1289856 * u * d ^ 4 + 191360 * u * d ^ 5 + 9984 * u * d ^ 6 + 2048096 * u ^ 2 + 5648864 * u ^ 2 * d + 5884512 * u ^ 2 * d ^ 2 + 2867360 * u ^ 2 * d ^ 3 + 646784 * u ^ 2 * d ^ 4 + 53376 * u ^ 2 * d ^ 5 + 1284896 * u ^ 3 + 2913536 * u ^ 3 * d + 2355488 * u ^ 3 * d ^ 2 + 797984 * u ^ 3 * d ^ 3 + 94752 * u ^ 3 * d ^ 4 + 492332 * u ^ 4 + 835368 * u ^ 4 * d + 455880 * u ^ 4 * d ^ 2 + 81904 * u ^ 4 * d ^ 3 + 2028 * u ^ 4 * d ^ 4 + 360 * u ^ 4 * d ^ 5 + 154548 * u ^ 5 + 180512 * u ^ 5 * d + 62632 * u ^ 5 * d ^ 2 + 8576 * u ^ 5 * d ^ 3 + 1284 * u ^ 5 * d ^ 4 + 53464 * u ^ 6 + 47696 * u ^ 6 * d + 14264 * u ^ 6 * d ^ 2 + 2064 * u ^ 6 * d ^ 3 + 15608 * u ^ 7 + 10240 * u ^ 7 * d + 1864 * u ^ 7 * d ^ 2 + 2620 * u ^ 8 + 904 * u ^ 8 * d + 180 * u ^ 9
private def dmF1_4 (u d : ℤ) : ℤ := 728480 + 2111040 * d + 2324192 * d ^ 2 + 1206912 * d ^ 3 + 293440 * d ^ 4 + 26496 * d ^ 5 + 1946368 * u + 4992416 * u * d + 4757152 * u * d ^ 2 + 2070272 * u * d ^ 3 + 401408 * u * d ^ 4 + 26496 * u * d ^ 5 + 1978832 * u ^ 2 + 4263040 * u ^ 2 * d + 3234672 * u ^ 2 * d ^ 2 + 1013488 * u ^ 2 * d ^ 3 + 109248 * u ^ 2 * d ^ 4 + 984928 * u ^ 3 + 1646368 * u ^ 3 * d + 868544 * u ^ 3 * d ^ 2 + 143280 * u ^ 3 * d ^ 3 + 268946 * u ^ 4 + 300896 * u ^ 4 * d + 82604 * u ^ 4 * d ^ 2 + 2352 * u ^ 4 * d ^ 3 + 642 * u ^ 4 * d ^ 4 + 57216 * u ^ 5 + 40136 * u ^ 5 * d + 8416 * u ^ 5 * d ^ 2 + 1800 * u ^ 5 * d ^ 3 + 16204 * u ^ 6 + 9904 * u ^ 6 * d + 2172 * u ^ 6 * d ^ 2 + 3616 * u ^ 7 + 1320 * u ^ 7 * d + 322 * u ^ 8
private def dmF1_5 (u d : ℤ) : ℤ := 612928 + 1390528 * d + 1117120 * d ^ 2 + 373120 * d ^ 3 + 43200 * d ^ 4 + 1429152 * u + 2807872 * u * d + 1893376 * u * d ^ 2 + 506048 * u * d ^ 3 + 43200 * u * d ^ 4 + 1194784 * u ^ 2 + 1870080 * u ^ 2 * d + 908640 * u ^ 2 * d ^ 2 + 135168 * u ^ 2 * d ^ 3 + 446768 * u ^ 3 + 486272 * u ^ 3 * d + 124464 * u ^ 3 * d ^ 2 + 77408 * u ^ 4 + 43024 * u ^ 4 * d + 1536 * u ^ 4 * d ^ 2 + 720 * u ^ 4 * d ^ 3 + 10144 * u ^ 5 + 4352 * u ^ 5 * d + 1488 * u ^ 5 * d ^ 2 + 2720 * u ^ 6 + 1200 * u ^ 6 * d + 368 * u ^ 7
private def dmF1_6 (u d : ℤ) : ℤ := 334112 + 550720 * d + 282496 * d ^ 2 + 44352 * d ^ 3 + 666912 * u + 923968 * u * d + 380416 * u * d ^ 2 + 44352 * u * d ^ 3 + 436176 * u ^ 2 + 435904 * u ^ 2 * d + 100080 * u ^ 2 * d ^ 2 + 110144 * u ^ 3 + 58016 * u ^ 3 * d + 9088 * u ^ 4 + 512 * u ^ 4 * d + 496 * u ^ 4 * d ^ 2 + 928 * u ^ 5 + 672 * u ^ 5 * d + 272 * u ^ 6
private def dmF1_7 (u d : ℤ) : ℤ := 112448 + 117632 * d + 28032 * d ^ 2 + 187008 * u + 157440 * u * d + 28032 * u * d ^ 2 + 86912 * u ^ 2 + 40896 * u ^ 2 * d + 11264 * u ^ 3 + 64 * u ^ 4 + 192 * u ^ 4 * d + 128 * u ^ 5
private def dmF1_8 (u d : ℤ) : ℤ := 20768 + 9984 * d + 27648 * u + 9984 * u * d + 7104 * u ^ 2 + 32 * u ^ 4
private def dmF1_9 (u _d : ℤ) : ℤ := 1536 + 1536 * u
private def dmF2_0 (u d : ℤ) : ℤ := 128 + 384 * d + 416 * d ^ 2 + 192 * d ^ 3 + 32 * d ^ 4 + 448 * u + 1184 * u * d + 1120 * u * d ^ 2 + 448 * u * d ^ 3 + 64 * u * d ^ 4 + 784 * u ^ 2 + 2720 * u ^ 2 * d + 4304 * u ^ 2 * d ^ 2 + 3808 * u ^ 2 * d ^ 3 + 1888 * u ^ 2 * d ^ 4 + 480 * u ^ 2 * d ^ 5 + 48 * u ^ 2 * d ^ 6 + 1184 * u ^ 3 + 5392 * u ^ 3 * d + 9472 * u ^ 3 * d ^ 2 + 7984 * u ^ 3 * d ^ 3 + 3376 * u ^ 3 * d ^ 4 + 672 * u ^ 3 * d ^ 5 + 48 * u ^ 3 * d ^ 6 + 1488 * u ^ 4 + 6184 * u ^ 4 * d + 8978 * u ^ 4 * d ^ 2 + 6012 * u ^ 4 * d ^ 3 + 2150 * u ^ 4 * d ^ 4 + 560 * u ^ 4 * d ^ 5 + 150 * u ^ 4 * d ^ 6 + 28 * u ^ 4 * d ^ 7 + 2 * u ^ 4 * d ^ 8 + 1092 * u ^ 5 + 3154 * u ^ 5 * d + 3066 * u ^ 5 * d ^ 2 + 1624 * u ^ 5 * d ^ 3 + 928 * u ^ 5 * d ^ 4 + 490 * u ^ 5 * d ^ 5 + 130 * u ^ 5 * d ^ 6 + 12 * u ^ 5 * d ^ 7 + 245 * u ^ 6 + 46 * u ^ 6 * d - 168 * u ^ 6 * d ^ 2 + 512 * u ^ 6 * d ^ 3 + 721 * u ^ 6 * d ^ 4 + 282 * u ^ 6 * d ^ 5 + 34 * u ^ 6 * d ^ 6 - 174 * u ^ 7 - 436 * u ^ 7 * d + 164 * u ^ 7 * d ^ 2 + 704 * u ^ 7 * d ^ 3 + 386 * u ^ 7 * d ^ 4 + 60 * u ^ 7 * d ^ 5 - 89 * u ^ 8 + 100 * u ^ 8 * d + 490 * u ^ 8 * d ^ 2 + 356 * u ^ 8 * d ^ 3 + 71 * u ^ 8 * d ^ 4 + 32 * u ^ 9 + 202 * u ^ 9 * d + 210 * u ^ 9 * d ^ 2 + 56 * u ^ 9 * d ^ 3 + 35 * u ^ 10 + 70 * u ^ 10 * d + 28 * u ^ 10 * d ^ 2 + 10 * u ^ 11 + 8 * u ^ 11 * d + u ^ 12
private def dmF2_1 (u d : ℤ) : ℤ := 896 + 2368 * d + 2240 * d ^ 2 + 896 * d ^ 3 + 128 * d ^ 4 + 2720 * u + 6208 * u * d + 4992 * u * d ^ 2 + 1664 * u * d ^ 3 + 192 * u * d ^ 4 + 4704 * u ^ 2 + 15264 * u ^ 2 * d + 21888 * u ^ 2 * d ^ 2 + 16736 * u ^ 2 * d ^ 3 + 6816 * u ^ 2 * d ^ 4 + 1344 * u ^ 2 * d ^ 5 + 96 * u ^ 2 * d ^ 6 + 7632 * u ^ 3 + 29856 * u ^ 3 * d + 43168 * u ^ 3 * d ^ 2 + 28864 * u ^ 3 * d ^ 3 + 9184 * u ^ 3 * d ^ 4 + 1248 * u ^ 3 * d ^ 5 + 48 * u ^ 3 * d ^ 6 + 8808 * u ^ 4 + 28756 * u ^ 4 * d + 32164 * u ^ 4 * d ^ 2 + 16256 * u ^ 4 * d ^ 3 + 4624 * u ^ 4 * d ^ 4 + 1172 * u ^ 4 * d ^ 5 + 260 * u ^ 4 * d ^ 6 + 24 * u ^ 4 * d ^ 7 + 4914 * u ^ 5 + 10100 * u ^ 5 * d + 6960 * u ^ 5 * d ^ 2 + 3768 * u ^ 5 * d ^ 3 + 2626 * u ^ 5 * d ^ 4 + 996 * u ^ 5 * d ^ 5 + 124 * u ^ 5 * d ^ 6 + 218 * u ^ 6 - 1316 * u ^ 6 * d + 12 * u ^ 6 * d ^ 2 + 2744 * u ^ 6 * d ^ 3 + 1786 * u ^ 6 * d ^ 4 + 300 * u ^ 6 * d ^ 5 - 832 * u ^ 7 - 536 * u ^ 7 * d + 2084 * u ^ 7 * d ^ 2 + 2008 * u ^ 7 * d ^ 3 + 444 * u ^ 7 * d ^ 4 - 36 * u ^ 8 + 1084 * u ^ 8 * d + 1440 * u ^ 8 * d ^ 2 + 424 * u ^ 8 * d ^ 3 + 242 * u ^ 9 + 580 * u ^ 9 * d + 252 * u ^ 9 * d ^ 2 + 98 * u ^ 10 + 84 * u ^ 10 * d + 12 * u ^ 11
private def dmF2_2 (u d : ℤ) : ℤ := 2720 + 6208 * d + 4992 * d ^ 2 + 1664 * d ^ 3 + 192 * d ^ 4 + 7008 * u + 13440 * u * d + 8832 * u * d ^ 2 + 2304 * u * d ^ 3 + 192 * u * d ^ 4 + 12592 * u ^ 2 + 37536 * u ^ 2 * d + 47040 * u ^ 2 * d ^ 2 + 29568 * u ^ 2 * d ^ 3 + 9216 * u ^ 2 * d ^ 4 + 1248 * u ^ 2 * d ^ 5 + 48 * u ^ 2 * d ^ 6 + 21536 * u ^ 3 + 69296 * u ^ 3 * d + 78768 * u ^ 3 * d ^ 2 + 39088 * u ^ 3 * d ^ 3 + 8304 * u ^ 3 * d ^ 4 + 576 * u ^ 3 * d ^ 5 + 21314 * u ^ 4 + 52532 * u ^ 4 * d + 42768 * u ^ 4 * d ^ 2 + 15512 * u ^ 4 * d ^ 3 + 3874 * u ^ 4 * d ^ 4 + 996 * u ^ 4 * d ^ 5 + 124 * u ^ 4 * d ^ 6 + 8066 * u ^ 5 + 10572 * u ^ 5 * d + 5580 * u ^ 5 * d ^ 2 + 5064 * u ^ 5 * d ^ 3 + 3042 * u ^ 5 * d ^ 4 + 540 * u ^ 5 * d ^ 5 - 1166 * u ^ 6 - 2376 * u ^ 6 * d + 3120 * u ^ 6 * d ^ 2 + 4360 * u ^ 6 * d ^ 3 + 1086 * u ^ 6 * d ^ 4 - 940 * u ^ 7 + 1744 * u ^ 7 * d + 3828 * u ^ 7 * d ^ 2 + 1296 * u ^ 7 * d ^ 3 + 558 * u ^ 8 + 1908 * u ^ 8 * d + 936 * u ^ 8 * d ^ 2 + 394 * u ^ 9 + 372 * u ^ 9 * d + 62 * u ^ 10
private def dmF2_3 (u d : ℤ) : ℤ := 4672 + 8960 * d + 5888 * d ^ 2 + 1536 * d ^ 3 + 128 * d ^ 4 + 9920 * u + 15360 * u * d + 7744 * u * d ^ 2 + 1408 * u * d ^ 3 + 64 * u * d ^ 4 + 19904 * u ^ 2 + 52704 * u ^ 2 * d + 54752 * u ^ 2 * d ^ 2 + 26272 * u ^ 2 * d ^ 3 + 5536 * u ^ 2 * d ^ 4 + 384 * u ^ 2 * d ^ 5 + 34176 * u ^ 3 + 85952 * u ^ 3 * d + 71808 * u ^ 3 * d ^ 2 + 23488 * u ^ 3 * d ^ 3 + 2496 * u ^ 3 * d ^ 4 + 26764 * u ^ 4 + 46792 * u ^ 4 * d + 25480 * u ^ 4 * d ^ 2 + 6896 * u ^ 4 * d ^ 3 + 2028 * u ^ 4 * d ^ 4 + 360 * u ^ 4 * d ^ 5 + 5492 * u ^ 5 + 3680 * u ^ 5 * d + 4040 * u ^ 5 * d ^ 2 + 4704 * u ^ 5 * d ^ 3 + 1284 * u ^ 5 * d ^ 4 - 1928 * u ^ 6 + 656 * u ^ 6 * d + 5112 * u ^ 6 * d ^ 2 + 2064 * u ^ 6 * d ^ 3 + 312 * u ^ 7 + 3168 * u ^ 7 * d + 1864 * u ^ 7 * d ^ 2 + 828 * u ^ 8 + 904 * u ^ 8 * d + 180 * u ^ 9
private def dmF2_4 (u d : ℤ) : ℤ := 4960 + 7680 * d + 3872 * d ^ 2 + 704 * d ^ 3 + 32 * d ^ 4 + 8320 * u + 9760 * u * d + 3360 * u * d ^ 2 + 320 * u * d ^ 3 + 20528 * u ^ 2 + 45696 * u ^ 2 * d + 36384 * u ^ 2 * d ^ 2 + 11744 * u ^ 2 * d ^ 3 + 1248 * u ^ 2 * d ^ 4 + 32640 * u ^ 3 + 59840 * u ^ 3 * d + 32640 * u ^ 3 * d ^ 2 + 5280 * u ^ 3 * d ^ 3 + 18178 * u ^ 4 + 20240 * u ^ 4 * d + 6940 * u ^ 4 * d ^ 2 + 2352 * u ^ 4 * d ^ 3 + 642 * u ^ 4 * d ^ 4 + 960 * u ^ 5 + 920 * u ^ 5 * d + 3840 * u ^ 5 * d ^ 2 + 1800 * u ^ 5 * d ^ 3 - 452 * u ^ 6 + 2864 * u ^ 6 * d + 2172 * u ^ 6 * d ^ 2 + 960 * u ^ 7 + 1320 * u ^ 7 * d + 322 * u ^ 8
private def dmF2_5 (u d : ℤ) : ℤ := 3328 + 3904 * d + 1344 * d ^ 2 + 128 * d ^ 3 + 4128 * u + 3264 * u * d + 576 * u * d ^ 2 + 14176 * u ^ 2 + 24384 * u ^ 2 * d + 13056 * u ^ 2 * d ^ 2 + 2112 * u ^ 2 * d ^ 3 + 18608 * u ^ 3 + 22080 * u ^ 3 * d + 5904 * u ^ 3 * d ^ 2 + 6208 * u ^ 4 + 3728 * u ^ 4 * d + 1536 * u ^ 4 * d ^ 2 + 720 * u ^ 4 * d ^ 3 - 192 * u ^ 5 + 1536 * u ^ 5 * d + 1488 * u ^ 5 * d ^ 2 + 608 * u ^ 6 + 1200 * u ^ 6 * d + 368 * u ^ 7
private def dmF2_6 (u d : ℤ) : ℤ := 1376 + 1088 * d + 192 * d ^ 2 + 1120 * u + 448 * u * d + 6352 * u ^ 2 + 7360 * u ^ 2 * d + 1968 * u ^ 2 * d ^ 2 + 5824 * u ^ 3 + 3360 * u ^ 3 * d + 832 * u ^ 4 + 512 * u ^ 4 * d + 496 * u ^ 4 * d ^ 2 + 224 * u ^ 5 + 672 * u ^ 5 * d + 272 * u ^ 6
private def dmF2_7 (u d : ℤ) : ℤ := 320 + 128 * d + 128 * u + 1664 * u ^ 2 + 960 * u ^ 2 * d + 768 * u ^ 3 + 64 * u ^ 4 + 192 * u ^ 4 * d + 128 * u ^ 5
private def dmF2_8 (u _d : ℤ) : ℤ := 32 + 192 * u ^ 2 + 32 * u ^ 4

private lemma dm_d12_eq (k u d : ℤ) :
    (d + k + 1) ^ 2 * (d + k + u + 3) ^ 2 = dmA_0 u d + k * dmA_1 u d + k ^ 2 * dmA_2 u d + k ^ 3 * dmA_3 u d + k ^ 4 * dmA_4 u d := by
  unfold dmA_0 dmA_1 dmA_2 dmA_3 dmA_4; ring

private lemma dm_d34_eq (k u d : ℤ) :
    (d + k + 2) ^ 2 * (d + k + u + 2) ^ 2 = dmB_0 u d + k * dmB_1 u d + k ^ 2 * dmB_2 u d + k ^ 3 * dmB_3 u d + k ^ 4 * dmB_4 u d := by
  unfold dmB_0 dmB_1 dmB_2 dmB_3 dmB_4; ring

private lemma dm_P_eq (k u d : ℤ) :
    dmP_raw k u d = dmP_0 u d + k * dmP_1 u d + k ^ 2 * dmP_2 u d + k ^ 3 * dmP_3 u d + k ^ 4 * dmP_4 u d + k ^ 5 * dmP_5 u d := by
  unfold dmP_raw dmP_0 dmP_1 dmP_2 dmP_3 dmP_4 dmP_5; ring

private lemma dm_R1_eq (k u d : ℤ) :
    dmR1_raw k u d = dmR1_0 u d + k * dmR1_1 u d + k ^ 2 * dmR1_2 u d + k ^ 3 * dmR1_3 u d + k ^ 4 * dmR1_4 u d + k ^ 5 * dmR1_5 u d + k ^ 6 * dmR1_6 u d + k ^ 7 * dmR1_7 u d + k ^ 8 * dmR1_8 u d := by
  unfold dmR1_raw dmR1_0 dmR1_1 dmR1_2 dmR1_3 dmR1_4 dmR1_5 dmR1_6 dmR1_7 dmR1_8; ring

private lemma dm_F2_eq (k u d : ℤ) :
    dmF2_raw k u d = dmF2_0 u d + k * dmF2_1 u d + k ^ 2 * dmF2_2 u d + k ^ 3 * dmF2_3 u d + k ^ 4 * dmF2_4 u d + k ^ 5 * dmF2_5 u d + k ^ 6 * dmF2_6 u d + k ^ 7 * dmF2_7 u d + k ^ 8 * dmF2_8 u d := by
  unfold dmF2_raw dmF2_0 dmF2_1 dmF2_2 dmF2_3 dmF2_4 dmF2_5 dmF2_6 dmF2_7 dmF2_8; ring

private lemma dm_F1_s0 (u d : ℤ) : dmP_0 u d * dmA_0 u d + dmR1_0 u d = dmF1_0 u d := by
  unfold dmA_0 dmF1_0 dmP_0 dmR1_0; ring
private lemma dm_F1_s1 (u d : ℤ) : dmP_0 u d * dmA_1 u d + dmP_1 u d * dmA_0 u d + dmR1_1 u d = dmF1_1 u d := by
  unfold dmA_0 dmA_1 dmF1_1 dmP_0 dmP_1 dmR1_1; ring
private lemma dm_F1_s2 (u d : ℤ) : dmP_0 u d * dmA_2 u d + dmP_1 u d * dmA_1 u d + dmP_2 u d * dmA_0 u d + dmR1_2 u d = dmF1_2 u d := by
  unfold dmA_0 dmA_1 dmA_2 dmF1_2 dmP_0 dmP_1 dmP_2 dmR1_2; ring
private lemma dm_F1_s3 (u d : ℤ) : dmP_0 u d * dmA_3 u d + dmP_1 u d * dmA_2 u d + dmP_2 u d * dmA_1 u d + dmP_3 u d * dmA_0 u d + dmR1_3 u d = dmF1_3 u d := by
  unfold dmA_0 dmA_1 dmA_2 dmA_3 dmF1_3 dmP_0 dmP_1 dmP_2 dmP_3 dmR1_3; ring
private lemma dm_F1_s4 (u d : ℤ) : dmP_0 u d * dmA_4 u d + dmP_1 u d * dmA_3 u d + dmP_2 u d * dmA_2 u d + dmP_3 u d * dmA_1 u d + dmP_4 u d * dmA_0 u d + dmR1_4 u d = dmF1_4 u d := by
  unfold dmA_0 dmA_1 dmA_2 dmA_3 dmA_4 dmF1_4 dmP_0 dmP_1 dmP_2 dmP_3 dmP_4 dmR1_4; ring
private lemma dm_F1_s5 (u d : ℤ) : dmP_1 u d * dmA_4 u d + dmP_2 u d * dmA_3 u d + dmP_3 u d * dmA_2 u d + dmP_4 u d * dmA_1 u d + dmP_5 u d * dmA_0 u d + dmR1_5 u d = dmF1_5 u d := by
  unfold dmA_0 dmA_1 dmA_2 dmA_3 dmA_4 dmF1_5 dmP_1 dmP_2 dmP_3 dmP_4 dmP_5 dmR1_5; ring
private lemma dm_F1_s6 (u d : ℤ) : dmP_2 u d * dmA_4 u d + dmP_3 u d * dmA_3 u d + dmP_4 u d * dmA_2 u d + dmP_5 u d * dmA_1 u d + dmR1_6 u d = dmF1_6 u d := by
  unfold dmA_1 dmA_2 dmA_3 dmA_4 dmF1_6 dmP_2 dmP_3 dmP_4 dmP_5 dmR1_6; ring
private lemma dm_F1_s7 (u d : ℤ) : dmP_3 u d * dmA_4 u d + dmP_4 u d * dmA_3 u d + dmP_5 u d * dmA_2 u d + dmR1_7 u d = dmF1_7 u d := by
  unfold dmA_2 dmA_3 dmA_4 dmF1_7 dmP_3 dmP_4 dmP_5 dmR1_7; ring
private lemma dm_F1_s8 (u d : ℤ) : dmP_4 u d * dmA_4 u d + dmP_5 u d * dmA_3 u d + dmR1_8 u d = dmF1_8 u d := by
  unfold dmA_3 dmA_4 dmF1_8 dmP_4 dmP_5 dmR1_8; ring
private lemma dm_F1_s9 (u d : ℤ) : dmP_5 u d * dmA_4 u d = dmF1_9 u d := by
  unfold dmA_4 dmF1_9 dmP_5; ring
private lemma dm_tot_s0 (u d : ℤ) : (dmF1_0 u d * dmB_0 u d) - (dmF2_0 u d * dmA_0 u d) = dMono_s0 u d := by
  unfold dMono_s0 dmA_0 dmB_0 dmF1_0 dmF2_0; ring
private lemma dm_tot_s1 (u d : ℤ) : (dmF1_0 u d * dmB_1 u d + dmF1_1 u d * dmB_0 u d) - (dmF2_0 u d * dmA_1 u d + dmF2_1 u d * dmA_0 u d) = dMono_s1 u d := by
  unfold dMono_s1 dmA_0 dmA_1 dmB_0 dmB_1 dmF1_0 dmF1_1 dmF2_0 dmF2_1; ring
private lemma dm_tot_s2 (u d : ℤ) : (dmF1_0 u d * dmB_2 u d + dmF1_1 u d * dmB_1 u d + dmF1_2 u d * dmB_0 u d) - (dmF2_0 u d * dmA_2 u d + dmF2_1 u d * dmA_1 u d + dmF2_2 u d * dmA_0 u d) = dMono_s2 u d := by
  unfold dMono_s2 dmA_0 dmA_1 dmA_2 dmB_0 dmB_1 dmB_2 dmF1_0 dmF1_1 dmF1_2 dmF2_0 dmF2_1 dmF2_2; ring
private lemma dm_tot_s3 (u d : ℤ) : (dmF1_0 u d * dmB_3 u d + dmF1_1 u d * dmB_2 u d + dmF1_2 u d * dmB_1 u d + dmF1_3 u d * dmB_0 u d) - (dmF2_0 u d * dmA_3 u d + dmF2_1 u d * dmA_2 u d + dmF2_2 u d * dmA_1 u d + dmF2_3 u d * dmA_0 u d) = dMono_s3 u d := by
  unfold dMono_s3 dmA_0 dmA_1 dmA_2 dmA_3 dmB_0 dmB_1 dmB_2 dmB_3 dmF1_0 dmF1_1 dmF1_2 dmF1_3 dmF2_0 dmF2_1 dmF2_2 dmF2_3; ring
private lemma dm_tot_s4 (u d : ℤ) : (dmF1_0 u d * dmB_4 u d + dmF1_1 u d * dmB_3 u d + dmF1_2 u d * dmB_2 u d + dmF1_3 u d * dmB_1 u d + dmF1_4 u d * dmB_0 u d) - (dmF2_0 u d * dmA_4 u d + dmF2_1 u d * dmA_3 u d + dmF2_2 u d * dmA_2 u d + dmF2_3 u d * dmA_1 u d + dmF2_4 u d * dmA_0 u d) = dMono_s4 u d := by
  unfold dMono_s4 dmA_0 dmA_1 dmA_2 dmA_3 dmA_4 dmB_0 dmB_1 dmB_2 dmB_3 dmB_4 dmF1_0 dmF1_1 dmF1_2 dmF1_3 dmF1_4 dmF2_0 dmF2_1 dmF2_2 dmF2_3 dmF2_4; ring
private lemma dm_tot_s5 (u d : ℤ) : (dmF1_1 u d * dmB_4 u d + dmF1_2 u d * dmB_3 u d + dmF1_3 u d * dmB_2 u d + dmF1_4 u d * dmB_1 u d + dmF1_5 u d * dmB_0 u d) - (dmF2_1 u d * dmA_4 u d + dmF2_2 u d * dmA_3 u d + dmF2_3 u d * dmA_2 u d + dmF2_4 u d * dmA_1 u d + dmF2_5 u d * dmA_0 u d) = dMono_s5 u d := by
  unfold dMono_s5 dmA_0 dmA_1 dmA_2 dmA_3 dmA_4 dmB_0 dmB_1 dmB_2 dmB_3 dmB_4 dmF1_1 dmF1_2 dmF1_3 dmF1_4 dmF1_5 dmF2_1 dmF2_2 dmF2_3 dmF2_4 dmF2_5; ring
private lemma dm_tot_s6 (u d : ℤ) : (dmF1_2 u d * dmB_4 u d + dmF1_3 u d * dmB_3 u d + dmF1_4 u d * dmB_2 u d + dmF1_5 u d * dmB_1 u d + dmF1_6 u d * dmB_0 u d) - (dmF2_2 u d * dmA_4 u d + dmF2_3 u d * dmA_3 u d + dmF2_4 u d * dmA_2 u d + dmF2_5 u d * dmA_1 u d + dmF2_6 u d * dmA_0 u d) = dMono_s6 u d := by
  unfold dMono_s6 dmA_0 dmA_1 dmA_2 dmA_3 dmA_4 dmB_0 dmB_1 dmB_2 dmB_3 dmB_4 dmF1_2 dmF1_3 dmF1_4 dmF1_5 dmF1_6 dmF2_2 dmF2_3 dmF2_4 dmF2_5 dmF2_6; ring
private lemma dm_tot_s7 (u d : ℤ) : (dmF1_3 u d * dmB_4 u d + dmF1_4 u d * dmB_3 u d + dmF1_5 u d * dmB_2 u d + dmF1_6 u d * dmB_1 u d + dmF1_7 u d * dmB_0 u d) - (dmF2_3 u d * dmA_4 u d + dmF2_4 u d * dmA_3 u d + dmF2_5 u d * dmA_2 u d + dmF2_6 u d * dmA_1 u d + dmF2_7 u d * dmA_0 u d) = dMono_s7 u d := by
  unfold dMono_s7 dmA_0 dmA_1 dmA_2 dmA_3 dmA_4 dmB_0 dmB_1 dmB_2 dmB_3 dmB_4 dmF1_3 dmF1_4 dmF1_5 dmF1_6 dmF1_7 dmF2_3 dmF2_4 dmF2_5 dmF2_6 dmF2_7; ring
private lemma dm_tot_s8 (u d : ℤ) : (dmF1_4 u d * dmB_4 u d + dmF1_5 u d * dmB_3 u d + dmF1_6 u d * dmB_2 u d + dmF1_7 u d * dmB_1 u d + dmF1_8 u d * dmB_0 u d) - (dmF2_4 u d * dmA_4 u d + dmF2_5 u d * dmA_3 u d + dmF2_6 u d * dmA_2 u d + dmF2_7 u d * dmA_1 u d + dmF2_8 u d * dmA_0 u d) = dMono_s8 u d := by
  unfold dMono_s8 dmA_0 dmA_1 dmA_2 dmA_3 dmA_4 dmB_0 dmB_1 dmB_2 dmB_3 dmB_4 dmF1_4 dmF1_5 dmF1_6 dmF1_7 dmF1_8 dmF2_4 dmF2_5 dmF2_6 dmF2_7 dmF2_8; ring
private lemma dm_tot_s9 (u d : ℤ) : (dmF1_5 u d * dmB_4 u d + dmF1_6 u d * dmB_3 u d + dmF1_7 u d * dmB_2 u d + dmF1_8 u d * dmB_1 u d + dmF1_9 u d * dmB_0 u d) - (dmF2_5 u d * dmA_4 u d + dmF2_6 u d * dmA_3 u d + dmF2_7 u d * dmA_2 u d + dmF2_8 u d * dmA_1 u d) = dMono_s9 u d := by
  unfold dMono_s9 dmA_1 dmA_2 dmA_3 dmA_4 dmB_0 dmB_1 dmB_2 dmB_3 dmB_4 dmF1_5 dmF1_6 dmF1_7 dmF1_8 dmF1_9 dmF2_5 dmF2_6 dmF2_7 dmF2_8; ring
private lemma dm_tot_s10 (u d : ℤ) : (dmF1_6 u d * dmB_4 u d + dmF1_7 u d * dmB_3 u d + dmF1_8 u d * dmB_2 u d + dmF1_9 u d * dmB_1 u d) - (dmF2_6 u d * dmA_4 u d + dmF2_7 u d * dmA_3 u d + dmF2_8 u d * dmA_2 u d) = dMono_s10 u d := by
  unfold dMono_s10 dmA_2 dmA_3 dmA_4 dmB_1 dmB_2 dmB_3 dmB_4 dmF1_6 dmF1_7 dmF1_8 dmF1_9 dmF2_6 dmF2_7 dmF2_8; ring
private lemma dm_tot_s11 (u d : ℤ) : (dmF1_7 u d * dmB_4 u d + dmF1_8 u d * dmB_3 u d + dmF1_9 u d * dmB_2 u d) - (dmF2_7 u d * dmA_4 u d + dmF2_8 u d * dmA_3 u d) = dMono_s11 u d := by
  unfold dMono_s11 dmA_3 dmA_4 dmB_2 dmB_3 dmB_4 dmF1_7 dmF1_8 dmF1_9 dmF2_7 dmF2_8; ring
private lemma dm_tot_s12 (u d : ℤ) : (dmF1_8 u d * dmB_4 u d + dmF1_9 u d * dmB_3 u d) - (dmF2_8 u d * dmA_4 u d) = dMono_s12 u d := by
  unfold dMono_s12 dmA_4 dmB_3 dmB_4 dmF1_8 dmF1_9 dmF2_8; ring
private lemma dm_tot_s13 (u d : ℤ) : (dmF1_9 u d * dmB_4 u d) - (0) = dMono_s13 u d := by
  unfold dMono_s13 dmB_4 dmF1_9; ring
private lemma dm_congr_F1 (k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℤ) (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) :
    a0 + k * a1 + k ^ 2 * a2 + k ^ 3 * a3 + k ^ 4 * a4 + k ^ 5 * a5 + k ^ 6 * a6 + k ^ 7 * a7 + k ^ 8 * a8 + k ^ 9 * a9 = b0 + k * b1 + k ^ 2 * b2 + k ^ 3 * b3 + k ^ 4 * b4 + k ^ 5 * b5 + k ^ 6 * b6 + k ^ 7 * b7 + k ^ 8 * b8 + k ^ 9 * b9 := by
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9; rfl
private lemma dm_congr_tot (k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : ℤ) (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11) (h12 : a12 = b12) (h13 : a13 = b13) :
    a0 + k * a1 + k ^ 2 * a2 + k ^ 3 * a3 + k ^ 4 * a4 + k ^ 5 * a5 + k ^ 6 * a6 + k ^ 7 * a7 + k ^ 8 * a8 + k ^ 9 * a9 + k ^ 10 * a10 + k ^ 11 * a11 + k ^ 12 * a12 + k ^ 13 * a13 = b0 + k * b1 + k ^ 2 * b2 + k ^ 3 * b3 + k ^ 4 * b4 + k ^ 5 * b5 + k ^ 6 * b6 + k ^ 7 * b7 + k ^ 8 * b8 + k ^ 9 * b9 + k ^ 10 * b10 + k ^ 11 * b11 + k ^ 12 * b12 + k ^ 13 * b13 := by
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9; subst h10; subst h11; subst h12; subst h13; rfl
private lemma dm_nonneg_tot (k s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 : ℤ) (hk : 0 ≤ k) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3) (h4 : 0 ≤ s4) (h5 : 0 ≤ s5) (h6 : 0 ≤ s6) (h7 : 0 ≤ s7) (h8 : 0 ≤ s8) (h9 : 0 ≤ s9) (h10 : 0 ≤ s10) (h11 : 0 ≤ s11) (h12 : 0 ≤ s12) (h13 : 0 ≤ s13) :
    0 ≤ s0 + k * s1 + k ^ 2 * s2 + k ^ 3 * s3 + k ^ 4 * s4 + k ^ 5 * s5 + k ^ 6 * s6 + k ^ 7 * s7 + k ^ 8 * s8 + k ^ 9 * s9 + k ^ 10 * s10 + k ^ 11 * s11 + k ^ 12 * s12 + k ^ 13 * s13 := by positivity

private lemma dm_conv_F1 (k p0 p1 p2 p3 p4 p5 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 r5 r6 r7 r8 : ℤ) :
    (p0 + k * p1 + k ^ 2 * p2 + k ^ 3 * p3 + k ^ 4 * p4 + k ^ 5 * p5) * (a0 + k * a1 + k ^ 2 * a2 + k ^ 3 * a3 + k ^ 4 * a4) + (r0 + k * r1 + k ^ 2 * r2 + k ^ 3 * r3 + k ^ 4 * r4 + k ^ 5 * r5 + k ^ 6 * r6 + k ^ 7 * r7 + k ^ 8 * r8) =
    (p0 * a0 + r0) + k * (p0 * a1 + p1 * a0 + r1) + k ^ 2 * (p0 * a2 + p1 * a1 + p2 * a0 + r2) + k ^ 3 * (p0 * a3 + p1 * a2 + p2 * a1 + p3 * a0 + r3) + k ^ 4 * (p0 * a4 + p1 * a3 + p2 * a2 + p3 * a1 + p4 * a0 + r4) + k ^ 5 * (p1 * a4 + p2 * a3 + p3 * a2 + p4 * a1 + p5 * a0 + r5) + k ^ 6 * (p2 * a4 + p3 * a3 + p4 * a2 + p5 * a1 + r6) + k ^ 7 * (p3 * a4 + p4 * a3 + p5 * a2 + r7) + k ^ 8 * (p4 * a4 + p5 * a3 + r8) + k ^ 9 * (p5 * a4) := by ring

private lemma dm_conv_tot (k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 g0 g1 g2 g3 g4 g5 g6 g7 g8 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℤ) :
    (f0 + k * f1 + k ^ 2 * f2 + k ^ 3 * f3 + k ^ 4 * f4 + k ^ 5 * f5 + k ^ 6 * f6 + k ^ 7 * f7 + k ^ 8 * f8 + k ^ 9 * f9) * (b0 + k * b1 + k ^ 2 * b2 + k ^ 3 * b3 + k ^ 4 * b4) - (g0 + k * g1 + k ^ 2 * g2 + k ^ 3 * g3 + k ^ 4 * g4 + k ^ 5 * g5 + k ^ 6 * g6 + k ^ 7 * g7 + k ^ 8 * g8) * (a0 + k * a1 + k ^ 2 * a2 + k ^ 3 * a3 + k ^ 4 * a4) =
    ((f0 * b0) - (g0 * a0)) + k * ((f0 * b1 + f1 * b0) - (g0 * a1 + g1 * a0)) + k ^ 2 * ((f0 * b2 + f1 * b1 + f2 * b0) - (g0 * a2 + g1 * a1 + g2 * a0)) + k ^ 3 * ((f0 * b3 + f1 * b2 + f2 * b1 + f3 * b0) - (g0 * a3 + g1 * a2 + g2 * a1 + g3 * a0)) + k ^ 4 * ((f0 * b4 + f1 * b3 + f2 * b2 + f3 * b1 + f4 * b0) - (g0 * a4 + g1 * a3 + g2 * a2 + g3 * a1 + g4 * a0)) + k ^ 5 * ((f1 * b4 + f2 * b3 + f3 * b2 + f4 * b1 + f5 * b0) - (g1 * a4 + g2 * a3 + g3 * a2 + g4 * a1 + g5 * a0)) + k ^ 6 * ((f2 * b4 + f3 * b3 + f4 * b2 + f5 * b1 + f6 * b0) - (g2 * a4 + g3 * a3 + g4 * a2 + g5 * a1 + g6 * a0)) + k ^ 7 * ((f3 * b4 + f4 * b3 + f5 * b2 + f6 * b1 + f7 * b0) - (g3 * a4 + g4 * a3 + g5 * a2 + g6 * a1 + g7 * a0)) + k ^ 8 * ((f4 * b4 + f5 * b3 + f6 * b2 + f7 * b1 + f8 * b0) - (g4 * a4 + g5 * a3 + g6 * a2 + g7 * a1 + g8 * a0)) + k ^ 9 * ((f5 * b4 + f6 * b3 + f7 * b2 + f8 * b1 + f9 * b0) - (g5 * a4 + g6 * a3 + g7 * a2 + g8 * a1)) + k ^ 10 * ((f6 * b4 + f7 * b3 + f8 * b2 + f9 * b1) - (g6 * a4 + g7 * a3 + g8 * a2)) + k ^ 11 * ((f7 * b4 + f8 * b3 + f9 * b2) - (g7 * a4 + g8 * a3)) + k ^ 12 * ((f8 * b4 + f9 * b3) - (g8 * a4)) + k ^ 13 * ((f9 * b4) - (0)) := by ring

private lemma dm_F1_eq (k u d : ℤ) :
    (dmP_0 u d + k * dmP_1 u d + k ^ 2 * dmP_2 u d + k ^ 3 * dmP_3 u d + k ^ 4 * dmP_4 u d + k ^ 5 * dmP_5 u d) * (dmA_0 u d + k * dmA_1 u d + k ^ 2 * dmA_2 u d + k ^ 3 * dmA_3 u d + k ^ 4 * dmA_4 u d) + (dmR1_0 u d + k * dmR1_1 u d + k ^ 2 * dmR1_2 u d + k ^ 3 * dmR1_3 u d + k ^ 4 * dmR1_4 u d + k ^ 5 * dmR1_5 u d + k ^ 6 * dmR1_6 u d + k ^ 7 * dmR1_7 u d + k ^ 8 * dmR1_8 u d) =
    dmF1_0 u d + k * dmF1_1 u d + k ^ 2 * dmF1_2 u d + k ^ 3 * dmF1_3 u d + k ^ 4 * dmF1_4 u d + k ^ 5 * dmF1_5 u d + k ^ 6 * dmF1_6 u d + k ^ 7 * dmF1_7 u d + k ^ 8 * dmF1_8 u d + k ^ 9 * dmF1_9 u d :=
  (dm_conv_F1 k (dmP_0 u d) (dmP_1 u d) (dmP_2 u d) (dmP_3 u d) (dmP_4 u d) (dmP_5 u d) (dmA_0 u d) (dmA_1 u d) (dmA_2 u d) (dmA_3 u d) (dmA_4 u d) (dmR1_0 u d) (dmR1_1 u d) (dmR1_2 u d) (dmR1_3 u d) (dmR1_4 u d) (dmR1_5 u d) (dmR1_6 u d) (dmR1_7 u d) (dmR1_8 u d)).trans (dm_congr_F1 k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dm_F1_s0 u d) (dm_F1_s1 u d) (dm_F1_s2 u d) (dm_F1_s3 u d) (dm_F1_s4 u d) (dm_F1_s5 u d) (dm_F1_s6 u d) (dm_F1_s7 u d) (dm_F1_s8 u d) (dm_F1_s9 u d))

private lemma dm_tot_eq (k u d : ℤ) :
    (dmF1_0 u d + k * dmF1_1 u d + k ^ 2 * dmF1_2 u d + k ^ 3 * dmF1_3 u d + k ^ 4 * dmF1_4 u d + k ^ 5 * dmF1_5 u d + k ^ 6 * dmF1_6 u d + k ^ 7 * dmF1_7 u d + k ^ 8 * dmF1_8 u d + k ^ 9 * dmF1_9 u d) * (dmB_0 u d + k * dmB_1 u d + k ^ 2 * dmB_2 u d + k ^ 3 * dmB_3 u d + k ^ 4 * dmB_4 u d) -
    (dmF2_0 u d + k * dmF2_1 u d + k ^ 2 * dmF2_2 u d + k ^ 3 * dmF2_3 u d + k ^ 4 * dmF2_4 u d + k ^ 5 * dmF2_5 u d + k ^ 6 * dmF2_6 u d + k ^ 7 * dmF2_7 u d + k ^ 8 * dmF2_8 u d) * (dmA_0 u d + k * dmA_1 u d + k ^ 2 * dmA_2 u d + k ^ 3 * dmA_3 u d + k ^ 4 * dmA_4 u d) =
    dMono_s0 u d + k * dMono_s1 u d + k ^ 2 * dMono_s2 u d + k ^ 3 * dMono_s3 u d + k ^ 4 * dMono_s4 u d + k ^ 5 * dMono_s5 u d + k ^ 6 * dMono_s6 u d + k ^ 7 * dMono_s7 u d + k ^ 8 * dMono_s8 u d + k ^ 9 * dMono_s9 u d + k ^ 10 * dMono_s10 u d + k ^ 11 * dMono_s11 u d + k ^ 12 * dMono_s12 u d + k ^ 13 * dMono_s13 u d :=
  (dm_conv_tot k (dmF1_0 u d) (dmF1_1 u d) (dmF1_2 u d) (dmF1_3 u d) (dmF1_4 u d) (dmF1_5 u d) (dmF1_6 u d) (dmF1_7 u d) (dmF1_8 u d) (dmF1_9 u d) (dmF2_0 u d) (dmF2_1 u d) (dmF2_2 u d) (dmF2_3 u d) (dmF2_4 u d) (dmF2_5 u d) (dmF2_6 u d) (dmF2_7 u d) (dmF2_8 u d) (dmA_0 u d) (dmA_1 u d) (dmA_2 u d) (dmA_3 u d) (dmA_4 u d) (dmB_0 u d) (dmB_1 u d) (dmB_2 u d) (dmB_3 u d) (dmB_4 u d)).trans (dm_congr_tot k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dm_tot_s0 u d) (dm_tot_s1 u d) (dm_tot_s2 u d) (dm_tot_s3 u d) (dm_tot_s4 u d) (dm_tot_s5 u d) (dm_tot_s6 u d) (dm_tot_s7 u d) (dm_tot_s8 u d) (dm_tot_s9 u d) (dm_tot_s10 u d) (dm_tot_s11 u d) (dm_tot_s12 u d) (dm_tot_s13 u d))

private lemma dm_step_eq (p p' a a' r r' f1 b b' g g' t : ℤ)
    (hp : p = p') (ha : a = a') (hr : r = r') (hf1 : p' * a' + r' = f1)
    (hb : b = b') (hg : g = g') (ht : f1 * b' - g' * a' = t) :
    (p * a + r) * b - g * a = t := by
  subst hp; subst ha; subst hr; subst hf1; subst hb; subst hg; exact ht

private lemma poly_D_mono_nonneg (k u d : ℤ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ dMonoLHS k u d := by
  have heq : dMonoLHS k u d = dMono_s0 u d + k * dMono_s1 u d + k ^ 2 * dMono_s2 u d + k ^ 3 * dMono_s3 u d + k ^ 4 * dMono_s4 u d + k ^ 5 * dMono_s5 u d + k ^ 6 * dMono_s6 u d + k ^ 7 * dMono_s7 u d + k ^ 8 * dMono_s8 u d + k ^ 9 * dMono_s9 u d + k ^ 10 * dMono_s10 u d + k ^ 11 * dMono_s11 u d + k ^ 12 * dMono_s12 u d + k ^ 13 * dMono_s13 u d :=
    dm_step_eq _ _ _ _ _ _ _ _ _ _ _ _
      (dm_P_eq k u d) (dm_d12_eq k u d) (dm_R1_eq k u d) (dm_F1_eq k u d)
      (dm_d34_eq k u d) (dm_F2_eq k u d) (dm_tot_eq k u d)
  rw [heq]
  exact dm_nonneg_tot k _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk (dMono_s0_nonneg u d hu hd) (dMono_s1_nonneg u d hu hd) (dMono_s2_nonneg u d hu hd) (dMono_s3_nonneg u d hu hd) (dMono_s4_nonneg u d hu hd) (dMono_s5_nonneg u d hu hd) (dMono_s6_nonneg u d hu hd) (dMono_s7_nonneg u d hu hd) (dMono_s8_nonneg u d hu hd) (dMono_s9_nonneg u d hu hd) (dMono_s10_nonneg u d hu hd) (dMono_s11_nonneg u d hu hd) (dMono_s12_nonneg u d hu hd) (dMono_s13_nonneg u d hu hd)

private def d2PosLHS (u d : ℤ) : ℤ :=
  let m := u + 6
  let n1 := d + m
  let n := n1 - 1
  let n2 := n1 + 1
  let w := fun x : ℤ => (2 * n1 * x - m * n) ^ 2
  let P := fun x : ℤ => n1 * m * (2 * n1 - m) * n2 ^ 2 * (2 * x - m) ^ 2 -
    2 * m * w x * (n1 - x) ^ 2 - 2 * (2 * n1 - m) * w (x - 1) * x ^ 2
  let dA := (n2 - m + 2) ^ 2
  let dB := (n2 - 2) ^ 2
  n1 * (P 2 + P (m - 2)) * dA * dB +
  (w 2) ^ 2 * (n1 - 2) ^ 2 * dB +
  (w (m - 2)) ^ 2 * (n1 - m + 2) ^ 2 * dA

private lemma poly_D2_pos (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 < d2PosLHS u d := by
  have h : d2PosLHS u d =
      57951936 + 109135296 * d + 87721920 * d ^ 2 + 39235008 * d ^ 3 + 10665280 * d ^ 4 + 1803072 * d ^ 5 + 185152 * d ^ 6 + 10560 * d ^ 7 + 256 * d ^ 8 + u * (139992192 + 256425696 * d + 200595168 * d ^ 2 + 87429344 * d ^ 3 + 23213792 * d ^ 4 + 3848608 * d ^ 5 + 390048 * d ^ 6 + 22176 * d ^ 7 + 544 * d ^ 8) + u ^ 2 * (136368144 + 237075264 * d + 174800832 * d ^ 2 + 71152880 * d ^ 3 + 17425968 * d ^ 4 + 2619232 * d ^ 5 + 234784 * d ^ 6 + 11376 * d ^ 7 + 224 * d ^ 8) + u ^ 3 * (73365792 + 118636592 * d + 80376624 * d ^ 2 + 29567576 * d ^ 3 + 6392792 * d ^ 4 + 819520 * d ^ 5 + 59328 * d ^ 6 + 2104 * d ^ 7 + 24 * d ^ 8) + u ^ 4 * (25661188 + 37579324 * d + 22669500 * d ^ 2 + 7245176 * d ^ 3 + 1311292 * d ^ 4 + 132460 * d ^ 5 + 6756 * d ^ 6 + 128 * d ^ 7) + u ^ 5 * (6950488 + 8820214 * d + 4513206 * d ^ 2 + 1182596 * d ^ 3 + 165628 * d ^ 4 + 11590 * d ^ 5 + 310 * d ^ 6) + u ^ 6 * (1754311 + 1837334 * d + 753990 * d ^ 2 + 151256 * d ^ 3 + 14887 * d ^ 4 + 602 * d ^ 5 + 4 * d ^ 6) + u ^ 7 * (416942 + 353284 * d + 112604 * d ^ 2 + 16456 * d ^ 3 + 1046 * d ^ 4 + 20 * d ^ 5) + u ^ 8 * (79655 + 53712 * d + 12812 * d ^ 2 + 1256 * d ^ 3 + 41 * d ^ 4) + u ^ 9 * (10700 + 5454 * d + 878 * d ^ 2 + 44 * d ^ 3) + u ^ 10 * (925 + 318 * d + 26 * d ^ 2) + u ^ 11 * (46 + 8 * d) + u ^ 12 := by
    unfold d2PosLHS; ring
  rw [h]
  positivity

private def p22InnerLHS (k u d : ℤ) : ℤ :=
  let m := 2 * k + u + 2
  let n1 := d + m
  let n := n1 - 1
  let n2 := n1 + 1
  let C := m * (2 * n1 - m) * n2 ^ 2
  let w := fun x : ℤ => (2 * n1 * x - m * n) ^ 2
  (C - w k) * (n - k + 1) ^ 2 - (C - w (m - 1 - k)) * (n1 - m + k + 1) * (n1 - m + k + 2)

private lemma poly_p22_inner_nonneg (k u d : ℤ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ p22InnerLHS k u d := by
  have h : p22InnerLHS k u d =
      64 + 120 * d + 68 * d ^ 2 + 12 * d ^ 3 + u * (224 + 412 * d + 254 * d ^ 2 + 64 * d ^ 3 + 6 * d ^ 4) + u ^ 2 * (272 + 436 * d + 236 * d ^ 2 + 52 * d ^ 3 + 4 * d ^ 4) + u ^ 3 * (152 + 194 * d + 78 * d ^ 2 + 10 * d ^ 3) + u ^ 4 * (40 + 36 * d + 8 * d ^ 2) + u ^ 5 * (4 + 2 * d) + k * (256 + 404 * d + 208 * d ^ 2 + 44 * d ^ 3 + 4 * d ^ 4 + u * (816 + 1238 * d + 628 * d ^ 2 + 126 * d ^ 3 + 8 * d ^ 4) + u ^ 2 * (832 + 1036 * d + 400 * d ^ 2 + 48 * d ^ 3) + u ^ 3 * (364 + 322 * d + 68 * d ^ 2) + u ^ 4 * (68 + 32 * d) + 4 * u ^ 5) + k ^ 2 * (400 + 492 * d + 188 * d ^ 2 + 24 * d ^ 3 + u * (1152 + 1328 * d + 464 * d ^ 2 + 48 * d ^ 3) + u ^ 2 * (932 + 788 * d + 156 * d ^ 2) + u ^ 3 * (284 + 128 * d) + 28 * u ^ 4) + k ^ 3 * (304 + 256 * d + 52 * d ^ 2 + u * (784 + 600 * d + 104 * d ^ 2) + u ^ 2 * (452 + 192 * d) + 72 * u ^ 3) + k ^ 4 * (112 + 48 * d + u * (256 + 96 * d) + 80 * u ^ 2) + k ^ 5 * (16 + 32 * u) := by
    unfold p22InnerLHS; ring
  rw [h]
  positivity

private def p21ScaledL (k u d : ℤ) : ℤ :=
  let m := 2 * k + u + 2
  let n1 := d + m
  let n := n1 - 1
  let n2 := n1 + 1
  let C := m * (2 * n1 - m) * n2 ^ 2
  let w := fun x : ℤ => (2 * n1 * x - m * n) ^ 2
  let l := m - 1 - k
  (m - k) ^ 2 * (n2 - m + k) ^ 2 * ((w l) ^ 2 + 2 * n1 * m * (C - w l) * (n1 - k) ^ 2)

private def p21ScaledR (k u d : ℤ) : ℤ :=
  let m := 2 * k + u + 2
  let n1 := d + m
  let n := n1 - 1
  let n2 := n1 + 1
  let C := m * (2 * n1 - m) * n2 ^ 2
  let w := fun x : ℤ => (2 * n1 * x - m * n) ^ 2
  (k + 1) ^ 2 * (n1 - k) ^ 2 * ((w k) ^ 2 + 2 * n1 * m * (C - w k) * (n2 - m + k) ^ 2)

private lemma poly_p21_inner_k0 (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ p21ScaledL 0 u (d + 1) - 3 * p21ScaledR 0 u (d + 1) := by
  have h : p21ScaledL 0 u (d + 1) - 3 * p21ScaledR 0 u (d + 1) =
      62464 + 196096 * d + 263680 * d ^ 2 + 198016 * d ^ 3 + 90624 * d ^ 4 + 25792 * d ^ 5 + 4432 * d ^ 6 + 416 * d ^ 7 + 16 * d ^ 8 + u * (370944 + 1118720 * d + 1446080 * d ^ 2 + 1044992 * d ^ 3 + 461152 * d ^ 4 + 127120 * d ^ 5 + 21360 * d ^ 6 + 2000 * d ^ 7 + 80 * d ^ 8) + u ^ 2 * (774656 + 2211520 * d + 2689744 * d ^ 2 + 1815840 * d ^ 3 + 742308 * d ^ 4 + 187672 * d ^ 5 + 28584 * d ^ 6 + 2392 * d ^ 7 + 84 * d ^ 8) + u ^ 3 * (846208 + 2267072 * d + 2559120 * d ^ 2 + 1582720 * d ^ 3 + 583380 * d ^ 4 + 130324 * d ^ 5 + 17068 * d ^ 6 + 1180 * d ^ 7 + 32 * d ^ 8) + u ^ 4 * (557360 + 1392016 * d + 1439164 * d ^ 2 + 798592 * d ^ 3 + 257381 * d ^ 4 + 48542 * d ^ 5 + 5089 * d ^ 6 + 256 * d ^ 7 + 4 * d ^ 8) + u ^ 5 * (234896 + 544688 * d + 508284 * d ^ 2 + 246568 * d ^ 3 + 66666 * d ^ 4 + 9922 * d ^ 5 + 736 * d ^ 6 + 20 * d ^ 7) + u ^ 6 * (64368 + 138808 * d + 114894 * d ^ 2 + 46996 * d ^ 3 + 10007 * d ^ 4 + 1044 * d ^ 5 + 41 * d ^ 6) + u ^ 7 * (11248 + 22900 * d + 16420 * d ^ 2 + 5348 * d ^ 3 + 800 * d ^ 4 + 44 * d ^ 5) + u ^ 8 * (1173 + 2366 * d + 1411 * d ^ 2 + 328 * d ^ 3 + 26 * d ^ 4) + u ^ 9 * (62 + 142 * d + 64 * d ^ 2 + 8 * d ^ 3) + u ^ 10 * (1 + 4 * d + d ^ 2) := by
    unfold p21ScaledL p21ScaledR; ring
  rw [h]; positivity

private lemma poly_p21_inner_k1 (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ p21ScaledL 1 u (d + 1) - p21ScaledR 1 u (d + 1) := by
  have h : p21ScaledL 1 u (d + 1) - p21ScaledR 1 u (d + 1) =
      24820992 + 51010560 * d + 45282240 * d ^ 2 + 22664448 * d ^ 3 + 6992064 * d ^ 4 + 1360896 * d ^ 5 + 163136 * d ^ 6 + 11008 * d ^ 7 + 320 * d ^ 8 + u * (70543872 + 138402432 * d + 116843904 * d ^ 2 + 55375488 * d ^ 3 + 16095072 * d ^ 4 + 2934592 * d ^ 5 + 327424 * d ^ 6 + 20416 * d ^ 7 + 544 * d ^ 8) + u ^ 2 * (82472256 + 152292096 * d + 120137040 * d ^ 2 + 52731648 * d ^ 3 + 14039428 * d ^ 4 + 2312496 * d ^ 5 + 228952 * d ^ 6 + 12368 * d ^ 7 + 276 * d ^ 8) + u ^ 3 * (53616384 + 92227680 * d + 67062096 * d ^ 2 + 26775968 * d ^ 3 + 6375564 * d ^ 4 + 918236 * d ^ 5 + 77036 * d ^ 6 + 3364 * d ^ 7 + 56 * d ^ 8) + u ^ 4 * (21721824 + 34492896 * d + 22808208 * d ^ 2 + 8123704 * d ^ 3 + 1681845 * d ^ 4 + 203126 * d ^ 5 + 13517 * d ^ 6 + 424 * d ^ 7 + 4 * d ^ 8) + u ^ 5 * (5759280 + 8375088 * d + 4960832 * d ^ 2 + 1538060 * d ^ 3 + 266322 * d ^ 4 + 25300 * d ^ 5 + 1186 * d ^ 6 + 20 * d ^ 7) + u ^ 6 * (1012764 + 1340920 * d + 698758 * d ^ 2 + 182252 * d ^ 3 + 24847 * d ^ 4 + 1654 * d ^ 5 + 41 * d ^ 6) + u ^ 7 * (116244 + 140128 * d + 62720 * d ^ 2 + 13036 * d ^ 3 + 1252 * d ^ 4 + 44 * d ^ 5) + u ^ 8 * (8261 + 9198 * d + 3403 * d ^ 2 + 508 * d ^ 3 + 26 * d ^ 4) + u ^ 9 * (322 + 348 * d + 98 * d ^ 2 + 8 * d ^ 3) + u ^ 10 * (5 + 6 * d + d ^ 2) := by
    unfold p21ScaledL p21ScaledR; ring
  rw [h]; positivity

private def p21K2_s0 (u d : ℤ) : ℤ :=
  1255292928 + 1965256704 * d + 1327168512 * d ^ 2 + 504495360 * d ^ 3 + 117962496 * d ^ 4 + 17358336 * d ^ 5 + 1568448 * d ^ 6 + 79488 * d ^ 7 + 1728 * d ^ 8 + u * (4001310720 + 6042608640 * d + 3932058240 * d ^ 2 + 1438665984 * d ^ 3 + 323434368 * d ^ 4 + 45717696 * d ^ 5 + 3965760 * d ^ 6 + 192960 * d ^ 7 + 4032 * d ^ 8) + u ^ 2 * (4113260544 + 5811132672 * d + 3510188160 * d ^ 2 + 1180705680 * d ^ 3 + 241062624 * d ^ 4 + 30461472 * d ^ 5 + 2313456 * d ^ 6 + 95760 * d ^ 7 + 1632 * d ^ 8) + u ^ 3 * (2165841024 + 2830021824 * d + 1563499272 * d ^ 2 + 474263784 * d ^ 3 + 85739904 * d ^ 4 + 9361584 * d ^ 5 + 593544 * d ^ 6 + 19464 * d ^ 7 + 240 * d ^ 8) + u ^ 4 * (682126464 + 817944768 * d + 408258120 * d ^ 2 + 109658280 * d ^ 3 + 17089368 * d ^ 4 + 1548480 * d ^ 5 + 76836 * d ^ 6 + 1776 * d ^ 7 + 12 * d ^ 8) + u ^ 5 * (136866432 + 149825856 * d + 66712584 * d ^ 2 + 15516600 * d ^ 3 + 2009196 * d ^ 4 + 141996 * d ^ 5 + 4908 * d ^ 6 + 60 * d ^ 7) + u ^ 6 * (17793600 + 17785536 * d + 6966708 * d ^ 2 + 1359984 * d ^ 3 + 138048 * d ^ 4 + 6792 * d ^ 5 + 123 * d ^ 6) + u ^ 7 * (1468992 + 1359696 * d + 460524 * d ^ 2 + 71700 * d ^ 3 + 5112 * d ^ 4 + 132 * d ^ 5) + u ^ 8 * (71868 + 64824 * d + 18432 * d ^ 2 + 2064 * d ^ 3 + 78 * d ^ 4) + u ^ 9 * (1752 + 1800 * d + 396 * d ^ 2 + 24 * d ^ 3) + u ^ 10 * (12 + 24 * d + 3 * d ^ 2)

private lemma p21K2_s0_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s0 u d := by
  unfold p21K2_s0; positivity

private def p21K2_s1 (u d : ℤ) : ℤ :=
  3992014848 + 5772558336 * d + 3576645888 * d ^ 2 + 1237534080 * d ^ 3 + 260868480 * d ^ 4 + 34199808 * d ^ 5 + 2712432 * d ^ 6 + 118368 * d ^ 7 + 2160 * d ^ 8 + u * (12356265984 + 17214688512 * d + 10265305152 * d ^ 2 + 3414597216 * d ^ 3 + 691253472 * d ^ 4 + 86955696 * d ^ 5 + 6614064 * d ^ 6 + 276816 * d ^ 7 + 4848 * d ^ 8) + u ^ 2 * (11863092736 + 15346388352 * d + 8417384384 * d ^ 2 + 2544856704 * d ^ 3 + 461101068 * d ^ 4 + 50865960 * d ^ 5 + 3298712 * d ^ 6 + 112968 * d ^ 7 + 1516 * d ^ 8) + u ^ 3 * (5744714048 + 6805655632 * d + 3372841408 * d ^ 2 + 905586336 * d ^ 3 + 142416276 * d ^ 4 + 13211148 * d ^ 5 + 687748 * d ^ 6 + 17540 * d ^ 7 + 152 * d ^ 8) + u ^ 4 * (1642887808 + 1764027888 * d + 777674932 * d ^ 2 + 181227376 * d ^ 3 + 23914367 * d ^ 4 + 1771318 * d ^ 5 + 67951 * d ^ 6 + 1096 * d ^ 7 + 4 * d ^ 8) + u ^ 5 * (295210240 + 284845552 * d + 109799140 * d ^ 2 + 21571328 * d ^ 3 + 2276922 * d ^ 4 + 124030 * d ^ 5 + 2986 * d ^ 6 + 20 * d ^ 7) + u ^ 6 * (33789344 + 29169488 * d + 9631322 * d ^ 2 + 1529716 * d ^ 3 + 119489 * d ^ 4 + 4094 * d ^ 5 + 41 * d ^ 6) + u ^ 7 * (2399776 + 1868356 * d + 514252 * d ^ 2 + 61580 * d ^ 3 + 3060 * d ^ 4 + 44 * d ^ 5) + u ^ 8 * (97471 + 71606 * d + 15693 * d ^ 2 + 1228 * d ^ 3 + 26 * d ^ 4) + u ^ 9 * (1838 + 1506 * d + 234 * d ^ 2 + 8 * d ^ 3) + u ^ 10 * (7 + 14 * d + d ^ 2)

private lemma p21K2_s1_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s1 u d := by
  unfold p21K2_s1; positivity

private def p21K2_s2 (u d : ℤ) : ℤ :=
  5803476992 + 7684856320 * d + 4323474496 * d ^ 2 + 1344308560 * d ^ 3 + 251364976 * d ^ 4 + 28745440 * d ^ 5 + 1944560 * d ^ 6 + 70128 * d ^ 7 + 1008 * d ^ 8 + u * (17422475008 + 22200860736 * d + 12006096296 * d ^ 2 + 3584528584 * d ^ 3 + 642948608 * d ^ 4 + 70477728 * d ^ 5 + 4568280 * d ^ 6 + 157880 * d ^ 7 + 2176 * d ^ 8) + u ^ 2 * (15506887296 + 18180341008 * d + 8940576152 * d ^ 2 + 2390875752 * d ^ 3 + 376471844 * d ^ 4 + 35235656 * d ^ 5 + 1872600 * d ^ 6 + 49744 * d ^ 7 + 468 * d ^ 8) + u ^ 3 * (6839246408 + 7253702088 * d + 3173595504 * d ^ 2 + 738593096 * d ^ 3 + 98197676 * d ^ 4 + 7426332 * d ^ 5 + 297460 * d ^ 6 + 5244 * d ^ 7 + 24 * d ^ 8) + u ^ 4 * (1754477096 + 1660141776 * d + 633043928 * d ^ 2 + 124385392 * d ^ 3 + 13334920 * d ^ 4 + 756378 * d ^ 5 + 19921 * d ^ 6 + 168 * d ^ 7) + u ^ 5 * (277974728 + 231519864 * d + 75079896 * d ^ 2 + 11953192 * d ^ 3 + 963266 * d ^ 4 + 35892 * d ^ 5 + 450 * d ^ 6) + u ^ 6 * (27445348 + 19884200 * d + 5308796 * d ^ 2 + 642356 * d ^ 3 + 34247 * d ^ 4 + 610 * d ^ 5) + u ^ 7 * (1630628 + 1023996 * d + 214388 * d ^ 2 + 17504 * d ^ 3 + 452 * d ^ 4) + u ^ 8 * (52780 + 29530 * d + 4419 * d ^ 2 + 180 * d ^ 3) + u ^ 9 * (718 + 416 * d + 34 * d ^ 2) + u ^ 10 * (1 + 2 * d)

private lemma p21K2_s2_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s2 u d := by
  unfold p21K2_s2; positivity

private def p21K2_s3 (u d : ℤ) : ℤ :=
  5100227072 + 6120965376 * d + 3087215920 * d ^ 2 + 848804208 * d ^ 3 + 137846752 * d ^ 4 + 13361312 * d ^ 5 + 739648 * d ^ 6 + 20656 * d ^ 7 + 208 * d ^ 8 + u * (14831137408 + 17107228400 * d + 8283656176 * d ^ 2 + 2184255872 * d ^ 3 + 339897680 * d ^ 4 + 31549984 * d ^ 5 + 1672288 * d ^ 6 + 44736 * d ^ 7 + 432 * d ^ 8) + u ^ 2 * (12126608288 + 12723094160 * d + 5520734620 * d ^ 2 + 1278818624 * d ^ 3 + 170075908 * d ^ 4 + 12960312 * d ^ 5 + 528976 * d ^ 6 + 9688 * d ^ 7 + 48 * d ^ 8) + u ^ 3 * (4812753584 + 4497419424 * d + 1701198044 * d ^ 2 + 333547324 * d ^ 3 + 35976856 * d ^ 4 + 2078536 * d ^ 5 + 56912 * d ^ 6 + 520 * d ^ 7) + u ^ 4 * (1090406308 + 890500952 * d + 285468212 * d ^ 2 + 45384264 * d ^ 3 + 3703858 * d ^ 4 + 142904 * d ^ 5 + 1936 * d ^ 6) + u ^ 5 * (149247964 + 104289780 * d + 27303576 * d ^ 2 + 3300472 * d ^ 3 + 180336 * d ^ 4 + 3442 * d ^ 5) + u ^ 6 * (12360840 + 7211936 * d + 1458616 * d ^ 2 + 119384 * d ^ 3 + 3252 * d ^ 4) + u ^ 7 * (589968 + 279880 * d + 39564 * d ^ 2 + 1648 * d ^ 3) + u ^ 8 * (14270 + 5392 * d + 412 * d ^ 2) + u ^ 9 * (124 + 38 * d)

private lemma p21K2_s3_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s3 u d := by
  unfold p21K2_s3; positivity

private def p21K2_s4 (u d : ℤ) : ℤ :=
  3017895744 + 3241177200 * d + 1442178544 * d ^ 2 + 343328288 * d ^ 3 + 47058816 * d ^ 4 + 3709376 * d ^ 5 + 157424 * d ^ 6 + 3024 * d ^ 7 + 16 * d ^ 8 + u * (8488513832 + 8750821832 * d + 3733432624 * d ^ 2 + 851361024 * d ^ 3 + 111694336 * d ^ 4 + 8423952 * d ^ 5 + 342136 * d ^ 6 + 6296 * d ^ 7 + 32 * d ^ 8) + u ^ 2 * (6303720536 + 5824935024 * d + 2184092516 * d ^ 2 + 425932960 * d ^ 3 + 45914988 * d ^ 4 + 2669608 * d ^ 5 + 74352 * d ^ 6 + 704 * d ^ 7) + u ^ 3 * (2216874544 + 1787655480 * d + 568238972 * d ^ 2 + 90078100 * d ^ 3 + 7386840 * d ^ 4 + 289664 * d ^ 5 + 4064 * d ^ 6) + u ^ 4 * (434642868 + 297782184 * d + 77020300 * d ^ 2 + 9284808 * d ^ 3 + 512479 * d ^ 4 + 10080 * d ^ 5) + u ^ 5 * (49976356 + 28119444 * d + 5569744 * d ^ 2 + 454148 * d ^ 3 + 12608 * d ^ 4) + u ^ 6 * (3333888 + 1467960 * d + 199794 * d ^ 2 + 8288 * d ^ 3) + u ^ 7 * (119880 + 38156 * d + 2728 * d ^ 2) + u ^ 8 * (1927 + 368 * d) + 8 * u ^ 9

private lemma p21K2_s4_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s4 u d := by
  unfold p21K2_s4; positivity

private def p21K2_s5 (u d : ℤ) : ℤ :=
  1266734352 + 1198112464 * d + 460565328 * d ^ 2 + 92263744 * d ^ 3 + 10241648 * d ^ 4 + 615104 * d ^ 5 + 17776 * d ^ 6 + 176 * d ^ 7 + u * (3440881024 + 3119758448 * d + 1148389504 * d ^ 2 + 220096288 * d ^ 3 + 23360448 * d ^ 4 + 1341392 * d ^ 5 + 37088 * d ^ 6 + 352 * d ^ 7) + u ^ 2 * (2287082768 + 1822925392 * d + 574094748 * d ^ 2 + 90460424 * d ^ 3 + 7407548 * d ^ 4 + 291984 * d ^ 5 + 4160 * d ^ 6) + u ^ 3 * (698437184 + 472411096 * d + 121112052 * d ^ 2 + 14547916 * d ^ 3 + 805928 * d ^ 4 + 16080 * d ^ 5) + u ^ 4 * (115233740 + 63569056 * d + 12433344 * d ^ 2 + 1009872 * d ^ 3 + 28260 * d ^ 4) + u ^ 5 * (10687588 + 4538324 * d + 604324 * d ^ 2 + 24916 * d ^ 3) + u ^ 6 * (538500 + 159000 * d + 10916 * d ^ 2) + u ^ 7 * (12972 + 2076 * d) + 104 * u ^ 8

private lemma p21K2_s5_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s5 u d := by
  unfold p21K2_s5; positivity

private def p21K2_s6 (u d : ℤ) : ℤ :=
  386759200 + 315501440 * d + 101837200 * d ^ 2 + 16474240 * d ^ 3 + 1387776 * d ^ 4 + 56416 * d ^ 5 + 832 * d ^ 6 + u * (1012796592 + 790886080 * d + 244120176 * d ^ 2 + 37735216 * d ^ 3 + 3036320 * d ^ 4 + 117936 * d ^ 5 + 1664 * d ^ 6) + u ^ 2 * (590963200 + 394926336 * d + 100261516 * d ^ 2 + 11963704 * d ^ 3 + 661284 * d ^ 4 + 13248 * d ^ 5) + u ^ 3 * (152422224 + 82999640 * d + 16085372 * d ^ 2 + 1301036 * d ^ 3 + 36504 * d ^ 4) + u ^ 4 * (20320508 + 8460248 * d + 1111972 * d ^ 2 + 45624 * d ^ 3) + u ^ 5 * (1425476 + 405972 * d + 27248 * d ^ 2) + u ^ 6 * (48232 + 7160 * d) + 584 * u ^ 7

private lemma p21K2_s6_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s6 u d := by
  unfold p21K2_s6; positivity

private def p21K2_s7 (u d : ℤ) : ℤ :=
  86549600 + 59188288 * d + 15395664 * d ^ 2 + 1884832 * d ^ 3 + 107056 * d ^ 4 + 2208 * d ^ 5 + u * (218072736 + 142547328 * d + 35407008 * d ^ 2 + 4136720 * d ^ 3 + 224208 * d ^ 4 + 4416 * d ^ 5) + u ^ 2 * (108748096 + 58483184 * d + 11218280 * d ^ 2 + 900840 * d ^ 3 + 25200 * d ^ 4) + u ^ 3 * (22751488 + 9348904 * d + 1217168 * d ^ 2 + 49704 * d ^ 3) + u ^ 4 * (2298304 + 641800 * d + 42504 * d ^ 2) + u ^ 5 * (108416 + 15528 * d) + 1848 * u ^ 6

private lemma p21K2_s7_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s7 u d := by
  unfold p21K2_s7; positivity

private def p21K2_s8 (u d : ℤ) : ℤ :=
  14089408 + 7752592 * d + 1523072 * d ^ 2 + 125392 * d ^ 3 + 3600 * d ^ 4 + u * (34083592 + 17897752 * d + 3352648 * d ^ 2 + 263064 * d ^ 3 + 7200 * d ^ 4) + u ^ 2 * (13966152 + 5665376 * d + 729720 * d ^ 2 + 29568 * d ^ 3) + u ^ 3 * (2222984 + 612600 * d + 40176 * d ^ 2) + u ^ 4 * (151288 + 21248 * d) + 3600 * u ^ 5

private lemma p21K2_s8_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s8 u d := by
  unfold p21K2_s8; positivity

private def p21K2_s9 (u d : ℤ) : ℤ :=
  1627216 + 675248 * d + 89040 * d ^ 2 + 3696 * d ^ 3 + u * (3770208 + 1490528 * d + 187104 * d ^ 2 + 7392 * d ^ 3) + u ^ 2 * (1192112 + 324176 * d + 21024 * d ^ 2) + u ^ 3 * (128384 + 17792 * d) + 4416 * u ^ 4

private lemma p21K2_s9_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s9 u d := by
  unfold p21K2_s9; positivity

private def p21K2_s10 (u d : ℤ) : ℤ :=
  126560 + 35200 * d + 2336 * d ^ 2 + u * (280096 + 74080 * d + 4672 * d ^ 2) + u ^ 2 * (60864 + 8320 * d) + 3328 * u ^ 3

private lemma p21K2_s10_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s10 u d := by
  unfold p21K2_s10; positivity

private def p21K2_s11 (u d : ℤ) : ℤ :=
  5952 + 832 * d + u * (12544 + 1664 * d) + 1408 * u ^ 2

private lemma p21K2_s11_nonneg (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p21K2_s11 u d := by
  unfold p21K2_s11; positivity

private def p21K2_s12 (u _d : ℤ) : ℤ :=
  128 + 256 * u

private lemma p21K2_s12_nonneg (u d : ℤ) (hu : 0 ≤ u) (_hd : 0 ≤ d) : 0 ≤ p21K2_s12 u d := by
  unfold p21K2_s12; positivity

private lemma poly_p21_inner_kge2 (k u d : ℤ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ (k + 3) * p21ScaledL (k + 2) u (d + 1) - (k + 4) * p21ScaledR (k + 2) u (d + 1) := by
  have heq : (k + 3) * p21ScaledL (k + 2) u (d + 1) - (k + 4) * p21ScaledR (k + 2) u (d + 1) =
      p21K2_s0 u d + k * p21K2_s1 u d + k ^ 2 * p21K2_s2 u d + k ^ 3 * p21K2_s3 u d + k ^ 4 * p21K2_s4 u d + k ^ 5 * p21K2_s5 u d + k ^ 6 * p21K2_s6 u d + k ^ 7 * p21K2_s7 u d + k ^ 8 * p21K2_s8 u d + k ^ 9 * p21K2_s9 u d + k ^ 10 * p21K2_s10 u d + k ^ 11 * p21K2_s11 u d + k ^ 12 * p21K2_s12 u d := by
    unfold p21ScaledL p21ScaledR p21K2_s0 p21K2_s1 p21K2_s2 p21K2_s3 p21K2_s4 p21K2_s5 p21K2_s6 p21K2_s7 p21K2_s8 p21K2_s9 p21K2_s10 p21K2_s11 p21K2_s12
    ring
  rw [heq]
  have h0 := p21K2_s0_nonneg u d hu hd
  have h1 := p21K2_s1_nonneg u d hu hd
  have h2 := p21K2_s2_nonneg u d hu hd
  have h3 := p21K2_s3_nonneg u d hu hd
  have h4 := p21K2_s4_nonneg u d hu hd
  have h5 := p21K2_s5_nonneg u d hu hd
  have h6 := p21K2_s6_nonneg u d hu hd
  have h7 := p21K2_s7_nonneg u d hu hd
  have h8 := p21K2_s8_nonneg u d hu hd
  have h9 := p21K2_s9_nonneg u d hu hd
  have h10 := p21K2_s10_nonneg u d hu hd
  have h11 := p21K2_s11_nonneg u d hu hd
  have h12 := p21K2_s12_nonneg u d hu hd
  positivity

private def p21BdryNm1LHS (x : ℤ) : ℤ :=
  let n := x + 14
  let n1 := n + 1
  let n2 := n + 2
  let m := n - 1
  let C := m * (2 * n1 - m) * n2 ^ 2
  let w := fun k : ℤ => (2 * n1 * k - m * n) ^ 2
  let f := fun k a b : ℤ => n1 * (w k) ^ 2 * a + 2 * n2 ^ 2 * m * (C - w k) * (n1 - k) ^ 2 * b
  f (n - 2) (9 * (n - 1) ^ 2 * n2 ^ 2) (n1 ^ 4 * (n - 1) ^ 2) -
  3 * (f 0 (n2 ^ 2 * n1 ^ 2) (9 * n1 ^ 2) + f m 36 (9 * n1 ^ 2))

private lemma poly_p21_bdry_nm1 (x : ℤ) (hx : 0 ≤ x) : 0 ≤ p21BdryNm1LHS x := by
  have h : p21BdryNm1LHS x = 15558339164958720 + 13398700962037248 * x + 5313019507507440 * x ^ 2 + 1284384231489696 * x ^ 3 + 211179044171460 * x ^ 4 + 24937176214548 * x ^ 5 + 2175640885842 * x ^ 6 + 141980566350 * x ^ 7 + 6929930034 * x ^ 8 + 249827790 * x ^ 9 + 6465030 * x ^ 10 + 113706 * x ^ 11 + 1218 * x ^ 12 + 6 * x ^ 13 := by
    unfold p21BdryNm1LHS; ring
  rw [h]; positivity

private def p21BdryNLHS (x : ℤ) : ℤ :=
  let n := x + 14
  let n1 := n + 1
  let n2 := n + 2
  let m := n
  let C := m * (2 * n1 - m) * n2 ^ 2
  let w := fun k : ℤ => (2 * n1 * k - m * n) ^ 2
  let f := fun k a b : ℤ => n1 * (w k) ^ 2 * a + 2 * n2 ^ 2 * m * (C - w k) * (n1 - k) ^ 2 * b
  f (n - 2) (9 * n ^ 2 * (n - 1) ^ 2 * n2 ^ 2 * n1 ^ 2) (n1 ^ 4 * n ^ 4 * (n - 1) ^ 2) -
  (f 1 (4 * n ^ 4 * n2 ^ 2 * n1 ^ 2) (36 * n1 ^ 4 * n ^ 2) +
   f (n - 1) (144 * n ^ 2 * n2 ^ 2) (36 * n1 ^ 4 * n ^ 2))

private lemma poly_p21_bdry_n (x : ℤ) (hx : 0 ≤ x) : 0 ≤ p21BdryNLHS x := by
  have h : p21BdryNLHS x = 715807880704834928640 + 811411989495793975296 * x + 431963451175089512448 * x ^ 2 + 143422976320107998720 * x ^ 3 + 33261031526181938688 * x ^ 4 + 5716893210956690560 * x ^ 5 + 754033937259625408 * x ^ 6 + 77942725112830464 * x ^ 7 + 6391379350463072 * x ^ 8 + 418062061893072 * x ^ 9 + 21808135597704 * x ^ 10 + 901864206624 * x ^ 11 + 29196135383 * x ^ 12 + 724111593 * x ^ 13 + 13281310 * x ^ 14 + 169666 * x ^ 15 + 1347 * x ^ 16 + 5 * x ^ 17 := by
    unfold p21BdryNLHS; ring
  rw [h]; positivity

private def p22BdryM7LHS (u d : ℤ) : ℤ :=
  let m := u + 7
  let n := d + m
  let n1 := n + 1
  let n2 := n + 2
  let C := m * (2 * n1 - m) * n2 ^ 2
  let w := fun k : ℤ => (2 * n1 * k - m * n) ^ 2
  let p1 := 4 * (C - w 1) * n ^ 2 * (n + 4 - m) ^ 2
  let q1 := 4 * (C - w (m - 2)) * (n + 3 - m) ^ 2 * (n + 4 - m) ^ 2
  let p2 := (C - w 2) * n ^ 2 * (n - 1) ^ 2 * (m - 2) ^ 2
  let q2 := (C - w (m - 3)) * n ^ 2 * (m - 2) ^ 2 * (n + 4 - m) ^ 2
  6 * (p2 * (n + 4 - m) - q2 * (n + 5 - m)) - 5 * (p1 - q1) * (n + 5 - m)

private lemma poly_p22_bdry_m7 (u d : ℤ) (hu : 0 ≤ u) (hd : 0 ≤ d) : 0 ≤ p22BdryM7LHS u d := by
  have h : p22BdryM7LHS u d = 1971820800 + 2226533040 * d + 1051926060 * d ^ 2 + 269081700 * d ^ 3 + 40176360 * d ^ 4 + 3495120 * d ^ 5 + 163740 * d ^ 6 + 3180 * d ^ 7 + u * (3990939840 + 4387686240 * d + 2019374140 * d ^ 2 + 504055100 * d ^ 3 + 73685600 * d ^ 4 + 6311640 * d ^ 5 + 293700 * d ^ 6 + 5740 * d ^ 7) + u ^ 2 * (3171093264 + 3303154692 * d + 1430358944 * d ^ 2 + 333190868 * d ^ 3 + 45008592 * d ^ 4 + 3518676 * d ^ 5 + 147040 * d ^ 6 + 2524 * d ^ 7) + u ^ 3 * (1370069552 + 1328577004 * d + 529070312 * d ^ 2 + 111629220 * d ^ 3 + 13392280 * d ^ 4 + 905180 * d ^ 5 + 31432 * d ^ 6 + 420 * d ^ 7) + u ^ 4 * (363369616 + 322858468 * d + 115645632 * d ^ 2 + 21424068 * d ^ 3 + 2181944 * d ^ 4 + 118892 * d ^ 5 + 3036 * d ^ 6 + 24 * d ^ 7) + u ^ 5 * (62130224 + 49717836 * d + 15603680 * d ^ 2 + 2437908 * d ^ 3 + 197432 * d ^ 4 + 7692 * d ^ 5 + 108 * d ^ 6) + u ^ 6 * (6898224 + 4869804 * d + 1292664 * d ^ 2 + 160284 * d ^ 3 + 9192 * d ^ 4 + 192 * d ^ 5) + u ^ 7 * (481680 + 292068 * d + 62160 * d ^ 2 + 5484 * d ^ 3 + 168 * d ^ 4) + u ^ 8 * (19248 + 9660 * d + 1500 * d ^ 2 + 72 * d ^ 3) + u ^ 9 * (336 + 132 * d + 12 * d ^ 2) := by
    unfold p22BdryM7LHS; ring
  rw [h]; positivity

private def p22BdryM6LHS (x : ℤ) : ℤ :=
  let n := x + 14
  let n1 := n + 1
  let n2 := n + 2
  let C := 6 * (2 * n1 - 6) * n2 ^ 2
  let w := fun k : ℤ => (2 * n1 * k - 6 * n) ^ 2
  let p1 := 4 * (C - w 1) * n ^ 2 * (n - 2) ^ 2
  let q1 := 4 * (C - w 4) * (n - 3) ^ 2 * (n - 2) ^ 2
  let p2 := 16 * (C - w 2) * n ^ 2 * (n - 1) ^ 2
  let q2 := 16 * (C - w 3) * n ^ 2 * (n - 2) ^ 2
  4 * (p2 * (2 * n - 5) - q2 * (2 * n - 4)) - 3 * (p1 - q1) * (2 * n - 4)

private lemma poly_p22_bdry_m6 (x : ℤ) (hx : 0 ≤ x) : 0 ≤ p22BdryM6LHS x := by
  have h : p22BdryM6LHS x = 75317133312 + 36011384832 * x + 7283663872 * x ^ 2 + 806023168 * x ^ 3 + 52543744 * x ^ 4 + 2008960 * x ^ 5 + 41440 * x ^ 6 + 352 * x ^ 7 := by
    unfold p22BdryM6LHS; ring
  rw [h]; positivity

private def p22BdryM8LHS (x : ℤ) : ℤ :=
  let n := x + 14
  let n1 := n + 1
  let n2 := n + 2
  let C := 8 * (2 * n1 - 8) * n2 ^ 2
  let w := fun k : ℤ => (2 * n1 * k - 8 * n) ^ 2
  let p2 := 36 * (C - w 2) * (n - 1) ^ 2 * (n - 3) ^ 2
  let q2 := 36 * (C - w 5) * (n - 4) ^ 2 * (n - 3) ^ 2
  let p3 := 100 * (C - w 3) * (n - 1) ^ 2 * (n - 2) ^ 2
  let q3 := 100 * (C - w 4) * (n - 1) ^ 2 * (n - 3) ^ 2
  15 * (p2 * (2 * n - 9) - q2 * (2 * n - 8)) - 2 * (p3 - q3) * (2 * n - 9)

private lemma poly_p22_bdry_m8 (x : ℤ) (hx : 0 ≤ x) : 0 ≤ p22BdryM8LHS x := by
  have h : p22BdryM8LHS x = 2560800313280 + 1525313302400 * x + 386778779680 * x ^ 2 + 54103483360 * x ^ 3 + 4507064320 * x ^ 4 + 223503040 * x ^ 5 + 6106400 * x ^ 6 + 70880 * x ^ 7 := by
    unfold p22BdryM8LHS; ring
  rw [h]; positivity

private lemma poly_mnp1_k0_lo (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * ((x + 15) ^ 2) * (3) * (1) * ((x + 14) ^ 2 + 1) -
        ((x + 14) + 1) ^ 2 * ((1) * ((x + 14) ^ 2 + 1) * (3) ^ 2 + (1) * (1) * ((x + 15) ^ 2) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * ((x + 15) ^ 2) * (3) * (1) * ((x + 14) ^ 2 + 1) -
      ((x + 14) + 1) ^ 2 * ((1) * ((x + 14) ^ 2 + 1) * (3) ^ 2 + (1) * (1) * ((x + 15) ^ 2) ^ 2) =
      22252050 + 8966340 * x + 1503618 * x ^ 2 + 134304 * x ^ 3 + 6738 * x ^ 4 + 180 * x ^ 5 + 2 * x ^ 6 := by ring
  rw [h]; positivity

private lemma poly_mnp1_k0_hi (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * (4 * (x + 15) ^ 2) * (11) * (1) * ((x + 14) ^ 2 + 1) -
        ((x + 14) + 1) ^ 2 * ((1) * ((x + 14) ^ 2 + 1) * (11) ^ 2 + (1) * (1) * (4 * (x + 15) ^ 2) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * (4 * (x + 15) ^ 2) * (11) * (1) * ((x + 14) ^ 2 + 1) -
      ((x + 14) + 1) ^ 2 * ((1) * ((x + 14) ^ 2 + 1) * (11) ^ 2 + (1) * (1) * (4 * (x + 15) ^ 2) ^ 2) =
      311663475 + 125565630 * x + 21054446 * x ^ 2 + 1880430 * x ^ 3 + 94335 * x ^ 4 + 2520 * x ^ 5 + 28 * x ^ 6 := by ring
  rw [h]; positivity

private lemma poly_mnp1_k1_lo (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * ((x + 14) ^ 2) * (4) * ((x + 14) ^ 2 + 1) * ((x + 15) ^ 2) -
        ((x + 14) + 1) ^ 2 * (((x + 14) ^ 2) * ((x + 15) ^ 2) * (4) ^ 2 + (3) * ((x + 14) ^ 2 + 1) * ((x + 14) ^ 2) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * ((x + 14) ^ 2) * (4) * ((x + 14) ^ 2 + 1) * ((x + 15) ^ 2) -
      ((x + 14) + 1) ^ 2 * (((x + 14) ^ 2) * ((x + 15) ^ 2) * (4) ^ 2 + (3) * ((x + 14) ^ 2 + 1) * ((x + 14) ^ 2) ^ 2) =
      3629077200 + 1901780160 * x + 433734392 * x ^ 2 + 56188312 * x ^ 3 + 4517909 * x ^ 4 + 230610 * x ^ 5 + 7286 * x ^ 6 + 130 * x ^ 7 + x ^ 8 := by ring
  rw [h]; positivity

private lemma poly_mnp1_k1_hi (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * (3 * (x + 14) ^ 2) * (11) * ((x + 14) ^ 2 + 1) * ((x + 15) ^ 2) -
        ((x + 14) + 1) ^ 2 * (((x + 14) ^ 2) * ((x + 15) ^ 2) * (11) ^ 2 + (3) * ((x + 14) ^ 2 + 1) * (3 * (x + 14) ^ 2) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * (3 * (x + 14) ^ 2) * (11) * ((x + 14) ^ 2 + 1) * ((x + 15) ^ 2) -
      ((x + 14) + 1) ^ 2 * (((x + 14) ^ 2) * ((x + 15) ^ 2) * (11) ^ 2 + (3) * ((x + 14) ^ 2 + 1) * (3 * (x + 14) ^ 2) ^ 2) =
      26217758700 + 13584351060 * x + 3058029867 * x ^ 2 + 390174984 * x ^ 3 + 30811988 * x ^ 4 + 1538852 * x ^ 5 + 47327 * x ^ 6 + 816 * x ^ 7 + 6 * x ^ 8 := by ring
  rw [h]; positivity

private lemma poly_mnp1_k2_lo (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * (7 * (x + 13) ^ 2) * (81) * ((x + 15) ^ 2) * ((x + 12) ^ 2 + 9) -
        ((x + 14) + 1) ^ 2 * (((x + 15) ^ 2 - 3) * ((x + 12) ^ 2 + 9) * (81) ^ 2 + (9) * ((x + 15) ^ 2) * (7 * (x + 13) ^ 2) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * (7 * (x + 13) ^ 2) * (81) * ((x + 15) ^ 2) * ((x + 12) ^ 2 + 9) -
      ((x + 14) + 1) ^ 2 * (((x + 15) ^ 2 - 3) * ((x + 12) ^ 2 + 9) * (81) ^ 2 + (9) * ((x + 15) ^ 2) * (7 * (x + 13) ^ 2) ^ 2) =
      156685300425 + 92976254190 * x + 24051713778 * x ^ 2 + 3541698378 * x ^ 3 + 324514071 * x ^ 4 + 18931500 * x ^ 5 + 686124 * x ^ 6 + 14112 * x ^ 7 + 126 * x ^ 8 := by ring
  rw [h]; positivity

private lemma poly_mnp1_k2_hi (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * (28 * (x + 13) ^ 2) * (297) * ((x + 15) ^ 2) * ((x + 12) ^ 2 + 9) -
        ((x + 14) + 1) ^ 2 * (((x + 15) ^ 2 - 3) * ((x + 12) ^ 2 + 9) * (297) ^ 2 + (9) * ((x + 15) ^ 2) * (28 * (x + 13) ^ 2) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * (28 * (x + 13) ^ 2) * (297) * ((x + 15) ^ 2) * ((x + 12) ^ 2 + 9) -
      ((x + 14) + 1) ^ 2 * (((x + 15) ^ 2 - 3) * ((x + 12) ^ 2 + 9) * (297) ^ 2 + (9) * ((x + 15) ^ 2) * (28 * (x + 13) ^ 2) ^ 2) =
      1509145510050 + 901403720190 * x + 234777385683 * x ^ 2 + 34804708506 * x ^ 3 + 3208824360 * x ^ 4 + 188178732 * x ^ 5 + 6846579 * x ^ 6 + 141120 * x ^ 7 + 1260 * x ^ 8 := by ring
  rw [h]; positivity

private lemma poly_mnp1_k3_lo (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * (19 * (x + 12) ^ 2) * (336) * ((x + 12) ^ 2 + 9) * ((x + 11) ^ 2 + 16) -
        ((x + 14) + 1) ^ 2 * (((x + 12) ^ 2) * ((x + 11) ^ 2 + 16) * (336) ^ 2 + (16) * ((x + 12) ^ 2 + 9) * (19 * (x + 12) ^ 2) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * (19 * (x + 12) ^ 2) * (336) * ((x + 12) ^ 2 + 9) * ((x + 11) ^ 2 + 16) -
      ((x + 14) + 1) ^ 2 * (((x + 12) ^ 2) * ((x + 11) ^ 2 + 16) * (336) ^ 2 + (16) * ((x + 12) ^ 2 + 9) * (19 * (x + 12) ^ 2) ^ 2) =
      308712923136 + 203033475072 * x + 58753437696 * x ^ 2 + 9742859136 * x ^ 3 + 1008630240 * x ^ 4 + 66448320 * x ^ 5 + 2707008 * x ^ 6 + 62016 * x ^ 7 + 608 * x ^ 8 := by ring
  rw [h]; positivity

private lemma poly_mnp1_k3_hi (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * (19 * (x + 12) ^ 2 * (2 * x + 24)) * (336 * (2 * x + 23)) * ((x + 12) ^ 2 + 9) * ((x + 11) ^ 2 + 16) -
        ((x + 14) + 1) ^ 2 * (((x + 12) ^ 2) * ((x + 11) ^ 2 + 16) * (336 * (2 * x + 23)) ^ 2 + (16) * ((x + 12) ^ 2 + 9) * (19 * (x + 12) ^ 2 * (2 * x + 24)) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * (19 * (x + 12) ^ 2 * (2 * x + 24)) * (336 * (2 * x + 23)) * ((x + 12) ^ 2 + 9) * ((x + 11) ^ 2 + 16) -
      ((x + 14) + 1) ^ 2 * (((x + 12) ^ 2) * ((x + 11) ^ 2 + 16) * (336 * (2 * x + 23)) ^ 2 + (16) * ((x + 12) ^ 2 + 9) * (19 * (x + 12) ^ 2 * (2 * x + 24)) ^ 2) =
      82980444598272 + 77456806668288 * x + 32247084254976 * x ^ 2 + 7871803540992 * x ^ 3 + 1246374039168 * x ^ 4 + 133640397600 * x ^ 5 + 9820335936 * x ^ 6 + 487963200 * x ^ 7 + 15676224 * x ^ 8 + 293664 * x ^ 9 + 2432 * x ^ 10 := by ring
  rw [h]; positivity

private lemma poly_mnp1_k4_lo (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * (17 * (x + 11) ^ 2) * (475) * ((x + 11) ^ 2 + 16) * ((x + 10) ^ 2 + 25) -
        ((x + 14) + 1) ^ 2 * (((x + 11) ^ 2) * ((x + 10) ^ 2 + 25) * (475) ^ 2 + (25) * ((x + 11) ^ 2 + 16) * (17 * (x + 11) ^ 2) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * (17 * (x + 11) ^ 2) * (475) * ((x + 11) ^ 2 + 16) * ((x + 10) ^ 2 + 25) -
      ((x + 14) + 1) ^ 2 * (((x + 11) ^ 2) * ((x + 10) ^ 2 + 25) * (475) ^ 2 + (25) * ((x + 11) ^ 2 + 16) * (17 * (x + 11) ^ 2) ^ 2) =
      254960461250 + 178550097000 * x + 54876849700 * x ^ 2 + 9693426000 * x ^ 3 + 1073950100 * x ^ 4 + 75983400 * x ^ 5 + 3326100 * x ^ 6 + 81600 * x ^ 7 + 850 * x ^ 8 := by ring
  rw [h]; positivity

private lemma poly_mnp1_k4_hi (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ ((x + 14) + 2) ^ 2 * (17 * (x + 11) ^ 2 * (2 * x + 22)) * (475 * (2 * x + 21)) * ((x + 11) ^ 2 + 16) * ((x + 10) ^ 2 + 25) -
        ((x + 14) + 1) ^ 2 * (((x + 11) ^ 2) * ((x + 10) ^ 2 + 25) * (475 * (2 * x + 21)) ^ 2 + (25) * ((x + 11) ^ 2 + 16) * (17 * (x + 11) ^ 2 * (2 * x + 22)) ^ 2) := by
  have h : ((x + 14) + 2) ^ 2 * (17 * (x + 11) ^ 2 * (2 * x + 22)) * (475 * (2 * x + 21)) * ((x + 11) ^ 2 + 16) * ((x + 10) ^ 2 + 25) -
      ((x + 14) + 1) ^ 2 * (((x + 11) ^ 2) * ((x + 10) ^ 2 + 25) * (475 * (2 * x + 21)) ^ 2 + (25) * ((x + 11) ^ 2 + 16) * (17 * (x + 11) ^ 2 * (2 * x + 22)) ^ 2) =
      62180627004375 + 59922576389500 * x + 26105082034875 * x ^ 2 + 6741655919550 * x ^ 3 + 1138675538675 * x ^ 4 + 130984590650 * x ^ 5 + 10359584125 * x ^ 6 + 554549250 * x ^ 7 + 19168550 * x ^ 8 + 385050 * x ^ 9 + 3400 * x ^ 10 := by ring
  rw [h]; positivity

private lemma poly_mnp1_kge5_lo (kp u : ℤ) (hkp : 0 ≤ kp) (hu : 0 ≤ u) :
    0 ≤ ((2 * (kp + 5) + u) + 2) ^ 2 * ((kp + u + 6) ^ 2 * (2 * kp + 11)) * ((kp + 6) ^ 2 * (2 * kp + 12)) * ((kp + u + 6) ^ 2 + (kp + 5) ^ 2) * ((kp + u + 5) ^ 2 + (kp + 6) ^ 2) -
        ((2 * (kp + 5) + u) + 1) ^ 2 * (((kp + u + 6) ^ 2) * ((kp + u + 5) ^ 2 + (kp + 6) ^ 2) * ((kp + 6) ^ 2 * (2 * kp + 12)) ^ 2 + ((kp + 6) ^ 2) * ((kp + u + 6) ^ 2 + (kp + 5) ^ 2) * ((kp + u + 6) ^ 2 * (2 * kp + 11)) ^ 2) := by
  have h : ((2 * (kp + 5) + u) + 2) ^ 2 * ((kp + u + 6) ^ 2 * (2 * kp + 11)) * ((kp + 6) ^ 2 * (2 * kp + 12)) * ((kp + u + 6) ^ 2 + (kp + 5) ^ 2) * ((kp + u + 5) ^ 2 + (kp + 6) ^ 2) -
      ((2 * (kp + 5) + u) + 1) ^ 2 * (((kp + u + 6) ^ 2) * ((kp + u + 5) ^ 2 + (kp + 6) ^ 2) * ((kp + 6) ^ 2 * (2 * kp + 12)) ^ 2 + ((kp + 6) ^ 2) * ((kp + u + 6) ^ 2 + (kp + 5) ^ 2) * ((kp + u + 6) ^ 2 * (2 * kp + 11)) ^ 2) =
      406980288 + 1664188416 * u + 994931424 * u ^ 2 + 281262240 * u ^ 3 + 50166396 * u ^ 4 + 6257592 * u ^ 5 + 512712 * u ^ 6 + 22968 * u ^ 7 + 396 * u ^ 8 + kp * (690368832 + 2811464640 * u + 1533943008 * u ^ 2 + 388668240 * u ^ 3 + 60882612 * u ^ 4 + 6500112 * u ^ 5 + 442128 * u ^ 6 + 15792 * u ^ 7 + 204 * u ^ 8) + kp ^ 2 * (526960080 + 2137979232 * u + 1051459056 * u ^ 2 + 235019160 * u ^ 3 + 31665023 * u ^ 4 + 2812790 * u ^ 5 + 152458 * u ^ 6 + 4070 * u ^ 7 + 35 * u ^ 8) + kp ^ 3 * (238343040 + 963753408 * u + 420574752 * u ^ 2 + 81220700 * u ^ 3 + 9149056 * u ^ 4 + 649034 * u ^ 5 + 26278 * u ^ 6 + 466 * u ^ 7 + 2 * u ^ 8) + kp ^ 4 * (70739892 + 285193968 * u + 108183342 * u ^ 2 + 17546320 * u ^ 3 + 1586010 * u ^ 4 + 84224 * u ^ 5 + 2264 * u ^ 6 + 20 * u ^ 7) + kp ^ 5 * (14395716 + 57890588 * u + 18558330 * u ^ 2 + 2426384 * u ^ 3 + 164956 * u ^ 4 + 5828 * u ^ 5 + 78 * u ^ 6) + kp ^ 6 * (2034227 + 8163390 * u + 2123142 * u ^ 2 + 209742 * u ^ 3 + 9531 * u ^ 4 + 168 * u ^ 5) + kp ^ 7 * (197090 + 789662 * u + 156202 * u ^ 2 + 10362 * u ^ 3 + 236 * u ^ 4) + kp ^ 8 * (12530 + 50148 * u + 6706 * u ^ 2 + 224 * u ^ 3) + kp ^ 9 * (472 + 1888 * u + 128 * u ^ 2) + kp ^ 10 * (8 + 32 * u) := by ring
  rw [h]; positivity

private lemma poly_mnp1_kge5_hi (kp u : ℤ) (hkp : 0 ≤ kp) (hu : 0 ≤ u) :
    0 ≤ ((2 * (kp + 5) + u) + 2) ^ 2 * ((kp + u + 6) ^ 2 * (2 * kp + 12) * (2 * kp + 2 * u + 12)) * ((kp + 6) ^ 2 * (2 * kp + 13) * (2 * kp + 2 * u + 11)) * ((kp + u + 6) ^ 2 + (kp + 5) ^ 2) * ((kp + u + 5) ^ 2 + (kp + 6) ^ 2) -
        ((2 * (kp + 5) + u) + 1) ^ 2 * (((kp + u + 6) ^ 2) * ((kp + u + 5) ^ 2 + (kp + 6) ^ 2) * ((kp + 6) ^ 2 * (2 * kp + 13) * (2 * kp + 2 * u + 11)) ^ 2 + ((kp + 6) ^ 2) * ((kp + u + 6) ^ 2 + (kp + 5) ^ 2) * ((kp + u + 6) ^ 2 * (2 * kp + 12) * (2 * kp + 2 * u + 12)) ^ 2) := by
  have h : ((2 * (kp + 5) + u) + 2) ^ 2 * ((kp + u + 6) ^ 2 * (2 * kp + 12) * (2 * kp + 2 * u + 12)) * ((kp + 6) ^ 2 * (2 * kp + 13) * (2 * kp + 2 * u + 11)) * ((kp + u + 6) ^ 2 + (kp + 5) ^ 2) * ((kp + u + 5) ^ 2 + (kp + 6) ^ 2) -
      ((2 * (kp + 5) + u) + 1) ^ 2 * (((kp + u + 6) ^ 2) * ((kp + u + 5) ^ 2 + (kp + 6) ^ 2) * ((kp + 6) ^ 2 * (2 * kp + 13) * (2 * kp + 2 * u + 11)) ^ 2 + ((kp + 6) ^ 2) * ((kp + u + 6) ^ 2 + (kp + 5) ^ 2) * ((kp + u + 6) ^ 2 * (2 * kp + 12) * (2 * kp + 2 * u + 12)) ^ 2) =
      116865955008 + 103575557952 * u + 49332917808 * u ^ 2 + 18281557440 * u ^ 3 + 5925428640 * u ^ 4 + 1568299104 * u ^ 5 + 298372464 * u ^ 6 + 37034496 * u ^ 7 + 2763072 * u ^ 8 + 109728 * u ^ 9 + 1728 * u ^ 10 + kp * (237302540352 + 192068275680 * u + 86092685568 * u ^ 2 + 30649616352 * u ^ 3 + 9295142688 * u ^ 4 + 2201834448 * u ^ 5 + 363350880 * u ^ 6 + 38205216 * u ^ 7 + 2349216 * u ^ 8 + 73872 * u ^ 9 + 864 * u ^ 10) + kp ^ 2 * (220835005776 + 161866797984 * u + 68095396872 * u ^ 2 + 23165786592 * u ^ 3 + 6484478976 * u ^ 4 + 1351735704 * u ^ 5 + 189534024 * u ^ 6 + 16416432 * u ^ 7 + 798768 * u ^ 8 + 18648 * u ^ 9 + 144 * u ^ 10) + kp ^ 3 * (124542052416 + 81833701392 * u + 32215150776 * u ^ 2 + 10396027920 * u ^ 3 + 2640319200 * u ^ 4 + 473961116 * u ^ 5 + 54897784 * u ^ 6 + 3760872 * u ^ 7 + 135768 * u ^ 8 + 2092 * u ^ 9 + 8 * u ^ 10) + kp ^ 4 * (47405770452 + 27575975172 * u + 10125894467 * u ^ 2 + 3067897580 * u ^ 3 + 691478082 * u ^ 4 + 103815772 * u ^ 5 + 9535887 * u ^ 6 + 484484 * u ^ 7 + 11536 * u ^ 8 + 88 * u ^ 9) + kp ^ 5 * (12830511636 + 6503356150 * u + 2219701054 * u ^ 2 + 622126854 * u ^ 3 + 120785934 * u ^ 4 + 14546576 * u ^ 5 + 993376 * u ^ 6 + 33276 * u ^ 7 + 392 * u ^ 8) + kp ^ 6 * (2531864411 + 1095268040 * u + 346152796 * u ^ 2 + 87802960 * u ^ 3 + 14071869 * u ^ 4 + 1273332 * u ^ 5 + 57464 * u ^ 6 + 952 * u ^ 7) + kp ^ 7 * (367026150 + 131726674 * u + 38386938 * u ^ 2 + 8516574 * u ^ 3 + 1054320 * u ^ 4 + 63664 * u ^ 5 + 1424 * u ^ 6) + kp ^ 8 * (38790986 + 11087092 * u + 2965330 * u ^ 2 + 543368 * u ^ 3 + 46096 * u ^ 4 + 1392 * u ^ 5) + kp ^ 9 * (2915072 + 621952 * u + 151888 * u ^ 2 + 20592 * u ^ 3 + 896 * u ^ 4) + kp ^ 10 * (147848 + 20928 * u + 4640 * u ^ 2 + 352 * u ^ 3) + kp ^ 11 * (4544 + 320 * u + 64 * u ^ 2) + 64 * kp ^ 12 := by ring
  rw [h]; positivity

private def directM4Qa (x : ℤ) : ℤ := -(381457185660672400097280) - 495418347065107107274752 * x - 303882077892363933392640 * x ^ 2 - 116973934050380725032960 * x ^ 3 - 31665587498029557095312 * x ^ 4 - 6401844073041392839080 * x ^ 5 - 1001749414287542041900 * x ^ 6 - 124055562313777658758 * x ^ 7 - 12325769915918864660 * x ^ 8 - 989911596027706938 * x ^ 9 - 64417142580096228 * x ^ 10 - 3388489696549106 * x ^ 11 - 143015026124074 * x ^ 12 - 4777548884906 * x ^ 13 - 123544725070 * x ^ 14 - 2386356192 * x ^ 15 - 32422522 * x ^ 16 - 276508 * x ^ 17 - 1114 * x ^ 18
private def directM4Qb (x : ℤ) : ℤ := 956017086709263161425920 + 1218991081808295605956608 * x + 733910970555235986412032 * x ^ 2 + 277264575441287599746816 * x ^ 3 + 73668039807838742756832 * x ^ 4 + 14620782922362846195376 * x ^ 5 + 2246781777573583745816 * x ^ 6 + 273399050996186161116 * x ^ 7 + 26711739194944072524 * x ^ 8 + 2111593537742135262 * x ^ 9 + 135410684972323164 * x ^ 10 + 7029137582161408 * x ^ 11 + 293240409906464 * x ^ 12 + 9700372604004 * x ^ 13 + 248904136056 * x ^ 14 + 4781159508 * x ^ 15 + 64754964 * x ^ 16 + 551902 * x ^ 17 + 2228 * x ^ 18
private def directM4Qc (x : ℤ) : ℤ := 1263916155415021676789760 + 1626233883590777768423424 * x + 988033955027328678825216 * x ^ 2 + 376679647335008484396288 * x ^ 3 + 100993584990755216231856 * x ^ 4 + 20225127655184977292664 * x ^ 5 + 3135703442268262097556 * x ^ 6 + 384899560683037915818 * x ^ 7 + 37924884505096485576 * x ^ 8 + 3022520997424958436 * x ^ 9 + 195335727285359904 * x ^ 10 + 10214083720193298 * x ^ 11 + 428996651463834 * x ^ 12 + 14278437779190 * x ^ 13 + 368368699350 * x ^ 14 + 7108982700 * x ^ 15 + 96651606 * x ^ 16 + 826182 * x ^ 17 + 3342 * x ^ 18

private lemma poly_direct_m4_concave (x : ℤ) (hx : 0 ≤ x) : 0 ≤ -directM4Qa x := by
  have h : -directM4Qa x = 381457185660672400097280 + 495418347065107107274752 * x + 303882077892363933392640 * x ^ 2 + 116973934050380725032960 * x ^ 3 + 31665587498029557095312 * x ^ 4 + 6401844073041392839080 * x ^ 5 + 1001749414287542041900 * x ^ 6 + 124055562313777658758 * x ^ 7 + 12325769915918864660 * x ^ 8 + 989911596027706938 * x ^ 9 + 64417142580096228 * x ^ 10 + 3388489696549106 * x ^ 11 + 143015026124074 * x ^ 12 + 4777548884906 * x ^ 13 + 123544725070 * x ^ 14 + 2386356192 * x ^ 15 + 32422522 * x ^ 16 + 276508 * x ^ 17 + 1114 * x ^ 18 := by unfold directM4Qa; ring
  rw [h]; positivity

private lemma poly_direct_m4_fL (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ directM4Qa x * (3 * (2 * (x + 10) + 1)) ^ 2 +
        directM4Qb x * (3 * (2 * (x + 10) + 1)) * (2 * (x + 10) + 2) +
        directM4Qc x * (2 * (x + 10) + 2) ^ 2 := by
  have h : directM4Qa x * (3 * (2 * (x + 10) + 1)) ^ 2 +
        directM4Qb x * (3 * (2 * (x + 10) + 1)) * (2 * (x + 10) + 2) +
        directM4Qc x * (2 * (x + 10) + 2) ^ 2 = 422771531512700477316464640 + 579798817230867509731147776 * x + 375168493727686481182214400 * x ^ 2 + 152191042206555099110441472 * x ^ 3 + 43373169479402874192638448 * x ^ 4 + 9221885259523434187102488 * x ^ 5 + 1515985360602192619012116 * x ^ 6 + 197018508619734651589530 * x ^ 7 + 20520461401889205671988 * x ^ 8 + 1725732785130100159530 * x ^ 9 + 117462567777908649576 * x ^ 10 + 6455615522872172622 * x ^ 11 + 284351597661787782 * x ^ 12 + 9902116915913022 * x ^ 13 + 266624852935242 * x ^ 14 + 5356349979360 * x ^ 15 + 75603444654 * x ^ 16 + 669065400 * x ^ 17 + 2793954 * x ^ 18 := by
    unfold directM4Qa directM4Qb directM4Qc; ring
  rw [h]; positivity

private lemma poly_direct_m4_fU (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ directM4Qa x * (3 * (2 * (x + 10) + 2)) ^ 2 +
        directM4Qb x * (3 * (2 * (x + 10) + 2)) * (2 * (x + 10) + 3) +
        directM4Qc x * (2 * (x + 10) + 3) ^ 2 := by
  have h : directM4Qa x * (3 * (2 * (x + 10) + 2)) ^ 2 +
        directM4Qb x * (3 * (2 * (x + 10) + 2)) * (2 * (x + 10) + 3) +
        directM4Qc x * (2 * (x + 10) + 3) ^ 2 = 458218083101318971242577920 + 624954675455338117021913088 * x + 402201673694581382196067584 * x ^ 2 + 162290950480030148437208832 * x ^ 3 + 46010311565705913404448432 * x ^ 4 + 9732475361219656556916216 * x ^ 5 + 1591873705874302618942836 * x ^ 6 + 205859377152140516960922 * x ^ 7 + 21337344432280954354032 * x ^ 8 + 1785893480720098243560 * x ^ 9 + 120989840729207269788 * x ^ 10 + 6619003934487526242 * x ^ 11 + 290237722766239194 * x ^ 12 + 10062514965512718 * x ^ 13 + 269771444271486 * x ^ 14 + 5396561737164 * x ^ 15 + 75853928142 * x ^ 16 + 668541258 * x ^ 17 + 2780586 * x ^ 18 := by
    unfold directM4Qa directM4Qb directM4Qc; ring
  rw [h]; positivity

private def directM5Qa (x : ℤ) : ℤ := -(94501559711357582946140160000) - 156211300199658891927527424000 * x - 123065325593584146993446553600 * x ^ 2 - 61471054153758853578799779840 * x ^ 3 - 21847000779178776181961936640 * x ^ 4 - 5876684024826244767883924992 * x ^ 5 - 1242475110852488044756295872 * x ^ 6 - 211639312770170940159233216 * x ^ 7 - 29534040456924249101028624 * x ^ 8 - 3414931262817038121404080 * x ^ 9 - 329577301911162643576772 * x ^ 10 - 26659172832945020887272 * x ^ 11 - 1809833538317921318738 * x ^ 12 - 102983316460016010778 * x ^ 13 - 4891656427640204232 * x ^ 14 - 192550590897761348 * x ^ 15 - 6210720428783392 * x ^ 16 - 161438224058136 * x ^ 17 - 3299316122832 * x ^ 18 - 51053363124 * x ^ 19 - 562342206 * x ^ 20 - 3929214 * x ^ 21 - 13092 * x ^ 22
private def directM5Qb (x : ℤ) : ℤ := 281771213365617172043857920000 + 453182418745518364555161600000 * x + 347489899777524354858588672000 * x ^ 2 + 168996550839895615457106892800 * x ^ 3 + 58501881942106445455154185728 * x ^ 4 + 15334529671320262926497767296 * x ^ 5 + 3160811817407067645553270656 * x ^ 6 + 525195590235755262204245760 * x ^ 7 + 71537856806311434474956736 * x ^ 8 + 8079739692454451971917576 * x ^ 9 + 762315849775196289788208 * x ^ 10 + 60339171629155614283320 * x ^ 11 + 4012724813990900964864 * x ^ 12 + 223952984576243062896 * x ^ 13 + 10448465272774838400 * x ^ 14 + 404622133186479480 * x ^ 15 + 12863195114420952 * x ^ 16 + 330224161844496 * x ^ 17 + 6680694259752 * x ^ 18 + 102595421040 * x ^ 19 + 1124696520 * x ^ 20 + 7845336 * x ^ 21 + 26184 * x ^ 22
private def directM5Qc (x : ℤ) : ℤ := 353656388061238283916410880000 + 574773502777632847030358016000 * x + 445343985458528720932682496000 * x ^ 2 + 218850896266400069524175984640 * x ^ 3 + 76549079597369913262649417472 * x ^ 4 + 20272931871293815896088589184 * x ^ 5 + 4221716832884714600648827008 * x ^ 6 + 708621688514228333091754176 * x ^ 7 + 97494188548851607216749264 * x ^ 8 + 11120431812461637405097752 * x ^ 9 + 1059389214743634486976440 * x ^ 10 + 84646869438684818911392 * x ^ 11 + 5680847492574765886566 * x ^ 12 + 319843287187966442610 * x ^ 13 + 15047130151742952672 * x ^ 14 + 587289198325007628 * x ^ 15 + 18805974395166288 * x ^ 16 + 485963812254888 * x ^ 17 + 9888401730204 * x ^ 18 + 152601809364 * x ^ 19 + 1679454810 * x ^ 20 + 11748366 * x ^ 21 + 39276 * x ^ 22

private lemma poly_direct_m5_concave (x : ℤ) (hx : 0 ≤ x) : 0 ≤ -directM5Qa x := by
  have h : -directM5Qa x = 94501559711357582946140160000 + 156211300199658891927527424000 * x + 123065325593584146993446553600 * x ^ 2 + 61471054153758853578799779840 * x ^ 3 + 21847000779178776181961936640 * x ^ 4 + 5876684024826244767883924992 * x ^ 5 + 1242475110852488044756295872 * x ^ 6 + 211639312770170940159233216 * x ^ 7 + 29534040456924249101028624 * x ^ 8 + 3414931262817038121404080 * x ^ 9 + 329577301911162643576772 * x ^ 10 + 26659172832945020887272 * x ^ 11 + 1809833538317921318738 * x ^ 12 + 102983316460016010778 * x ^ 13 + 4891656427640204232 * x ^ 14 + 192550590897761348 * x ^ 15 + 6210720428783392 * x ^ 16 + 161438224058136 * x ^ 17 + 3299316122832 * x ^ 18 + 51053363124 * x ^ 19 + 562342206 * x ^ 20 + 3929214 * x ^ 21 + 13092 * x ^ 22 := by unfold directM5Qa; ring
  rw [h]; positivity

private lemma poly_direct_m5_fL (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ directM5Qa x * (3 * (2 * (x + 9) + 1)) ^ 2 +
        directM5Qb x * (3 * (2 * (x + 9) + 1)) * (2 * (x + 9) + 2) +
        directM5Qc x * (2 * (x + 9) + 2) ^ 2 := by
  have h : directM5Qa x * (3 * (2 * (x + 9) + 1)) ^ 2 +
        directM5Qb x * (3 * (2 * (x + 9) + 1)) * (2 * (x + 9) + 2) +
        directM5Qc x * (2 * (x + 9) + 2) ^ 2 = 155646170959098102704553000960000 + 268594752262137228768906584064000 * x + 221008697911353088534194822297600 * x ^ 2 + 115354120425958985974651057213440 * x ^ 3 + 42858838295869370890008966969600 * x ^ 4 + 12057612632055404167589280866304 * x ^ 5 + 2667400063293825729993832229952 * x ^ 6 + 475615315812369729128764500288 * x ^ 7 + 69506453145430968331134611952 * x ^ 8 + 8419892782698813846045090096 * x ^ 9 + 851685329418099489893790540 * x ^ 10 + 72233000516010998459693736 * x ^ 11 + 5143501805042450314906254 * x ^ 12 + 307097503102491459517998 * x ^ 13 + 15311064004229421699408 * x ^ 14 + 632815901904817880604 * x ^ 15 + 21438384858179725536 * x ^ 16 + 585462233758138200 * x ^ 17 + 12573991178870256 * x ^ 18 + 204518619183132 * x ^ 19 + 2368416641058 * x ^ 20 + 17401532202 * x ^ 21 + 60977844 * x ^ 22 := by
    unfold directM5Qa directM5Qb directM5Qc; ring
  rw [h]; positivity

private lemma poly_direct_m5_fU (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ directM5Qa x * (3 * (2 * (x + 9) + 2)) ^ 2 +
        directM5Qb x * (3 * (2 * (x + 9) + 2)) * (2 * (x + 9) + 3) +
        directM5Qc x * (2 * (x + 9) + 3) ^ 2 := by
  have h : directM5Qa x * (3 * (2 * (x + 9) + 2)) ^ 2 +
        directM5Qb x * (3 * (2 * (x + 9) + 2)) * (2 * (x + 9) + 3) +
        directM5Qc x * (2 * (x + 9) + 3) ^ 2 = 170788581014796421376293601280000 + 293106013718425594391339421696000 * x + 239884336233976684734158088960000 * x ^ 2 + 124551156283494882924106095114240 * x ^ 3 + 46039683364531589283272650190592 * x ^ 4 + 12887957180267191312943205605760 * x ^ 5 + 2837224566268997449435873029504 * x ^ 6 + 503494382237147822792152958400 * x ^ 7 + 73239628069470667562640663120 * x ^ 8 + 8831963956277365510600822392 * x ^ 9 + 889417634322680571651817608 * x ^ 10 + 75107417281607085674227200 * x ^ 11 + 5325619273285919344265718 * x ^ 12 + 316660372307626339079514 * x ^ 13 + 15724250338188357818712 * x ^ 14 + 647334630098629016940 * x ^ 15 + 21845851470827462736 * x ^ 16 + 594345136355036856 * x ^ 17 + 12717808126925436 * x ^ 18 + 206113571051220 * x ^ 19 + 2378486973834 * x ^ 20 + 17415359478 * x ^ 21 + 60820740 * x ^ 22 := by
    unfold directM5Qa directM5Qb directM5Qc; ring
  rw [h]; positivity

private def part1M8Qa (x : ℤ) : ℤ := 3923701470474886965355165402595629557116357836800000 + 11490389602299226741875183219821738309930849402880000 * x + 16360726139449692768721983217646389448218012286976000 * x ^ 2 + 15090678360559908512706313178828752884499183199846400 * x ^ 3 + 10135769375751129499866714445583945768936476162129920 * x ^ 4 + 5283291464434289098967476312588174066916217713590272 * x ^ 5 + 2224267562465796685042530832832792703265521883152384 * x ^ 6 + 777175022442635739130329563857490348512028789833728 * x ^ 7 + 229830120048370911157054760070041169405321972547584 * x ^ 8 + 58372982428367166404331277496688403912314398441472 * x ^ 9 + 12877024935989832023093807824968140128120509038592 * x ^ 10 + 2489038462353377427148118708519838075190879191040 * x ^ 11 + 424493358151928188160214143031426964786417958912 * x ^ 12 + 64227260285739012625280597887535392635868741632 * x ^ 13 + 8658869037584642180351977800091008441021939712 * x ^ 14 + 1043673701527346529846436149600820774023823360 * x ^ 15 + 112757171373907121952076016020672240384970752 * x ^ 16 + 10939613118751305932142068211570190567305216 * x ^ 17 + 954241108972380889872269189954094996985856 * x ^ 18 + 74880414597366759446955585523744191010816 * x ^ 19 + 5286060812508598881479652716683575472128 * x ^ 20 + 335501106931463554803450923869409820672 * x ^ 21 + 19122001325475754105505817170874544128 * x ^ 22 + 976894277994155854864300299278684160 * x ^ 23 + 44619259235161635177396242949697536 * x ^ 24 + 1815888037525797483668469748125696 * x ^ 25 + 65563719878730287447012261093376 * x ^ 26 + 2088622636409500627546202259456 * x ^ 27 + 58299873586255626889180016640 * x ^ 28 + 1413425977541360381935726592 * x ^ 29 + 29430313358888441114890240 * x ^ 30 + 518648474982211723358208 * x ^ 31 + 7585801774658160312320 * x ^ 32 + 89612002289276223488 * x ^ 33 + 821549075972851712 * x ^ 34 + 5484620458616832 * x ^ 35 + 23719382622208 * x ^ 36 + 49876520960 * x ^ 37
private def part1M8Qb (x : ℤ) : ℤ := 8220363248108394423092684470665093818072275353600000 + 24386109006015332765717932341004129194826751016960000 * x + 35157282194115818910894659928909494229465135316992000 * x ^ 2 + 32818208714431107598009829360021084727786141961420800 * x ^ 3 + 22296732049410596889798633034495750352647015461027840 * x ^ 4 + 11750313052239189966834727679649839353210042941702144 * x ^ 5 + 4998868355934451567032871254743371123426343994261504 * x ^ 6 + 1764089679426189484208386396296438398292097442512896 * x ^ 7 + 526625256066501550261752341371711586181103440887808 * x ^ 8 + 134950415663542483132568409669221044324241853382656 * x ^ 9 + 30020618570384838138058276313152809241780590477312 * x ^ 10 + 5848596115859645647384859406746493103417710870528 * x ^ 11 + 1004804561390872591080159575712090873862750470144 * x ^ 12 + 153072327619966035340245858804187599063786455040 * x ^ 13 + 20767428654528070946114784243213108830046978048 * x ^ 14 + 2517738401791435181307860778840243138603810816 * x ^ 15 + 273462238112949192657995928250549219933028352 * x ^ 16 + 26659322060060117750057355489652088928399360 * x ^ 17 + 2335554738739758591886915028457104086831104 * x ^ 18 + 183984253827762229811925562969867167559680 * x ^ 19 + 13032455090231673981066622172624448638976 * x ^ 20 + 829615763946144874787479155624860712960 * x ^ 21 + 47404477542199331635125201051451858944 * x ^ 22 + 2426933913658638790080155265582981120 * x ^ 23 + 111041790579473823823850844702253056 * x ^ 24 + 4525273257621642878536287271305216 * x ^ 25 + 163552829222630746906117834752000 * x ^ 26 + 5213747918028107863802949156864 * x ^ 27 + 145586259794857491587291332608 * x ^ 28 + 3529934007258325641211305984 * x ^ 29 + 73488359064452899647578112 * x ^ 30 + 1294577990866617968566272 * x ^ 31 + 18923512063094819315712 * x ^ 32 + 223376817856314101760 * x ^ 33 + 2046053101881470976 * x ^ 34 + 13645671712641024 * x ^ 35 + 58950052245504 * x ^ 36 + 123820154880 * x ^ 37
private def part1M8Qc (x : ℤ) : ℤ := 4269477206636404283669584406519552531231460556800000 + 12803687028689938387815262748435383062875948974080000 * x + 18650269414935131358264847350414743816070670319616000 * x ^ 2 + 17580699252409237857703558977816277593159247488614400 * x ^ 3 + 12055736848119612253262665794254701120863988529233920 * x ^ 4 + 6409417939988124741068489607515752186942581293187072 * x ^ 5 + 2749465108701448480552310003374839133012852746485760 * x ^ 6 + 977913836861243002485328281979711283648055635607552 * x ^ 7 + 294094101016850679397292545072399393884518737772544 * x ^ 8 + 75887451611312384694758533678330898906925153386496 * x ^ 9 + 16991744416527699900577130472061489845677064978432 * x ^ 10 + 3330496836588023784558480188994350505511499071488 * x ^ 11 + 575439250482423312968791305137507608059618852864 * x ^ 12 + 88125460705879181233267013274720745502906056704 * x ^ 13 + 12014494598520583828310497222470105646259650560 * x ^ 14 + 1463145685900637730609519021360249807520038912 * x ^ 15 + 159576722464919152403858734166183151331258368 * x ^ 16 + 15615735299925554891084649517223012327620608 * x ^ 17 + 1372762715782030156553509586608446583443456 * x ^ 18 + 108476118888839667590812591099718879170560 * x ^ 19 + 7705288056332075027955102353007909365760 * x ^ 20 + 491716905070365132695870066221652600832 * x ^ 21 + 28158189242961240896961818992842215424 * x ^ 22 + 1444334425911097937004864354141597696 * x ^ 23 + 66191719211967553546295352696901632 * x ^ 24 + 2701209359745621458575425405702144 * x ^ 25 + 97737829641585490821654126292992 * x ^ 26 + 3118510276582241509316728934400 * x ^ 27 + 87140093055860355297373716480 * x ^ 28 + 2113876333540277176433025024 * x ^ 29 + 44021922496292826576580608 * x ^ 30 + 775614272195295579525120 * x ^ 31 + 11337674167785919168512 * x ^ 32 + 133816837876848046080 * x ^ 33 + 1225446527014944768 * x ^ 34 + 8170347069775872 * x ^ 35 + 35283408721920 * x ^ 36 + 74079959040 * x ^ 37

private lemma poly_part1_m8_convex (x : ℤ) (hx : 0 ≤ x) : 0 ≤ part1M8Qa x := by
  have h : part1M8Qa x = 3923701470474886965355165402595629557116357836800000 + 11490389602299226741875183219821738309930849402880000 * x + 16360726139449692768721983217646389448218012286976000 * x ^ 2 + 15090678360559908512706313178828752884499183199846400 * x ^ 3 + 10135769375751129499866714445583945768936476162129920 * x ^ 4 + 5283291464434289098967476312588174066916217713590272 * x ^ 5 + 2224267562465796685042530832832792703265521883152384 * x ^ 6 + 777175022442635739130329563857490348512028789833728 * x ^ 7 + 229830120048370911157054760070041169405321972547584 * x ^ 8 + 58372982428367166404331277496688403912314398441472 * x ^ 9 + 12877024935989832023093807824968140128120509038592 * x ^ 10 + 2489038462353377427148118708519838075190879191040 * x ^ 11 + 424493358151928188160214143031426964786417958912 * x ^ 12 + 64227260285739012625280597887535392635868741632 * x ^ 13 + 8658869037584642180351977800091008441021939712 * x ^ 14 + 1043673701527346529846436149600820774023823360 * x ^ 15 + 112757171373907121952076016020672240384970752 * x ^ 16 + 10939613118751305932142068211570190567305216 * x ^ 17 + 954241108972380889872269189954094996985856 * x ^ 18 + 74880414597366759446955585523744191010816 * x ^ 19 + 5286060812508598881479652716683575472128 * x ^ 20 + 335501106931463554803450923869409820672 * x ^ 21 + 19122001325475754105505817170874544128 * x ^ 22 + 976894277994155854864300299278684160 * x ^ 23 + 44619259235161635177396242949697536 * x ^ 24 + 1815888037525797483668469748125696 * x ^ 25 + 65563719878730287447012261093376 * x ^ 26 + 2088622636409500627546202259456 * x ^ 27 + 58299873586255626889180016640 * x ^ 28 + 1413425977541360381935726592 * x ^ 29 + 29430313358888441114890240 * x ^ 30 + 518648474982211723358208 * x ^ 31 + 7585801774658160312320 * x ^ 32 + 89612002289276223488 * x ^ 33 + 821549075972851712 * x ^ 34 + 5484620458616832 * x ^ 35 + 23719382622208 * x ^ 36 + 49876520960 * x ^ 37 := by unfold part1M8Qa; ring
  rw [h]; positivity

private lemma poly_part1_m8_derivL (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ 2 * part1M8Qa x * (3 * (2 * (x + 7) + 1)) + part1M8Qb x * (2 * (x + 7) + 2) := by
  have h : 2 * part1M8Qa x * (3 * (2 * (x + 7) + 1)) + part1M8Qb x * (2 * (x + 7) + 2) =
      484658944312474137651447837764248161229628610969600000 + 1487837952445091163450700761012500257332545307279360000 * x + 2221638760895946838193231111770596076119886965768192000 * x ^ 2 + 2149895669942917438758178574324500777087051177446604800 * x ^ 3 + 1515691514363752322573277845520474328916197584289136640 * x ^ 4 + 829723937242747806154426350423331945606352026157973504 * x ^ 5 + 367066097994562775847632886141203048778133171838386176 * x ^ 6 + 134860134352114711623639955591397400424795100751593472 * x ^ 7 + 41964994529581414646303693427133851604105172946518016 * x ^ 8 + 11223987021883178740919071332993410266522236066201600 * x ^ 9 + 2609638761832733255404487274556280494995591749173248 * x ^ 10 + 532156535838205959354730680800652616442869790539776 * x ^ 11 + 95846928995887318812248969399952923921707595857920 * x ^ 12 + 15333140088240851141802076418546492247411286474752 * x ^ 13 + 2188448850523867153553373442158400410730724032512 * x ^ 14 + 279655733326195998643558328013036078832162308096 * x ^ 15 + 32083102455369856778987731646759624719069323264 * x ^ 16 + 3311124866361363266634607875624915898397564928 * x ^ 17 + 307844577172486324244514397069328679782486016 * x ^ 18 + 25804988160155291889457872041018200009420800 * x ^ 19 + 1950798237393406256017552851488177597964288 * x ^ 20 + 132966591777536572468799326583696458211328 * x ^ 21 + 8164696571037859582873896159884577988608 * x ^ 22 + 451024398628119960115389719337807519744 * x ^ 23 + 22369001143683276185679189503218999296 * x ^ 24 + 993348987480155329363199478473072640 * x ^ 25 + 39358783022200673381823200374554624 * x ^ 26 + 1385266300955329725476388192485376 * x ^ 27 + 43067336252450949543583188246528 * x ^ 28 + 1174458284719638150478339153920 * x ^ 29 + 27845521692344181960352702464 * x ^ 30 + 567532089037832035273138176 * x ^ 31 + 9798436034248528154591232 * x ^ 32 + 140515754713823448121344 * x ^ 33 + 1628773929651603075072 * x ^ 34 + 14662641704114933760 * x ^ 35 + 96184734200610816 * x ^ 36 + 409002705321984 * x ^ 37 + 846158561280 * x ^ 38 := by unfold part1M8Qa part1M8Qb; ring
  rw [h]; positivity

private lemma poly_part1_m8_fL (x : ℤ) (hx : 0 ≤ x) :
    0 ≤ part1M8Qa x * (3 * (2 * (x + 7) + 1)) ^ 2 +
        part1M8Qb x * (3 * (2 * (x + 7) + 1)) * (2 * (x + 7) + 2) +
        part1M8Qc x * (2 * (x + 7) + 2) ^ 2 := by
  have h : part1M8Qa x * (3 * (2 * (x + 7) + 1)) ^ 2 +
        part1M8Qb x * (3 * (2 * (x + 7) + 1)) * (2 * (x + 7) + 2) +
        part1M8Qc x * (2 * (x + 7) + 2) ^ 2 = 14957143181248609586090356367204022850167916776652800000 + 48024814207760928169036746600224049934984563633684480000 * x + 75035220733309943773042859762052822128392941040828416000 * x ^ 2 + 76013558890974917829282083174396506153659335639983718400 * x ^ 3 + 56128641187340334859742406836969166932057082343163166720 * x ^ 4 + 32199182110667215219947418420396163763175251156960018432 * x ^ 5 + 14936599894276305930884099472491073363224023829097480192 * x ^ 6 + 5757969617868360099280747993498659831749849754510557184 * x ^ 7 + 1881303858332347973947538115761284154693635826924912640 * x ^ 8 + 528738393535752226590134319514225786133762363231305728 * x ^ 9 + 129289455963155522944559995033249896409324261539053568 * x ^ 10 + 27753181603863907551651223096558613072774744017207296 * x ^ 11 + 5267229525551297448097854711962678405624857728319488 * x ^ 12 + 888891095138710162268499053451472192671187469402112 * x ^ 13 + 133997844658468977064934017713906702308467638976512 * x ^ 14 + 18109785999366232254422139419400138945487655436288 * x ^ 15 + 2200588597481585833440736280356298073728996413440 * x ^ 16 + 240948512574253090959706011466942582241923018752 * x ^ 17 + 23809908875969743137910547561158907771151415296 * x ^ 18 + 2125632461007400803011476980317831597245126656 * x ^ 19 + 171529548907156228544965657169809487994851328 * x ^ 20 + 12511650987412147808757404790440054471000064 * x ^ 21 + 824519587280564580925319329548258797801472 * x ^ 22 + 49040887231129015926500613646987224723456 * x ^ 23 + 2628497725797712493652753076863427473408 * x ^ 24 + 126680061357245207528459349236806275072 * x ^ 25 + 5474264915655619811898154741885870080 * x ^ 26 + 211342239918870585606416727723589632 * x ^ 27 + 7256264393874588421740607301234688 * x ^ 28 + 220312265478538437881249742729216 * x ^ 29 + 5873274392673100947657293942784 * x ^ 30 + 136257572221245667932871864320 * x ^ 31 + 2719828897756738411916574720 * x ^ 32 + 46027008151318365375578112 * x ^ 33 + 647475061720692647946240 * x ^ 34 + 7367475052813018687488 * x ^ 35 + 65152390604389613568 * x ^ 36 + 420116214768832512 * x ^ 37 + 1757137023737856 * x ^ 38 + 3577716449280 * x ^ 39 := by
    unfold part1M8Qa part1M8Qb part1M8Qc; ring
  rw [h]; positivity


/-! ### Part 3A: Common definitions, binomial identities, and concave/convex quadratic lemmas -/

private def A (n m k : ℕ) : ℤ :=
  ((n.choose k : ℤ) ^ 2) * (((n + 2).choose (m - k) : ℤ) ^ 2)

private def B (n m k : ℕ) : ℤ :=
  (((n + 1).choose k : ℤ) ^ 2) * (((n + 1).choose (m - k) : ℤ) ^ 2)

private def U (n m k : ℕ) : ℤ :=
  T k * T (m - k) * T (n - k) * T (n + 2 - m + k)

private def V (n m k : ℕ) : ℤ :=
  T k * T (m - k) * T (n + 1 - k) * T (n + 1 - m + k)

private lemma diff2Coeff_eq_sum_AU_BV {n m : ℕ} (hm : m ≤ n + 1) :
    diff2Coeff n m = ∑ k ∈ Finset.range (m + 1), (A n m k * U n m k - B n m k * V n m k) := by
  unfold diff2Coeff
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
  have hkn1 : k ≤ n + 1 := by omega
  have hmk1 : m - k ≤ n + 1 := by omega
  have hmk2 : m - k ≤ n + 2 := by omega
  have hB : wt2Coeff (n + 1) k * wt2Coeff (n + 1) (m - k) = B n m k * V n m k := by
    unfold wt2Coeff B V T
    rw [if_pos hkn1, if_pos hmk1, show n + 1 - (m - k) = n + 1 - m + k by omega]
    push_cast; ring
  have hA : wt2Coeff n k * wt2Coeff (n + 2) (m - k) = A n m k * U n m k := by
    by_cases hkn : k ≤ n
    · unfold wt2Coeff A U T
      rw [if_pos hkn, if_pos hmk2, show n + 2 - (m - k) = n + 2 - m + k by omega]
      push_cast; ring
    · have hk_eq : k = n + 1 := by omega
      subst hk_eq
      unfold wt2Coeff A
      rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
      simp
  rw [hA, hB]

private lemma B_symm {n m k : ℕ} (hk : k ≤ m) : B n m (m - k) = B n m k := by
  unfold B
  rw [Nat.sub_sub_self hk]
  ring

private lemma V_symm {n m k : ℕ} (hk : k ≤ m) (hm : m ≤ n + 1) : V n m (m - k) = V n m k := by
  unfold V
  rw [Nat.sub_sub_self hk,
    show n + 1 - (m - k) = n + 1 - m + k by omega,
    show n + 1 - m + (m - k) = n + 1 - k by omega]
  ring

private lemma B_pos {n m k : ℕ} (hk : k ≤ m) (hm : m ≤ n + 1) : 0 < B n m k := by
  unfold B
  have h1 : 0 < (n + 1).choose k := Nat.choose_pos (by omega)
  have h2 : 0 < (n + 1).choose (m - k) := Nat.choose_pos (by omega)
  positivity

private lemma V_pos (n m k : ℕ) : 0 < V n m k := by
  unfold V
  have := T_pos k; have := T_pos (m - k); have := T_pos (n + 1 - k); have := T_pos (n + 1 - m + k)
  positivity

private lemma U_pos (n m k : ℕ) : 0 < U n m k := by
  unfold U
  have := T_pos k; have := T_pos (m - k); have := T_pos (n - k); have := T_pos (n + 2 - m + k)
  positivity

private lemma A_nonneg (n m k : ℕ) : 0 ≤ A n m k := by
  unfold A; positivity

private lemma choose_mul_succ (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + 1 by omega)
    have hf : (n + 1 - (k + 1)) = n - k := by omega
    rw [hf, Nat.factorial_succ n, Nat.factorial_succ k] at h2
    have hpos : 0 < k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hmul : ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) =
        ((k + 1) * (n + 1).choose (k + 1)) * (k.factorial * (n - k).factorial) := by
      calc ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial)
          = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by rw [← h2]
        _ = ((k + 1) * (n + 1).choose (k + 1)) * (k.factorial * (n - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]
    simp

private lemma choose_mul_sub (n k : ℕ) (hk : k ≤ n + 1) :
    (n + 1) * n.choose k = (n + 1 - k) * (n + 1).choose k := by
  by_cases hkn : k ≤ n
  · have h3 := choose_mul_succ n (n - k)
    rw [Nat.choose_symm hkn, show n - k + 1 = n + 1 - k by omega,
      Nat.choose_symm hk] at h3
    exact h3
  · have hkeq : k = n + 1 := by omega
    subst hkeq
    simp

private lemma binom_id1 {n m k : ℕ} (hk : k ≤ m) (hm : m ≤ n + 1) :
    ((n + 1 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2) * A n m k =
    ((n + 2 : ℤ) ^ 2) * ((n + 1 - k : ℤ) ^ 2) * B n m k := by
  unfold A B
  have h1 : ((n + 1 : ℕ) * n.choose k : ℤ) = ((n + 1 - k : ℕ) * (n + 1).choose k : ℤ) := by
    exact_mod_cast choose_mul_sub n k (by omega)
  have h2 : ((n + 2 : ℕ) * (n + 1).choose (m - k) : ℤ) =
      ((n + 2 - (m - k) : ℕ) * (n + 2).choose (m - k) : ℤ) := by
    exact_mod_cast choose_mul_sub (n + 1) (m - k) (by omega)
  have hsub1 : ((n + 1 - k : ℕ) : ℤ) = (n : ℤ) + 1 - k := by omega
  have hsub2 : ((n + 2 - (m - k) : ℕ) : ℤ) = (n : ℤ) + 2 - m + k := by omega
  push_cast at h1 h2
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hprod : ((n + 1 : ℤ) * ((n : ℤ) + 2 - m + k) * (n.choose k : ℤ) * ((n + 2).choose (m - k) : ℤ)) =
      ((n + 2 : ℤ) * ((n : ℤ) + 1 - k) * ((n + 1).choose k : ℤ) * ((n + 1).choose (m - k) : ℤ)) := by
    calc (n + 1 : ℤ) * ((n : ℤ) + 2 - m + k) * (n.choose k : ℤ) * ((n + 2).choose (m - k) : ℤ)
        = ((n + 1 : ℤ) * (n.choose k : ℤ)) * (((n : ℤ) + 2 - m + k) * ((n + 2).choose (m - k) : ℤ)) := by ring
      _ = (((n : ℤ) + 1 - k) * ((n + 1).choose k : ℤ)) * ((n + 2 : ℤ) * ((n + 1).choose (m - k) : ℤ)) := by
          rw [h1, ← h2]
      _ = (n + 2 : ℤ) * ((n : ℤ) + 1 - k) * ((n + 1).choose k : ℤ) * ((n + 1).choose (m - k) : ℤ) := by ring
  have hsq := congrArg (fun z : ℤ => z ^ 2) hprod
  linarith

private lemma binom_id2 {n m k : ℕ} (hk : k < m) (_hm : m ≤ n + 1) :
    ((n + 1 : ℤ) ^ 2) * ((m - k : ℤ) ^ 2) * A n m k =
    ((n + 2 : ℤ) ^ 2) * ((k + 1 : ℤ) ^ 2) * B n m (k + 1) := by
  unfold A B
  have h1 : ((n + 1 : ℕ) * n.choose k : ℤ) = ((k + 1 : ℕ) * (n + 1).choose (k + 1) : ℤ) := by
    exact_mod_cast choose_mul_succ n k
  have hmk : m - k = (m - (k + 1)) + 1 := by omega
  have h2 : ((n + 2 : ℕ) * (n + 1).choose (m - (k + 1)) : ℤ) =
      ((m - k : ℕ) * (n + 2).choose (m - k) : ℤ) := by
    have := choose_mul_succ (n + 1) (m - (k + 1))
    rw [← hmk] at this
    exact_mod_cast this
  have hsub : ((m - k : ℕ) : ℤ) = (m : ℤ) - k := by omega
  push_cast at h1 h2
  rw [hsub] at h2
  have hprod : ((n + 1 : ℤ) * ((m : ℤ) - k) * (n.choose k : ℤ) * ((n + 2).choose (m - k) : ℤ)) =
      ((n + 2 : ℤ) * ((k : ℤ) + 1) * ((n + 1).choose (k + 1) : ℤ) * ((n + 1).choose (m - (k + 1)) : ℤ)) := by
    calc (n + 1 : ℤ) * ((m : ℤ) - k) * (n.choose k : ℤ) * ((n + 2).choose (m - k) : ℤ)
        = ((n + 1 : ℤ) * (n.choose k : ℤ)) * (((m : ℤ) - k) * ((n + 2).choose (m - k) : ℤ)) := by ring
      _ = (((k : ℤ) + 1) * ((n + 1).choose (k + 1) : ℤ)) * ((n + 2 : ℤ) * ((n + 1).choose (m - (k + 1)) : ℤ)) := by
          rw [h1, ← h2]
      _ = (n + 2 : ℤ) * ((k : ℤ) + 1) * ((n + 1).choose (k + 1) : ℤ) * ((n + 1).choose (m - (k + 1)) : ℤ) := by ring
  have hsq := congrArg (fun z : ℤ => z ^ 2) hprod
  linarith

private lemma concave_quad_on_interval {a b c r rlo rhi : ℚ}
    (hb : 0 ≤ b) (hlo : rlo ≤ r) (hhi : r ≤ rhi)
    (h1 : a + b * rlo ^ 2 ≤ c * rlo) (h2 : a + b * rhi ^ 2 ≤ c * rhi) :
    a + b * r ^ 2 ≤ c * r := by
  by_cases heq : rlo = rhi
  · have hr : r = rlo := by linarith
    rw [hr]; exact h1
  · have hpos : 0 < rhi - rlo := by
      have : rlo ≤ rhi := le_trans hlo hhi
      exact lt_of_le_of_ne (sub_nonneg.mpr this) (Ne.symm (sub_ne_zero.mpr (Ne.symm heq)))
    have hid : (rhi - rlo) * (c * r - (a + b * r ^ 2)) =
        (rhi - r) * (c * rlo - (a + b * rlo ^ 2)) +
        (r - rlo) * (c * rhi - (a + b * rhi ^ 2)) +
        b * (rhi - rlo) * (rhi - r) * (r - rlo) := by ring
    have hge : 0 ≤ (rhi - rlo) * (c * r - (a + b * r ^ 2)) := by
      rw [hid]
      have p1 : 0 ≤ (rhi - r) * (c * rlo - (a + b * rlo ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      have p2 : 0 ≤ (r - rlo) * (c * rhi - (a + b * rhi ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      have p3 : 0 ≤ b * (rhi - rlo) * (rhi - r) * (r - rlo) := by
        have : 0 ≤ (rhi - rlo) * (rhi - r) * (r - rlo) :=
          mul_nonneg (mul_nonneg (le_of_lt hpos) (by linarith)) (by linarith)
        nlinarith
      linarith
    have hdiff : 0 ≤ c * r - (a + b * r ^ 2) := nonneg_of_mul_nonneg_right hge hpos
    linarith

private lemma concave_poly_on_interval {qa qb qc r rlo rhi : ℚ}
    (hqa : qa ≤ 0) (hlo : rlo ≤ r) (hhi : r ≤ rhi)
    (h1 : 0 ≤ qa * rlo ^ 2 + qb * rlo + qc) (h2 : 0 ≤ qa * rhi ^ 2 + qb * rhi + qc) :
    0 ≤ qa * r ^ 2 + qb * r + qc := by
  have h := concave_quad_on_interval (a := -qc) (b := -qa) (c := qb) (r := r) (rlo := rlo) (rhi := rhi)
    (by linarith) hlo hhi (by linarith) (by linarith)
  linarith

private lemma convex_poly_on_ray {qa qb qc r rlo : ℚ}
    (hqa : 0 ≤ qa) (hlo : rlo ≤ r)
    (hderiv : 0 ≤ 2 * qa * rlo + qb) (hval : 0 ≤ qa * rlo ^ 2 + qb * rlo + qc) :
    0 ≤ qa * r ^ 2 + qb * r + qc := by
  have hid : qa * r ^ 2 + qb * r + qc =
      (qa * rlo ^ 2 + qb * rlo + qc) + (2 * qa * rlo + qb) * (r - rlo) + qa * (r - rlo) ^ 2 := by ring
  rw [hid]
  have p1 : 0 ≤ (2 * qa * rlo + qb) * (r - rlo) := mul_nonneg hderiv (by linarith)
  have p2 : 0 ≤ qa * (r - rlo) ^ 2 := mul_nonneg hqa (sq_nonneg _)
  linarith

/-! ### Part 3B: Case m = 0 (n >= 14) -/

private lemma diff2Coeff_m0 {n : ℕ} (hn : 14 ≤ n) : 0 ≤ diff2Coeff n 0 := by
  rw [diff2Coeff_eq_sum_AU_BV (by omega), show (0 + 1 : ℕ) = 1 by rfl, Finset.sum_range_one]
  unfold A B U V
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.add_zero]
  have h0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
  rw [h0]
  have hlc := T_log_convex_step n (by omega)
  push_cast
  linarith

/-! ### Part 3C: Case m = n + 1 (n >= 14) via term-by-term concave quadratic splitting -/

private def Ym (n k : ℕ) : ℤ :=
  (((n + 1).choose k : ℤ) ^ 2) * T k * T (n + 1 - k)

private lemma Ym_symm {n k : ℕ} (hk : k ≤ n + 1) : Ym n (n + 1 - k) = Ym n k := by
  unfold Ym
  rw [Nat.choose_symm hk, Nat.sub_sub_self hk]
  ring

private lemma Ym_pos {n k : ℕ} (hk : k ≤ n + 1) : 0 < Ym n k := by
  unfold Ym
  have h1 : 0 < (n + 1).choose k := Nat.choose_pos hk
  have h2 := T_pos k; have h3 := T_pos (n + 1 - k)
  positivity

private lemma AU_eq_Ym_prod {n k : ℕ} (hk : k ≤ n) :
    ((n + 1 : ℤ) ^ 2) * (A n (n + 1) k * U n (n + 1) k) =
    ((n + 2 : ℤ) ^ 2) * (Ym n k * Ym n (k + 1)) := by
  unfold A U Ym
  have h1 : ((n + 1 : ℕ) * n.choose k : ℤ) = ((k + 1 : ℕ) * (n + 1).choose (k + 1) : ℤ) := by
    exact_mod_cast choose_mul_succ n k
  have h2 : ((n + 2 : ℕ) * (n + 1).choose k : ℤ) = ((k + 1 : ℕ) * (n + 2).choose (k + 1) : ℤ) := by
    exact_mod_cast choose_mul_succ (n + 1) k
  have hsym : (n + 2).choose (n + 1 - k) = (n + 2).choose (k + 1) := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ n + 2), show n + 2 - (k + 1) = n + 1 - k by omega]
  rw [hsym, show n + 2 - (n + 1) + k = k + 1 by omega, show n + 1 - (k + 1) = n - k by omega]
  push_cast at h1 h2
  have hkpos : ((k : ℤ) + 1) ≠ 0 := by omega
  have hmul : ((k : ℤ) + 1) * ((n + 1 : ℤ) * (n.choose k : ℤ) * ((n + 2).choose (k + 1) : ℤ)) =
      ((k : ℤ) + 1) * ((n + 2 : ℤ) * ((n + 1).choose k : ℤ) * ((n + 1).choose (k + 1) : ℤ)) := by
    calc ((k : ℤ) + 1) * ((n + 1 : ℤ) * (n.choose k : ℤ) * ((n + 2).choose (k + 1) : ℤ))
        = ((n + 1 : ℤ) * (n.choose k : ℤ)) * (((k : ℤ) + 1) * ((n + 2).choose (k + 1) : ℤ)) := by ring
      _ = (((k : ℤ) + 1) * ((n + 1).choose (k + 1) : ℤ)) * ((n + 2 : ℤ) * ((n + 1).choose k : ℤ)) := by
          rw [h1, ← h2]
      _ = ((k : ℤ) + 1) * ((n + 2 : ℤ) * ((n + 1).choose k : ℤ) * ((n + 1).choose (k + 1) : ℤ)) := by ring
  have hbin : (n + 1 : ℤ) * (n.choose k : ℤ) * ((n + 2).choose (k + 1) : ℤ) =
      (n + 2 : ℤ) * ((n + 1).choose k : ℤ) * ((n + 1).choose (k + 1) : ℤ) :=
    mul_left_cancel₀ hkpos hmul
  have hsq := congrArg (fun z : ℤ => z ^ 2) hbin
  linear_combination hsq * (T k * T (n + 1 - k) * T (n - k) * T (k + 1))

private lemma BV_eq_Ym_sq {n k : ℕ} (hk : k ≤ n + 1) :
    B n (n + 1) k * V n (n + 1) k = Ym n k * Ym n k := by
  unfold B V Ym
  rw [Nat.choose_symm hk, show n + 1 - (n + 1) + k = k by omega]
  ring

private noncomputable def alphaQ (n k : ℕ) : ℚ :=
  if k = 2 then ((n + 1 : ℚ) ^ 2 - 3) / (n + 1 : ℚ) ^ 2
  else if k = n - 1 then 3 / (n + 1 : ℚ) ^ 2
  else (((n + 1 - k : ℕ) : ℚ) ^ 2) / ((((n + 1 - k : ℕ) : ℚ) ^ 2) + (k : ℚ) ^ 2)

private lemma alphaQ_zero (n : ℕ) (hn : 4 ≤ n) : alphaQ n 0 = 1 := by
  unfold alphaQ
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [Nat.sub_zero, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  have hne : (((n + 1 : ℕ) : ℚ) ^ 2) ≠ 0 := by positivity
  exact div_self hne

private lemma alphaQ_last (n : ℕ) (hn : 4 ≤ n) : alphaQ n (n + 1) = 0 := by
  unfold alphaQ
  rw [if_neg (by omega), if_neg (by omega)]
  simp

private lemma alphaQ_symm {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ n + 1) :
    alphaQ n (n + 1 - k) = 1 - alphaQ n k := by
  unfold alphaQ
  by_cases h2 : k = 2
  · subst h2
    have h1 : ¬ (n + 1 - 2 = 2) := by omega
    have h2' : n + 1 - 2 = n - 1 := by omega
    rw [if_neg h1, if_pos h2', if_pos rfl]
    have hne : (n + 1 : ℚ) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  · by_cases hm : k = n - 1
    · subst hm
      have h1 : n + 1 - (n - 1) = 2 := by omega
      rw [if_pos h1, if_neg h2, if_pos rfl]
      have hne : (n + 1 : ℚ) ^ 2 ≠ 0 := by positivity
      field_simp
    · have h1 : ¬ (n + 1 - k = 2) := by omega
      have h2' : ¬ (n + 1 - k = n - 1) := by omega
      rw [if_neg h1, if_neg h2', if_neg h2, if_neg hm, Nat.sub_sub_self hk]
      have hne : (((n + 1 - k : ℕ) : ℚ) ^ 2 + (k : ℚ) ^ 2) ≠ 0 := by
        by_cases hk0 : k = 0
        · subst hk0; simp only [Nat.sub_zero, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
          positivity
        · have hkpos : (0 : ℚ) < (k : ℚ) ^ 2 := by
            have : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
            positivity
          have : (0 : ℚ) ≤ ((n + 1 - k : ℕ) : ℚ) ^ 2 := sq_nonneg _
          linarith
      have hne' : ((k : ℚ) ^ 2 + ((n + 1 - k : ℕ) : ℚ) ^ 2) ≠ 0 := by
        intro hc; exact hne (by linarith)
      field_simp; ring

private lemma alphaQ_le_one {n k : ℕ} (hn : 4 ≤ n) : alphaQ n k ≤ 1 := by
  unfold alphaQ
  split_ifs
  · have hpos : (0 : ℚ) < (n + 1 : ℚ) ^ 2 := by positivity
    rw [div_le_one hpos]; linarith
  · have hpos : (0 : ℚ) < (n + 1 : ℚ) ^ 2 := by positivity
    rw [div_le_one hpos]
    have hnQ : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith
  · by_cases hz : ((n + 1 - k : ℕ) : ℚ) ^ 2 + (k : ℚ) ^ 2 = 0
    · rw [hz, div_zero]; norm_num
    · have hpos : (0 : ℚ) < ((n + 1 - k : ℕ) : ℚ) ^ 2 + (k : ℚ) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hz)
      rw [div_le_one hpos]
      linarith [sq_nonneg (k : ℚ)]

private lemma Ym_ratio_eq {n k : ℕ} (hk : k ≤ n) :
    (Ym n (k + 1) : ℚ) / (Ym n k : ℚ) =
      (((n + 1 - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) ^ 2 *
      ((T (k + 1) : ℚ) / (T k : ℚ)) * ((T (n - k) : ℚ) / (T (n + 1 - k) : ℚ)) := by
  have hbin : ((k + 1 : ℕ) * (n + 1).choose (k + 1) : ℚ) =
      ((n + 1 - k : ℕ) * (n + 1).choose k : ℚ) := by
    have h := Nat.choose_succ_right_eq (n + 1) k
    exact_mod_cast (by linarith : (k + 1) * (n + 1).choose (k + 1) = (n + 1 - k) * (n + 1).choose k)
  have hY : (Ym n k : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (Ym_pos (by omega : k ≤ n + 1))
  have hTk : (T k : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos k)
  have hTnk : (T (n + 1 - k) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n + 1 - k))
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hc : ((n + 1).choose k : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (Nat.choose_pos (by omega : k ≤ n + 1))
  have hsq : (((k + 1 : ℕ) : ℚ) * ((n + 1).choose (k + 1) : ℚ)) ^ 2 =
      (((n + 1 - k : ℕ) : ℚ) * ((n + 1).choose k : ℚ)) ^ 2 := congrArg (fun z : ℚ => z ^ 2) hbin
  have hsq' : (((k : ℚ) + 1) * ((n + 1).choose (k + 1) : ℚ)) ^ 2 =
      (((n + 1 - k : ℕ) : ℚ) * ((n + 1).choose k : ℚ)) ^ 2 := by
    push_cast at hsq; exact hsq
  have hcross : (Ym n (k + 1) : ℚ) * (((k : ℚ) + 1) ^ 2 * (T k : ℚ) * (T (n + 1 - k) : ℚ)) =
      (Ym n k : ℚ) * (((n + 1 - k : ℕ) : ℚ) ^ 2 * (T (k + 1) : ℚ) * (T (n - k) : ℚ)) := by
    unfold Ym
    rw [show n + 1 - (k + 1) = n - k by omega]
    push_cast
    linear_combination hsq' * ((T k : ℚ) * (T (k + 1) : ℚ) * (T (n - k) : ℚ) * (T (n + 1 - k) : ℚ))
  have hk1' : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hTk' : (OMA.S_mo_491563.centralTrinomial k : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos k)
  have hTnk' : (OMA.S_mo_491563.centralTrinomial (n + 1 - k) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n + 1 - k))
  unfold T at hcross ⊢
  push_cast at hcross ⊢
  field_simp [hY, hTk', hTnk', hk1']
  linarith

private lemma m_np1_quad_endpoint {nQ an ad bn bd rn rd : ℚ}
    (had : 0 < ad) (hbd : 0 < bd) (hrd : 0 < rd)
    (hp : 0 ≤ (nQ + 2) ^ 2 * rn * rd * ad * bd - (nQ + 1) ^ 2 * (an * bd * rd ^ 2 + bn * ad * rn ^ 2)) :
    (nQ + 1) ^ 2 * (an / ad + bn / bd * (rn / rd) ^ 2) ≤ (nQ + 2) ^ 2 * (rn / rd) := by
  have hden : 0 < ad * bd * rd ^ 2 := by positivity
  rw [← sub_nonneg]
  have hrew : (nQ + 2) ^ 2 * (rn / rd) - (nQ + 1) ^ 2 * (an / ad + bn / bd * (rn / rd) ^ 2) =
      ((nQ + 2) ^ 2 * rn * rd * ad * bd - (nQ + 1) ^ 2 * (an * bd * rd ^ 2 + bn * ad * rn ^ 2)) /
        (ad * bd * rd ^ 2) := by
    field_simp
  rw [hrew]; exact div_nonneg hp (le_of_lt hden)

private lemma m_np1_term_nonneg_le_half {n k : ℕ} (hn : 14 ≤ n) (hk : 2 * k ≤ n) :
    0 ≤ ((n + 2 : ℚ) ^ 2) * (Ym n k : ℚ) * (Ym n (k + 1) : ℚ) -
      ((n + 1 : ℚ) ^ 2) * (alphaQ n k * (Ym n k : ℚ) ^ 2 +
        (1 - alphaQ n (k + 1)) * (Ym n (k + 1) : ℚ) ^ 2) := by
  have hYpos : (0 : ℚ) < (Ym n k : ℚ) := by exact_mod_cast Ym_pos (by omega : k ≤ n + 1)
  have hYne : (Ym n k : ℚ) ≠ 0 := ne_of_gt hYpos
  let r : ℚ := (Ym n (k + 1) : ℚ) / (Ym n k : ℚ)
  have hr_eq : (Ym n (k + 1) : ℚ) = r * (Ym n k : ℚ) := by simp [r, div_mul_cancel₀ _ hYne]
  have hfac : ((n + 2 : ℚ) ^ 2) * (Ym n k : ℚ) * (Ym n (k + 1) : ℚ) -
      ((n + 1 : ℚ) ^ 2) * (alphaQ n k * (Ym n k : ℚ) ^ 2 +
        (1 - alphaQ n (k + 1)) * (Ym n (k + 1) : ℚ) ^ 2) =
      (Ym n k : ℚ) ^ 2 * (((n + 2 : ℚ) ^ 2) * r -
        ((n + 1 : ℚ) ^ 2) * (alphaQ n k + (1 - alphaQ n (k + 1)) * r ^ 2)) := by
    rw [hr_eq]; ring
  rw [hfac]
  refine mul_nonneg (sq_nonneg _) ?_
  have hb_nonneg : 0 ≤ ((n + 1 : ℚ) ^ 2) * (1 - alphaQ n (k + 1)) :=
    mul_nonneg (sq_nonneg _) (by linarith [alphaQ_le_one (n := n) (k := k + 1) (by omega)])
  have hquad : ∀ rlo rhi : ℚ, rlo ≤ r → r ≤ rhi →
      ((n + 1 : ℚ) ^ 2) * (alphaQ n k + (1 - alphaQ n (k + 1)) * rlo ^ 2) ≤ ((n + 2 : ℚ) ^ 2) * rlo →
      ((n + 1 : ℚ) ^ 2) * (alphaQ n k + (1 - alphaQ n (k + 1)) * rhi ^ 2) ≤ ((n + 2 : ℚ) ^ 2) * rhi →
      0 ≤ ((n + 2 : ℚ) ^ 2) * r - ((n + 1 : ℚ) ^ 2) * (alphaQ n k + (1 - alphaQ n (k + 1)) * r ^ 2) := by
    intro rlo rhi hlo hhi e1 e2
    have hq := concave_quad_on_interval (a := ((n + 1 : ℚ) ^ 2) * alphaQ n k)
      (b := ((n + 1 : ℚ) ^ 2) * (1 - alphaQ n (k + 1))) (c := (n + 2 : ℚ) ^ 2)
      hb_nonneg hlo hhi (by linarith) (by linarith)
    linarith
  have hr_val : r = (((n + 1 - k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) ^ 2 *
      ((T (k + 1) : ℚ) / (T k : ℚ)) * ((T (n - k) : ℚ) / (T (n + 1 - k) : ℚ)) :=
    Ym_ratio_eq (by omega)
  have hnk_ge5 : 5 ≤ n - k := by omega
  have hTnk_pos : (0 : ℚ) < (T (n - k) : ℚ) := by exact_mod_cast T_pos (n - k)
  have hTnk1_pos : (0 : ℚ) < (T (n + 1 - k) : ℚ) := by exact_mod_cast T_pos (n + 1 - k)
  have hTr_lo_3 : (1 : ℚ) / 3 ≤ (T (n - k) : ℚ) / (T (n + 1 - k) : ℚ) := by
    rw [div_le_div_iff₀ (by positivity) hTnk1_pos]
    have h3 : T (n + 1 - k) ≤ 3 * T (n - k) := by
      rw [show n + 1 - k = (n - k) + 1 by omega]; exact T_upper_3 (n - k)
    have h3q : (T (n + 1 - k) : ℚ) ≤ 3 * (T (n - k) : ℚ) := by exact_mod_cast h3
    linarith
  have hTr_hi_11 : (T (n - k) : ℚ) / (T (n + 1 - k) : ℚ) ≤ 4 / 11 := by
    rw [div_le_div_iff₀ hTnk1_pos (by positivity)]
    have h11 : 11 * T (n - k) ≤ 4 * T (n + 1 - k) := by
      rw [show n + 1 - k = (n - k) + 1 by omega]; exact T_lower_11_4 (n - k) hnk_ge5
    have h11q : 11 * (T (n - k) : ℚ) ≤ 4 * (T (n + 1 - k) : ℚ) := by exact_mod_cast h11
    linarith
  have hTr_hi_L : (T (n - k) : ℚ) / (T (n + 1 - k) : ℚ) ≤
      (2 * ((n - k : ℕ) : ℚ) + 2) / (3 * (2 * ((n - k : ℕ) : ℚ) + 1)) := by
    rw [div_le_div_iff₀ hTnk1_pos (by positivity)]
    have hb := (T_ratio_bounds (n - k) hnk_ge5).1
    rw [show (n - k) + 1 = n + 1 - k by omega] at hb
    have hbq : 3 * (2 * ((n - k : ℕ) : ℚ) + 1) * (T (n - k) : ℚ) ≤
        (2 * ((n - k : ℕ) : ℚ) + 2) * (T (n + 1 - k) : ℚ) := by exact_mod_cast hb
    linarith
  let x : ℤ := (n : ℤ) - 14
  have hx : 0 ≤ x := by omega
  have hxQ : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  have hn_x : (n : ℚ) = (x : ℚ) + 14 := by push_cast [x]; ring
  by_cases hk5 : 5 ≤ k
  · let kp : ℤ := (k : ℤ) - 5
    let u : ℤ := (n : ℤ) - 2 * (k : ℤ)
    have hkp : 0 ≤ kp := by omega
    have hu : 0 ≤ u := by omega
    have hkpQ : (0 : ℚ) ≤ (kp : ℚ) := by exact_mod_cast hkp
    have huQ : (0 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
    have hk_eq : (k : ℚ) = (kp : ℚ) + 5 := by push_cast [kp]; ring
    have hn_eq : (n : ℚ) = 2 * ((kp : ℚ) + 5) + (u : ℚ) := by push_cast [kp, u]; ring
    have hTk_pos : (0 : ℚ) < (T k : ℚ) := by exact_mod_cast T_pos k
    have hTk_lo : 3 * (2 * (k : ℚ) + 1) / (2 * (k : ℚ) + 2) ≤ (T (k + 1) : ℚ) / (T k : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) hTk_pos]
      have hbq : 3 * (2 * (k : ℚ) + 1) * (T k : ℚ) ≤ (2 * (k : ℚ) + 2) * (T (k + 1) : ℚ) := by
        exact_mod_cast (T_ratio_bounds k hk5).1
      linarith
    have hTk_hi : (T (k + 1) : ℚ) / (T k : ℚ) ≤ 3 * (2 * (k : ℚ) + 2) / (2 * (k : ℚ) + 3) := by
      rw [div_le_div_iff₀ hTk_pos (by positivity)]
      have hbq : (2 * (k : ℚ) + 3) * (T (k + 1) : ℚ) ≤ 3 * (2 * (k : ℚ) + 2) * (T k : ℚ) := by
        exact_mod_cast (T_ratio_bounds k hk5).2
      linarith
    have ha_eq : alphaQ n k = ((kp + u + 6 : ℚ) ^ 2) / ((kp + u + 6 : ℚ) ^ 2 + (kp + 5 : ℚ) ^ 2) := by
      unfold alphaQ; rw [if_neg (by omega), if_neg (by omega)]
      have h1 : ((n + 1 - k : ℕ) : ℚ) = (kp : ℚ) + (u : ℚ) + 6 := by
        exact_mod_cast (by omega : ((n + 1 - k : ℕ) : ℤ) = kp + u + 6)
      rw [h1, hk_eq]
    have hb_eq : 1 - alphaQ n (k + 1) = ((kp + 6 : ℚ) ^ 2) / ((kp + u + 5 : ℚ) ^ 2 + (kp + 6 : ℚ) ^ 2) := by
      unfold alphaQ; rw [if_neg (by omega), if_neg (by omega)]
      have h1 : ((n + 1 - (k + 1) : ℕ) : ℚ) = (kp : ℚ) + (u : ℚ) + 5 := by
        exact_mod_cast (by omega : ((n + 1 - (k + 1) : ℕ) : ℤ) = kp + u + 5)
      have h2 : ((k + 1 : ℕ) : ℚ) = (kp : ℚ) + 6 := by push_cast; rw [hk_eq]; ring
      rw [h1, h2]
      have hne : ((kp + u + 5 : ℚ) ^ 2 + (kp + 6 : ℚ) ^ 2) ≠ 0 := by positivity
      field_simp; ring
    have hnk1_q : ((n + 1 - k : ℕ) : ℚ) = (kp : ℚ) + (u : ℚ) + 6 := by
      exact_mod_cast (by omega : ((n + 1 - k : ℕ) : ℤ) = kp + u + 6)
    have hnk_q : ((n - k : ℕ) : ℚ) = (kp : ℚ) + (u : ℚ) + 5 := by
      exact_mod_cast (by omega : ((n - k : ℕ) : ℤ) = kp + u + 5)
    have hk1_q : ((k + 1 : ℕ) : ℚ) = (kp : ℚ) + 6 := by push_cast; rw [hk_eq]; ring
    apply hquad
      (((kp + u + 6 : ℚ) ^ 2 * (2 * kp + 11)) / ((kp + 6 : ℚ) ^ 2 * (2 * kp + 12)))
      (((kp + u + 6 : ℚ) ^ 2 * (2 * kp + 12) * (2 * kp + 2 * u + 12)) /
       ((kp + 6 : ℚ) ^ 2 * (2 * kp + 13) * (2 * kp + 2 * u + 11)))
    · rw [hr_val, hnk1_q, hk1_q]
      have h1 : (2 * (kp : ℚ) + 11) / (2 * (kp : ℚ) + 12) ≤
          ((T (k + 1) : ℚ) / (T k : ℚ)) * ((T (n - k) : ℚ) / (T (n + 1 - k) : ℚ)) := by
        have hmul := mul_le_mul hTk_lo hTr_lo_3 (by positivity) (by positivity)
        rw [hk_eq] at hmul
        calc (2 * (kp : ℚ) + 11) / (2 * (kp : ℚ) + 12)
            = 3 * (2 * ((kp : ℚ) + 5) + 1) / (2 * ((kp : ℚ) + 5) + 2) * (1 / 3) := by
                have hne : 2 * (kp : ℚ) + 12 ≠ 0 := by positivity
                field_simp; ring
          _ ≤ _ := hmul
      calc ((kp + u + 6 : ℚ) ^ 2 * (2 * kp + 11)) / ((kp + 6 : ℚ) ^ 2 * (2 * kp + 12))
          = ((kp + u + 6 : ℚ) / (kp + 6 : ℚ)) ^ 2 * ((2 * kp + 11) / (2 * kp + 12)) := by
              have : (kp : ℚ) + 6 ≠ 0 := by positivity
              have : 2 * (kp : ℚ) + 12 ≠ 0 := by positivity
              field_simp
        _ ≤ ((kp + u + 6 : ℚ) / (kp + 6 : ℚ)) ^ 2 *
              (((T (k + 1) : ℚ) / (T k : ℚ)) * ((T (n - k) : ℚ) / (T (n + 1 - k) : ℚ))) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = _ := by ring
    · rw [hr_val, hnk1_q, hk1_q]
      have h1 : ((T (k + 1) : ℚ) / (T k : ℚ)) * ((T (n - k) : ℚ) / (T (n + 1 - k) : ℚ)) ≤
          ((2 * (kp : ℚ) + 12) * (2 * (kp : ℚ) + 2 * (u : ℚ) + 12)) /
          ((2 * (kp : ℚ) + 13) * (2 * (kp : ℚ) + 2 * (u : ℚ) + 11)) := by
        have hmul := mul_le_mul hTk_hi hTr_hi_L (by positivity) (by positivity)
        rw [hk_eq, hnk_q] at hmul
        calc _ ≤ 3 * (2 * ((kp : ℚ) + 5) + 2) / (2 * ((kp : ℚ) + 5) + 3) *
              ((2 * ((kp : ℚ) + (u : ℚ) + 5) + 2) / (3 * (2 * ((kp : ℚ) + (u : ℚ) + 5) + 1))) := hmul
          _ = _ := by
              have hne1 : 2 * (kp : ℚ) + 13 ≠ 0 := by positivity
              have hne2 : 2 * (kp : ℚ) + 2 * (u : ℚ) + 11 ≠ 0 := by positivity
              field_simp; ring
      calc ((kp + u + 6 : ℚ) / (kp + 6 : ℚ)) ^ 2 * ((T (k + 1) : ℚ) / (T k : ℚ)) *
              ((T (n - k) : ℚ) / (T (n + 1 - k) : ℚ))
          = ((kp + u + 6 : ℚ) / (kp + 6 : ℚ)) ^ 2 *
              (((T (k + 1) : ℚ) / (T k : ℚ)) * ((T (n - k) : ℚ) / (T (n + 1 - k) : ℚ))) := by ring
        _ ≤ ((kp + u + 6 : ℚ) / (kp + 6 : ℚ)) ^ 2 *
              (((2 * kp + 12) * (2 * kp + 2 * u + 12)) /
               ((2 * kp + 13) * (2 * kp + 2 * u + 11))) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = _ := by
              have : (kp : ℚ) + 6 ≠ 0 := by positivity
              have : 2 * (kp : ℚ) + 13 ≠ 0 := by positivity
              have : 2 * (kp : ℚ) + 2 * (u : ℚ) + 11 ≠ 0 := by positivity
              field_simp
    · rw [ha_eq, hb_eq, hn_eq]
      exact m_np1_quad_endpoint (by positivity) (by positivity) (by positivity)
        (by exact_mod_cast poly_mnp1_kge5_lo kp u hkp hu)
    · rw [ha_eq, hb_eq, hn_eq]
      exact m_np1_quad_endpoint (by positivity) (by positivity) (by positivity)
        (by exact_mod_cast poly_mnp1_kge5_hi kp u hkp hu)
  · interval_cases k
    · -- k = 0
      have ha0 : alphaQ n 0 = 1 / 1 := by rw [div_one]; exact alphaQ_zero n (by omega)
      have hb1 : 1 - alphaQ n 1 = 1 / ((x + 14 : ℚ) ^ 2 + 1) := by
        unfold alphaQ; rw [if_neg (by omega), if_neg (by omega)]
        simp only [Nat.add_sub_cancel, Nat.cast_one, one_pow, hn_x]
        have hne : ((x + 14 : ℚ) ^ 2 + 1) ≠ 0 := by positivity
        field_simp; ring
      have hT01 : (T 1 : ℚ) / (T 0 : ℚ) = 1 := by
        rw [T_small_eq (by omega), T_small_eq (by omega)]; norm_num [ctSmall]
      have h15 : ((n + 1 - 0 : ℕ) : ℚ) = (x : ℚ) + 15 := by
        exact_mod_cast (by omega : ((n + 1 - 0 : ℕ) : ℤ) = x + 15)
      apply hquad (((x + 15 : ℚ) ^ 2) / 3) ((4 * (x + 15 : ℚ) ^ 2) / 11)
      · rw [hr_val, hT01, h15]; simp only [Nat.zero_add, Nat.cast_one, div_one, mul_one]
        have := mul_le_mul_of_nonneg_left hTr_lo_3 (sq_nonneg ((x : ℚ) + 15)); linarith
      · rw [hr_val, hT01, h15]; simp only [Nat.zero_add, Nat.cast_one, div_one, mul_one]
        have := mul_le_mul_of_nonneg_left hTr_hi_11 (sq_nonneg ((x : ℚ) + 15)); linarith
      · rw [ha0, hb1, hn_x]
        exact m_np1_quad_endpoint (by norm_num) (by positivity) (by norm_num)
          (by exact_mod_cast poly_mnp1_k0_lo x hx)
      · rw [ha0, hb1, hn_x]
        exact m_np1_quad_endpoint (by norm_num) (by positivity) (by norm_num)
          (by exact_mod_cast poly_mnp1_k0_hi x hx)
    · -- k = 1
      have ha1 : alphaQ n 1 = (x + 14 : ℚ) ^ 2 / ((x + 14 : ℚ) ^ 2 + 1) := by
        unfold alphaQ; rw [if_neg (by omega), if_neg (by omega)]
        simp only [Nat.add_sub_cancel, Nat.cast_one, one_pow, hn_x]
      have hb2 : 1 - alphaQ n 2 = 3 / (x + 15 : ℚ) ^ 2 := by
        unfold alphaQ; rw [if_pos rfl, hn_x]
        have hne : (x + 14 + 1 : ℚ) ^ 2 ≠ 0 := by positivity
        field_simp; ring
      have hT12 : (T 2 : ℚ) / (T 1 : ℚ) = 3 := by
        rw [T_small_eq (by omega), T_small_eq (by omega)]; norm_num [ctSmall]
      have h14 : ((n + 1 - 1 : ℕ) : ℚ) = (x : ℚ) + 14 := by
        exact_mod_cast (by omega : ((n + 1 - 1 : ℕ) : ℤ) = x + 14)
      apply hquad ((x + 14 : ℚ) ^ 2 / 4) (3 * (x + 14 : ℚ) ^ 2 / 11)
      · rw [hr_val, hT12, h14]; simp only [show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_left hTr_lo_3 (show (0 : ℚ) ≤ ((x + 14 : ℚ) / 2) ^ 2 * 3 by positivity); linarith
      · rw [hr_val, hT12, h14]; simp only [show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_left hTr_hi_11 (show (0 : ℚ) ≤ ((x + 14 : ℚ) / 2) ^ 2 * 3 by positivity); linarith
      · rw [ha1, hb2, hn_x]
        exact m_np1_quad_endpoint (by positivity) (by positivity) (by norm_num)
          (by exact_mod_cast poly_mnp1_k1_lo x hx)
      · rw [ha1, hb2, hn_x]
        exact m_np1_quad_endpoint (by positivity) (by positivity) (by norm_num)
          (by exact_mod_cast poly_mnp1_k1_hi x hx)
    · -- k = 2
      have ha2 : alphaQ n 2 = ((x + 15 : ℚ) ^ 2 - 3) / (x + 15 : ℚ) ^ 2 := by
        unfold alphaQ; rw [if_pos rfl, hn_x]; ring_nf
      have hb3 : 1 - alphaQ n 3 = 9 / ((x + 12 : ℚ) ^ 2 + 9) := by
        unfold alphaQ; rw [if_neg (by omega), if_neg (by omega)]
        have h1 : ((n + 1 - 3 : ℕ) : ℚ) = (x : ℚ) + 12 := by
          exact_mod_cast (by omega : ((n + 1 - 3 : ℕ) : ℤ) = x + 12)
        rw [h1]; norm_num
        have hne : ((x + 12 : ℚ) ^ 2 + 9) ≠ 0 := by positivity
        field_simp; ring
      have hT23 : (T 3 : ℚ) / (T 2 : ℚ) = 7 / 3 := by
        rw [T_small_eq (by omega), T_small_eq (by omega)]; norm_num [ctSmall]
      have h13 : ((n + 1 - 2 : ℕ) : ℚ) = (x : ℚ) + 13 := by
        exact_mod_cast (by omega : ((n + 1 - 2 : ℕ) : ℤ) = x + 13)
      apply hquad (7 * (x + 13 : ℚ) ^ 2 / 81) (28 * (x + 13 : ℚ) ^ 2 / 297)
      · rw [hr_val, hT23, h13]; simp only [show (2 + 1 : ℕ) = 3 by rfl, Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_left hTr_lo_3 (show (0 : ℚ) ≤ ((x + 13 : ℚ) / 3) ^ 2 * (7 / 3) by positivity); linarith
      · rw [hr_val, hT23, h13]; simp only [show (2 + 1 : ℕ) = 3 by rfl, Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_left hTr_hi_11 (show (0 : ℚ) ≤ ((x + 13 : ℚ) / 3) ^ 2 * (7 / 3) by positivity); linarith
      · rw [ha2, hb3, hn_x]
        exact m_np1_quad_endpoint (by positivity) (by positivity) (by norm_num)
          (by exact_mod_cast poly_mnp1_k2_lo x hx)
      · rw [ha2, hb3, hn_x]
        exact m_np1_quad_endpoint (by positivity) (by positivity) (by norm_num)
          (by exact_mod_cast poly_mnp1_k2_hi x hx)
    · -- k = 3
      have ha3 : alphaQ n 3 = (x + 12 : ℚ) ^ 2 / ((x + 12 : ℚ) ^ 2 + 9) := by
        unfold alphaQ; rw [if_neg (by omega), if_neg (by omega)]
        have h1 : ((n + 1 - 3 : ℕ) : ℚ) = (x : ℚ) + 12 := by
          exact_mod_cast (by omega : ((n + 1 - 3 : ℕ) : ℤ) = x + 12)
        rw [h1]; norm_num
      have hb4 : 1 - alphaQ n 4 = 16 / ((x + 11 : ℚ) ^ 2 + 16) := by
        unfold alphaQ; rw [if_neg (by omega), if_neg (by omega)]
        have h1 : ((n + 1 - 4 : ℕ) : ℚ) = (x : ℚ) + 11 := by
          exact_mod_cast (by omega : ((n + 1 - 4 : ℕ) : ℤ) = x + 11)
        rw [h1]; norm_num
        have hne : ((x + 11 : ℚ) ^ 2 + 16) ≠ 0 := by positivity
        field_simp; ring
      have hT34 : (T 4 : ℚ) / (T 3 : ℚ) = 19 / 7 := by
        rw [T_small_eq (by omega), T_small_eq (by omega)]; norm_num [ctSmall]
      have h12 : ((n + 1 - 3 : ℕ) : ℚ) = (x : ℚ) + 12 := by
        exact_mod_cast (by omega : ((n + 1 - 3 : ℕ) : ℤ) = x + 12)
      have h11 : ((n - 3 : ℕ) : ℚ) = (x : ℚ) + 11 := by
        exact_mod_cast (by omega : ((n - 3 : ℕ) : ℤ) = x + 11)
      apply hquad (19 * (x + 12 : ℚ) ^ 2 / 336)
        (19 * (x + 12 : ℚ) ^ 2 * (2 * x + 24) / (336 * (2 * x + 23)))
      · rw [hr_val, hT34, h12]; simp only [show (3 + 1 : ℕ) = 4 by rfl, Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_left hTr_lo_3 (show (0 : ℚ) ≤ ((x + 12 : ℚ) / 4) ^ 2 * (19 / 7) by positivity); linarith
      · rw [hr_val, hT34, h12]; rw [h11] at hTr_hi_L
        simp only [show (3 + 1 : ℕ) = 4 by rfl, Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_left hTr_hi_L (show (0 : ℚ) ≤ ((x + 12 : ℚ) / 4) ^ 2 * (19 / 7) by positivity)
        have hrew : ((x + 12 : ℚ) / 4) ^ 2 * (19 / 7) * ((2 * ((x : ℚ) + 11) + 2) / (3 * (2 * ((x : ℚ) + 11) + 1))) =
            19 * (x + 12 : ℚ) ^ 2 * (2 * x + 24) / (336 * (2 * x + 23)) := by
          have : 2 * (x : ℚ) + 23 ≠ 0 := by positivity
          field_simp; ring
        linarith
      · rw [ha3, hb4, hn_x]
        exact m_np1_quad_endpoint (by positivity) (by positivity) (by norm_num)
          (by exact_mod_cast poly_mnp1_k3_lo x hx)
      · rw [ha3, hb4, hn_x]
        exact m_np1_quad_endpoint (by positivity) (by positivity) (by positivity)
          (by exact_mod_cast poly_mnp1_k3_hi x hx)
    · -- k = 4
      have ha4 : alphaQ n 4 = (x + 11 : ℚ) ^ 2 / ((x + 11 : ℚ) ^ 2 + 16) := by
        unfold alphaQ; rw [if_neg (by omega), if_neg (by omega)]
        have h1 : ((n + 1 - 4 : ℕ) : ℚ) = (x : ℚ) + 11 := by
          exact_mod_cast (by omega : ((n + 1 - 4 : ℕ) : ℤ) = x + 11)
        rw [h1]; norm_num
      have hb5 : 1 - alphaQ n 5 = 25 / ((x + 10 : ℚ) ^ 2 + 25) := by
        unfold alphaQ; rw [if_neg (by omega), if_neg (by omega)]
        have h1 : ((n + 1 - 5 : ℕ) : ℚ) = (x : ℚ) + 10 := by
          exact_mod_cast (by omega : ((n + 1 - 5 : ℕ) : ℤ) = x + 10)
        rw [h1]; norm_num
        have hne : ((x + 10 : ℚ) ^ 2 + 25) ≠ 0 := by positivity
        field_simp; ring
      have hT45 : (T 5 : ℚ) / (T 4 : ℚ) = 51 / 19 := by
        rw [T_small_eq (by omega), T_small_eq (by omega)]; norm_num [ctSmall]
      have h11 : ((n + 1 - 4 : ℕ) : ℚ) = (x : ℚ) + 11 := by
        exact_mod_cast (by omega : ((n + 1 - 4 : ℕ) : ℤ) = x + 11)
      have h10 : ((n - 4 : ℕ) : ℚ) = (x : ℚ) + 10 := by
        exact_mod_cast (by omega : ((n - 4 : ℕ) : ℤ) = x + 10)
      apply hquad (17 * (x + 11 : ℚ) ^ 2 / 475)
        (17 * (x + 11 : ℚ) ^ 2 * (2 * x + 22) / (475 * (2 * x + 21)))
      · rw [hr_val, hT45, h11]; simp only [show (4 + 1 : ℕ) = 5 by rfl, Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_left hTr_lo_3 (show (0 : ℚ) ≤ ((x + 11 : ℚ) / 5) ^ 2 * (51 / 19) by positivity); linarith
      · rw [hr_val, hT45, h11]; rw [h10] at hTr_hi_L
        simp only [show (4 + 1 : ℕ) = 5 by rfl, Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_left hTr_hi_L (show (0 : ℚ) ≤ ((x + 11 : ℚ) / 5) ^ 2 * (51 / 19) by positivity)
        have hrew : ((x + 11 : ℚ) / 5) ^ 2 * (51 / 19) * ((2 * ((x : ℚ) + 10) + 2) / (3 * (2 * ((x : ℚ) + 10) + 1))) =
            17 * (x + 11 : ℚ) ^ 2 * (2 * x + 22) / (475 * (2 * x + 21)) := by
          have : 2 * (x : ℚ) + 21 ≠ 0 := by positivity
          field_simp; ring
        linarith
      · rw [ha4, hb5, hn_x]
        exact m_np1_quad_endpoint (by positivity) (by positivity) (by norm_num)
          (by exact_mod_cast poly_mnp1_k4_lo x hx)
      · rw [ha4, hb5, hn_x]
        exact m_np1_quad_endpoint (by positivity) (by positivity) (by positivity)
          (by exact_mod_cast poly_mnp1_k4_hi x hx)

private lemma diff2Coeff_m_np1 {n : ℕ} (hn : 14 ≤ n) : 0 ≤ diff2Coeff n (n + 1) := by
  suffices hq : (0 : ℚ) ≤ ((n + 1 : ℚ) ^ 2) * (diff2Coeff n (n + 1) : ℚ) by
    have hpos : (0 : ℚ) < (n + 1 : ℚ) ^ 2 := by positivity
    have h0 : (0 : ℚ) ≤ (diff2Coeff n (n + 1) : ℚ) := nonneg_of_mul_nonneg_right hq hpos
    exact_mod_cast h0
  rw [diff2Coeff_eq_sum_AU_BV le_rfl]
  push_cast
  rw [Finset.mul_sum]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  -- First sum: drop k = n + 1 where A = 0
  have hsumA : ∑ k ∈ Finset.range (n + 2), ((n + 1 : ℚ) ^ 2) * ((A n (n + 1) k : ℚ) * (U n (n + 1) k : ℚ)) =
      ∑ k ∈ Finset.range (n + 1), ((n + 2 : ℚ) ^ 2) * (Ym n k : ℚ) * (Ym n (k + 1) : ℚ) := by
    rw [Finset.sum_range_succ]
    have hlast : A n (n + 1) (n + 1) = 0 := by
      unfold A; rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]; simp
    rw [hlast]; simp only [Int.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have h := AU_eq_Ym_prod hkn
    have hq : ((n + 1 : ℚ) ^ 2) * ((A n (n + 1) k : ℚ) * (U n (n + 1) k : ℚ)) =
        ((n + 2 : ℚ) ^ 2) * ((Ym n k : ℚ) * (Ym n (k + 1) : ℚ)) := by exact_mod_cast h
    linarith
  -- Second sum: telescope with alphaQ
  have hsumB : ∑ k ∈ Finset.range (n + 2), ((n + 1 : ℚ) ^ 2) * ((B n (n + 1) k : ℚ) * (V n (n + 1) k : ℚ)) =
      ∑ k ∈ Finset.range (n + 1), ((n + 1 : ℚ) ^ 2) *
        (alphaQ n k * (Ym n k : ℚ) ^ 2 + (1 - alphaQ n (k + 1)) * (Ym n (k + 1) : ℚ) ^ 2) := by
    have h1 : ∀ k ∈ Finset.range (n + 2),
        ((B n (n + 1) k : ℚ) * (V n (n + 1) k : ℚ)) = (Ym n k : ℚ) ^ 2 := by
      intro k hk
      have h := BV_eq_Ym_sq (by have := Finset.mem_range.mp hk; omega : k ≤ n + 1)
      have hq : (B n (n + 1) k : ℚ) * (V n (n + 1) k : ℚ) = (Ym n k : ℚ) * (Ym n k : ℚ) := by
        exact_mod_cast h
      rw [sq]; exact hq
    rw [Finset.sum_congr rfl fun k hk => by rw [h1 k hk], ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    -- ∑_{k=0}^{n+1} Y_k^2 = ∑_{k=0}^n (alpha_k Y_k^2 + (1 - alpha_{k+1}) Y_{k+1}^2)
    rw [Finset.sum_add_distrib]
    have hshift : ∑ k ∈ Finset.range (n + 1), (1 - alphaQ n (k + 1)) * (Ym n (k + 1) : ℚ) ^ 2 =
        ∑ k ∈ Finset.range (n + 2), (1 - alphaQ n k) * (Ym n k : ℚ) ^ 2 := by
      symm
      rw [Finset.sum_range_succ', alphaQ_zero n (by omega)]
      simp
    have hpad : ∑ k ∈ Finset.range (n + 1), alphaQ n k * (Ym n k : ℚ) ^ 2 =
        ∑ k ∈ Finset.range (n + 2), alphaQ n k * (Ym n k : ℚ) ^ 2 := by
      symm
      rw [Finset.sum_range_succ, alphaQ_last n (by omega)]
      simp
    rw [hshift, hpad, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsumA, hsumB, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun k hk => ?_
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  by_cases hhalf : 2 * k ≤ n
  · exact m_np1_term_nonneg_le_half hn hhalf
  · have hsym := m_np1_term_nonneg_le_half (n := n) (k := n - k) hn (by omega)
    have hy1 : Ym n (n - k) = Ym n (k + 1) := by
      rw [← Ym_symm (by omega : k + 1 ≤ n + 1), show n + 1 - (k + 1) = n - k by omega]
    have hy2 : Ym n (n - k + 1) = Ym n k := by
      rw [show n - k + 1 = n + 1 - k by omega, Ym_symm (by omega : k ≤ n + 1)]
    have ha1 : alphaQ n (n - k) = 1 - alphaQ n (k + 1) := by
      rw [show n - k = n + 1 - (k + 1) by omega, alphaQ_symm (by omega) (by omega)]
    have ha2 : 1 - alphaQ n (n - k + 1) = alphaQ n k := by
      rw [show n - k + 1 = n + 1 - k by omega, alphaQ_symm (by omega) (by omega)]; ring
    rw [hy1, hy2, ha1, ha2] at hsym
    linarith

/-! ### Part 3D: Direct concave quadratic proofs for m = 4 and m = 5 (n >= 14) -/

private lemma T_lin_2 (b : ℕ) :
    ((b : ℤ) + 2) * T (b + 2) = (3 + 2 * (b : ℤ)) * T (b + 1) + (3 + 3 * (b : ℤ)) * T b := by
  have h := T_recurrence (b + 1) (by omega)
  rw [show b + 1 - 1 = b by omega] at h
  push_cast at h; linarith

private lemma T_lin_3 (b : ℕ) :
    ((b : ℤ) + 2) * ((b : ℤ) + 3) * T (b + 3) =
      (27 + 28 * (b : ℤ) + 7 * (b : ℤ) ^ 2) * T (b + 1) +
      (15 + 21 * (b : ℤ) + 6 * (b : ℤ) ^ 2) * T b := by
  have h2 := T_lin_2 b
  have h3 := T_recurrence (b + 2) (by omega)
  rw [show b + 2 - 1 = b + 1 by omega] at h3
  push_cast at h3
  linear_combination ((b : ℤ) + 2) * h3 + (2 * (b : ℤ) + 5) * h2

private lemma T_lin_4 (b : ℕ) :
    ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * T (b + 4) =
      (270 + 358 * (b : ℤ) + 150 * (b : ℤ) ^ 2 + 20 * (b : ℤ) ^ 3) * T (b + 1) +
      (186 + 312 * (b : ℤ) + 147 * (b : ℤ) ^ 2 + 21 * (b : ℤ) ^ 3) * T b := by
  have h2 := T_lin_2 b; have h3 := T_lin_3 b
  have h4 := T_recurrence (b + 3) (by omega)
  rw [show b + 3 - 1 = b + 2 by omega] at h4
  push_cast at h4
  linear_combination ((b : ℤ) + 2) * ((b : ℤ) + 3) * h4 + (2 * (b : ℤ) + 7) * h3 +
    3 * ((b : ℤ) + 3) * ((b : ℤ) + 3) * h2

private lemma T_lin_5 (b : ℕ) :
    ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * T (b + 5) =
      (3726 + 5754 * (b : ℤ) + 3155 * (b : ℤ) ^ 2 + 732 * (b : ℤ) ^ 3 + 61 * (b : ℤ) ^ 4) * T (b + 1) +
      (2394 + 4548 * (b : ℤ) + 2784 * (b : ℤ) ^ 2 + 690 * (b : ℤ) ^ 3 + 60 * (b : ℤ) ^ 4) * T b := by
  have h3 := T_lin_3 b; have h4 := T_lin_4 b
  have h5 := T_recurrence (b + 4) (by omega)
  rw [show b + 4 - 1 = b + 3 by omega] at h5
  push_cast at h5
  linear_combination ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * h5 +
    (2 * (b : ℤ) + 9) * h4 + 3 * ((b : ℤ) + 4) * ((b : ℤ) + 4) * h3

private lemma T_lin_6 (b : ℕ) :
    ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * ((b : ℤ) + 6) * T (b + 6) =
      (61236 + 105696 * (b : ℤ) + 69013 * (b : ℤ) ^ 2 + 21436 * (b : ℤ) ^ 3 +
        3185 * (b : ℤ) ^ 4 + 182 * (b : ℤ) ^ 5) * T (b + 1) +
      (40284 + 83796 * (b : ℤ) + 60663 * (b : ℤ) ^ 2 + 20079 * (b : ℤ) ^ 3 +
        3111 * (b : ℤ) ^ 4 + 183 * (b : ℤ) ^ 5) * T b := by
  have h4 := T_lin_4 b; have h5 := T_lin_5 b
  have h6 := T_recurrence (b + 5) (by omega)
  rw [show b + 5 - 1 = b + 4 by omega] at h6
  push_cast at h6
  linear_combination ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * h6 +
    (2 * (b : ℤ) + 11) * h5 + 3 * ((b : ℤ) + 5) * ((b : ℤ) + 5) * h4

private lemma T_lin_7 (b : ℕ) :
    ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * ((b : ℤ) + 6) * ((b : ℤ) + 7) * T (b + 7) =
      (1198476 + 2252088 * (b : ℤ) + 1667623 * (b : ℤ) ^ 2 + 626592 * (b : ℤ) ^ 3 +
        126682 * (b : ℤ) ^ 4 + 13128 * (b : ℤ) ^ 5 + 547 * (b : ℤ) ^ 6) * T (b + 1) +
      (782244 + 1747284 * (b : ℤ) + 1427793 * (b : ℤ) ^ 2 + 570741 * (b : ℤ) ^ 3 +
        120273 * (b : ℤ) ^ 4 + 12831 * (b : ℤ) ^ 5 + 546 * (b : ℤ) ^ 6) * T b := by
  have h5 := T_lin_5 b; have h6 := T_lin_6 b
  have h7 := T_recurrence (b + 6) (by omega)
  rw [show b + 6 - 1 = b + 5 by omega] at h7
  push_cast at h7
  linear_combination ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * ((b : ℤ) + 6) * h7 +
    (2 * (b : ℤ) + 13) * h6 + 3 * ((b : ℤ) + 6) * ((b : ℤ) + 6) * h5

private lemma T_lin_8 (b : ℕ) :
    ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * ((b : ℤ) + 6) *
        ((b : ℤ) + 7) * ((b : ℤ) + 8) * T (b + 8) =
      (26978832 + 54287496 * (b : ℤ) + 44286372 * (b : ℤ) ^ 2 + 19100852 * (b : ℤ) ^ 3 +
        4728960 * (b : ℤ) ^ 4 + 675116 * (b : ℤ) ^ 5 + 51660 * (b : ℤ) ^ 6 + 1640 * (b : ℤ) ^ 7) * T (b + 1) +
      (17655408 + 41783688 * (b : ℤ) + 37469208 * (b : ℤ) ^ 2 + 17167548 * (b : ℤ) ^ 3 +
        4428201 * (b : ℤ) ^ 4 + 650811 * (b : ℤ) ^ 5 + 50871 * (b : ℤ) ^ 6 + 1641 * (b : ℤ) ^ 7) * T b := by
  have h6 := T_lin_6 b; have h7 := T_lin_7 b
  have h8 := T_recurrence (b + 7) (by omega)
  rw [show b + 7 - 1 = b + 6 by omega] at h8
  push_cast at h8
  linear_combination ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) *
      ((b : ℤ) + 6) * ((b : ℤ) + 7) * h8 +
    (2 * (b : ℤ) + 15) * h7 + 3 * ((b : ℤ) + 7) * ((b : ℤ) + 7) * h6

private lemma T_lin_2_Q (b : ℕ) :
    (OMA.S_mo_491563.centralTrinomial (b + 2) : ℚ) =
      ((3 + 2 * (b : ℚ)) * (OMA.S_mo_491563.centralTrinomial (b + 1) : ℚ) +
       (3 + 3 * (b : ℚ)) * (OMA.S_mo_491563.centralTrinomial b : ℚ)) / ((b : ℚ) + 2) := by
  have hq := congrArg (Int.cast : ℤ → ℚ) (T_lin_2 b)
  unfold T at hq; push_cast at hq
  exact eq_div_of_mul_eq (by positivity) (by linarith)

private lemma T_lin_3_Q (b : ℕ) :
    (OMA.S_mo_491563.centralTrinomial (b + 3) : ℚ) =
      ((27 + 28 * (b : ℚ) + 7 * (b : ℚ) ^ 2) * (OMA.S_mo_491563.centralTrinomial (b + 1) : ℚ) +
       (15 + 21 * (b : ℚ) + 6 * (b : ℚ) ^ 2) * (OMA.S_mo_491563.centralTrinomial b : ℚ)) /
      (((b : ℚ) + 2) * ((b : ℚ) + 3)) := by
  have hq := congrArg (Int.cast : ℤ → ℚ) (T_lin_3 b)
  unfold T at hq; push_cast at hq
  exact eq_div_of_mul_eq (by positivity) (by linarith)

private lemma T_lin_4_Q (b : ℕ) :
    (OMA.S_mo_491563.centralTrinomial (b + 4) : ℚ) =
      ((270 + 358 * (b : ℚ) + 150 * (b : ℚ) ^ 2 + 20 * (b : ℚ) ^ 3) * (OMA.S_mo_491563.centralTrinomial (b + 1) : ℚ) +
       (186 + 312 * (b : ℚ) + 147 * (b : ℚ) ^ 2 + 21 * (b : ℚ) ^ 3) * (OMA.S_mo_491563.centralTrinomial b : ℚ)) /
      (((b : ℚ) + 2) * ((b : ℚ) + 3) * ((b : ℚ) + 4)) := by
  have hq := congrArg (Int.cast : ℤ → ℚ) (T_lin_4 b)
  unfold T at hq; push_cast at hq
  exact eq_div_of_mul_eq (by positivity) (by linarith)

private lemma T_lin_5_Q (b : ℕ) :
    (OMA.S_mo_491563.centralTrinomial (b + 5) : ℚ) =
      ((3726 + 5754 * (b : ℚ) + 3155 * (b : ℚ) ^ 2 + 732 * (b : ℚ) ^ 3 + 61 * (b : ℚ) ^ 4) *
         (OMA.S_mo_491563.centralTrinomial (b + 1) : ℚ) +
       (2394 + 4548 * (b : ℚ) + 2784 * (b : ℚ) ^ 2 + 690 * (b : ℚ) ^ 3 + 60 * (b : ℚ) ^ 4) *
         (OMA.S_mo_491563.centralTrinomial b : ℚ)) /
      (((b : ℚ) + 2) * ((b : ℚ) + 3) * ((b : ℚ) + 4) * ((b : ℚ) + 5)) := by
  have hq := congrArg (Int.cast : ℤ → ℚ) (T_lin_5 b)
  unfold T at hq; push_cast at hq
  exact eq_div_of_mul_eq (by positivity) (by linarith)

private lemma T_lin_6_Q (b : ℕ) :
    (OMA.S_mo_491563.centralTrinomial (b + 6) : ℚ) =
      ((61236 + 105696 * (b : ℚ) + 69013 * (b : ℚ) ^ 2 + 21436 * (b : ℚ) ^ 3 +
          3185 * (b : ℚ) ^ 4 + 182 * (b : ℚ) ^ 5) * (OMA.S_mo_491563.centralTrinomial (b + 1) : ℚ) +
       (40284 + 83796 * (b : ℚ) + 60663 * (b : ℚ) ^ 2 + 20079 * (b : ℚ) ^ 3 +
          3111 * (b : ℚ) ^ 4 + 183 * (b : ℚ) ^ 5) * (OMA.S_mo_491563.centralTrinomial b : ℚ)) /
      (((b : ℚ) + 2) * ((b : ℚ) + 3) * ((b : ℚ) + 4) * ((b : ℚ) + 5) * ((b : ℚ) + 6)) := by
  have hq := congrArg (Int.cast : ℤ → ℚ) (T_lin_6 b)
  unfold T at hq; push_cast at hq
  exact eq_div_of_mul_eq (by positivity) (by linarith)

private lemma T_lin_7_Q (b : ℕ) :
    (OMA.S_mo_491563.centralTrinomial (b + 7) : ℚ) =
      ((1198476 + 2252088 * (b : ℚ) + 1667623 * (b : ℚ) ^ 2 + 626592 * (b : ℚ) ^ 3 +
          126682 * (b : ℚ) ^ 4 + 13128 * (b : ℚ) ^ 5 + 547 * (b : ℚ) ^ 6) *
         (OMA.S_mo_491563.centralTrinomial (b + 1) : ℚ) +
       (782244 + 1747284 * (b : ℚ) + 1427793 * (b : ℚ) ^ 2 + 570741 * (b : ℚ) ^ 3 +
          120273 * (b : ℚ) ^ 4 + 12831 * (b : ℚ) ^ 5 + 546 * (b : ℚ) ^ 6) *
         (OMA.S_mo_491563.centralTrinomial b : ℚ)) /
      (((b : ℚ) + 2) * ((b : ℚ) + 3) * ((b : ℚ) + 4) * ((b : ℚ) + 5) * ((b : ℚ) + 6) * ((b : ℚ) + 7)) := by
  have hq := congrArg (Int.cast : ℤ → ℚ) (T_lin_7 b)
  unfold T at hq; push_cast at hq
  exact eq_div_of_mul_eq (by positivity) (by linarith)

private lemma T_lin_8_Q (b : ℕ) :
    (OMA.S_mo_491563.centralTrinomial (b + 8) : ℚ) =
      ((26978832 + 54287496 * (b : ℚ) + 44286372 * (b : ℚ) ^ 2 + 19100852 * (b : ℚ) ^ 3 +
          4728960 * (b : ℚ) ^ 4 + 675116 * (b : ℚ) ^ 5 + 51660 * (b : ℚ) ^ 6 + 1640 * (b : ℚ) ^ 7) *
         (OMA.S_mo_491563.centralTrinomial (b + 1) : ℚ) +
       (17655408 + 41783688 * (b : ℚ) + 37469208 * (b : ℚ) ^ 2 + 17167548 * (b : ℚ) ^ 3 +
          4428201 * (b : ℚ) ^ 4 + 650811 * (b : ℚ) ^ 5 + 50871 * (b : ℚ) ^ 6 + 1641 * (b : ℚ) ^ 7) *
         (OMA.S_mo_491563.centralTrinomial b : ℚ)) /
      (((b : ℚ) + 2) * ((b : ℚ) + 3) * ((b : ℚ) + 4) * ((b : ℚ) + 5) * ((b : ℚ) + 6) * ((b : ℚ) + 7) *
        ((b : ℚ) + 8)) := by
  have hq := congrArg (Int.cast : ℤ → ℚ) (T_lin_8 b)
  unfold T at hq; push_cast at hq
  exact eq_div_of_mul_eq (by positivity) (by linarith)

private lemma choose_Q_0 (n : ℕ) : (n.choose 0 : ℚ) = 1 := by simp

private lemma choose_Q_1 (n : ℕ) : (n.choose 1 : ℚ) = (n : ℚ) := by simp

private lemma choose_Q_succ_step {n k : ℕ} (hk : k ≤ n) :
    ((k + 1 : ℚ)) * (n.choose (k + 1) : ℚ) = ((n : ℚ) - (k : ℚ)) * (n.choose k : ℚ) := by
  have h := Nat.choose_succ_right_eq n k
  have hq : ((n.choose k * (n - k) : ℕ) : ℚ) = ((n.choose (k + 1) * (k + 1) : ℕ) : ℚ) := by
    exact_mod_cast h.symm
  push_cast [Nat.cast_sub hk] at hq
  linarith

private lemma choose_Q_2 {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have h := choose_Q_succ_step (n := n) (k := 1) (by omega)
  rw [choose_Q_1] at h; push_cast at h; linarith

private lemma choose_Q_3 {n : ℕ} (hn : 3 ≤ n) :
    (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  have h := choose_Q_succ_step (n := n) (k := 2) (by omega)
  rw [choose_Q_2 (by omega)] at h; push_cast at h; linarith

private lemma choose_Q_4 {n : ℕ} (hn : 4 ≤ n) :
    (n.choose 4 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 := by
  have h := choose_Q_succ_step (n := n) (k := 3) (by omega)
  rw [choose_Q_3 (by omega)] at h; push_cast at h; linarith

private lemma choose_Q_5 {n : ℕ} (hn : 5 ≤ n) :
    (n.choose 5 : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / 120 := by
  have h := choose_Q_succ_step (n := n) (k := 4) (by omega)
  rw [choose_Q_4 (by omega)] at h; push_cast at h; linarith

private lemma choose_Q_6 {n : ℕ} (hn : 6 ≤ n) :
    (n.choose 6 : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) / 720 := by
  have h := choose_Q_succ_step (n := n) (k := 5) (by omega)
  rw [choose_Q_5 (by omega)] at h; push_cast at h; linarith

private lemma choose_Q_7 {n : ℕ} (hn : 7 ≤ n) :
    (n.choose 7 : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) *
        ((n : ℚ) - 6) / 5040 := by
  have h := choose_Q_succ_step (n := n) (k := 6) (by omega)
  rw [choose_Q_6 (by omega)] at h; push_cast at h; linarith

private lemma choose_Q_8 {n : ℕ} (hn : 8 ≤ n) :
    (n.choose 8 : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) *
        ((n : ℚ) - 6) * ((n : ℚ) - 7) / 40320 := by
  have h := choose_Q_succ_step (n := n) (k := 7) (by omega)
  rw [choose_Q_7 (by omega)] at h; push_cast at h; linarith

private lemma T_ratio_Q_bounds {b : ℕ} (hb : 5 ≤ b) :
    3 * (2 * (b : ℚ) + 1) / (2 * (b : ℚ) + 2) ≤ (T (b + 1) : ℚ) / (T b : ℚ) ∧
    (T (b + 1) : ℚ) / (T b : ℚ) ≤ 3 * (2 * (b : ℚ) + 2) / (2 * (b : ℚ) + 3) := by
  have hTb : (0 : ℚ) < (T b : ℚ) := by exact_mod_cast T_pos b
  have hbnd := T_ratio_bounds b hb
  constructor
  · rw [div_le_div_iff₀ (by positivity) hTb]
    have hq : 3 * (2 * (b : ℚ) + 1) * (T b : ℚ) ≤ (2 * (b : ℚ) + 2) * (T (b + 1) : ℚ) := by
      exact_mod_cast hbnd.1
    linarith
  · rw [div_le_div_iff₀ hTb (by positivity)]
    have hq : (2 * (b : ℚ) + 3) * (T (b + 1) : ℚ) ≤ 3 * (2 * (b : ℚ) + 2) * (T b : ℚ) := by
      exact_mod_cast hbnd.2
    linarith

private lemma diff2Coeff_m4 {n : ℕ} (hn : 14 ≤ n) : 0 ≤ diff2Coeff n 4 := by
  let x : ℤ := (n : ℤ) - 14
  have hx : 0 ≤ x := by omega
  have hxQ : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  let b : ℕ := n - 4
  have hb5 : 5 ≤ b := by omega
  have hTb_pos : (0 : ℚ) < (T b : ℚ) := by exact_mod_cast T_pos b
  have hTb_ne : (T b : ℚ) ≠ 0 := ne_of_gt hTb_pos
  have hb_eq : (b : ℚ) = (x : ℚ) + 10 := by exact_mod_cast (by omega : (b : ℤ) = x + 10)
  have hn_eq : (n : ℚ) = (x : ℚ) + 14 := by push_cast [x]; ring
  let D4 : ℚ := 24 * ((x : ℚ) + 12) * ((x : ℚ) + 13) * ((x : ℚ) + 14) * ((x : ℚ) + 15) * ((x : ℚ) + 16)
  have hD4_pos : (0 : ℚ) < D4 := by positivity
  suffices hq : (0 : ℚ) ≤ D4 ^ 2 * (diff2Coeff n 4 : ℚ) by
    have h0 : (0 : ℚ) ≤ (diff2Coeff n 4 : ℚ) := nonneg_of_mul_nonneg_right hq (sq_pos_of_pos hD4_pos)
    exact_mod_cast h0
  have hquad_eq : D4 ^ 2 * (diff2Coeff n 4 : ℚ) =
      (directM4Qa x : ℚ) * (T (b + 1) : ℚ) ^ 2 +
      (directM4Qb x : ℚ) * (T (b + 1) : ℚ) * (T b : ℚ) +
      (directM4Qc x : ℚ) * (T b : ℚ) ^ 2 := by
    rw [diff2Coeff_eq_sum_AU_BV (by omega)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    unfold A B U V
    simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      show 4 - 4 = 0 by rfl, show n + 2 - 4 + 0 = b + 2 by omega, show n + 2 - 4 + 1 = b + 3 by omega,
      show n + 2 - 4 + 2 = b + 4 by omega, show n + 2 - 4 + 3 = b + 5 by omega,
      show n + 2 - 4 + 4 = b + 6 by omega, show n + 1 - 4 + 0 = b + 1 by omega,
      show n + 1 - 4 + 1 = b + 2 by omega, show n + 1 - 4 + 2 = b + 3 by omega,
      show n + 1 - 4 + 3 = b + 4 by omega, show n + 1 - 4 + 4 = b + 5 by omega]
    simp only [show n + 1 - 1 = b + 4 by omega, show n + 1 - 2 = b + 3 by omega,
      show n + 1 - 3 = b + 2 by omega, show n + 1 - 4 = b + 1 by omega,
      show n - 1 = b + 3 by omega, show n - 2 = b + 2 by omega, show n - 3 = b + 1 by omega,
      show n - 4 = b by omega]
    rw [show T (n + 1) = T (b + 5) by congr 1; omega, show T n = T (b + 4) by congr 1; omega]
    have hTs0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
    have hTs1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
    have hTs2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
    have hTs3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
    have hTs4 : T 4 = 19 := by rw [T_small_eq (by omega)]; rfl
    rw [hTs0, hTs1, hTs2, hTs3, hTs4]
    unfold T
    push_cast
    rw [choose_Q_0, choose_Q_1, choose_Q_2 (by omega), choose_Q_3 (by omega), choose_Q_4 (by omega),
      choose_Q_0, choose_Q_1, choose_Q_2 (by omega), choose_Q_3 (by omega), choose_Q_4 (by omega),
      choose_Q_0, choose_Q_1, choose_Q_2 (by omega), choose_Q_3 (by omega), choose_Q_4 (by omega)]
    rw [T_lin_6_Q b, T_lin_5_Q b, T_lin_4_Q b, T_lin_3_Q b, T_lin_2_Q b]
    push_cast
    rw [hb_eq, hn_eq]
    unfold directM4Qa directM4Qb directM4Qc
    push_cast
    simp only [D4]
    have hne1 : (x : ℚ) + 12 ≠ 0 := by positivity
    have hne2 : (x : ℚ) + 13 ≠ 0 := by positivity
    have hne3 : (x : ℚ) + 14 ≠ 0 := by positivity
    have hne4 : (x : ℚ) + 15 ≠ 0 := by positivity
    have hne5 : (x : ℚ) + 16 ≠ 0 := by positivity
    have hne1' : (x : ℚ) + 10 + 2 ≠ 0 := by linarith
    have hne2' : (x : ℚ) + 10 + 3 ≠ 0 := by linarith
    have hne3' : (x : ℚ) + 10 + 4 ≠ 0 := by linarith
    have hne4' : (x : ℚ) + 10 + 5 ≠ 0 := by linarith
    have hne5' : (x : ℚ) + 10 + 6 ≠ 0 := by linarith
    field_simp
    ring
  rw [hquad_eq]
  let r : ℚ := (T (b + 1) : ℚ) / (T b : ℚ)
  have hr_eq : (T (b + 1) : ℚ) = r * (T b : ℚ) := by dsimp [r]; rw [div_mul_cancel₀ _ hTb_ne]
  have hfac : (directM4Qa x : ℚ) * (T (b + 1) : ℚ) ^ 2 +
      (directM4Qb x : ℚ) * (T (b + 1) : ℚ) * (T b : ℚ) +
      (directM4Qc x : ℚ) * (T b : ℚ) ^ 2 =
      (T b : ℚ) ^ 2 * ((directM4Qa x : ℚ) * r ^ 2 + (directM4Qb x : ℚ) * r + (directM4Qc x : ℚ)) := by
    rw [hr_eq]; ring
  rw [hfac]
  refine mul_nonneg (sq_nonneg _) ?_
  have hbnd := T_ratio_Q_bounds hb5
  rw [hb_eq] at hbnd
  have hqa_le : (directM4Qa x : ℚ) ≤ 0 := by
    have h : (0 : ℚ) ≤ -(directM4Qa x : ℚ) := by exact_mod_cast poly_direct_m4_concave x hx
    linarith
  apply concave_poly_on_interval hqa_le hbnd.1 hbnd.2
  · have hp : (0 : ℚ) ≤ (directM4Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 1)) ^ 2 +
        (directM4Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 1)) * (2 * ((x : ℚ) + 10) + 2) +
        (directM4Qc x : ℚ) * (2 * ((x : ℚ) + 10) + 2) ^ 2 := by
      exact_mod_cast poly_direct_m4_fL x hx
    have hden : (0 : ℚ) < (2 * ((x : ℚ) + 10) + 2) ^ 2 := by positivity
    have hrew : (directM4Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 1) / (2 * ((x : ℚ) + 10) + 2)) ^ 2 +
        (directM4Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 1) / (2 * ((x : ℚ) + 10) + 2)) +
        (directM4Qc x : ℚ) =
        ((directM4Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 1)) ^ 2 +
         (directM4Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 1)) * (2 * ((x : ℚ) + 10) + 2) +
         (directM4Qc x : ℚ) * (2 * ((x : ℚ) + 10) + 2) ^ 2) / (2 * ((x : ℚ) + 10) + 2) ^ 2 := by
      field_simp
    rw [hrew]; exact div_nonneg hp (le_of_lt hden)
  · have hp : (0 : ℚ) ≤ (directM4Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 2)) ^ 2 +
        (directM4Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 2)) * (2 * ((x : ℚ) + 10) + 3) +
        (directM4Qc x : ℚ) * (2 * ((x : ℚ) + 10) + 3) ^ 2 := by
      exact_mod_cast poly_direct_m4_fU x hx
    have hden : (0 : ℚ) < (2 * ((x : ℚ) + 10) + 3) ^ 2 := by positivity
    have hrew : (directM4Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 2) / (2 * ((x : ℚ) + 10) + 3)) ^ 2 +
        (directM4Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 2) / (2 * ((x : ℚ) + 10) + 3)) +
        (directM4Qc x : ℚ) =
        ((directM4Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 2)) ^ 2 +
         (directM4Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 10) + 2)) * (2 * ((x : ℚ) + 10) + 3) +
         (directM4Qc x : ℚ) * (2 * ((x : ℚ) + 10) + 3) ^ 2) / (2 * ((x : ℚ) + 10) + 3) ^ 2 := by
      field_simp
    rw [hrew]; exact div_nonneg hp (le_of_lt hden)

private lemma diff2Coeff_m5 {n : ℕ} (hn : 14 ≤ n) : 0 ≤ diff2Coeff n 5 := by
  let x : ℤ := (n : ℤ) - 14
  have hx : 0 ≤ x := by omega
  have hxQ : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  let b : ℕ := n - 5
  have hb5 : 5 ≤ b := by omega
  have hTb_pos : (0 : ℚ) < (T b : ℚ) := by exact_mod_cast T_pos b
  have hTb_ne : (T b : ℚ) ≠ 0 := ne_of_gt hTb_pos
  have hb_eq : (b : ℚ) = (x : ℚ) + 9 := by exact_mod_cast (by omega : (b : ℤ) = x + 9)
  have hn_eq : (n : ℚ) = (x : ℚ) + 14 := by push_cast [x]; ring
  let D5 : ℚ := 120 * ((x : ℚ) + 11) * ((x : ℚ) + 12) * ((x : ℚ) + 13) * ((x : ℚ) + 14) *
    ((x : ℚ) + 15) * ((x : ℚ) + 16)
  have hD5_pos : (0 : ℚ) < D5 := by positivity
  suffices hq : (0 : ℚ) ≤ D5 ^ 2 * (diff2Coeff n 5 : ℚ) by
    have h0 : (0 : ℚ) ≤ (diff2Coeff n 5 : ℚ) := nonneg_of_mul_nonneg_right hq (sq_pos_of_pos hD5_pos)
    exact_mod_cast h0
  have hquad_eq : D5 ^ 2 * (diff2Coeff n 5 : ℚ) =
      (directM5Qa x : ℚ) * (T (b + 1) : ℚ) ^ 2 +
      (directM5Qb x : ℚ) * (T (b + 1) : ℚ) * (T b : ℚ) +
      (directM5Qc x : ℚ) * (T b : ℚ) ^ 2 := by
    rw [diff2Coeff_eq_sum_AU_BV (by omega)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    unfold A B U V
    simp only [Nat.sub_zero, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl,
      show 5 - 4 = 1 by rfl, show 5 - 5 = 0 by rfl,
      show n + 2 - 5 + 0 = b + 2 by omega, show n + 2 - 5 + 1 = b + 3 by omega,
      show n + 2 - 5 + 2 = b + 4 by omega, show n + 2 - 5 + 3 = b + 5 by omega,
      show n + 2 - 5 + 4 = b + 6 by omega, show n + 2 - 5 + 5 = b + 7 by omega,
      show n + 1 - 5 + 0 = b + 1 by omega, show n + 1 - 5 + 1 = b + 2 by omega,
      show n + 1 - 5 + 2 = b + 3 by omega, show n + 1 - 5 + 3 = b + 4 by omega,
      show n + 1 - 5 + 4 = b + 5 by omega, show n + 1 - 5 + 5 = b + 6 by omega]
    simp only [show n + 1 - 1 = b + 5 by omega, show n + 1 - 2 = b + 4 by omega,
      show n + 1 - 3 = b + 3 by omega, show n + 1 - 4 = b + 2 by omega,
      show n + 1 - 5 = b + 1 by omega,
      show n - 1 = b + 4 by omega, show n - 2 = b + 3 by omega, show n - 3 = b + 2 by omega,
      show n - 4 = b + 1 by omega, show n - 5 = b by omega]
    rw [show T (n + 1) = T (b + 6) by congr 1; omega, show T n = T (b + 5) by congr 1; omega]
    have hTs0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
    have hTs1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
    have hTs2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
    have hTs3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
    have hTs4 : T 4 = 19 := by rw [T_small_eq (by omega)]; rfl
    have hTs5 : T 5 = 51 := by rw [T_small_eq (by omega)]; rfl
    rw [hTs0, hTs1, hTs2, hTs3, hTs4, hTs5]
    unfold T
    push_cast
    rw [choose_Q_0, choose_Q_1, choose_Q_2 (by omega), choose_Q_3 (by omega), choose_Q_4 (by omega), choose_Q_5 (by omega),
      choose_Q_0, choose_Q_1, choose_Q_2 (by omega), choose_Q_3 (by omega), choose_Q_4 (by omega), choose_Q_5 (by omega),
      choose_Q_0, choose_Q_1, choose_Q_2 (by omega), choose_Q_3 (by omega), choose_Q_4 (by omega), choose_Q_5 (by omega)]
    rw [T_lin_7_Q b, T_lin_6_Q b, T_lin_5_Q b, T_lin_4_Q b, T_lin_3_Q b, T_lin_2_Q b]
    push_cast
    rw [hb_eq, hn_eq]
    unfold directM5Qa directM5Qb directM5Qc
    push_cast
    simp only [D5]
    have hne0 : (x : ℚ) + 11 ≠ 0 := by positivity
    have hne1 : (x : ℚ) + 12 ≠ 0 := by positivity
    have hne2 : (x : ℚ) + 13 ≠ 0 := by positivity
    have hne3 : (x : ℚ) + 14 ≠ 0 := by positivity
    have hne4 : (x : ℚ) + 15 ≠ 0 := by positivity
    have hne5 : (x : ℚ) + 16 ≠ 0 := by positivity
    have hne0' : (x : ℚ) + 9 + 2 ≠ 0 := by linarith
    have hne1' : (x : ℚ) + 9 + 3 ≠ 0 := by linarith
    have hne2' : (x : ℚ) + 9 + 4 ≠ 0 := by linarith
    have hne3' : (x : ℚ) + 9 + 5 ≠ 0 := by linarith
    have hne4' : (x : ℚ) + 9 + 6 ≠ 0 := by linarith
    have hne5' : (x : ℚ) + 9 + 7 ≠ 0 := by linarith
    field_simp
    ring
  rw [hquad_eq]
  let r : ℚ := (T (b + 1) : ℚ) / (T b : ℚ)
  have hr_eq : (T (b + 1) : ℚ) = r * (T b : ℚ) := by dsimp [r]; rw [div_mul_cancel₀ _ hTb_ne]
  have hfac : (directM5Qa x : ℚ) * (T (b + 1) : ℚ) ^ 2 +
      (directM5Qb x : ℚ) * (T (b + 1) : ℚ) * (T b : ℚ) +
      (directM5Qc x : ℚ) * (T b : ℚ) ^ 2 =
      (T b : ℚ) ^ 2 * ((directM5Qa x : ℚ) * r ^ 2 + (directM5Qb x : ℚ) * r + (directM5Qc x : ℚ)) := by
    rw [hr_eq]; ring
  rw [hfac]
  refine mul_nonneg (sq_nonneg _) ?_
  have hbnd := T_ratio_Q_bounds hb5
  rw [hb_eq] at hbnd
  have hqa_le : (directM5Qa x : ℚ) ≤ 0 := by
    have h : (0 : ℚ) ≤ -(directM5Qa x : ℚ) := by exact_mod_cast poly_direct_m5_concave x hx
    linarith
  apply concave_poly_on_interval hqa_le hbnd.1 hbnd.2
  · have hp : (0 : ℚ) ≤ (directM5Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 1)) ^ 2 +
        (directM5Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 1)) * (2 * ((x : ℚ) + 9) + 2) +
        (directM5Qc x : ℚ) * (2 * ((x : ℚ) + 9) + 2) ^ 2 := by
      exact_mod_cast poly_direct_m5_fL x hx
    have hden : (0 : ℚ) < (2 * ((x : ℚ) + 9) + 2) ^ 2 := by positivity
    have hrew : (directM5Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 1) / (2 * ((x : ℚ) + 9) + 2)) ^ 2 +
        (directM5Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 1) / (2 * ((x : ℚ) + 9) + 2)) +
        (directM5Qc x : ℚ) =
        ((directM5Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 1)) ^ 2 +
         (directM5Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 1)) * (2 * ((x : ℚ) + 9) + 2) +
         (directM5Qc x : ℚ) * (2 * ((x : ℚ) + 9) + 2) ^ 2) / (2 * ((x : ℚ) + 9) + 2) ^ 2 := by
      field_simp
    rw [hrew]; exact div_nonneg hp (le_of_lt hden)
  · have hp : (0 : ℚ) ≤ (directM5Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 2)) ^ 2 +
        (directM5Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 2)) * (2 * ((x : ℚ) + 9) + 3) +
        (directM5Qc x : ℚ) * (2 * ((x : ℚ) + 9) + 3) ^ 2 := by
      exact_mod_cast poly_direct_m5_fU x hx
    have hden : (0 : ℚ) < (2 * ((x : ℚ) + 9) + 3) ^ 2 := by positivity
    have hrew : (directM5Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 2) / (2 * ((x : ℚ) + 9) + 3)) ^ 2 +
        (directM5Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 2) / (2 * ((x : ℚ) + 9) + 3)) +
        (directM5Qc x : ℚ) =
        ((directM5Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 2)) ^ 2 +
         (directM5Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 9) + 2)) * (2 * ((x : ℚ) + 9) + 3) +
         (directM5Qc x : ℚ) * (2 * ((x : ℚ) + 9) + 3) ^ 2) / (2 * ((x : ℚ) + 9) + 3) ^ 2 := by
      field_simp
    rw [hrew]; exact div_nonneg hp (le_of_lt hden)

/-! ### Part 3E: Exact 2-step Centered Zeilberger Identity (1 <= m <= n) -/

private def wZ (n m k : ℤ) : ℤ := (2 * (n + 1) * k - m * n) ^ 2

private def CZ (n m : ℤ) : ℤ := m * (2 * (n + 1) - m) * (n + 2) ^ 2

private def PZ (n m k : ℤ) : ℤ :=
  (n + 1) * m * (2 * (n + 1) - m) * (n + 2) ^ 2 * (2 * k - m) ^ 2 -
  2 * m * wZ n m k * (n + 1 - k) ^ 2 -
  2 * (2 * (n + 1) - m) * wZ n m (k - 1) * k ^ 2

private def dZ (n m k : ℕ) : ℤ :=
  ((n + 2 : ℤ) ^ 2) * PZ n m k * B n m k + ((n + 1 : ℤ)) * (wZ n m k) ^ 2 * A n m k

private def c1Z (n m k : ℕ) : ℤ :=
  ((n + 1 : ℤ)) * (wZ n m k) ^ 2 * A n m k +
  2 * ((n + 2 : ℤ) ^ 2) * (m : ℤ) * (CZ n m - wZ n m k) * ((n + 1 - (k : ℤ)) ^ 2) * B n m k

private def PART1 (n m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), dZ n m k * V n m k

private def PART2_1 (n m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), c1Z n m k * (U n m k - V n m k)

private def PART2_2 (n m : ℕ) : ℤ :=
  2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) *
    ∑ k ∈ Finset.range m, (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 * B n m (k + 1) *
      (U n m k - V n m (k + 1))

private lemma CZ_sub_wZ_nonneg {n m k : ℕ} (hk : k ≤ m) (hm : m ≤ n + 1) :
    0 ≤ CZ n m - wZ n m k := by
  have h := poly_C_sub_w_nonneg (k : ℤ) ((m : ℤ) - k) ((n : ℤ) + 1 - m)
    (by omega) (by omega) (by omega)
  have heq : CZ n m - wZ n m k =
      ((k : ℤ) + ((m : ℤ) - k)) * (2 * (((n : ℤ) + 1 - m) + (k : ℤ) + ((m : ℤ) - k)) -
        ((k : ℤ) + ((m : ℤ) - k))) * (((n : ℤ) + 1 - m) + (k : ℤ) + ((m : ℤ) - k) + 1) ^ 2 -
      (2 * (((n : ℤ) + 1 - m) + (k : ℤ) + ((m : ℤ) - k)) * (k : ℤ) -
        ((k : ℤ) + ((m : ℤ) - k)) * (((n : ℤ) + 1 - m) + (k : ℤ) + ((m : ℤ) - k) - 1)) ^ 2 := by
    unfold CZ wZ; ring
  rw [heq]; exact h

private lemma zeilberger_weighted_identity (n m : ℕ) (hm : m ≤ n + 1) (u v : ℕ → ℤ) :
    ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) *
      ∑ k ∈ Finset.range (m + 1), (A n m k * u k - B n m k * v k) =
    (∑ k ∈ Finset.range (m + 1), dZ n m k * v k) +
    (∑ k ∈ Finset.range (m + 1), c1Z n m k * (u k - v k)) +
    2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) *
      ∑ k ∈ Finset.range m, (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 * B n m (k + 1) *
        (u k - v (k + 1)) := by
  -- Step 1: pointwise 2-step binomial identity for every k <= m!
  have hpt : ∀ k ∈ Finset.range (m + 1),
      ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) * A n m k =
      ((n + 1 : ℤ)) * (wZ n m k) ^ 2 * A n m k +
      2 * ((n + 2 : ℤ) ^ 2) * (m : ℤ) * (CZ n m - wZ n m k) * ((n + 1 - (k : ℤ)) ^ 2) * B n m k +
      (if k < m then
        2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 * B n m (k + 1)
       else 0) := by
    intro k hk
    have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
    have h1 := binom_id1 hkm hm
    have hpoly : ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4 -
        (n + 1 : ℤ) * (wZ n m k) ^ 2) =
        2 * (n + 1 : ℤ) ^ 2 * (CZ n m - wZ n m k) *
          ((m : ℤ) * ((n : ℤ) + 2 - m + k) ^ 2 + (2 * (n : ℤ) + 2 - m) * ((m : ℤ) - k) ^ 2) := by
      unfold CZ wZ; ring
    have h1' : (n + 1 : ℤ) ^ 2 * ((n : ℤ) + 2 - m + k) ^ 2 * A n m k =
        (n + 2 : ℤ) ^ 2 * ((n : ℤ) + 1 - k) ^ 2 * B n m k := by
      have : ((n + 2 - m + k : ℤ)) = (n : ℤ) + 2 - m + k := by ring
      exact h1
    by_cases hlt : k < m
    · rw [if_pos hlt]
      have h2 := binom_id2 hlt hm
      linear_combination hpoly * A n m k +
        2 * (m : ℤ) * (CZ n m - wZ n m k) * h1' +
        2 * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m k) * h2
    · rw [if_neg hlt, add_zero]
      have hkeq : (k : ℤ) = (m : ℤ) := by omega
      have hpoly' : ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4 -
          (n + 1 : ℤ) * (wZ n m k) ^ 2) =
          2 * (n + 1 : ℤ) ^ 2 * (CZ n m - wZ n m k) * ((m : ℤ) * ((n : ℤ) + 2 - m + k) ^ 2) := by
        rw [hpoly, hkeq]; ring
      linear_combination hpoly' * A n m k + 2 * (m : ℤ) * (CZ n m - wZ n m k) * h1'
  -- Step 2: reindex the shifted B(k+1)*v(k+1) sum from range m to range (m+1)
  have hshift :
      ∑ k ∈ Finset.range m,
        2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 *
          B n m (k + 1) * v (k + 1) =
      ∑ k ∈ Finset.range (m + 1),
        2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m (k - 1)) * ((k : ℤ) ^ 2) *
          B n m k * v k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  -- Step 3: pointwise coefficient check on B_k * v_k!
  have hBpt : ∀ k : ℕ,
      2 * ((n + 2 : ℤ) ^ 2) * (m : ℤ) * (CZ n m - wZ n m k) * ((n : ℤ) + 1 - k) ^ 2 +
      2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m (k - 1)) * ((k : ℤ) ^ 2) -
      (n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4 =
      ((n + 2 : ℤ) ^ 2) * PZ n m k := by
    intro k; unfold PZ CZ wZ; ring
  -- Stitch all sums together!
  rw [Finset.mul_sum]
  have hA_exp :
      ∑ k ∈ Finset.range (m + 1),
        ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) * (A n m k * u k) =
      ∑ k ∈ Finset.range (m + 1),
        (((n + 1 : ℤ)) * (wZ n m k) ^ 2 * A n m k * v k +
         c1Z n m k * (u k - v k) +
         2 * ((n + 2 : ℤ) ^ 2) * (m : ℤ) * (CZ n m - wZ n m k) * ((n : ℤ) + 1 - k) ^ 2 * B n m k * v k) +
      ∑ k ∈ Finset.range m,
        2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 *
          B n m (k + 1) * u k := by
    have hsplit : ∑ k ∈ Finset.range (m + 1),
        (if k < m then
          2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 *
            B n m (k + 1) * u k
         else 0) =
        ∑ k ∈ Finset.range m,
          2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 *
            B n m (k + 1) * u k := by
      rw [Finset.sum_range_succ, if_neg (lt_irrefl m), add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos (Finset.mem_range.mp hk)]
    rw [← hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hp := hpt k hk
    unfold c1Z
    by_cases hlt : k < m <;> simp only [hlt, ↓reduceIte] at hp ⊢ <;> linear_combination hp * u k
  have h1_rew : ∑ k ∈ Finset.range (m + 1),
      ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) *
        (A n m k * u k - B n m k * v k) =
      (∑ k ∈ Finset.range (m + 1),
        ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) * (A n m k * u k)) -
      (∑ k ∈ Finset.range (m + 1),
        ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) * (B n m k * v k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hmain :
      (∑ k ∈ Finset.range (m + 1),
        ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) * (A n m k * u k)) -
      (∑ k ∈ Finset.range (m + 1),
        ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) * (B n m k * v k)) =
      (∑ k ∈ Finset.range (m + 1), dZ n m k * v k) +
      (∑ k ∈ Finset.range (m + 1), c1Z n m k * (u k - v k)) +
      2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) *
        ∑ k ∈ Finset.range m, (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 * B n m (k + 1) *
          (u k - v (k + 1)) := by
    rw [hA_exp]
    have hlast :
        2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) *
          ∑ k ∈ Finset.range m, (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 * B n m (k + 1) *
            (u k - v (k + 1)) =
        (∑ k ∈ Finset.range m,
          2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 *
            B n m (k + 1) * u k) -
        (∑ k ∈ Finset.range m,
          2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m k) * ((k : ℤ) + 1) ^ 2 *
            B n m (k + 1) * v (k + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlast, hshift]
    have hcombine :
        (∑ k ∈ Finset.range (m + 1),
          (((n + 1 : ℤ)) * (wZ n m k) ^ 2 * A n m k * v k +
           c1Z n m k * (u k - v k) +
           2 * ((n + 2 : ℤ) ^ 2) * (m : ℤ) * (CZ n m - wZ n m k) * ((n : ℤ) + 1 - k) ^ 2 * B n m k * v k)) +
        (∑ k ∈ Finset.range (m + 1),
          2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) * (CZ n m - wZ n m (k - 1)) * ((k : ℤ) ^ 2) *
            B n m k * v k) -
        (∑ k ∈ Finset.range (m + 1),
          ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) * (B n m k * v k)) =
        (∑ k ∈ Finset.range (m + 1), dZ n m k * v k) +
        (∑ k ∈ Finset.range (m + 1), c1Z n m k * (u k - v k)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hb := hBpt k
      unfold dZ
      linear_combination hb * (B n m k * v k)
    linarith
  rw [h1_rew, hmain]

private lemma zeilberger_split {n m : ℕ} (hm : m ≤ n + 1) :
    ((n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4) * diff2Coeff n m =
    PART1 n m + PART2_1 n m + PART2_2 n m := by
  rw [diff2Coeff_eq_sum_AU_BV hm]
  exact zeilberger_weighted_identity n m hm (U n m) (V n m)

private lemma sum_dZ_nonneg {n m : ℕ} (hm : m ≤ n + 1) :
    0 ≤ ∑ k ∈ Finset.range (m + 1), dZ n m k := by
  have h := zeilberger_weighted_identity n m hm (fun _ => 1) (fun _ => 1)
  simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at h
  rw [← h]
  have h1 : 0 ≤ (n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4 := by
    have : (0 : ℤ) ≤ 2 * (n : ℤ) + 2 - m := by omega
    positivity
  have h2 : 0 ≤ ∑ k ∈ Finset.range (m + 1), (A n m k - B n m k) := NB_diff_coeff_nonneg n m
  exact mul_nonneg h1 h2

/-! ### Part 3F: PART1 >= 0 for n >= 14, 1 <= m <= n, m ∉ {4, 5} -/

private def DZ (n m k : ℕ) : ℤ :=
  if 2 * k = m then dZ n m k else dZ n m k + dZ n m (m - k)

private def DZnorm (n m k : ℕ) : ℤ := dZ n m k + dZ n m (m - k)

private lemma DZ_sign_iff {n m k : ℕ} :
    (0 < DZ n m k ↔ 0 < DZnorm n m k) ∧ (DZ n m k ≤ 0 ↔ DZnorm n m k ≤ 0) := by
  unfold DZ DZnorm
  split_ifs with h
  · have hm : m - k = k := by omega
    rw [hm]; omega
  · exact ⟨Iff.rfl, Iff.rfl⟩

private lemma sum_range_symm_fold (m : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (m + 1), f k =
      ∑ k ∈ Finset.range (m / 2 + 1), (if 2 * k = m then f k else f k + f (m - k)) := by
  -- Split range (m + 1) into k <= m/2 and k > m/2!
  have h1 : Finset.range (m + 1) =
      Finset.range (m / 2 + 1) ∪ (Finset.range (m + 1)).filter (fun k => m / 2 < k) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
  have hdisj : Disjoint (Finset.range (m / 2 + 1))
      ((Finset.range (m + 1)).filter (fun k => m / 2 < k)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_filter] at hk1 hk2; omega
  rw [h1, Finset.sum_union hdisj]
  -- Biject upper half {k : m/2 < k <= m} with {k : 2*k < m} via k ↦ m - k!
  have hup : ∑ k ∈ (Finset.range (m + 1)).filter (fun k => m / 2 < k), f k =
      ∑ k ∈ (Finset.range (m / 2 + 1)).filter (fun k => 2 * k ≠ m), f (m - k) := by
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨m - j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rw [Nat.sub_sub_self (by omega)]
  rw [hup]
  have hpad : ∑ k ∈ (Finset.range (m / 2 + 1)).filter (fun k => 2 * k ≠ m), f (m - k) =
      ∑ k ∈ Finset.range (m / 2 + 1), (if 2 * k = m then 0 else f (m - k)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => by by_cases h : 2 * k = m <;> simp [h]
  rw [hpad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

private lemma PART1_eq_sum_DZ {n m : ℕ} (hm : m ≤ n + 1) :
    PART1 n m = ∑ k ∈ Finset.range (m / 2 + 1), DZ n m k * V n m k := by
  unfold PART1
  rw [sum_range_symm_fold]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
  unfold DZ
  split_ifs
  · rfl
  · rw [V_symm hkm hm]; ring

private lemma sum_DZ_nonneg {n m : ℕ} (hm : m ≤ n + 1) :
    0 ≤ ∑ k ∈ Finset.range (m / 2 + 1), DZ n m k := by
  have h := sum_dZ_nonneg hm
  rw [sum_range_symm_fold] at h
  exact h

private lemma dZ_mul_denom {n m k : ℕ} (hk : k ≤ m) (hm : m ≤ n + 1) :
    ((n + 1 : ℤ)) * ((n + 2 - m + k : ℤ) ^ 2) * dZ n m k =
    ((n + 2 : ℤ) ^ 2) * B n m k *
      (((n + 1 : ℤ)) * PZ n m k * ((n + 2 - m + k : ℤ) ^ 2) +
       (wZ n m k) ^ 2 * ((n + 1 - k : ℤ) ^ 2)) := by
  unfold dZ
  have h1 := binom_id1 hk hm
  linear_combination (wZ n m k) ^ 2 * h1

private lemma DZnorm_div_B_mono {n m k : ℕ} (hm : m ≤ n + 1) (hk : 2 * k + 2 ≤ m) :
    DZnorm n m (k + 1) * B n m k ≤ DZnorm n m k * B n m (k + 1) := by
  -- Use dZ_mul_denom on k, m-k, k+1, m-k-1 and poly_D_mono_nonneg!
  have hBk : 0 < B n m k := B_pos (by omega) hm
  have hBk1 : 0 < B n m (k + 1) := B_pos (by omega) hm
  have hBm_k : B n m (m - k) = B n m k := B_symm (by omega)
  have hBm_k1 : B n m (m - (k + 1)) = B n m (k + 1) := B_symm (by omega)
  have hd1 := dZ_mul_denom (n := n) (m := m) (k := k) (by omega) hm
  have hd2 := dZ_mul_denom (n := n) (m := m) (k := m - k) (by omega) hm
  have hd3 := dZ_mul_denom (n := n) (m := m) (k := k + 1) (by omega) hm
  have hd4 := dZ_mul_denom (n := n) (m := m) (k := m - (k + 1)) (by omega) hm
  rw [hBm_k] at hd2
  rw [hBm_k1] at hd4
  let u : ℤ := (m : ℤ) - 2 * (k : ℤ) - 2
  let d : ℤ := (n : ℤ) + 1 - (m : ℤ)
  have hu : 0 ≤ u := by omega
  have hd : 0 ≤ d := by omega
  have hpoly := poly_D_mono_nonneg (k : ℤ) u d (by omega) hu hd
  let den1 : ℤ := ((n : ℤ) + 2 - m + k) ^ 2
  let den2 : ℤ := ((n : ℤ) + 2 - k) ^ 2
  let den3 : ℤ := ((n : ℤ) + 2 - m + k + 1) ^ 2
  let den4 : ℤ := ((n : ℤ) + 2 - k - 1) ^ 2
  have hden_pos : 0 < (n + 1 : ℤ) * den1 * den2 * den3 * den4 := by
    have p1 : (0 : ℤ) < (n : ℤ) + 2 - m + k := by omega
    have p2 : (0 : ℤ) < (n : ℤ) + 2 - k := by omega
    have p3 : (0 : ℤ) < (n : ℤ) + 2 - m + k + 1 := by omega
    have p4 : (0 : ℤ) < (n : ℤ) + 2 - k - 1 := by omega
    positivity
  have hsub_mk : ((m - k : ℕ) : ℤ) = (m : ℤ) - k := by omega
  have hsub_mk1 : ((m - (k + 1) : ℕ) : ℤ) = (m : ℤ) - k - 1 := by omega
  rw [hsub_mk] at hd2
  rw [hsub_mk1] at hd4
  have hkp1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
  rw [hkp1] at hd3
  have hcomb : ((n + 1 : ℤ) * den1 * den2 * den3 * den4) *
      (DZnorm n m k * B n m (k + 1) - DZnorm n m (k + 1) * B n m k) =
      ((n + 2 : ℤ) ^ 2) * B n m k * B n m (k + 1) * dMonoLHS (k : ℤ) u d := by
    unfold DZnorm dMonoLHS dmP_raw dmR1_raw dmF2_raw
    dsimp only
    have hm_u : 2 * (k : ℤ) + u + 2 = (m : ℤ) := by omega
    have hn1_d : d + (m : ℤ) = (n : ℤ) + 1 := by omega
    have he1 : d + (k : ℤ) + 1 = (n : ℤ) + 2 - m + k := by omega
    have he2 : d + (k : ℤ) + u + 3 = (n : ℤ) + 2 - k := by omega
    have he3 : d + (k : ℤ) + 2 = (n : ℤ) + 2 - m + k + 1 := by omega
    have he4 : d + (k : ℤ) + u + 2 = (n : ℤ) + 2 - k - 1 := by omega
    rw [hm_u, hn1_d, he1, he2, he3, he4]
    have hP_match : ∀ x : ℤ,
        ((n : ℤ) + 1) * (m : ℤ) * (2 * ((n : ℤ) + 1) - (m : ℤ)) * (((n : ℤ) + 1) + 1) ^ 2 *
          (2 * x - (m : ℤ)) ^ 2 -
        2 * (m : ℤ) * (2 * ((n : ℤ) + 1) * x - (m : ℤ) * (((n : ℤ) + 1) - 1)) ^ 2 *
          (((n : ℤ) + 1) - x) ^ 2 -
        2 * (2 * ((n : ℤ) + 1) - (m : ℤ)) *
          (2 * ((n : ℤ) + 1) * (x - 1) - (m : ℤ) * (((n : ℤ) + 1) - 1)) ^ 2 * x ^ 2 = PZ n m x := by
      intro x; unfold PZ wZ; ring
    have hW_match : ∀ x : ℤ,
        (2 * ((n : ℤ) + 1) * x - (m : ℤ) * (((n : ℤ) + 1) - 1)) ^ 2 = wZ n m x := by
      intro x; unfold wZ; ring
    have hden2 : (n : ℤ) + 2 - m + ((m : ℤ) - k) = (n : ℤ) + 2 - k := by ring
    have hden3 : (n : ℤ) + 2 - m + ((k : ℤ) + 1) = (n : ℤ) + 2 - m + k + 1 := by ring
    have hden4 : (n : ℤ) + 2 - m + ((m : ℤ) - k - 1) = (n : ℤ) + 2 - k - 1 := by ring
    rw [hden2] at hd2
    rw [hden3] at hd3
    rw [hden4] at hd4
    rw [hP_match (k : ℤ), hP_match ((m : ℤ) - k), hP_match ((k : ℤ) + 1), hP_match ((m : ℤ) - k - 1),
      hW_match (k : ℤ), hW_match ((m : ℤ) - k), hW_match ((k : ℤ) + 1), hW_match ((m : ℤ) - k - 1)]
    linear_combination (den2 * den3 * den4 * B n m (k + 1)) * hd1 +
      (den1 * den3 * den4 * B n m (k + 1)) * hd2 -
      (den1 * den2 * den4 * B n m k) * hd3 -
      (den1 * den2 * den3 * B n m k) * hd4
  have hrhs_nonneg : 0 ≤ ((n + 2 : ℤ) ^ 2) * B n m k * B n m (k + 1) * dMonoLHS (k : ℤ) u d := by
    positivity
  have hdiff_nonneg : 0 ≤ DZnorm n m k * B n m (k + 1) - DZnorm n m (k + 1) * B n m k :=
    nonneg_of_mul_nonneg_right (by linarith) hden_pos
  linarith

private lemma DZ_nonpos_mono {n m k j : ℕ} (hm : m ≤ n + 1) (hkj : k ≤ j) (hj : 2 * j ≤ m)
    (hk : DZ n m k ≤ 0) : DZ n m j ≤ 0 := by
  rw [DZ_sign_iff.2] at hk ⊢
  induction j, hkj using Nat.le_induction with
  | base => exact hk
  | succ j hkj ih =>
    have hih := ih (by omega)
    have hmono := DZnorm_div_B_mono hm (by omega : 2 * j + 2 ≤ m)
    have hBj : 0 < B n m j := B_pos (by omega) hm
    have hBj1 : 0 < B n m (j + 1) := B_pos (by omega) hm
    have h1 : DZnorm n m (j + 1) * B n m j ≤ 0 := by
      have : DZnorm n m j * B n m (j + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hih (le_of_lt hBj1)
      linarith
    exact nonpos_of_mul_nonpos_left h1 hBj

private lemma DZ_pos_at_two {n m : ℕ} (hm6 : 6 ≤ m) (hmn : m ≤ n + 1) : 0 < DZ n m 2 := by
  rw [DZ_sign_iff.1]
  have hB2 : 0 < B n m 2 := B_pos (by omega) hmn
  have hBm2 : B n m (m - 2) = B n m 2 := B_symm (by omega)
  have hdA := dZ_mul_denom (n := n) (m := m) (k := 2) (by omega) hmn
  have hdB := dZ_mul_denom (n := n) (m := m) (k := m - 2) (by omega) hmn
  rw [hBm2] at hdB
  let u : ℤ := (m : ℤ) - 6
  let d : ℤ := (n : ℤ) + 1 - (m : ℤ)
  have hpoly := poly_D2_pos u d (by omega) (by omega)
  let dA : ℤ := ((n : ℤ) + 2 - m + 2) ^ 2
  let dB : ℤ := ((n : ℤ) + 2 - 2) ^ 2
  have hden_pos : 0 < (n + 1 : ℤ) * dA * dB := by
    have p1 : (0 : ℤ) < (n : ℤ) + 2 - m + 2 := by omega
    have p2 : (0 : ℤ) < (n : ℤ) + 2 - 2 := by omega
    positivity
  have hsub : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
  rw [hsub] at hdB
  have hcomb : ((n + 1 : ℤ) * dA * dB) * DZnorm n m 2 =
      ((n + 2 : ℤ) ^ 2) * B n m 2 * d2PosLHS u d := by
    unfold DZnorm d2PosLHS
    dsimp only
    have hm_u : u + 6 = (m : ℤ) := by omega
    have hn1_d : d + (m : ℤ) = (n : ℤ) + 1 := by omega
    rw [hm_u, hn1_d]
    have hP_m : ∀ x : ℤ,
        ((n : ℤ) + 1) * (m : ℤ) * (2 * ((n : ℤ) + 1) - (m : ℤ)) * (((n : ℤ) + 1) + 1) ^ 2 *
          (2 * x - (m : ℤ)) ^ 2 -
        2 * (m : ℤ) * (2 * ((n : ℤ) + 1) * x - (m : ℤ) * (((n : ℤ) + 1) - 1)) ^ 2 *
          (((n : ℤ) + 1) - x) ^ 2 -
        2 * (2 * ((n : ℤ) + 1) - (m : ℤ)) *
          (2 * ((n : ℤ) + 1) * (x - 1) - (m : ℤ) * (((n : ℤ) + 1) - 1)) ^ 2 * x ^ 2 = PZ n m x := by
      intro x; unfold PZ wZ; ring
    have hW_m : ∀ x : ℤ,
        (2 * ((n : ℤ) + 1) * x - (m : ℤ) * (((n : ℤ) + 1) - 1)) ^ 2 = wZ n m x := by
      intro x; unfold wZ; ring
    rw [hP_m 2, hP_m ((m : ℤ) - 2), hW_m 2, hW_m ((m : ℤ) - 2)]
    have hdB' : (n : ℤ) + 2 - m + ((m : ℤ) - 2) = (n : ℤ) + 2 - 2 := by ring
    rw [hdB'] at hdB
    have h2cast : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [h2cast] at hdA
    linear_combination dB * hdA + dA * hdB
  have hrhs_pos : 0 < ((n + 2 : ℤ) ^ 2) * B n m 2 * d2PosLHS u d := by positivity
  exact pos_of_mul_pos_right (by linarith) (le_of_lt hden_pos)

/-! ### V_k ordering lemmas -/

private lemma V_ge_succ {n m k : ℕ} (hn : 14 ≤ n) (hmn : m ≤ n) (hk2 : 2 ≤ k)
    (hk : 2 * k + 2 ≤ m) (hne8 : ¬ (m = 8 ∧ k = 3)) :
    V n m (k + 1) ≤ V n m k := by
  unfold V
  have h1 : T (k + 1) * T (m - (k + 1)) ≤ T k * T (m - k) := by
    rw [show m - (k + 1) = (m - k) - 1 by omega]
    exact T_pair_ge (a := k) (b := m - k) (by omega) (by omega) (by omega)
  have h2 : T (n + 1 - (k + 1)) * T (n + 1 - m + (k + 1)) ≤ T (n + 1 - k) * T (n + 1 - m + k) := by
    have h := T_pair_ge (a := n + 1 - m + k) (b := n + 1 - k) (by omega) (by omega) (by omega)
    rw [show n + 1 - m + k + 1 = n + 1 - m + (k + 1) by omega,
      show n + 1 - k - 1 = n + 1 - (k + 1) by omega] at h
    linarith
  have hmul := mul_le_mul h1 h2 (by have := T_pos (n + 1 - (k + 1)); have := T_pos (n + 1 - m + (k + 1)); positivity)
    (by have := T_pos k; have := T_pos (m - k); positivity)
  linarith

private lemma V_anti_ge2 {n m k j : ℕ} (hn : 14 ≤ n) (hmn : m ≤ n) (hm8 : m ≠ 8)
    (hk2 : 2 ≤ k) (hkj : k ≤ j) (hj : 2 * j ≤ m) :
    V n m j ≤ V n m k := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hkj ih =>
    exact le_trans (V_ge_succ hn hmn (by omega) (by omega) (by omega)) (ih (by omega))

private lemma T_mono {a b : ℕ} (hab : a ≤ b) : T a ≤ T b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have hstep : T b ≤ T (b + 1) := by
      by_cases h1 : 1 ≤ b
      · have h := T_lower_step b h1
        have hTb := T_pos b
        nlinarith
      · have hb0 : b = 0 := by omega
        subst hb0; rw [T_small_eq (by omega), T_small_eq (by omega)]; norm_num [ctSmall]
    exact le_trans ih hstep

private lemma V_zero_ge_one {n m : ℕ} (hn : 14 ≤ n) (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    V n m 1 ≤ V n m 0 := by
  unfold V
  simp only [Nat.sub_zero, Nat.add_zero]
  have hT0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
  rw [hT0, hT1]
  by_cases heq : m = n
  · subst m
    rw [show n + 1 - n = 1 by omega, show 1 + 1 = 2 by rfl, show n + 1 - 1 = n by omega]
    have hT2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
    rw [hT1, hT2]
    have h1 := T_lower_11_4 n (by omega)
    have h2 := T_lower_11_4 (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at h2
    have hTn := T_pos n; have hTnm1 := T_pos (n - 1)
    have h3 : 3 * T (n - 1) ≤ T (n + 1) := by nlinarith
    have h4 : 1 * T (n - 1) * T n * 3 ≤ 1 * T n * T (n + 1) * 1 := by nlinarith
    exact h4
  · have h1 : T (m - 1) ≤ T m := T_mono (by omega)
    have h2 : T (n + 1 - 1) * T (n + 1 - m + 1) ≤ T (n + 1) * T (n + 1 - m) := by
      have h := T_pair_ge (a := n + 1 - m) (b := n + 1) (by omega) (by omega) (by omega)
      rw [show n + 1 - 1 = n by omega] at *
      linarith
    have hmul := mul_le_mul h1 h2 (by have := T_pos (n + 1 - 1); have := T_pos (n + 1 - m + 1); positivity)
      (le_of_lt (T_pos m))
    linarith

private lemma V_zero_ge_two {n m : ℕ} (hn : 14 ≤ n) (hm4 : 4 ≤ m) (hmn : m ≤ n) :
    V n m 2 ≤ V n m 0 := by
  unfold V
  simp only [Nat.sub_zero, Nat.add_zero]
  have hT0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hT2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
  rw [hT0, hT2]
  have hTm : 6 * T (m - 2) ≤ T m := by
    by_cases hm6 : 6 ≤ m
    · have h1 := T_lower_step (m - 2) (by omega)
      have h2 := T_lower_step (m - 1) (by omega)
      rw [show m - 2 + 1 = m - 1 by omega] at h1
      rw [show m - 1 + 1 = m by omega] at h2
      have hT := T_pos (m - 2); have hT1 := T_pos (m - 1)
      have hmZ : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm6
      have h1' : 5 * T (m - 2) ≤ 2 * T (m - 1) := by
        have hsub : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
        rw [hsub] at h1; nlinarith
      have h2' : 5 * T (m - 1) ≤ 2 * T m := by
        have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        rw [hsub] at h2; nlinarith
      nlinarith
    · rw [T_small_eq (by omega), T_small_eq (by omega)]
      interval_cases m <;> norm_num [ctSmall]
  by_cases heq : m = n
  · subst m
    rw [show n + 1 - n = 1 by omega, show 1 + 2 = 3 by rfl,
      show n + 1 - 2 = n - 1 by omega]
    have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
    have hT3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
    rw [hT1, hT3]
    have h1 := T_lower_11_4 n (by omega)
    have h2 := T_lower_11_4 (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at h2
    have h3 : 7 * T (n - 1) ≤ T (n + 1) := by
      have := T_pos (n - 1); nlinarith
    have hTn2 := T_pos (n - 2); have hTn1 := T_pos (n - 1)
    nlinarith
  · have hp1 := T_pair_ge (a := n + 1 - m) (b := n + 1) (by omega) (by omega) (by omega)
    have hp2 := T_pair_ge (a := n + 1 - m + 1) (b := n) (by omega) (by omega) (by omega)
    rw [show n + 1 - 1 = n by omega] at hp1
    rw [show n + 1 - m + 1 + 1 = n + 1 - m + 2 by omega] at hp2
    have h2 : T (n + 1 - 2) * T (n + 1 - m + 2) ≤ T (n + 1) * T (n + 1 - m) := by
      rw [show n + 1 - 2 = n - 1 by omega]; linarith
    have hTm2 : 3 * T (m - 2) ≤ T m := by have := T_pos (m - 2); linarith
    have hmul := mul_le_mul hTm2 h2 (by have := T_pos (n + 1 - 2); have := T_pos (n + 1 - m + 2); positivity)
      (le_of_lt (T_pos m))
    linarith

private lemma V_one_ge_three {n m : ℕ} (hn : 14 ≤ n) (hm6 : 6 ≤ m) (hmn : m ≤ n) :
    V n m 3 ≤ V n m 1 := by
  unfold V
  have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hT3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
  rw [hT1, hT3]
  have hTm : 7 * T (m - 3) ≤ T (m - 1) := by
    by_cases hm8 : 8 ≤ m
    · have h1 := T_lower_11_4 (m - 3) (by omega)
      have h2 := T_lower_11_4 (m - 2) (by omega)
      rw [show m - 3 + 1 = m - 2 by omega] at h1
      rw [show m - 2 + 1 = m - 1 by omega] at h2
      have := T_pos (m - 3); nlinarith
    · rw [T_small_eq (by omega), T_small_eq (by omega)]
      interval_cases m <;> norm_num [ctSmall]
  have hp1 := T_pair_ge (a := n + 1 - m + 1) (b := n) (by omega) (by omega) (by omega)
  have hp2 := T_pair_ge (a := n + 1 - m + 2) (b := n - 1) (by omega) (by omega) (by omega)
  rw [show n + 1 - m + 1 + 1 = n + 1 - m + 2 by omega] at hp1
  rw [show n + 1 - m + 2 + 1 = n + 1 - m + 3 by omega, show n - 1 - 1 = n - 2 by omega] at hp2
  have h2 : T (n + 1 - 3) * T (n + 1 - m + 3) ≤ T (n + 1 - 1) * T (n + 1 - m + 1) := by
    rw [show n + 1 - 3 = n - 2 by omega, show n + 1 - 1 = n by omega]; linarith
  have hmul := mul_le_mul hTm h2 (by have := T_pos (n + 1 - 3); have := T_pos (n + 1 - m + 3); positivity)
    (le_of_lt (T_pos (m - 1)))
  linarith

private lemma PART1_nonneg_ne8 {n m : ℕ} (hn : 14 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hm4 : m ≠ 4) (hm5 : m ≠ 5) (hm8 : m ≠ 8) :
    0 ≤ PART1 n m := by
  rw [PART1_eq_sum_DZ (by omega)]
  by_cases hneg : ∃ k ∈ Finset.range (m / 2 + 1), DZ n m k ≤ 0
  · -- Pick the least k* in range (m/2 + 1) with DZ n m k* <= 0
    let S := (Finset.range (m / 2 + 1)).filter (fun k => DZ n m k ≤ 0)
    have hSne : S.Nonempty := by
      rcases hneg with ⟨k, hk, hle⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hle⟩⟩
    let ks := S.min' hSne
    have hks_mem : ks ∈ S := Finset.min'_mem S hSne
    have hks_rng : ks ∈ Finset.range (m / 2 + 1) := (Finset.mem_filter.mp hks_mem).1
    have hks_le0 : DZ n m ks ≤ 0 := (Finset.mem_filter.mp hks_mem).2
    have hks_half : 2 * ks ≤ m := by have := Finset.mem_range.mp hks_rng; omega
    have hlt_pos : ∀ k < ks, 0 < DZ n m k := by
      intro k hk
      by_contra hc; push Not at hc
      have hkm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩
      have := Finset.min'_le S k hkm
      omega
    have hge_nonpos : ∀ k ∈ Finset.range (m / 2 + 1), ks ≤ k → DZ n m k ≤ 0 := by
      intro k hk hle
      exact DZ_nonpos_mono (by omega) hle (by have := Finset.mem_range.mp hk; omega) hks_le0
    -- Identity: ∑ DZ k * V k = ∑ DZ k * (V k - V ks) + V ks * ∑ DZ k
    have hid : ∑ k ∈ Finset.range (m / 2 + 1), DZ n m k * V n m k =
        (∑ k ∈ Finset.range (m / 2 + 1), DZ n m k * (V n m k - V n m ks)) +
        V n m ks * ∑ k ∈ Finset.range (m / 2 + 1), DZ n m k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hid]
    have hsum2 : 0 ≤ V n m ks * ∑ k ∈ Finset.range (m / 2 + 1), DZ n m k :=
      mul_nonneg (le_of_lt (V_pos n m ks)) (sum_DZ_nonneg (by omega))
    have hsum1 : 0 ≤ ∑ k ∈ Finset.range (m / 2 + 1), DZ n m k * (V n m k - V n m ks) := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hkh : 2 * k ≤ m := by have := Finset.mem_range.mp hk; omega
      by_cases hm6 : 6 ≤ m
      · have hks3 : 3 ≤ ks := by
          by_contra hlt3
          have h2 : 0 < DZ n m 2 := DZ_pos_at_two hm6 (by omega)
          have hle2 : DZ n m 2 ≤ 0 := DZ_nonpos_mono (by omega) (by omega : ks ≤ 2) (by omega) hks_le0
          omega
        by_cases hlt : k < ks
        · have hDpos : 0 < DZ n m k := hlt_pos k hlt
          have hVge : V n m ks ≤ V n m k := by
            by_cases hk0 : k = 0
            · subst hk0
              exact le_trans (V_anti_ge2 hn hmn hm8 le_rfl (by omega) hks_half)
                (V_zero_ge_two hn (by omega) hmn)
            · by_cases hk1 : k = 1
              · subst hk1
                exact le_trans (V_anti_ge2 hn hmn hm8 (by omega) (by omega) hks_half)
                  (V_one_ge_three hn hm6 hmn)
              · exact V_anti_ge2 hn hmn hm8 (by omega) (by omega) hks_half
          exact mul_nonneg (le_of_lt hDpos) (by linarith)
        · have hDneg : DZ n m k ≤ 0 := hge_nonpos k hk (by omega)
          have hVle : V n m k ≤ V n m ks := V_anti_ge2 hn hmn hm8 (by omega) (by omega) hkh
          exact mul_nonneg_of_nonpos_of_nonpos hDneg (by linarith)
      · -- m in {1, 2, 3}, so m / 2 <= 1!
        have hm3 : m ≤ 3 := by omega
        by_cases hlt : k < ks
        · have hk0 : k = 0 := by omega
          have hks1 : ks = 1 := by omega
          rw [hk0, hks1]
          have hDpos : 0 < DZ n m 0 := hlt_pos 0 (by omega)
          have hVge : V n m 1 ≤ V n m 0 := V_zero_ge_one hn (by omega) hmn
          exact mul_nonneg (le_of_lt hDpos) (by linarith)
        · have hDneg : DZ n m k ≤ 0 := hge_nonpos k hk (by omega)
          by_cases heq : k = ks
          · rw [heq]; simp
          · have hks0 : ks = 0 := by omega
            have hk1 : k = 1 := by omega
            rw [hk1] at hDneg ⊢
            rw [hks0]
            have hVle : V n m 1 ≤ V n m 0 := V_zero_ge_one hn (by omega) hmn
            exact mul_nonneg_of_nonpos_of_nonpos hDneg (by linarith)
    linarith
  · push Not at hneg
    refine Finset.sum_nonneg fun k hk => mul_nonneg (le_of_lt (hneg k hk)) (le_of_lt (V_pos n m k))

private lemma PART1_m8_DZ_eq (n : ℕ) (hn : 14 ≤ n) (x : ℤ) (hx : x = (n : ℤ) - 14) :
    (40320 : ℤ) ^ 2 * DZ n 8 0 = 719745979920881647878144000 + 1235485572259681315219046400 * x + 1010338850714933157597020160 * x ^ 2 + 523538669447436003144892416 * x ^ 3 + 192864662738341344573652992 * x ^ 4 + 53712918917487960188649472 * x ^ 5 + 11739663265728759776296960 * x ^ 6 + 2063072470115379496894464 * x ^ 7 + 296253532479361648910336 * x ^ 8 + 35131801998907946713088 * x ^ 9 + 3462698731530349888512 * x ^ 10 + 284517955485631243264 * x ^ 11 + 19486961921656634368 * x ^ 12 + 1109004543020178432 * x ^ 13 + 52096559478941696 * x ^ 14 + 1998478912710656 * x ^ 15 + 61592617064448 * x ^ 16 + 1488348166144 * x ^ 17 + 27161039872 * x ^ 18 + 351974400 * x ^ 19 + 2886656 * x ^ 20 + 11264 * x ^ 21 ∧
    (40320 : ℤ) ^ 2 * DZ n 8 1 = 63052572793425374000185344000 + 105052257622313863077062246400 * x + 83286417658778386939678556160 * x ^ 2 + 41786292903925008584766652416 * x ^ 3 + 14883522555198743182297792512 * x ^ 4 + 4001753208592370615222730752 * x ^ 5 + 843074666782827478200582144 * x ^ 6 + 142581654318558952375320576 * x ^ 7 + 19671640470409300284456960 * x ^ 8 + 2237654579333497714536448 * x ^ 9 + 211211776996767802865664 * x ^ 10 + 16593381748629740816384 * x ^ 11 + 1084989102400712620032 * x ^ 12 + 58861929839684499456 * x ^ 13 + 2632262859871825920 * x ^ 14 + 96001401632051200 * x ^ 15 + 2809611401637888 * x ^ 16 + 64400467582976 * x ^ 17 + 1113709811712 * x ^ 18 + 13664692224 * x ^ 19 + 106027008 * x ^ 20 + 391168 * x ^ 21 ∧
    (40320 : ℤ) ^ 2 * DZ n 8 2 = 720058274765896545189494784000 + 1154607703730230628801367244800 * x + 880471706388268450252031262720 * x ^ 2 + 424680500411117583169933541376 * x ^ 3 + 145352851811703589879996219392 * x ^ 4 + 37539305705600279712438157312 * x ^ 5 + 7594076842704443220761411584 * x ^ 6 + 1232894787474355094273458176 * x ^ 7 + 163253123869223860422164480 * x ^ 8 + 17819746532203085078110208 * x ^ 9 + 1613860826304945733208064 * x ^ 10 + 121645533375656994801664 * x ^ 11 + 7631232167087512410112 * x ^ 12 + 397215636438385637376 * x ^ 13 + 17044210440159580160 * x ^ 14 + 596529429745356800 * x ^ 15 + 16756166074626048 * x ^ 16 + 368701101346816 * x ^ 17 + 6122260867072 * x ^ 18 + 72144758784 * x ^ 19 + 537786368 * x ^ 20 + 1906688 * x ^ 21 ∧
    (40320 : ℤ) ^ 2 * DZ n 8 3 = 731021256864460686244184064000 + 1119617764884101401297079500800 * x + 815450785493328332470741893120 * x ^ 2 + 375629099521236736009747562496 * x ^ 3 + 122770790040876485012427374592 * x ^ 4 + 30274974292902217610810294272 * x ^ 5 + 5847098239645331322731069440 * x ^ 6 + 906129431857592263842791424 * x ^ 7 + 114509996503134529214038016 * x ^ 8 + 11926321812433672124837888 * x ^ 9 + 1030349836669414696630272 * x ^ 10 + 74063200508693479573504 * x ^ 11 + 4429396238349518829568 * x ^ 12 + 219712911788283820032 * x ^ 13 + 8980472929702916096 * x ^ 14 + 299251659332734976 * x ^ 15 + 7998785891217408 * x ^ 16 + 167379064889344 * x ^ 17 + 2641285814272 * x ^ 18 + 29556172800 * x ^ 19 + 209033216 * x ^ 20 + 702464 * x ^ 21 := by
  have hnx : (n : ℚ) = (x : ℚ) + 14 := by subst hx; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices hq : ((40320 : ℚ) ^ 2) * (DZ n 8 0 : ℚ) = (719745979920881647878144000 + 1235485572259681315219046400 * (x : ℚ) + 1010338850714933157597020160 * (x : ℚ) ^ 2 + 523538669447436003144892416 * (x : ℚ) ^ 3 + 192864662738341344573652992 * (x : ℚ) ^ 4 + 53712918917487960188649472 * (x : ℚ) ^ 5 + 11739663265728759776296960 * (x : ℚ) ^ 6 + 2063072470115379496894464 * (x : ℚ) ^ 7 + 296253532479361648910336 * (x : ℚ) ^ 8 + 35131801998907946713088 * (x : ℚ) ^ 9 + 3462698731530349888512 * (x : ℚ) ^ 10 + 284517955485631243264 * (x : ℚ) ^ 11 + 19486961921656634368 * (x : ℚ) ^ 12 + 1109004543020178432 * (x : ℚ) ^ 13 + 52096559478941696 * (x : ℚ) ^ 14 + 1998478912710656 * (x : ℚ) ^ 15 + 61592617064448 * (x : ℚ) ^ 16 + 1488348166144 * (x : ℚ) ^ 17 + 27161039872 * (x : ℚ) ^ 18 + 351974400 * (x : ℚ) ^ 19 + 2886656 * (x : ℚ) ^ 20 + 11264 * (x : ℚ) ^ 21) by exact_mod_cast hq
    unfold DZ dZ PZ wZ A B
    simp only [show 2 * 0 ≠ 8 by omega, ↓reduceIte, show 8 - 0 = 8 by rfl]
    push_cast
    simp only [choose_Q_0, choose_Q_8 (by omega : 8 ≤ n), choose_Q_8 (by omega : 8 ≤ n + 1), choose_Q_8 (by omega : 8 ≤ n + 2)]
    push_cast; rw [hnx]; ring
  · suffices hq : ((40320 : ℚ) ^ 2) * (DZ n 8 1 : ℚ) = (63052572793425374000185344000 + 105052257622313863077062246400 * (x : ℚ) + 83286417658778386939678556160 * (x : ℚ) ^ 2 + 41786292903925008584766652416 * (x : ℚ) ^ 3 + 14883522555198743182297792512 * (x : ℚ) ^ 4 + 4001753208592370615222730752 * (x : ℚ) ^ 5 + 843074666782827478200582144 * (x : ℚ) ^ 6 + 142581654318558952375320576 * (x : ℚ) ^ 7 + 19671640470409300284456960 * (x : ℚ) ^ 8 + 2237654579333497714536448 * (x : ℚ) ^ 9 + 211211776996767802865664 * (x : ℚ) ^ 10 + 16593381748629740816384 * (x : ℚ) ^ 11 + 1084989102400712620032 * (x : ℚ) ^ 12 + 58861929839684499456 * (x : ℚ) ^ 13 + 2632262859871825920 * (x : ℚ) ^ 14 + 96001401632051200 * (x : ℚ) ^ 15 + 2809611401637888 * (x : ℚ) ^ 16 + 64400467582976 * (x : ℚ) ^ 17 + 1113709811712 * (x : ℚ) ^ 18 + 13664692224 * (x : ℚ) ^ 19 + 106027008 * (x : ℚ) ^ 20 + 391168 * (x : ℚ) ^ 21) by exact_mod_cast hq
    unfold DZ dZ PZ wZ A B
    simp only [show 2 * 1 ≠ 8 by omega, ↓reduceIte, show 8 - 1 = 7 by rfl]
    push_cast
    simp only [choose_Q_1, choose_Q_7 (by omega : 7 ≤ n), choose_Q_7 (by omega : 7 ≤ n + 1), choose_Q_7 (by omega : 7 ≤ n + 2)]
    push_cast; rw [hnx]; ring
  · suffices hq : ((40320 : ℚ) ^ 2) * (DZ n 8 2 : ℚ) = (720058274765896545189494784000 + 1154607703730230628801367244800 * (x : ℚ) + 880471706388268450252031262720 * (x : ℚ) ^ 2 + 424680500411117583169933541376 * (x : ℚ) ^ 3 + 145352851811703589879996219392 * (x : ℚ) ^ 4 + 37539305705600279712438157312 * (x : ℚ) ^ 5 + 7594076842704443220761411584 * (x : ℚ) ^ 6 + 1232894787474355094273458176 * (x : ℚ) ^ 7 + 163253123869223860422164480 * (x : ℚ) ^ 8 + 17819746532203085078110208 * (x : ℚ) ^ 9 + 1613860826304945733208064 * (x : ℚ) ^ 10 + 121645533375656994801664 * (x : ℚ) ^ 11 + 7631232167087512410112 * (x : ℚ) ^ 12 + 397215636438385637376 * (x : ℚ) ^ 13 + 17044210440159580160 * (x : ℚ) ^ 14 + 596529429745356800 * (x : ℚ) ^ 15 + 16756166074626048 * (x : ℚ) ^ 16 + 368701101346816 * (x : ℚ) ^ 17 + 6122260867072 * (x : ℚ) ^ 18 + 72144758784 * (x : ℚ) ^ 19 + 537786368 * (x : ℚ) ^ 20 + 1906688 * (x : ℚ) ^ 21) by exact_mod_cast hq
    unfold DZ dZ PZ wZ A B
    simp only [show 2 * 2 ≠ 8 by omega, ↓reduceIte, show 8 - 2 = 6 by rfl]
    push_cast
    simp only [choose_Q_2 (by omega : 2 ≤ n), choose_Q_2 (by omega : 2 ≤ n + 1), choose_Q_2 (by omega : 2 ≤ n + 2), choose_Q_6 (by omega : 6 ≤ n), choose_Q_6 (by omega : 6 ≤ n + 1), choose_Q_6 (by omega : 6 ≤ n + 2)]
    push_cast; rw [hnx]; ring
  · suffices hq : ((40320 : ℚ) ^ 2) * (DZ n 8 3 : ℚ) = (731021256864460686244184064000 + 1119617764884101401297079500800 * (x : ℚ) + 815450785493328332470741893120 * (x : ℚ) ^ 2 + 375629099521236736009747562496 * (x : ℚ) ^ 3 + 122770790040876485012427374592 * (x : ℚ) ^ 4 + 30274974292902217610810294272 * (x : ℚ) ^ 5 + 5847098239645331322731069440 * (x : ℚ) ^ 6 + 906129431857592263842791424 * (x : ℚ) ^ 7 + 114509996503134529214038016 * (x : ℚ) ^ 8 + 11926321812433672124837888 * (x : ℚ) ^ 9 + 1030349836669414696630272 * (x : ℚ) ^ 10 + 74063200508693479573504 * (x : ℚ) ^ 11 + 4429396238349518829568 * (x : ℚ) ^ 12 + 219712911788283820032 * (x : ℚ) ^ 13 + 8980472929702916096 * (x : ℚ) ^ 14 + 299251659332734976 * (x : ℚ) ^ 15 + 7998785891217408 * (x : ℚ) ^ 16 + 167379064889344 * (x : ℚ) ^ 17 + 2641285814272 * (x : ℚ) ^ 18 + 29556172800 * (x : ℚ) ^ 19 + 209033216 * (x : ℚ) ^ 20 + 702464 * (x : ℚ) ^ 21) by exact_mod_cast hq
    unfold DZ dZ PZ wZ A B
    simp only [show 2 * 3 ≠ 8 by omega, ↓reduceIte, show 8 - 3 = 5 by rfl]
    push_cast
    simp only [choose_Q_3 (by omega : 3 ≤ n), choose_Q_3 (by omega : 3 ≤ n + 1), choose_Q_3 (by omega : 3 ≤ n + 2), choose_Q_5 (by omega : 5 ≤ n), choose_Q_5 (by omega : 5 ≤ n + 1), choose_Q_5 (by omega : 5 ≤ n + 2)]
    push_cast; rw [hnx]; ring

private lemma PART1_m8_dV0 (n : ℕ) (hn : 14 ≤ n) (x : ℤ) (hx : x = (n : ℤ) - 14) :
    let b := n - 7
    let P8 : ℤ := (x + 9) * (x + 10) * (x + 11) * (x + 12) * (x + 13) * (x + 14) * (x + 15)
    P8 ^ 2 * (V n 8 0 - V n 8 4) = (-(111783377507470905600) - 137749039815914916480 * x - 78581326065054789456 * x ^ 2 - 27506491252370791344 * x ^ 3 - 6600353594790699540 * x ^ 4 - 1148538811430091336 * x ^ 5 - 149465488050278116 * x ^ 6 - 14777444661208440 * x ^ 7 - 1115434059214736 * x ^ 8 - 63968666589288 * x ^ 9 - 2743713384324 * x ^ 10 - 85349973720 * x ^ 11 - 1820313620 * x ^ 12 - 23826000 * x ^ 13 - 144400 * x ^ 14) * T (b + 1) ^ 2 + (1188659856177811180800 + 1456921601761357362240 * x + 827225487592692324768 * x ^ 2 + 288394747408996088400 * x ^ 3 + 68969617760339506008 * x ^ 4 + 11969200779729507360 * x ^ 5 + 1554456246588460560 * x ^ 6 + 153476699466777384 * x ^ 7 + 11576506777654152 * x ^ 8 + 663855245887464 * x ^ 9 + 28490208927408 * x ^ 10 + 887330229480 * x ^ 11 + 18959315856 * x ^ 12 + 248763480 * x ^ 13 + 1512240 * x ^ 14) * T (b + 1) * T b + (1217252866798484006400 + 1502538621796886310720 * x + 858815345966605491024 * x ^ 2 + 301286264392438033824 * x ^ 3 + 72477700621534624428 * x ^ 4 + 12647744736513942456 * x ^ 5 + 1651133796711302718 * x ^ 6 + 163818809790798384 * x ^ 7 + 12413234334799008 * x ^ 8 + 714894465314304 * x ^ 9 + 30803950741968 * x ^ 10 + 962997659856 * x ^ 11 + 20648296620 * x ^ 12 + 271811304 * x ^ 13 + 1657386 * x ^ 14) * T b ^ 2 := by
  intro b P8
  have hbx : (b : ℤ) = x + 7 := by dsimp [b]; omega
  have hP8 : P8 = ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * ((b : ℤ) + 6) * ((b : ℤ) + 7) * ((b : ℤ) + 8) := by
    dsimp [P8]; rw [hbx]; ring
  have hS8 : P8 * T (b + 8) = (39257881200 + 24635130888 * x + 6590734364 * x ^ 2 + 974523572 * x ^ 3 + 86016320 * x ^ 4 + 4532396 * x ^ 5 + 132020 * x ^ 6 + 1640 * x ^ 7) * T (b + 1) + (36941248800 + 23459827428 * x + 6343465632 * x ^ 2 + 946931061 * x ^ 3 + 84296976 * x ^ 4 + 4475982 * x ^ 5 + 131280 * x ^ 6 + 1641 * x ^ 7) * T b := by
    have h := T_lin_8 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination h
  have hS0 : P8 * T (b + 0) = (0) * T (b + 1) + (32432400 + 19471500 * x + 4985316 * x ^ 2 + 705649 * x ^ 3 + 59640 * x ^ 4 + 3010 * x ^ 5 + 84 * x ^ 6 + x ^ 7) * T b := by
    dsimp [P8]; ring
  have hS4 : P8 * T (b + 4) = (556461360 + 342859644 * x + 89964978 * x ^ 2 + 13032842 * x ^ 3 + 1125828 * x ^ 4 + 57998 * x ^ 5 + 1650 * x ^ 6 + 20 * x ^ 7) * T (b + 1) + (549581760 + 342739944 * x + 90902214 * x ^ 2 + 13294563 * x ^ 3 + 1158216 * x ^ 4 + 60120 * x ^ 5 + 1722 * x ^ 6 + 21 * x ^ 7) * T b := by
    have h := T_lin_4 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination (x + 12) * (x + 13) * (x + 14) * (x + 15) * h
  have hTs0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hTs8 : T 8 = 1107 := by rw [T_small_eq (by omega)]; rfl
  have hTs4 : T 4 = 19 := by rw [T_small_eq (by omega)]; rfl
  unfold V
  rw [show 8 - 0 = 8 by rfl, show 8 - 4 = 4 by rfl,
    show n + 1 - 8 + 0 = b + 0 by dsimp [b]; omega,
    show n + 1 - 4 = b + 4 by dsimp [b]; omega, show n + 1 - 8 + 4 = b + 4 by dsimp [b]; omega,
    Nat.sub_zero, show n + 1 = b + 8 by dsimp [b]; omega]
  rw [hTs0, hTs8, hTs4]
  have heq : P8 ^ 2 * ((1 : ℤ) * 1107 * T (b + 8) * T (b + 0) - 19 * 19 * T (b + 4) * T (b + 4)) =
      1107 * (P8 * T (b + 8)) * (P8 * T (b + 0)) - 361 * (P8 * T (b + 4)) * (P8 * T (b + 4)) := by ring
  rw [heq, hS8, hS0, hS4]; ring

private lemma PART1_m8_dV1 (n : ℕ) (hn : 14 ≤ n) (x : ℤ) (hx : x = (n : ℤ) - 14) :
    let b := n - 7
    let P8 : ℤ := (x + 9) * (x + 10) * (x + 11) * (x + 12) * (x + 13) * (x + 14) * (x + 15)
    P8 ^ 2 * (V n 8 1 - V n 8 4) = (60813915942198182400 + 73792360970186598720 * x + 41499070368024078864 * x ^ 2 + 14337107664280173504 * x ^ 3 + 3399552109877075748 * x ^ 4 + 585270042919691052 * x ^ 5 + 75446690236411184 * x ^ 6 + 7398125372025669 * x ^ 7 + 554527358609401 * x ^ 8 + 31617922550409 * x ^ 9 + 1349944569705 * x ^ 10 + 41851153743 * x ^ 11 + 890598415 * x ^ 12 + 11644215 * x ^ 13 + 70571 * x ^ 14) * T (b + 1) ^ 2 + (-(58788890658032371200) - 73955370671600880960 * x - 42993296734468416912 * x ^ 2 - 15310531585772435808 * x ^ 3 - 3731671171855216944 * x ^ 4 - 658570368143423736 * x ^ 5 - 86793434403634059 * x ^ 6 - 8678242688878581 * x ^ 7 - 661585752161169 * x ^ 8 - 38270773934001 * x ^ 9 - 1653740757891 * x ^ 10 - 51767072127 * x ^ 11 - 1109765451 * x ^ 12 - 14584899 * x ^ 13 - 88662 * x ^ 14) * T (b + 1) * T b + (-(109036480043815833600) - 135998534828283079680 * x - 78476731089225466176 * x ^ 2 - 27769758266956578912 * x ^ 3 - 6732446699901012660 * x ^ 4 - 1183006352249089092 * x ^ 5 - 155380902761379537 * x ^ 6 - 15497553893959152 * x ^ 7 - 1179554814618840 * x ^ 8 - 68181441787800 * x ^ 9 - 2946367183950 * x ^ 10 - 92307105072 * x ^ 11 - 1982006964 * x ^ 12 - 26108964 * x ^ 13 - 159201 * x ^ 14) * T b ^ 2 := by
  intro b P8
  have hbx : (b : ℤ) = x + 7 := by dsimp [b]; omega
  have hP8 : P8 = ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * ((b : ℤ) + 6) * ((b : ℤ) + 7) * ((b : ℤ) + 8) := by
    dsimp [P8]; rw [hbx]; ring
  have hS7 : P8 * T (b + 7) = (13541361840 + 8466923736 * x + 2256274872 * x ^ 2 + 332182228 * x ^ 3 + 29181933 * x ^ 4 + 1529737 * x ^ 5 + 44307 * x ^ 6 + 547 * x ^ 7) * T (b + 1) + (12711025440 + 8043588036 * x + 2166467796 * x ^ 2 + 322015161 * x ^ 3 + 28531155 * x ^ 4 + 1507113 * x ^ 5 + 43953 * x ^ 6 + 546 * x ^ 7) * T b := by
    have h := T_lin_7 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination (x + 15) * h
  have hS1 : P8 * T (b + 1) = (32432400 + 19471500 * x + 4985316 * x ^ 2 + 705649 * x ^ 3 + 59640 * x ^ 4 + 3010 * x ^ 5 + 84 * x ^ 6 + x ^ 7) * T (b + 1) + (0) * T b := by
    dsimp [P8]; ring
  have hS4 : P8 * T (b + 4) = (556461360 + 342859644 * x + 89964978 * x ^ 2 + 13032842 * x ^ 3 + 1125828 * x ^ 4 + 57998 * x ^ 5 + 1650 * x ^ 6 + 20 * x ^ 7) * T (b + 1) + (549581760 + 342739944 * x + 90902214 * x ^ 2 + 13294563 * x ^ 3 + 1158216 * x ^ 4 + 60120 * x ^ 5 + 1722 * x ^ 6 + 21 * x ^ 7) * T b := by
    have h := T_lin_4 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination (x + 12) * (x + 13) * (x + 14) * (x + 15) * h
  have hTs1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hTs7 : T 7 = 393 := by rw [T_small_eq (by omega)]; rfl
  have hTs4 : T 4 = 19 := by rw [T_small_eq (by omega)]; rfl
  unfold V
  rw [show 8 - 1 = 7 by rfl, show 8 - 4 = 4 by rfl,
    show n + 1 - 1 = b + 7 by dsimp [b]; omega, show n + 1 - 8 + 1 = b + 1 by dsimp [b]; omega,
    show n + 1 - 4 = b + 4 by dsimp [b]; omega, show n + 1 - 8 + 4 = b + 4 by dsimp [b]; omega]
  rw [hTs1, hTs7, hTs4]
  have heq : P8 ^ 2 * ((1 : ℤ) * 393 * T (b + 7) * T (b + 1) - 19 * 19 * T (b + 4) * T (b + 4)) =
      393 * (P8 * T (b + 7)) * (P8 * T (b + 1)) - 361 * (P8 * T (b + 4)) * (P8 * T (b + 4)) := by ring
  rw [heq, hS7, hS1, hS4]; ring

private lemma PART1_m8_dV2 (n : ℕ) (hn : 14 ≤ n) (x : ℤ) (hx : x = (n : ℤ) - 14) :
    let b := n - 7
    let P8 : ℤ := (x + 9) * (x + 10) * (x + 11) * (x + 12) * (x + 13) * (x + 14) * (x + 15)
    P8 ^ 2 * (V n 8 2 - V n 8 4) = (9250332336968486400 + 11071878512631088320 * x + 6143393434906572624 * x ^ 2 + 2094955255897483608 * x ^ 3 + 490612596206132520 * x ^ 4 + 83485655756631786 * x ^ 5 + 10647274288679075 * x ^ 6 + 1034020957776474 * x ^ 7 + 76853039346835 * x ^ 8 + 4350782750130 * x ^ 9 + 184690844373 * x ^ 10 + 5701037694 * x ^ 11 + 120970009 * x ^ 12 + 1579380 * x ^ 13 + 9572 * x ^ 14) * T (b + 1) ^ 2 + (64518964318962316800 + 79198012111251378240 * x + 45019743530046769008 * x ^ 2 + 15708881168379333000 * x ^ 3 + 3759197437501279308 * x ^ 4 + 652683917300328378 * x ^ 5 + 84792153793072458 * x ^ 6 + 8373622306445958 * x ^ 7 + 631697824277490 * x ^ 8 + 36227943071514 * x ^ 9 + 1554854433894 * x ^ 10 + 48427732746 * x ^ 11 + 1034762298 * x ^ 12 + 13577172 * x ^ 13 + 82536 * x ^ 14) * T (b + 1) * T b + (52540860697384550400 + 65079134198977489920 * x + 37310741804206185984 * x ^ 2 + 13123976866664103792 * x ^ 3 + 3164400156372488820 * x ^ 4 + 553303327326877368 * x ^ 5 + 72355261686914997 * x ^ 6 + 7189098494591196 * x ^ 7 + 545397096079575 * x ^ 8 + 31440479644152 * x ^ 9 + 1355755996629 * x ^ 10 + 42407412156 * x ^ 11 + 909618921 * x ^ 12 + 11976264 * x ^ 13 + 73026 * x ^ 14) * T b ^ 2 := by
  intro b P8
  have hbx : (b : ℤ) = x + 7 := by dsimp [b]; omega
  have hP8 : P8 = ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * ((b : ℤ) + 6) * ((b : ℤ) + 7) * ((b : ℤ) + 8) := by
    dsimp [P8]; rw [hbx]; ring
  have hS6 : P8 * T (b + 6) = (4670683920 + 2908316208 * x + 771556642 * x ^ 2 + 113049611 * x ^ 3 + 9880453 * x ^ 4 + 515111 * x ^ 5 + 14833 * x ^ 6 + 182 * x ^ 7) * T (b + 1) + (4416642720 + 2783395908 * x + 746354334 * x ^ 2 + 110404602 * x ^ 3 + 9731859 * x ^ 4 + 511251 * x ^ 5 + 14823 * x ^ 6 + 183 * x ^ 7) * T b := by
    have h := T_lin_6 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination (x + 14) * (x + 15) * h
  have hS2 : P8 * T (b + 2) = (61261200 + 37179900 * x + 9612608 * x ^ 2 + 1372673 * x ^ 3 + 116945 * x ^ 4 + 5945 * x ^ 5 + 167 * x ^ 6 + 2 * x ^ 7) * T (b + 1) + (86486400 + 53125200 * x + 13881876 * x ^ 2 + 2001072 * x ^ 3 + 171915 * x ^ 4 + 8805 * x ^ 5 + 249 * x ^ 6 + 3 * x ^ 7) * T b := by
    have h := T_lin_2 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination (x + 10) * (x + 11) * (x + 12) * (x + 13) * (x + 14) * (x + 15) * h
  have hS4 : P8 * T (b + 4) = (556461360 + 342859644 * x + 89964978 * x ^ 2 + 13032842 * x ^ 3 + 1125828 * x ^ 4 + 57998 * x ^ 5 + 1650 * x ^ 6 + 20 * x ^ 7) * T (b + 1) + (549581760 + 342739944 * x + 90902214 * x ^ 2 + 13294563 * x ^ 3 + 1158216 * x ^ 4 + 60120 * x ^ 5 + 1722 * x ^ 6 + 21 * x ^ 7) * T b := by
    have h := T_lin_4 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination (x + 12) * (x + 13) * (x + 14) * (x + 15) * h
  have hTs2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
  have hTs6 : T 6 = 141 := by rw [T_small_eq (by omega)]; rfl
  have hTs4 : T 4 = 19 := by rw [T_small_eq (by omega)]; rfl
  unfold V
  rw [show 8 - 2 = 6 by rfl, show 8 - 4 = 4 by rfl,
    show n + 1 - 2 = b + 6 by dsimp [b]; omega, show n + 1 - 8 + 2 = b + 2 by dsimp [b]; omega,
    show n + 1 - 4 = b + 4 by dsimp [b]; omega, show n + 1 - 8 + 4 = b + 4 by dsimp [b]; omega]
  rw [hTs2, hTs6, hTs4]
  have heq : P8 ^ 2 * ((3 : ℤ) * 141 * T (b + 6) * T (b + 2) - 19 * 19 * T (b + 4) * T (b + 4)) =
      423 * (P8 * T (b + 6)) * (P8 * T (b + 2)) - 361 * (P8 * T (b + 4)) * (P8 * T (b + 4)) := by ring
  rw [heq, hS6, hS2, hS4]; ring

private lemma PART1_m8_dV3 (n : ℕ) (hn : 14 ≤ n) (x : ℤ) (hx : x = (n : ℤ) - 14) :
    let b := n - 7
    let P8 : ℤ := (x + 9) * (x + 10) * (x + 11) * (x + 12) * (x + 13) * (x + 14) * (x + 15)
    P8 ^ 2 * (V n 8 3 - V n 8 4) = (6719588868492864000 + 8191286330199336000 * x + 4625931870376818480 * x ^ 2 + 1604227867631365608 * x ^ 3 + 381678851865694692 * x ^ 4 + 65907951767822406 * x ^ 5 + 8518539199768196 * x ^ 6 + 837207770205225 * x ^ 7 + 62873706936619 * x ^ 8 + 3590593028415 * x ^ 9 + 153494122149 * x ^ 10 + 4763059143 * x ^ 11 + 101420593 * x ^ 12 + 1326435 * x ^ 13 + 8039 * x ^ 14) * T (b + 1) ^ 2 + (-(15725072884876992000) - 19628732462864616000 * x - 11333128666241157840 * x ^ 2 - 4011744737093553504 * x ^ 3 - 972695428013164896 * x ^ 4 - 170889297307142832 * x ^ 5 - 22434815162940135 * x ^ 6 - 2235898234227813 * x ^ 7 - 169993866698961 * x ^ 8 - 9812203484373 * x ^ 9 - 423281860551 * x ^ 10 - 13233570759 * x ^ 11 - 283467747 * x ^ 12 - 3723951 * x ^ 13 - 22638 * x ^ 14) * T (b + 1) * T b + (-(20732527665997056000) - 25906780333429632000 * x - 14975182785694972320 * x ^ 2 - 5307671443577185512 * x ^ 3 - 1288695234203231508 * x ^ 4 - 226751904029314206 * x ^ 5 - 29818542574958085 * x ^ 6 - 2977233726511836 * x ^ 7 - 226810615016610 * x ^ 8 - 13120197048306 * x ^ 9 - 567313337718 * x ^ 10 - 17781415848 * x ^ 11 - 381913686 * x ^ 12 - 5031684 * x ^ 13 - 30681 * x ^ 14) * T b ^ 2 := by
  intro b P8
  have hbx : (b : ℤ) = x + 7 := by dsimp [b]; omega
  have hP8 : P8 = ((b : ℤ) + 2) * ((b : ℤ) + 3) * ((b : ℤ) + 4) * ((b : ℤ) + 5) * ((b : ℤ) + 6) * ((b : ℤ) + 7) * ((b : ℤ) + 8) := by
    dsimp [P8]; rw [hbx]; ring
  have hS5 : P8 * T (b + 5) = (1627451280 + 1008462432 * x + 266172382 * x ^ 2 + 38791183 * x ^ 3 + 3371392 * x ^ 4 + 174748 * x ^ 5 + 5002 * x ^ 6 + 61 * x ^ 7) * T (b + 1) + (1505256480 + 944115732 * x + 251882850 * x ^ 2 + 37061502 * x ^ 3 + 3248652 * x ^ 4 + 169674 * x ^ 5 + 4890 * x ^ 6 + 60 * x ^ 7) * T b := by
    have h := T_lin_5 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination (x + 13) * (x + 14) * (x + 15) * h
  have hS3 : P8 * T (b + 3) = (203963760 + 124800444 * x + 32521694 * x ^ 2 + 4679278 * x ^ 3 + 401525 * x ^ 4 + 20551 * x ^ 5 + 581 * x ^ 6 + 7 * x ^ 7) * T (b + 1) + (164324160 + 101802744 * x + 26820330 * x ^ 2 + 3896379 * x ^ 3 + 337215 * x ^ 4 + 17391 * x ^ 5 + 495 * x ^ 6 + 6 * x ^ 7) * T b := by
    have h := T_lin_3 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination (x + 11) * (x + 12) * (x + 13) * (x + 14) * (x + 15) * h
  have hS4 : P8 * T (b + 4) = (556461360 + 342859644 * x + 89964978 * x ^ 2 + 13032842 * x ^ 3 + 1125828 * x ^ 4 + 57998 * x ^ 5 + 1650 * x ^ 6 + 20 * x ^ 7) * T (b + 1) + (549581760 + 342739944 * x + 90902214 * x ^ 2 + 13294563 * x ^ 3 + 1158216 * x ^ 4 + 60120 * x ^ 5 + 1722 * x ^ 6 + 21 * x ^ 7) * T b := by
    have h := T_lin_4 b; rw [hbx] at h; rw [hP8, hbx]; linear_combination (x + 12) * (x + 13) * (x + 14) * (x + 15) * h
  have hTs3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
  have hTs5 : T 5 = 51 := by rw [T_small_eq (by omega)]; rfl
  have hTs4 : T 4 = 19 := by rw [T_small_eq (by omega)]; rfl
  unfold V
  rw [show 8 - 3 = 5 by rfl, show 8 - 4 = 4 by rfl,
    show n + 1 - 3 = b + 5 by dsimp [b]; omega, show n + 1 - 8 + 3 = b + 3 by dsimp [b]; omega,
    show n + 1 - 4 = b + 4 by dsimp [b]; omega, show n + 1 - 8 + 4 = b + 4 by dsimp [b]; omega]
  rw [hTs3, hTs5, hTs4]
  have heq : P8 ^ 2 * ((7 : ℤ) * 51 * T (b + 5) * T (b + 3) - 19 * 19 * T (b + 4) * T (b + 4)) =
      357 * (P8 * T (b + 5)) * (P8 * T (b + 3)) - 361 * (P8 * T (b + 4)) * (P8 * T (b + 4)) := by ring
  rw [heq, hS5, hS3, hS4]; ring

private lemma PART1_nonneg_m8 {n : ℕ} (hn : 14 ≤ n) : 0 ≤ PART1 n 8 := by
  rw [PART1_eq_sum_DZ (by omega)]
  have hid : ∑ k ∈ Finset.range (8 / 2 + 1), DZ n 8 k * V n 8 k =
      (∑ k ∈ Finset.range 4, DZ n 8 k * (V n 8 k - V n 8 4)) +
      V n 8 4 * ∑ k ∈ Finset.range (8 / 2 + 1), DZ n 8 k := by
    rw [show 8 / 2 + 1 = 5 by rfl, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  rw [hid]
  have hsum2 : 0 ≤ V n 8 4 * ∑ k ∈ Finset.range (8 / 2 + 1), DZ n 8 k :=
    mul_nonneg (le_of_lt (V_pos n 8 4)) (sum_DZ_nonneg (by omega))
  suffices hsum1 : 0 ≤ ∑ k ∈ Finset.range 4, DZ n 8 k * (V n 8 k - V n 8 4) by linarith
  -- Prove hsum1 >= 0 via convex quadratic in r = T(b+1)/T(b) where b = n - 7!
  let x : ℤ := (n : ℤ) - 14
  have hx : 0 ≤ x := by omega
  have hxQ : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  let b : ℕ := n - 7
  have hb5 : 5 ≤ b := by omega
  have hTb_pos : (0 : ℚ) < (T b : ℚ) := by exact_mod_cast T_pos b
  have hTb_ne : (T b : ℚ) ≠ 0 := ne_of_gt hTb_pos
  have hb_eq : (b : ℚ) = (x : ℚ) + 7 := by exact_mod_cast (by omega : (b : ℤ) = x + 7)
  have hn_eq : (n : ℚ) = (x : ℚ) + 14 := by push_cast [x]; ring
  let D8 : ℚ := 40320 * ((x : ℚ) + 9) * ((x : ℚ) + 10) * ((x : ℚ) + 11) * ((x : ℚ) + 12) *
    ((x : ℚ) + 13) * ((x : ℚ) + 14) * ((x : ℚ) + 15) * ((x : ℚ) + 16)
  have hD8_pos : (0 : ℚ) < D8 := by positivity
  suffices hq : (0 : ℚ) ≤ D8 ^ 2 * ((∑ k ∈ Finset.range 4, DZ n 8 k * (V n 8 k - V n 8 4) : ℤ) : ℚ) by
    have h0 : (0 : ℚ) ≤ ((∑ k ∈ Finset.range 4, DZ n 8 k * (V n 8 k - V n 8 4) : ℤ) : ℚ) :=
      nonneg_of_mul_nonneg_right hq (sq_pos_of_pos hD8_pos)
    exact_mod_cast h0
  -- Combine factored integer identities for DZ(0..3) and dV(0..3) (ZERO field_simp!)
  have hquad_eq_Z :
      ((40320 : ℤ) * (x + 9) * (x + 10) * (x + 11) * (x + 12) * (x + 13) * (x + 14) * (x + 15) * (x + 16)) ^ 2 *
        (∑ k ∈ Finset.range 4, DZ n 8 k * (V n 8 k - V n 8 4)) =
      part1M8Qa x * T (b + 1) ^ 2 + part1M8Qb x * T (b + 1) * T b + part1M8Qc x * T b ^ 2 := by
    have ⟨hDZ0, hDZ1, hDZ2, hDZ3⟩ := PART1_m8_DZ_eq n hn x rfl
    have hdV0 := PART1_m8_dV0 n hn x rfl
    have hdV1 := PART1_m8_dV1 n hn x rfl
    have hdV2 := PART1_m8_dV2 n hn x rfl
    have hdV3 := PART1_m8_dV3 n hn x rfl
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    let P8 : ℤ := (x + 9) * (x + 10) * (x + 11) * (x + 12) * (x + 13) * (x + 14) * (x + 15)
    have hsplit : ((40320 : ℤ) * (x + 9) * (x + 10) * (x + 11) * (x + 12) * (x + 13) * (x + 14) * (x + 15) * (x + 16)) ^ 2 *
        (DZ n 8 0 * (V n 8 0 - V n 8 4) + DZ n 8 1 * (V n 8 1 - V n 8 4) +
         DZ n 8 2 * (V n 8 2 - V n 8 4) + DZ n 8 3 * (V n 8 3 - V n 8 4)) =
        (x + 16) ^ 2 *
        (((40320 : ℤ) ^ 2 * DZ n 8 0) * (P8 ^ 2 * (V n 8 0 - V n 8 4)) +
         ((40320 : ℤ) ^ 2 * DZ n 8 1) * (P8 ^ 2 * (V n 8 1 - V n 8 4)) +
         ((40320 : ℤ) ^ 2 * DZ n 8 2) * (P8 ^ 2 * (V n 8 2 - V n 8 4)) +
         ((40320 : ℤ) ^ 2 * DZ n 8 3) * (P8 ^ 2 * (V n 8 3 - V n 8 4))) := by
      dsimp [P8]; ring
    rw [hsplit, hDZ0, hDZ1, hDZ2, hDZ3]
    dsimp only at hdV0 hdV1 hdV2 hdV3
    dsimp only [P8]
    rw [hdV0, hdV1, hdV2, hdV3]
    unfold part1M8Qa part1M8Qb part1M8Qc
    ring
  have hquad_eq : D8 ^ 2 * ((∑ k ∈ Finset.range 4, DZ n 8 k * (V n 8 k - V n 8 4) : ℤ) : ℚ) =
      (part1M8Qa x : ℚ) * (T (b + 1) : ℚ) ^ 2 +
      (part1M8Qb x : ℚ) * (T (b + 1) : ℚ) * (T b : ℚ) +
      (part1M8Qc x : ℚ) * (T b : ℚ) ^ 2 := by
    have hq := congrArg (Int.cast : ℤ → ℚ) hquad_eq_Z
    push_cast at hq ⊢
    simpa only [D8] using hq
  rw [hquad_eq]
  let r : ℚ := (T (b + 1) : ℚ) / (T b : ℚ)
  have hr_eq : (T (b + 1) : ℚ) = r * (T b : ℚ) := by dsimp [r]; rw [div_mul_cancel₀ _ hTb_ne]
  have hfac : (part1M8Qa x : ℚ) * (T (b + 1) : ℚ) ^ 2 +
      (part1M8Qb x : ℚ) * (T (b + 1) : ℚ) * (T b : ℚ) +
      (part1M8Qc x : ℚ) * (T b : ℚ) ^ 2 =
      (T b : ℚ) ^ 2 * ((part1M8Qa x : ℚ) * r ^ 2 + (part1M8Qb x : ℚ) * r + (part1M8Qc x : ℚ)) := by
    rw [hr_eq]; ring
  rw [hfac]
  refine mul_nonneg (sq_nonneg _) ?_
  have hbnd := T_ratio_Q_bounds hb5
  rw [hb_eq] at hbnd
  have hqa_ge : (0 : ℚ) ≤ (part1M8Qa x : ℚ) := by exact_mod_cast poly_part1_m8_convex x hx
  apply convex_poly_on_ray hqa_ge hbnd.1
  · have hp : (0 : ℚ) ≤ 2 * (part1M8Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 7) + 1)) +
        (part1M8Qb x : ℚ) * (2 * ((x : ℚ) + 7) + 2) := by
      exact_mod_cast poly_part1_m8_derivL x hx
    have hden : (0 : ℚ) < 2 * ((x : ℚ) + 7) + 2 := by positivity
    have hrew : 2 * (part1M8Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 7) + 1) / (2 * ((x : ℚ) + 7) + 2)) +
        (part1M8Qb x : ℚ) =
        (2 * (part1M8Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 7) + 1)) +
         (part1M8Qb x : ℚ) * (2 * ((x : ℚ) + 7) + 2)) / (2 * ((x : ℚ) + 7) + 2) := by
      field_simp
    rw [hrew]; exact div_nonneg hp (le_of_lt hden)
  · have hp : (0 : ℚ) ≤ (part1M8Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 7) + 1)) ^ 2 +
        (part1M8Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 7) + 1)) * (2 * ((x : ℚ) + 7) + 2) +
        (part1M8Qc x : ℚ) * (2 * ((x : ℚ) + 7) + 2) ^ 2 := by
      exact_mod_cast poly_part1_m8_fL x hx
    have hden : (0 : ℚ) < (2 * ((x : ℚ) + 7) + 2) ^ 2 := by positivity
    have hrew : (part1M8Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 7) + 1) / (2 * ((x : ℚ) + 7) + 2)) ^ 2 +
        (part1M8Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 7) + 1) / (2 * ((x : ℚ) + 7) + 2)) +
        (part1M8Qc x : ℚ) =
        ((part1M8Qa x : ℚ) * (3 * (2 * ((x : ℚ) + 7) + 1)) ^ 2 +
         (part1M8Qb x : ℚ) * (3 * (2 * ((x : ℚ) + 7) + 1)) * (2 * ((x : ℚ) + 7) + 2) +
         (part1M8Qc x : ℚ) * (2 * ((x : ℚ) + 7) + 2) ^ 2) / (2 * ((x : ℚ) + 7) + 2) ^ 2 := by
      field_simp
    rw [hrew]; exact div_nonneg hp (le_of_lt hden)

/-! ### Part 3G: PART2_1 >= 0 for n >= 14, 1 <= m <= n -/

private def pair1 (n m k : ℕ) : ℤ :=
  (T (n + 1 - k) * T (n + 1 - m + k) - T (n - k) * T (n + 2 - m + k)) *
  (c1Z n m (m - 1 - k) * T (k + 1) * T (m - 1 - k) - c1Z n m k * T k * T (m - k))

private def kmTerm (n m : ℕ) : ℤ :=
  c1Z n m m * T m * (T (n - m) * T (n + 2) - T (n + 1 - m) * T (n + 1))

private lemma sum_range_pair_m (m : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range m, f k =
      (∑ k ∈ Finset.range (m / 2), (f k + f (m - 1 - k))) +
      (if m % 2 = 1 then f (m / 2) else 0) := by
  have hsplit : ∑ k ∈ Finset.range m, f k =
      (∑ k ∈ Finset.range (m / 2), f k) +
      (if m % 2 = 1 then f (m / 2) else 0) +
      (∑ k ∈ Finset.range (m / 2), f (m - 1 - k)) := by
    have hlow : ∑ k ∈ Finset.range (m / 2 + (if m % 2 = 1 then 1 else 0)), f k =
        (∑ k ∈ Finset.range (m / 2), f k) + (if m % 2 = 1 then f (m / 2) else 0) := by
      split_ifs
      · rw [Finset.sum_range_succ]
      · simp
    have htot : m = (m / 2 + (if m % 2 = 1 then 1 else 0)) + m / 2 := by
      split_ifs <;> omega
    conv_lhs => rw [htot, Finset.sum_range_add]
    rw [hlow]
    congr 1
    refine Finset.sum_bij (fun j _ => m / 2 - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
    · intro i hi
      have := Finset.mem_range.mp hi
      exact ⟨m / 2 - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have := Finset.mem_range.mp hj
      congr 1; split_ifs <;> omega
  rw [hsplit, Finset.sum_add_distrib]
  ring

private lemma PART2_1_eq_pairs {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    PART2_1 n m = (∑ k ∈ Finset.range (m / 2), pair1 n m k) + kmTerm n m := by
  unfold PART2_1
  rw [Finset.sum_range_succ, sum_range_pair_m]
  have hmid : (if m % 2 = 1 then c1Z n m (m / 2) * (U n m (m / 2) - V n m (m / 2)) else 0) = 0 := by
    split_ifs with hodd
    · have hUV : U n m (m / 2) = V n m (m / 2) := by
        unfold U V
        rw [show n - m / 2 = n + 1 - m + m / 2 by omega,
          show n + 2 - m + m / 2 = n + 1 - m / 2 by omega]
        ring
      rw [hUV, sub_self, mul_zero]
    · rfl
  rw [hmid, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkh : 2 * k + 2 ≤ m := by have := Finset.mem_range.mp hk; omega
    unfold pair1 U V
    rw [show m - (m - 1 - k) = k + 1 by omega,
      show n - (m - 1 - k) = n + 1 - m + k by omega,
      show n + 2 - m + (m - 1 - k) = n + 1 - k by omega,
      show n + 1 - (m - 1 - k) = n + 2 - m + k by omega,
      show n + 1 - m + (m - 1 - k) = n - k by omega]
    ring
  · unfold kmTerm U V
    have hT0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
    rw [Nat.sub_self, show n + 2 - m + m = n + 2 by omega,
      show n + 1 - m + m = n + 1 by omega, hT0]
    ring

private lemma c1Z_nonneg {n m k : ℕ} (hk : k ≤ m) (hm : m ≤ n + 1) : 0 ≤ c1Z n m k := by
  unfold c1Z
  have h1 := A_nonneg n m k
  have h2 := CZ_sub_wZ_nonneg hk hm
  have h3 := le_of_lt (B_pos hk hm)
  positivity

private lemma B_ratio_lk {n m k : ℕ} (hm : m ≤ n + 1) (hk : 2 * k + 2 ≤ m) :
    ((k + 1 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2) * B n m (m - 1 - k) =
    ((m - k : ℤ) ^ 2) * ((n + 1 - k : ℤ) ^ 2) * B n m k := by
  have hBsym : B n m (m - 1 - k) = B n m (k + 1) := by
    rw [← B_symm (by omega : k + 1 ≤ m), show m - (k + 1) = m - 1 - k by omega]
  rw [hBsym]
  have h1 := binom_id1 (n := n) (m := m) (k := k) (by omega) hm
  have h2 := binom_id2 (n := n) (m := m) (k := k) (by omega) hm
  have hApos : 0 < A n m k := by
    unfold A
    have c1 : 0 < n.choose k := Nat.choose_pos (by omega)
    have c2 : 0 < (n + 2).choose (m - k) := Nat.choose_pos (by omega)
    positivity
  have hscale : ((n + 1 : ℤ) ^ 2) * ((n + 2 : ℤ) ^ 2) * A n m k *
      (((k + 1 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2) * B n m (k + 1)) =
      ((n + 1 : ℤ) ^ 2) * ((n + 2 : ℤ) ^ 2) * A n m k *
      (((m - k : ℤ) ^ 2) * ((n + 1 - k : ℤ) ^ 2) * B n m k) := by
    linear_combination ((n + 1 : ℤ) ^ 2 * ((n + 2 - m + k : ℤ) ^ 2) * A n m k) * h2.symm +
      ((n + 1 : ℤ) ^ 2 * ((m - k : ℤ) ^ 2) * A n m k) * h1
  have hne : ((n + 1 : ℤ) ^ 2) * ((n + 2 : ℤ) ^ 2) * A n m k ≠ 0 := by positivity
  exact mul_left_cancel₀ hne hscale

private lemma p21_scaled_eqs {n m k : ℕ} (hmn : m ≤ n) (hk : 2 * k + 2 ≤ m) :
    let u : ℤ := (m : ℤ) - 2 * (k : ℤ) - 2
    let d : ℤ := (n : ℤ) - (m : ℤ)
    ((n + 1 : ℤ) * ((k + 1 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2) * c1Z n m k =
      ((n + 2 : ℤ) ^ 2) * B n m k * p21ScaledR (k : ℤ) u (d + 1)) ∧
    ((n + 1 : ℤ) * ((k + 1 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2) * c1Z n m (m - 1 - k) =
      ((n + 2 : ℤ) ^ 2) * B n m k * p21ScaledL (k : ℤ) u (d + 1)) := by
  intro u d
  have hu : 0 ≤ u := by omega
  have hd : 0 ≤ d := by omega
  have hBk : 0 < B n m k := B_pos (by omega) (by omega)
  have hBl : B n m (m - 1 - k) = B n m (k + 1) := by
    rw [← B_symm (by omega : k + 1 ≤ m), show m - (k + 1) = m - 1 - k by omega]
  have hA1 := binom_id1 (n := n) (m := m) (k := k) (by omega) (by omega)
  have hA2 := binom_id1 (n := n) (m := m) (k := m - 1 - k) (by omega) (by omega)
  have hBr := B_ratio_lk (n := n) (m := m) (k := k) (by omega) hk
  have hsub_l : ((m - 1 - k : ℕ) : ℤ) = (m : ℤ) - 1 - k := by omega
  rw [hsub_l] at hA2
  -- Scaled expressions:
  --   (n+1) * (k+1)^2 * (n+2-m+k)^2 * c1Z(l) = (n+2)^2 * B_k * p21ScaledL(k, u, d+1)
  --   (n+1) * (k+1)^2 * (n+2-m+k)^2 * c1Z(k) = (n+2)^2 * B_k * p21ScaledR(k, u, d+1)
  have hc1R : (n + 1 : ℤ) * ((k + 1 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2) * c1Z n m k =
      ((n + 2 : ℤ) ^ 2) * B n m k * p21ScaledR (k : ℤ) u (d + 1) := by
    unfold c1Z p21ScaledR
    dsimp only
    have hm_u : 2 * (k : ℤ) + u + 2 = (m : ℤ) := by omega
    have hn1_d : (d + 1) + (m : ℤ) = (n : ℤ) + 1 := by omega
    rw [hm_u, hn1_d]
    have hC_m : (m : ℤ) * (2 * ((n : ℤ) + 1) - (m : ℤ)) * (((n : ℤ) + 1) + 1) ^ 2 = CZ n m := by
      unfold CZ; ring
    have hW_m : (2 * ((n : ℤ) + 1) * (k : ℤ) - (m : ℤ) * (((n : ℤ) + 1) - 1)) ^ 2 = wZ n m k := by
      unfold wZ; ring
    rw [hC_m, hW_m]
    linear_combination ((k + 1 : ℤ) ^ 2 * (wZ n m k) ^ 2) * hA1
  have hc1L : (n + 1 : ℤ) * ((k + 1 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2) * c1Z n m (m - 1 - k) =
      ((n + 2 : ℤ) ^ 2) * B n m k * p21ScaledL (k : ℤ) u (d + 1) := by
    have hpos_nk : ((n + 1 - k : ℤ) ^ 2) ≠ 0 := by
      have : (0 : ℤ) < (n : ℤ) + 1 - k := by omega
      positivity
    apply mul_left_cancel₀ hpos_nk
    unfold c1Z p21ScaledL
    dsimp only
    rw [hsub_l]
    have hm_u : 2 * (k : ℤ) + u + 2 = (m : ℤ) := by omega
    have hn1_d : (d + 1) + (m : ℤ) = (n : ℤ) + 1 := by omega
    rw [hm_u, hn1_d]
    have hC_m : (m : ℤ) * (2 * ((n : ℤ) + 1) - (m : ℤ)) * (((n : ℤ) + 1) + 1) ^ 2 = CZ n m := by
      unfold CZ; ring
    have hW_m : (2 * ((n : ℤ) + 1) * ((m : ℤ) - 1 - (k : ℤ)) -
        (m : ℤ) * (((n : ℤ) + 1) - 1)) ^ 2 = wZ n m ((m : ℤ) - 1 - k) := by
      unfold wZ; ring
    rw [hC_m, hW_m]
    have hA2' : ((n + 1 : ℤ) ^ 2) * ((n + 1 - k : ℤ) ^ 2) * A n m (m - 1 - k) =
        ((n + 2 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2) * B n m (m - 1 - k) := by
      have e1 : (n : ℤ) + 2 - m + ((m : ℤ) - 1 - k) = (n : ℤ) + 1 - k := by ring
      have e2 : (n : ℤ) + 1 - ((m : ℤ) - 1 - k) = (n : ℤ) + 2 - m + k := by ring
      rw [e1, e2] at hA2; exact hA2
    have hmul_step : (n + 1 - k : ℤ) ^ 2 * ((n + 1 : ℤ) * (k + 1 : ℤ) ^ 2 * (n + 2 - m + k : ℤ) ^ 2 *
        ((n + 1 : ℤ) * wZ n m (↑m - 1 - ↑k) ^ 2 * A n m (m - 1 - k) +
         2 * (n + 2 : ℤ) ^ 2 * m * (CZ n m - wZ n m (↑m - 1 - ↑k)) * (n + 1 - (↑m - 1 - ↑k)) ^ 2 *
           B n m (m - 1 - k))) =
        (n + 2 : ℤ) ^ 2 * ((n + 2 - m + k : ℤ) ^ 2 * ((wZ n m (↑m - 1 - ↑k)) ^ 2 +
          2 * (n + 1 : ℤ) * m * (CZ n m - wZ n m (↑m - 1 - ↑k)) * (n + 1 - k : ℤ) ^ 2)) *
          ((k + 1 : ℤ) ^ 2 * (n + 2 - m + k : ℤ) ^ 2 * B n m (m - 1 - k)) := by
      linear_combination ((k + 1 : ℤ) ^ 2 * (n + 2 - m + k : ℤ) ^ 2 * (wZ n m (↑m - 1 - ↑k)) ^ 2) * hA2'
    rw [hmul_step, hBr]; ring
  exact ⟨hc1R, hc1L⟩

private lemma p21_inner_nonneg {n m k : ℕ} (hmn : m ≤ n) (hk : 2 * k + 2 ≤ m) :
    0 ≤ c1Z n m (m - 1 - k) * T (k + 1) * T (m - 1 - k) - c1Z n m k * T k * T (m - k) := by
  let u : ℤ := (m : ℤ) - 2 * (k : ℤ) - 2
  let d : ℤ := (n : ℤ) - (m : ℤ)
  have hu : 0 ≤ u := by omega
  have hd : 0 ≤ d := by omega
  have hBk : 0 < B n m k := B_pos (by omega) (by omega)
  have ⟨hc1R, hc1L⟩ := p21_scaled_eqs hmn hk
  have hS_pos : 0 < (n + 1 : ℤ) * ((k + 1 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2) := by
    have : (0 : ℤ) < (n : ℤ) + 2 - m + k := by omega
    positivity
  have hC_pos : 0 < ((n + 2 : ℤ) ^ 2) * B n m k := by positivity
  -- Now compare T(k+1)*T(m-1-k) vs T(k)*T(m-k) in the 3 cases k=0, k=1, k>=2!
  have hTm3 : T (m - k) ≤ 3 * T (m - 1 - k) := by
    rw [show m - k = (m - 1 - k) + 1 by omega]; exact T_upper_3 (m - 1 - k)
  have hTmk1_pos : 0 < T (m - 1 - k) := T_pos (m - 1 - k)
  have hTk_pos : 0 < T k := T_pos k
  have hcL_nonneg : 0 ≤ p21ScaledL (k : ℤ) u (d + 1) := by
    have h1 := c1Z_nonneg (n := n) (m := m) (k := m - 1 - k) (by omega) (by omega)
    have h2 : 0 ≤ ((n + 2 : ℤ) ^ 2) * B n m k * p21ScaledL (k : ℤ) u (d + 1) := by
      rw [← hc1L]; exact mul_nonneg (le_of_lt hS_pos) h1
    exact nonneg_of_mul_nonneg_right h2 hC_pos
  have hscaled_goal : 0 ≤ p21ScaledL (k : ℤ) u (d + 1) * T (k + 1) * T (m - 1 - k) -
      p21ScaledR (k : ℤ) u (d + 1) * T k * T (m - k) →
      0 ≤ c1Z n m (m - 1 - k) * T (k + 1) * T (m - 1 - k) - c1Z n m k * T k * T (m - k) := by
    intro h
    have hmul : ((n + 1 : ℤ) * ((k + 1 : ℤ) ^ 2) * ((n + 2 - m + k : ℤ) ^ 2)) *
        (c1Z n m (m - 1 - k) * T (k + 1) * T (m - 1 - k) - c1Z n m k * T k * T (m - k)) =
        (((n + 2 : ℤ) ^ 2) * B n m k) *
        (p21ScaledL (k : ℤ) u (d + 1) * T (k + 1) * T (m - 1 - k) -
         p21ScaledR (k : ℤ) u (d + 1) * T k * T (m - k)) := by
      linear_combination (T (k + 1) * T (m - 1 - k)) * hc1L - (T k * T (m - k)) * hc1R
    exact nonneg_of_mul_nonneg_right (by rw [hmul]; exact mul_nonneg (le_of_lt hC_pos) h) hS_pos
  apply hscaled_goal
  have hR_nonneg_all : 0 ≤ p21ScaledR (k : ℤ) u (d + 1) := by
    have h1 := c1Z_nonneg (n := n) (m := m) (k := k) (by omega) (by omega)
    have h2 : 0 ≤ ((n + 2 : ℤ) ^ 2) * B n m k * p21ScaledR (k : ℤ) u (d + 1) := by
      rw [← hc1R]; exact mul_nonneg (le_of_lt hS_pos) h1
    exact nonneg_of_mul_nonneg_right h2 hC_pos
  by_cases hk0 : k = 0
  · subst hk0
    have hT0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
    have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
    rw [hT0, hT1]
    have hp := poly_p21_inner_k0 u d hu hd
    have hR_nonneg : 0 ≤ p21ScaledR 0 u (d + 1) := by simpa using hR_nonneg_all
    simp only [Nat.cast_zero, Nat.sub_zero] at hTm3 hTmk1_pos ⊢
    have hm1 : p21ScaledR 0 u (d + 1) * T m ≤ 3 * p21ScaledR 0 u (d + 1) * T (m - 1) := by
      have h := mul_le_mul_of_nonneg_left hTm3 hR_nonneg
      linarith
    have hm2 : 3 * p21ScaledR 0 u (d + 1) * T (m - 1) ≤ p21ScaledL 0 u (d + 1) * T (m - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hTmk1_pos)
    linarith
  · by_cases hk1 : k = 1
    · subst hk1
      have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
      have hT2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
      rw [hT1, hT2]
      have hp := poly_p21_inner_k1 u d hu hd
      have hR_nonneg : 0 ≤ p21ScaledR 1 u (d + 1) := by simpa using hR_nonneg_all
      simp only [Nat.cast_one]
      have hm1 : p21ScaledR 1 u (d + 1) * T (m - 1) ≤ 3 * p21ScaledR 1 u (d + 1) * T (m - 1 - 1) := by
        have h := mul_le_mul_of_nonneg_left hTm3 hR_nonneg
        linarith
      have hm2 : 3 * p21ScaledR 1 u (d + 1) * T (m - 1 - 1) ≤ 3 * p21ScaledL 1 u (d + 1) * T (m - 1 - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hTmk1_pos)
      linarith
    · -- k >= 2!
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k2
        · exact absurd rfl hk0
        · exact absurd rfl hk1
        · exact Nat.le_add_left 2 k2
      have hk1_ge : 1 ≤ k := le_trans (by norm_num) hk2
      have hTstep := T_lower_step k hk1_ge
      let k' : ℤ := (k : ℤ) - 2
      have hk' : 0 ≤ k' := sub_nonneg.mpr (by exact_mod_cast hk2)
      have hp := poly_p21_inner_kge2 k' u d hk' hu hd
      have hk_eq : k' + 2 = (k : ℤ) := sub_add_cancel (k : ℤ) 2
      have hk3_eq : k' + 3 = (k : ℤ) + 1 := by dsimp [k']; ring
      have hk4_eq : k' + 4 = (k : ℤ) + 2 := by dsimp [k']; ring
      rw [hk_eq, hk3_eq, hk4_eq] at hp
      have hstep_abs : ∀ (kz L R Tk Tk1 Tmk Tmk1 : ℤ),
          0 < kz + 2 → 0 ≤ L → 0 ≤ R → 0 ≤ Tk → 0 ≤ Tmk1 →
          3 * (kz + 1) * Tk ≤ (kz + 2) * Tk1 →
          Tmk ≤ 3 * Tmk1 →
          0 ≤ (kz + 1) * L - (kz + 2) * R →
          0 ≤ L * Tk1 * Tmk1 - R * Tk * Tmk := by
        intro kz L R Tk Tk1 Tmk Tmk1 hkz hL hR hTk hTmk1 h1 h2 h3
        have hmul1 : L * (3 * (kz + 1) * Tk) * Tmk1 ≤ L * ((kz + 2) * Tk1) * Tmk1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL) hTmk1
        have hmul2 : R * (kz + 2) * Tk * Tmk ≤ R * (kz + 2) * Tk * (3 * Tmk1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hprod : 0 ≤ 3 * Tk * Tmk1 * ((kz + 1) * L - (kz + 2) * R) :=
          mul_nonneg (by positivity) h3
        have hcomb : 0 ≤ (kz + 2) * (L * Tk1 * Tmk1 - R * Tk * Tmk) := by linarith
        exact nonneg_of_mul_nonneg_right hcomb hkz
      exact hstep_abs (k : ℤ) (p21ScaledL (k : ℤ) u (d + 1)) (p21ScaledR (k : ℤ) u (d + 1))
        (T k) (T (k + 1)) (T (m - k)) (T (m - 1 - k))
        (by positivity) hcL_nonneg hR_nonneg_all (le_of_lt (T_pos k)) (le_of_lt hTmk1_pos)
        hTstep hTm3 hp

private lemma pair1_nonneg {n m k : ℕ} (hn : 14 ≤ n) (hmn : m ≤ n) (hk : 2 * k + 2 ≤ m)
    (hne : ¬ (m = n ∧ k = 0)) : 0 ≤ pair1 n m k := by
  unfold pair1
  have h1 : 0 ≤ T (n + 1 - k) * T (n + 1 - m + k) - T (n - k) * T (n + 2 - m + k) := by
    have h := T_pair_ge (a := n + 1 - m + k) (b := n + 1 - k) (by omega) (by omega) (by omega)
    rw [show n + 1 - m + k + 1 = n + 2 - m + k by omega, show n + 1 - k - 1 = n - k by omega] at h
    linarith
  exact mul_nonneg h1 (p21_inner_nonneg hmn hk)

private lemma kmTerm_nonneg {n m : ℕ} (hn : 14 ≤ n) (hmn : m ≤ n) (hne : m ≠ n - 1) :
    0 ≤ kmTerm n m := by
  unfold kmTerm
  have h1 : 0 ≤ c1Z n m m := c1Z_nonneg le_rfl (by omega)
  have h2 : 0 ≤ T m := le_of_lt (T_pos m)
  have h3 : 0 ≤ T (n - m) * T (n + 2) - T (n + 1 - m) * T (n + 1) := by
    have h := T_pair_ge (a := n - m) (b := n + 2) (by omega) (by omega) (by omega)
    rw [show n - m + 1 = n + 1 - m by omega, show n + 2 - 1 = n + 1 by omega] at h
    linarith
  exact mul_nonneg (mul_nonneg h1 h2) h3

private lemma PART2_1_bdry_nm1 {n : ℕ} (hn : 14 ≤ n) :
    0 ≤ pair1 n (n - 1) 0 + kmTerm n (n - 1) := by
  unfold pair1 kmTerm
  simp only [Nat.sub_zero, Nat.zero_add, Nat.add_zero]
  have hT0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hT2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
  have hT3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
  rw [show n + 1 - (n - 1) = 2 by omega, show n + 2 - (n - 1) = 3 by omega,
    show n - (n - 1) = 1 by omega, show n - 1 - 1 = n - 2 by omega, hT0, hT1, hT2, hT3]
  -- T-factor comparison: 3*T(n+1) - 7*T(n) >= 3*T(n+1) - T(n+2) >= 0!
  have h11_n := T_lower_11_4 n (by omega)
  have h11_n1 := T_lower_11_4 (n + 1) (by omega)
  have hT_pos_n := T_pos n; have hT_pos_n1 := T_pos (n + 1)
  have hT_pos_nm1 := T_pos (n - 1); have hT_pos_nm2 := T_pos (n - 2)
  have hTm3 : T (n - 1) ≤ 3 * T (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega]; exact T_upper_3 (n - 2)
  have h3Tn1 : T (n + 2) ≤ 3 * T (n + 1) := T_upper_3 (n + 1)
  have hF1 : 0 ≤ 3 * T (n + 1) - T (n + 2) := by linarith
  have hF2 : 3 * T (n + 1) - T (n + 2) ≤ 3 * T (n + 1) - 7 * T n := by nlinarith
  -- Coefficient comparison: c1Z(n-2) >= 3*(c1Z(0) + c1Z(n-1)) via poly_p21_bdry_nm1!
  have hc_ineq : 3 * (c1Z n (n - 1) 0 + c1Z n (n - 1) (n - 1)) ≤ c1Z n (n - 1) (n - 2) := by
    let x : ℤ := (n : ℤ) - 14
    have hx : 0 ≤ x := by omega
    have hpoly : (0 : ℚ) ≤ (p21BdryNm1LHS x : ℚ) := by exact_mod_cast poly_p21_bdry_nm1 x hx
    have hB0_pos : (0 : ℚ) < (B n (n - 1) 0 : ℚ) := by exact_mod_cast B_pos (by omega) (by omega)
    have hden_pos : (0 : ℚ) < 9 * ((n : ℚ) + 1) ^ 2 := by positivity
    suffices hq : (0 : ℚ) ≤ (9 * ((n : ℚ) + 1) ^ 2 / (B n (n - 1) 0 : ℚ)) *
        ((c1Z n (n - 1) (n - 2) - 3 * (c1Z n (n - 1) 0 + c1Z n (n - 1) (n - 1)) : ℤ) : ℚ) by
      have h0 := nonneg_of_mul_nonneg_right hq (div_pos hden_pos hB0_pos)
      have h0z : 0 ≤ c1Z n (n - 1) (n - 2) - 3 * (c1Z n (n - 1) 0 + c1Z n (n - 1) (n - 1)) := by
        exact_mod_cast h0
      linarith
    have heq : (9 * ((n : ℚ) + 1) ^ 2 / (B n (n - 1) 0 : ℚ)) *
        ((c1Z n (n - 1) (n - 2) - 3 * (c1Z n (n - 1) 0 + c1Z n (n - 1) (n - 1)) : ℤ) : ℚ) =
        (p21BdryNm1LHS x : ℚ) := by
      unfold c1Z A B CZ wZ p21BdryNm1LHS
      have hs1 : (n + 1).choose (n - 1) = (n + 1).choose 2 := by
        rw [← Nat.choose_symm (by omega : 2 ≤ n + 1), show n + 1 - 2 = n - 1 by omega]
      have hs2 : (n + 1).choose (n - 2) = (n + 1).choose 3 := by
        rw [← Nat.choose_symm (by omega : 3 ≤ n + 1), show n + 1 - 3 = n - 2 by omega]
      have hs3 : (n + 2).choose (n - 1) = (n + 2).choose 3 := by
        rw [← Nat.choose_symm (by omega : 3 ≤ n + 2), show n + 2 - 3 = n - 1 by omega]
      have hs4 : n.choose (n - 1) = n.choose 1 := by
        rw [← Nat.choose_symm (by omega : 1 ≤ n)]
      have hs5 : n.choose (n - 2) = n.choose 2 := by
        rw [← Nat.choose_symm (by omega : 2 ≤ n)]
      simp only [Nat.sub_zero, Nat.sub_self, show n - 1 - (n - 2) = 1 by omega,
        hs1, hs2, hs3, hs4, hs5]
      have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hsub2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      push_cast [hsub1, hsub2]
      simp only [choose_Q_0, choose_Q_1, choose_Q_2 (by omega : 2 ≤ n),
        choose_Q_2 (by omega : 2 ≤ n + 1), choose_Q_3 (by omega : 3 ≤ n + 1),
        choose_Q_3 (by omega : 3 ≤ n + 2)]
      push_cast
      have hnx : (n : ℚ) = (x : ℚ) + 14 := by push_cast [x]; ring
      rw [hnx]
      have hxQ : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      have hne1 : (x : ℚ) + 14 ≠ 0 := by positivity
      have hne2 : (x : ℚ) + 15 ≠ 0 := by positivity
      have hne1' : (x : ℚ) + 14 + 1 - 1 ≠ 0 := by linarith
      have hne2' : (x : ℚ) + 14 + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [heq]; exact hpoly
  have hc0 := c1Z_nonneg (n := n) (m := n - 1) (k := 0) (by omega) (by omega)
  have hcm := c1Z_nonneg (n := n) (m := n - 1) (k := n - 1) (by omega) (by omega)
  have hcm2 := c1Z_nonneg (n := n) (m := n - 1) (k := n - 2) (by omega) (by omega)
  have h2nd : c1Z n (n - 1) (n - 1) * T (n - 1) ≤
      c1Z n (n - 1) (n - 2) * 1 * T (n - 2) - c1Z n (n - 1) 0 * 1 * T (n - 1) := by
    have hm1 : c1Z n (n - 1) (n - 2) * T (n - 1) ≤ 3 * (c1Z n (n - 1) (n - 2) * T (n - 2)) := by nlinarith
    nlinarith
  have hprod : (3 * T (n + 1) - T (n + 2)) * (c1Z n (n - 1) (n - 1) * T (n - 1)) ≤
      (3 * T (n + 1) - 7 * T n) * (c1Z n (n - 1) (n - 2) * 1 * T (n - 2) - c1Z n (n - 1) 0 * 1 * T (n - 1)) :=
    mul_le_mul hF2 h2nd (by positivity) (by linarith)
  linarith

private lemma PART2_1_bdry_n {n : ℕ} (hn : 14 ≤ n) :
    0 ≤ pair1 n n 0 + pair1 n n 1 := by
  unfold pair1
  simp only [Nat.sub_zero, Nat.add_zero]
  have hT0 : T 0 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hT2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
  have hT3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
  rw [show n + 1 - n = 1 by omega, show n + 2 - n = 2 by omega,
    show n + 1 - 1 = n by omega, show (1 + 1 : ℕ) = 2 by rfl,
    show (2 + 1 : ℕ) = 3 by rfl, show (0 + 1 : ℕ) = 1 by rfl,
    show n - 1 - 1 = n - 2 by omega, hT0, hT1, hT2, hT3]
  have h11_nm1 := T_lower_11_4 (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at h11_nm1
  have h11_n := T_lower_11_4 n (by omega)
  have h3_n := T_upper_3 n
  have h3_nm2 : T (n - 1) ≤ 3 * T (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega]; exact T_upper_3 (n - 2)
  have hTn := T_pos n; have hTnm1 := T_pos (n - 1); have hTnm2 := T_pos (n - 2)
  have hF1 : 0 ≤ 3 * T n - T (n + 1) := by linarith
  have hF2 : 3 * T n - T (n + 1) ≤ 3 * T n - 7 * T (n - 1) := by nlinarith
  have hc_ineq : c1Z n n 1 + c1Z n n (n - 1) ≤ c1Z n n (n - 2) := by
    let x : ℤ := (n : ℤ) - 14
    have hx : 0 ≤ x := by omega
    have hpoly : (0 : ℚ) ≤ (p21BdryNLHS x : ℚ) := by exact_mod_cast poly_p21_bdry_n x hx
    have hB0_pos : (0 : ℚ) < (B n n 0 : ℚ) := by exact_mod_cast B_pos (by omega) (by omega)
    have hden_pos : (0 : ℚ) < 144 * ((n : ℚ) + 1) ^ 2 := by positivity
    suffices hq : (0 : ℚ) ≤ (144 * ((n : ℚ) + 1) ^ 2 / (B n n 0 : ℚ)) *
        ((c1Z n n (n - 2) - c1Z n n 1 - c1Z n n (n - 1) : ℤ) : ℚ) by
      have h0 := nonneg_of_mul_nonneg_right hq (div_pos hden_pos hB0_pos)
      have h0z : 0 ≤ c1Z n n (n - 2) - c1Z n n 1 - c1Z n n (n - 1) := by exact_mod_cast h0
      linarith
    have heq : (144 * ((n : ℚ) + 1) ^ 2 / (B n n 0 : ℚ)) *
        ((c1Z n n (n - 2) - c1Z n n 1 - c1Z n n (n - 1) : ℤ) : ℚ) =
        (p21BdryNLHS x : ℚ) := by
      unfold c1Z A B CZ wZ p21BdryNLHS
      have hs1 : (n + 1).choose n = (n + 1).choose 1 := by
        rw [← Nat.choose_symm (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
      have hs2 : (n + 1).choose (n - 1) = (n + 1).choose 2 := by
        rw [← Nat.choose_symm (by omega : 2 ≤ n + 1), show n + 1 - 2 = n - 1 by omega]
      have hs3 : (n + 1).choose (n - 2) = (n + 1).choose 3 := by
        rw [← Nat.choose_symm (by omega : 3 ≤ n + 1), show n + 1 - 3 = n - 2 by omega]
      have hs4 : (n + 2).choose (n - 1) = (n + 2).choose 3 := by
        rw [← Nat.choose_symm (by omega : 3 ≤ n + 2), show n + 2 - 3 = n - 1 by omega]
      have hs5 : n.choose (n - 1) = n.choose 1 := by
        rw [← Nat.choose_symm (by omega : 1 ≤ n)]
      have hs6 : n.choose (n - 2) = n.choose 2 := by
        rw [← Nat.choose_symm (by omega : 2 ≤ n)]
      simp only [Nat.sub_zero, show n - (n - 1) = 1 by omega, show n - (n - 2) = 2 by omega,
        hs1, hs2, hs3, hs4, hs5, hs6]
      have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hsub2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      push_cast [hsub1, hsub2]
      simp only [choose_Q_0, choose_Q_1, choose_Q_2 (by omega : 2 ≤ n),
        choose_Q_2 (by omega : 2 ≤ n + 1), choose_Q_2 (by omega : 2 ≤ n + 2),
        choose_Q_3 (by omega : 3 ≤ n + 1), choose_Q_3 (by omega : 3 ≤ n + 2)]
      push_cast
      have hnx : (n : ℚ) = (x : ℚ) + 14 := by push_cast [x]; ring
      rw [hnx]
      have hxQ : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      have hne1 : (x : ℚ) + 15 ≠ 0 := by positivity
      have hne1' : (x : ℚ) + 14 + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [heq]; exact hpoly
  have hc0 := c1Z_nonneg (n := n) (m := n) (k := 0) (by omega) (by omega)
  have hc1 := c1Z_nonneg (n := n) (m := n) (k := 1) (by omega) (by omega)
  have hcm1 := c1Z_nonneg (n := n) (m := n) (k := n - 1) (by omega) (by omega)
  have hcm2 := c1Z_nonneg (n := n) (m := n) (k := n - 2) (by omega) (by omega)
  have hin0 : 0 ≤ c1Z n n (n - 1) * 1 * T (n - 1) - c1Z n n 0 * 1 * T n := by
    have h := p21_inner_nonneg (n := n) (m := n) (k := 0) le_rfl (by omega)
    simp only [Nat.sub_zero, Nat.zero_add, hT0, hT1] at h
    exact h
  have h2nd : c1Z n n (n - 1) * 1 * T (n - 1) - c1Z n n 0 * 1 * T n ≤
      c1Z n n (n - 2) * 3 * T (n - 2) - c1Z n n 1 * 1 * T (n - 1) := by
    have hm1 : c1Z n n (n - 2) * T (n - 1) ≤ c1Z n n (n - 2) * (3 * T (n - 2)) :=
      mul_le_mul_of_nonneg_left h3_nm2 hcm2
    nlinarith
  have hprod : (3 * T n - T (n + 1)) * (c1Z n n (n - 1) * 1 * T (n - 1) - c1Z n n 0 * 1 * T n) ≤
      (3 * T n - 7 * T (n - 1)) * (c1Z n n (n - 2) * 3 * T (n - 2) - c1Z n n 1 * 1 * T (n - 1)) :=
    mul_le_mul hF2 h2nd hin0 (by linarith)
  linarith

private lemma PART2_1_nonneg {n m : ℕ} (hn : 14 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    0 ≤ PART2_1 n m := by
  rw [PART2_1_eq_pairs hm1 hmn]
  by_cases hnm1 : m = n - 1
  · subst hnm1
    have hhalf : 1 ≤ (n - 1) / 2 := by omega
    rw [show (n - 1) / 2 = ((n - 1) / 2 - 1) + 1 by omega, Finset.sum_range_succ']
    have hrest : 0 ≤ ∑ k ∈ Finset.range ((n - 1) / 2 - 1), pair1 n (n - 1) (k + 1) :=
      Finset.sum_nonneg fun k hk => pair1_nonneg hn (by omega) (by have := Finset.mem_range.mp hk; omega) (by omega)
    have hbdry := PART2_1_bdry_nm1 hn
    linarith
  · by_cases heqn : m = n
    · subst m
      have hhalf : 2 ≤ n / 2 := by omega
      rw [show n / 2 = (n / 2 - 2) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : 0 ≤ ∑ k ∈ Finset.range (n / 2 - 2), pair1 n n (k + 1 + 1) :=
        Finset.sum_nonneg fun k hk => pair1_nonneg hn le_rfl (by have := Finset.mem_range.mp hk; omega) (by omega)
      have hbdry := PART2_1_bdry_n hn
      have hkm := kmTerm_nonneg hn le_rfl (by omega)
      linarith
    · have hpairs : 0 ≤ ∑ k ∈ Finset.range (m / 2), pair1 n m k :=
        Finset.sum_nonneg fun k hk => pair1_nonneg hn hmn (by have := Finset.mem_range.mp hk; omega) (by omega)
      have hkm := kmTerm_nonneg hn hmn hnm1
      linarith

/-! ### Part 3H: PART2_2 >= 0 for n >= 14, 1 <= m <= n, m ∉ {4, 5} -/

private def f2Z (n m k : ℕ) : ℤ :=
  (CZ n m - wZ n m k) * ((k + 1 : ℤ) ^ 2) * B n m (k + 1) * T (n - k) * T (n + 2 - m + k) -
  (CZ n m - wZ n m (m - 1 - k)) * ((m - k : ℤ) ^ 2) * B n m k * T (n + 1 - k) * T (n + 1 - m + k)

private def pair2 (n m k : ℕ) : ℤ :=
  (T k * T (m - k) - T (k + 1) * T (m - 1 - k)) * f2Z n m k

private lemma PART2_2_eq_pairs {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    PART2_2 n m = 2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) *
      ∑ k ∈ Finset.range (m / 2), pair2 n m k := by
  unfold PART2_2
  congr 1
  rw [sum_range_pair_m]
  have hmid : (if m % 2 = 1 then
      (CZ n m - wZ n m ((m / 2 : ℕ) : ℤ)) * (((m / 2 : ℕ) : ℤ) + 1) ^ 2 * B n m (m / 2 + 1) *
        (U n m (m / 2) - V n m (m / 2 + 1)) else 0) = 0 := by
    split_ifs with hodd
    · have hUV : U n m (m / 2) = V n m (m / 2 + 1) := by
        unfold U V
        rw [show m - m / 2 = m / 2 + 1 by omega, show m - (m / 2 + 1) = m / 2 by omega,
          show n + 1 - (m / 2 + 1) = n - m / 2 by omega,
          show n + 1 - m + (m / 2 + 1) = n + 2 - m + m / 2 by omega]
        ring
      rw [hUV, sub_self, mul_zero]
    · rfl
  rw [hmid, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkh : 2 * k + 2 ≤ m := by have := Finset.mem_range.mp hk; omega
  have hBl : B n m (m - 1 - k + 1) = B n m k := by
    rw [show m - 1 - k + 1 = m - k by omega, B_symm (by omega)]
  have hsub_l : ((m - 1 - k : ℕ) : ℤ) = (m : ℤ) - 1 - k := by omega
  unfold pair2 f2Z U V
  rw [hBl, hsub_l,
    show m - (k + 1) = m - 1 - k by omega,
    show n + 1 - (k + 1) = n - k by omega,
    show n + 1 - m + (k + 1) = n + 2 - m + k by omega,
    show m - (m - 1 - k) = k + 1 by omega,
    show n - (m - 1 - k) = n + 1 - m + k by omega,
    show n + 2 - m + (m - 1 - k) = n + 1 - k by omega,
    show m - (m - 1 - k + 1) = k by omega,
    show n + 1 - (m - 1 - k + 1) = n + 1 - m + k by omega,
    show n + 1 - m + (m - 1 - k + 1) = n + 1 - k by omega,
    show m - 1 - k + 1 = m - k by omega]
  have e1 : ((m : ℤ) - 1 - k) + 1 = (m : ℤ) - k := by ring
  rw [e1]
  ring

private lemma f2Z_nonneg {n m k : ℕ} (hmn : m ≤ n) (hk : 2 * k + 2 ≤ m) :
    0 ≤ f2Z n m k := by
  unfold f2Z
  -- Substitute (k+1)^2 * B_{k+1} = (n+1-k)^2 / (n+2-m+k)^2 * (m-k)^2 * B_k!
  have hBr : ((n + 2 - m + k : ℤ) ^ 2) * (((k + 1 : ℤ) ^ 2) * B n m (k + 1)) =
      ((n + 1 - k : ℤ) ^ 2) * (((m - k : ℤ) ^ 2) * B n m k) := by
    have h := B_ratio_lk (n := n) (m := m) (k := k) (by omega) hk
    rw [← B_symm (by omega : k + 1 ≤ m), show m - (k + 1) = m - 1 - k by omega]
    linarith
  have hden_pos : 0 < ((n + 2 - m + k : ℤ) ^ 2) * ((n + 3 - m + k : ℤ)) := by
    have p1 : (0 : ℤ) < (n : ℤ) + 2 - m + k := by omega
    have p2 : (0 : ℤ) < (n : ℤ) + 3 - m + k := by omega
    positivity
  have hTa := T_lower_step (n + 1 - m + k) (by omega)
  rw [show n + 1 - m + k + 1 = n + 2 - m + k by omega] at hTa
  have hTb := T_upper_3 (n - k)
  rw [show n - k + 1 = n + 1 - k by omega] at hTb
  have hsub_a : ((n + 1 - m + k : ℕ) : ℤ) = (n : ℤ) + 1 - m + k := by omega
  rw [hsub_a] at hTa
  have hCw_k := CZ_sub_wZ_nonneg (n := n) (m := m) (k := k) (by omega) (by omega)
  have hCw_l := CZ_sub_wZ_nonneg (n := n) (m := m) (k := m - 1 - k) (by omega) (by omega)
  have hsub_l : ((m - 1 - k : ℕ) : ℤ) = (m : ℤ) - 1 - k := by omega
  rw [hsub_l] at hCw_l
  have hBk := B_pos (n := n) (m := m) (k := k) (by omega) (by omega)
  have hTnk := T_pos (n - k)
  have hTa_pos := T_pos (n + 1 - m + k)
  let u : ℤ := (m : ℤ) - 2 * (k : ℤ) - 2
  let d : ℤ := (n : ℤ) + 1 - (m : ℤ)
  have hpoly := poly_p22_inner_nonneg (k : ℤ) u d (by omega) (by omega) (by omega)
  have hp_eq : p22InnerLHS (k : ℤ) u d =
      (CZ n m - wZ n m k) * ((n - k + 1 : ℤ) ^ 2) -
      (CZ n m - wZ n m ((m : ℤ) - 1 - k)) * ((n + 2 - m + k : ℤ) * (n + 3 - m + k : ℤ)) := by
    unfold p22InnerLHS CZ wZ
    have hm_u : 2 * (k : ℤ) + u + 2 = (m : ℤ) := by omega
    have hn1_d : d + (m : ℤ) = (n : ℤ) + 1 := by omega
    dsimp only; rw [hm_u, hn1_d]; ring
  rw [hp_eq] at hpoly
  -- Multiply goal by (n+2-m+k)^2 * (n+3-m+k) > 0:
  have h1 : ((n + 2 - m + k : ℤ) ^ 2 * (n + 3 - m + k : ℤ)) *
      ((CZ n m - wZ n m k) * ((k + 1 : ℤ) ^ 2) * B n m (k + 1) * T (n - k) * T (n + 2 - m + k) -
       (CZ n m - wZ n m ((m : ℤ) - 1 - k)) * ((m - k : ℤ) ^ 2) * B n m k * T (n + 1 - k) * T (n + 1 - m + k)) =
      ((m - k : ℤ) ^ 2 * B n m k) *
      ((CZ n m - wZ n m k) * ((n + 1 - k : ℤ) ^ 2) * T (n - k) * (((n : ℤ) + 1 - m + k + 2) * T (n + 2 - m + k)) -
       (CZ n m - wZ n m ((m : ℤ) - 1 - k)) * ((n + 2 - m + k : ℤ) ^ 2 * (n + 3 - m + k : ℤ)) * T (n + 1 - k) * T (n + 1 - m + k)) := by
    linear_combination ((n + 3 - m + k : ℤ) * (CZ n m - wZ n m k) * T (n - k) * T (n + 2 - m + k)) * hBr
  have hstep1 : (CZ n m - wZ n m k) * ((n + 1 - k : ℤ) ^ 2) * T (n - k) *
        (3 * ((n : ℤ) + 1 - m + k + 1) * T (n + 1 - m + k)) ≤
      (CZ n m - wZ n m k) * ((n + 1 - k : ℤ) ^ 2) * T (n - k) *
        (((n : ℤ) + 1 - m + k + 2) * T (n + 2 - m + k)) :=
    mul_le_mul_of_nonneg_left hTa (by positivity)
  have hstep2 : (CZ n m - wZ n m ((m : ℤ) - 1 - k)) * ((n + 2 - m + k : ℤ) ^ 2 * (n + 3 - m + k : ℤ)) *
        T (n + 1 - k) * T (n + 1 - m + k) ≤
      (CZ n m - wZ n m ((m : ℤ) - 1 - k)) * ((n + 2 - m + k : ℤ) ^ 2 * (n + 3 - m + k : ℤ)) *
        (3 * T (n - k)) * T (n + 1 - m + k) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTb (by positivity)) (le_of_lt hTa_pos)
  have hstep3 : 0 ≤ 3 * ((n + 2 - m + k : ℤ)) * T (n - k) * T (n + 1 - m + k) *
      ((CZ n m - wZ n m k) * ((n - k + 1 : ℤ) ^ 2) -
       (CZ n m - wZ n m ((m : ℤ) - 1 - k)) * ((n + 2 - m + k : ℤ) * (n + 3 - m + k : ℤ))) := by
    have : (0 : ℤ) < (n : ℤ) + 2 - m + k := by omega
    exact mul_nonneg (by positivity) hpoly
  have hge : 0 ≤ ((n + 2 - m + k : ℤ) ^ 2 * (n + 3 - m + k : ℤ)) *
      ((CZ n m - wZ n m k) * ((k + 1 : ℤ) ^ 2) * B n m (k + 1) * T (n - k) * T (n + 2 - m + k) -
       (CZ n m - wZ n m ((m : ℤ) - 1 - k)) * ((m - k : ℤ) ^ 2) * B n m k * T (n + 1 - k) * T (n + 1 - m + k)) := by
    rw [h1]
    exact mul_nonneg (by positivity) (by linarith)
  exact nonneg_of_mul_nonneg_right hge hden_pos

private lemma pair2_nonneg {n m k : ℕ} (hmn : m ≤ n) (hk : 2 * k + 2 ≤ m)
    (hk1 : k ≠ 1) (hm8 : ¬ (m = 8 ∧ k = 3)) : 0 ≤ pair2 n m k := by
  unfold pair2
  have h1 : 0 ≤ T k * T (m - k) - T (k + 1) * T (m - 1 - k) := by
    have h := T_pair_ge (a := k) (b := m - k) (by omega) hk1 (by omega)
    rw [show m - k - 1 = m - 1 - k by omega] at h
    linarith
  exact mul_nonneg h1 (f2Z_nonneg hmn hk)

private lemma PART2_2_f2_6_5 {n m : ℕ} (hn : 14 ≤ n) (hm7 : 7 ≤ m) (hmn : m ≤ n) :
    5 * f2Z n m 1 ≤ 6 * f2Z n m 2 := by
  let u : ℤ := (m : ℤ) - 7
  let d : ℤ := (n : ℤ) - (m : ℤ)
  have hpoly : (0 : ℚ) ≤ (p22BdryM7LHS u d : ℚ) := by exact_mod_cast poly_p22_bdry_m7 u d (by omega) (by omega)
  have hT_pos_nm1 : (0 : ℚ) < (T (n - 1) : ℚ) := by exact_mod_cast T_pos (n - 1)
  have hT_pos_n3m : (0 : ℚ) < (T (n + 3 - m) : ℚ) := by exact_mod_cast T_pos (n + 3 - m)
  have hT_pos_nm2 : (0 : ℚ) < (T (n - 2) : ℚ) := by exact_mod_cast T_pos (n - 2)
  have hT_pos_n2m : (0 : ℚ) < (T (n + 2 - m) : ℚ) := by exact_mod_cast T_pos (n + 2 - m)
  -- Bound f2Z 2 from below and f2Z 1 from above, divided by T(n-1) * T(n+3-m)!
  -- First, T(n+4-m)/T(n+3-m) >= 3*(n+4-m)/(n+5-m) and T(n-1)/T(n-2) <= 3:
  have hr2 : ((n + 4 - m : ℕ) : ℚ) / ((n + 5 - m : ℕ) : ℚ) ≤
      ((T (n + 4 - m) : ℚ) / (T (n + 3 - m) : ℚ)) / ((T (n - 1) : ℚ) / (T (n - 2) : ℚ)) := by
    have h1 := T_lower_step (n + 3 - m) (by omega)
    rw [show n + 3 - m + 1 = n + 4 - m by omega] at h1
    have h2 := T_upper_3 (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at h2
    have h1q : 3 * ((n + 4 - m : ℕ) : ℚ) * (T (n + 3 - m) : ℚ) ≤
        ((n + 5 - m : ℕ) : ℚ) * (T (n + 4 - m) : ℚ) := by
      have ha1 : ((n + 3 - m : ℕ) : ℤ) + 1 = ((n + 4 - m : ℕ) : ℤ) := by omega
      have ha2 : ((n + 3 - m : ℕ) : ℤ) + 2 = ((n + 5 - m : ℕ) : ℤ) := by omega
      rw [ha1, ha2] at h1
      exact_mod_cast h1
    have h2q : (T (n - 1) : ℚ) ≤ 3 * (T (n - 2) : ℚ) := by exact_mod_cast h2
    have hden_pos : (0 : ℚ) < ((n + 5 - m : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < n + 5 - m)
    rw [div_div_div_eq, div_le_div_iff₀ hden_pos (mul_pos hT_pos_n3m hT_pos_nm1)]
    have hmul := mul_le_mul h1q h2q (le_of_lt hT_pos_nm1) (by positivity)
    have h3pos : (0 : ℚ) < 3 := by norm_num
    nlinarith
  -- Second, (T n / T (n-1)) / (T (n+3-m) / T (n+2-m)) >= 1 (by T_ratio_le_of_ge2)!
  have hr1 : (1 : ℚ) ≤ ((T n : ℚ) / (T (n - 1) : ℚ)) / ((T (n + 3 - m) : ℚ) / (T (n + 2 - m) : ℚ)) := by
    have h := T_ratio_le_of_ge2 (a := n + 2 - m) (b := n - 1) (by omega) (by omega) (by omega)
    rw [show n + 2 - m + 1 = n + 3 - m by omega, show n - 1 + 1 = n by omega] at h
    have hq : (T (n + 3 - m) : ℚ) * (T (n - 1) : ℚ) ≤ (T (n + 2 - m) : ℚ) * (T n : ℚ) := by
      exact_mod_cast h
    rw [div_div_div_eq, one_le_div (mul_pos hT_pos_nm1 hT_pos_n3m)]
    linarith
  have hB1_pos : (0 : ℚ) < (B n m 1 : ℚ) := by exact_mod_cast B_pos (by omega) (by omega)
  have hCw2 : (0 : ℚ) ≤ ((CZ n m - wZ n m 2 : ℤ) : ℚ) := by
    exact_mod_cast CZ_sub_wZ_nonneg (n := n) (m := m) (k := 2) (by omega) (by omega)
  have hCwm2 : (0 : ℚ) ≤ ((CZ n m - wZ n m ((m : ℤ) - 2) : ℤ) : ℚ) := by
    have h := CZ_sub_wZ_nonneg (n := n) (m := m) (k := m - 2) (by omega) (by omega)
    rw [show ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 by omega] at h
    exact_mod_cast h
  have hf2_lo : (f2Z n m 2 : ℚ) / ((T (n - 1) : ℚ) * (T (n + 3 - m) : ℚ)) ≥
      ((CZ n m - wZ n m 2 : ℤ) : ℚ) * 9 * (B n m 3 : ℚ) *
        (((n + 4 - m : ℕ) : ℚ) / ((n + 5 - m : ℕ) : ℚ)) -
      ((CZ n m - wZ n m ((m : ℤ) - 3) : ℤ) : ℚ) * ((m - 2 : ℤ) : ℚ) ^ 2 * (B n m 2 : ℚ) := by
    unfold f2Z
    rw [show n + 2 - m + 2 = n + 4 - m by omega, show n + 1 - 2 = n - 1 by omega,
      show n + 1 - m + 2 = n + 3 - m by omega]
    have hB3_nn : (0 : ℚ) ≤ (B n m 3 : ℚ) := by exact_mod_cast le_of_lt (B_pos (by omega) (by omega))
    have hrew : (((CZ n m - wZ n m 2) * ((2 + 1 : ℤ) ^ 2) * B n m 3 * T (n - 2) * T (n + 4 - m) -
        (CZ n m - wZ n m ((m : ℤ) - 1 - 2)) * ((m - 2 : ℤ) ^ 2) * B n m 2 * T (n - 1) * T (n + 3 - m) : ℤ) : ℚ) /
        ((T (n - 1) : ℚ) * (T (n + 3 - m) : ℚ)) =
        ((CZ n m - wZ n m 2 : ℤ) : ℚ) * 9 * (B n m 3 : ℚ) *
          (((T (n + 4 - m) : ℚ) / (T (n + 3 - m) : ℚ)) / ((T (n - 1) : ℚ) / (T (n - 2) : ℚ))) -
        ((CZ n m - wZ n m ((m : ℤ) - 3) : ℤ) : ℚ) * ((m - 2 : ℤ) : ℚ) ^ 2 * (B n m 2 : ℚ) := by
      have hm3 : (m : ℤ) - 1 - 2 = (m : ℤ) - 3 := by ring
      have h1 : (OMA.S_mo_491563.centralTrinomial (n - 1) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 1))
      have h2 : (OMA.S_mo_491563.centralTrinomial (n + 3 - m) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n + 3 - m))
      have h3 : (OMA.S_mo_491563.centralTrinomial (n - 2) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 2))
      rw [hm3]; unfold T; push_cast; field_simp [h1, h2, h3]
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl]
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hr2 (show (0 : ℚ) ≤ ((CZ n m - wZ n m 2 : ℤ) : ℚ) * 9 * (B n m 3 : ℚ) by positivity)
    linarith
  have hf1_hi : (f2Z n m 1 : ℚ) / ((T (n - 1) : ℚ) * (T (n + 3 - m) : ℚ)) ≤
      ((CZ n m - wZ n m 1 : ℤ) : ℚ) * 4 * (B n m 2 : ℚ) -
      ((CZ n m - wZ n m ((m : ℤ) - 2) : ℤ) : ℚ) * ((m - 1 : ℤ) : ℚ) ^ 2 * (B n m 1 : ℚ) := by
    unfold f2Z
    rw [show n + 2 - m + 1 = n + 3 - m by omega, show n + 1 - 1 = n by omega,
      show n + 1 - m + 1 = n + 2 - m by omega]
    have hrew : (((CZ n m - wZ n m 1) * ((1 + 1 : ℤ) ^ 2) * B n m 2 * T (n - 1) * T (n + 3 - m) -
        (CZ n m - wZ n m ((m : ℤ) - 1 - 1)) * ((m - 1 : ℤ) ^ 2) * B n m 1 * T n * T (n + 2 - m) : ℤ) : ℚ) /
        ((T (n - 1) : ℚ) * (T (n + 3 - m) : ℚ)) =
        ((CZ n m - wZ n m 1 : ℤ) : ℚ) * 4 * (B n m 2 : ℚ) -
        ((CZ n m - wZ n m ((m : ℤ) - 2) : ℤ) : ℚ) * ((m - 1 : ℤ) : ℚ) ^ 2 * (B n m 1 : ℚ) *
          (((T n : ℚ) / (T (n - 1) : ℚ)) / ((T (n + 3 - m) : ℚ) / (T (n + 2 - m) : ℚ))) := by
      have hm2 : (m : ℤ) - 1 - 1 = (m : ℤ) - 2 := by ring
      have h1 : (OMA.S_mo_491563.centralTrinomial (n - 1) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 1))
      have h2 : (OMA.S_mo_491563.centralTrinomial (n + 3 - m) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n + 3 - m))
      have h3 : (OMA.S_mo_491563.centralTrinomial (n + 2 - m) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n + 2 - m))
      rw [hm2]; unfold T; push_cast; field_simp [h1, h2, h3]
    rw [show ((1 : ℕ) : ℤ) = 1 by rfl]
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hr1 (show (0 : ℚ) ≤ ((CZ n m - wZ n m ((m : ℤ) - 2) : ℤ) : ℚ) * ((m - 1 : ℤ) : ℚ) ^ 2 * (B n m 1 : ℚ) by positivity)
    linarith
  -- Compare the two rational bounds via poly_p22_bdry_m7!
  -- Ratios B_2 / B_1 and B_3 / B_1:
  have hB2_eq : (B n m 2 : ℚ) = (B n m 1 : ℚ) * ((n : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2) / (4 * ((n : ℚ) + 3 - m) ^ 2) := by
    have h1 : B n m 2 = B n m (m - 1 - 1) := by
      rw [← B_symm (by omega : 2 ≤ m), show m - 2 = m - 1 - 1 by omega]
    have hr := B_ratio_lk (n := n) (m := m) (k := 1) (by omega) (by omega)
    rw [← h1] at hr
    have hrq : ((1 + 1 : ℚ) ^ 2) * ((n : ℚ) + 2 - m + 1) ^ 2 * (B n m 2 : ℚ) =
        ((m : ℚ) - 1) ^ 2 * ((n : ℚ) + 1 - 1) ^ 2 * (B n m 1 : ℚ) := by exact_mod_cast hr
    have hne : 4 * ((n : ℚ) + 3 - m) ^ 2 ≠ 0 := by
      have : (0 : ℚ) < (n : ℚ) + 3 - m := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) + 3 - m)
      positivity
    apply eq_div_of_mul_eq hne; linarith
  have hB3_eq : (B n m 3 : ℚ) = (B n m 2 : ℚ) * (((n : ℚ) - 1) ^ 2 * ((m : ℚ) - 2) ^ 2) / (9 * ((n : ℚ) + 4 - m) ^ 2) := by
    have h1 : B n m 3 = B n m (m - 1 - 2) := by
      rw [← B_symm (by omega : 3 ≤ m), show m - 3 = m - 1 - 2 by omega]
    have hr := B_ratio_lk (n := n) (m := m) (k := 2) (by omega) (by omega)
    rw [← h1] at hr
    have hrq : ((2 + 1 : ℚ) ^ 2) * ((n : ℚ) + 2 - m + 2) ^ 2 * (B n m 3 : ℚ) =
        ((m : ℚ) - 2) ^ 2 * ((n : ℚ) + 1 - 2) ^ 2 * (B n m 2 : ℚ) := by exact_mod_cast hr
    have hne : 9 * ((n : ℚ) + 4 - m) ^ 2 ≠ 0 := by
      have : (0 : ℚ) < (n : ℚ) + 4 - m := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) + 4 - m)
      positivity
    apply eq_div_of_mul_eq hne; linarith
  have hdiff_ge : (0 : ℚ) ≤ 6 * (((CZ n m - wZ n m 2 : ℤ) : ℚ) * 9 * (B n m 3 : ℚ) *
        (((n + 4 - m : ℕ) : ℚ) / ((n + 5 - m : ℕ) : ℚ)) -
      ((CZ n m - wZ n m ((m : ℤ) - 3) : ℤ) : ℚ) * ((m - 2 : ℤ) : ℚ) ^ 2 * (B n m 2 : ℚ)) -
      5 * (((CZ n m - wZ n m 1 : ℤ) : ℚ) * 4 * (B n m 2 : ℚ) -
      ((CZ n m - wZ n m ((m : ℤ) - 2) : ℤ) : ℚ) * ((m - 1 : ℤ) : ℚ) ^ 2 * (B n m 1 : ℚ)) := by
    have hfactor : (0 : ℚ) < (B n m 1 : ℚ) * ((m : ℚ) - 1) ^ 2 /
        (4 * ((n : ℚ) + 3 - m) ^ 2 * ((n : ℚ) + 4 - m) ^ 2 * ((n : ℚ) + 5 - m)) := by
      have p1 : (0 : ℚ) < (m : ℚ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) < (m : ℤ) - 1)
      have p2 : (0 : ℚ) < (n : ℚ) + 3 - m := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) + 3 - m)
      have p3 : (0 : ℚ) < (n : ℚ) + 4 - m := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) + 4 - m)
      have p4 : (0 : ℚ) < (n : ℚ) + 5 - m := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) + 5 - m)
      positivity
    have hrew : 6 * (((CZ n m - wZ n m 2 : ℤ) : ℚ) * 9 * (B n m 3 : ℚ) *
          (((n + 4 - m : ℕ) : ℚ) / ((n + 5 - m : ℕ) : ℚ)) -
        ((CZ n m - wZ n m ((m : ℤ) - 3) : ℤ) : ℚ) * ((m - 2 : ℤ) : ℚ) ^ 2 * (B n m 2 : ℚ)) -
        5 * (((CZ n m - wZ n m 1 : ℤ) : ℚ) * 4 * (B n m 2 : ℚ) -
        ((CZ n m - wZ n m ((m : ℤ) - 2) : ℤ) : ℚ) * ((m - 1 : ℤ) : ℚ) ^ 2 * (B n m 1 : ℚ)) =
        ((B n m 1 : ℚ) * ((m : ℚ) - 1) ^ 2 /
          (4 * ((n : ℚ) + 3 - m) ^ 2 * ((n : ℚ) + 4 - m) ^ 2 * ((n : ℚ) + 5 - m))) *
        (p22BdryM7LHS u d : ℚ) := by
      rw [hB3_eq, hB2_eq]
      have h4 : ((n + 4 - m : ℕ) : ℚ) = (n : ℚ) + 4 - m := by exact_mod_cast (by omega : ((n + 4 - m : ℕ) : ℤ) = (n : ℤ) + 4 - m)
      have h5 : ((n + 5 - m : ℕ) : ℚ) = (n : ℚ) + 5 - m := by exact_mod_cast (by omega : ((n + 5 - m : ℕ) : ℤ) = (n : ℤ) + 5 - m)
      rw [h4, h5]
      unfold p22BdryM7LHS CZ wZ
      push_cast
      have hu_eq : (u : ℚ) + 7 = (m : ℚ) := by push_cast [u]; ring
      have hd_eq : (d : ℚ) + (m : ℚ) = (n : ℚ) := by push_cast [d]; ring
      rw [hu_eq, hd_eq]
      have p2 : ((n : ℚ) + 3 - m) ≠ 0 := ne_of_gt (by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) + 3 - m))
      have p3 : ((n : ℚ) + 4 - m) ≠ 0 := ne_of_gt (by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) + 4 - m))
      have p4 : ((n : ℚ) + 5 - m) ≠ 0 := ne_of_gt (by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) + 5 - m))
      field_simp
    rw [hrew]
    exact mul_nonneg (le_of_lt hfactor) hpoly
  have hq_final : (0 : ℚ) ≤ (6 * (f2Z n m 2 : ℚ) - 5 * (f2Z n m 1 : ℚ)) / ((T (n - 1) : ℚ) * (T (n + 3 - m) : ℚ)) := by
    have : (6 * (f2Z n m 2 : ℚ) - 5 * (f2Z n m 1 : ℚ)) / ((T (n - 1) : ℚ) * (T (n + 3 - m) : ℚ)) =
        6 * ((f2Z n m 2 : ℚ) / ((T (n - 1) : ℚ) * (T (n + 3 - m) : ℚ))) -
        5 * ((f2Z n m 1 : ℚ) / ((T (n - 1) : ℚ) * (T (n + 3 - m) : ℚ))) := by ring
    linarith
  have hq0 : (0 : ℚ) ≤ 6 * (f2Z n m 2 : ℚ) - 5 * (f2Z n m 1 : ℚ) := by
    have hmul := mul_nonneg hq_final (le_of_lt (mul_pos hT_pos_nm1 hT_pos_n3m))
    rwa [div_mul_cancel₀ _ (ne_of_gt (mul_pos hT_pos_nm1 hT_pos_n3m))] at hmul
  have hz : 0 ≤ 6 * f2Z n m 2 - 5 * f2Z n m 1 := by exact_mod_cast hq0
  linarith

private lemma PART2_2_m6_bdry {n : ℕ} (hn : 14 ≤ n) :
    0 ≤ pair2 n 6 1 + pair2 n 6 2 := by
  unfold pair2
  have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
  have hT2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
  have hT3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
  have hT4 : T 4 = 19 := by rw [T_small_eq (by omega)]; rfl
  have hT5 : T 5 = 51 := by rw [T_small_eq (by omega)]; rfl
  simp only [show 6 - 1 = 5 by rfl, show 6 - 1 - 1 = 4 by rfl,
    show 6 - 1 - 2 = 3 by rfl, hT1, hT2, hT3, hT4, hT5]
  -- Need 0 <= (-6) * f2Z n 6 1 + 8 * f2Z n 6 2, i.e. 3 * f2Z n 6 1 <= 4 * f2Z n 6 2!
  suffices h : 3 * f2Z n 6 1 ≤ 4 * f2Z n 6 2 by linarith
  let x : ℤ := (n : ℤ) - 14
  have hpoly : (0 : ℚ) ≤ (p22BdryM6LHS x : ℚ) := by exact_mod_cast poly_p22_bdry_m6 x (by omega)
  have hT_pos_nm1 : (0 : ℚ) < (T (n - 1) : ℚ) := by exact_mod_cast T_pos (n - 1)
  have hT_pos_nm3 : (0 : ℚ) < (T (n - 3) : ℚ) := by exact_mod_cast T_pos (n - 3)
  have hT_pos_nm2 : (0 : ℚ) < (T (n - 2) : ℚ) := by exact_mod_cast T_pos (n - 2)
  have hT_pos_nm4 : (0 : ℚ) < (T (n - 4) : ℚ) := by exact_mod_cast T_pos (n - 4)
  have hr2 : (2 * (n : ℚ) - 5) / (2 * (n : ℚ) - 4) ≤
      ((T (n - 2) : ℚ) / (T (n - 3) : ℚ)) / ((T (n - 1) : ℚ) / (T (n - 2) : ℚ)) := by
    have h1 := (T_ratio_bounds (n - 3) (by omega)).1
    rw [show n - 3 + 1 = n - 2 by omega] at h1
    have h2 := T_upper_3 (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at h2
    have h1q : 3 * (2 * (n : ℚ) - 5) * (T (n - 3) : ℚ) ≤ (2 * (n : ℚ) - 4) * (T (n - 2) : ℚ) := by
      have ha1 : 2 * ((n - 3 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) - 5 := by omega
      have ha2 : 2 * ((n - 3 : ℕ) : ℤ) + 2 = 2 * (n : ℤ) - 4 := by omega
      rw [ha1, ha2] at h1
      exact_mod_cast h1
    have h2q : (T (n - 1) : ℚ) ≤ 3 * (T (n - 2) : ℚ) := by exact_mod_cast h2
    have hden : (0 : ℚ) < 2 * (n : ℚ) - 4 := by exact_mod_cast (by omega : (0 : ℤ) < 2 * (n : ℤ) - 4)
    rw [div_div_div_eq, div_le_div_iff₀ hden (mul_pos hT_pos_nm3 hT_pos_nm1)]
    have hmul := mul_le_mul h1q h2q (le_of_lt hT_pos_nm1) (by positivity)
    nlinarith
  have hr1 : (1 : ℚ) ≤ ((T n : ℚ) / (T (n - 1) : ℚ)) / ((T (n - 3) : ℚ) / (T (n - 4) : ℚ)) := by
    have h := T_ratio_le_of_ge2 (a := n - 4) (b := n - 1) (by omega) (by omega) (by omega)
    rw [show n - 4 + 1 = n - 3 by omega, show n - 1 + 1 = n by omega] at h
    have hq : (T (n - 3) : ℚ) * (T (n - 1) : ℚ) ≤ (T (n - 4) : ℚ) * (T n : ℚ) := by exact_mod_cast h
    rw [div_div_div_eq, one_le_div (mul_pos hT_pos_nm1 hT_pos_nm3)]
    linarith
  have hB1_pos : (0 : ℚ) < (B n 6 1 : ℚ) := by exact_mod_cast B_pos (by omega) (by omega)
  have hCw2 : (0 : ℚ) ≤ ((CZ n 6 - wZ n 6 2 : ℤ) : ℚ) := by
    exact_mod_cast CZ_sub_wZ_nonneg (n := n) (m := 6) (k := 2) (by omega) (by omega)
  have hCw4 : (0 : ℚ) ≤ ((CZ n 6 - wZ n 6 4 : ℤ) : ℚ) := by
    exact_mod_cast CZ_sub_wZ_nonneg (n := n) (m := 6) (k := 4) (by omega) (by omega)
  have hf2_lo : (f2Z n 6 2 : ℚ) / ((T (n - 1) : ℚ) * (T (n - 3) : ℚ)) ≥
      ((CZ n 6 - wZ n 6 2 : ℤ) : ℚ) * 9 * (B n 6 3 : ℚ) * ((2 * (n : ℚ) - 5) / (2 * (n : ℚ) - 4)) -
      ((CZ n 6 - wZ n 6 3 : ℤ) : ℚ) * 16 * (B n 6 2 : ℚ) := by
    unfold f2Z
    rw [show n + 2 - 6 + 2 = n - 2 by omega, show n + 1 - 2 = n - 1 by omega,
      show n + 1 - 6 + 2 = n - 3 by omega]
    have hB3_nn : (0 : ℚ) ≤ (B n 6 3 : ℚ) := by exact_mod_cast le_of_lt (B_pos (by omega) (by omega))
    have hrew : (((CZ n 6 - wZ n 6 2) * ((2 + 1 : ℤ) ^ 2) * B n 6 3 * T (n - 2) * T (n - 2) -
        (CZ n 6 - wZ n 6 (6 - 1 - 2)) * ((6 - 2 : ℤ) ^ 2) * B n 6 2 * T (n - 1) * T (n - 3) : ℤ) : ℚ) /
        ((T (n - 1) : ℚ) * (T (n - 3) : ℚ)) =
        ((CZ n 6 - wZ n 6 2 : ℤ) : ℚ) * 9 * (B n 6 3 : ℚ) *
          (((T (n - 2) : ℚ) / (T (n - 3) : ℚ)) / ((T (n - 1) : ℚ) / (T (n - 2) : ℚ))) -
        ((CZ n 6 - wZ n 6 3 : ℤ) : ℚ) * 16 * (B n 6 2 : ℚ) := by
      have h1 : (OMA.S_mo_491563.centralTrinomial (n - 1) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 1))
      have h2 : (OMA.S_mo_491563.centralTrinomial (n - 3) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 3))
      have h3 : (OMA.S_mo_491563.centralTrinomial (n - 2) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 2))
      rw [show (6 - 1 - 2 : ℤ) = 3 by norm_num]; unfold T; push_cast; field_simp [h1, h2, h3]
    have hc6 : ((6 : ℕ) : ℤ) = 6 := rfl
    have hc2 : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [hc6, hc2]
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hr2 (show (0 : ℚ) ≤ ((CZ n 6 - wZ n 6 2 : ℤ) : ℚ) * 9 * (B n 6 3 : ℚ) by positivity)
    linarith
  have hf1_hi : (f2Z n 6 1 : ℚ) / ((T (n - 1) : ℚ) * (T (n - 3) : ℚ)) ≤
      ((CZ n 6 - wZ n 6 1 : ℤ) : ℚ) * 4 * (B n 6 2 : ℚ) -
      ((CZ n 6 - wZ n 6 4 : ℤ) : ℚ) * 25 * (B n 6 1 : ℚ) := by
    unfold f2Z
    rw [show n + 2 - 6 + 1 = n - 3 by omega, show n + 1 - 1 = n by omega,
      show n + 1 - 6 + 1 = n - 4 by omega]
    have hrew : (((CZ n 6 - wZ n 6 1) * ((1 + 1 : ℤ) ^ 2) * B n 6 2 * T (n - 1) * T (n - 3) -
        (CZ n 6 - wZ n 6 (6 - 1 - 1)) * ((6 - 1 : ℤ) ^ 2) * B n 6 1 * T n * T (n - 4) : ℤ) : ℚ) /
        ((T (n - 1) : ℚ) * (T (n - 3) : ℚ)) =
        ((CZ n 6 - wZ n 6 1 : ℤ) : ℚ) * 4 * (B n 6 2 : ℚ) -
        ((CZ n 6 - wZ n 6 4 : ℤ) : ℚ) * 25 * (B n 6 1 : ℚ) *
          (((T n : ℚ) / (T (n - 1) : ℚ)) / ((T (n - 3) : ℚ) / (T (n - 4) : ℚ))) := by
      have h1 : (OMA.S_mo_491563.centralTrinomial (n - 1) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 1))
      have h2 : (OMA.S_mo_491563.centralTrinomial (n - 3) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 3))
      have h3 : (OMA.S_mo_491563.centralTrinomial (n - 4) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 4))
      rw [show (6 - 1 - 1 : ℤ) = 4 by norm_num]; unfold T; push_cast; field_simp [h1, h2, h3]
    have hc6 : ((6 : ℕ) : ℤ) = 6 := rfl
    have hc1 : ((1 : ℕ) : ℤ) = 1 := rfl
    rw [hc6, hc1]
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hr1 (show (0 : ℚ) ≤ ((CZ n 6 - wZ n 6 4 : ℤ) : ℚ) * 25 * (B n 6 1 : ℚ) by positivity)
    linarith
  have hB2_eq : (B n 6 2 : ℚ) = (B n 6 1 : ℚ) * (25 * (n : ℚ) ^ 2) / (4 * ((n : ℚ) - 3) ^ 2) := by
    have h1 : B n 6 2 = B n 6 (6 - 1 - 1) := by rw [← B_symm (by omega : 2 ≤ 6)]
    have hr := B_ratio_lk (n := n) (m := 6) (k := 1) (by omega) (by omega)
    rw [← h1] at hr
    have hrq : ((1 + 1 : ℚ) ^ 2) * ((n : ℚ) + 2 - 6 + 1) ^ 2 * (B n 6 2 : ℚ) =
        ((6 : ℚ) - 1) ^ 2 * ((n : ℚ) + 1 - 1) ^ 2 * (B n 6 1 : ℚ) := by exact_mod_cast hr
    have hne : 4 * ((n : ℚ) - 3) ^ 2 ≠ 0 := by
      have : (0 : ℚ) < (n : ℚ) - 3 := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - 3)
      positivity
    apply eq_div_of_mul_eq hne; linarith
  have hB3_eq : (B n 6 3 : ℚ) = (B n 6 2 : ℚ) * (16 * ((n : ℚ) - 1) ^ 2) / (9 * ((n : ℚ) - 2) ^ 2) := by
    have h1 : B n 6 3 = B n 6 (6 - 1 - 2) := by rw [← B_symm (by omega : 3 ≤ 6)]
    have hr := B_ratio_lk (n := n) (m := 6) (k := 2) (by omega) (by omega)
    rw [← h1] at hr
    have hrq : ((2 + 1 : ℚ) ^ 2) * ((n : ℚ) + 2 - 6 + 2) ^ 2 * (B n 6 3 : ℚ) =
        ((6 : ℚ) - 2) ^ 2 * ((n : ℚ) + 1 - 2) ^ 2 * (B n 6 2 : ℚ) := by exact_mod_cast hr
    have hne : 9 * ((n : ℚ) - 2) ^ 2 ≠ 0 := by
      have : (0 : ℚ) < (n : ℚ) - 2 := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - 2)
      positivity
    apply eq_div_of_mul_eq hne; linarith
  have hdiff_ge : (0 : ℚ) ≤ 4 * (((CZ n 6 - wZ n 6 2 : ℤ) : ℚ) * 9 * (B n 6 3 : ℚ) *
        ((2 * (n : ℚ) - 5) / (2 * (n : ℚ) - 4)) -
      ((CZ n 6 - wZ n 6 3 : ℤ) : ℚ) * 16 * (B n 6 2 : ℚ)) -
      3 * (((CZ n 6 - wZ n 6 1 : ℤ) : ℚ) * 4 * (B n 6 2 : ℚ) -
      ((CZ n 6 - wZ n 6 4 : ℤ) : ℚ) * 25 * (B n 6 1 : ℚ)) := by
    have hfactor : (0 : ℚ) < (B n 6 1 : ℚ) * 25 /
        (4 * ((n : ℚ) - 3) ^ 2 * ((n : ℚ) - 2) ^ 2 * (2 * (n : ℚ) - 4)) := by
      have p1 : (0 : ℚ) < (n : ℚ) - 3 := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - 3)
      have p2 : (0 : ℚ) < (n : ℚ) - 2 := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - 2)
      have p3 : (0 : ℚ) < 2 * (n : ℚ) - 4 := by exact_mod_cast (by omega : (0 : ℤ) < 2 * (n : ℤ) - 4)
      positivity
    have hrew : 4 * (((CZ n 6 - wZ n 6 2 : ℤ) : ℚ) * 9 * (B n 6 3 : ℚ) *
          ((2 * (n : ℚ) - 5) / (2 * (n : ℚ) - 4)) -
        ((CZ n 6 - wZ n 6 3 : ℤ) : ℚ) * 16 * (B n 6 2 : ℚ)) -
        3 * (((CZ n 6 - wZ n 6 1 : ℤ) : ℚ) * 4 * (B n 6 2 : ℚ) -
        ((CZ n 6 - wZ n 6 4 : ℤ) : ℚ) * 25 * (B n 6 1 : ℚ)) =
        ((B n 6 1 : ℚ) * 25 /
          (4 * ((n : ℚ) - 3) ^ 2 * ((n : ℚ) - 2) ^ 2 * (2 * (n : ℚ) - 4))) *
        (p22BdryM6LHS x : ℚ) := by
      rw [hB3_eq, hB2_eq]
      unfold p22BdryM6LHS CZ wZ
      push_cast
      have hnx : (n : ℚ) = (x : ℚ) + 14 := by push_cast [x]; ring
      rw [hnx]
      have hxQ : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast (by omega : 0 ≤ x)
      have p1 : (x : ℚ) + 14 - 3 ≠ 0 := by linarith
      have p2 : (x : ℚ) + 14 - 2 ≠ 0 := by linarith
      have p3 : 2 * ((x : ℚ) + 14) - 4 ≠ 0 := by linarith
      field_simp
    rw [hrew]; exact mul_nonneg (le_of_lt hfactor) hpoly
  have hq_final : (0 : ℚ) ≤ (4 * (f2Z n 6 2 : ℚ) - 3 * (f2Z n 6 1 : ℚ)) / ((T (n - 1) : ℚ) * (T (n - 3) : ℚ)) := by
    have : (4 * (f2Z n 6 2 : ℚ) - 3 * (f2Z n 6 1 : ℚ)) / ((T (n - 1) : ℚ) * (T (n - 3) : ℚ)) =
        4 * ((f2Z n 6 2 : ℚ) / ((T (n - 1) : ℚ) * (T (n - 3) : ℚ))) -
        3 * ((f2Z n 6 1 : ℚ) / ((T (n - 1) : ℚ) * (T (n - 3) : ℚ))) := by ring
    linarith
  have hq0 : (0 : ℚ) ≤ 4 * (f2Z n 6 2 : ℚ) - 3 * (f2Z n 6 1 : ℚ) := by
    have hmul := mul_nonneg hq_final (le_of_lt (mul_pos hT_pos_nm1 hT_pos_nm3))
    rwa [div_mul_cancel₀ _ (ne_of_gt (mul_pos hT_pos_nm1 hT_pos_nm3))] at hmul
  have hz : 0 ≤ 4 * f2Z n 6 2 - 3 * f2Z n 6 1 := by exact_mod_cast hq0
  linarith

private lemma PART2_2_m8_f2_15_2 {n : ℕ} (hn : 14 ≤ n) :
    2 * f2Z n 8 3 ≤ 15 * f2Z n 8 2 := by
  let x : ℤ := (n : ℤ) - 14
  have hpoly : (0 : ℚ) ≤ (p22BdryM8LHS x : ℚ) := by exact_mod_cast poly_p22_bdry_m8 x (by omega)
  have hT_nm2 : (0 : ℚ) < (T (n - 2) : ℚ) := by exact_mod_cast T_pos (n - 2)
  have hT_nm4 : (0 : ℚ) < (T (n - 4) : ℚ) := by exact_mod_cast T_pos (n - 4)
  have hT_nm3 : (0 : ℚ) < (T (n - 3) : ℚ) := by exact_mod_cast T_pos (n - 3)
  have hT_nm5 : (0 : ℚ) < (T (n - 5) : ℚ) := by exact_mod_cast T_pos (n - 5)
  have hr2 : ((T (n - 1) : ℚ) / (T (n - 2) : ℚ)) / ((T (n - 4) : ℚ) / (T (n - 5) : ℚ)) ≤
      (2 * (n : ℚ) - 8) / (2 * (n : ℚ) - 9) := by
    have h1 := (T_ratio_bounds (n - 5) (by omega)).1
    rw [show n - 5 + 1 = n - 4 by omega] at h1
    have h2 := T_upper_3 (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at h2
    have h1q : 3 * (2 * (n : ℚ) - 9) * (T (n - 5) : ℚ) ≤ (2 * (n : ℚ) - 8) * (T (n - 4) : ℚ) := by
      have ha1 : 2 * ((n - 5 : ℕ) : ℤ) + 1 = 2 * (n : ℤ) - 9 := by omega
      have ha2 : 2 * ((n - 5 : ℕ) : ℤ) + 2 = 2 * (n : ℤ) - 8 := by omega
      rw [ha1, ha2] at h1
      exact_mod_cast h1
    have h2q : (T (n - 1) : ℚ) ≤ 3 * (T (n - 2) : ℚ) := by exact_mod_cast h2
    have hden : (0 : ℚ) < 2 * (n : ℚ) - 9 := by exact_mod_cast (by omega : (0 : ℤ) < 2 * (n : ℤ) - 9)
    rw [div_div_div_eq, div_le_div_iff₀ (mul_pos hT_nm2 hT_nm4) hden]
    have hmul := mul_le_mul h2q h1q (by positivity) (by positivity)
    nlinarith
  have hr3 : ((T (n - 3) : ℚ) / (T (n - 4) : ℚ)) / ((T (n - 2) : ℚ) / (T (n - 3) : ℚ)) ≤ 1 := by
    have h := T_log_convex_step (n - 4) (by omega)
    rw [show n - 4 + 1 = n - 3 by omega, show n - 4 + 2 = n - 2 by omega] at h
    have hq : (T (n - 3) : ℚ) * (T (n - 3) : ℚ) ≤ (T (n - 4) : ℚ) * (T (n - 2) : ℚ) := by exact_mod_cast h
    rw [div_div_div_eq, div_le_one (mul_pos hT_nm4 hT_nm2)]
    linarith
  have hB2_pos : (0 : ℚ) < (B n 8 2 : ℚ) := by exact_mod_cast B_pos (by omega) (by omega)
  have hCw5 : (0 : ℚ) ≤ ((CZ n 8 - wZ n 8 5 : ℤ) : ℚ) := by
    exact_mod_cast CZ_sub_wZ_nonneg (n := n) (m := 8) (k := 5) (by omega) (by omega)
  have hCw3 : (0 : ℚ) ≤ ((CZ n 8 - wZ n 8 3 : ℤ) : ℚ) := by
    exact_mod_cast CZ_sub_wZ_nonneg (n := n) (m := 8) (k := 3) (by omega) (by omega)
  have hf2_lo : (f2Z n 8 2 : ℚ) / ((T (n - 2) : ℚ) * (T (n - 4) : ℚ)) ≥
      ((CZ n 8 - wZ n 8 2 : ℤ) : ℚ) * 9 * (B n 8 3 : ℚ) -
      ((CZ n 8 - wZ n 8 5 : ℤ) : ℚ) * 36 * (B n 8 2 : ℚ) * ((2 * (n : ℚ) - 8) / (2 * (n : ℚ) - 9)) := by
    unfold f2Z
    rw [show n + 2 - 8 + 2 = n - 4 by omega, show n + 1 - 2 = n - 1 by omega,
      show n + 1 - 8 + 2 = n - 5 by omega]
    have hrew : (((CZ n 8 - wZ n 8 2) * ((2 + 1 : ℤ) ^ 2) * B n 8 3 * T (n - 2) * T (n - 4) -
        (CZ n 8 - wZ n 8 (8 - 1 - 2)) * ((8 - 2 : ℤ) ^ 2) * B n 8 2 * T (n - 1) * T (n - 5) : ℤ) : ℚ) /
        ((T (n - 2) : ℚ) * (T (n - 4) : ℚ)) =
        ((CZ n 8 - wZ n 8 2 : ℤ) : ℚ) * 9 * (B n 8 3 : ℚ) -
        ((CZ n 8 - wZ n 8 5 : ℤ) : ℚ) * 36 * (B n 8 2 : ℚ) *
          (((T (n - 1) : ℚ) / (T (n - 2) : ℚ)) / ((T (n - 4) : ℚ) / (T (n - 5) : ℚ))) := by
      have h1 : (OMA.S_mo_491563.centralTrinomial (n - 2) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 2))
      have h2 : (OMA.S_mo_491563.centralTrinomial (n - 4) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 4))
      have h3 : (OMA.S_mo_491563.centralTrinomial (n - 5) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 5))
      rw [show (8 - 1 - 2 : ℤ) = 5 by norm_num]; unfold T; push_cast; field_simp [h1, h2, h3]
    have hc8 : ((8 : ℕ) : ℤ) = 8 := rfl
    have hc2 : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [hc8, hc2, hrew]
    have hmul := mul_le_mul_of_nonneg_left hr2 (show (0 : ℚ) ≤ ((CZ n 8 - wZ n 8 5 : ℤ) : ℚ) * 36 * (B n 8 2 : ℚ) by positivity)
    linarith
  have hf3_hi : (f2Z n 8 3 : ℚ) / ((T (n - 2) : ℚ) * (T (n - 4) : ℚ)) ≤
      ((CZ n 8 - wZ n 8 3 : ℤ) : ℚ) * 16 * (B n 8 4 : ℚ) -
      ((CZ n 8 - wZ n 8 4 : ℤ) : ℚ) * 25 * (B n 8 3 : ℚ) := by
    unfold f2Z
    rw [show n + 2 - 8 + 3 = n - 3 by omega, show n + 1 - 3 = n - 2 by omega,
      show n + 1 - 8 + 3 = n - 4 by omega]
    have hB4_nn : (0 : ℚ) ≤ (B n 8 4 : ℚ) := by exact_mod_cast le_of_lt (B_pos (by omega) (by omega))
    have hrew : (((CZ n 8 - wZ n 8 3) * ((3 + 1 : ℤ) ^ 2) * B n 8 4 * T (n - 3) * T (n - 3) -
        (CZ n 8 - wZ n 8 (8 - 1 - 3)) * ((8 - 3 : ℤ) ^ 2) * B n 8 3 * T (n - 2) * T (n - 4) : ℤ) : ℚ) /
        ((T (n - 2) : ℚ) * (T (n - 4) : ℚ)) =
        ((CZ n 8 - wZ n 8 3 : ℤ) : ℚ) * 16 * (B n 8 4 : ℚ) *
          (((T (n - 3) : ℚ) / (T (n - 4) : ℚ)) / ((T (n - 2) : ℚ) / (T (n - 3) : ℚ))) -
        ((CZ n 8 - wZ n 8 4 : ℤ) : ℚ) * 25 * (B n 8 3 : ℚ) := by
      have h1 : (OMA.S_mo_491563.centralTrinomial (n - 2) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 2))
      have h2 : (OMA.S_mo_491563.centralTrinomial (n - 4) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 4))
      have h3 : (OMA.S_mo_491563.centralTrinomial (n - 3) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (T_pos (n - 3))
      rw [show (8 - 1 - 3 : ℤ) = 4 by norm_num]; unfold T; push_cast; field_simp [h1, h2, h3]
    have hc8 : ((8 : ℕ) : ℤ) = 8 := rfl
    have hc3 : ((3 : ℕ) : ℤ) = 3 := rfl
    rw [hc8, hc3, hrew]
    have hmul := mul_le_mul_of_nonneg_left hr3 (show (0 : ℚ) ≤ ((CZ n 8 - wZ n 8 3 : ℤ) : ℚ) * 16 * (B n 8 4 : ℚ) by positivity)
    linarith
  have hB3_eq : (B n 8 3 : ℚ) = (B n 8 2 : ℚ) * (4 * ((n : ℚ) - 1) ^ 2) / ((n : ℚ) - 4) ^ 2 := by
    have h1 : B n 8 3 = B n 8 (8 - 1 - 2) := by rw [← B_symm (by omega : 3 ≤ 8)]
    have hr := B_ratio_lk (n := n) (m := 8) (k := 2) (by omega) (by omega)
    rw [← h1] at hr
    have hrq : ((2 + 1 : ℚ) ^ 2) * ((n : ℚ) + 2 - 8 + 2) ^ 2 * (B n 8 3 : ℚ) =
        ((8 : ℚ) - 2) ^ 2 * ((n : ℚ) + 1 - 2) ^ 2 * (B n 8 2 : ℚ) := by exact_mod_cast hr
    have hne : ((n : ℚ) - 4) ^ 2 ≠ 0 := by
      have : (0 : ℚ) < (n : ℚ) - 4 := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - 4)
      positivity
    apply eq_div_of_mul_eq hne; linarith
  have hB4_eq : (B n 8 4 : ℚ) = (B n 8 3 : ℚ) * (25 * ((n : ℚ) - 2) ^ 2) / (16 * ((n : ℚ) - 3) ^ 2) := by
    have h1 : B n 8 4 = B n 8 (8 - 1 - 3) := by rw [← B_symm (by omega : 4 ≤ 8)]
    have hr := B_ratio_lk (n := n) (m := 8) (k := 3) (by omega) (by omega)
    rw [← h1] at hr
    have hrq : ((3 + 1 : ℚ) ^ 2) * ((n : ℚ) + 2 - 8 + 3) ^ 2 * (B n 8 4 : ℚ) =
        ((8 : ℚ) - 3) ^ 2 * ((n : ℚ) + 1 - 3) ^ 2 * (B n 8 3 : ℚ) := by exact_mod_cast hr
    have hne : 16 * ((n : ℚ) - 3) ^ 2 ≠ 0 := by
      have : (0 : ℚ) < (n : ℚ) - 3 := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - 3)
      positivity
    apply eq_div_of_mul_eq hne; linarith
  have hdiff_ge : (0 : ℚ) ≤ 15 * (((CZ n 8 - wZ n 8 2 : ℤ) : ℚ) * 9 * (B n 8 3 : ℚ) -
      ((CZ n 8 - wZ n 8 5 : ℤ) : ℚ) * 36 * (B n 8 2 : ℚ) * ((2 * (n : ℚ) - 8) / (2 * (n : ℚ) - 9))) -
      2 * (((CZ n 8 - wZ n 8 3 : ℤ) : ℚ) * 16 * (B n 8 4 : ℚ) -
      ((CZ n 8 - wZ n 8 4 : ℤ) : ℚ) * 25 * (B n 8 3 : ℚ)) := by
    have hfactor : (0 : ℚ) < (B n 8 2 : ℚ) /
        (((n : ℚ) - 4) ^ 2 * ((n : ℚ) - 3) ^ 2 * (2 * (n : ℚ) - 9)) := by
      have p1 : (0 : ℚ) < (n : ℚ) - 4 := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - 4)
      have p2 : (0 : ℚ) < (n : ℚ) - 3 := by exact_mod_cast (by omega : (0 : ℤ) < (n : ℤ) - 3)
      have p3 : (0 : ℚ) < 2 * (n : ℚ) - 9 := by exact_mod_cast (by omega : (0 : ℤ) < 2 * (n : ℤ) - 9)
      positivity
    have hrew : 15 * (((CZ n 8 - wZ n 8 2 : ℤ) : ℚ) * 9 * (B n 8 3 : ℚ) -
        ((CZ n 8 - wZ n 8 5 : ℤ) : ℚ) * 36 * (B n 8 2 : ℚ) * ((2 * (n : ℚ) - 8) / (2 * (n : ℚ) - 9))) -
        2 * (((CZ n 8 - wZ n 8 3 : ℤ) : ℚ) * 16 * (B n 8 4 : ℚ) -
        ((CZ n 8 - wZ n 8 4 : ℤ) : ℚ) * 25 * (B n 8 3 : ℚ)) =
        ((B n 8 2 : ℚ) / (((n : ℚ) - 4) ^ 2 * ((n : ℚ) - 3) ^ 2 * (2 * (n : ℚ) - 9))) *
        (p22BdryM8LHS x : ℚ) := by
      rw [hB4_eq, hB3_eq]
      unfold p22BdryM8LHS CZ wZ
      push_cast
      have hnx : (n : ℚ) = (x : ℚ) + 14 := by push_cast [x]; ring
      rw [hnx]
      have hxQ : (0 : ℚ) ≤ (x : ℚ) := by exact_mod_cast (by omega : 0 ≤ x)
      have p1 : (x : ℚ) + 14 - 4 ≠ 0 := by linarith
      have p2 : (x : ℚ) + 14 - 3 ≠ 0 := by linarith
      have p3 : 2 * ((x : ℚ) + 14) - 9 ≠ 0 := by linarith
      field_simp
      ring
    rw [hrew]; exact mul_nonneg (le_of_lt hfactor) hpoly
  have hq_final : (0 : ℚ) ≤ (15 * (f2Z n 8 2 : ℚ) - 2 * (f2Z n 8 3 : ℚ)) / ((T (n - 2) : ℚ) * (T (n - 4) : ℚ)) := by
    have : (15 * (f2Z n 8 2 : ℚ) - 2 * (f2Z n 8 3 : ℚ)) / ((T (n - 2) : ℚ) * (T (n - 4) : ℚ)) =
        15 * ((f2Z n 8 2 : ℚ) / ((T (n - 2) : ℚ) * (T (n - 4) : ℚ))) -
        2 * ((f2Z n 8 3 : ℚ) / ((T (n - 2) : ℚ) * (T (n - 4) : ℚ))) := by ring
    linarith
  have hq0 : (0 : ℚ) ≤ 15 * (f2Z n 8 2 : ℚ) - 2 * (f2Z n 8 3 : ℚ) := by
    have hmul := mul_nonneg hq_final (le_of_lt (mul_pos hT_nm2 hT_nm4))
    rwa [div_mul_cancel₀ _ (ne_of_gt (mul_pos hT_nm2 hT_nm4))] at hmul
  have hz : 0 ≤ 15 * f2Z n 8 2 - 2 * f2Z n 8 3 := by exact_mod_cast hq0
  linarith

private lemma PART2_2_nonneg {n m : ℕ} (hn : 14 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hm4 : m ≠ 4) (hm5 : m ≠ 5) : 0 ≤ PART2_2 n m := by
  rw [PART2_2_eq_pairs hm1 hmn]
  have hpre : 0 ≤ 2 * ((n + 2 : ℤ) ^ 2) * (2 * (n : ℤ) + 2 - m) := by
    have : (0 : ℤ) ≤ 2 * (n : ℤ) + 2 - m := by omega
    positivity
  refine mul_nonneg hpre ?_
  by_cases hm3 : m ≤ 3
  · refine Finset.sum_nonneg fun k hk => pair2_nonneg hmn (by have := Finset.mem_range.mp hk; omega) (by have := Finset.mem_range.mp hk; omega) (by omega)
  · have hm6 : 6 ≤ m := by omega
    by_cases heq6 : m = 6
    · subst heq6
      rw [show 6 / 2 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := pair2_nonneg (n := n) (m := 6) (k := 0) (by omega) (by omega) (by omega) (by omega)
      have h12 := PART2_2_m6_bdry hn
      linarith
    · by_cases heq8 : m = 8
      · subst heq8
        rw [show 8 / 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
        have h0 := pair2_nonneg (n := n) (m := 8) (k := 0) (by omega) (by omega) (by omega) (by omega)
        have h65 := PART2_2_f2_6_5 hn (by omega) hmn
        have h152 := PART2_2_m8_f2_15_2 hn
        have h123 : 0 ≤ pair2 n 8 1 + pair2 n 8 2 + pair2 n 8 3 := by
          unfold pair2
          have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
          have hT2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
          have hT3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
          have hT4 : T 4 = 19 := by rw [T_small_eq (by omega)]; rfl
          have hT5 : T 5 = 51 := by rw [T_small_eq (by omega)]; rfl
          have hT6 : T 6 = 141 := by rw [T_small_eq (by omega)]; rfl
          have hT7 : T 7 = 393 := by rw [T_small_eq (by omega)]; rfl
          simp only [show 8 - 1 = 7 by rfl, show 8 - 1 - 1 = 6 by rfl,
            show 8 - 1 - 2 = 5 by rfl, show 8 - 1 - 3 = 4 by rfl,
            hT1, hT2, hT3, hT4, hT5, hT6, hT7]
          -- (-30)*f2(1) + 66*f2(2) + (-4)*f2(3) = 6*(6*f2(2)-5*f2(1)) + 2*(15*f2(2)-2*f2(3)) >= 0!
          linarith
        linarith
      · -- m >= 7 and m != 8: pair2 1 + pair2 2 >= 0!
        have hm7 : 7 ≤ m := by omega
        have hhalf : 3 ≤ m / 2 := by omega
        rw [show m / 2 = (m / 2 - 3) + 3 by omega,
          Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        have h0 := pair2_nonneg hmn (by omega : 2 * 0 + 2 ≤ m) (by omega) (by omega)
        have hrest : 0 ≤ ∑ k ∈ Finset.range (m / 2 - 3), pair2 n m (k + 1 + 1 + 1) :=
          Finset.sum_nonneg fun k hk => pair2_nonneg hmn (by have := Finset.mem_range.mp hk; omega) (by omega) (by omega)
        have h12 : 0 ≤ pair2 n m 1 + pair2 n m 2 := by
          unfold pair2
          have hT1 : T 1 = 1 := by rw [T_small_eq (by omega)]; rfl
          have hT2 : T 2 = 3 := by rw [T_small_eq (by omega)]; rfl
          have hT3 : T 3 = 7 := by rw [T_small_eq (by omega)]; rfl
          rw [hT1, hT2, hT3, show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega]
          -- Show 6*(3*T(m-2) - T(m-1)) <= 5*(3*T(m-2) - 7*T(m-3)) using T(m-1)/T(m-2) >= 11/4 and T(m-2)/T(m-3) >= 51/19!
          have hlo1 : 11 * T (m - 2) ≤ 4 * T (m - 1) := by
            rw [show m - 1 = (m - 2) + 1 by omega]; exact T_lower_11_4 (m - 2) (by omega)
          have hlo2 : 51 * T (m - 3) ≤ 19 * T (m - 2) := by
            by_cases hm8' : 8 ≤ m
            · have h := T_lower_11_4 (m - 3) (by omega)
              rw [show m - 3 + 1 = m - 2 by omega] at h
              have := T_pos (m - 3); nlinarith
            · have hm7eq : m = 7 := by omega
              subst hm7eq; rw [T_small_eq (by omega), T_small_eq (by omega)]; norm_num [ctSmall]
          have h3_1 : T (m - 1) ≤ 3 * T (m - 2) := by
            rw [show m - 1 = (m - 2) + 1 by omega]; exact T_upper_3 (m - 2)
          have hf1_pos : 0 ≤ 3 * T (m - 2) - T (m - 1) := by linarith
          have hf1_cmp : 6 * (3 * T (m - 2) - T (m - 1)) ≤ 5 * (3 * T (m - 2) - 7 * T (m - 3)) := by
            have := T_pos (m - 2); have := T_pos (m - 3); nlinarith
          have hf2_cmp := PART2_2_f2_6_5 hn hm7 hmn
          have hf2_1_nn := f2Z_nonneg hmn (k := 1) (by omega)
          have hf2_2_nn := f2Z_nonneg hmn (k := 2) (by omega)
          have hmul : (6 * (3 * T (m - 2) - T (m - 1))) * (5 * f2Z n m 1) ≤
              (5 * (3 * T (m - 2) - 7 * T (m - 3))) * (6 * f2Z n m 2) :=
            mul_le_mul hf1_cmp hf2_cmp (by positivity) (by linarith)
          linarith
        linarith

/-! ### Part 4: Final Assembly for n >= 14 and all n >= 4 -/

private lemma diff2Coeff_nonneg_ge14 {n m : ℕ} (hn : 14 ≤ n) (hm : m ≤ n + 1) :
    0 ≤ diff2Coeff n m := by
  by_cases hm0 : m = 0
  · subst hm0; exact diff2Coeff_m0 hn
  · by_cases hmnp1 : m = n + 1
    · subst hmnp1; exact diff2Coeff_m_np1 hn
    · by_cases hm4 : m = 4
      · subst hm4; exact diff2Coeff_m4 hn
      · by_cases hm5 : m = 5
        · subst hm5; exact diff2Coeff_m5 hn
        · have hm1 : 1 ≤ m := by omega
          have hmn : m ≤ n := by omega
          have hsplit := zeilberger_split (n := n) (m := m) (by omega)
          have hP1 : 0 ≤ PART1 n m := by
            by_cases hm8 : m = 8
            · subst hm8; exact PART1_nonneg_m8 hn
            · exact PART1_nonneg_ne8 hn hm1 hmn hm4 hm5 hm8
          have hP21 : 0 ≤ PART2_1 n m := PART2_1_nonneg hn hm1 hmn
          have hP22 : 0 ≤ PART2_2 n m := PART2_2_nonneg hn hm1 hmn hm4 hm5
          have hcoef : 0 < (n + 1 : ℤ) * (m : ℤ) ^ 2 * (2 * (n : ℤ) + 2 - m) ^ 2 * (n + 2 : ℤ) ^ 4 := by
            have p1 : (0 : ℤ) < (m : ℤ) := by omega
            have p2 : (0 : ℤ) < 2 * (n : ℤ) + 2 - m := by omega
            positivity
          exact nonneg_of_mul_nonneg_right (by linarith) hcoef

private lemma diff2_nonneg_small {n : ℕ} (h4 : 4 ≤ n) (h13 : n ≤ 13) :
    NonnegPoly (OMA.S_mo_491563.weightedTrinomial 2 n *
      OMA.S_mo_491563.weightedTrinomial 2 (n + 2) -
      OMA.S_mo_491563.weightedTrinomial 2 (n + 1) ^ 2) := by
  intro k
  rw [coeff_diff2_eq]
  by_cases hk : k ≤ 2 * n + 2
  · rw [← fastDiff2Coeff_eq h13]
    have hchk := fastDiff2Coeff_small_check
    interval_cases n
    · exact checkAllK2_sound 4 10 hchk.1 k hk
    · exact checkAllK2_sound 5 12 hchk.2.1 k hk
    · exact checkAllK2_sound 6 14 hchk.2.2.1 k hk
    · exact checkAllK2_sound 7 16 hchk.2.2.2.1 k hk
    · exact checkAllK2_sound 8 18 hchk.2.2.2.2.1 k hk
    · exact checkAllK2_sound 9 20 hchk.2.2.2.2.2.1 k hk
    · exact checkAllK2_sound 10 22 hchk.2.2.2.2.2.2.1 k hk
    · exact checkAllK2_sound 11 24 hchk.2.2.2.2.2.2.2.1 k hk
    · exact checkAllK2_sound 12 26 hchk.2.2.2.2.2.2.2.2.1 k hk
    · exact checkAllK2_sound 13 28 hchk.2.2.2.2.2.2.2.2.2 k hk
  · rw [diff2Coeff_eq_zero_of_gt (by omega)]

private lemma diff2_nonneg_ge14 {n : ℕ} (hn : 14 ≤ n) :
    NonnegPoly (OMA.S_mo_491563.weightedTrinomial 2 n *
      OMA.S_mo_491563.weightedTrinomial 2 (n + 2) -
      OMA.S_mo_491563.weightedTrinomial 2 (n + 1) ^ 2) := by
  intro k
  rw [coeff_diff2_eq]
  by_cases hgt : 2 * n + 2 < k
  · rw [diff2Coeff_eq_zero_of_gt hgt]
  · by_cases hle : k ≤ n + 1
    · exact diff2Coeff_nonneg_ge14 hn hle
    · rw [← diff2Coeff_palindromic (n := n) (m := k) (by omega)]
      exact diff2Coeff_nonneg_ge14 hn (by omega)

end OMA.Proof_mo_491563_H2

theorem OMA.solution : OMA.R_mo_491563_R1.H2 := by
  intro n hn k
  by_cases h14 : 14 ≤ n
  · exact OMA.Proof_mo_491563_H2.diff2_nonneg_ge14 h14 k
  · exact OMA.Proof_mo_491563_H2.diff2_nonneg_small hn (by omega) k
