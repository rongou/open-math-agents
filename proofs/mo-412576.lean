import OMAStatements.S_mo_412576
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_412576

private lemma walshChar_eq_prod_univ {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x = ∏ i : Fin n, if i ∈ S then (if x i then (-1 : ℝ) else 1) else 1 := by
  unfold walshChar
  rw [Finset.prod_ite_mem, Finset.univ_inter]

private lemma walshChar_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x * walshChar T x = walshChar (symmDiff S T) x := by
  rw [walshChar_eq_prod_univ, walshChar_eq_prod_univ, walshChar_eq_prod_univ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> cases hxi : x i <;>
    simp [Finset.mem_symmDiff, hS, hT]

private lemma sum_walshChar_ne_empty {n : ℕ} {U : Finset (Fin n)} (hU : U.Nonempty) :
    ∑ x : Fin n → Bool, walshChar U x = 0 := by
  rcases hU with ⟨i₀, hi₀⟩
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x i₀ (!(x i₀))
      invFun := fun x => Function.update x i₀ (!(x i₀))
      left_inv := fun x => by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      right_inv := fun x => by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi] }
  have hneg : ∀ x : Fin n → Bool, walshChar U (flip x) = -walshChar U x := by
    intro x
    unfold walshChar
    rw [← Finset.mul_prod_erase U _ hi₀, ← Finset.mul_prod_erase U _ hi₀]
    have hrest : ∏ i ∈ U.erase i₀, (if flip x i then (-1 : ℝ) else 1) =
        ∏ i ∈ U.erase i₀, (if x i then (-1 : ℝ) else 1) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [flip, hne]
    rw [hrest]
    have hhead : (if flip x i₀ then (-1 : ℝ) else 1) = -(if x i₀ then (-1 : ℝ) else 1) := by
      cases hxi : x i₀ <;> simp [flip, hxi]
    rw [hhead, neg_mul]
  have hsum : ∑ x : Fin n → Bool, walshChar U (flip x) = ∑ x : Fin n → Bool, walshChar U x :=
    Fintype.sum_equiv flip _ _ (fun _ => rfl)
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  linarith

private lemma sum_walshChar_dual {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), walshChar S y * walshChar S x =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have hterm : ∀ S : Finset (Fin n),
      walshChar S y * walshChar S x = ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) := by
    intro S
    unfold walshChar
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> norm_num
  simp_rw [hterm]
  have hpow : ∑ S : Finset (Fin n), ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) =
      ∏ i : Fin n, (1 + if x i = y i then (1 : ℝ) else -1) := by
    rw [Finset.prod_one_add]
    rfl
  rw [hpow]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [if_neg hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

theorem OMA.solution : type_of% @OMA.S_mo_412576.main := by
  intro n
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have horth : ∀ S T : Finset (Fin n),
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, walshChar S x * walshChar T x =
        if S = T then 1 else 0 := by
    intro S T
    simp_rw [walshChar_mul]
    by_cases hST : S = T
    · subst hST
      simp only [symmDiff_self, Finset.bot_eq_empty, walshChar, Finset.prod_empty,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, mul_one, if_true]
      push_cast
      exact inv_mul_cancel₀ h2n
    · simp only [if_neg hST]
      have hne : (symmDiff S T).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (mt symmDiff_eq_bot.mp hST)
      rw [sum_walshChar_ne_empty hne, mul_zero]
  have hinv : ∀ (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
      f x = ∑ S : Finset (Fin n), fourierCoeff f S * walshChar S x := by
    intro f x
    symm
    simp only [fourierCoeff, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_walshChar_dual]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← mul_assoc, mul_comm (((2 : ℝ) ^ n)⁻¹) (f x), mul_assoc, inv_mul_cancel₀ h2n, mul_one]
  refine ⟨horth, hinv, fun f => ?_⟩
  have hsq : ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (f x) ^ 2 =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        fourierCoeff f S * fourierCoeff f T *
          (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, walshChar S x * walshChar T x) := by
    have hfx : ∀ x : Fin n → Bool,
        (f x) ^ 2 = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          fourierCoeff f S * fourierCoeff f T * (walshChar S x * walshChar T x) := by
      intro x
      rw [sq, hinv f x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    simp_rw [hfx]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [hsq]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp_rw [horth S]
  simp [sq]
