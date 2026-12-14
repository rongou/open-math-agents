import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R1
import Mathlib

namespace GenVN5

open Finset Real

lemma elim_one_factor {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (g : ι → ZMod q → ℝ) (H : ι → ZMod q → ZMod q → ℝ)
    (hg : ∀ i x, |g i x| ≤ 1) :
    (∑ i : ι, ∑ x : ZMod q, ∑ d : ZMod q, g i x * H i x d) ^ 2 ≤
      (Fintype.card ι : ℝ) * (q : ℝ) *
        ∑ i : ι, ∑ h : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q, H i x d * H i x (d + h) := by
  let B (i : ι) (x : ZMod q) : ℝ := ∑ d : ZMod q, H i x d
  have hrew : (∑ i : ι, ∑ x : ZMod q, ∑ d : ZMod q, g i x * H i x d) =
      ∑ i : ι, ∑ x : ZMod q, g i x * B i x := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
  have habs : |∑ i : ι, ∑ x : ZMod q, g i x * B i x| ≤ ∑ i : ι, ∑ x : ZMod q, |B i x| := by
    calc |∑ i : ι, ∑ x : ZMod q, g i x * B i x|
        ≤ ∑ i : ι, |∑ x : ZMod q, g i x * B i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ x : ZMod q, |g i x * B i x| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ x : ZMod q, |B i x| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul]
          calc |g i x| * |B i x| ≤ 1 * |B i x| := mul_le_mul_of_nonneg_right (hg i x) (abs_nonneg _)
            _ = |B i x| := one_mul _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ZMod q))
    (fun _ => (1 : ℝ)) (fun p => |B p.1 p.2|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_mul, sq_abs] at hcs
  have hp1 : ∑ p : ι × ZMod q, |B p.1 p.2| = ∑ i : ι, ∑ x : ZMod q, |B i x| :=
    Fintype.sum_prod_type _
  have hp2 : ∑ p : ι × ZMod q, (B p.1 p.2) ^ 2 = ∑ i : ι, ∑ x : ZMod q, (B i x) ^ 2 :=
    Fintype.sum_prod_type _
  rw [hp1, hp2] at hcs
  have hB2 : ∑ i : ι, ∑ x : ZMod q, (B i x) ^ 2 =
      ∑ i : ι, ∑ h : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q, H i x d * H i x (d + h) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ x : ZMod q, (B i x) ^ 2 = ∑ h : ZMod q, ∑ d : ZMod q, H i x d * H i x (d + h) := by
      intro x
      dsimp only [B]
      rw [sq, Finset.sum_mul]
      trans ∑ d : ZMod q, ∑ h : ZMod q, H i x d * H i x (d + h)
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact (Equiv.sum_comp (Equiv.addLeft d) (fun d' => H i x d * H i x d')).symm
      · exact Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hrew, ← sq_abs]
  calc |∑ i : ι, ∑ x : ZMod q, g i x * B i x| ^ 2
      ≤ (∑ i : ι, ∑ x : ZMod q, |B i x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (Fintype.card ι : ℝ) * (q : ℝ) * ∑ i : ι, ∑ x : ZMod q, (B i x) ^ 2 := hcs
    _ = (Fintype.card ι : ℝ) * (q : ℝ) *
          ∑ i : ι, ∑ h : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q, H i x d * H i x (d + h) := by rw [hB2]

lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Generalized von Neumann `U^4` inequality for 5-term linear patterns on `ZMod q` (`q` prime). -/
lemma gvN_5 (q : ℕ) [Fact q.Prime] (u₀ u₁ u₂ u₃ u₄ : ZMod q)
    (h0 : u₄ - u₀ ≠ 0) (h1 : u₄ - u₁ ≠ 0) (h2 : u₄ - u₂ ≠ 0) (h3 : u₄ - u₃ ≠ 0)
    (g₀ g₁ g₂ g₃ f : ZMod q → ℝ)
    (hg₀ : ∀ x, |g₀ x| ≤ 1) (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1) (hg₃ : ∀ x, |g₃ x| ≤ 1) :
    (∑ x : ZMod q, ∑ d : ZMod q,
        g₀ (x + u₀ * d) * g₁ (x + u₁ * d) * g₂ (x + u₂ * d) * g₃ (x + u₃ * d) * f (x + u₄ * d)) ^ 16 ≤
      (q : ℝ) ^ 27 *
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let T : ℝ := ∑ x : ZMod q, ∑ d : ZMod q,
    g₀ (x + u₀ * d) * g₁ (x + u₁ * d) * g₂ (x + u₂ * d) * g₃ (x + u₃ * d) * f (x + u₄ * d)
  -- Step 1: eliminate g₀
  let G₁ (h₁ x : ZMod q) : ℝ := g₁ x * g₁ (x + (u₁ - u₀) * h₁)
  let G₂ (h₁ x : ZMod q) : ℝ := g₂ x * g₂ (x + (u₂ - u₀) * h₁)
  let G₃ (h₁ x : ZMod q) : ℝ := g₃ x * g₃ (x + (u₃ - u₀) * h₁)
  let F₁ (h₁ x : ZMod q) : ℝ := f x * f (x + (u₄ - u₀) * h₁)
  let S₁ : ℝ := ∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    G₁ h₁ (x + (u₁ - u₀) * d) * G₂ h₁ (x + (u₂ - u₀) * d) *
      G₃ h₁ (x + (u₃ - u₀) * d) * F₁ h₁ (x + (u₄ - u₀) * d)
  have hStep1 : T ^ 2 ≤ (q : ℝ) * S₁ := by
    have hT : T = ∑ _i : Unit, ∑ x : ZMod q, ∑ d : ZMod q,
        g₀ x * (g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) *
          g₃ (x + (u₃ - u₀) * d) * f (x + (u₄ - u₀) * d)) := by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      dsimp only [T]
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q,
          g₀ x * (g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) *
            g₃ (x + (u₃ - u₀) * d) * f (x + (u₄ - u₀) * d))
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight (u₀ * d))
          (fun x => g₀ (x + u₀ * d) * g₁ (x + u₁ * d) * g₂ (x + u₂ * d) *
            g₃ (x + u₃ * d) * f (x + u₄ * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Equiv.subRight_apply, mul_add, add_assoc]; ring
      · exact Finset.sum_comm
    have hel := elim_one_factor (ι := Unit) (fun _ x => g₀ x)
      (fun _ x d => g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) *
        g₃ (x + (u₃ - u₀) * d) * f (x + (u₄ - u₀) * d))
      (fun _ x => hg₀ x)
    rw [← hT] at hel
    simp only [Fintype.card_unit, Nat.cast_one, one_mul, Finset.univ_unique, Finset.sum_singleton] at hel
    have hEq : (∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          (g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) * g₃ (x + (u₃ - u₀) * d) * f (x + (u₄ - u₀) * d)) *
          (g₁ (x + (u₁ - u₀) * (d + h₁)) * g₂ (x + (u₂ - u₀) * (d + h₁)) *
            g₃ (x + (u₃ - u₀) * (d + h₁)) * f (x + (u₄ - u₀) * (d + h₁)))) = S₁ := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [G₁, G₂, G₃, F₁]
      simp only [mul_add, add_assoc]; ring
    rwa [hEq] at hel
  -- Step 2: eliminate G₁
  let G₂' (h₁ h₂ x : ZMod q) : ℝ := G₂ h₁ x * G₂ h₁ (x + (u₂ - u₁) * h₂)
  let G₃' (h₁ h₂ x : ZMod q) : ℝ := G₃ h₁ x * G₃ h₁ (x + (u₃ - u₁) * h₂)
  let F₂ (h₁ h₂ x : ZMod q) : ℝ := F₁ h₁ x * F₁ h₁ (x + (u₄ - u₁) * h₂)
  let S₂ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    G₂' h₁ h₂ (x + (u₂ - u₁) * d) * G₃' h₁ h₂ (x + (u₃ - u₁) * d) * F₂ h₁ h₂ (x + (u₄ - u₁) * d)
  have hStep2 : S₁ ^ 2 ≤ (q : ℝ) ^ 2 * S₂ := by
    have hS₁ : S₁ = ∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
        G₁ h₁ x * (G₂ h₁ (x + (u₂ - u₁) * d) * G₃ h₁ (x + (u₃ - u₁) * d) * F₁ h₁ (x + (u₄ - u₁) * d)) := by
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q,
          G₁ h₁ x * (G₂ h₁ (x + (u₂ - u₁) * d) * G₃ h₁ (x + (u₃ - u₁) * d) * F₁ h₁ (x + (u₄ - u₁) * d))
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight ((u₁ - u₀) * d))
          (fun x => G₁ h₁ (x + (u₁ - u₀) * d) * G₂ h₁ (x + (u₂ - u₀) * d) *
            G₃ h₁ (x + (u₃ - u₀) * d) * F₁ h₁ (x + (u₄ - u₀) * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Equiv.subRight_apply, mul_add, add_assoc]; ring
      · exact Finset.sum_comm
    have hel := elim_one_factor (ι := ZMod q) G₁
      (fun h₁ x d => G₂ h₁ (x + (u₂ - u₁) * d) * G₃ h₁ (x + (u₃ - u₁) * d) * F₁ h₁ (x + (u₄ - u₁) * d))
      (fun h₁ x => abs_mul_le_one (hg₁ x) (hg₁ _))
    rw [← hS₁, ZMod.card, ← sq] at hel
    have hEq : (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          (G₂ h₁ (x + (u₂ - u₁) * d) * G₃ h₁ (x + (u₃ - u₁) * d) * F₁ h₁ (x + (u₄ - u₁) * d)) *
          (G₂ h₁ (x + (u₂ - u₁) * (d + h₂)) * G₃ h₁ (x + (u₃ - u₁) * (d + h₂)) *
            F₁ h₁ (x + (u₄ - u₁) * (d + h₂)))) = S₂ := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [G₂', G₃', F₂]
      simp only [mul_add, add_assoc]; ring
    rwa [hEq] at hel
  -- Step 3: eliminate G₂'
  let G₃'' (h₁ h₂ h₃ x : ZMod q) : ℝ := G₃' h₁ h₂ x * G₃' h₁ h₂ (x + (u₃ - u₂) * h₃)
  let F₃ (h₁ h₂ h₃ x : ZMod q) : ℝ := F₂ h₁ h₂ x * F₂ h₁ h₂ (x + (u₄ - u₂) * h₃)
  let S₃ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    G₃'' h₁ h₂ h₃ (x + (u₃ - u₂) * d) * F₃ h₁ h₂ h₃ (x + (u₄ - u₂) * d)
  have hStep3 : S₂ ^ 2 ≤ (q : ℝ) ^ 3 * S₃ := by
    have hS₂ : S₂ = ∑ p : ZMod q × ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
        G₂' p.1 p.2 x * (G₃' p.1 p.2 (x + (u₃ - u₂) * d) * F₂ p.1 p.2 (x + (u₄ - u₂) * d)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q,
          G₂' h₁ h₂ x * (G₃' h₁ h₂ (x + (u₃ - u₂) * d) * F₂ h₁ h₂ (x + (u₄ - u₂) * d))
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight ((u₂ - u₁) * d))
          (fun x => G₂' h₁ h₂ (x + (u₂ - u₁) * d) * G₃' h₁ h₂ (x + (u₃ - u₁) * d) *
            F₂ h₁ h₂ (x + (u₄ - u₁) * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Equiv.subRight_apply, mul_add, add_assoc]; ring
      · exact Finset.sum_comm
    have hel := elim_one_factor (ι := ZMod q × ZMod q) (fun p x => G₂' p.1 p.2 x)
      (fun p x d => G₃' p.1 p.2 (x + (u₃ - u₂) * d) * F₂ p.1 p.2 (x + (u₄ - u₂) * d))
      (fun p x => abs_mul_le_one (abs_mul_le_one (hg₂ _) (hg₂ _)) (abs_mul_le_one (hg₂ _) (hg₂ _)))
    rw [← hS₂] at hel
    have hcard : (Fintype.card (ZMod q × ZMod q) : ℝ) * (q : ℝ) = (q : ℝ) ^ 3 := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]; ring
    rw [hcard, Fintype.sum_prod_type] at hel
    have hEq : (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          (G₃' h₁ h₂ (x + (u₃ - u₂) * d) * F₂ h₁ h₂ (x + (u₄ - u₂) * d)) *
          (G₃' h₁ h₂ (x + (u₃ - u₂) * (d + h₃)) * F₂ h₁ h₂ (x + (u₄ - u₂) * (d + h₃)))) = S₃ := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [G₃'', F₃]
      simp only [mul_add, add_assoc]; ring
    rwa [hEq] at hel
  -- Step 4: eliminate G₃''
  let F₄ (h₁ h₂ h₃ h₄ x : ZMod q) : ℝ := F₃ h₁ h₂ h₃ x * F₃ h₁ h₂ h₃ (x + (u₄ - u₃) * h₄)
  let S₄ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    F₄ h₁ h₂ h₃ h₄ (x + (u₄ - u₃) * d)
  have hStep4 : S₃ ^ 2 ≤ (q : ℝ) ^ 4 * S₄ := by
    have hS₃ : S₃ = ∑ p : ZMod q × ZMod q × ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
        G₃'' p.1 p.2.1 p.2.2 x * F₃ p.1 p.2.1 p.2.2 (x + (u₄ - u₃) * d) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q, G₃'' h₁ h₂ h₃ x * F₃ h₁ h₂ h₃ (x + (u₄ - u₃) * d)
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight ((u₃ - u₂) * d))
          (fun x => G₃'' h₁ h₂ h₃ (x + (u₃ - u₂) * d) * F₃ h₁ h₂ h₃ (x + (u₄ - u₂) * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Equiv.subRight_apply, mul_add, add_assoc]; ring
      · exact Finset.sum_comm
    have hG3'' : ∀ p : ZMod q × ZMod q × ZMod q, ∀ x : ZMod q, |G₃'' p.1 p.2.1 p.2.2 x| ≤ 1 := fun p x =>
      abs_mul_le_one
        (abs_mul_le_one (abs_mul_le_one (hg₃ _) (hg₃ _)) (abs_mul_le_one (hg₃ _) (hg₃ _)))
        (abs_mul_le_one (abs_mul_le_one (hg₃ _) (hg₃ _)) (abs_mul_le_one (hg₃ _) (hg₃ _)))
    have hel := elim_one_factor (ι := ZMod q × ZMod q × ZMod q)
      (fun p x => G₃'' p.1 p.2.1 p.2.2 x)
      (fun p x d => F₃ p.1 p.2.1 p.2.2 (x + (u₄ - u₃) * d))
      hG3''
    rw [← hS₃] at hel
    have hcard : (Fintype.card (ZMod q × ZMod q × ZMod q) : ℝ) * (q : ℝ) = (q : ℝ) ^ 4 := by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_mul]; ring
    rw [hcard, Fintype.sum_prod_type] at hel
    have hsplit : (∑ h₁ : ZMod q, ∑ q' : ZMod q × ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          F₃ h₁ q'.1 q'.2 (x + (u₄ - u₃) * d) * F₃ h₁ q'.1 q'.2 (x + (u₄ - u₃) * (d + h₄))) = S₄ := by
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ =>
        Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [F₄]
      simp only [mul_add, add_assoc]
    rwa [hsplit] at hel
  -- Step 5: S₄ = q * U^4(f)
  let U4 : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
    (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
    (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
    ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
    (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))
  have hS₄ : S₄ = (q : ℝ) * U4 := by
    have hd_drop : S₄ = (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        F₄ h₁ h₂ h₃ h₄ x := by
      dsimp only [S₄]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₃ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₄ _ => ?_
      rw [Finset.sum_comm]
      have hconst : ∀ d : ZMod q, ∑ x : ZMod q, F₄ h₁ h₂ h₃ h₄ (x + (u₄ - u₃) * d) =
          ∑ x : ZMod q, F₄ h₁ h₂ h₃ h₄ x := fun d =>
        Equiv.sum_comp (Equiv.addRight ((u₄ - u₃) * d)) (fun x => F₄ h₁ h₂ h₃ h₄ x)
      simp_rw [hconst]
      simp [ZMod.card]
    rw [hd_drop]
    congr 1
    symm
    let e0 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₄ - u₀) h0
    let e1 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₄ - u₁) h1
    let e2 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₄ - u₂) h2
    let e3 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₄ - u₃) h3
    dsimp only [U4]
    rw [← Equiv.sum_comp e0]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [← Equiv.sum_comp e2]
    refine Finset.sum_congr rfl fun h₃ _ => ?_
    rw [← Equiv.sum_comp e3]
    refine Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [F₄, F₃, F₂, F₁, e0, e1, e2, e3, Equiv.mulLeft₀_apply]
    generalize (u₄ - u₀) * h₁ = k₁
    generalize (u₄ - u₁) * h₂ = k₂
    generalize (u₄ - u₂) * h₃ = k₃
    generalize (u₄ - u₃) * h₄ = k₄
    have r15 : x + k₄ + k₃ + k₂ + k₁ = x + k₁ + k₂ + k₃ + k₄ := by ring
    have r14 : x + k₄ + k₃ + k₂ = x + k₂ + k₃ + k₄ := by ring
    have r13 : x + k₄ + k₃ + k₁ = x + k₁ + k₃ + k₄ := by ring
    have r12 : x + k₄ + k₃ = x + k₃ + k₄ := by ring
    have r11 : x + k₄ + k₂ + k₁ = x + k₁ + k₂ + k₄ := by ring
    have r10 : x + k₄ + k₂ = x + k₂ + k₄ := by ring
    have r9 : x + k₄ + k₁ = x + k₁ + k₄ := by ring
    have r8 : x + k₃ + k₂ + k₁ = x + k₁ + k₂ + k₃ := by ring
    have r7 : x + k₃ + k₂ = x + k₂ + k₃ := by ring
    have r6 : x + k₃ + k₁ = x + k₁ + k₃ := by ring
    have r5 : x + k₂ + k₁ = x + k₁ + k₂ := by ring
    rw [r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5]
    ring
  -- Combine Steps 1..5
  have hT4 : T ^ 4 ≤ (q : ℝ) ^ 4 * S₂ := by
    have h1 := pow_le_pow_left₀ (sq_nonneg T) hStep1 2
    calc T ^ 4 = (T ^ 2) ^ 2 := by ring
      _ ≤ ((q : ℝ) * S₁) ^ 2 := h1
      _ = (q : ℝ) ^ 2 * S₁ ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * S₂) := mul_le_mul_of_nonneg_left hStep2 (sq_nonneg _)
      _ = (q : ℝ) ^ 4 * S₂ := by ring
  have hT8 : T ^ 8 ≤ (q : ℝ) ^ 11 * S₃ := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ T ^ 4) hT4 2
    calc T ^ 8 = (T ^ 4) ^ 2 := by ring
      _ ≤ ((q : ℝ) ^ 4 * S₂) ^ 2 := h1
      _ = (q : ℝ) ^ 8 * S₂ ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 8 * ((q : ℝ) ^ 3 * S₃) := mul_le_mul_of_nonneg_left hStep3 (by positivity)
      _ = (q : ℝ) ^ 11 * S₃ := by ring
  have hT16 : T ^ 16 ≤ (q : ℝ) ^ 26 * S₄ := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ T ^ 8) hT8 2
    calc T ^ 16 = (T ^ 8) ^ 2 := by ring
      _ ≤ ((q : ℝ) ^ 11 * S₃) ^ 2 := h1
      _ = (q : ℝ) ^ 22 * S₃ ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 22 * ((q : ℝ) ^ 4 * S₄) := mul_le_mul_of_nonneg_left hStep4 (by positivity)
      _ = (q : ℝ) ^ 26 * S₄ := by ring
  rw [hS₄] at hT16
  calc T ^ 16 ≤ (q : ℝ) ^ 26 * ((q : ℝ) * U4) := hT16
    _ = (q : ℝ) ^ 27 * U4 := by ring

lemma zmod_nat_ne_zero {q : ℕ} [Fact q.Prime] {m : ℕ} (hm0 : 0 < m) (hmq : m < q) :
    (m : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hmq, ZMod.val_zero] at hval
  omega

/-- Generalized von Neumann `U^4` non-uniformity of 5-AP-free subsets of `ZMod q` (`q ≥ 7` prime). -/
lemma u4_gen_von_neumann_5ap_free (q : ℕ) [Fact q.Prime] (hq7 : 7 ≤ q) (E : Finset (ZMod q))
    (hfree : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) :
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (q : ℝ) →
    (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  intro α f hthresh
  let ind : ZMod q → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  have hind : ∀ x, |ind x| ≤ 1 := fun x => by
    dsimp only [ind]; by_cases hx : x ∈ E <;> simp [hx]
  have hcard_le : (E.card : ℝ) ≤ (q : ℝ) := by
    have hle : E.card ≤ Fintype.card (ZMod q) := Finset.card_le_univ E
    rw [ZMod.card] at hle; exact_mod_cast hle
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα1 : α ≤ 1 := (div_le_one hqpos).mpr hcard_le
  have hsum_f : ∑ x : ZMod q, f x = 0 := by
    dsimp only [f, α]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have h1 : (∑ x : ZMod q, if x ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) := by
      simp [Finset.sum_ite_mem]
    rw [h1]
    field_simp [hqpos.ne']
    ring
  have hap5 : (∑ x : ZMod q, ∑ d : ZMod q,
      ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d)) = (E.card : ℝ) := by
    have hinner : ∀ x : ZMod q,
        (∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d)) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod q)]
      · dsimp only [ind]; by_cases hx : x ∈ E <;> simp [hx]
      · intro d _ hd
        dsimp only [ind]
        by_cases h0 : x ∈ E
        · by_cases h1 : x + d ∈ E
          · by_cases h2 : x + 2 * d ∈ E
            · by_cases h3 : x + 3 * d ∈ E
              · by_cases h4 : x + 4 * d ∈ E
                · exfalso
                  refine hfree ⟨x, d, hd, fun i hi => ?_⟩
                  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
                  · simpa using h0
                  · simpa using h1
                  · simpa [show ((2 : ℕ) : ZMod q) = 2 by norm_num] using h2
                  · simpa [show ((3 : ℕ) : ZMod q) = 3 by norm_num] using h3
                  · simpa [show ((4 : ℕ) : ZMod q) = 4 by norm_num] using h4
                · simp [h4]
              · simp [h3]
            · simp [h2]
          · simp [h1]
        · simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    dsimp only [ind]
    simp [Finset.sum_ite_mem]
  let A0 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q,
    ind (x + 1 * d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) * f (x + 0 * d)
  let A1 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q,
    (1 : ℝ) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d) * f (x + 1 * d)
  let A2 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q,
    (1 : ℝ) * (1 : ℝ) * ind (x + 3 * d) * ind (x + 4 * d) * f (x + 2 * d)
  let A3 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q,
    (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * ind (x + 4 * d) * f (x + 3 * d)
  have htele : (E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2 = A0 + α * A1 + α ^ 2 * A2 + α ^ 3 * A3 := by
    have hconst : α ^ 5 * (q : ℝ) ^ 2 = ∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 5 := by
      simp [ZMod.card]; ring
    have hlast : ∑ x : ZMod q, ∑ d : ZMod q, α ^ 4 * f (x + 4 * d) = 0 := by
      rw [Finset.sum_comm]
      have hin : ∀ d : ZMod q, ∑ x : ZMod q, α ^ 4 * f (x + 4 * d) = 0 := fun d => by
        rw [← Finset.mul_sum]
        have hs : ∑ x : ZMod q, f (x + 4 * d) = ∑ x : ZMod q, f x :=
          Equiv.sum_comp (Equiv.addRight (4 * d)) f
        rw [hs, hsum_f, mul_zero]
      simp [hin]
    rw [← hap5, hconst]
    have hcomb : (∑ x : ZMod q, ∑ d : ZMod q,
          ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) * ind (x + 4 * d)) -
        (∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 5) =
      A0 + α * A1 + α ^ 2 * A2 + α ^ 3 * A3 + ∑ x : ZMod q, ∑ d : ZMod q, α ^ 4 * f (x + 4 * d) := by
      dsimp only [A0, A1, A2, A3]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      have h0 : ind x = α + f x := by dsimp [ind, f]; ring
      have h1 : ind (x + d) = α + f (x + d) := by dsimp [ind, f]; ring
      have h2 : ind (x + 2 * d) = α + f (x + 2 * d) := by dsimp [ind, f]; ring
      have h3 : ind (x + 3 * d) = α + f (x + 3 * d) := by dsimp [ind, f]; ring
      have h4 : ind (x + 4 * d) = α + f (x + 4 * d) := by dsimp [ind, f]; ring
      simp only [zero_mul, one_mul, add_zero]
      rw [h0, h1, h2, h3, h4]
      ring
    rw [hcomb, hlast, add_zero]
  let U4 : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
    (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
    (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
    ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
    (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))
  have h1ne : (1 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (m := 1) (by omega) (by omega)
  have h2ne : (2 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (m := 2) (by omega) (by omega)
  have h3ne : (3 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (m := 3) (by omega) (by omega)
  have h4ne : (4 : ZMod q) ≠ 0 := by simpa using zmod_nat_ne_zero (q := q) (m := 4) (by omega) (by omega)
  have hA0 : A0 ^ 16 ≤ (q : ℝ) ^ 27 * U4 :=
    gvN_5 q 1 2 3 4 0
      (by simp [h1ne]) (by simp [h2ne]) (by simp [h3ne]) (by simp [h4ne])
      ind ind ind ind f hind hind hind hind
  have hA1 : A1 ^ 16 ≤ (q : ℝ) ^ 27 * U4 :=
    gvN_5 q 0 2 3 4 1
      (by simp [h1ne])
      (by rw [show (1 : ZMod q) - 2 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (1 : ZMod q) - 3 = -(2 : ZMod q) by ring]; exact neg_ne_zero.mpr h2ne)
      (by rw [show (1 : ZMod q) - 4 = -(3 : ZMod q) by ring]; exact neg_ne_zero.mpr h3ne)
      (fun _ => 1) ind ind ind f (fun _ => by norm_num) hind hind hind
  have hA2 : A2 ^ 16 ≤ (q : ℝ) ^ 27 * U4 :=
    gvN_5 q 0 1 3 4 2
      (by simp [h2ne])
      (by rw [show (2 : ZMod q) - 1 = (1 : ZMod q) by ring]; exact h1ne)
      (by rw [show (2 : ZMod q) - 3 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (2 : ZMod q) - 4 = -(2 : ZMod q) by ring]; exact neg_ne_zero.mpr h2ne)
      (fun _ => 1) (fun _ => 1) ind ind f (fun _ => by norm_num) (fun _ => by norm_num) hind hind
  have hA3 : A3 ^ 16 ≤ (q : ℝ) ^ 27 * U4 :=
    gvN_5 q 0 1 2 4 3
      (by simp [h3ne])
      (by rw [show (3 : ZMod q) - 1 = (2 : ZMod q) by ring]; exact h2ne)
      (by rw [show (3 : ZMod q) - 2 = (1 : ZMod q) by ring]; exact h1ne)
      (by rw [show (3 : ZMod q) - 4 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) ind f
      (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) hind
  have hdiff : α ^ 5 * (q : ℝ) ^ 2 / 2 ≤ |A0| + |A1| + |A2| + |A3| := by
    have hE_eq : (E.card : ℝ) = α * (q : ℝ) := by dsimp [α]; field_simp [hqpos.ne']
    have hhalf : α * (q : ℝ) ≤ α ^ 5 * (q : ℝ) ^ 2 / 2 := by
      have hm : 2 * (α * (q : ℝ)) ≤ (α ^ 4 * (q : ℝ)) * (α * (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hthresh (mul_nonneg hα0 hqpos.le)
      linarith
    have hle1 : α ^ 5 * (q : ℝ) ^ 2 / 2 ≤ -((E.card : ℝ) - α ^ 5 * (q : ℝ) ^ 2) := by
      rw [hE_eq]; linarith
    have hle2 : -(A0 + α * A1 + α ^ 2 * A2 + α ^ 3 * A3) ≤ |A0| + |A1| + |A2| + |A3| := by
      have ha0 : -A0 ≤ |A0| := neg_le_abs A0
      have ha1 : -(α * A1) ≤ |A1| := by
        calc -(α * A1) = α * (-A1) := by ring
          _ ≤ α * |A1| := mul_le_mul_of_nonneg_left (neg_le_abs A1) hα0
          _ ≤ 1 * |A1| := mul_le_mul_of_nonneg_right hα1 (abs_nonneg _)
          _ = |A1| := one_mul _
      have ha2 : -(α ^ 2 * A2) ≤ |A2| := by
        have hα2 : α ^ 2 ≤ 1 := by nlinarith
        calc -(α ^ 2 * A2) = α ^ 2 * (-A2) := by ring
          _ ≤ α ^ 2 * |A2| := mul_le_mul_of_nonneg_left (neg_le_abs A2) (sq_nonneg _)
          _ ≤ 1 * |A2| := mul_le_mul_of_nonneg_right hα2 (abs_nonneg _)
          _ = |A2| := one_mul _
      have ha3 : -(α ^ 3 * A3) ≤ |A3| := by
        have hα3 : α ^ 3 ≤ 1 := by
          calc α ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hα0 hα1 3
            _ = 1 := one_pow 3
        calc -(α ^ 3 * A3) = α ^ 3 * (-A3) := by ring
          _ ≤ α ^ 3 * |A3| := mul_le_mul_of_nonneg_left (neg_le_abs A3) (pow_nonneg hα0 3)
          _ ≤ 1 * |A3| := mul_le_mul_of_nonneg_right hα3 (abs_nonneg _)
          _ = |A3| := one_mul _
      linarith
    linarith [htele, hle1, hle2]
  let M : ℝ := max (max |A0| |A1|) (max |A2| |A3|)
  have hsum_le : |A0| + |A1| + |A2| + |A3| ≤ 4 * M := by
    have m0 : |A0| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have m1 : |A1| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have m2 : |A2| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have m3 : |A3| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hM16 : M ^ 16 ≤ (q : ℝ) ^ 27 * U4 := by
    have hpow : ∀ x : ℝ, |x| ^ 16 = x ^ 16 := fun x => by
      rw [show |x| ^ 16 = (|x| ^ 2) ^ 8 by ring, sq_abs]; ring
    have hL : (max |A0| |A1|) ^ 16 ≤ (q : ℝ) ^ 27 * U4 := by
      rcases le_total |A0| |A1| with h | h
      · rw [max_eq_right h, hpow]; exact hA1
      · rw [max_eq_left h, hpow]; exact hA0
    have hR : (max |A2| |A3|) ^ 16 ≤ (q : ℝ) ^ 27 * U4 := by
      rcases le_total |A2| |A3| with h | h
      · rw [max_eq_right h, hpow]; exact hA3
      · rw [max_eq_left h, hpow]; exact hA2
    dsimp only [M]
    rcases le_total (max |A0| |A1|) (max |A2| |A3|) with h | h
    · rw [max_eq_right h]; exact hR
    · rw [max_eq_left h]; exact hL
  have h16 : (α ^ 5 * (q : ℝ) ^ 2 / 10) ^ 16 ≤ M ^ 16 := by
    have hnn : 0 ≤ α ^ 5 * (q : ℝ) ^ 2 := mul_nonneg (pow_nonneg hα0 5) (sq_nonneg _)
    have hle : α ^ 5 * (q : ℝ) ^ 2 / 10 ≤ M := by linarith [hdiff, hsum_le]
    exact pow_le_pow_left₀ (by linarith) hle 16
  have hmul : (q : ℝ) ^ 27 * ((q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16) ≤ (q : ℝ) ^ 27 * U4 := by
    calc (q : ℝ) ^ 27 * ((q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16)
        = (α ^ 5 * (q : ℝ) ^ 2 / 10) ^ 16 := by ring
      _ ≤ M ^ 16 := h16
      _ ≤ (q : ℝ) ^ 27 * U4 := hM16
  exact le_of_mul_le_mul_left hmul (pow_pos hqpos 27)

end GenVN5


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R1.H1 := by
  intro q _ hq7 E hfree
  exact GenVN5.u4_gen_von_neumann_5ap_free q hq7 E hfree
