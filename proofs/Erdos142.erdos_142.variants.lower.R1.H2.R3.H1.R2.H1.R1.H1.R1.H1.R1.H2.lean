import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

namespace GenVN

open Finset Real

/-- Eight-fold correlation sum. -/
private def U8 (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ) : ℝ :=
  ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

/-- Excess of a set over the expected count. -/
private def dev (q : ℕ) (E : Finset (ZMod q)) (α : ℝ) : ℝ :=
  (E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2

/-- One-step Cauchy-Schwarz elimination of a bounded factor `g i x` from a linear-form sum on `ZMod q`. -/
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

/-- Generalized von Neumann `U^3` inequality for 4-term linear patterns on `ZMod q` (`q` prime). -/
lemma gvN_4 (q : ℕ) [Fact q.Prime] (u₀ u₁ u₂ u₃ : ZMod q)
    (h0 : u₃ - u₀ ≠ 0) (h1 : u₃ - u₁ ≠ 0) (h2 : u₃ - u₂ ≠ 0)
    (g₀ g₁ g₂ f : ZMod q → ℝ)
    (hg₀ : ∀ x, |g₀ x| ≤ 1) (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1) :
    (∑ x : ZMod q, ∑ d : ZMod q,
        g₀ (x + u₀ * d) * g₁ (x + u₁ * d) * g₂ (x + u₂ * d) * f (x + u₃ * d)) ^ 8 ≤
      (q : ℝ) ^ 12 *
        U8 q f := by
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  let T : ℝ := ∑ x : ZMod q, ∑ d : ZMod q,
    g₀ (x + u₀ * d) * g₁ (x + u₁ * d) * g₂ (x + u₂ * d) * f (x + u₃ * d)
  -- Step 1: Shift x ↦ x - u₀ * d and eliminate g₀
  let G₁ (h₁ x : ZMod q) : ℝ := g₁ x * g₁ (x + (u₁ - u₀) * h₁)
  let G₂ (h₁ x : ZMod q) : ℝ := g₂ x * g₂ (x + (u₂ - u₀) * h₁)
  let F₁ (h₁ x : ZMod q) : ℝ := f x * f (x + (u₃ - u₀) * h₁)
  let S₁ : ℝ := ∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    G₁ h₁ (x + (u₁ - u₀) * d) * G₂ h₁ (x + (u₂ - u₀) * d) * F₁ h₁ (x + (u₃ - u₀) * d)
  have hStep1 : T ^ 2 ≤ (q : ℝ) * S₁ := by
    have hT : T = ∑ _i : Unit, ∑ x : ZMod q, ∑ d : ZMod q,
        g₀ x * (g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) * f (x + (u₃ - u₀) * d)) := by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      dsimp only [T]
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q,
          g₀ x * (g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) * f (x + (u₃ - u₀) * d))
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight (u₀ * d))
          (fun x => g₀ (x + u₀ * d) * g₁ (x + u₁ * d) * g₂ (x + u₂ * d) * f (x + u₃ * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        have a0 : (Equiv.subRight (u₀ * d)) x + u₀ * d = x := by change x - u₀ * d + u₀ * d = x; ring
        have a1 : (Equiv.subRight (u₀ * d)) x + u₁ * d = x + (u₁ - u₀) * d := by change x - u₀ * d + u₁ * d = _; ring
        have a2 : (Equiv.subRight (u₀ * d)) x + u₂ * d = x + (u₂ - u₀) * d := by change x - u₀ * d + u₂ * d = _; ring
        have a3 : (Equiv.subRight (u₀ * d)) x + u₃ * d = x + (u₃ - u₀) * d := by change x - u₀ * d + u₃ * d = _; ring
        rw [a0, a1, a2, a3]
        ring
      · exact Finset.sum_comm
    have hel := elim_one_factor (ι := Unit) (fun _ x => g₀ x)
      (fun _ x d => g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) * f (x + (u₃ - u₀) * d))
      (fun _ x => hg₀ x)
    rw [← hT] at hel
    simp only [Fintype.card_unit, Nat.cast_one, one_mul, Finset.univ_unique, Finset.sum_singleton] at hel
    have hEq : (∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          (g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) * f (x + (u₃ - u₀) * d)) *
          (g₁ (x + (u₁ - u₀) * (d + h₁)) * g₂ (x + (u₂ - u₀) * (d + h₁)) * f (x + (u₃ - u₀) * (d + h₁)))) = S₁ := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [G₁, G₂, F₁]
      have b1 : x + (u₁ - u₀) * (d + h₁) = x + (u₁ - u₀) * d + (u₁ - u₀) * h₁ := by ring
      have b2 : x + (u₂ - u₀) * (d + h₁) = x + (u₂ - u₀) * d + (u₂ - u₀) * h₁ := by ring
      have b3 : x + (u₃ - u₀) * (d + h₁) = x + (u₃ - u₀) * d + (u₃ - u₀) * h₁ := by ring
      rw [b1, b2, b3]
      ring
    rwa [hEq] at hel
  -- Step 2: Shift x ↦ x - (u₁ - u₀) * d and eliminate G₁
  let G₂' (h₁ h₂ x : ZMod q) : ℝ := G₂ h₁ x * G₂ h₁ (x + (u₂ - u₁) * h₂)
  let F₂ (h₁ h₂ x : ZMod q) : ℝ := F₁ h₁ x * F₁ h₁ (x + (u₃ - u₁) * h₂)
  let S₂ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    G₂' h₁ h₂ (x + (u₂ - u₁) * d) * F₂ h₁ h₂ (x + (u₃ - u₁) * d)
  have hStep2 : S₁ ^ 2 ≤ (q : ℝ) ^ 2 * S₂ := by
    have hS₁ : S₁ = ∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
        G₁ h₁ x * (G₂ h₁ (x + (u₂ - u₁) * d) * F₁ h₁ (x + (u₃ - u₁) * d)) := by
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q,
          G₁ h₁ x * (G₂ h₁ (x + (u₂ - u₁) * d) * F₁ h₁ (x + (u₃ - u₁) * d))
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight ((u₁ - u₀) * d))
          (fun x => G₁ h₁ (x + (u₁ - u₀) * d) * G₂ h₁ (x + (u₂ - u₀) * d) * F₁ h₁ (x + (u₃ - u₀) * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        have a1 : (Equiv.subRight ((u₁ - u₀) * d)) x + (u₁ - u₀) * d = x := by change x - _ + _ = x; ring
        have a2 : (Equiv.subRight ((u₁ - u₀) * d)) x + (u₂ - u₀) * d = x + (u₂ - u₁) * d := by change x - _ + _ = _; ring
        have a3 : (Equiv.subRight ((u₁ - u₀) * d)) x + (u₃ - u₀) * d = x + (u₃ - u₁) * d := by change x - _ + _ = _; ring
        rw [a1, a2, a3]
        ring
      · exact Finset.sum_comm
    have hel := elim_one_factor (ι := ZMod q) G₁
      (fun h₁ x d => G₂ h₁ (x + (u₂ - u₁) * d) * F₁ h₁ (x + (u₃ - u₁) * d))
      (fun h₁ x => abs_mul_le_one (hg₁ x) (hg₁ _))
    rw [← hS₁] at hel
    rw [ZMod.card, ← sq] at hel
    have hEq : (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          (G₂ h₁ (x + (u₂ - u₁) * d) * F₁ h₁ (x + (u₃ - u₁) * d)) *
          (G₂ h₁ (x + (u₂ - u₁) * (d + h₂)) * F₁ h₁ (x + (u₃ - u₁) * (d + h₂)))) = S₂ := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [G₂', F₂]
      have b2 : x + (u₂ - u₁) * (d + h₂) = x + (u₂ - u₁) * d + (u₂ - u₁) * h₂ := by ring
      have b3 : x + (u₃ - u₁) * (d + h₂) = x + (u₃ - u₁) * d + (u₃ - u₁) * h₂ := by ring
      rw [b2, b3]
      ring
    rwa [hEq] at hel
  -- Step 3: Shift x ↦ x - (u₂ - u₁) * d and eliminate G₂'
  let F₃ (h₁ h₂ h₃ x : ZMod q) : ℝ := F₂ h₁ h₂ x * F₂ h₁ h₂ (x + (u₃ - u₂) * h₃)
  let S₃ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    F₃ h₁ h₂ h₃ (x + (u₃ - u₂) * d)
  have hStep3 : S₂ ^ 2 ≤ (q : ℝ) ^ 3 * S₃ := by
    have hS₂ : S₂ = ∑ p : ZMod q × ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
        G₂' p.1 p.2 x * F₂ p.1 p.2 (x + (u₃ - u₂) * d) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q, G₂' h₁ h₂ x * F₂ h₁ h₂ (x + (u₃ - u₂) * d)
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight ((u₂ - u₁) * d))
          (fun x => G₂' h₁ h₂ (x + (u₂ - u₁) * d) * F₂ h₁ h₂ (x + (u₃ - u₁) * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        have a2 : (Equiv.subRight ((u₂ - u₁) * d)) x + (u₂ - u₁) * d = x := by change x - _ + _ = x; ring
        have a3 : (Equiv.subRight ((u₂ - u₁) * d)) x + (u₃ - u₁) * d = x + (u₃ - u₂) * d := by change x - _ + _ = _; ring
        rw [a2, a3]
      · exact Finset.sum_comm
    have hel := elim_one_factor (ι := ZMod q × ZMod q) (fun p x => G₂' p.1 p.2 x)
      (fun p x d => F₂ p.1 p.2 (x + (u₃ - u₂) * d))
      (fun p x => abs_mul_le_one (abs_mul_le_one (hg₂ _) (hg₂ _)) (abs_mul_le_one (hg₂ _) (hg₂ _)))
    rw [← hS₂] at hel
    have hcard : (Fintype.card (ZMod q × ZMod q) : ℝ) * (q : ℝ) = (q : ℝ) ^ 3 := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]; ring
    rw [hcard, Fintype.sum_prod_type] at hel
    have hEq : (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          F₂ h₁ h₂ (x + (u₃ - u₂) * d) * F₂ h₁ h₂ (x + (u₃ - u₂) * (d + h₃))) = S₃ := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [F₃]
      have b3 : x + (u₃ - u₂) * (d + h₃) = x + (u₃ - u₂) * d + (u₃ - u₂) * h₃ := by ring
      rw [b3]
    rwa [hEq] at hel
  -- Step 4: Evaluate S₃ = q * U^3(f) by reindexing x and scaling h₁, h₂, h₃ by units
  have hS₃ : S₃ = (q : ℝ) * U8 q f := by
    have hd_drop : S₃ = (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q,
        F₃ h₁ h₂ h₃ x := by
      dsimp only [S₃]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₃ _ => ?_
      rw [Finset.sum_comm]
      have hconst : ∀ d : ZMod q, ∑ x : ZMod q, F₃ h₁ h₂ h₃ (x + (u₃ - u₂) * d) =
          ∑ x : ZMod q, F₃ h₁ h₂ h₃ x := fun d =>
        Equiv.sum_comp (Equiv.addRight ((u₃ - u₂) * d)) (fun x => F₃ h₁ h₂ h₃ x)
      simp_rw [hconst]
      simp [ZMod.card]
    rw [hd_drop]
    congr 1
    let e0 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₃ - u₀) h0
    let e1 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₃ - u₁) h1
    let e2 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₃ - u₂) h2
    have hre : (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q, F₃ h₁ h₂ h₃ x) =
        ∑ k₁ : ZMod q, ∑ k₂ : ZMod q, ∑ k₃ : ZMod q, ∑ x : ZMod q,
          f x * f (x + k₁) * f (x + k₂) * f (x + k₁ + k₂) *
          f (x + k₃) * f (x + k₁ + k₃) * f (x + k₂ + k₃) * f (x + k₁ + k₂ + k₃) := by
      symm
      rw [← Equiv.sum_comp e0]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [← Equiv.sum_comp e1]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [← Equiv.sum_comp e2]
      refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ => ?_
      simp only [F₃, F₂, F₁, e0, e1, e2, Equiv.mulLeft₀_apply]
      have s1 : x + (u₃ - u₁) * h₂ + (u₃ - u₀) * h₁ = x + (u₃ - u₀) * h₁ + (u₃ - u₁) * h₂ := by ring
      have s2 : x + (u₃ - u₂) * h₃ + (u₃ - u₀) * h₁ = x + (u₃ - u₀) * h₁ + (u₃ - u₂) * h₃ := by ring
      have s3 : x + (u₃ - u₂) * h₃ + (u₃ - u₁) * h₂ = x + (u₃ - u₁) * h₂ + (u₃ - u₂) * h₃ := by ring
      have s4 : x + (u₃ - u₂) * h₃ + (u₃ - u₁) * h₂ + (u₃ - u₀) * h₁ =
          x + (u₃ - u₀) * h₁ + (u₃ - u₁) * h₂ + (u₃ - u₂) * h₃ := by ring
      rw [s4, s3, s2, s1]
      ring
    rw [hre]
    -- Move x to outermost sum
    trans ∑ x : ZMod q, ∑ k₁ : ZMod q, ∑ k₂ : ZMod q, ∑ k₃ : ZMod q,
        f x * f (x + k₁) * f (x + k₂) * f (x + k₁ + k₂) *
        f (x + k₃) * f (x + k₁ + k₃) * f (x + k₂ + k₃) * f (x + k₁ + k₂ + k₃)
    · symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [Finset.sum_comm]
    · rfl
  -- Combine Steps 1, 2, 3, 4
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
  rw [hS₃] at hT8
  calc T ^ 8 ≤ (q : ℝ) ^ 11 * ((q : ℝ) * U8 q f) := hT8
    _ = (q : ℝ) ^ 12 * U8 q f := by ring

lemma zmod_nat_ne_zero {q : ℕ} [Fact q.Prime] {m : ℕ} (hm0 : 0 < m) (hmq : m < q) :
    (m : ZMod q) ≠ 0 := by
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hmq, ZMod.val_zero] at hval
  omega

/-- Unconditional Generalized von Neumann `U^3` 4-AP counting bound on `ZMod q` (`q ≥ 5` prime). -/
lemma u3_gen_von_neumann_poly (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (E : Finset (ZMod q))
    (hfree : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) :
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (dev q E α) ^ 8 ≤
      (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 *
        U8 q f := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  intro α f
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
  have hap4 : (∑ x : ZMod q, ∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) =
      (E.card : ℝ) := by
    have hinner : ∀ x : ZMod q,
        (∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod q)]
      · dsimp only [ind]; by_cases hx : x ∈ E <;> simp [hx]
      · intro d _ hd
        dsimp only [ind]
        by_cases h0 : x ∈ E
        · by_cases h1 : x + d ∈ E
          · by_cases h2 : x + 2 * d ∈ E
            · by_cases h3 : x + 3 * d ∈ E
              · exfalso
                refine hfree ⟨x, d, hd, fun i hi => ?_⟩
                rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
                · simpa using h0
                · simpa using h1
                · simpa [show ((2 : ℕ) : ZMod q) = 2 by norm_num] using h2
                · simpa [show ((3 : ℕ) : ZMod q) = 3 by norm_num] using h3
              · simp [h3]
            · simp [h2]
          · simp [h1]
        · simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    dsimp only [ind]
    simp [Finset.sum_ite_mem]
  let A0 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q, ind (x + 1 * d) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 0 * d)
  let A1 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q, (1 : ℝ) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 1 * d)
  let A2 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q, (1 : ℝ) * (1 : ℝ) * ind (x + 3 * d) * f (x + 2 * d)
  have htele : dev q E α = A0 + α * A1 + α ^ 2 * A2 := by
    dsimp only [dev]
    have hconst : α ^ 4 * (q : ℝ) ^ 2 = ∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 4 := by
      simp [ZMod.card]; ring
    have hlast : ∑ x : ZMod q, ∑ d : ZMod q, α ^ 3 * f (x + 3 * d) = 0 := by
      rw [Finset.sum_comm]
      have hin : ∀ d : ZMod q, ∑ x : ZMod q, α ^ 3 * f (x + 3 * d) = 0 := fun d => by
        rw [← Finset.mul_sum]
        have hs : ∑ x : ZMod q, f (x + 3 * d) = ∑ x : ZMod q, f x :=
          Equiv.sum_comp (Equiv.addRight (3 * d)) f
        rw [hs, hsum_f, mul_zero]
      simp [hin]
    rw [← hap4, hconst]
    have hcomb : (∑ x : ZMod q, ∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
        (∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 4) =
      A0 + α * A1 + α ^ 2 * A2 + ∑ x : ZMod q, ∑ d : ZMod q, α ^ 3 * f (x + 3 * d) := by
      dsimp only [A0, A1, A2]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      have h0 : ind x = α + f x := by dsimp [ind, f]; ring
      have h1 : ind (x + d) = α + f (x + d) := by dsimp [ind, f]; ring
      have h2 : ind (x + 2 * d) = α + f (x + 2 * d) := by dsimp [ind, f]; ring
      have h3 : ind (x + 3 * d) = α + f (x + 3 * d) := by dsimp [ind, f]; ring
      simp only [zero_mul, one_mul, add_zero]
      rw [h0, h1, h2, h3]
      ring
    rw [hcomb, hlast, add_zero]
  let U3 : ℝ := U8 q f
  have h1ne : (1 : ZMod q) ≠ 0 := by
    have h := zmod_nat_ne_zero (q := q) (m := 1) (by omega) (by omega)
    simpa using h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    have h := zmod_nat_ne_zero (q := q) (m := 2) (by omega) (by omega)
    simpa using h
  have h3ne : (3 : ZMod q) ≠ 0 := by
    have h := zmod_nat_ne_zero (q := q) (m := 3) (by omega) (by omega)
    simpa using h
  have hA0 : A0 ^ 8 ≤ (q : ℝ) ^ 12 * U3 :=
    gvN_4 q 1 2 3 0
      (by simp [h1ne]) (by simp [h2ne]) (by simp [h3ne])
      ind ind ind f hind hind hind
  have hA1 : A1 ^ 8 ≤ (q : ℝ) ^ 12 * U3 :=
    gvN_4 q 0 2 3 1
      (by simp [h1ne])
      (by rw [show (1 : ZMod q) - 2 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (1 : ZMod q) - 3 = -(2 : ZMod q) by ring]; exact neg_ne_zero.mpr h2ne)
      (fun _ => 1) ind ind f (fun _ => by norm_num) hind hind
  have hA2 : A2 ^ 8 ≤ (q : ℝ) ^ 12 * U3 :=
    gvN_4 q 0 1 3 2
      (by simp [h2ne])
      (by rw [show (2 : ZMod q) - 1 = (1 : ZMod q) by ring]; exact h1ne)
      (by rw [show (2 : ZMod q) - 3 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (fun _ => 1) (fun _ => 1) ind f (fun _ => by norm_num) (fun _ => by norm_num) hind
  have habs_le : |dev q E α| ≤ |A0| + |A1| + |A2| := by
    rw [htele]
    have h1 : |A0 + α * A1 + α ^ 2 * A2| ≤ |A0 + α * A1| + |α ^ 2 * A2| := abs_add_le _ _
    have h2 : |A0 + α * A1| ≤ |A0| + |α * A1| := abs_add_le _ _
    have ha1 : |α * A1| ≤ |A1| := by
      rw [abs_mul, abs_of_nonneg hα0]
      calc α * |A1| ≤ 1 * |A1| := mul_le_mul_of_nonneg_right hα1 (abs_nonneg _)
        _ = |A1| := one_mul _
    have ha2 : |α ^ 2 * A2| ≤ |A2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
      have hα2 : α ^ 2 ≤ 1 := by nlinarith
      calc α ^ 2 * |A2| ≤ 1 * |A2| := mul_le_mul_of_nonneg_right hα2 (abs_nonneg _)
        _ = |A2| := one_mul _
    linarith
  let M : ℝ := max |A0| (max |A1| |A2|)
  have hsum_le : |A0| + |A1| + |A2| ≤ 3 * M := by
    have m0 : |A0| ≤ M := le_max_left _ _
    have m1 : |A1| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have m2 : |A2| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hM8 : M ^ 8 ≤ (q : ℝ) ^ 12 * U3 := by
    have hpow : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x => by
      rw [show |x| ^ 8 = (|x| ^ 2) ^ 4 by ring, sq_abs]; ring
    rcases le_total |A1| |A2| with h12 | h21
    · have hmax2 : max |A1| |A2| = |A2| := max_eq_right h12
      rcases le_total |A0| |A2| with h02 | h20
      · have hM_eq : M = |A2| := by dsimp [M]; rw [hmax2, max_eq_right h02]
        rw [hM_eq, hpow]; exact hA2
      · have hM_eq : M = |A0| := by dsimp [M]; rw [hmax2, max_eq_left h20]
        rw [hM_eq, hpow]; exact hA0
    · have hmax2 : max |A1| |A2| = |A1| := max_eq_left h21
      rcases le_total |A0| |A1| with h01 | h10
      · have hM_eq : M = |A1| := by dsimp [M]; rw [hmax2, max_eq_right h01]
        rw [hM_eq, hpow]; exact hA1
      · have hM_eq : M = |A0| := by dsimp [M]; rw [hmax2, max_eq_left h10]
        rw [hM_eq, hpow]; exact hA0
  have h8 : (dev q E α) ^ 8 ≤ (3 * M) ^ 8 := by
    have hle : |dev q E α| ≤ 3 * M := le_trans habs_le hsum_le
    have hp := pow_le_pow_left₀ (abs_nonneg _) hle 8
    rwa [show |dev q E α| ^ 8 =
        (|dev q E α| ^ 2) ^ 4 by ring, sq_abs,
      show ((dev q E α) ^ 2) ^ 4 =
        (dev q E α) ^ 8 by ring] at hp
  calc (dev q E α) ^ 8
      ≤ (3 * M) ^ 8 := h8
    _ = (3 : ℝ) ^ 8 * M ^ 8 := by ring
    _ ≤ (3 : ℝ) ^ 8 * ((q : ℝ) ^ 12 * U3) := mul_le_mul_of_nonneg_left hM8 (by positivity)
    _ = (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 * U3 := by ring

/-- Generalized von Neumann `U^3` non-uniformity of 4-AP-free subsets of `ZMod q` (`q ≥ 5` prime). -/
lemma u3_gen_von_neumann_4ap_free (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (E : Finset (ZMod q))
    (hfree : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) :
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (q : ℝ) →
    (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      U8 q f := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  intro α f hthresh
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hpoly := u3_gen_von_neumann_poly q hq5 E hfree
  have hE_eq : (E.card : ℝ) = α * (q : ℝ) := by dsimp [α]; field_simp [hqpos.ne']
  have hhalf : α * (q : ℝ) ≤ α ^ 4 * (q : ℝ) ^ 2 / 2 := by
    have hm : 2 * (α * (q : ℝ)) ≤ (α ^ 3 * (q : ℝ)) * (α * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hthresh (mul_nonneg hα0 hqpos.le)
    linarith
  have hdiff : α ^ 4 * (q : ℝ) ^ 2 / 2 ≤ -(dev q E α) := by
    dsimp only [dev]
    rw [hE_eq]; linarith
  have hα4q2 : 0 ≤ α ^ 4 * (q : ℝ) ^ 2 := mul_nonneg (pow_nonneg hα0 4) (sq_nonneg _)
  have h8 : (α ^ 4 * (q : ℝ) ^ 2 / 2) ^ 8 ≤ (dev q E α) ^ 8 := by
    have hp := pow_le_pow_left₀ (by linarith) hdiff 8
    have hneg : (-(dev q E α)) ^ 8 = (dev q E α) ^ 8 := by ring
    rwa [hneg] at hp
  have hmul : (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤
      (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 *
        U8 q f := by
    calc (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8)
        = (3 / 8 : ℝ) ^ 8 * (α ^ 4 * (q : ℝ) ^ 2) ^ 8 := by ring
      _ ≤ (1 / 2 : ℝ) ^ 8 * (α ^ 4 * (q : ℝ) ^ 2) ^ 8 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα4q2 8)
          norm_num
      _ = (α ^ 4 * (q : ℝ) ^ 2 / 2) ^ 8 := by ring
      _ ≤ (dev q E α) ^ 8 := h8
      _ ≤ _ := hpoly
  exact le_of_mul_le_mul_left hmul (mul_pos (by norm_num) (pow_pos hqpos 12))

end GenVN


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro q _ hq5 E hfree
  exact GenVN.u3_gen_von_neumann_4ap_free q hq5 E hfree
