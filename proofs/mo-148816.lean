import OMAStatements.S_mo_148816
import Mathlib

open OMA.S_mo_148816 in
theorem OMA.solution : type_of% @OMA.S_mo_148816.main := by
  constructor
  · intro p _ μ hμ0 hμ1 n hn
    set ν : ZMod p → ℝ := fun x => μ x - unif p x with hν
    have hu : ∀ x, unif p x = 1 / p := fun x => rfl
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have hre : ∀ (g : ZMod p → ℝ) x, ∑ y, g (x - y) = ∑ y, g y := fun g x =>
      Fintype.sum_equiv (Equiv.subLeft x) (fun y => g (x - y)) g (fun y => rfl)
    have hre' : ∀ (g : ZMod p → ℝ) y, ∑ x, g (x - y) = ∑ x, g x := fun g y =>
      Fintype.sum_equiv (Equiv.subRight y) (fun x => g (x - y)) g (fun x => rfl)
    have hsum : ∀ n, ∑ x, lawSum μ n x = 1 := by
      intro n
      induction n with
      | zero => simp [lawSum]
      | succ n ih =>
        show ∑ x, conv (lawSum μ n) μ x = 1
        simp only [conv]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hre' μ, hμ1, mul_one, ih]
    have hconv1 : ∀ x, lawSum μ 1 x = μ x := by
      intro x
      show ∑ y, (Pi.single 0 1 : ZMod p → ℝ) y * μ (x - y) = μ x
      simp [Pi.single_apply]
    have hkey : ∀ L : ZMod p → ℝ, ∑ x, L x = 1 → ∀ x,
        conv L μ x - unif p x = conv (fun y => L y - unif p y) ν x := by
      intro L hL x
      simp only [conv, hν, hu]
      rw [show ∑ y, (L y - 1 / (p:ℝ)) * (μ (x - y) - 1 / p) = ∑ y, L y * μ (x - y) -
          (1 / p) * ∑ y, L y - (1 / p) * ∑ y, μ (x - y) + ∑ _y : ZMod p, (1 / (p:ℝ)) * (1 / p) by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring]
      rw [hre μ x, hL, hμ1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
      ring
    have hl1 : ∀ f g : ZMod p → ℝ, ∑ x, |conv f g x| ≤ (∑ x, |f x|) * ∑ x, |g x| := by
      intro f g
      calc ∑ x, |conv f g x| ≤ ∑ x, ∑ y, |f y| * |g (x - y)| :=
            Finset.sum_le_sum fun x _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
        _ = ∑ y, |f y| * ∑ x, |g (x - y)| := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
        _ = (∑ y, |f y|) * ∑ x, |g x| := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hre' (fun x => |g x|) y]
    have hind : ∀ n, 1 ≤ n → ∑ x, |lawSum μ n x - unif p x| ≤ (∑ x, |ν x|) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp only [zero_add, pow_one, hconv1, hν, le_refl]
        · calc ∑ x, |lawSum μ (n + 1) x - unif p x|
              = ∑ x, |conv (fun y => lawSum μ n y - unif p y) ν x| := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← hkey _ (hsum n) x]; rfl
            _ ≤ (∑ x, |lawSum μ n x - unif p x|) * ∑ x, |ν x| := hl1 _ _
            _ ≤ (∑ x, |ν x|) ^ n * ∑ x, |ν x| :=
                mul_le_mul_of_nonneg_right (ih hpos) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            _ = _ := (pow_succ _ _).symm
    have := hind n hn
    simp only [tv]
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right this zero_le_two
  · intro δ h0 h1
    have hs : ∀ f : ZMod 2 → ℝ, ∑ x, f x = f 0 + f 1 := fun f => Fin.sum_univ_two f
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hu : ∀ x, unif 2 x = 1 / 2 := fun x => by simp [unif]
    set μ : ZMod 2 → ℝ := fun x => if x = 0 then 1 / 2 + δ else 1 / 2 - δ with hμ
    have hL : ∀ n x, lawSum μ n x = 1 / 2 + (if x = 0 then 1 else -1) * (2 * δ) ^ n / 2 := by
      intro n
      induction n with
      | zero =>
        intro x
        have : x = 0 ∨ x = 1 := by revert x; decide
        rcases this with rfl | rfl <;> simp [lawSum, h10] <;> norm_num
      | succ n ih =>
        intro x
        show ∑ y, lawSum μ n y * μ (x - y) = _
        rw [hs, ih, ih]
        have : x = 0 ∨ x = 1 := by revert x; decide
        rcases this with rfl | rfl
        · simp only [hμ, show (0 : ZMod 2) - 1 = 1 by decide, sub_zero, if_pos rfl, if_neg h10, ↓reduceIte, if_true]
          ring
        · simp only [hμ, show (1 : ZMod 2) - 1 = 0 by decide, sub_zero, if_pos rfl, if_neg h10, ↓reduceIte, if_true]
          ring
    refine ⟨μ, fun x => ?_, ?_, ?_, fun n => ?_⟩
    · simp only [hμ]; split_ifs <;> linarith
    · rw [hs]; simp only [hμ, if_pos rfl, if_neg h10, ↓reduceIte, if_true]; ring
    · simp only [tv, hs, hu, hμ, if_pos rfl, if_neg h10, ↓reduceIte, if_true]
      rw [show (1 / 2 + δ - 1 / 2 : ℝ) = δ by ring, show (1 / 2 - δ - 1 / 2 : ℝ) = -δ by ring,
        abs_neg, abs_of_nonneg h0]
      ring
    · simp only [tv, hs, hu, hL, if_pos rfl, if_neg h10, ↓reduceIte, if_true]
      have ha : 0 ≤ (2 * δ) ^ n := pow_nonneg (by linarith) n
      rw [show (1 / 2 + 1 * (2 * δ) ^ n / 2 - 1 / 2 : ℝ) = (2 * δ) ^ n / 2 by ring,
        show (1 / 2 + -1 * (2 * δ) ^ n / 2 - 1 / 2 : ℝ) = -((2 * δ) ^ n / 2) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      ring
