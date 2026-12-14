import OMAStatements.S_mo_204519
import Mathlib

namespace OMA.W246

open OMA.S_mo_204519

lemma sign_add_one (b : ZMod 2) : sign (b + 1) = - sign b := by
  revert b; decide

lemma abs_sign (b : ZMod 2) : |sign b| = 1 := by
  revert b; decide

lemma dot_add {n : ℕ} (x y γ : Fin n → ZMod 2) : dot (x + y) γ = dot x γ + dot y γ := by
  unfold dot; simp [add_mul, Finset.sum_add_distrib]

lemma dot_sub {n : ℕ} (x γ δ : Fin n → ZMod 2) : dot x (γ - δ) = dot x γ - dot x δ := by
  unfold dot; simp [mul_sub, Finset.sum_sub_distrib]

lemma dot_zero {n : ℕ} (x : Fin n → ZMod 2) : dot x 0 = 0 := by
  unfold dot; simp

lemma dot_single {n : ℕ} (i : Fin n) (γ : Fin n → ZMod 2) : dot (Pi.single i 1) γ = γ i := by
  unfold dot; simp [Pi.single_apply]

lemma sum_sign_eq_zero {n : ℕ} (γ : Fin n → ZMod 2) (hγ : γ ≠ 0) :
    ∑ x, sign (dot x γ) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hγ
  have hi1 : γ i = 1 := by
    have : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
    exact this _ hi
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2))
    (fun x => sign (dot x γ))
  simp only [Equiv.coe_addRight, dot_add, dot_single, hi1, sign_add_one, Finset.sum_neg_distrib] at h
  linarith

lemma walsh_eq {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (γ : Fin n → ZMod 2) :
    walsh f γ = ∑ x, sign (dot x γ) -
      2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ) := by
  unfold walsh
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases f x <;> simp <;> ring

lemma aux : ∀ (n : ℕ) (f : (Fin n → ZMod 2) → Bool),
      let s := (Finset.univ.filter fun x => f x = true).card
      walsh f 0 = (2 : ℤ)^n - 2 * s ∧
      (∀ γ ≠ 0, |walsh f γ| ≤ 2 * (s : ℤ)) ∧
      (0 < n → s ≤ n → ∃ γ ≠ 0, |walsh f γ| = 2 * (s : ℤ)) := by
  intro n f
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [walsh_eq]
    simp [dot_zero, sign]
  · intro γ hγ
    rw [walsh_eq, sum_sign_eq_zero γ hγ, zero_sub, abs_neg, abs_mul]
    have : |∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ)| ≤ ((Finset.univ.filter (fun x => f x = true)).card : ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp [abs_sign]
    norm_num
    linarith
  · intro hn hsn
    have key : ∃ γ : Fin n → ZMod 2, γ ≠ 0 ∧ ∃ c : ZMod 2, ∀ x ∈ Finset.univ.filter (fun x => f x = true), dot x γ = c := by
      let F : (Fin n → ZMod 2) → (Finset.univ.filter (fun x => f x = true) → ZMod 2) := fun γ x => dot x.1 γ
      by_cases hinj : Function.Injective F
      · have hc := Fintype.card_le_of_injective F hinj
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe] at hc
        have hle : n ≤ (Finset.univ.filter (fun x => f x = true)).card := (Nat.pow_le_pow_iff_right (by norm_num)).1 hc
        have hcard : Fintype.card (Fin n → ZMod 2) = Fintype.card (Finset.univ.filter (fun x => f x = true) → ZMod 2) := by
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe]
          rw [le_antisymm hsn hle]
        obtain ⟨γ, hγ⟩ := ((Fintype.bijective_iff_injective_and_card F).2 ⟨hinj, hcard⟩).2
          (fun _ => 1)
        refine ⟨γ, ?_, 1, fun x hx => congrFun hγ ⟨x, hx⟩⟩
        rintro rfl
        have hpos : 0 < (Finset.univ.filter (fun x => f x = true)).card := lt_of_lt_of_le hn hle
        obtain ⟨x0, hx0⟩ := Finset.card_pos.1 hpos
        have := congrFun hγ ⟨x0, hx0⟩
        simp [F, dot_zero] at this
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨γ1, γ2, heq, hne⟩ := hinj
        refine ⟨γ1 - γ2, sub_ne_zero.2 hne, 0, fun x hx => ?_⟩
        have := congrFun heq ⟨x, hx⟩
        simp only [F] at this
        rw [dot_sub, this, sub_self]
    obtain ⟨γ, hγ, c, hc⟩ := key
    refine ⟨γ, hγ, ?_⟩
    rw [walsh_eq, sum_sign_eq_zero γ hγ, Finset.sum_congr rfl (fun x hx => by rw [hc x hx]),
      Finset.sum_const, zero_sub, abs_neg, nsmul_eq_mul, abs_mul, abs_mul, abs_sign]
    simp

end OMA.W246

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := OMA.W246.aux
