import OMAStatements.S_mo_449410
import Mathlib

open OMA.S_mo_449410

theorem OMA.solution : type_of% @OMA.S_mo_449410.main := by
  intro n p q hp hq i j k hij hik hjk h
  have ne : ∀ {f : Fin n → ℂ}, Function.Injective f → ∀ {x y : Fin n}, x ≠ y → f x - f y ≠ 0 :=
    fun hf _ _ hxy => sub_ne_zero.mpr (hf.ne hxy)
  set a := p i
  set b := p j
  set c := p k
  set a' := q i
  set b' := q j
  set c' := q k
  have hab := ne hp hij
  have hac := ne hp hik
  have hbc := ne hp hjk
  have hab' := ne hq hij
  have hac' := ne hq hik
  have hbc' := ne hq hjk
  refine ⟨-(a' * (b' - c') * (a - c)) + (a' - c') * b' * (b - c),
    a' * (b' - c') * (a - c) * b - (a' - c') * b' * (b - c) * a,
    -((b' - c') * (a - c)) + (a' - c') * (b - c),
    (b' - c') * (a - c) * b - (a' - c') * (b - c) * a, ?_, ?_⟩
  · have e : (-(a' * (b' - c') * (a - c)) + (a' - c') * b' * (b - c)) *
        ((b' - c') * (a - c) * b - (a' - c') * (b - c) * a) -
        (a' * (b' - c') * (a - c) * b - (a' - c') * b' * (b - c) * a) *
        (-((b' - c') * (a - c)) + (a' - c') * (b - c)) =
        (a - b) * (a - c) * (b - c) * ((a' - b') * (a' - c') * (b' - c')) := by ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hab hac) hbc)
      (mul_ne_zero (mul_ne_zero hab' hac') hbc')
  intro l
  by_cases hli : l = i
  · subst hli
    have e : -((b' - c') * (a - c)) * a + (a' - c') * (b - c) * a +
        ((b' - c') * (a - c) * b - (a' - c') * (b - c) * a) = (b' - c') * (a - c) * (b - a) := by
      ring
    have hd : (b' - c') * (a - c) * (b - a) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hbc' hac) (fun h0 => hab (by linear_combination -h0))
    refine ⟨?_, ?_⟩
    · show (-((b' - c') * (a - c)) + (a' - c') * (b - c)) * a + _ ≠ 0
      rw [add_mul, e]; exact hd
    · show a' = _
      rw [eq_div_iff (by rw [add_mul, e]; exact hd)]
      ring
  by_cases hlj : l = j
  · subst hlj
    have hd : -((a' - c') * (b - c) * (a - b)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hac' hbc) hab)
    have e : (-((b' - c') * (a - c)) + (a' - c') * (b - c)) * b +
        ((b' - c') * (a - c) * b - (a' - c') * (b - c) * a) = -((a' - c') * (b - c) * (a - b)) := by
      ring
    refine ⟨?_, ?_⟩
    · show (-((b' - c') * (a - c)) + (a' - c') * (b - c)) * b + _ ≠ 0
      rw [e]; exact hd
    · show b' = _
      rw [eq_div_iff (by rw [e]; exact hd)]
      ring
  by_cases hlk : l = k
  · subst hlk
    have hd : (b' - a') * (a - c) * (b - c) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (fun h0 => hab' (by linear_combination -h0)) hac) hbc
    have e : (-((b' - c') * (a - c)) + (a' - c') * (b - c)) * c +
        ((b' - c') * (a - c) * b - (a' - c') * (b - c) * a) = (b' - a') * (a - c) * (b - c) := by
      ring
    refine ⟨?_, ?_⟩
    · show (-((b' - c') * (a - c)) + (a' - c') * (b - c)) * c + _ ≠ 0
      rw [e]; exact hd
    · show c' = _
      rw [eq_div_iff (by rw [e]; exact hd)]
      ring
  have H := h l hli hlj hlk
  set z := p l
  set w := q l
  have hza : a - z ≠ 0 := ne hp (Ne.symm hli)
  have hzb : b - z ≠ 0 := ne hp (Ne.symm hlj)
  have hwa : a' - w ≠ 0 := ne hq (Ne.symm hli)
  have hwb : b' - w ≠ 0 := ne hq (Ne.symm hlj)
  simp only [cr] at H
  rw [div_eq_div_iff (mul_ne_zero hza hbc) (mul_ne_zero hwa hbc')] at H
  have hDq : (b' - c') * (a' - w) ≠ 0 := mul_ne_zero hbc' hwa
  have key : ((-((b' - c') * (a - c)) + (a' - c') * (b - c)) * z +
      ((b' - c') * (a - c) * b - (a' - c') * (b - c) * a)) * ((b' - c') * (a' - w)) =
      (b - c) * (a - z) * (b' - c') * (a' - c') * (b' - a') := by
    linear_combination (b' - c') * H
  have hden : (-((b' - c') * (a - c)) + (a' - c') * (b - c)) * z +
      ((b' - c') * (a - c) * b - (a' - c') * (b - c) * a) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at key
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hbc hza) hbc') hac')
      (fun h1 => hab' (by linear_combination -h1))) key.symm
  refine ⟨hden, ?_⟩
  rw [eq_div_iff hden]
  apply mul_right_cancel₀ hDq
  linear_combination (w - a') * (b' - c') * H
