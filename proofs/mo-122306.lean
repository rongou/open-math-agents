import OMAStatements.S_mo_122306
import Mathlib
open Finset
open scoped Real

-- N(5) = 2, N(6) = 4 and N(7) = 8 for balls of diameter 1 in the flat torus R^d / Z^d.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Upper bound, of Plotkin type: (t - round t)^2 is at most (1 - cos (2 pi t)) / 8 by Jordan's
-- inequality, and the double sum of cos (2 pi (x_i - y_i)) over a finite set is a sum of two
-- squares, so n pairwise separated points force 8 (n - 1) <= d n. Lower bound: the binary codes
-- 00000, 11110 and [6,2,4] and the [7,3,4] simplex code (minimum distance 4), scaled by 1/2.

namespace OMA.P_mo_122306
open OMA.S_mo_122306

/-- The squared distance to the nearest integer is at most `(1 - cos (2 π t)) / 8`. -/
lemma key (t : ℝ) : 8 * (t - round t) ^ 2 ≤ 1 - Real.cos (2 * π * t) := by
  set s : ℝ := t - round t with hs
  have hs1 : |s| ≤ 1 / 2 := abs_sub_round t
  have hcos : Real.cos (2 * π * t) = Real.cos (2 * (π * |s|)) := by
    have e : 2 * π * t = 2 * π * s + (round t : ℤ) * (2 * π) := by
      rw [hs]; ring
    rw [e, Real.cos_add_int_mul_two_pi, ← Real.cos_abs (2 * π * s), abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    ring_nf
  have h2 : Real.cos (2 * (π * |s|)) = 1 - 2 * Real.sin (π * |s|) ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hj : 2 / π * (π * |s|) ≤ Real.sin (π * |s|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg s])
  have hpi : 2 / π * (π * |s|) = 2 * |s| := by
    field_simp
  rw [hpi] at hj
  rw [hcos, h2]
  have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  nlinarith [abs_nonneg s]

/-- A separated pair gives a large sum of `1 - cos` terms. -/
lemma sep_cos {d : ℕ} {x y : Fin d → ℝ} (h : Sep x y) :
    8 ≤ ∑ i, (1 - Real.cos (2 * π * (x i - y i))) := by
  have h1 : 1 ≤ ∑ i, (x i - y i - (round (x i - y i) : ℤ)) ^ 2 :=
    h (fun i => round (x i - y i))
  calc (8:ℝ) ≤ 8 * ∑ i, (x i - y i - (round (x i - y i) : ℤ)) ^ 2 := by linarith
    _ = ∑ i, 8 * (x i - y i - (round (x i - y i) : ℤ)) ^ 2 := by rw [mul_sum]
    _ ≤ _ := sum_le_sum fun i _ => key (x i - y i)

/-- The double sum of `cos (2 π (a x - a y))` is a sum of two squares. -/
lemma double_sum_cos_nonneg {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, Real.cos (2 * π * (a x - a y)) := by
  have e : ∑ x ∈ S, ∑ y ∈ S, Real.cos (2 * π * (a x - a y)) =
      (∑ x ∈ S, Real.cos (2 * π * a x)) ^ 2 +
        (∑ x ∈ S, Real.sin (2 * π * a x)) ^ 2 := by
    simp only [sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show 2 * π * (a x - a y) = 2 * π * a x - 2 * π * a y by ring,
      Real.cos_sub]
  rw [e]; positivity

/-- Plotkin-type bound: `n` separated points in dimension `d` force `8 (n - 1) ≤ d n`. -/
lemma upper {d n : ℕ} (h : Fits d n) : 8 * n ≤ d * n + 8 := by
  obtain ⟨S, hcard, hS⟩ := h
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · omega
  set F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun x y => ∑ i, (1 - Real.cos (2 * π * (x i - y i))) with hF
  have hlow : ∀ x ∈ S, (8:ℝ) * ((n:ℝ) - 1) ≤ ∑ y ∈ S, F x y := by
    intro x hx
    rw [← add_sum_erase S _ hx]
    have hxx : F x x = 0 := by simp [hF]
    rw [hxx, zero_add]
    have hge : ∀ y ∈ S.erase x, (8:ℝ) ≤ F x y := by
      intro y hy
      exact sep_cos (hS x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm)
    have h2 := card_nsmul_le_sum (S.erase x) (F x) 8 hge
    rw [card_erase_of_mem hx, hcard, nsmul_eq_mul] at h2
    have hn : (((n - 1 : ℕ)) : ℝ) = (n:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hn] at h2
    linarith
  have hsum1 : (n:ℝ) * (8 * ((n:ℝ) - 1)) ≤ ∑ x ∈ S, ∑ y ∈ S, F x y := by
    have h3 := card_nsmul_le_sum S (fun x => ∑ y ∈ S, F x y) _ hlow
    rw [hcard, nsmul_eq_mul] at h3
    exact h3
  have hswap : ∑ x ∈ S, ∑ y ∈ S, F x y =
      ∑ i : Fin d, ∑ x ∈ S, ∑ y ∈ S, (1 - Real.cos (2 * π * (x i - y i))) := by
    simp only [hF]
    calc ∑ x ∈ S, ∑ y ∈ S, ∑ i, (1 - Real.cos (2 * π * (x i - y i)))
        = ∑ x ∈ S, ∑ i, ∑ y ∈ S, (1 - Real.cos (2 * π * (x i - y i))) :=
          sum_congr rfl fun x _ => sum_comm
      _ = _ := sum_comm
  have hcoord : ∀ i : Fin d,
      ∑ x ∈ S, ∑ y ∈ S, (1 - Real.cos (2 * π * (x i - y i))) ≤ (n:ℝ) ^ 2 := by
    intro i
    have hnn := double_sum_cos_nonneg S (fun x => x i)
    have e : ∑ x ∈ S, ∑ y ∈ S, (1 - Real.cos (2 * π * (x i - y i))) =
        (n:ℝ) ^ 2 - ∑ x ∈ S, ∑ y ∈ S, Real.cos (2 * π * (x i - y i)) := by
      simp only [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one]
      ring
    rw [e]; linarith
  have hsum2 : ∑ x ∈ S, ∑ y ∈ S, F x y ≤ (d:ℝ) * (n:ℝ) ^ 2 := by
    rw [hswap]
    calc _ ≤ ∑ _i : Fin d, (n:ℝ) ^ 2 := sum_le_sum fun i _ => hcoord i
      _ = _ := by simp
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  have hfin : (8:ℝ) * ((n:ℝ) - 1) ≤ (d:ℝ) * n := by
    have h4 : (n:ℝ) * (8 * ((n:ℝ) - 1)) ≤ (n:ℝ) * ((d:ℝ) * n) := by nlinarith
    exact le_of_mul_le_mul_left h4 hnpos
  have h5 : ((8 * n : ℕ) : ℝ) ≤ ((d * n + 8 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h5

/-- Points with coordinates `0` or `1/2`, read off a binary word. -/
noncomputable def pt {d : ℕ} (c : Fin d → Bool) : Fin d → ℝ := fun i => if c i then 1 / 2 else 0

lemma half_sq (k : ℤ) (s : ℝ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) : (1:ℝ) / 4 ≤ (s - k) ^ 2 := by
  rcases (show k ≤ -1 ∨ k = 0 ∨ 1 ≤ k by omega) with h | h | h
  · have : (k:ℝ) ≤ -1 := by exact_mod_cast h
    rcases hs with rfl | rfl <;> nlinarith
  · subst h; rcases hs with rfl | rfl <;> norm_num
  · have : (1:ℝ) ≤ k := by exact_mod_cast h
    rcases hs with rfl | rfl <;> nlinarith

/-- Binary words at Hamming distance at least `4` give separated points. -/
lemma sep_pt {d : ℕ} (c c' : Fin d → Bool)
    (h : 4 ≤ (univ.filter fun i => c i ≠ c' i).card) : Sep (pt c) (pt c') := by
  intro k
  have hterm : ∀ i, (if c i ≠ c' i then (1:ℝ) / 4 else 0) ≤ (pt c i - pt c' i - k i) ^ 2 := by
    intro i
    by_cases hne : c i ≠ c' i
    · rw [if_pos hne]
      apply half_sq
      unfold pt
      cases hc : c i <;> cases hc' : c' i <;> simp_all
    · rw [if_neg hne]; positivity
  have hc4 : (4:ℝ) ≤ (univ.filter fun i => c i ≠ c' i).card := by exact_mod_cast h
  calc (1:ℝ) ≤ (univ.filter fun i => c i ≠ c' i).card * (1 / 4) := by linarith
    _ = ∑ i, (if c i ≠ c' i then (1:ℝ) / 4 else 0) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => hterm i

/-- A binary code of length `d` with `n` words and minimum distance `4` fits `n` balls. -/
lemma fits_of_code {d n : ℕ} (c : Fin n → Fin d → Bool)
    (h : ∀ j j', j ≠ j' → 4 ≤ (univ.filter fun i => c j i ≠ c j' i).card) :
    Fits d n := by
  have hinj : Function.Injective (fun j => pt (c j)) := by
    intro j j' hjj
    by_contra hne
    have hsep := sep_pt _ _ (h j j' hne) 0
    norm_num [hjj] at hsep
  refine ⟨univ.image (fun j => pt (c j)), ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro x hx y hy hxy
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j', -, rfl⟩ := mem_image.mp hy
    have hne : j ≠ j' := fun e => hxy (by rw [e])
    exact sep_pt _ _ (h j j' hne)

/-- Generator rows of the binary simplex code, ordered so that its first one, two, and
three rows give packings in dimensions five, six, and seven. -/
def simplexCode (n d : ℕ) (j : Fin n) (i : Fin d) : Bool :=
  let row := (if j.val.testBit 0 then 0b0001111 else 0) ^^^
    (if j.val.testBit 1 then 0b0110011 else 0) ^^^
    (if j.val.testBit 2 then 0b1010101 else 0)
  row.testBit i.val

theorem solution : IsGreatest {n | Fits 5 n} 2 ∧ IsGreatest {n | Fits 6 n} 4 ∧
    IsGreatest {n | Fits 7 n} 8 := by
  refine ⟨⟨fits_of_code (simplexCode 2 5) (by decide), fun n hn => ?_⟩,
    ⟨fits_of_code (simplexCode 4 6) (by decide), fun n hn => ?_⟩,
    ⟨fits_of_code (simplexCode 8 7) (by decide), fun n hn => ?_⟩⟩
  · have := upper hn; omega
  · have := upper hn; omega
  · have := upper hn; omega

end OMA.P_mo_122306

theorem OMA.solution : type_of% @OMA.S_mo_122306.main := OMA.P_mo_122306.solution

