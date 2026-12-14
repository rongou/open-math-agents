import OMAReductions.R_EulerBrick_n_dim_euler_brick_existence_R1
import Mathlib

/-!
Step `EulerBrick.n_dim_euler_brick_existence.R1.H1`: clear denominators. For each pair `i ≠ j`
choose a positive rational square root `R i j` of `x_i^2 + x_j^2`, let `D` be the product of the
denominators of all `x_i` and all `R i j`, and scale everything by `D`: the sides `x_i D` and the
diagonals `R i j D` are positive integers with `(x_i D)^2 + (x_j D)^2 = (R i j D)^2`.
-/

namespace OMA.EulerHyperBrickClear

theorem pos_root {q : ℚ} (hq : 0 < q) (h : IsSquare q) : ∃ r : ℚ, 0 < r ∧ q = r * r := by
  obtain ⟨r, hr⟩ := h
  refine ⟨|r|, ?_, by rw [hr, ← abs_mul_abs_self r]⟩
  rcases (abs_nonneg r).lt_or_eq with h | h
  · exact h
  · exfalso
    have : r = 0 := abs_eq_zero.mp h.symm
    rw [hr, this, mul_zero] at hq
    exact lt_irrefl 0 hq

theorem scale {q : ℚ} (hq : 0 < q) {D : ℕ} (hD : q.den ∣ D) (hD0 : 0 < D) :
    ∃ n : ℕ+, ((n : ℕ) : ℚ) = q * D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hD0)
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  refine ⟨⟨q.num.toNat * m, Nat.mul_pos (by omega) hm⟩, ?_⟩
  have h1 : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by
    rw [Int.toNat_of_nonneg hnum.le]
  have h2 : q * (q.den : ℚ) = q.num := Rat.mul_den_eq_num q
  simp only [PNat.mk_coe, Nat.cast_mul]
  rw [show ((q.num.toNat : ℕ) : ℚ) = ((q.num.toNat : ℤ) : ℚ) by norm_cast, h1, ← h2]
  ring

end OMA.EulerHyperBrickClear

open OMA.EulerHyperBrickClear in
theorem OMA.solution : OMA.R_EulerBrick_n_dim_euler_brick_existence_R1.H1 := by
  intro n _ x hx hsq
  have hroot : ∀ i j : Fin n, ∃ r : ℚ, 0 < r ∧ (i ≠ j → x i ^ 2 + x j ^ 2 = r * r) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · obtain ⟨r, hr0, hr⟩ := pos_root (by nlinarith [mul_pos (hx i) (hx i), mul_pos (hx j) (hx j)])
        (hsq hij)
      exact ⟨r, hr0, fun _ => hr⟩
  choose R hR0 hR using hroot
  set D : ℕ := (∏ i, (x i).den) * ∏ i, ∏ j, (R i j).den with hDdef
  have hD0 : 0 < D := by
    rw [hDdef]
    apply Nat.mul_pos
    · exact Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (x i).den_nz
    · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.pos_of_ne_zero (R i j).den_nz
  have hxd : ∀ i, (x i).den ∣ D := fun i =>
    Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)) _
  have hRd : ∀ i j, (R i j).den ∣ D := fun i j =>
    Dvd.dvd.mul_left (Dvd.dvd.trans
      (Finset.dvd_prod_of_mem (fun j => (R i j).den) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (R i j).den) (Finset.mem_univ i))) _
  have hside : ∀ i, ∃ s : ℕ+, ((s : ℕ) : ℚ) = x i * D := fun i => scale (hx i) (hxd i) hD0
  have hdiag : ∀ i j, ∃ s : ℕ+, ((s : ℕ) : ℚ) = R i j * D := fun i j => scale (hR0 i j) (hRd i j) hD0
  choose S hS using hside
  choose T hT using hdiag
  refine ⟨S, ?_⟩
  intro i j hij
  refine ⟨T i j, ?_⟩
  apply PNat.eq
  apply Nat.cast_injective (R := ℚ)
  simp only [PNat.add_coe, PNat.pow_coe, PNat.mul_coe, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
  rw [hS i, hS j, hT i j]
  linear_combination (D : ℚ) ^ 2 * hR i j hij
