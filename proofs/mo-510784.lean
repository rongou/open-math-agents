import OMAStatements.S_mo_510784
import Mathlib


namespace OMA.Helpers

open Matrix OMA.S_mo_510784

theorem mo510784_dot_mulVec {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (u : Fin l → ℝ)
    (v : Fin k → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

theorem mo510784_facts {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    (hd : ∀ j, 0 < d j) (G H : Matrix (Fin n) (Fin m) ℝ)
    (hG : IsPenrose (B * Matrix.diagonal d) G) (hH : IsPenrose B H) (hBH : B * H = 1)
    (b : Fin m → ℝ) (x y : Fin n → ℝ) (hx : x = G *ᵥ b) (hy : ∀ j, d j * y j = (H *ᵥ b) j) :
    (∑ j, x j * (x j - y j) = 0) ∧ (∑ j, d j ^ 2 * ((y j - x j) * y j) = 0) := by
  obtain ⟨hG1, hG2, -, hG4⟩ := hG
  obtain ⟨-, hH2, -, hH4⟩ := hH
  set A := B * Matrix.diagonal d with hA
  have hdne : ∀ j, d j ≠ 0 := fun j => (hd j).ne'
  have hDE : Matrix.diagonal d * Matrix.diagonal (fun j => (d j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (hdne j)
  have h1 : A * (Matrix.diagonal (fun j => (d j)⁻¹) * H) = 1 := by
    rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal d), hDE, Matrix.one_mul, hBH]
  have hAG : A * G = 1 := by
    calc A * G = A * G * (A * (Matrix.diagonal (fun j => (d j)⁻¹) * H)) := by
            rw [h1, Matrix.mul_one]
      _ = A * G * A * (Matrix.diagonal (fun j => (d j)⁻¹) * H) := by
            rw [Matrix.mul_assoc (A * G) A]
      _ = 1 := by rw [hG1, h1]
  have hDy : Matrix.diagonal d *ᵥ y = H *ᵥ b := by
    funext j
    rw [Matrix.mulVec_diagonal, hy j]
  have hAy : A *ᵥ y = b := by
    rw [hA, ← Matrix.mulVec_mulVec, hDy, Matrix.mulVec_mulVec, hBH, Matrix.one_mulVec]
  have hAx : A *ᵥ x = b := by
    rw [hx, Matrix.mulVec_mulVec, hAG, Matrix.one_mulVec]
  have hAw : A *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hAx, hAy, sub_self]
  have hxP : (G * A) *ᵥ x = x := by
    rw [hx, Matrix.mulVec_mulVec, hG2]
  have F1 : x ⬝ᵥ (x - y) = 0 := by
    calc x ⬝ᵥ (x - y) = ((G * A) *ᵥ x) ⬝ᵥ (x - y) := by rw [hxP]
      _ = x ⬝ᵥ ((G * A)ᵀ *ᵥ (x - y)) := mo510784_dot_mulVec _ _ _
      _ = x ⬝ᵥ (G *ᵥ (A *ᵥ (x - y))) := by rw [hG4, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hAw, Matrix.mulVec_zero, dotProduct_zero]
  set u := Matrix.diagonal d *ᵥ (y - x) with hu
  have hBu : B *ᵥ u = 0 := by
    rw [hu, Matrix.mulVec_mulVec, ← hA, Matrix.mulVec_sub, hAx, hAy, sub_self]
  have hHP : (H * B) *ᵥ (H *ᵥ b) = H *ᵥ b := by
    rw [Matrix.mulVec_mulVec, hH2]
  have F2 : u ⬝ᵥ (H *ᵥ b) = 0 := by
    calc u ⬝ᵥ (H *ᵥ b) = u ⬝ᵥ ((H * B) *ᵥ (H *ᵥ b)) := by rw [hHP]
      _ = u ⬝ᵥ ((H * B)ᵀ *ᵥ (H *ᵥ b)) := by rw [hH4]
      _ = ((H * B) *ᵥ u) ⬝ᵥ (H *ᵥ b) := (mo510784_dot_mulVec _ _ _).symm
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hBu, Matrix.mulVec_zero, zero_dotProduct]
  have e : ∑ j, d j ^ 2 * ((y j - x j) * y j) = u ⬝ᵥ (H *ᵥ b) := by
    rw [hu]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hy j]
    ring
  exact ⟨by simpa [dotProduct] using F1, by rw [e, F2]⟩

theorem mo510784_rest_le {n : ℕ} (y : Fin n → ℝ) (M : ℝ) (hy : ∀ j, |y j| ≤ M) (k : Fin n) :
    ∑ j, y j ^ 2 - y k ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => y j ^ 2) (Finset.mem_univ k)
  have hle : ∑ j ∈ Finset.univ.erase k, y j ^ 2 ≤ (Finset.univ.erase k).card • M ^ 2 :=
    Finset.sum_le_card_nsmul _ _ _ fun j _ => by
      rw [← sq_abs (y j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hle
  linarith

theorem mo510784_all_le {n : ℕ} (y : Fin n → ℝ) (M : ℝ) (hy : ∀ j, |y j| ≤ M) :
    ∑ j, y j ^ 2 ≤ (n : ℝ) * M ^ 2 := by
  have hle : ∑ j, y j ^ 2 ≤ (Finset.univ : Finset (Fin n)).card • M ^ 2 :=
    Finset.sum_le_card_nsmul _ _ _ fun j _ => by
      rw [← sq_abs (y j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
  rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle

theorem mo510784_ineq {n : ℕ} (hn : 1 ≤ n) (x y d : Fin n → ℝ) (hd : ∀ j, 0 < d j) (M : ℝ)
    (hM : 0 ≤ M) (hy : ∀ j, |y j| ≤ M)
    (F1 : ∑ j, x j * (x j - y j) = 0)
    (F2 : ∑ j, d j ^ 2 * ((y j - x j) * y j) = 0) :
    ((∑ j, (x j - y j) ^ 2) = (∑ j, (y j) ^ 2) - ∑ j, (x j) ^ 2) ∧
      (∑ j, (x j - y j) ^ 2) ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 ∧
      ∀ i, |x i| ≤ (1 + Real.sqrt (n : ℝ)) / 2 * M ∧
        |x i - y i| ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) / 2 * M := by
  -- z = y - x, p = z * y
  have hZ : ∑ j, (y j - x j) ^ 2 = ∑ j, (y j - x j) * y j := by
    have : ∀ j, (y j - x j) ^ 2 = (y j - x j) * y j + x j * (x j - y j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, F1, add_zero]
  have hsph : ∑ j, ((y j - x j) - y j / 2) ^ 2 = (∑ j, y j ^ 2) / 4 := by
    have : ∀ j, ((y j - x j) - y j / 2) ^ 2 = (y j - x j) ^ 2 - (y j - x j) * y j + y j ^ 2 / 4 :=
      fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hZ, ← Finset.sum_div]
    ring
  have hterm : ∀ i, ((y i - x i) - y i / 2) ^ 2 ≤ (∑ j, y j ^ 2) / 4 := by
    intro i
    rw [← hsph]
    exact Finset.single_le_sum (f := fun j => ((y j - x j) - y j / 2) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  -- existence of a nonpositive product
  have hex : ∀ i, 0 < (y i - x i) * y i → ∃ k, k ≠ i ∧ (y k - x k) * y k ≤ 0 := by
    intro i hi
    by_contra hcon
    push Not at hcon
    have hpos : 0 < ∑ j, d j ^ 2 * ((y j - x j) * y j) := by
      apply Finset.sum_pos
      · intro j _
        have hdj := pow_pos (hd j) 2
        rcases eq_or_ne j i with rfl | hji
        · exact mul_pos hdj hi
        · exact mul_pos hdj (hcon j hji)
      · exact ⟨i, Finset.mem_univ i⟩
    linarith
  have hex0 : ∃ k, (y k - x k) * y k ≤ 0 := by
    have i0 : Fin n := ⟨0, hn⟩
    by_cases h : 0 < (y i0 - x i0) * y i0
    · obtain ⟨k, -, hk⟩ := hex i0 h
      exact ⟨k, hk⟩
    · exact ⟨i0, not_lt.mp h⟩
  have hsum1 : ∑ j, (x j - y j) ^ 2 = ∑ j, (y j - x j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ j, (x j - y j) ^ 2 = y j ^ 2 - x j ^ 2 + 2 * (x j * (x j - y j)) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, F1, mul_zero, add_zero]
  · obtain ⟨k, hk⟩ := hex0
    have h2 : ∀ j, 0 ≤ (y j - x j) ^ 2 + y j ^ 2 - 2 * ((y j - x j) * y j) := fun j => by
      nlinarith [sq_nonneg (y j - x j - y j)]
    have hs := Finset.single_le_sum (f := fun j => (y j - x j) ^ 2 + y j ^ 2 -
      2 * ((y j - x j) * y j)) (fun j _ => h2 j) (Finset.mem_univ k)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hZ] at hs
    have hrest := mo510784_rest_le y M hy k
    rw [hsum1]
    nlinarith [sq_nonneg (y k - x k)]
  · intro i
    have hall := mo510784_all_le y M hy
    have hyi : |y i| ≤ M := hy i
    have hsqn : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsqn1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = ((n - 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hs0 := Real.sqrt_nonneg (n : ℝ)
    have hs1 := Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ)
    refine ⟨?_, ?_⟩
    · -- |x i - y i / 2| ≤ √n M / 2
      have hc : (x i - y i / 2) ^ 2 ≤ (Real.sqrt n * M / 2) ^ 2 := by
        have := hterm i
        have e : ((y i - x i) - y i / 2) ^ 2 = (x i - y i / 2) ^ 2 := by ring
        rw [e] at this
        rw [div_pow, mul_pow, hsqn]
        nlinarith
      have hab := abs_le_of_sq_le_sq hc (by positivity)
      have : |x i| ≤ |x i - y i / 2| + |y i| / 2 := by
        have := abs_add_le (x i - y i / 2) (y i / 2)
        rw [sub_add_cancel, abs_div, abs_two] at this
        linarith
      nlinarith
    · rw [abs_sub_comm]
      by_cases hp : 0 < (y i - x i) * y i
      · obtain ⟨k, hki, hk⟩ := hex i hp
        have hpair : ((y i - x i) - y i / 2) ^ 2 + ((y k - x k) - y k / 2) ^ 2 ≤
            (∑ j, y j ^ 2) / 4 := by
          rw [← hsph]
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => ((y j - x j) - y j / 2) ^ 2)
            (Finset.subset_univ {i, k}) (fun j _ _ => sq_nonneg _)
          rwa [Finset.sum_pair (Ne.symm hki)] at this
        have hkb : y k ^ 2 / 4 ≤ ((y k - x k) - y k / 2) ^ 2 := by
          nlinarith [sq_nonneg (y k - x k)]
        have hrest := mo510784_rest_le y M hy k
        have hc : ((y i - x i) - y i / 2) ^ 2 ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ) * M / 2) ^ 2 := by
          rw [div_pow, mul_pow, hsqn1]
          nlinarith
        have hab := abs_le_of_sq_le_sq hc (by positivity)
        have : |y i - x i| ≤ |(y i - x i) - y i / 2| + |y i| / 2 := by
          have := abs_add_le ((y i - x i) - y i / 2) (y i / 2)
          rw [sub_add_cancel, abs_div, abs_two] at this
          linarith
        nlinarith
      · push Not at hp
        have hrest := mo510784_rest_le y M hy i
        have hc : (y i - x i) ^ 2 ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ) * M / 2) ^ 2 := by
          have := hterm i
          rw [div_pow, mul_pow, hsqn1]
          nlinarith
        have hab := abs_le_of_sq_le_sq hc (by positivity)
        nlinarith [abs_nonneg (y i)]


theorem mo510784_row_penrose {n : ℕ} (r : Fin n → ℝ) (hs : 0 < ∑ j, r j ^ 2) :
    IsPenrose (Matrix.of fun (_ : Fin 1) j => r j)
      (Matrix.of fun j (_ : Fin 1) => r j / ∑ k, r k ^ 2) ∧
    (Matrix.of fun (_ : Fin 1) j => r j) * (Matrix.of fun j (_ : Fin 1) => r j / ∑ k, r k ^ 2)
      = 1 := by
  have hAG : (Matrix.of fun (_ : Fin 1) j => r j) *
      (Matrix.of fun j (_ : Fin 1) => r j / ∑ k, r k ^ 2) = 1 := by
    ext i i'
    fin_cases i
    fin_cases i'
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq]
    have : ∑ x, r x * (r x / ∑ k, r k ^ 2) = (∑ k, r k ^ 2) / ∑ k, r k ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, div_self hs.ne']
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hAG⟩
  · rw [hAG, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]
  · rw [hAG, Matrix.transpose_one]
  · ext j k
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem mo510784_sum_ite {n : ℕ} (i0 : Fin n) (c : ℝ) :
    ∑ j : Fin n, (if j = i0 then c else 1) = c + ((n - 1 : ℕ) : ℝ) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), if_pos rfl]
  congr 1
  rw [Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem mo510784_sharp (n : ℕ) (hn : 2 ≤ n) (K : ℝ) (hK : Estimates n K) :
    (1 + Real.sqrt (n : ℝ)) / 2 ≤ K := by
  set r := Real.sqrt (n : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hr2 : r ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  set a := 1 + r with ha
  have ha0 : 0 < a := by linarith
  set t := Real.sqrt a with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr ha0
  have ht2 : t ^ 2 = a := Real.sq_sqrt ha0.le
  let i0 : Fin n := ⟨0, by omega⟩
  let d : Fin n → ℝ := fun j => if j = i0 then t else 1
  have hd : ∀ j, 0 < d j := fun j => by
    simp only [d]
    split_ifs
    · exact ht0
    · exact one_pos
  have hd2 : ∀ j, d j ^ 2 = if j = i0 then a else 1 := fun j => by
    simp only [d]
    split_ifs
    · exact ht2
    · norm_num
  have hd4 : ∀ j, (d j * d j) ^ 2 = if j = i0 then a ^ 2 else 1 := fun j => by
    rw [← sq, ← pow_mul, show 2 * 2 = 2 * 2 from rfl, pow_mul, hd2 j]
    split_ifs <;> norm_num
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hS1 : ∑ j, d j ^ 2 = a + ((n : ℝ) - 1) := by
    rw [Finset.sum_congr rfl fun j _ => hd2 j, mo510784_sum_ite, hcast]
  have hS2 : ∑ j, (d j * d j) ^ 2 = a ^ 2 + ((n : ℝ) - 1) := by
    rw [Finset.sum_congr rfl fun j _ => hd4 j, mo510784_sum_ite, hcast]
  have hS1p : 0 < ∑ j, d j ^ 2 := by
    rw [hS1]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hS2p : 0 < ∑ j, (d j * d j) ^ 2 := by
    rw [hS2]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  obtain ⟨hH, hBH⟩ := mo510784_row_penrose d hS1p
  obtain ⟨hG, -⟩ := mo510784_row_penrose (fun j => d j * d j) hS2p
  have hBD : (Matrix.of fun (_ : Fin 1) j => d j) * Matrix.diagonal d =
      Matrix.of fun (_ : Fin 1) j => d j * d j := by
    ext i j
    simp [Matrix.mul_diagonal]
  rw [← hBD] at hG
  have h := hK 1 one_pos (by omega) _ d hd _ _ hG hH hBH (fun _ => ∑ j, d j ^ 2) 1 zero_le_one
  simp only at h
  have hy1 : ∀ j, ((Matrix.of fun j (_ : Fin 1) => d j / ∑ k, d k ^ 2) *ᵥ
      fun _ => ∑ k, d k ^ 2) j = d j := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
    field_simp
  have hden : a ^ 2 + ((n : ℝ) - 1) = 2 * r * a := by
    rw [ha]; linear_combination (-1 : ℝ) * hr2
  have hnum : a + ((n : ℝ) - 1) = r * a := by
    rw [ha]; linear_combination (-1 : ℝ) * hr2
  have hdi0 : d i0 * d i0 = a := by
    have h0 := hd2 i0
    rw [if_pos rfl] at h0
    rw [← sq]; exact h0
  have hx1 : ((Matrix.of fun j (_ : Fin 1) => d j * d j / ∑ k, (d k * d k) ^ 2) *ᵥ
      fun _ => ∑ k, d k ^ 2) i0 = a / 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
    rw [hS1, hS2, hdi0, hden, hnum, div_mul_eq_mul_div,
      div_eq_div_iff (mul_pos (mul_pos two_pos hr0) ha0).ne' two_ne_zero]
    ring
  have hyb : ∀ j, |((Matrix.of fun j (_ : Fin 1) => d j / ∑ k, d k ^ 2) *ᵥ
      fun _ => ∑ k, d k ^ 2) j / d j| ≤ 1 := by
    intro j
    rw [hy1 j, div_self (hd j).ne', abs_one]
  have hx := ((h hyb).2.2 i0).1
  have key : a / 2 ≤ K * 1 := by
    rw [← hx1]
    exact (le_abs_self _).trans hx
  linarith [key]

end OMA.Helpers

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_510784.main := by
  intro n hn
  refine ⟨?_, fun K hK => OMA.Helpers.mo510784_sharp n hn K hK⟩
  show OMA.S_mo_510784.Estimates n ((1 + Real.sqrt (n : ℝ)) / 2)
  intro m hm hmn B d hd G H hG hH hBH b M hM x y hy
  obtain ⟨F1, F2⟩ := OMA.Helpers.mo510784_facts B d hd G H hG hH hBH b x y rfl
    (fun j => by
      show d j * ((H *ᵥ b) j / d j) = _
      field_simp [(hd j).ne'])
  exact OMA.Helpers.mo510784_ineq (by omega) x y d hd M hM hy F1 F2
