import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Proof of `Erdos1095.erdos_1095.variants.lower_solved.R1.H3.R1.H1`

We prove the bounded-order regime (`k ^ 3 ≤ n ≤ k ^ 8`) of the short-interval rational
approximation count via a completely calculus-free, rational-denominator version of the
Huxley–Sargos (1995) theorem on divided differences of order `r ∈ {4, 5, 6, 7, 8}`:

1. Algebraic divided differences (`divDiff`), exact formula for `n / x`, vanishing on
   polynomials of degree `< r`, and rational Lagrange denominator bounds (`minDenom`).
2. Minor arc spacing (Huxley–Sargos Lemma 9), calculus-free proper major arc extraction
   via polynomial roots and IVT (Lemma 5), and proper major arc length, size, and
   separation bounds (Lemma 7).
3. Strong induction on `U.card` combining minor arcs and major arcs into the
   rational-denominator Huxley–Sargos bound (`huxley_sargos_rational`).
4. Parameter specialization for `k ^ (r - 1) ≤ n ≤ k ^ r` (`r ∈ {4, 5, 6, 7, 8}`),
   yielding a uniform saving `k ^ (-(1 / 1120 : ℝ))` across all `k ^ 3 ≤ n ≤ k ^ 8`.
-/

namespace Erdos1095H1

open Filter Finset BigOperators


/-- Divided difference of order `r` on `r + 1` points `x` with values `y`. -/
noncomputable def divDiff (r : ℕ) (x y : Fin (r + 1) → ℝ) : ℝ :=
  ∑ j : Fin (r + 1), y j / ∏ i ∈ Finset.univ.erase j, (x j - x i)

lemma divDiff_const_mul (r : ℕ) (c : ℝ) (x y : Fin (r + 1) → ℝ) :
    divDiff r x (fun j => c * y j) = c * divDiff r x y := by
  simp only [divDiff, Finset.mul_sum, mul_div_assoc]

lemma divDiff_sub (r : ℕ) (x y z : Fin (r + 1) → ℝ) :
    divDiff r x (fun j => y j - z j) = divDiff r x y - divDiff r x z := by
  simp only [divDiff, sub_div, Finset.sum_sub_distrib]

lemma divDiff_add (r : ℕ) (x y z : Fin (r + 1) → ℝ) :
    divDiff r x (fun j => y j + z j) = divDiff r x y + divDiff r x z := by
  simp only [divDiff, add_div, Finset.sum_add_distrib]

/-- Recurrence for divided differences:
`D(x_0, ..., x_r) = (D(x_1, ..., x_r) - D(x_0, ..., x_{r-1})) / (x_r - x_0)`. -/
lemma divDiff_succ (r : ℕ) (x y : Fin (r + 2) → ℝ) (hinj : Function.Injective x) :
    divDiff (r + 1) x y =
      (divDiff r (fun i => x i.succ) (fun i => y i.succ) -
       divDiff r (fun i => x i.castSucc) (fun i => y i.castSucc)) /
      (x (Fin.last (r + 1)) - x 0) := by
  have hne0L : x (Fin.last (r + 1)) - x 0 ≠ 0 :=
    sub_ne_zero.mpr (hinj.ne (Fin.last_pos.ne'))
  rw [eq_div_iff hne0L]
  unfold divDiff
  rw [Finset.sum_mul]
  have h1 : ∑ j : Fin (r + 1), y j.succ / ∏ i ∈ univ.erase j, (x j.succ - x i.succ) =
      ∑ j : Fin (r + 2), if j = 0 then 0 else
        (x j - x 0) * (y j / ∏ i ∈ univ.erase j, (x j - x i)) := by
    symm
    rw [Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.succ_ne_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    have h0mem : (0 : Fin (r + 2)) ∈ univ.erase j.succ :=
      mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, mem_univ _⟩
    have hprod : ∏ i ∈ univ.erase j.succ, (x j.succ - x i) =
        (x j.succ - x 0) * ∏ i ∈ univ.erase j, (x j.succ - x i.succ) := by
      rw [← Finset.mul_prod_erase _ _ h0mem]
      congr 1
      symm
      refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_erase, mem_univ, and_true] at hi ⊢
        exact ⟨Fin.succ_ne_zero i, Fin.succ_injective _ |>.ne hi⟩
      · intro a _ b _ hab; exact Fin.succ_injective _ hab
      · intro b hb
        simp only [mem_erase, mem_univ, and_true] at hb
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hb.1
        exact ⟨i, mem_erase.mpr ⟨fun h => hb.2 (congrArg Fin.succ h), mem_univ _⟩, rfl⟩
      · intro i _; rfl
    have hne : x j.succ - x 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (Fin.succ_ne_zero j))
    rw [hprod, mul_div_assoc', mul_div_mul_left _ _ hne]
  have h2 : ∑ j : Fin (r + 1), y j.castSucc / ∏ i ∈ univ.erase j, (x j.castSucc - x i.castSucc) =
      ∑ j : Fin (r + 2), if j = Fin.last (r + 1) then 0 else
        (x j - x (Fin.last (r + 1))) * (y j / ∏ i ∈ univ.erase j, (x j - x i)) := by
    symm
    rw [Fin.sum_univ_castSucc]
    simp only [↓reduceIte, Fin.castSucc_ne_last, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    have hLmem : Fin.last (r + 1) ∈ univ.erase j.castSucc :=
      mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, mem_univ _⟩
    have hprod : ∏ i ∈ univ.erase j.castSucc, (x j.castSucc - x i) =
        (x j.castSucc - x (Fin.last (r + 1))) * ∏ i ∈ univ.erase j, (x j.castSucc - x i.castSucc) := by
      rw [← Finset.mul_prod_erase _ _ hLmem]
      congr 1
      symm
      refine Finset.prod_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_erase, mem_univ, and_true] at hi ⊢
        exact ⟨Fin.castSucc_ne_last i, Fin.castSucc_injective _ |>.ne hi⟩
      · intro a _ b _ hab; exact Fin.castSucc_injective _ hab
      · intro b hb
        simp only [mem_erase, mem_univ, and_true] at hb
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hb.1
        exact ⟨i, mem_erase.mpr ⟨fun h => hb.2 (congrArg Fin.castSucc h), mem_univ _⟩, rfl⟩
      · intro i _; rfl
    have hne : x j.castSucc - x (Fin.last (r + 1)) ≠ 0 :=
      sub_ne_zero.mpr (hinj.ne (Fin.castSucc_ne_last j))
    rw [hprod, mul_div_assoc', mul_div_mul_left _ _ hne]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : j = 0
  · subst h0
    have hne : (0 : Fin (r + 2)) ≠ Fin.last (r + 1) := (Fin.last_pos).ne
    simp only [↓reduceIte, hne, zero_sub]
    ring
  · by_cases hL : j = Fin.last (r + 1)
    · subst hL
      simp only [h0, ↓reduceIte, sub_zero]
      ring
    · simp only [h0, hL, ↓reduceIte]
      ring

/-- Exact divided difference of `1 / x`: `divDiff r x (1 / x) = (-1)^r / ∏ j, x j`. -/
lemma divDiff_inv : ∀ (r : ℕ) (x : Fin (r + 1) → ℝ),
    Function.Injective x → (∀ j, x j ≠ 0) →
    divDiff r x (fun j => 1 / x j) = (-1 : ℝ) ^ r / ∏ j, x j
  | 0, x, _, _ => by
    simp [divDiff]
  | r + 1, x, hinj, hnz => by
    rw [divDiff_succ r x (fun j => 1 / x j) hinj]
    have ih1 := divDiff_inv r (fun i => x i.succ)
      (hinj.comp (Fin.succ_injective _)) (fun i => hnz i.succ)
    have ih2 := divDiff_inv r (fun i => x i.castSucc)
      (hinj.comp (Fin.castSucc_injective _)) (fun i => hnz i.castSucc)
    rw [ih1, ih2]
    have hprod1 : ∏ j : Fin (r + 2), x j = x 0 * ∏ i : Fin (r + 1), x i.succ :=
      Fin.prod_univ_succ x
    have hprod2 : ∏ j : Fin (r + 2), x j = (∏ i : Fin (r + 1), x i.castSucc) * x (Fin.last (r + 1)) :=
      Fin.prod_univ_castSucc x
    have hPne : ∏ j : Fin (r + 2), x j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hnz j
    have hP1ne : ∏ i : Fin (r + 1), x i.succ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hnz i.succ
    have hP2ne : ∏ i : Fin (r + 1), x i.castSucc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hnz i.castSucc
    have hne0L : x (Fin.last (r + 1)) - x 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (Fin.last_pos.ne'))
    field_simp [hPne, hP1ne, hP2ne, hne0L]
    have hgoal : ((∏ i : Fin (r + 1), x i.castSucc) - (∏ i : Fin (r + 1), x i.succ)) *
        (∏ j : Fin (r + 2), x j) =
        -((∏ i : Fin (r + 1), x i.succ) * (∏ i : Fin (r + 1), x i.castSucc) *
          (x (Fin.last (r + 1)) - x 0)) := by
      calc ((∏ i : Fin (r + 1), x i.castSucc) - (∏ i : Fin (r + 1), x i.succ)) * (∏ j : Fin (r + 2), x j)
          = (∏ i : Fin (r + 1), x i.castSucc) * (∏ j : Fin (r + 2), x j) -
            (∏ i : Fin (r + 1), x i.succ) * (∏ j : Fin (r + 2), x j) := sub_mul _ _ _
        _ = (∏ i : Fin (r + 1), x i.castSucc) * (x 0 * ∏ i : Fin (r + 1), x i.succ) -
            (∏ i : Fin (r + 1), x i.succ) * ((∏ i : Fin (r + 1), x i.castSucc) * x (Fin.last (r + 1))) := by
              rw [← hprod1, ← hprod2]
        _ = -((∏ i : Fin (r + 1), x i.succ) * (∏ i : Fin (r + 1), x i.castSucc) *
              (x (Fin.last (r + 1)) - x 0)) := by ring
    calc (-1 : ℝ) ^ r * ((∏ i : Fin (r + 1), x i.castSucc) - (∏ i : Fin (r + 1), x i.succ)) *
            (∏ j : Fin (r + 2), x j)
        = (-1 : ℝ) ^ r * (((∏ i : Fin (r + 1), x i.castSucc) - (∏ i : Fin (r + 1), x i.succ)) *
            (∏ j : Fin (r + 2), x j)) := by ring
      _ = (-1 : ℝ) ^ r * -((∏ i : Fin (r + 1), x i.succ) * (∏ i : Fin (r + 1), x i.castSucc) *
            (x (Fin.last (r + 1)) - x 0)) := by rw [hgoal]
      _ = ((∏ i : Fin (r + 1), x i.succ) * (∏ i : Fin (r + 1), x i.castSucc)) *
            (x (Fin.last (r + 1)) - x 0) * (-1 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring

lemma divDiff_n_div (r : ℕ) (n : ℝ) (x : Fin (r + 1) → ℝ)
    (hinj : Function.Injective x) (hnz : ∀ j, x j ≠ 0) :
    divDiff r x (fun j => n / x j) = (-1 : ℝ) ^ r * n / ∏ j, x j := by
  have h := divDiff_const_mul r n x (fun j => 1 / x j)
  simp only [mul_one_div] at h
  rw [h, divDiff_inv r x hinj hnz]
  ring

/-- The degree-`r` coefficient of `Lagrange.basis univ x j` is `(∏ i ≠ j, (x j - x i))⁻¹`. -/
lemma coeff_lagrange_basis (r : ℕ) (x : Fin (r + 1) → ℝ) (j : Fin (r + 1)) :
    (Lagrange.basis Finset.univ x j).coeff r =
      (∏ i ∈ Finset.univ.erase j, (x j - x i))⁻¹ := by
  have hcard : (Finset.univ.erase j).card = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    omega
  have hbasis : Lagrange.basis Finset.univ x j =
      Polynomial.C (∏ i ∈ Finset.univ.erase j, (x j - x i))⁻¹ *
        ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x i)) := by
    rw [Lagrange.basis]
    simp only [Lagrange.basisDivisor]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← map_prod, Finset.prod_inv_distrib]
  rw [hbasis, Polynomial.coeff_C_mul]
  have hmonic : (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)
  have hndeg : (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x i))).natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (x i))]
    simp [hcard]
  have hcoeff1 : (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x i))).coeff r = 1 := by
    have hlc := hmonic.leadingCoeff
    rw [Polynomial.leadingCoeff, hndeg] at hlc
    exact hlc
  rw [hcoeff1, mul_one]

/-- Divided difference of order `r` vanishes on any polynomial of degree `< r`. -/
lemma divDiff_poly_eq_zero (r : ℕ) (x : Fin (r + 1) → ℝ) (hinj : Function.Injective x)
    (P : Polynomial ℝ) (hdeg : P.degree < r) :
    divDiff r x (fun j => P.eval (x j)) = 0 := by
  have hdeg' : P.degree < (Finset.univ : Finset (Fin (r + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_trans hdeg (by norm_cast; omega)
  have hinterp := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (r + 1))))
    (v := x) (Set.injOn_of_injective hinj) (f := P) hdeg'
  have hcoeff : (Lagrange.interpolate Finset.univ x (fun j => P.eval (x j))).coeff r =
      divDiff r x (fun j => P.eval (x j)) := by
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    unfold divDiff
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul, coeff_lagrange_basis, div_eq_mul_inv]
  rw [← hcoeff, ← hinterp]
  exact Polynomial.coeff_eq_zero_of_degree_lt hdeg

/-- If `P` has degree `< r` and agrees with `y` on `x_0, ..., x_{r-1}`, then the divided
difference on `(x_0, ..., x_{r-1}, u)` with values `(y_0, ..., y_{r-1}, y_u)` collapses to
a single term `(y_u - P(u)) / ∏ i, (u - x_i)`. -/
lemma divDiff_snoc_of_interp (r : ℕ) (x y : Fin r → ℝ) (u y_u : ℝ)
    (hinj : Function.Injective (Fin.snoc x u : Fin (r + 1) → ℝ))
    (P : Polynomial ℝ) (hdeg : P.degree < r)
    (hagree : ∀ i : Fin r, P.eval (x i) = y i) :
    divDiff r (Fin.snoc x u : Fin (r + 1) → ℝ) (Fin.snoc y y_u : Fin (r + 1) → ℝ) =
      (y_u - P.eval u) / ∏ i : Fin r, (u - x i) := by
  let x' : Fin (r + 1) → ℝ := Fin.snoc x u
  let y' : Fin (r + 1) → ℝ := Fin.snoc y y_u
  have hP0 := divDiff_poly_eq_zero r x' hinj P hdeg
  have hsub : divDiff r x' y' = divDiff r x' (fun j => y' j - P.eval (x' j)) := by
    rw [divDiff_sub, hP0, sub_zero]
  rw [hsub]
  unfold divDiff
  rw [Fin.sum_univ_castSucc]
  have hzero : ∑ i : Fin r,
      (y' i.castSucc - P.eval (x' i.castSucc)) /
        ∏ k ∈ univ.erase i.castSucc, (x' i.castSucc - x' k) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [x', y', Fin.snoc_castSucc, hagree i]
  rw [hzero, zero_add]
  simp only [x', y', Fin.snoc_last]
  congr 1
  symm
  refine Finset.prod_bij (fun k _ => Fin.castSucc k) ?_ ?_ ?_ ?_
  · intro k _
    exact mem_erase.mpr ⟨Fin.castSucc_ne_last k, mem_univ _⟩
  · intro a _ b _ hab; exact Fin.castSucc_injective _ hab
  · intro b hb
    simp only [mem_erase, mem_univ, and_true] at hb
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
    exact ⟨k, mem_univ _, rfl⟩
  · intro k _; simp [Fin.snoc_castSucc]

/-- Product over all ordered pairs `a < b` of `(x b - x a)` is divisible by
`∏_{i ≠ j} |x j - x i|` for each `j`, and is bounded by `(x_max - x_min)^(r*(r-1)/2)`. -/
lemma prod_pairs_dvd_erase (r : ℕ) (x : Fin r → ℕ) (hmono : StrictMono x) (j : Fin r) :
    (∏ i ∈ Finset.univ.erase j, (if x i < x j then x j - x i else x i - x j)) ∣
      ∏ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2),
        (x p.2 - x p.1) := by
  let S := (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)
  let S_j := S.filter (fun p => p.1 = j ∨ p.2 = j)
  have hsub : S_j ⊆ S := Finset.filter_subset _ _
  have hdvd : (∏ p ∈ S_j, (x p.2 - x p.1)) ∣ (∏ p ∈ S, (x p.2 - x p.1)) :=
    Finset.prod_dvd_prod_of_subset S_j S _ hsub
  suffices heq : (∏ i ∈ Finset.univ.erase j, (if x i < x j then x j - x i else x i - x j)) =
      ∏ p ∈ S_j, (x p.2 - x p.1) by
    rw [heq]; exact hdvd
  refine Finset.prod_bij (fun i _ => if i < j then (i, j) else (j, i)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_erase, mem_univ, and_true] at hi
    simp only [S_j, S, mem_filter, mem_univ, true_and]
    by_cases hlt : i < j
    · simp [hlt]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi)
      simp [hlt, hgt]
  · intro a ha b hb hab
    simp only [mem_erase, mem_univ, and_true] at ha hb
    by_cases h1 : a < j <;> by_cases h2 : b < j
    · simp [h1, h2] at hab; exact hab
    · simp [h1, h2] at hab; exact (ha hab.1).elim
    · simp [h1, h2] at hab; exact (hb hab.1.symm).elim
    · simp [h1, h2] at hab; exact hab
  · intro p hp
    simp only [S_j, S, mem_filter, mem_univ, true_and] at hp
    rcases hp with ⟨hlt, h1 | h2⟩
    · subst h1
      refine ⟨p.2, mem_erase.mpr ⟨hlt.ne', mem_univ _⟩, ?_⟩
      simp [not_lt.mpr hlt.le]
    · subst h2
      refine ⟨p.1, mem_erase.mpr ⟨hlt.ne, mem_univ _⟩, ?_⟩
      simp [hlt]
  · intro i hi
    simp only [mem_erase, mem_univ, and_true] at hi
    by_cases hlt : i < j
    · simp [hlt, hmono hlt]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi)
      have hxgt : ¬ x i < x j := not_lt.mpr (hmono hgt).le
      simp [hlt, hxgt]

lemma card_ordered_pairs (r : ℕ) :
    ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)).card =
      r * (r - 1) / 2 := by
  have h1 : ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)).card =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin r))).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin r))) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [mem_filter, mem_univ, true_and] at hp1 hp2
      have hmin1 : ({p1.1, p1.2} : Finset (Fin r)).min' (by simp) = p1.1 := by
        simp [min_eq_left hp1.le]
      have hmax1 : ({p1.1, p1.2} : Finset (Fin r)).max' (by simp) = p1.2 := by
        simp [max_eq_right hp1.le]
      have hmin2 : ({p2.1, p2.2} : Finset (Fin r)).min' (by simp) = p2.1 := by
        simp [min_eq_left hp2.le]
      have hmax2 : ({p2.1, p2.2} : Finset (Fin r)).max' (by simp) = p2.2 := by
        simp [max_eq_right hp2.le]
      ext
      · rw [← hmin1, ← hmin2]; simp [heq]
      · rw [← hmax1, ← hmax2]; simp [heq]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

/-- Rational denominator bound for a polynomial `P` of degree `< r` that takes rational
values `v_j / w_j` at strictly increasing integers `x_0 < ... < x_{r-1}`. -/
lemma poly_denom_bound (r : ℕ) (hr : 1 ≤ r) (x v w : Fin r → ℕ)
    (hmono : StrictMono x) (hwpos : ∀ j, 1 ≤ w j)
    (W : ℝ) (hW : ∀ j, (w j : ℝ) ≤ W)
    (P : Polynomial ℝ) (hdeg : P.degree < r)
    (hval : ∀ j : Fin r, P.eval (x j : ℝ) = (v j : ℝ) / (w j : ℝ)) :
    ∃ D : ℕ, 1 ≤ D ∧
      (∀ a : ℕ, ∃ m : ℤ, (D : ℝ) * P.eval (a : ℝ) = (m : ℝ)) ∧
      (D : ℝ) ≤ W ^ r * ((x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ : ℕ) : ℝ) ^ (r * (r - 1) / 2) := by
  let S := (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)
  let V : ℕ := ∏ p ∈ S, (x p.2 - x p.1)
  let Wprod : ℕ := ∏ j : Fin r, w j
  let D : ℕ := Wprod * V
  have hWpos : 1 ≤ Wprod := by
    have : 0 < Wprod := Finset.prod_pos fun j _ => hwpos j
    omega
  have hVpos : 1 ≤ V := by
    have : 0 < V := Finset.prod_pos fun p hp => by
      simp only [S, mem_filter, mem_univ, true_and] at hp
      exact Nat.sub_pos_of_lt (hmono hp)
    omega
  have hDpos : 1 ≤ D := Nat.mul_pos hWpos hVpos
  refine ⟨D, hDpos, ?_, ?_⟩
  · have hinj : Function.Injective (fun j : Fin r => (x j : ℝ)) :=
      Nat.cast_injective.comp hmono.injective
    have hdeg' : P.degree < (Finset.univ : Finset (Fin r)).card := by
      simpa using hdeg
    have hinterp := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin r)))
      (v := fun j => (x j : ℝ)) (Set.injOn_of_injective hinj) (f := P) hdeg'
    intro a
    rw [hinterp, Lagrange.interpolate_apply]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Finset.mul_sum]
    suffices hterm : ∀ j : Fin r, ∃ m : ℤ,
        (D : ℝ) * (P.eval (x j : ℝ) * (Lagrange.basis Finset.univ (fun i => (x i : ℝ)) j).eval (a : ℝ)) =
          (m : ℝ) by
      choose f hf using hterm
      refine ⟨∑ j : Fin r, f j, ?_⟩
      push_cast
      exact Finset.sum_congr rfl fun j _ => hf j
    intro j
    rw [hval j]
    have heval_basis : (Lagrange.basis Finset.univ (fun i => (x i : ℝ)) j).eval (a : ℝ) =
        (∏ i ∈ Finset.univ.erase j, ((a : ℝ) - (x i : ℝ))) /
          ∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ)) := by
      rw [Lagrange.basis, Polynomial.eval_prod]
      simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_inv_mul]
    rw [heval_basis]
    have hwdvd : w j ∣ Wprod := Finset.dvd_prod_of_mem w (Finset.mem_univ j)
    obtain ⟨w', hw'⟩ := hwdvd
    have hvdvd := prod_pairs_dvd_erase r x hmono j
    obtain ⟨v', hv'⟩ := hvdvd
    let negCnt := ((Finset.univ.erase j).filter (fun i => x j < x i)).card
    let numInt : ℤ := (-1 : ℤ) ^ negCnt * (w' : ℤ) * (v' : ℤ) * (v j : ℤ) *
      ∏ i ∈ Finset.univ.erase j, ((a : ℤ) - (x i : ℤ))
    refine ⟨numInt, ?_⟩
    have hdenom_sign : (∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ))) =
        (-1 : ℝ) ^ negCnt * ((∏ i ∈ Finset.univ.erase j,
          (if x i < x j then x j - x i else x i - x j) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      have hsplit : ∀ i ∈ Finset.univ.erase j,
          ((x j : ℝ) - (x i : ℝ)) =
            (if x j < x i then (-1 : ℝ) else 1) *
              ((if x i < x j then x j - x i else x i - x j : ℕ) : ℝ) := by
        intro i hi
        simp only [mem_erase, mem_univ, and_true] at hi
        rcases lt_or_gt_of_ne (hmono.injective.ne hi) with hlt | hgt
        · have hnot : ¬ x j < x i := not_lt.mpr hlt.le
          simp only [hnot, hlt, ↓reduceIte, one_mul, Nat.cast_sub hlt.le]
        · have hnot : ¬ x i < x j := not_lt.mpr hgt.le
          simp only [hgt, hnot, ↓reduceIte, Nat.cast_sub hgt.le]
          ring
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hw_ne : (w j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hwpos j; omega)
    have hE_ne : ((∏ i ∈ Finset.univ.erase j,
        (if x i < x j then x j - x i else x i - x j) : ℕ) : ℝ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
      simp only [mem_erase, mem_univ, and_true] at hi
      rcases lt_or_gt_of_ne (hmono.injective.ne hi) with hlt | hgt
      · simp only [hlt, ↓reduceIte]; omega
      · have hnot : ¬ x i < x j := not_lt.mpr hgt.le
        simp only [hnot, ↓reduceIte]; omega
    have hsign_ne : (-1 : ℝ) ^ negCnt ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hdenom_sign]
    have hD_eq : (D : ℝ) = ((w j : ℝ) * (w' : ℝ)) *
        (((∏ i ∈ Finset.univ.erase j, (if x i < x j then x j - x i else x i - x j) : ℕ) : ℝ) *
          (v' : ℝ)) := by
      change ((Wprod * V : ℕ) : ℝ) = _
      rw [hw']
      dsimp only [V, S]
      rw [hv']
      push_cast
      ring
    rw [hD_eq]
    have hcast : (numInt : ℝ) = (-1 : ℝ) ^ negCnt * (w' : ℝ) * (v' : ℝ) * (v j : ℝ) *
        ∏ i ∈ Finset.univ.erase j, ((a : ℝ) - (x i : ℝ)) := by
      simp only [numInt]
      push_cast
      rfl
    rw [hcast]
    field_simp [hw_ne, hE_ne, hsign_ne]
    have hsq : (-1 : ℝ) ^ negCnt * (-1 : ℝ) ^ negCnt = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (w' : ℝ) * (v' : ℝ) * (v j : ℝ) *
      (∏ i ∈ Finset.univ.erase j, ((a : ℝ) - (x i : ℝ))) * (-hsq)
  · have hWbound : (Wprod : ℝ) ≤ W ^ r := by
      rw [Nat.cast_prod]
      calc ∏ j : Fin r, (w j : ℝ) ≤ ∏ _j : Fin r, W :=
            Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) (fun j _ => hW j)
        _ = W ^ r := by simp
    have hVbound : (V : ℝ) ≤ ((x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ : ℕ) : ℝ) ^ (r * (r - 1) / 2) := by
      rw [Nat.cast_prod]
      calc ∏ p ∈ S, ((x p.2 - x p.1 : ℕ) : ℝ)
          ≤ ∏ _p ∈ S, ((x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ : ℕ) : ℝ) := by
            refine Finset.prod_le_prod (fun p _ => Nat.cast_nonneg _) fun p hp => ?_
            simp only [S, mem_filter, mem_univ, true_and] at hp
            have hle1 : x ⟨0, by omega⟩ ≤ x p.1 :=
              hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
            have hle2 : x p.2 ≤ x ⟨r - 1, by omega⟩ :=
              hmono.monotone (show p.2 ≤ ⟨r - 1, by omega⟩ from Nat.le_sub_one_of_lt p.2.isLt)
            have hsub : x p.2 - x p.1 ≤ x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ := by omega
            exact_mod_cast hsub
        _ = ((x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ : ℕ) : ℝ) ^ S.card := by simp
        _ = ((x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ : ℕ) : ℝ) ^ (r * (r - 1) / 2) := by
            rw [card_ordered_pairs]
    change ((Wprod * V : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul hWbound hVbound (Nat.cast_nonneg _) (by
      have hW0 : 0 ≤ W := le_trans (Nat.cast_nonneg _) (hW ⟨0, by omega⟩)
      exact pow_nonneg hW0 r)

/-- Minimal positive integer denominator `q` of a polynomial `P` on `ℕ`. -/
noncomputable def hasIntDenom (P : Polynomial ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ ∀ a : ℕ, ∃ m : ℤ, (q : ℝ) * P.eval (a : ℝ) = (m : ℝ)

open Classical in
noncomputable def minDenom (P : Polynomial ℝ) (h : hasIntDenom P) : ℕ :=
  Nat.find h

lemma minDenom_pos (P : Polynomial ℝ) (h : hasIntDenom P) : 1 ≤ minDenom P h := by
  classical
  exact (Nat.find_spec h).1

lemma minDenom_spec (P : Polynomial ℝ) (h : hasIntDenom P) (a : ℕ) :
    ∃ m : ℤ, (minDenom P h : ℝ) * P.eval (a : ℝ) = (m : ℝ) := by
  classical
  exact (Nat.find_spec h).2 a

lemma minDenom_le (P : Polynomial ℝ) (h : hasIntDenom P) {D : ℕ}
    (hDpos : 1 ≤ D) (hD : ∀ a : ℕ, ∃ m : ℤ, (D : ℝ) * P.eval (a : ℝ) = (m : ℝ)) :
    minDenom P h ≤ D := by
  classical
  exact Nat.find_min' h ⟨hDpos, hD⟩


/-- Lower and upper bounds on `|divDiff r x (n / ·)|` when all `x j ∈ (k, 2k]`. -/
lemma abs_divDiff_n_div_bounds (r : ℕ) (n k : ℝ) (hn : 0 < n) (hk : 0 < k)
    (x : Fin (r + 1) → ℝ) (hinj : Function.Injective x)
    (hx : ∀ j, k < x j ∧ x j ≤ 2 * k) :
    n / (2 * k) ^ (r + 1) ≤ |divDiff r x (fun j => n / x j)| ∧
    |divDiff r x (fun j => n / x j)| ≤ n / k ^ (r + 1) := by
  have hpos : ∀ j, 0 < x j := fun j => lt_trans hk (hx j).1
  have hnz : ∀ j, x j ≠ 0 := fun j => (hpos j).ne'
  rw [divDiff_n_div r n x hinj hnz]
  have hPpos : 0 < ∏ j : Fin (r + 1), x j := Finset.prod_pos fun j _ => hpos j
  have habs : |(-1 : ℝ) ^ r * n / ∏ j : Fin (r + 1), x j| = n / ∏ j : Fin (r + 1), x j := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hn, abs_of_pos hPpos]
  rw [habs]
  have hP_le : ∏ j : Fin (r + 1), x j ≤ (2 * k) ^ (r + 1) := by
    calc ∏ j : Fin (r + 1), x j ≤ ∏ _j : Fin (r + 1), (2 * k) :=
          Finset.prod_le_prod (fun j _ => (hpos j).le) (fun j _ => (hx j).2)
      _ = (2 * k) ^ (r + 1) := by simp
  have hP_ge : k ^ (r + 1) ≤ ∏ j : Fin (r + 1), x j := by
    calc k ^ (r + 1) = ∏ _j : Fin (r + 1), k := by simp
      _ ≤ ∏ j : Fin (r + 1), x j :=
          Finset.prod_le_prod (fun _ _ => hk.le) (fun j _ => (hx j).1.le)
  constructor
  · exact div_le_div_of_nonneg_left hn.le hPpos hP_le
  · exact div_le_div_of_nonneg_left hn.le (pow_pos hk _) hP_ge

/-- Helper: cardinality of ordered pairs in `Fin (r + 1)` not touching `j` is `r * (r - 1) / 2`. -/
lemma card_ordered_pairs_not_touching (r : ℕ) (j : Fin (r + 1)) :
    (((Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter (fun p => p.1 < p.2)).filter
      (fun p => ¬ (p.1 = j ∨ p.2 = j))).card = r * (r - 1) / 2 := by
  let S := (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter (fun p => p.1 < p.2)
  have hS : S.card = (r + 1) * r / 2 := by
    simpa using card_ordered_pairs (r + 1)
  have hSj : (S.filter (fun p => p.1 = j ∨ p.2 = j)).card = r := by
    have hbij : (Finset.univ.erase j).card = (S.filter (fun p => p.1 = j ∨ p.2 = j)).card := by
      refine Finset.card_bij (fun i _ => if i < j then (i, j) else (j, i)) ?_ ?_ ?_
      · intro i hi
        simp only [mem_erase, mem_univ, and_true] at hi
        simp only [S, mem_filter, mem_univ, true_and]
        by_cases hlt : i < j
        · simp [hlt]
        · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi)
          simp [hlt, hgt]
      · intro a ha b hb hab
        simp only [mem_erase, mem_univ, and_true] at ha hb
        by_cases h1 : a < j <;> by_cases h2 : b < j
        · simp [h1, h2] at hab; exact hab
        · simp [h1, h2] at hab; exact (ha hab.1).elim
        · simp [h1, h2] at hab; exact (hb hab.1.symm).elim
        · simp [h1, h2] at hab; exact hab
      · intro p hp
        simp only [S, mem_filter, mem_univ, true_and] at hp
        rcases hp with ⟨hlt, h1 | h2⟩
        · subst h1
          exact ⟨p.2, mem_erase.mpr ⟨hlt.ne', mem_univ _⟩, by simp [not_lt.mpr hlt.le]⟩
        · subst h2
          exact ⟨p.1, mem_erase.mpr ⟨hlt.ne, mem_univ _⟩, by simp [hlt]⟩
    rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    omega
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.1 = j ∨ p.2 = j)
  rw [hSj, hS] at hsum
  have hnat : r + r * (r - 1) / 2 = (r + 1) * r / 2 := by
    cases r with
    | zero => simp
    | succ m =>
      have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * (m + 1 - 1) + 2 * (m + 1) := by
        simp only [Nat.add_sub_cancel]; ring
      rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), Nat.add_comm]
  dsimp only [S] at hsum
  omega

/-- Lemma 2.1 (Minor Arc Spacing, Huxley-Sargos Lemma 9):
If `x_0 < ... < x_r` in `(k, 2k]` have rational approximations `v_j / w_j` with `1 ≤ w_j ≤ W`,
`|n / x_j - v_j / w_j| ≤ δ`, and nonzero `r`-th divided difference `divDiff_q ≠ 0`, then
`1 ≤ W^(r+1) * (n / k^(r+1)) * h^(r*(r+1)/2) + (r+1) * W^(r+1) * δ * h^(r*(r-1)/2)`
where `h = x_r - x_0`. -/
lemma minor_arc_spacing (r : ℕ) (n k W δ : ℝ) (hn : 0 < n) (hk : 0 < k) (hW1 : 1 ≤ W) (hδ : 0 ≤ δ)
    (x v w : Fin (r + 1) → ℕ) (hmono : StrictMono x)
    (hwpos : ∀ j, 1 ≤ w j) (hwW : ∀ j, (w j : ℝ) ≤ W)
    (hxk : ∀ j, k < (x j : ℝ) ∧ (x j : ℝ) ≤ 2 * k)
    (happrox : ∀ j, |n / (x j : ℝ) - (v j : ℝ) / (w j : ℝ)| ≤ δ)
    (hne : divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ)) ≠ 0) :
    1 ≤ W ^ (r + 1) * (n / k ^ (r + 1)) * ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r + 1) / 2) +
      (r + 1 : ℝ) * W ^ (r + 1) * δ * ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r - 1) / 2) := by
  let S := (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter (fun p => p.1 < p.2)
  let V : ℕ := ∏ p ∈ S, (x p.2 - x p.1)
  let Wprod : ℕ := ∏ j : Fin (r + 1), w j
  have hWpos : 0 < Wprod := Finset.prod_pos fun j _ => hwpos j
  have hVpos : 0 < V := Finset.prod_pos fun p hp => by
    simp only [S, mem_filter, mem_univ, true_and] at hp
    exact Nat.sub_pos_of_lt (hmono hp)
  have hWbound : (Wprod : ℝ) ≤ W ^ (r + 1) := by
    rw [Nat.cast_prod]
    calc ∏ j : Fin (r + 1), (w j : ℝ) ≤ ∏ _j : Fin (r + 1), W :=
          Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) (fun j _ => hwW j)
      _ = W ^ (r + 1) := by simp
  have hVbound : (V : ℝ) ≤ ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r + 1) / 2) := by
    rw [Nat.cast_prod]
    calc ∏ p ∈ S, ((x p.2 - x p.1 : ℕ) : ℝ)
        ≤ ∏ _p ∈ S, ((x (Fin.last r) - x 0 : ℕ) : ℝ) := by
          refine Finset.prod_le_prod (fun p _ => Nat.cast_nonneg _) fun p hp => ?_
          simp only [S, mem_filter, mem_univ, true_and] at hp
          have h1 : x 0 ≤ x p.1 := hmono.monotone (Fin.zero_le p.1)
          have h2 : x p.2 ≤ x (Fin.last r) := hmono.monotone (Fin.le_last p.2)
          have hsub : x p.2 - x p.1 ≤ x (Fin.last r) - x 0 := by omega
          exact_mod_cast hsub
      _ = ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ S.card := by simp
      _ = ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r + 1) / 2) := by
          have hSc : S.card = (r + 1) * r / 2 := by simpa using card_ordered_pairs (r + 1)
          rw [hSc, Nat.mul_comm]
  -- Show (Wprod * V : ℝ) * divDiff_q is a nonzero integer, hence ≥ 1 in abs value
  have hint : ∃ M : ℤ, (Wprod : ℝ) * (V : ℝ) *
      divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ)) = (M : ℝ) := by
    unfold divDiff
    rw [Finset.mul_sum]
    suffices hterm : ∀ j : Fin (r + 1), ∃ m : ℤ,
        (Wprod : ℝ) * (V : ℝ) * (((v j : ℝ) / (w j : ℝ)) /
          ∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ))) = (m : ℝ) by
      choose f hf using hterm
      refine ⟨∑ j : Fin (r + 1), f j, ?_⟩
      push_cast
      exact Finset.sum_congr rfl fun j _ => hf j
    intro j
    obtain ⟨w', hw'⟩ := Finset.dvd_prod_of_mem w (Finset.mem_univ j)
    obtain ⟨v', hv'⟩ := prod_pairs_dvd_erase (r + 1) x hmono j
    let negCnt := ((Finset.univ.erase j).filter (fun i => x j < x i)).card
    refine ⟨(-1 : ℤ) ^ negCnt * (w' : ℤ) * (v' : ℤ) * (v j : ℤ), ?_⟩
    have hdenom_sign : (∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ))) =
        (-1 : ℝ) ^ negCnt * ((∏ i ∈ Finset.univ.erase j,
          (if x i < x j then x j - x i else x i - x j) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      have hsplit : ∀ i ∈ Finset.univ.erase j,
          ((x j : ℝ) - (x i : ℝ)) =
            (if x j < x i then (-1 : ℝ) else 1) *
              ((if x i < x j then x j - x i else x i - x j : ℕ) : ℝ) := by
        intro i hi
        simp only [mem_erase, mem_univ, and_true] at hi
        rcases lt_or_gt_of_ne (hmono.injective.ne hi) with hlt | hgt
        · have hnot : ¬ x j < x i := not_lt.mpr hlt.le
          simp only [hnot, hlt, ↓reduceIte, one_mul, Nat.cast_sub hlt.le]
        · have hnot : ¬ x i < x j := not_lt.mpr hgt.le
          simp only [hgt, hnot, ↓reduceIte, Nat.cast_sub hgt.le]; ring
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hw_ne : (w j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hwpos j; omega)
    have hE_ne : ((∏ i ∈ Finset.univ.erase j,
        (if x i < x j then x j - x i else x i - x j) : ℕ) : ℝ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
      simp only [mem_erase, mem_univ, and_true] at hi
      rcases lt_or_gt_of_ne (hmono.injective.ne hi) with hlt | hgt
      · simp only [hlt, ↓reduceIte]; omega
      · have hnot : ¬ x i < x j := not_lt.mpr hgt.le
        simp only [hnot, ↓reduceIte]; omega
    have hsign_ne : (-1 : ℝ) ^ negCnt ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hdenom_sign]
    have hW_eq : (Wprod : ℝ) = (w j : ℝ) * (w' : ℝ) := by
      change ((∏ i : Fin (r + 1), w i : ℕ) : ℝ) = _
      rw [hw']; push_cast; rfl
    have hV_eq : (V : ℝ) = ((∏ i ∈ Finset.univ.erase j,
        (if x i < x j then x j - x i else x i - x j) : ℕ) : ℝ) * (v' : ℝ) := by
      dsimp only [V, S]; rw [hv']; push_cast; rfl
    rw [hW_eq, hV_eq]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    field_simp [hw_ne, hE_ne, hsign_ne]
    have hsq : (-1 : ℝ) ^ negCnt * (-1 : ℝ) ^ negCnt = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (w' : ℝ) * (v' : ℝ) * (v j : ℝ) * (-hsq)
  obtain ⟨M, hM⟩ := hint
  have hMne : M ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hM
    have hWne : (Wprod : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hWpos.ne'
    have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hVpos.ne'
    exact hne (by
      have := mul_eq_zero.mp hM
      rcases this with h1 | h2
      · exact absurd (mul_eq_zero.mp h1) (by push Not; exact ⟨hWne, hVne⟩)
      · exact h2)
  have h1le : (1 : ℝ) ≤ (Wprod : ℝ) * (V : ℝ) *
      |divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ))| := by
    have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by
      have : (1 : ℤ) ≤ |M| := Int.one_le_abs hMne
      exact_mod_cast this
    rw [← hM, abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr hWpos),
      abs_of_pos (Nat.cast_pos.mpr hVpos)] at hM1
    exact hM1
  -- Split divDiff_q = divDiff_f + divDiff_(q - f)
  have hsplit_dd : divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ)) =
      divDiff r (fun j => (x j : ℝ)) (fun j => n / (x j : ℝ)) +
      divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)) := by
    rw [← divDiff_add]
    congr 1; ext j; ring
  have htri : |divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ))| ≤
      |divDiff r (fun j => (x j : ℝ)) (fun j => n / (x j : ℝ))| +
      |divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ) - n / (x j : ℝ))| := by
    rw [hsplit_dd]; exact abs_add_le _ _
  have hterm1 : (Wprod : ℝ) * (V : ℝ) *
      |divDiff r (fun j => (x j : ℝ)) (fun j => n / (x j : ℝ))| ≤
      W ^ (r + 1) * (n / k ^ (r + 1)) * ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r + 1) / 2) := by
    have hdd := (abs_divDiff_n_div_bounds r n k hn hk (fun j => (x j : ℝ))
      (Nat.cast_injective.comp hmono.injective) hxk).2
    have h1 := mul_le_mul hWbound hVbound (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    have h2 := mul_le_mul h1 hdd (abs_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _)
      (pow_nonneg (Nat.cast_nonneg _) _))
    linarith
  have hterm2 : (Wprod : ℝ) * (V : ℝ) *
      |divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ) - n / (x j : ℝ))| ≤
      (r + 1 : ℝ) * W ^ (r + 1) * δ * ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r - 1) / 2) := by
    unfold divDiff
    have hsum_le : |∑ j : Fin (r + 1), ((v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)) /
        ∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ))| ≤
        ∑ j : Fin (r + 1), |((v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)) /
          ∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hmul_le : (Wprod : ℝ) * (V : ℝ) *
        |∑ j : Fin (r + 1), ((v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)) /
          ∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ))| ≤
        (Wprod : ℝ) * ∑ j : Fin (r + 1),
          (V : ℝ) * |((v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)) /
            ∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ))| := by
      rw [← Finset.mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    refine le_trans hmul_le ?_
    have hper : ∀ j : Fin (r + 1),
        (V : ℝ) * |((v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)) /
          ∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ))| ≤
        δ * ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r - 1) / 2) := by
      intro j
      rw [abs_div, Finset.abs_prod]
      -- V / ∏_{i≠j} |x j - x i| = ∏_{p ∈ S, p.1 ≠ j ∧ p.2 ≠ j} (x p.2 - x p.1)
      let S_j := S.filter (fun p => p.1 = j ∨ p.2 = j)
      let S_rem := S.filter (fun p => ¬ (p.1 = j ∨ p.2 = j))
      have hV_split : V = (∏ p ∈ S_j, (x p.2 - x p.1)) * (∏ p ∈ S_rem, (x p.2 - x p.1)) := by
        dsimp only [V, S_j, S_rem]
        exact (Finset.prod_filter_mul_prod_filter_not S (fun p => p.1 = j ∨ p.2 = j) _).symm
      have hSj_eq : (∏ p ∈ S_j, ((x p.2 - x p.1 : ℕ) : ℝ)) =
          ∏ i ∈ Finset.univ.erase j, |(x j : ℝ) - (x i : ℝ)| := by
        symm
        refine Finset.prod_bij (fun i _ => if i < j then (i, j) else (j, i)) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [mem_erase, mem_univ, and_true] at hi
          simp only [S_j, S, mem_filter, mem_univ, true_and]
          by_cases hlt : i < j
          · simp [hlt]
          · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi)
            simp [hlt, hgt]
        · intro a ha b hb hab
          simp only [mem_erase, mem_univ, and_true] at ha hb
          by_cases h1 : a < j <;> by_cases h2 : b < j
          · simp [h1, h2] at hab; exact hab
          · simp [h1, h2] at hab; exact (ha hab.1).elim
          · simp [h1, h2] at hab; exact (hb hab.1.symm).elim
          · simp [h1, h2] at hab; exact hab
        · intro p hp
          simp only [S_j, S, mem_filter, mem_univ, true_and] at hp
          rcases hp with ⟨hlt, h1 | h2⟩
          · subst h1
            exact ⟨p.2, mem_erase.mpr ⟨hlt.ne', mem_univ _⟩, by simp [not_lt.mpr hlt.le]⟩
          · subst h2
            exact ⟨p.1, mem_erase.mpr ⟨hlt.ne, mem_univ _⟩, by simp [hlt]⟩
        · intro i hi
          simp only [mem_erase, mem_univ, and_true] at hi
          by_cases hlt : i < j
          · have hxlt : x i < x j := hmono hlt
            simp only [hlt, ↓reduceIte, Nat.cast_sub hxlt.le]
            exact abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hxlt))
          · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi)
            have hxgt : x j < x i := hmono hgt
            simp only [hlt, ↓reduceIte, Nat.cast_sub hxgt.le]
            rw [abs_sub_comm]
            exact abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hxgt))
      have hSj_ne : (∏ i ∈ Finset.univ.erase j, |(x j : ℝ) - (x i : ℝ)|) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        simp only [mem_erase, mem_univ, and_true] at hi
        exact abs_ne_zero.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne (hmono.injective.ne hi.symm)))
      have hV_div : (V : ℝ) * (|(v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)| /
          ∏ i ∈ Finset.univ.erase j, |(x j : ℝ) - (x i : ℝ)|) =
          |(v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)| *
            ((∏ p ∈ S_rem, (x p.2 - x p.1) : ℕ) : ℝ) := by
        rw [hV_split, Nat.cast_mul, Nat.cast_prod, hSj_eq]
        field_simp [hSj_ne]
      rw [hV_div]
      have hrem_le : ((∏ p ∈ S_rem, (x p.2 - x p.1) : ℕ) : ℝ) ≤
          ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r - 1) / 2) := by
        rw [Nat.cast_prod]
        calc ∏ p ∈ S_rem, ((x p.2 - x p.1 : ℕ) : ℝ)
            ≤ ∏ _p ∈ S_rem, ((x (Fin.last r) - x 0 : ℕ) : ℝ) := by
              refine Finset.prod_le_prod (fun p _ => Nat.cast_nonneg _) fun p hp => ?_
              simp only [S_rem, S, mem_filter, mem_univ, true_and] at hp
              have h1 : x 0 ≤ x p.1 := hmono.monotone (Fin.zero_le p.1)
              have h2 : x p.2 ≤ x (Fin.last r) := hmono.monotone (Fin.le_last p.2)
              have hsub : x p.2 - x p.1 ≤ x (Fin.last r) - x 0 := by omega
              exact_mod_cast hsub
          _ = ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ S_rem.card := by simp
          _ = ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r - 1) / 2) := by
              rw [card_ordered_pairs_not_touching r j]
      have hdiff_le : |(v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)| ≤ δ := by
        rw [abs_sub_comm]; exact happrox j
      exact mul_le_mul hdiff_le hrem_le (Nat.cast_nonneg _) hδ
    have hsum_bound : ∑ j : Fin (r + 1),
        (V : ℝ) * |((v j : ℝ) / (w j : ℝ) - n / (x j : ℝ)) /
          ∏ i ∈ Finset.univ.erase j, ((x j : ℝ) - (x i : ℝ))| ≤
        (r + 1 : ℝ) * (δ * ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r - 1) / 2)) := by
      calc ∑ j : Fin (r + 1), _ ≤ ∑ _j : Fin (r + 1),
              (δ * ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r - 1) / 2)) :=
            Finset.sum_le_sum fun j _ => hper j
        _ = (r + 1 : ℝ) * (δ * ((x (Fin.last r) - x 0 : ℕ) : ℝ) ^ (r * (r - 1) / 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hfinal := mul_le_mul hWbound hsum_bound
      (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (pow_nonneg (by linarith) _)
    linarith
  have hmul_tri : (Wprod : ℝ) * (V : ℝ) *
      |divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ))| ≤
      (Wprod : ℝ) * (V : ℝ) * |divDiff r (fun j => (x j : ℝ)) (fun j => n / (x j : ℝ))| +
      (Wprod : ℝ) * (V : ℝ) * |divDiff r (fun j => (x j : ℝ)) (fun j => (v j : ℝ) / (w j : ℝ) - n / (x j : ℝ))| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left htri (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  linarith

/-- Lemma 2.2 (Proper Major Arc Extraction, Huxley-Sargos Lemma 5, calculus-free):
Given a polynomial `P` of degree `< r` and a finite set `A ⊆ ℕ` of positive integers where
`|n / u - P(u)| < δ`, there exists `A' ⊆ A` with `A.card ≤ (2 * r + 1) * A'.card` such that
`|n / x - P(x)| ≤ δ` on the entire real interval `[min A', max A']`. -/
lemma extract_proper_major_arc (r : ℕ) (hr : 1 ≤ r) (n δ : ℝ) (hn : 0 < n) (_hδ : 0 < δ)
    (P : Polynomial ℝ) (hdeg : P.degree < r) (A : Finset ℕ)
    (hA : ∀ u ∈ A, 0 < u ∧ |n / (u : ℝ) - P.eval (u : ℝ)| < δ) :
    ∃ A' : Finset ℕ, A' ⊆ A ∧ A.card ≤ (2 * r + 1) * A'.card ∧
      ∀ (hne : A'.Nonempty), ∀ x ∈ Set.Icc (A'.min' hne : ℝ) (A'.max' hne : ℝ),
        |n / x - P.eval x| ≤ δ := by
  classical
  let Q1 : Polynomial ℝ := Polynomial.X * (P + Polynomial.C δ) - Polynomial.C n
  let Q2 : Polynomial ℝ := Polynomial.X * (P - Polynomial.C δ) - Polynomial.C n
  have hQ1_ne : Q1 ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp [Q1] at this
    linarith
  have hQ2_ne : Q2 ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp [Q2] at this
    linarith
  have hP_ndeg : P.natDegree ≤ r - 1 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · have := Polynomial.degree_eq_natDegree hP0
      rw [this] at hdeg
      have : P.natDegree < r := by exact_mod_cast hdeg
      omega
  have hQ1_deg : Q1.natDegree ≤ r := by
    have h1 : (P + Polynomial.C δ).natDegree ≤ r - 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp [hP_ndeg]
    have h2 : (Polynomial.X * (P + Polynomial.C δ)).natDegree ≤ r := by
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      simp only [Polynomial.natDegree_X]; omega
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp [h2]
  have hQ2_deg : Q2.natDegree ≤ r := by
    have h1 : (P - Polynomial.C δ).natDegree ≤ r - 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp [hP_ndeg]
    have h2 : (Polynomial.X * (P - Polynomial.C δ)).natDegree ≤ r := by
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      simp only [Polynomial.natDegree_X]; omega
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp [h2]
  let R : Finset ℝ := Q1.roots.toFinset ∪ Q2.roots.toFinset
  have hR_card : R.card ≤ 2 * r := by
    have h1 : Q1.roots.toFinset.card ≤ r :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' Q1) hQ1_deg)
    have h2 : Q2.roots.toFinset.card ≤ r :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' Q2) hQ2_deg)
    exact le_trans (Finset.card_union_le _ _) (by omega)
  let idx : ℕ → Fin (R.card + 1) := fun u =>
    ⟨(R.filter (fun z => z < (u : ℝ))).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  -- Pigeonhole over Fin (R.card + 1)
  have hpigeon : ∃ c : Fin (R.card + 1), A.card ≤ (R.card + 1) * (A.filter (fun u => idx u = c)).card := by
    by_contra h
    push Not at h
    have hsum : ∑ c : Fin (R.card + 1), (A.filter (fun u => idx u = c)).card = A.card :=
      (Finset.card_eq_sum_card_fiberwise (f := idx) (s := A) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hlt2 : ∑ c : Fin (R.card + 1), (R.card + 1) * (A.filter (fun u => idx u = c)).card <
        ∑ _c : Fin (R.card + 1), A.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun c _ => h c)
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt2
    exact lt_irrefl _ hlt2
  obtain ⟨c, hc⟩ := hpigeon
  let A' := A.filter (fun u => idx u = c)
  refine ⟨A', Finset.filter_subset _ _, le_trans hc (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  intro hne x hx
  let a := A'.min' hne
  let b := A'.max' hne
  have ha_mem : a ∈ A' := Finset.min'_mem A' hne
  have hb_mem : b ∈ A' := Finset.max'_mem A' hne
  have haA : a ∈ A := (Finset.mem_filter.mp ha_mem).1
  have hbA : b ∈ A := (Finset.mem_filter.mp hb_mem).1
  have ha_idx : idx a = c := (Finset.mem_filter.mp ha_mem).2
  have hb_idx : idx b = c := (Finset.mem_filter.mp hb_mem).2
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (hA a haA).1
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le ha_pos hx.1
  -- Show no root z ∈ R lies in [a, b]
  have hno_root : ∀ y ∈ Set.Icc (a : ℝ) (b : ℝ), y ∉ R := by
    intro y hy hyR
    have ha_notR : (a : ℝ) ∉ R := by
      intro hmem
      simp only [R, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hQ1_ne,
        Polynomial.mem_roots hQ2_ne, Polynomial.IsRoot.def] at hmem
      have habs := abs_lt.mp (hA a haA).2
      rcases hmem with h1 | h2
      · simp only [Q1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_C] at h1
        have : n / (a : ℝ) - P.eval (a : ℝ) = δ := by field_simp [ha_pos.ne']; linarith
        linarith
      · simp only [Q2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_sub, Polynomial.eval_C] at h2
        have : n / (a : ℝ) - P.eval (a : ℝ) = -δ := by field_simp [ha_pos.ne']; linarith
        linarith
    have hb_notR : (b : ℝ) ∉ R := by
      intro hmem
      simp only [R, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hQ1_ne,
        Polynomial.mem_roots hQ2_ne, Polynomial.IsRoot.def] at hmem
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (hA b hbA).1
      have habs := abs_lt.mp (hA b hbA).2
      rcases hmem with h1 | h2
      · simp only [Q1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_C] at h1
        have : n / (b : ℝ) - P.eval (b : ℝ) = δ := by field_simp [hb_pos.ne']; linarith
        linarith
      · simp only [Q2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_sub, Polynomial.eval_C] at h2
        have : n / (b : ℝ) - P.eval (b : ℝ) = -δ := by field_simp [hb_pos.ne']; linarith
        linarith
    have hlt_a : (a : ℝ) < y := lt_of_le_of_ne hy.1 (fun h => ha_notR (h ▸ hyR))
    have hlt_b : y < (b : ℝ) := lt_of_le_of_ne hy.2 (fun h => hb_notR (h ▸ hyR))
    have hsub : R.filter (fun z => z < (a : ℝ)) ⊂ R.filter (fun z => z < (b : ℝ)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 (lt_trans hlt_a hlt_b)⟩
      · have hyin : y ∈ R.filter (fun z => z < (b : ℝ)) := Finset.mem_filter.mpr ⟨hyR, hlt_b⟩
        rw [← heq, Finset.mem_filter] at hyin
        linarith [hyin.2]
    have hcard_lt := Finset.card_lt_card hsub
    have hcard_eq : (R.filter (fun z => z < (a : ℝ))).card = (R.filter (fun z => z < (b : ℝ))).card := by
      have := congrArg Fin.val (ha_idx.trans hb_idx.symm)
      exact this
    omega
  -- Q1(a) > 0 and Q1 never vanishes on [a, b], so Q1(x) > 0; similarly Q2(x) < 0
  have ha_abs := abs_lt.mp (hA a haA).2
  have hQ1_a : 0 < Q1.eval (a : ℝ) := by
    simp only [Q1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C]
    have hmul : n - (a : ℝ) * P.eval (a : ℝ) < (a : ℝ) * δ := by
      have := mul_lt_mul_of_pos_left ha_abs.2 ha_pos
      rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne'] at this
      exact this
    linarith
  have hQ2_a : Q2.eval (a : ℝ) < 0 := by
    simp only [Q2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_C]
    have hmul : -(a : ℝ) * δ < n - (a : ℝ) * P.eval (a : ℝ) := by
      have := mul_lt_mul_of_pos_left ha_abs.1 ha_pos
      rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne'] at this
      linarith
    linarith
  have hQ1_x : 0 < Q1.eval x := by
    by_contra hle
    push Not at hle
    have h0mem : (0 : ℝ) ∈ Set.Icc (Q1.eval x) (Q1.eval (a : ℝ)) := ⟨hle, hQ1_a.le⟩
    have hivt := intermediate_value_Icc' hx.1 Q1.continuous.continuousOn h0mem
    obtain ⟨y, hyI, hy0⟩ := hivt
    have hyab : y ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨hyI.1, le_trans hyI.2 hx.2⟩
    have hyR : y ∈ R := by
      simp only [R, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hQ1_ne,
        Polynomial.IsRoot.def]
      exact Or.inl hy0
    exact hno_root y hyab hyR
  have hQ2_x : Q2.eval x < 0 := by
    by_contra hge
    push Not at hge
    have h0mem : (0 : ℝ) ∈ Set.Icc (Q2.eval (a : ℝ)) (Q2.eval x) := ⟨hQ2_a.le, hge⟩
    have hivt := intermediate_value_Icc hx.1 Q2.continuous.continuousOn h0mem
    obtain ⟨y, hyI, hy0⟩ := hivt
    have hyab : y ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨hyI.1, le_trans hyI.2 hx.2⟩
    have hyR : y ∈ R := by
      simp only [R, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hQ2_ne,
        Polynomial.IsRoot.def]
      exact Or.inr hy0
    exact hno_root y hyab hyR
  simp only [Q1, Q2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_C] at hQ1_x hQ2_x
  rw [abs_le]
  constructor
  · have : -δ * x ≤ n - x * P.eval x := by linarith
    have := div_le_div_of_nonneg_right this hx_pos.le
    rw [mul_div_cancel_right₀ _ hx_pos.ne', sub_div, mul_div_cancel_left₀ _ hx_pos.ne'] at this
    exact this
  · have : n - x * P.eval x ≤ δ * x := by linarith
    have := div_le_div_of_nonneg_right this hx_pos.le
    rw [mul_div_cancel_right₀ _ hx_pos.ne', sub_div, mul_div_cancel_left₀ _ hx_pos.ne'] at this
    exact this

/-- Lemma 2.3 (Proper Major Arc Length Bound, Huxley-Sargos Lemma 7(1)):
If `|n / x - P(x)| ≤ δ` on `[a, b] ⊆ (k, 2k]` with `deg P < r`, then
`b - a ≤ (2 * r) * (δ * (2 * k)^(r + 1) / n)^(1 / r)`. -/
lemma proper_arc_length_bound (r : ℕ) (hr : 1 ≤ r) (n k δ a b : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hδ : 0 < δ)
    (P : Polynomial ℝ) (hdeg : P.degree < r)
    (ha : k < a) (hab : a ≤ b) (hb : b ≤ 2 * k)
    (harc : ∀ x ∈ Set.Icc a b, |n / x - P.eval x| ≤ δ) :
    b - a ≤ (2 * r : ℝ) * (δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / r) := by
  by_cases heq : a = b
  · subst heq; simp only [sub_self]
    positivity
  have hℓpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
  let ℓ := b - a
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let α : Fin (r + 1) → ℝ := fun j => a + (j.val : ℝ) * ℓ / (r : ℝ)
  have hα_mono : StrictMono α := by
    intro i j hij
    dsimp only [α]
    have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have : (i.val : ℝ) * ℓ / (r : ℝ) < (j.val : ℝ) * ℓ / (r : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this hℓpos) hrpos
    linarith
  have hα_Icc : ∀ j, α j ∈ Set.Icc a b := by
    intro j
    dsimp only [α]
    constructor
    · have : 0 ≤ (j.val : ℝ) * ℓ / (r : ℝ) := by positivity
      linarith
    · have hjle : (j.val : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
      have : (j.val : ℝ) * ℓ / (r : ℝ) ≤ ℓ := by
        rw [div_le_iff₀ hrpos]; nlinarith
      linarith
  have hα_k : ∀ j, k < α j ∧ α j ≤ 2 * k := fun j =>
    ⟨lt_of_lt_of_le ha (hα_Icc j).1, le_trans (hα_Icc j).2 hb⟩
  -- Lower bound: |divDiff r α (f - P)| = |divDiff r α f| ≥ n / (2k)^(r+1)
  have hlb : n / (2 * k) ^ (r + 1) ≤ |divDiff r α (fun j => n / α j - P.eval (α j))| := by
    rw [divDiff_sub, divDiff_poly_eq_zero r α hα_mono.injective P hdeg, sub_zero]
    exact (abs_divDiff_n_div_bounds r n k hn hk α hα_mono.injective hα_k).1
  -- Upper bound: |divDiff r α (f - P)| ≤ (r + 1) * δ / (ℓ / r)^r
  have hub : |divDiff r α (fun j => n / α j - P.eval (α j))| ≤
      (r + 1 : ℝ) * δ / (ℓ / (r : ℝ)) ^ r := by
    unfold divDiff
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ j : Fin (r + 1), |(n / α j - P.eval (α j)) / ∏ i ∈ univ.erase j, (α j - α i)|
        ≤ ∑ _j : Fin (r + 1), (δ / (ℓ / (r : ℝ)) ^ r) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_div, Finset.abs_prod]
          have hnum : |n / α j - P.eval (α j)| ≤ δ := harc (α j) (hα_Icc j)
          have hden : (ℓ / (r : ℝ)) ^ r ≤ ∏ i ∈ univ.erase j, |α j - α i| := by
            have hcard : (univ.erase j).card = r := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
            calc (ℓ / (r : ℝ)) ^ r = ∏ _i ∈ univ.erase j, (ℓ / (r : ℝ)) := by
                  rw [Finset.prod_const, hcard]
              _ ≤ ∏ i ∈ univ.erase j, |α j - α i| := by
                  refine Finset.prod_le_prod (fun _ _ => by positivity) fun i hi => ?_
                  simp only [mem_erase, mem_univ, and_true] at hi
                  have hdiff : α j - α i = ((j.val : ℝ) - (i.val : ℝ)) * (ℓ / (r : ℝ)) := by
                    dsimp only [α]; ring
                  rw [hdiff, abs_mul, abs_of_pos (div_pos hℓpos hrpos)]
                  have hge1 : (1 : ℝ) ≤ |(j.val : ℝ) - (i.val : ℝ)| := by
                    have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
                      have : j.val + 1 ≤ i.val := hlt
                      have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast this
                      linarith
                    · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
                      have : i.val + 1 ≤ j.val := hgt
                      have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast this
                      linarith
                  nlinarith [div_pos hℓpos hrpos]
          exact div_le_div₀ hδ.le hnum (pow_pos (div_pos hℓpos hrpos) r) hden
      _ = (r + 1 : ℝ) * δ / (ℓ / (r : ℝ)) ^ r := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  -- Combine hlb and hub: (ℓ / r)^r ≤ (r + 1) * δ * (2k)^(r+1) / n ≤ 2^r * δ * (2k)^(r+1) / n
  have hcomb : (ℓ / (r : ℝ)) ^ r ≤ (2 : ℝ) ^ r * (δ * (2 * k) ^ (r + 1) / n) := by
    have h1 : n / (2 * k) ^ (r + 1) ≤ (r + 1 : ℝ) * δ / (ℓ / (r : ℝ)) ^ r := le_trans hlb hub
    have h2 : (ℓ / (r : ℝ)) ^ r ≤ (r + 1 : ℝ) * (δ * (2 * k) ^ (r + 1) / n) := by
      have hden1 : 0 < (2 * k) ^ (r + 1) := by positivity
      have hden2 : 0 < (ℓ / (r : ℝ)) ^ r := by positivity
      rw [div_le_div_iff₀ hden1 hden2] at h1
      rw [mul_div_assoc', le_div_iff₀ hn]
      linarith
    have hr2 : (r + 1 : ℝ) ≤ (2 : ℝ) ^ r := by
      have : r + 1 ≤ 2 ^ r := by
        clear * - hr
        induction r with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => norm_num
          | succ m' =>
            have := ih (by omega)
            calc m' + 1 + 1 + 1 ≤ (m' + 1 + 1) + (m' + 1 + 1) := by omega
              _ ≤ 2 ^ (m' + 1) + 2 ^ (m' + 1) := Nat.add_le_add this this
              _ = 2 ^ (m' + 2) := by ring
      exact_mod_cast this
    have hpos_rhs : 0 ≤ δ * (2 * k) ^ (r + 1) / n := by positivity
    exact le_trans h2 (mul_le_mul_of_nonneg_right hr2 hpos_rhs)
  -- Take r-th roots
  have hpow_le : (ℓ / (2 * r : ℝ)) ^ r ≤ δ * (2 * k) ^ (r + 1) / n := by
    have : (ℓ / (2 * r : ℝ)) ^ r = (ℓ / (r : ℝ)) ^ r / (2 : ℝ) ^ r := by
      rw [← div_pow]; congr 1; ring
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  have hroot : ℓ / (2 * r : ℝ) ≤ (δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / r) := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow_le (show (0 : ℝ) ≤ 1 / (r : ℝ) by positivity)
    rw [← Real.rpow_natCast (ℓ / (2 * r : ℝ)) r, ← Real.rpow_mul (by positivity)] at h1
    have hmul : (r : ℝ) * ((1 : ℝ) / (r : ℝ)) = 1 := mul_one_div_cancel hrpos.ne'
    rw [hmul, Real.rpow_one] at h1
    exact h1
  rw [div_le_iff₀ (by positivity)] at hroot
  linarith

/-- Lemma 2.4 (Proper Major Arc Size Bound, Huxley-Sargos Lemma 7(2)):
If `A'` has `≥ r` elements (`r ≥ 2`) where `P(u) = v_u / w_u` (`1 ≤ w_u ≤ W`) and
`q = minDenom P hP`, then `A'.card ≤ r * (ℓ * (W^r / q)^(2 / (r * (r - 1))) + 1)`. -/
lemma proper_arc_size_bound (r : ℕ) (hr : 2 ≤ r) (W : ℝ) (hW1 : 1 ≤ W)
    (P : Polynomial ℝ) (hdeg : P.degree < r) (hP : hasIntDenom P)
    (A' : Finset ℕ) (hne : A'.Nonempty)
    (hvals : ∀ u ∈ A', ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧ P.eval (u : ℝ) = (v : ℝ) / (w : ℝ)) :
    (A'.card : ℝ) ≤ (r : ℝ) * (((A'.max' hne - A'.min' hne : ℕ) : ℝ) *
      (W ^ r / (minDenom P hP : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) + 1) := by
  classical
  let m := A'.card
  let s := m / r
  let q := minDenom P hP
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (minDenom_pos P hP)
  have hWpos : (0 : ℝ) < W := by linarith
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  let emb := A'.orderEmbOfFin (rfl : A'.card = m)
  have hsr : s * r ≤ m := Nat.div_mul_le_self m r
  have hidx_hi : ∀ t < s, t * r + (r - 1) < m := fun t ht => by
    have h1 : (t + 1) * r ≤ s * r := Nat.mul_le_mul_right r ht
    have h2 : (t + 1) * r = t * r + r := Nat.succ_mul t r
    omega
  have hidx_lo : ∀ t < s, t * r < m := fun t ht => lt_of_le_of_lt (Nat.le_add_right _ _) (hidx_hi t ht)
  -- For each block t < s, apply poly_denom_bound to emb(t*r + j)
  have hblock : ∀ t : Fin s,
      ((q : ℝ) / W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) ≤
        ((emb ⟨t.val * r + (r - 1), hidx_hi t.val t.isLt⟩ -
          emb ⟨t.val * r, hidx_lo t.val t.isLt⟩ : ℕ) : ℝ) := by
    intro t
    have ht_lt : t.val * r + r ≤ m := by
      have h1 : (t.val + 1) * r ≤ s * r := Nat.mul_le_mul_right r t.isLt
      have h2 : (t.val + 1) * r = t.val * r + r := Nat.succ_mul t.val r
      omega
    let x : Fin r → ℕ := fun j => emb ⟨t.val * r + j.val, by omega⟩
    have hx_mem : ∀ j, x j ∈ A' := fun j => Finset.orderEmbOfFin_mem A' rfl _
    have hx_mono : StrictMono x := by
      intro i j hij
      exact emb.strictMono (Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega))
    choose vf wf hwf1 hwfW hwfval using fun j => hvals (x j) (hx_mem j)
    obtain ⟨D, hDpos, hDint, hDle⟩ := poly_denom_bound r (by omega) x vf wf hx_mono hwf1 W hwfW
      P hdeg hwfval
    have hqle : (q : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (minDenom_le P hP hDpos hDint)
    have hqle' : (q : ℝ) ≤ W ^ r * ((x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ : ℕ) : ℝ) ^ (r * (r - 1) / 2) :=
      le_trans hqle hDle
    have hdiv : (q : ℝ) / W ^ r ≤ ((x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ : ℕ) : ℝ) ^ (r * (r - 1) / 2) := by
      rw [div_le_iff₀ (pow_pos hWpos r)]; linarith
    have hexp_pos : (0 : ℝ) < (2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) := by
      have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hpow := Real.rpow_le_rpow (by positivity) hdiv hexp_pos.le
    conv_rhs at hpow => rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hcancel : ((r * (r - 1) / 2 : ℕ) : ℝ) * ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) = 1 := by
      have heven : 2 ∣ r * (r - 1) := by
        rcases Nat.even_or_odd r with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨u * (u + u - 1), by ring⟩
        · exact ⟨(2 * u + 1) * u, by
            have : 2 * u + 1 - 1 = 2 * u := by omega
            rw [this]; ring⟩
      have hcast_div : ((r * (r - 1) / 2 : ℕ) : ℝ) * 2 = (r : ℝ) * ((r : ℝ) - 1) := by
        have h1 : ((r * (r - 1) / 2 * 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by
          rw [Nat.div_mul_cancel heven]
        rw [Nat.cast_mul, Nat.cast_ofNat] at h1
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h1
        exact h1
      have hden_ne : (r : ℝ) * ((r : ℝ) - 1) ≠ 0 := by
        have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      rw [mul_div_assoc', hcast_div, div_self hden_ne]
    rw [hcancel, Real.rpow_one] at hpow
    simpa [x] using hpow
  -- Sum the block lengths; they telescope inside [min A', max A']
  have hsum_nat : ∑ t : Fin s,
      (emb ⟨t.val * r + (r - 1), hidx_hi t.val t.isLt⟩ -
        emb ⟨t.val * r, hidx_lo t.val t.isLt⟩) ≤
      A'.max' hne - A'.min' hne := by
    by_cases hs0 : s = 0
    · have : IsEmpty (Fin s) := by rw [hs0]; infer_instance
      simp
    have hmpos : 0 < m := Finset.Nonempty.card_pos hne
    have hrec : ∀ k (hk : k ≤ s),
        ∑ t : Fin k,
          (emb ⟨t.val * r + (r - 1), hidx_hi t.val (lt_of_lt_of_le t.isLt hk)⟩ -
            emb ⟨t.val * r, hidx_lo t.val (lt_of_lt_of_le t.isLt hk)⟩) ≤
          (if h0 : k = 0 then 0 else
            emb ⟨(k - 1) * r + (r - 1), hidx_hi (k - 1) (by omega)⟩ - emb ⟨0, hmpos⟩) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        have ih' := ih (Nat.le_of_succ_le hk)
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp only [hk0, ↓reduceDIte] at ih'
          have hle1 : emb ⟨0, hmpos⟩ ≤ emb ⟨(k - 1) * r + (r - 1), hidx_hi (k - 1) (by omega)⟩ :=
            emb.monotone (by simp [Fin.le_def])
          have hle2 : emb ⟨(k - 1) * r + (r - 1), hidx_hi (k - 1) (by omega)⟩ ≤
              emb ⟨k * r, hidx_lo k (by omega)⟩ :=
            emb.monotone (by
              simp only [Fin.le_def]
              have : (k - 1) * r + r = k * r := by
                cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
              omega)
          have hle3 : emb ⟨k * r, hidx_lo k (by omega)⟩ ≤
              emb ⟨k * r + (r - 1), hidx_hi k (by omega)⟩ :=
            emb.monotone (by simp [Fin.le_def])
          simp only [Fin.val_castSucc, Fin.val_last]
          omega
    have hfull := hrec s le_rfl
    simp only [hs0, ↓reduceDIte] at hfull
    have hmin_le : A'.min' hne ≤ emb ⟨0, hmpos⟩ :=
      Finset.min'_le A' _ (Finset.orderEmbOfFin_mem A' rfl _)
    have hmax_ge : emb ⟨(s - 1) * r + (r - 1), hidx_hi (s - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hs0) Nat.one_pos)⟩ ≤ A'.max' hne :=
      Finset.le_max' A' _ (Finset.orderEmbOfFin_mem A' rfl _)
    omega
  have hsum_real : (s : ℝ) * ((q : ℝ) / W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) ≤
      ((A'.max' hne - A'.min' hne : ℕ) : ℝ) := by
    calc (s : ℝ) * ((q : ℝ) / W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)))
        = ∑ _t : Fin s, ((q : ℝ) / W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t : Fin s, ((emb ⟨t.val * r + (r - 1), hidx_hi t.val t.isLt⟩ -
            emb ⟨t.val * r, hidx_lo t.val t.isLt⟩ : ℕ) : ℝ) :=
          Finset.sum_le_sum fun t _ => hblock t
      _ = ((∑ t : Fin s, (emb ⟨t.val * r + (r - 1), hidx_hi t.val t.isLt⟩ -
            emb ⟨t.val * r, hidx_lo t.val t.isLt⟩) : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ ((A'.max' hne - A'.min' hne : ℕ) : ℝ) := Nat.cast_le.mpr hsum_nat
  -- Multiply by (W^r / q)^(2/(r*(r-1)))
  have hinv_mul : ((q : ℝ) / W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) *
      (W ^ r / (q : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (q : ℝ) / W ^ r * (W ^ r / (q : ℝ)) = 1 := by
      field_simp [hqpos.ne', (pow_pos hWpos r).ne']
    rw [h1, Real.one_rpow]
  have hs_le : (s : ℝ) ≤ ((A'.max' hne - A'.min' hne : ℕ) : ℝ) *
      (W ^ r / (q : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
    have hmul := mul_le_mul_of_nonneg_right hsum_real
      (Real.rpow_nonneg (show (0 : ℝ) ≤ W ^ r / (q : ℝ) by positivity) ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))))
    rw [mul_assoc, hinv_mul, mul_one] at hmul
    exact hmul
  have hm_le : (m : ℝ) ≤ (r : ℝ) * ((s : ℝ) + 1) := by
    have : m < (s + 1) * r := by
      dsimp only [s]
      have := Nat.lt_div_mul_add (a := m) (b := r) (by omega)
      linarith [Nat.succ_mul (m / r) r]
    have : (m : ℝ) ≤ ((s + 1) * r : ℕ) := Nat.cast_le.mpr this.le
    push_cast at this
    linarith
  have hrpos : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  nlinarith

/-- Separation constant `sepConst r := 2^(r+1) * (2*r)^r + r * (r-1)^(r-1)`. -/
def sepConst (r : ℕ) : ℝ :=
  (2 : ℝ) ^ (r + 1) * (2 * (r : ℝ)) ^ r + (r : ℝ) * ((r : ℝ) - 1) ^ (r - 1)

lemma sepConst_pos (r : ℕ) (hr : 2 ≤ r) : 0 < sepConst r := by
  unfold sepConst
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  positivity

/-- Helper 1 for Lemma 2.5: lower bound `|n / u - P(u)| ≥ 1 / (2 * q * W)`. -/
private lemma proper_arc_sep_lb (r : ℕ) (hr : 2 ≤ r) (n W δ : ℝ)
    (hW1 : 1 ≤ W) (_hδ : 0 < δ)
    (P : Polynomial ℝ) (hP : hasIntDenom P)
    (u v w : ℕ) (hw1 : 1 ≤ w) (hwW : (w : ℝ) ≤ W)
    (hu_approx : |n / (u : ℝ) - (v : ℝ) / (w : ℝ)| < δ)
    (hu_ne : P.eval (u : ℝ) ≠ (v : ℝ) / (w : ℝ))
    (hq_small : (2 : ℝ) ^ (r + 1) * sepConst r * (minDenom P hP : ℝ) * W * δ ≤ 1) :
    1 / (2 * (minDenom P hP : ℝ) * W) ≤ |n / (u : ℝ) - P.eval (u : ℝ)| := by
  let q := minDenom P hP
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (minDenom_pos P hP)
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
  have hWpos : (0 : ℝ) < W := by linarith
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hCge1 : 1 ≤ sepConst r := by
    unfold sepConst
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 * (r : ℝ)) ^ r := one_le_pow₀ (by linarith)
    have h3 : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) ^ (r - 1) := by positivity
    nlinarith
  have hqWδ : (q : ℝ) * W * δ ≤ 1 / 2 := by
    have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
        _ ≤ (2 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod2 : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) * sepConst r := by nlinarith
    have hq_s : (2 : ℝ) ^ (r + 1) * sepConst r * ((q : ℝ) * W * δ) ≤ 1 := by
      dsimp only [q]; linarith
    nlinarith [mul_pos hqpos (mul_pos hWpos _hδ)]
  obtain ⟨m, hm⟩ := minDenom_spec P hP u
  have hmq : (q : ℝ) * P.eval (u : ℝ) = (m : ℝ) := hm
  have hne_int : m * (w : ℤ) ≠ (q : ℤ) * (v : ℤ) := by
    intro heq
    have hreal : (m : ℝ) * (w : ℝ) = (q : ℝ) * (v : ℝ) := by exact_mod_cast heq
    rw [← hmq] at hreal
    apply hu_ne
    have h1 : (q : ℝ) * (P.eval (u : ℝ) * (w : ℝ) - (v : ℝ)) = 0 := by linarith
    have h2 : P.eval (u : ℝ) * (w : ℝ) - (v : ℝ) = 0 := (mul_eq_zero.mp h1).resolve_left hqpos.ne'
    rw [eq_div_iff hwpos.ne']; linarith
  have h1le : (1 : ℝ) ≤ |(m : ℝ) * (w : ℝ) - (q : ℝ) * (v : ℝ)| := by
    have : (1 : ℤ) ≤ |m * (w : ℤ) - (q : ℤ) * (v : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hne_int)
    exact_mod_cast this
  have hdiff_lb : 1 / ((q : ℝ) * W) ≤ |P.eval (u : ℝ) - (v : ℝ) / (w : ℝ)| := by
    have hrewrite : (m : ℝ) * (w : ℝ) - (q : ℝ) * (v : ℝ) =
        (q : ℝ) * (w : ℝ) * (P.eval (u : ℝ) - (v : ℝ) / (w : ℝ)) := by
      rw [← hmq]; field_simp [hwpos.ne']
    rw [hrewrite, abs_mul, abs_of_pos (mul_pos hqpos hwpos)] at h1le
    have h1 : 1 / ((q : ℝ) * (w : ℝ)) ≤ |P.eval (u : ℝ) - (v : ℝ) / (w : ℝ)| := by
      rw [div_le_iff₀ (mul_pos hqpos hwpos)]; linarith
    exact le_trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos hqpos hwpos)
      (mul_le_mul_of_nonneg_left hwW hqpos.le)) h1
  have htri : |P.eval (u : ℝ) - (v : ℝ) / (w : ℝ)| ≤
      |n / (u : ℝ) - P.eval (u : ℝ)| + |n / (u : ℝ) - (v : ℝ) / (w : ℝ)| := by
    have : P.eval (u : ℝ) - (v : ℝ) / (w : ℝ) =
        (n / (u : ℝ) - (v : ℝ) / (w : ℝ)) - (n / (u : ℝ) - P.eval (u : ℝ)) := by ring
    rw [this]
    linarith [abs_sub (n / (u : ℝ) - (v : ℝ) / (w : ℝ)) (n / (u : ℝ) - P.eval (u : ℝ))]
  have hδ_le : δ ≤ 1 / (2 * (q : ℝ) * W) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hhalf : 1 / ((q : ℝ) * W) = 1 / (2 * (q : ℝ) * W) + 1 / (2 * (q : ℝ) * W) := by ring
  linarith

/-- Helper 2 for Lemma 2.5: upper bound `|n / u - P(u)| ≤ sepConst r * δ * ((u - a) / (b - a))^r`. -/
private lemma proper_arc_sep_ub (r : ℕ) (hr : 2 ≤ r) (n k δ a b : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hδ : 0 < δ)
    (P : Polynomial ℝ) (hdeg : P.degree < r)
    (ha : k < a) (hab : a < b) (hb : b ≤ 2 * k)
    (harc : ∀ x ∈ Set.Icc a b, |n / x - P.eval x| ≤ δ)
    (u : ℝ) (hu_gt : b < u) (hu_le : u ≤ 2 * k) :
    |n / u - P.eval u| ≤ sepConst r * δ * ((u - a) / (b - a)) ^ r := by
  set ℓ := b - a
  have hℓpos : 0 < ℓ := sub_pos.mpr hab
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  let α : Fin r → ℝ := fun j => a + (j.val : ℝ) * ℓ / ((r : ℝ) - 1)
  let x' : Fin (r + 1) → ℝ := Fin.snoc α u
  have hα_Icc : ∀ j : Fin r, α j ∈ Set.Icc a b := by
    intro j
    dsimp only [α]
    constructor
    · have : 0 ≤ (j.val : ℝ) * ℓ / ((r : ℝ) - 1) := by positivity
      linarith
    · have hjle : (j.val : ℝ) ≤ (r : ℝ) - 1 := by
        have h1 : (j.val : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt j.isLt)
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
        exact h1
      have : (j.val : ℝ) * ℓ / ((r : ℝ) - 1) ≤ ℓ := by
        rw [div_le_iff₀ hrm1_pos]; nlinarith
      linarith
  have hx'_mono : StrictMono x' := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last j))
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [x', Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (hα_Icc i').2 hu_gt
      · intro hij
        simp only [x', Fin.snoc_castSucc]
        have hij' : (i'.val : ℝ) < (j'.val : ℝ) :=
          Nat.cast_lt.mpr (Fin.castSucc_lt_castSucc_iff.mp hij)
        dsimp only [α]
        have : (i'.val : ℝ) * ℓ / ((r : ℝ) - 1) < (j'.val : ℝ) * ℓ / ((r : ℝ) - 1) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij' hℓpos) hrm1_pos
        linarith
  have hx'_k : ∀ j : Fin (r + 1), k < x' j ∧ x' j ≤ 2 * k := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [x', Fin.snoc_last]
      exact ⟨lt_trans ha (lt_trans hab hu_gt), hu_le⟩
    · simp only [x', Fin.snoc_castSucc]
      exact ⟨lt_of_lt_of_le ha (hα_Icc i).1, le_trans (hα_Icc i).2 hb⟩
  have hdd_eq : divDiff r x' (fun j => n / x' j - P.eval (x' j)) =
      divDiff r x' (fun j => n / x' j) := by
    rw [divDiff_sub, divDiff_poly_eq_zero r x' hx'_mono.injective P hdeg, sub_zero]
  let g : ℝ → ℝ := fun t => n / t - P.eval t
  have hprod_last : ∏ i ∈ Finset.univ.erase (Fin.last r), (x' (Fin.last r) - x' i) =
      ∏ i : Fin r, (u - α i) := by
    symm
    refine Finset.prod_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
    · intro i _; exact mem_erase.mpr ⟨Fin.castSucc_ne_last i, mem_univ _⟩
    · intro a _ b _ h; exact Fin.castSucc_injective _ h
    · intro b hb
      simp only [mem_erase, mem_univ, and_true] at hb
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
      exact ⟨i, mem_univ _, rfl⟩
    · intro i _; simp [x', Fin.snoc_last, Fin.snoc_castSucc]
  have hprod_pos : 0 < ∏ i : Fin r, (u - α i) :=
    Finset.prod_pos fun i _ => sub_pos.mpr (lt_of_le_of_lt (hα_Icc i).2 hu_gt)
  have hgu_eq : g u = (∏ i : Fin r, (u - α i)) *
      (divDiff r x' (fun j => n / x' j) -
        ∑ j : Fin r, g (α j) / ∏ i ∈ Finset.univ.erase j.castSucc, (x' j.castSucc - x' i)) := by
    have hsum : divDiff r x' (fun j => n / x' j) =
        (∑ j : Fin r, g (α j) / ∏ i ∈ Finset.univ.erase j.castSucc, (x' j.castSucc - x' i)) +
          g u / ∏ i : Fin r, (u - α i) := by
      rw [← hdd_eq]
      unfold divDiff
      rw [Fin.sum_univ_castSucc, hprod_last]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [g, x', Fin.snoc_castSucc]
      · simp [g, x', Fin.snoc_last]
    have hsub : g u / ∏ i : Fin r, (u - α i) =
        divDiff r x' (fun j => n / x' j) -
          ∑ j : Fin r, g (α j) / ∏ i ∈ Finset.univ.erase j.castSucc, (x' j.castSucc - x' i) := by
      linarith
    rw [← hsub, mul_div_cancel₀ _ hprod_pos.ne']
  have hratio_ge1 : 1 ≤ (u - a) / ℓ := (one_le_div hℓpos).mpr (by linarith)
  have hT1 : (∏ i : Fin r, (u - α i)) * |divDiff r x' (fun j => n / x' j)| ≤
      (2 : ℝ) ^ (r + 1) * (2 * (r : ℝ)) ^ r * δ * ((u - a) / ℓ) ^ r := by
    have hprod_le : ∏ i : Fin r, (u - α i) ≤ (u - a) ^ r := by
      calc ∏ i : Fin r, (u - α i) ≤ ∏ _i : Fin r, (u - a) :=
            Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt (hα_Icc i).2 hu_gt)))
              (fun i _ => sub_le_sub_left (hα_Icc i).1 _)
        _ = (u - a) ^ r := by simp
    have hdd_le := (abs_divDiff_n_div_bounds r n k hn hk x' hx'_mono.injective hx'_k).2
    have hlen := proper_arc_length_bound r (by omega) n k δ a b hn hk hδ P hdeg ha hab.le hb harc
    have hlen_pow : ℓ ^ r ≤ (2 * (r : ℝ)) ^ r * (δ * (2 * k) ^ (r + 1) / n) := by
      have h1 := pow_le_pow_left₀ hℓpos.le hlen r
      rw [mul_pow, ← Real.rpow_natCast ((δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / r)) r,
        ← Real.rpow_mul (by positivity)] at h1
      have hcancel : ((1 : ℝ) / (r : ℝ)) * (r : ℝ) = 1 := one_div_mul_cancel (by positivity)
      rw [hcancel, Real.rpow_one] at h1
      exact h1
    have hnk_le : n / k ^ (r + 1) ≤ (2 : ℝ) ^ (r + 1) * (2 * (r : ℝ)) ^ r * δ / ℓ ^ r := by
      rw [div_le_div_iff₀ (pow_pos hk _) (pow_pos hℓpos _)]
      have h2k : (2 * k) ^ (r + 1) = (2 : ℝ) ^ (r + 1) * k ^ (r + 1) := mul_pow 2 k (r + 1)
      rw [h2k] at hlen_pow
      have hmul := mul_le_mul_of_nonneg_right hlen_pow hn.le
      rw [mul_assoc, div_mul_cancel₀ _ hn.ne'] at hmul
      linarith
    calc (∏ i : Fin r, (u - α i)) * |divDiff r x' (fun j => n / x' j)|
        ≤ (u - a) ^ r * (n / k ^ (r + 1)) :=
          mul_le_mul hprod_le hdd_le (abs_nonneg _) (pow_nonneg (by linarith) _)
      _ ≤ (u - a) ^ r * ((2 : ℝ) ^ (r + 1) * (2 * (r : ℝ)) ^ r * δ / ℓ ^ r) :=
          mul_le_mul_of_nonneg_left hnk_le (pow_nonneg (by linarith) _)
      _ = (2 : ℝ) ^ (r + 1) * (2 * (r : ℝ)) ^ r * δ * ((u - a) / ℓ) ^ r := by
          rw [div_pow]; ring
  have hT2 : (∏ i : Fin r, (u - α i)) *
      |∑ j : Fin r, g (α j) / ∏ i ∈ Finset.univ.erase j.castSucc, (x' j.castSucc - x' i)| ≤
      (r : ℝ) * ((r : ℝ) - 1) ^ (r - 1) * δ * ((u - a) / ℓ) ^ r := by
    have hsum_le := Finset.abs_sum_le_sum_abs
      (fun j : Fin r => g (α j) / ∏ i ∈ Finset.univ.erase j.castSucc, (x' j.castSucc - x' i))
      Finset.univ
    refine le_trans (mul_le_mul_of_nonneg_left hsum_le hprod_pos.le) ?_
    rw [Finset.mul_sum]
    have hper : ∀ j : Fin r,
        (∏ i : Fin r, (u - α i)) *
          |g (α j) / ∏ i ∈ Finset.univ.erase j.castSucc, (x' j.castSucc - x' i)| ≤
        ((r : ℝ) - 1) ^ (r - 1) * δ * ((u - a) / ℓ) ^ r := by
      intro j
      rw [abs_div, Finset.abs_prod]
      have hLmem : Fin.last r ∈ Finset.univ.erase j.castSucc :=
        mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, mem_univ _⟩
      have hden_split : ∏ i ∈ Finset.univ.erase j.castSucc, |x' j.castSucc - x' i| =
          (u - α j) * ∏ i ∈ Finset.univ.erase j, |α j - α i| := by
        rw [← Finset.mul_prod_erase _ _ hLmem]
        congr 1
        · simp only [x', Fin.snoc_castSucc, Fin.snoc_last]
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (lt_of_le_of_lt (hα_Icc j).2 hu_gt))]
        · symm
          refine Finset.prod_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [mem_erase, mem_univ, and_true] at hi ⊢
            exact ⟨Fin.castSucc_ne_last i, Fin.castSucc_injective _ |>.ne hi⟩
          · intro a _ b _ h; exact Fin.castSucc_injective _ h
          · intro b hb
            simp only [mem_erase, mem_univ, and_true] at hb
            obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hb.1
            exact ⟨i, mem_erase.mpr ⟨fun h => hb.2 (congrArg Fin.castSucc h), mem_univ _⟩, rfl⟩
          · intro i _; simp [x', Fin.snoc_castSucc]
      have hnum_split : ∏ i : Fin r, (u - α i) =
          (u - α j) * ∏ i ∈ Finset.univ.erase j, (u - α i) :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      have huj_pos : 0 < u - α j := sub_pos.mpr (lt_of_le_of_lt (hα_Icc j).2 hu_gt)
      rw [hden_split, hnum_split]
      have hcancel_eq : ((u - α j) * ∏ i ∈ Finset.univ.erase j, (u - α i)) *
          (|g (α j)| / ((u - α j) * ∏ i ∈ Finset.univ.erase j, |α j - α i|)) =
          |g (α j)| * ((∏ i ∈ Finset.univ.erase j, (u - α i)) /
            ∏ i ∈ Finset.univ.erase j, |α j - α i|) := by
        field_simp [huj_pos.ne']
      rw [hcancel_eq]
      have hg_le : |g (α j)| ≤ δ := harc (α j) (hα_Icc j)
      have hcard : (Finset.univ.erase j).card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      have htop_le : ∏ i ∈ Finset.univ.erase j, (u - α i) ≤ (u - a) ^ (r - 1) := by
        calc ∏ i ∈ Finset.univ.erase j, (u - α i)
            ≤ ∏ _i ∈ Finset.univ.erase j, (u - a) :=
              Finset.prod_le_prod
                (fun i _ => sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt (hα_Icc i).2 hu_gt)))
                (fun i _ => sub_le_sub_left (hα_Icc i).1 _)
          _ = (u - a) ^ (r - 1) := by rw [Finset.prod_const, hcard]
      have hbot_ge : (ℓ / ((r : ℝ) - 1)) ^ (r - 1) ≤
          ∏ i ∈ Finset.univ.erase j, |α j - α i| := by
        calc (ℓ / ((r : ℝ) - 1)) ^ (r - 1)
            = ∏ _i ∈ Finset.univ.erase j, (ℓ / ((r : ℝ) - 1)) := by
              rw [Finset.prod_const, hcard]
          _ ≤ ∏ i ∈ Finset.univ.erase j, |α j - α i| := by
              refine Finset.prod_le_prod (fun _ _ => div_nonneg hℓpos.le hrm1_pos.le) fun i hi => ?_
              simp only [mem_erase, mem_univ, and_true] at hi
              have hdiff : α j - α i = ((j.val : ℝ) - (i.val : ℝ)) * (ℓ / ((r : ℝ) - 1)) := by
                dsimp only [α]; ring
              rw [hdiff, abs_mul, abs_of_pos (div_pos hℓpos hrm1_pos)]
              have hge1 : (1 : ℝ) ≤ |(j.val : ℝ) - (i.val : ℝ)| := by
                have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
                  have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
                  linarith
                · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
                  have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
                  linarith
              exact le_mul_of_one_le_left (div_pos hℓpos hrm1_pos).le hge1
      have hfrac_le : (∏ i ∈ Finset.univ.erase j, (u - α i)) /
          (∏ i ∈ Finset.univ.erase j, |α j - α i|) ≤
          ((r : ℝ) - 1) ^ (r - 1) * ((u - a) / ℓ) ^ (r - 1) := by
        have h1 := div_le_div₀ (pow_nonneg (by linarith) _) htop_le
          (pow_pos (div_pos hℓpos hrm1_pos) _) hbot_ge
        have h2 : (u - a) ^ (r - 1) / (ℓ / ((r : ℝ) - 1)) ^ (r - 1) =
            ((r : ℝ) - 1) ^ (r - 1) * ((u - a) / ℓ) ^ (r - 1) := by
          rw [div_pow, div_pow]; field_simp [hℓpos.ne', hrm1_pos.ne']
        exact h2 ▸ h1
      have hpow_mono : ((u - a) / ℓ) ^ (r - 1) ≤ ((u - a) / ℓ) ^ r :=
        pow_le_pow_right₀ hratio_ge1 (Nat.sub_le r 1)
      have hfrac_le' : (∏ i ∈ Finset.univ.erase j, (u - α i)) /
          (∏ i ∈ Finset.univ.erase j, |α j - α i|) ≤
          ((r : ℝ) - 1) ^ (r - 1) * ((u - a) / ℓ) ^ r :=
        le_trans hfrac_le (mul_le_mul_of_nonneg_left hpow_mono (pow_nonneg hrm1_pos.le _))
      have hmul := mul_le_mul hg_le hfrac_le' (div_nonneg
        (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt (hα_Icc i).2 hu_gt)))
        (Finset.prod_nonneg fun _ _ => abs_nonneg _)) hδ.le
      calc |g (α j)| * ((∏ i ∈ Finset.univ.erase j, (u - α i)) /
              ∏ i ∈ Finset.univ.erase j, |α j - α i|)
          ≤ δ * (((r : ℝ) - 1) ^ (r - 1) * ((u - a) / ℓ) ^ r) := hmul
        _ = ((r : ℝ) - 1) ^ (r - 1) * δ * ((u - a) / ℓ) ^ r := by ring
    calc ∑ j : Fin r, (∏ i : Fin r, (u - α i)) *
            |g (α j) / ∏ i ∈ Finset.univ.erase j.castSucc, (x' j.castSucc - x' i)|
        ≤ ∑ _j : Fin r, (((r : ℝ) - 1) ^ (r - 1) * δ * ((u - a) / ℓ) ^ r) :=
          Finset.sum_le_sum fun j _ => hper j
      _ = (r : ℝ) * ((r : ℝ) - 1) ^ (r - 1) * δ * ((u - a) / ℓ) ^ r := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  change |g u| ≤ _
  rw [hgu_eq, abs_mul, abs_of_pos hprod_pos]
  have htri : (∏ i : Fin r, (u - α i)) *
      |divDiff r x' (fun j => n / x' j) -
        ∑ j : Fin r, g (α j) / ∏ i ∈ Finset.univ.erase j.castSucc, (x' j.castSucc - x' i)| ≤
      (∏ i : Fin r, (u - α i)) * |divDiff r x' (fun j => n / x' j)| +
      (∏ i : Fin r, (u - α i)) *
        |∑ j : Fin r, g (α j) / ∏ i ∈ Finset.univ.erase j.castSucc, (x' j.castSucc - x' i)| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) hprod_pos.le
  have hCdef : sepConst r * δ * ((u - a) / ℓ) ^ r =
      (2 : ℝ) ^ (r + 1) * (2 * (r : ℝ)) ^ r * δ * ((u - a) / ℓ) ^ r +
      (r : ℝ) * ((r : ℝ) - 1) ^ (r - 1) * δ * ((u - a) / ℓ) ^ r := by
    unfold sepConst; ring
  linarith

/-- Lemma 2.5 (Proper Major Arc Separation, Huxley-Sargos Lemma 7(3), calculus-free):
If `|n / x - P(x)| ≤ δ` on `[a, b] ⊆ (k, 2k]` with `a < b`, `ℓ = b - a`, and `u > b`
satisfies `u ≤ 2k`, `|n/u - v/w| < δ`, `P(u) ≠ v/w`, and `2^(r+1) * sepConst r * q * W * δ ≤ 1`,
then `u - b ≥ (1 / 2) * ℓ * (2 * sepConst r * q * W * δ)^(-1 / r)`. -/
lemma proper_arc_separation (r : ℕ) (hr : 2 ≤ r) (n k W δ a b : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hW1 : 1 ≤ W) (hδ : 0 < δ)
    (P : Polynomial ℝ) (hdeg : P.degree < r) (hP : hasIntDenom P)
    (ha : k < a) (hab : a < b) (hb : b ≤ 2 * k)
    (harc : ∀ x ∈ Set.Icc a b, |n / x - P.eval x| ≤ δ)
    (u v w : ℕ) (hu_gt : b < (u : ℝ)) (hu_le : (u : ℝ) ≤ 2 * k)
    (hw1 : 1 ≤ w) (hwW : (w : ℝ) ≤ W)
    (hu_approx : |n / (u : ℝ) - (v : ℝ) / (w : ℝ)| < δ)
    (hu_ne : P.eval (u : ℝ) ≠ (v : ℝ) / (w : ℝ))
    (hq_small : (2 : ℝ) ^ (r + 1) * sepConst r * (minDenom P hP : ℝ) * W * δ ≤ 1) :
    (1 / 2 : ℝ) * (b - a) *
      (2 * sepConst r * (minDenom P hP : ℝ) * W * δ) ^ (-(1 : ℝ) / (r : ℝ)) ≤
      (u : ℝ) - b := by
  have hlb := proper_arc_sep_lb r hr n W δ hW1 hδ P hP u v w hw1 hwW hu_approx hu_ne hq_small
  have hub := proper_arc_sep_ub r hr n k δ a b hn hk hδ P hdeg ha hab hb harc (u : ℝ) hu_gt hu_le
  set q := minDenom P hP
  set ℓ := b - a
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (minDenom_pos P hP)
  have hWpos : (0 : ℝ) < W := by linarith
  have hℓpos : 0 < ℓ := sub_pos.mpr hab
  have hCpos : 0 < sepConst r := sepConst_pos r hr
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  set X := 2 * sepConst r * (q : ℝ) * W * δ
  have hXpos : 0 < X := by positivity
  have hpow_ge : X⁻¹ ≤ (((u : ℝ) - a) / ℓ) ^ r := by
    have h1 : 1 / (2 * (q : ℝ) * W) ≤ sepConst r * δ * (((u : ℝ) - a) / ℓ) ^ r :=
      le_trans hlb hub
    rw [inv_eq_one_div, div_le_iff₀ hXpos]
    have h2 : 1 ≤ (2 * (q : ℝ) * W) * (sepConst r * δ * (((u : ℝ) - a) / ℓ) ^ r) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have h3 : (2 * (q : ℝ) * W) * (sepConst r * δ * (((u : ℝ) - a) / ℓ) ^ r) =
        (((u : ℝ) - a) / ℓ) ^ r * X := by
      dsimp only [X]; ring
    linarith
  have hratio_ge : X ^ (-(1 : ℝ) / (r : ℝ)) ≤ ((u : ℝ) - a) / ℓ := by
    have h1 := Real.rpow_le_rpow (inv_nonneg.mpr hXpos.le) hpow_ge
      (show (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ) by positivity)
    rw [← Real.rpow_natCast (((u : ℝ) - a) / ℓ) r, ← Real.rpow_mul (div_nonneg (by linarith) hℓpos.le)] at h1
    have hcancel : (r : ℝ) * ((1 : ℝ) / (r : ℝ)) = 1 := mul_one_div_cancel hrpos.ne'
    rw [hcancel, Real.rpow_one] at h1
    have hXpow : (X⁻¹) ^ ((1 : ℝ) / (r : ℝ)) = X ^ (-(1 : ℝ) / (r : ℝ)) := by
      rw [Real.inv_rpow hXpos.le, ← Real.rpow_neg hXpos.le, neg_div]
    rw [hXpow] at h1
    exact h1
  have hXpow_ge2 : (2 : ℝ) ≤ X ^ (-(1 : ℝ) / (r : ℝ)) := by
    have h2pow : (2 : ℝ) ^ r ≤ X⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hXpos]
      have : X * (2 : ℝ) ^ r = (2 : ℝ) ^ (r + 1) * sepConst r * (q : ℝ) * W * δ := by
        dsimp only [X]; rw [pow_succ]; ring
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) h2pow
      (show (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ) by positivity)
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by positivity)] at h1
    have hcancel : (r : ℝ) * ((1 : ℝ) / (r : ℝ)) = 1 := mul_one_div_cancel hrpos.ne'
    rw [hcancel, Real.rpow_one] at h1
    have hXpow : (X⁻¹) ^ ((1 : ℝ) / (r : ℝ)) = X ^ (-(1 : ℝ) / (r : ℝ)) := by
      rw [Real.inv_rpow hXpos.le, ← Real.rpow_neg hXpos.le, neg_div]
    rw [hXpow] at h1
    exact h1
  have hua_ge : ℓ * X ^ (-(1 : ℝ) / (r : ℝ)) ≤ (u : ℝ) - a := by
    rw [le_div_iff₀ hℓpos] at hratio_ge
    linarith
  have hub_eq : (u : ℝ) - b = ((u : ℝ) - a) - ℓ := by dsimp only [ℓ]; ring
  rw [hub_eq]
  nlinarith


/-- Explicit constants for the rational-denominator Huxley–Sargos bound. -/
noncomputable def hsC1 (r : ℕ) : ℝ :=
  2 * (r : ℝ) * (2 * (r : ℝ) + 1) * (2 : ℝ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)))

noncomputable def hsC2 (r : ℕ) : ℝ :=
  2 * (r : ℝ) * (2 * (r : ℝ) + 1) * (2 * ((r : ℝ) + 1)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) +
  4 * (r : ℝ) * (2 * (r : ℝ) + 1) *
    ((2 : ℝ) ^ (r + 1) * sepConst r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)))

/-- Helper algebraic identity for Subcase C2 of the strong induction:
for `r ≥ 3`, `A > 0`, `q > 0`, `W ≥ 1` with `q * A ≤ 1`,
`(q * A)^(1/r) * (W^r / q)^(2/(r*(r-1))) ≤ (A * W^r)^(2/(r*(r-1)))`. -/
private lemma rpow_c2_step (r : ℕ) (hr : 3 ≤ r) (q A W : ℝ)
    (hq : 0 < q) (hA : 0 < A) (hW : 0 < W) (hqA : q * A ≤ 1) :
    (q * A) ^ ((1 : ℝ) / (r : ℝ)) * (W ^ r / q) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) ≤
      (A * W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hrm3 : (0 : ℝ) ≤ (r : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  set e1 : ℝ := (1 : ℝ) / (r : ℝ)
  set e2 : ℝ := (2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))
  set e3 : ℝ := ((r : ℝ) - 3) / ((r : ℝ) * ((r : ℝ) - 1))
  have he_sum : e1 = e2 + e3 := by
    dsimp only [e1, e2, e3]
    field_simp [hrpos.ne', hrm1.ne']
    ring
  have he3_nn : 0 ≤ e3 := div_nonneg hrm3 (mul_pos hrpos hrm1).le
  have hqA_pow : (q * A) ^ e3 ≤ 1 := Real.rpow_le_one (mul_pos hq hA).le hqA he3_nn
  calc (q * A) ^ e1 * (W ^ r / q) ^ e2
      = (q * A) ^ e2 * (q * A) ^ e3 * (W ^ r / q) ^ e2 := by
        rw [he_sum, Real.rpow_add (mul_pos hq hA)]
    _ = ((q * A) * (W ^ r / q)) ^ e2 * (q * A) ^ e3 := by
        rw [Real.mul_rpow (mul_pos hq hA).le (div_nonneg (pow_nonneg hW.le r) hq.le)]
        ring
    _ = (A * W ^ r) ^ e2 * (q * A) ^ e3 := by
        congr 2; field_simp [hq.ne']
    _ ≤ (A * W ^ r) ^ e2 * 1 :=
        mul_le_mul_of_nonneg_left hqA_pow (Real.rpow_nonneg (mul_pos hA (pow_pos hW r)).le _)
    _ = (A * W ^ r) ^ e2 := mul_one _

/-- Helper for minor-arc step: if `1 ≤ A * h^(r*(r+1)/2) + B * h^(r*(r-1)/2)` with `r ≥ 3`,
then `1 ≤ h * ((2 * A)^(2/(r*(r+1))) + (2 * B)^(2/(r*(r-1))))`. -/
private lemma minor_arc_linear_step (r : ℕ) (hr : 3 ≤ r) (A B h : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hineq : 1 ≤ A * h ^ (r * (r + 1) / 2) + B * h ^ (r * (r - 1) / 2)) :
    1 ≤ h * ((2 * A) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) +
             (2 * B) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)))) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hrp1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  rcases le_or_gt (1 / 2 : ℝ) (A * h ^ (r * (r + 1) / 2)) with h1 | h1
  · -- First term ≥ 1/2
    have h2 : 1 ≤ (2 * A) * h ^ (r * (r + 1) / 2) := by linarith
    set e : ℝ := (2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))
    have he_pos : 0 < e := by positivity
    have hpow := Real.rpow_le_rpow (by norm_num) h2 he_pos.le
    rw [Real.one_rpow, Real.mul_rpow (by linarith) (pow_nonneg hh _)] at hpow
    rw [← Real.rpow_natCast h _, ← Real.rpow_mul hh] at hpow
    have hcancel : ((r * (r + 1) / 2 : ℕ) : ℝ) * e = 1 := by
      have heven : 2 ∣ r * (r + 1) := by
        rcases Nat.even_or_odd r with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨u * (u + u + 1), by ring⟩
        · exact ⟨(2 * u + 1) * (u + 1), by ring⟩
      have hcast : ((r * (r + 1) / 2 : ℕ) : ℝ) * 2 = (r : ℝ) * ((r : ℝ) + 1) := by
        have hnat : ((r * (r + 1) / 2 * 2 : ℕ) : ℝ) = ((r * (r + 1) : ℕ) : ℝ) := by
          rw [Nat.div_mul_cancel heven]
        rw [Nat.cast_mul, Nat.cast_ofNat] at hnat
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hnat
        exact hnat
      dsimp only [e]
      rw [mul_div_assoc', hcast, div_self (mul_pos hrpos hrp1).ne']
    rw [hcancel, Real.rpow_one] at hpow
    have hnn2 : 0 ≤ (2 * B) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) :=
      Real.rpow_nonneg (by linarith) _
    nlinarith
  · -- Second term ≥ 1/2
    have h2 : 1 ≤ (2 * B) * h ^ (r * (r - 1) / 2) := by linarith
    set e : ℝ := (2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))
    have he_pos : 0 < e := by positivity
    have hpow := Real.rpow_le_rpow (by norm_num) h2 he_pos.le
    rw [Real.one_rpow, Real.mul_rpow (by linarith) (pow_nonneg hh _)] at hpow
    rw [← Real.rpow_natCast h _, ← Real.rpow_mul hh] at hpow
    have hcancel : ((r * (r - 1) / 2 : ℕ) : ℝ) * e = 1 := by
      have heven : 2 ∣ r * (r - 1) := by
        rcases Nat.even_or_odd r with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨u * (u + u - 1), by ring⟩
        · exact ⟨(2 * u + 1) * u, by
            have : 2 * u + 1 - 1 = 2 * u := by omega
            rw [this]; ring⟩
      have hcast : ((r * (r - 1) / 2 : ℕ) : ℝ) * 2 = (r : ℝ) * ((r : ℝ) - 1) := by
        have hnat : ((r * (r - 1) / 2 * 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by
          rw [Nat.div_mul_cancel heven]
        rw [Nat.cast_mul, Nat.cast_ofNat] at hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hnat
        exact hnat
      dsimp only [e]
      rw [mul_div_assoc', hcast, div_self (mul_pos hrpos hrm1).ne']
    rw [hcancel, Real.rpow_one] at hpow
    have hnn1 : 0 ≤ (2 * A) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) :=
      Real.rpow_nonneg (by linarith) _
    nlinarith

/-- Helper for Subcase C of `huxley_sargos_span`:
bounds `t` in terms of `hsC2 r * (u_t - u_0) * (W^(r+1) * δ)^(2/(r*(r-1)))`. -/
private lemma major_arc_step (r : ℕ) (hr : 3 ≤ r) (n k W δ : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hW1 : 1 ≤ W) (hδ : 0 < δ)
    (P : Polynomial ℝ) (hP_deg : P.degree < r) (hP_int : hasIntDenom P)
    (B : Finset ℕ) (t : ℕ) (hB_card : B.card = t) (ht_ge : 2 * r * (2 * r + 1) ≤ t)
    (u0 ut vt wt : ℕ) (hwt1 : 1 ≤ wt) (hwtW : (wt : ℝ) ≤ W)
    (hut_k : (ut : ℝ) ≤ 2 * k) (hut_approx : |n / (ut : ℝ) - (vt : ℝ) / (wt : ℝ)| < δ)
    (hut_ne : P.eval (ut : ℝ) ≠ (vt : ℝ) / (wt : ℝ))
    (hB_bounds : ∀ u ∈ B, u0 ≤ u ∧ u < ut ∧ k < (u : ℝ) ∧ (u : ℝ) ≤ 2 * k ∧
      ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧ |n / (u : ℝ) - (v : ℝ) / (w : ℝ)| < δ ∧
        P.eval (u : ℝ) = (v : ℝ) / (w : ℝ)) :
    (t : ℝ) ≤ hsC2 r * ((ut - u0 : ℕ) : ℝ) *
      (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hWpos : 0 < W := by linarith
  have hCsep : 0 < sepConst r := sepConst_pos r (by omega)
  have hB_approxP : ∀ u ∈ B, 0 < u ∧ |n / (u : ℝ) - P.eval (u : ℝ)| < δ := by
    intro u hu
    obtain ⟨_, _, huk, _, v, w, _, _, happrox, hval⟩ := hB_bounds u hu
    have hu_pos : 0 < u := by
      have : (0 : ℝ) < (u : ℝ) := lt_trans hk huk
      exact_mod_cast this
    rw [hval]
    exact ⟨hu_pos, happrox⟩
  obtain ⟨A', hA'sub, hA'card, hA'arc⟩ :=
    extract_proper_major_arc r (by omega) n δ hn hδ P hP_deg B hB_approxP
  rw [hB_card] at hA'card
  have hA'_ge2r : 2 * r ≤ A'.card := by nlinarith
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
  set q := minDenom P hP_int
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (minDenom_pos P hP_int)
  have hA'_vals : ∀ u ∈ A', ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧ P.eval (u : ℝ) = (v : ℝ) / (w : ℝ) := by
    intro u hu
    obtain ⟨_, _, _, _, v, w, hw1, hwW, _, hval⟩ := hB_bounds u (hA'sub hu)
    exact ⟨v, w, hw1, hwW, hval⟩
  have hsize := proper_arc_size_bound r (by omega) W hW1 P hP_deg hP_int A' hA'ne hA'_vals
  set a' := A'.min' hA'ne
  set b' := A'.max' hA'ne
  have ha'_mem : a' ∈ B := hA'sub (Finset.min'_mem A' hA'ne)
  have hb'_mem : b' ∈ B := hA'sub (Finset.max'_mem A' hA'ne)
  have ha'_ge : u0 ≤ a' := (hB_bounds a' ha'_mem).1
  have hb'_lt : b' < ut := (hB_bounds b' hb'_mem).2.1
  have ha'_lt_b' : a' < b' := by
    by_contra hle
    push Not at hle
    have hsub_sing : A' ⊆ {a'} := by
      intro z hz
      have h1 := Finset.min'_le A' z hz
      have h2 := Finset.le_max' A' z hz
      exact Finset.mem_singleton.mpr (by omega)
    have := Finset.card_le_card hsub_sing
    simp at this; omega
  have hℓ'_le_h : ((b' - a' : ℕ) : ℝ) ≤ ((ut - u0 : ℕ) : ℝ) := by
    exact_mod_cast (show b' - a' ≤ ut - u0 by omega)
  have hA'_2r : (A'.card : ℝ) ≤ 2 * (r : ℝ) * ((b' - a' : ℕ) : ℝ) *
      (W ^ r / (q : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
    have h2r : 2 * (r : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast hA'_ge2r
    dsimp only [a', b', q] at hsize ⊢
    linarith
  have ht_size : (t : ℝ) ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) * ((b' - a' : ℕ) : ℝ) *
      (W ^ r / (q : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
    have h1 : (t : ℝ) ≤ (2 * (r : ℝ) + 1) * (A'.card : ℝ) := by
      have : (t : ℝ) ≤ (((2 * r + 1) * A'.card : ℕ) : ℝ) := Nat.cast_le.mpr hA'card
      push_cast at this; linarith
    have h2 := mul_le_mul_of_nonneg_left hA'_2r (show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by positivity)
    linarith
  set Aconst : ℝ := (2 : ℝ) ^ (r + 1) * sepConst r * W * δ
  have hAconst_pos : 0 < Aconst := by positivity
  have hC2_ge_maj : 4 * (r : ℝ) * (2 * (r : ℝ) + 1) *
      ((2 : ℝ) ^ (r + 1) * sepConst r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) ≤ hsC2 r := by
    unfold hsC2
    have : 0 ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
        (2 * ((r : ℝ) + 1)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by positivity
    linarith
  have hAW_eq : (Aconst * W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) =
      ((2 : ℝ) ^ (r + 1) * sepConst r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) *
        (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; dsimp only [Aconst]; rw [pow_succ]; ring
  suffices ht_AW : (t : ℝ) ≤ 4 * (r : ℝ) * (2 * (r : ℝ) + 1) * ((ut - u0 : ℕ) : ℝ) *
      (Aconst * W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) by
    rw [hAW_eq] at ht_AW
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2_ge_maj (Nat.cast_nonneg (ut - u0)))
      (Real.rpow_nonneg (show (0 : ℝ) ≤ W ^ (r + 1) * δ by positivity) ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))))
    linarith
  by_cases hq_small : (q : ℝ) * Aconst ≤ 1
  · have hq_small' : (2 : ℝ) ^ (r + 1) * sepConst r * (minDenom P hP_int : ℝ) * W * δ ≤ 1 := by
      dsimp only [q, Aconst] at hq_small; linarith
    have hsep := proper_arc_separation r (by omega) n k W δ (a' : ℝ) (b' : ℝ)
      hn hk hW1 hδ P hP_deg hP_int
      (hB_bounds a' ha'_mem).2.2.1
      (Nat.cast_lt.mpr ha'_lt_b')
      (hB_bounds b' hb'_mem).2.2.2.1
      (hA'arc hA'ne)
      ut vt wt (Nat.cast_lt.mpr hb'_lt) hut_k hwt1 hwtW hut_approx hut_ne hq_small'
    have hℓ'_eq : (b' : ℝ) - (a' : ℝ) = ((b' - a' : ℕ) : ℝ) := (Nat.cast_sub ha'_lt_b'.le).symm
    have hub_le : (ut : ℝ) - (b' : ℝ) ≤ ((ut - u0 : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hb'_lt.le]
      exact_mod_cast (show ut - b' ≤ ut - u0 by omega)
    have hX_pos : 0 < 2 * sepConst r * (q : ℝ) * W * δ := by positivity
    have hX_le : 2 * sepConst r * (q : ℝ) * W * δ ≤ (q : ℝ) * Aconst := by
      dsimp only [Aconst]
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
          _ ≤ (2 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hrest : 0 ≤ sepConst r * (q : ℝ) * W * δ := by positivity
      nlinarith
    have hℓ'_le_d : ((b' - a' : ℕ) : ℝ) ≤
        2 * ((ut - u0 : ℕ) : ℝ) * ((q : ℝ) * Aconst) ^ ((1 : ℝ) / (r : ℝ)) := by
      have hsep' : (1 / 2 : ℝ) * ((b' - a' : ℕ) : ℝ) *
          (2 * sepConst r * (q : ℝ) * W * δ) ^ (-(1 : ℝ) / (r : ℝ)) ≤ ((ut - u0 : ℕ) : ℝ) := by
        rw [← hℓ'_eq]; exact le_trans hsep hub_le
      have hmul_pos := mul_le_mul_of_nonneg_right hsep'
        (Real.rpow_nonneg hX_pos.le ((1 : ℝ) / (r : ℝ)))
      have hcancel : (2 * sepConst r * (q : ℝ) * W * δ) ^ (-(1 : ℝ) / (r : ℝ)) *
          (2 * sepConst r * (q : ℝ) * W * δ) ^ ((1 : ℝ) / (r : ℝ)) = 1 := by
        rw [← Real.rpow_add hX_pos]
        have : -(1 : ℝ) / (r : ℝ) + (1 : ℝ) / (r : ℝ) = 0 := by ring
        rw [this, Real.rpow_zero]
      have h1 : (1 / 2 : ℝ) * ((b' - a' : ℕ) : ℝ) ≤
          ((ut - u0 : ℕ) : ℝ) * (2 * sepConst r * (q : ℝ) * W * δ) ^ ((1 : ℝ) / (r : ℝ)) := by
        have : (1 / 2 : ℝ) * ((b' - a' : ℕ) : ℝ) *
            (2 * sepConst r * (q : ℝ) * W * δ) ^ (-(1 : ℝ) / (r : ℝ)) *
            (2 * sepConst r * (q : ℝ) * W * δ) ^ ((1 : ℝ) / (r : ℝ)) =
            (1 / 2 : ℝ) * ((b' - a' : ℕ) : ℝ) := by
          rw [mul_assoc, hcancel, mul_one]
        linarith
      have hpow_mono := Real.rpow_le_rpow hX_pos.le hX_le (show (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hpow_mono (Nat.cast_nonneg (ut - u0))
      linarith
    have hc2 := rpow_c2_step r hr (q : ℝ) Aconst W hqpos hAconst_pos hWpos hq_small
    calc (t : ℝ)
        ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) * ((b' - a' : ℕ) : ℝ) *
            (W ^ r / (q : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := ht_size
      _ ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
            (2 * ((ut - u0 : ℕ) : ℝ) * ((q : ℝ) * Aconst) ^ ((1 : ℝ) / (r : ℝ))) *
            (W ^ r / (q : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hℓ'_le_d (by positivity))
            (Real.rpow_nonneg (by positivity) _)
      _ = 4 * (r : ℝ) * (2 * (r : ℝ) + 1) * ((ut - u0 : ℕ) : ℝ) *
            (((q : ℝ) * Aconst) ^ ((1 : ℝ) / (r : ℝ)) *
              (W ^ r / (q : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)))) := by ring
      _ ≤ 4 * (r : ℝ) * (2 * (r : ℝ) + 1) * ((ut - u0 : ℕ) : ℝ) *
            (Aconst * W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hc2 (by positivity)
  · push Not at hq_small
    have hWq_le : W ^ r / (q : ℝ) ≤ Aconst * W ^ r := by
      rw [div_le_iff₀ hqpos]
      have : (1 : ℝ) * W ^ r ≤ (q : ℝ) * Aconst * W ^ r :=
        mul_le_mul_of_nonneg_right hq_small.le (pow_nonneg hWpos.le r)
      linarith
    have hpow_le := Real.rpow_le_rpow (by positivity) hWq_le
      (show (0 : ℝ) ≤ (2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) by positivity)
    calc (t : ℝ)
        ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) * ((b' - a' : ℕ) : ℝ) *
            (W ^ r / (q : ℝ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := ht_size
      _ ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) * ((ut - u0 : ℕ) : ℝ) *
            (Aconst * W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hℓ'_le_h (by positivity)) hpow_le
            (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ ≤ 4 * (r : ℝ) * (2 * (r : ℝ) + 1) * ((ut - u0 : ℕ) : ℝ) *
            (Aconst * W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
          have hnn : 0 ≤ (r : ℝ) * (2 * (r : ℝ) + 1) * ((ut - u0 : ℕ) : ℝ) *
              (Aconst * W ^ r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by positivity
          linarith

/-- Core potential-function bound proved by strong induction on `U.card`. -/
lemma huxley_sargos_span (r : ℕ) (hr : 3 ≤ r) (n k W δ : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hW1 : 1 ≤ W) (hδ : 0 < δ) :
    ∀ (m : ℕ) (U : Finset ℕ), U.card = m →
      (∀ u ∈ U, k < (u : ℝ) ∧ (u : ℝ) ≤ 2 * k ∧
        ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧ |n / (u : ℝ) - (v : ℝ) / (w : ℝ)| < δ) →
      ∀ (hne : U.Nonempty),
      (U.card : ℝ) ≤
        2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
          (1 + 2 * (r : ℝ) * (δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / (r : ℝ))) +
        hsC1 r * ((U.max' hne - U.min' hne : ℕ) : ℝ) *
          (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) +
        hsC2 r * ((U.max' hne - U.min' hne : ℕ) : ℝ) *
          (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hm hU hne
    set K0 : ℝ := 2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
      (1 + 2 * (r : ℝ) * (δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / (r : ℝ)))
    set slope : ℝ :=
      hsC1 r * (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) +
      hsC2 r * (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)))
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hWpos : 0 < W := by linarith
    have hCsep : 0 < sepConst r := sepConst_pos r (by omega)
    have hsC1_nn : 0 ≤ hsC1 r := by unfold hsC1; positivity
    have hsC2_nn : 0 ≤ hsC2 r := by unfold hsC2; positivity
    have hslope_nn : 0 ≤ slope := by
      dsimp only [slope]
      exact add_nonneg
        (mul_nonneg hsC1_nn (Real.rpow_nonneg (by positivity) _))
        (mul_nonneg hsC2_nn (Real.rpow_nonneg (by positivity) _))
    have hgoal_iff : (U.card : ℝ) ≤ K0 + slope * ((U.max' hne - U.min' hne : ℕ) : ℝ) →
        (U.card : ℝ) ≤ K0 +
          hsC1 r * ((U.max' hne - U.min' hne : ℕ) : ℝ) *
            (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) +
          hsC2 r * ((U.max' hne - U.min' hne : ℕ) : ℝ) *
            (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
      intro h; dsimp only [slope] at h; linarith
    apply hgoal_iff
    -- Base case: m ≤ 2 * r * (2 * r + 1)
    by_cases hsmall : m ≤ 2 * r * (2 * r + 1)
    · have h1 : (U.card : ℝ) ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) := by
        rw [hm]
        have : (m : ℝ) ≤ ((2 * r * (2 * r + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hsmall
        push_cast at this; linarith
      have h2 : 2 * (r : ℝ) * (2 * (r : ℝ) + 1) ≤ K0 := by
        dsimp only [K0]
        have : (0 : ℝ) ≤ 2 * (r : ℝ) * (δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / (r : ℝ)) := by
          positivity
        nlinarith
      have h3 : 0 ≤ slope * ((U.max' hne - U.min' hne : ℕ) : ℝ) :=
        mul_nonneg hslope_nn (Nat.cast_nonneg _)
      linarith
    push Not at hsmall
    -- Now m > 2 * r * (2 * r + 1) ≥ r
    have hrm : r < m := by nlinarith
    let emb := U.orderEmbOfFin hm
    have hU_mem : ∀ i : Fin m, emb i ∈ U := fun i => Finset.orderEmbOfFin_mem U hm i
    -- Choose rational approximations v(u), w(u) for each u ∈ U
    have hex : ∀ i : Fin m, ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧
        |n / (emb i : ℝ) - (v : ℝ) / (w : ℝ)| < δ :=
      fun i => (hU (emb i) (hU_mem i)).2.2
    choose vf wf hwf1 hwfW hwfapprox using hex
    -- Interpolate the first r points emb 0, ..., emb (r-1)
    let x0 : Fin r → ℕ := fun j => emb ⟨j.val, lt_trans j.isLt hrm⟩
    let y0 : Fin r → ℝ := fun j => (vf ⟨j.val, lt_trans j.isLt hrm⟩ : ℝ) /
      (wf ⟨j.val, lt_trans j.isLt hrm⟩ : ℝ)
    have hx0_mono : StrictMono x0 := fun i j hij =>
      emb.strictMono (Fin.mk_lt_mk.mpr hij)
    have hx0_inj : Function.Injective (fun j : Fin r => (x0 j : ℝ)) :=
      Nat.cast_injective.comp hx0_mono.injective
    let P : Polynomial ℝ := Lagrange.interpolate Finset.univ (fun j : Fin r => (x0 j : ℝ)) y0
    have hP_deg : P.degree < r := by
      have h1 := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin r)))
        (v := fun j => (x0 j : ℝ)) y0 (Set.injOn_of_injective hx0_inj)
      dsimp only [P]; simpa only [Finset.card_univ, Fintype.card_fin] using h1
    have hP_agree : ∀ j : Fin r, P.eval (x0 j : ℝ) = y0 j := fun j =>
      Lagrange.eval_interpolate_at_node y0 (Set.injOn_of_injective hx0_inj) (Finset.mem_univ j)
    -- Check whether all points of U lie on P
    by_cases hall : ∀ i : Fin m, P.eval (emb i : ℝ) = (vf i : ℝ) / (wf i : ℝ)
    · -- Subcase A: all points of U lie on P
      have hU_approxP : ∀ u ∈ U, 0 < u ∧ |n / (u : ℝ) - P.eval (u : ℝ)| < δ := by
        intro u hu
        have hu_pos : 0 < u := by
          have := (hU u hu).1
          have : (0 : ℝ) < (u : ℝ) := lt_trans hk this
          exact_mod_cast this
        have hmem_range : u ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hu
        obtain ⟨i, hi⟩ := hmem_range
        exact ⟨hu_pos, by rw [← hi, hall i]; exact hwfapprox i⟩
      obtain ⟨A', hA'sub, hA'card, hA'arc⟩ :=
        extract_proper_major_arc r (by omega) n δ hn hδ P hP_deg U hU_approxP
      by_cases hA'ne : A'.Nonempty
      · have hmin_mem := hA'sub (Finset.min'_mem A' hA'ne)
        have hmax_mem := hA'sub (Finset.max'_mem A' hA'ne)
        have hlen := proper_arc_length_bound r (by omega) n k δ
          (A'.min' hA'ne : ℝ) (A'.max' hA'ne : ℝ) hn hk hδ P hP_deg
          (hU _ hmin_mem).1 (Nat.cast_le.mpr (Finset.min'_le _ _ (Finset.max'_mem A' hA'ne)))
          (hU _ hmax_mem).2.1 (hA'arc hA'ne)
        have hA'_le_span : A'.card ≤ A'.max' hA'ne - A'.min' hA'ne + 1 := by
          have hsub_Icc : A' ⊆ Finset.Icc (A'.min' hA'ne) (A'.max' hA'ne) := by
            intro z hz
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le A' z hz, Finset.le_max' A' z hz⟩
          have := Finset.card_le_card hsub_Icc
          rw [Nat.card_Icc] at this
          omega
        have hA'_real : (A'.card : ℝ) ≤
            1 + 2 * (r : ℝ) * (δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / (r : ℝ)) := by
          have h1 : (A'.card : ℝ) ≤ ((A'.max' hA'ne - A'.min' hA'ne : ℕ) : ℝ) + 1 := by
            exact_mod_cast hA'_le_span
          have h2 : ((A'.max' hA'ne - A'.min' hA'ne : ℕ) : ℝ) =
              (A'.max' hA'ne : ℝ) - (A'.min' hA'ne : ℝ) :=
            Nat.cast_sub (Finset.min'_le _ _ (Finset.max'_mem A' hA'ne))
          linarith
        have hU_le : (U.card : ℝ) ≤ (2 * (r : ℝ) + 1) * (A'.card : ℝ) := by
          have : (U.card : ℝ) ≤ (((2 * r + 1) * A'.card : ℕ) : ℝ) := Nat.cast_le.mpr hA'card
          push_cast at this; linarith
        have hU_le_K0 : (U.card : ℝ) ≤ K0 := by
          dsimp only [K0]
          have h1 : (U.card : ℝ) ≤ (2 * (r : ℝ) + 1) *
              (1 + 2 * (r : ℝ) * (δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / (r : ℝ))) :=
            le_trans hU_le (mul_le_mul_of_nonneg_left hA'_real (by positivity))
          have h2 : (1 : ℝ) ≤ 2 * (r : ℝ) := by
            have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by positivity)
            (show (0 : ℝ) ≤ 1 + 2 * (r : ℝ) * (δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / (r : ℝ)) by positivity)]
        have h3 : 0 ≤ slope * ((U.max' hne - U.min' hne : ℕ) : ℝ) :=
          mul_nonneg hslope_nn (Nat.cast_nonneg _)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hA'ne
        rw [hA'ne, Finset.card_empty, mul_zero] at hA'card
        omega
    · -- There exists a first index t < m where P(emb t) ≠ vf t / wf t
      push Not at hall
      have hex_nat : ∃ i : ℕ, ∃ hi : i < m, P.eval (emb ⟨i, hi⟩ : ℝ) ≠ (vf ⟨i, hi⟩ : ℝ) / (wf ⟨i, hi⟩ : ℝ) := by
        obtain ⟨i, hi⟩ := hall
        exact ⟨i.val, i.isLt, hi⟩
      let t : ℕ := Nat.find hex_nat
      have ht_spec : ∃ hi : t < m, P.eval (emb ⟨t, hi⟩ : ℝ) ≠ (vf ⟨t, hi⟩ : ℝ) / (wf ⟨t, hi⟩ : ℝ) :=
        Nat.find_spec hex_nat
      obtain ⟨ht_lt, ht_ne⟩ := ht_spec
      have ht_min : ∀ i : Fin m, i.val < t → P.eval (emb i : ℝ) = (vf i : ℝ) / (wf i : ℝ) := by
        intro i hi
        by_contra hne_i
        exact Nat.find_min hex_nat hi ⟨i.isLt, hne_i⟩
      have hr_le_t : r ≤ t := by
        by_contra hlt
        push Not at hlt
        have := hP_agree ⟨t, hlt⟩
        exact ht_ne this
      -- Define suffix U' = {emb i | t ≤ i} (card = m - t < m)
      let U' : Finset ℕ := (Finset.univ.filter (fun i : Fin m => t ≤ i.val)).image emb
      have hU'_sub : U' ⊆ U := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact hU_mem i
      have hU'_card : U'.card = m - t := by
        rw [Finset.card_image_of_injective _ emb.injective]
        have hbij : (Finset.univ.filter (fun i : Fin m => t ≤ i.val)).card = (Finset.Ico t m).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro b hb
            rw [Finset.mem_Ico] at hb
            exact ⟨⟨b, hb.2⟩, by simp [hb.1], rfl⟩
        rw [hbij, Nat.card_Ico]
      have hU'_ne : U'.Nonempty := by
        refine ⟨emb ⟨t, ht_lt⟩, Finset.mem_image.mpr ⟨⟨t, ht_lt⟩, by simp, rfl⟩⟩
      have hU'_min : U'.min' hU'_ne = emb ⟨t, ht_lt⟩ := by
        apply le_antisymm
        · exact Finset.min'_le U' _ (Finset.mem_image.mpr ⟨⟨t, ht_lt⟩, by simp, rfl⟩)
        · apply Finset.le_min'
          intro z hz
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact emb.monotone (Fin.mk_le_mk.mpr hi)
      have hU_min : U.min' hne = emb ⟨0, by omega⟩ := by
        apply le_antisymm
        · exact Finset.min'_le U _ (hU_mem ⟨0, by omega⟩)
        · apply Finset.le_min'
          intro z hz
          have : z ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hz
          obtain ⟨i, rfl⟩ := this
          exact emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hU_max : U.max' hne = emb ⟨m - 1, by omega⟩ := by
        apply le_antisymm
        · apply Finset.max'_le
          intro z hz
          have : z ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hz
          obtain ⟨i, rfl⟩ := this
          exact emb.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))
        · exact Finset.le_max' U _ (hU_mem ⟨m - 1, by omega⟩)
      have hU'_max : U'.max' hU'_ne = emb ⟨m - 1, by omega⟩ := by
        apply le_antisymm
        · apply Finset.max'_le
          intro z hz
          exact Finset.le_max' U z (hU'_sub hz) |> fun h => hU_max ▸ h
        · exact Finset.le_max' U' _ (Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, by simp; omega, rfl⟩)
      -- Apply IH to U'
      have hIH := ih (m - t) (by omega) U' hU'_card (fun u hu => hU u (hU'_sub hu)) hU'_ne
      have hIH' : (U'.card : ℝ) ≤ K0 + slope * ((emb ⟨m - 1, by omega⟩ - emb ⟨t, ht_lt⟩ : ℕ) : ℝ) := by
        rw [hU'_min, hU'_max] at hIH
        dsimp only [slope]; linarith
      -- Span additivity: (emb(m-1) - emb 0) = (emb t - emb 0) + (emb(m-1) - emb t)
      have hspan_add : ((U.max' hne - U.min' hne : ℕ) : ℝ) =
          ((emb ⟨t, ht_lt⟩ - emb ⟨0, by omega⟩ : ℕ) : ℝ) +
          ((emb ⟨m - 1, by omega⟩ - emb ⟨t, ht_lt⟩ : ℕ) : ℝ) := by
        rw [hU_min, hU_max]
        have hle1 : emb ⟨0, by omega⟩ ≤ emb ⟨t, ht_lt⟩ := emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hle2 : emb ⟨t, ht_lt⟩ ≤ emb ⟨m - 1, by omega⟩ := emb.monotone (Fin.mk_le_mk.mpr (by omega))
        have hnat : emb ⟨m - 1, by omega⟩ - emb ⟨0, by omega⟩ =
            (emb ⟨t, ht_lt⟩ - emb ⟨0, by omega⟩) + (emb ⟨m - 1, by omega⟩ - emb ⟨t, ht_lt⟩) := by
          omega
        exact_mod_cast hnat
      -- It suffices to show (t : ℝ) ≤ slope * (emb t - emb 0)!
      suffices ht_bound : (t : ℝ) ≤ slope * ((emb ⟨t, ht_lt⟩ - emb ⟨0, by omega⟩ : ℕ) : ℝ) by
        have hcard_eq : (U.card : ℝ) = (t : ℝ) + (U'.card : ℝ) := by
          rw [hm, hU'_card]
          have hnat : m = t + (m - t) := by omega
          exact_mod_cast hnat
        rw [hcard_eq, hspan_add, mul_add]
        linarith
      -- Split into Subcase B (t < 2 * r * (2 * r + 1)) and Subcase C (t ≥ 2 * r * (2 * r + 1))
      by_cases ht_short : t < 2 * r * (2 * r + 1)
      · -- Subcase B: minor arc spacing on (emb 0, ..., emb (r-1), emb t)
        let x1 : Fin (r + 1) → ℕ := Fin.snoc x0 (emb ⟨t, ht_lt⟩)
        let v1 : Fin (r + 1) → ℕ := Fin.snoc (fun j : Fin r => vf ⟨j.val, lt_trans j.isLt hrm⟩) (vf ⟨t, ht_lt⟩)
        let w1 : Fin (r + 1) → ℕ := Fin.snoc (fun j : Fin r => wf ⟨j.val, lt_trans j.isLt hrm⟩) (wf ⟨t, ht_lt⟩)
        have hx1_mono : StrictMono x1 := by
          intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last j))
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · intro _
              simp only [x1, x0, Fin.snoc_castSucc, Fin.snoc_last]
              exact emb.strictMono (Fin.mk_lt_mk.mpr (lt_of_lt_of_le i'.isLt hr_le_t))
            · intro hij
              simp only [x1, Fin.snoc_castSucc]
              exact hx0_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
        have hx1_real : (fun j : Fin (r + 1) => (x1 j : ℝ)) =
            Fin.snoc (fun j : Fin r => (x0 j : ℝ)) (emb ⟨t, ht_lt⟩ : ℝ) := by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [x1]
        have hy1_real : (fun j : Fin (r + 1) => (v1 j : ℝ) / (w1 j : ℝ)) =
            Fin.snoc y0 ((vf ⟨t, ht_lt⟩ : ℝ) / (wf ⟨t, ht_lt⟩ : ℝ)) := by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [v1, w1, y0]
        have hdd_ne : divDiff r (fun j => (x1 j : ℝ)) (fun j => (v1 j : ℝ) / (w1 j : ℝ)) ≠ 0 := by
          rw [hx1_real, hy1_real]
          have hinj1 : Function.Injective (Fin.snoc (fun j : Fin r => (x0 j : ℝ)) (emb ⟨t, ht_lt⟩ : ℝ)) := by
            rw [← hx1_real]; exact Nat.cast_injective.comp hx1_mono.injective
          rw [divDiff_snoc_of_interp r _ y0 _ _ hinj1 P hP_deg hP_agree]
          apply div_ne_zero
          · exact sub_ne_zero.mpr (Ne.symm ht_ne)
          · refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
            exact sub_ne_zero.mpr (Nat.cast_injective.ne
              (emb.strictMono (Fin.mk_lt_mk.mpr (lt_of_lt_of_le j.isLt hr_le_t))).ne')
        have hspacing := minor_arc_spacing r n k W δ hn hk hW1 hδ.le x1 v1 w1 hx1_mono
          (fun j => by refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [w1, hwf1])
          (fun j => by refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [w1, hwfW])
          (fun j => by
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp only [x1, Fin.snoc_last]; exact ⟨(hU _ (hU_mem _)).1, (hU _ (hU_mem _)).2.1⟩
            · simp only [x1, x0, Fin.snoc_castSucc]; exact ⟨(hU _ (hU_mem _)).1, (hU _ (hU_mem _)).2.1⟩)
          (fun j => by
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp only [x1, v1, w1, Fin.snoc_last]; exact (hwfapprox _).le
            · simp only [x1, x0, v1, w1, Fin.snoc_castSucc]; exact (hwfapprox _).le)
          hdd_ne
        have hx1_ends : x1 (Fin.last r) - x1 0 = emb ⟨t, ht_lt⟩ - emb ⟨0, by omega⟩ := by
          have h0 : x1 0 = emb ⟨0, by omega⟩ := by
            have hz : (0 : Fin (r + 1)) = (⟨0, by omega⟩ : Fin r).castSucc := by ext; rfl
            rw [hz]
            simp only [x1, Fin.snoc_castSucc, x0]
          rw [h0]
          simp only [x1, Fin.snoc_last]
        rw [hx1_ends] at hspacing
        have hlin := minor_arc_linear_step r hr (W ^ (r + 1) * (n / k ^ (r + 1)))
          ((r + 1 : ℝ) * W ^ (r + 1) * δ) ((emb ⟨t, ht_lt⟩ - emb ⟨0, by omega⟩ : ℕ) : ℝ)
          (by positivity) (by positivity) (Nat.cast_nonneg _) hspacing
        have ht_le : (t : ℝ) ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) := by
          have : (t : ℝ) ≤ ((2 * r * (2 * r + 1) : ℕ) : ℝ) := Nat.cast_le.mpr ht_short.le
          push_cast at this; linarith
        have hmul_lin := mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) by positivity)
        have hrew1 : (2 * (W ^ (r + 1) * (n / k ^ (r + 1)))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) =
            (2 : ℝ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) *
              (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) :=
          Real.mul_rpow (by norm_num) (by positivity)
        have hrew2 : (2 * ((r + 1 : ℝ) * W ^ (r + 1) * δ)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) =
            (2 * ((r : ℝ) + 1)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) *
              (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; ring
        rw [hrew1, hrew2] at hmul_lin
        have hC2_ge : 2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
            (2 * ((r : ℝ) + 1)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) ≤ hsC2 r := by
          unfold hsC2
          have : 0 ≤ 4 * (r : ℝ) * (2 * (r : ℝ) + 1) *
              ((2 : ℝ) ^ (r + 1) * sepConst r) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
            positivity
          linarith
        have hterm2_le : 2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
            ((2 * ((r : ℝ) + 1)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) *
              (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)))) ≤
            hsC2 r * (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
          have := mul_le_mul_of_nonneg_right hC2_ge (Real.rpow_nonneg (show (0 : ℝ) ≤ W ^ (r + 1) * δ by positivity) ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))))
          linarith
        have hterm1_eq : 2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
            ((2 : ℝ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) *
              (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)))) =
            hsC1 r * (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) := by
          unfold hsC1; ring
        have hsum_le : 2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
            ((2 : ℝ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) *
              (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) +
             (2 * ((r : ℝ) + 1)) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) *
              (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)))) ≤ slope := by
          dsimp only [slope]; linarith
        have hfinal := mul_le_mul_of_nonneg_right hsum_le
          (Nat.cast_nonneg (emb ⟨t, ht_lt⟩ - emb ⟨0, by omega⟩))
        nlinarith
      · -- Subcase C: long major arc block B = {emb 0, ..., emb (t-1)} with t ≥ 2 * r * (2 * r + 1)
        push Not at ht_short
        let B : Finset ℕ := (Finset.univ.filter (fun i : Fin m => i.val < t)).image emb
        have hB_card : B.card = t := by
          rw [Finset.card_image_of_injective _ emb.injective]
          have hbij : (Finset.univ.filter (fun i : Fin m => i.val < t)).card = (Finset.range t).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_range.mpr hi
            · intro a _ b _ h; exact Fin.ext h
            · intro b hb
              rw [Finset.mem_range] at hb
              exact ⟨⟨b, lt_trans hb ht_lt⟩, by simp [hb], rfl⟩
          rw [hbij, Finset.card_range]
        have hP_int : hasIntDenom P := by
          obtain ⟨D, hDpos, hDint, _⟩ := poly_denom_bound r (by omega) x0
            (fun j => vf ⟨j.val, lt_trans j.isLt hrm⟩)
            (fun j => wf ⟨j.val, lt_trans j.isLt hrm⟩)
            hx0_mono (fun j => hwf1 _) W (fun j => hwfW _) P hP_deg hP_agree
          exact ⟨D, hDpos, hDint⟩
        have hmaj := major_arc_step r hr n k W δ hn hk hW1 hδ P hP_deg hP_int
          B t hB_card ht_short (emb ⟨0, by omega⟩) (emb ⟨t, ht_lt⟩) (vf ⟨t, ht_lt⟩) (wf ⟨t, ht_lt⟩)
          (hwf1 _) (hwfW _) (hU _ (hU_mem ⟨t, ht_lt⟩)).2.1 (hwfapprox _) ht_ne
          (fun u hu => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)),
              emb.strictMono (Fin.mk_lt_mk.mpr hi),
              (hU _ (hU_mem i)).1, (hU _ (hU_mem i)).2.1,
              vf i, wf i, hwf1 i, hwfW i, hwfapprox i, ht_min i hi⟩)
        have h1 : 0 ≤ hsC1 r * (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) *
            ((emb ⟨t, ht_lt⟩ - emb ⟨0, by omega⟩ : ℕ) : ℝ) :=
          mul_nonneg (mul_nonneg hsC1_nn (Real.rpow_nonneg (by positivity) _)) (Nat.cast_nonneg _)
        dsimp only [slope]
        linarith

/-- Main rational-denominator Huxley–Sargos theorem on `(k, k + L]` (with `L ≤ k`, `r ≥ 3`). -/
theorem huxley_sargos_rational (r : ℕ) (hr : 3 ≤ r) (n k L W δ : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hL : 0 < L) (hLk : L ≤ k) (hW1 : 1 ≤ W) (hδ : 0 < δ)
    (U : Finset ℕ)
    (hU : ∀ u ∈ U, k < (u : ℝ) ∧ (u : ℝ) ≤ k + L ∧
      ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧ |n / (u : ℝ) - (v : ℝ) / (w : ℝ)| < δ) :
    (U.card : ℝ) ≤
      2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
        (1 + 2 * (r : ℝ) * (δ * (2 * k) ^ (r + 1) / n) ^ ((1 : ℝ) / (r : ℝ))) +
      hsC1 r * L * (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) +
      hsC2 r * L * (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hWpos : 0 < W := by linarith
  have hCsep : 0 < sepConst r := sepConst_pos r (by omega)
  have hsC1_nn : 0 ≤ hsC1 r := by unfold hsC1; positivity
  have hsC2_nn : 0 ≤ hsC2 r := by unfold hsC2; positivity
  by_cases hne : U.Nonempty
  · have hbound := huxley_sargos_span r hr n k W δ hn hk hW1 hδ U.card U rfl
      (fun u hu => ⟨(hU u hu).1, le_trans (hU u hu).2.1 (by linarith), (hU u hu).2.2⟩) hne
    have hspan_le : ((U.max' hne - U.min' hne : ℕ) : ℝ) ≤ L := by
      rw [Nat.cast_sub (Finset.min'_le U _ (Finset.max'_mem U hne))]
      have hmin := (hU _ (Finset.min'_mem U hne)).1
      have hmax := (hU _ (Finset.max'_mem U hne)).2.1
      linarith
    have h1 : hsC1 r * ((U.max' hne - U.min' hne : ℕ) : ℝ) *
        (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) ≤
        hsC1 r * L * (W ^ (r + 1) * (n / k ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hspan_le hsC1_nn)
        (Real.rpow_nonneg (by positivity) _)
    have h2 : hsC2 r * ((U.max' hne - U.min' hne : ℕ) : ℝ) *
        (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) ≤
        hsC2 r * L * (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hspan_le hsC2_nn)
        (Real.rpow_nonneg (by positivity) _)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity


/-- For fixed `r ∈ [4, 8]`, `k ≥ 2`, and `k^(r-1) ≤ n ≤ k^r`, the rational-denominator
Huxley–Sargos bound gives `(U.card : ℝ) ≤ C_r * k^(3/4) * k^(-1/1120)`. -/
lemma h1_bound_for_r (r : ℕ) (hr4 : 4 ≤ r) (hr8 : r ≤ 8)
    (k n : ℕ) (hk2 : 2 ≤ k) (hn_lo : k ^ (r - 1) ≤ n) (hn_hi : n ≤ k ^ r)
    (U : Finset ℕ)
    (hU : ∀ u ∈ U, k < u ∧ (u : ℝ) ≤ (k : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) ∧
      ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
        |(n : ℝ) / (u : ℝ) - (v : ℝ) / (w : ℝ)| < (k : ℝ) ^ (-(1 / 4 : ℝ))) :
    (U.card : ℝ) ≤
      (2 * (r : ℝ) * (2 * (r : ℝ) + 1) * (1 + 8 * (r : ℝ)) + hsC1 r + hsC2 r) *
        (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (-(1 / 1120 : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_lo_r : (k : ℝ) ^ (r - 1) ≤ (n : ℝ) := by exact_mod_cast hn_lo
  have hn_hi_r : (n : ℝ) ≤ (k : ℝ) ^ r := by exact_mod_cast hn_hi
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (pow_pos hkpos _) hn_lo_r
  set L : ℝ := (k : ℝ) ^ (3 / 4 : ℝ)
  set W : ℝ := (k : ℝ) ^ (1 / 40 : ℝ)
  set δ : ℝ := (k : ℝ) ^ (-(1 / 4 : ℝ))
  have hLpos : 0 < L := Real.rpow_pos_of_pos hkpos _
  have hLk : L ≤ (k : ℝ) := by
    calc (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  have hW1 : 1 ≤ W := Real.one_le_rpow hk1 (by norm_num)
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hkpos _
  have hHS := huxley_sargos_rational r (by omega) (n : ℝ) (k : ℝ) L W δ
    hnpos hkpos hLpos hLk hW1 hδpos U
    (fun u hu => ⟨Nat.cast_lt.mpr (hU u hu).1, (hU u hu).2.1, (hU u hu).2.2⟩)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr4r : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
  have hr8r : (r : ℝ) ≤ (8 : ℝ) := by exact_mod_cast hr8
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hCsep : 0 < sepConst r := sepConst_pos r (by omega)
  have hsC1_nn : 0 ≤ hsC1 r := by unfold hsC1; positivity
  have hsC2_nn : 0 ≤ hsC2 r := by unfold hsC2; positivity
  -- Bound Piece 1: 1 ≤ L * k^(-1/1120)
  have hP1 : (1 : ℝ) ≤ L * (k : ℝ) ^ (-(1 / 1120 : ℝ)) := by
    rw [← Real.rpow_add hkpos]
    exact Real.one_le_rpow hk1 (by norm_num)
  -- Bound Piece 2: (δ * (2 * k)^(r + 1) / n)^(1 / r) ≤ 4 * L * k^(-1/1120)
  have hP2 : (δ * (2 * (k : ℝ)) ^ (r + 1) / (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤
      4 * (L * (k : ℝ) ^ (-(1 / 1120 : ℝ))) := by
    have hinner : δ * (2 * (k : ℝ)) ^ (r + 1) / (n : ℝ) ≤
        (2 : ℝ) ^ (r + 1) * (k : ℝ) ^ (7 / 4 : ℝ) := by
      rw [mul_pow, div_le_iff₀ hnpos]
      have h1 : δ * ((2 : ℝ) ^ (r + 1) * (k : ℝ) ^ (r + 1)) =
          (2 : ℝ) ^ (r + 1) * (k : ℝ) ^ (7 / 4 : ℝ) * (k : ℝ) ^ (r - 1) := by
        dsimp only [δ]
        have hk_split : (k : ℝ) ^ (r + 1) = (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (r - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hk_split]
        have hpow_combine : (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (2 : ℕ) = (k : ℝ) ^ (7 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hkpos]
          congr 1; norm_num
        calc (k : ℝ) ^ (-(1 / 4 : ℝ)) * ((2 : ℝ) ^ (r + 1) * ((k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (r - 1)))
            = (2 : ℝ) ^ (r + 1) * ((k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (2 : ℕ)) * (k : ℝ) ^ (r - 1) := by ring
          _ = (2 : ℝ) ^ (r + 1) * (k : ℝ) ^ (7 / 4 : ℝ) * (k : ℝ) ^ (r - 1) := by rw [hpow_combine]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hn_lo_r (by positivity)
    have hpow := Real.rpow_le_rpow (by positivity) hinner (show (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ) by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) (r + 1),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hkpos.le] at hpow
    have h2le : (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * ((1 : ℝ) / (r : ℝ))) ≤ 4 := by
      have hexp : ((r + 1 : ℕ) : ℝ) * ((1 : ℝ) / (r : ℝ)) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ hrpos]
        push_cast; linarith
      calc (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * ((1 : ℝ) / (r : ℝ)))
          ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 4 := by norm_num
    have hkle : (k : ℝ) ^ ((7 / 4 : ℝ) * ((1 : ℝ) / (r : ℝ))) ≤ L * (k : ℝ) ^ (-(1 / 1120 : ℝ)) := by
      rw [← Real.rpow_add hkpos]
      apply Real.rpow_le_rpow_of_exponent_le hk1
      have h1 : (7 / 4 : ℝ) * ((1 : ℝ) / (r : ℝ)) ≤ 7 / 16 := by
        rw [mul_one_div, div_le_iff₀ hrpos]; linarith
      linarith
    exact le_trans hpow (mul_le_mul h2le hkle (Real.rpow_nonneg hkpos.le _) (by norm_num))
  -- Bound Piece 3: (W^(r+1) * (n / k^(r+1)))^(2 / (r * (r + 1))) ≤ k^(-1/1120)
  have hP3 : (W ^ (r + 1) * ((n : ℝ) / (k : ℝ) ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) ≤
      (k : ℝ) ^ (-(1 / 1120 : ℝ)) := by
    have hnk : (n : ℝ) / (k : ℝ) ^ (r + 1) ≤ (k : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div, div_le_div_iff₀ (pow_pos hkpos _) hkpos, one_mul, pow_succ]
      exact mul_le_mul_of_nonneg_right hn_hi_r hkpos.le
    have hWpow : W ^ (r + 1) = (k : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 40) := by
      dsimp only [W]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
      congr 1; ring
    have hprod_le : W ^ (r + 1) * ((n : ℝ) / (k : ℝ) ^ (r + 1)) ≤ (k : ℝ) ^ (-(31 / 40 : ℝ)) := by
      calc W ^ (r + 1) * ((n : ℝ) / (k : ℝ) ^ (r + 1))
          ≤ (k : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 40) * (k : ℝ) ^ (-1 : ℝ) := by
            rw [hWpow]; exact mul_le_mul_of_nonneg_left hnk (Real.rpow_nonneg hkpos.le _)
        _ = (k : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 40 + (-1 : ℝ)) := (Real.rpow_add hkpos _ _).symm
        _ ≤ (k : ℝ) ^ (-(31 / 40 : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hk1
            push_cast; linarith
    have hpow := Real.rpow_le_rpow (by positivity) hprod_le
      (show (0 : ℝ) ≤ (2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) by positivity)
    rw [← Real.rpow_mul hkpos.le] at hpow
    refine le_trans hpow (Real.rpow_le_rpow_of_exponent_le hk1 ?_)
    have hden_le : (r : ℝ) * ((r : ℝ) + 1) ≤ 72 := by nlinarith
    have hfrac_ge : (2 : ℝ) / 72 ≤ (2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
    nlinarith
  -- Bound Piece 4: (W^(r+1) * δ)^(2 / (r * (r - 1))) ≤ k^(-1/1120)
  have hP4 : (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) ≤
      (k : ℝ) ^ (-(1 / 1120 : ℝ)) := by
    have hWpow : W ^ (r + 1) = (k : ℝ) ^ (((r + 1 : ℕ) : ℝ) / 40) := by
      dsimp only [W]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
      congr 1; ring
    have hprod_le : W ^ (r + 1) * δ ≤ (k : ℝ) ^ (-(1 / 40 : ℝ)) := by
      rw [hWpow]; dsimp only [δ]
      rw [← Real.rpow_add hkpos]
      apply Real.rpow_le_rpow_of_exponent_le hk1
      push_cast; linarith
    have hpow := Real.rpow_le_rpow (by positivity) hprod_le
      (show (0 : ℝ) ≤ (2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) by positivity)
    rw [← Real.rpow_mul hkpos.le] at hpow
    refine le_trans hpow (Real.rpow_le_rpow_of_exponent_le hk1 ?_)
    have hden_le : (r : ℝ) * ((r : ℝ) - 1) ≤ 56 := by nlinarith
    have hfrac_ge : (2 : ℝ) / 56 ≤ (2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
    nlinarith
  -- Combine hHS, hP1, hP2, hP3, hP4
  have hT0 : 2 * (r : ℝ) * (2 * (r : ℝ) + 1) *
      (1 + 2 * (r : ℝ) * (δ * (2 * (k : ℝ)) ^ (r + 1) / (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ))) ≤
      2 * (r : ℝ) * (2 * (r : ℝ) + 1) * (1 + 8 * (r : ℝ)) * (L * (k : ℝ) ^ (-(1 / 1120 : ℝ))) := by
    have hinner : 1 + 2 * (r : ℝ) * (δ * (2 * (k : ℝ)) ^ (r + 1) / (n : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤
        (1 + 8 * (r : ℝ)) * (L * (k : ℝ) ^ (-(1 / 1120 : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hP2 (show (0 : ℝ) ≤ 2 * (r : ℝ) by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ 2 * (r : ℝ) * (2 * (r : ℝ) + 1) by positivity)
    linarith
  have hT1 : hsC1 r * L * (W ^ (r + 1) * ((n : ℝ) / (k : ℝ) ^ (r + 1))) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) ≤
      hsC1 r * L * (k : ℝ) ^ (-(1 / 1120 : ℝ)) :=
    mul_le_mul_of_nonneg_left hP3 (mul_nonneg hsC1_nn hLpos.le)
  have hT2 : hsC2 r * L * (W ^ (r + 1) * δ) ^ ((2 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) ≤
      hsC2 r * L * (k : ℝ) ^ (-(1 / 1120 : ℝ)) :=
    mul_le_mul_of_nonneg_left hP4 (mul_nonneg hsC2_nn hLpos.le)
  linarith

/-- Proof of `OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1.H1`. -/
theorem proof_H1 : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1.H1 := by
  intro d hd
  let C_of : ℕ → ℝ := fun r =>
    2 * (r : ℝ) * (2 * (r : ℝ) + 1) * (1 + 8 * (r : ℝ)) + hsC1 r + hsC2 r
  let C_all : ℝ := ∑ r ∈ Finset.Icc 4 8, C_of r
  have hC_nn : ∀ r ∈ Finset.Icc 4 8, 0 ≤ C_of r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      linarith
    have hCsep : 0 < sepConst r := sepConst_pos r (by omega)
    dsimp only [C_of]; unfold hsC1 hsC2; positivity
  have hC_le : ∀ r, 4 ≤ r → r ≤ 8 → C_of r ≤ C_all := fun r h4 h8 =>
    Finset.single_le_sum hC_nn (Finset.mem_Icc.mpr ⟨h4, h8⟩)
  -- C_all * k^(-1/1120) → 0 as k → ∞
  have htend : Tendsto (fun k : ℕ => C_all * (k : ℝ) ^ (-(1 / 1120 : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 1120 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h2 : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(1 / 1120 : ℝ))) atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using h2.const_mul C_all
  have hev_lt : ∀ᶠ k : ℕ in atTop, C_all * (k : ℝ) ^ (-(1 / 1120 : ℝ)) < d :=
    htend.eventually (gt_mem_nhds hd)
  have hev_ge2 : ∀ᶠ k : ℕ in atTop, 2 ≤ k := eventually_ge_atTop 2
  filter_upwards [hev_lt, hev_ge2] with k hk_lt hk2
  intro n hn_lo hn_hi U hU
  -- Choose r ∈ {4, 5, 6, 7, 8} such that k^(r-1) ≤ n ≤ k^r
  have hex_r : ∃ r : ℕ, 4 ≤ r ∧ r ≤ 8 ∧ k ^ (r - 1) ≤ n ∧ n ≤ k ^ r := by
    by_cases h4 : n ≤ k ^ 4
    · exact ⟨4, by omega, by omega, hn_lo, h4⟩
    · by_cases h5 : n ≤ k ^ 5
      · exact ⟨5, by omega, by omega, Nat.le_of_not_le h4, h5⟩
      · by_cases h6 : n ≤ k ^ 6
        · exact ⟨6, by omega, by omega, Nat.le_of_not_le h5, h6⟩
        · by_cases h7 : n ≤ k ^ 7
          · exact ⟨7, by omega, by omega, Nat.le_of_not_le h6, h7⟩
          · exact ⟨8, by omega, by omega, Nat.le_of_not_le h7, hn_hi⟩
  obtain ⟨r, hr4, hr8, hr_lo, hr_hi⟩ := hex_r
  have hbound := h1_bound_for_r r hr4 hr8 k n hk2 hr_lo hr_hi U hU
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hLpos : (0 : ℝ) < (k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hkpos _
  have hC_step : C_of r * (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (-(1 / 1120 : ℝ)) ≤
      C_all * (k : ℝ) ^ (-(1 / 1120 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (hC_le r hr4 hr8)
      (mul_nonneg hLpos.le (Real.rpow_nonneg hkpos.le (-(1 / 1120 : ℝ))))
    linarith
  have hlt : C_all * (k : ℝ) ^ (-(1 / 1120 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ) <
      d * (k : ℝ) ^ (3 / 4 : ℝ) :=
    mul_lt_mul_of_pos_right hk_lt hLpos
  exact lt_of_le_of_lt (le_trans hbound hC_step) hlt

end Erdos1095H1

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1.H1 :=
  Erdos1095H1.proof_H1
