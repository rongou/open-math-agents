import OMAStatements.S_mo_368401

-- Credit: @UlteriorAI

/-!
# Rational orthogonal Cauchy-like matrices

For the monic node polynomials `P` and `Q`, the row and column residues are
`Q(xᵢ) / P′(xᵢ)` and `-P(yⱼ) / Q′(yⱼ)`. Lagrange interpolation gives their role
in the row Gram matrix. Its determinant supplies a missing rational square root.
Explicit paired nodes cover orders zero through four and order six.

The classical inverse factorization is due to Samuel Schechter. See also Dario Fasino,
*Orthogonal Cauchy-like matrices*, https://doi.org/10.1007/s11075-022-01391-y.
The rational size-two example in the original discussion is due to dan_fulea,
https://mathoverflow.net/questions/368401.
-/

namespace OMA.R_mo_368401_R1

open Finset Lagrange Polynomial OMA.S_mo_368401

/-- Evaluation at two disjoint sets of interpolation nodes gives inverse transition matrices. -/
theorem cauchy_transition {n : ℕ} {x y : Fin n → ℚ} (hx : Function.Injective x)
    (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j) (i k : Fin n) :
    ∑ j, ((nodal univ y).eval (x i) * nodalWeight univ y j / (x i - y j)) *
      ((nodal univ x).eval (y j) * nodalWeight univ x k / (y j - x k)) =
        if i = k then 1 else 0 := by
  classical
  have hdeg : (Lagrange.basis univ x k).degree < ((univ : Finset (Fin n)).card : WithBot ℕ) := by
    rw [degree_basis hx.injOn (mem_univ k)]
    exact_mod_cast Nat.sub_lt (card_pos.mpr ⟨i, mem_univ _⟩) zero_lt_one
  have h := congrArg (Polynomial.eval (x i)) (eq_interpolate (v := y) hy.injOn hdeg)
  rw [interpolate_apply, eval_finsetSum] at h
  simp only [eval_mul, eval_C] at h
  calc
    _ = ∑ j, (Lagrange.basis univ x k).eval (y j) * (Lagrange.basis univ y j).eval (x i) := by
      apply sum_congr rfl
      intro j _
      rw [eval_basis_not_at_node (mem_univ k) (hd k j).symm,
        eval_basis_not_at_node (mem_univ j) (hd i j)]
      ring
    _ = (Lagrange.basis univ x k).eval (x i) := h.symm
    _ = _ := by
      split_ifs with e
      · subst k
        exact eval_basis_self hx.injOn (mem_univ i)
      · exact eval_basis_of_ne (Ne.symm e) (mem_univ i)

/-- The Cauchy residue at a row node in product form. -/
theorem residue_product {n : ℕ} (x y : Fin n → ℚ) (i : Fin n) :
    (nodal univ y).eval (x i) * nodalWeight univ x i =
      (∏ j : Fin n, (x i - y j)) / ∏ j ∈ univ.erase i, (x i - x j) := by
  rw [eval_nodal, nodalWeight, prod_inv_distrib, div_eq_mul_inv]

/-- Square column scalings from the residues give the diagonal row Gram matrix explicitly. -/
theorem diagonal_gram {n : ℕ} {x y r s : Fin n → ℚ} {b : ℚ} (hx : Function.Injective x)
    (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j)
    (hs : ∀ j, s j ^ 2 = -b * ((nodal univ x).eval (y j) * nodalWeight univ y j)) :
    cauchyLike x y r s * (cauchyLike x y r s).transpose = Matrix.diagonal
      (fun i => b * r i ^ 2 / ((nodal univ y).eval (x i) * nodalWeight univ x i)) := by
  classical
  ext i k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, cauchyLike, Matrix.of_apply]
  have hfactor : (nodal univ y).eval (x i) * nodalWeight univ x k ≠ 0 :=
    mul_ne_zero (eval_nodal_not_at_node (fun j _ => hd i j))
      (nodalWeight_ne_zero hx.injOn (mem_univ k))
  apply mul_left_cancel₀ hfactor
  rw [mul_sum]
  calc
    _ = (r i * r k * b) * (∑ j,
        ((nodal univ y).eval (x i) * nodalWeight univ y j / (x i - y j)) *
        ((nodal univ x).eval (y j) * nodalWeight univ x k / (y j - x k))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      have eqsq := hs j
      rw [← neg_sub (x k) (y j), div_neg]
      field_simp [sub_ne_zero.mpr (hd i j), sub_ne_zero.mpr (hd k j)]
      linear_combination (nodal univ y).eval (x i) * nodalWeight univ x k * r i * r k * eqsq
    _ = _ := by
      rw [cauchy_transition hx hy hd]
      split_ifs with e
      · subst k
        field_simp [left_ne_zero_of_mul hfactor, right_ne_zero_of_mul hfactor]
      · simp

theorem gram_of_residues {n : ℕ} {x y r s : Fin n → ℚ} {a b : ℚ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j)
    (hr : ∀ i, a * r i ^ 2 = (nodal univ y).eval (x i) * nodalWeight univ x i)
    (hs : ∀ j, s j ^ 2 = -b * ((nodal univ x).eval (y j) * nodalWeight univ y j)) :
    cauchyLike x y r s * (cauchyLike x y r s).transpose = (b / a) • 1 := by
  rw [diagonal_gram hx hy hd hs]
  ext i k
  rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with e
  · have hne := mul_ne_zero (eval_nodal_not_at_node (s := univ) (fun j _ => hd i j))
        (nodalWeight_ne_zero hx.injOn (mem_univ i))
    rw [← hr] at hne ⊢
    simp [mul_div_mul_right _ _ (right_ne_zero_of_mul hne)]
  · simp

/-- In odd dimension the determinant gives a rational square root of a scalar Gram factor. -/
theorem odd_gram_square {m : ℕ} {M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℚ} {t : ℚ}
    (ht : t ≠ 0) (h : M * M.transpose = t • 1) : ∃ q : ℚ, q ≠ 0 ∧ q ^ 2 = t := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin] at hd
  have hq : (M.det / t ^ m) ^ 2 = t := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ ht))]
    calc
      M.det ^ 2 = t ^ (2 * m + 1) := by simpa [sq] using hd
      _ = t * (t ^ m) ^ 2 := by rw [pow_succ, Nat.mul_comm 2 m, pow_mul, mul_comm]
  refine ⟨_, ?_, hq⟩
  intro hz
  exact ht (by simpa [hz] using hq.symm)

/-- Unit length for all but one row of a rational diagonal Gram matrix forces the last
squared length to be a rational square. -/
theorem last_gram_square {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ} {w : Fin n → ℚ}
    (e : Fin n) (h : M * M.transpose = Matrix.diagonal w) (hw : ∀ i, i ≠ e → w i = 1) :
    M.det ^ 2 = w e := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd
  rw [sq, hd]
  exact prod_eq_single e (fun i _ hi => hw i hi) (by simp)

/-- Completing a single missing row scale by the determinant. -/
theorem complete_row {n : ℕ} {x y s : Fin n → ℚ} (hx : Function.Injective x)
    (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j) (e : Fin n)
    (hr : ∀ i, i ≠ e → ∃ u : ℚ, u ^ 2 = (nodal univ y).eval (x i) * nodalWeight univ x i)
    (hs : ∀ j, s j ^ 2 = -((nodal univ x).eval (y j) * nodalWeight univ y j)) :
    ∃ r : Fin n → ℚ, cauchyLike x y r s * (cauchyLike x y r s).transpose = 1 := by
  classical
  let U (i : Fin n) := (nodal univ y).eval (x i) * nodalWeight univ x i
  have hU (i : Fin n) : U i ≠ 0 := mul_ne_zero
    (eval_nodal_not_at_node (fun j _ => hd i j)) (nodalWeight_ne_zero hx.injOn (mem_univ i))
  let r (i : Fin n) : ℚ := if h : i = e then 1 else (hr i h).choose
  have hr1 (i : Fin n) (hi : i ≠ e) : r i ^ 2 = U i := by
    simpa [r, hi, U] using (hr i hi).choose_spec
  let M := cauchyLike x y r s
  have hg : M * M.transpose = Matrix.diagonal (fun i => r i ^ 2 / U i) := by
    simpa [M, U] using diagonal_gram (r := r) (b := 1) hx hy hd (by simpa using hs)
  have hdet := last_gram_square e hg (fun i hi => by rw [hr1 i hi, div_self (hU i)])
  have hde : M.det ^ 2 = (U e)⁻¹ := by simpa [r] using hdet
  let r' (i : Fin n) := if i = e then M.det⁻¹ else r i
  have hr' (i : Fin n) : 1 * r' i ^ 2 = U i := by
    by_cases h : i = e
    · subst i
      simp [r', inv_pow, hde]
    · simp [r', h, hr1 i h]
  exact ⟨r', by simpa using gram_of_residues (a := 1) (b := 1) hx hy hd hr' (by simpa using hs)⟩

/-- Splitting off the factor indexed by `i` pairs each numerator with a denominator. -/
theorem residue_product_erase {n : ℕ} (x y : Fin n → ℚ) (i : Fin n) :
    (nodal univ y).eval (x i) * nodalWeight univ x i =
      (x i - y i) * ∏ j ∈ univ.erase i, ((x i - y j) / (x i - x j)) := by
  rw [residue_product, ← mul_prod_erase univ (fun j => x i - y j) (mem_univ i),
    prod_div_distrib, mul_div_assoc]

/-- Reflection of the nodes interchanges the signed residues. -/
theorem reflected_residue {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    (nodal univ x).eval (-x i) * nodalWeight univ (fun j => -x j) i =
      -((nodal univ (fun j => -x j)).eval (x i) * nodalWeight univ x i) := by
  rw [residue_product_erase (fun j => -x j) x, residue_product_erase x (fun j => -x j)]
  simp only [sub_neg_eq_add]
  have h (j : Fin n) : (-x i - x j) / (-x i + x j) = (x i + x j) / (x i - x j) := by
    rw [show -x i - x j = -(x i + x j) by ring,
      show -x i + x j = -(x i - x j) by ring, neg_div_neg_eq]
  simp only [h]
  ring

/-- A single list of signed nodes suffices if its residue products share a square class. -/
theorem of_paired_nodes {n : ℕ} (x r : Fin n → ℚ) (d : ℚ) (hd : d ≠ 0)
    (hx : Function.Injective x) (hxy : ∀ i j, x i ≠ -x j)
    (hw : ∀ i, d * r i ^ 2 = (∏ j : Fin n, (x i + x j)) / ∏ j ∈ univ.erase i, (x i - x j)) :
    ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
      cauchyLike x y r s * (cauchyLike x y r s).transpose = 1 := by
  let y (j : Fin n) := -x j
  have hy : Function.Injective y := fun i j h => hx (neg_inj.mp h)
  have hr (i : Fin n) : d * r i ^ 2 = (nodal univ y).eval (x i) * nodalWeight univ x i := by
    simpa [residue_product, y] using hw i
  have hs (j : Fin n) : (d * r j) ^ 2 = -d * ((nodal univ x).eval (y j) * nodalWeight univ y j) := by
    change _ = -d * ((nodal univ x).eval (-x j) * nodalWeight univ (fun k => -x k) j)
    rw [reflected_residue, ← hr j]
    ring
  exact ⟨x, y, r, _, hxy, by simpa [hd] using gram_of_residues hx hy hxy hr hs⟩

set_option maxRecDepth 4096 in
/-- The order-six magnitudes arise by applying `t ↦ 2t - 1` to the anharmonic orbits of
`6` and `7/3` under `t ↦ 1-t` and `t ↦ 1/t`. -/
theorem small_orders {n : ℕ} (hn : n ≤ 4 ∨ n = 6) :
    ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
      cauchyLike x y r s * (cauchyLike x y r s).transpose = 1 := by
  rcases hn with hn | rfl
  · interval_cases n
    · exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, Subsingleton.elim _ _⟩
    · exact of_paired_nodes ![1] ![1] 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact of_paired_nodes ![-1, 9] ![1, 3] (8/5) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact of_paired_nodes ![1, -6, 15] ![1, 3/2, 3] (80/49)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact of_paired_nodes ![-24, 33, -81, 88] ![1, 11/10, 21/26, 209/195] (2880/361)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact of_paired_nodes ![-1/7, 2/3, -7/5, 5/2, -11/3, 11]
      ![1, 259/186, 259/155, 7/4, 7/3, 259/31] (451440/2117843)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- In odd orders at least five, the two residue lists may use independent square classes. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ x y : Fin (2 * k + 1) → ℚ,
  Function.Injective x ∧ Function.Injective y ∧ (∀ i j, x i ≠ y j) ∧
  ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧
    (∀ i, ∃ u : ℚ, a * u ^ 2 =
      (∏ j : Fin (2 * k + 1), (x i - y j)) / ∏ j ∈ univ.erase i, (x i - x j)) ∧
    (∀ j, ∃ v : ℚ, v ^ 2 = -b *
      ((∏ i : Fin (2 * k + 1), (y j - x i)) / ∏ i ∈ univ.erase j, (y j - y i)))

/-- In even orders at least eight, one row residue can be left unchecked. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ x y : Fin (2 * k) → ℚ,
  Function.Injective x ∧ Function.Injective y ∧ (∀ i j, x i ≠ y j) ∧
  ∃ e : Fin (2 * k),
    (∀ i, i ≠ e → ∃ u : ℚ, u ^ 2 =
      (∏ j : Fin (2 * k), (x i - y j)) / ∏ j ∈ univ.erase i, (x i - x j)) ∧
    (∀ j, ∃ v : ℚ, v ^ 2 =
      -((∏ i : Fin (2 * k), (y j - x i)) / ∏ i ∈ univ.erase j, (y j - y i)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_368401.main := by
  intro ho he n
  by_cases hsmall : n ≤ 4 ∨ n = 6
  · exact small_orders hsmall
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst n
    obtain ⟨x, y, hx, hy, hd, e, hr, hs⟩ := he k (by omega)
    choose s hs using hs
    simp_rw [← residue_product] at hr hs
    obtain ⟨r, h⟩ := complete_row hx hy hd e hr hs
    exact ⟨x, y, r, s, hd, h⟩
  · subst n
    obtain ⟨x, y, hx, hy, hd, a, b, ha, hb, hr, hs⟩ := ho k (by omega)
    choose r hr using hr
    choose s hs using hs
    simp_rw [← residue_product] at hr hs
    obtain ⟨q, hq, hq2⟩ := odd_gram_square (div_ne_zero hb ha) (gram_of_residues hx hy hd hr hs)
    have hr' (i : Fin (2 * k + 1)) : b * (r i / q) ^ 2 = (nodal univ y).eval (x i) * nodalWeight univ x i := by
      rw [← hr, div_pow, hq2]
      field_simp
    exact ⟨x, y, fun i => r i / q, s, hd, by simpa [hb] using gram_of_residues hx hy hd hr' hs⟩

end OMA.R_mo_368401_R1
