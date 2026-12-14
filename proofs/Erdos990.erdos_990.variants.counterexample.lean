import FormalConjectures.ErdosProblems.«990»

/-
The core of this file (namespace E990P) is adapted from the formalization of the counterexample
to Erdős Problem 990 in https://github.com/plby/lean-proofs
(src/latest/ErdosProblems/Erdos990.lean), credited there to its informal and formal authors
(including Boris Alexeev and Moe Putterman; see [APSSV26b]). The bridge to the
formal-conjectures variant (namespace OMA990Bridge: support size, the ratio M, and the
small cases n = 1, 2) is new.
-/


open BigOperators Polynomial

namespace E990P

noncomputable def X15 (f : Polynomial ℂ) (d : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1), ‖f.coeff k‖) /
    Real.sqrt (‖f.coeff 0‖ * ‖f.coeff d‖)

def X3 (N K : ℕ) (j : Fin (N + 2)) : ℕ :=
  if j.val = 0 then 0 else K ^ (j.val - 1)

/-- The degree `d = K ^ N` of the lacunary counterexample. -/
def X5 (N K : ℕ) : ℕ :=
  K ^ N

/-- The normalized exponents `λ_j = m_j / d`. -/
noncomputable def X0 (N K : ℕ) (j : Fin (N + 2)) : ℝ :=
  (X3 N K j : ℝ) / (X5 N K : ℝ)

/-- The Vandermonde denominator `Δ_j = ∏_{ℓ ≠ j} |λ_j - λ_ℓ|`. -/
noncomputable def X1 (N K : ℕ) (j : Fin (N + 2)) : ℝ :=
  ∏ l : Fin (N + 2), if l = j then 1 else |X0 N K j -
    X0 N K l|

/-- The quantity called `A_1` in the tex solution. -/
noncomputable def X12₁ (N K : ℕ) : ℝ :=
  Real.sqrt
    (X1 N K (Fin.last (N + 1)) / X1 N K ⟨0, by omega⟩)

/-- The tilt `T = 1 / (sqrt 2 * A_1)`. -/
noncomputable def X2 (N K : ℕ) : ℝ :=
  1 / (Real.sqrt 2 * X12₁ N K)

/-- The point `τ = 2 log T` where the exponential polynomial has its high-order zero. -/
noncomputable def X14 (N K : ℕ) : ℝ :=
  2 * Real.log (X2 N K)

/-- The coefficient
`c_j = (-1)^(s-j) exp (-λ_j τ) / Δ_j`, indexed from `j = 0`.

This is real-valued; it is cast to `ℂ` when building the algebraic polynomial. -/
noncomputable def X8 (N K : ℕ) (j : Fin (N + 2)) : ℝ :=
  (-1 : ℝ) ^ (N + 1 - j.val) *
    Real.exp (-(X0 N K j * X14 N K)) /
      X1 N K j

/-- The lacunary algebraic polynomial `f_{N,K}` from the tex solution. -/
noncomputable def X6 (N K : ℕ) : Polynomial ℂ :=
  ∑ j : Fin (N + 2),
    Polynomial.C ((X8 N K j : ℂ)) *
      Polynomial.X ^ X3 N K j

/-- The positive real root obtained from the high-order zero of the exponential polynomial. -/
noncomputable def X11 (N K : ℕ) : ℝ :=
  Real.exp (X14 N K / X5 N K)

/-- The Lagrange-coefficient identity for an arbitrary polynomial of degree smaller than the
number of interpolation nodes. -/
theorem lagrange_top_coeff_sum {s : ℕ} (α : Fin s → ℝ) (hα : StrictMono α)
    (P : Polynomial ℝ) (hdegree : P.degree < (s : WithBot ℕ)) :
    (∑ j : Fin s, P.eval (α j) / ∏ l ∈ (Finset.univ.erase j), (α j - α l)) =
      P.coeff (s - 1) := by
  have hvs : Set.InjOn α (Finset.univ : Finset (Fin s)) := hα.injective.injOn
  have hdegree' :
      P.degree < (Finset.univ : Finset (Fin s)).card := by
    simpa [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot] using hdegree
  have hcoeff := Lagrange.coeff_eq_sum
    (s := (Finset.univ : Finset (Fin s))) (v := α) hvs (P := P) hdegree'
  rw [Finset.card_univ, Fintype.card_fin] at hcoeff
  simpa [eq_comm] using hcoeff.symm

/-- For an increasing list of interpolation nodes, the signed Lagrange denominator is
`(-1)^(number of nodes to the right)` times the product of the absolute distances. -/
theorem lagrange_denominator_eq_signed_abs_product {s : ℕ} (α : Fin s → ℝ)
    (hα : StrictMono α) (j : Fin s) :
    (∏ l ∈ (Finset.univ.erase j), (α j - α l)) =
      (-1 : ℝ) ^ (s - 1 - j.val) * ∏ l ∈ (Finset.univ.erase j), |α j - α l| := by
  rw [show (Finset.univ.erase j : Finset (Fin s)) = Finset.Iio j ∪ Finset.Ioi j by
    ext l
    simp]
  rw [Finset.prod_union (by simpa [disjoint_comm] using Finset.disjoint_Ioi_Iio j)]
  rw [Finset.prod_union (by simpa [disjoint_comm] using Finset.disjoint_Ioi_Iio j)]
  rw [show ∏ x ∈ Finset.Iio j, (α j - α x) =
      ∏ x ∈ Finset.Iio j, |α j - α x| by
    refine Finset.prod_congr rfl ?_
    intro x hx
    rw [abs_of_pos]
    exact sub_pos.mpr (hα (by simpa using hx))]
  rw [show ∏ x ∈ Finset.Ioi j, (α j - α x) =
      (-1 : ℝ) ^ (Finset.Ioi j).card * ∏ x ∈ Finset.Ioi j, |α j - α x| by
    rw [← Finset.prod_neg]
    refine Finset.prod_congr rfl ?_
    intro x hx
    rw [abs_of_neg]
    · ring
    · exact sub_neg.mpr (hα (by simpa using hx))]
  rw [Fin.card_Ioi]
  ring

theorem counterexamplePolynomial_taylor_coeff_positiveRoot (N K k : ℕ) :
    (((X6 N K).comp
      (Polynomial.X + Polynomial.C (X11 N K : ℂ))).coeff k) =
      ∑ j : Fin (N + 2),
        (X8 N K j : ℂ) *
          (X11 N K : ℂ) ^ (X3 N K j - k) *
            ((X3 N K j).choose k : ℂ) := by
  unfold X6
  rw [Polynomial.sum_comp]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [Polynomial.mul_comp, Polynomial.X_pow_comp, Polynomial.C_comp]
  rw [Polynomial.coeff_C_mul]
  rw [Polynomial.coeff_X_add_C_pow]
  ring

/-- The first exponent in the lacunary support is `0`. -/
theorem counterexampleExponent_zero (N K : ℕ) :
    X3 N K ⟨0, by omega⟩ = 0 := by
  simp [X3]

/-- The last exponent in the lacunary support is the degree `d = K ^ N`. -/
theorem counterexampleExponent_last (N K : ℕ) :
    X3 N K (Fin.last (N + 1)) = X5 N K := by
  simp [X3, X5, Fin.val_last]

/-- The first normalized exponent is `0`. -/
theorem counterexampleLambda_zero (N K : ℕ) :
    X0 N K ⟨0, by omega⟩ = 0 := by
  simp [X0, X3]

/-- The last normalized exponent is `1`, under the construction's hypothesis `K ≥ 1`. -/
theorem counterexampleLambda_last (N K : ℕ) (hK : 0 < K) :
    X0 N K (Fin.last (N + 1)) = 1 := by
  rw [X0, counterexampleExponent_last, X5]
  rw [div_self]
  exact_mod_cast pow_ne_zero N (Nat.ne_of_gt hK)

/-- The lacunary exponent list has no repetitions. -/
theorem counterexampleExponent_injective (N K : ℕ) (hK : 2 ≤ K) :
    Function.Injective (X3 N K) := by
  intro i j hij
  unfold X3 at hij
  split_ifs at hij with hi hj
  · exact Fin.ext (by omega)
  · have hpow_pos : 0 < K ^ (j.val - 1) := Nat.pow_pos (by omega)
    omega
  · have hpow_pos : 0 < K ^ (i.val - 1) := Nat.pow_pos (by omega)
    omega
  · have hsub : i.val - 1 = j.val - 1 := Nat.pow_right_injective hK hij
    exact Fin.ext (by omega)

/-- The lacunary exponent list is strictly increasing. -/
theorem counterexampleExponent_strictMono (N K : ℕ) (hK : 2 ≤ K) :
    StrictMono (X3 N K) := by
  intro i j hij
  unfold X3
  split_ifs with hi hj
  · omega
  · exact Nat.pow_pos (by omega)
  · omega
  · have hsub : i.val - 1 < j.val - 1 := by omega
    exact Nat.pow_lt_pow_right (by omega) hsub

/-- The normalized exponent list has no repetitions. -/
theorem counterexampleLambda_injective (N K : ℕ) (hK : 2 ≤ K) :
    Function.Injective (X0 N K) := by
  intro i j hij
  rw [X0, X0] at hij
  have hdeg : (X5 N K : ℝ) ≠ 0 := by
    unfold X5
    exact_mod_cast (pow_ne_zero N (ne_of_gt (lt_of_lt_of_le (by norm_num) hK)))
  have hm :
      (X3 N K i : ℝ) =
        (X3 N K j : ℝ) := by
    have hm := congr_arg (fun x : ℝ => x * (X5 N K : ℝ)) hij
    field_simp [hdeg] at hm
    exact hm
  exact counterexampleExponent_injective N K hK (Nat.cast_injective hm)

/-- The normalized exponent list is strictly increasing. -/
theorem counterexampleLambda_strictMono (N K : ℕ) (hK : 2 ≤ K) :
    StrictMono (X0 N K) := by
  intro i j hij
  rw [X0, X0]
  have hdeg_pos : 0 < (X5 N K : ℝ) := by
    unfold X5
    positivity
  have hm_nat :
      X3 N K i < X3 N K j :=
    counterexampleExponent_strictMono N K hK hij
  have hm_real :
      (X3 N K i : ℝ) < (X3 N K j : ℝ) := by
    exact_mod_cast hm_nat
  exact div_lt_div_of_pos_right hm_real hdeg_pos

/-- The positive Vandermonde denominator can be written as the product over all other indices. -/
theorem counterexampleDelta_eq_prod_erase (N K : ℕ) (j : Fin (N + 2)) :
    X1 N K j =
      ∏ l ∈ (Finset.univ.erase j),
        |X0 N K j - X0 N K l| := by
  unfold X1
  rw [← Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin (N + 2))))
    (f := fun l => if l = j then 1 else |X0 N K j -
      X0 N K l|) (a := j) (Finset.mem_univ j)]
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl ?_
  intro l hl
  rw [if_neg]
  exact (Finset.mem_erase.mp hl).1

/-- The Vandermonde denominator for the counterexample support is nonzero. -/
theorem counterexampleDelta_ne_zero (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    X1 N K j ≠ 0 := by
  unfold X1
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro l _hl
  split_ifs with hlj
  · exact one_ne_zero
  · have hneq :
        X0 N K j ≠ X0 N K l := by
      intro hlambda
      exact hlj ((counterexampleLambda_injective N K hK hlambda).symm)
    exact abs_ne_zero.mpr (sub_ne_zero.mpr hneq)

/-- The positive Vandermonde denominators are strictly positive. -/
theorem counterexampleDelta_pos (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    0 < X1 N K j := by
  unfold X1
  refine Finset.prod_pos ?_
  intro l _hl
  split_ifs with hlj
  · positivity
  · rw [abs_pos]
    exact sub_ne_zero.mpr (by
      intro h
      exact hlj ((counterexampleLambda_injective N K hK h).symm))

/-- Lagrange's top-coefficient functional in the signed/positive-denominator normalization used
by the counterexample coefficients. -/
theorem counterexample_signed_lagrange_top_coeff_sum
    (N K : ℕ) (hK : 2 ≤ K) (P : Polynomial ℝ)
    (hdegree : P.degree < ((N + 2 : ℕ) : WithBot ℕ)) :
    (∑ j : Fin (N + 2),
        (-1 : ℝ) ^ (N + 1 - j.val) * P.eval (X0 N K j) /
          X1 N K j) =
      P.coeff (N + 1) := by
  have hordinary := lagrange_top_coeff_sum (X0 N K)
    (counterexampleLambda_strictMono N K hK) P hdegree
  have hsub : N + 2 - 1 = N + 1 := by omega
  rw [hsub] at hordinary
  rw [← hordinary]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [counterexampleDelta_eq_prod_erase]
  rw [lagrange_denominator_eq_signed_abs_product (X0 N K)
    (counterexampleLambda_strictMono N K hK) j]
  let A : ℝ := P.eval (X0 N K j)
  let B : ℝ :=
    ∏ l ∈ Finset.univ.erase j, |X0 N K j - X0 N K l|
  let S : ℝ := (-1) ^ (N + 1 - j.val)
  have hS : S ≠ 0 := by
    exact pow_ne_zero _ (by norm_num)
  have hB : B ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro l hl
    have hneq :
        X0 N K j ≠ X0 N K l := by
      intro h
      have hlj := (counterexampleLambda_injective N K hK h)
      exact (Finset.mem_erase.mp hl).1 hlj.symm
    exact abs_ne_zero.mpr (sub_ne_zero.mpr hneq)
  change S * A / B = A / (S * B)
  field_simp [hS, hB]
  have hS_sq : S ^ 2 = 1 := by
    dsimp [S]
    rw [← pow_mul]
    norm_num
  rw [hS_sq, one_mul]

/-- The polynomial in the normalized exponent `λ` whose value is
`choose (d * λ) k` at the counterexample nodes. -/
noncomputable def X13 (d k : ℕ) : Polynomial ℝ :=
  Polynomial.C (((Nat.factorial k : ℕ) : ℝ)⁻¹) *
    (descPochhammer ℝ k).comp (Polynomial.C (d : ℝ) * Polynomial.X)

/-- Evaluating `scaledChoosePolynomial` at an exponent divided by `d` recovers the binomial
coefficient. -/
theorem scaledChoosePolynomial_eval_div (d m k : ℕ) (hd : d ≠ 0) :
    (X13 d k).eval ((m : ℝ) / (d : ℝ)) =
      (m.choose k : ℝ) := by
  unfold X13
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  have hd_real : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [mul_div_cancel₀ _ hd_real]
  rw [Nat.cast_choose_eq_descPochhammer_div]
  rw [div_eq_mul_inv]
  ring

/-- The scaled choose polynomial takes the expected values on the normalized counterexample
support. -/
theorem scaledChoosePolynomial_eval_counterexampleLambda
    (N K k : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    (X13 (X5 N K) k).eval
        (X0 N K j) =
      ((X3 N K j).choose k : ℝ) := by
  rw [X0]
  exact scaledChoosePolynomial_eval_div (X5 N K)
    (X3 N K j) k (by
      unfold X5
      exact pow_ne_zero N (ne_of_gt (by omega)))

/-- The scaled choose polynomial has degree at most the lower index. -/
theorem scaledChoosePolynomial_natDegree_le (d k : ℕ) :
    (X13 d k).natDegree ≤ k := by
  unfold X13
  refine Polynomial.natDegree_mul_le.trans ?_
  have hcomp :
      ((descPochhammer ℝ k).comp (Polynomial.C (d : ℝ) * Polynomial.X)).natDegree ≤ k := by
    calc
      ((descPochhammer ℝ k).comp (Polynomial.C (d : ℝ) * Polynomial.X)).natDegree ≤
          (descPochhammer ℝ k).natDegree *
            (Polynomial.C (d : ℝ) * Polynomial.X).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ k * 1 := by
        rw [descPochhammer_natDegree]
        exact Nat.mul_le_mul_left k (by
          simpa using Polynomial.natDegree_C_mul_X_pow_le (d : ℝ) 1)
      _ = k := by simp
  have hconstant :
      (Polynomial.C (((Nat.factorial k : ℕ) : ℝ)⁻¹)).natDegree ≤ 0 := by
    rw [Polynomial.natDegree_C]
  nlinarith

/-- The top coefficient of the scaled choose polynomial. -/
theorem scaledChoosePolynomial_coeff_self (d k : ℕ) :
    (X13 d k).coeff k =
      (d : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  unfold X13
  rw [Polynomial.coeff_C_mul]
  rw [Polynomial.comp_C_mul_X_coeff]
  rw [show (descPochhammer ℝ k).coeff k = 1 by
    simpa [Polynomial.leadingCoeff, descPochhammer_natDegree] using
      (monic_descPochhammer ℝ k).leadingCoeff]
  rw [one_mul]
  ring

/-- The signed Vandermonde functional applied to binomial coefficients of the lacunary exponents. -/
theorem counterexample_signed_choose_sum_eq_scaledChoose_coeff
    (N K k : ℕ) (hK : 2 ≤ K) (hk : k ≤ N + 1) :
    (∑ j : Fin (N + 2),
        (-1 : ℝ) ^ (N + 1 - j.val) *
          ((X3 N K j).choose k : ℝ) /
            X1 N K j) =
      (X13 (X5 N K) k).coeff (N + 1) := by
  have hdegree :
      (X13 (X5 N K) k).degree <
        ((N + 2 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact WithBot.coe_lt_coe.mpr ((scaledChoosePolynomial_natDegree_le
      (X5 N K) k).trans_lt (show k < N + 2 by omega))
  have hlagrange := counterexample_signed_lagrange_top_coeff_sum N K hK
    (X13 (X5 N K) k) hdegree
  rw [← hlagrange]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [scaledChoosePolynomial_eval_counterexampleLambda N K k hK j]

/-- After Taylor-expanding at `x₀ = exp (τ / d)`, the `k`th coefficient is a nonzero
common exponential factor times the signed Vandermonde functional applied to `m ↦ choose m k`. -/
theorem counterexamplePolynomial_taylor_coeff_eq_signed_choose_sum
    (N K k : ℕ) (hK : 2 ≤ K) :
    (((X6 N K).comp
      (Polynomial.X + Polynomial.C (X11 N K : ℂ))).coeff k) =
      (Real.exp (-(k : ℝ) * X14 N K / (X5 N K : ℝ)) : ℂ) *
        ((∑ j : Fin (N + 2),
            (-1 : ℝ) ^ (N + 1 - j.val) *
              ((X3 N K j).choose k : ℝ) /
                X1 N K j) : ℂ) := by
  rw [counterexamplePolynomial_taylor_coeff_positiveRoot]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  by_cases hmk : X3 N K j < k
  · rw [Nat.choose_eq_zero_of_lt hmk]
    norm_num
  · have hkm : k ≤ X3 N K j := Nat.le_of_not_gt hmk
    have hdeg_real : (X5 N K : ℝ) ≠ 0 := by
      unfold X5
      positivity
    have hpow :
        X11 N K ^ (X3 N K j - k) =
          Real.exp (((X3 N K j - k : ℕ) : ℝ) *
            (X14 N K / (X5 N K : ℝ))) := by
      rw [X11]
      rw [Real.exp_nat_mul]
    have hcast_sub :
        ((X3 N K j - k : ℕ) : ℝ) =
          (X3 N K j : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hkm]
    have hexp :
        Real.exp (-(X0 N K j * X14 N K)) *
            X11 N K ^ (X3 N K j - k) =
          Real.exp (-(k : ℝ) * X14 N K /
            (X5 N K : ℝ)) := by
      rw [hpow, ← Real.exp_add]
      rw [X0]
      rw [hcast_sub]
      apply congrArg Real.exp
      field_simp [hdeg_real]
      ring
    norm_cast
    norm_num
    rw [X8]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      (((-1 : ℝ) ^ (N + 1 - j.val) *
            Real.exp (-(X0 N K j * X14 N K)) *
          (X1 N K j)⁻¹) *
          X11 N K ^ (X3 N K j - k) *
        ↑((X3 N K j).choose k)) =
          (Real.exp (-(X0 N K j * X14 N K)) *
              X11 N K ^ (X3 N K j - k)) *
            ((-1 : ℝ) ^ (N + 1 - j.val) *
              ↑((X3 N K j).choose k) *
                (X1 N K j)⁻¹) := by
        ring
      _ = Real.exp (-(k : ℝ) * X14 N K /
            (X5 N K : ℝ)) *
            ((-1 : ℝ) ^ (N + 1 - j.val) *
              ↑((X3 N K j).choose k) *
                (X1 N K j)⁻¹) := by
        rw [hexp]
      _ = Real.exp ((- (k : ℝ)) * X14 N K /
            (X5 N K : ℝ)) *
            (((-1 : ℝ) ^ (N + 1 - j.val) *
              ↑((X3 N K j).choose k)) *
                (X1 N K j)⁻¹) := by
        ring
      _ = Real.exp (-(↑k * X14 N K) *
            (↑(X5 N K))⁻¹) *
            ((-1 : ℝ) ^ (N + 1 - ↑j) *
              ↑((X3 N K j).choose k) /
                X1 N K j) := by
        rw [div_eq_mul_inv]
        ring_nf

/-- Taylor-expanded at the special positive point, the algebraic polynomial starts in exactly
degree `N + 1`.

This is the polynomial/Taylor version of the tex proof's multiplicity-transfer paragraph: the
Vandermonde identity makes the first `N + 1` Taylor coefficients vanish and the next one nonzero. -/
theorem counterexamplePolynomial_taylor_initial_coefficients_positiveRoot
    (N K : ℕ) (_hN : 1 ≤ N) (hK : 2 ≤ K) :
    (∀ k < N + 1,
      (((X6 N K).comp
        (Polynomial.X + Polynomial.C (X11 N K : ℂ))).coeff k = 0)) ∧
      (((X6 N K).comp
        (Polynomial.X + Polynomial.C (X11 N K : ℂ))).coeff (N + 1) ≠
          0) := by
  constructor
  · intro k hk
    rw [counterexamplePolynomial_taylor_coeff_eq_signed_choose_sum N K k hK]
    have hsigned_complex :
        (∑ j : Fin (N + 2),
          (↑(-1 : ℝ) ^ (N + 1 - ↑j) *
            ↑↑((X3 N K j).choose k) /
              ↑(X1 N K j) : ℂ)) =
          ((X13 (X5 N K) k).coeff (N + 1) : ℂ) := by
      exact_mod_cast counterexample_signed_choose_sum_eq_scaledChoose_coeff N K k hK
        (by omega)
    norm_num
    rw [show
      (∑ x : Fin (N + 2),
        (-1 : ℂ) ^ (N + 1 - ↑x) *
          ↑((X3 N K x).choose k) /
            ↑(X1 N K x)) =
          ((X13 (X5 N K) k).coeff (N + 1) : ℂ) by
        simpa using hsigned_complex]
    have htop_zero :
        (X13 (X5 N K) k).coeff (N + 1) = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((scaledChoosePolynomial_natDegree_le (X5 N K) k).trans_lt hk)
    rw [htop_zero]
    simp
  · rw [counterexamplePolynomial_taylor_coeff_eq_signed_choose_sum N K (N + 1) hK]
    have hsigned_complex :
        (∑ j : Fin (N + 2),
          (↑(-1 : ℝ) ^ (N + 1 - ↑j) *
            ↑↑((X3 N K j).choose (N + 1)) /
              ↑(X1 N K j) : ℂ)) =
          ((X13 (X5 N K) (N + 1)).coeff (N + 1) : ℂ) := by
      exact_mod_cast counterexample_signed_choose_sum_eq_scaledChoose_coeff N K (N + 1) hK
        le_rfl
    norm_num
    rw [show
      (∑ x : Fin (N + 2),
        (-1 : ℂ) ^ (N + 1 - ↑x) *
          ↑((X3 N K x).choose (N + 1)) /
            ↑(X1 N K x)) =
          ((X13 (X5 N K) (N + 1)).coeff (N + 1) : ℂ) by
        simpa using hsigned_complex]
    rw [scaledChoosePolynomial_coeff_self]
    have hd_nat : X5 N K ≠ 0 := by
      unfold X5
      exact pow_ne_zero N (ne_of_gt (by omega : 0 < K))
    have hnum : ((X5 N K : ℝ) ^ (N + 1)) ≠ 0 := by
      exact_mod_cast pow_ne_zero (N + 1) hd_nat
    have hden : (((N + 1).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (N + 1)
    exact_mod_cast div_ne_zero hnum hden

/-- Taylor-expanded at the special positive point, the algebraic polynomial starts in exactly
degree `N + 1`.

This is the polynomial/Taylor version of the tex proof's multiplicity-transfer paragraph: the
Vandermonde identity makes the first `N + 1` Taylor coefficients vanish and the next one nonzero. -/
theorem counterexamplePolynomial_taylor_natTrailingDegree_positiveRoot
    (N K : ℕ) (hN : 1 ≤ N) (hK : 2 ≤ K) :
    ((X6 N K).comp
      (Polynomial.X + Polynomial.C (X11 N K : ℂ))).natTrailingDegree =
        N + 1 := by
  let q :=
    (X6 N K).comp
      (Polynomial.X + Polynomial.C (X11 N K : ℂ))
  have hcoeff := counterexamplePolynomial_taylor_initial_coefficients_positiveRoot N K hN hK
  have hq_ne_zero : q ≠ 0 := by
    intro hq
    exact hcoeff.2 (by simp [q, hq])
  refine le_antisymm ?_ ?_
  · exact Polynomial.natTrailingDegree_le_of_ne_zero hcoeff.2
  · exact Polynomial.le_natTrailingDegree hq_ne_zero hcoeff.1

/-- The positive root has the multiplicity promised by the Vandermonde construction. -/
theorem counterexamplePolynomial_rootMultiplicity_positiveRoot
    (N K : ℕ) (hN : 1 ≤ N) (hK : 2 ≤ K) :
    (X6 N K).rootMultiplicity (X11 N K : ℂ) =
      N + 1 := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  exact counterexamplePolynomial_taylor_natTrailingDegree_positiveRoot N K hN hK

/-- Every coefficient in the displayed lacunary sum is nonzero. -/
theorem counterexampleRealCoeff_ne_zero (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    X8 N K j ≠ 0 := by
  rw [X8]
  refine div_ne_zero ?_ (counterexampleDelta_ne_zero N K hK j)
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.exp_ne_zero _)

/-- At a listed lacunary exponent, the algebraic counterexample has the listed coefficient. -/
theorem counterexamplePolynomial_coeff_exponent
    (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    (X6 N K).coeff (X3 N K j) =
      (X8 N K j : ℂ) := by
  unfold X6
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro i _hi hij
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    exact fun h => hij (counterexampleExponent_injective N K hK h.symm)
  · simp

/-- The support of the algebraic counterexample is exactly the image of the lacunary exponent
list. -/
theorem counterexamplePolynomial_support_eq_image
    (N K : ℕ) (hK : 2 ≤ K) :
    (X6 N K).support =
      (Finset.univ : Finset (Fin (N + 2))).image (X3 N K) := by
  ext m
  rw [Polynomial.mem_support_iff, Finset.mem_image]
  constructor
  · intro hcoeff
    by_contra hnot
    push Not at hnot
    refine hcoeff ?_
    unfold X6
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero ?_
    intro j _hj
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    exact fun h => hnot j (by simp) h.symm
  · rintro ⟨j, _hj, rfl⟩
    rw [counterexamplePolynomial_coeff_exponent N K hK j]
    exact_mod_cast counterexampleRealCoeff_ne_zero N K hK j

/-- Its leading coefficient, at the advertised degree, is nonzero. -/
theorem counterexamplePolynomial_coeff_degree_ne_zero
    (N K : ℕ) (_hN : 1 ≤ N) (hK : 2 ≤ K) :
    (X6 N K).coeff (X5 N K) ≠ 0 := by
  unfold X6
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Fin.last (N + 1))]
  · rw [Polynomial.coeff_C_mul_X_pow, counterexampleExponent_last, if_pos rfl]
    exact_mod_cast counterexampleRealCoeff_ne_zero N K hK (Fin.last (N + 1))
  · intro j _hj hne
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hexp
    have hlast :
        X3 N K j =
          X3 N K (Fin.last (N + 1)) := by
      rw [counterexampleExponent_last]
      exact hexp.symm
    exact hne (counterexampleExponent_injective N K hK hlast)
  · intro hlast
    simp at hlast

/-- The counterexample polynomial has the advertised degree `d = K ^ N`. -/
theorem counterexamplePolynomial_natDegree
    (N K : ℕ) (hN : 1 ≤ N) (hK : 2 ≤ K) :
    (X6 N K).natDegree = X5 N K := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_
    (counterexamplePolynomial_coeff_degree_ne_zero N K hN hK)
  unfold X6
  refine Polynomial.natDegree_sum_le_of_forall_le
    (s := (Finset.univ : Finset (Fin (N + 2))))
    (f := fun j : Fin (N + 2) =>
      Polynomial.C (X8 N K j : ℂ) *
        Polynomial.X ^ X3 N K j) ?_
  intro j _hj
  refine (Polynomial.natDegree_C_mul_X_pow_le
    (X8 N K j : ℂ) (X3 N K j)).trans ?_
  rw [X5]
  rw [X3]
  split_ifs with hzero
  · exact Nat.zero_le _
  · refine Nat.pow_le_pow_right (by omega) ?_
    exact Nat.sub_le_of_le_add (by omega)

/-- Its constant coefficient is nonzero. -/
theorem counterexamplePolynomial_coeff_zero_ne_zero
    (N K : ℕ) (_hN : 1 ≤ N) (hK : 2 ≤ K) :
    (X6 N K).coeff 0 ≠ 0 := by
  unfold X6
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (N + 2))]
  · rw [Polynomial.coeff_C_mul_X_pow, counterexampleExponent_zero, if_pos rfl]
    exact_mod_cast counterexampleRealCoeff_ne_zero N K hK ⟨0, by omega⟩
  · intro j _hj hne
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro hexp
    have hzero :
        X3 N K j =
          X3 N K (⟨0, by omega⟩ : Fin (N + 2)) := by
      rw [counterexampleExponent_zero]
      exact hexp.symm
    exact hne (counterexampleExponent_injective N K hK hzero)
  · intro hfirst
    simp at hfirst

noncomputable def X4
    (N K : ℕ) (j : Fin (N + 2)) : ℝ :=
  Real.sqrt
    (X1 N K ⟨0, by omega⟩ *
      X1 N K (Fin.last (N + 1))) /
    X1 N K j

/-- The exact-height expression
`∑ A_j T ^ (1 - 2 λ_j)` appearing in Proposition `height` of the tex proof. -/
noncomputable def counterexampleHeightFormula (N K : ℕ) : ℝ :=
  ∑ j : Fin (N + 2),
    X4 N K j *
      X2 N K ^ (1 - 2 * X0 N K j)

/-- For the lacunary counterexample, the coefficient ratio is the sum of absolute constructed
coefficients, normalized by the two endpoint coefficients. -/
theorem counterexample_coefficientRatio_eq_sum_normalized_realCoeff
    (N K : ℕ) (hN : 1 ≤ N) (hK : 2 ≤ K) :
    X15 (X6 N K) (X5 N K) =
      (∑ j : Fin (N + 2), ‖(X8 N K j : ℂ)‖) /
        Real.sqrt
          (‖(X8 N K ⟨0, by omega⟩ : ℂ)‖ *
            ‖(X8 N K (Fin.last (N + 1)) : ℂ)‖) := by
  let p := X6 N K
  let d := X5 N K
  have hnatDegree : p.natDegree = d := counterexamplePolynomial_natDegree N K hN hK
  have hsupport_subset_range : p.support ⊆ Finset.range (d + 1) := by
    intro m hm
    have hcoeff : p.coeff m ≠ 0 := by
      simpa [p, Polynomial.mem_support_iff] using hm
    have hmle : m ≤ d := by
      simpa [p, d, hnatDegree] using Polynomial.le_natDegree_of_ne_zero hcoeff
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hmle)
  have hnum_range :
      (∑ k ∈ Finset.range (d + 1), ‖p.coeff k‖) =
        p.sum (fun _ a => ‖a‖) := by
    rw [Polynomial.sum_eq_of_subset (p := p) (s := Finset.range (d + 1))
      (f := fun _ a => ‖a‖) (by simp) hsupport_subset_range]
  have hnum :
      (∑ k ∈ Finset.range (d + 1), ‖p.coeff k‖) =
        ∑ j : Fin (N + 2), ‖(X8 N K j : ℂ)‖ := by
    rw [hnum_range, Polynomial.sum_def, counterexamplePolynomial_support_eq_image N K hK]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl ?_
      intro j _hj
      rw [counterexamplePolynomial_coeff_exponent N K hK j]
    · intro i _hi j _hj hij
      exact counterexampleExponent_injective N K hK hij
  have hcoeff_zero :
      p.coeff 0 = (X8 N K ⟨0, by omega⟩ : ℂ) := by
    change (X6 N K).coeff 0 =
      (X8 N K ⟨0, by omega⟩ : ℂ)
    let i0 : Fin (N + 2) := ⟨0, by omega⟩
    change (X6 N K).coeff (X3 N K i0) =
      (X8 N K i0 : ℂ)
    exact counterexamplePolynomial_coeff_exponent N K hK i0
  have hcoeff_last :
      p.coeff d = (X8 N K (Fin.last (N + 1)) : ℂ) := by
    change (X6 N K).coeff (X5 N K) =
      (X8 N K (Fin.last (N + 1)) : ℂ)
    simpa [counterexampleExponent_last] using
      counterexamplePolynomial_coeff_exponent N K hK (Fin.last (N + 1))
  unfold X15
  simp only [p, d] at hnum hcoeff_zero hcoeff_last
  rw [hnum, hcoeff_zero, hcoeff_last]

/-- The normalized size of each real coefficient is the corresponding term in the exact
height formula. -/
theorem counterexampleRealCoeff_norm_eq_tilt_power_div_delta
    (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    ‖(X8 N K j : ℂ)‖ =
      X2 N K ^ (-2 * X0 N K j) /
        X1 N K j := by
  have hΔ_pos : 0 < X1 N K j := counterexampleDelta_pos N K hK j
  have hA₁_pos : 0 < X12₁ N K := by
    unfold X12₁
    exact Real.sqrt_pos.mpr (div_pos
      (counterexampleDelta_pos N K hK (Fin.last (N + 1)))
      (counterexampleDelta_pos N K hK ⟨0, by omega⟩))
  have hT_pos : 0 < X2 N K := by
    unfold X2
    positivity
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold X8
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos hΔ_pos]
  rw [X14, Real.rpow_def_of_pos hT_pos]
  congr 1
  ring_nf

theorem counterexampleRealCoeff_endpoint_norm_sqrt
    (N K : ℕ) (hK : 2 ≤ K) :
    Real.sqrt
      (‖(X8 N K ⟨0, by omega⟩ : ℂ)‖ *
        ‖(X8 N K (Fin.last (N + 1)) : ℂ)‖) =
      X2 N K ^ (-1 : ℝ) /
        Real.sqrt (X1 N K ⟨0, by omega⟩ *
          X1 N K (Fin.last (N + 1))) := by
  have hΔ₀_pos : 0 < X1 N K ⟨0, by omega⟩ :=
    counterexampleDelta_pos N K hK ⟨0, by omega⟩
  have hΔs_pos : 0 < X1 N K (Fin.last (N + 1)) :=
    counterexampleDelta_pos N K hK (Fin.last (N + 1))
  have hA₁_pos : 0 < X12₁ N K := by
    unfold X12₁
    exact Real.sqrt_pos.mpr (div_pos hΔs_pos hΔ₀_pos)
  have hT_pos : 0 < X2 N K := by
    unfold X2
    positivity
  have hTinv_nonneg : 0 ≤ X2 N K ^ (-1 : ℝ) :=
    Real.rpow_nonneg hT_pos.le _
  rw [counterexampleRealCoeff_norm_eq_tilt_power_div_delta N K hK ⟨0, by omega⟩]
  rw [counterexampleRealCoeff_norm_eq_tilt_power_div_delta N K hK (Fin.last (N + 1))]
  rw [counterexampleLambda_zero, counterexampleLambda_last N K (by omega : 0 < K)]
  simp only [mul_zero, Real.rpow_zero, mul_one]
  change Real.sqrt ((1 / X1 N K ⟨0, by omega⟩) *
      (X2 N K ^ (-2 : ℝ) /
        X1 N K (Fin.last (N + 1)))) =
    X2 N K ^ (-1 : ℝ) /
      Real.sqrt (X1 N K ⟨0, by omega⟩ *
        X1 N K (Fin.last (N + 1)))
  rw [show X2 N K ^ (-2 : ℝ) =
      (X2 N K ^ (-1 : ℝ)) ^ 2 by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hT_pos.le]
    norm_num]
  rw [show (1 / X1 N K ⟨0, by omega⟩) *
      ((X2 N K ^ (-1 : ℝ)) ^ 2 /
        X1 N K (Fin.last (N + 1))) =
      (X2 N K ^ (-1 : ℝ)) ^ 2 /
        (X1 N K ⟨0, by omega⟩ *
          X1 N K (Fin.last (N + 1))) by
    field_simp [hΔ₀_pos.ne', hΔs_pos.ne']]
  rw [Real.sqrt_div (sq_nonneg _)
    (X1 N K ⟨0, by omega⟩ *
      X1 N K (Fin.last (N + 1)))]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hTinv_nonneg]

theorem counterexample_normalized_realCoeff_norm_eq_heightTerm
    (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    ‖(X8 N K j : ℂ)‖ /
        Real.sqrt
          (‖(X8 N K ⟨0, by omega⟩ : ℂ)‖ *
            ‖(X8 N K (Fin.last (N + 1)) : ℂ)‖) =
      X4 N K j *
        X2 N K ^ (1 - 2 * X0 N K j) := by
  have hΔj_pos : 0 < X1 N K j := counterexampleDelta_pos N K hK j
  have hΔ₀_pos : 0 < X1 N K ⟨0, by omega⟩ :=
    counterexampleDelta_pos N K hK ⟨0, by omega⟩
  have hΔs_pos : 0 < X1 N K (Fin.last (N + 1)) :=
    counterexampleDelta_pos N K hK (Fin.last (N + 1))
  have hA₁_pos : 0 < X12₁ N K := by
    unfold X12₁
    exact Real.sqrt_pos.mpr (div_pos hΔs_pos hΔ₀_pos)
  have hT_pos : 0 < X2 N K := by
    unfold X2
    positivity
  have hsqrtΔ_ne :
      Real.sqrt (X1 N K ⟨0, by omega⟩ *
        X1 N K (Fin.last (N + 1))) ≠ 0 := by
    exact Real.sqrt_ne_zero (mul_pos hΔ₀_pos hΔs_pos).le |>.mpr
      (mul_pos hΔ₀_pos hΔs_pos).ne'
  have hTinv_ne : X2 N K ^ (-1 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hT_pos _).ne'
  rw [counterexampleRealCoeff_norm_eq_tilt_power_div_delta N K hK j]
  rw [counterexampleRealCoeff_endpoint_norm_sqrt N K hK]
  unfold X4
  rw [show X2 N K ^ (1 - 2 * X0 N K j) =
      X2 N K ^ (-2 * X0 N K j) /
        X2 N K ^ (-1 : ℝ) by
    rw [← Real.rpow_sub hT_pos]
    congr 1
    ring]
  field_simp [hΔj_pos.ne', hTinv_ne, hsqrtΔ_ne]

/-- The coefficient ratio equals the exact height expression from the tex proof. -/
theorem counterexample_coefficientRatio_eq_heightFormula
    (N K : ℕ) (hN : 1 ≤ N) (hK : 2 ≤ K) :
    X15 (X6 N K) (X5 N K) =
      counterexampleHeightFormula N K := by
  rw [counterexample_coefficientRatio_eq_sum_normalized_realCoeff N K hN hK]
  rw [Finset.sum_div]
  unfold counterexampleHeightFormula
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact counterexample_normalized_realCoeff_norm_eq_heightTerm N K hK j

/-- The first height amplitude is the `A_1` normalization from the tex proof. -/
theorem counterexampleHeightAmplitude_zero_eq_A₁ (N K : ℕ) (hK : 2 ≤ K) :
    X4 N K ⟨0, by omega⟩ = X12₁ N K := by
  let Δ₀ := X1 N K ⟨0, by omega⟩
  let Δs := X1 N K (Fin.last (N + 1))
  have hΔ₀_pos : 0 < Δ₀ := counterexampleDelta_pos N K hK ⟨0, by omega⟩
  have hΔs_pos : 0 < Δs := counterexampleDelta_pos N K hK (Fin.last (N + 1))
  have hsqrt_Δ₀_ne : Real.sqrt Δ₀ ≠ 0 := Real.sqrt_ne_zero hΔ₀_pos.le |>.mpr hΔ₀_pos.ne'
  unfold X4 X12₁
  change Real.sqrt (Δ₀ * Δs) / Δ₀ = Real.sqrt (Δs / Δ₀)
  rw [Real.sqrt_div hΔs_pos.le]
  field_simp [hsqrt_Δ₀_ne]
  rw [Real.sqrt_mul hΔ₀_pos.le]
  ring_nf
  rw [Real.sq_sqrt hΔ₀_pos.le]
  ring

/-- The first height-formula term is exactly `1 / √2`. -/
theorem counterexample_heightFormula_zero_term_eq (N K : ℕ) (hK : 2 ≤ K) :
    X4 N K ⟨0, by omega⟩ *
        X2 N K ^
          (1 - 2 * X0 N K ⟨0, by omega⟩) =
      1 / Real.sqrt 2 := by
  have hA₁_pos : 0 < X12₁ N K := by
    unfold X12₁
    exact Real.sqrt_pos.mpr (div_pos
      (counterexampleDelta_pos N K hK (Fin.last (N + 1)))
      (counterexampleDelta_pos N K hK ⟨0, by omega⟩))
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))
  rw [counterexampleHeightAmplitude_zero_eq_A₁ N K hK]
  rw [counterexampleLambda_zero]
  norm_num
  unfold X2
  field_simp [hA₁_pos.ne', hsqrt2_ne]

/-- The fixed-`N` limit of the `j`th term in the height formula.

The surviving terms are the first endpoint, the exponent-`1` term, and the last endpoint. -/
noncomputable def X10 (N : ℕ) (j : Fin (N + 2)) : ℝ :=
  if j.val = 0 then 1 / Real.sqrt 2
  else if j.val = 1 then 1 / Real.sqrt 2
  else if j.val = N + 1 then Real.sqrt 2
  else 0

/-- The height-formula term indexed by the constant term tends to `1/√2`. -/
theorem counterexample_heightFormula_zero_term_tendsto
    (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ =>
        X4 N K ⟨0, by omega⟩ *
          X2 N K ^
            (1 - 2 * X0 N K ⟨0, by omega⟩))
      Filter.atTop
      (nhds (1 / Real.sqrt 2)) := by
  refine tendsto_const_nhds.congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  exact (counterexample_heightFormula_zero_term_eq N K hK).symm

/-- Ratios of height amplitudes cancel to the reciprocal ratio of positive Vandermonde
denominators. -/
theorem counterexampleHeightAmplitude_div_zero_eq_delta_ratio
    (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    X4 N K j /
        X4 N K ⟨0, by omega⟩ =
      X1 N K ⟨0, by omega⟩ / X1 N K j := by
  let Δ₀ := X1 N K ⟨0, by omega⟩
  let Δs := X1 N K (Fin.last (N + 1))
  let Δj := X1 N K j
  have hΔ₀_pos : 0 < Δ₀ := counterexampleDelta_pos N K hK ⟨0, by omega⟩
  have hΔs_pos : 0 < Δs := counterexampleDelta_pos N K hK (Fin.last (N + 1))
  have hΔj_pos : 0 < Δj := counterexampleDelta_pos N K hK j
  have hS_ne : Real.sqrt (Δ₀ * Δs) ≠ 0 := by
    exact Real.sqrt_ne_zero (mul_pos hΔ₀_pos hΔs_pos).le |>.mpr
      (mul_pos hΔ₀_pos hΔs_pos).ne'
  unfold X4
  change (Real.sqrt (Δ₀ * Δs) / Δj) / (Real.sqrt (Δ₀ * Δs) / Δ₀) = Δ₀ / Δj
  field_simp [hS_ne, hΔ₀_pos.ne', hΔj_pos.ne']

/-- The finite product of correction factors for `Δ_0 / Δ_1`. -/
noncomputable def counterexampleFirstDeltaCorrectionProduct (N K : ℕ) : ℝ :=
  ∏ r : Fin N, (1 - (K : ℝ) ^ (-((r.val + 1 : ℕ) : ℝ)))⁻¹

/-- The explicit product formula for `Δ_0 / Δ_1` from the tex proof. -/
theorem counterexample_delta_zero_div_one_eq_correctionProduct
    (N K : ℕ) (hN : 1 ≤ N) (hK : 2 ≤ K) :
    X1 N K ⟨0, by omega⟩ / X1 N K ⟨1, by omega⟩ =
      counterexampleFirstDeltaCorrectionProduct N K := by
  have hlambda0 : X0 N K ⟨0, by omega⟩ = 0 :=
    counterexampleLambda_zero N K
  have hlambda0_fin : X0 N K (0 : Fin (N + 2)) = 0 := by
    simpa using counterexampleLambda_zero N K
  have hdelta0 :
      X1 N K ⟨0, by omega⟩ =
        ∏ i : Fin (N + 1), X0 N K i.succ := by
    unfold X1
    rw [Fin.prod_univ_succ]
    simp only [Fin.zero_eta, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl ?_
    intro i _hi
    rw [hlambda0_fin, zero_sub, abs_neg]
    rw [abs_of_nonneg]
    · simp [Fin.succ_ne_zero]
    have hnonneg :
        0 ≤ X0 N K i.succ := by
      have hlt := counterexampleLambda_strictMono N K hK
        (show (0 : Fin (N + 2)) < i.succ by simp)
      rw [hlambda0_fin] at hlt
      exact hlt.le
    exact hnonneg
  have hdelta1 :
      X1 N K ⟨1, by omega⟩ =
        X0 N K ⟨1, by omega⟩ *
          ∏ r : Fin N,
            (X0 N K r.succ.succ -
              X0 N K ⟨1, by omega⟩) := by
    unfold X1
    rw [Fin.prod_univ_succ]
    have hzeroFactor :
        (if (0 : Fin (N + 2)) = ⟨1, by omega⟩ then (1 : ℝ)
          else |X0 N K ⟨1, by omega⟩ -
            X0 N K (0 : Fin (N + 2))|) =
          X0 N K ⟨1, by omega⟩ := by
      rw [hlambda0_fin, sub_zero]
      rw [abs_of_nonneg]
      · rw [if_neg
          (by norm_num :
            (0 : Fin (N + 2)) ≠
              ⟨1, Nat.succ_lt_succ (Nat.succ_pos N)⟩)]
      have hlt := counterexampleLambda_strictMono N K hK
        (show (0 : Fin (N + 2)) < ⟨1, by omega⟩ by norm_num)
      rw [hlambda0_fin] at hlt
      exact hlt.le
    rw [hzeroFactor]
    rw [Fin.prod_univ_succ]
    rw [if_pos (by rfl)]
    rw [one_mul]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro r _hr
    have hne : r.succ.succ ≠ (⟨1, by omega⟩ : Fin (N + 2)) := by
      exact Fin.ne_of_val_ne (by simp)
    rw [if_neg hne]
    rw [abs_of_neg]
    · ring
    · exact sub_neg.mpr (counterexampleLambda_strictMono N K hK
        (show (⟨1, by omega⟩ : Fin (N + 2)) < r.succ.succ by
          exact Fin.mk_lt_mk.mpr (by omega)))
  rw [hdelta0, hdelta1]
  rw [Fin.prod_univ_succ]
  have hlambda1_pos :
      X0 N K ⟨1, by omega⟩ ≠ 0 := by
    have hlt := counterexampleLambda_strictMono N K hK
      (show (0 : Fin (N + 2)) < ⟨1, by omega⟩ by norm_num)
    rw [hlambda0_fin] at hlt
    exact hlt.ne'
  rw [show (X0 N K (Fin.succ 0)) =
      X0 N K ⟨1, by omega⟩ by rfl]
  field_simp [hlambda1_pos]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro r _hr
  rw [X0, X0]
  simp only [X3, X5, Fin.val_succ, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right, Nat.cast_pow]
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hq_ne : (K : ℝ) ^ (r.val + 1) ≠ 0 := pow_ne_zero _ hK_pos.ne'
  have hd_ne : (K : ℝ) ^ N ≠ 0 := pow_ne_zero _ hK_pos.ne'
  have hneg :
      (K : ℝ) ^ (-(((r.val + 1 : ℕ) : ℝ))) =
        ((K : ℝ) ^ (r.val + 1))⁻¹ := by
    rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
  rw [hneg]
  norm_num
  field_simp [hq_ne, hd_ne]

/-- The explicit correction product for `Δ_0 / Δ_1` tends to `1`. -/
theorem counterexample_first_delta_correctionProduct_tendsto
    (N : ℕ) :
    Filter.Tendsto
      (fun K : ℕ => counterexampleFirstDeltaCorrectionProduct N K)
      Filter.atTop
      (nhds 1) := by
  have hprod :
      Filter.Tendsto
        (fun K : ℕ =>
          ∏ r : Fin N, (1 - (K : ℝ) ^ (-((r.val + 1 : ℕ) : ℝ)))⁻¹)
        Filter.atTop
        (nhds (∏ _r : Fin N, (1 : ℝ))) := by
    exact tendsto_finsetProd Finset.univ (fun r _hr => by
      have he_pos : 0 < (((r.val + 1 : ℕ) : ℝ)) := by positivity
      have hz :
          Filter.Tendsto
            (fun K : ℕ => (K : ℝ) ^ (-(((r.val + 1 : ℕ) : ℝ))))
            Filter.atTop
            (nhds 0) :=
        (tendsto_rpow_neg_atTop he_pos).comp tendsto_natCast_atTop_atTop
      have hsub :
          Filter.Tendsto
            (fun K : ℕ => 1 - (K : ℝ) ^ (-(((r.val + 1 : ℕ) : ℝ))))
            Filter.atTop
            (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hz
      have hinv := hsub.inv₀ (by norm_num : (1 - (0 : ℝ)) ≠ 0)
      simpa using hinv)
  simpa [counterexampleFirstDeltaCorrectionProduct] using hprod

/-- In the tex notation, `R_1 = Δ_0 / Δ_1 → 1`. -/
theorem counterexample_delta_zero_div_one_tendsto
    (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ =>
        X1 N K ⟨0, by omega⟩ /
          X1 N K ⟨1, by omega⟩)
      Filter.atTop
      (nhds 1) := by
  refine (counterexample_first_delta_correctionProduct_tendsto N).congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  exact (counterexample_delta_zero_div_one_eq_correctionProduct N K hN hK).symm

/-- The tilt `T` is eventually positive. -/
theorem eventually_counterexampleTilt_pos (N : ℕ) :
    ∀ᶠ K in Filter.atTop, 0 < X2 N K := by
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  have hA₁_pos : 0 < X12₁ N K := by
    unfold X12₁
    exact Real.sqrt_pos.mpr (div_pos
      (counterexampleDelta_pos N K hK (Fin.last (N + 1)))
      (counterexampleDelta_pos N K hK ⟨0, by omega⟩))
  unfold X2
  positivity

theorem counterexample_log_nat_mul_rpow_neg_tendsto_zero (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto (fun K : ℕ => Real.log (K : ℝ) * (K : ℝ) ^ (-(N : ℝ)))
      Filter.atTop (nhds 0) := by
  have hLittle :
      (fun x : ℝ => Real.log x) =o[Filter.atTop]
        (fun x : ℝ => x ^ ((N : ℝ) / 2)) := by
    exact isLittleO_log_rpow_atTop (by positivity)
  have hdiv :
      Filter.Tendsto
        (fun x : ℝ => Real.log x / (x ^ ((N : ℝ) / 2)))
        Filter.atTop (nhds 0) :=
    hLittle.tendsto_div_nhds_zero
  have hpow :
      Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ (-(N : ℝ) / 2))
        Filter.atTop (nhds 0) := by
    have hpos : 0 < (N : ℝ) / 2 := by positivity
    simpa [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
  have hprod := (hdiv.comp tendsto_natCast_atTop_atTop).mul hpow
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_atTop.2 ⟨1, fun K hK => hK⟩] with K hK
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  rw [div_eq_mul_inv]
  rw [show ((N : ℝ) * 2⁻¹) = ((N : ℝ) / 2) by ring]
  change (Real.log (K : ℝ) * ((K : ℝ) ^ ((N : ℝ) / 2))⁻¹) *
      (K : ℝ) ^ (-(N : ℝ) / 2) =
    Real.log (K : ℝ) * (K : ℝ) ^ (-(N : ℝ))
  rw [mul_assoc]
  rw [← Real.rpow_neg hK_pos.le ((N : ℝ) / 2)]
  rw [← Real.rpow_add hK_pos]
  congr 2
  ring

theorem counterexampleDelta_last_formula (N K : ℕ) (hK : 2 ≤ K) :
    X1 N K (Fin.last (N + 1)) =
      ∏ i : Fin (N + 1), (1 - X0 N K i.castSucc) := by
  have hlast : X0 N K (Fin.last (N + 1)) = 1 :=
    counterexampleLambda_last N K (by omega)
  unfold X1
  rw [Fin.prod_univ_castSucc]
  rw [if_pos rfl, mul_one]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  have hne : i.castSucc ≠ Fin.last (N + 1) := Fin.castSucc_ne_last i
  rw [if_neg hne]
  rw [hlast]
  rw [abs_of_nonneg]
  have hle : X0 N K i.castSucc ≤ 1 := by
    have hlt := counterexampleLambda_strictMono N K hK (Fin.castSucc_lt_last i)
    rw [hlast] at hlt
    exact hlt.le
  linarith

theorem counterexampleDelta_zero_formula (N K : ℕ) (hK : 2 ≤ K) :
    X1 N K ⟨0, by omega⟩ =
      ∏ i : Fin (N + 1), X0 N K i.succ := by
  have hlambda0_fin : X0 N K (0 : Fin (N + 2)) = 0 := by
    simpa using counterexampleLambda_zero N K
  unfold X1
  rw [Fin.prod_univ_succ]
  simp only [Fin.zero_eta, ↓reduceIte, one_mul]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  rw [hlambda0_fin, zero_sub, abs_neg]
  rw [abs_of_nonneg]
  · simp [Fin.succ_ne_zero]
  have hnonneg :
      0 ≤ X0 N K i.succ := by
    have hlt := counterexampleLambda_strictMono N K hK
      (show (0 : Fin (N + 2)) < i.succ by simp)
    rw [hlambda0_fin] at hlt
    exact hlt.le
  exact hnonneg

noncomputable def X7
    (N K : ℕ) (j l : Fin (N + 2)) : ℝ :=
  if l.val = 0 then 1
  else if l = j then 1
  else if l.val = N + 1 then (1 - X0 N K j)⁻¹
  else
    X0 N K l /
      |X0 N K j - X0 N K l|

noncomputable def X9
    (N : ℕ) (j l : Fin (N + 2)) : ℝ :=
  if l.val = 0 then 1
  else if l = j then 1
  else if l.val = N + 1 then 1
  else if l.val < j.val then 0
  else 1

theorem counterexample_delta_zero_div_eq_prod_factor
    (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2))
    (hj0 : j.val ≠ 0) (hjlast : j.val ≠ N + 1) :
    X1 N K ⟨0, by omega⟩ / X1 N K j =
      ∏ l : Fin (N + 2), X7 N K j l := by
  let z : Fin (N + 2) := ⟨0, by omega⟩
  let last : Fin (N + 2) := Fin.last (N + 1)
  have hj_ne_zero : j ≠ z := fun h => hj0 (by
    simpa [z] using congrArg Fin.val h)
  have hj_ne_last : j ≠ last := fun h => hjlast (by
    simpa [last, Fin.val_last] using congrArg Fin.val h)
  have hlambda0 : X0 N K z = 0 := by
    simpa [z] using counterexampleLambda_zero N K
  have hlambdalast : X0 N K last = 1 := by
    simpa [last] using counterexampleLambda_last N K (by omega : 0 < K)
  have hΔj_ne : X1 N K j ≠ 0 := counterexampleDelta_ne_zero N K hK j
  rw [counterexampleDelta_eq_prod_erase N K z, counterexampleDelta_eq_prod_erase N K j]
  have hj_mem_erase_z : j ∈ Finset.univ.erase z := by
    rw [Finset.mem_erase]
    exact ⟨hj_ne_zero, Finset.mem_univ j⟩
  have hz_mem_erase_j : z ∈ Finset.univ.erase j := by
    rw [Finset.mem_erase]
    exact ⟨hj_ne_zero.symm, Finset.mem_univ z⟩
  rw [← Finset.prod_erase_mul (Finset.univ.erase z)
      (fun l => |X0 N K z - X0 N K l|)
      hj_mem_erase_z]
  rw [← Finset.prod_erase_mul (Finset.univ.erase j)
      (fun l => |X0 N K j - X0 N K l|)
      hz_mem_erase_j]
  have hz_factor :
      |X0 N K j - X0 N K z| ≠ 0 := by
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (fun h =>
      hj_ne_zero (counterexampleLambda_injective N K hK h)))
  have hj_factor :
      |X0 N K z - X0 N K j| ≠ 0 := by
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (fun h =>
      hj_ne_zero ((counterexampleLambda_injective N K hK h).symm)))
  have herase :
      (Finset.univ.erase j).erase z = (Finset.univ.erase z).erase j := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  rw [herase]
  field_simp [hz_factor, hj_factor]
  rw [hlambda0, zero_sub, abs_neg]
  rw [sub_zero]
  have hlambdaj_abs_ne : |X0 N K j| ≠ 0 := by
    simpa [hlambda0] using hz_factor
  field_simp [hlambdaj_abs_ne]
  simp only [zero_sub, abs_neg]
  rw [← Finset.prod_div_distrib]
  rw [show (∏ x ∈ (Finset.univ.erase z).erase j,
        |X0 N K x| /
          |X0 N K j - X0 N K x|) =
      ∏ x : Fin (N + 2), X7 N K j x by
    rw [← Finset.prod_erase_mul (s := Finset.univ) (a := z)
      (f := fun x : Fin (N + 2) => X7 N K j x)
      (Finset.mem_univ z)]
    rw [show X7 N K j z = 1 by
      simp [X7, z]]
    rw [mul_one]
    rw [← Finset.prod_erase_mul (s := Finset.univ.erase z) (a := j)
      (f := fun x : Fin (N + 2) => X7 N K j x)
      hj_mem_erase_z]
    rw [show X7 N K j j = 1 by
      simp [X7, hj0]]
    rw [mul_one]
    refine Finset.prod_congr rfl ?_
    intro x hx
    have hxz : x.val ≠ 0 := by
      intro hxval
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext hxval)
    have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
    unfold X7
    rw [if_neg hxz, if_neg hxj]
    by_cases hxlast : x.val = N + 1
    · rw [if_pos hxlast]
      have hxlast' : x = last := Fin.ext (by simpa [last] using hxlast)
      rw [hxlast', hlambdalast]
      have hle : X0 N K j ≤ 1 := by
        have hlt := counterexampleLambda_strictMono N K hK
          (show j < last by exact Fin.mk_lt_mk.mpr (by
            simp
            omega))
        rw [hlambdalast] at hlt
        exact hlt.le
      rw [abs_one]
      rw [show |X0 N K j - 1| = 1 - X0 N K j by
        rw [abs_of_nonpos]
        · ring
        · linarith]
      ring
    · rw [if_neg hxlast]
      rw [abs_of_nonneg]
      have hnonneg : 0 ≤ X0 N K x := by
        have hx_pos : 0 < x.val := by omega
        have hlt := counterexampleLambda_strictMono N K hK
          (show (0 : Fin (N + 2)) < x by exact Fin.mk_lt_mk.mpr (by
            exact hx_pos))
        rw [show X0 N K (0 : Fin (N + 2)) = 0 by
          simpa using counterexampleLambda_zero N K] at hlt
        exact hlt.le
      exact hnonneg
  ]

theorem counterexample_log_tilt_eq_sums (N K : ℕ) (hK : 2 ≤ K) :
    Real.log (X2 N K) =
      -Real.log (Real.sqrt 2)
        - (∑ i : Fin (N + 1), Real.log (1 - X0 N K i.castSucc)) / 2
        + (∑ i : Fin (N + 1), Real.log (X0 N K i.succ)) / 2 := by
  let Δ₀ := X1 N K ⟨0, by omega⟩
  let Δs := X1 N K (Fin.last (N + 1))
  have hΔ₀_pos : 0 < Δ₀ := counterexampleDelta_pos N K hK ⟨0, by omega⟩
  have hΔs_pos : 0 < Δs := counterexampleDelta_pos N K hK (Fin.last (N + 1))
  have hA_pos : 0 < X12₁ N K := by
    unfold X12₁
    exact Real.sqrt_pos.mpr (div_pos hΔs_pos hΔ₀_pos)
  have hsqrtquot_pos : 0 < Real.sqrt (Δs / Δ₀) :=
    Real.sqrt_pos.mpr (div_pos hΔs_pos hΔ₀_pos)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hδ0 := counterexampleDelta_zero_formula N K hK
  have hδs := counterexampleDelta_last_formula N K hK
  have hδ0' : Δ₀ = ∏ i : Fin (N + 1), X0 N K i.succ := by
    simpa [Δ₀] using hδ0
  have hδs' : Δs = ∏ i : Fin (N + 1), (1 - X0 N K i.castSucc) := by
    simpa [Δs] using hδs
  unfold X2 X12₁
  change Real.log (1 / (Real.sqrt 2 * Real.sqrt (Δs / Δ₀))) = _
  rw [Real.log_div one_ne_zero (mul_ne_zero hsqrt2_pos.ne' hsqrtquot_pos.ne')]
  rw [Real.log_one, zero_sub]
  rw [Real.log_mul hsqrt2_pos.ne' hsqrtquot_pos.ne']
  rw [Real.log_sqrt (div_pos hΔs_pos hΔ₀_pos).le]
  rw [Real.log_div hΔs_pos.ne' hΔ₀_pos.ne']
  rw [hδ0', hδs']
  rw [Real.log_prod, Real.log_prod]
  · ring
  · intro i _hi
    have hlt := counterexampleLambda_strictMono N K hK
      (show (0 : Fin (N + 2)) < i.succ by simp)
    rw [show X0 N K (0 : Fin (N + 2)) = 0 by
      simpa using counterexampleLambda_zero N K] at hlt
    exact hlt.ne'
  · intro i _hi
    have hlast : X0 N K (Fin.last (N + 1)) = 1 :=
      counterexampleLambda_last N K (by omega)
    have hlt := counterexampleLambda_strictMono N K hK (Fin.castSucc_lt_last i)
    rw [hlast] at hlt
    linarith

theorem counterexampleLambda_one_eq_rpow_neg (N K : ℕ) (_hK : 2 ≤ K) :
    X0 N K ⟨1, by omega⟩ = (K : ℝ) ^ (-(N : ℝ)) := by
  rw [X0, X3, X5]
  simp

theorem counterexampleLambda_castSucc_tendsto_zero (N : ℕ) (_hN : 1 ≤ N) (i : Fin (N + 1)) :
    Filter.Tendsto
      (fun K : ℕ => X0 N K i.castSucc)
      Filter.atTop (nhds 0) := by
  by_cases hi0 : i.val = 0
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.2 ⟨2, ?_⟩
    intro K hK
    have hi : i.castSucc = (0 : Fin (N + 2)) := Fin.ext (by simpa using hi0)
    rw [hi]
    exact (counterexampleLambda_zero N K).symm
  · have hpos : 0 < ((N + 1 - i.val : ℕ) : ℝ) := by
      have hi_le : i.val ≤ N := by omega
      have hsub_pos : 0 < N + 1 - i.val := by omega
      exact_mod_cast hsub_pos
    have hlim :
        Filter.Tendsto
          (fun K : ℕ => (K : ℝ) ^ (-(((N + 1 - i.val : ℕ) : ℝ))))
          Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    refine Filter.eventually_atTop.2 ⟨2, ?_⟩
    intro K hK
    change (K : ℝ) ^ (-(((N + 1 - i.val : ℕ) : ℝ))) =
      X0 N K i.castSucc
    unfold X0 X3 X5
    have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hnum_ne : (K : ℝ) ^ (i.val - 1) ≠ 0 := pow_ne_zero _ hK_pos.ne'
    have hq_ne : (K : ℝ) ^ (N + 1 - i.val) ≠ 0 := pow_ne_zero _ hK_pos.ne'
    have hpowN :
        (K : ℝ) ^ N =
          (K : ℝ) ^ (i.val - 1) * (K : ℝ) ^ (N + 1 - i.val) := by
      rw [← pow_add]
      congr
      have hival_pos : 1 ≤ i.val := by omega
      have hival_le : i.val ≤ N := by omega
      omega
    rw [if_neg (by simpa [Fin.val_castSucc] using hi0)]
    simp only [Fin.val_castSucc, Nat.cast_pow]
    rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
    rw [hpowN]
    field_simp [hnum_ne, hq_ne]

theorem counterexample_log_lambda_succ_mul_first_tendsto_zero
    (N : ℕ) (hN : 1 ≤ N) (i : Fin (N + 1)) :
    Filter.Tendsto
      (fun K : ℕ =>
        Real.log (X0 N K i.succ) * (K : ℝ) ^ (-(N : ℝ)))
      Filter.atTop (nhds 0) := by
  by_cases hilast : i.val = N
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.2 ⟨2, ?_⟩
    intro K hK
    have hi : i.succ = Fin.last (N + 1) := Fin.ext (by
      simp [Fin.val_succ, Fin.val_last, hilast])
    simp [hi, counterexampleLambda_last N K (by omega : 0 < K)]
  · have hbase := (counterexample_log_nat_mul_rpow_neg_tendsto_zero N hN).const_mul
      ((i.val : ℝ) - (N : ℝ))
    rw [mul_zero] at hbase
    refine hbase.congr' ?_
    refine Filter.eventually_atTop.2 ⟨2, ?_⟩
    intro K hK
    have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hnum_ne : (K : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ hK_pos.ne'
    have hden_ne : (K : ℝ) ^ N ≠ 0 := pow_ne_zero _ hK_pos.ne'
    unfold X0 X3 X5
    simp only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, Fin.val_succ,
      Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      add_tsub_cancel_right, Nat.cast_pow]
    rw [Real.log_div hnum_ne hden_ne, Real.log_pow, Real.log_pow]
    ring

theorem counterexample_log_lambda_succ_mul_rpow_neg_tendsto_zero
    (N q : ℕ) (hq : 1 ≤ q) (i : Fin (N + 1)) :
    Filter.Tendsto
      (fun K : ℕ =>
        Real.log (X0 N K i.succ) * (K : ℝ) ^ (-(q : ℝ)))
      Filter.atTop (nhds 0) := by
  by_cases hilast : i.val = N
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.2 ⟨2, ?_⟩
    intro K hK
    have hi : i.succ = Fin.last (N + 1) := Fin.ext (by
      simp [Fin.val_succ, Fin.val_last, hilast])
    simp [hi, counterexampleLambda_last N K (by omega : 0 < K)]
  · have hbase := (counterexample_log_nat_mul_rpow_neg_tendsto_zero q hq).const_mul
      ((i.val : ℝ) - (N : ℝ))
    rw [mul_zero] at hbase
    refine hbase.congr' ?_
    refine Filter.eventually_atTop.2 ⟨2, ?_⟩
    intro K hK
    have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hnum_ne : (K : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ hK_pos.ne'
    have hden_ne : (K : ℝ) ^ N ≠ 0 := pow_ne_zero _ hK_pos.ne'
    unfold X0 X3 X5
    simp only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, Fin.val_succ,
      Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      add_tsub_cancel_right, Nat.cast_pow]
    rw [Real.log_div hnum_ne hden_ne, Real.log_pow, Real.log_pow]
    ring

theorem counterexample_log_tilt_mul_rpow_neg_tendsto_zero
    (N q : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    Filter.Tendsto
      (fun K : ℕ => (K : ℝ) ^ (-(q : ℝ)) * Real.log (X2 N K))
      Filter.atTop (nhds 0) := by
  have hdecay :
      Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ (-(q : ℝ))) Filter.atTop (nhds 0) := by
    exact (tendsto_rpow_neg_atTop (by positivity : 0 < (q : ℝ))).comp
      tendsto_natCast_atTop_atTop
  have hconst :
      Filter.Tendsto
        (fun K : ℕ => (-Real.log (Real.sqrt 2)) * (K : ℝ) ^ (-(q : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using hdecay.const_mul (-Real.log (Real.sqrt 2))
  have hlastSum :
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ i : Fin (N + 1),
            Real.log (1 - X0 N K i.castSucc)) *
            (K : ℝ) ^ (-(q : ℝ)))
        Filter.atTop (nhds 0) := by
    have hlastSum' :
        Filter.Tendsto
          (fun K : ℕ =>
            ∑ i : Fin (N + 1),
              Real.log (1 - X0 N K i.castSucc) *
                (K : ℝ) ^ (-(q : ℝ)))
          Filter.atTop (nhds 0) := by
      have hsum := tendsto_finsetSum Finset.univ (fun (i : Fin (N + 1)) _hi => by
        have harg :
            Filter.Tendsto (fun K : ℕ => 1 - X0 N K i.castSucc)
              Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub (counterexampleLambda_castSucc_tendsto_zero
            N hN i)
        have hlog :
            Filter.Tendsto
              (fun K : ℕ => Real.log (1 - X0 N K i.castSucc))
              Filter.atTop (nhds 0) := by
          have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
            harg
          simpa [Function.comp_def] using h
        exact hlog.mul hdecay)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_zero] using hsum
    simpa only [Finset.sum_mul] using hlastSum'
  have hzeroSum :
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ i : Fin (N + 1), Real.log (X0 N K i.succ)) *
            (K : ℝ) ^ (-(q : ℝ)))
        Filter.atTop (nhds 0) := by
    have hzeroSum' :
        Filter.Tendsto
          (fun K : ℕ =>
            ∑ i : Fin (N + 1),
              Real.log (X0 N K i.succ) * (K : ℝ) ^ (-(q : ℝ)))
          Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ
        (fun i _hi => counterexample_log_lambda_succ_mul_rpow_neg_tendsto_zero N q hq i)
    simpa only [Finset.sum_mul] using hzeroSum'
  have hcombo := (hconst.sub (hlastSum.const_mul ((2 : ℝ)⁻¹))).add
    (hzeroSum.const_mul ((2 : ℝ)⁻¹))
  have hcombo0 : 0 - (2 : ℝ)⁻¹ * 0 + (2 : ℝ)⁻¹ * 0 = 0 := by ring
  rw [hcombo0] at hcombo
  refine hcombo.congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  change -Real.log (Real.sqrt 2) * (K : ℝ) ^ (-(q : ℝ)) -
        (2 : ℝ)⁻¹ *
          ((∑ i : Fin (N + 1),
            Real.log (1 - X0 N K i.castSucc)) *
              (K : ℝ) ^ (-(q : ℝ))) +
        (2 : ℝ)⁻¹ *
          ((∑ i : Fin (N + 1), Real.log (X0 N K i.succ)) *
            (K : ℝ) ^ (-(q : ℝ))) =
      (K : ℝ) ^ (-(q : ℝ)) * Real.log (X2 N K)
  rw [counterexample_log_tilt_eq_sums N K hK]
  ring

/-- Logarithmic form of the exponent-`1` small-power estimate:
`log T * (-2 λ_1) → 0`. -/
theorem counterexample_one_tilt_log_mul_lambda_tendsto_zero
    (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ =>
        Real.log (X2 N K) *
          (-2 * X0 N K ⟨1, by omega⟩))
      Filter.atTop
      (nhds 0) := by
  have hlambda1_tendsto :
      Filter.Tendsto (fun K : ℕ => (K : ℝ) ^ (-(N : ℝ))) Filter.atTop (nhds 0) := by
    exact (tendsto_rpow_neg_atTop (by positivity : 0 < (N : ℝ))).comp
      tendsto_natCast_atTop_atTop
  have hconst :
      Filter.Tendsto
        (fun K : ℕ => (-Real.log (Real.sqrt 2)) * (K : ℝ) ^ (-(N : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using hlambda1_tendsto.const_mul (-Real.log (Real.sqrt 2))
  have hlastSum :
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ i : Fin (N + 1),
            Real.log (1 - X0 N K i.castSucc)) *
            (K : ℝ) ^ (-(N : ℝ)))
        Filter.atTop (nhds 0) := by
    have hlastSum' :
        Filter.Tendsto
          (fun K : ℕ =>
            ∑ i : Fin (N + 1),
              Real.log (1 - X0 N K i.castSucc) *
                (K : ℝ) ^ (-(N : ℝ)))
          Filter.atTop (nhds 0) := by
      have hsum := tendsto_finsetSum Finset.univ (fun (i : Fin (N + 1)) _hi => by
        have harg :
            Filter.Tendsto (fun K : ℕ => 1 - X0 N K i.castSucc)
              Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub (counterexampleLambda_castSucc_tendsto_zero
            N hN i)
        have hlog :
            Filter.Tendsto
              (fun K : ℕ => Real.log (1 - X0 N K i.castSucc))
              Filter.atTop (nhds 0) := by
          have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
            harg
          simpa [Function.comp_def] using h
        exact hlog.mul hlambda1_tendsto)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_zero] using hsum
    simpa only [Finset.sum_mul] using hlastSum'
  have hzeroSum :
      Filter.Tendsto
        (fun K : ℕ =>
          (∑ i : Fin (N + 1), Real.log (X0 N K i.succ)) *
            (K : ℝ) ^ (-(N : ℝ)))
        Filter.atTop (nhds 0) := by
    have hzeroSum' :
        Filter.Tendsto
          (fun K : ℕ =>
            ∑ i : Fin (N + 1),
              Real.log (X0 N K i.succ) * (K : ℝ) ^ (-(N : ℝ)))
          Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ
        (fun i _hi => counterexample_log_lambda_succ_mul_first_tendsto_zero N hN i)
    simpa only [Finset.sum_mul] using hzeroSum'
  have hlogTiltTimes :
      Filter.Tendsto
        (fun K : ℕ => (K : ℝ) ^ (-(N : ℝ)) * Real.log (X2 N K))
        Filter.atTop (nhds 0) := by
    have hcombo := (hconst.sub (hlastSum.const_mul ((2 : ℝ)⁻¹))).add
      (hzeroSum.const_mul ((2 : ℝ)⁻¹))
    have hcombo0 : 0 - (2 : ℝ)⁻¹ * 0 + (2 : ℝ)⁻¹ * 0 = 0 := by ring
    rw [hcombo0] at hcombo
    simpa [div_eq_mul_inv, mul_add, mul_sub, add_mul, sub_eq_add_neg, mul_assoc,
      mul_comm, mul_left_comm] using hcombo.congr' (by
        refine Filter.eventually_atTop.2 ⟨2, ?_⟩
        intro K hK
        have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        change -Real.log (Real.sqrt 2) * (K : ℝ) ^ (-(N : ℝ)) -
              (2 : ℝ)⁻¹ *
                ((∑ i : Fin (N + 1),
                  Real.log (1 - X0 N K i.castSucc)) *
                    (K : ℝ) ^ (-(N : ℝ))) +
              (2 : ℝ)⁻¹ *
                ((∑ i : Fin (N + 1), Real.log (X0 N K i.succ)) *
                  (K : ℝ) ^ (-(N : ℝ))) =
            ((K : ℝ) ^ N)⁻¹ * Real.log (X2 N K)
        rw [← Real.rpow_natCast (K : ℝ) N]
        rw [← Real.rpow_neg hK_pos.le (N : ℝ)]
        rw [counterexample_log_tilt_eq_sums N K hK]
        ring)
  have htarget : Filter.Tendsto
      (fun K : ℕ => -2 * ((K : ℝ) ^ (-(N : ℝ)) * Real.log (X2 N K)))
      Filter.atTop (nhds 0) := by
    simpa using hlogTiltTimes.const_mul (-2)
  refine htarget.congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  change -2 * ((K : ℝ) ^ (-(N : ℝ)) * Real.log (X2 N K)) =
    Real.log (X2 N K) *
      (-2 * X0 N K ⟨1, by omega⟩)
  rw [show X0 N K ⟨1, by omega⟩ = (K : ℝ) ^ (-(N : ℝ)) by
    exact counterexampleLambda_one_eq_rpow_neg N K hK]
  ring

/-- The small exponent attached to the exponent-`1` term does not change the limit:
`T^{-2λ_1} → 1`. -/
theorem counterexample_one_tilt_small_power_tendsto
    (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ =>
        X2 N K ^ (-2 * X0 N K ⟨1, by omega⟩))
      Filter.atTop
      (nhds 1) := by
  have hexp :
      Filter.Tendsto
        (fun K : ℕ =>
          Real.exp
            (Real.log (X2 N K) *
              (-2 * X0 N K ⟨1, by omega⟩)))
        Filter.atTop
        (nhds 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp
      (counterexample_one_tilt_log_mul_lambda_tendsto_zero N hN)
    simpa [Function.comp_def] using h
  refine hexp.congr' ?_
  filter_upwards [eventually_counterexampleTilt_pos N] with K hT_pos
  rw [Real.rpow_def_of_pos hT_pos]

theorem counterexampleLambda_interior_eq_rpow_neg
    (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2))
    (hj0 : j.val ≠ 0) (hjlast : j.val ≠ N + 1) :
    X0 N K j = (K : ℝ) ^ (-((N + 1 - j.val : ℕ) : ℝ)) := by
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hnum_ne : (K : ℝ) ^ (j.val - 1) ≠ 0 := pow_ne_zero _ hK_pos.ne'
  have hden_ne : (K : ℝ) ^ N ≠ 0 := pow_ne_zero _ hK_pos.ne'
  have hjpos : 1 ≤ j.val := by omega
  have hjleN : j.val ≤ N := by
    have hjlt : j.val < N + 2 := j.isLt
    omega
  unfold X0 X3 X5
  rw [if_neg hj0]
  simp only [Nat.cast_pow]
  rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
  have hq_ne : (K : ℝ) ^ (N + 1 - j.val) ≠ 0 := pow_ne_zero _ hK_pos.ne'
  have hpowN :
      (K : ℝ) ^ N =
        (K : ℝ) ^ (j.val - 1) * (K : ℝ) ^ (N + 1 - j.val) := by
    rw [← pow_add]
    congr
    omega
  rw [hpowN]
  field_simp [hnum_ne, hq_ne]

theorem counterexampleLambda_div_tendsto_zero_of_val_lt
    (N : ℕ) (i j : Fin (N + 2))
    (hi0 : i.val ≠ 0) (hilast : i.val ≠ N + 1)
    (hj0 : j.val ≠ 0) (hjlast : j.val ≠ N + 1)
    (hij : i.val < j.val) :
    Filter.Tendsto
      (fun K : ℕ => X0 N K i / X0 N K j)
      Filter.atTop
      (nhds 0) := by
  let q : ℕ := j.val - i.val
  have hq_pos : 0 < (q : ℝ) := by
    dsimp [q]
    exact_mod_cast (by omega : 0 < j.val - i.val)
  have hlim :
      Filter.Tendsto
        (fun K : ℕ => (K : ℝ) ^ (-(q : ℝ)))
        Filter.atTop
        (nhds 0) :=
    (tendsto_rpow_neg_atTop hq_pos).comp tendsto_natCast_atTop_atTop
  refine hlim.congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  change (K : ℝ) ^ (-(q : ℝ)) =
    X0 N K i / X0 N K j
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hilambda := counterexampleLambda_interior_eq_rpow_neg N K hK i hi0 hilast
  have hjlambda := counterexampleLambda_interior_eq_rpow_neg N K hK j hj0 hjlast
  have hqi_nonzero :
      (K : ℝ) ^ (N + 1 - i.val) ≠ 0 := pow_ne_zero _ hK_pos.ne'
  have hqj_nonzero :
      (K : ℝ) ^ (N + 1 - j.val) ≠ 0 := pow_ne_zero _ hK_pos.ne'
  rw [hilambda, hjlambda]
  rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
  rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
  rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
  have hpow :
      (K : ℝ) ^ (N + 1 - i.val) =
        (K : ℝ) ^ (N + 1 - j.val) * (K : ℝ) ^ q := by
    dsimp [q]
    rw [← pow_add]
    congr
    omega
  rw [hpow]
  field_simp [hqi_nonzero, hqj_nonzero, pow_ne_zero q hK_pos.ne']

theorem counterexampleDeltaZeroDivFactor_tendsto
    (N : ℕ) (_hN : 1 ≤ N) (j l : Fin (N + 2))
    (hj0 : j.val ≠ 0) (hjlast : j.val ≠ N + 1) :
    Filter.Tendsto
      (fun K : ℕ => X7 N K j l)
      Filter.atTop
      (nhds (X9 N j l)) := by
  by_cases hl0 : l.val = 0
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.2 ⟨0, ?_⟩
    intro K _hK
    simp [X7, X9, hl0]
  · by_cases hlj : l = j
    · refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atTop.2 ⟨0, ?_⟩
      intro K _hK
      simp [X7, X9, hlj]
    · by_cases hllast : l.val = N + 1
      · have hlambda_j :
            Filter.Tendsto (fun K : ℕ => X0 N K j)
              Filter.atTop (nhds 0) := by
          have hq : 1 ≤ N + 1 - j.val := by
            have hjlt : j.val < N + 2 := j.isLt
            omega
          have hlim :
              Filter.Tendsto
                (fun K : ℕ => (K : ℝ) ^ (-(((N + 1 - j.val : ℕ) : ℝ))))
                Filter.atTop
                (nhds 0) := by
            exact (tendsto_rpow_neg_atTop (by positivity : 0 < ((N + 1 - j.val : ℕ) : ℝ))).comp
              tendsto_natCast_atTop_atTop
          refine hlim.congr' ?_
          refine Filter.eventually_atTop.2 ⟨2, ?_⟩
          intro K hK
          exact (counterexampleLambda_interior_eq_rpow_neg N K hK j hj0 hjlast).symm
        have htend :
            Filter.Tendsto
              (fun K : ℕ => (1 - X0 N K j)⁻¹)
              Filter.atTop
              (nhds 1) := by
          have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlambda_j
          have hinv := hsub.inv₀ (by norm_num : (1 - (0 : ℝ)) ≠ 0)
          simpa using hinv
        have htarget :
            Filter.Tendsto
              (fun K : ℕ => (1 - X0 N K j)⁻¹)
              Filter.atTop
              (nhds (X9 N j l)) := by
          simpa [X9, hlj, hllast] using htend
        refine htarget.congr' ?_
        refine Filter.eventually_atTop.2 ⟨0, ?_⟩
        intro K _hK
        simp [X7, hlj, hllast]
      · by_cases hlt : l.val < j.val
        · have hl_last : l.val ≠ N + 1 := hllast
          have hratio :=
            counterexampleLambda_div_tendsto_zero_of_val_lt N l j hl0 hl_last
              hj0 hjlast hlt
          have hone_minus :
              Filter.Tendsto
                (fun K : ℕ => 1 - X0 N K l / X0 N K j)
                Filter.atTop
                (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
          have hcore :
              Filter.Tendsto
                (fun K : ℕ =>
                  (X0 N K l / X0 N K j) /
                    |1 - X0 N K l / X0 N K j|)
                Filter.atTop
                (nhds 0) := by
            have habs := (continuous_abs.continuousAt.tendsto.comp hone_minus).inv₀
              (by norm_num : |(1 : ℝ)| ≠ 0)
            simpa [div_eq_mul_inv] using hratio.mul habs
          have htarget :
              Filter.Tendsto
                (fun K : ℕ =>
                  (X0 N K l / X0 N K j) /
                    |1 - X0 N K l / X0 N K j|)
                Filter.atTop
                (nhds (X9 N j l)) := by
            simpa [X9, hl0, hlj, hllast, hlt]
              using hcore
          refine htarget.congr' ?_
          refine Filter.eventually_atTop.2 ⟨2, ?_⟩
          intro K hK
          have hlambdaj_pos : 0 < X0 N K j := by
            have hj_pos : 0 < j.val := by omega
            have hlt0 := counterexampleLambda_strictMono N K hK
              (show (0 : Fin (N + 2)) < j by exact Fin.mk_lt_mk.mpr hj_pos)
            rw [show X0 N K (0 : Fin (N + 2)) = 0 by
              simpa using counterexampleLambda_zero N K] at hlt0
            exact hlt0
          have hlambdaj_ne : X0 N K j ≠ 0 := hlambdaj_pos.ne'
          change
            X0 N K l / X0 N K j /
                |1 - X0 N K l / X0 N K j| =
              X7 N K j l
          unfold X7
          rw [if_neg hl0, if_neg hlj, if_neg hllast]
          rw [show |X0 N K j - X0 N K l| =
              X0 N K j *
                |1 - X0 N K l / X0 N K j| by
            rw [← abs_of_pos hlambdaj_pos, ← abs_mul]
            congr 1
            field_simp [hlambdaj_ne]
            rw [abs_of_pos hlambdaj_pos]
            ring]
          field_simp [hlambdaj_ne]
        · have hj_lt_l : j.val < l.val := by
            have hle : j.val ≤ l.val := by omega
            exact lt_of_le_of_ne hle (by
              intro h
              exact hlj (Fin.ext h.symm))
          have hl_last : l.val ≠ N + 1 := hllast
          have hratio :=
            counterexampleLambda_div_tendsto_zero_of_val_lt N j l hj0 hjlast
              hl0 hl_last hj_lt_l
          have hone_minus :
              Filter.Tendsto
                (fun K : ℕ => 1 - X0 N K j / X0 N K l)
                Filter.atTop
                (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
          have hcore :
              Filter.Tendsto
                (fun K : ℕ =>
                  1 / |1 - X0 N K j / X0 N K l|)
                Filter.atTop
                (nhds 1) := by
            have habs := continuous_abs.continuousAt.tendsto.comp hone_minus
            have hinv := habs.inv₀ (by norm_num : |(1 : ℝ)| ≠ 0)
            simpa using hinv
          have htarget :
              Filter.Tendsto
                (fun K : ℕ =>
                  1 / |1 - X0 N K j / X0 N K l|)
                Filter.atTop
                (nhds (X9 N j l)) := by
            simpa [X9, hl0, hlj, hllast, hlt]
              using hcore
          refine htarget.congr' ?_
          refine Filter.eventually_atTop.2 ⟨2, ?_⟩
          intro K hK
          have hlambdal_pos : 0 < X0 N K l := by
            have hl_pos : 0 < l.val := by omega
            have hlt0 := counterexampleLambda_strictMono N K hK
              (show (0 : Fin (N + 2)) < l by exact Fin.mk_lt_mk.mpr hl_pos)
            rw [show X0 N K (0 : Fin (N + 2)) = 0 by
              simpa using counterexampleLambda_zero N K] at hlt0
            exact hlt0
          have hlambdal_ne : X0 N K l ≠ 0 := hlambdal_pos.ne'
          change 1 / |1 - X0 N K j / X0 N K l| =
            X7 N K j l
          unfold X7
          rw [if_neg hl0, if_neg hlj, if_neg hllast]
          rw [show |X0 N K j - X0 N K l| =
              X0 N K l *
                |X0 N K j / X0 N K l - 1| by
            rw [← abs_of_pos hlambdal_pos, ← abs_mul]
            congr 1
            field_simp [hlambdal_ne]
            rw [abs_of_pos hlambdal_pos]
            ring]
          rw [show |X0 N K j / X0 N K l - 1| =
              |1 - X0 N K j / X0 N K l| by
            rw [← abs_neg]
            congr 1
            ring]
          field_simp [hlambdal_ne]

theorem counterexample_interior_tilt_small_power_tendsto_one
    (N : ℕ) (hN : 1 ≤ N) (j : Fin (N + 2))
    (hj0 : j.val ≠ 0) (hjlast : j.val ≠ N + 1) :
    Filter.Tendsto
      (fun K : ℕ =>
        X2 N K ^ (-2 * X0 N K j))
      Filter.atTop
      (nhds 1) := by
  let q : ℕ := N + 1 - j.val
  have hq : 1 ≤ q := by
    dsimp [q]
    have hjlt : j.val < N + 2 := j.isLt
    omega
  have hlog :
      Filter.Tendsto
        (fun K : ℕ =>
          Real.log (X2 N K) *
            (-2 * (K : ℝ) ^ (-(q : ℝ))))
        Filter.atTop (nhds 0) := by
    have h := (counterexample_log_tilt_mul_rpow_neg_tendsto_zero N q hN hq).const_mul (-2)
    rw [mul_zero] at h
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hlog' :
      Filter.Tendsto
        (fun K : ℕ =>
          Real.log (X2 N K) *
            (-2 * X0 N K j))
        Filter.atTop (nhds 0) := by
    refine hlog.congr' ?_
    refine Filter.eventually_atTop.2 ⟨2, ?_⟩
    intro K hK
    change Real.log (X2 N K) * (-2 * (K : ℝ) ^ (-(q : ℝ))) =
      Real.log (X2 N K) * (-2 * X0 N K j)
    rw [← counterexampleLambda_interior_eq_rpow_neg N K hK j hj0 hjlast]
  have hexp :
      Filter.Tendsto
        (fun K : ℕ =>
          Real.exp
            (Real.log (X2 N K) *
              (-2 * X0 N K j)))
        Filter.atTop
        (nhds 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hlog'
    simpa [Function.comp_def] using h
  refine hexp.congr' ?_
  filter_upwards [eventually_counterexampleTilt_pos N] with K hT_pos
  rw [Real.rpow_def_of_pos hT_pos]

/-- The normalized second height term: `(A_2/A_1) T^{-2λ_2} → 1`.

This is the product of the tex proof's `R_1 → 1` and `T^{-2x_1} → 1`. -/
theorem counterexample_heightFormula_one_normalized_factor_tendsto
    (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ =>
        (X4 N K ⟨1, by omega⟩ /
            X4 N K ⟨0, by omega⟩) *
          X2 N K ^
            (-2 * X0 N K ⟨1, by omega⟩))
      Filter.atTop
      (nhds 1) := by
  have hprod :=
    (counterexample_delta_zero_div_one_tendsto N hN).mul
      (counterexample_one_tilt_small_power_tendsto N hN)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  dsimp
  exact congrArg
    (fun r : ℝ => r * X2 N K ^ (-2 * X0 N K (1 : Fin (N + 2))))
    (counterexampleHeightAmplitude_div_zero_eq_delta_ratio N K hK (1 : Fin (N + 2))).symm

/-- The second height term factors as the constant-term contribution times the normalized
middle factor. -/
theorem counterexample_heightFormula_one_term_eq_zero_term_mul_normalized_factor
    (N K : ℕ) (hK : 2 ≤ K) :
    X4 N K ⟨1, by omega⟩ *
        X2 N K ^
          (1 - 2 * X0 N K ⟨1, by omega⟩) =
      (X4 N K ⟨0, by omega⟩ *
        X2 N K ^
          (1 - 2 * X0 N K ⟨0, by omega⟩)) *
        ((X4 N K ⟨1, by omega⟩ /
            X4 N K ⟨0, by omega⟩) *
          X2 N K ^
            (-2 * X0 N K ⟨1, by omega⟩)) := by
  have hA₁_pos : 0 < X12₁ N K := by
    unfold X12₁
    exact Real.sqrt_pos.mpr (div_pos
      (counterexampleDelta_pos N K hK (Fin.last (N + 1)))
      (counterexampleDelta_pos N K hK ⟨0, by omega⟩))
  have hT_pos : 0 < X2 N K := by
    unfold X2
    positivity
  have hH0_ne : X4 N K ⟨0, by omega⟩ ≠ 0 := by
    rw [counterexampleHeightAmplitude_zero_eq_A₁ N K hK]
    exact hA₁_pos.ne'
  rw [counterexampleLambda_zero]
  norm_num
  change X4 N K ⟨1, by omega⟩ *
      X2 N K ^ (1 + (-(2 * X0 N K ⟨1, by omega⟩))) =
    X4 N K ⟨0, by omega⟩ * X2 N K *
      (X4 N K ⟨1, by omega⟩ /
          X4 N K ⟨0, by omega⟩ *
        X2 N K ^ (-(2 * X0 N K ⟨1, by omega⟩)))
  rw [Real.rpow_add hT_pos, Real.rpow_one]
  field_simp [hH0_ne]

/-- The height-formula term indexed by the exponent `1` tends to `1/√2`. -/
theorem counterexample_heightFormula_one_term_tendsto
    (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ =>
        X4 N K ⟨1, by omega⟩ *
          X2 N K ^
            (1 - 2 * X0 N K ⟨1, by omega⟩))
      Filter.atTop
      (nhds (1 / Real.sqrt 2)) := by
  have hprod :=
    (counterexample_heightFormula_zero_term_tendsto N hN).mul
      (counterexample_heightFormula_one_normalized_factor_tendsto N hN)
  have hlimit : (1 / Real.sqrt 2) * 1 = 1 / Real.sqrt 2 := by ring
  rw [hlimit] at hprod
  refine hprod.congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  exact (counterexample_heightFormula_one_term_eq_zero_term_mul_normalized_factor N K hK).symm

/-- The leading height amplitude is the reciprocal of `A_1`. -/
theorem counterexampleHeightAmplitude_last_mul_A₁ (N K : ℕ) (hK : 2 ≤ K) :
    X4 N K (Fin.last (N + 1)) * X12₁ N K = 1 := by
  let Δ₀ := X1 N K ⟨0, by omega⟩
  let Δs := X1 N K (Fin.last (N + 1))
  have hΔ₀_pos : 0 < Δ₀ := counterexampleDelta_pos N K hK ⟨0, by omega⟩
  have hΔs_pos : 0 < Δs := counterexampleDelta_pos N K hK (Fin.last (N + 1))
  have hsqrt_Δ₀_ne : Real.sqrt Δ₀ ≠ 0 := Real.sqrt_ne_zero hΔ₀_pos.le |>.mpr hΔ₀_pos.ne'
  have hsqrt_Δs_ne : Real.sqrt Δs ≠ 0 := Real.sqrt_ne_zero hΔs_pos.le |>.mpr hΔs_pos.ne'
  unfold X4 X12₁
  change (Real.sqrt (Δ₀ * Δs) / Δs) * Real.sqrt (Δs / Δ₀) = 1
  rw [Real.sqrt_div hΔs_pos.le]
  rw [Real.sqrt_mul hΔ₀_pos.le]
  field_simp [hsqrt_Δ₀_ne, hsqrt_Δs_ne]
  ring_nf
  rw [Real.sq_sqrt hΔs_pos.le]

/-- The leading height-formula term is exactly `√2`. -/
theorem counterexample_heightFormula_last_term_eq (N K : ℕ) (hK : 2 ≤ K) :
    X4 N K (Fin.last (N + 1)) *
        X2 N K ^
          (1 - 2 * X0 N K (Fin.last (N + 1))) =
      Real.sqrt 2 := by
  have hA₁_pos : 0 < X12₁ N K := by
    unfold X12₁
    exact Real.sqrt_pos.mpr (div_pos
      (counterexampleDelta_pos N K hK (Fin.last (N + 1)))
      (counterexampleDelta_pos N K hK ⟨0, by omega⟩))
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))
  rw [counterexampleLambda_last N K (by omega : 0 < K)]
  norm_num
  unfold X2
  rw [Real.rpow_neg_one]
  field_simp [hA₁_pos.ne', hsqrt2_ne]
  nlinarith [counterexampleHeightAmplitude_last_mul_A₁ N K hK]

/-- The height-formula term indexed by the leading exponent tends to `√2`. -/
theorem counterexample_heightFormula_last_term_tendsto
    (N : ℕ) (_hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ =>
        X4 N K (Fin.last (N + 1)) *
          X2 N K ^
            (1 - 2 * X0 N K (Fin.last (N + 1))))
      Filter.atTop
      (nhds (Real.sqrt 2)) := by
  refine tendsto_const_nhds.congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  exact (counterexample_heightFormula_last_term_eq N K hK).symm

/-- Pure delta-ratio part of the middle-term estimate:
`Δ₀ / Δⱼ → 0` for all middle indices after the exponent `1`. -/
theorem counterexample_delta_zero_div_factor_product_tendsto_zero
    (N : ℕ) (hN : 1 ≤ N) (j : Fin (N + 2))
    (hj0 : j.val ≠ 0) (hj1 : j.val ≠ 1) (hjlast : j.val ≠ N + 1) :
    Filter.Tendsto
      (fun K : ℕ => ∏ l : Fin (N + 2), X7 N K j l)
      Filter.atTop
      (nhds 0) := by
  have hprod :
      Filter.Tendsto
        (fun K : ℕ => ∏ l : Fin (N + 2), X7 N K j l)
        Filter.atTop
        (nhds (∏ l : Fin (N + 2), X9 N j l)) := by
    exact tendsto_finsetProd Finset.univ (fun l _hl =>
      counterexampleDeltaZeroDivFactor_tendsto N hN j l hj0 hjlast)
  have hlimit : (∏ l : Fin (N + 2), X9 N j l) = 0 := by
    rw [← Finset.prod_erase_mul (s := Finset.univ) (a := (⟨1, by omega⟩ : Fin (N + 2)))
      (f := fun l : Fin (N + 2) => X9 N j l)
      (Finset.mem_univ _)]
    rw [show X9 N j ⟨1, by omega⟩ = 0 by
      unfold X9
      rw [if_neg (by omega : (1 : ℕ) ≠ 0)]
      rw [if_neg (fun h : (⟨1, by omega⟩ : Fin (N + 2)) = j =>
        hj1 (by simpa using congrArg Fin.val h.symm))]
      rw [if_neg (by omega : (1 : ℕ) ≠ N + 1)]
      rw [if_pos (by omega : (1 : ℕ) < j.val)]]
    ring
  rw [hlimit] at hprod
  exact hprod

theorem counterexample_interior_delta_zero_div_tendsto_zero
    (N : ℕ) (hN : 1 ≤ N) (j : Fin (N + 2))
    (hj0 : j.val ≠ 0) (hj1 : j.val ≠ 1) (hjlast : j.val ≠ N + 1) :
    Filter.Tendsto
      (fun K : ℕ =>
        X1 N K ⟨0, by omega⟩ / X1 N K j)
      Filter.atTop
      (nhds 0) := by
  refine (counterexample_delta_zero_div_factor_product_tendsto_zero
    N hN j hj0 hj1 hjlast).congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  exact (counterexample_delta_zero_div_eq_prod_factor N K hK j hj0 hjlast).symm

/-- The normalized non-surviving height terms tend to zero.

This is the tex proof's estimate
`R_i T^{-2 x_i} → 0` for the middle indices other than the exponent `1`. -/
theorem counterexample_interior_delta_ratio_mul_tilt_power_tendsto_zero
    (N : ℕ) (hN : 1 ≤ N) (j : Fin (N + 2))
    (hj0 : j.val ≠ 0) (hj1 : j.val ≠ 1) (hjlast : j.val ≠ N + 1) :
    Filter.Tendsto
      (fun K : ℕ =>
        (X1 N K ⟨0, by omega⟩ / X1 N K j) *
          X2 N K ^ (-2 * X0 N K j))
      Filter.atTop
      (nhds 0) := by
  have hdelta := counterexample_interior_delta_zero_div_tendsto_zero
    N hN j hj0 hj1 hjlast
  have htilt := counterexample_interior_tilt_small_power_tendsto_one
    N hN j hj0 hjlast
  have hprod := hdelta.mul htilt
  simpa using hprod

theorem counterexample_heightFormula_interior_normalized_factor_tendsto_zero
    (N : ℕ) (hN : 1 ≤ N) (j : Fin (N + 2))
    (hj0 : j.val ≠ 0) (hj1 : j.val ≠ 1) (hjlast : j.val ≠ N + 1) :
    Filter.Tendsto
      (fun K : ℕ =>
        (X4 N K j /
            X4 N K ⟨0, by omega⟩) *
          X2 N K ^ (-2 * X0 N K j))
      Filter.atTop
      (nhds 0) := by
  refine (counterexample_interior_delta_ratio_mul_tilt_power_tendsto_zero
    N hN j hj0 hj1 hjlast).congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  exact congrArg
    (fun r : ℝ => r * X2 N K ^ (-2 * X0 N K j))
    (counterexampleHeightAmplitude_div_zero_eq_delta_ratio N K hK j).symm

/-- Any height-formula term factors as the constant-term contribution times its normalized
factor. -/
theorem counterexample_heightFormula_term_eq_zero_term_mul_normalized_factor
    (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    X4 N K j *
        X2 N K ^ (1 - 2 * X0 N K j) =
      (X4 N K ⟨0, by omega⟩ *
        X2 N K ^
          (1 - 2 * X0 N K ⟨0, by omega⟩)) *
        ((X4 N K j /
            X4 N K ⟨0, by omega⟩) *
          X2 N K ^ (-2 * X0 N K j)) := by
  have hA₁_pos : 0 < X12₁ N K := by
    unfold X12₁
    exact Real.sqrt_pos.mpr (div_pos
      (counterexampleDelta_pos N K hK (Fin.last (N + 1)))
      (counterexampleDelta_pos N K hK ⟨0, by omega⟩))
  have hT_pos : 0 < X2 N K := by
    unfold X2
    positivity
  have hH0_ne : X4 N K ⟨0, by omega⟩ ≠ 0 := by
    rw [counterexampleHeightAmplitude_zero_eq_A₁ N K hK]
    exact hA₁_pos.ne'
  rw [counterexampleLambda_zero]
  norm_num
  change X4 N K j *
      X2 N K ^ (1 + (-(2 * X0 N K j))) =
    X4 N K ⟨0, by omega⟩ * X2 N K *
      (X4 N K j /
          X4 N K ⟨0, by omega⟩ *
        X2 N K ^ (-(2 * X0 N K j)))
  rw [Real.rpow_add hT_pos, Real.rpow_one]
  field_simp [hH0_ne]

/-- The remaining middle height-formula terms tend to zero. -/
theorem counterexample_heightFormula_interior_term_tendsto_zero
    (N : ℕ) (hN : 1 ≤ N) (j : Fin (N + 2))
    (hj0 : j.val ≠ 0) (hj1 : j.val ≠ 1) (hjlast : j.val ≠ N + 1) :
    Filter.Tendsto
      (fun K : ℕ =>
        X4 N K j *
          X2 N K ^ (1 - 2 * X0 N K j))
      Filter.atTop
      (nhds 0) := by
  have hprod :=
    (counterexample_heightFormula_zero_term_tendsto N hN).mul
      (counterexample_heightFormula_interior_normalized_factor_tendsto_zero
        N hN j hj0 hj1 hjlast)
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  exact (counterexample_heightFormula_term_eq_zero_term_mul_normalized_factor N K hK j).symm

/-- Termwise form of Proposition `height` in the tex proof.

It packages the asymptotics of the Vandermonde products `Δ_j`, the identity `A_1 T = 1/√2`,
and the estimate `T^{-2 λ_j} → 1` for the small middle exponents. -/
theorem counterexample_heightFormula_term_tendsto
    (N : ℕ) (hN : 1 ≤ N) (j : Fin (N + 2)) :
    Filter.Tendsto
      (fun K : ℕ =>
        X4 N K j *
          X2 N K ^ (1 - 2 * X0 N K j))
      Filter.atTop
      (nhds (X10 N j)) := by
  by_cases hj0 : j.val = 0
  · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj]
    simpa [X10] using
      counterexample_heightFormula_zero_term_tendsto N hN
  by_cases hj1 : j.val = 1
  · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
    rw [hj]
    simpa [X10] using
      counterexample_heightFormula_one_term_tendsto N hN
  by_cases hjlast : j.val = N + 1
  · have hj : j = Fin.last (N + 1) := by
      exact Fin.ext (by simpa [Fin.val_last] using hjlast)
    rw [hj]
    have hN_ne_zero : N ≠ 0 := by omega
    simpa [X10, hN_ne_zero] using
      counterexample_heightFormula_last_term_tendsto N hN
  · rw [X10]
    rw [if_neg hj0, if_neg hj1, if_neg hjlast]
    exact counterexample_heightFormula_interior_term_tendsto_zero N hN j hj0 hj1 hjlast

/-- The limits of the height-formula terms sum to `2√2`. -/
theorem counterexampleHeightTermLimit_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ j : Fin (N + 2), X10 N j) = 2 * Real.sqrt 2 := by
  let a : Fin (N + 2) := ⟨0, by omega⟩
  let b : Fin (N + 2) := ⟨1, by omega⟩
  let c : Fin (N + 2) := Fin.last (N + 1)
  have hsum_small :
      (∑ j : Fin (N + 2), X10 N j) =
        ∑ j ∈ ({a, b, c} : Finset (Fin (N + 2))), X10 N j := by
    symm
    refine Finset.sum_subset ?_ ?_
    · simp
    · intro j _hjuniv hjsmall
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjsmall
      have hj0 : j.val ≠ 0 := by
        intro h
        exact hjsmall.1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := by
        intro h
        exact hjsmall.2.1 (Fin.ext h)
      have hjlast : j.val ≠ N + 1 := by
        intro h
        exact hjsmall.2.2 (Fin.ext (by simpa [c] using h))
      simp [X10, hj0, hj1, hjlast]
  have ha_ne_b : a ≠ b := by
    intro h
    have := congr_arg Fin.val h
    simp [a, b] at this
  have ha_ne_c : a ≠ c := by
    intro h
    have := congr_arg Fin.val h
    simp [a, c] at this
  have hb_ne_c : b ≠ c := by
    intro h
    have := congr_arg Fin.val h
    simp [b, c] at this
    omega
  have hsmall :
      (∑ j ∈ ({a, b, c} : Finset (Fin (N + 2))), X10 N j) =
        X10 N a + X10 N b +
          X10 N c := by
    rw [Finset.sum_insert]
    · rw [Finset.sum_insert]
      · rw [Finset.sum_singleton]
        ring
      · simp [hb_ne_c]
    · simp [ha_ne_b, ha_ne_c]
  have hN_ne_zero : N ≠ 0 := by omega
  rw [hsum_small, hsmall]
  simp [a, b, c, X10, hN_ne_zero]
  have hsqrt_sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsqrt_ne]
  nlinarith

/-- Proposition `height` in the tex proof, after rewriting `M(f_{N,K})` as its exact
`A_j T^(1-2λ_j)` expression. -/
theorem counterexample_heightFormula_tendsto
    (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ => counterexampleHeightFormula N K)
      Filter.atTop
      (nhds (2 * Real.sqrt 2)) := by
  have hsum :
      Filter.Tendsto
        (fun K : ℕ =>
          ∑ j : Fin (N + 2),
            X4 N K j *
              X2 N K ^ (1 - 2 * X0 N K j))
        Filter.atTop
        (nhds (∑ j : Fin (N + 2), X10 N j)) := by
    exact tendsto_finsetSum Finset.univ
      (fun j _hj => counterexample_heightFormula_term_tendsto N hN j)
  rw [counterexampleHeightTermLimit_sum N hN] at hsum
  simpa [counterexampleHeightFormula] using hsum

/-- The height asymptotic computed in the tex proof, Proposition `height`. -/
theorem counterexample_coefficientRatio_tendsto_from_height_asymptotic
    (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ => X15 (X6 N K) (X5 N K))
      Filter.atTop
      (nhds (2 * Real.sqrt 2)) := by
  refine (counterexample_heightFormula_tendsto N hN).congr' ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro K hK
  exact (counterexample_coefficientRatio_eq_heightFormula N K hN hK).symm

/-- The scale-invariant coefficient ratio has the limit computed in the tex height
proposition. -/
theorem counterexample_coefficientRatio_tendsto (N : ℕ) (hN : 1 ≤ N) :
    Filter.Tendsto
      (fun K : ℕ => X15 (X6 N K) (X5 N K))
      Filter.atTop
      (nhds (2 * Real.sqrt 2)) :=
  counterexample_coefficientRatio_tendsto_from_height_asymptotic N hN

/-- In particular, for fixed `N`, the coefficient ratio is eventually below `3`. -/
theorem eventually_counterexample_coefficientRatio_lt_three (N : ℕ) (hN : 1 ≤ N) :
    ∀ᶠ K in Filter.atTop,
      X15 (X6 N K) (X5 N K) < 3 := by
  have hlimit := counterexample_coefficientRatio_tendsto N hN
  have hlt : 2 * Real.sqrt 2 < 3 := by
    have hsqrt_sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  exact hlimit.eventually (isOpen_Iio.mem_nhds hlt)

end E990P

namespace OMA990Bridge

open Polynomial

theorem support_card (N K : ℕ) (hK : 2 ≤ K) :
    (E990P.X6 N K).support.card = N + 2 := by
  unfold E990P.X6
  exact Polynomial.card_support_eq'
    (k := E990P.X3 N K)
    (x := fun j : Fin (N + 2) => (E990P.X8 N K j : ℂ))
    (E990P.counterexampleExponent_injective N K hK)
    (fun j => by
      change (E990P.X8 N K j : ℂ) ≠ 0
      exact_mod_cast E990P.counterexampleRealCoeff_ne_zero N K hK j)

theorem large (N : ℕ) (hN : 1 ≤ N) :
    ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = N + 2 ∧ Erdos990.M f < 3 ∧
      ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = N + 1 := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    (E990P.eventually_counterexample_coefficientRatio_lt_three N hN)
  let K' := max K 2
  have hK2 : 2 ≤ K' := le_max_right _ _
  have hlt := hK K' (le_max_left _ _)
  refine ⟨E990P.X6 N K',
    E990P.counterexamplePolynomial_coeff_zero_ne_zero N K' hN hK2, support_card N K' hK2, ?_,
    E990P.X11 N K', Real.exp_pos _,
    E990P.counterexamplePolynomial_rootMultiplicity_positiveRoot N K' hN hK2⟩
  unfold Erdos990.M
  unfold E990P.X15 at hlt
  rw [Polynomial.leadingCoeff, E990P.counterexamplePolynomial_natDegree N K' hN hK2]
  exact hlt

theorem bridge : type_of% @Erdos990.erdos_990.variants.counterexample := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · interval_cases n
    · refine ⟨C 1, by simp, ?_, ?_, 1, one_pos, ?_⟩
      · rw [support_C one_ne_zero]
        rfl
      · unfold Erdos990.M
        simp
      · simp
    · refine ⟨X - C 1, by simp, ?_, ?_, 1, one_pos, ?_⟩
      · have hs : (X - C (1 : ℂ)).support = {0, 1} := by
          ext k
          simp only [mem_support_iff, coeff_sub, coeff_X, coeff_C, Finset.mem_insert,
            Finset.mem_singleton]
          rcases k with _ | _ | k <;> simp
        rw [hs]
        rfl
      · unfold Erdos990.M
        rw [natDegree_X_sub_C, leadingCoeff_X_sub_C]
        simp [Finset.sum_range_succ, coeff_X, coeff_one]
        norm_num
      · rw [Complex.ofReal_one]
        exact rootMultiplicity_X_sub_C_self
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    obtain ⟨f, h1, h2, h3, x, hx, hm⟩ := large N (by omega)
    exact ⟨f, h1, h2, h3, x, hx, by rw [hm]; omega⟩

end OMA990Bridge

theorem OMA.solution : type_of% @Erdos990.erdos_990.variants.counterexample := OMA990Bridge.bridge
