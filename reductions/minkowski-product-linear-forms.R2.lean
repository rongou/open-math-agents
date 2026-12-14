-- Credit: @MBimrose
import OMAStatements.S_minkowski_product_linear_forms
import Mathlib

/-!
Reduction R2 for Minkowski's conjecture on products of inhomogeneous linear forms
(`minkowski-product-linear-forms`), split along **rationality** rather than dimension.

* `H1`: the product bound for **integer** matrices in **every** dimension. It is PROVED here
  (`theorem H1_holds : H1`), not assumed: take an integer column Hermite form `A U`
  (`U` unimodular, so `U ℤⁿ = ℤⁿ`) and round backwards from the last row; every coordinate
  lands within `|(A U)ᵢᵢ| / 2` of its target simultaneously, so the product is at most
  `∏ᵢ |(A U)ᵢᵢ| / 2ⁿ = |det A| / 2ⁿ`. Route: 2×2 Bezout → integer row reduction → column HNF →
  determinant expansion along the last row → triangular rounding.
* `H2`: the core, in the unimodular normal form `|det A| = 1`, for real matrices no positive
  integer multiple of which is integral — i.e. matrices with an irrational entry. This is the
  open case of the conjecture.

`main` derives the catalogue statement from `H1` and `H2`, with the whole bridge written out
here: `n = 1` is rounding; for `n ≥ 2` scale by `|det A|^(-1/n)` to reach `|det B| = 1`, then
split on whether `B` is an integer multiple. Rational matrices are therefore settled in every
dimension by `H1` plus division by the denominator, and the reduction says non-vacuously where
the difficulty is: **any counterexample to Minkowski's conjecture must contain an irrational
entry**. It also explains why the density/compactness passage from the rational case cannot
work: it would have to transport the bound across irrational matrices, which is exactly `H2`.
-/

namespace OMA.R_minkowski_product_linear_forms_R2

/-- `H1`: Minkowski's product bound for nonsingular integer matrices, in every dimension. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 → ∀ c : Fin n → ℝ,
    ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, (A i j : ℝ) * (x j : ℝ)) - c i| ≤ |(A.det : ℝ)| / 2 ^ n

end OMA.R_minkowski_product_linear_forms_R2

namespace MPW1


private def UpperTriang {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, j < i → A i j = 0

theorem exists_int_close (a c : ℝ) (ha : a ≠ 0) : ∃ k : ℤ, |a * (k : ℝ) - c| ≤ |a| / 2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |c / a - (k : ℝ)| ≤ 1 / 2 := by
    refine ⟨⌊c / a + 1 / 2⌋, ?_⟩
    have h1 : (⌊c / a + 1 / 2⌋ : ℝ) ≤ c / a + 1 / 2 := Int.floor_le _
    have h2 : c / a + 1 / 2 < (⌊c / a + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨k, ?_⟩
  have h : a * (k : ℝ) - c = a * ((k : ℝ) - c / a) := by field_simp
  rw [h, abs_mul]
  have h3 : |(k : ℝ) - c / a| = |c / a - (k : ℝ)| := abs_sub_comm _ _
  rw [h3]
  have := abs_nonneg a
  nlinarith [abs_pos.mpr ha]

theorem triangular_case (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hT : UpperTriang A)
    (hd : ∀ i, A i i ≠ 0) (c : Fin n → ℝ) :
    ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ (∏ i, |A i i|) / 2 ^ n := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ n ih =>
    let A' : Matrix (Fin n) (Fin n) ℝ := fun i j => A i.castSucc j.castSucc
    let b : Fin n → ℝ := fun i => A i.castSucc (Fin.last n)
    let a : ℝ := A (Fin.last n) (Fin.last n)
    have hT' : UpperTriang A' := by
      intro i j hij
      exact hT i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hd' : ∀ i, A' i i ≠ 0 := fun i => hd i.castSucc
    obtain ⟨k, hk⟩ := exists_int_close a (c (Fin.last n)) (hd (Fin.last n))
    let c' : Fin n → ℝ := fun i => c i.castSucc - b i * (k : ℝ)
    obtain ⟨y, hy⟩ := ih A' hT' hd' c'
    refine ⟨Fin.snoc y k, ?_⟩
    have hlast :
        |(∑ j : Fin (n + 1), A (Fin.last n) j * ((Fin.snoc y k : Fin (n + 1) → ℤ) j : ℝ))
            - c (Fin.last n)|
          = |a * (k : ℝ) - c (Fin.last n)| := by
      rw [Fin.sum_univ_castSucc]
      have hzero : ∀ j : Fin n, A (Fin.last n) (Fin.castSucc j) = 0 := by
        intro j
        exact hT (Fin.last n) (Fin.castSucc j) j.castSucc_lt_last
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hzero]
      dsimp only [a]
      simp
    rw [Fin.prod_univ_castSucc, hlast]
    have hprod :
        (∏ i : Fin n, |(∑ j : Fin (n + 1),
            A (Fin.castSucc i) j * ((Fin.snoc y k : Fin (n + 1) → ℤ) j : ℝ)) - c (Fin.castSucc i)|)
          = ∏ i : Fin n, |(∑ j : Fin n, A' i j * (y j : ℝ)) - c' i| := by
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      dsimp only [A', b, c']
      ring
    rw [hprod]
    calc (∏ i : Fin n, |(∑ j : Fin n, A' i j * (y j : ℝ)) - c' i|)
          * |a * (k : ℝ) - c (Fin.last n)|
        ≤ (∏ i : Fin n, |A' i i|) / 2 ^ n * (|a| / 2) :=
          mul_le_mul hy hk (abs_nonneg _) (by positivity)
      _ = (∏ i : Fin (n + 1), |A i i|) / 2 ^ (n + 1) := by
          rw [Fin.prod_univ_castSucc, pow_succ]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          have h2 : (2 : ℝ) ≠ 0 := by norm_num
          field_simp
          ring

end MPW1

/- Integer row reduction `MPW3.row_reduce`, plus the determinant expansion
   `MPW3.det_of_last_row`. -/

namespace MPW2
open Matrix

/-- The `2×2` integer matrix with entries `p q r s`. -/
private def M2 (p q r s : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j =>
  if i = 0 then (if j = 0 then p else q) else (if j = 0 then r else s)

@[simp] lemma M2_00 (p q r s : ℤ) : M2 p q r s 0 0 = p := by simp [M2]
@[simp] lemma M2_01 (p q r s : ℤ) : M2 p q r s 0 1 = q := by simp [M2]
@[simp] lemma M2_10 (p q r s : ℤ) : M2 p q r s 1 0 = r := by simp [M2]
@[simp] lemma M2_11 (p q r s : ℤ) : M2 p q r s 1 1 = s := by simp [M2]

lemma M2_det (p q r s : ℤ) : (M2 p q r s).det = p * s - q * r := by
  rw [Matrix.det_fin_two]
  simp [M2]

/-- 2x2 Bezout step: for `(a,b) : ℤ²` there is a `2×2` integer matrix of determinant `-1` sending
`(a,b)` to `(0, gcd a b)`. -/
lemma bezout2 (a b : ℤ) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = -1 ∧
      a * M 0 0 + b * M 1 0 = 0 ∧ a * M 0 1 + b * M 1 1 = (Int.gcd a b : ℤ) := by
  have hbez : (Int.gcd a b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b :=
    Int.gcd_eq_gcd_ab a b
  by_cases hg : Int.gcd a b = 0
  · have hab : a = 0 ∧ b = 0 := by
      have h2 : Nat.gcd a.natAbs b.natAbs = 0 := by rw [← Int.gcd_def]; exact hg
      obtain ⟨h1, h2'⟩ := Nat.gcd_eq_zero_iff.mp h2
      exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2'⟩
    refine ⟨M2 0 1 1 0, ?_, ?_, ?_⟩
    · rw [M2_det]; norm_num
    · simp [hab.1, hab.2]
    · rw [hg, hab.1, hab.2]; norm_num
  · have hgpos : (0 : ℤ) < (Int.gcd a b : ℤ) := by
      have h : 0 < Int.gcd a b := Nat.pos_of_ne_zero hg
      exact_mod_cast h
    let A : ℤ := a / (Int.gcd a b : ℤ)
    let B : ℤ := b / (Int.gcd a b : ℤ)
    have hdvdA : (Int.gcd a b : ℤ) ∣ a := by exact_mod_cast Int.gcd_dvd_left a b
    have hdvdB : (Int.gcd a b : ℤ) ∣ b := by exact_mod_cast Int.gcd_dvd_right a b
    have hga : (Int.gcd a b : ℤ) * A = a := by
      rw [mul_comm]; exact Int.ediv_mul_cancel hdvdA
    have hgb : (Int.gcd a b : ℤ) * B = b := by
      rw [mul_comm]; exact Int.ediv_mul_cancel hdvdB
    have hcop : A * Int.gcdA a b + B * Int.gcdB a b = 1 := by
      have key : (Int.gcd a b : ℤ) * (A * Int.gcdA a b + B * Int.gcdB a b) = (Int.gcd a b : ℤ) := by
        calc (Int.gcd a b : ℤ) * (A * Int.gcdA a b + B * Int.gcdB a b)
            = ((Int.gcd a b : ℤ) * A) * Int.gcdA a b +
              ((Int.gcd a b : ℤ) * B) * Int.gcdB a b := by ring
          _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [hga, hgb]
          _ = (Int.gcd a b : ℤ) := hbez.symm
      exact mul_left_cancel₀ (ne_of_gt hgpos) (by rw [mul_one]; exact key)
    refine ⟨M2 (-B) (Int.gcdA a b) A (Int.gcdB a b), ?_, ?_, ?_⟩
    · rw [M2_det]
      have h2 : -B * Int.gcdB a b - Int.gcdA a b * A
          = -(A * Int.gcdA a b + B * Int.gcdB a b) := by ring
      rw [h2, hcop]
    · show a * -B + b * A = 0
      have hkey : a * -B + b * A
          = ((Int.gcd a b : ℤ) * A) * -B + ((Int.gcd a b : ℤ) * B) * A := by rw [hga, hgb]
      rw [hkey]; ring
    · show a * Int.gcdA a b + b * Int.gcdB a b = (Int.gcd a b : ℤ)
      exact hbez.symm

end MPW2

namespace MPW3
open Matrix

theorem row_reduce (n : ℕ) (v : Fin (n + 1) → ℤ) :
    ∃ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (g : ℤ),
      IsUnit U.det ∧
        (∀ j : Fin n, (∑ i, v i * U i (Fin.castSucc j)) = 0) ∧
        (∑ i, v i * U i (Fin.last n)) = g ∧
        0 ≤ g ∧ (g = 0 ↔ ∀ i, v i = 0) := by
  induction n with
  | zero =>
      let s : ℤ := if v 0 < 0 then -1 else 1
      let U : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => s
      refine ⟨U, |v 0|, ?_, ?_, ?_, ?_, ?_⟩
      · have hU : U.det = s := by
          rw [Matrix.det_unique]
        rw [hU]
        by_cases h : v 0 < 0 <;> simp [s, h]
      · intro j
        exact j.elim0
      · rw [Fin.sum_univ_one]
        show v 0 * s = |v 0|
        by_cases h : v 0 < 0
        · simp [s, h, abs_of_neg h]
        · simp [s, h, abs_of_nonneg (le_of_not_gt h)]
      · exact abs_nonneg (v 0)
      · rw [abs_eq_zero, Fin.forall_fin_one]
  | succ n ih =>
      -- `v : Fin (n + 2) → ℤ`
      let a : ℤ := v 0
      let b : ℤ := v 1
      obtain ⟨M, hMdet, hM0, hM1⟩ := MPW2.bezout2 a b
      let w : Fin (n + 1) → ℤ :=
        Fin.cases (Int.gcd a b : ℤ) (fun k => v (Fin.succ (Fin.succ k)))
      obtain ⟨V, g, hunitV, hVzero, hVlast, hg0, hgiff⟩ := ih w
      -- split `Fin (n+2)` into the first two coordinates and the rest
      let e1 : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
        (finSumFinEquiv (m := 2) (n := n)).trans (finCongr (by omega : 2 + n = n + 2))
      have e1_inl0 : e1 (Sum.inl (0 : Fin 2)) = (0 : Fin (n + 2)) := by
        apply Fin.ext
        simp [e1]
      have e1_inl1 : e1 (Sum.inl (1 : Fin 2)) = (1 : Fin (n + 2)) := by
        apply Fin.ext
        simp [e1]
      have e1_inr : ∀ y : Fin n, e1 (Sum.inr y) = (Fin.succ (Fin.succ y) : Fin (n + 2)) := by
        intro y
        apply Fin.ext
        simp [e1]
      have e1_symm0 : e1.symm (0 : Fin (n + 2)) = Sum.inl (0 : Fin 2) := by
        rw [Equiv.symm_apply_eq, e1_inl0]
      have e1_symm1 : e1.symm (1 : Fin (n + 2)) = Sum.inl (1 : Fin 2) := by
        rw [Equiv.symm_apply_eq, e1_inl1]
      have e1_symm_inr : ∀ y : Fin n,
          e1.symm (Fin.succ (Fin.succ y) : Fin (n + 2)) = Sum.inr y := by
        intro y
        rw [Equiv.symm_apply_eq, e1_inr]
      let U₁ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
        Matrix.reindex e1 e1 (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin n) (Fin n) ℤ))
      -- split `Fin (n+2)` into the first coordinate and the rest
      let e2 : Fin 1 ⊕ Fin (n + 1) ≃ Fin (n + 2) :=
        (finSumFinEquiv (m := 1) (n := n + 1)).trans (finCongr (by omega : 1 + (n + 1) = n + 2))
      have e2_inl0 : e2 (Sum.inl (0 : Fin 1)) = (0 : Fin (n + 2)) := by
        apply Fin.ext
        simp [e2]
      have e2_inr : ∀ y : Fin (n + 1), e2 (Sum.inr y) = (Fin.succ y : Fin (n + 2)) := by
        intro y
        apply Fin.ext
        simp [e2]
      have e2_symm0 : e2.symm (0 : Fin (n + 2)) = Sum.inl (0 : Fin 1) := by
        rw [Equiv.symm_apply_eq, e2_inl0]
      have e2_symm_inr : ∀ y : Fin (n + 1),
          e2.symm (Fin.succ y : Fin (n + 2)) = Sum.inr y := by
        intro y
        rw [Equiv.symm_apply_eq, e2_inr]
      let U₂ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
        Matrix.reindex e2 e2 (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 V)
      let U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := U₁ * U₂
      let X : Fin (n + 2) → ℤ := fun k => ∑ i, v i * U₁ i k
      -- entries of `U₁`
      have hU₁_11 : ∀ x y : Fin 2,
          U₁ (e1 (Sum.inl x)) (e1 (Sum.inl y)) = M x y := by
        intro x y
        simp [U₁, Matrix.reindex_apply]
      have hU₁_12 : ∀ (x : Fin 2) (y : Fin n),
          U₁ (e1 (Sum.inl x)) (e1 (Sum.inr y)) = 0 := by
        intro x y
        simp [U₁, Matrix.reindex_apply]
      have hU₁_21 : ∀ (x : Fin n) (y : Fin 2),
          U₁ (e1 (Sum.inr x)) (e1 (Sum.inl y)) = 0 := by
        intro x y
        simp [U₁, Matrix.reindex_apply]
      have hU₁_22 : ∀ x y : Fin n,
          U₁ (e1 (Sum.inr x)) (e1 (Sum.inr y)) = if x = y then 1 else 0 := by
        intro x y
        simp [U₁, Matrix.reindex_apply, Matrix.one_apply]
      -- split a sum over `Fin (n+2)` along `e1`
      have hsplit : ∀ f : Fin (n + 2) → ℤ,
          (∑ i, f i) = (∑ x : Fin 2, f (e1 (Sum.inl x))) + ∑ y : Fin n, f (e1 (Sum.inr y)) := by
        intro f
        rw [← Fintype.sum_sum_type (f := fun s : Fin 2 ⊕ Fin n => f (e1 s))]
        rw [← Fintype.sum_equiv e1.symm (fun i => f i) (fun s => f (e1 s)) (by intro i; simp)]
      -- values of `X = vᵀ U₁`
      have hX0 : X (0 : Fin (n + 2)) = 0 := by
        rw [← e1_inl0]
        show (∑ i, v i * U₁ i (e1 (Sum.inl (0 : Fin 2)))) = 0
        rw [hsplit (fun i => v i * U₁ i (e1 (Sum.inl (0 : Fin 2))))]
        rw [Fin.sum_univ_two]
        have hz : (∑ x : Fin n, v (e1 (Sum.inr x)) * U₁ (e1 (Sum.inr x))
            (e1 (Sum.inl (0 : Fin 2)))) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          rw [hU₁_21 x 0, mul_zero]
        rw [hU₁_11 0 0, hU₁_11 1 0, hz, e1_inl0, e1_inl1, add_zero]
        exact hM0
      have hX1 : X (1 : Fin (n + 2)) = (Int.gcd a b : ℤ) := by
        rw [← e1_inl1]
        show (∑ i, v i * U₁ i (e1 (Sum.inl (1 : Fin 2)))) = (Int.gcd a b : ℤ)
        rw [hsplit (fun i => v i * U₁ i (e1 (Sum.inl (1 : Fin 2))))]
        rw [Fin.sum_univ_two]
        have hz : (∑ x : Fin n, v (e1 (Sum.inr x)) * U₁ (e1 (Sum.inr x))
            (e1 (Sum.inl (1 : Fin 2)))) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          rw [hU₁_21 x 1, mul_zero]
        rw [hU₁_11 0 1, hU₁_11 1 1, hz, e1_inl0, e1_inl1, add_zero]
        exact hM1
      have hXtail : ∀ y : Fin n,
          X (Fin.succ (Fin.succ y) : Fin (n + 2)) = v (Fin.succ (Fin.succ y)) := by
        intro y
        rw [← e1_inr y]
        show (∑ i, v i * U₁ i (e1 (Sum.inr y))) = v (e1 (Sum.inr y))
        rw [hsplit (fun i => v i * U₁ i (e1 (Sum.inr y)))]
        rw [Fin.sum_univ_two]
        have hz : v (e1 (Sum.inl (0 : Fin 2))) * U₁ (e1 (Sum.inl (0 : Fin 2))) (e1 (Sum.inr y))
            + v (e1 (Sum.inl (1 : Fin 2))) * U₁ (e1 (Sum.inl (1 : Fin 2))) (e1 (Sum.inr y)) = 0 := by
          rw [hU₁_12 0 y, hU₁_12 1 y, mul_zero, mul_zero, add_zero]
        rw [hz, zero_add]
        rw [Finset.sum_eq_single y]
        · simp [hU₁_22]
        · intro b _ hb
          simp [hU₁_22, hb]
        · intro hb
          exact absurd (Finset.mem_univ y) hb
      -- entries of `U₂`
      have hU₂_11 : U₂ (e2 (Sum.inl (0 : Fin 1))) (e2 (Sum.inl (0 : Fin 1))) = 1 := by
        simp [U₂, Matrix.reindex_apply]
      have hU₂_12 : ∀ y : Fin (n + 1), U₂ (e2 (Sum.inl (0 : Fin 1))) (e2 (Sum.inr y)) = 0 := by
        intro y
        simp [U₂, Matrix.reindex_apply]
      have hU₂_21 : ∀ y : Fin (n + 1), U₂ (e2 (Sum.inr y)) (e2 (Sum.inl (0 : Fin 1))) = 0 := by
        intro y
        simp [U₂, Matrix.reindex_apply]
      have hU₂_22 : ∀ x y : Fin (n + 1),
          U₂ (e2 (Sum.inr x)) (e2 (Sum.inr y)) = V x y := by
        intro x y
        simp [U₂, Matrix.reindex_apply]
      -- split a sum over `Fin (n+2)` along `e2`
      have hsplit2 : ∀ f : Fin (n + 2) → ℤ,
          (∑ i, f i) = ∑ s : Fin 1 ⊕ Fin (n + 1), f (e2 s) := by
        intro f
        rw [← Fintype.sum_equiv e2.symm (fun i => f i) (fun s => f (e2 s)) (by intro i; simp)]
      -- `vᵀ (U₁ * U₂) = X * U₂`
      have hmul : ∀ j : Fin (n + 2),
          (∑ i, v i * U i j) = ∑ k : Fin (n + 2), X k * U₂ k j := by
        intro j
        show (∑ i, v i * (U₁ * U₂) i j) = ∑ k, X k * U₂ k j
        simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, X]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      -- the tail vector expressed through `X`
      have hw : (fun i : Fin (n + 1) => X (Fin.succ i)) = w := by
        funext i
        induction i using Fin.cases with
        | zero =>
            change X (1 : Fin (n + 2)) = (Int.gcd a b : ℤ)
            exact hX1
        | succ k =>
            change X (Fin.succ (Fin.succ k)) = v (Fin.succ (Fin.succ k))
            exact hXtail k
      -- the tail of a sum over `e2` in terms of `w` and `V`
      have htail2 : ∀ j : Fin (n + 1),
          (∑ y : Fin (n + 1), X (e2 (Sum.inr y)) * U₂ (e2 (Sum.inr y)) (e2 (Sum.inr j)))
            = ∑ y : Fin (n + 1), w y * V y j := by
        intro j
        apply Finset.sum_congr rfl
        intro y _
        rw [hU₂_22 y j]
        rw [show X (e2 (Sum.inr y)) = w y from by rw [e2_inr]; exact congrFun hw y]
      -- determinant
      have hU₁det : U₁.det = M.det := by
        rw [show U₁ = Matrix.reindex e1 e1 (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin n) (Fin n) ℤ)) from rfl,
          Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
        simp
      have hU₂det : U₂.det = V.det := by
        rw [show U₂ = Matrix.reindex e2 e2
            (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 V) from rfl,
          Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
        simp
      have hUdet : IsUnit U.det := by
        rw [show U = U₁ * U₂ from rfl, Matrix.det_mul, hU₁det, hU₂det, hMdet]
        exact isUnit_neg_one.mul hunitV
      refine ⟨U, g, hUdet, ?_, ?_, hg0, ?_⟩
      · intro j
        induction j using Fin.cases with
        | zero =>
            have hidx : (Fin.castSucc (0 : Fin (n + 1)) : Fin (n + 2)) = e2 (Sum.inl (0 : Fin 1)) := by
              rw [e2_inl0]
              rfl
            rw [hidx, hmul]
            show (∑ k, X k * U₂ k (e2 (Sum.inl (0 : Fin 1)))) = 0
            rw [hsplit2 (fun k => X k * U₂ k (e2 (Sum.inl (0 : Fin 1))))]
            rw [Fintype.sum_sum_type, Fin.sum_univ_one]
            have hz : (∑ y : Fin (n + 1), X (e2 (Sum.inr y)) * U₂ (e2 (Sum.inr y))
                (e2 (Sum.inl (0 : Fin 1)))) = 0 := by
              apply Finset.sum_eq_zero
              intro y _
              rw [hU₂_21 y, mul_zero]
            rw [hz, add_zero, hU₂_11, mul_one, e2_inl0]
            exact hX0
        | succ k =>
            have hidx : (Fin.castSucc (Fin.succ k) : Fin (n + 2))
                = e2 (Sum.inr (Fin.castSucc k)) := by
              rw [e2_inr]
              rfl
            rw [hidx, hmul]
            show (∑ kk, X kk * U₂ kk (e2 (Sum.inr (Fin.castSucc k)))) = 0
            rw [hsplit2 (fun kk => X kk * U₂ kk (e2 (Sum.inr (Fin.castSucc k))))]
            rw [Fintype.sum_sum_type, Fin.sum_univ_one]
            rw [hU₂_12 (Fin.castSucc k), mul_zero, zero_add]
            rw [htail2 (Fin.castSucc k)]
            exact hVzero k
      · -- last value
        have hidx : (Fin.last (n + 1) : Fin (n + 2)) = e2 (Sum.inr (Fin.last n)) := by
          rw [e2_inr]
          rfl
        rw [hidx, hmul]
        show (∑ k, X k * U₂ k (e2 (Sum.inr (Fin.last n)))) = g
        rw [hsplit2 (fun k => X k * U₂ k (e2 (Sum.inr (Fin.last n))))]
        rw [Fintype.sum_sum_type, Fin.sum_univ_one]
        rw [hU₂_12 (Fin.last n), mul_zero, zero_add]
        rw [htail2 (Fin.last n)]
        exact hVlast
      · -- `g = 0 ↔ v = 0`
        rw [hgiff]
        constructor
        · intro hw0 i
          have ha : a = 0 := by
            have h0 := hw0 0
            rw [show w 0 = (Int.gcd a b : ℤ) from rfl] at h0
            rw [Nat.cast_eq_zero, Int.gcd_eq_zero_iff] at h0
            exact h0.1
          have hb : b = 0 := by
            have h0 := hw0 0
            rw [show w 0 = (Int.gcd a b : ℤ) from rfl] at h0
            rw [Nat.cast_eq_zero, Int.gcd_eq_zero_iff] at h0
            exact h0.2
          induction i using Fin.cases with
          | zero => simpa [a] using ha
          | succ i1 =>
              induction i1 using Fin.cases with
              | zero => simpa [b] using hb
              | succ k =>
                  have h := hw0 (Fin.succ k)
                  rw [show w (Fin.succ k) = v (Fin.succ (Fin.succ k)) from rfl] at h
                  exact h
        · intro hv i
          have ha : a = 0 := by simpa [a] using hv 0
          have hb : b = 0 := by simpa [b] using hv 1
          induction i using Fin.cases with
          | zero =>
              rw [show w 0 = (Int.gcd a b : ℤ) from rfl]
              simp [ha, hb]
          | succ k =>
              rw [show w (Fin.succ k) = v (Fin.succ (Fin.succ k)) from rfl]
              exact hv _

/-! ## The embedding `Fin n ⊕ Fin 1 ≃ Fin (n+1)` putting the extra point last -/

/-- `Fin n ⊕ Fin 1 ≃ Fin (n+1)`: the `inl` part is the first `n` coordinates, `inr` is the last. -/
private def eLast (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) where
  toFun x := x.elim Fin.castSucc (fun _ => Fin.last n)
  invFun := Fin.lastCases (Sum.inr 0) (fun i => Sum.inl i)
  left_inv := by
    rintro (i | i0)
    · show Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j) (Fin.castSucc i) = Sum.inl i
      rw [Fin.lastCases_castSucc]
    · have h0 : i0 = 0 := Subsingleton.elim i0 0
      subst h0
      show Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j) (Fin.last n) = Sum.inr 0
      rw [Fin.lastCases_last]
  right_inv := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      show (Sum.elim Fin.castSucc (fun _ => Fin.last n))
        (Fin.lastCases (motive := fun _ => Fin n ⊕ Fin 1) (Sum.inr 0) (fun j => Sum.inl j)
          (Fin.last n)) = Fin.last n
      rw [Fin.lastCases_last]
      rfl
    | cast j =>
      show (Sum.elim Fin.castSucc (fun _ => Fin.last n))
        (Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j) (Fin.castSucc j)) = Fin.castSucc j
      rw [Fin.lastCases_castSucc]
      rfl

@[simp] theorem eLast_inl (n : ℕ) (i : Fin n) : eLast n (Sum.inl i) = Fin.castSucc i := rfl

@[simp] theorem eLast_inr (n : ℕ) (i : Fin 1) : eLast n (Sum.inr i) = Fin.last n := rfl

@[simp] theorem eLast_symm_castSucc (n : ℕ) (i : Fin n) :
    (eLast n).symm (Fin.castSucc i) = Sum.inl i := by
  show Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j) (Fin.castSucc i) = Sum.inl i
  rw [Fin.lastCases_castSucc]

@[simp] theorem eLast_symm_last (n : ℕ) : (eLast n).symm (Fin.last n) = Sum.inr 0 := by
  show Fin.lastCases (Sum.inr 0) (fun j => Sum.inl j) (Fin.last n) = Sum.inr 0
  rw [Fin.lastCases_last]

/-- determinant expansion along a last row `(0, …, 0, g)`: the determinant is `g` times the
top-left `n × n` minor. Proved here (the interface copy is no longer assumed). -/
theorem det_of_last_row (n : ℕ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (g : ℤ)
    (h : ∀ j : Fin n, C (Fin.last n) (Fin.castSucc j) = 0)
    (hg : C (Fin.last n) (Fin.last n) = g) :
    C.det = g * (Matrix.of fun i j : Fin n => C (Fin.castSucc i) (Fin.castSucc j)).det := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := eLast n
  let T : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => C (Fin.castSucc i) (Fin.castSucc j)
  have hC' : Matrix.reindex e.symm e.symm C
      = Matrix.fromBlocks T (Matrix.of fun i _ => C (Fin.castSucc i) (Fin.last n)) 0
          (Matrix.of fun _ (_ : Fin 1) => g) := by
    ext (a | a) (b | b) <;> simp [Matrix.reindex_apply, T, h, hg, e]
  have hdet1 : (Matrix.reindex e.symm e.symm C).det = C.det := Matrix.det_reindex_self ..
  rw [← hdet1, hC', Matrix.det_fromBlocks_zero₂₁]
  simp only [Matrix.det_unique, Matrix.of_apply]
  exact mul_comm _ _

/-! ## The main brick -/

theorem column_hnf (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ (B * U).IsUpperTriangular := by
  induction n with
  | zero => exact ⟨1, isUnit_one, fun i => i.elim0⟩
  | succ n ih =>
    -- kill the first `n` entries of the last row of `B` by right multiplication
    let v : Fin (n + 1) → ℤ := fun i => B (Fin.last n) i
    have hvne : ∃ i, v i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hB (Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) hcon)
    obtain ⟨U₁, g, hunit₁, hkill, hlast, hg0, hgiff⟩ := row_reduce n v
    have hgne : g ≠ 0 := by
      obtain ⟨i, hi⟩ := hvne
      intro h
      exact hi ((hgiff.mp h) i)
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := B * U₁
    have hClast : ∀ j : Fin n, C (Fin.last n) (Fin.castSucc j) = 0 := by
      intro j
      change (∑ k, B (Fin.last n) k * U₁ k (Fin.castSucc j)) = 0
      exact hkill j
    have hCg : C (Fin.last n) (Fin.last n) = g := by
      change (∑ k, B (Fin.last n) k * U₁ k (Fin.last n)) = g
      exact hlast
    have hCdetne : C.det ≠ 0 := by
      have hd : C.det = B.det * U₁.det := by
        rw [show C = B * U₁ from rfl, Matrix.det_mul]
      rw [hd]
      exact mul_ne_zero hB (IsUnit.ne_zero hunit₁)
    -- the top-left `n × n` block
    let T : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => C (Fin.castSucc i) (Fin.castSucc j)
    have hCdet : C.det = g * T.det := det_of_last_row n C g hClast hCg
    have hTdet : T.det ≠ 0 := by
      intro hT0
      apply hCdetne
      rw [hCdet, hT0, mul_zero]
    obtain ⟨V, hunitV, hVtri⟩ := ih T hTdet
    -- assemble `W = V ⊕ 1`
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := eLast n
    let E : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ :=
      Matrix.fromBlocks V 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ)
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.reindex e e E
    have hWdet : W.det = V.det := by
      rw [show W = Matrix.reindex e e E from rfl, Matrix.det_reindex_self,
        show E = Matrix.fromBlocks V 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ) from rfl,
        Matrix.det_fromBlocks_zero₂₁]
      simp
    have hunitW : IsUnit W.det := by
      rw [hWdet]
      exact hunitV
    refine ⟨U₁ * W, ?_, ?_⟩
    · rw [Matrix.det_mul]
      exact hunit₁.mul hunitW
    have hprod : B * (U₁ * W) = C * W := by
      rw [← Matrix.mul_assoc]
    rw [hprod]
    -- cancellation of the two reindexings
    have hcancel₁ : ∀ X : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ,
        Matrix.reindex e.symm e.symm (Matrix.reindex e e X) = X := by
      intro X
      ext a b
      simp [Matrix.reindex_apply]
    have hcancel₂ : ∀ Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
        Matrix.reindex e e (Matrix.reindex e.symm e.symm Y) = Y := by
      intro Y
      ext i j
      simp [Matrix.reindex_apply]
    have hmul : ∀ (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
        Matrix.reindex e.symm e.symm (X * Y)
          = Matrix.reindex e.symm e.symm X * Matrix.reindex e.symm e.symm Y := by
      intro X Y
      simpa only [Matrix.coe_reindexRingEquiv] using map_mul (Matrix.reindexRingEquiv ℤ e.symm) X Y
    -- the blocked form of `C` and of `C * W`
    have hC' : Matrix.reindex e.symm e.symm C
        = Matrix.fromBlocks T (Matrix.of fun i _ => C (Fin.castSucc i) (Fin.last n)) 0
            (Matrix.of fun _ (_ : Fin 1) => g) := by
      ext (a | a) (b | b) <;> simp [Matrix.reindex_apply, T, hClast, hCg, e]
    have hM' : Matrix.reindex e.symm e.symm (C * W)
        = Matrix.fromBlocks (T * V) (Matrix.of fun i _ => C (Fin.castSucc i) (Fin.last n)) 0
            (Matrix.of fun _ (_ : Fin 1) => g) := by
      rw [show W = Matrix.reindex e e E from rfl, hmul, hcancel₁, hC']
      rw [show E = Matrix.fromBlocks V 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ) from rfl,
        Matrix.fromBlocks_multiply]
      simp
    have hblk : (Matrix.fromBlocks (T * V) (Matrix.of fun i _ => C (Fin.castSucc i) (Fin.last n)) 0
        (Matrix.of fun _ (_ : Fin 1) => g)).BlockTriangular e := by
      intro a b hlt
      rcases a with a | a <;> rcases b with b | b
      · rw [Matrix.fromBlocks_apply₁₁]
        have hb : (e (Sum.inl b) : Fin (n + 1)) = Fin.castSucc b := by simp [e]
        have ha : (e (Sum.inl a) : Fin (n + 1)) = Fin.castSucc a := by simp [e]
        rw [hb, ha] at hlt
        simpa [id_eq] using hVtri (Fin.castSucc_lt_castSucc_iff.mp hlt)
      · have hb : (e (Sum.inr b) : Fin (n + 1)) = Fin.last n := by simp [e]
        have ha : (e (Sum.inl a) : Fin (n + 1)) = Fin.castSucc a := by simp [e]
        rw [hb, ha, Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hlt
        have := a.isLt
        omega
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · have hb : (e (Sum.inr b) : Fin (n + 1)) = Fin.last n := by simp [e]
        have ha : (e (Sum.inr a) : Fin (n + 1)) = Fin.last n := by simp [e]
        rw [hb, ha, Fin.lt_def] at hlt
        omega
    have hM'tri : (Matrix.reindex e.symm e.symm (C * W)).BlockTriangular e := by
      rw [hM']
      exact hblk
    intro i j hji
    have hlt : e (e.symm j) < e (e.symm i) := by simpa using hji
    have h0 := hM'tri hlt
    simpa [Matrix.reindex_apply] using h0

/-! ## Transfer layer: integer case from the column-HNF, rational case from the integer case -/

theorem integer_case_of_hnf
    (hnf : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 →
      ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ (B * U).IsUpperTriangular)
    (hTri : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsUpperTriangular →
      (∀ i, A i i ≠ 0) → ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
        ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ (∏ i, |A i i|) / 2 ^ n)
    (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (c : Fin n → ℝ) :
    ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, (B i j : ℝ) * (x j : ℝ)) - c i| ≤ |(B.det : ℝ)| / 2 ^ n := by
  obtain ⟨U, hU, htri⟩ := hnf n B hB
  let R : Matrix (Fin n) (Fin n) ℝ := (B * U).map Int.cast
  have hRtri : R.IsUpperTriangular := by
    intro i j hji
    simp [R, htri hji]
  have hRdet : R.det = ((B * U).det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) (B * U)).symm
  have hBU : ((B * U).det : ℝ) = (B.det : ℝ) * (U.det : ℝ) := by
    rw [Matrix.det_mul]
    push_cast
    ring
  have hRne : R.det ≠ 0 := by
    rw [hRdet, hBU]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hB) (Int.cast_ne_zero.mpr (IsUnit.ne_zero hU))
  have hdiag : ∀ i, R i i ≠ 0 := by
    intro i h0
    apply hRne
    rw [Matrix.det_of_isUpperTriangular hRtri]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  obtain ⟨x, hx⟩ := hTri n R hRtri hdiag c
  refine ⟨U.mulVec x, ?_⟩
  have hkey : ∀ i : Fin n,
      (∑ j, (B i j : ℝ) * ((U.mulVec x) j : ℝ)) = ∑ k, R i k * (x k : ℝ) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hRik : R i k = ∑ j, (B i j : ℝ) * (U j k : ℝ) := by
      show (((B * U) i k : ℤ) : ℝ) = _
      rw [Matrix.mul_apply]
      push_cast
      simp
    rw [hRik, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hstep : (∏ i, |(∑ j, (B i j : ℝ) * ((U.mulVec x) j : ℝ)) - c i|)
      = ∏ i, |(∑ j, R i j * (x j : ℝ)) - c i| :=
    Finset.prod_congr rfl (fun i _ => by rw [hkey i])
  rw [hstep]
  refine hx.trans (le_of_eq ?_)
  congr 1
  have h1 : (∏ i, |R i i|) = |R.det| := by
    rw [Matrix.det_of_isUpperTriangular hRtri, Finset.abs_prod]
  rw [h1, hRdet, hBU, abs_mul]
  have hU1 : |(U.det : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> norm_num
  rw [hU1, mul_one]

/-- Rational matrix case, given the integer case (clear denominators, `d = A.den`). -/
theorem rational_case_of_integer
    (ic : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 → ∀ c : Fin n → ℝ,
      ∃ x : Fin n → ℤ,
        ∏ i, |(∑ j, (B i j : ℝ) * (x j : ℝ)) - c i| ≤ |(B.det : ℝ)| / 2 ^ n)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0) (c : Fin n → ℝ) :
    ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, (A i j : ℝ) * (x j : ℝ)) - c i| ≤ |(A.det : ℝ)| / 2 ^ n := by
  set d : ℕ := A.den with hd_def
  have hd : d ≠ 0 := A.den_ne_zero
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  let B : Matrix (Fin n) (Fin n) ℤ := A.num
  -- `B` is `d • A`, hence its determinant is `d ^ n * A.det`
  have hmap : A.num.map Int.cast = (d : ℚ) • A := by
    have h := Matrix.inv_denom_smul_num A
    rw [← hd_def] at h
    calc A.num.map Int.cast = (d : ℚ) • ((d : ℚ)⁻¹ • A.num.map Int.cast) := by
          rw [smul_smul, mul_inv_cancel₀ hdQ, one_smul]
      _ = (d : ℚ) • A := by rw [h]
  have hBdetQ : (B.det : ℚ) = (d : ℚ) ^ n * A.det := by
    have h1 : ((A.num.det : ℤ) : ℚ) = (A.num.map Int.cast).det :=
      RingHom.map_det (Int.castRingHom ℚ) A.num
    show ((A.num.det : ℤ) : ℚ) = (d : ℚ) ^ n * A.det
    rw [h1, hmap, Matrix.det_smul, Fintype.card_fin]
  have hBdetR : (B.det : ℝ) = (d : ℝ) ^ n * (A.det : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hBdetQ
    push_cast at this ⊢
    exact this
  have hB : B.det ≠ 0 := by
    intro h0
    have : (B.det : ℚ) = 0 := by rw [h0]; simp
    rw [hBdetQ] at this
    exact mul_ne_zero (pow_ne_zero n hdQ) hA this
  -- entries of `B` are `d` times the entries of `A`
  have hBA : ∀ i j : Fin n, (B i j : ℝ) = (d : ℝ) * (A i j : ℝ) := by
    intro i j
    have h := Matrix.num_div_den A i j
    have h2 : ((A.num i j : ℤ) : ℚ) = A i j * (d : ℚ) :=
      (div_eq_iff hdQ).mp h
    have h3 : ((A.num i j : ℤ) : ℝ) = (A i j : ℝ) * (d : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h2
      push_cast at this ⊢
      exact this
    rw [h3]
    ring
  obtain ⟨x, hx⟩ := ic n B hB (fun i => (d : ℝ) * c i)
  refine ⟨x, ?_⟩
  have hprod : (∏ i, |(∑ j, (B i j : ℝ) * (x j : ℝ)) - (d : ℝ) * c i|)
      = (d : ℝ) ^ n * ∏ i, |(∑ j, (A i j : ℝ) * (x j : ℝ)) - c i| := by
    have hentry : ∀ i : Fin n,
        |(∑ j, (B i j : ℝ) * (x j : ℝ)) - (d : ℝ) * c i|
          = (d : ℝ) * |(∑ j, (A i j : ℝ) * (x j : ℝ)) - c i| := by
      intro i
      have hsum : (∑ j, (B i j : ℝ) * (x j : ℝ))
          = (d : ℝ) * ∑ j, (A i j : ℝ) * (x j : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [hBA i j]; ring)
      rw [hsum, ← mul_sub, abs_mul, abs_of_nonneg (le_of_lt hdR)]
    rw [Finset.prod_congr rfl (fun i _ => hentry i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, hBdetR, abs_mul, abs_pow, abs_of_nonneg (le_of_lt hdR)] at hx
  have hdn : (0 : ℝ) < (d : ℝ) ^ n := pow_pos hdR n
  have : (d : ℝ) ^ n * ∏ i, |(∑ j, (A i j : ℝ) * (x j : ℝ)) - c i|
      ≤ (d : ℝ) ^ n * (|(A.det : ℝ)| / 2 ^ n) := by
    calc (d : ℝ) ^ n * ∏ i, |(∑ j, (A i j : ℝ) * (x j : ℝ)) - c i|
        ≤ ((d : ℝ) ^ n * |(A.det : ℝ)|) / 2 ^ n := hx
      _ = (d : ℝ) ^ n * (|(A.det : ℝ)| / 2 ^ n) := by ring
  exact le_of_mul_le_mul_left this hdn

/-! ## The assembled theorems: Minkowski's product bound for integer / rational forms -/

theorem minkowski_integer (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (c : Fin n → ℝ) :
    ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, (B i j : ℝ) * (x j : ℝ)) - c i| ≤ |(B.det : ℝ)| / 2 ^ n :=
  integer_case_of_hnf column_hnf
    (fun n A hT hd c => MPW1.triangular_case n A (fun i j hij => hT hij) hd c) n B hB c

theorem minkowski_rational (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det ≠ 0)
    (c : Fin n → ℝ) :
    ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, (A i j : ℝ) * (x j : ℝ)) - c i| ≤ |(A.det : ℝ)| / 2 ^ n :=
  rational_case_of_integer minkowski_integer n A hA c

end MPW3


namespace OMA.R_minkowski_product_linear_forms_R2

/-- `H1` is proved, in every dimension, by the integer Hermite-form and backward-rounding chain. -/
theorem H1_holds : H1 := MPW3.minkowski_integer

namespace R2aux

/-- In one dimension the bound is rounding to the nearest integer. -/
lemma round_one (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.det ≠ 0) (c : Fin 1 → ℝ) :
    ∃ x : Fin 1 → ℤ, ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ 1 := by
  have ha : A 0 0 ≠ 0 := fun h => hA (by rw [Matrix.det_fin_one]; exact h)
  refine ⟨fun _ => round (c 0 / A 0 0), ?_⟩
  rw [Fin.prod_univ_one, Fin.sum_univ_one, Matrix.det_fin_one, pow_one]
  have key : A 0 0 * ((round (c 0 / A 0 0) : ℤ) : ℝ) - c 0 =
      -(A 0 0 * (c 0 / A 0 0 - (round (c 0 / A 0 0) : ℝ))) := by
    rw [mul_sub, mul_div_cancel₀ _ ha]; ring
  rw [key, abs_neg, abs_mul]
  calc |A 0 0| * |c 0 / A 0 0 - (round (c 0 / A 0 0) : ℝ)|
      ≤ |A 0 0| * (1 / 2) :=
        mul_le_mul_of_nonneg_left (abs_sub_round (c 0 / A 0 0)) (abs_nonneg _)
    _ = |A 0 0| / 2 := by ring

end R2aux

/-- `H2`: the core of the conjecture in the unimodular normal form `|det A| = 1`, for real
matrices no positive integer multiple of which is integral — i.e. matrices with an irrational
entry. This is where the conjecture is genuinely open. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), |A.det| = 1 →
    (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j) →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

/-- `H1` and `H2` together give the catalogue statement. `n = 1` is rounding. For `n ≥ 2` put
`B = |det A|^(-1/n) • A`, so that `|det B| = 1`, and `c' = |det A|^(-1/n) • c`; the product
scales as `∏ᵢ|A x - c|ᵢ = |det A| · ∏ᵢ|B x - c'|ᵢ`. If a positive integer multiple of `B` is
integral, `H1` gives the bound for that integer matrix and division by the multiple returns it
for `B` (this is the rational case, in every dimension); otherwise `H2` applies to `B`. -/
theorem main : H1 → H2 → type_of% @OMA.S_minkowski_product_linear_forms.main := by
  intro h1 h2 n hn A hA c
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n
    exact R2aux.round_one A hA c
  · have hAabs : 0 < |A.det| := abs_pos.mpr hA
    let L : ℝ := |A.det| ^ ((n : ℝ)⁻¹)
    have hLpos : 0 < L := Real.rpow_pos_of_pos hAabs _
    have hLpow : L ^ n = |A.det| :=
      Real.rpow_inv_natCast_pow (abs_nonneg A.det) (by omega)
    have hLs : L * L⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hLpos)
    let B : Matrix (Fin n) (Fin n) ℝ := L⁻¹ • A
    let c' : Fin n → ℝ := fun i => L⁻¹ * c i
    have hBdet : |B.det| = 1 := by
      have hdet : B.det = (L⁻¹) ^ n * A.det := by
        rw [show B = L⁻¹ • A from rfl, Matrix.det_smul, Fintype.card_fin]
      have hsinv : (L⁻¹) ^ n = |A.det|⁻¹ := by rw [inv_pow, hLpow]
      rw [hdet, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hLpos), hsinv,
        inv_mul_cancel₀ (ne_of_gt hAabs)]
    have hBne : B.det ≠ 0 := by
      intro h; rw [h] at hBdet; norm_num at hBdet
    have hscale : ∀ x : Fin n → ℤ,
        ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i|
          = L ^ n * ∏ i, |(∑ j, B i j * (x j : ℝ)) - c' i| := by
      intro x
      have hterm : ∀ i : Fin n,
          |(∑ j, B i j * (x j : ℝ)) - c' i|
            = L⁻¹ * |(∑ j, A i j * (x j : ℝ)) - c i| := by
        intro i
        have hsum : (∑ j, B i j * (x j : ℝ)) - c' i
            = L⁻¹ * ((∑ j, A i j * (x j : ℝ)) - c i) := by
          simp only [show B = L⁻¹ • A from rfl, show c' = fun i => L⁻¹ * c i from rfl,
            Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_sub]
        rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr hLpos)]
      have hprod : ∏ i, |(∑ j, B i j * (x j : ℝ)) - c' i|
          = (L⁻¹) ^ n * ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| := by
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, ← mul_assoc, ← mul_pow, hLs, one_pow, one_mul]
    have hfin : L ^ n * (1 / 2 ^ n) = |A.det| / 2 ^ n := by
      rw [hLpow, div_eq_mul_inv]; ring
    by_cases hrat : ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * B i j
    · -- rational case: clear denominators and use `H1`
      obtain ⟨m, hm, C, hC⟩ := hrat
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hCdetR : ((C.det : ℤ) : ℝ) = (m : ℝ) ^ n * B.det := by
        have hmap := RingHom.map_det (Int.castRingHom ℝ) C
        have hmatrix : ((Int.castRingHom ℝ).mapMatrix C) = C.map (Int.castRingHom ℝ) := by
          ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]
        have hCB : C.map (Int.castRingHom ℝ) = (m : ℝ) • B := by
          ext i j
          simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
          exact hC i j
        rw [hmatrix, hCB, Matrix.det_smul, Fintype.card_fin] at hmap
        exact hmap
      have hCne : C.det ≠ 0 := by
        intro hzero
        have hzero' : ((C.det : ℤ) : ℝ) = 0 := by simp [hzero]
        rw [hCdetR, mul_eq_zero] at hzero'
        rcases hzero' with h | h
        · exact pow_ne_zero n (ne_of_gt hmpos) h
        · exact hBne h
      obtain ⟨x, hx⟩ := h1 n C hCne (fun i => (m : ℝ) * c' i)
      refine ⟨x, ?_⟩
      rw [hscale x]
      have hprodC : ∏ i, |(∑ j, (C i j : ℝ) * (x j : ℝ)) - (m : ℝ) * c' i|
          = (m : ℝ) ^ n * ∏ i, |(∑ j, B i j * (x j : ℝ)) - c' i| := by
        have hterm : ∀ i : Fin n,
            |(∑ j, (C i j : ℝ) * (x j : ℝ)) - (m : ℝ) * c' i|
              = (m : ℝ) * |(∑ j, B i j * (x j : ℝ)) - c' i| := by
          intro i
          have hsum : (∑ j, (C i j : ℝ) * (x j : ℝ)) - (m : ℝ) * c' i
              = (m : ℝ) * ((∑ j, B i j * (x j : ℝ)) - c' i) := by
            simp only [hC, mul_assoc, ← Finset.mul_sum, ← mul_sub]
          rw [hsum, abs_mul, abs_of_pos hmpos]
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hdetCabs : |((C.det : ℤ) : ℝ)| = (m : ℝ) ^ n := by
        rw [hCdetR, abs_mul, abs_of_pos (pow_pos hmpos n), hBdet, mul_one]
      rw [hprodC, hdetCabs, div_eq_mul_inv] at hx
      have hb : ∏ i, |(∑ j, B i j * (x j : ℝ)) - c' i| ≤ 1 / 2 ^ n := by
        simpa [one_div] using (mul_le_mul_iff_of_pos_left (pow_pos hmpos n)).mp hx
      calc L ^ n * ∏ i, |(∑ j, B i j * (x j : ℝ)) - c' i|
          ≤ L ^ n * (1 / 2 ^ n) :=
            mul_le_mul_of_nonneg_left hb (le_of_lt (pow_pos hLpos n))
        _ = |A.det| / 2 ^ n := hfin
    · -- irrational case: `H2` is exactly the goal for `B`
      obtain ⟨x, hx⟩ := h2 n hge B hBdet hrat c'
      refine ⟨x, ?_⟩
      rw [hscale x]
      calc L ^ n * ∏ i, |(∑ j, B i j * (x j : ℝ)) - c' i|
          ≤ L ^ n * (1 / 2 ^ n) :=
            mul_le_mul_of_nonneg_left hx (le_of_lt (pow_pos hLpos n))
        _ = |A.det| / 2 ^ n := hfin

end OMA.R_minkowski_product_linear_forms_R2
